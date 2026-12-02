import Mathlib
import Conjectures.TwinPrimes.UnconditionalShort
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

/-!
# Erdős problem 971: least primes in arithmetic progressions

There are absolute constants c, C > 0 such that for every large modulus q at least C φ(q)
reduced residue classes a have least prime p(a, q) > (1 + c) φ(q) log q.

The main argument (second and third moments of sifted counts, a fundamental lemma of sieve
theory proved by a blocked Bonferroni sieve, and an occupancy inequality) is a port to the
pinned Mathlib of the public formalization
https://github.com/daizisheng/erdos-971-lean (Apache-2.0, commit of 28 September 2026),
whose README credits the first public claim of the statement to KyungMin Han (erdosproblems
forum, 2026-07-25) via the variance bound of Friedlander and Goldston.

That project took its analytic inputs from PrimeNumberTheoremAnd and from the
kimihiro64 Bombieri-Vinogradov formalization. Here they are rederived instead:
the prime number theorem from Mathlib (Nat.isEquivalent_primeCounting), the logarithmic
integral asymptotic by integration by parts, the Mertens product from the second Mertens
theorem in the verified desk module Conjectures.Goldbach.BinaryShiftShortMixedEnergy, and
the Bombieri-Vinogradov bound for prime counts from the von Mangoldt form in the verified
desk module Conjectures.TwinPrimes.UnconditionalShort. The passage from endpoints to all
heights repeats the grid argument of Conjectures.Goldbach.SevenFactorProductShift
(maximal_bv_three_eighths), and the passage from von Mangoldt sums to prime counts is a
discrete Abel summation written for this file.
-/

section
open Real Finset Filter Topology

namespace Erdos971

noncomputable def primesLT (z : ℝ) : Finset ℕ :=
  (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)

noncomputable def Pz (z : ℝ) : ℕ := ∏ p ∈ primesLT z, p

noncomputable def V (z : ℝ) : ℝ := ∏ p ∈ primesLT z, (1 - 1 / (p : ℝ))

noncomputable def piAP (y : ℝ) (r b : ℕ) : ℕ :=
  ((Finset.range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ b [MOD r])).card

noncomputable def Li (y : ℝ) : ℝ := ∫ t in (2 : ℝ)..y, 1 / Real.log t

end Erdos971
end

section
open Finset

namespace Erdos971.FL

noncomputable def Esym (g : ℕ → ℝ) (B : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ D ∈ B.powersetCard m, ∏ p ∈ D, g p

noncomputable def Vp (g : ℕ → ℝ) (B : Finset ℕ) : ℝ := ∏ p ∈ B, (1 - g p)

noncomputable def Utr (g : ℕ → ℝ) (B : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l * Esym g B l

lemma esym_zero (g : ℕ → ℝ) (B : Finset ℕ) : Esym g B 0 = 1 := by
  simp [Esym]

lemma esym_empty_succ (g : ℕ → ℝ) (m : ℕ) : Esym g ∅ (m + 1) = 0 := by
  rw [Esym, powersetCard_eq_empty.2 (by simp)]; simp

lemma esym_insert (g : ℕ → ℝ) {a : ℕ} {B : Finset ℕ} (ha : a ∉ B) (m : ℕ) :
    Esym g (insert a B) (m + 1) = Esym g B (m + 1) + g a * Esym g B m := by
  unfold Esym
  rw [← Nat.succ_eq_add_one, powersetCard_succ_insert ha, sum_union, sum_image]
  · congr 1
    rw [mul_sum]
    refine sum_congr rfl fun D hD => ?_
    have : a ∉ D := fun h => ha ((mem_powersetCard.1 hD).1 h)
    rw [prod_insert this]
  · intro D1 h1 D2 h2 h
    have n1 : a ∉ D1 := fun h' => ha ((mem_powersetCard.1 h1).1 h')
    have n2 : a ∉ D2 := fun h' => ha ((mem_powersetCard.1 h2).1 h')
    have := congrArg (fun s => Finset.erase s a) h
    simpa [erase_insert n1, erase_insert n2] using this
  · rw [disjoint_left]
    intro D h1 h2
    obtain ⟨D', hD', rfl⟩ := mem_image.1 h2
    exact ha ((mem_powersetCard.1 h1).1 (mem_insert_self a D'))

lemma utr_zero (g : ℕ → ℝ) (B : Finset ℕ) : Utr g B 0 = 1 := by
  simp [Utr, esym_zero]

lemma utr_insert (g : ℕ → ℝ) {a : ℕ} {B : Finset ℕ} (ha : a ∉ B) (k : ℕ) :
    Utr g (insert a B) (k + 1) = Utr g B (k + 1) - g a * Utr g B k := by
  unfold Utr
  rw [sum_range_succ' _ (k + 1), sum_range_succ' _ (k + 1)]
  simp only [esym_insert g ha, esym_zero, pow_succ, mul_sum]
  rw [← sub_eq_zero]
  have : ∀ i ∈ range (k + 1), (-1 : ℝ) ^ i * -1 * (Esym g B (i + 1) + g a * Esym g B i)
      = (-1 : ℝ) ^ i * -1 * Esym g B (i + 1) - g a * ((-1) ^ i * Esym g B i) := by
    intro i _; ring
  rw [sum_congr rfl this, sum_sub_distrib]
  ring

lemma utr_empty (g : ℕ → ℝ) (k : ℕ) : Utr g ∅ k = 1 := by
  unfold Utr
  rw [sum_range_succ']
  simp [esym_zero, esym_empty_succ]

lemma vp_bounds (g : ℕ → ℝ) (B : Finset ℕ) (hg : ∀ p ∈ B, 0  ≤  g p ∧ g p  ≤  1) :
    0  ≤  Vp g B ∧ Vp g B  ≤  1 := by
  refine ⟨prod_nonneg fun p hp => by linarith [(hg p hp).2],
    prod_le_one₀ (fun p hp => by linarith [(hg p hp).2]) fun p hp => by linarith [(hg p hp).1]⟩

lemma bonf_all (g : ℕ → ℝ) (B : Finset ℕ) (hg : ∀ p ∈ B, 0  ≤  g p ∧ g p  ≤  1) :
    ∀ k, 0  ≤  (-1 : ℝ) ^ k * (Utr g B k - Vp g B) ∧
      (-1 : ℝ) ^ k * (Utr g B k - Vp g B)  ≤  Esym g B (k + 1) := by
  induction B using Finset.induction_on with
  | empty => intro k; simp [utr_empty, Vp, esym_empty_succ]
  | insert a B ha ih =>
    have hgB : ∀ p ∈ B, 0  ≤  g p ∧ g p  ≤  1 := fun p hp => hg p (mem_insert_of_mem hp)
    have ga := hg a (mem_insert_self a B)
    have IH := ih hgB
    have hV : Vp g (insert a B) = (1 - g a) * Vp g B := by simp [Vp, prod_insert ha]
    intro k
    cases k with
    | zero =>
      have := IH 0
      have hv := vp_bounds g B hgB
      simp only [pow_zero, one_mul, utr_zero, zero_add] at this ⊢
      rw [hV, esym_insert g ha, esym_zero]
      constructor <;> nlinarith
    | succ k =>
      have h1 := IH k
      have h2 := IH (k + 1)
      rw [hV, utr_insert g ha, esym_insert g ha]
      have e : (-1 : ℝ) ^ (k + 1) * (Utr g B (k + 1) - g a * Utr g B k - (1 - g a) * Vp g B)
          = (-1 : ℝ) ^ (k + 1) * (Utr g B (k + 1) - Vp g B)
            + g a * ((-1 : ℝ) ^ k * (Utr g B k - Vp g B)) := by ring
      rw [e]
      constructor <;> nlinarith

theorem bonferroni_weighted (g : ℕ → ℝ) (B : Finset ℕ) (hg : ∀ p ∈ B, 0  ≤  g p ∧ g p  ≤  1)
    (k : ℕ) (hk : Even k) :
    Vp g B  ≤  Utr g B k ∧ Utr g B k  ≤  Vp g B + Esym g B (k + 1) := by
  have := bonf_all g B hg k
  rw [hk.neg_one_pow, one_mul] at this
  constructor <;> linarith [this.1, this.2]

lemma esym_nonneg (g : ℕ → ℝ) (B : Finset ℕ) (hg : ∀ p ∈ B, 0  ≤  g p) (m : ℕ) :
    0  ≤  Esym g B m :=
  sum_nonneg fun _ hD => prod_nonneg fun p hp => hg p ((mem_powersetCard.1 hD).1 hp)

lemma esym_two_pow (g : ℕ → ℝ) (B : Finset ℕ) (hg : ∀ p ∈ B, 0  ≤  g p) :
    ∀ m, 2 ^ m * Esym g B m  ≤  ∏ p ∈ B, (1 + 2 * g p) := by
  induction B using Finset.induction_on with
  | empty =>
    intro m; cases m with
    | zero => simp [esym_zero]
    | succ m => simp [esym_empty_succ]
  | insert a B ha ih =>
    have hgB : ∀ p ∈ B, 0  ≤  g p := fun p hp => hg p (mem_insert_of_mem hp)
    have ga := hg a (mem_insert_self a B)
    have IH := ih hgB
    have hP : 1  ≤  ∏ p ∈ B, (1 + 2 * g p) :=
      one_le_prod₀ fun p hp => by linarith [hgB p hp]
    intro m
    rw [prod_insert ha]
    cases m with
    | zero => rw [esym_zero]; nlinarith
    | succ m =>
      rw [esym_insert g ha]
      have h1 := IH m
      have h2 := IH (m + 1)
      rw [pow_succ] at h2 ⊢
      nlinarith

theorem esym_rankin (g : ℕ → ℝ) (B : Finset ℕ) (hg : ∀ p ∈ B, 0  ≤  g p ∧ g p < 1) (m : ℕ) :
    0 < Vp g B ∧ Esym g B m  ≤  (1 / 2 : ℝ) ^ m * ((Vp g B)⁻¹) ^ 2 := by
  have hV : 0 < Vp g B := prod_pos fun p hp => by linarith [(hg p hp).2]
  refine ⟨hV, ?_⟩
  have h1 := esym_two_pow g B (fun p hp => (hg p hp).1) m
  have h2 : (∏ p ∈ B, (1 + 2 * g p)) * Vp g B ^ 2  ≤  1 := by
    rw [Vp, ← prod_pow, ← prod_mul_distrib]
    refine prod_le_one₀ (fun p hp => ?_) fun p hp => ?_
    · have := hg p hp; nlinarith
    · have := hg p hp; nlinarith [mul_nonneg this.1 this.1, mul_nonneg (mul_nonneg this.1 this.1) (sub_nonneg.2 this.2.le)]
  have hpow : (0 : ℝ) < 2 ^ m := by positivity
  have hE := esym_nonneg g B (fun p hp => (hg p hp).1) m
  have e : (1 / 2 : ℝ) ^ m * ((Vp g B)⁻¹) ^ 2 = 1 / (2 ^ m * Vp g B ^ 2) := by
    field_simp
    rw [← mul_pow]; norm_num
  rw [e, le_div_iff₀ (by positivity)]
  have hV2 : 0  ≤  Vp g B ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 hV2]

lemma prod_one_add_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (δ : ι → ℝ)
    (hδ : ∀ j ∈ s, 0  ≤  δ j) (hs : ∑ j ∈ s, δ j  ≤  1 / 2) :
    ∏ j ∈ s, (1 + δ j)  ≤  1 + 2 * ∑ j ∈ s, δ j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha] at *
    have hda := hδ a (mem_insert_self a s)
    have hδs : ∀ j ∈ s, 0  ≤  δ j := fun j hj => hδ j (mem_insert_of_mem hj)
    have hsum : 0  ≤  ∑ j ∈ s, δ j := sum_nonneg hδs
    have IH := ih hδs (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left IH hda]

theorem perturb {ι : Type*} [DecidableEq ι] (s : Finset ι) (V U D : ι → ℝ)
    (hV : ∀ j ∈ s, 0 < V j) (hD : ∀ j ∈ s, 0  ≤  D j) (hU : ∀ j ∈ s, V j  ≤  U j ∧ U j  ≤  V j + D j)
    (hE : ∑ j ∈ s, D j / V j  ≤  1 / 2) :
    ∏ j ∈ s, U j  ≤  (∏ j ∈ s, V j) * (1 + 2 * ∑ j ∈ s, D j / V j) ∧
      (∏ j ∈ s, V j) * (1 - 2 * ∑ j ∈ s, D j / V j)
         ≤  ∏ j ∈ s, U j - ∑ j ∈ s, D j * ∏ i ∈ s.erase j, U i := by
  set δ : ι → ℝ := fun j => D j / V j with hδdef
  have hδ : ∀ j ∈ s, 0  ≤  δ j := fun j hj => div_nonneg (hD j hj) (hV j hj).le
  have hUle : ∀ t  ⊆  s, ∏ j ∈ t, U j  ≤  (∏ j ∈ t, V j) * ∏ j ∈ t, (1 + δ j) := by
    intro t ht
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun j hj => by linarith [hV j (ht hj), (hU j (ht hj)).1]) fun j hj => ?_
    have hv := hV j (ht hj)
    have : V j * (1 + δ j) = V j + D j := by simp only [hδdef]; field_simp
    rw [this]; exact (hU j (ht hj)).2
  have hVpos : ∀ t  ⊆  s, 0 < ∏ j ∈ t, V j := fun t ht => prod_pos fun j hj => hV j (ht hj)
  have hsub : ∀ t  ⊆  s, ∏ j ∈ t, (1 + δ j)  ≤  1 + 2 * ∑ j ∈ t, δ j := fun t ht =>
    prod_one_add_le t δ (fun j hj => hδ j (ht hj))
      (le_trans (sum_le_sum_of_subset_of_nonneg ht fun j hj _ => hδ j hj) hE)
  constructor
  · have h1 := hUle s subset_rfl
    have h2 := hsub s subset_rfl
    have h3 := hVpos s subset_rfl
    exact h1.trans (mul_le_mul_of_nonneg_left h2 h3.le)
  · have hlow : ∏ j ∈ s, V j  ≤  ∏ j ∈ s, U j :=
      prod_le_prod₀ (fun j hj => (hV j hj).le) fun j hj => (hU j hj).1
    have hterm : ∀ j ∈ s, D j * ∏ i ∈ s.erase j, U i  ≤  2 * (δ j * ∏ i ∈ s, V i) := by
      intro j hj
      have hes : s.erase j  ⊆  s := erase_subset j s
      have a1 := hUle _ hes
      have a2 := hsub _ hes
      have a3 := hVpos _ hes
      have a4 : ∑ i ∈ s.erase j, δ i  ≤  1 / 2 :=
        le_trans (sum_le_sum_of_subset_of_nonneg hes fun i hi _ => hδ i hi) hE
      have hPe : ∏ i ∈ s.erase j, U i  ≤  (∏ i ∈ s.erase j, V i) * 2 :=
        a1.trans (mul_le_mul_of_nonneg_left (by linarith) a3.le)
      have hmul : δ j * ∏ i ∈ s, V i = D j * ∏ i ∈ s.erase j, V i := by
        rw [← mul_prod_erase s V hj]
        have hv := hV j hj
        simp only [hδdef]; field_simp
      rw [hmul]
      nlinarith [mul_le_mul_of_nonneg_left hPe (hD j hj)]
    have hsumle : ∑ j ∈ s, D j * ∏ i ∈ s.erase j, U i  ≤  2 * ((∑ j ∈ s, δ j) * ∏ i ∈ s, V i) := by
      rw [sum_mul, mul_sum]; exact sum_le_sum hterm
    simp only [hδdef] at hsumle
    nlinarith

end Erdos971.FL
end

section
open Finset

namespace Erdos971.FL

variable (P : Finset ℕ) (blk : ℕ → ℕ) (J : ℕ) (r : ℕ → ℕ)

def block (j : ℕ) : Finset ℕ := P.filter (fun p => blk p = j)

def cnt (D : Finset ℕ) (j : ℕ) : ℕ := (D.filter (fun p => blk p = j)).card

def inPlus (D : Finset ℕ) : Prop := ∀ j < J, cnt blk D j  ≤  r j

def inFacet (D : Finset ℕ) (j : ℕ) : Prop :=
  cnt blk D j = r j + 1 ∧ ∀ i < J, i ≠ j → cnt blk D i  ≤  r i

open Classical in

noncomputable def lamPlus (D : Finset ℕ) : ℝ :=
  if inPlus blk J r D then (-1 : ℝ) ^ D.card else 0

open Classical in

noncomputable def lamMinus (D : Finset ℕ) : ℝ :=
  if inPlus blk J r D ∨ ∃ j < J, inFacet blk J r D j then (-1 : ℝ) ^ D.card else 0

lemma sum_powerset_split (P : Finset ℕ) (q : ℕ → Prop) [DecidablePred q] (F : Finset ℕ → ℝ) :
    ∑ D ∈ P.powerset, F D
      = ∑ S ∈ (P.filter q).powerset, ∑ T ∈ (P.filter (fun x => ¬ q x)).powerset, F (S ∪ T) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun D => (D.filter q, D.filter (fun x => ¬ q x))) (fun x => x.1 ∪ x.2)
    ?_ ?_ ?_ ?_ ?_
  · intro D hD
    simp only [mem_powerset, mem_product] at hD ⊢
    exact ⟨filter_subset_filter _ hD, filter_subset_filter _ hD⟩
  · rintro ⟨S, T⟩ h
    simp only [mem_powerset, mem_product] at h ⊢
    exact union_subset (h.1.trans (filter_subset _ _)) (h.2.trans (filter_subset _ _))
  · intro D _
    simp only [filter_union_filter_not_eq]
  · rintro ⟨S, T⟩ h
    simp only [mem_powerset, mem_product] at h
    have hS : ∀ x ∈ S, q x := fun x hx => (mem_filter.1 (h.1 hx)).2
    have hT : ∀ x ∈ T, ¬ q x := fun x hx => (mem_filter.1 (h.2 hx)).2
    refine Prod.ext ?_ ?_
    · ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hx | hx, hq⟩
        · exact hx
        · exact absurd hq (hT x hx)
      · intro hx; exact ⟨Or.inl hx, hS x hx⟩
    · ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hx | hx, hq⟩
        · exact absurd (hS x hx) hq
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hT x hx⟩
  · intro D _
    simp only [filter_union_filter_not_eq]

theorem sum_prod_blocks (f : ℕ → Finset ℕ → ℝ) (s : Finset ℕ) :
    ∀ P : Finset ℕ, (∀ p ∈ P, blk p ∈ s) →
      ∑ D ∈ P.powerset, ∏ j ∈ s, f j (D.filter (fun p => blk p = j))
        = ∏ j ∈ s, ∑ S ∈ (P.filter (fun p => blk p = j)).powerset, f j S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro P hP
    have : P = ∅ := eq_empty_of_forall_notMem (fun p hp => by simpa using hP p hp)
    subst this
    simp
  | insert a s ha ih =>
    intro P hP
    have hB : ∀ p ∈ P.filter (fun x => ¬ blk x = a), blk p ∈ s := by
      intro p hp
      rw [mem_filter] at hp
      rcases mem_insert.1 (hP p hp.1) with h | h
      · exact absurd h hp.2
      · exact h
    have hR : ∏ j ∈ s, ∑ S ∈ (P.filter (fun p => blk p = j)).powerset, f j S
        = ∏ j ∈ s, ∑ S ∈ ((P.filter (fun x => ¬ blk x = a)).filter (fun p => blk p = j)).powerset,
            f j S := by
      apply prod_congr rfl
      intro j hj
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      congr 2
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hja⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    rw [prod_insert ha, hR, ← ih _ hB, sum_powerset_split P (fun x => blk x = a), sum_mul_sum]
    apply sum_congr rfl
    intro S hS
    apply sum_congr rfl
    intro T hT
    rw [mem_powerset] at hS hT
    have hSa : ∀ x ∈ S, blk x = a := fun x hx => (mem_filter.1 (hS hx)).2
    have hTa : ∀ x ∈ T, ¬ blk x = a := fun x hx => (mem_filter.1 (hT hx)).2
    rw [prod_insert ha]
    congr 1
    · congr 1
      ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hx | hx, hq⟩
        · exact hx
        · exact absurd hq (hTa x hx)
      · intro hx; exact ⟨Or.inl hx, hSa x hx⟩
    · apply prod_congr rfl
      intro j hj
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      congr 1
      ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hx | hx, hq⟩
        · exact absurd (hq.symm.trans (hSa x hx)) hja
        · exact ⟨hx, hq⟩
      · rintro ⟨hx, hq⟩; exact ⟨Or.inr hx, hq⟩

theorem prod_blocks_ite (c : ℕ → ℕ → Prop) [∀ j n, Decidable (c j n)] (g : ℕ → ℝ)
    (D : Finset ℕ) (hD : ∀ p ∈ D, blk p < J) :
    ∏ j ∈ range J, (if c j (D.filter (fun p => blk p = j)).card then
        (-1 : ℝ) ^ (D.filter (fun p => blk p = j)).card * ∏ p ∈ D.filter (fun p => blk p = j), g p
        else 0)
      = if (∀ j ∈ range J, c j (cnt blk D j)) then (-1 : ℝ) ^ D.card * ∏ p ∈ D, g p else 0 := by
  rw [prod_ite_zero]
  have hmap : ∀ p ∈ D, blk p ∈ range J := fun p hp => mem_range.2 (hD p hp)
  congr 1
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_fiberwise_of_maps_to hmap,
    ← card_eq_sum_card_fiberwise hmap]

theorem sum_le_eq_Utr (g : ℕ → ℝ) (B : Finset ℕ) (k : ℕ) :
    ∑ S ∈ B.powerset, (if S.card  ≤  k then (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p else 0)
      = Utr g B k := by
  unfold Utr Esym
  simp_rw [powersetCard_eq_filter, mul_sum, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  have : ∀ l ∈ range (k + 1), (if S.card = l then (-1 : ℝ) ^ l * ∏ p ∈ S, g p else 0)
      = if S.card = l then (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p else 0 := by
    intro l _; split_ifs with h
    · rw [h]
    · rfl
  rw [sum_congr rfl this, sum_ite_eq]
  simp [mem_range]

theorem sum_eq_eq_Esym (g : ℕ → ℝ) (B : Finset ℕ) (m : ℕ) :
    ∑ S ∈ B.powerset, (if S.card = m then (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p else 0)
      = (-1 : ℝ) ^ m * Esym g B m := by
  unfold Esym
  rw [powersetCard_eq_filter, sum_filter, mul_sum]
  apply sum_congr rfl
  intro S _
  split_ifs with h
  · rw [h]
  · simp

open Classical in

theorem lamMinus_split (D : Finset ℕ) :
    lamMinus blk J r D = lamPlus blk J r D
      + ∑ j ∈ range J, (if inFacet blk J r D j then (-1 : ℝ) ^ D.card else 0) := by
  unfold lamMinus lamPlus
  by_cases h1 : inPlus blk J r D
  · rw [if_pos (Or.inl h1), if_pos h1, sum_eq_zero, add_zero]
    intro j hj
    rw [if_neg]
    intro hf
    have := h1 j (mem_range.1 hj)
    rw [hf.1] at this
    omega
  · rw [if_neg h1, zero_add]
    by_cases h2 : ∃ j < J, inFacet blk J r D j
    · obtain ⟨j, hj, hf⟩ := h2
      rw [if_pos (Or.inr ⟨j, hj, hf⟩), sum_eq_single j, if_pos hf]
      · intro i hi hij
        rw [if_neg]
        intro hfi
        have := hf.2 i (mem_range.1 hi) hij
        rw [hfi.1] at this
        omega
      · intro hj'; exact absurd (mem_range.2 hj) hj'
    · rw [if_neg (fun h => h.elim h1 h2), sum_eq_zero]
      intro j hj
      rw [if_neg]
      intro hf
      exact h2 ⟨j, mem_range.1 hj, hf⟩

theorem abs_lamPlus_le (D : Finset ℕ) : |lamPlus blk J r D|  ≤  1 := by
  unfold lamPlus
  split_ifs
  · rw [abs_pow, abs_neg, abs_one, one_pow]
  · simp

theorem abs_lamMinus_le (D : Finset ℕ) : |lamMinus blk J r D|  ≤  1 := by
  unfold lamMinus
  split_ifs
  · rw [abs_pow, abs_neg, abs_one, one_pow]
  · simp

theorem cnt_le_of_lam_ne (D : Finset ℕ) (h : lamPlus blk J r D ≠ 0 ∨ lamMinus blk J r D ≠ 0) :
    ∀ j < J, cnt blk D j  ≤  r j + 1 := by
  intro j hj
  unfold lamPlus lamMinus at h
  by_cases h1 : inPlus blk J r D
  · exact (h1 j hj).trans (Nat.le_succ _)
  · have h2 : ∃ j < J, inFacet blk J r D j := by
      by_contra h2
      rcases h with h | h
      · exact h (by simp [h1])
      · exact h (by simp [h1, h2])
    obtain ⟨i, hi, hf⟩ := h2
    by_cases hij : j = i
    · subst hij; exact hf.1.le
    · exact (hf.2 j hj hij).trans (Nat.le_succ _)

theorem sum_lamPlus_eq (hP : ∀ p ∈ P, blk p < J) (g : ℕ → ℝ) :
    ∑ D ∈ P.powerset, lamPlus blk J r D * ∏ p ∈ D, g p
      = ∏ j ∈ range J, Utr g (block P blk j) (r j) := by
  classical
  have hpt : ∀ D ∈ P.powerset, lamPlus blk J r D * ∏ p ∈ D, g p
      = ∏ j ∈ range J, (if (D.filter (fun p => blk p = j)).card  ≤  r j then
          (-1 : ℝ) ^ (D.filter (fun p => blk p = j)).card
            * ∏ p ∈ D.filter (fun p => blk p = j), g p else 0) := by
    intro D hD
    rw [mem_powerset] at hD
    rw [prod_blocks_ite blk J (fun j n => n  ≤  r j) g D (fun p hp => hP p (hD hp))]
    unfold lamPlus inPlus
    simp only [mem_range]
    split_ifs <;> simp
  have hfac := sum_prod_blocks blk
    (fun j S => if S.card  ≤  r j then (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p else 0) (range J) P
    (fun p hp => mem_range.2 (hP p hp))
  rw [sum_congr rfl hpt, hfac]
  apply prod_congr rfl
  intro j _
  exact sum_le_eq_Utr g _ _

theorem sum_lamMinus_eq (hP : ∀ p ∈ P, blk p < J) (hr : ∀ j, Even (r j)) (g : ℕ → ℝ) :
    ∑ D ∈ P.powerset, lamMinus blk J r D * ∏ p ∈ D, g p
      = ∏ j ∈ range J, Utr g (block P blk j) (r j)
        - ∑ j ∈ range J, Esym g (block P blk j) (r j + 1)
            * ∏ i ∈ (range J).erase j, Utr g (block P blk i) (r i) := by
  classical
  have hpt : ∀ D ∈ P.powerset, lamMinus blk J r D * ∏ p ∈ D, g p
      = lamPlus blk J r D * ∏ p ∈ D, g p
        + ∑ j ∈ range J, ∏ i ∈ range J,
            (if (if i = j then (D.filter (fun p => blk p = i)).card = r j + 1
                  else (D.filter (fun p => blk p = i)).card  ≤  r i) then
              (-1 : ℝ) ^ (D.filter (fun p => blk p = i)).card
                * ∏ p ∈ D.filter (fun p => blk p = i), g p else 0) := by
    intro D hD
    rw [mem_powerset] at hD
    rw [lamMinus_split, add_mul, sum_mul]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [prod_blocks_ite blk J (fun i n => if i = j then n = r j + 1 else n  ≤  r i) g D
      (fun p hp => hP p (hD hp))]
    have hiff : inFacet blk J r D j ↔
        ∀ i ∈ range J, (if i = j then cnt blk D i = r j + 1 else cnt blk D i  ≤  r i) := by
      constructor
      · rintro ⟨h1, h2⟩ i hi
        split_ifs with hij
        · subst hij; exact h1
        · exact h2 i (mem_range.1 hi) hij
      · intro h
        refine ⟨?_, fun i hi hij => ?_⟩
        · have := h j hj; simpa using this
        · have := h i (mem_range.2 hi); rwa [if_neg hij] at this
    by_cases hf : inFacet blk J r D j
    · rw [if_pos hf, if_pos (hiff.1 hf)]
    · rw [if_neg hf, if_neg (fun h => hf (hiff.2 h)), zero_mul]
  rw [sum_congr rfl hpt, sum_add_distrib, sum_lamPlus_eq P blk J r hP g, sum_comm, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hfac := sum_prod_blocks blk
    (fun i S => if (if i = j then S.card = r j + 1 else S.card  ≤  r i) then
      (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p else 0) (range J) P
    (fun p hp => mem_range.2 (hP p hp))
  rw [hfac, ← mul_prod_erase _ _ hj]
  simp only [if_true]
  have h1 : ∑ S ∈ (P.filter (fun p => blk p = j)).powerset,
      (if (S.card = r j + 1) then (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p else 0)
        = -Esym g (block P blk j) (r j + 1) := by
    rw [sum_eq_eq_Esym, ((hr j).add_one).neg_one_pow, neg_one_mul]
    rfl
  rw [h1, neg_mul]
  congr 2
  apply prod_congr rfl
  intro i hi
  simp only [if_neg (ne_of_mem_erase hi)]
  exact sum_le_eq_Utr g _ _

theorem lam_sieve (hP : ∀ p ∈ P, blk p < J) (hr : ∀ j, Even (r j)) (H : Finset ℕ) (hH : H  ⊆  P) :
    ∑ D ∈ H.powerset, lamMinus blk J r D  ≤  (if H = ∅ then 1 else 0) ∧
      (if H = ∅ then (1 : ℝ) else 0)  ≤  ∑ D ∈ H.powerset, lamPlus blk J r D := by
  classical
  by_cases hHe : H = ∅
  · subst hHe
    have h0 : inPlus blk J r ∅ := fun j _ => by simp [cnt]
    simp [lamMinus, lamPlus, h0]
  rw [if_neg hHe]
  set g : ℕ → ℝ := fun p => if p ∈ H then 1 else 0 with hgdef
  have hsum : ∀ w : Finset ℕ → ℝ,
      ∑ D ∈ P.powerset, w D * ∏ p ∈ D, g p = ∑ D ∈ H.powerset, w D := by
    intro w
    have hprod : ∀ D : Finset ℕ, ∏ p ∈ D, g p = if D  ⊆  H then 1 else 0 := by
      intro D
      split_ifs with h
      · exact prod_eq_one (fun p hp => by simp [g, h hp])
      · obtain ⟨p, hp, hpH⟩ := not_subset.1 h
        exact prod_eq_zero hp (by simp [g, hpH])
    simp_rw [hprod, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    congr 1
    ext D
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hH, h⟩⟩
  have hg01 : ∀ p, 0  ≤  g p ∧ g p  ≤  1 := by
    intro p; simp only [g]; split_ifs <;> norm_num
  have hB := fun j => bonferroni_weighted g (block P blk j) (fun p _ => hg01 p) (r j) (hr j)
  have hV0 : ∀ j, 0  ≤  Vp g (block P blk j) := fun j =>
    prod_nonneg (fun p _ => by linarith [hg01 p])
  have hU0 : ∀ j, 0  ≤  Utr g (block P blk j) (r j) := fun j => (hV0 j).trans (hB j).1
  have hE0 : ∀ j m, 0  ≤  Esym g (block P blk j) m := fun j m =>
    sum_nonneg (fun D _ => prod_nonneg (fun p _ => (hg01 p).1))
  obtain ⟨h, hh⟩ := nonempty_iff_ne_empty.2 hHe
  have hj0 : blk h < J := hP h (hH hh)
  have hVz : Vp g (block P blk (blk h)) = 0 :=
    prod_eq_zero (mem_filter.2 ⟨hH hh, rfl⟩) (by simp [g, hh])
  have hUE : Utr g (block P blk (blk h)) (r (blk h))  ≤  Esym g (block P blk (blk h)) (r (blk h) + 1) := by
    have := (hB (blk h)).2; rwa [hVz, zero_add] at this
  rw [← hsum, ← hsum, sum_lamMinus_eq P blk J r hP hr g, sum_lamPlus_eq P blk J r hP g]
  refine ⟨?_, prod_nonneg (fun j _ => hU0 j)⟩
  have hmem : blk h ∈ range J := mem_range.2 hj0
  have hPE : 0  ≤  ∏ i ∈ (range J).erase (blk h), Utr g (block P blk i) (r i) :=
    prod_nonneg (fun i _ => hU0 i)
  have step1 : ∏ j ∈ range J, Utr g (block P blk j) (r j)
       ≤  Esym g (block P blk (blk h)) (r (blk h) + 1)
          * ∏ i ∈ (range J).erase (blk h), Utr g (block P blk i) (r i) := by
    rw [← mul_prod_erase _ _ hmem]
    exact mul_le_mul_of_nonneg_right hUE hPE
  have step2 : Esym g (block P blk (blk h)) (r (blk h) + 1)
          * ∏ i ∈ (range J).erase (blk h), Utr g (block P blk i) (r i)
       ≤  ∑ j ∈ range J, Esym g (block P blk j) (r j + 1)
          * ∏ i ∈ (range J).erase j, Utr g (block P blk i) (r i) :=
    single_le_sum (f := fun j => Esym g (block P blk j) (r j + 1)
          * ∏ i ∈ (range J).erase j, Utr g (block P blk i) (r i))
      (fun j _ => mul_nonneg (hE0 j _) (prod_nonneg (fun i _ => hU0 i))) hmem
  linarith

end Erdos971.FL
end

section
open Real Finset Filter Topology

namespace Erdos971.FLC
open Erdos971 Erdos971.FL

lemma mem_primesLT' {z : ℝ} {p : ℕ} (hp : p ∈ primesLT z) : p.Prime ∧ (p : ℝ) < z := by
  simp only [primesLT, mem_filter] at hp
  exact hp.2

noncomputable def blkOf (z : ℝ) (p : ℕ) : ℕ := Nat.log 2 ⌊Real.log z / Real.log p⌋₊

noncomputable def Jof (z : ℝ) : ℕ := Nat.log 2 ⌊Real.log z / Real.log 2⌋₊ + 1

def rOf (n b : ℕ) (j : ℕ) : ℕ := 2 * n + 2 * b * (j + 1)

lemma rOf_even (n b j : ℕ) : Even (rOf n b j) := by
  refine ⟨n + b * (j + 1), ?_⟩
  unfold rOf; ring

lemma log_p_pos {z : ℝ} {p : ℕ} (hp : p ∈ primesLT z) : 0 < Real.log p := by
  have h2 := (mem_primesLT' hp).1.two_le
  apply Real.log_pos
  exact_mod_cast (by omega : 1 < p)

lemma blk_bounds {z : ℝ} {p : ℕ} (hp : p ∈ primesLT z) :
    (2 : ℝ) ^ blkOf z p * Real.log p  ≤  Real.log z ∧
      Real.log z < (2 : ℝ) ^ (blkOf z p + 1) * Real.log p := by
  have hlp := log_p_pos hp
  have hpz := (mem_primesLT' hp).2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primesLT' hp).1.pos
  have hlz : Real.log p < Real.log z := Real.log_lt_log hp0 hpz
  set t := Real.log z / Real.log p with ht
  have ht1 : 1 < t := by rw [ht, one_lt_div hlp]; exact hlz
  have hm : ⌊t⌋₊ ≠ 0 := by
    have : 1  ≤  ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht1.le)
    omega
  have h1 := Nat.pow_log_le_self 2 hm
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊t⌋₊
  have e1 : (2 : ℝ) ^ blkOf z p  ≤  t := by
    calc (2 : ℝ) ^ blkOf z p = ((2 ^ blkOf z p : ℕ) : ℝ) := by push_cast; rfl
      _  ≤  (⌊t⌋₊ : ℝ) := by exact_mod_cast h1
      _  ≤  t := Nat.floor_le (by linarith)
  have e2 : t < (2 : ℝ) ^ (blkOf z p + 1) := by
    calc t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
      _  ≤  ((2 ^ (blkOf z p + 1) : ℕ) : ℝ) := by
          have : ⌊t⌋₊ + 1  ≤  2 ^ (blkOf z p + 1) := h2
          exact_mod_cast this
      _ = (2 : ℝ) ^ (blkOf z p + 1) := by push_cast; rfl
  constructor
  · rw [le_div_iff₀ hlp] at e1; exact e1
  · rw [div_lt_iff₀ hlp] at e2; exact e2

lemma blk_lt_J {z : ℝ} {p : ℕ} (hp : p ∈ primesLT z) : blkOf z p < Jof z := by
  have hlp := log_p_pos hp
  have hpz := (mem_primesLT' hp).2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primesLT' hp).1.pos
  have hlz : Real.log p < Real.log z := Real.log_lt_log hp0 hpz
  have hl2 : Real.log 2  ≤  Real.log p := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast (mem_primesLT' hp).1.two_le
  have hle : Real.log z / Real.log p  ≤  Real.log z / Real.log 2 :=
    div_le_div_of_nonneg_left (by linarith) (Real.log_pos (by norm_num)) hl2
  unfold blkOf Jof
  exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_mono hle))

lemma geom_half (J : ℕ) : ∑ j ∈ range J, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ J := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih, pow_succ]; ring

lemma geom_half' (J : ℕ) :
    ∑ j ∈ range J, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j = 4 - (2 * J + 4) * (1 / 2 : ℝ) ^ J := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih, pow_succ]; push_cast; ring

lemma geom_quarter (J : ℕ) : ∑ j ∈ range J, (1 / 4 : ℝ) ^ (j + 1)  ≤  1 := by
  have : ∀ J : ℕ, ∑ j ∈ range J, (1 / 4 : ℝ) ^ (j + 1) = (1 - (1 / 4 : ℝ) ^ J) / 3 := by
    intro J
    induction J with
    | zero => simp
    | succ J ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [this]
  have : 0  ≤  (1 / 4 : ℝ) ^ J := by positivity
  linarith

lemma geom_bound (J n b : ℕ) :
    ∑ j ∈ range J, ((rOf n b j : ℝ) + 1) * (1 / 2 : ℝ) ^ j  ≤  4 * n + 8 * b + 2 := by
  have h1 := geom_half J
  have h2 := geom_half' J
  have e : ∑ j ∈ range J, ((rOf n b j : ℝ) + 1) * (1 / 2 : ℝ) ^ j
      = (2 * n + 1) * ∑ j ∈ range J, (1 / 2 : ℝ) ^ j
        + 2 * b * ∑ j ∈ range J, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold rOf; push_cast; ring
  rw [e, h1, h2]
  have : 0  ≤  (1 / 2 : ℝ) ^ J := by positivity
  have hn : (0 : ℝ)  ≤  n := n.cast_nonneg
  have hb : (0 : ℝ)  ≤  b := b.cast_nonneg
  have hJ : (0 : ℝ)  ≤  J := J.cast_nonneg
  nlinarith [mul_nonneg hn this, mul_nonneg hb this, mul_nonneg (mul_nonneg hb hJ) this]

lemma level_bound {z s : ℝ} (hz : 2  ≤  z) {n b : ℕ} (hs : 4 * (n : ℝ) + 8 * b + 2  ≤  s)
    {D : Finset ℕ} (hD : D  ⊆  primesLT z)
    (hcnt : ∀ j < Jof z, cnt (blkOf z) D j  ≤  rOf n b j + 1) :
    ((∏ p ∈ D, p : ℕ) : ℝ)  ≤  z ^ s := by
  have hz0 : 0 < z := by linarith
  have hlz : 0  ≤  Real.log z := Real.log_nonneg (by linarith)
  have hpos : ∀ p ∈ D, (0 : ℝ) < p := fun p hp => by
    exact_mod_cast (mem_primesLT' (hD hp)).1.pos
  have hd0 : (0 : ℝ) < ∏ p ∈ D, (p : ℝ) := prod_pos hpos
  push_cast
  have hlog : Real.log (∏ p ∈ D, (p : ℝ)) = ∑ p ∈ D, Real.log p :=
    Real.log_prod (fun p hp => (hpos p hp).ne')
  have key : ∑ p ∈ D, Real.log p  ≤  Real.log z * s := by
    rw [← sum_fiberwise_of_maps_to (g := blkOf z) (t := range (Jof z))
      (fun p hp => mem_range.2 (blk_lt_J (hD hp)))]
    calc ∑ j ∈ range (Jof z), ∑ p ∈ D with blkOf z p = j, Real.log p
         ≤  ∑ j ∈ range (Jof z), ((rOf n b j : ℝ) + 1) * (Real.log z * (1 / 2 : ℝ) ^ j) := by
          refine sum_le_sum fun j hj => ?_
          have hterm : ∀ p ∈ D.filter (fun p => blkOf z p = j),
              Real.log p  ≤  Real.log z * (1 / 2 : ℝ) ^ j := by
            intro p hp
            rw [mem_filter] at hp
            have := (blk_bounds (hD hp.1)).1
            rw [hp.2] at this
            rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            linarith
          have h1 := sum_le_card_nsmul _ _ _ hterm
          rw [nsmul_eq_mul] at h1
          have hc : ((D.filter (fun p => blkOf z p = j)).card : ℝ)  ≤  (rOf n b j : ℝ) + 1 := by
            have := hcnt j (mem_range.1 hj)
            unfold cnt at this
            exact_mod_cast this
          refine h1.trans ?_
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = Real.log z * ∑ j ∈ range (Jof z), ((rOf n b j : ℝ) + 1) * (1 / 2 : ℝ) ^ j := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring
      _  ≤  Real.log z * s := by
          apply mul_le_mul_of_nonneg_left _ hlz
          exact (geom_bound _ n b).trans hs
  rw [Real.rpow_def_of_pos hz0, ← Real.exp_log hd0, hlog]
  exact Real.exp_le_exp.2 key

lemma Vinv_bound {κ K : ℝ} (hκ : 0  ≤  κ) (hK : 1  ≤  K) {z : ℝ} (hz : 2  ≤  z) {g : ℕ → ℝ}
    (hg : ∀ p ∈ primesLT z, 0  ≤  g p ∧ g p < 1)
    (hdim : ∀ w : ℝ, 2  ≤  w → w < z →
        ∏ p ∈ (primesLT z).filter (fun p : ℕ => w  ≤  (p : ℝ)), (1 - g p)⁻¹
           ≤  K * (Real.log z / Real.log w) ^ κ) (j : ℕ) :
    (Vp g (block (primesLT z) (blkOf z) j))⁻¹  ≤  K * ((2 : ℝ) ^ (j + 1)) ^ κ := by
  set B := block (primesLT z) (blkOf z) j with hBdef
  have hX1 : (1 : ℝ)  ≤  (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
  by_cases hne : B = ∅
  · rw [hne]; simp only [Vp, prod_empty, inv_one]
    exact one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hX1 hκ)
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hne
  have hpP : p ∈ primesLT z := (mem_filter.1 hp).1
  have hz0 : 0 < z := by linarith
  have hz2 : 2 < z := by
    have := (mem_primesLT' hpP)
    have h2 : (2 : ℝ)  ≤  p := by exact_mod_cast this.1.two_le
    linarith [this.2]
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hX0 : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  set w := max 2 (Real.exp (Real.log z / 2 ^ (j + 1))) with hw
  have hw2 : 2  ≤  w := le_max_left _ _
  have hwz : w < z := by
    refine max_lt hz2 ?_
    rw [← Real.exp_log hz0]
    apply Real.exp_lt_exp.2
    rw [Real.exp_log hz0]
    exact div_lt_self hlz (one_lt_pow₀ (by norm_num) (by omega))
  have hlw : Real.log z / 2 ^ (j + 1)  ≤  Real.log w := by
    have := Real.log_le_log (Real.exp_pos _) (le_max_right 2 (Real.exp (Real.log z / 2 ^ (j + 1))))
    rwa [Real.log_exp] at this
  have hlw0 : 0 < Real.log w := lt_of_lt_of_le (by positivity) hlw
  set W := (primesLT z).filter (fun p : ℕ => w  ≤  (p : ℝ)) with hWdef
  have hBW : B  ⊆  W := by
    intro q hq
    have hq' := mem_filter.1 hq
    rw [mem_filter]
    refine ⟨hq'.1, max_le ?_ ?_⟩
    · exact_mod_cast (mem_primesLT' hq'.1).1.two_le
    · have hq0 : (0 : ℝ) < q := by exact_mod_cast (mem_primesLT' hq'.1).1.pos
      rw [← Real.exp_log hq0]
      apply Real.exp_le_exp.2
      have := (blk_bounds hq'.1).2
      rw [hq'.2] at this
      rw [div_le_iff₀ hX0]; linarith
  have hgW : ∀ q ∈ W, 0 < 1 - g q := fun q hq => by
    have := hg q (mem_filter.1 hq).1; linarith
  have VWpos : 0 < Vp g W := prod_pos hgW
  have VW : Vp g W  ≤  Vp g B := by
    unfold Vp
    rw [← prod_sdiff hBW]
    apply mul_le_of_le_one_left
    · exact prod_nonneg fun q hq => (hgW q (hBW hq)).le
    · apply prod_le_one₀
      · exact fun q hq => (hgW q (mem_sdiff.1 hq).1).le
      · intro q hq
        have := hg q (mem_filter.1 (mem_sdiff.1 hq).1).1
        linarith
  have hratio : Real.log z / Real.log w  ≤  (2 : ℝ) ^ (j + 1) := by
    rw [div_le_iff₀ hlw0]
    rw [div_le_iff₀ hX0] at hlw
    linarith
  calc (Vp g B)⁻¹  ≤  (Vp g W)⁻¹ := inv_anti₀ VWpos VW
    _ = ∏ p ∈ W, (1 - g p)⁻¹ := by rw [Vp, prod_inv_distrib]
    _  ≤  K * (Real.log z / Real.log w) ^ κ := hdim w hw2 hwz
    _  ≤  K * ((2 : ℝ) ^ (j + 1)) ^ κ := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact Real.rpow_le_rpow (div_nonneg hlz.le hlw0.le) hratio hκ

lemma pow_identity (n c j : ℕ) :
    (1 / 2 : ℝ) ^ (2 * n + (c + 2) * (j + 1) + 1) * ((2 : ℝ) ^ (j + 1)) ^ c
      = 1 / 2 * (1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ (j + 1) := by
  have e1 : (1 / 2 : ℝ) ^ (2 * n + (c + 2) * (j + 1) + 1)
      = ((1 / 2 : ℝ) ^ 2) ^ n * ((((1 / 2 : ℝ) ^ (j + 1)) ^ c) * ((1 / 2 : ℝ) ^ 2) ^ (j + 1))
        * (1 / 2) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_succ]
    congr 1; ring
  have e2 : ((1 / 2 : ℝ) ^ (j + 1)) ^ c * ((2 : ℝ) ^ (j + 1)) ^ c = 1 := by
    rw [← mul_pow, ← mul_pow]; norm_num
  rw [e1]
  norm_num
  linear_combination ((1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ (j + 1) * (1 / 2)) * e2

lemma delta_bound {κ K : ℝ} (hK : 1  ≤  K) {b : ℕ} (hb : 3 * κ + 2  ≤  2 * (b : ℝ))
    (hb1 : 1  ≤  b) (n j : ℕ) {V E : ℝ} (hV : 0 < V)
    (hE : E  ≤  (1 / 2 : ℝ) ^ (rOf n b j + 1) * (V⁻¹) ^ 2)
    (hVinv : V⁻¹  ≤  K * ((2 : ℝ) ^ (j + 1)) ^ κ) :
    E / V  ≤  K ^ 3 / 2 * (1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ (j + 1) := by
  set X : ℝ := (2 : ℝ) ^ (j + 1) with hX
  have hX1 : 1  ≤  X := one_le_pow₀ (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c, 2 * b = c + 2 := ⟨2 * b - 2, by omega⟩
  have hY : (X ^ κ) ^ 3  ≤  X ^ c := by
    rw [← Real.rpow_mul_natCast (by linarith), ← Real.rpow_natCast X c]
    apply Real.rpow_le_rpow_of_exponent_le hX1
    have : (c : ℝ) = 2 * b - 2 := by
      have : ((2 * b : ℕ) : ℝ) = ((c + 2 : ℕ) : ℝ) := by rw [hc]
      push_cast at this; linarith
    push_cast; linarith
  have hVi0 : 0  ≤  V⁻¹ := (inv_pos.2 hV).le
  have hV3 : (V⁻¹) ^ 3  ≤  K ^ 3 * X ^ c := by
    calc (V⁻¹) ^ 3  ≤  (K * X ^ κ) ^ 3 := pow_le_pow_left₀ hVi0 hVinv 3
      _ = K ^ 3 * (X ^ κ) ^ 3 := by ring
      _  ≤  K ^ 3 * X ^ c := mul_le_mul_of_nonneg_left hY (by positivity)
  have hr : rOf n b j + 1 = 2 * n + (c + 2) * (j + 1) + 1 := by
    unfold rOf; rw [← hc]
  calc E / V = E * V⁻¹ := div_eq_mul_inv _ _
    _  ≤  (1 / 2 : ℝ) ^ (rOf n b j + 1) * (V⁻¹) ^ 2 * V⁻¹ := mul_le_mul_of_nonneg_right hE hVi0
    _ = (1 / 2 : ℝ) ^ (rOf n b j + 1) * (V⁻¹) ^ 3 := by ring
    _  ≤  (1 / 2 : ℝ) ^ (rOf n b j + 1) * (K ^ 3 * X ^ c) :=
        mul_le_mul_of_nonneg_left hV3 (by positivity)
    _ = K ^ 3 * ((1 / 2 : ℝ) ^ (2 * n + (c + 2) * (j + 1) + 1) * X ^ c) := by rw [hr]; ring
    _ = K ^ 3 / 2 * (1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ (j + 1) := by rw [hX, pow_identity]; ring

lemma subset_filter_dvd_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {D : Finset ℕ} (hD : D  ⊆  P)
    (m : ℕ) : D  ⊆  P.filter (· ∣ m) ↔ (∏ p ∈ D, p) ∣ m := by
  constructor
  · intro h
    exact Finset.prod_primes_dvd m (fun a ha => (hP a (hD ha)).prime)
      (fun a ha => (mem_filter.1 (h ha)).2)
  · intro h p hp
    exact mem_filter.2 ⟨hD hp, (dvd_prod_of_mem _ hp).trans h⟩

lemma coprime_iff_filter {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (m : ℕ) :
    Nat.Coprime m (∏ p ∈ P, p) ↔ P.filter (· ∣ m) = ∅ := by
  rw [Nat.coprime_prod_right_iff, filter_eq_empty_iff]
  refine forall₂_congr fun p hp => ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hP p hp)]

lemma swap_sum {ι : Type} (A : Finset ι) (f : ι → ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (lam : Finset ℕ → ℝ) :
    ∑ i ∈ A, ∑ D ∈ (P.filter (· ∣ f i)).powerset, lam D
      = ∑ D ∈ P.powerset, lam D * ((A.filter (fun i => (∏ p ∈ D, p) ∣ f i)).card : ℝ) := by
  have h1 : ∀ i ∈ A, ∑ D ∈ (P.filter (· ∣ f i)).powerset, lam D
      = ∑ D ∈ P.powerset, if (∏ p ∈ D, p) ∣ f i then lam D else 0 := by
    intro i _
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext D
    simp only [mem_powerset, mem_filter]
    constructor
    · intro h
      exact ⟨h.trans (filter_subset _ _),
        (subset_filter_dvd_iff hP (h.trans (filter_subset _ _)) _).1 h⟩
    · rintro ⟨h1, h2⟩
      exact (subset_filter_dvd_iff hP h1 _).2 h2
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [card_filter]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

noncomputable def remd {ι : Type} (A : Finset ι) (f : ι → ℕ) (g : ℕ → ℝ) (X : ℝ) (d : ℕ) : ℝ :=
  ((A.filter (fun i => d ∣ f i)).card : ℝ) - X * ∏ p ∈ d.primeFactors, g p

lemma Pz_ne_zero (z : ℝ) : Pz z ≠ 0 := by
  unfold Pz
  exact prod_ne_zero_iff.2 fun p hp => (mem_primesLT' hp).1.ne_zero

lemma err_bound {ι : Type} (A : Finset ι) (f : ι → ℕ) (g : ℕ → ℝ) (X : ℝ) (z s : ℝ)
    (lam : Finset ℕ → ℝ) (hlam : ∀ D, |lam D|  ≤  1)
    (hsupp : ∀ D  ⊆  primesLT z, lam D ≠ 0 → ((∏ p ∈ D, p : ℕ) : ℝ)  ≤  z ^ s) :
    |∑ D ∈ (primesLT z).powerset, lam D * remd A f g X (∏ p ∈ D, p)|
       ≤  ∑ d ∈ (Pz z).divisors.filter (fun d : ℕ => (d : ℝ)  ≤  z ^ s), |remd A f g X d| := by
  have hprimes : ∀ D ∈ (primesLT z).powerset, ∀ p ∈ D, p.Prime :=
    fun D hD p hp => (mem_primesLT' (mem_powerset.1 hD hp)).1
  calc |∑ D ∈ (primesLT z).powerset, lam D * remd A f g X (∏ p ∈ D, p)|
       ≤  ∑ D ∈ (primesLT z).powerset, |lam D * remd A f g X (∏ p ∈ D, p)| := abs_sum_le_sum_abs _ _
    _  ≤  ∑ D ∈ (primesLT z).powerset,
          if ((∏ p ∈ D, p : ℕ) : ℝ)  ≤  z ^ s then |remd A f g X (∏ p ∈ D, p)| else 0 := by
        refine sum_le_sum fun D hD => ?_
        split_ifs with h
        · rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hlam D)
        · have : lam D = 0 := by
            by_contra hne
            exact h (hsupp D (mem_powerset.1 hD) hne)
          simp [this]
    _ = ∑ D ∈ (primesLT z).powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ)  ≤  z ^ s),
          |remd A f g X (∏ p ∈ D, p)| := (sum_filter _ _).symm
    _ = ∑ d ∈ ((primesLT z).powerset.filter
          (fun D => ((∏ p ∈ D, p : ℕ) : ℝ)  ≤  z ^ s)).image (fun D => ∏ p ∈ D, p),
          |remd A f g X d| := by
        rw [sum_image]
        intro D1 h1 D2 h2 h
        have e1 := Nat.primeFactors_prod (hprimes D1 (mem_filter.1 h1).1)
        have e2 := Nat.primeFactors_prod (hprimes D2 (mem_filter.1 h2).1)
        simp only at h
        rw [← e1, ← e2, h]
    _  ≤  ∑ d ∈ (Pz z).divisors.filter (fun d : ℕ => (d : ℝ)  ≤  z ^ s), |remd A f g X d| := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          obtain ⟨D, hD, rfl⟩ := mem_image.1 hd
          have hD' := mem_filter.1 hD
          refine mem_filter.2 ⟨Nat.mem_divisors.2 ⟨?_, Pz_ne_zero z⟩, hD'.2⟩
          unfold Pz
          exact prod_dvd_prod_of_subset _ _ _ (mem_powerset.1 hD'.1)
        · intro _ _ _; exact abs_nonneg _

lemma card_eq_main_rem {ι : Type} (A : Finset ι) (f : ι → ℕ) (g : ℕ → ℝ) (X : ℝ)
    {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) :
    ((A.filter (fun i => (∏ p ∈ D, p) ∣ f i)).card : ℝ)
      = X * ∏ p ∈ D, g p + remd A f g X (∏ p ∈ D, p) := by
  unfold remd
  rw [Nat.primeFactors_prod hD]
  ring

lemma sieve_transfer {ι : Type} (A : Finset ι) (f : ι → ℕ) (g : ℕ → ℝ) (X : ℝ) (z s : ℝ)
    (blk : ℕ → ℕ) (J : ℕ) (r : ℕ → ℕ) (hP : ∀ p ∈ primesLT z, blk p < J) (hr : ∀ j, Even (r j))
    (hsupp : ∀ D  ⊆  primesLT z, (lamPlus blk J r D ≠ 0 ∨ lamMinus blk J r D ≠ 0) →
      ((∏ p ∈ D, p : ℕ) : ℝ)  ≤  z ^ s) :
    ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ)
         ≤  X * ∑ D ∈ (primesLT z).powerset, lamPlus blk J r D * ∏ p ∈ D, g p
          + ∑ d ∈ (Pz z).divisors.filter (fun d : ℕ => (d : ℝ)  ≤  z ^ s), |remd A f g X d| ∧
      X * ∑ D ∈ (primesLT z).powerset, lamMinus blk J r D * ∏ p ∈ D, g p
          - ∑ d ∈ (Pz z).divisors.filter (fun d : ℕ => (d : ℝ)  ≤  z ^ s), |remd A f g X d|
         ≤  ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ) := by
  set P := primesLT z with hPdef
  set R := ∑ d ∈ (Pz z).divisors.filter (fun d : ℕ => (d : ℝ)  ≤  z ^ s), |remd A f g X d|
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (mem_primesLT' hp).1
  have hS : ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ)
      = ∑ i ∈ A, (if P.filter (· ∣ f i) = ∅ then (1 : ℝ) else 0) := by
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    unfold Pz
    rw [← hPdef]
    simp only [coprime_iff_filter hprime]
  have hexp : ∀ lam : Finset ℕ → ℝ,
      ∑ i ∈ A, ∑ D ∈ (P.filter (· ∣ f i)).powerset, lam D
        = X * ∑ D ∈ P.powerset, lam D * ∏ p ∈ D, g p
          + ∑ D ∈ P.powerset, lam D * remd A f g X (∏ p ∈ D, p) := by
    intro lam
    rw [swap_sum A f hprime, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun D hD => ?_
    rw [card_eq_main_rem A f g X (fun p hp => hprime p (mem_powerset.1 hD hp))]
    ring
  have hsieve := fun i => lam_sieve P blk J r hP hr (P.filter (· ∣ f i)) (filter_subset _ _)
  constructor
  · have e := err_bound A f g X z s (lamPlus blk J r) (abs_lamPlus_le blk J r)
      (fun D hD h => hsupp D hD (Or.inl h))
    have h1 : ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ)
         ≤  ∑ i ∈ A, ∑ D ∈ (P.filter (· ∣ f i)).powerset, lamPlus blk J r D := by
      rw [hS]; exact sum_le_sum fun i _ => (hsieve i).2
    rw [hexp] at h1
    have := le_abs_self (∑ D ∈ P.powerset, lamPlus blk J r D * remd A f g X (∏ p ∈ D, p))
    linarith
  · have e := err_bound A f g X z s (lamMinus blk J r) (abs_lamMinus_le blk J r)
      (fun D hD h => hsupp D hD (Or.inr h))
    have h1 : ∑ i ∈ A, ∑ D ∈ (P.filter (· ∣ f i)).powerset, lamMinus blk J r D
         ≤  ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ) := by
      rw [hS]; exact sum_le_sum fun i _ => (hsieve i).1
    rw [hexp] at h1
    have := neg_abs_le (∑ D ∈ P.powerset, lamMinus blk J r D * remd A f g X (∏ p ∈ D, p))
    linarith

lemma main_terms {κ K : ℝ} (hκ : 0  ≤  κ) (hK : 1  ≤  K) {b : ℕ} (hb : 3 * κ + 2  ≤  2 * (b : ℝ))
    (hb1 : 1  ≤  b) {z : ℝ} (hz : 2  ≤  z) {g : ℕ → ℝ}
    (hg : ∀ p ∈ primesLT z, 0  ≤  g p ∧ g p < 1)
    (hdim : ∀ w : ℝ, 2  ≤  w → w < z →
        ∏ p ∈ (primesLT z).filter (fun p : ℕ => w  ≤  (p : ℝ)), (1 - g p)⁻¹
           ≤  K * (Real.log z / Real.log w) ^ κ)
    (n : ℕ) (hsmall : K ^ 3 * (1 / 4 : ℝ) ^ n  ≤  1) :
    ∑ D ∈ (primesLT z).powerset, lamPlus (blkOf z) (Jof z) (rOf n b) D * ∏ p ∈ D, g p
         ≤  (∏ p ∈ primesLT z, (1 - g p)) * (1 + K ^ 3 * (1 / 4 : ℝ) ^ n) ∧
      (∏ p ∈ primesLT z, (1 - g p)) * (1 - K ^ 3 * (1 / 4 : ℝ) ^ n)
         ≤  ∑ D ∈ (primesLT z).powerset, lamMinus (blkOf z) (Jof z) (rOf n b) D * ∏ p ∈ D, g p := by
  set P := primesLT z with hPdef
  have hP : ∀ p ∈ P, blkOf z p < Jof z := fun p hp => blk_lt_J hp
  have hgB : ∀ j, ∀ p ∈ block P (blkOf z) j, 0  ≤  g p ∧ g p < 1 :=
    fun j p hp => hg p (mem_filter.1 hp).1
  have hVpos : ∀ j, 0 < Vp g (block P (blkOf z) j) :=
    fun j => (esym_rankin g _ (hgB j) 0).1
  have hbon : ∀ j, Vp g (block P (blkOf z) j)  ≤  Utr g (block P (blkOf z) j) (rOf n b j) ∧
      Utr g (block P (blkOf z) j) (rOf n b j)
         ≤  Vp g (block P (blkOf z) j) + Esym g (block P (blkOf z) j) (rOf n b j + 1) :=
    fun j => bonferroni_weighted g _ (fun p hp => ⟨(hgB j p hp).1, (hgB j p hp).2.le⟩)
      (rOf n b j) (rOf_even n b j)
  have hDnn : ∀ j, 0  ≤  Esym g (block P (blkOf z) j) (rOf n b j + 1) := by
    intro j
    unfold Esym
    refine sum_nonneg fun D hD => prod_nonneg fun p hp => ?_
    exact (hgB j p ((mem_powersetCard.1 hD).1 hp)).1
  have hδ : ∀ j, Esym g (block P (blkOf z) j) (rOf n b j + 1) / Vp g (block P (blkOf z) j)
       ≤  K ^ 3 / 2 * (1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ (j + 1) :=
    fun j => delta_bound hK hb hb1 n j (hVpos j) (esym_rankin g _ (hgB j) _).2
      (Vinv_bound hκ hK hz hg hdim j)
  have hEsum : ∑ j ∈ range (Jof z),
      Esym g (block P (blkOf z) j) (rOf n b j + 1) / Vp g (block P (blkOf z) j)
         ≤  K ^ 3 / 2 * (1 / 4 : ℝ) ^ n := by
    calc _  ≤  ∑ j ∈ range (Jof z), K ^ 3 / 2 * (1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ (j + 1) :=
          sum_le_sum fun j _ => hδ j
      _ = K ^ 3 / 2 * (1 / 4 : ℝ) ^ n * ∑ j ∈ range (Jof z), (1 / 4 : ℝ) ^ (j + 1) := by
          rw [mul_sum]
      _  ≤  K ^ 3 / 2 * (1 / 4 : ℝ) ^ n * 1 :=
          mul_le_mul_of_nonneg_left (geom_quarter _) (by positivity)
      _ = K ^ 3 / 2 * (1 / 4 : ℝ) ^ n := mul_one _
  have hE : ∑ j ∈ range (Jof z),
      Esym g (block P (blkOf z) j) (rOf n b j + 1) / Vp g (block P (blkOf z) j)  ≤  1 / 2 := by
    linarith
  obtain ⟨h1, h2⟩ := perturb (range (Jof z)) (fun j => Vp g (block P (blkOf z) j))
    (fun j => Utr g (block P (blkOf z) j) (rOf n b j))
    (fun j => Esym g (block P (blkOf z) j) (rOf n b j + 1))
    (fun j _ => hVpos j) (fun j _ => hDnn j) (fun j _ => hbon j) hE
  have hprod : ∏ j ∈ range (Jof z), Vp g (block P (blkOf z) j) = ∏ p ∈ P, (1 - g p) := by
    unfold Vp block
    exact prod_fiberwise_of_maps_to (fun p hp => mem_range.2 (hP p hp)) _
  rw [hprod] at h1 h2
  have hVg0 : 0  ≤  ∏ p ∈ P, (1 - g p) :=
    prod_nonneg fun p hp => by have := hg p hp; linarith
  rw [sum_lamPlus_eq P _ _ _ hP g, sum_lamMinus_eq P _ _ _ hP (rOf_even n b) g]
  constructor
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ hVg0)
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hVg0) h2
    linarith

lemma quarter_exp (s : ℝ) :
    (1 / 4 : ℝ) ^ ⌊s / 8⌋₊  ≤  4 * Real.exp (-(Real.log 2 / 4 * s)) := by
  set n := ⌊s / 8⌋₊
  have hn : s / 8 < n + 1 := Nat.lt_floor_add_one _
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : (1 / 4 : ℝ) ^ n = Real.exp (n * -Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have e2 : 4 * Real.exp (-(Real.log 2 / 4 * s)) = Real.exp (Real.log 4 + -(Real.log 2 / 4 * s)) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
  rw [e1, e2, Real.exp_le_exp, hl4]
  nlinarith

lemma tendsto_eta (K : ℝ) :
    Tendsto (fun s => s * (8 * K ^ 3 * Real.exp (-(Real.log 2 / 4 * s)))) atTop (𝓝 0) := by
  set a := Real.log 2 / 4 with ha
  have ha0 : 0 < a := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); rw [ha]; positivity
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop ha0)
  have h2 := h.const_mul (8 * K ^ 3 / a)
  rw [mul_zero] at h2
  refine h2.congr fun s => ?_
  simp only [Function.comp, id, pow_one]
  field_simp

end Erdos971.FLC

namespace Erdos971

theorem fundamental_lemma_proved (κ K : ℝ) (hκ : 0 < κ) (hK : 1  ≤  K) :
  ∃ η : ℝ → ℝ, Tendsto (fun s => s * η s) atTop (𝓝 0) ∧ ∃ s₀ : ℝ, ∀ z s : ℝ, 2  ≤  z → s₀  ≤  s →
    ∀ {ι : Type} (A : Finset ι) (f : ι → ℕ) (g : ℕ → ℝ) (X : ℝ), 0  ≤  X →
      (∀ p ∈ primesLT z, 0  ≤  g p ∧ g p < 1) →
      (∀ w : ℝ, 2  ≤  w → w < z →
        ∏ p ∈ (primesLT z).filter (fun p : ℕ => w  ≤  (p : ℝ)), (1 - g p)⁻¹
           ≤  K * (Real.log z / Real.log w) ^ κ) →
      let S : ℝ := ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ)
      let Vg : ℝ := ∏ p ∈ primesLT z, (1 - g p)
      let R : ℝ := ∑ d ∈ (Pz z).divisors.filter (fun d : ℕ => (d : ℝ)  ≤  z ^ s),
        |((A.filter (fun i => d ∣ f i)).card : ℝ) - X * ∏ p ∈ d.primeFactors, g p|
      S  ≤  X * Vg * (1 + η s) + R ∧ X * Vg * (1 - η s) - R  ≤  S := by
  dsimp only
  set b : ℕ := ⌈(3 * κ + 2) / 2⌉₊ with hbdef
  have hb : 3 * κ + 2  ≤  2 * (b : ℝ) := by
    have := Nat.le_ceil ((3 * κ + 2) / 2); rw [← hbdef] at this; linarith
  have hb1 : 1  ≤  b := by
    have : (1 : ℝ) < b := by linarith
    exact_mod_cast this.le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun s => 8 * K ^ 3 * Real.exp (-(Real.log 2 / 4 * s)), FLC.tendsto_eta K,
    max (16 * (b : ℝ) + 4) (Real.log (8 * K ^ 3) / (Real.log 2 / 4)), ?_⟩
  intro z s hz hs ι A f g X hX hg hdim
  dsimp only
  have hs1 : 16 * (b : ℝ) + 4  ≤  s := le_of_max_le_left hs
  have hs2 : Real.log (8 * K ^ 3) / (Real.log 2 / 4)  ≤  s := le_of_max_le_right hs
  have hb0 : (0 : ℝ)  ≤  b := b.cast_nonneg
  have hs0 : 0  ≤  s := by linarith
  set n := ⌊s / 8⌋₊ with hn
  have hn8 : (n : ℝ)  ≤  s / 8 := Nat.floor_le (by linarith)
  have hlev : 4 * (n : ℝ) + 8 * b + 2  ≤  s := by linarith
  have hq : (1 / 4 : ℝ) ^ n  ≤  4 * Real.exp (-(Real.log 2 / 4 * s)) := FLC.quarter_exp s
  have hK3 : 1  ≤  K ^ 3 := one_le_pow₀ hK
  have hexp : Real.exp (-(Real.log 2 / 4 * s))  ≤  (8 * K ^ 3)⁻¹ := by
    have h1 : Real.log (8 * K ^ 3)  ≤  Real.log 2 / 4 * s := by
      rw [div_le_iff₀ (by positivity)] at hs2; linarith
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 8 * K ^ 3), ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  have hexp0 : 0  ≤  Real.exp (-(Real.log 2 / 4 * s)) := (Real.exp_pos _).le
  have hQ1 : K ^ 3 * (1 / 4 : ℝ) ^ n  ≤  K ^ 3 * (4 * Real.exp (-(Real.log 2 / 4 * s))) :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  have hsmall : K ^ 3 * (1 / 4 : ℝ) ^ n  ≤  1 := by
    have h2 : K ^ 3 * (4 * Real.exp (-(Real.log 2 / 4 * s)))  ≤  K ^ 3 * (4 * (8 * K ^ 3)⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : K ^ 3 * (4 * (8 * K ^ 3)⁻¹) = 1 / 2 := by field_simp; norm_num
    linarith
  have hη : K ^ 3 * (1 / 4 : ℝ) ^ n  ≤  8 * K ^ 3 * Real.exp (-(Real.log 2 / 4 * s)) := by
    have : 0  ≤  K ^ 3 * Real.exp (-(Real.log 2 / 4 * s)) := mul_nonneg (by linarith) hexp0
    linarith
  obtain ⟨hM1, hM2⟩ := FLC.main_terms hκ.le hK hb hb1 hz hg hdim n hsmall
  obtain ⟨hT1, hT2⟩ := FLC.sieve_transfer A f g X z s (FLC.blkOf z) (FLC.Jof z) (FLC.rOf n b)
    (fun p hp => FLC.blk_lt_J hp) (FLC.rOf_even n b)
    (fun D hD h => FLC.level_bound hz hlev hD (fun j hj => FL.cnt_le_of_lam_ne _ _ _ D h j hj))
  have hR : ∑ d ∈ (Pz z).divisors.filter (fun d : ℕ => (d : ℝ)  ≤  z ^ s),
        |FLC.remd A f g X d|
      = ∑ d ∈ (Pz z).divisors.filter (fun d : ℕ => (d : ℝ)  ≤  z ^ s),
        |((A.filter (fun i => d ∣ f i)).card : ℝ) - X * ∏ p ∈ d.primeFactors, g p| := rfl
  rw [hR] at hT1 hT2
  have hVg0 : 0  ≤  ∏ p ∈ primesLT z, (1 - g p) :=
    prod_nonneg fun p hp => by have := hg p hp; linarith
  have hXV : 0  ≤  X * ∏ p ∈ primesLT z, (1 - g p) := mul_nonneg hX hVg0
  have hA1 := mul_le_mul_of_nonneg_left hM1 hX
  have hA2 := mul_le_mul_of_nonneg_left hM2 hX
  have hB := mul_le_mul_of_nonneg_left hη hXV
  constructor
  · nlinarith
  · nlinarith

alias fundamental_lemma := fundamental_lemma_proved

end Erdos971
end

section
open Finset

namespace Erdos971

theorem abel_identity (g u : ℕ → ℝ) (N : ℕ) (hN : 1  ≤  N) :
    (∑ k ∈ Icc 2 N, g k * u k) =
      g (N + 1) * (∑ k ∈ Icc 2 N, u k) +
        ∑ n ∈ Icc 2 N, (g n - g (n + 1)) * (∑ k ∈ Icc 2 n, u k) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have h2 : 2  ≤  N + 1 := by omega
    rw [Finset.sum_Icc_succ_top h2, Finset.sum_Icc_succ_top h2, Finset.sum_Icc_succ_top h2, ih,
      Finset.sum_Icc_succ_top h2]
    ring

theorem abel_telescope (g : ℕ → ℝ) (N : ℕ) (hN : 1  ≤  N) :
    (∑ n ∈ Icc 2 N, (g n - g (n + 1))) = g 2 - g (N + 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have h2 : 2  ≤  N + 1 := by omega
    rw [Finset.sum_Icc_succ_top h2, ih]
    ring

theorem abel_bound (g u : ℕ → ℝ) (N : ℕ) (hN : 1  ≤  N) (B : ℝ)
    (hg0 : ∀ n, 2  ≤  n → 0  ≤  g n) (hganti : ∀ n, 2  ≤  n → g (n + 1)  ≤  g n)
    (hB : ∀ n, 2  ≤  n → n  ≤  N → |∑ k ∈ Icc 2 n, u k|  ≤  B) (hB0 : 0  ≤  B) :
    |∑ k ∈ Icc 2 N, g k * u k|  ≤  B * g 2 := by
  rw [abel_identity g u N hN]
  have h1 : |g (N + 1) * (∑ k ∈ Icc 2 N, u k)|  ≤  g (N + 1) * B := by
    rw [abs_mul, abs_of_nonneg (hg0 _ (by omega))]
    rcases Nat.lt_or_ge N 2 with h | h
    · have : Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty, abs_zero]
      exact mul_le_mul_of_nonneg_left hB0 (hg0 _ (by omega))
    · exact mul_le_mul_of_nonneg_left (hB N h le_rfl) (hg0 _ (by omega))
  have h2 : |∑ n ∈ Icc 2 N, (g n - g (n + 1)) * (∑ k ∈ Icc 2 n, u k)|  ≤ 
      ∑ n ∈ Icc 2 N, (g n - g (n + 1)) * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn' := Finset.mem_Icc.mp hn
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hganti n hn'.1))]
    exact mul_le_mul_of_nonneg_left (hB n hn'.1 hn'.2) (sub_nonneg.mpr (hganti n hn'.1))
  rw [← Finset.sum_mul, abel_telescope g N hN] at h2
  calc _  ≤  |g (N + 1) * (∑ k ∈ Icc 2 N, u k)| +
        |∑ n ∈ Icc 2 N, (g n - g (n + 1)) * (∑ k ∈ Icc 2 n, u k)| := abs_add_le _ _
    _  ≤  g (N + 1) * B + (g 2 - g (N + 1)) * B := add_le_add h1 h2
    _ = B * g 2 := by ring

theorem nonprime_mangoldt_le (n : ℕ) (hn : 1  ≤  n) :
    (∑ k ∈ Icc 2 n, if ¬ k.Prime then ArithmeticFunction.vonMangoldt k else 0)  ≤ 
      2 * Real.sqrt n * Real.log n := by
  have h1 : (∑ k ∈ Icc 2 n, if ¬ k.Prime then ArithmeticFunction.vonMangoldt k else 0) =
      ∑ k ∈ Ioc 0 n, if ¬ k.Prime then ArithmeticFunction.vonMangoldt k else 0 := by
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Ioc]
      omega
    · intro k hk hk'
      rw [Finset.mem_Ioc] at hk
      rw [Finset.mem_Icc] at hk'
      have : k = 1 := by omega
      subst this
      simp
  have h2 := Chebyshev.psi_sub_theta_eq_sum_not_prime (n : ℝ)
  rw [Nat.floor_natCast, Finset.sum_filter] at h2
  rw [h1, ← h2]
  exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

theorem class_bound (N r c : ℕ) (hN : 1  ≤  N) (hr : 1  ≤  r) (Er E1 : ℝ) (hEr0 : 0  ≤  Er)
    (hE10 : 0  ≤  E1)
    (hEr : ∀ n  ≤  N, |(∑ k ∈ Icc 2 n, if k % r = c then ArithmeticFunction.vonMangoldt k else 0) -
      (n : ℝ) / (r.totient : ℝ)|  ≤  Er)
    (hE1 : ∀ n  ≤  N, |(∑ k ∈ Icc 2 n, ArithmeticFunction.vonMangoldt k) - (n : ℝ)|  ≤  E1) :
    |(∑ k ∈ Icc 2 N, if (k.Prime ∧ k % r = c) then (1 : ℝ) else 0) -
        (∑ k ∈ Icc 2 N, if k.Prime then (1 : ℝ) else 0) / (r.totient : ℝ)|  ≤ 
      (Er + E1 / (r.totient : ℝ) + 2 * Real.sqrt N * Real.log N) * (Real.log 2)⁻¹ := by
  have hφ : (1 : ℝ)  ≤  (r.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ0 : (0 : ℝ) < (r.totient : ℝ) := by linarith
  set u : ℕ → ℝ := fun k => (if (k.Prime ∧ k % r = c) then Real.log k else 0) -
    (if k.Prime then Real.log k else 0) / (r.totient : ℝ) with hu
  set g : ℕ → ℝ := fun k => (Real.log k)⁻¹ with hg
  have hlogpos : ∀ k : ℕ, 2  ≤  k → 0 < Real.log (k : ℝ) := by
    intro k hk
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hrew : (∑ k ∈ Icc 2 N, if (k.Prime ∧ k % r = c) then (1 : ℝ) else 0) -
        (∑ k ∈ Icc 2 N, if k.Prime then (1 : ℝ) else 0) / (r.totient : ℝ) =
      ∑ k ∈ Icc 2 N, g k * u k := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 := (Finset.mem_Icc.mp hk).1
    have hl := (hlogpos k hk2).ne'
    simp only [hu, hg]
    by_cases h1 : k.Prime <;> by_cases h2 : k % r = c <;> simp [h1, h2] <;> field_simp
  rw [hrew]
  have hB0 : 0  ≤  Er + E1 / (r.totient : ℝ) + 2 * Real.sqrt N * Real.log N := by
    have : 0  ≤  Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    positivity
  refine abel_bound g u N hN _ ?_ ?_ ?_ hB0
  · intro n hn
    exact inv_nonneg.mpr (hlogpos n hn).le
  · intro n hn
    simp only [hg]
    have h1 := hlogpos n hn
    have h2 : Real.log (n : ℝ)  ≤  Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by push_cast; linarith)
    exact inv_anti₀ h1 h2
  · intro n hn2 hnN

    set psiC := ∑ k ∈ Icc 2 n, if k % r = c then ArithmeticFunction.vonMangoldt k else 0
    set psi1 := ∑ k ∈ Icc 2 n, ArithmeticFunction.vonMangoldt k
    set ppC := ∑ k ∈ Icc 2 n,
      if (¬ k.Prime ∧ k % r = c) then ArithmeticFunction.vonMangoldt k else 0
    set pp := ∑ k ∈ Icc 2 n, if ¬ k.Prime then ArithmeticFunction.vonMangoldt k else 0
    have hsum : (∑ k ∈ Icc 2 n, u k) =
        (psiC - ppC) - (psi1 - pp) / (r.totient : ℝ) := by
      simp only [hu, psiC, ppC, psi1, pp]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : k.Prime <;> by_cases h2 : k % r = c <;>
        simp [h1, h2, ArithmeticFunction.vonMangoldt_apply_prime]
    have hppC0 : 0  ≤  ppC := Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    have hppCle : ppC  ≤  pp := Finset.sum_le_sum fun k _ => by
      by_cases h1 : k.Prime <;> by_cases h2 : k % r = c <;>
        simp [h1, h2, ArithmeticFunction.vonMangoldt_nonneg]
    have hpp0 : 0  ≤  pp := hppC0.trans hppCle
    have hn1 : 1  ≤  n := by omega
    have hpple : pp  ≤  2 * Real.sqrt N * Real.log N := by
      refine (nonprime_mangoldt_le n hn1).trans ?_
      have hnN' : (n : ℝ)  ≤  (N : ℝ) := by exact_mod_cast hnN
      have h1 : Real.sqrt n  ≤  Real.sqrt N := Real.sqrt_le_sqrt hnN'
      have h2 : Real.log (n : ℝ)  ≤  Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hnN'
      have h3 : 0  ≤  Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have h4 : 0  ≤  Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hA := hEr n hnN
    have hB := hE1 n hnN
    have hppdiv : pp / (r.totient : ℝ)  ≤  pp := div_le_self hpp0 hφ
    have hppdiv0 : 0  ≤  pp / (r.totient : ℝ) := div_nonneg hpp0 hφ0.le
    have hBdiv : |(psi1 - (n : ℝ)) / (r.totient : ℝ)|  ≤  E1 / (r.totient : ℝ) := by
      rw [abs_div, abs_of_pos hφ0]
      exact div_le_div_of_nonneg_right hB hφ0.le
    rw [hsum]
    have he : (psiC - ppC) - (psi1 - pp) / (r.totient : ℝ) =
        (psiC - (n : ℝ) / (r.totient : ℝ)) - (psi1 - (n : ℝ)) / (r.totient : ℝ) +
          (pp / (r.totient : ℝ) - ppC) := by
      field_simp
      ring
    rw [he]
    have h3 : |pp / (r.totient : ℝ) - ppC|  ≤  2 * Real.sqrt N * Real.log N := by
      rw [abs_le]
      constructor <;> linarith
    calc _  ≤  |(psiC - (n : ℝ) / (r.totient : ℝ)) - (psi1 - (n : ℝ)) / (r.totient : ℝ)| +
          |pp / (r.totient : ℝ) - ppC| := abs_add_le _ _
      _  ≤  (|psiC - (n : ℝ) / (r.totient : ℝ)| + |(psi1 - (n : ℝ)) / (r.totient : ℝ)|) +
          |pp / (r.totient : ℝ) - ppC| := by
        gcongr
        exact abs_sub _ _
      _  ≤  _ := by linarith

end Erdos971
end

section
namespace Erdos971
section

open OAI.LargePrimeGaps Filter
open scoped Classical

noncomputable def gridProgressionError (h J q : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 (J+1), (endpointError (↑(j*h : ℕ) : ℝ) q : ℝ)) +
    (h : ℝ) / q.totient

theorem gridProgressionError_nonneg (h J q : ℕ) : 0  ≤  gridProgressionError h J q := by
  unfold gridProgressionError
  positivity

private theorem mangoldt_prefix_mono {a b : ℕ} (h : a  ≤  b) (q c : ℕ) :
    residuePrefix ArithmeticFunction.vonMangoldt a q c  ≤  residuePrefix ArithmeticFunction.vonMangoldt b q c := by
  unfold residuePrefix residueSlice
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.filter_subset_filter
    exact Finset.Ioc_subset_Ioc_right h
  · exact fun i _ _ => ArithmeticFunction.vonMangoldt_nonneg

private theorem endpointError_zero (q : ℕ) : endpointError 0 q = 0 := by
  classical
  unfold endpointError
  apply le_antisymm _ (by positivity)
  apply Finset.sup_le
  intro c hc
  by_cases h : c.Coprime q <;> simp [h, residuePrefix, residueSlice]

theorem mangoldt_prefix_le_grid {X h J q c : ℕ} (hh : 0 < h) (hX : X  ≤  J*h)
    (hc : c < q) (hcop : c.Coprime q) {y : ℕ} (hy : y  ≤  X) :
    |residuePrefix ArithmeticFunction.vonMangoldt y q c - (y : ℝ) / q.totient|  ≤ 
      gridProgressionError h J q := by
  let j := y / h
  have hj : j  ≤  J := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self y h).trans (hy.trans hX)) hh
  let E := ∑ i ∈ Finset.Icc 1 (J+1), (endpointError (↑(i*h : ℕ) : ℝ) q : ℝ)
  have hE (i : ℕ) (hi : i  ≤  J+1) : (endpointError (↑(i*h : ℕ) : ℝ) q : ℝ)  ≤  E := by
    rcases Nat.eq_zero_or_pos i with rfl | hip
    · simp only [Nat.zero_mul, Nat.cast_zero, endpointError_zero, NNReal.coe_zero]
      exact Finset.sum_nonneg (fun _ _ => NNReal.coe_nonneg _)
    · exact Finset.single_le_sum (fun k _ => NNReal.coe_nonneg (endpointError (k*h:ℕ) q))
        (Finset.mem_Icc.mpr ⟨hip,hi⟩)
  have hlo : j*h  ≤  y := Nat.div_mul_le_self y h
  have hup : y < (j+1)*h := by simpa only [mul_comm h, j] using Nat.lt_mul_div_succ y hh
  have hpre₀ := mangoldt_prefix_mono hlo q c
  have hpre₁ := mangoldt_prefix_mono hup.le q c
  have h₀ := (endpointClassError_le (j*h) hc hcop).trans (hE j (by omega))
  have h₁ := (endpointClassError_le ((j+1)*h) hc hcop).trans (hE (j+1) (by omega))
  have hq₀ : 0  ≤  (q.totient : ℝ) := Nat.cast_nonneg _
  have hlen : (((j+1)*h : ℕ) : ℝ) / q.totient =
      ((j*h : ℕ) : ℝ) / q.totient + (h : ℝ) / q.totient := by
    rw [Nat.succ_mul, Nat.cast_add, add_div]
  have hyleft : ((j*h : ℕ) : ℝ) / q.totient  ≤  (y : ℝ) / q.totient :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo) hq₀
  have hyright : (y : ℝ) / q.totient  ≤  (((j+1)*h : ℕ) : ℝ) / q.totient :=
    div_le_div_of_nonneg_right (by exact_mod_cast hup.le) hq₀
  change |_ - _|  ≤  E + (h : ℝ) / q.totient
  exact abs_le.mpr ⟨by linarith only [hpre₀, (abs_le.mp h₀).1, hyright, hlen],
    by linarith only [hpre₁, (abs_le.mp h₁).2, hyleft, hlen]⟩

theorem grid_sum_le (h J Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, gridProgressionError h J q)  ≤ 
      (∑ j ∈ Finset.Icc 1 (J+1), ∑ q ∈ Finset.Icc 1 Q,
        (endpointError (↑(j*h : ℕ) : ℝ) q : ℝ)) + h * (harmonic Q : ℝ)^2 := by
  simp only [gridProgressionError, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply add_le_add le_rfl
  simpa only [Finset.mul_sum, mul_one_div] using
    mul_le_mul_of_nonneg_left (sum_totient_reciprocal_le Q) (Nat.cast_nonneg h)

theorem maximal_bv_three_eighths (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∃ E : ℕ → ℝ,
      (∀ q, 0  ≤  E q) ∧
      (∀ y  ≤  X, ∀ q c : ℕ, c < q → c.Coprime q →
        |residuePrefix ArithmeticFunction.vonMangoldt y q c - (y : ℝ) / q.totient|  ≤  E q) ∧
      (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3/8 : ℝ)⌋₊, E q) * (Real.log X) ^ A  ≤  C * X := by
  let s := A + 2
  let t := s + s
  have ht : (0 : ℝ) < t := by dsimp [t,s]; positivity
  obtain ⟨M,hM,he⟩ := roughFifthBVSubHalf (2/5) (t : ℝ) (by norm_num) ht
  obtain ⟨x₀,h₀⟩ := Filter.eventually_atTop.mp he
  let C := 6 * M * (2 : ℝ) ^ t
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨3*C + 8, by positivity, ?_⟩
  have hxlim := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLlim := Real.tendsto_log_atTop.comp hxlim
  have hbig := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 15/16)).comp hxlim).eventually_ge_atTop x₀
  have hroom := hxlim.eventually (eventually_log_rpow_le_rpow (s:ℝ) (by norm_num : (0:ℝ) < 1/16))
  filter_upwards [hLlim.eventually_ge_atTop 1, hxlim.eventually_ge_atTop 2, hbig, hroom]
    with X hL₁ hx₂ hx₀ hlpow
  let x := (X : ℝ)
  let L := Real.log x
  let Q := ⌊x ^ (3/8 : ℝ)⌋₊
  let H := ⌈x / L^s⌉₊
  let J := ⌈L^s⌉₊
  change 1  ≤  L at hL₁
  change 2  ≤  x at hx₂
  change x₀  ≤  x ^ (15/16 : ℝ) at hx₀
  change (Real.log x) ^ (s : ℝ)  ≤  x ^ (1/16 : ℝ) at hlpow
  rw [Real.rpow_natCast] at hlpow
  have hx₁ : 1  ≤  x := by linarith
  have hx : 0 < x := by linarith
  have hL := zero_lt_one.trans_le hL₁
  have hLs := pow_pos hL s
  have hLs₁ := one_le_pow₀ hL₁ (n := s)
  have hLsX : L^s  ≤  x := hlpow.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁ (show (1/16:ℝ)  ≤  1 by norm_num))
  have hHlo : x / L^s  ≤  H := Nat.le_ceil _
  have hJlo : L^s  ≤  J := Nat.le_ceil _
  have hHhi : (H:ℝ)  ≤  2*(x / L^s) := by
    have h₁ := Nat.ceil_lt_add_one (div_nonneg hx.le hLs.le)
    change (H:ℝ) < x / L^s + 1 at h₁
    linarith only [h₁, (one_le_div hLs).mpr hLsX]
  have hJhi : (↑(J+1:ℕ):ℝ)  ≤  3*L^s := by
    have h₁ := Nat.ceil_lt_add_one hLs.le
    change (J:ℝ) < L^s + 1 at h₁
    push_cast
    linarith only [h₁,hLs₁]
  have hHpos' : (0:ℝ) < H := (div_pos hx hLs).trans_le hHlo
  have hHpos : 0 < H := by exact_mod_cast hHpos'
  have hcover : X  ≤  J*H := by
    have h' := mul_le_mul hJlo hHlo (div_nonneg hx.le hLs.le) (Nat.cast_nonneg J)
    have hcancel : L^s * (x/L^s) = x := by field_simp
    rw [hcancel] at h'
    apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Nat.cast_mul] using h'
  have hyfloor : x ^ (15/16 : ℝ)  ≤  H := by
    apply le_trans _ hHlo
    apply (le_div_iff₀ hLs).mpr
    calc
      _  ≤  x ^ (15/16:ℝ) * x ^ (1/16:ℝ) := mul_le_mul_of_nonneg_left hlpow (by positivity)
      _ = x := by rw [← Real.rpow_add hx]; norm_num
  let I := Finset.Icc 1 (J+1)
  have hrow (j : ℕ) (hj : j ∈ I) :
      (∑ q ∈ Finset.Icc 1 Q, (endpointError (↑(j*H:ℕ):ℝ) q : ℝ))  ≤  C*x / L^t := by
    let y := ((j*H : ℕ) : ℝ)
    obtain ⟨hj₁,hjJ⟩ := Finset.mem_Icc.mp hj
    have hyH : (H : ℝ)  ≤  y := by
      dsimp only [y]
      exact_mod_cast (Nat.le_mul_of_pos_left H hj₁)
    have hybig := hyfloor.trans hyH
    have hypos := hHpos'.trans_le hyH
    have hyX : y  ≤  6*x := calc
      _  ≤  (3*L^s)*(2*(x/L^s)) := by
        dsimp only [y]
        rw [Nat.cast_mul]
        exact mul_le_mul ((by exact_mod_cast hjJ : (j:ℝ)  ≤  ↑(J+1:ℕ)).trans hJhi) hHhi
          hHpos'.le (by positivity)
      _ = _ := by field_simp; ring
    have hlog : L/2  ≤  Real.log y := by
      have hxlog := Real.log_le_log (Real.rpow_pos_of_pos hx _) hybig
      rw [Real.log_rpow hx] at hxlog
      change (15/16)*L  ≤  Real.log y at hxlog
      linarith only [hxlog,hL]
    have hqmax : Q  ≤  ⌊y ^ (2/5:ℝ)⌋₊ := by
      apply Nat.floor_mono
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hybig (by norm_num : (0:ℝ)  ≤  2/5)
      rwa [← Real.rpow_mul hx.le, show (15/16:ℝ)*(2/5)=3/8 by norm_num] at h
    have hy := h₀ y (hx₀.trans hybig)
    have hlogpos : 0 < Real.log y := (half_pos hL).trans_le hlog
    change (∑ q ∈ Finset.Icc 1 Q, (endpointError y q : ℝ))  ≤  _
    calc
      _  ≤  ∑ q ∈ Finset.Icc 1 ⌊y^(2/5:ℝ)⌋₊, (endpointError y q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hqmax)
          (fun _ _ _ => NNReal.coe_nonneg _)
      _  ≤  M*y * (Real.log y)^(-(t:ℝ)) := hy
      _ = M*y / (Real.log y)^t := by rw [Real.rpow_neg hlogpos.le, Real.rpow_natCast, div_eq_mul_inv]
      _  ≤  (M*(6*x)) / (L/2)^t := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hyX hM.le) (pow_pos (half_pos hL) _) (pow_le_pow_left₀ (half_pos hL).le hlog _)
      _ = C*x / L^t := by dsimp only [C]; rw [div_pow, div_div_eq_mul_div]; ring
  have hQle : Q  ≤  X := by
    have hq := Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num : (3/8:ℝ)  ≤  1)
    rw [Real.rpow_one] at hq
    apply (Nat.cast_le (α := ℝ)).mp
    exact (Nat.floor_le (Real.rpow_nonneg hx.le (3/8:ℝ))).trans hq
  have hhar : (harmonic Q : ℝ)  ≤  2*L := harmonic_le_twice_log hQle hL₁
  have hhar₀ : 0  ≤  (harmonic Q : ℝ) := by
    rcases eq_or_ne Q 0 with h | h
    · simp [h]
    · exact_mod_cast (harmonic_pos h).le
  have hsum :
      (∑ q ∈ Finset.Icc 1 Q, gridProgressionError H J q)  ≤  (3*C+8)*x / L^A := by
    apply (grid_sum_le H J Q).trans
    have hendpoint := Finset.sum_le_sum hrow
    change (∑ j ∈ I, ∑ q ∈ Finset.Icc 1 Q, (endpointError (↑(j*H:ℕ):ℝ) q : ℝ))  ≤ 
      ∑ _j ∈ I, C*x/L^t at hendpoint
    have hI : I.card = J+1 := by simp [I,Nat.card_Icc]
    rw [Finset.sum_const, nsmul_eq_mul,hI] at hendpoint
    apply (add_le_add (hendpoint.trans (mul_le_mul_of_nonneg_right hJhi (by positivity)))
      (mul_le_mul hHhi (pow_le_pow_left₀ hhar₀ hhar 2) (sq_nonneg _) (by positivity))).trans
    have hlarge : L^A  ≤  L^s := pow_le_pow_right₀ hL₁ (by dsimp [s]; omega)
    calc
      _ = 3*C*x / L^s + 8*x / L^A := by
        dsimp only [t,s]
        simp only [pow_add]
        field_simp
        ring
      _  ≤  3*C*x / L^A + 8*x / L^A := by
        apply add_le_add _ le_rfl
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hL _) hlarge
      _ = _ := by ring
  refine ⟨gridProgressionError H J, gridProgressionError_nonneg H J, ?_, ?_⟩
  · intro y hy q c hc hcop
    exact mangoldt_prefix_le_grid hHpos hcover hc hcop hy
  · exact (le_div_iff₀ (pow_pos hL A)).mp hsum

end
end Erdos971
end

section
open Real Finset Filter Topology Asymptotics

namespace Erdos971

theorem pnt :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) := by
  have hne : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
    have hx1 : 1 < x := lt_trans (by
      have := Real.add_one_le_exp (1:ℝ); linarith) hx
    exact div_ne_zero (by linarith) (Real.log_pos hx1).ne'
  have h := (isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_primeCounting
  refine h.congr (fun x => ?_)
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div]

theorem li_eq (y : ℝ) (hy : 2  ≤  y) :
    Li y = y / Real.log y - 2 / Real.log 2 + ∫ t in (2 : ℝ)..y, 1 / Real.log t ^ 2 := by
  have hlogpos : ∀ t ∈ Set.uIcc (2 : ℝ) y, 0 < Real.log t := by
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    exact Real.log_pos (by linarith [ht.1])
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) y,
      HasDerivAt (fun t : ℝ => t / Real.log t) (1 / Real.log t - 1 / Real.log t ^ 2) t := by
    intro t ht
    have hl := hlogpos t ht
    have ht0 : t ≠ 0 := by
      rw [Set.uIcc_of_le hy] at ht
      linarith [ht.1]
    have h := (hasDerivAt_id t).div (Real.hasDerivAt_log ht0) hl.ne'
    have he : (1 * Real.log t - id t * t⁻¹) / Real.log t ^ 2 =
        1 / Real.log t - 1 / Real.log t ^ 2 := by
      simp only [id]
      field_simp
    rw [he] at h
    exact h
  have hc1 : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc (2 : ℝ) y) := by
    refine ContinuousOn.div continuousOn_const ?_ (fun t ht => (hlogpos t ht).ne')
    refine Real.continuousOn_log.mono ?_
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [ht.1]
  have hc2 : ContinuousOn (fun t : ℝ => 1 / Real.log t ^ 2) (Set.uIcc (2 : ℝ) y) := by
    have := hc1.pow 2
    refine this.congr (fun t _ => ?_)
    simp only [Pi.pow_apply, one_div, inv_pow]
  have hi1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 y :=
    hc1.intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) MeasureTheory.volume 2 y :=
    hc2.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2] at hFTC
  unfold Li
  linarith

theorem li_asymp :
    Tendsto (fun y : ℝ => Li y * Real.log y / y) atTop (𝓝 1) := by
  have hO := Chebyshev.integral_one_div_log_sq_isBigO
  have ho : (fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) =o[atTop]
      (fun x : ℝ => x / Real.log x) := by
    refine hO.trans_isLittleO ?_
    refine (isLittleO_iff_tendsto' (by simp)).mpr ?_
    refine Tendsto.congr' (f₁ := fun x => (Real.log x)⁻¹) ?_
      Real.tendsto_log_atTop.inv_tendsto_atTop
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    have hx0 : x ≠ 0 := by linarith
    field_simp
  have h1 : Tendsto (fun x : ℝ => (∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) / (x / Real.log x))
      atTop (𝓝 0) := ho.tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => (2 / Real.log 2) * (Real.log x / x)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h' : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      refine h.congr (fun x => ?_)
      simp
    simpa using h'.const_mul (2 / Real.log 2)
  have h3 : Tendsto (fun x : ℝ => 1 - (2 / Real.log 2) * (Real.log x / x) +
      (∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) / (x / Real.log x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub h2).add h1
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [li_eq x hx]
  have hl : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hx0 : x ≠ 0 := by linarith
  field_simp

theorem log_rpow_le_small' (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1  ≤  x → Real.log x ^ A  ≤  K * x ^ ((3:ℝ)/20) := by
  set ε : ℝ := 3 / (20 * A) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨1 / ε ^ A, by positivity, fun x hx => ?_⟩
  have hl0 : 0  ≤  Real.log x := Real.log_nonneg hx
  have h1 : Real.log x  ≤  x ^ ε / ε := Real.log_le_rpow_div (by linarith) hε0
  calc Real.log x ^ A  ≤  (x ^ ε / ε) ^ A := Real.rpow_le_rpow hl0 h1 hA.le
    _ = 1 / ε ^ A * x ^ ((3:ℝ)/20) := by
      rw [Real.div_rpow (by positivity) hε0.le, ← Real.rpow_mul (by linarith)]
      have : ε * A = 3 / 20 := by rw [hε]; field_simp
      rw [this]; ring

theorem piAP_le' (y : ℝ) (r b : ℕ) (hy : 0  ≤  y) : (piAP y r b : ℝ)  ≤  y + 1 := by
  unfold piAP
  have h1 : ((Finset.range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ b [MOD r])).card
       ≤  ⌊y⌋₊ + 1 := by
    simpa using Finset.card_filter_le (Finset.range (⌊y⌋₊ + 1)) (fun p => p.Prime ∧ p ≡ b [MOD r])
  have h2 : ((⌊y⌋₊ : ℕ) : ℝ)  ≤  y := Nat.floor_le hy
  have : ((((Finset.range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ b [MOD r])).card : ℕ) : ℝ)
       ≤  ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at this
  linarith

theorem term_le_trivial' (y : ℝ) (hy : 0  ≤  y) (r b : ℕ) (hr : 1  ≤  r) :
    |(piAP y r b : ℝ) - (Nat.primeCounting ⌊y⌋₊ : ℝ) / (r.totient : ℝ)|  ≤  2 * (y + 1) := by
  have h1 := piAP_le' y r b hy
  have ht : (1 : ℝ)  ≤  (r.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hpi : (Nat.primeCounting ⌊y⌋₊ : ℝ)  ≤  y + 1 := by
    have : Nat.primeCounting ⌊y⌋₊  ≤  ⌊y⌋₊ + 1 := by
      unfold Nat.primeCounting Nat.primeCounting'
      exact Nat.count_le (p := Nat.Prime) (n := ⌊y⌋₊ + 1)
    have h2 : ((⌊y⌋₊ : ℕ) : ℝ)  ≤  y := Nat.floor_le hy
    have : (Nat.primeCounting ⌊y⌋₊ : ℝ)  ≤  ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hpi0 : (0:ℝ)  ≤  Nat.primeCounting ⌊y⌋₊ := by positivity
  have hq : (Nat.primeCounting ⌊y⌋₊ : ℝ) / (r.totient : ℝ)  ≤  y + 1 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hq0 : 0  ≤  (Nat.primeCounting ⌊y⌋₊ : ℝ) / (r.totient : ℝ) := by positivity
  have hp0 : (0:ℝ)  ≤  piAP y r b := by positivity
  rw [abs_le]; constructor <;> linarith

theorem piAP_eq_sum (y : ℝ) (r b : ℕ) :
    (piAP y r b : ℝ) =
      ∑ k ∈ Icc 2 ⌊y⌋₊, if (k.Prime ∧ k % r = b % r) then (1 : ℝ) else 0 := by
  unfold piAP
  rw [Finset.card_filter]
  push_cast
  symm
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k hk hk'
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc] at hk'
    have hk2 : k < 2 := by omega
    have hnp : ¬ k.Prime := fun h => by have := h.two_le; omega
    simp [hnp]

theorem primeCounting_eq_sum (N : ℕ) :
    (Nat.primeCounting N : ℝ) = ∑ k ∈ Icc 2 N, if k.Prime then (1 : ℝ) else 0 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range, Finset.card_filter]
  push_cast
  symm
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k hk hk'
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc] at hk'
    have hk2 : k < 2 := by omega
    have hnp : ¬ k.Prime := fun h => by have := h.two_le; omega
    simp [hnp]

theorem residuePrefix_eq_sum (n q c : ℕ) :
    OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt n q c =
      ∑ k ∈ Icc 2 n, if k % q = c then ArithmeticFunction.vonMangoldt k else 0 := by
  unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
  rw [Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_Ioc]
    omega
  · intro k hk hk'
    rw [Finset.mem_Ioc] at hk
    rw [Finset.mem_Icc] at hk'
    have : k = 1 := by omega
    subst this
    simp

set_option maxHeartbeats 1600000 in

theorem bv_pi_large (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0  ≤  C ∧ ∃ x₁ : ℝ, 2  ≤  x₁ ∧ ∀ x : ℝ, x₁  ≤  x → ∀ y : ℝ, 2  ≤  y → y  ≤  x → ∀ b : ℕ → ℕ,
      (∀ r, Nat.Coprime (b r) r) →
      ∑ r ∈ Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 4)⌋₊,
          |(piAP y r (b r) : ℝ) - (Nat.primeCounting ⌊y⌋₊ : ℝ) / (r.totient : ℝ)|
         ≤  C * x / (Real.log x) ^ A := by
  set a : ℕ := ⌈A⌉₊ + 2 with ha
  obtain ⟨C0, hC0, hev⟩ := maximal_bv_three_eighths a
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨K, hK0, hK⟩ := log_rpow_le_small' (A + 1) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(5 * C0 * 2 ^ ⌈A⌉₊ + 2 * K) / Real.log 2, by positivity,
    max (max ((X0 : ℝ) + 1) 8) (Real.exp 2), ?_, ?_⟩
  · exact le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _))
  intro x hx y hy hyx b hb
  have hx8 : (8 : ℝ)  ≤  x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxX0 : (X0 : ℝ) + 1  ≤  x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 2  ≤  x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1  ≤  x := by linarith
  set L := Real.log x with hL
  have hL2 : 2  ≤  L := by
    have := Real.log_le_log (Real.exp_pos 2) hxe
    rwa [Real.log_exp] at this
  have hL0 : 0 < L := by linarith
  set X : ℕ := ⌊x⌋₊ with hX
  have hXle : (X : ℝ)  ≤  x := Nat.floor_le hx0.le
  have hXgt : x - 1 < (X : ℝ) := Nat.sub_one_lt_floor x
  have hXX0 : X0  ≤  X := by
    have : (X0 : ℝ) < (X : ℝ) := by linarith
    exact_mod_cast this.le

  have hcube : (2 : ℝ)  ≤  x ^ ((1 : ℝ) / 3) := by
    have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h8]
    exact Real.rpow_le_rpow (by norm_num) hx8 (by norm_num)
  have hsplit : x ^ ((2 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have h23pos : 0 < x ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
  have h23 : x ^ ((2 : ℝ) / 3)  ≤  (X : ℝ) := by
    have h1 : 2 * x ^ ((2 : ℝ) / 3)  ≤  x := by nlinarith
    linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le h23pos h23
  set LX := Real.log (X : ℝ) with hLX
  have hLXlow : 2 / 3 * L  ≤  LX := by
    have := Real.log_le_log h23pos h23
    rwa [Real.log_rpow hx0] at this
  have hLXhigh : LX  ≤  L := Real.log_le_log hXpos hXle
  have hLX1 : 1  ≤  LX := by linarith
  have hLX0 : 0 < LX := by linarith
  obtain ⟨E, hE0, hE, hEsum⟩ := hX0 X hXX0
  set Q := ⌊x ^ ((1 : ℝ) / 4)⌋₊ with hQ
  set Q' := ⌊(X : ℝ) ^ ((3 : ℝ) / 8)⌋₊ with hQ'
  have hQQ' : Q  ≤  Q' := by
    apply Nat.floor_mono
    have h := Real.rpow_le_rpow h23pos.le h23 (by norm_num : (0 : ℝ)  ≤  3 / 8)
    rwa [← Real.rpow_mul hx0.le, show ((2 : ℝ) / 3) * (3 / 8) = 1 / 4 by norm_num] at h
  have hQx : (Q : ℝ)  ≤  x ^ ((1 : ℝ) / 4) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hQX : Q  ≤  X := by
    apply Nat.floor_mono
    calc x ^ ((1 : ℝ) / 4)  ≤  x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  set S := ∑ q ∈ Finset.Icc 1 Q', E q with hS
  have hS0 : 0  ≤  S := Finset.sum_nonneg fun q _ => hE0 q
  set N : ℕ := ⌊y⌋₊ with hN
  have hN2 : 2  ≤  N := Nat.le_floor (by exact_mod_cast hy)
  have hNX : N  ≤  X := Nat.floor_mono hyx
  have hNx : (N : ℝ)  ≤  x := le_trans (Nat.floor_le (by linarith)) hyx
  have hE1S : E 1  ≤  S := by
    by_cases h1 : 1  ≤  Q'
    · exact Finset.single_le_sum (fun q _ => hE0 q) (Finset.mem_Icc.mpr ⟨le_rfl, h1⟩)
    · exfalso
      apply h1
      apply Nat.le_floor
      have : (1 : ℝ)  ≤  (X : ℝ) := by linarith
      simpa using Real.one_le_rpow this (by norm_num : (0 : ℝ)  ≤  3 / 8)
  set W := 2 * Real.sqrt N * Real.log N with hW
  have hlogN : 0  ≤  Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1  ≤  N))
  have hW0 : 0  ≤  W := by positivity

  have hper : ∀ r ∈ Finset.Icc 1 Q,
      |(piAP y r (b r) : ℝ) - (Nat.primeCounting ⌊y⌋₊ : ℝ) / (r.totient : ℝ)|  ≤ 
        (E r + E 1 * ((1 : ℝ) / (r.totient : ℝ)) + W) * (Real.log 2)⁻¹ := by
    intro r hr
    have hr1 : 1  ≤  r := (Finset.mem_Icc.mp hr).1
    have hclt : b r % r < r := Nat.mod_lt _ (by omega)
    have hccop : Nat.Coprime (b r % r) r := by
      have h0 : Nat.gcd (b r % r) r = 1 := by
        rw [← Nat.gcd_rec, Nat.gcd_comm]
        exact hb r
      exact h0
    rw [piAP_eq_sum, primeCounting_eq_sum, mul_one_div]
    refine class_bound N r (b r % r) (by omega) hr1 (E r) (E 1) (hE0 r) (hE0 1) ?_ ?_
    · intro n hn
      have := hE n (hn.trans hNX) r (b r % r) hclt hccop
      rwa [residuePrefix_eq_sum] at this
    · intro n hn
      have := hE n (hn.trans hNX) 1 0 (by norm_num) (by simp)
      rw [residuePrefix_eq_sum] at this
      simpa [Nat.mod_one] using this
  have hsum := Finset.sum_le_sum hper
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have hEQ : ∑ r ∈ Finset.Icc 1 Q, E r  ≤  S :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hQQ') (fun q _ _ => hE0 q)
  have hhar : (harmonic Q : ℝ)  ≤  2 * LX := OAI.LargePrimeGaps.harmonic_le_twice_log hQX hLX1
  have hhar0 : 0  ≤  (harmonic Q : ℝ) := by
    rcases eq_or_ne Q 0 with h | h
    · simp [h]
    · exact_mod_cast (harmonic_pos h).le
  have hphi : ∑ r ∈ Finset.Icc 1 Q, (1 : ℝ) / (r.totient : ℝ)  ≤  (2 * LX) ^ 2 :=
    (OAI.LargePrimeGaps.sum_totient_reciprocal_le Q).trans (pow_le_pow_left₀ hhar0 hhar 2)

  have hSle : S * LX ^ a  ≤  C0 * X := hEsum
  have hLXa : LX ^ a = LX ^ ⌈A⌉₊ * LX ^ 2 := by rw [ha, pow_add]
  have hpow0 : 0 < LX ^ ⌈A⌉₊ := pow_pos hLX0 _
  have hS1 : S * (1 + (2 * LX) ^ 2)  ≤  5 * C0 * x / LX ^ ⌈A⌉₊ := by
    rw [le_div_iff₀ hpow0]
    have h1 : 1 + (2 * LX) ^ 2  ≤  5 * LX ^ 2 := by nlinarith
    calc S * (1 + (2 * LX) ^ 2) * LX ^ ⌈A⌉₊  ≤  S * (5 * LX ^ 2) * LX ^ ⌈A⌉₊ := by gcongr
      _ = 5 * (S * LX ^ a) := by rw [hLXa]; ring
      _  ≤  5 * (C0 * X) := by gcongr
      _  ≤  5 * C0 * x := by nlinarith

  have hLA0 : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hLXA : L ^ A  ≤  2 ^ ⌈A⌉₊ * LX ^ ⌈A⌉₊ := by
    have h1 : L ^ A  ≤  L ^ (⌈A⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil A)
    rw [Real.rpow_natCast] at h1
    have h2 : L  ≤  2 * LX := by linarith
    calc L ^ A  ≤  L ^ ⌈A⌉₊ := h1
      _  ≤  (2 * LX) ^ ⌈A⌉₊ := pow_le_pow_left₀ hL0.le h2 _
      _ = 2 ^ ⌈A⌉₊ * LX ^ ⌈A⌉₊ := mul_pow _ _ _
  have hS2 : S * (1 + (2 * LX) ^ 2)  ≤  5 * C0 * 2 ^ ⌈A⌉₊ * x / L ^ A := by
    refine hS1.trans ?_
    rw [div_le_div_iff₀ hpow0 hLA0]
    have h5 : 0  ≤  5 * C0 * x := by positivity
    calc 5 * C0 * x * L ^ A  ≤  5 * C0 * x * (2 ^ ⌈A⌉₊ * LX ^ ⌈A⌉₊) :=
          mul_le_mul_of_nonneg_left hLXA h5
      _ = 5 * C0 * 2 ^ ⌈A⌉₊ * x * LX ^ ⌈A⌉₊ := by ring

  have hWle : (Q : ℝ) * W  ≤  2 * K * x / L ^ A := by
    rw [le_div_iff₀ hLA0]
    have hsq : Real.sqrt (N : ℝ)  ≤  x ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hNx (by norm_num)
    have hlN : Real.log (N : ℝ)  ≤  L :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hNx
    have hK' := hK x hx1
    have hLL : L * L ^ A = L ^ (A + 1) := by
      rw [Real.rpow_add hL0, Real.rpow_one]; ring
    have hq0 : 0  ≤  x ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hx0.le _
    have hs0 : 0  ≤  x ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hx0.le _
    have hWb : W  ≤  2 * x ^ ((1 : ℝ) / 2) * L := by
      rw [hW]
      have := mul_le_mul hsq hlN hlogN hs0
      nlinarith
    have hprod : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 20)  ≤  x := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      calc x ^ ((1 : ℝ) / 4 + 1 / 2 + 3 / 20)  ≤  x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    calc (Q : ℝ) * W * L ^ A  ≤  x ^ ((1 : ℝ) / 4) * (2 * x ^ ((1 : ℝ) / 2) * L) * L ^ A := by
          gcongr
      _ = 2 * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2)) * L ^ (A + 1) := by rw [← hLL]; ring
      _  ≤  2 * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2)) * (K * x ^ ((3 : ℝ) / 20)) := by
          gcongr
      _ = 2 * K * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 20)) := by ring
      _  ≤  2 * K * x := by gcongr
  have hE1phi : E 1 * ∑ r ∈ Finset.Icc 1 Q, (1 : ℝ) / (r.totient : ℝ)  ≤  S * (2 * LX) ^ 2 :=
    mul_le_mul hE1S hphi (Finset.sum_nonneg fun r _ => by positivity) hS0
  have htotal : (∑ r ∈ Finset.Icc 1 Q, E r) +
      E 1 * ∑ r ∈ Finset.Icc 1 Q, (1 : ℝ) / (r.totient : ℝ) + (Q : ℝ) * W  ≤ 
      (5 * C0 * 2 ^ ⌈A⌉₊ + 2 * K) * x / L ^ A := by
    have : (5 * C0 * 2 ^ ⌈A⌉₊ + 2 * K) * x / L ^ A =
        5 * C0 * 2 ^ ⌈A⌉₊ * x / L ^ A + 2 * K * x / L ^ A := by ring
    rw [this]
    have : S + S * (2 * LX) ^ 2 = S * (1 + (2 * LX) ^ 2) := by ring
    linarith
  calc _  ≤  ((5 * C0 * 2 ^ ⌈A⌉₊ + 2 * K) * x / L ^ A) * (Real.log 2)⁻¹ :=
        mul_le_mul_of_nonneg_right htotal (inv_nonneg.mpr hlog2.le)
    _ = (5 * C0 * 2 ^ ⌈A⌉₊ + 2 * K) / Real.log 2 * x / L ^ A := by
        field_simp

theorem bv_pi (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, 2  ≤  x → ∀ y : ℝ, 2  ≤  y → y  ≤  x → ∀ b : ℕ → ℕ,
      (∀ r, Nat.Coprime (b r) r) →
      ∑ r ∈ Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 4)⌋₊,
          |(piAP y r (b r) : ℝ) - (Nat.primeCounting ⌊y⌋₊ : ℝ) / (r.totient : ℝ)|
         ≤  C * x / (Real.log x) ^ A := by
  obtain ⟨C1, hC1, x₁, hx₁, hbig⟩ := bv_pi_large A hA
  have hlx₁ : 0 < Real.log x₁ := Real.log_pos (by linarith)
  set K0 : ℝ := 2 * x₁ * (x₁ + 1) with hK0
  set C2 : ℝ := K0 * (Real.log x₁) ^ A / 2 with hC2
  have hC20 : 0  ≤  C2 := by
    have : 0  ≤  (Real.log x₁) ^ A := Real.rpow_nonneg hlx₁.le _
    rw [hC2, hK0]
    positivity
  refine ⟨max C1 C2, fun x hx y hy hyx b hb => ?_⟩
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hLA0 : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hL0 A
  rcases le_or_gt x₁ x with h | h
  · refine (hbig x h y hy hyx b hb).trans ?_
    apply div_le_div_of_nonneg_right _ hLA0.le
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le
  · have hterm : ∀ r ∈ Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 4)⌋₊,
        |(piAP y r (b r) : ℝ) - (Nat.primeCounting ⌊y⌋₊ : ℝ) / (r.totient : ℝ)|  ≤  2 * (x + 1) := by
      intro r hr
      refine (term_le_trivial' y (by linarith) r (b r) (Finset.mem_Icc.mp hr).1).trans ?_
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    have hQ : ((⌊x ^ ((1 : ℝ) / 4)⌋₊ : ℕ) : ℝ)  ≤  x := by
      refine (Nat.floor_le (Real.rpow_nonneg hx0.le _)).trans ?_
      calc x ^ ((1 : ℝ) / 4)  ≤  x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = x := Real.rpow_one x
    have h1 : ((⌊x ^ ((1 : ℝ) / 4)⌋₊ : ℕ) : ℝ) * (2 * (x + 1))  ≤  K0 := by
      rw [hK0]
      have : (0 : ℝ)  ≤  ((⌊x ^ ((1 : ℝ) / 4)⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : (Real.log x) ^ A  ≤  (Real.log x₁) ^ A :=
      Real.rpow_le_rpow hL0.le (Real.log_le_log hx0 h.le) hA.le
    have h3 : K0  ≤  C2 * x / (Real.log x) ^ A := by
      rw [le_div_iff₀ hLA0, hC2]
      have hK00 : 0  ≤  K0 := by rw [hK0]; positivity
      have : K0 * (Real.log x) ^ A  ≤  K0 * (Real.log x₁) ^ A :=
        mul_le_mul_of_nonneg_left h2 hK00
      nlinarith [Real.rpow_nonneg hlx₁.le A]
    refine h1.trans (h3.trans ?_)
    apply div_le_div_of_nonneg_right _ hLA0.le
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hx0.le

open ErdosStraus.PrimeEstimates.Mertens ErdosStraus.PrimeEstimates in
theorem sum_inv_mul_pred_le (n : ℕ) (hn : 1  ≤  n) :
    (∑ k ∈ Icc 2 n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) = 1 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h2 : 2  ≤  n + 1 := by omega
    rw [Finset.sum_Icc_succ_top h2, ih]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [show ((n : ℝ) + 1 - 1) = n by ring]
    field_simp
    ring

open ErdosStraus.PrimeEstimates.Mertens ErdosStraus.PrimeEstimates in
theorem primeProduct_bounds (n : ℕ) :
    Real.exp (-(primeReciprocalSum n) - 1)  ≤  ∏ p ∈ primesUpTo n, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ primesUpTo n, (1 - 1 / (p : ℝ))  ≤  Real.exp (-(primeReciprocalSum n)) := by
  have hp2 : ∀ p ∈ primesUpTo n, (2 : ℝ)  ≤  (p : ℝ) := by
    intro p hp
    exact_mod_cast (mem_primesUpTo.mp hp).1.two_le
  constructor
  ·
    have h1 : ∀ p ∈ primesUpTo n, Real.exp (-(1 / ((p : ℝ) - 1)))  ≤  1 - 1 / (p : ℝ) := by
      intro p hp
      have hp' := hp2 p hp
      have hpos : 0 < (p : ℝ) - 1 := by linarith
      have h := Real.add_one_le_exp (1 / ((p : ℝ) - 1))
      rw [Real.exp_neg]
      have he : 0 < Real.exp (1 / ((p : ℝ) - 1)) := Real.exp_pos _
      rw [inv_le_comm₀ he (by
        have : 1 / (p : ℝ)  ≤  1 / 2 := by
          apply one_div_le_one_div_of_le (by norm_num) hp'
        linarith)]
      refine le_trans (le_of_eq ?_) h
      field_simp
      ring
    have h2 : Real.exp (∑ p ∈ primesUpTo n, -(1 / ((p : ℝ) - 1)))  ≤ 
        ∏ p ∈ primesUpTo n, (1 - 1 / (p : ℝ)) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) h1
    refine le_trans (Real.exp_le_exp.mpr ?_) h2
    have h3 : ∑ p ∈ primesUpTo n, (1 / ((p : ℝ) - 1)) =
        primeReciprocalSum n + ∑ p ∈ primesUpTo n, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      unfold primeReciprocalSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := hp2 p hp
      have hpos : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    have h4 : ∑ p ∈ primesUpTo n, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))  ≤  1 := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        have : primesUpTo 0 = ∅ := by
          ext p
          simp only [mem_primesUpTo, Finset.notMem_empty, iff_false, not_and]
          intro hp hle
          have := hp.two_le
          omega
        rw [this, Finset.sum_empty]
        norm_num
      · have hsub : primesUpTo n  ⊆  Icc 2 n := by
          intro p hp
          have := mem_primesUpTo.mp hp
          exact Finset.mem_Icc.mpr ⟨this.1.two_le, this.2⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) (fun k hk _ => by
            have hk2 : (2 : ℝ)  ≤  (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
            positivity)
        rw [sum_inv_mul_pred_le n hpos] at hle
        have : 0  ≤  1 / (n : ℝ) := by positivity
        linarith
    rw [Finset.sum_neg_distrib, h3]
    linarith
  ·
    have h1 : ∀ p ∈ primesUpTo n, 1 - 1 / (p : ℝ)  ≤  Real.exp (-(1 / (p : ℝ))) := by
      intro p _
      have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      linarith
    have h0 : ∀ p ∈ primesUpTo n, 0  ≤  1 - 1 / (p : ℝ) := by
      intro p hp
      have hp' := hp2 p hp
      have : 1 / (p : ℝ)  ≤  1 / 2 := one_div_le_one_div_of_le (by norm_num) hp'
      linarith
    have h2 := Finset.prod_le_prod₀ h0 h1
    rw [← Real.exp_sum, Finset.sum_neg_distrib] at h2
    exact h2

open ErdosStraus.PrimeEstimates.Mertens ErdosStraus.PrimeEstimates in
theorem mertens_product :
    ∃ c C : ℝ, 0 < c ∧ ∀ z : ℝ, 2  ≤  z → c / Real.log z  ≤  V z ∧ V z  ≤  C / Real.log z := by
  obtain ⟨C0, hC0, hM⟩ := mertensSecond
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B := mertensSecondConstant with hB
  refine ⟨Real.exp (-B - C0 / Real.log 2 - 1),
    max (2 * Real.exp (-B + C0 / Real.log 2)) (Real.log 4), Real.exp_pos _, fun z hz => ?_⟩
  have hz0 : 0 < z := by linarith
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hfac0 : ∀ p : ℕ, p.Prime → 0  ≤  1 - 1 / (p : ℝ) := by
    intro p hp
    have hp' : (2 : ℝ)  ≤  (p : ℝ) := by exact_mod_cast hp.two_le
    have : 1 / (p : ℝ)  ≤  1 / 2 := one_div_le_one_div_of_le (by norm_num) hp'
    linarith
  have hfac1 : ∀ p : ℕ, 1 - 1 / (p : ℝ)  ≤  1 := by
    intro p
    have : 0  ≤  1 / (p : ℝ) := by positivity
    linarith
  constructor
  ·
    have hsub : primesLT z  ⊆  primesUpTo ⌊z⌋₊ := by
      intro p hp
      simp only [primesLT, Finset.mem_filter, Finset.mem_range] at hp
      exact mem_primesUpTo.mpr ⟨hp.2.1, Nat.le_floor hp.2.2.le⟩
    have h1 : ∏ p ∈ primesUpTo ⌊z⌋₊, (1 - 1 / (p : ℝ))  ≤  V z := by
      unfold V
      exact Finset.prod_le_prod_of_subset_of_le_one₀ hsub
        (fun p hp => hfac0 p (mem_primesUpTo.mp hp).1) (fun p _ _ => hfac1 p)
    refine le_trans ?_ h1
    refine le_trans ?_ (primeProduct_bounds ⌊z⌋₊).1
    have hm := (abs_le.mp (hM z hz)).2
    have hC0z : C0 / Real.log z  ≤  C0 / Real.log 2 :=
      div_le_div_of_nonneg_left hC0.le hlog2 (Real.log_le_log (by norm_num) hz)
    have hexp : Real.exp (-B - C0 / Real.log 2 - 1) / Real.log z =
        Real.exp (-(Real.log (Real.log z) + B + C0 / Real.log 2) - 1) := by
      rw [show -(Real.log (Real.log z) + B + C0 / Real.log 2) - 1 =
        (-B - C0 / Real.log 2 - 1) + -(Real.log (Real.log z)) by ring, Real.exp_add,
        Real.exp_neg, Real.exp_log hlz, div_eq_mul_inv]
    rw [hexp]
    apply Real.exp_le_exp.mpr
    linarith
  ·
    rcases lt_or_ge z 4 with h4 | h4
    · have hV1 : V z  ≤  1 := by
        unfold V
        apply Finset.prod_le_one₀
        · intro p hp
          simp only [primesLT, Finset.mem_filter] at hp
          exact hfac0 p hp.2.1
        · intro p _; exact hfac1 p
      refine hV1.trans ?_
      rw [le_div_iff₀ hlz, one_mul]
      exact (Real.log_le_log hz0 h4.le).trans (le_max_right _ _)
    · have hz2 : (2 : ℝ)  ≤  z / 2 := by linarith
      have hsub : primesUpTo ⌊z / 2⌋₊  ⊆  primesLT z := by
        intro p hp
        have hp' := mem_primesUpTo.mp hp
        have hle : (p : ℝ)  ≤  z / 2 := (Nat.le_floor_iff (by linarith)).mp hp'.2
        have hlt : (p : ℝ) < z := by linarith
        simp only [primesLT, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_ceil.mpr hlt, hp'.1, hlt⟩
      have h1 : V z  ≤  ∏ p ∈ primesUpTo ⌊z / 2⌋₊, (1 - 1 / (p : ℝ)) := by
        unfold V
        refine Finset.prod_le_prod_of_subset_of_le_one₀ hsub (fun p hp => ?_) (fun p _ _ => hfac1 p)
        simp only [primesLT, Finset.mem_filter] at hp
        exact hfac0 p hp.2.1
      refine h1.trans ((primeProduct_bounds ⌊z / 2⌋₊).2.trans ?_)
      have hm := (abs_le.mp (hM (z / 2) hz2)).1
      have hlz2 : 0 < Real.log (z / 2) := Real.log_pos (by linarith)
      have hC0z : C0 / Real.log (z / 2)  ≤  C0 / Real.log 2 :=
        div_le_div_of_nonneg_left hC0.le hlog2 (Real.log_le_log (by norm_num) hz2)
      have hhalf : Real.log z / 2  ≤  Real.log (z / 2) := by
        rw [Real.log_div hz0.ne' (by norm_num)]
        have h44 : Real.log 4  ≤  Real.log z := Real.log_le_log (by norm_num) h4
        have h4' : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith
      have hstep : Real.exp (-(primeReciprocalSum ⌊z / 2⌋₊))  ≤ 
          Real.exp (-B + C0 / Real.log 2) / Real.log (z / 2) := by
        have : Real.exp (-B + C0 / Real.log 2) / Real.log (z / 2) =
            Real.exp ((-B + C0 / Real.log 2) + -(Real.log (Real.log (z / 2)))) := by
          rw [Real.exp_add (-B + C0 / Real.log 2), Real.exp_neg (Real.log (Real.log (z / 2))),
            Real.exp_log hlz2, div_eq_mul_inv]
        rw [this]
        apply Real.exp_le_exp.mpr
        linarith
      refine hstep.trans ?_
      have hE : 0 < Real.exp (-B + C0 / Real.log 2) := Real.exp_pos _
      calc Real.exp (-B + C0 / Real.log 2) / Real.log (z / 2)
           ≤  Real.exp (-B + C0 / Real.log 2) / (Real.log z / 2) :=
            div_le_div_of_nonneg_left hE.le (by linarith) hhalf
        _ = 2 * Real.exp (-B + C0 / Real.log 2) / Real.log z := by
            field_simp
        _  ≤  _ := by
            apply div_le_div_of_nonneg_right (le_max_left _ _) hlz.le

end Erdos971
end

section
open Real Finset Filter Topology

namespace Erdos971

noncomputable def xq (q : ℕ) : ℝ := (q.totient : ℝ) * Real.log q

noncomputable def zq (q u : ℕ) : ℝ := xq q ^ ((1 : ℝ) / u)

noncomputable def Kq (q : ℕ) : ℕ := ⌊xq q / q⌋₊

def reduced (q : ℕ) : Finset ℕ := (range q).filter (fun a => Nat.Coprime a q)

noncomputable def Nc (q u a : ℕ) : ℕ :=
  ((Icc 1 ⌊xq q⌋₊).filter (fun p : ℕ => p.Prime ∧ zq q u < (p : ℝ) ∧ p ≡ a [MOD q])).card

noncomputable def Wc (q u a : ℕ) : ℕ :=
  ((Icc 1 ⌊xq q⌋₊).filter (fun n : ℕ => Nat.Coprime n (Pz (zq q u)) ∧ n ≡ a [MOD q])).card

noncomputable def Aq (q u : ℕ) : ℝ := xq q * V (zq q u) / q.totient

noncomputable def avg (q : ℕ) (F : ℕ → ℝ) : ℝ := (∑ a ∈ reduced q, F a) / q.totient

noncomputable def gpair (t p : ℕ) : ℝ := if p ∣ t then 0 else 1 / ((p : ℝ) - 1)

noncomputable def S2 (z : ℝ) (t : ℕ) : ℝ :=
  ∏ p ∈ primesLT z, (1 - gpair t p) / (1 - 1 / (p : ℝ))

def nu3 (h k p : ℕ) : ℕ := ({0, h % p, k % p} : Finset ℕ).card

noncomputable def S3 (z : ℝ) (h k : ℕ) : ℝ :=
  ∏ p ∈ primesLT z, (1 - (nu3 h k p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ 3

noncomputable def Qz (q : ℕ) (z : ℝ) : ℝ :=
  ∏ p ∈ (primesLT z).filter (· ∣ q), (p : ℝ) / ((p : ℝ) - 1)

end Erdos971
end

section
open Real Finset Filter Topology

namespace Erdos971

lemma totient_real (q : ℕ) :
    (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  simpa [Rat.cast_prod, one_div] using h

lemma pow_card_le {q : ℕ} (hq : q ≠ 0) {w : ℝ} (hw : 0  ≤  w) (T : Finset ℕ)
    (hT : T  ⊆  q.primeFactors) (hwT : ∀ p ∈ T, w  ≤  p) : w ^ T.card  ≤  q := by
  have h1 : (∏ p ∈ T, p) ∣ q :=
    (Finset.prod_dvd_prod_of_subset T q.primeFactors (fun p => p) hT).trans
      (Nat.prod_primeFactors_dvd q)
  have h2 : (∏ p ∈ T, p)  ≤  q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) h1
  calc w ^ T.card = ∏ _p ∈ T, w := by simp
    _  ≤  ∏ p ∈ T, (p : ℝ) := Finset.prod_le_prod₀ (fun _ _ => hw) hwT
    _ = ((∏ p ∈ T, p : ℕ) : ℝ) := by push_cast; rfl
    _  ≤  q := by exact_mod_cast h2

lemma card_mul_log_le {q : ℕ} (hq : q ≠ 0) {w : ℝ} (hw : 0 < w) (T : Finset ℕ)
    (hT : T  ⊆  q.primeFactors) (hwT : ∀ p ∈ T, w  ≤  p) :
    (T.card : ℝ) * Real.log w  ≤  Real.log q := by
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos hw _) (pow_card_le hq hw.le T hT hwT)

lemma prod_large_ge {q : ℕ} (hq : q ≠ 0) {w : ℝ} (hw : 1 < w) (T : Finset ℕ)
    (hT : T  ⊆  q.primeFactors) (hwT : ∀ p ∈ T, w  ≤  p) :
    1 - Real.log q / (w * Real.log w)  ≤  ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
  have hlw : 0 < Real.log w := Real.log_pos hw
  have hw0 : 0 < w := by linarith
  have hc := card_mul_log_le hq hw0 T hT hwT
  have h1w : 1 / w < 1 := (div_lt_one hw0).2 hw
  have h1w0 : 0 < 1 / w := by positivity
  have hB := one_add_mul_le_pow (a := -(1 / w)) (by linarith) T.card
  have hcard : (T.card : ℝ)  ≤  Real.log q / Real.log w := (le_div_iff₀ hlw).2 hc
  have hcard' : (T.card : ℝ) / w  ≤  Real.log q / (w * Real.log w) := by
    calc (T.card : ℝ) / w  ≤  (Real.log q / Real.log w) / w :=
          div_le_div_of_nonneg_right hcard hw0.le
      _ = Real.log q / (w * Real.log w) := by rw [div_div, mul_comm]
  calc 1 - Real.log q / (w * Real.log w)  ≤  1 + (T.card : ℝ) * (-(1 / w)) := by
        have : (T.card : ℝ) * (-(1 / w)) = -((T.card : ℝ) / w) := by ring
        rw [this]; linarith
    _  ≤  (1 + -(1 / w)) ^ T.card := hB
    _ = ∏ _p ∈ T, (1 - 1 / w) := by simp [sub_eq_add_neg]
    _  ≤  ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
        apply Finset.prod_le_prod₀
        · intro _ _; linarith
        · intro p hp
          have := one_div_le_one_div_of_le hw0 (hwT p hp)
          linarith

lemma mem_primesLT {z : ℝ} {p : ℕ} : p ∈ primesLT z ↔ p.Prime ∧ (p : ℝ) < z := by
  unfold primesLT
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2⟩; exact ⟨Nat.lt_ceil.2 h2, h1, h2⟩

theorem S1 : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
    (q : ℝ)  ≤  C * Real.log (Real.log q) * q.totient := by
  obtain ⟨c, C0, hc, hM⟩ := mertens_product
  refine ⟨2 / c, by positivity, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (Real.exp (Real.exp 2))] with q hq
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) hq
  have hqn : q ≠ 0 := by exact_mod_cast hq0.ne'
  set L := Real.log q with hL
  have hL2 : Real.exp 2  ≤  L := (Real.le_log_iff_exp_le hq0).2 hq
  have hlogL : 2  ≤  Real.log L :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hL2)).2 hL2
  have hLgt : 2  ≤  L := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hL2
  set P := q.primeFactors with hP
  have hsplit := (Finset.prod_filter_mul_prod_filter_not P (fun p : ℕ => (p : ℝ) < L)
    (fun p => 1 - 1 / (p : ℝ)))
  have hS : c / Real.log L  ≤  ∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) < L), (1 - 1 / (p : ℝ)) := by
    refine le_trans (hM L hLgt).1 ?_
    unfold V
    apply Finset.prod_le_prod_of_subset_of_le_one₀
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact mem_primesLT.2 ⟨Nat.prime_of_mem_primeFactors hp.1, hp.2⟩
    · intro p hp
      have h2 := (mem_primesLT.1 hp).1.two_le
      have : 1 / (p : ℝ)  ≤  1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1  ≤  p)
      linarith
    · intro p hp _
      have h2 := (mem_primesLT.1 hp).1.two_le
      have : 0  ≤  1 / (p : ℝ) := by positivity
      linarith
  have hT : 1 / 2  ≤  ∏ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) < L), (1 - 1 / (p : ℝ)) := by
    have := prod_large_ge hqn (w := L) (by linarith) _ (Finset.filter_subset _ _)
      (fun p hp => not_lt.1 (Finset.mem_filter.1 hp).2)
    refine le_trans ?_ this
    have hL0 : 0 < L := by linarith
    have hlL0 : 0 < Real.log L := by linarith
    have : L / (L * Real.log L) = 1 / Real.log L := by field_simp
    rw [this]
    have : 1 / Real.log L  ≤  1 / 2 := one_div_le_one_div_of_le (by norm_num) hlogL
    linarith
  have hφ : (q : ℝ) * (c / Real.log L * (1 / 2))  ≤  q.totient := by
    rw [totient_real q, ← hsplit]
    have : 0  ≤  c / Real.log L := div_nonneg hc.le (by linarith)
    have hSnn := le_trans this hS
    gcongr
  have hlL0 : 0 < Real.log L := by linarith
  calc (q : ℝ) = (2 / c * Real.log L) * ((q : ℝ) * (c / Real.log L * (1 / 2))) := by
        field_simp
    _  ≤  2 / c * Real.log L * q.totient := by
        gcongr

lemma tendsto_div_log : Tendsto (fun L : ℝ => L / Real.log L) atTop atTop := by
  have h0 : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, by
      filter_upwards [eventually_gt_atTop 1] with L hL
      exact div_pos (Real.log_pos hL) (by linarith)⟩
  simpa [Pi.inv_def, inv_div] using h1.inv_tendsto_nhdsGT_zero

lemma tendsto_log_div_self : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

lemma tendsto_logq : Tendsto (fun q : ℕ => Real.log q) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma xq_div_tendsto : Tendsto (fun q : ℕ => xq q / q) atTop atTop := by
  obtain ⟨C, hC, hS⟩ := S1
  have hlow : Tendsto (fun q : ℕ => Real.log q / Real.log (Real.log q) / C) atTop atTop :=
    (tendsto_div_log.comp tendsto_logq).atTop_div_const hC
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [hS, tendsto_logq.eventually_gt_atTop 1, eventually_gt_atTop 0] with q hq hL hq0
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hll : 0 < Real.log (Real.log q) := Real.log_pos hL
  have hlq : 0 < Real.log q := by linarith
  unfold xq
  rw [div_div, div_le_div_iff₀ (by positivity) hq0']
  calc Real.log q * q  ≤  Real.log q * (C * Real.log (Real.log q) * q.totient) :=
        mul_le_mul_of_nonneg_left hq hlq.le
    _ = _ := by ring

theorem Kq_tendsto : Tendsto (fun q : ℕ => (Kq q : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp xq_div_tendsto)

theorem q_le_xq : ∀ᶠ q : ℕ in atTop, (q : ℝ)  ≤  xq q := by
  filter_upwards [xq_div_tendsto.eventually_ge_atTop 1, eventually_gt_atTop 0] with q h hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have := (le_div_iff₀ hq').1 h
  linarith

lemma xq_tendsto : Tendsto xq atTop atTop :=
  tendsto_atTop_mono' _ q_le_xq tendsto_natCast_atTop_atTop

lemma xq_le (q : ℕ) (hq : 1  ≤  q) : xq q  ≤  q * Real.log q := by
  unfold xq
  have : 0  ≤  Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  gcongr
  exact_mod_cast Nat.totient_le q

lemma log_le_log_xq : ∀ᶠ q : ℕ in atTop, 0 < Real.log q ∧ Real.log q  ≤  Real.log (xq q) := by
  filter_upwards [q_le_xq, eventually_gt_atTop 1] with q h hq
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  exact ⟨Real.log_pos hq', Real.log_le_log (by linarith) h⟩

theorem log_ratio : Tendsto (fun q : ℕ => Real.log q / Real.log (xq q)) atTop (𝓝 1) := by
  have hr : Tendsto (fun q : ℕ => Real.log (Real.log q) / Real.log q) atTop (𝓝 0) :=
    tendsto_log_div_self.comp tendsto_logq
  have hlow : Tendsto (fun q : ℕ => 1 / (1 + Real.log (Real.log q) / Real.log q)) atTop
      (𝓝 1) := by
    simpa using (tendsto_const_nhds.add hr).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [log_le_log_xq, eventually_gt_atTop 1, tendsto_logq.eventually_gt_atTop 1]
      with q ⟨hl0, hl⟩ hq hL
    have hx0 : 0 < xq q := by
      unfold xq; have : 0 < q.totient := Nat.totient_pos.2 (by omega)
      positivity
    have hq' : (1 : ℝ)  ≤  q := by exact_mod_cast hq.le
    have hxu : Real.log (xq q)  ≤  Real.log q + Real.log (Real.log q) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log hx0 (xq_le q hq.le)
    have hlx : 0 < Real.log (xq q) := by linarith
    have : 1 / (1 + Real.log (Real.log q) / Real.log q)
        = Real.log q / (Real.log q + Real.log (Real.log q)) := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_left hl0.le hlx hxu
  · filter_upwards [log_le_log_xq] with q ⟨hl0, hl⟩
    exact div_le_one_of_le₀ hl (by linarith)

lemma zq_tendsto (u : ℕ) (hu : 1  ≤  u) : Tendsto (fun q : ℕ => zq q u) atTop atTop := by
  have hu' : (0 : ℝ) < 1 / u := by
    have : (0 : ℝ) < u := by exact_mod_cast hu
    positivity
  exact (tendsto_rpow_atTop hu').comp xq_tendsto

lemma log_zq {q u : ℕ} (hx : 0 < xq q) : Real.log (zq q u) = Real.log (xq q) / u := by
  unfold zq
  rw [Real.log_rpow hx]
  ring

lemma xq_pos : ∀ᶠ q : ℕ in atTop, 0 < xq q := by
  filter_upwards [q_le_xq, eventually_gt_atTop 0] with q h hq
  have : (0 : ℝ) < q := by exact_mod_cast hq
  linarith

lemma Qz_mul_eq {q : ℕ} (hq : q ≠ 0) (z : ℝ) :
    Qz q z * q.totient / q =
      ∏ p ∈ q.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) < z), (1 - 1 / (p : ℝ)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hset : (primesLT z).filter (· ∣ q) = q.primeFactors.filter (fun p : ℕ => (p : ℝ) < z) := by
    ext p
    simp only [Finset.mem_filter, mem_primesLT, Nat.mem_primeFactors]
    tauto
  unfold Qz
  rw [hset, totient_real q, ← Finset.prod_filter_mul_prod_filter_not q.primeFactors
    (fun p : ℕ => (p : ℝ) < z)]
  have h1 : (∏ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) < z), (p : ℝ) / ((p : ℝ) - 1)) *
      ∏ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) < z), (1 - 1 / (p : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    have h2 : (2 : ℝ)  ≤  p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).two_le
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : (p : ℝ) ≠ 0 := by linarith
    field_simp
  calc _ = ((∏ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) < z), (p : ℝ) / ((p : ℝ) - 1)) *
      ∏ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) < z), (1 - 1 / (p : ℝ))) *
      (∏ p ∈ q.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) < z), (1 - 1 / (p : ℝ))) * q / q := by
        ring
    _ = _ := by rw [h1, one_mul, mul_div_assoc, div_self hq', mul_one]

theorem Qz_ratio (u : ℕ) (hu : 1  ≤  u) :
    Tendsto (fun q : ℕ => Qz q (zq q u) * q.totient / q) atTop (𝓝 1) := by
  have hz := zq_tendsto u hu
  have hlow : Tendsto (fun q : ℕ => 1 - (u : ℝ) / zq q u) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hz)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [log_le_log_xq, hz.eventually_gt_atTop 1, eventually_gt_atTop 0, xq_pos]
      with q ⟨hl0, hl⟩ hz1 hq hx
    rw [Qz_mul_eq (by omega)]
    refine le_trans ?_ (prod_large_ge (by omega) hz1 _ (Finset.filter_subset _ _)
      (fun p hp => not_lt.1 (Finset.mem_filter.1 hp).2))
    have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
    have hz0 : 0 < zq q u := by linarith
    have hlx : 0 < Real.log (xq q) := by linarith
    rw [log_zq hx]
    have : Real.log q / (zq q u * (Real.log (xq q) / u))
        = (u / zq q u) * (Real.log q / Real.log (xq q)) := by
      field_simp
    rw [this]
    have hr : Real.log q / Real.log (xq q)  ≤  1 := div_le_one_of_le₀ hl hlx.le
    have : 0  ≤  (u : ℝ) / zq q u := by positivity
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with q hq
    rw [Qz_mul_eq (by omega)]
    apply Finset.prod_le_one₀
    · intro p hp
      have h2 : (2 : ℝ)  ≤  p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).two_le
      have : 1 / (p : ℝ)  ≤  1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · intro p hp
      have h2 : (2 : ℝ)  ≤  p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).two_le
      have : 0  ≤  1 / (p : ℝ) := by positivity
      linarith

lemma primeCounting_eq_card (n : ℕ) :
    Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting']
  rfl

lemma primeCounting_le_succ (n : ℕ) : Nat.primeCounting n  ≤  n + 1 := by
  rw [primeCounting_eq_card]
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma tendsto_log_div_sqrt :
    Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 2)) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero

theorem pi_z_small (u : ℕ) (hu : 2  ≤  u) :
    Tendsto (fun q : ℕ => (Nat.primeCounting ⌊zq q u⌋₊ : ℝ) / q.totient) atTop (𝓝 0) := by
  have hup : Tendsto (fun q : ℕ => 2 * (Real.log (xq q) / xq q ^ ((1 : ℝ) / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_log_div_sqrt.comp xq_tendsto).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards with q
    positivity
  · filter_upwards [log_le_log_xq, xq_tendsto.eventually_ge_atTop 1, eventually_gt_atTop 0]
      with q ⟨hl0, hl⟩ hx1 hq
    have hx0 : 0 < xq q := by linarith
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
    have hs1 : 1  ≤  xq q ^ ((1 : ℝ) / 2) := Real.one_le_rpow hx1 (by norm_num)
    have hu' : (1 : ℝ) / u  ≤  1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast hu
    have hz : zq q u  ≤  xq q ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hx1 hu'
    have hz0 : 0  ≤  zq q u := by unfold zq; positivity
    have hπ : (Nat.primeCounting ⌊zq q u⌋₊ : ℝ)  ≤  2 * xq q ^ ((1 : ℝ) / 2) := by
      have h1 : (Nat.primeCounting ⌊zq q u⌋₊ : ℝ)  ≤  ⌊zq q u⌋₊ + 1 := by
        exact_mod_cast primeCounting_le_succ _
      have h2 : (⌊zq q u⌋₊ : ℝ)  ≤  zq q u := Nat.floor_le hz0
      linarith
    have hφx : (q.totient : ℝ) = xq q / Real.log q := by
      unfold xq; field_simp
    have hsq : xq q = xq q ^ ((1 : ℝ) / 2) * xq q ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hx0]; norm_num
    have hs0 : 0 < xq q ^ ((1 : ℝ) / 2) := by positivity
    rw [hφx, div_div_eq_mul_div]
    calc (Nat.primeCounting ⌊zq q u⌋₊ : ℝ) * Real.log q / xq q
         ≤  2 * xq q ^ ((1 : ℝ) / 2) * Real.log (xq q) / xq q := by gcongr
      _ = 2 * xq q ^ ((1 : ℝ) / 2) * Real.log (xq q) /
            (xq q ^ ((1 : ℝ) / 2) * xq q ^ ((1 : ℝ) / 2)) := by rw [← hsq]
      _ = 2 * (Real.log (xq q) / xq q ^ ((1 : ℝ) / 2)) := by field_simp

lemma pi_over_phi (k : ℝ) (hk : 1  ≤  k) :
    Tendsto (fun q : ℕ => (Nat.primeCounting ⌊k * xq q⌋₊ : ℝ) / q.totient) atTop (𝓝 k) := by
  have hk0 : 0 < k := by linarith
  have hy : Tendsto (fun q : ℕ => k * xq q) atTop atTop := xq_tendsto.const_mul_atTop hk0
  have hP := pnt.comp hy
  have hlx : Tendsto (fun q : ℕ => Real.log (xq q)) atTop atTop :=
    Real.tendsto_log_atTop.comp xq_tendsto
  have hB : Tendsto (fun q : ℕ => 1 / (Real.log k / Real.log (xq q) + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds.div_atTop hlx).add tendsto_const_nhds).inv₀
      (by norm_num : (0 : ℝ) + 1 ≠ 0)
  have hall := (hP.mul (tendsto_const_nhds (x := k))).mul (log_ratio.mul hB)
  rw [one_mul, one_mul, mul_one] at hall
  refine hall.congr' ?_
  filter_upwards [log_le_log_xq, xq_tendsto.eventually_gt_atTop 1, eventually_gt_atTop 0]
    with q ⟨hl0, hl⟩ hx1 hq
  have hx0 : 0 < xq q := by linarith
  have hlx0 : 0 < Real.log (xq q) := Real.log_pos hx1
  have hlk : 0  ≤  Real.log k := Real.log_nonneg hk
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hlog : Real.log (k * xq q) = Real.log k + Real.log (xq q) := Real.log_mul hk0.ne' hx0.ne'
  have hxd : xq q = q.totient * Real.log q := rfl
  simp only [Function.comp_apply]
  have hlkx : 0 < Real.log (k * xq q) := by rw [hlog]; linarith
  have e1 : 1 / (Real.log k / Real.log (xq q) + 1) = Real.log (xq q) / Real.log (k * xq q) := by
    rw [hlog]; field_simp
  rw [e1]
  field_simp
  rw [hxd]
  ring

lemma coprime_mod_iff {p q : ℕ} : Nat.Coprime (p % q) q ↔ Nat.Coprime p q := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

lemma sum_Nc_eq (q u : ℕ) (hq : 0 < q) :
    (∑ a ∈ reduced q, (Nc q u a : ℝ)) =
      (((Icc 1 ⌊xq q⌋₊).filter (fun p : ℕ => p.Prime ∧ zq q u < (p : ℝ) ∧
        Nat.Coprime p q)).card : ℝ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p % q) (t := reduced q)]
  · push_cast
    apply Finset.sum_congr rfl
    intro a ha
    unfold Nc
    rw [Finset.filter_filter]
    congr 2
    apply Finset.filter_congr
    intro p _
    have ha' := Finset.mem_filter.1 ha
    have hlt : a < q := Finset.mem_range.1 ha'.1
    constructor
    · rintro ⟨hp, hz, hmod⟩
      have hm : p % q = a := by
        have := hmod; unfold Nat.ModEq at this; rwa [Nat.mod_eq_of_lt hlt] at this
      refine ⟨⟨hp, hz, ?_⟩, hm⟩
      have := ha'.2
      rw [← hm] at this
      exact coprime_mod_iff.1 this
    · rintro ⟨⟨hp, hz, _⟩, hm⟩
      refine ⟨hp, hz, ?_⟩
      unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hlt]; exact hm
  · intro p hp
    have hp' := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
    simp only [reduced, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hq, coprime_mod_iff.2 hp'.2.2.2⟩

lemma card_s_le (q u : ℕ) :
    ((Icc 1 ⌊xq q⌋₊).filter (fun p : ℕ => p.Prime ∧ zq q u < (p : ℝ) ∧
        Nat.Coprime p q)).card  ≤  Nat.primeCounting ⌊xq q⌋₊ := by
  rw [primeCounting_eq_card]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2.1⟩

lemma card_s_ge (q u : ℕ) (hq : q ≠ 0) (hz : 0  ≤  zq q u) :
    Nat.primeCounting ⌊xq q⌋₊  ≤  ((Icc 1 ⌊xq q⌋₊).filter (fun p : ℕ => p.Prime ∧
        zq q u < (p : ℝ) ∧ Nat.Coprime p q)).card + Nat.primeCounting ⌊zq q u⌋₊ +
        q.primeFactors.card := by
  rw [primeCounting_eq_card, primeCounting_eq_card]
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range,
    Nat.mem_primeFactors]
  by_cases hzp : zq q u < (p : ℝ)
  · by_cases hcop : Nat.Coprime p q
    · left; left; exact ⟨⟨hp.2.one_lt.le, by omega⟩, hp.2, hzp, hcop⟩
    · right; exact ⟨hp.2, (Nat.Prime.dvd_iff_not_coprime hp.2).2 hcop, hq⟩
  · left; right
    refine ⟨?_, hp.2⟩
    have := Nat.le_floor (not_lt.1 hzp)
    omega

theorem avgN_tendsto (u : ℕ) (hu : 2  ≤  u) :
    Tendsto (fun q : ℕ => avg q (fun a => (Nc q u a : ℝ))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun q : ℕ => (Nat.primeCounting ⌊xq q⌋₊ : ℝ) / q.totient) atTop (𝓝 1) := by
    simpa using pi_over_phi 1 le_rfl
  have h2 := pi_z_small u hu
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h3' : Tendsto (fun q : ℕ => Real.log (xq q) ^ 2 / (Real.log 2 * xq q + 0)) atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop (Real.log 2) 0 2 hlog2.ne').comp xq_tendsto
  have h3 : Tendsto (fun q : ℕ => (q.primeFactors.card : ℝ) / q.totient) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3' ?_ ?_
    · filter_upwards with q; positivity
    · filter_upwards [log_le_log_xq, eventually_gt_atTop 0, xq_pos] with q ⟨hl0, hl⟩ hq hx0
      have hc := card_mul_log_le (q := q) (by omega) (w := 2) (by norm_num) q.primeFactors
        subset_rfl (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
      have hφx : (q.totient : ℝ) = xq q / Real.log q := by
        unfold xq; field_simp
      rw [hφx, add_zero]
      have hcard : (q.primeFactors.card : ℝ)  ≤  Real.log q / Real.log 2 := (le_div_iff₀ hlog2).2 hc
      calc (q.primeFactors.card : ℝ) / (xq q / Real.log q)
          = (q.primeFactors.card : ℝ) * Real.log q / xq q := by field_simp
        _  ≤  (Real.log q / Real.log 2) * Real.log q / xq q := by gcongr
        _  ≤  (Real.log (xq q) / Real.log 2) * Real.log (xq q) / xq q := by
            gcongr
            exact div_nonneg (by linarith) hlog2.le
        _ = _ := by field_simp
  have hlow := (h1.sub h2).sub h3
  rw [sub_zero, sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with q hq
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
    have hz0 : 0  ≤  zq q u := Real.rpow_nonneg
      (by unfold xq; exact mul_nonneg (by positivity) (Real.log_natCast_nonneg q)) _
    simp only [avg]
    rw [sum_Nc_eq q u hq, ← sub_div, ← sub_div]
    apply div_le_div_of_nonneg_right _ hφ.le
    have := card_s_ge q u (by omega) hz0
    have : ((Nat.primeCounting ⌊xq q⌋₊ : ℕ) : ℝ)  ≤ 
        (((Icc 1 ⌊xq q⌋₊).filter (fun p : ℕ => p.Prime ∧ zq q u < (p : ℝ) ∧
          Nat.Coprime p q)).card : ℝ) + (Nat.primeCounting ⌊zq q u⌋₊ : ℝ) +
          (q.primeFactors.card : ℝ) := by exact_mod_cast this
    linarith
  · filter_upwards [eventually_gt_atTop 0] with q hq
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
    simp only [avg]
    rw [sum_Nc_eq q u hq]
    apply div_le_div_of_nonneg_right _ hφ.le
    exact_mod_cast card_s_le q u

theorem Aq_le : ∃ CM : ℝ, 0 < CM ∧ ∀ u : ℕ, 1  ≤  u → ∀ᶠ q : ℕ in atTop, Aq q u  ≤  CM * u := by
  obtain ⟨c, C0, hc, hM⟩ := mertens_product
  refine ⟨max C0 1, by positivity, fun u hu => ?_⟩
  filter_upwards [log_le_log_xq, (zq_tendsto u hu).eventually_ge_atTop 2, xq_pos,
    eventually_gt_atTop 0] with q ⟨hl0, hl⟩ hz2 hx0 hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
  have hlx : 0 < Real.log (xq q) := by linarith
  have hlz : Real.log (zq q u) = Real.log (xq q) / u := log_zq hx0
  have hlz0 : 0 < Real.log (zq q u) := by rw [hlz]; positivity
  have hA : Aq q u = Real.log q * V (zq q u) := by
    unfold Aq xq; field_simp
  have hV : V (zq q u)  ≤  max C0 1 / Real.log (zq q u) :=
    (hM _ hz2).2.trans (div_le_div_of_nonneg_right (le_max_left _ _) hlz0.le)
  rw [hA]
  calc Real.log q * V (zq q u)  ≤  Real.log q * (max C0 1 / Real.log (zq q u)) := by gcongr
    _ = max C0 1 * u * (Real.log q / Real.log (xq q)) := by rw [hlz]; field_simp
    _  ≤  max C0 1 * u * 1 := by
        gcongr
        exact div_le_one_of_le₀ hl hlx.le
    _ = max C0 1 * u := mul_one _

lemma continuousOn_inv_log : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.Ici 2) := by
  apply ContinuousOn.div continuousOn_const
  · exact Real.continuousOn_log.mono (fun t ht => by
      simp only [Set.mem_Ici] at ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith)
  · intro t ht
    simp only [Set.mem_Ici] at ht
    exact (Real.log_pos (by linarith)).ne'

lemma intervalIntegrable_inv_log {a b : ℝ} (ha : 2  ≤  a) (hb : 2  ≤  b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_inv_log.mono
  intro t ht
  simp only [Set.mem_Ici]
  rcases Set.mem_uIcc.1 ht with h | h <;> linarith [h.1]

theorem Li_sub_ge {a b : ℝ} (ha : 2  ≤  a) (hab : a  ≤  b) : (b - a) / Real.log b  ≤  Li b - Li a := by
  have hb : 2  ≤  b := ha.trans hab
  unfold Li
  rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_inv_log le_rfl hb)
    (intervalIntegrable_inv_log le_rfl ha)]
  have hc : ∫ _t in a..b, 1 / Real.log b = (b - a) / Real.log b := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← hc]
  apply intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (intervalIntegrable_inv_log ha hb)
  intro t ht
  exact one_div_le_one_div_of_le (Real.log_pos (by linarith [ht.1]))
    (Real.log_le_log (by linarith [ht.1]) ht.2)

theorem pi_window (c : ℝ) (hc : 0 < c) :
    Tendsto (fun q : ℕ => ((Nat.primeCounting ⌊(1 + c) * xq q⌋₊ : ℝ)
      - Nat.primeCounting ⌊xq q⌋₊) / q.totient) atTop (𝓝 c) := by
  have h1 := pi_over_phi (1 + c) (by linarith)
  have h2 : Tendsto (fun q : ℕ => (Nat.primeCounting ⌊xq q⌋₊ : ℝ) / q.totient) atTop (𝓝 1) := by
    simpa using pi_over_phi 1 le_rfl
  have := h1.sub h2
  rw [add_sub_cancel_left] at this
  refine this.congr (fun q => ?_)
  rw [sub_div]

theorem Nc_le_Wc (q u a : ℕ) : Nc q u a  ≤  Wc q u a := by
  unfold Nc Wc
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  obtain ⟨hI, hpr, hz, hmod⟩ := hp
  refine ⟨hI, (Nat.Prime.coprime_iff_not_dvd hpr).2 ?_, hmod⟩
  intro hdvd
  unfold Pz at hdvd
  obtain ⟨p', hp', hdp⟩ := (Nat.Prime.prime hpr).exists_mem_finset_dvd hdvd
  obtain ⟨hp'pr, hp'z⟩ := mem_primesLT.1 hp'
  have := (Nat.prime_dvd_prime_iff_eq hpr hp'pr).1 hdp
  subst this
  linarith

end Erdos971
end

section
open Real Finset Filter Topology

namespace Erdos971

lemma prime_of_mem_primesLT {z : ℝ} {p : ℕ} (hp : p ∈ primesLT z) : p.Prime := by
  unfold primesLT at hp; exact (mem_filter.1 hp).2.1

lemma one_sub_inv_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have : (2 : ℝ)  ≤  p := by exact_mod_cast hp.two_le
  rw [sub_pos, div_lt_one (by linarith)]; linarith

theorem S2_nonneg (z : ℝ) (t : ℕ) : 0  ≤  S2 z t := by
  unfold S2
  refine prod_nonneg fun p hp => ?_
  have hpp := prime_of_mem_primesLT hp
  have h2 : (2 : ℝ)  ≤  p := by exact_mod_cast hpp.two_le
  refine div_nonneg ?_ (one_sub_inv_pos hpp).le
  unfold gpair
  split_ifs
  · norm_num
  · rw [sub_nonneg, div_le_one (by linarith)]; linarith

theorem S3_nonneg (z : ℝ) (h k : ℕ) : 0  ≤  S3 z h k := by
  unfold S3
  refine prod_nonneg fun p hp => ?_
  have hpp := prime_of_mem_primesLT hp
  have h2 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  refine div_nonneg ?_ (pow_nonneg (one_sub_inv_pos hpp).le _)
  have : nu3 h k p  ≤  p := by
    unfold nu3
    calc _  ≤  (range p).card := card_le_card (by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rw [mem_range]
            rcases hx with rfl | rfl | rfl
            · exact hpp.pos
            · exact Nat.mod_lt _ hpp.pos
            · exact Nat.mod_lt _ hpp.pos)
      _ = p := card_range p
  rw [sub_nonneg, div_le_one h2]; exact_mod_cast this

lemma prod_ite_dvd (r : Finset ℕ) (hr : ∀ p ∈ r, p.Prime) (n : ℕ) (x : ℕ → ℝ) :
    ∏ p ∈ r, (if p ∣ n then x p else 0) = if (∏ p ∈ r, p) ∣ n then ∏ p ∈ r, x p else 0 := by
  have key : (∀ p ∈ r, p ∣ n) ↔ (∏ p ∈ r, p) ∣ n :=
    ⟨fun h => Finset.prod_primes_dvd n (fun a ha => (hr a ha).prime) h,
     fun h p hp => (dvd_prod_of_mem _ hp).trans h⟩
  rw [prod_ite_zero]
  by_cases h : (∏ p ∈ r, p) ∣ n
  · rw [if_pos (key.2 h), if_pos h]
  · rw [if_neg (fun h' => h (key.1 h')), if_neg h]

noncomputable def cfac (p : ℕ) : ℝ := ((p : ℝ) / ((p : ℝ) - 1)) ^ 2

lemma one_le_cfac {p : ℕ} (hp : p.Prime) : 1  ≤  cfac p := by
  have h2 : (2 : ℝ)  ≤  p := by exact_mod_cast hp.two_le
  unfold cfac
  have : 1  ≤  (p : ℝ) / ((p : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  nlinarith

noncomputable def Efn (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, cfac p

lemma Efn_nonneg (n : ℕ) : 0  ≤  Efn n :=
  prod_nonneg fun _ hp => le_trans zero_le_one (one_le_cfac (Nat.prime_of_mem_primeFactors hp))

lemma S3_factor_nonneg {p : ℕ} (hpp : p.Prime) (h k : ℕ) :
    0  ≤  (1 - (nu3 h k p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ 3 := by
  have h2 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  refine div_nonneg ?_ (pow_nonneg (one_sub_inv_pos hpp).le _)
  have : nu3 h k p  ≤  p := by
    unfold nu3
    calc _  ≤  (range p).card := card_le_card (by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rw [mem_range]
            rcases hx with rfl | rfl | rfl
            · exact hpp.pos
            · exact Nat.mod_lt _ hpp.pos
            · exact Nat.mod_lt _ hpp.pos)
      _ = p := card_range p
  rw [sub_nonneg, div_le_one h2]; exact_mod_cast this

lemma le_prod4 {a b c d x : ℝ} (ha : 1  ≤  a) (hb : 1  ≤  b) (hc : 1  ≤  c) (hd : 1  ≤  d)
    (hx : x  ≤  a ∨ x  ≤  b ∨ x  ≤  c ∨ x  ≤  d) : x  ≤  a * b * c * d := by
  have hab : 1  ≤  a * b := one_le_mul_of_one_le_of_one_le ha hb
  have habc : 1  ≤  a * b * c := one_le_mul_of_one_le_of_one_le hab hc
  have h1 : a  ≤  a * b * c * d := by
    calc a  ≤  a * b := le_mul_of_one_le_right (by linarith) hb
      _  ≤  a * b * c := le_mul_of_one_le_right (by linarith) hc
      _  ≤  _ := le_mul_of_one_le_right (by linarith) hd
  have h2 : b  ≤  a * b * c * d := by
    calc b  ≤  a * b := le_mul_of_one_le_left (by linarith) ha
      _  ≤  a * b * c := le_mul_of_one_le_right (by linarith) hc
      _  ≤  _ := le_mul_of_one_le_right (by linarith) hd
  have h3 : c  ≤  a * b * c * d := by
    calc c  ≤  a * b * c := le_mul_of_one_le_left (by linarith) hab
      _  ≤  _ := le_mul_of_one_le_right (by linarith) hd
  have h4 : d  ≤  a * b * c * d := le_mul_of_one_le_left (by linarith) habc
  rcases hx with hx | hx | hx | hx <;> linarith

lemma S3_factor_le {p : ℕ} (hp : p.Prime) (q h k : ℕ) (_hhk : h < k) :
    (1 - (nu3 (h * q) (k * q) p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ 3  ≤ 
      (if p ∣ q then cfac p else 1) * (if p ∣ h then cfac p else 1) *
        (if p ∣ k then cfac p else 1) * (if p ∣ (k - h) then cfac p else 1) := by
  have h2 : (2 : ℝ)  ≤  p := by exact_mod_cast hp.two_le
  have hpos := one_sub_inv_pos hp
  have hc := one_le_cfac hp
  have hi : ∀ P : Prop, [Decidable P] → 1  ≤  (if P then cfac p else 1) := by
    intro P _; split_ifs <;> linarith
  by_cases hd : p ∣ q ∨ p ∣ h ∨ p ∣ k ∨ p ∣ (k - h)
  ·
    have hnu : 1  ≤  nu3 (h * q) (k * q) p := by
      unfold nu3; exact card_pos.2 ⟨0, mem_insert_self _ _⟩
    have hle : (1 - (nu3 (h * q) (k * q) p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ 3  ≤  cfac p := by
      have e : cfac p = (1 - 1 / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 3 := by
        unfold cfac
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [e]
      apply div_le_div_of_nonneg_right _ (pow_nonneg hpos.le _)
      have : (1 : ℝ)  ≤  nu3 (h * q) (k * q) p := by exact_mod_cast hnu
      have : (1 : ℝ) / p  ≤  (nu3 (h * q) (k * q) p : ℝ) / p :=
        div_le_div_of_nonneg_right this (by linarith)
      linarith
    refine le_prod4 (hi _) (hi _) (hi _) (hi _) ?_
    rcases hd with hd | hd | hd | hd
    · left; rw [if_pos hd]; exact hle
    · right; left; rw [if_pos hd]; exact hle
    · right; right; left; rw [if_pos hd]; exact hle
    · right; right; right; rw [if_pos hd]; exact hle
  · push_neg at hd
    obtain ⟨hq, hh, hk, hkh⟩ := hd
    have hA : (h * q) % p ≠ 0 := by
      intro e
      rcases (Nat.Prime.dvd_mul hp).1 (Nat.dvd_of_mod_eq_zero e) with e' | e'
      · exact hh e'
      · exact hq e'
    have hB : (k * q) % p ≠ 0 := by
      intro e
      rcases (Nat.Prime.dvd_mul hp).1 (Nat.dvd_of_mod_eq_zero e) with e' | e'
      · exact hk e'
      · exact hq e'
    have hAB : (h * q) % p ≠ (k * q) % p := by
      intro e
      have : p ∣ k * q - h * q := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e.symm)
      rw [← Nat.sub_mul] at this
      rcases (Nat.Prime.dvd_mul hp).1 this with e' | e'
      · exact hkh e'
      · exact hq e'
    have hnu : nu3 (h * q) (k * q) p = 3 := by
      unfold nu3
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simpa using hAB
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun e => hA e.symm, fun e => hB e.symm⟩
    rw [hnu]
    have hone : (1 - ((3 : ℕ) : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ 3  ≤  1 := by
      rw [div_le_one (pow_pos hpos _)]
      have hy : 0 < 1 / (p : ℝ) := by positivity
      have hy2 : 1 / (p : ℝ)  ≤  1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have e3 : ((3 : ℕ) : ℝ) / p = 3 * (1 / (p : ℝ)) := by push_cast; ring
      rw [e3]
      nlinarith [sq_nonneg (1 / (p : ℝ)), mul_pos hy hy, mul_pos (mul_pos hy hy) hy]
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (hi (p ∣ q)) (hi (p ∣ h))) (hi (p ∣ k))) (hi (p ∣ (k - h)))
    linarith

lemma prod_ite_cfac_le (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ A, (if p ∣ n then cfac p else 1)  ≤  Efn n := by
  rw [← prod_filter]
  unfold Efn
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    rw [mem_filter] at hp
    exact Nat.mem_primeFactors.2 ⟨hA p hp.1, hp.2, hn⟩
  · intro p hp; exact le_trans zero_le_one (one_le_cfac (hA p (mem_filter.1 hp).1))
  · intro p hp _; exact one_le_cfac (Nat.prime_of_mem_primeFactors hp)

lemma S3_le (q : ℕ) (z : ℝ) {h k : ℕ} (hh : 1  ≤  h) (hhk : h < k) :
    S3 z (h * q) (k * q)  ≤  Qz q z ^ 2 * Efn h * Efn k * Efn (k - h) := by
  unfold S3
  have hP : ∀ p ∈ primesLT z, p.Prime := fun p hp => prime_of_mem_primesLT hp
  calc _  ≤  ∏ p ∈ primesLT z, ((if p ∣ q then cfac p else 1) * (if p ∣ h then cfac p else 1) *
        (if p ∣ k then cfac p else 1) * (if p ∣ (k - h) then cfac p else 1)) :=
        prod_le_prod₀ (fun p hp => S3_factor_nonneg (hP p hp) _ _)
          (fun p hp => S3_factor_le (hP p hp) q h k hhk)
    _ = (∏ p ∈ primesLT z, (if p ∣ q then cfac p else 1)) *
          (∏ p ∈ primesLT z, (if p ∣ h then cfac p else 1)) *
          (∏ p ∈ primesLT z, (if p ∣ k then cfac p else 1)) *
          (∏ p ∈ primesLT z, (if p ∣ (k - h) then cfac p else 1)) := by
        simp only [prod_mul_distrib]
    _  ≤  Qz q z ^ 2 * Efn h * Efn k * Efn (k - h) := by
        have eq : ∏ p ∈ primesLT z, (if p ∣ q then cfac p else 1) = Qz q z ^ 2 := by
          rw [← prod_filter]; unfold Qz cfac; rw [prod_pow]
        rw [eq]
        have n1 := prod_ite_cfac_le (primesLT z) hP (n := h) (by omega)
        have n2 := prod_ite_cfac_le (primesLT z) hP (n := k) (by omega)
        have n3 := prod_ite_cfac_le (primesLT z) hP (n := k - h) (by omega)
        have z1 : ∀ n, 0  ≤  ∏ p ∈ primesLT z, (if p ∣ n then cfac p else 1) := fun n =>
          prod_nonneg fun p hp => by
            have := one_le_cfac (hP p hp); split_ifs <;> linarith
        have e1 := Efn_nonneg h
        have e2 := Efn_nonneg k
        have q2 : 0  ≤  Qz q z ^ 2 := sq_nonneg _
        exact mul_le_mul (mul_le_mul (mul_le_mul le_rfl n1 (z1 _) q2) n2 (z1 _)
          (mul_nonneg q2 e1)) n3 (z1 _) (mul_nonneg (mul_nonneg q2 e1) e2)

lemma cfac_cube_sub_one_le {p : ℕ} (hp : p.Prime) :
    (cfac p ^ 3 - 1) / p  ≤  126 * (1 / (p : ℝ) ^ 2) := by
  have h2 : (2 : ℝ)  ≤  p := by exact_mod_cast hp.two_le
  set y : ℝ := (p : ℝ) / ((p : ℝ) - 1) with hy
  have hy1 : 1  ≤  y := by rw [hy, le_div_iff₀ (by linarith)]; linarith
  have hy2 : y  ≤  2 := by rw [hy, div_le_iff₀ (by linarith)]; linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hym : y - 1 = 1 / ((p : ℝ) - 1) := by rw [hy, div_sub_one hp1]; congr 1; ring
  have hc : cfac p ^ 3 = y ^ 6 := by unfold cfac; rw [← hy]; ring
  have h63 : y ^ 6 - 1  ≤  63 * (y - 1) := by
    have hs : y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1  ≤  63 := by
      have a1 : y ^ 2  ≤  4 := by nlinarith
      have a2 : y ^ 3  ≤  8 := by nlinarith
      have a3 : y ^ 4  ≤  16 := by nlinarith
      have a4 : y ^ 5  ≤  32 := by nlinarith
      linarith
    have : y ^ 6 - 1 = (y - 1) * (y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1) := by ring
    rw [this]; nlinarith
  have hq : y - 1  ≤  2 / p := by
    rw [hym, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  rw [hc, div_le_iff₀ (by linarith)]
  have : 126 * (1 / (p : ℝ) ^ 2) * p = 126 / p := by field_simp
  rw [this]
  have : 63 * (y - 1)  ≤  126 / p := by
    have := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ)  ≤  63)
    rw [show (63 : ℝ) * (2 / p) = 126 / p by ring] at this; exact this
  linarith

lemma sum_Efn_cube_le (K : ℕ) :
    ∑ n ∈ Icc 1 K, Efn n ^ 3  ≤  Real.exp (126 * (π ^ 2 / 6)) * K := by
  set P : Finset ℕ := (range (K + 1)).filter Nat.Prime with hPdef
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.1 hp).2
  set g : ℕ → ℝ := fun p => cfac p ^ 3 - 1 with hg
  have hg0 : ∀ p ∈ P, 0  ≤  g p := by
    intro p hp
    have := one_le_cfac (hP p hp)
    simp only [hg]; nlinarith [one_le_pow₀ this (n := 3)]

  have hexp : ∀ n ∈ Icc 1 K, Efn n ^ 3 =
      ∑ r ∈ P.powerset, if (∏ p ∈ r, p) ∣ n then ∏ p ∈ r, g p else 0 := by
    intro n hn
    rw [mem_Icc] at hn
    have hpf : n.primeFactors = P.filter (· ∣ n) := by
      ext p
      simp only [Nat.mem_primeFactors, hPdef, mem_filter, mem_range]
      constructor
      · rintro ⟨pp, hd, hn0⟩
        exact ⟨⟨by have := Nat.le_of_dvd (by omega) hd; omega, pp⟩, hd⟩
      · rintro ⟨⟨_, pp⟩, hd⟩; exact ⟨pp, hd, by omega⟩
    unfold Efn
    rw [← prod_pow, hpf, prod_filter]
    have : ∀ p ∈ P, (if p ∣ n then cfac p ^ 3 else 1) = (if p ∣ n then g p else 0) + 1 := by
      intro p _; simp only [hg]; split_ifs <;> ring
    rw [prod_congr rfl this, prod_add_one]
    exact sum_congr rfl fun r hr => prod_ite_dvd r (fun p hp => hP p (mem_powerset.1 hr hp)) n g
  rw [sum_congr rfl hexp, sum_comm]
  have hK : (0 : ℝ)  ≤  K := Nat.cast_nonneg K
  calc ∑ r ∈ P.powerset, ∑ n ∈ Icc 1 K, (if (∏ p ∈ r, p) ∣ n then ∏ p ∈ r, g p else 0)
       ≤  ∑ r ∈ P.powerset, (K : ℝ) * ∏ p ∈ r, (g p / p) := by
        apply sum_le_sum
        intro r hr
        have hr' : ∀ p ∈ r, p.Prime := fun p hp => hP p (mem_powerset.1 hr hp)
        have hG : 0  ≤  ∏ p ∈ r, g p := prod_nonneg fun p hp => hg0 p (mem_powerset.1 hr hp)
        have hd0 : (0 : ℝ) < ∏ p ∈ r, (p : ℝ) :=
          prod_pos fun p hp => by exact_mod_cast (hr' p hp).pos
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hcard : ((Icc 1 K).filter (fun n => (∏ p ∈ r, p) ∣ n)).card = K / ∏ p ∈ r, p := by
          rw [← Nat.Ioc_filter_dvd_card_eq_div]; rfl
        rw [hcard, prod_div_distrib]
        calc ((K / ∏ p ∈ r, p : ℕ) : ℝ) * ∏ p ∈ r, g p
             ≤  ((K : ℝ) / ((∏ p ∈ r, p : ℕ) : ℝ)) * ∏ p ∈ r, g p :=
              mul_le_mul_of_nonneg_right Nat.cast_div_le hG
          _ = _ := by push_cast; ring
    _ = K * ∏ p ∈ P, (g p / p + 1) := by rw [← mul_sum, prod_add_one]
    _  ≤  K * Real.exp (126 * (π ^ 2 / 6)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        calc ∏ p ∈ P, (g p / p + 1)  ≤  ∏ p ∈ P, Real.exp (g p / p) := by
              apply Finset.prod_le_prod₀
              · intro p hp
                have := hg0 p hp
                have : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
                positivity
              · intro p _; linarith [Real.add_one_le_exp (g p / p)]
          _ = Real.exp (∑ p ∈ P, g p / p) := (Real.exp_sum _ _).symm
          _  ≤  Real.exp (126 * (π ^ 2 / 6)) := by
              apply Real.exp_le_exp.2
              calc ∑ p ∈ P, g p / p  ≤  ∑ p ∈ P, 126 * (1 / (p : ℝ) ^ 2) :=
                    sum_le_sum fun p hp => cfac_cube_sub_one_le (hP p hp)
                _ = 126 * ∑ p ∈ P, (1 / (p : ℝ) ^ 2) := by rw [mul_sum]
                _  ≤  126 * (π ^ 2 / 6) := by
                    apply mul_le_mul_of_nonneg_left _ (by norm_num)
                    exact sum_le_hasSum P (fun n _ => by positivity) hasSum_zeta_two
    _ = _ := by ring

lemma amgm3 {x y w : ℝ} (hx : 0  ≤  x) (hy : 0  ≤  y) (hw : 0  ≤  w) :
    x * y * w  ≤  (x ^ 3 + y ^ 3 + w ^ 3) / 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hx hy) hw)
    (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - w))) (sq_nonneg (w - x)))]

theorem lemma3 : ∃ C₃ : ℝ, ∀ (q : ℕ) (z : ℝ) (K : ℕ), 1  ≤  q →
    ∑ k ∈ Icc 1 K, ∑ h ∈ Ico 1 k, S3 z (h * q) (k * q)  ≤  C₃ * (Qz q z) ^ 2 * (K : ℝ) ^ 2 := by
  refine ⟨Real.exp (126 * (π ^ 2 / 6)), fun q z K _ => ?_⟩
  set C := Real.exp (126 * (π ^ 2 / 6))
  set S := ∑ n ∈ Icc 1 K, Efn n ^ 3 with hS
  have hSle : S  ≤  C * K := sum_Efn_cube_le K
  have hS0 : 0  ≤  S := sum_nonneg fun n _ => pow_nonneg (Efn_nonneg n) 3
  have hK : (0 : ℝ)  ≤  K := Nat.cast_nonneg K
  have q2 : 0  ≤  Qz q z ^ 2 := sq_nonneg _

  have b1 : ∑ k ∈ Icc 1 K, ∑ h ∈ Ico 1 k, Efn h ^ 3  ≤  K * S := by
    calc _  ≤  ∑ k ∈ Icc 1 K, S := by
          apply sum_le_sum; intro k hk
          rw [mem_Icc] at hk
          apply sum_le_sum_of_subset_of_nonneg
          · intro h hh; rw [mem_Ico] at hh; rw [mem_Icc]; omega
          · intro n _ _; exact pow_nonneg (Efn_nonneg n) 3
      _ = K * S := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have b2 : ∑ k ∈ Icc 1 K, ∑ h ∈ Ico 1 k, Efn k ^ 3  ≤  K * S := by
    calc _  ≤  ∑ k ∈ Icc 1 K, (K : ℝ) * Efn k ^ 3 := by
          apply sum_le_sum; intro k hk
          rw [mem_Icc] at hk
          rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Efn_nonneg k) 3)
          exact_mod_cast (by omega : k - 1  ≤  K)
      _ = K * S := by rw [mul_sum]
  have b3 : ∑ k ∈ Icc 1 K, ∑ h ∈ Ico 1 k, Efn (k - h) ^ 3  ≤  K * S := by
    have : ∀ k ∈ Icc 1 K, ∑ h ∈ Ico 1 k, Efn (k - h) ^ 3 = ∑ h ∈ Ico 1 k, Efn h ^ 3 := by
      intro k _
      rw [sum_Ico_reflect (fun n => Efn n ^ 3) 1 (Nat.le_succ k)]
      simp
    rw [sum_congr rfl this]; exact b1
  calc ∑ k ∈ Icc 1 K, ∑ h ∈ Ico 1 k, S3 z (h * q) (k * q)
       ≤  ∑ k ∈ Icc 1 K, ∑ h ∈ Ico 1 k,
          Qz q z ^ 2 * ((Efn h ^ 3 + Efn k ^ 3 + Efn (k - h) ^ 3) / 3) := by
        apply sum_le_sum; intro k _
        apply sum_le_sum; intro h hh
        rw [mem_Ico] at hh
        calc S3 z (h * q) (k * q)  ≤  Qz q z ^ 2 * Efn h * Efn k * Efn (k - h) :=
              S3_le q z hh.1 hh.2
          _ = Qz q z ^ 2 * (Efn h * Efn k * Efn (k - h)) := by ring
          _  ≤  _ := mul_le_mul_of_nonneg_left
              (amgm3 (Efn_nonneg _) (Efn_nonneg _) (Efn_nonneg _)) q2
    _ = Qz q z ^ 2 / 3 * (∑ k ∈ Icc 1 K, ∑ h ∈ Ico 1 k, Efn h ^ 3 +
          ∑ k ∈ Icc 1 K, ∑ h ∈ Ico 1 k, Efn k ^ 3 +
          ∑ k ∈ Icc 1 K, ∑ h ∈ Ico 1 k, Efn (k - h) ^ 3) := by
        simp only [← sum_add_distrib, mul_sum]
        apply sum_congr rfl; intro k _; apply sum_congr rfl; intro h _; ring
    _  ≤  Qz q z ^ 2 / 3 * (K * S + K * S + K * S) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = Qz q z ^ 2 * K * S := by ring
    _  ≤  Qz q z ^ 2 * K * (C * K) := mul_le_mul_of_nonneg_left hSle (mul_nonneg q2 hK)
    _ = C * Qz q z ^ 2 * (K : ℝ) ^ 2 := by ring

noncomputable def wf (p : ℕ) : ℝ := (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2

noncomputable def vf (p : ℕ) : ℝ := (p : ℝ) / ((p : ℝ) - 1) ^ 2

lemma wf_nonneg {p : ℕ} (hp : p.Prime) : 0  ≤  wf p := by
  have h2 : (2 : ℝ)  ≤  p := by exact_mod_cast hp.two_le
  unfold wf
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)

lemma vf_nonneg {p : ℕ} (hp : p.Prime) : 0  ≤  vf p := by
  have h2 : (2 : ℝ)  ≤  p := by exact_mod_cast hp.two_le
  unfold vf
  exact div_nonneg (by linarith) (sq_nonneg _)

lemma vf_div_add_wf {p : ℕ} (hp : p.Prime) : vf p / p + wf p = 1 := by
  have h2 : (2 : ℝ)  ≤  p := by exact_mod_cast hp.two_le
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  unfold vf wf
  field_simp
  ring

lemma S2_factor {p : ℕ} (hp : p.Prime) (q h : ℕ) :
    (1 - gpair (h * q) p) / (1 - 1 / (p : ℝ)) =
      (if p ∣ q then (p : ℝ) / ((p : ℝ) - 1) else 1) *
        (if ¬ p ∣ q then (wf p + if p ∣ h then vf p else 0) else 1) := by
  have h2 : (2 : ℝ)  ≤  p := by exact_mod_cast hp.two_le
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  unfold gpair wf vf
  by_cases hq : p ∣ q
  · rw [if_pos (Dvd.dvd.mul_left hq h), if_pos hq, if_neg (not_not.2 hq), sub_zero]
    field_simp
  · by_cases hh : p ∣ h
    · rw [if_pos (Dvd.dvd.mul_right hh q), if_neg hq, if_pos hq, if_pos hh]
      field_simp
      ring
    · have : ¬ p ∣ h * q := fun hd => by
        rcases (Nat.Prime.dvd_mul hp).1 hd with e | e
        · exact hh e
        · exact hq e
      rw [if_neg this, if_neg hq, if_pos hq, if_neg hh]
      have h3 : (p : ℝ) - 1 - 1 = (p : ℝ) - 2 := by ring
      field_simp
      ring

lemma S2_expand (q : ℕ) (z : ℝ) (h : ℕ) :
    S2 z (h * q) = Qz q z * ∑ r ∈ ((primesLT z).filter (fun p => ¬ p ∣ q)).powerset,
      (if (∏ p ∈ r, p) ∣ h then ∏ p ∈ r, vf p else 0) *
        ∏ p ∈ (primesLT z).filter (fun p => ¬ p ∣ q) \ r, wf p := by
  unfold S2
  rw [prod_congr rfl (fun p hp => S2_factor (prime_of_mem_primesLT hp) q h), prod_mul_distrib,
    ← prod_filter, ← prod_filter]
  congr 1
  rw [prod_congr rfl (fun p _ => add_comm _ _), prod_add]
  refine sum_congr rfl fun r hr => ?_
  rw [prod_ite_dvd r (fun p hp => prime_of_mem_primesLT
    (mem_filter.1 (mem_powerset.1 hr hp)).1) h vf]

noncomputable def Tsum (K d : ℕ) : ℝ := ∑ h ∈ Ico 1 K, if d ∣ h then ((K : ℝ) - h) else 0

lemma Tsum_nonneg (K d : ℕ) : 0  ≤  Tsum K d := by
  unfold Tsum
  refine sum_nonneg fun h hh => ?_
  rw [mem_Ico] at hh
  split_ifs
  · have : (h : ℝ) < K := by exact_mod_cast hh.2
    linarith
  · exact le_rfl

lemma Tsum_succ (K d : ℕ) : Tsum (K + 1) d = Tsum K d + ((K / d : ℕ) : ℝ) := by
  unfold Tsum
  have e : ∀ h ∈ Ico 1 (K + 1), (if d ∣ h then (((K + 1 : ℕ) : ℝ) - h) else 0) =
      (if d ∣ h then ((K : ℝ) - h) else 0) + (if d ∣ h then (1 : ℝ) else 0) := by
    intro h _; split_ifs <;> push_cast <;> ring
  rw [sum_congr rfl e, sum_add_distrib, sum_boole]
  congr 1
  · rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK; simp
    · rw [sum_Ico_succ_top (by omega : 1  ≤  K)]; simp
  · rw [← Nat.Ioc_filter_dvd_card_eq_div]
    congr 3

lemma Tsum_lower {d : ℕ} (hd : 1  ≤  d) (K : ℕ) : (K : ℝ) ^ 2 / (2 * d) - K  ≤  Tsum K d := by
  have hD : (1 : ℝ)  ≤  d := by exact_mod_cast hd
  induction K with
  | zero => simp [Tsum]
  | succ K ih =>
    rw [Tsum_succ]
    have hX : (K : ℝ) + 1  ≤  d * ((K / d : ℕ) : ℝ) + d := by
      have := Nat.div_add_mod K d
      have := Nat.mod_lt K (by omega : d > 0)
      have : K + 1  ≤  d * (K / d) + d := by omega
      exact_mod_cast this
    have e : ((K + 1 : ℕ) : ℝ) ^ 2 / (2 * d) - (K : ℝ) ^ 2 / (2 * d) = (2 * K + 1) / (2 * d) := by
      push_cast; field_simp; ring
    have e2 : (2 * (K : ℝ) + 1) / (2 * d)  ≤  ((K / d : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    push_cast at e ⊢
    linarith

lemma Tsum_lower2 {d : ℕ} (hd : 1  ≤  d) (K : ℕ) {s R : ℝ} (hs : 0  ≤  s) (hsd : s ^ 2 = d)
    (hR : 0 < R) :
    (((K : ℝ) ^ 2 / 2 - K * R) - (K : ℝ) ^ 2 / (2 * √R) * s) / d  ≤  Tsum K d := by
  have hD : (1 : ℝ)  ≤  d := by exact_mod_cast hd
  have hK : (0 : ℝ)  ≤  K := Nat.cast_nonneg K
  have hsR : 0 < √R := Real.sqrt_pos.2 hR
  by_cases hDR : (d : ℝ)  ≤  R
  · rw [sub_div]
    have h1 : 0  ≤  (K : ℝ) ^ 2 / (2 * √R) * s / d := by positivity
    have h2 : ((K : ℝ) ^ 2 / 2 - K * R) / d  ≤  (K : ℝ) ^ 2 / (2 * d) - K := by
      have e : ((K : ℝ) ^ 2 / (2 * d) - K) * d = (K : ℝ) ^ 2 / 2 - K * d := by
        field_simp
      rw [div_le_iff₀ (by linarith), e]
      nlinarith
    linarith [Tsum_lower hd K]
  · push_neg at hDR
    have hlt : √R < s := by
      have : √R < √(d : ℝ) := Real.sqrt_lt_sqrt hR.le hDR
      rwa [← hsd, Real.sqrt_sq hs] at this
    have hnum : ((K : ℝ) ^ 2 / 2 - K * R) - (K : ℝ) ^ 2 / (2 * √R) * s  ≤  0 := by
      have : (K : ℝ) ^ 2 / 2  ≤  (K : ℝ) ^ 2 / (2 * √R) * s := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (K : ℝ)]
      nlinarith [mul_nonneg hK hR.le]
    exact le_trans (div_nonpos_of_nonpos_of_nonneg hnum (by linarith)) (Tsum_nonneg K d)

noncomputable def f32 (n : ℕ) : ℝ := ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹

lemma f32_nonneg (n : ℕ) : 0  ≤  f32 n := by unfold f32; positivity

lemma summable_f32 : Summable f32 :=
  Real.summable_nat_rpow_inv.2 (by norm_num)

lemma vf_sqrt_le {p : ℕ} (hp : p.Prime) : vf p * √(p : ℝ) / p  ≤  4 * f32 p := by
  have h2 : (2 : ℝ)  ≤  p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have e : (p : ℝ) ^ ((3 : ℝ) / 2) = p * √(p : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  unfold f32 vf
  rw [e]
  set t := √(p : ℝ) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hp0
  have htt : t * t = p := Real.mul_self_sqrt hp0.le
  have h1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
  have lhs : (p : ℝ) / ((p : ℝ) - 1) ^ 2 * t / p = t / ((p : ℝ) - 1) ^ 2 := by
    field_simp
  rw [lhs, ← div_eq_mul_inv, div_le_div_iff₀ h1 (by positivity)]
  nlinarith

noncomputable def B0 : ℝ := Real.exp (4 * ∑' n, f32 n)

lemma B_le (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    ∏ p ∈ A, (vf p * √(p : ℝ) / p + wf p)  ≤  B0 := by
  calc ∏ p ∈ A, (vf p * √(p : ℝ) / p + wf p)  ≤  ∏ p ∈ A, Real.exp (4 * f32 p) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have := vf_nonneg (hA p hp); have := wf_nonneg (hA p hp); positivity
        · intro p hp
          have h1 := vf_div_add_wf (hA p hp)
          have h2 := vf_sqrt_le (hA p hp)
          have h3 : 0  ≤  vf p / p := by
            have := vf_nonneg (hA p hp); positivity
          linarith [Real.add_one_le_exp (4 * f32 p)]
    _ = Real.exp (∑ p ∈ A, 4 * f32 p) := (Real.exp_sum _ _).symm
    _  ≤  B0 := by
        unfold B0
        apply Real.exp_le_exp.2
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact summable_f32.sum_le_tsum A (fun n _ => f32_nonneg n)

lemma Qz_nonneg (q : ℕ) (z : ℝ) : 0  ≤  Qz q z := by
  unfold Qz
  refine prod_nonneg fun p hp => ?_
  have h2 : (2 : ℝ)  ≤  p := by exact_mod_cast (prime_of_mem_primesLT (mem_filter.1 hp).1).two_le
  exact div_nonneg (by linarith) (by linarith)

lemma main_lower (q : ℕ) (z : ℝ) (K : ℕ) {R : ℝ} (hR : 0 < R) :
    Qz q z * (((K : ℝ) ^ 2 / 2 - K * R) - (K : ℝ) ^ 2 / (2 * √R) * B0)  ≤ 
      ∑ h ∈ Ico 1 K, ((K : ℝ) - h) * S2 z (h * q) := by
  set A := (primesLT z).filter (fun p => ¬ p ∣ q) with hAdef
  have hA : ∀ p ∈ A, p.Prime := fun p hp => prime_of_mem_primesLT (mem_filter.1 hp).1
  have hQ := Qz_nonneg q z
  set a : ℝ := (K : ℝ) ^ 2 / 2 - K * R with ha
  set b : ℝ := (K : ℝ) ^ 2 / (2 * √R) with hbdef
  have hb : 0  ≤  b := by positivity

  have hsum : ∑ h ∈ Ico 1 K, ((K : ℝ) - h) * S2 z (h * q) =
      Qz q z * ∑ r ∈ A.powerset, (∏ p ∈ r, vf p) * (∏ p ∈ A \ r, wf p) * Tsum K (∏ p ∈ r, p) := by
    have e : ∀ h ∈ Ico 1 K, ((K : ℝ) - h) * S2 z (h * q) = Qz q z * ∑ r ∈ A.powerset,
        (∏ p ∈ r, vf p) * (∏ p ∈ A \ r, wf p) *
          (if (∏ p ∈ r, p) ∣ h then ((K : ℝ) - h) else 0) := by
      intro h _
      rw [S2_expand]
      simp only [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [sum_congr rfl e, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [Tsum, mul_sum]
  rw [hsum]
  apply mul_le_mul_of_nonneg_left _ hQ
  have hB := B_le A hA
  have hB0 : 0  ≤  ∏ p ∈ A, (vf p * √(p : ℝ) / p + wf p) := prod_nonneg fun p hp => by
    have := vf_nonneg (hA p hp); have := wf_nonneg (hA p hp); positivity
  calc a - b * B0  ≤  a - b * ∏ p ∈ A, (vf p * √(p : ℝ) / p + wf p) := by
        nlinarith [mul_le_mul_of_nonneg_left hB hb]
    _ = a * ∏ p ∈ A, (vf p / p + wf p) - b * ∏ p ∈ A, (vf p * √(p : ℝ) / p + wf p) := by
        rw [prod_congr rfl (fun p hp => vf_div_add_wf (hA p hp)), prod_const_one, mul_one]
    _ = ∑ r ∈ A.powerset, (a * (∏ p ∈ r, (vf p / p)) * (∏ p ∈ A \ r, wf p) -
          b * (∏ p ∈ r, (vf p * √(p : ℝ) / p)) * (∏ p ∈ A \ r, wf p)) := by
        rw [prod_add, prod_add, sum_sub_distrib, mul_sum, mul_sum]
        congr 1 <;> refine sum_congr rfl fun r _ => ?_ <;> ring
    _  ≤  ∑ r ∈ A.powerset, (∏ p ∈ r, vf p) * (∏ p ∈ A \ r, wf p) * Tsum K (∏ p ∈ r, p) := by
        apply sum_le_sum
        intro r hr
        have hr' : ∀ p ∈ r, p.Prime := fun p hp => hA p (mem_powerset.1 hr hp)
        have hd : 1  ≤  ∏ p ∈ r, p := Nat.one_le_iff_ne_zero.2
          (prod_ne_zero_iff.2 fun p hp => (hr' p hp).ne_zero)
        have hs0 : 0  ≤  ∏ p ∈ r, √(p : ℝ) := prod_nonneg fun p _ => Real.sqrt_nonneg _
        have hsd : (∏ p ∈ r, √(p : ℝ)) ^ 2 = ((∏ p ∈ r, p : ℕ) : ℝ) := by
          rw [← prod_pow, Nat.cast_prod]
          exact prod_congr rfl fun p _ => Real.sq_sqrt (Nat.cast_nonneg _)
        have hT := Tsum_lower2 hd K hs0 hsd hR
        have hVW : 0  ≤  (∏ p ∈ r, vf p) * (∏ p ∈ A \ r, wf p) :=
          mul_nonneg (prod_nonneg fun p hp => vf_nonneg (hr' p hp))
            (prod_nonneg fun p hp => wf_nonneg (hA p (mem_sdiff.1 hp).1))
        have key := mul_le_mul_of_nonneg_left hT hVW
        refine le_trans (le_of_eq ?_) key
        rw [prod_div_distrib, prod_div_distrib, prod_mul_distrib, Nat.cast_prod]
        have hdpos : (0 : ℝ) < ∏ p ∈ r, (p : ℝ) :=
          prod_pos fun p hp => by exact_mod_cast (hr' p hp).pos
        rw [ha, hbdef]
        field_simp

theorem lemma2_finite : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ (q : ℕ) (z : ℝ) (K : ℕ), 1  ≤  q →
      (1 - δ K) * Qz q z * (K : ℝ) ^ 2 / 2  ≤  ∑ h ∈ Ico 1 K, ((K : ℝ) - h) * S2 z (h * q) := by
  refine ⟨fun K => 2 / √(K : ℝ) + B0 / √(√(K : ℝ)), ?_, ?_⟩
  · have h1 : Tendsto (fun K : ℕ => √(K : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun K : ℕ => √(√(K : ℝ))) atTop atTop := Real.tendsto_sqrt_atTop.comp h1
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop h1).add
      ((tendsto_const_nhds (x := B0)).div_atTop h2)
  · intro q z K _
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK; simp
    have hK1 : (1 : ℝ)  ≤  K := by exact_mod_cast hK
    set u := √(K : ℝ) with hu
    have hu0 : 0 < u := Real.sqrt_pos.2 (by linarith)
    have huu : u ^ 2 = K := Real.sq_sqrt (by linarith)
    have hL := main_lower q z K hu0
    refine le_trans (le_of_eq ?_) hL
    set v := √u
    have hv0 : 0 < v := Real.sqrt_pos.2 hu0
    rw [← huu]
    field_simp
    ring

lemma count_dvd_le (K d : ℕ) :
    (∑ h ∈ Ico 1 K, if d ∣ h then (1 : ℝ) else 0)  ≤  (K : ℝ) / d := by
  rw [sum_boole]
  have hsub : (Ico 1 K).filter (fun h => d ∣ h)  ⊆  (Ioc 0 K).filter (fun h => d ∣ h) := by
    intro h hh
    simp only [mem_filter, mem_Ico, mem_Ioc] at hh ⊢
    exact ⟨⟨by omega, by omega⟩, hh.2⟩
  have hc := card_le_card hsub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
  calc (((Ico 1 K).filter (fun h => d ∣ h)).card : ℝ)  ≤  ((K / d : ℕ) : ℝ) := by
        exact_mod_cast hc
    _  ≤  (K : ℝ) / d := Nat.cast_div_le

theorem sum_S2_le : ∃ C : ℝ, ∀ (q : ℕ) (z : ℝ) (K : ℕ), 1  ≤  q →
    ∑ h ∈ Ico 1 K, S2 z (h * q)  ≤  C * Qz q z * K := by
  refine ⟨1, fun q z K _ => ?_⟩
  set A := (primesLT z).filter (fun p => ¬ p ∣ q) with hAdef
  have hA : ∀ p ∈ A, p.Prime := fun p hp => prime_of_mem_primesLT (mem_filter.1 hp).1
  have hQ := Qz_nonneg q z
  have hsum : ∑ h ∈ Ico 1 K, S2 z (h * q) =
      Qz q z * ∑ r ∈ A.powerset, (∏ p ∈ r, vf p) * (∏ p ∈ A \ r, wf p) *
        ∑ h ∈ Ico 1 K, (if (∏ p ∈ r, p) ∣ h then (1 : ℝ) else 0) := by
    have e : ∀ h ∈ Ico 1 K, S2 z (h * q) = Qz q z * ∑ r ∈ A.powerset,
        (∏ p ∈ r, vf p) * (∏ p ∈ A \ r, wf p) *
          (if (∏ p ∈ r, p) ∣ h then (1 : ℝ) else 0) := by
      intro h _
      rw [S2_expand]
      congr 1
      refine sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [sum_congr rfl e, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
  rw [hsum, one_mul]
  apply mul_le_mul_of_nonneg_left _ hQ
  calc ∑ r ∈ A.powerset, (∏ p ∈ r, vf p) * (∏ p ∈ A \ r, wf p) *
        ∑ h ∈ Ico 1 K, (if (∏ p ∈ r, p) ∣ h then (1 : ℝ) else 0)
       ≤  ∑ r ∈ A.powerset, (∏ p ∈ r, vf p) * (∏ p ∈ A \ r, wf p) *
          ((K : ℝ) / ((∏ p ∈ r, p : ℕ) : ℝ)) := by
        apply sum_le_sum
        intro r hr
        have hr' : ∀ p ∈ r, p.Prime := fun p hp => hA p (mem_powerset.1 hr hp)
        have hVW : 0  ≤  (∏ p ∈ r, vf p) * (∏ p ∈ A \ r, wf p) :=
          mul_nonneg (prod_nonneg fun p hp => vf_nonneg (hr' p hp))
            (prod_nonneg fun p hp => wf_nonneg (hA p (mem_sdiff.1 hp).1))
        exact mul_le_mul_of_nonneg_left (count_dvd_le K _) hVW
    _ = (K : ℝ) * ∑ r ∈ A.powerset, (∏ p ∈ r, (vf p / p)) * ∏ p ∈ A \ r, wf p := by
        rw [mul_sum]
        refine sum_congr rfl fun r hr => ?_
        rw [prod_div_distrib, Nat.cast_prod]
        ring
    _ = (K : ℝ) * ∏ p ∈ A, (vf p / p + wf p) := by rw [prod_add]
    _ = K := by
        rw [prod_congr rfl (fun p hp => vf_div_add_wf (hA p hp)), prod_const_one, mul_one]

end Erdos971
end

section
open Real Finset Filter Topology

namespace Erdos971

noncomputable def Mplus (q u h : ℕ) : ℕ :=
  ((Icc 1 ⌊xq q⌋₊).filter (fun p : ℕ => p.Prime ∧ zq q u < (p : ℝ) ∧ p + h * q  ≤  ⌊xq q⌋₊ ∧
    Nat.Coprime (p + h * q) (Pz (zq q u)))).card

noncomputable def Mminus (q u h : ℕ) : ℕ :=
  ((Icc 1 ⌊xq q⌋₊).filter (fun p : ℕ => p.Prime ∧ h * q < p ∧
    Nat.Coprime (p - h * q) (Pz (zq q u)))).card

noncomputable def Qtrip (q u h k : ℕ) : ℕ :=
  ((Icc 1 ⌊xq q⌋₊).filter (fun n => Nat.Coprime (n * (n + h) * (n + k)) (Pz (zq q u)))).card

lemma mem_primesLT_sv {z : ℝ} {p : ℕ} : p ∈ primesLT z ↔ p.Prime ∧ (p : ℝ) < z := by
  unfold primesLT
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  exact Nat.lt_ceil.mpr h.2

lemma one_sub_inv_pos_sv {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have : (2 : ℝ)  ≤  p := by exact_mod_cast hp.two_le
  rw [sub_pos, div_lt_one (by linarith)]; linarith

lemma V_pos (z : ℝ) : 0 < V z := by
  unfold V
  exact Finset.prod_pos fun p hp => one_sub_inv_pos_sv (mem_primesLT_sv.mp hp).1

lemma Pz_pos (z : ℝ) : 0 < Pz z := by
  unfold Pz
  exact Finset.prod_pos fun p hp => (mem_primesLT_sv.mp hp).1.pos

lemma dvd_Pz {z : ℝ} {p : ℕ} (hp : p ∈ primesLT z) : p ∣ Pz z :=
  Finset.dvd_prod_of_mem _ hp

lemma prime_dvd_Pz {z : ℝ} {p : ℕ} (hp : p.Prime) (h : p ∣ Pz z) : p ∈ primesLT z := by
  unfold Pz at h
  obtain ⟨a, ha, hpa⟩ := hp.prime.exists_mem_finset_dvd h
  have ha' := (mem_primesLT_sv.mp ha).1
  rw [(Nat.prime_dvd_prime_iff_eq hp ha').mp hpa]; exact ha

lemma Pz_squarefree (z : ℝ) : Squarefree (Pz z) := by
  unfold Pz
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (mem_primesLT_sv.mp ha).1 (mem_primesLT_sv.mp hb).1).mpr hab)
  · intro p hp; exact (mem_primesLT_sv.mp hp).1.prime.squarefree

lemma sqf_of_mem_divisors {z : ℝ} {d : ℕ} (hd : d ∈ (Pz z).divisors) : Squarefree d :=
  (Pz_squarefree z).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)

lemma primeFactors_sub {z : ℝ} {d : ℕ} (hd : d ∈ (Pz z).divisors) {p : ℕ}
    (hp : p ∈ d.primeFactors) : p ∈ primesLT z :=
  prime_dvd_Pz (Nat.prime_of_mem_primeFactors hp)
    ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hd))

lemma totient_sqf {d : ℕ} (hd : Squarefree d) :
    (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hd] at h1
  have hd0 : d ≠ 0 := hd.ne_zero
  have h2 : d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
    rw [mul_comm] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) h1
  rw [h2, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp

lemma V_split {z w : ℝ} (hwz : w < z) :
    V z = V w * ∏ p ∈ (primesLT z).filter (fun p : ℕ => w  ≤  (p : ℝ)), (1 - 1 / (p : ℝ)) := by
  unfold V
  rw [← Finset.prod_filter_not_mul_prod_filter (primesLT z) (fun p : ℕ => w  ≤  (p : ℝ))]
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, mem_primesLT_sv, not_le]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hwz⟩, h3⟩

lemma dimcond : ∃ K : ℝ, 1  ≤  K ∧ ∀ z : ℝ, 2  ≤  z → ∀ g : ℕ → ℝ,
    (∀ p ∈ primesLT z, (1 - 1 / (p : ℝ)) ^ 5  ≤  1 - g p) →
    ∀ w : ℝ, 2  ≤  w → w < z →
      ∏ p ∈ (primesLT z).filter (fun p : ℕ => w  ≤  (p : ℝ)), (1 - g p)⁻¹
         ≤  K * (Real.log z / Real.log w) ^ (5 : ℝ) := by
  obtain ⟨c, C, hc, hM⟩ := mertens_product
  refine ⟨max 1 ((C / c) ^ 5), le_max_left _ _, ?_⟩
  intro z hz g hg w hw hwz
  set F := (primesLT z).filter (fun p : ℕ => w  ≤  (p : ℝ))
  set P := ∏ p ∈ F, (1 - 1 / (p : ℝ)) with hP
  have hPpos : 0 < P := Finset.prod_pos fun p hp =>
    one_sub_inv_pos_sv (mem_primesLT_sv.mp (Finset.mem_filter.mp hp).1).1
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have h1 : ∏ p ∈ F, (1 - g p)⁻¹  ≤  ∏ p ∈ F, ((1 - 1 / (p : ℝ)) ^ 5)⁻¹ := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have := one_sub_inv_pos_sv (mem_primesLT_sv.mp (Finset.mem_filter.mp hp).1).1
      have h := hg p (Finset.mem_filter.mp hp).1
      exact inv_nonneg.mpr (lt_of_lt_of_le (by positivity) h).le
    · intro p hp
      have := one_sub_inv_pos_sv (mem_primesLT_sv.mp (Finset.mem_filter.mp hp).1).1
      exact inv_anti₀ (by positivity) (hg p (Finset.mem_filter.mp hp).1)
  have h2 : ∏ p ∈ F, ((1 - 1 / (p : ℝ)) ^ 5)⁻¹ = (P⁻¹) ^ 5 := by
    rw [Finset.prod_inv_distrib, Finset.prod_pow, inv_pow]
  have hsplit := V_split hwz
  have hVw := hM w hw
  have hVz := hM z hz
  have hVwpos := V_pos w
  have hCpos : 0 < C := by
    have := lt_of_lt_of_le hVwpos hVw.2
    exact (div_pos_iff_of_pos_right hlw).mp this

  have h3 : P⁻¹  ≤  C / c * (Real.log z / Real.log w) := by
    have hPe : P = V z / V w := by rw [hsplit, hP]; field_simp; rfl
    rw [hPe, inv_div, div_le_iff₀ (V_pos z)]
    calc V w  ≤  C / Real.log w := hVw.2
      _ = C / c * (Real.log z / Real.log w) * (c / Real.log z) := by field_simp
      _  ≤  C / c * (Real.log z / Real.log w) * V z := by
          apply mul_le_mul_of_nonneg_left hVz.1; positivity
  rw [h2] at h1
  refine h1.trans ?_
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc (P⁻¹) ^ 5  ≤  (C / c * (Real.log z / Real.log w)) ^ 5 :=
        pow_le_pow_left₀ (by positivity) h3 5
    _ = (C / c) ^ 5 * (Real.log z / Real.log w) ^ 5 := by ring
    _  ≤  max 1 ((C / c) ^ 5) * (Real.log z / Real.log w) ^ 5 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

noncomputable def Rem {ι : Type} (z D : ℝ) (A : Finset ι) (f : ι → ℕ) (g : ℕ → ℝ) (X : ℝ) : ℝ :=
  ∑ d ∈ (Pz z).divisors.filter (fun d : ℕ => (d : ℝ)  ≤  D),
    |((A.filter (fun i => d ∣ f i)).card : ℝ) - X * ∏ p ∈ d.primeFactors, g p|

lemma FL_setup : ∃ η : ℝ → ℝ, Tendsto (fun s => s * η s) atTop (𝓝 0) ∧ ∃ s₀ : ℝ,
    ∀ z s : ℝ, 2  ≤  z → s₀  ≤  s →
    ∀ {ι : Type} (A : Finset ι) (f : ι → ℕ) (g : ℕ → ℝ) (X : ℝ), 0  ≤  X →
      (∀ p ∈ primesLT z, 0  ≤  g p ∧ g p < 1) →
      (∀ p ∈ primesLT z, (1 - 1 / (p : ℝ)) ^ 5  ≤  1 - g p) →
      ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ)
           ≤  X * (∏ p ∈ primesLT z, (1 - g p)) * (1 + η s) + Rem z (z ^ s) A f g X ∧
        X * (∏ p ∈ primesLT z, (1 - g p)) * (1 - η s) - Rem z (z ^ s) A f g X
           ≤  ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ) := by
  obtain ⟨K, hK, hdim⟩ := dimcond
  obtain ⟨η, hη, s₀, hFL⟩ := fundamental_lemma 5 K (by norm_num) hK
  refine ⟨η, hη, s₀, ?_⟩
  intro z s hz hs ι A f g X hX hg hg5
  exact hFL z s hz hs A f g X hX hg (hdim z hz g hg5)

lemma level_eq {x : ℝ} (hx : 0  ≤  x) {u : ℕ} (hu : u ≠ 0) (a : ℝ) :
    (x ^ ((1 : ℝ) / u)) ^ ((u : ℝ) * a) = x ^ a := by
  rw [← Real.rpow_mul hx]
  congr 1
  have : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  field_simp

lemma xq_nonneg_sv (q : ℕ) : 0  ≤  xq q := by
  unfold xq
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)

lemma abs_floor_sub_le {y : ℝ} (hy : 0  ≤  y) : |(⌊y⌋₊ : ℝ) - y|  ≤  1 := by
  rw [abs_le]
  constructor
  · linarith [Nat.lt_floor_add_one y]
  · linarith [Nat.floor_le hy]

lemma prod_inv_primeFactors {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, (1 / (p : ℝ)) = 1 / (d : ℝ) := by
  rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hd]

lemma divisors_filter_card_le (z D : ℝ) :
    (((Pz z).divisors.filter (fun d : ℕ => (d : ℝ)  ≤  D)).card : ℝ)  ≤  ⌊D⌋₊ := by
  have hsub : (Pz z).divisors.filter (fun d : ℕ => (d : ℝ)  ≤  D)  ⊆  Icc 1 ⌊D⌋₊ := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [Finset.mem_Icc]
    refine ⟨Nat.pos_of_mem_divisors hd.1, ?_⟩
    exact Nat.le_floor hd.2
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  exact_mod_cast (by omega : _  ≤  ⌊D⌋₊)

lemma mem_divisors_filter_le {z D : ℝ} {d : ℕ}
    (hd : d ∈ (Pz z).divisors.filter (fun d : ℕ => (d : ℝ)  ≤  D)) : d ∈ Icc 1 ⌊D⌋₊ := by
  rw [Finset.mem_filter] at hd
  rw [Finset.mem_Icc]
  exact ⟨Nat.pos_of_mem_divisors hd.1, Nat.le_floor hd.2⟩

lemma sum_Wc_le (q u : ℕ) (hq : 0 < q) :
    (∑ a ∈ reduced q, (Wc q u a : ℝ))
       ≤  (((Icc 1 ⌊xq q⌋₊).filter (fun n => Nat.Coprime n (Pz (zq q u)))).card : ℝ) := by
  set T := (Icc 1 ⌊xq q⌋₊).filter (fun n => Nat.Coprime n (Pz (zq q u)))
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun n => n % q) (s := T) (t := range q)
    (fun n _ => by simp only [Finset.coe_range, Set.mem_Iio]; exact Nat.mod_lt n hq)
  have hW : ∀ a ∈ reduced q, Wc q u a = (T.filter (fun n => n % q = a)).card := by
    intro a ha
    have ha' : a < q := by unfold reduced at ha; exact Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    unfold Wc
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro n _
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt ha']
  rw [← Nat.cast_sum]
  rw [Finset.sum_congr rfl hW]
  exact_mod_cast (Finset.sum_le_sum_of_subset (by
    intro a ha; unfold reduced at ha; exact (Finset.mem_filter.mp ha).1)).trans hfib.ge

lemma first_moment {η : ℝ → ℝ} {s₀ : ℝ}
    (hFL : ∀ z s : ℝ, 2  ≤  z → s₀  ≤  s →
    ∀ {ι : Type} (A : Finset ι) (f : ι → ℕ) (g : ℕ → ℝ) (X : ℝ), 0  ≤  X →
      (∀ p ∈ primesLT z, 0  ≤  g p ∧ g p < 1) →
      (∀ p ∈ primesLT z, (1 - 1 / (p : ℝ)) ^ 5  ≤  1 - g p) →
      ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ)
           ≤  X * (∏ p ∈ primesLT z, (1 - g p)) * (1 + η s) + Rem z (z ^ s) A f g X ∧
        X * (∏ p ∈ primesLT z, (1 - g p)) * (1 - η s) - Rem z (z ^ s) A f g X
           ≤  ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ))
    (q u : ℕ) (hq : 0 < q) (hu : u ≠ 0) (hz : 2  ≤  zq q u) (hs : s₀  ≤  (u : ℝ) / 4) :
    (∑ a ∈ reduced q, (Wc q u a : ℝ))
       ≤  (1 + η (u / 4)) * xq q * V (zq q u) + xq q ^ ((1 : ℝ) / 4) := by
  have hx := xq_nonneg_sv q
  have hlev : zq q u ^ ((u : ℝ) / 4) = xq q ^ ((1 : ℝ) / 4) := by
    unfold zq; rw [← level_eq hx hu (1 / 4)]; congr 1; ring
  obtain ⟨hup, -⟩ := hFL (zq q u) ((u : ℝ) / 4) hz hs (Icc 1 ⌊xq q⌋₊) id (fun p => 1 / (p : ℝ))
    (xq q) hx
    (fun p hp => by
      have h2 : (2 : ℝ)  ≤  p := by exact_mod_cast (mem_primesLT_sv.mp hp).1.two_le
      exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩)
    (fun p hp => by
      have := one_sub_inv_pos_sv (mem_primesLT_sv.mp hp).1
      have h1 : 1 - 1 / (p : ℝ)  ≤  1 := by
        have : (0 : ℝ)  ≤  1 / p := by positivity
        linarith
      calc (1 - 1 / (p : ℝ)) ^ 5  ≤  (1 - 1 / (p : ℝ)) ^ 1 :=
            pow_le_pow_of_le_one this.le h1 (by norm_num)
        _ = _ := pow_one _)
  have hR : Rem (zq q u) (zq q u ^ ((u : ℝ) / 4)) (Icc 1 ⌊xq q⌋₊) id (fun p => 1 / (p : ℝ)) (xq q)
       ≤  xq q ^ ((1 : ℝ) / 4) := by
    unfold Rem
    rw [hlev]
    have hD : 0  ≤  xq q ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hx _
    refine le_trans ?_ ((divisors_filter_card_le (zq q u) _).trans (Nat.floor_le hD))
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    apply Finset.sum_le_sum
    intro d hd
    have hd1 := (Finset.mem_filter.mp hd).1
    have hsq := sqf_of_mem_divisors hd1
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd1
    rw [prod_inv_primeFactors hsq]
    have hcount : ((Icc 1 ⌊xq q⌋₊).filter (fun i => d ∣ id i)).card = ⌊xq q / d⌋₊ := by
      rw [Nat.floor_div_natCast, ← Nat.card_multiples']
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, id]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
    rw [hcount, mul_one_div]
    exact abs_floor_sub_le (by positivity)
  have hVg : ∏ p ∈ primesLT (zq q u), (1 - 1 / (p : ℝ)) = V (zq q u) := rfl
  have hW : (∑ a ∈ reduced q, (Wc q u a : ℝ))
       ≤  (((Icc 1 ⌊xq q⌋₊).filter (fun n => Nat.Coprime (id n) (Pz (zq q u)))).card : ℝ) :=
    sum_Wc_le q u hq
  rw [hVg] at hup
  have e : xq q * V (zq q u) * (1 + η ((u : ℝ) / 4)) = (1 + η (u / 4)) * xq q * V (zq q u) := by
    ring
  linarith

def F3 (H K n : ℕ) : ℕ := n * (n + H) * (n + K)

def rho (H K d : ℕ) : ℕ := ((range d).filter (fun r => d ∣ F3 H K r)).card

lemma dvd_F3_iff (H K d n : ℕ) :
    d ∣ F3 H K n ↔ (n : ZMod d) * ((n : ZMod d) + H) * ((n : ZMod d) + K) = 0 := by
  rw [← ZMod.natCast_eq_zero_iff]; unfold F3; push_cast; rfl

lemma dvd_F3_mod (H K d n : ℕ) : d ∣ F3 H K n ↔ d ∣ F3 H K (n % d) := by
  rw [dvd_F3_iff, dvd_F3_iff, ZMod.natCast_mod]

lemma rho_le (H K d : ℕ) : rho H K d  ≤  d := by
  unfold rho
  exact (Finset.card_filter_le _ _).trans (Finset.card_range d).le

lemma rho_eq_card_zmod (H K d : ℕ) [NeZero d] :
    rho H K d = (univ.filter (fun x : ZMod d => x * (x + H) * (x + K) = 0)).card := by
  unfold rho
  refine Finset.card_nbij' (fun r : ℕ => ((r : ℕ) : ZMod d)) (fun x : ZMod d => x.val) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact (dvd_F3_iff H K d r).mp hr.2
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [dvd_F3_iff, ZMod.natCast_zmod_val]; exact hx
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hr
    simp only [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt hr.1
  · intro x _
    simp only [ZMod.natCast_zmod_val]

lemma rho_mul (H K m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) :
    rho H K (m * n) = rho H K m * rho H K n := by
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  rw [rho_eq_card_zmod, rho_eq_card_zmod, rho_eq_card_zmod, ← Finset.card_product,
    ← Finset.filter_product, Finset.univ_product_univ]
  apply Finset.card_equiv (ZMod.chineseRemainder hmn).toEquiv
  intro x
  set e := ZMod.chineseRemainder hmn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have key : e (x * (x + H) * (x + K)) = e x * (e x + H) * (e x + K) := by
    simp only [map_mul, map_add, map_natCast]
  have h0 : x * (x + H) * (x + K) = 0 ↔ e (x * (x + H) * (x + K)) = 0 :=
    (map_eq_zero_iff e e.injective).symm
  rw [h0, key, Prod.ext_iff]
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Prod.fst_mul, Prod.fst_add,
    Prod.fst_natCast, Prod.snd_mul, Prod.snd_add, Prod.snd_natCast, Prod.fst_zero, Prod.snd_zero]

lemma rho_one (H K : ℕ) : rho H K 1 = 1 := by
  simp [rho]

lemma rho_prod (H K : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    rho H K (∏ p ∈ s, p) = ∏ p ∈ s, rho H K p := by
  induction s using Finset.induction_on with
  | empty => simp [rho_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hpa := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [rho_mul H K a _ hpa.pos (Finset.prod_pos fun p hp => (hs' p hp).pos), ih hs']
    apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.coprime_primes hpa (hs' p hp)).mpr (fun h => ha (h ▸ hp))

lemma rho_prime (H K p : ℕ) (hp : p.Prime) : rho H K p = nu3 H K p := by
  haveI := Fact.mk hp
  rw [rho_eq_card_zmod]
  have h1 : (univ.filter (fun x : ZMod p => x * (x + H) * (x + K) = 0))
      = ({0, -(H : ZMod p), -(K : ZMod p)} : Finset (ZMod p)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mul_eq_zero, add_eq_zero_iff_eq_neg]
    tauto
  have h2 : ({0, -(H : ZMod p), -(K : ZMod p)} : Finset (ZMod p))
      = ({0, H % p, K % p} : Finset ℕ).image (fun r : ℕ => -(r : ZMod p)) := by
    simp [Finset.image_insert, ZMod.natCast_mod]
  rw [h1, h2, Finset.card_image_of_injOn]
  · rfl
  · intro a ha b hb hab
    have hlt : ∀ c ∈ (({0, H % p, K % p} : Finset ℕ) : Set ℕ), c < p := by
      intro c hc
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl | rfl
      · exact hp.pos
      · exact Nat.mod_lt _ hp.pos
      · exact Nat.mod_lt _ hp.pos
    simp only [neg_inj] at hab
    have := (ZMod.natCast_eq_natCast_iff' a b p).mp hab
    rwa [Nat.mod_eq_of_lt (hlt a ha), Nat.mod_eq_of_lt (hlt b hb)] at this

lemma nu3_le (H K p : ℕ) (hp : 0 < p) : nu3 H K p  ≤  p := by
  unfold nu3
  calc ({0, H % p, K % p} : Finset ℕ).card  ≤  (range p).card := by
        apply Finset.card_le_card
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rw [Finset.mem_range]
        rcases hc with rfl | rfl | rfl
        · exact hp
        · exact Nat.mod_lt _ hp
        · exact Nat.mod_lt _ hp
    _ = p := Finset.card_range p

lemma nu3_le_three (H K p : ℕ) : nu3 H K p  ≤  3 := Finset.card_le_three

lemma count_periodic (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (hd : 0 < d)
    (hP : ∀ n, P (n + d) ↔ P n) (M : ℕ) :
    (M / d) * ((range d).filter P).card  ≤  ((range M).filter P).card ∧
      ((range M).filter P).card  ≤  (M / d) * ((range d).filter P).card + ((range d).filter P).card := by
  have hper : Function.Periodic P d := fun n => propext (hP n)
  have hIco : ∀ a, ((Ico a (a + d)).filter P).card = ((range d).filter P).card := by
    intro a
    rw [Nat.filter_Ico_card_eq_of_periodic a d P hper, Nat.count_eq_card_filter_range]
  have hmul : ∀ k, ((range (d * k)).filter P).card = k * ((range d).filter P).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show d * (k + 1) = d * k + d by ring, Finset.range_eq_Ico,
        ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (d * k)) (Nat.le_add_right _ d),
        Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
        ← Finset.range_eq_Ico, ih, hIco]
      ring
  have hsplit : ((range M).filter P).card = ((range (d * (M / d))).filter P).card
      + ((Ico (d * (M / d)) M).filter P).card := by
    rw [Finset.range_eq_Ico,
      ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (d * (M / d))) (Nat.mul_div_le M d),
      Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      ← Finset.range_eq_Ico]
  have htail : ((Ico (d * (M / d)) M).filter P).card  ≤  ((range d).filter P).card := by
    rw [← hIco (d * (M / d))]
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    apply Finset.Ico_subset_Ico_right
    have := Nat.div_add_mod M d
    have := Nat.mod_lt M hd
    linarith
  rw [hsplit, hmul]
  constructor <;> omega

lemma pow5_nu {p ν : ℕ} (hp : p.Prime) (h3 : ν  ≤  3) (hνp : ν < p) :
    (1 - 1 / (p : ℝ)) ^ 5  ≤  1 - (ν : ℝ) / p := by
  have h2 := hp.two_le
  rcases Nat.lt_or_ge p 5 with h | h
  · interval_cases p
    · have : ν  ≤  1 := by omega
      have : (ν : ℝ)  ≤  1 := by exact_mod_cast this
      norm_num; linarith
    · have : ν  ≤  2 := by omega
      have : (ν : ℝ)  ≤  2 := by exact_mod_cast this
      norm_num; linarith
    · exact absurd hp (by norm_num)
  · have hp5 : (5 : ℝ)  ≤  p := by exact_mod_cast h
    have hν : (ν : ℝ)  ≤  3 := by exact_mod_cast h3
    have hpos : (0 : ℝ) < p := by linarith
    have e1 : (1 - 1 / (p : ℝ)) ^ 5 = (p - 1) ^ 5 / p ^ 5 := by field_simp
    have e2 : 1 - (ν : ℝ) / p  ≥  1 - 3 / p := by
      have : (ν : ℝ) / p  ≤  3 / p := div_le_div_of_nonneg_right hν hpos.le
      linarith
    have e3 : 1 - 3 / (p : ℝ) = (p - 3) * p ^ 4 / p ^ 5 := by field_simp
    rw [e1]
    refine le_trans ?_ e2
    rw [e3]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg (pow_nonneg hpos.le 3) (sub_nonneg.mpr hp5), pow_nonneg hpos.le 2]

lemma pow5_pair {p : ℕ} (hp : 3  ≤  p) :
    (1 - 1 / (p : ℝ)) ^ 5  ≤  1 - 1 / ((p : ℝ) - 1) := by
  have hp3 : (3 : ℝ)  ≤  p := by exact_mod_cast hp
  have h0 : 0  ≤  1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have h1 : 1 - 1 / (p : ℝ)  ≤  1 := by
    have : (0 : ℝ)  ≤  1 / p := by positivity
    linarith
  calc (1 - 1 / (p : ℝ)) ^ 5  ≤  (1 - 1 / (p : ℝ)) ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
    _  ≤  1 - 1 / ((p : ℝ) - 1) := by
      have hp1 : (0 : ℝ) < p - 1 := by linarith
      rw [div_eq_inv_mul, div_eq_inv_mul]
      have ep : (p : ℝ)⁻¹ = 1 / p := by ring
      field_simp
      nlinarith

lemma count_F3 (H K d : ℕ) (hd : 0 < d) {x : ℝ} (hx : 0  ≤  x) :
    |(((range (⌊x⌋₊ + 1)).filter (fun n => d ∣ F3 H K n)).card : ℝ)
        - x * ((rho H K d : ℝ) / d)|  ≤  2 * rho H K d := by
  have hper : ∀ n, d ∣ F3 H K (n + d) ↔ d ∣ F3 H K n := by
    intro n; rw [dvd_F3_mod, Nat.add_mod_right, ← dvd_F3_mod]
  obtain ⟨h1, h2⟩ := count_periodic (fun n => d ∣ F3 H K n) d hd hper (⌊x⌋₊ + 1)
  set M := ⌊x⌋₊ + 1 with hM
  set c := ((range M).filter (fun n => d ∣ F3 H K n)).card
  have hρ : ((range d).filter (fun n => d ∣ F3 H K n)).card = rho H K d := rfl
  rw [hρ] at h1 h2
  set ρ := rho H K d
  set k := M / d
  have hkM : d * k  ≤  M := Nat.mul_div_le M d
  have hMk : M < d * k + d := by
    show M < d * (M / d) + d
    have := Nat.div_add_mod M d
    have := Nat.mod_lt M hd
    linarith
  have hxM : x < (M : ℝ) := by rw [hM]; push_cast; exact Nat.lt_floor_add_one x
  have hMx : (M : ℝ)  ≤  x + 1 := by rw [hM]; push_cast; linarith [Nat.floor_le hx]
  have hdR : (1 : ℝ)  ≤  d := by exact_mod_cast hd
  have hkM' : (d : ℝ) * k  ≤  M := by exact_mod_cast hkM
  have hMk' : (M : ℝ) < d * k + d := by exact_mod_cast hMk
  have h1' : (k : ℝ) * ρ  ≤  c := by exact_mod_cast h1
  have h2' : (c : ℝ)  ≤  k * ρ + ρ := by exact_mod_cast h2
  have hρ0 : (0 : ℝ)  ≤  ρ := Nat.cast_nonneg _
  have up : (d : ℝ) * c  ≤  x * ρ + 2 * d * ρ := by
    have a1 : (d : ℝ) * c  ≤  d * (k * ρ + ρ) := mul_le_mul_of_nonneg_left h2' (by linarith)
    have a2 : (d : ℝ) * k * ρ  ≤  (x + 1) * ρ := mul_le_mul_of_nonneg_right (hkM'.trans hMx) hρ0
    nlinarith
  have lo : x * ρ - d * ρ  ≤  (d : ℝ) * c := by
    have a1 : (d : ℝ) * (k * ρ)  ≤  d * c := mul_le_mul_of_nonneg_left h1' (by linarith)
    have a2 : (x - d) * ρ  ≤  (d * k) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ0
    nlinarith
  have hdpos : (0 : ℝ) < d := by linarith
  rw [abs_le]
  constructor
  · have : x * ((ρ : ℝ) / d) = x * ρ / d := by ring
    rw [this]
    have : (x * ρ - d * ρ) / d  ≤  c := by rw [div_le_iff₀ hdpos]; linarith
    have e : (x * ρ - d * ρ) / d = x * ρ / d - ρ := by field_simp
    rw [e] at this
    linarith
  · have : x * ((ρ : ℝ) / d) = x * ρ / d := by ring
    rw [this]
    have : (c : ℝ)  ≤  (x * ρ + 2 * d * ρ) / d := by rw [le_div_iff₀ hdpos]; linarith
    have e : (x * ρ + 2 * d * ρ) / d = x * ρ / d + 2 * ρ := by field_simp
    rw [e] at this
    linarith

lemma prod_nu (H K d : ℕ) (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, ((nu3 H K p : ℝ) / p) = (rho H K d : ℝ) / d := by
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hd]
  congr 2
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  rw [rho_prod H K _ (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  exact Finset.prod_congr rfl fun p hp => (rho_prime H K p (Nat.prime_of_mem_primeFactors hp)).symm

lemma Vg3 (z : ℝ) (H K : ℕ) :
    ∏ p ∈ primesLT z, (1 - (nu3 H K p : ℝ) / p) = V z ^ 3 * S3 z H K := by
  unfold V S3
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have := one_sub_inv_pos_sv (mem_primesLT_sv.mp hp).1
  field_simp

lemma triple_bound {η : ℝ → ℝ} {s₀ : ℝ}
    (hFL : ∀ z s : ℝ, 2  ≤  z → s₀  ≤  s →
    ∀ {ι : Type} (A : Finset ι) (f : ι → ℕ) (g : ℕ → ℝ) (X : ℝ), 0  ≤  X →
      (∀ p ∈ primesLT z, 0  ≤  g p ∧ g p < 1) →
      (∀ p ∈ primesLT z, (1 - 1 / (p : ℝ)) ^ 5  ≤  1 - g p) →
      ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ)
           ≤  X * (∏ p ∈ primesLT z, (1 - g p)) * (1 + η s) + Rem z (z ^ s) A f g X ∧
        X * (∏ p ∈ primesLT z, (1 - g p)) * (1 - η s) - Rem z (z ^ s) A f g X
           ≤  ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ))
    (q u H K : ℕ) (s : ℝ) (hz : 2  ≤  zq q u) (hs : s₀  ≤  s) (hη : η s  ≤  1) :
    (Qtrip q u H K : ℝ)
       ≤  2 * xq q * V (zq q u) ^ 3 * S3 (zq q u) H K + 2 * (zq q u ^ s) ^ 2 := by
  set z := zq q u with hzdef
  have hx := xq_nonneg_sv q
  have hD : 0  ≤  z ^ s := Real.rpow_nonneg (by linarith) s
  have hQ : Qtrip q u H K
      = ((Icc 1 ⌊xq q⌋₊).filter (fun n => Nat.Coprime (F3 H K n) (Pz z))).card := rfl
  by_cases hdeg : ∃ p ∈ primesLT z, p  ≤  nu3 H K p
  · obtain ⟨p, hp, hle⟩ := hdeg
    have hpp := (mem_primesLT_sv.mp hp).1
    have hνeq : nu3 H K p = p := le_antisymm (nu3_le H K p hpp.pos) hle
    have hrho : rho H K p = p := (rho_prime H K p hpp).trans hνeq
    have hfull : (range p).filter (fun r => p ∣ F3 H K r) = range p := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      rw [Finset.card_range]; exact hrho.ge
    have hzero : Qtrip q u H K = 0 := by
      rw [hQ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n _ hcop
      have h1 : p ∣ F3 H K n := by
        rw [dvd_F3_mod]
        have : n % p ∈ (range p).filter (fun r => p ∣ F3 H K r) := by
          rw [hfull, Finset.mem_range]; exact Nat.mod_lt n hpp.pos
        exact (Finset.mem_filter.mp this).2
      have h2 : p ∣ Pz z := dvd_Pz hp
      exact hpp.not_dvd_one (Nat.Coprime.gcd_eq_one hcop ▸ Nat.dvd_gcd h1 h2)
    have hS3 : S3 z H K = 0 := by
      unfold S3
      apply Finset.prod_eq_zero hp
      rw [hνeq]
      have : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      rw [div_self this, sub_self, zero_div]
    rw [hzero, hS3]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    positivity
  · push_neg at hdeg
    have hg : ∀ p ∈ primesLT z, 0  ≤  (nu3 H K p : ℝ) / p ∧ (nu3 H K p : ℝ) / p < 1 := by
      intro p hp
      have hpp := (mem_primesLT_sv.mp hp).1
      have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one hpR]; exact_mod_cast hdeg p hp
    have hg5 : ∀ p ∈ primesLT z, (1 - 1 / (p : ℝ)) ^ 5  ≤  1 - (nu3 H K p : ℝ) / p :=
      fun p hp => pow5_nu (mem_primesLT_sv.mp hp).1 (nu3_le_three H K p) (hdeg p hp)
    obtain ⟨hup, -⟩ := hFL z s hz hs (range (⌊xq q⌋₊ + 1)) (F3 H K)
      (fun p => (nu3 H K p : ℝ) / p) (xq q) hx hg hg5
    rw [Vg3] at hup
    have hVg : 0  ≤  V z ^ 3 * S3 z H K := by
      rw [← Vg3]
      apply Finset.prod_nonneg
      intro p hp
      linarith [(hg p hp).2]
    have hsub : Qtrip q u H K
         ≤  ((range (⌊xq q⌋₊ + 1)).filter (fun n => Nat.Coprime (F3 H K n) (Pz z))).card := by
      rw [hQ]
      apply Finset.card_le_card
      apply Finset.filter_subset_filter
      intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_range]; omega
    have hR : Rem z (z ^ s) (range (⌊xq q⌋₊ + 1)) (F3 H K) (fun p => (nu3 H K p : ℝ) / p) (xq q)
         ≤  2 * (z ^ s) ^ 2 := by
      unfold Rem
      calc _  ≤  ∑ d ∈ (Pz z).divisors.filter (fun d : ℕ => (d : ℝ)  ≤  z ^ s), 2 * z ^ s := by
            apply Finset.sum_le_sum
            intro d hd
            have hd1 := (Finset.mem_filter.mp hd).1
            have hdD := (Finset.mem_filter.mp hd).2
            have hdpos : 0 < d := Nat.pos_of_mem_divisors hd1
            rw [prod_nu H K d (sqf_of_mem_divisors hd1)]
            refine (count_F3 H K d hdpos hx).trans ?_
            have : (rho H K d : ℝ)  ≤  d := by exact_mod_cast rho_le H K d
            linarith
        _ = (((Pz z).divisors.filter (fun d : ℕ => (d : ℝ)  ≤  z ^ s)).card : ℝ) * (2 * z ^ s) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _  ≤  z ^ s * (2 * z ^ s) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact (divisors_filter_card_le z _).trans (Nat.floor_le hD)
        _ = 2 * (z ^ s) ^ 2 := by ring
    have hsub' : (Qtrip q u H K : ℝ)
         ≤  ((range (⌊xq q⌋₊ + 1)).filter (fun n => Nat.Coprime (F3 H K n) (Pz z))).card := by
      exact_mod_cast hsub
    have hm : xq q * (V z ^ 3 * S3 z H K) * (1 + η s)  ≤  2 * xq q * V z ^ 3 * S3 z H K := by
      have : 0  ≤  xq q * (V z ^ 3 * S3 z H K) := mul_nonneg hx hVg
      nlinarith
    linarith

lemma xq_eventually_ge (B : ℝ) : ∀ᶠ q : ℕ in atTop, B  ≤  xq q := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp B),
    eventually_ge_atTop 1] with q hq hq1
  have hlog : B  ≤  Real.log q := by
    rw [← Real.log_exp B]; exact Real.log_le_log (Real.exp_pos B) hq
  have ht : (1 : ℝ)  ≤  q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
  have hl0 : 0  ≤  Real.log q := Real.log_natCast_nonneg q
  unfold xq
  nlinarith

lemma zq_ge_two {q u : ℕ} (hu : u ≠ 0) (hx : (2 : ℝ) ^ u  ≤  xq q) : 2  ≤  zq q u := by
  unfold zq
  have h := Real.rpow_le_rpow (by positivity) hx (by positivity : (0 : ℝ)  ≤  1 / u)
  rwa [one_div, Real.pow_rpow_inv_natCast (by norm_num) hu, ← one_div] at h

lemma eventually_small {η : ℝ → ℝ} (hη : Tendsto (fun s => s * η s) atTop (𝓝 0)) :
    ∃ s₁ : ℝ, 1  ≤  s₁ ∧ ∀ s, s₁  ≤  s → η s  ≤  1 := by
  have h := hη.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨s₁, hs₁⟩ := Filter.eventually_atTop.mp h
  refine ⟨max s₁ 1, le_max_right _ _, fun s hs => ?_⟩
  have h1 := hs₁ s ((le_max_left _ _).trans hs)
  have h2 : 1  ≤  s := (le_max_right _ _).trans hs
  by_contra hc
  push_neg at hc
  nlinarith

theorem sieve_triple : ∃ u₀ : ℕ, ∀ u : ℕ, u₀  ≤  u → ∀ᶠ q : ℕ in atTop,
    ∀ h k : ℕ, 1  ≤  h → h < k → k  ≤  Kq q →
      (Qtrip q u (h * q) (k * q) : ℝ)
         ≤  2 * xq q * V (zq q u) ^ 3 * S3 (zq q u) (h * q) (k * q) + xq q ^ ((1 : ℝ) / 3) := by
  obtain ⟨η, hη, s₀, hFL⟩ := FL_setup
  obtain ⟨s₁, hs₁, hsm⟩ := eventually_small hη
  refine ⟨⌈8 * max s₀ s₁⌉₊ + 1, fun u hu => ?_⟩
  have hu0 : u ≠ 0 := by omega
  have hsu : max s₀ s₁  ≤  (u : ℝ) / 8 := by
    have h1 := Nat.le_ceil (8 * max s₀ s₁)
    have h2 : ((⌈8 * max s₀ s₁⌉₊ + 1 : ℕ) : ℝ)  ≤  u := by exact_mod_cast hu
    push_cast at h2
    linarith
  filter_upwards [xq_eventually_ge ((2 : ℝ) ^ (u + 12))] with q hxq h k _ _ _
  have hx0 := xq_nonneg_sv q
  have hxu : (2 : ℝ) ^ u  ≤  xq q :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hxq
  have hx12 : (2 : ℝ) ^ 12  ≤  xq q :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hxq
  have hz := zq_ge_two hu0 hxu
  have hmain := triple_bound hFL q u (h * q) (k * q) ((u : ℝ) / 8) hz
    ((le_max_left _ _).trans hsu) (hsm _ ((le_max_right _ _).trans hsu))
  have hlev : (zq q u ^ ((u : ℝ) / 8)) ^ 2 = xq q ^ ((1 : ℝ) / 4) := by
    unfold zq
    rw [show (u : ℝ) / 8 = u * (1 / 8) by ring, level_eq hx0 hu0, ← Real.rpow_natCast,
      ← Real.rpow_mul hx0]
    norm_num
  have hxpos : 0 < xq q := lt_of_lt_of_le (by norm_num) hx12
  have hsplit : xq q ^ ((1 : ℝ) / 3) = xq q ^ ((1 : ℝ) / 4) * xq q ^ ((1 : ℝ) / 12) := by
    rw [← Real.rpow_add hxpos]; norm_num
  have h12 : (2 : ℝ)  ≤  xq q ^ ((1 : ℝ) / 12) := by
    rw [show (1 : ℝ) / 12 = ((12 : ℕ) : ℝ)⁻¹ by norm_num]
    have := Real.rpow_le_rpow (by positivity) hx12 (by positivity : (0 : ℝ)  ≤  ((12 : ℕ) : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at this
  have h4 : 0  ≤  xq q ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hx0 _
  rw [hlev] at hmain
  nlinarith

def bplus (t r : ℕ) : ℕ := if r ≠ 0 ∧ Nat.Coprime t r then (r - 1) * t else 1

def bminus (t r : ℕ) : ℕ := if Nat.Coprime t r then t else 1

lemma bplus_coprime (t r : ℕ) : Nat.Coprime (bplus t r) r := by
  unfold bplus
  split_ifs with h
  · apply Nat.Coprime.mul_left _ h.2
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right s)
  · exact Nat.coprime_one_left r

lemma bminus_coprime (t r : ℕ) : Nat.Coprime (bminus t r) r := by
  unfold bminus
  split_ifs with h
  · exact h
  · exact Nat.coprime_one_left r

lemma modEq_bplus_iff {t d : ℕ} (hd : 0 < d) (p : ℕ) :
    p ≡ (d - 1) * t [MOD d] ↔ d ∣ p + t := by
  have e : (d - 1) * t + t = d * t := by
    obtain ⟨s, rfl⟩ : ∃ s, d = s + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have h0 : d * t ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d t)
  constructor
  · intro h
    have := (h.add_right t).trans (e ▸ h0 : (d - 1) * t + t ≡ 0 [MOD d])
    exact Nat.modEq_zero_iff_dvd.mp this
  · intro h
    apply Nat.ModEq.add_right_cancel' t
    rw [e]
    exact (Nat.modEq_zero_iff_dvd.mpr h).trans h0.symm

lemma count_plus (N t d b : ℕ) {z : ℝ} (hz : 0  ≤  z) (hzN : ⌊z⌋₊  ≤  N - t)
    (hb : ∀ p, p ≡ b [MOD d] ↔ d ∣ p + t) :
    (((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ z < (p : ℝ) ∧ p + t  ≤  N)).filter
        (fun p : ℕ => d ∣ p + t)).card
      + ((range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ b [MOD d])).card
      = ((range (N - t + 1)).filter (fun p => p.Prime ∧ p ≡ b [MOD d])).card := by
  conv_rhs => rw [← Finset.card_filter_add_card_filter_not (fun p : ℕ => z < (p : ℝ))]
  congr 1
  · apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, hb]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hp, hzp, hpt⟩, hd⟩; exact ⟨⟨by omega, hp, hd⟩, hzp⟩
    · rintro ⟨⟨h1, hp, hd⟩, hzp⟩
      have := hp.one_le
      exact ⟨⟨⟨hp.one_le, by omega⟩, hp, hzp, by omega⟩, hd⟩
  · apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, not_lt]
    constructor
    · rintro ⟨h1, hp, hd⟩
      exact ⟨⟨by omega, hp, hd⟩, (Nat.le_floor_iff hz).mp (by omega)⟩
    · rintro ⟨⟨h1, hp, hd⟩, hzp⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hzp), hp, hd⟩

lemma count_minus (N t d : ℕ) (htN : t  ≤  N) :
    (((Icc 1 N).filter (fun p => p.Prime ∧ t < p)).filter (fun p => d ∣ p - t)).card
      + ((range (t + 1)).filter (fun p => p.Prime ∧ p ≡ t [MOD d])).card
      = ((range (N + 1)).filter (fun p => p.Prime ∧ p ≡ t [MOD d])).card := by
  conv_rhs => rw [← Finset.card_filter_add_card_filter_not (fun p : ℕ => t < p)]
  congr 1
  · apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hp, htp⟩, hd⟩
      exact ⟨⟨by omega, hp, ((Nat.modEq_iff_dvd' htp.le).mpr hd).symm⟩, htp⟩
    · rintro ⟨⟨h1, hp, hd⟩, htp⟩
      exact ⟨⟨⟨hp.one_le, by omega⟩, hp, htp⟩, (Nat.modEq_iff_dvd' htp.le).mp hd.symm⟩
  · apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, not_lt]
    constructor
    · rintro ⟨h1, hp, hd⟩; exact ⟨⟨by omega, hp, hd⟩, by omega⟩
    · rintro ⟨⟨h1, hp, hd⟩, htp⟩; exact ⟨by omega, hp, hd⟩

lemma gpair_ok {t : ℕ} (ht : 2 ∣ t) {p : ℕ} (hp : p.Prime) :
    (0  ≤  gpair t p ∧ gpair t p < 1) ∧ (1 - 1 / (p : ℝ)) ^ 5  ≤  1 - gpair t p := by
  have h0 := one_sub_inv_pos_sv hp
  have h1 : 1 - 1 / (p : ℝ)  ≤  1 := by
    have : (0 : ℝ)  ≤  1 / p := by have := hp.pos; positivity
    linarith
  have hle1 : (1 - 1 / (p : ℝ)) ^ 5  ≤  1 := pow_le_one₀ h0.le h1
  unfold gpair
  split_ifs with hpt
  · refine ⟨⟨le_refl 0, by norm_num⟩, by linarith⟩
  · have hp3 : 3  ≤  p := by
      rcases hp.eq_two_or_odd' with h | h
      · exact absurd (h ▸ ht) hpt
      · have := hp.two_le
        rcases h with ⟨k, rfl⟩
        omega
    have hp3' : (3 : ℝ)  ≤  p := by exact_mod_cast hp3
    have hpm : (0 : ℝ) < p - 1 := by linarith
    refine ⟨⟨by positivity, ?_⟩, pow5_pair hp3⟩
    rw [div_lt_one hpm]; linarith

lemma Vg2 (z : ℝ) (t : ℕ) : ∏ p ∈ primesLT z, (1 - gpair t p) = V z * S2 z t := by
  unfold V S2
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have := one_sub_inv_pos_sv (mem_primesLT_sv.mp hp).1
  field_simp

lemma S2_odd {z : ℝ} (hz : 2 < z) {t : ℕ} (ht : ¬ 2 ∣ t) : S2 z t = 0 := by
  unfold S2
  apply Finset.prod_eq_zero (i := 2) (mem_primesLT_sv.mpr ⟨Nat.prime_two, by exact_mod_cast hz⟩)
  unfold gpair
  rw [if_neg ht]
  norm_num

lemma gpair_prod_coprime {t d : ℕ} (hd : Squarefree d) (hc : Nat.Coprime t d) :
    ∏ p ∈ d.primeFactors, gpair t p = 1 / (d.totient : ℝ) := by
  rw [totient_sqf hd, one_div, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpt : ¬ p ∣ t := by
    intro h
    have h1 : p ∣ 1 := (Nat.Coprime.gcd_eq_one hc) ▸
      Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp)
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h1
  unfold gpair; rw [if_neg hpt, one_div]

lemma gpair_prod_not_coprime {t d : ℕ} (hd0 : d ≠ 0) (hc : ¬ Nat.Coprime t d) :
    ∃ ℓ, ℓ.Prime ∧ ℓ ∣ t ∧ ℓ ∣ d ∧ ∏ p ∈ d.primeFactors, gpair t p = 0 := by
  obtain ⟨ℓ, hℓ, hℓt, hℓd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  refine ⟨ℓ, hℓ, hℓt, hℓd, ?_⟩
  apply Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hℓ, hℓd, hd0⟩)
  unfold gpair; rw [if_pos hℓt]

noncomputable def bvT (y : ℝ) (b : ℕ → ℕ) (r : ℕ) : ℝ :=
  |(piAP y r (b r) : ℝ) - (Nat.primeCounting ⌊y⌋₊ : ℝ) / (r.totient : ℝ)|

noncomputable def bvS (x y : ℝ) (b : ℕ → ℕ) : ℝ :=
  ∑ r ∈ Icc 1 ⌊x ^ ((1 : ℝ) / 4)⌋₊, bvT y b r

lemma bvT_nonneg (y : ℝ) (b : ℕ → ℕ) (r : ℕ) : 0  ≤  bvT y b r := abs_nonneg _

lemma rem_plus_term {z x : ℝ} (hz : 0  ≤  z) {t d : ℕ} (hd : d ∈ (Pz z).divisors)
    (hzN : ⌊z⌋₊  ≤  ⌊x⌋₊ - t) :
    |((((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ z < (p : ℝ) ∧ p + t  ≤  ⌊x⌋₊)).filter
        (fun p => d ∣ p + t)).card : ℝ)
      - ((Nat.primeCounting ⌊x - t⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊) * ∏ p ∈ d.primeFactors, gpair t p|
       ≤  bvT (x - t) (bplus t) d + bvT z (bplus t) d := by
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  by_cases hc : Nat.Coprime t d
  · have hb : bplus t d = (d - 1) * t := by unfold bplus; rw [if_pos ⟨hd0, hc⟩]
    have hcount := count_plus ⌊x⌋₊ t d (bplus t d) hz hzN
      (fun p => by rw [hb]; exact modEq_bplus_iff (Nat.pos_of_ne_zero hd0) p)
    have e1 : (piAP (x - t) d (bplus t d) : ℝ) = ((range (⌊x⌋₊ - t + 1)).filter
        (fun p => p.Prime ∧ p ≡ bplus t d [MOD d])).card := by
      unfold piAP; rw [Nat.floor_sub_natCast]
    have e2 : (piAP z d (bplus t d) : ℝ) = ((range (⌊z⌋₊ + 1)).filter
        (fun p => p.Prime ∧ p ≡ bplus t d [MOD d])).card := rfl
    rw [gpair_prod_coprime (sqf_of_mem_divisors hd) hc]
    unfold bvT
    rw [e1, e2, ← hcount]
    push_cast
    have := abs_sub (((((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ z < (p : ℝ) ∧ p + t  ≤  ⌊x⌋₊)).filter
        (fun p => d ∣ p + t)).card : ℝ) +
        (((range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ bplus t d [MOD d])).card : ℝ)
          - (Nat.primeCounting ⌊x - t⌋₊ : ℝ) / d.totient)
      ((((range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ bplus t d [MOD d])).card : ℝ)
          - (Nat.primeCounting ⌊z⌋₊ : ℝ) / d.totient)
    refine le_trans (le_of_eq ?_) this
    congr 1
    ring
  · obtain ⟨ℓ, hℓ, hℓt, hℓd, hprod⟩ := gpair_prod_not_coprime hd0 hc
    rw [hprod, mul_zero, sub_zero]
    have hempty : ((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ z < (p : ℝ) ∧ p + t  ≤  ⌊x⌋₊)).filter
        (fun p => d ∣ p + t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hdp
      obtain ⟨-, hpp, hzp, -⟩ := Finset.mem_filter.mp hp
      have hℓp : ℓ ∣ p := (Nat.dvd_add_left hℓt).mp (hℓd.trans hdp)
      have hℓeq : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hpp).mp hℓp
      have hmem : ℓ ∈ primesLT z := prime_dvd_Pz hℓ (hℓd.trans (Nat.dvd_of_mem_divisors hd))
      have := (mem_primesLT_sv.mp hmem).2
      rw [hℓeq] at this
      linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero, abs_zero]
    exact add_nonneg (bvT_nonneg _ _ _) (bvT_nonneg _ _ _)

lemma rem_minus_term {z x : ℝ} {t d : ℕ} (hd : d ∈ (Pz z).divisors) (ht1 : 1  ≤  t)
    (htN : t  ≤  ⌊x⌋₊) :
    |((((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ t < p)).filter
        (fun p => d ∣ p - t)).card : ℝ)
      - ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting t) * ∏ p ∈ d.primeFactors, gpair t p|
       ≤  bvT x (bminus t) d + bvT t (bminus t) d := by
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  by_cases hc : Nat.Coprime t d
  · have hb : bminus t d = t := by unfold bminus; rw [if_pos hc]
    have hcount := count_minus ⌊x⌋₊ t d htN
    have e1 : (piAP x d (bminus t d) : ℝ) = ((range (⌊x⌋₊ + 1)).filter
        (fun p => p.Prime ∧ p ≡ t [MOD d])).card := by
      unfold piAP; rw [hb]
    have e2 : (piAP t d (bminus t d) : ℝ) = ((range (t + 1)).filter
        (fun p => p.Prime ∧ p ≡ t [MOD d])).card := by
      unfold piAP; rw [hb, Nat.floor_natCast]
    rw [gpair_prod_coprime (sqf_of_mem_divisors hd) hc]
    unfold bvT
    rw [e1, e2, ← hcount, Nat.floor_natCast]
    push_cast
    have := abs_sub (((((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ t < p)).filter
        (fun p => d ∣ p - t)).card : ℝ) +
        (((range (t + 1)).filter (fun p => p.Prime ∧ p ≡ t [MOD d])).card : ℝ)
          - (Nat.primeCounting ⌊x⌋₊ : ℝ) / d.totient)
      ((((range (t + 1)).filter (fun p => p.Prime ∧ p ≡ t [MOD d])).card : ℝ)
          - (Nat.primeCounting t : ℝ) / d.totient)
    refine le_trans (le_of_eq ?_) this
    congr 1
    ring
  · obtain ⟨ℓ, hℓ, hℓt, hℓd, hprod⟩ := gpair_prod_not_coprime hd0 hc
    rw [hprod, mul_zero, sub_zero]
    have hempty : ((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ t < p)).filter
        (fun p => d ∣ p - t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hdp
      obtain ⟨-, hpp, htp⟩ := Finset.mem_filter.mp hp
      have hℓp : ℓ ∣ p := by
        have h := Nat.dvd_add (hℓd.trans hdp) hℓt
        rwa [Nat.sub_add_cancel htp.le] at h
      have hℓeq : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hpp).mp hℓp
      have := Nat.le_of_dvd ht1 hℓt
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, abs_zero]
    exact add_nonneg (bvT_nonneg _ _ _) (bvT_nonneg _ _ _)

lemma rem_le_bv {ι : Type} {z D x : ℝ} (hlev : D = x ^ ((1 : ℝ) / 4)) (A : Finset ι)
    (f : ι → ℕ) (g : ℕ → ℝ) (X : ℝ) (T : ℕ → ℝ) (hT0 : ∀ r, 0  ≤  T r)
    (hT : ∀ d ∈ (Pz z).divisors,
      |((A.filter (fun i => d ∣ f i)).card : ℝ) - X * ∏ p ∈ d.primeFactors, g p|  ≤  T d) :
    Rem z D A f g X  ≤  ∑ r ∈ Icc 1 ⌊x ^ ((1 : ℝ) / 4)⌋₊, T r := by
  unfold Rem
  refine (Finset.sum_le_sum fun d hd => hT d (Finset.mem_filter.mp hd).1).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    rw [← hlev]
    exact mem_divisors_filter_le hd
  · intro r _ _; exact hT0 r

lemma Mplus_lower {η : ℝ → ℝ} {s₀ : ℝ}
    (hFL : ∀ z s : ℝ, 2  ≤  z → s₀  ≤  s →
    ∀ {ι : Type} (A : Finset ι) (f : ι → ℕ) (g : ℕ → ℝ) (X : ℝ), 0  ≤  X →
      (∀ p ∈ primesLT z, 0  ≤  g p ∧ g p < 1) →
      (∀ p ∈ primesLT z, (1 - 1 / (p : ℝ)) ^ 5  ≤  1 - g p) →
      ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ)
           ≤  X * (∏ p ∈ primesLT z, (1 - g p)) * (1 + η s) + Rem z (z ^ s) A f g X ∧
        X * (∏ p ∈ primesLT z, (1 - g p)) * (1 - η s) - Rem z (z ^ s) A f g X
           ≤  ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ))
    (q u h : ℕ) (s : ℝ) (hz : 2  ≤  zq q u) (hs : s₀  ≤  s)
    (hlev : zq q u ^ s = xq q ^ ((1 : ℝ) / 4)) (heven : 2 ∣ h * q)
    (hzt : zq q u  ≤  xq q - ((h * q : ℕ) : ℝ)) :
    (1 - η s) * V (zq q u) * S2 (zq q u) (h * q) *
      ((Nat.primeCounting ⌊xq q - ((h * q : ℕ) : ℝ)⌋₊ : ℝ) - Nat.primeCounting ⌊zq q u⌋₊)
      - (bvS (xq q) (xq q - ((h * q : ℕ) : ℝ)) (bplus (h * q))
          + bvS (xq q) (zq q u) (bplus (h * q)))
       ≤  Mplus q u h := by
  set t := h * q with ht
  set z := zq q u with hzdef
  set x := xq q with hxdef
  have hX : 0  ≤  (Nat.primeCounting ⌊x - t⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊ :=
    sub_nonneg.mpr (Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_le_floor hzt)))
  have hzN : ⌊z⌋₊  ≤  ⌊x⌋₊ - t := by
    rw [← Nat.floor_sub_natCast]; exact Nat.floor_le_floor hzt
  obtain ⟨-, hlo⟩ := hFL z s hz hs
    ((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ z < (p : ℝ) ∧ p + t  ≤  ⌊x⌋₊))
    (fun p => p + t) (gpair t) ((Nat.primeCounting ⌊x - t⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊) hX
    (fun p hp => (gpair_ok heven (mem_primesLT_sv.mp hp).1).1)
    (fun p hp => (gpair_ok heven (mem_primesLT_sv.mp hp).1).2)
  rw [Vg2] at hlo
  have hM : Mplus q u h = (((Icc 1 ⌊x⌋₊).filter
      (fun p : ℕ => p.Prime ∧ z < (p : ℝ) ∧ p + t  ≤  ⌊x⌋₊)).filter
      (fun p => Nat.Coprime (p + t) (Pz z))).card := by
    unfold Mplus
    rw [Finset.filter_filter]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro p _
    tauto
  have hR : Rem z (z ^ s) ((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ z < (p : ℝ) ∧ p + t  ≤  ⌊x⌋₊))
      (fun p => p + t) (gpair t) ((Nat.primeCounting ⌊x - t⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊)
       ≤  bvS x (x - t) (bplus t) + bvS x z (bplus t) := by
    unfold bvS
    rw [← Finset.sum_add_distrib]
    apply rem_le_bv hlev
    · intro r; exact add_nonneg (bvT_nonneg _ _ _) (bvT_nonneg _ _ _)
    · intro d hd
      exact rem_plus_term (by linarith) hd hzN
  rw [hM]
  have e : ((Nat.primeCounting ⌊x - t⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊) * (V z * S2 z t) * (1 - η s)
      = (1 - η s) * V z * S2 z t * ((Nat.primeCounting ⌊x - t⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊) := by ring
  linarith

lemma Mminus_lower {η : ℝ → ℝ} {s₀ : ℝ}
    (hFL : ∀ z s : ℝ, 2  ≤  z → s₀  ≤  s →
    ∀ {ι : Type} (A : Finset ι) (f : ι → ℕ) (g : ℕ → ℝ) (X : ℝ), 0  ≤  X →
      (∀ p ∈ primesLT z, 0  ≤  g p ∧ g p < 1) →
      (∀ p ∈ primesLT z, (1 - 1 / (p : ℝ)) ^ 5  ≤  1 - g p) →
      ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ)
           ≤  X * (∏ p ∈ primesLT z, (1 - g p)) * (1 + η s) + Rem z (z ^ s) A f g X ∧
        X * (∏ p ∈ primesLT z, (1 - g p)) * (1 - η s) - Rem z (z ^ s) A f g X
           ≤  ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ))
    (q u h : ℕ) (s : ℝ) (hz : 2  ≤  zq q u) (hs : s₀  ≤  s)
    (hlev : zq q u ^ s = xq q ^ ((1 : ℝ) / 4)) (heven : 2 ∣ h * q)
    (ht2 : (2 : ℝ)  ≤  ((h * q : ℕ) : ℝ)) (htx : ((h * q : ℕ) : ℝ)  ≤  xq q) :
    (1 - η s) * V (zq q u) * S2 (zq q u) (h * q) *
      ((Nat.primeCounting ⌊xq q⌋₊ : ℝ) - Nat.primeCounting (h * q))
      - (bvS (xq q) (xq q) (bminus (h * q)) + bvS (xq q) ((h * q : ℕ) : ℝ) (bminus (h * q)))
       ≤  Mminus q u h := by
  set t := h * q with ht
  set z := zq q u with hzdef
  set x := xq q with hxdef
  have htN : t  ≤  ⌊x⌋₊ := Nat.le_floor htx
  have hX : 0  ≤  (Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting t :=
    sub_nonneg.mpr (Nat.cast_le.mpr (Nat.monotone_primeCounting htN))
  have ht1 : 1  ≤  t := by
    have : (1 : ℝ)  ≤  t := by linarith
    exact_mod_cast this
  obtain ⟨-, hlo⟩ := hFL z s hz hs
    ((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ t < p))
    (fun p => p - t) (gpair t) ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting t) hX
    (fun p hp => (gpair_ok heven (mem_primesLT_sv.mp hp).1).1)
    (fun p hp => (gpair_ok heven (mem_primesLT_sv.mp hp).1).2)
  rw [Vg2] at hlo
  have hM : Mminus q u h = (((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ t < p)).filter
      (fun p => Nat.Coprime (p - t) (Pz z))).card := by
    unfold Mminus
    rw [Finset.filter_filter]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro p _
    tauto
  have hR : Rem z (z ^ s) ((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ t < p))
      (fun p => p - t) (gpair t) ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting t)
       ≤  bvS x x (bminus t) + bvS x t (bminus t) := by
    unfold bvS
    rw [← Finset.sum_add_distrib]
    apply rem_le_bv hlev
    · intro r; exact add_nonneg (bvT_nonneg _ _ _) (bvT_nonneg _ _ _)
    · intro d hd
      exact rem_minus_term hd ht1 htN
  rw [hM]
  have e : ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting t) * (V z * S2 z t) * (1 - η s)
      = (1 - η s) * V z * S2 z t * ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting t) := by ring
  linarith

lemma zq_ge {q u : ℕ} (hu : u ≠ 0) {c : ℝ} (hc : 0  ≤  c) (hx : c ^ u  ≤  xq q) : c  ≤  zq q u := by
  unfold zq
  have h := Real.rpow_le_rpow (by positivity) hx (by positivity : (0 : ℝ)  ≤  1 / u)
  rwa [one_div, Real.pow_rpow_inv_natCast hc hu, ← one_div] at h

lemma xq_le_sq (q : ℕ) : xq q  ≤  (q : ℝ) ^ 2 := by
  unfold xq
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog : Real.log q  ≤  q := by linarith [Real.log_le_sub_one_of_pos hq']
  have ht : (q.totient : ℝ)  ≤  q := by exact_mod_cast Nat.totient_le q
  have hl0 := Real.log_natCast_nonneg q
  have ht0 : (0 : ℝ)  ≤  q.totient := Nat.cast_nonneg _
  calc (q.totient : ℝ) * Real.log q  ≤  q * q := mul_le_mul ht hlog hl0 hq'.le
    _ = (q : ℝ) ^ 2 := by ring

lemma zq_le_q {q u : ℕ} (hu : 2  ≤  u) (hq : 1  ≤  q) : zq q u  ≤  q := by
  have hq1 : (1 : ℝ)  ≤  q := by exact_mod_cast hq
  have hxu : xq q  ≤  (q : ℝ) ^ u :=
    (xq_le_sq q).trans (pow_le_pow_right₀ hq1 hu)
  unfold zq
  have h := Real.rpow_le_rpow (xq_nonneg_sv q) hxu (by positivity : (0 : ℝ)  ≤  1 / u)
  rwa [one_div, Real.pow_rpow_inv_natCast (by linarith) (by omega), ← one_div] at h

lemma xq_div_le_log (q : ℕ) (hq : 0 < q) : xq q / q  ≤  Real.log q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_iff₀ hq']
  unfold xq
  have ht : (q.totient : ℝ)  ≤  q := by exact_mod_cast Nat.totient_le q
  have hl0 := Real.log_natCast_nonneg q
  nlinarith

lemma bvS_nonneg (x y : ℝ) (b : ℕ → ℕ) : 0  ≤  bvS x y b :=
  Finset.sum_nonneg fun r _ => bvT_nonneg y b r

lemma err_alg {C L x k : ℝ} (hL : 0 < L) (hx : 0  ≤  x) (hk : k  ≤  L) (hC : 4 * C  ≤  L)
    (hB : 0  ≤  C * x / L ^ 4) : k * (4 * (C * x / L ^ 4))  ≤  x / L ^ 2 := by
  calc k * (4 * (C * x / L ^ 4))  ≤  L * (4 * (C * x / L ^ 4)) :=
        mul_le_mul_of_nonneg_right hk (by linarith)
    _ = (4 * C * x) / L ^ 3 := by field_simp
    _  ≤  (L * x) / L ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hx) (by positivity)
    _ = x / L ^ 2 := by field_simp

lemma per_h {η : ℝ → ℝ} {s₀ C : ℝ}
    (hFL : ∀ z s : ℝ, 2  ≤  z → s₀  ≤  s →
    ∀ {ι : Type} (A : Finset ι) (f : ι → ℕ) (g : ℕ → ℝ) (X : ℝ), 0  ≤  X →
      (∀ p ∈ primesLT z, 0  ≤  g p ∧ g p < 1) →
      (∀ p ∈ primesLT z, (1 - 1 / (p : ℝ)) ^ 5  ≤  1 - g p) →
      ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ)
           ≤  X * (∏ p ∈ primesLT z, (1 - g p)) * (1 + η s) + Rem z (z ^ s) A f g X ∧
        X * (∏ p ∈ primesLT z, (1 - g p)) * (1 - η s) - Rem z (z ^ s) A f g X
           ≤  ((A.filter (fun i => Nat.Coprime (f i) (Pz z))).card : ℝ))
    (hC : ∀ x : ℝ, 2  ≤  x → ∀ y : ℝ, 2  ≤  y → y  ≤  x → ∀ b : ℕ → ℕ,
      (∀ r, Nat.Coprime (b r) r) →
      ∑ r ∈ Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 4)⌋₊,
          |(piAP y r (b r) : ℝ) - (Nat.primeCounting ⌊y⌋₊ : ℝ) / (r.totient : ℝ)|
         ≤  C * x / (Real.log x) ^ (4 : ℝ))
    (q u h : ℕ) (s : ℝ) (hz3 : 3  ≤  zq q u) (hs : s₀  ≤  s)
    (hlev : zq q u ^ s = xq q ^ ((1 : ℝ) / 4)) (hh1 : 1  ≤  h)
    (hhx : ((h : ℝ) + 1) * q  ≤  xq q) (hzq : zq q u  ≤  q) :
    (1 - η s) * V (zq q u) * (S2 (zq q u) (h * q) *
        (((Nat.primeCounting ⌊xq q - h * q⌋₊ : ℝ) - Nat.primeCounting ⌊zq q u⌋₊)
              + ((Nat.primeCounting ⌊xq q⌋₊ : ℝ) - Nat.primeCounting (h * q))))
      - 4 * (C * xq q / Real.log (xq q) ^ 4)
       ≤  (Mplus q u h : ℝ) + Mminus q u h := by
  set z := zq q u
  set x := xq q
  have hh1' : (1 : ℝ)  ≤  h := by exact_mod_cast hh1
  have htc : ((h * q : ℕ) : ℝ) = (h : ℝ) * q := by push_cast; ring
  have ht2 : (2 : ℝ)  ≤  (h : ℝ) * q := by nlinarith
  have htx : (h : ℝ) * q  ≤  x := by nlinarith
  have hxt : (q : ℝ)  ≤  x - h * q := by nlinarith
  have hx2 : (2 : ℝ)  ≤  x := by linarith
  have bv : ∀ y : ℝ, 2  ≤  y → y  ≤  x → ∀ b : ℕ → ℕ, (∀ r, Nat.Coprime (b r) r) →
      bvS x y b  ≤  C * x / Real.log x ^ 4 := by
    intro y hy hyx b hb
    have := hC x hx2 y hy hyx b hb
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    exact this
  have b1 := bv (x - h * q) (by linarith) (by linarith) (bplus (h * q)) (bplus_coprime _)
  have b2 := bv z (by linarith) (by linarith) (bplus (h * q)) (bplus_coprime _)
  have b3 := bv x hx2 le_rfl (bminus (h * q)) (bminus_coprime _)
  have b4 := bv ((h : ℝ) * q) ht2 htx (bminus (h * q)) (bminus_coprime _)
  have n1 := bvS_nonneg x (x - h * q) (bplus (h * q))
  have n2 := bvS_nonneg x z (bplus (h * q))
  have n3 := bvS_nonneg x x (bminus (h * q))
  have n4 := bvS_nonneg x ((h : ℝ) * q) (bminus (h * q))
  have m1 : (0 : ℝ)  ≤  Mplus q u h := Nat.cast_nonneg _
  have m2 : (0 : ℝ)  ≤  Mminus q u h := Nat.cast_nonneg _
  by_cases heven : 2 ∣ h * q
  · have hp := Mplus_lower hFL q u h s (by linarith) hs hlev heven (by rw [htc]; linarith)
    have hm := Mminus_lower hFL q u h s (by linarith) hs hlev heven (by rw [htc]; exact ht2)
      (by rw [htc]; exact htx)
    rw [htc] at hp hm
    have e : (1 - η s) * V z * (S2 z (h * q) *
          (((Nat.primeCounting ⌊x - h * q⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊)
            + ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting (h * q))))
        = (1 - η s) * V z * S2 z (h * q) * ((Nat.primeCounting ⌊x - h * q⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊)
          + (1 - η s) * V z * S2 z (h * q) * ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting (h * q)) := by ring
    rw [e]
    linarith
  · rw [S2_odd (by linarith) heven]
    simp only [zero_mul, mul_zero, zero_sub]
    linarith

theorem sieve_dim1 : ∃ η : ℝ → ℝ, Tendsto (fun s => s * η s) atTop (𝓝 0) ∧
    ∃ u₀ : ℕ, ∀ u : ℕ, u₀  ≤  u →
      (∀ᶠ q : ℕ in atTop,
        (∑ a ∈ reduced q, (Wc q u a : ℝ))
           ≤  (1 + η (u / 4)) * xq q * V (zq q u) + xq q ^ ((1 : ℝ) / 4)) ∧
      (∀ᶠ q : ℕ in atTop,
        (1 - η (u / 4)) * V (zq q u) * ∑ h ∈ Ico 1 (Kq q), S2 (zq q u) (h * q) *
            (((Nat.primeCounting ⌊xq q - h * q⌋₊ : ℝ) - Nat.primeCounting ⌊zq q u⌋₊)
              + ((Nat.primeCounting ⌊xq q⌋₊ : ℝ) - Nat.primeCounting (h * q)))
          - xq q / (Real.log (xq q)) ^ 2
           ≤  ∑ h ∈ Ico 1 (Kq q), ((Mplus q u h : ℝ) + Mminus q u h)) := by
  obtain ⟨η, hη, s₀, hFL⟩ := FL_setup
  obtain ⟨C, hC⟩ := bv_pi 4 (by norm_num)
  refine ⟨η, hη, ⌈4 * s₀⌉₊ + 2, fun u hu => ?_⟩
  have hu0 : u ≠ 0 := by omega
  have hu2 : 2  ≤  u := by omega
  have hs : s₀  ≤  (u : ℝ) / 4 := by
    have h1 := Nat.le_ceil (4 * s₀)
    have h2 : ((⌈4 * s₀⌉₊ + 2 : ℕ) : ℝ)  ≤  u := by exact_mod_cast hu
    push_cast at h2
    linarith
  constructor
  · filter_upwards [xq_eventually_ge ((2 : ℝ) ^ u), eventually_ge_atTop 1] with q hx hq
    exact first_moment hFL q u hq hu0 (zq_ge_two hu0 hx) hs
  · set C' := max C 1
    filter_upwards [xq_eventually_ge ((3 : ℝ) ^ u), eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp (4 * C'))] with q hx3 hq2 hqe
    have hz3 : 3  ≤  zq q u := zq_ge hu0 (by norm_num) hx3
    have hzq : zq q u  ≤  q := zq_le_q hu2 (by omega)
    have hx0 := xq_nonneg_sv q
    have hlev : zq q u ^ ((u : ℝ) / 4) = xq q ^ ((1 : ℝ) / 4) := by
      unfold zq; rw [show (u : ℝ) / 4 = u * (1 / 4) by ring, level_eq hx0 hu0]
    have hq0 : (0 : ℝ) < q := by
      have : (2 : ℝ)  ≤  q := by exact_mod_cast hq2
      linarith
    by_cases hK : Kq q  ≤  1
    · rw [Finset.Ico_eq_empty_of_le hK, Finset.sum_empty, Finset.sum_empty, mul_zero, zero_sub]
      have : 0  ≤  xq q / Real.log (xq q) ^ 2 := by positivity
      linarith
    · push_neg at hK
      have hKx : (Kq q : ℝ)  ≤  xq q / q := Nat.floor_le (by positivity)
      have hK2 : (2 : ℝ)  ≤  Kq q := by exact_mod_cast hK
      have hxq : 2 * (q : ℝ)  ≤  xq q := by
        have := (le_div_iff₀ hq0).mp (hK2.trans hKx); linarith
      have hKlog : (Kq q : ℝ)  ≤  Real.log q := hKx.trans (xq_div_le_log q (by omega))
      have hlogq : Real.log q  ≤  Real.log (xq q) := Real.log_le_log hq0 (by linarith)
      have hL : 0 < Real.log (xq q) := Real.log_pos (by linarith)
      have hC' : 4 * C'  ≤  Real.log q := by
        rw [← Real.log_exp (4 * C')]; exact Real.log_le_log (Real.exp_pos _) hqe
      have hper : ∀ h ∈ Ico 1 (Kq q),
          (1 - η (u / 4)) * V (zq q u) * (S2 (zq q u) (h * q) *
            (((Nat.primeCounting ⌊xq q - h * q⌋₊ : ℝ) - Nat.primeCounting ⌊zq q u⌋₊)
              + ((Nat.primeCounting ⌊xq q⌋₊ : ℝ) - Nat.primeCounting (h * q))))
            - 4 * (C * xq q / Real.log (xq q) ^ 4)
           ≤  (Mplus q u h : ℝ) + Mminus q u h := by
        intro h hh
        rw [Finset.mem_Ico] at hh
        have hhK : ((h : ℝ) + 1)  ≤  Kq q := by exact_mod_cast hh.2
        have hhx : ((h : ℝ) + 1) * q  ≤  xq q := by
          have := hhK.trans hKx
          rwa [le_div_iff₀ hq0] at this
        exact per_h hFL hC q u h ((u : ℝ) / 4) hz3 hs hlev hh.1 hhx hzq
      have hsum := Finset.sum_le_sum hper
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul] at hsum

      have hB : 0  ≤  C * xq q / Real.log (xq q) ^ 4 := by
        have h1 : bvS (xq q) (xq q) (bminus 2)  ≤  C * xq q / Real.log (xq q) ^ 4 := by
          have := hC (xq q) (by linarith) (xq q) (by linarith) le_rfl (bminus 2) (bminus_coprime 2)
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
          exact this
        exact (bvS_nonneg _ _ _).trans h1
      have hB' : C * xq q / Real.log (xq q) ^ 4  ≤  C' * xq q / Real.log (xq q) ^ 4 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
      have hcast : ((Kq q - 1 : ℕ) : ℝ)  ≤  Real.log (xq q) := by
        have : ((Kq q - 1 : ℕ) : ℝ)  ≤  Kq q := by exact_mod_cast Nat.sub_le _ _
        linarith
      have herr := err_alg hL hx0 hcast (hC'.trans hlogq) (hB.trans hB')
      have hmono : ((Kq q - 1 : ℕ) : ℝ) * (4 * (C * xq q / Real.log (xq q) ^ 4))
           ≤  ((Kq q - 1 : ℕ) : ℝ) * (4 * (C' * xq q / Real.log (xq q) ^ 4)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have e : η (u / 4) = η ((u : ℝ) / 4) := rfl
      linarith

end Erdos971
end

section
open Real Finset Filter Topology

namespace Erdos971

lemma cube_le_choose (w : ℕ) : (w : ℝ) ^ 3  ≤  24 * (w.choose 3 : ℝ) + 4 * w := by
  rcases Nat.lt_or_ge w 3 with hw | hw
  · interval_cases w <;> norm_num [Nat.choose]
  · obtain ⟨m, rfl⟩ : ∃ m, w = m + 3 := ⟨w - 3, by omega⟩
    have h6 : ((m + 3).choose 3 : ℝ) * 6 = (m + 3) * (m + 2) * (m + 1) := by
      have := Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3
      simp [Nat.descFactorial_succ, Nat.factorial] at this
      have e : (m + 3).choose 3 * 6 = (m + 3) * (m + 2) * (m + 1) := by
        rw [mul_comm, ← this]; ring
      exact_mod_cast e
    push_cast
    nlinarith [h6, sq_nonneg ((m : ℝ) + 1)]

lemma exists_sorted3 {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ ({x, y, z} : Finset ℕ) = {a, b, c} := by
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact ⟨x, y, z, h1, h3, rfl⟩
  · exact ⟨x, z, y, h2, h3, by ext n; simp; tauto⟩
  · omega
  · exact ⟨z, x, y, h2, h1, by ext n; simp; tauto⟩
  · exact ⟨y, x, z, h1, h2, by ext n; simp; tauto⟩
  · omega
  · exact ⟨y, z, x, h3, h2, by ext n; simp; tauto⟩
  · exact ⟨z, y, x, h3, h1, by ext n; simp; tauto⟩

noncomputable def Wset (q u a : ℕ) : Finset ℕ :=
  (Icc 1 ⌊xq q⌋₊).filter (fun n : ℕ => Nat.Coprime n (Pz (zq q u)) ∧ n ≡ a [MOD q])

lemma Wc_eq_card (q u a : ℕ) : Wc q u a = (Wset q u a).card := rfl

noncomputable def Qset (q u h k : ℕ) : Finset ℕ :=
  (Icc 1 ⌊xq q⌋₊).filter (fun n => Nat.Coprime (n * (n + h) * (n + k)) (Pz (zq q u)))

lemma sum_choose_three_le (q u : ℕ) (hq : 0 < q) :
    ∑ a ∈ reduced q, (Wc q u a).choose 3
       ≤  ∑ k ∈ Icc 1 (Kq q), ∑ h ∈ Ico 1 k, Qtrip q u (h * q) (k * q) := by
  classical
  set L := (reduced q).sigma (fun a => (Wset q u a).powersetCard 3) with hL
  set Tg := (Icc 1 (Kq q)).sigma (fun k => (Ico 1 k).sigma (fun h => Qset q u (h * q) (k * q)))
    with hTg
  have hLc : L.card = ∑ a ∈ reduced q, (Wc q u a).choose 3 := by
    rw [hL, card_sigma]; simp [Wc_eq_card, card_powersetCard]
  have hTc : Tg.card = ∑ k ∈ Icc 1 (Kq q), ∑ h ∈ Ico 1 k, Qtrip q u (h * q) (k * q) := by
    rw [hTg, card_sigma]; simp [card_sigma, Qtrip, Qset]
  let g : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → (Σ _ : ℕ, Finset ℕ) :=
    fun t => ⟨t.2.2 % q, {t.2.2, t.2.2 + t.2.1 * q, t.2.2 + t.1 * q}⟩
  have hsub : L  ⊆  Tg.image g := by
    intro ⟨a, T⟩ hT
    simp only [hL, mem_sigma, mem_powersetCard] at hT
    obtain ⟨ha, hTs, hT3⟩ := hT
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hT3
    obtain ⟨n1, n2, n3, h12, h23, hset⟩ := exists_sorted3 hxy hxz hyz
    rw [hset] at hTs ⊢
    have hm : ∀ n ∈ ({n1, n2, n3} : Finset ℕ), n ∈ Wset q u a := fun n hn => hTs hn
    have h1 := hm n1 (by simp); have h2 := hm n2 (by simp); have h3 := hm n3 (by simp)
    simp only [Wset, mem_filter, mem_Icc] at h1 h2 h3
    have ha' : a < q := by simp [reduced] at ha; exact ha.1

    have hd2 : q ∣ n2 - n1 := (Nat.modEq_iff_dvd' h12.le).1 (h1.2.2.trans h2.2.2.symm)
    have hd3 : q ∣ n3 - n1 := (Nat.modEq_iff_dvd' (h12.trans h23).le).1 (h1.2.2.trans h3.2.2.symm)
    obtain ⟨hh, hhq⟩ := hd2
    obtain ⟨kk, hkq⟩ := hd3
    have hn2 : n2 = n1 + hh * q := by rw [mul_comm]; omega
    have hn3 : n3 = n1 + kk * q := by rw [mul_comm]; omega
    have hhpos : 1  ≤  hh := by
      rcases Nat.eq_zero_or_pos hh with h0 | h0
      · subst h0; omega
      · exact h0
    have hhk : hh < kk := by
      by_contra hc; push_neg at hc
      have : hh * q  ≥  kk * q := Nat.mul_le_mul_right q hc
      omega
    have hkK : kk  ≤  Kq q := by
      unfold Kq
      apply Nat.le_floor
      rw [le_div_iff₀ (by exact_mod_cast hq)]
      have hx : (n3 : ℝ)  ≤  ⌊xq q⌋₊ := by exact_mod_cast h3.1.2
      have hfl : (⌊xq q⌋₊ : ℝ)  ≤  xq q := Nat.floor_le (by
        by_contra hneg; push_neg at hneg
        have : ⌊xq q⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
        omega)
      have : ((kk * q : ℕ) : ℝ)  ≤  n3 := by exact_mod_cast (show kk * q  ≤  n3 by omega)
      push_cast at this; linarith
    refine mem_image.2 ⟨⟨kk, ⟨hh, n1⟩⟩, ?_, ?_⟩
    · simp only [hTg, mem_sigma, mem_Icc, mem_Ico, Qset, mem_filter]
      refine ⟨⟨by omega, hkK⟩, ⟨hhpos, hhk⟩, h1.1, ?_⟩
      rw [← hn2, ← hn3]
      exact Nat.Coprime.mul_left (Nat.Coprime.mul_left h1.2.1 h2.2.1) h3.2.1
    · simp only [g]
      have hmod : n1 % q = a := by
        have := h1.2.2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt ha']
      rw [hmod, ← hn2, ← hn3]
  calc ∑ a ∈ reduced q, (Wc q u a).choose 3 = L.card := hLc.symm
    _  ≤  (Tg.image g).card := card_le_card hsub
    _  ≤  Tg.card := card_image_le
    _ = _ := hTc

lemma prime_coprime_Pz {p : ℕ} (hp : p.Prime) {z : ℝ} (hz : z < p) : Nat.Coprime p (Pz z) := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  unfold Pz at hd
  obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hd
  simp only [primesLT, mem_filter, mem_range] at hr
  have := (Nat.prime_dvd_prime_iff_eq hp hr.2.1).1 hpr
  subst this
  linarith [hr.2.2]

lemma coprime_mod_iff_mc (p q : ℕ) : Nat.Coprime (p % q) q ↔ Nat.Coprime p q := by
  unfold Nat.Coprime; rw [← Nat.gcd_rec, Nat.gcd_comm]

noncomputable def Gset (q u : ℕ) : Finset ℕ :=
  (Icc 1 ⌊xq q⌋₊).filter (fun p : ℕ => p.Prime ∧ zq q u < (p : ℝ) ∧ Nat.Coprime p q)

lemma sum_Gset_fiber (q u : ℕ) (hq : 0 < q) (F : ℕ → ℝ) :
    ∑ p ∈ Gset q u, F (p % q) = ∑ a ∈ reduced q, (Nc q u a : ℝ) * F a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Gset q u) (t := reduced q) (g := fun p => p % q)]
  · refine Finset.sum_congr rfl (fun a ha => ?_)
    have ha' : a < q ∧ Nat.Coprime a q := by simpa [reduced] using ha
    have hset : (Gset q u).filter (fun p => p % q = a)
        = (Icc 1 ⌊xq q⌋₊).filter (fun p : ℕ => p.Prime ∧ zq q u < (p : ℝ) ∧ p ≡ a [MOD q]) := by
      ext p
      simp only [Gset, mem_filter, Nat.ModEq, Nat.mod_eq_of_lt ha'.1]
      constructor
      · rintro ⟨⟨h1, h2, h3, _⟩, h5⟩; exact ⟨h1, h2, h3, h5⟩
      · rintro ⟨h1, h2, h3, h5⟩
        refine ⟨⟨h1, h2, h3, ?_⟩, h5⟩
        rw [← coprime_mod_iff_mc, h5]; exact ha'.2
    rw [Finset.sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]), sum_const, hset]
    simp [Nc, nsmul_eq_mul]
  · intro p hp
    simp only [Gset, mem_filter] at hp
    simp only [reduced, mem_filter, mem_range]
    exact ⟨Nat.mod_lt _ hq, (coprime_mod_iff_mc p q).2 hp.2.2.2⟩

lemma partners_le (q u p : ℕ) (hq : 0 < q) (hp : p ∈ Gset q u) :
    1 + ((Ico 1 (Kq q)).filter
          (fun h => p + h * q  ≤  ⌊xq q⌋₊ ∧ Nat.Coprime (p + h * q) (Pz (zq q u)))).card
      + ((Ico 1 (Kq q)).filter
          (fun h => h * q < p ∧ Nat.Coprime (p - h * q) (Pz (zq q u)))).card
       ≤  Wc q u (p % q) := by
  classical
  set U := (Ico 1 (Kq q)).filter
    (fun h => p + h * q  ≤  ⌊xq q⌋₊ ∧ Nat.Coprime (p + h * q) (Pz (zq q u)))
  set L := (Ico 1 (Kq q)).filter
    (fun h => h * q < p ∧ Nat.Coprime (p - h * q) (Pz (zq q u)))
  simp only [Gset, mem_filter, mem_Icc] at hp
  obtain ⟨⟨hp1, hpx⟩, hpp, hpz, hpq⟩ := hp
  have hUi : Set.InjOn (fun h => p + h * q) U := by
    intro a _ b _ hab; simp only at hab
    exact Nat.eq_of_mul_eq_mul_right hq (by omega)
  have hLi : Set.InjOn (fun h => p - h * q) L := by
    intro a ha b hb hab; simp only at hab
    have ha' := (mem_filter.1 ha).2.1; have hb' := (mem_filter.1 hb).2.1
    exact Nat.eq_of_mul_eq_mul_right hq (by omega)
  have hd1 : Disjoint ({p} : Finset ℕ) (U.image (fun h => p + h * q)) := by
    rw [disjoint_singleton_left, mem_image]
    rintro ⟨h, hh, he⟩
    have : 1  ≤  h := (mem_Ico.1 (mem_filter.1 hh).1).1
    have : 1 * q  ≤  h * q := Nat.mul_le_mul_right q this
    omega
  have hd2 : Disjoint ({p} ∪ U.image (fun h => p + h * q)) (L.image (fun h => p - h * q)) := by
    rw [disjoint_left]
    intro n hn hn'
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hn'
    have h1 : 1  ≤  h := (mem_Ico.1 (mem_filter.1 hh).1).1
    have h2 := (mem_filter.1 hh).2.1
    have : 1 * q  ≤  h * q := Nat.mul_le_mul_right q h1
    rcases mem_union.1 hn with hn | hn
    · rw [mem_singleton] at hn; omega
    · obtain ⟨h', hh', he⟩ := mem_image.1 hn; omega
  have hsub : {p} ∪ U.image (fun h => p + h * q) ∪ L.image (fun h => p - h * q)
       ⊆  Wset q u (p % q) := by
    intro n hn
    simp only [Wset, mem_filter, mem_Icc]
    rcases mem_union.1 hn with hn | hn
    · rcases mem_union.1 hn with hn | hn
      · rw [mem_singleton] at hn; subst hn
        exact ⟨⟨hp1, hpx⟩, prime_coprime_Pz hpp hpz, (Nat.mod_modEq n q).symm⟩
      · obtain ⟨h, hh, rfl⟩ := mem_image.1 hn
        obtain ⟨-, hx, hc⟩ := mem_filter.1 hh
        refine ⟨⟨by omega, hx⟩, hc, ?_⟩
        show (p + h * q) % q = p % q % q
        simp [Nat.add_mul_mod_self_right]
    · obtain ⟨h, hh, rfl⟩ := mem_image.1 hn
      obtain ⟨-, hlt, hc⟩ := mem_filter.1 hh
      refine ⟨⟨by omega, by omega⟩, hc, ?_⟩
      show (p - h * q) % q = p % q % q
      rw [Nat.mod_mod]
      conv_rhs => rw [show p = (p - h * q) + h * q by omega]
      simp [Nat.add_mul_mod_self_right]
  calc 1 + U.card + L.card
      = ({p} ∪ U.image (fun h => p + h * q) ∪ L.image (fun h => p - h * q)).card := by
        rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton,
          card_image_of_injOn hUi, card_image_of_injOn hLi]
    _  ≤  (Wset q u (p % q)).card := card_le_card hsub
    _ = Wc q u (p % q) := rfl

lemma card_filter_prime_le (q : ℕ) (hq : 0 < q) (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hS : ∀ p ∈ S, p.Prime) :
    (S.filter P).card  ≤  (S.filter (fun p => P p ∧ Nat.Coprime p q)).card + q.primeFactors.card := by
  classical
  have : S.filter P  ⊆  S.filter (fun p => P p ∧ Nat.Coprime p q) ∪ q.primeFactors := by
    intro p hp
    obtain ⟨hpS, hP⟩ := mem_filter.1 hp
    by_cases hc : Nat.Coprime p q
    · exact mem_union_left _ (mem_filter.2 ⟨hpS, hP, hc⟩)
    · refine mem_union_right _ (Nat.mem_primeFactors.2 ⟨hS p hpS, ?_, hq.ne'⟩)
      exact (Nat.Prime.coprime_iff_not_dvd (hS p hpS)).not_left.1 hc
  exact (card_le_card this).trans (card_union_le _ _)

lemma mixed_count (q u : ℕ) (hq : 0 < q) (hzq : zq q u < q) :
    (∑ a ∈ reduced q, (Nc q u a : ℝ))
        + ∑ h ∈ Ico 1 (Kq q), ((Mplus q u h : ℝ) + Mminus q u h)
        - 2 * (Kq q : ℝ) * q.primeFactors.card
       ≤  ∑ a ∈ reduced q, (Nc q u a : ℝ) * Wc q u a := by
  classical
  have hW := sum_Gset_fiber q u hq (fun a => (Wc q u a : ℝ))
  have hN := sum_Gset_fiber q u hq (fun _ => (1 : ℝ))
  simp only [mul_one, sum_const, nsmul_eq_mul] at hN
  rw [← hW, ← hN]
  set G := Gset q u
  set cU := fun p h => p + h * q  ≤  ⌊xq q⌋₊ ∧ Nat.Coprime (p + h * q) (Pz (zq q u))
  set cL := fun p h => h * q < p ∧ Nat.Coprime (p - h * q) (Pz (zq q u))

  have hper : ∀ p ∈ G, (1 : ℝ) + ((Ico 1 (Kq q)).filter (cU p)).card
      + ((Ico 1 (Kq q)).filter (cL p)).card  ≤  Wc q u (p % q) := by
    intro p hp; exact_mod_cast partners_le q u p hq hp

  have hswap : ∀ c : ℕ → ℕ → Prop, [∀ p h, Decidable (c p h)] →
      ∑ p ∈ G, (((Ico 1 (Kq q)).filter (c p)).card : ℝ)
        = ∑ h ∈ Ico 1 (Kq q), ((G.filter (fun p => c p h)).card : ℝ) := by
    intro c _
    simp only [card_filter]; push_cast
    exact Finset.sum_comm

  have hM : ∀ h ∈ Ico 1 (Kq q),
      (Mplus q u h : ℝ) + Mminus q u h - 2 * q.primeFactors.card
         ≤  ((G.filter (fun p => cU p h)).card : ℝ) + (G.filter (fun p => cL p h)).card := by
    intro h hh
    have h1 : 1  ≤  h := (mem_Ico.1 hh).1
    set Pr := (Icc 1 ⌊xq q⌋₊).filter (fun p : ℕ => p.Prime ∧ zq q u < (p : ℝ))
    have hPr : ∀ p ∈ Pr, p.Prime := fun p hp => (mem_filter.1 hp).2.1
    have e1 : Mplus q u h = (Pr.filter (fun p => cU p h)).card := by
      unfold Mplus; congr 1; ext p; simp [Pr, cU, and_assoc]
    have e2 : Mminus q u h = (Pr.filter (fun p => cL p h)).card := by
      unfold Mminus; congr 1; ext p
      simp only [Pr, cL, mem_filter]
      constructor
      · rintro ⟨hI, hp, hlt, hc⟩
        refine ⟨⟨hI, hp, ?_⟩, hlt, hc⟩
        have : (q : ℝ)  ≤  p := by
          have : 1 * q  ≤  h * q := Nat.mul_le_mul_right q h1
          exact_mod_cast (show q  ≤  p by omega)
        linarith
      · rintro ⟨⟨hI, hp, -⟩, hlt, hc⟩; exact ⟨hI, hp, hlt, hc⟩
    have g1 : ∀ c : ℕ → Prop, [DecidablePred c] →
        (G.filter c).card = (Pr.filter (fun p => c p ∧ Nat.Coprime p q)).card := by
      intro c _; congr 1; ext p; simp [G, Gset, Pr, and_assoc, and_comm, and_left_comm]
    have b1 := card_filter_prime_le q hq Pr (fun p => cU p h) hPr
    have b2 := card_filter_prime_le q hq Pr (fun p => cL p h) hPr
    rw [← g1] at b1 b2
    rw [e1, e2]
    have : ((Pr.filter (fun p => cU p h)).card : ℝ)  ≤  (G.filter (fun p => cU p h)).card
        + q.primeFactors.card := by exact_mod_cast b1
    have : ((Pr.filter (fun p => cL p h)).card : ℝ)  ≤  (G.filter (fun p => cL p h)).card
        + q.primeFactors.card := by exact_mod_cast b2
    linarith
  have hsumM := Finset.sum_le_sum hM
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsumM
  have hK : ((Ico 1 (Kq q)).card : ℝ)  ≤  Kq q := by
    simp only [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
  have hconst : ∑ h ∈ Ico 1 (Kq q), (2 * (q.primeFactors.card : ℝ))
       ≤  2 * (Kq q : ℝ) * q.primeFactors.card := by
    rw [sum_const, nsmul_eq_mul]
    have : (0 : ℝ)  ≤  q.primeFactors.card := by positivity
    nlinarith
  have hsumper := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
    hswap cU, hswap cL] at hsumper
  rw [Finset.sum_add_distrib] at hsumM ⊢
  linarith

end Erdos971
end

section
open Real Finset Filter Topology

namespace Erdos971

lemma ev_gt_one : ∀ᶠ q : ℕ in atTop, (1 : ℝ) < q := by
  filter_upwards [eventually_ge_atTop 2] with q hq
  exact_mod_cast (show 1 < q by omega)

lemma ev_small (e m ε : ℝ) (he : e < 1) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ((q : ℝ) * Real.log q) ^ e * (Real.log q) ^ m  ≤  ε * (q / Real.log q) := by
  have h := (isLittleO_log_rpow_rpow_atTop (e + m + 1) (sub_pos.2 he)).bound hε
  have h2 := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h2, eventually_ge_atTop 3] with q hq hq3
  have hq1 : (3 : ℝ)  ≤  q := by exact_mod_cast hq3
  have hq0 : (0 : ℝ) < q := by linarith
  have hl : 0 < Real.log q := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hl _),
    abs_of_pos (Real.rpow_pos_of_pos hq0 _)] at hq
  rw [Real.mul_rpow hq0.le hl.le, ← mul_div_assoc, le_div_iff₀ hl]
  have e1 : (q : ℝ) ^ e * Real.log q ^ e * Real.log q ^ m * Real.log q
      = (q : ℝ) ^ e * Real.log q ^ (e + m + 1) := by
    rw [Real.rpow_add hl, Real.rpow_add hl, Real.rpow_one]; ring
  have e2 : ε * (q : ℝ) = (q : ℝ) ^ e * (ε * (q : ℝ) ^ (1 - e)) := by
    rw [show (q : ℝ) ^ e * (ε * (q : ℝ) ^ (1 - e)) = ε * ((q : ℝ) ^ e * (q : ℝ) ^ (1 - e)) by ring,
      ← Real.rpow_add hq0]; simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hq0.le _)

lemma xq_nonneg (q : ℕ) : 0  ≤  xq q := by
  unfold xq
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)

lemma xq_le_qlog (q : ℕ) : xq q  ≤  q * Real.log q := by
  unfold xq
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q) (Real.log_natCast_nonneg q)

lemma ev_phi_ge : ∀ᶠ q : ℕ in atTop, (q : ℝ) / Real.log q  ≤  q.totient := by
  filter_upwards [q_le_xq, eventually_ge_atTop 3] with q hq hq3
  have hl : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  rw [div_le_iff₀ hl]; unfold xq at hq; linarith

lemma Kq_le_log (q : ℕ) (hq : 0 < q) : (Kq q : ℝ)  ≤  Real.log q := by
  unfold Kq
  have h0 : 0  ≤  xq q / q := div_nonneg (xq_nonneg q) (Nat.cast_nonneg _)
  calc (⌊xq q / q⌋₊ : ℝ)  ≤  xq q / q := Nat.floor_le h0
    _  ≤  Real.log q := by
      rw [div_le_iff₀ (by exact_mod_cast hq)]; linarith [xq_le_qlog q]

lemma q_mul_Kq_le (q : ℕ) (hq : 0 < q) : (q : ℝ) * Kq q  ≤  xq q := by
  unfold Kq
  have h0 : 0  ≤  xq q / q := div_nonneg (xq_nonneg q) (Nat.cast_nonneg _)
  have := Nat.floor_le h0
  rw [le_div_iff₀ (by exact_mod_cast hq)] at this
  linarith

lemma ev_xpow_small (e ε : ℝ) (he : e < 1) (he0 : 0  ≤  e) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, xq q ^ e  ≤  ε * q.totient := by
  filter_upwards [ev_small e 0 ε he hε, ev_phi_ge, eventually_ge_atTop 3] with q h1 h2 h3
  have hl : 1  ≤  Real.log q := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have h3' : (3 : ℝ)  ≤  q := by exact_mod_cast h3
    linarith
  rw [Real.rpow_zero, mul_one] at h1
  calc xq q ^ e  ≤  ((q : ℝ) * Real.log q) ^ e :=
        Real.rpow_le_rpow (xq_nonneg q) (xq_le_qlog q) he0
    _  ≤  ε * (q / Real.log q) := h1
    _  ≤  ε * q.totient := mul_le_mul_of_nonneg_left h2 hε.le

lemma V_nonneg (z : ℝ) : 0  ≤  V z := by
  unfold V
  apply Finset.prod_nonneg
  intro p hp
  simp only [primesLT, mem_filter] at hp
  have : (1 : ℝ)  ≤  p := by exact_mod_cast hp.2.1.one_lt.le
  rw [sub_nonneg, div_le_one (by linarith)]; exact this

lemma Aq_nonneg (q u : ℕ) : 0  ≤  Aq q u := by
  unfold Aq; exact div_nonneg (mul_nonneg (xq_nonneg q) (V_nonneg _)) (Nat.cast_nonneg _)

lemma eta_small (η : ℝ → ℝ) (hη : Tendsto (fun s => s * η s) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ u₁ : ℕ, ∀ u : ℕ, u₁  ≤  u → |η (u / 4)|  ≤  ε ∧ |(u : ℝ) * η (u / 4)|  ≤  ε := by
  have h4 : Tendsto (fun u : ℕ => ((u : ℝ) / 4) * η (u / 4)) atTop (𝓝 0) :=
    hη.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  have hev := (h4.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / 4 by positivity)))
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 4))
  refine ⟨u₁, fun u hu => ?_⟩
  obtain ⟨hb, h4u⟩ := hu₁ u hu
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
  have hu4 : (4 : ℝ)  ≤  u := by exact_mod_cast h4u
  have habs : |(u : ℝ) * η (u / 4)| = 4 * |(u : ℝ) / 4 * η (u / 4)| := by
    rw [← abs_of_pos (show (0 : ℝ) < 4 by norm_num), ← abs_mul]; ring_nf
  have h2 : |(u : ℝ) * η (u / 4)|  ≤  ε := by rw [habs]; linarith
  refine ⟨?_, h2⟩
  have : |(u : ℝ) * η (u / 4)| = u * |η (u / 4)| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg u)]
  rw [this] at h2
  have : |η (u / 4)|  ≤  u * |η (u / 4)| := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  linarith

theorem third_moment : ∃ u₀ : ℕ, ∀ u : ℕ, u₀  ≤  u → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ q : ℕ in atTop, avg q (fun a => (Wc q u a : ℝ) ^ 3)  ≤  B := by
  obtain ⟨η, hη, u₁, hdim1⟩ := sieve_dim1
  obtain ⟨u₂, htrip⟩ := sieve_triple
  obtain ⟨C₃, hC₃⟩ := lemma3
  obtain ⟨CM, hCM, hA⟩ := Aq_le
  obtain ⟨u₃, hu₃⟩ := eta_small η hη 1 one_pos
  refine ⟨max (max u₁ u₂) (max u₃ 1), fun u hu => ?_⟩
  have hu1 : u₁  ≤  u := by omega
  have hu2 : u₂  ≤  u := by omega
  have hu3 : u₃  ≤  u := by omega
  have hu1' : 1  ≤  u := by omega
  set C := max C₃ 0 with hC
  set B := 24 * (8 * C * (CM * u) ^ 3 + 1) + 4 * (2 * (CM * u) + 1) with hB
  have hηu := (hu₃ u hu3).1
  refine ⟨B, by positivity, ?_⟩
  have hQz := (Qz_ratio u hu1').eventually_lt_const (show (1 : ℝ) < 2 by norm_num)
  have hK2 : ∀ᶠ q : ℕ in atTop, (Kq q : ℝ) ^ 2 * xq q ^ ((1 : ℝ) / 3)  ≤  q.totient := by
    filter_upwards [ev_small (1 / 3) 3 1 (by norm_num) one_pos, ev_phi_ge,
      eventually_ge_atTop 3] with q h1 h2 h3
    have hl : 0  ≤  Real.log q := Real.log_natCast_nonneg q
    have hK := Kq_le_log q (by omega)
    have hK0 : (0 : ℝ)  ≤  Kq q := Nat.cast_nonneg _
    calc (Kq q : ℝ) ^ 2 * xq q ^ ((1 : ℝ) / 3)
         ≤  Real.log q ^ 2 * ((q : ℝ) * Real.log q) ^ ((1 : ℝ) / 3) := by
          apply mul_le_mul (pow_le_pow_left₀ hK0 hK 2)
            (Real.rpow_le_rpow (xq_nonneg q) (xq_le_qlog q) (by norm_num))
            (Real.rpow_nonneg (xq_nonneg q) _) (by positivity)
      _  ≤  ((q : ℝ) * Real.log q) ^ ((1 : ℝ) / 3) * Real.log q ^ (3 : ℝ) := by
          have hl1 : 1  ≤  Real.log q := by
            rw [Real.le_log_iff_exp_le (by positivity)]
            have : Real.exp 1 < 3 := by
              have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
            have h3' : (3 : ℝ)  ≤  q := by exact_mod_cast h3
            linarith
          rw [mul_comm]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_right₀ hl1 (by norm_num)
      _  ≤  1 * (q / Real.log q) := h1
      _  ≤  q.totient := by linarith
  have hx4 := ev_xpow_small (1 / 4) 1 (by norm_num) (by norm_num) one_pos
  filter_upwards [(hdim1 u hu1).1, htrip u hu2, hQz, hA u hu1', hK2, hx4,
    eventually_ge_atTop 2] with q hW1 htr hQz hAq hK2 hx4 hq2
  have hq0 : 0 < q := by omega
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq0
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  set x := xq q
  set z := zq q u
  set K := Kq q
  set A := Aq q u
  have hx0 : 0  ≤  x := xq_nonneg q
  have hV0 : 0  ≤  V z := V_nonneg z
  have hA0 : 0  ≤  A := Aq_nonneg q u
  have hA' : A * q.totient = x * V z := by
    show Aq q u * q.totient = xq q * V (zq q u)
    unfold Aq; field_simp

  have hstep1 : ∑ a ∈ reduced q, (Wc q u a : ℝ) ^ 3
       ≤  24 * (∑ a ∈ reduced q, ((Wc q u a).choose 3 : ℝ)) + 4 * ∑ a ∈ reduced q, (Wc q u a : ℝ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun a _ => cube_le_choose _)

  have hstep2 : (∑ a ∈ reduced q, ((Wc q u a).choose 3 : ℝ))
       ≤  ∑ k ∈ Icc 1 K, ∑ h ∈ Ico 1 k, (Qtrip q u (h * q) (k * q) : ℝ) := by
    exact_mod_cast sum_choose_three_le q u hq0
  have hstep3 : ∑ k ∈ Icc 1 K, ∑ h ∈ Ico 1 k, (Qtrip q u (h * q) (k * q) : ℝ)
       ≤  2 * x * V z ^ 3 * (C * Qz q z ^ 2 * (K : ℝ) ^ 2) + (K : ℝ) ^ 2 * x ^ ((1 : ℝ) / 3) := by
    have hpt : ∀ k ∈ Icc 1 K, ∀ h ∈ Ico 1 k, (Qtrip q u (h * q) (k * q) : ℝ)
         ≤  2 * x * V z ^ 3 * S3 z (h * q) (k * q) + x ^ ((1 : ℝ) / 3) := by
      intro k hk h hh
      exact htr h k (mem_Ico.1 hh).1 (mem_Ico.1 hh).2 (mem_Icc.1 hk).2
    have hs1 := sum_le_sum (fun k hk => sum_le_sum (fun h hh => hpt k hk h hh))
    refine hs1.trans ?_
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hS3 : ∑ k ∈ Icc 1 K, ∑ h ∈ Ico 1 k, S3 z (h * q) (k * q)  ≤  C * Qz q z ^ 2 * (K : ℝ) ^ 2 :=
      (hC₃ q z K hq0).trans (by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (sq_nonneg _)) (sq_nonneg _))
    have hcnt : ∑ k ∈ Icc 1 K, ((Ico 1 k).card : ℝ) * x ^ ((1 : ℝ) / 3)
         ≤  (K : ℝ) ^ 2 * x ^ ((1 : ℝ) / 3) := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx0 _)
      have : ∀ k ∈ Icc 1 K, ((Ico 1 k).card : ℝ)  ≤  K := by
        intro k hk; simp only [Nat.card_Ico]
        exact_mod_cast (show k - 1  ≤  K by have := (mem_Icc.1 hk).2; omega)
      refine (sum_le_sum this).trans ?_
      simp [sq]
    have h2x : 0  ≤  2 * x * V z ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hS3 h2x]

  have hQz' : Qz q z  ≤  2 * q / q.totient := by
    rw [le_div_iff₀ hφ]; have := hQz; rw [div_lt_iff₀ hqr] at this; linarith
  have hQz0 : 0  ≤  Qz q z := by
    unfold Qz; apply Finset.prod_nonneg; intro p hp
    simp only [primesLT, mem_filter] at hp
    have : (1 : ℝ) < p := by exact_mod_cast hp.1.2.1.one_lt
    exact div_nonneg (by linarith) (by linarith)
  have hKx : (K : ℝ)  ≤  x / q := by rw [le_div_iff₀ hqr]; linarith [q_mul_Kq_le q hq0]
  have hK0 : (0 : ℝ)  ≤  K := Nat.cast_nonneg _
  have hmain : x * V z ^ 3 * (Qz q z ^ 2 * (K : ℝ) ^ 2)  ≤  4 * A ^ 3 * q.totient := by
    have h1 : Qz q z ^ 2 * (K : ℝ) ^ 2  ≤  (2 * q / q.totient) ^ 2 * (x / q) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ hQz0 hQz' 2) (pow_le_pow_left₀ hK0 hKx 2) (by positivity)
        (by positivity)
    have h2 : (2 * q / q.totient : ℝ) ^ 2 * (x / q) ^ 2 = 4 * x ^ 2 / (q.totient : ℝ) ^ 2 := by
      field_simp; ring
    calc x * V z ^ 3 * (Qz q z ^ 2 * (K : ℝ) ^ 2)
         ≤  x * V z ^ 3 * (4 * x ^ 2 / (q.totient : ℝ) ^ 2) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * (x * V z) ^ 3 / (q.totient : ℝ) ^ 2 := by ring
      _ = 4 * A ^ 3 * q.totient := by rw [← hA']; field_simp
  have hA3 : A ^ 3  ≤  (CM * u) ^ 3 := pow_le_pow_left₀ hA0 hAq 3
  have hW1' : ∑ a ∈ reduced q, (Wc q u a : ℝ)  ≤  2 * A * q.totient + 1 * q.totient := by
    have hη1 : 1 + η (u / 4)  ≤  2 := by linarith [le_abs_self (η (u / 4))]
    have : (1 + η (u / 4)) * x * V z  ≤  2 * (x * V z) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hη1 (by positivity)
    rw [mul_assoc 2 A, hA']; linarith
  unfold avg
  rw [div_le_iff₀ hφ]
  have hCnn : 0  ≤  C := le_max_right _ _
  have hT := hstep2.trans hstep3
  have e1 : 2 * x * V z ^ 3 * (C * Qz q z ^ 2 * (K : ℝ) ^ 2)
      = 2 * C * (x * V z ^ 3 * (Qz q z ^ 2 * (K : ℝ) ^ 2)) := by ring
  have t1 : 2 * C * (x * V z ^ 3 * (Qz q z ^ 2 * (K : ℝ) ^ 2))  ≤  2 * C * (4 * A ^ 3 * q.totient) :=
    mul_le_mul_of_nonneg_left hmain (by positivity)
  have t2 : 2 * C * (4 * A ^ 3 * q.totient)  ≤  2 * C * (4 * (CM * u) ^ 3 * q.totient) :=
    mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
  have t3 : 2 * A * q.totient  ≤  2 * (CM * u) * q.totient := by gcongr
  have e2 : B * q.totient = 24 * (2 * C * (4 * (CM * u) ^ 3 * q.totient) + q.totient)
      + 4 * (2 * (CM * u) * q.totient + q.totient) := by rw [hB]; ring
  rw [e1] at hT
  rw [e2]
  linarith

lemma zq_div_q_tendsto (u : ℕ) (hu : 2  ≤  u) :
    Tendsto (fun q : ℕ => zq q u / q) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards with q
    exact lt_of_lt_of_le ha (div_nonneg (Real.rpow_nonneg (xq_nonneg q) _) (Nat.cast_nonneg _))
  · filter_upwards [ev_small (1 / 2) 0 (a / 2) (by norm_num) (by positivity), q_le_xq,
      eventually_ge_atTop 3] with q h1 h2 h3
    have hq3 : (3 : ℝ)  ≤  q := by exact_mod_cast h3
    have hq0 : (0 : ℝ) < q := by linarith
    have hl : 1  ≤  Real.log q := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have : Real.exp 1 < 3 := by
        have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
      linarith
    have hx1 : 1  ≤  xq q := by linarith
    rw [Real.rpow_zero, mul_one] at h1
    have hz : zq q u  ≤  xq q ^ ((1 : ℝ) / 2) := by
      unfold zq
      apply Real.rpow_le_rpow_of_exponent_le hx1
      have : (2 : ℝ)  ≤  u := by exact_mod_cast hu
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hz2 : xq q ^ ((1 : ℝ) / 2)  ≤  ((q : ℝ) * Real.log q) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (xq_nonneg q) (xq_le_qlog q) (by norm_num)
    rw [div_lt_iff₀ hq0]
    have : a / 2 * (q / Real.log q)  ≤  a / 2 * q := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith

lemma omega_le (q : ℕ) (hq : q ≠ 0) : (q.primeFactors.card : ℝ)  ≤  Real.log q / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  exact card_mul_log_le hq (by norm_num) q.primeFactors (subset_refl _)
    (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)

lemma X_lower (q u h : ℕ) (hq0 : 0 < q) (hz2 : 2  ≤  zq q u) (hzq : zq q u < q)
    (hlx : 0 < Real.log (xq q)) (hh : h ∈ Ico 1 (Kq q)) :
    ((Kq q : ℝ) - h) * ((2 * q - zq q u) / Real.log (xq q))
       ≤  (Li (xq q - h * q) - Li (zq q u)) + (Li (xq q) - Li (h * q)) := by
  set x := xq q
  set z := zq q u
  set K := Kq q
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have h1 : (1 : ℝ)  ≤  h := by exact_mod_cast (mem_Ico.1 hh).1
  have hhK : (h : ℝ) + 1  ≤  K := by exact_mod_cast (mem_Ico.1 hh).2
  have hqK : (q : ℝ) * K  ≤  x := q_mul_Kq_le q hq0
  have hq2 : (2 : ℝ) < q := by linarith
  have hxh : (q : ℝ) * (K - h)  ≤  x - h * q := by nlinarith
  have hxh2 : (q : ℝ)  ≤  x - h * q := by nlinarith
  have hhq2 : (2 : ℝ)  ≤  h * q := by nlinarith
  have hhqx : (h : ℝ) * q  ≤  x := by nlinarith
  have a1 := Li_sub_ge hz2 (show z  ≤  x - h * q by linarith)
  have a2 := Li_sub_ge hhq2 hhqx
  have hlog1 : Real.log (x - h * q)  ≤  Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hlog0 : 0 < Real.log (x - h * q) := Real.log_pos (by linarith)
  have b1 : (x - h * q - z) / Real.log x  ≤  (x - h * q - z) / Real.log (x - h * q) :=
    div_le_div_of_nonneg_left (by linarith) hlog0 hlog1
  have c1 : ((K : ℝ) - h) * ((2 * q - z) / Real.log x)
       ≤  (x - h * q - z) / Real.log x + (x - h * q) / Real.log x := by
    rw [← add_div, mul_div_assoc', div_le_div_iff_of_pos_right hlx]
    nlinarith
  linarith

lemma pi_Li_close (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℝ, 2  ≤  Y ∧ ∀ y : ℝ, Y  ≤  y →
      |(Nat.primeCounting ⌊y⌋₊ : ℝ) - Li y|  ≤  ε * (y / Real.log y) := by
  have h := pnt.sub li_asymp
  simp only [sub_self] at h
  have hev := (h.eventually (Metric.ball_mem_nhds 0 hε)).and (eventually_ge_atTop (2 : ℝ))
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hev
  refine ⟨max Y 2, le_max_right _ _, fun y hy => ?_⟩
  obtain ⟨hb, hy2⟩ := hY y (le_trans (le_max_left _ _) hy)
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
  have hy0 : 0 < y := by linarith
  have hl : 0 < Real.log y := Real.log_pos (by linarith)
  have e : (Nat.primeCounting ⌊y⌋₊ : ℝ) - Li y
      = ((Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log y / y - Li y * Real.log y / y) * (y / Real.log y) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (div_pos hy0 hl)]
  exact mul_le_mul_of_nonneg_right hb.le (div_pos hy0 hl).le

lemma X_lower_pi (q u h : ℕ) (hq0 : 0 < q) (hz2 : 2  ≤  zq q u) (hzq : zq q u < q)
    (hlx : 0 < Real.log (xq q)) (hh : h ∈ Ico 1 (Kq q)) (ε Y : ℝ)
    (hY : ∀ y : ℝ, Y  ≤  y → |(Nat.primeCounting ⌊y⌋₊ : ℝ) - Li y|  ≤  ε * (y / Real.log y))
    (hzY : Y  ≤  zq q u) (hε : 0  ≤  ε) :
    ((Kq q : ℝ) - h) * ((2 * q - zq q u) / Real.log (xq q)) - 4 * ε * (xq q / Real.log (zq q u))
       ≤  ((Nat.primeCounting ⌊xq q - h * q⌋₊ : ℝ) - Nat.primeCounting ⌊zq q u⌋₊)
        + ((Nat.primeCounting ⌊xq q⌋₊ : ℝ) - Nat.primeCounting (h * q)) := by
  have hL := X_lower q u h hq0 hz2 hzq hlx hh
  set x := xq q
  set z := zq q u
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have h1 : (1 : ℝ)  ≤  h := by exact_mod_cast (mem_Ico.1 hh).1
  have hhK : (h : ℝ) + 1  ≤  Kq q := by exact_mod_cast (mem_Ico.1 hh).2
  have hqK : (q : ℝ) * Kq q  ≤  x := q_mul_Kq_le q hq0
  have hxh2 : (q : ℝ)  ≤  x - h * q := by nlinarith
  have hhq : (q : ℝ)  ≤  h * q := by nlinarith
  have hhqx : (h : ℝ) * q  ≤  x := by nlinarith
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have bnd : ∀ y : ℝ, z  ≤  y → y  ≤  x →
      |(Nat.primeCounting ⌊y⌋₊ : ℝ) - Li y|  ≤  ε * (x / Real.log z) := by
    intro y hzy hyx
    refine (hY y (le_trans hzY hzy)).trans (mul_le_mul_of_nonneg_left ?_ hε)
    have hly : Real.log z  ≤  Real.log y := Real.log_le_log (by linarith) hzy
    exact div_le_div₀ (by linarith) hyx hlz hly
  have b1 := bnd (x - h * q) (by linarith) (by linarith)
  have b2 := bnd z le_rfl (by linarith)
  have b3 := bnd x (by linarith) le_rfl
  have b4 := bnd (h * q) (by linarith) hhqx
  have hfl : (Nat.primeCounting (h * q) : ℝ) = Nat.primeCounting ⌊(h : ℝ) * q⌋₊ := by
    rw [show (h : ℝ) * q = ((h * q : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  rw [hfl]
  have a1 := neg_abs_le ((Nat.primeCounting ⌊x - h * q⌋₊ : ℝ) - Li (x - h * q))
  have a2 := le_abs_self ((Nat.primeCounting ⌊z⌋₊ : ℝ) - Li z)
  have a3 := neg_abs_le ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Li x)
  have a4 := le_abs_self ((Nat.primeCounting ⌊(h : ℝ) * q⌋₊ : ℝ) - Li (h * q))
  linarith

lemma main_identity (q u : ℕ) (d : ℝ) (hq0 : 0 < q) (hx0 : 0 < xq q) :
    V (zq q u) * ((2 * q - zq q u) / Real.log (xq q) * (d * Qz q (zq q u) * (Kq q : ℝ) ^ 2 / 2))
      = Aq q u * q.totient * ((1 - zq q u / (2 * q)) * d
        * (Qz q (zq q u) * q.totient / q) * ((q : ℝ) * Kq q / xq q) ^ 2
        * (Real.log q / Real.log (xq q))) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq0
  have hlq : Real.log q = xq q / q.totient := by unfold xq; field_simp
  unfold Aq
  rw [hlq]
  field_simp

lemma mixed_final (SNW SW SN SM MT P φ e ε E1 E2 E3 : ℝ)
    (h1 : SN + SM - E1  ≤  SNW) (h2 : MT - E2  ≤  SM) (h3 : SW  ≤  (1 + e) * P + E3)
    (h4 : 15 / 16 * φ  ≤  SN) (h5 : E1  ≤  1 / 32 * φ) (h6 : E2  ≤  1 / 32 * φ) (h7 : E3  ≤  1 / 32 * φ)
    (k1 : e * P  ≤  1 / 16 * φ) (k2 : ε * (1 - e) * P  ≤  1 / 16 * φ)
    (k3 : (1 - e) * P * (1 - ε)  ≤  MT) (hφ : 0  ≤  φ) :
    1 / 2 * φ  ≤  SNW - SW := by
  nlinarith

set_option maxHeartbeats 2000000 in
theorem mixed_moment : ∃ u₀ : ℕ, ∀ u : ℕ, u₀  ≤  u →
    ∀ᶠ q : ℕ in atTop, (1 : ℝ) / 2  ≤  avg q (fun a => ((Nc q u a : ℝ) - 1) * Wc q u a) := by
  obtain ⟨η, hη, u₁, hdim1⟩ := sieve_dim1
  obtain ⟨δ, hδ, hL2⟩ := lemma2_finite
  obtain ⟨CM, hCM, hA⟩ := Aq_le
  obtain ⟨C₂, hC₂⟩ := sum_S2_le
  obtain ⟨u₃, hu₃⟩ := eta_small η hη (min (1 / 2) (1 / (16 * CM))) (by positivity)
  refine ⟨max (max u₁ u₃) 4, fun u hu => ?_⟩
  have hu1 : u₁  ≤  u := by omega
  have hu3 : u₃  ≤  u := by omega
  have hu4 : 4  ≤  u := by omega
  have hur : (4 : ℝ)  ≤  u := by exact_mod_cast hu4
  obtain ⟨hηa, hηb⟩ := hu₃ u hu3
  have hηh : |η (u / 4)|  ≤  1 / 2 := hηa.trans (min_le_left _ _)
  have hηu : |(u : ℝ) * η (u / 4)|  ≤  1 / (16 * CM) := hηb.trans (min_le_right _ _)
  set e := η (u / 4) with he
  set ε1 : ℝ := 1 / (24 * CM * u) with hε1
  have hε1p : 0 < ε1 := by positivity
  have hη0 : 0  ≤  1 - e := by linarith [le_abs_self e]
  set C₂' := max C₂ 0 with hC₂'
  have hC₂'0 : 0  ≤  C₂' := le_max_right _ _
  set ε : ℝ := ε1 / (16 * (C₂' + 1) * u) with hεdef
  have hεp : 0 < ε := by positivity
  obtain ⟨Y, hY2, hY⟩ := pi_Li_close ε hεp

  have hKn : Tendsto (fun q : ℕ => Kq q) atTop atTop := tendsto_natCast_atTop_iff.1 Kq_tendsto
  have hf1 : Tendsto (fun q : ℕ => 1 - zq q u / (2 * q)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((zq_div_q_tendsto u (by omega)).div_const 2)
    simp only [zero_div, sub_zero] at h
    refine h.congr (fun q => ?_); rw [div_div, mul_comm (q : ℝ) 2]
  have hf2 : Tendsto (fun q : ℕ => 1 - δ (Kq q)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hδ.comp hKn)
  have hf4 : Tendsto (fun q : ℕ => (q : ℝ) * Kq q / xq q) atTop (𝓝 1) := by
    have hinv : Tendsto (fun q : ℕ => (q : ℝ) / xq q) atTop (𝓝 0) := by
      refine xq_div_tendsto.inv_tendsto_atTop.congr' ?_
      filter_upwards with q
      simp [inv_div]
    have hlow : Tendsto (fun q : ℕ => 1 - (q : ℝ) / xq q) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [xq_pos, eventually_gt_atTop 0] with q hx hq
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hx]
      unfold Kq
      have := Nat.lt_floor_add_one (xq q / q)
      rw [div_lt_iff₀ hq'] at this
      nlinarith
    · filter_upwards [xq_pos, eventually_gt_atTop 0] with q hx hq
      rw [div_le_one hx]; exact q_mul_Kq_le q hq
  have hρlim : Tendsto (fun q : ℕ => (1 - zq q u / (2 * q)) * (1 - δ (Kq q))
      * (Qz q (zq q u) * q.totient / q) * ((q : ℝ) * Kq q / xq q) ^ 2
      * (Real.log q / Real.log (xq q))) atTop (𝓝 1) := by
    simpa using (((hf1.mul hf2).mul (Qz_ratio u (by omega))).mul (hf4.pow 2)).mul log_ratio
  have hρ := hρlim.eventually_const_lt (show 1 - ε1 / 2 < 1 by linarith)
  have hEN := (avgN_tendsto u (by omega)).eventually_const_lt (show (15 : ℝ) / 16 < 1 by norm_num)
  have hz2 := (zq_tendsto u (by omega)).eventually_ge_atTop (max 2 Y)
  have hzq := (zq_div_q_tendsto u (by omega)).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have hQz2 := (Qz_ratio u (by omega)).eventually_lt_const (show (1 : ℝ) < 2 by norm_num)
  have hlogx : ∀ᶠ q : ℕ in atTop, (32 : ℝ)  ≤  Real.log (xq q) :=
    (Real.tendsto_log_atTop.comp xq_tendsto).eventually_ge_atTop 32
  have herr1 : ∀ᶠ q : ℕ in atTop,
      2 * (Kq q : ℝ) * q.primeFactors.card  ≤  1 / 32 * q.totient := by
    filter_upwards [ev_small 0 2 (1 / 128) (by norm_num) (by norm_num), ev_phi_ge,
      eventually_ge_atTop 3] with q h1 h2 h3
    have hq0 : q ≠ 0 := by omega
    have hK := Kq_le_log q (by omega)
    have hω := omega_le q hq0
    have hl0 : 0  ≤  Real.log q := Real.log_natCast_nonneg q
    have hl2 : Real.log 2 > 1 / 2 := by have := Real.log_two_gt_d9; linarith
    rw [Real.rpow_zero, one_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h1
    have hω' : (q.primeFactors.card : ℝ)  ≤  2 * Real.log q := by
      refine hω.trans ?_
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hK0 : (0 : ℝ)  ≤  Kq q := Nat.cast_nonneg _
    have hω0 : (0 : ℝ)  ≤  q.primeFactors.card := Nat.cast_nonneg _
    have := mul_le_mul hK hω' hω0 hl0
    have : 2 * (Kq q : ℝ) * q.primeFactors.card  ≤  4 * Real.log q ^ 2 := by nlinarith
    linarith
  have herr3 := ev_xpow_small (1 / 4) (1 / 32) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [(hdim1 u hu1).1, (hdim1 u hu1).2, hρ, hEN, hz2, hzq, hQz2, hlogx, herr1, herr3,
    hA u (by omega), q_le_xq, eventually_ge_atTop 2]
    with q hW1 hM hρq hENq hz2q hzqq hQz2q hlogq herr1q herr3q hAq hqx hq2
  have hq0 : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq0
  have hlx : 0 < Real.log (xq q) := by linarith
  have hx0 : 0 < xq q := by linarith
  have hzq' : zq q u < q := by
    have := hzqq; rw [div_lt_iff₀ hqr] at this; linarith
  have hz2' : 2  ≤  zq q u := le_trans (le_max_left _ _) hz2q
  have hzY : Y  ≤  zq q u := le_trans (le_max_right _ _) hz2q
  have hA0 : 0  ≤  Aq q u := Aq_nonneg q u
  have hAφ : Aq q u * q.totient = xq q * V (zq q u) := by unfold Aq; field_simp
  have hMC := mixed_count q u hq0 hzq'
  have hV0 : 0  ≤  V (zq q u) := V_nonneg _
  have hQz0 : 0  ≤  Qz q (zq q u) := by
    unfold Qz; apply Finset.prod_nonneg; intro p hp
    simp only [primesLT, mem_filter] at hp
    have : (1 : ℝ) < p := by exact_mod_cast hp.1.2.1.one_lt
    exact div_nonneg (by linarith) (by linarith)
  set x := xq q with hx
  set z := zq q u with hz
  set K := Kq q with hK
  set ρq := (1 - z / (2 * q)) * (1 - δ K) * (Qz q z * q.totient / q) * ((q : ℝ) * K / x) ^ 2
      * (Real.log q / Real.log x) with hρq_def
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlzx : Real.log z = Real.log x / u := log_zq hx0

  have hsum : ((2 * q - z) / Real.log x) * ∑ h ∈ Ico 1 K, ((K : ℝ) - h) * S2 z (h * q)
      - 4 * ε * (x / Real.log z) * ∑ h ∈ Ico 1 K, S2 z (h * q)
       ≤  ∑ h ∈ Ico 1 K, S2 z (h * q) *
          (((Nat.primeCounting ⌊x - h * q⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊)
            + ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting (h * q))) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro h hh
    have := mul_le_mul_of_nonneg_left
      (X_lower_pi q u h hq0 hz2' hzq' hlx hh ε Y hY hzY hεp.le) (S2_nonneg z (h * q))
    nlinarith [this]
  have hL := hL2 q z K hq0
  have hc0 : 0  ≤  (2 * q - z) / Real.log x := div_nonneg (by linarith) hlx.le
  have hS2sum : ∑ h ∈ Ico 1 K, S2 z (h * q)  ≤  C₂' * Qz q z * K :=
    (hC₂ q z K hq0).trans (by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hQz0)
        (Nat.cast_nonneg _))
  have hQzK : Qz q z * K  ≤  2 * Real.log x := by
    have hQ : Qz q z  ≤  2 * q / q.totient := by
      rw [le_div_iff₀ hφ]; have := hQz2q; rw [div_lt_iff₀ hqr] at this; linarith
    have hKx : (K : ℝ)  ≤  x / q := by rw [le_div_iff₀ hqr]; linarith [q_mul_Kq_le q hq0]
    have hlq : Real.log q  ≤  Real.log x := Real.log_le_log hqr hqx
    calc Qz q z * K  ≤  (2 * q / q.totient) * (x / q) :=
          mul_le_mul hQ hKx (Nat.cast_nonneg _) (by positivity)
      _ = 2 * Real.log q := by rw [hx]; unfold xq; field_simp
      _  ≤  2 * Real.log x := by linarith

  have herrM : (1 - e) * V z * (4 * ε * (x / Real.log z) * ∑ h ∈ Ico 1 K, S2 z (h * q))
       ≤  (1 - e) * (Aq q u * q.totient) * (ε1 / 2) := by
    have h1 : 4 * ε * (x / Real.log z) * ∑ h ∈ Ico 1 K, S2 z (h * q)
         ≤  4 * ε * (x / Real.log z) * (C₂' * (2 * Real.log x)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc ∑ h ∈ Ico 1 K, S2 z (h * q)  ≤  C₂' * Qz q z * K := hS2sum
        _ = C₂' * (Qz q z * K) := by ring
        _  ≤  C₂' * (2 * Real.log x) := mul_le_mul_of_nonneg_left hQzK hC₂'0
    have h2 : 4 * ε * (x / Real.log z) * (C₂' * (2 * Real.log x)) = 8 * ε * C₂' * u * x := by
      rw [hlzx]; field_simp; ring
    have h3 : 8 * ε * C₂' * u  ≤  ε1 / 2 := by
      rw [hεdef]
      have hu0 : (0 : ℝ) < u := by linarith
      rw [show 8 * (ε1 / (16 * (C₂' + 1) * u)) * C₂' * u = ε1 / 2 * (C₂' / (C₂' + 1)) by
        field_simp; ring]
      have : C₂' / (C₂' + 1)  ≤  1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    have h4 : V z * (4 * ε * (x / Real.log z) * ∑ h ∈ Ico 1 K, S2 z (h * q))
         ≤  Aq q u * q.totient * (ε1 / 2) := by
      calc V z * (4 * ε * (x / Real.log z) * ∑ h ∈ Ico 1 K, S2 z (h * q))
           ≤  V z * (8 * ε * C₂' * u * x) := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hV0
        _ = (8 * ε * C₂' * u) * (x * V z) := by ring
        _  ≤  (ε1 / 2) * (x * V z) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = Aq q u * q.totient * (ε1 / 2) := by rw [hAφ]; ring
    calc (1 - e) * V z * (4 * ε * (x / Real.log z) * ∑ h ∈ Ico 1 K, S2 z (h * q))
        = (1 - e) * (V z * (4 * ε * (x / Real.log z) * ∑ h ∈ Ico 1 K, S2 z (h * q))) := by ring
      _  ≤  (1 - e) * (Aq q u * q.totient * (ε1 / 2)) := mul_le_mul_of_nonneg_left h4 hη0
      _ = _ := by ring
  have hmainM : (1 - e) * (Aq q u * q.totient) * ρq
      - (1 - e) * V z * (4 * ε * (x / Real.log z) * ∑ h ∈ Ico 1 K, S2 z (h * q))
       ≤  (1 - e) * V z * ∑ h ∈ Ico 1 K, S2 z (h * q) *
          (((Nat.primeCounting ⌊x - h * q⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊)
            + ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting (h * q))) := by
    have hid := main_identity q u (1 - δ K) hq0 hx0
    have hA1 : (2 * q - z) / Real.log x * ((1 - δ K) * Qz q z * (K : ℝ) ^ 2 / 2)
         ≤  ((2 * q - z) / Real.log x) * ∑ h ∈ Ico 1 K, ((K : ℝ) - h) * S2 z (h * q) :=
      mul_le_mul_of_nonneg_left hL hc0
    have hB := mul_le_mul_of_nonneg_left (hA1.trans (by linarith [hsum] :
      ((2 * q - z) / Real.log x) * ∑ h ∈ Ico 1 K, ((K : ℝ) - h) * S2 z (h * q)
         ≤  ∑ h ∈ Ico 1 K, S2 z (h * q) *
          (((Nat.primeCounting ⌊x - h * q⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊)
            + ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting (h * q)))
          + 4 * ε * (x / Real.log z) * ∑ h ∈ Ico 1 K, S2 z (h * q)))
      (mul_nonneg hη0 hV0)
    have : (1 - e) * V z * ((2 * q - z) / Real.log x * ((1 - δ K) * Qz q z * (K : ℝ) ^ 2 / 2))
        = (1 - e) * (Aq q u * q.totient) * ρq := by
      rw [mul_assoc, hid, hρq_def]; ring
    rw [this] at hB
    linarith
  unfold avg
  rw [le_div_iff₀ hφ]
  have hsplit : ∑ a ∈ reduced q, ((Nc q u a : ℝ) - 1) * Wc q u a
      = ∑ a ∈ reduced q, (Nc q u a : ℝ) * Wc q u a - ∑ a ∈ reduced q, (Wc q u a : ℝ) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl (fun a _ => by ring)
  rw [hsplit]
  have hENq' : 15 / 16 * (q.totient : ℝ)  ≤  ∑ a ∈ reduced q, (Nc q u a : ℝ) := by
    have := hENq; unfold avg at this; rw [lt_div_iff₀ hφ] at this; linarith
  have hW1' : ∑ a ∈ reduced q, (Wc q u a : ℝ)
       ≤  (1 + e) * (Aq q u * q.totient) + x ^ ((1 : ℝ) / 4) := by
    rw [hAφ]; linarith [show (1 + e) * x * V z = (1 + e) * (x * V z) by ring]
  have herr2 : x / Real.log x ^ 2  ≤  1 / 32 * q.totient := by
    have hlqx : Real.log q  ≤  Real.log x := Real.log_le_log hqr hqx
    have hlq0 : 0  ≤  Real.log q := Real.log_natCast_nonneg q
    rw [div_le_iff₀ (by positivity)]
    have hxe : x = q.totient * Real.log q := rfl
    have h32 : (32 : ℝ) * Real.log q  ≤  Real.log x ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h32 hφ.le
    nlinarith
  have hP : 0  ≤  Aq q u * q.totient := mul_nonneg hA0 hφ.le
  have k1 : e * (Aq q u * q.totient)  ≤  1 / 16 * q.totient := by
    have hb : |e| * Aq q u  ≤  1 / 16 := by
      have h1 : |e| * Aq q u  ≤  |e| * (CM * u) := mul_le_mul_of_nonneg_left hAq (abs_nonneg _)
      have h2 : |e| * (CM * u) = CM * |(u : ℝ) * e| := by
        rw [abs_mul, Nat.abs_cast]; ring
      have h3 : CM * |(u : ℝ) * e|  ≤  CM * (1 / (16 * CM)) := mul_le_mul_of_nonneg_left hηu hCM.le
      have h4 : CM * (1 / (16 * CM)) = 1 / 16 := by field_simp
      linarith
    have hb' : e * Aq q u  ≤  1 / 16 := (mul_le_mul_of_nonneg_right (le_abs_self e) hA0).trans hb
    have := mul_le_mul_of_nonneg_right hb' hφ.le
    linarith [show e * (Aq q u * q.totient) = e * Aq q u * q.totient by ring]
  have k2 : ε1 * (1 - e) * (Aq q u * q.totient)  ≤  1 / 16 * q.totient := by
    have h1 : ε1 * Aq q u  ≤  1 / 24 := by
      have : ε1 * Aq q u  ≤  ε1 * (CM * u) := mul_le_mul_of_nonneg_left hAq hε1p.le
      have h2 : ε1 * (CM * u) = 1 / 24 := by rw [hε1]; field_simp
      linarith
    have h2 : 1 - e  ≤  3 / 2 := by linarith [neg_abs_le e]
    have h3 : (1 - e) * (ε1 * Aq q u)  ≤  3 / 2 * (1 / 24) :=
      mul_le_mul h2 h1 (by positivity) (by norm_num)
    have := mul_le_mul_of_nonneg_right h3 hφ.le
    linarith [show ε1 * (1 - e) * (Aq q u * q.totient) = (1 - e) * (ε1 * Aq q u) * q.totient by ring]
  have k3 : (1 - e) * (Aq q u * q.totient) * (1 - ε1)
       ≤  (1 - e) * V z * ∑ h ∈ Ico 1 K, S2 z (h * q) *
          (((Nat.primeCounting ⌊x - h * q⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊)
            + ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting (h * q))) := by
    have hρ' : 1 - ε1 / 2  ≤  ρq := hρq.le
    have := mul_le_mul_of_nonneg_left hρ' (mul_nonneg hη0 hP)
    have hx' : (1 - e) * (Aq q u * q.totient) * (1 - ε1)
        = (1 - e) * (Aq q u * q.totient) * (1 - ε1 / 2) - (1 - e) * (Aq q u * q.totient) * (ε1 / 2) := by
      ring
    linarith [hmainM, herrM]
  exact mixed_final (∑ a ∈ reduced q, (Nc q u a : ℝ) * Wc q u a) (∑ a ∈ reduced q, (Wc q u a : ℝ))
    (∑ a ∈ reduced q, (Nc q u a : ℝ)) (∑ h ∈ Ico 1 K, ((Mplus q u h : ℝ) + Mminus q u h))
    ((1 - e) * V z * ∑ h ∈ Ico 1 K, S2 z (h * q) *
          (((Nat.primeCounting ⌊x - h * q⌋₊ : ℝ) - Nat.primeCounting ⌊z⌋₊)
            + ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting (h * q))))
    (Aq q u * q.totient) q.totient e ε1 (2 * (K : ℝ) * q.primeFactors.card)
    (x / Real.log x ^ 2) (x ^ ((1 : ℝ) / 4)) hMC hM hW1' hENq'
    herr1q herr2 herr3q k1 k2 k3 hφ.le

end Erdos971
end

section
open Finset

theorem occupancy971 {ι : Type*} (s : Finset ι) (N W : ι → ℕ)
    (hNW : ∀ i ∈ s, N i  ≤  W i) (α B : ℝ) (hα : 0 < α) (hB : 0 < B)
    (h1 : α * s.card  ≤  ∑ i ∈ s, ((N i : ℝ) - 1) * W i)
    (h3 : ∑ i ∈ s, (W i : ℝ) ^ 3  ≤  B * s.card) :
    (α ^ 2 / B - (∑ i ∈ s, (N i : ℝ)) / s.card + 1) * s.card
       ≤  ((s.filter (fun i => N i = 0)).card : ℝ) := by
  classical
  set m : ℝ := (s.card : ℝ) with hm

  set R : ι → ℝ := fun i => (N i : ℝ) - 1 + (if N i = 0 then 1 else 0) with hRdef
  have hR0 : ∀ i ∈ s, 0  ≤  R i := by
    intro i _
    simp only [hRdef]
    by_cases h : N i = 0
    · simp [h]
    · have : (1 : ℝ)  ≤  N i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      simp [h]; omega
  have hRW : ∀ i ∈ s, R i  ≤  W i := by
    intro i hi
    have hw : (N i : ℝ)  ≤  W i := by exact_mod_cast hNW i hi
    simp only [hRdef]
    by_cases h : N i = 0
    · simp [h]
    · simp [h]; linarith
  have hmix : ∀ i ∈ s, ((N i : ℝ) - 1) * W i  ≤  R i * W i := by
    intro i _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [hRdef]
    split_ifs <;> linarith

  have hCS : (∑ i ∈ s, R i * W i) ^ 2  ≤  (∑ i ∈ s, R i) * ∑ i ∈ s, R i * (W i : ℝ) ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_eq_mul s hR0
      (fun i hi => mul_nonneg (hR0 i hi) (sq_nonneg _)) (fun i _ => by ring)
  have hRW2 : ∑ i ∈ s, R i * (W i : ℝ) ^ 2  ≤  ∑ i ∈ s, (W i : ℝ) ^ 3 := by
    apply sum_le_sum
    intro i hi
    have := mul_le_mul_of_nonneg_right (hRW i hi) (sq_nonneg (W i : ℝ))
    nlinarith
  have hlow : α * m  ≤  ∑ i ∈ s, R i * W i := le_trans h1 (sum_le_sum hmix)
  have hm0 : 0  ≤  m := by positivity
  have hsq : (α * m) ^ 2  ≤  (∑ i ∈ s, R i) * (B * m) := by
    have hSR : 0  ≤  ∑ i ∈ s, R i := sum_nonneg hR0
    calc (α * m) ^ 2  ≤  (∑ i ∈ s, R i * W i) ^ 2 := by
            exact pow_le_pow_left₀ (by positivity) hlow 2
      _  ≤  (∑ i ∈ s, R i) * ∑ i ∈ s, R i * (W i : ℝ) ^ 2 := hCS
      _  ≤  (∑ i ∈ s, R i) * (B * m) := by
            apply mul_le_mul_of_nonneg_left (le_trans hRW2 h3) hSR

  have hsumR : ∑ i ∈ s, R i = (∑ i ∈ s, (N i : ℝ)) - m + ((s.filter (fun i => N i = 0)).card : ℝ) := by
    simp only [hRdef, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hm]
    rw [Finset.sum_boole]
  rcases eq_or_lt_of_le hm0 with h0 | hpos
  · rw [← h0]; simp
  · have key : α ^ 2 * m / B  ≤  ∑ i ∈ s, R i := by
      rw [div_le_iff₀ hB]
      nlinarith [hsq]
    have : (α ^ 2 / B - (∑ i ∈ s, (N i : ℝ)) / m + 1) * m
        = α ^ 2 * m / B - (∑ i ∈ s, (N i : ℝ)) + m := by
      field_simp
    rw [this]
    linarith [key, hsumR]
end

section
open Filter Finset Real

namespace Erdos971

noncomputable def leastCongruentPrime (a d : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p ≡ a [MOD d]}

def Erdos971Statement : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ d in atTop,
    C * (d.totient : ℝ)  ≤ 
      #{a < d | a.Coprime d ∧ (leastCongruentPrime a d : ℝ) > (1 + c) * d.totient * log d}

end Erdos971
end

section
open Real Finset Filter Topology

namespace Erdos971

lemma card_reduced (q : ℕ) : (reduced q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime, reduced]
  congr 1
  exact Finset.filter_congr (fun a _ => Nat.coprime_comm)

open scoped Classical in

lemma card_hit_le (q lo Y : ℕ) (hlo : lo  ≤  Y) :
    ((reduced q).filter (fun a => ∃ p, p.Prime ∧ lo < p ∧ p  ≤  Y ∧ p ≡ a [MOD q])).card
       ≤  Nat.primeCounting Y - Nat.primeCounting lo := by
  classical
  have hsub : (reduced q).filter (fun a => ∃ p, p.Prime ∧ lo < p ∧ p  ≤  Y ∧ p ≡ a [MOD q])
       ⊆  ((Nat.primesBelow (Y + 1)) \ (Nat.primesBelow (lo + 1))).image (· % q) := by
    intro a ha
    simp only [mem_filter, reduced, mem_range] at ha
    obtain ⟨⟨hal, _⟩, p, hp, hlp, hpY, hpa⟩ := ha
    refine mem_image.2 ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_sdiff, Nat.primesBelow, mem_filter, mem_range]
      exact ⟨⟨by omega, hp⟩, fun h => by omega⟩
    · have : p % q = a % q := hpa
      simp only [this, Nat.mod_eq_of_lt hal]
  have hsub2 : Nat.primesBelow (lo + 1)  ⊆  Nat.primesBelow (Y + 1) := by
    intro p hp
    simp only [Nat.primesBelow, mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  calc _  ≤  _ := card_le_card hsub
    _  ≤  _ := card_image_le
    _ = _ := by
      rw [card_sdiff_of_subset hsub2, Nat.primesBelow_card_eq_primeCounting',
        Nat.primesBelow_card_eq_primeCounting']
      rfl

open scoped Classical in
theorem erdos_971 : Erdos971Statement := by
  obtain ⟨u₁, h3⟩ := third_moment
  obtain ⟨u₂, hm⟩ := mixed_moment
  set u := max (max u₁ u₂) 2 with hu
  have hu2 : 2  ≤  u := by omega
  obtain ⟨B, hB, hW3⟩ := h3 u (by omega)
  have hmix := hm u (by omega)
  set c : ℝ := 1 / (32 * B) with hc
  have hc0 : 0 < c := by positivity
  have hε : (0 : ℝ) < 1 / (64 * B) := by positivity
  refine ⟨c, hc0, 1 / (16 * B), by positivity, ?_⟩
  have hN := (avgN_tendsto u hu2).eventually_lt_const
    (show (1 : ℝ) < 1 + 1 / (64 * B) by linarith)
  have hZ := (pi_z_small u hu2).eventually_lt_const hε
  have hWin := (pi_window c hc0).eventually_lt_const (show c < c + 1 / (64 * B) by linarith)
  filter_upwards [hN, hZ, hWin, eventually_ge_atTop 2, hmix, hW3, q_le_xq]
    with q hN hZ hWin hq2 hmix hW3 hqx
  have hq0 : 0 < q := by omega
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq0
  have hcard : ((reduced q).card : ℝ) = q.totient := by rw [card_reduced]
  have hx0 : 0  ≤  xq q := le_trans (Nat.cast_nonneg q) hqx

  set Zs := (reduced q).filter (fun a => Nc q u a = 0) with hZs
  have hocc := occupancy971 (reduced q) (Nc q u) (Wc q u) (fun i _ => Nc_le_Wc q u i)
    (1 / 2) B (by norm_num) hB
    (by
      rw [hcard]
      have := hmix; unfold avg at this
      rw [le_div_iff₀ hφ] at this
      simpa [mul_comm] using this)
    (by
      rw [hcard]
      have := hW3; unfold avg at this
      rwa [div_le_iff₀ hφ] at this)
  have hNavg : (∑ i ∈ reduced q, (Nc q u i : ℝ)) / (reduced q).card  ≤  1 + 1 / (64 * B) := by
    rw [hcard]; exact hN.le
  have hZs_lb : (1 / (4 * B) - 1 / (64 * B)) * q.totient  ≤  (Zs.card : ℝ) := by
    have h := hocc
    rw [hcard] at h
    have hsum : (∑ i ∈ reduced q, (Nc q u i : ℝ)) / q.totient  ≤  1 + 1 / (64 * B) := by
      rw [← hcard]; exact hNavg
    have : (1 / 2 : ℝ) ^ 2 / B = 1 / (4 * B) := by field_simp; ring
    rw [this] at h
    nlinarith [hsum, hφ]

  set Y := ⌊(1 + c) * xq q⌋₊ with hY
  set X0 := ⌊xq q⌋₊ with hX0
  set Z0 := ⌊zq q u⌋₊ with hZ0
  have hXY : X0  ≤  Y := Nat.floor_le_floor (by nlinarith)
  set T := (reduced q).filter (fun a => ∀ p, p.Prime → p  ≤  Y → ¬ p ≡ a [MOD q]) with hT
  set H1 := (reduced q).filter (fun a => ∃ p, p.Prime ∧ 0 < p ∧ p  ≤  Z0 ∧ p ≡ a [MOD q])
  set H2 := (reduced q).filter (fun a => ∃ p, p.Prime ∧ X0 < p ∧ p  ≤  Y ∧ p ≡ a [MOD q])
  have hcover : Zs  ⊆  T ∪ H1 ∪ H2 := by
    intro a ha
    simp only [hZs, mem_filter] at ha
    obtain ⟨har, hNa⟩ := ha
    by_cases hTa : ∀ p, p.Prime → p  ≤  Y → ¬ p ≡ a [MOD q]
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨har, hTa⟩))
    · push_neg at hTa
      obtain ⟨p, hp, hpY, hpa⟩ := hTa
      by_cases hpX : X0 < p
      · exact mem_union_right _ (mem_filter.2 ⟨har, p, hp, hpX, hpY, hpa⟩)
      · push_neg at hpX
        have hpz : (p : ℝ)  ≤  zq q u := by
          by_contra hlt
          push_neg at hlt
          have : p ∈ (Icc 1 ⌊xq q⌋₊).filter
              (fun p : ℕ => p.Prime ∧ zq q u < (p : ℝ) ∧ p ≡ a [MOD q]) :=
            mem_filter.2 ⟨mem_Icc.2 ⟨hp.one_lt.le, hpX⟩, hp, hlt, hpa⟩
          unfold Nc at hNa
          rw [card_eq_zero] at hNa
          simp [hNa] at this
        have hpZ : p  ≤  Z0 := Nat.le_floor hpz
        exact mem_union_left _ (mem_union_right _
          (mem_filter.2 ⟨har, p, hp, hp.pos, hpZ, hpa⟩))
  have hH1 := card_hit_le q 0 Z0 (Nat.zero_le _)
  have hH2 := card_hit_le q X0 Y hXY
  have hTcount : (Zs.card : ℝ)  ≤  T.card + Nat.primeCounting Z0
      + ((Nat.primeCounting Y : ℝ) - Nat.primeCounting X0) := by
    have h1 : Zs.card  ≤  T.card + H1.card + H2.card :=
      (card_le_card hcover).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    have hmono : Nat.primeCounting X0  ≤  Nat.primeCounting Y := Nat.monotone_primeCounting hXY
    have h2 : (H1.card : ℝ)  ≤  Nat.primeCounting Z0 := by
      have : H1.card  ≤  Nat.primeCounting Z0 := by
        simpa [Nat.primeCounting_zero] using hH1
      exact_mod_cast this
    have h3' : (H2.card : ℝ)  ≤  (Nat.primeCounting Y : ℝ) - Nat.primeCounting X0 := by
      rw [← Nat.cast_sub hmono]; exact_mod_cast hH2
    have : (Zs.card : ℝ)  ≤  T.card + H1.card + H2.card := by exact_mod_cast h1
    linarith
  have hZ' : (Nat.primeCounting Z0 : ℝ)  ≤  1 / (64 * B) * q.totient := by
    have := hZ; rw [div_lt_iff₀ hφ] at this; linarith
  have hWin' : (Nat.primeCounting Y : ℝ) - Nat.primeCounting X0
       ≤  (c + 1 / (64 * B)) * q.totient := by
    have := hWin; rw [div_lt_iff₀ hφ] at this; linarith
  have hT_lb : 1 / (16 * B) * (q.totient : ℝ)  ≤  T.card := by
    have hcB : c = 2 / (64 * B) := by rw [hc]; field_simp; ring
    have e1 : 1 / (4 * B) = 16 / (64 * B) := by field_simp; ring
    have e2 : 1 / (16 * B) = 4 / (64 * B) := by field_simp; ring
    rw [hcB] at hWin'
    rw [e1] at hZs_lb
    rw [e2]
    have hpos : 0  ≤  1 / (64 * B) * (q.totient : ℝ) := by positivity
    have : (16 / (64 * B) - 1 / (64 * B)) * (q.totient : ℝ)
        - 1 / (64 * B) * q.totient - (2 / (64 * B) + 1 / (64 * B)) * q.totient
         ≥  4 / (64 * B) * q.totient := by
      have : (16 / (64 * B) - 1 / (64 * B)) * (q.totient : ℝ)
          - 1 / (64 * B) * q.totient - (2 / (64 * B) + 1 / (64 * B)) * q.totient
          = 11 * (1 / (64 * B) * q.totient) := by ring
      have h4 : 4 / (64 * B) * (q.totient : ℝ) = 4 * (1 / (64 * B) * q.totient) := by ring
      rw [this, h4]; linarith
    linarith

  have hTsub : T  ⊆  (Finset.range q).filter (fun a => a.Coprime q ∧
      (leastCongruentPrime a q : ℝ) > (1 + c) * q.totient * Real.log q) := by
    intro a ha
    simp only [hT, mem_filter, reduced, mem_range] at ha
    obtain ⟨⟨hal, hcop⟩, hTa⟩ := ha
    refine mem_filter.2 ⟨mem_range.2 hal, hcop, ?_⟩
    obtain ⟨p, -, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq Y (by omega) hcop
    have hne : ({p : ℕ | p.Prime ∧ p ≡ a [MOD q]} : Set ℕ).Nonempty := ⟨p, hp, hpa⟩
    have hmem := Nat.sInf_mem hne
    have hgt : Y < leastCongruentPrime a q := by
      by_contra hle
      push_neg at hle
      exact hTa _ hmem.1 hle hmem.2
    have : (1 + c) * xq q < (leastCongruentPrime a q : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((1 + c) * xq q)
      have h2 : ((Y : ℕ) : ℝ) + 1  ≤  (leastCongruentPrime a q : ℝ) := by exact_mod_cast hgt
      linarith
    unfold xq at this
    linarith [show (1 + c) * ((q.totient : ℝ) * Real.log q)
      = (1 + c) * q.totient * Real.log q by ring]
  have hfin := card_le_card hTsub
  have : (1 / (16 * B)) * (q.totient : ℝ)
       ≤  (((Finset.range q).filter (fun a => a.Coprime q ∧
          (leastCongruentPrime a q : ℝ) > (1 + c) * q.totient * Real.log q)).card : ℝ) :=
    hT_lb.trans (by exact_mod_cast hfin)
  convert this using 2
  congr 1
  ext a
  simp

end Erdos971
end

theorem Conjectures.Erdos.P971 :
open Filter Finset Real in
let leastCongruentPrime (a d : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p ≡ a [MOD d]};
∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ d in atTop,
      C * (d.totient : ℝ) ≤
        #{a < d | a.Coprime d ∧ (leastCongruentPrime a d : ℝ) > (1 + c) * d.totient * log d} := by
  exact Erdos971.erdos_971
