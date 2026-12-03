import Mathlib
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Filter.AtTopBot.Ring

/-
Adapted for the locked 4.36 single-file build from hamiltoneyeinc/erdos883-lean, revision 7309ba560c2096927bc793d872201b6924f1f811.
Formalization by Chris Hamilton. Original question and results by Erdős and Sárközy.
Part one uses Cecil Jentges and acknowledges Donald Della Pietra. Part two uses G. N. Sárközy.
Original graph definitions from The Formal Conjectures Authors. Apache License 2.0.
-/

section P883SectionDefs

   
                                           

                                                                         
                                                                           
  

namespace SimpleGraph

                                                                   
def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

                                                                      
def oddCycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m ∈ G.cycleLengths | Odd m}

end SimpleGraph

namespace Erdos883

                                                                                                     
def coprimeGraph : SimpleGraph ℕ :=
  SimpleGraph.fromRel Nat.Coprime

                                                                     
def threshold (n : ℕ) : ℕ :=
  n / 2 + n / 3 - n / 6

end Erdos883
end P883SectionDefs

section P883SectionOrderedHall

                                                                     

namespace Erdos883
open Finset SimpleGraph

variable {α β : Type*}

def H (c : ℕ) : ℕ := if c = 0 then 0 else c + 1

theorem H_mono : Monotone H := by
  intro a b hab
  simp only [H]
  split_ifs <;> omega

section Weights
variable [DecidableEq α] [LinearOrder β]

theorem discarded_tail_bound {Y₀ Y Ω : Finset α} (w : α → β) {b : ℕ}
    (h₀ : Y₀ ⊆ Y) (hY : Y ⊆ Ω) (hb : (Y \ Y₀).card = b)
    (htop : ∀ x ∈ Y \ Y₀, ∀ y ∈ Y₀, w x ≤ w y) (t : β) :
    (Y₀.filter (fun y => w y < t)).card ≤ (Ω.filter (fun x => w x < t)).card - b := by
  let low := Y₀.filter fun y => w y < t
  change low.card ≤ _
  by_cases hn : low.Nonempty
  · obtain ⟨z, hz⟩ := hn
    have hz' := mem_filter.mp hz
    have hd : Disjoint low (Y \ Y₀) := disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp hy).2 (mem_filter.mp hx).1
    have hs : low ∪ (Y \ Y₀) ⊆ Ω.filter (fun x => w x < t) := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_filter.mpr ⟨hY (h₀ (mem_filter.mp hx).1), (mem_filter.mp hx).2⟩
      · exact mem_filter.mpr ⟨hY (mem_sdiff.mp hx).1, (htop x hx z hz'.1).trans_lt hz'.2⟩
    have := card_le_card hs
    rw [card_union_of_disjoint hd, hb] at this
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem discarded_tail_bound_le {Y₀ Y Ω : Finset α} (w : α → β) {b : ℕ}
    (h₀ : Y₀ ⊆ Y) (hY : Y ⊆ Ω) (hb : (Y \ Y₀).card = b)
    (htop : ∀ x ∈ Y \ Y₀, ∀ y ∈ Y₀, w x ≤ w y) (t : β) :
    (Y₀.filter (fun y => w y < t)).card ≤ (Ω.filter (fun x => w x ≤ t)).card - b :=
  (discarded_tail_bound w h₀ hY hb htop t).trans
    (Nat.sub_le_sub_right (card_le_card fun _ h => mem_filter.mpr
      ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.le⟩) _)

end Weights

theorem ordered_gap_bound [LinearOrder β] {l : ℕ} (hl : 1 ≤ l)
    (o : Fin (l + 1) → α) (w : α → β)
    (hs : ∀ i j : Fin (l + 1), 1 ≤ i.val → j.val < l → i.val ≤ j.val → w (o j) ≤ w (o i))
    (t : β) :
    (univ.filter fun i : Fin l => w (o i.castSucc) < t ∨ w (o i.succ) < t).card ≤
      H ((univ.filter fun k : Fin (l + 1) => w (o k) < t).card) := by
  let low := univ.filter fun k : Fin (l + 1) => w (o k) < t
  let gaps := univ.filter fun i : Fin l => w (o i.castSucc) < t ∨ w (o i.succ) < t
  change gaps.card ≤ H low.card
  by_cases he : low = ∅
  · have hh (k : Fin (l + 1)) : ¬ w (o k) < t := fun h =>
      (notMem_empty k) (he ▸ (show k ∈ low by simpa [low] using h))
    simp [gaps, hh]
  let last : Fin l := ⟨l-1, by omega⟩
  let assign (i : Fin l) := if w (o i.succ) < t then i.succ else i.castSucc
  have hcase (i : Fin l) (hi : i ∈ gaps.erase last) (h : ¬ w (o i.succ) < t) : i.val = 0 := by
    obtain ⟨hne, hg⟩ := mem_erase.mp hi
    have hlt : i.val + 1 < l := by
      contrapose! hne
      apply Fin.ext
      dsimp [last]
      omega
    have hleft := (mem_filter.mp hg).2.resolve_right h
    by_contra! hpos
    exact h ((hs i.castSucc i.succ (by change 1 ≤ i.val; omega) hlt (by simp)).trans_lt hleft)
  have hcard : (gaps.erase last).card ≤ low.card := by
    apply card_le_card_of_injOn assign
    · intro i hi
      obtain ⟨_, hg⟩ := mem_erase.mp hi
      simp only [assign, low, SetLike.mem_coe, mem_filter, mem_univ, true_and]
      split_ifs with h
      · exact h
      · exact (mem_filter.mp hg).2.resolve_right h
    · intro i hi j hj hij
      apply Fin.ext
      have hv := congrArg Fin.val hij
      dsimp [assign] at hv
      split_ifs at hv with a b b <;> simp only [Fin.val_succ, Fin.val_castSucc] at hv
      all_goals first | omega | have := hcase i hi ‹_›; omega | have := hcase j hj ‹_›; omega
  have := pred_card_le_card_erase (s := gaps) (a := last)
  simpa [H, card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)] using
    (show gaps.card ≤ low.card + 1 by omega)

theorem ordered_hall {l : ℕ} (L : Fin l → Finset α)
    (h : ∀ j : Fin l, (univ.filter fun i => (L i).card ≤ j.val).card ≤ j.val) :
    ∃ u : Fin l → α, Function.Injective u ∧ ∀ i, u i ∈ L i := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro s
  by_contra! hlt
  have hsl : s.card ≤ l := by simpa using s.card_le_univ
  let j : Fin l := ⟨(s.biUnion L).card, by omega⟩
  have hs : s ⊆ univ.filter fun i => (L i).card ≤ j.val := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, card_le_card (subset_biUnion_of_mem L hi)⟩
  exact hlt.not_ge ((card_le_card hs).trans (h j))

theorem odd_cycle_of_skeleton_connectors (G : SimpleGraph α) {l : ℕ} (hl : 1 ≤ l)
    (o : Fin (l + 1) → α) (u : Fin l → α) (ho : Function.Injective o)
    (hu : Function.Injective u) (close : G.Adj (o (Fin.last l)) (o 0))
    (step : ∀ i : Fin l, G.Adj (o i.castSucc) (u i) ∧ G.Adj (u i) (o i.succ))
    (avoid : ∀ i k, u i ≠ o k) : 2 * l + 1 ∈ G.oddCycleLengths := by
  have path (k : ℕ) (hk : k ≤ l) : ∃ p : G.Walk (o ⟨k, by omega⟩) (o 0),
      p.IsPath ∧ p.length = 2*k ∧ ∀ x ∈ p.support,
        (∃ i : Fin (l+1), i.val ≤ k ∧ x = o i) ∨ (∃ i : Fin l, i.val < k ∧ x = u i) := by
    induction k with
    | zero =>
      refine ⟨.nil, .nil, rfl, ?_⟩
      intro x hx
      exact Or.inl ⟨0, le_rfl, by simpa using hx⟩
    | succ k ih =>
      obtain ⟨p, hp, plen, mem⟩ := ih (by omega)
      let i : Fin l := ⟨k, by omega⟩
      have h₁ : u i ∉ p.support := by
        intro hx
        rcases mem _ hx with ⟨j, _, eq⟩ | ⟨j, hj, eq⟩
        · exact avoid i j eq
        · exact (Nat.ne_of_lt hj) (congrArg Fin.val (hu eq).symm)
      have h₂ : o i.succ ∉ p.support := by
        intro hx
        rcases mem _ hx with ⟨j, hj, eq⟩ | ⟨j, _, eq⟩
        · have hv := congrArg Fin.val (ho eq)
          change k + 1 = j.val at hv
          omega
        · exact avoid j i.succ eq.symm
      refine ⟨.cons (step i).2.symm (.cons (step i).1.symm p), ?_, by simp [plen]; omega, ?_⟩
      · apply (hp.cons h₁).cons
        exact fun hx => (List.mem_cons.mp hx).elim (avoid i i.succ).symm h₂
      · intro x hx
        simp only [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact Or.inl ⟨i.succ, le_rfl, rfl⟩
        · exact Or.inr ⟨i, Nat.lt_succ_self k, rfl⟩
        · rcases mem x hx with ⟨j, hj, eq⟩ | ⟨j, hj, eq⟩
          · exact Or.inl ⟨j, by omega, eq⟩
          · exact Or.inr ⟨j, by omega, eq⟩
  obtain ⟨p,hp,plen,_⟩ := path l le_rfl
  refine ⟨⟨o 0, .cons close.symm p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa using hp, by simp [plen]; omega⟩, by simp [plen]⟩, l, rfl⟩

def odds (n : ℕ) : Finset ℕ := (Icc 1 n).filter Odd

theorem exists_coprime_pair_odd {n : ℕ} (hn : 3 ≤ n) {Y₀ : Finset ℕ}
    (hs : Y₀ ⊆ odds n) (hc : n/3 - n/6 + 1 ≤ Y₀.card) :
    ∃ a ∈ Y₀, ∃ a' ∈ Y₀, a ≠ a' ∧ Nat.Coprime a a' := by
  let group (v : ℕ) := (v-3)/6
  have hm : Set.MapsTo group Y₀ (range (n/3-n/6)) := by
    intro v hv
    have ⟨hv', ho⟩ := mem_filter.mp (hs hv)
    obtain ⟨k,hk⟩ := ho
    have := (mem_Icc.mp hv').2
    apply mem_range.mpr
    dsimp [group]
    omega
  obtain ⟨a, ha, b, hb, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simpa using (show n/3-n/6 < Y₀.card by omega)) hm
  refine ⟨a, ha, b, hb, hne, ?_⟩
  have near {x y : ℕ} (hx : Odd x) (hy : Odd y) (hlt : x < y)
      (hg : group x = group y) : Nat.Coprime x y := by
    by_cases h : x = 1
    · simp [h]
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    dsimp [group] at hg
    have htwo : Nat.Coprime x 2 := Nat.coprime_two_right.mpr ⟨i,hi⟩
    rcases (show y = x+2 ∨ y = x+4 by omega) with rfl | rfl
    · exact Nat.coprime_self_add_right.mpr htwo
    · exact Nat.coprime_self_add_right.mpr (htwo.pow_right 2)
  have oa := (mem_filter.mp (hs ha)).2
  have ob := (mem_filter.mp (hs hb)).2
  rcases lt_or_gt_of_ne hne with h | h
  · exact near oa ob h he
  · exact (near ob oa h he.symm).symm

theorem exists_subset_threshold_add_one {n : ℕ} {A : Finset ℕ} (_hA : A ⊆ Icc 1 n)
    (hc : threshold n < A.card) :
    ∃ B ⊆ A, B.card = threshold n + 1 ∧
      (coprimeGraph.induce (B : Set ℕ)).oddCycleLengths ⊆
        (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  obtain ⟨B,hB,hcB⟩ := exists_subset_card_eq hc
  refine ⟨B,hB,hcB,?_⟩
  rintro k ⟨⟨v,p,hp,hk⟩,ho⟩
  let e := coprimeGraph.induceHomOfLE (show (B : Set ℕ) ⊆ A from hB)
  exact ⟨⟨e v,p.map e.toHom,hp.map e.injective, by simpa using hk⟩,ho⟩

                                                                                 
private theorem sorted_enum [LinearOrder β] (s : Finset α) (w : α → β) :
    ∃ e : Fin s.card ≃ s, Antitone (fun i => w (e i)) := by
  classical
  let f := s.equivFin.symm
  let v (i : Fin s.card) := OrderDual.toDual (w (f i))
  exact ⟨(Tuple.sort v).trans f, Tuple.monotone_sort v⟩

private theorem retain_top [DecidableEq α] [LinearOrder β] (Y : Finset α)
    (w : α → β) {k : ℕ} (hk : k ≤ Y.card) :
    ∃ R ⊆ Y, R.card = k ∧ ∀ x ∈ Y \ R, ∀ y ∈ R, w x ≤ w y := by
  obtain ⟨e,he⟩ := sorted_enum Y w
  let f (i : Fin k) : α := e (i.castLE hk)
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact (e _).property
  · rw [card_image_of_injective, card_univ, Fintype.card_fin]
    exact Subtype.val_injective.comp (e.injective.comp (Fin.castLE_injective hk))
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    let j := e.symm ⟨x,(mem_sdiff.mp hx).1⟩
    have hj : k ≤ j.val := by
      by_contra! h
      apply (mem_sdiff.mp hx).2
      refine mem_image.mpr ⟨⟨j,h⟩,mem_univ _,?_⟩
      change ((e j : Y) : α) = x
      simp [j]
    have h := he (show i.castLE hk ≤ j by change i.val ≤ j.val; omega)
    simpa [f,j] using h

private theorem ordered_skeleton [DecidableEq α] [LinearOrder β] {R : Finset α}
    (w : α → β) {l : ℕ} (hl : 1 ≤ l) (hc : l+1 ≤ R.card)
    {a b : α} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) :
    ∃ o : Fin (l+1) → α, Function.Injective o ∧ (∀ i, o i ∈ R) ∧
      o 0 = a ∧ o (Fin.last l) = b ∧
      ∀ i j : Fin (l+1), 1 ≤ i.val → j.val < l → i.val ≤ j.val → w (o j) ≤ w (o i) := by
  let s := (R.erase a).erase b
  have hc' : s.card = R.card - 2 := by
    simp [s,card_erase_of_mem,ha,hb,hab.symm,Nat.sub_sub]
  obtain ⟨e,he⟩ := sorted_enum s w
  let o (i : Fin (l+1)) : α := if h₀ : i.val = 0 then a else if h : i.val = l then b
    else e ⟨i.val-1, by omega⟩
  have hm (i : Fin s.card) := mem_erase.mp (e i).property
  have hm' (i : Fin s.card) := mem_erase.mp (hm i).2
  refine ⟨o, ?_, ?_, by simp [o], by simp [o, show l ≠ 0 by omega], ?_⟩
  · intro i j eq
    apply Fin.ext
    dsimp [o] at eq
    split_ifs at eq <;> first
      | omega | exact (hab eq).elim | exact (hab eq.symm).elim
      | exact ((hm _).1 eq).elim | exact ((hm _).1 eq.symm).elim
      | exact ((hm' _).1 eq).elim | exact ((hm' _).1 eq.symm).elim
      | have hv := congrArg Fin.val (e.injective (Subtype.ext eq)); dsimp at hv; omega
  · intro i
    dsimp [o]
    split_ifs <;> first | exact ha | exact hb | exact (hm' _).2
  · intro i j hi hj hij
    dsimp [o]
    split_ifs <;> first | omega | exact he (by change i.val-1 ≤ j.val-1; omega)

                                                                            
noncomputable def connectorList (G : SimpleGraph α) (P S : Finset α) (x y : α) : Finset α := by
  classical
  exact (P.filter fun z => G.Adj x z ∧ G.Adj z y) \ S

private theorem mem_connectorList {G : SimpleGraph α} {P S : Finset α} {x y z : α} :
    z ∈ connectorList G P S x y ↔ z ∈ P ∧ G.Adj x z ∧ G.Adj z y ∧ z ∉ S := by
  classical
  simp [connectorList,and_assoc]

private theorem weighted_representatives [DecidableEq α] [LinearOrder β]
    {l b : ℕ} (hl : 1 ≤ l) {R Y Ω : Finset α} (w : α → β)
    (hR : R ⊆ Y) (hY : Y ⊆ Ω) (hb : (Y \ R).card = b)
    (htop : ∀ x ∈ Y \ R, ∀ y ∈ R, w x ≤ w y)
    (o : Fin (l+1) → α) (hi : Function.Injective o) (hm : ∀ i, o i ∈ R)
    (hs : ∀ i j : Fin (l+1), 1 ≤ i.val → j.val < l → i.val ≤ j.val → w (o j) ≤ w (o i))
    (L : Fin l → Finset α) (h : ∀ j : Fin l, ∃ t : β,
      H ((Ω.filter (fun x => w x < t)).card - b) ≤ j.val ∧
      ∀ i : Fin l, t ≤ w (o i.castSucc) → t ≤ w (o i.succ) → j.val < (L i).card) :
    ∃ u : Fin l → α, Function.Injective u ∧ ∀ i, u i ∈ L i := by
  apply ordered_hall
  intro j
  obtain ⟨t, hcount, hgood⟩ := h j
  refine (card_le_card ?_).trans ((ordered_gap_bound hl o w hs t).trans
    ((H_mono ((card_le_card_of_injOn o ?_ hi.injOn).trans
      (discarded_tail_bound w hR hY hb htop t))).trans hcount))
  · intro i hi'
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra! h'
    exact (mem_filter.mp hi').2.not_gt (hgood i h'.1 h'.2)
  · intro i hi'
    exact mem_filter.mpr ⟨hm i,(mem_filter.mp hi').2⟩

section Certificate
variable [DecidableEq α] [LinearOrder β]
    (G : SimpleGraph α) {l b : ℕ} (hl : 1 ≤ l) {R Y Ω : Finset α}
    (w : α → β) (hR : R ⊆ Y) (hY : Y ⊆ Ω) (hb : (Y \ R).card = b)
    (htop : ∀ x ∈ Y \ R, ∀ y ∈ R, w x ≤ w y) (hc : l+1 ≤ R.card)
    {a a' : α} (ha : a ∈ R) (ha' : a' ∈ R) (hadj : G.Adj a a')
    (P : Finset α)
    (cert : ∀ S ⊆ R, S.card = l+1 → ∀ j : Fin l, ∃ t : β,
      H ((Ω.filter (fun x => w x < t)).card - b) ≤ j.val ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → t ≤ w x → t ≤ w y → j.val < (connectorList G P S x y).card)

include hl hR hY hb htop hc ha ha' hadj cert in
theorem weighted_connector_certificate_induce {V : Set α} (hrV : (R : Set α) ⊆ V)
    (hpV : (P : Set α) ⊆ V) : 2*l+1 ∈ (G.induce V).oddCycleLengths := by
  obtain ⟨o,hi,hm,ho,hlast,hs⟩ := ordered_skeleton w hl hc ha ha' hadj.ne
  let S := univ.image o
  have hmem (i) : o i ∈ S := mem_image_of_mem _ (mem_univ i)
  have hsub : S ⊆ R := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hm i
  have hcard : S.card = l+1 := by simp [S,card_image_of_injective _ hi]
  let L (i : Fin l) := connectorList G P S (o i.castSucc) (o i.succ)
  obtain ⟨u,hu,hum⟩ := weighted_representatives hl w hR hY hb htop o hi hm hs L (by
    intro j
    obtain ⟨t, ht, hg⟩ := cert S hsub hcard j
    exact ⟨t,ht,fun i => hg _ (hmem _) _ (hmem _)
      (hi.ne (by intro eq; have := congrArg Fin.val eq; simp at this))⟩)
  classical
  have info (i : Fin l) : u i ∈ P ∧ G.Adj (o i.castSucc) (u i) ∧
      G.Adj (u i) (o i.succ) ∧ u i ∉ S := by
    simpa [L,connectorList,and_assoc] using hum i
  apply odd_cycle_of_skeleton_connectors (G.induce V) hl
    (fun i => ⟨o i,hrV (hm i)⟩) (fun i => ⟨u i,hpV (info i).1⟩)
    (fun _ _ h => hi (congrArg Subtype.val h)) (fun _ _ h => hu (congrArg Subtype.val h))
  · change G.Adj (o (Fin.last l)) (o 0)
    simpa [hlast,ho] using hadj.symm
  · exact fun i => ⟨(info i).2.1,(info i).2.2.1⟩
  · intro i k heq
    have eq : u i = o k := congrArg Subtype.val heq
    exact (info i).2.2.2 (eq ▸ hmem k)

include hl hR hY hb htop hc ha ha' hadj cert in
theorem weighted_connector_certificate : 2*l+1 ∈ G.oddCycleLengths := by
  obtain ⟨⟨v,p,hp,hk⟩,hodd⟩ := weighted_connector_certificate_induce
    G hl w hR hY hb htop hc ha ha' hadj P cert (Set.subset_univ _) (Set.subset_univ _)
  let e := SimpleGraph.Embedding.induce (G := G) (Set.univ : Set α)
  exact ⟨⟨e v,p.map e.toHom,hp.map e.injective,by simpa using hk⟩,hodd⟩

end Certificate

                                                 
def evens (n : ℕ) : Finset ℕ := (Icc 1 (n/2)).image (2 * ·)

def missingEvens (n : ℕ) (A : Finset ℕ) : ℕ := (evens n \ A).card

def pairPool (q x y : ℕ) : Finset ℕ := (Icc 1 q).filter fun z => Nat.Coprime z (x*y)

private theorem even_iff {n x : ℕ} : x ∈ evens n ↔ x ∈ Icc 1 n ∧ ¬ Odd x := by
  simp only [evens,mem_image,mem_Icc,Odd]
  constructor
  · rintro ⟨k,⟨hk,hn⟩,rfl⟩
    exact ⟨⟨by omega,by omega⟩,by rintro ⟨j,hj⟩; omega⟩
  · rintro ⟨⟨hx,hn⟩,ho⟩
    have hmod : x % 2 = 0 := by
      by_contra! h
      exact ho ⟨x/2, by omega⟩
    exact ⟨x/2,⟨by omega,by omega⟩,by omega⟩

private theorem odd_count {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hc : A.card = threshold n + 1) :
    (A ∩ odds n).card = n/3-n/6+1+missingEvens n A := by
  have he : (evens n).card = n/2 := by
    simp [evens,card_image_of_injective _ (show Function.Injective (2*· : ℕ → ℕ) by
      intro i j h; change 2*i = 2*j at h; omega)]
  have heq : A \ evens n = A ∩ odds n := by
    ext x
    simp only [mem_sdiff,mem_inter,odds,mem_filter,even_iff]
    by_cases h : x ∈ A <;> simp [h,show x ∈ A → x ∈ Icc 1 n from fun hx => hA hx]
  have h₁ := card_sdiff_add_card_inter A (evens n)
  have h₂ := card_sdiff_add_card_inter (evens n) A
  rw [inter_comm, he] at h₂
  rw [heq] at h₁
  unfold missingEvens threshold at *
  omega

private theorem coprime_adj {x y : ℕ} (hne : x ≠ y) (h : Nat.Coprime x y) :
    coprimeGraph.Adj x y := ⟨hne,Or.inl h⟩

private theorem coprime_certificate [LinearOrder β] {n l : ℕ} (hn : 6 ≤ n)
    (hl : 1 ≤ l) (hlm : l ≤ n/6) {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hc : A.card = threshold n + 1) (w : ℕ → β) (P : Finset ℕ) (hp : P ⊆ A)
    (cert : ∀ S ⊆ A ∩ odds n, S.card = l+1 → ∀ j : Fin l, ∃ t : β,
      H (((odds n).filter (fun x => w x < t)).card - missingEvens n A) ≤ j.val ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → t ≤ w x → t ≤ w y →
        j.val < (connectorList coprimeGraph P S x y).card) :
    2*l+1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  have hY := odd_count hA hc
  obtain ⟨R,hR,hr,htop⟩ := retain_top (A ∩ odds n) w (k := n/3-n/6+1) (by omega)
  have hRO : R ⊆ odds n := hR.trans inter_subset_right
  obtain ⟨a,ha,a',ha',hne,hcp⟩ := exists_coprime_pair_odd (by omega) hRO hr.ge
  apply weighted_connector_certificate_induce coprimeGraph hl w hR inter_subset_right
    (by have := card_sdiff_add_card_eq_card hR; omega) htop (by omega)
    ha ha' (coprime_adj hne hcp) P (fun S hS => cert S (hS.trans hR))
    (hR.trans inter_subset_left) hp

private theorem count_after_deletions {pool unavailable lists : Finset ℕ} {j : ℕ}
    (h : unavailable.card + j < pool.card) (hs : pool \ unavailable ⊆ lists) :
    j < lists.card := by
  have := card_le_card_sdiff_add_card (s := pool) (t := unavailable)
  have := card_le_card hs
  omega

                                                                           
theorem even_connector_certificate [LinearOrder β] {n l : ℕ} (hn : 6 ≤ n)
    (hl : 1 ≤ l) (hlm : l ≤ n/6) {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hc : A.card = threshold n + 1) (w : ℕ → β)
    (cert : ∀ j : Fin l, ∃ t : β,
      H (((odds n).filter (fun x => w x < t)).card - missingEvens n A) ≤ j.val ∧
      ∀ x ∈ odds n, ∀ y ∈ odds n, x ≠ y → t ≤ w x → t ≤ w y →
        missingEvens n A + j.val < (pairPool (n/2) x y).card) :
    2*l+1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  apply coprime_certificate hn hl hlm hA hc w (A ∩ evens n) inter_subset_left
  intro S hS _ j
  obtain ⟨t,ht,hg⟩ := cert j
  refine ⟨t,ht,?_⟩
  intro x hx y hy hne hxw hyw
  have ho {v} (h : v ∈ S) : v ∈ odds n := (mem_inter.mp (hS h)).2
  have count := hg x (ho hx) y (ho hy) hne hxw hyw
  let pool := (pairPool (n/2) x y).image (2*·)
  apply count_after_deletions (pool := pool) (unavailable := evens n \ A)
  · simpa [pool,card_image_of_injective _ (show Function.Injective (2*· : ℕ → ℕ) by
      intro i j h; change 2*i = 2*j at h; omega),missingEvens] using count
  · intro z hz
    obtain ⟨hz,ha⟩ := mem_sdiff.mp hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨hk,hcp⟩ := mem_filter.mp hk
    have hev : 2*k ∈ evens n := mem_image_of_mem _ hk
    have hnS : 2*k ∉ S := fun hs => (even_iff.mp hev).2 (mem_filter.mp (ho hs)).2
    have hcp' := Nat.coprime_mul_iff_right.mp hcp
    have x2 := (mem_filter.mp (ho hx)).2.coprime_two_right
    have y2 := (mem_filter.mp (ho hy)).2.coprime_two_right
    apply mem_connectorList.mpr
    refine ⟨mem_inter.mpr ⟨?_,hev⟩,?_,?_,hnS⟩
    · by_contra h
      exact ha (mem_sdiff.mpr ⟨hev,h⟩)
    · exact coprime_adj (fun e => hnS (e ▸ hx)) (Nat.coprime_mul_iff_right.mpr ⟨x2,hcp'.1.symm⟩)
    · exact (coprime_adj (x := y) (y := 2*k) (fun e => hnS (e ▸ hy))
        (Nat.coprime_mul_iff_right.mpr ⟨y2,hcp'.2.symm⟩)).symm

                                                                                           
theorem all_connector_certificate [LinearOrder β] {n l : ℕ} (hn : 6 ≤ n)
    (hl : 1 ≤ l) (hlm : l ≤ n/6) {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hc : A.card = threshold n + 1) (w : ℕ → β)
    (cert : ∀ j : Fin l, ∃ t : β,
      H (((odds n).filter (fun x => w x < t)).card - missingEvens n A) ≤ j.val ∧
      ∀ x ∈ odds n, ∀ y ∈ odds n, x ≠ y → t ≤ w x → t ≤ w y →
        n - threshold n + l + j.val < (pairPool n x y).card) :
    2*l+1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  apply coprime_certificate hn hl hlm hA hc w A Subset.rfl
  intro S hS hs j
  obtain ⟨t,ht,hg⟩ := cert j
  refine ⟨t,ht,?_⟩
  intro x hx y hy hne hxw hyw

  have ho {v} (h : v ∈ S) : v ∈ odds n := (mem_inter.mp (hS h)).2
  apply count_after_deletions (pool := pairPool n x y) (unavailable := (Icc 1 n \ A) ∪ S)
  · have := card_union_le (Icc 1 n \ A) S
    have hsize := card_sdiff_add_card_eq_card hA
    simp only [Nat.card_Icc, Nat.add_one_sub_one] at hsize
    have := hg x (ho hx) y (ho hy) hne hxw hyw
    omega
  · intro z hz
    obtain ⟨hz,hu⟩ := mem_sdiff.mp hz
    obtain ⟨hz,hcp⟩ := mem_filter.mp hz
    have hnS : z ∉ S := fun h => hu (mem_union_right _ h)
    have hcp' := Nat.coprime_mul_iff_right.mp hcp
    apply mem_connectorList.mpr
    refine ⟨?_,coprime_adj (fun e => hnS (e ▸ hx)) hcp'.1.symm,
      (coprime_adj (x := y) (y := z) (fun e => hnS (e ▸ hy)) hcp'.2.symm).symm,hnS⟩
    by_contra h
    exact hu (mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩))

                                                                                       
                                                                                   
def rankHall (n l b budget : ℕ) (rank M : ℕ → ℕ) : Prop :=
  ∀ j : Fin l, ∃ r, H (((odds n).filter (fun x => r < rank x)).card - b) ≤ j.val ∧
    budget + j.val < M r

def rankPairBound (n q : ℕ) (rank M : ℕ → ℕ) : Prop :=
  ∀ x ∈ odds n, ∀ y ∈ odds n, x ≠ y → ∀ r, rank x ≤ r → rank y ≤ r →
    M r ≤ (pairPool q x y).card

theorem odd_cycle_of_exact_rank {n l : ℕ} (hn : 6 ≤ n) (hl : 1 ≤ l) (hlm : l ≤ n/6)
    (rank M_even M_all : ℕ → ℕ) (he : rankPairBound n (n/2) rank M_even)
    (ha : rankPairBound n n rank M_all)
    (cert : ∀ b ≤ (odds n).card - (n/3-n/6) - 1,
      rankHall n l b b rank M_even ∨ rankHall n l b (n-threshold n+l) rank M_all)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hc : threshold n < A.card) :
    2*l+1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  obtain ⟨B,hB,hcB,lift⟩ := exists_subset_threshold_add_one hA hc
  apply lift
  have hI := hB.trans hA
  have hY := odd_count hI hcB
  have hmax := card_le_card (inter_subset_right (s₁ := B) (s₂ := odds n))
  let w (x : ℕ) := OrderDual.toDual (rank x)
  rcases cert (missingEvens n B) (by omega) with even | all
  · apply even_connector_certificate hn hl hlm hI hcB w
    intro j
    obtain ⟨r,ht,hm⟩ := even j
    exact ⟨OrderDual.toDual r,ht,fun x hx y hy ne wx wy => hm.trans_le (he x hx y hy ne r wx wy)⟩
  · apply all_connector_certificate hn hl hlm hI hcB w
    intro j
    obtain ⟨r,ht,hm⟩ := all j
    exact ⟨OrderDual.toDual r,ht,fun x hx y hy ne wx wy => hm.trans_le (ha x hx y hy ne r wx wy)⟩

                                                                                           
noncomputable def N_A (n : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℕ :=
  ((odds n).filter (fun x => w x ≤ t)).card

private noncomputable def cutoff (q y : ℕ) := Real.sqrt ((y : ℝ) / (q : ℝ))

noncomputable def Ntilde (n : ℕ) (w : ℕ → ℝ) (y : ℕ) : ℕ :=
  N_A n w (cutoff (n/2) y)

                                                                                       
                                         
noncomputable def y1 (n : ℕ) (w : ℕ → ℝ) : ℕ∞ :=
  if 0 < Ntilde n w 0 then 0 else
    sInf ((fun y : ℕ => (y : ℕ∞)) '' {y : ℕ | 1 ≤ y ∧ y ≤ Ntilde n w y})

noncomputable def allThreshold (n l j : ℕ) : ℝ := cutoff n (n-threshold n+l+j-1)

noncomputable def b_A (n : ℕ) (w : ℕ → ℝ) : ℕ :=
  max (N_A n w (allThreshold n (n/6) 1))
    ((Icc 2 (n/6)).sup fun j => N_A n w (allThreshold n (n/6) j) - (j-2))

def weightPairBound (n q : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ x ∈ odds n, ∀ y ∈ odds n, x ≠ y → ∀ t : ℝ, 0 ≤ t → t ≤ w x → t ≤ w y →
    (q : ℝ)*t^2 < ((pairPool q x y).card : ℝ)

private theorem pair_at_cutoff {n q : ℕ} {w : ℕ → ℝ} (h : weightPairBound n q w)
    (hq : 0 < q) (d : ℕ) {x y : ℕ} (hx : x ∈ odds n) (hy : y ∈ odds n)
    (hne : x ≠ y) (hwx : cutoff q d ≤ w x) (hwy : cutoff q d ≤ w y) :
    d < (pairPool q x y).card := by
  have hh := h x hx y hy hne (cutoff q d) (Real.sqrt_nonneg _) hwx hwy
  have heq : (q : ℝ) * (cutoff q d)^2 = d := by
    rw [cutoff,Real.sq_sqrt (by positivity)]
    field_simp
  rw [heq] at hh
  exact_mod_cast hh

private theorem strict_count_le {n : ℕ} {w : ℕ → ℝ} {s t : ℝ} (h : s ≤ t) :
    ((odds n).filter (fun x => w x < s)).card ≤ N_A n w t :=
  card_le_card fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.le.trans h⟩

private theorem below_first_failure {n y : ℕ} {w : ℕ → ℝ} (hz : Ntilde n w 0 = 0)
    (hy : 1 ≤ y) (hlt : (y : ℕ∞) < y1 n w) : Ntilde n w y < y := by
  by_contra! h
  simp only [y1,hz,lt_self_iff_false,if_false] at hlt
  exact hlt.not_ge (sInf_le ⟨y,⟨hy,h⟩,rfl⟩)

private theorem all_threshold_mono {n l m j : ℕ} (hm : l ≤ m) :
    allThreshold n l j ≤ allThreshold n m j := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast (show n-threshold n+l+j-1 ≤ n-threshold n+m+j-1 by omega)

theorem odd_cycle_of_G_GA_overlap {n : ℕ} (hn : 6 ≤ n) (w_q w_n : ℕ → ℝ)
    (he : weightPairBound n (n/2) w_q) (ha : weightPairBound n n w_n)
    (hzero : Ntilde n w_q 0 = 0) (hover : (b_A n w_n : ℕ∞) ≤ y1 n w_q - ↑(n/6))
    {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hc : threshold n < A.card)
    {L : ℕ} (hodd : Odd L) (hlo : 3 ≤ L) (hhi : L ≤ n/3+1) :
    L ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  obtain ⟨l,rfl⟩ := hodd
  have hl : 1 ≤ l := by omega
  have hlm : l ≤ n/6 := by omega
  obtain ⟨B,hB,hcB,lift⟩ := exists_subset_threshold_add_one hA hc
  apply lift
  let b := missingEvens n B
  by_cases hg : b < b_A n w_n
  · apply even_connector_certificate hn hl hlm (hB.trans hA) hcB w_q
    intro j
    let d := b+j.val
    refine ⟨cutoff (n/2) d,?_,fun _ hx _ hy ne => pair_at_cutoff he (by omega) d hx hy ne⟩
    have hlt : (d : ℕ∞) < y1 n w_q := by
      cases hy : y1 n w_q using ENat.recTopCoe with
      | top => simp
      | coe k =>
        rw [hy,← ENat.natCast_sub] at hover
        have hv : b_A n w_n ≤ k-n/6 := by exact_mod_cast hover
        exact_mod_cast (show d < k by dsimp [d]; omega)
    have hcount := strict_count_le (n := n) (w := w_q) (le_refl (cutoff (n/2) d))
    change _ ≤ Ntilde n w_q d at hcount
    apply (H_mono (Nat.sub_le_sub_right hcount b)).trans
    change H (Ntilde n w_q d - b) ≤ j.val
    by_cases hd : d = 0
    · simp [hd,hzero,H]
    · have hsmall := below_first_failure hzero (by omega : 1 ≤ d) hlt
      have hd' : d = b + j.val := rfl
      unfold H
      split_ifs <;> omega
  · apply all_connector_certificate hn hl hlm (hB.trans hA) hcB w_n
    intro j
    let t := allThreshold n l (j.val+1)
    have ht : t = cutoff n (n-threshold n+l+j.val) := by
      unfold t allThreshold
      congr 1
    refine ⟨t,?_,?_⟩
    · have hcount := strict_count_le (n := n) (w := w_n)
        (all_threshold_mono (n := n) (j := j.val+1) hlm)
      apply (H_mono (Nat.sub_le_sub_right hcount b)).trans
      by_cases hj : j.val = 0
      · have hb := le_max_left (N_A n w_n (allThreshold n (n/6) 1))
            ((Icc 2 (n/6)).sup fun j => N_A n w_n (allThreshold n (n/6) j) - (j-2))
        change _ ≤ b_A n w_n at hb
        simp [hj,H,Nat.sub_eq_zero_of_le (hb.trans (Nat.le_of_not_gt hg))]
      · have hjmem : j.val+1 ∈ Icc 2 (n/6) := mem_Icc.mpr ⟨by omega,by omega⟩
        have hb : N_A n w_n (allThreshold n (n/6) (j.val+1)) - (j.val+1-2) ≤ b_A n w_n :=
          (Finset.le_sup (f := fun k => N_A n w_n (allThreshold n (n/6) k) - (k-2)) hjmem).trans
            (le_max_right _ _)
        unfold H
        split_ifs <;> omega
    · rw [ht]
      exact fun _ hx _ hy ne => pair_at_cutoff ha (by omega) _ hx hy ne

end Erdos883
end P883SectionOrderedHall

section P883SectionSmallRange

                                                                   

namespace Erdos883
namespace SmallRange
open Finset

private def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => p i && every p i

private theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih hr i hi
    · exact hl

private def count (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | q + 1 => count p q + (p (q+1)).toNat

private theorem count_eq (p : ℕ → Bool) (q : ℕ) :
    count p q = ((Icc 1 q).filter fun z => p z).card := by
  induction q with
  | zero => simp [count]
  | succ q ih =>
    rw [count, ih, ← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ q+1), filter_insert]
    have hn : q+1 ∉ ((Icc 1 q).filter fun z => p z) := by simp
    cases p (q+1) <;> simp [hn]

                                                                             
                                                                
private def mask (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => 256 * mask v q + (decide (Nat.Coprime (q+1) v)).toNat

private theorem and_byte (a b : ℕ) (s t : Bool) :
    (256*a + s.toNat) &&& (256*b + t.toNat) = 256*(a &&& b) + (s && t).toNat := by
  let u := (256*a + s.toNat) &&& (256*b + t.toNat)
  have hd : u / 256 = a &&& b := by
    change _ / 2^8 = _
    rw [Nat.and_div_two_pow]
    congr 1 <;> cases s <;> cases t <;> simp <;> omega
  have hm : u % 256 = (s && t).toNat := by
    change _ % 2^8 = _
    rw [Nat.and_mod_two_pow]
    cases s <;> cases t <;> simp
  have := Nat.mod_add_div u 256
  change u = _
  omega

private theorem mask_pool (x y q : ℕ) :
    ((mask x q &&& mask y q) % 255) ≤ (pairPool q x y).card := by
  let p (z : ℕ) := decide (Nat.Coprime z x) && decide (Nat.Coprime z y)
  have he : (mask x q &&& mask y q) % 255 = count p q % 255 := by
    induction q with
    | zero => simp [mask, count]
    | succ q ih =>
      simp only [mask, and_byte, count]
      change (256 * (mask x q &&& mask y q) + (p (q+1)).toNat) % 255 = _
      omega
  rw [he]
  apply (Nat.mod_le ..).trans
  rw [count_eq]
  exact card_le_card fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,
    Nat.coprime_mul_iff_right.mpr (by simpa [p] using (mem_filter.mp hz).2)⟩

                                                                             
private def byte (table i : ℕ) := table / 256^i % 256

private structure Ranking where
  size : ℕ
  ranks : ℕ

private def Ranking.rank (s : Ranking) (x : ℕ) :=
  if x % 2 = 1 ∧ x/2 < s.size then byte s.ranks (x/2) else s.size

private def degree (s : Ranking) (table r : ℕ) :=
  if r < s.size then if r = 0 then 10000 else byte table r else 0

private def pairCheck (s : Ranking) (hi q table : ℕ) : Bool :=
  every (fun r => decide (degree s table (r+1) ≤ degree s table r)) s.size &&
  every (fun i => every (fun j =>
    let x := 2*i+1
    let y := 2*j+1
    decide (degree s table (max (s.rank x) (s.rank y)) ≤
      (mask x q &&& mask y q) % 255)) i) ((hi+1)/2)

private theorem pair_sound {s : Ranking} {hi q table n q' : ℕ}
    (h : pairCheck s hi q table = true) (hn : n ≤ hi) (hq : q ≤ q') :
    rankPairBound n q' s.rank (degree s table) := by
  obtain ⟨hm, hp⟩ := Bool.and_eq_true_iff.mp h
  have anti : Antitone (degree s table) := by
    apply antitone_nat_of_succ_le
    intro r
    by_cases hr : r < s.size
    · exact of_decide_eq_true (every_spec hm r hr)
    · simp [degree, hr, show ¬ r+1 < s.size by omega]
  have lower {i j : ℕ} (hi' : i < (hi+1)/2) (hj : j < i) :
      degree s table (max (s.rank (2*i+1)) (s.rank (2*j+1))) ≤
        (pairPool q (2*i+1) (2*j+1)).card :=
    (of_decide_eq_true (every_spec (every_spec hp i hi') j hj)).trans (mask_pool ..)
  intro x hx y hy hne r hxr hyr
  apply (anti (max_le hxr hyr)).trans
  apply le_trans _ (card_le_card (show pairPool q x y ⊆ pairPool q' x y from
    filter_subset_filter _ (Icc_subset_Icc_right hq)))
  obtain ⟨hx, i, rfl⟩ := mem_filter.mp hx
  obtain ⟨hy, j, rfl⟩ := mem_filter.mp hy
  have := (mem_Icc.mp hx).2
  have := (mem_Icc.mp hy).2
  rcases lt_or_gt_of_ne (show i ≠ j by rintro rfl; exact hne rfl) with hij | hij
  · simpa only [max_comm (s.rank (2*j+1)), pairPool, mul_comm (2*j+1) (2*i+1)] using
      lower (by omega : j < (hi+1)/2) hij
  · exact lower (by omega) hij

                                                                     
                                                                          
private structure Span where
  lo : ℕ
  hi : ℕ
  switch : ℕ
  budget : ℕ
  cuts : ℕ
  evenDegrees : ℕ
  allDegrees : ℕ

private def Span.cut (c : Span) (d : ℕ) :=
  let last := (c.hi+1)/2-1
  if c.cuts = 0 then last - min d last else byte c.cuts (min d last)

private def tailPred (s : Ranking) (r x : ℕ) : Bool :=
  x % 2 == 1 && decide (r < s.rank x)

private def hallCheck (s : Ranking) (c : Span) : Bool :=
  every (fun d => decide (count (tailPred s (c.cut d)) c.hi ≤ d)) ((c.hi+1)/2) &&
  (every (fun b => every (fun j => decide
    (b+j < degree s c.evenDegrees (c.cut (b+(j-1))))) (c.hi/6)) c.switch &&
   every (fun j => decide
    (c.budget+j < degree s c.allDegrees (c.cut (c.switch+(j-1))))) (c.hi/6))

private structure Checked (s : Ranking) (c : Span) : Prop where
  even : pairCheck s c.hi (c.lo/2) c.evenDegrees = true
  all : pairCheck s c.hi c.lo c.allDegrees = true
  hall : hallCheck s c = true
  cost : every (fun n => decide (n-threshold n+n/6 ≤ c.budget)) (c.hi+1) = true

private theorem of_span {s : Ranking} {c : Span} (cert : Checked s c)
    {n l : ℕ} (hn : 6 ≤ n) (hlo : c.lo ≤ n) (hhi : n ≤ c.hi)
    (hl : 1 ≤ l) (hlm : l ≤ n/6)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hc : threshold n < A.card) :
    2*l+1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  apply odd_cycle_of_exact_rank hn hl hlm s.rank (degree s c.evenDegrees)
    (degree s c.allDegrees) (pair_sound cert.even hhi (by omega))
    (pair_sound cert.all hhi hlo) _ hA hc
  have hbudget := of_decide_eq_true (every_spec cert.cost n (by omega))
  obtain ⟨ht, hh⟩ := Bool.and_eq_true_iff.mp cert.hall
  obtain ⟨hev, hal⟩ := Bool.and_eq_true_iff.mp hh
  have tail (d : ℕ) : ((odds n).filter (fun x => c.cut d < s.rank x)).card ≤ d := by
    let e := min d ((c.hi+1)/2-1)
    have ee : c.cut e = c.cut d := by simp [Span.cut, e]
    have h := of_decide_eq_true (every_spec ht e (by dsimp [e]; omega))
    change count (tailPred s (c.cut e)) c.hi ≤ e at h
    rw [ee, count_eq] at h
    apply (card_le_card ?_).trans (h.trans (min_le_left ..))
    intro x hx
    obtain ⟨ho, hr⟩ := mem_filter.mp hx
    obtain ⟨hx, k, hk⟩ := mem_filter.mp ho
    have hodd : x % 2 = 1 := by omega
    exact mem_filter.mpr ⟨Icc_subset_Icc_right hhi hx, by simp [tailPred, hr, hodd]⟩
  intro b _
  have gaps {v : ℕ} (hv : v ≤ b) (j : Fin l) :
      H (((odds n).filter (fun x => c.cut (v+(j.val-1)) < s.rank x)).card-b) ≤ j.val := by
    have := tail (v+(j.val-1))
    unfold H
    split_ifs <;> omega
  by_cases hb : b < c.switch
  · left
    intro j
    exact ⟨_, gaps (le_refl b) j, of_decide_eq_true
      (every_spec (every_spec hev b hb) j.val (by have := j.isLt; omega))⟩
  · right
    intro j
    have h := of_decide_eq_true (every_spec hal j.val (by have := j.isLt; omega))
    exact ⟨_, gaps (by omega : c.switch ≤ b) j, lt_of_le_of_lt (by omega) h⟩


private def rank11 : Ranking := ⟨6,
  0x20501030400⟩

private theorem span11 : Checked rank11
    ⟨6, 11, 3, 5, 0,
     0x202030303ff,
     0x303050606ff⟩ := by constructor <;> decide +kernel

private def rank18 : Ranking := ⟨9,
  0x20801040703050600⟩

private theorem span14 : Checked rank18
    ⟨12, 14, 2, 7, 0x10304050607,
     0x303030506060606ff,
     0x60606090a0b0c0cff⟩ := by constructor <;> decide +kernel

private theorem span18 : Checked rank18
    ⟨15, 18, 4, 9, 0,
     0x304040506060707ff,
     0x608080a0c0c0e0eff⟩ := by constructor <;> decide +kernel

private def rank28 : Ranking := ⟨14,
  0xb08010d05040c03020a06070900⟩

private theorem span26 : Checked rank28
    ⟨19, 26, 6, 13, 0x102030405060708090a0c0d,
     0x4040505050707080909090909ff,
     0x9090b0b0b0e0e101111111213ff⟩ := by constructor <;> decide +kernel

private theorem span28 : Checked rank28
    ⟨27, 28, 5, 13, 0,
     0x6060707070a0a0b0b0b0b0c0dff,
     0xc0c0e0e0e131316171717181aff⟩ := by constructor <;> decide +kernel

private def rank41 : Ranking := ⟨21,
  0x31202101101070f0c061305041409080e0a0b0d00⟩

private theorem span38 : Checked rank41
    ⟨29, 38, 9, 19, 0x1020405060708090a0b0c0d0e0f10111314,
     0x5050505060808080a0a0b0c0d0e0e0e0e0e0e0eff,
     0xb0b0b0b0d101010141417191a1b1b1b1c1d1d1dff⟩ := by constructor <;> decide +kernel

private theorem span41 : Checked rank41
    ⟨39, 41, 8, 20, 0,
     0x8080808090b0b0b0e0e10111111111112131313ff,
     0x10101010121515151c1c1f212223232324252526ff⟩ := by constructor <;> decide +kernel

private def rank59 : Ranking := ⟨30,
  0x41a1203190f021d01091808131707061611051b0b0a1c0d0c150e101400⟩

private theorem span50 : Checked rank59
    ⟨42, 50, 9, 25, 0x10205060708090a0b0c0d0e0f10111314151617181b1c1d,
     0x80808080808080909090d0e0e0e111113131314151515151515151515ff,
     0x111111111111111313131a1d1d1d21212425262728282828292a2a2a2aff⟩ := by constructor <;> decide +kernel

private theorem span59 : Checked rank59
    ⟨51, 59, 11, 29, 0,
     0x90909090909090b0b0b0f0f1111141416161717181818181819191919ff,
     0x141414141414141717171f1f232328282c2c2e2e303030303031313132ff⟩ := by constructor <;> decide +kernel

private def rank82 : Ranking := ⟨41,
  0x1e051728040321021925010c20180b1f140a27090822071a23060e1d160d24100f2611121c13151b00⟩

private theorem span74 : Checked rank82
    ⟨60, 74, 15, 37, 0x1020304060708090a0b0c0d0e0f1011121314151618191a1b1c1d1f2021222324252627,
     0xb0b0b0b0b0b0b0c0c0c0d0d0d0d12121214141418181a1b1c1c1c1d1e1e1e1e1e1e1e1e1e1e1e1eff,
     0x181818181818181919191b1b1b1b2525252929292f2f3335363738393a3a3a3a3a3a3b3c3c3c3c3cff⟩ := by constructor <;> decide +kernel

private theorem span82 : Checked rank82
    ⟨75, 82, 14, 40, 0,
     0xf0f0f0f0f0f0f0f0f0f11111111151517171a1a1d1d202122222323232323232323242525252525ff,
     0x20202020202020202020232323232b2b2f2f34343b3b40424444464647474747474748494949494aff⟩ := by constructor <;> decide +kernel

private def rank110 : Ranking := ⟨55,
  0x6053604033002212b1f012a2010280f1e350e0d290c22320b0a2d23092c1b083407142e13242f1211271d15311716331819261a1c2500⟩

private theorem span107 : Checked rank110
    ⟨83, 107, 25, 53, 0x1020304050708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f30313233343536,
     0x11111111111111111111111212121313131317171718181a1a1d1d212123242526272727272829292929292929292929292929292929ff,
     0x242424242424242424242425252527272727303030313135353a3a424246494b4c4e4f4f4f5051515151515151515152535353535353ff⟩ := by constructor <;> decide +kernel

private theorem span110 : Checked rank110
    ⟨108, 110, 18, 55, 0,
     0x1616161616161616161717171717191919191e1e1e1f1f222226262b2b2e2f3131333434343434343434343434343435363636363636ff,
     0x2e2e2e2e2e2e2e2e2e2f2f2f2f2f323232323e3e3e3f3f44444b4b55555b5e61626566666667686868686868686868696a6a6a6a6a6bff⟩ := by constructor <;> decide +kernel

private def rank140 : Ranking := ⟨70,
  0x504442203370227361f233c2a0135121145100f3e0e2934260d332b0c320b28430a0938082c4007063a2d163921154214133b192e3d181731251a3f1b1c411d1e3020242f00⟩

private theorem span140 : Checked rank140
    ⟨111, 140, 33, 70, 0,
     0x16161616161616161616161717171818181818191919191e1e1e1f2020222222232328292b2b2e2e3032333435353535353536373737373737373737373737373737373737ff,
     0x2f2f2f2f2f2f2f2f2f2f2f3030303131313131333333334040404142424647474848515257575d5d6164666869696a6b6b6b6c6d6d6d6d6d6d6d6d6d6d6d6d6e6f6f6f6f6fff⟩ := by constructor <;> decide +kernel

private def rank170 : Ranking := ⟨85,
  0x230553042a4103324702014e31284014135229123f112e3e252b4933103d0f0e540d0c4b0b34432f0a4235093c08305107064418364d171645371546271c501b1a4819384a1e1d3b2d1f4c20214f22243a262c3900⟩

private theorem span170 : Checked rank170
    ⟨141, 170, 36, 85, 0,
     0x1a1a1d1d1d1d1d1d1d1d1d1d1d1d1d1e1e1e1e1f1f1f1f1f2020202027272727282829292b2c2c2c2c2d2e2e3136363b3b3d3d3f4041424344444444444444454646464646464646464646464646464646464646ff,
     0x37373b3b3b3b3b3b3b3b3b3c3c3c3c3d3d3d3d3e3e3e3e3e404040405151515253535454585a5b5b5b5e5f5f656e6e77777b7b7e80838586878787888989898a8b8b8b8b8b8b8b8b8b8b8b8b8b8b8c8d8d8d8d8dff⟩ := by constructor <;> decide +kernel

private def rank200 : Ranking := ⟨100,
  0x7066105045c2f3b4b03024a4201522a1762163149153a5414135b3930481211603210470f364d2c33563c0e4c0d0c630b0a58093e4f37084e3d1e461d385f1c1b501a3f5a1918514021532e205e1f235522415725244535265927285d292b442d344300⟩

private theorem span200 : Checked rank200
    ⟨171, 200, 41, 100, 0,
     0x21212124242424242424242424242424242424252525252526262626262727272730303030313132333333353536363638393a3d3e434348484a4a4c4e5051515152535353535353535353545555555555555555555555555555555555555555555555ff,
     0x4343434848484848484848484848484a4a4a4a4b4b4b4b4b4c4c4c4c4c4e4e4e4e626262626464666767676b6b6e6e6e7273757b7d868690909494989b9fa1a2a3a4a5a5a6a7a7a7a7a7a7a8a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9aaabababababababff⟩ := by constructor <;> decide +kernel

private def rank230 : Ranking := ⟨115,
  0x4036f02315638435501355e42375419187017166a3441531514524c13602e12711139511045620f0e694436590d0c6e3a0b580a3e57303b6446095c0807720605661f475b3f1e5a481d501c406d1b1a5d23496822215f4a206133266c252463274b6529284f3d2a672b2c6b2d2f4e323c4d00⟩

private theorem span230 : Checked rank230
    ⟨201, 230, 45, 115, 0,
     0x26262629292929292929292929292a2a2a2a2a2a2a2a2b2b2b2b2b2b2c2c2c2c2c2c2d2d2d2d383838383939393a3a3b3b3b3d3f40404043434445454849494b4b4f545458585a5b5d5e5f606060616262626262626262626364646464646464646464646464646464646464646464646464ff,
     0x4f4f4f545454545454545454545456565757585858585959595959595a5a5a5a5a5a5c5c5c5c7474747476767778787979797d8082828288888a8b8b91949496969fa9a9afafb4b7bbbdbec0c1c1c2c3c3c3c4c5c5c5c5c5c6c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c8c9c9c9c9ff⟩ := by constructor <;> decide +kernel

private def rank255 : Ranking := ⟨128,
  0x7c37046036545903025f48017b18177a16355e3e475d153869463d5c14137d1211753b4a5b100f5a530e6b320d7e0c3f620b4c6d0a09744b3c6108077940066505446434416f4d2163201f7f1e1d711c4e67451b664f1a5819497826256824507323226a51286c3a27772a296e2b52702d2c57432e722f307631335639425500⟩

private theorem span255 : Checked rank255
    ⟨231, 255, 44, 127, 0,
     0x2c2c2c2c2c3030303030303030303030303031313131313132323232323232333333333333333434343434424242424243434445454546474747494a4a4a4d4d4e50505354545455565b5b6161656567686b6d6d6e6f6f6f707171717171717171717171717172737373737373737373737373737373737373737373737373ff,
     0x5959595959606060606060606060606061616363646465656666666666666667676767676767696969696985858585858788898b8b8b8c8e8e8e929494949c9c9da0a0a6a9aaaaacadb7b7c2c2cacaced1d6d9dadcdddedfe0e1e1e1e1e2e3e3e3e3e3e3e3e3e4e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e6e7e7e7e7ff⟩ := by constructor <;> decide +kernel

end SmallRange

open SmallRange in
theorem erdos_883_part_i_le_255 {n : ℕ} (hn : n ≤ 255)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) (hc : threshold n < A.card)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (hkn : k ≤ n / 3 + 1) :
    k ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  obtain ⟨l, rfl⟩ := hk_odd
  have hn6 : 6 ≤ n := by omega
  have hl : 1 ≤ l := by omega
  have hlm : l ≤ n/6 := by omega
  by_cases h : n ≤ 11
  · exact of_span span11 hn6 (show 6 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 14
  · exact of_span span14 hn6 (show 12 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 18
  · exact of_span span18 hn6 (show 15 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 26
  · exact of_span span26 hn6 (show 19 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 28
  · exact of_span span28 hn6 (show 27 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 38
  · exact of_span span38 hn6 (show 29 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 41
  · exact of_span span41 hn6 (show 39 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 50
  · exact of_span span50 hn6 (show 42 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 59
  · exact of_span span59 hn6 (show 51 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 74
  · exact of_span span74 hn6 (show 60 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 82
  · exact of_span span82 hn6 (show 75 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 107
  · exact of_span span107 hn6 (show 83 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 110
  · exact of_span span110 hn6 (show 108 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 140
  · exact of_span span140 hn6 (show 111 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 170
  · exact of_span span170 hn6 (show 141 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 200
  · exact of_span span200 hn6 (show 171 ≤ n by omega) h hl hlm hA hc
  by_cases h : n ≤ 230
  · exact of_span span230 hn6 (show 201 ≤ n by omega) h hl hlm hA hc
  exact of_span span255 hn6 (show 231 ≤ n by omega) hn hl hlm hA hc

end Erdos883
end P883SectionSmallRange

section P883SectionLegendre

   
                                                                                              

                                                                                           
                                                                         
  

open scoped BigOperators

namespace Erdos883

                                                          

                                                                               
def coprimeCount (x : ℕ) (P : Finset ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun k => ∀ p ∈ P, ¬ p ∣ k).card

lemma coprimeCount_empty (x : ℕ) : coprimeCount x ∅ = x := by
  simp [coprimeCount]

lemma coprimeCount_zero (P : Finset ℕ) : coprimeCount 0 P = 0 := by
  simp [coprimeCount]

lemma coprimeCount_le (x : ℕ) (P : Finset ℕ) : coprimeCount x P ≤ x := by
  calc coprimeCount x P ≤ (Finset.Icc 1 x).card := Finset.card_filter_le _ _
    _ = x := by simp

lemma coprimeCount_anti {x : ℕ} {P₁ P₂ : Finset ℕ} (h : P₁ ⊆ P₂) :
    coprimeCount x P₂ ≤ coprimeCount x P₁ := by
  unfold coprimeCount
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, fun p hp => hk.2 p (h hp)⟩

lemma coprimeCount_eq_coprime_card (x m : ℕ) (hm : 0 < m) :
    coprimeCount x m.primeFactors = ((Finset.Icc 1 x).filter fun k => Nat.Coprime k m).card := by
  unfold coprimeCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors, ne_eq, hm.ne', not_false_eq_true,
    and_true]
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpk : p ∣ k := hpd.trans (Nat.gcd_dvd_left k m)
    have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_right k m)
    exact h p ⟨hp, hpm⟩ hpk
  · rintro ⟨hk, hcop⟩
    refine ⟨hk, ?_⟩
    intro p ⟨hp, hpm⟩ hpk
    have hd : p ∣ Nat.gcd k m := Nat.dvd_gcd hpk hpm
    rw [hcop.gcd_eq_one] at hd
    exact hp.not_dvd_one hd

lemma coprimeCount_insert_add (x p : ℕ) (P : Finset ℕ) (hp : p.Prime)
    (hP : ∀ q ∈ P, Nat.Prime q) (hpP : p ∉ P) :
    coprimeCount x (insert p P) + coprimeCount (x / p) P = coprimeCount x P := by
  unfold coprimeCount
  have hdisj : Disjoint
      ((Finset.Icc 1 x).filter fun k => ∀ q ∈ insert p P, ¬ q ∣ k)
      ((Finset.Icc 1 x).filter fun k => p ∣ k ∧ ∀ q ∈ P, ¬ q ∣ k) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_insert] at hk1 hk2
    exact hk1.2 p (Or.inl rfl) hk2.2.1
  have hunion :
      ((Finset.Icc 1 x).filter fun k => ∀ q ∈ insert p P, ¬ q ∣ k) ∪
      ((Finset.Icc 1 x).filter fun k => p ∣ k ∧ ∀ q ∈ P, ¬ q ∣ k) =
      ((Finset.Icc 1 x).filter fun k => ∀ q ∈ P, ¬ q ∣ k) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro (⟨hk, h⟩ | ⟨hk, _, h⟩)
      · exact ⟨hk, fun q hq => h q (Or.inr hq)⟩
      · exact ⟨hk, h⟩
    · rintro ⟨hk, h⟩
      by_cases hpk : p ∣ k
      · exact Or.inr ⟨hk, hpk, h⟩
      · refine Or.inl ⟨hk, ?_⟩
        rintro q (rfl | hq)
        · exact hpk
        · exact h q hq
  have hbij :
      ((Finset.Icc 1 (x / p)).filter fun k => ∀ q ∈ P, ¬ q ∣ k).card =
      ((Finset.Icc 1 x).filter fun k => p ∣ k ∧ ∀ q ∈ P, ¬ q ∣ k).card := by
    refine Finset.card_bij (fun k _ => p * k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨⟨by nlinarith [hp.two_le, hk.1.1], ?_⟩, dvd_mul_right p k, ?_⟩
      · calc p * k ≤ p * (x / p) := Nat.mul_le_mul_left p hk.1.2
          _ ≤ x := Nat.mul_div_le x p
      · intro q hq hqpk
        have hqprime := hP q hq
        rcases hqprime.dvd_mul.mp hqpk with hqp | hqk
        · have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqprime hp).mp hqp
          exact hpP (hqp_eq ▸ hq)
        · exact hk.2 q hq hqk
    · intro a _ b _ hab
      exact mul_left_cancel₀ hp.ne_zero hab
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm.2.1 with ⟨k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this
        omega
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hm.1.2)
      · intro q hq hqk
        exact hm.2.2 q hq (dvd_mul_of_dvd_right hqk p)
  rw [hbij, ← Finset.card_union_of_disjoint hdisj, hunion]

                                                                                            
lemma coprimeCount_union_ge_sub (x : ℕ) {S L : Finset ℕ}
    (hS : ∀ q ∈ S, Nat.Prime q) (hL : ∀ p ∈ L, Nat.Prime p) (hdisj : Disjoint S L) :
    (coprimeCount x S : ℝ) - ∑ p ∈ L, (coprimeCount (x / p) S : ℝ) ≤
      (coprimeCount x (S ∪ L) : ℝ) := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert p L' hpL' ih =>
    have hp : p.Prime := hL p (Finset.mem_insert_self p L')
    have hL' : ∀ q ∈ L', Nat.Prime q := fun q hq => hL q (Finset.mem_insert_of_mem hq)
    have hdisj' : Disjoint S L' := Disjoint.mono_right (Finset.subset_insert p L') hdisj
    have hpS : p ∉ S := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self p L')
    have hpSL' : p ∉ S ∪ L' := by simp [hpS, hpL']
    have hSL' : ∀ q ∈ S ∪ L', Nat.Prime q := fun q hq =>
      (Finset.mem_union.mp hq).elim (hS q) (hL' q)
    have hstep := coprimeCount_insert_add x p (S ∪ L') hp hSL' hpSL'
    have hstepR : (coprimeCount x (insert p (S ∪ L')) : ℝ) +
        (coprimeCount (x / p) (S ∪ L') : ℝ) = (coprimeCount x (S ∪ L') : ℝ) := by
      exact_mod_cast hstep
    have hanti : (coprimeCount (x / p) (S ∪ L') : ℝ) ≤ (coprimeCount (x / p) S : ℝ) := by
      exact_mod_cast coprimeCount_anti Finset.subset_union_left
    have hun : S ∪ insert p L' = insert p (S ∪ L') := by ext q; simp
    rw [hun, Finset.sum_insert hpL']
    linarith [ih hL' hdisj']

lemma nat_floor_div_natCast (x : ℝ) (hx : 0 ≤ x) {p : ℕ} (hp : 0 < p) :
    ⌊x / (p : ℝ)⌋₊ = ⌊x⌋₊ / p := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hxp : 0 ≤ x / (p : ℝ) := div_nonneg hx hpR.le
  rw [Nat.floor_eq_iff hxp]
  constructor
  · rw [le_div_iff₀ hpR]
    calc ((⌊x⌋₊ / p : ℕ) : ℝ) * (p : ℝ) = ((⌊x⌋₊ / p * p : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ p
      _ ≤ x := Nat.floor_le hx
  · rw [div_lt_iff₀ hpR]
    have h1 : ⌊x⌋₊ < (⌊x⌋₊ / p + 1) * p := by
      have hmod := Nat.div_add_mod ⌊x⌋₊ p
      have hlt := Nat.mod_lt ⌊x⌋₊ hp
      nlinarith
    have h1R : (⌊x⌋₊ : ℝ) + 1 ≤ (((⌊x⌋₊ / p + 1) * p : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h1
    have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    push_cast at h1R
    linarith

lemma coprimeCount_insert_real (x : ℝ) (hx : 0 ≤ x) (p : ℕ) (P : Finset ℕ) (hp : p.Prime)
    (hP : ∀ q ∈ P, Nat.Prime q) (hpP : p ∉ P) :
    (coprimeCount ⌊x⌋₊ (insert p P) : ℝ) =
      (coprimeCount ⌊x⌋₊ P : ℝ) - (coprimeCount ⌊x / (p : ℝ)⌋₊ P : ℝ) := by
  rw [nat_floor_div_natCast x hx hp.pos]
  have hadd := coprimeCount_insert_add ⌊x⌋₊ p P hp hP hpP
  have haddR : (coprimeCount ⌊x⌋₊ (insert p P) : ℝ) + (coprimeCount (⌊x⌋₊ / p) P : ℝ) =
      (coprimeCount ⌊x⌋₊ P : ℝ) := by exact_mod_cast hadd
  linarith

                                                                            
theorem legendre_error {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty)
    {x : ℝ} (hx : 0 ≤ x) :
    |(coprimeCount ⌊x⌋₊ P : ℝ) - x * ∏ p ∈ P, (1 - 1 / (p : ℝ))| < (2 : ℝ) ^ (P.card - 1) := by
  induction P using Finset.induction_on generalizing x with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert p S hpS ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hxp : 0 ≤ x / (p : ℝ) := div_nonneg hx (Nat.cast_nonneg p)
    rw [coprimeCount_insert_real x hx p S hp hS hpS, Finset.prod_insert hpS]
    have hmain : x * ((1 - 1 / (p : ℝ)) * ∏ q ∈ S, (1 - 1 / (q : ℝ))) =
        x * ∏ q ∈ S, (1 - 1 / (q : ℝ)) - (x / (p : ℝ)) * ∏ q ∈ S, (1 - 1 / (q : ℝ)) := by
      ring
    rw [hmain]
    by_cases hSe : S.Nonempty
    · have h1 := ih hS hSe hx
      have h2 := ih hS hSe hxp
      have hcard : (insert p S).card - 1 = S.card := by
        rw [Finset.card_insert_of_notMem hpS]; omega
      have hpow : (2 : ℝ) ^ ((insert p S).card - 1) = (2 : ℝ) ^ (S.card - 1) + (2 : ℝ) ^ (S.card - 1) := by
        rw [hcard]
        obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := Nat.exists_eq_succ_of_ne_zero hSe.card_pos.ne'
        rw [hk]; simp [pow_succ]; ring
      rw [hpow]
      calc |(coprimeCount ⌊x⌋₊ S : ℝ) - (coprimeCount ⌊x / p⌋₊ S : ℝ) -
              (x * ∏ q ∈ S, (1 - 1 / (q : ℝ)) - x / p * ∏ q ∈ S, (1 - 1 / (q : ℝ)))|
          = |((coprimeCount ⌊x⌋₊ S : ℝ) - x * ∏ q ∈ S, (1 - 1 / (q : ℝ))) -
              ((coprimeCount ⌊x / p⌋₊ S : ℝ) - x / p * ∏ q ∈ S, (1 - 1 / (q : ℝ)))| := by
            congr 1; ring
        _ ≤ |(coprimeCount ⌊x⌋₊ S : ℝ) - x * ∏ q ∈ S, (1 - 1 / (q : ℝ))| +
            |(coprimeCount ⌊x / p⌋₊ S : ℝ) - x / p * ∏ q ∈ S, (1 - 1 / (q : ℝ))| := abs_sub _ _
        _ < (2 : ℝ) ^ (S.card - 1) + (2 : ℝ) ^ (S.card - 1) := add_lt_add h1 h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hSe
      subst hSe
      have hcard : (insert p (∅ : Finset ℕ)).card - 1 = 0 := by simp
      rw [hcard, pow_zero, Finset.prod_empty, mul_one,
        coprimeCount_empty, coprimeCount_empty]
      have h1_lo : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
      have h1_hi : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
      have h2_lo : (⌊x / (p : ℝ)⌋₊ : ℝ) ≤ x / (p : ℝ) := Nat.floor_le hxp
      have h2_hi : x / (p : ℝ) - 1 < (⌊x / (p : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / (p : ℝ))]
      rw [abs_lt]
      constructor <;> linarith

lemma coprimeCount_nat_legendre {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty)
    (x : ℕ) :
    |(coprimeCount x P : ℝ) - (x : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ))| < (2 : ℝ) ^ (P.card - 1) := by
  have h := legendre_error hP hne (Nat.cast_nonneg x)
  rwa [Nat.floor_natCast] at h

                                                                       

                                         
noncomputable def rho (v : ℕ) : ℝ :=
  (Nat.totient v : ℝ) / (v : ℝ)

lemma rho_eq_prod {v : ℕ} (hv : 0 < v) :
    rho v = ∏ p ∈ v.primeFactors, (1 - 1 / (p : ℝ)) := by
  unfold rho
  have h := Nat.totient_eq_mul_prod_factors v
  have hR : (Nat.totient v : ℝ) = (v : ℝ) * ∏ p ∈ v.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := congrArg (Rat.cast (K := ℝ)) h
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast] using hq
  rw [hR, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hv.ne')]
  congr 1; ext p; rw [one_div]

lemma rho_pos {v : ℕ} (hv : 0 < v) : 0 < rho v := by
  unfold rho
  exact div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hv)) (Nat.cast_pos.mpr hv)

lemma rho_le_one (v : ℕ) : rho v ≤ 1 := by
  unfold rho
  by_cases hv : v = 0
  · subst hv; simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv))]
    exact_mod_cast Nat.totient_le v

lemma prod_one_sub_inv_nonneg {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  apply Finset.prod_nonneg
  intro p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_lt.le
  rw [sub_nonneg, div_le_one (by positivity)]
  exact hp1

lemma prod_one_sub_inv_le_one {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_lt.le
    rw [sub_nonneg, div_le_one (by positivity)]; exact hp1
  · intro p hp
    have hpos : (0 : ℝ) < 1 / (p : ℝ) := by
      have := (hS p hp).pos; positivity
    linarith

lemma prod_one_sub_inv_union_ge {S₁ S₂ : Finset ℕ}
    (hS₁ : ∀ p ∈ S₁, Nat.Prime p) (hS₂ : ∀ p ∈ S₂, Nat.Prime p) :
    (∏ p ∈ S₁, (1 - 1 / (p : ℝ))) * (∏ p ∈ S₂, (1 - 1 / (p : ℝ))) ≤
      ∏ p ∈ S₁ ∪ S₂, (1 - 1 / (p : ℝ)) := by
  rw [← Finset.prod_union_inter]
  have h1 : 0 ≤ ∏ p ∈ S₁ ∪ S₂, (1 - 1 / (p : ℝ)) :=
    prod_one_sub_inv_nonneg fun p hp =>
      (Finset.mem_union.mp hp).elim (hS₁ p) (hS₂ p)
  have h2 : ∏ p ∈ S₁ ∩ S₂, (1 - 1 / (p : ℝ)) ≤ 1 :=
    prod_one_sub_inv_le_one fun p hp => hS₁ p (Finset.mem_inter.mp hp).1
  nlinarith

lemma rho_mul_ge {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    rho u * rho v ≤ rho (u * v) := by
  rw [rho_eq_prod hu, rho_eq_prod hv, rho_eq_prod (Nat.mul_pos hu hv),
    Nat.primeFactors_mul hu.ne' hv.ne']
  exact prod_one_sub_inv_union_ge (fun _ h => Nat.prime_of_mem_primeFactors h)
    (fun _ h => Nat.prime_of_mem_primeFactors h)

                                                                                       
noncomputable def wt (x v : ℕ) : ℝ :=
  rho v - (2 : ℝ) ^ v.primeFactors.card / Real.sqrt (2 * (x : ℝ))

                                                                                   
theorem adjusted_product_bound {u v x : ℕ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v)
    (hx : 0 < x) (hwu : 0 ≤ wt x u) (hwv : 0 ≤ wt x v) :
    (x : ℝ) * wt x u * wt x v <
      (((Finset.Icc 1 x).filter fun k => Nat.Coprime k (u * v)).card : ℝ) := by
  have huv_pos : 0 < u * v := Nat.mul_pos hu hv
  have huv_gt1 : 1 < u * v := by
    by_contra hle
    have h1 : u * v = 1 := by omega
    have hu1 : u = 1 := Nat.eq_one_of_mul_eq_one_right h1
    have hv1 : v = 1 := Nat.eq_one_of_mul_eq_one_left h1
    exact huv (hu1.trans hv1.symm)
  have hne : (u * v).primeFactors.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd huv_gt1.ne'
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, huv_pos.ne'⟩⟩
  have hleg := coprimeCount_nat_legendre
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hne x
  rw [coprimeCount_eq_coprime_card x (u * v) huv_pos, ← rho_eq_prod huv_pos] at hleg
  have hlower : (x : ℝ) * rho (u * v) - (2 : ℝ) ^ ((u * v).primeFactors.card - 1) <
      (((Finset.Icc 1 x).filter fun k => Nat.Coprime k (u * v)).card : ℝ) := by
    linarith [(abs_lt.mp hleg).1]
  have hcard_le : (u * v).primeFactors.card ≤ u.primeFactors.card + v.primeFactors.card := by
    rw [Nat.primeFactors_mul hu.ne' hv.ne']
    exact Finset.card_union_le _ _
  have hpow_le : (2 : ℝ) ^ ((u * v).primeFactors.card - 1) ≤
      (x : ℝ) * ((2 : ℝ) ^ u.primeFactors.card / Real.sqrt (2 * (x : ℝ))) *
      ((2 : ℝ) ^ v.primeFactors.card / Real.sqrt (2 * (x : ℝ))) := by
    have h2x_pos : (0 : ℝ) < 2 * (x : ℝ) := by positivity
    have hsq : Real.sqrt (2 * (x : ℝ)) * Real.sqrt (2 * (x : ℝ)) = 2 * (x : ℝ) :=
      Real.mul_self_sqrt h2x_pos.le
    have hrhs : (x : ℝ) * ((2 : ℝ) ^ u.primeFactors.card / Real.sqrt (2 * (x : ℝ))) *
        ((2 : ℝ) ^ v.primeFactors.card / Real.sqrt (2 * (x : ℝ))) =
        (2 : ℝ) ^ (u.primeFactors.card + v.primeFactors.card) / 2 := by
      rw [pow_add]
      have hxne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
      have hsne : Real.sqrt (2 * (x : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2x_pos).ne'
      calc (x : ℝ) * ((2 : ℝ) ^ u.primeFactors.card / Real.sqrt (2 * (x : ℝ))) *
            ((2 : ℝ) ^ v.primeFactors.card / Real.sqrt (2 * (x : ℝ)))
          = (x : ℝ) * ((2 : ℝ) ^ u.primeFactors.card * (2 : ℝ) ^ v.primeFactors.card) /
            (Real.sqrt (2 * (x : ℝ)) * Real.sqrt (2 * (x : ℝ))) := by ring
        _ = (x : ℝ) * ((2 : ℝ) ^ u.primeFactors.card * (2 : ℝ) ^ v.primeFactors.card) /
            (2 * (x : ℝ)) := by rw [hsq]
        _ = (2 : ℝ) ^ u.primeFactors.card * (2 : ℝ) ^ v.primeFactors.card / 2 := by
            field_simp [hxne]
    rw [hrhs]
    obtain ⟨k, hk⟩ : ∃ k, (u * v).primeFactors.card = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
    have h1 : (2 : ℝ) ^ ((u * v).primeFactors.card - 1) = (2 : ℝ) ^ (u * v).primeFactors.card / 2 := by
      rw [hk]; simp [pow_succ]
    rw [h1]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact pow_le_pow_right₀ (by norm_num) hcard_le
  set eu : ℝ := (2 : ℝ) ^ u.primeFactors.card / Real.sqrt (2 * (x : ℝ))
  set ev : ℝ := (2 : ℝ) ^ v.primeFactors.card / Real.sqrt (2 * (x : ℝ))
  have heu : 0 ≤ eu := by positivity
  have hev : 0 ≤ ev := by positivity
  have hwu' : 0 ≤ rho u - eu := hwu
  have hwv' : 0 ≤ rho v - ev := hwv
  have hrho_uv : rho u * rho v ≤ rho (u * v) := rho_mul_ge hu hv
  have hquad : wt x u * wt x v ≤ rho u * rho v - eu * ev := by
    change (rho u - eu) * (rho v - ev) ≤ rho u * rho v - eu * ev
    have hpos : 0 ≤ ev * (rho u - eu) + eu * (rho v - ev) :=
      (add_nonneg) (mul_nonneg hev hwu') (mul_nonneg heu hwv')
    nlinarith
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  calc (x : ℝ) * wt x u * wt x v
      = (x : ℝ) * (wt x u * wt x v) := by ring
    _ ≤ (x : ℝ) * (rho u * rho v - eu * ev) := mul_le_mul_of_nonneg_left hquad hx0
    _ = (x : ℝ) * (rho u * rho v) - (x : ℝ) * eu * ev := by ring
    _ ≤ (x : ℝ) * rho (u * v) - (2 : ℝ) ^ ((u * v).primeFactors.card - 1) := by
        have h1 : (x : ℝ) * (rho u * rho v) ≤ (x : ℝ) * rho (u * v) :=
          mul_le_mul_of_nonneg_left hrho_uv hx0
        linarith
    _ < (((Finset.Icc 1 x).filter fun k => Nat.Coprime k (u * v)).card : ℝ) := hlower

                                                                

                                                         
def Q5 : Finset ℕ := {3, 5, 7, 11, 13}

                                                                        
noncomputable def DQ : ℝ := (3551 : ℝ) / 1001

                                                         
noncomputable def kappa5 : ℝ := (192 : ℝ) / 1001

                                                             
def coprimeList (ps : List ℕ) (y : ℕ) : Bool :=
  ps.all fun p => y % p != 0

                                                                                
def coprimePrefix (ps : List ℕ) (y : ℕ) : ℕ :=
  ((Finset.Icc 1 y).filter fun k => coprimeList ps k = true).card

lemma coprimePrefix_eq_coprimeCount (ps : List ℕ) (y : ℕ) :
    coprimePrefix ps y = coprimeCount y ps.toFinset := by
  unfold coprimePrefix coprimeCount coprimeList
  congr 1; ext k
  simp only [Finset.mem_filter, List.all_eq_true, bne_iff_ne, ne_eq, List.mem_toFinset,
    Nat.dvd_iff_mod_eq_zero]

lemma coprimePrefix_zero (ps : List ℕ) : coprimePrefix ps 0 = 0 := by
  simp [coprimePrefix]

lemma coprimePrefix_succ (ps : List ℕ) (y : ℕ) :
    coprimePrefix ps (y + 1) =
      if coprimeList ps (y + 1) then coprimePrefix ps y + 1 else coprimePrefix ps y := by
  unfold coprimePrefix
  have hIcc : Finset.Icc 1 (y + 1) = insert (y + 1) (Finset.Icc 1 y) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · rfl

lemma coprimeList_add_mul (ps : List ℕ) (P q k : ℕ) (hP : ∀ p ∈ ps, p ∣ P) :
    coprimeList ps (q * P + k) = coprimeList ps k := by
  unfold coprimeList
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, bne_iff_ne, ne_eq]
  constructor <;> intro h p hp <;> specialize h p hp
  · rcases hP p hp with ⟨m, hm⟩
    have hmod : (q * P + k) % p = k % p := by
      rw [hm, show q * (p * m) + k = p * (q * m) + k by ring, Nat.mul_add_mod]
    rwa [hmod] at h
  · rcases hP p hp with ⟨m, hm⟩
    have hmod : (q * P + k) % p = k % p := by
      rw [hm, show q * (p * m) + k = p * (q * m) + k by ring, Nat.mul_add_mod]
    rwa [hmod]

lemma coprimePrefix_add_mul (ps : List ℕ) (P q r : ℕ) (hP : ∀ p ∈ ps, p ∣ P) :
    coprimePrefix ps (q * P + r) = q * coprimePrefix ps P + coprimePrefix ps r := by
  induction r with
  | zero =>
    simp only [Nat.add_zero, coprimePrefix_zero]
    induction q with
    | zero => simp [coprimePrefix_zero]
    | succ q' ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
                                                                          
      unfold coprimePrefix
      have hdisj : Disjoint
          ((Finset.Icc 1 (q' * P)).filter fun k => coprimeList ps k = true)
          ((Finset.Icc (q' * P + 1) (q' * P + P)).filter fun k => coprimeList ps k = true) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2; omega
      have hunion :
          ((Finset.Icc 1 (q' * P + P)).filter fun k => coprimeList ps k = true) =
          ((Finset.Icc 1 (q' * P)).filter fun k => coprimeList ps k = true) ∪
          ((Finset.Icc (q' * P + 1) (q' * P + P)).filter fun k => coprimeList ps k = true) := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hc⟩
          by_cases hk : k ≤ q' * P
          · exact Or.inl ⟨⟨h1, hk⟩, hc⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hc⟩
        · rintro (⟨⟨h1, h2⟩, hc⟩ | ⟨⟨h1, h2⟩, hc⟩)
          · exact ⟨⟨h1, by omega⟩, hc⟩
          · exact ⟨⟨by omega, h2⟩, hc⟩
      have hbij :
          ((Finset.Icc (q' * P + 1) (q' * P + P)).filter fun k => coprimeList ps k = true).card =
          ((Finset.Icc 1 P).filter fun k => coprimeList ps k = true).card := by
        refine Finset.card_bij (fun k _ => k - q' * P) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have heq : q' * P + (k - q' * P) = k := by omega
          rw [← coprimeList_add_mul ps P q' (k - q' * P) hP, heq]
          exact hk.2
        · intro a ha b hb h
          simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb; omega
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          refine ⟨q' * P + m, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, by rw [coprimeList_add_mul ps P q' m hP]; exact hm.2⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]
      change coprimePrefix ps (q' * P) + coprimePrefix ps P = q' * coprimePrefix ps P + coprimePrefix ps P
      rw [ih]
  | succ r' ih =>
    rw [← Nat.add_assoc, coprimePrefix_succ, coprimePrefix_succ,
      Nat.add_assoc, coprimeList_add_mul ps P q (r' + 1) hP, ih]
    split_ifs <;> omega

                                                                                                    
def checkDiscrepTree (ps : List ℕ) (P phi : ℕ) (d start hi cnt0 : ℕ) : ℕ × Bool :=
  match d with
  | 0 =>
    if start < hi then
      let cnt' := if coprimeList ps start then cnt0 + 1 else cnt0
      let ok1 := 1001 * (phi * start) ≤ 1001 * (P * cnt') + 3551 * P
      let ok2 := 1001 * (P * cnt') ≤ 1001 * (phi * start) + 3551 * P
      (cnt', ok1 && ok2)
    else
      (cnt0, true)
  | d' + 1 =>
    let half := 1 <<< d'
    let (cnt1, ok1) := checkDiscrepTree ps P phi d' start hi cnt0
    if ok1 then checkDiscrepTree ps P phi d' (start + half) hi cnt1
    else (cnt1, false)

lemma checkDiscrepTree_spec (ps : List ℕ) (P phi : ℕ) :
    ∀ (d start hi : ℕ), 1 ≤ start →
      (checkDiscrepTree ps P phi d start hi (coprimePrefix ps (start - 1))).2 = true →
      (if start < hi then
        (checkDiscrepTree ps P phi d start hi (coprimePrefix ps (start - 1))).1 =
          coprimePrefix ps (min hi (start + 2 ^ d) - 1)
       else
        (checkDiscrepTree ps P phi d start hi (coprimePrefix ps (start - 1))).1 =
          coprimePrefix ps (start - 1)) ∧
      (∀ y, start ≤ y → y < min hi (start + 2 ^ d) →
        1001 * (phi * y) ≤ 1001 * (P * coprimePrefix ps y) + 3551 * P ∧
        1001 * (P * coprimePrefix ps y) ≤ 1001 * (phi * y) + 3551 * P) := by
  intro d
  induction d with
  | zero =>
    intro start hi hst hok
    simp only [checkDiscrepTree, pow_zero] at hok ⊢
    by_cases hlt : start < hi
    · simp only [hlt, ↓reduceIte] at hok ⊢
      have hmin : min hi (start + 1) - 1 = start := by omega
      have hsucc : coprimePrefix ps start =
          if coprimeList ps start then coprimePrefix ps (start - 1) + 1 else coprimePrefix ps (start - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : start ≠ 0)
        simpa using coprimePrefix_succ ps k
      refine ⟨by rw [hmin, hsucc], ?_⟩
      intro y hy1 hy2
      have hyeq : y = start := by omega
      subst hyeq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rw [← hsucc] at hok
      exact hok
    · simp only [hlt, ↓reduceIte]
      exact ⟨trivial, fun y hy1 hy2 => by omega⟩
  | succ d' ih =>
    intro start hi hst hok
    have hpow : 1 <<< d' = 2 ^ d' := by simp [Nat.shiftLeft_eq]
    have hpow2 : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by ring
    have h2pos : 1 ≤ 2 ^ d' := Nat.one_le_two_pow
    simp only [checkDiscrepTree, hpow] at hok ⊢
    set res1 := checkDiscrepTree ps P phi d' start hi (coprimePrefix ps (start - 1))
    have hok1 : res1.2 = true := by
      by_contra hf
      simp [hf] at hok
    simp only [hok1, ↓reduceIte] at hok ⊢
    have h1 := ih start hi hst hok1
    have hnoop : ∀ (d2 s2 c2 : ℕ), hi ≤ s2 → checkDiscrepTree ps P phi d2 s2 hi c2 = (c2, true) := by
      intro d2
      induction d2 with
      | zero => intro s2 c2 hs2; simp [checkDiscrepTree, Nat.not_lt.mpr hs2]
      | succ d2' ih2 =>
        intro s2 c2 hs2
        have hpow_d2 : 1 <<< d2' = 2 ^ d2' := by simp [Nat.shiftLeft_eq]
        simp only [checkDiscrepTree, hpow_d2]
        rw [ih2 s2 c2 hs2]; simp only [↓reduceIte]
        exact ih2 (s2 + 2 ^ d2') c2 (Nat.le_trans hs2 (Nat.le_add_right s2 _))
    by_cases hlt1 : start < hi
    · simp only [hlt1, ↓reduceIte] at h1 ⊢
      by_cases hlt2 : start + 2 ^ d' < hi
      · have hmin1 : min hi (start + 2 ^ d') - 1 = start + 2 ^ d' - 1 := by omega
        have hcnt1 : res1.1 = coprimePrefix ps (start + 2 ^ d' - 1) := by rw [h1.1, hmin1]
        rw [hcnt1] at hok ⊢
        have h2 := ih (start + 2 ^ d') hi (Nat.le_trans hst (Nat.le_add_right start _)) hok
        simp only [hlt2, ↓reduceIte] at h2
        refine ⟨?_, ?_⟩
        · rw [h2.1]; congr 1; omega
        · intro y hy1 hy2
          by_cases hy_split : y < start + 2 ^ d'
          · exact h1.2 y hy1 (by omega)
          · exact h2.2 y (by omega) (by omega)
      · have hmin1 : min hi (start + 2 ^ d') - 1 = hi - 1 := by omega
        have hcnt1 : res1.1 = coprimePrefix ps (hi - 1) := by rw [h1.1, hmin1]
        rw [hnoop d' (start + 2 ^ d') res1.1 (by omega)]
        refine ⟨by rw [hcnt1]; congr 1; omega, ?_⟩
        intro y hy1 hy2
        exact h1.2 y hy1 (by omega)
    · simp only [hlt1, ↓reduceIte] at h1 ⊢
      rw [hnoop d' (start + 2 ^ d') res1.1 (Nat.le_trans (Nat.not_lt.mp hlt1) (Nat.le_add_right start _))]
      exact ⟨h1.1, fun y hy1 hy2 => by omega⟩

                                            

                                                                                                          
lemma quad_bonferroni_factor {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    (1 - a - 2 * a ^ 2) * (1 - b - 2 * b ^ 2) ≤ 1 - a - b := by
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have h2 : 0 ≤ a * b * (1 - 4 * a * b) := by
    apply mul_nonneg (mul_nonneg ha0 hb0)
    nlinarith
  have h3 : 0 ≤ 2 * a ^ 2 * (1 - b) + 2 * b ^ 2 * (1 - a) - a ^ 2 - b ^ 2 := by
    have : 2 * a ^ 2 * (1 - b) + 2 * b ^ 2 * (1 - a) - a ^ 2 - b ^ 2 =
        a ^ 2 * (1 - 2 * b) + b ^ 2 * (1 - 2 * a) := by ring
    rw [this]
    exact add_nonneg (mul_nonneg (sq_nonneg a) (by linarith)) (mul_nonneg (sq_nonneg b) (by linarith))
  nlinarith

                                                                   
noncomputable def sLarge (v : ℕ) : ℝ :=
  ∑ p ∈ v.primeFactors \ Q5, (1 : ℝ) / (p : ℝ)

noncomputable def alphaQ (v : ℕ) : ℝ :=
  if sLarge v ≤ 1 / 2 then
    (∏ p ∈ v.primeFactors ∩ Q5, (1 - 1 / (p : ℝ))) *
      (1 - sLarge v - 2 * (sLarge v) ^ 2)
  else 0

noncomputable def quadBonfWeight (x : ℕ) (c0 : ℝ) (v : ℕ) : ℝ :=
  alphaQ v - DQ * (1 + 2 * ((v.primeFactors \ Q5).card : ℝ)) / (2 * c0 * (x : ℝ))

                                                                                               
theorem quad_bonferroni_pair_bound
    (hDQ : ∀ S ⊆ Q5, ∀ y : ℕ,
      |(coprimeCount y S : ℝ) - (y : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ))| ≤ DQ)
    {u v x : ℕ} (hu : 0 < u) (hv : 0 < v) (hx : 0 < x)
    {c0 t : ℝ} (hc0 : 0 < c0) (ht : c0 ≤ t)
    (hwu : t ≤ quadBonfWeight x c0 u) (hwv : t ≤ quadBonfWeight x c0 v) :
    (x : ℝ) * t ^ 2 <
      (((Finset.Icc 1 x).filter fun k => Nat.Coprime k (u * v)).card : ℝ) := by
  have huv_pos : 0 < u * v := Nat.mul_pos hu hv
  rw [← coprimeCount_eq_coprime_card x (u * v) huv_pos, Nat.primeFactors_mul hu.ne' hv.ne']
  set Su := u.primeFactors ∩ Q5
  set Sv := v.primeFactors ∩ Q5
  set Lu := u.primeFactors \ Q5
  set Lv := v.primeFactors \ Q5
  set S := Su ∪ Sv
  set L := Lu ∪ Lv
  have hpart : u.primeFactors ∪ v.primeFactors = S ∪ L := by
    ext p
    simp only [S, L, Su, Sv, Lu, Lv, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hp : p ∈ Q5 <;> tauto
  rw [hpart]
  have hS_sub : S ⊆ Q5 := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hS_prime : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1
  have hL_prime : ∀ p ∈ L, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1
  have hdisj : Disjoint S L := by
    rw [Finset.disjoint_left]
    intro p hpS hpL
    have hpQ : p ∈ Q5 := hS_sub hpS
    rcases Finset.mem_union.mp hpL with h | h
    · exact (Finset.mem_sdiff.mp h).2 hpQ
    · exact (Finset.mem_sdiff.mp h).2 hpQ
  have hbonf := coprimeCount_union_ge_sub x hS_prime hL_prime hdisj
  set rS : ℝ := ∏ p ∈ S, (1 - 1 / (p : ℝ))
  have hrS_nonneg : 0 ≤ rS := prod_one_sub_inv_nonneg hS_prime
  have hmain_lo : (x : ℝ) * rS - DQ ≤ (coprimeCount x S : ℝ) := by
    have := (abs_le.mp (hDQ S hS_sub x)).1
    linarith
  have hsub_hi : ∑ p ∈ L, (coprimeCount (x / p) S : ℝ) ≤
      (x : ℝ) * rS * (∑ p ∈ L, (1 : ℝ) / (p : ℝ)) + (L.card : ℝ) * DQ := by
    calc ∑ p ∈ L, (coprimeCount (x / p) S : ℝ)
        ≤ ∑ p ∈ L, (((x / p : ℕ) : ℝ) * rS + DQ) := by
          apply Finset.sum_le_sum
          intro p _
          have := (abs_le.mp (hDQ S hS_sub (x / p))).2
          linarith
      _ ≤ ∑ p ∈ L, (((x : ℝ) / (p : ℝ)) * rS + DQ) := by
          apply Finset.sum_le_sum
          intro p _
          have hfl : ((x / p : ℕ) : ℝ) ≤ (x : ℝ) / (p : ℝ) := Nat.cast_div_le
          nlinarith
      _ = (x : ℝ) * rS * (∑ p ∈ L, (1 : ℝ) / (p : ℝ)) + (L.card : ℝ) * DQ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro p _; ring
  have hL_sum_le : ∑ p ∈ L, (1 : ℝ) / (p : ℝ) ≤ sLarge u + sLarge v := by
    unfold sLarge
    have h1 := Finset.sum_union_inter (s₁ := Lu) (s₂ := Lv) (f := fun p => (1 : ℝ) / (p : ℝ))
    have h2 : 0 ≤ ∑ p ∈ Lu ∩ Lv, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun p _ => by positivity
    change ∑ p ∈ Lu ∪ Lv, (1 : ℝ) / (p : ℝ) ≤ (∑ p ∈ Lu, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ Lv, (1 : ℝ) / (p : ℝ)
    linarith
  have hL_card_le : (L.card : ℝ) ≤ (Lu.card : ℝ) + (Lv.card : ℝ) := by
    exact_mod_cast Finset.card_union_le Lu Lv
  have hDQ_pos : 0 < DQ := by unfold DQ; norm_num
  have hstep1 : (x : ℝ) * rS * (1 - sLarge u - sLarge v) -
      DQ * (1 + (Lu.card : ℝ) + (Lv.card : ℝ)) ≤ (coprimeCount x (S ∪ L) : ℝ) := by
    have hxr : 0 ≤ (x : ℝ) * rS := mul_nonneg (Nat.cast_nonneg x) hrS_nonneg
    have hmul_sum : (x : ℝ) * rS * (∑ p ∈ L, (1 : ℝ) / (p : ℝ)) ≤
        (x : ℝ) * rS * (sLarge u + sLarge v) := mul_le_mul_of_nonneg_left hL_sum_le hxr
    have hmul_card : (L.card : ℝ) * DQ ≤ ((Lu.card : ℝ) + (Lv.card : ℝ)) * DQ :=
      mul_le_mul_of_nonneg_right hL_card_le hDQ_pos.le
    linarith
  have hEu_pos : 0 < DQ * (1 + 2 * (Lu.card : ℝ)) / (2 * (x : ℝ)) := by positivity
  have hEv_pos : 0 < DQ * (1 + 2 * (Lv.card : ℝ)) / (2 * (x : ℝ)) := by positivity
  have hsu_nonneg : 0 ≤ sLarge u := Finset.sum_nonneg fun p _ => by positivity
  have hsv_nonneg : 0 ≤ sLarge v := Finset.sum_nonneg fun p _ => by positivity
  have hsu_le : sLarge u ≤ 1 / 2 := by
    by_contra hgt
    have ha0 : alphaQ u = 0 := by rw [alphaQ, if_neg hgt]
    unfold quadBonfWeight at hwu
    rw [ha0] at hwu
    have hneg : 0 < DQ * (1 + 2 * ((u.primeFactors \ Q5).card : ℝ)) / (2 * c0 * (x : ℝ)) := by positivity
    linarith
  have hsv_le : sLarge v ≤ 1 / 2 := by
    by_contra hgt
    have ha0 : alphaQ v = 0 := by rw [alphaQ, if_neg hgt]
    unfold quadBonfWeight at hwv
    rw [ha0] at hwv
    have hneg : 0 < DQ * (1 + 2 * ((v.primeFactors \ Q5).card : ℝ)) / (2 * c0 * (x : ℝ)) := by positivity
    linarith
  have hau_eq : alphaQ u = (∏ p ∈ Su, (1 - 1 / (p : ℝ))) * (1 - sLarge u - 2 * (sLarge u) ^ 2) := by
    rw [alphaQ, if_pos hsu_le]
  have hav_eq : alphaQ v = (∏ p ∈ Sv, (1 - 1 / (p : ℝ))) * (1 - sLarge v - 2 * (sLarge v) ^ 2) := by
    rw [alphaQ, if_pos hsv_le]
  have hrS_ge : (∏ p ∈ Su, (1 - 1 / (p : ℝ))) * (∏ p ∈ Sv, (1 - 1 / (p : ℝ))) ≤ rS :=
    prod_one_sub_inv_union_ge (fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1)
      (fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1)
  have hquad := quad_bonferroni_factor hsu_nonneg hsu_le hsv_nonneg hsv_le
  have h1_nonneg : 0 ≤ 1 - sLarge u - sLarge v := by linarith
  have hprod_nonneg : 0 ≤ (∏ p ∈ Su, (1 - 1 / (p : ℝ))) * (∏ p ∈ Sv, (1 - 1 / (p : ℝ))) :=
    mul_nonneg (prod_one_sub_inv_nonneg fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1)
      (prod_one_sub_inv_nonneg fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1)
  have halpha_le : alphaQ u * alphaQ v ≤ rS * (1 - sLarge u - sLarge v) := by
    rw [hau_eq, hav_eq]
    calc (∏ p ∈ Su, (1 - 1 / (p : ℝ))) * (1 - sLarge u - 2 * (sLarge u) ^ 2) *
          ((∏ p ∈ Sv, (1 - 1 / (p : ℝ))) * (1 - sLarge v - 2 * (sLarge v) ^ 2))
        = ((∏ p ∈ Su, (1 - 1 / (p : ℝ))) * (∏ p ∈ Sv, (1 - 1 / (p : ℝ)))) *
          ((1 - sLarge u - 2 * (sLarge u) ^ 2) * (1 - sLarge v - 2 * (sLarge v) ^ 2)) := by ring
      _ ≤ ((∏ p ∈ Su, (1 - 1 / (p : ℝ))) * (∏ p ∈ Sv, (1 - 1 / (p : ℝ)))) *
          (1 - sLarge u - sLarge v) := mul_le_mul_of_nonneg_left hquad hprod_nonneg
      _ ≤ rS * (1 - sLarge u - sLarge v) := mul_le_mul_of_nonneg_right hrS_ge h1_nonneg
  set Eu : ℝ := DQ * (1 + 2 * (Lu.card : ℝ)) / (2 * (x : ℝ))
  set Ev : ℝ := DQ * (1 + 2 * (Lv.card : ℝ)) / (2 * (x : ℝ))
  have ht_pos : 0 < t := lt_of_lt_of_le hc0 ht
  have hau_ge : t + Eu / t ≤ alphaQ u := by
    have hdiv : Eu / t ≤ Eu / c0 := div_le_div_of_nonneg_left hEu_pos.le hc0 ht
    have hrew : Eu / c0 = DQ * (1 + 2 * ((u.primeFactors \ Q5).card : ℝ)) / (2 * c0 * (x : ℝ)) := by
      simp only [Eu, Lu]; ring
    unfold quadBonfWeight at hwu
    linarith
  have hav_ge : t + Ev / t ≤ alphaQ v := by
    have hdiv : Ev / t ≤ Ev / c0 := div_le_div_of_nonneg_left hEv_pos.le hc0 ht
    have hrew : Ev / c0 = DQ * (1 + 2 * ((v.primeFactors \ Q5).card : ℝ)) / (2 * c0 * (x : ℝ)) := by
      simp only [Ev, Lv]; ring
    unfold quadBonfWeight at hwv
    linarith
  have hstrict : t ^ 2 + Eu + Ev < alphaQ u * alphaQ v := by
    have hmul : (t + Eu / t) * (t + Ev / t) ≤ alphaQ u * alphaQ v :=
      mul_le_mul hau_ge hav_ge (by positivity) (by linarith [show (0 : ℝ) < t + Eu / t by positivity])
    have hexp : (t + Eu / t) * (t + Ev / t) = t ^ 2 + Eu + Ev + Eu * Ev / t ^ 2 := by
      field_simp [ht_pos.ne']; ring
    have hpos : 0 < Eu * Ev / t ^ 2 := by positivity
    linarith
  have hxpos : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hsumE : (x : ℝ) * (Eu + Ev) = DQ * (1 + (Lu.card : ℝ) + (Lv.card : ℝ)) := by
    simp only [Eu, Ev]
    field_simp [hxpos.ne']
    ring
  calc (x : ℝ) * t ^ 2
      < (x : ℝ) * (alphaQ u * alphaQ v - (Eu + Ev)) :=
        mul_lt_mul_of_pos_left (by linarith [hstrict]) hxpos
    _ = (x : ℝ) * (alphaQ u * alphaQ v) - DQ * (1 + (Lu.card : ℝ) + (Lv.card : ℝ)) := by
        rw [mul_sub, hsumE]
    _ ≤ (x : ℝ) * (rS * (1 - sLarge u - sLarge v)) - DQ * (1 + (Lu.card : ℝ) + (Lv.card : ℝ)) := by
        have := mul_le_mul_of_nonneg_left halpha_le hxpos.le
        linarith
    _ = (x : ℝ) * rS * (1 - sLarge u - sLarge v) - DQ * (1 + (Lu.card : ℝ) + (Lv.card : ℝ)) := by
        ring
    _ ≤ (coprimeCount x (S ∪ L) : ℝ) := hstep1

                                             

                                                                                           
lemma sum_inv_mul_succ {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) =
      1 / (a : ℝ) - 1 / ((b : ℝ) + 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  | succ m hm ih =>
    have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

                                                                                 
lemma sum_inv_sq_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
  by_cases hab : a ≤ b
  · have hstep : ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.Icc (a - 1) (b - 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      have hbij : ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 =
          ∑ j ∈ Finset.Icc (a - 1) (b - 1), (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨j + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro k hk; simp only [Finset.mem_Icc] at hk
          have : k - 1 + 1 = k := by omega
          rw [this]
      rw [hbij]
      apply Finset.sum_le_sum
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htel := sum_inv_mul_succ (a := a - 1) (b := b - 1) (by omega) (by omega)
    have hnonneg : (0 : ℝ) ≤ 1 / (((b - 1 : ℕ) : ℝ) + 1) := by positivity
    linarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    positivity

end Erdos883
end P883SectionLegendre

section P883SectionPeriodBound

   
                                                                                                     

                                                                                             
                                                                                                 
             
  

open scoped BigOperators

namespace Erdos883

private lemma coprimeList_sub (ps : List ℕ) (P k : ℕ) (hP : ∀ p ∈ ps, p ∣ P) (hk : k ≤ P) :
    coprimeList ps (P - k) = coprimeList ps k := by
  unfold coprimeList
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h p hp hpk
    exact h p hp (Nat.dvd_sub (hP p hp) hpk)
  · intro h p hp hsub
    have hadd : P - k + k = P := Nat.sub_add_cancel hk
    exact h p hp ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ hP p hp))

                                                                                                 
                                                                                               
lemma coprimePrefix_symm (ps : List ℕ) (P r : ℕ) (hP : ∀ p ∈ ps, p ∣ P)
    (hP_not : coprimeList ps P = false) (hr : r < P) :
    coprimePrefix ps r + coprimePrefix ps (P - 1 - r) = coprimePrefix ps P := by
  have hPe : coprimePrefix ps P = coprimePrefix ps (P - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P ≠ 0)
    rw [coprimePrefix_succ, hP_not]
    simp
  rw [hPe]
  unfold coprimePrefix
  have hdisj : Disjoint
      ((Finset.Icc 1 r).filter fun k => coprimeList ps k = true)
      ((Finset.Icc (r + 1) (P - 1)).filter fun k => coprimeList ps k = true) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2; omega
  have hunion :
      ((Finset.Icc 1 (P - 1)).filter fun k => coprimeList ps k = true) =
      ((Finset.Icc 1 r).filter fun k => coprimeList ps k = true) ∪
      ((Finset.Icc (r + 1) (P - 1)).filter fun k => coprimeList ps k = true) := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩
      by_cases hk : k ≤ r
      · exact Or.inl ⟨⟨h1, hk⟩, hc⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hc⟩
    · rintro (⟨⟨h1, h2⟩, hc⟩ | ⟨⟨h1, h2⟩, hc⟩)
      · exact ⟨⟨h1, by omega⟩, hc⟩
      · exact ⟨⟨by omega, h2⟩, hc⟩
  have hbij :
      ((Finset.Icc 1 (P - 1 - r)).filter fun k => coprimeList ps k = true).card =
      ((Finset.Icc (r + 1) (P - 1)).filter fun k => coprimeList ps k = true).card := by
    refine Finset.card_bij (fun k _ => P - k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [coprimeList_sub ps P k hP (by omega)]
      exact hk.2
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      refine ⟨P - m, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [coprimeList_sub ps P m hP (by omega)]
      exact hm.2
  rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]

                                                                                                            
def checkHalfTree (ps : List ℕ) (P phi : ℕ) (d start hi cnt0 : ℕ) : ℕ × Bool :=
  match d with
  | 0 =>
    if start < hi then
      let ok0a := 1001 * (phi * start) ≤ 1001 * (P * cnt0) + 3551 * P
      let ok0b := 1001 * (P * cnt0) ≤ 1001 * (phi * start) + 3551 * P
      let cnt' := if coprimeList ps start then cnt0 + 1 else cnt0
      let ok1a := 1001 * (phi * start) ≤ 1001 * (P * cnt') + 3551 * P
      let ok1b := 1001 * (P * cnt') ≤ 1001 * (phi * start) + 3551 * P
      (cnt', ok0a && ok0b && ok1a && ok1b)
    else
      (cnt0, true)
  | d' + 1 =>
    let half := 1 <<< d'
    let (cnt1, ok1) := checkHalfTree ps P phi d' start hi cnt0
    if ok1 then checkHalfTree ps P phi d' (start + half) hi cnt1
    else (cnt1, false)

lemma checkHalfTree_spec (ps : List ℕ) (P phi : ℕ) :
    ∀ (d start hi : ℕ), 1 ≤ start →
      (checkHalfTree ps P phi d start hi (coprimePrefix ps (start - 1))).2 = true →
      (if start < hi then
        (checkHalfTree ps P phi d start hi (coprimePrefix ps (start - 1))).1 =
          coprimePrefix ps (min hi (start + 2 ^ d) - 1)
       else
        (checkHalfTree ps P phi d start hi (coprimePrefix ps (start - 1))).1 =
          coprimePrefix ps (start - 1)) ∧
      (∀ y, start ≤ y → y < min hi (start + 2 ^ d) →
        (1001 * (phi * y) ≤ 1001 * (P * coprimePrefix ps (y - 1)) + 3551 * P ∧
         1001 * (P * coprimePrefix ps (y - 1)) ≤ 1001 * (phi * y) + 3551 * P) ∧
        (1001 * (phi * y) ≤ 1001 * (P * coprimePrefix ps y) + 3551 * P ∧
         1001 * (P * coprimePrefix ps y) ≤ 1001 * (phi * y) + 3551 * P)) := by
  intro d
  induction d with
  | zero =>
    intro start hi hst hok
    simp only [checkHalfTree, pow_zero] at hok ⊢
    by_cases hlt : start < hi
    · simp only [hlt, ↓reduceIte] at hok ⊢
      have hmin : min hi (start + 1) - 1 = start := by omega
      have hsucc : coprimePrefix ps start =
          if coprimeList ps start then coprimePrefix ps (start - 1) + 1 else coprimePrefix ps (start - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : start ≠ 0)
        simpa using coprimePrefix_succ ps k
      refine ⟨by rw [hmin, hsucc], ?_⟩
      intro y hy1 hy2
      have hyeq : y = start := by omega
      subst hyeq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rw [← hsucc] at hok
      exact ⟨⟨hok.1.1.1, hok.1.1.2⟩, ⟨hok.1.2, hok.2⟩⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨trivial, fun y hy1 hy2 => by omega⟩
  | succ d' ih =>
    intro start hi hst hok
    have hpow : 1 <<< d' = 2 ^ d' := by simp [Nat.shiftLeft_eq]
    have hpow2 : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by ring
    have h2pos : 1 ≤ 2 ^ d' := Nat.one_le_two_pow
    simp only [checkHalfTree, hpow] at hok ⊢
    set res1 := checkHalfTree ps P phi d' start hi (coprimePrefix ps (start - 1))
    have hok1 : res1.2 = true := by
      by_contra hf; simp [hf] at hok
    simp only [hok1, ↓reduceIte] at hok ⊢
    have h1 := ih start hi hst hok1
    have hnoop : ∀ (d2 s2 c2 : ℕ), hi ≤ s2 → checkHalfTree ps P phi d2 s2 hi c2 = (c2, true) := by
      intro d2
      induction d2 with
      | zero => intro s2 c2 hs2; simp [checkHalfTree, Nat.not_lt.mpr hs2]
      | succ d2' ih2 =>
        intro s2 c2 hs2
        have hpow_d2 : 1 <<< d2' = 2 ^ d2' := by simp [Nat.shiftLeft_eq]
        simp only [checkHalfTree, hpow_d2]
        rw [ih2 s2 c2 hs2]; simp only [↓reduceIte]
        exact ih2 (s2 + 2 ^ d2') c2 (Nat.le_trans hs2 (Nat.le_add_right s2 _))
    by_cases hlt1 : start < hi
    · simp only [hlt1, ↓reduceIte] at h1 ⊢
      by_cases hlt2 : start + 2 ^ d' < hi
      · have hmin1 : min hi (start + 2 ^ d') - 1 = start + 2 ^ d' - 1 := by omega
        have hcnt1 : res1.1 = coprimePrefix ps (start + 2 ^ d' - 1) := by rw [h1.1, hmin1]
        rw [hcnt1] at hok ⊢
        have h2 := ih (start + 2 ^ d') hi (Nat.le_trans hst (Nat.le_add_right start _)) hok
        simp only [hlt2, ↓reduceIte] at h2
        refine ⟨by rw [h2.1]; congr 1; omega, ?_⟩
        intro y hy1 hy2
        by_cases hy_split : y < start + 2 ^ d'
        · exact h1.2 y hy1 (by omega)
        · exact h2.2 y (by omega) (by omega)
      · have hmin1 : min hi (start + 2 ^ d') - 1 = hi - 1 := by omega
        have hcnt1 : res1.1 = coprimePrefix ps (hi - 1) := by rw [h1.1, hmin1]
        rw [hnoop d' (start + 2 ^ d') res1.1 (by omega)]
        refine ⟨by rw [hcnt1]; congr 1; omega, ?_⟩
        intro y hy1 hy2
        exact h1.2 y hy1 (by omega)
    · simp only [hlt1, ↓reduceIte] at h1 ⊢
      rw [hnoop d' (start + 2 ^ d') res1.1 (Nat.le_trans (Nat.not_lt.mp hlt1) (Nat.le_add_right start _))]
      exact ⟨h1.1, fun y hy1 hy2 => by omega⟩

private lemma prod_one_sub_inv_of_list (ps : List ℕ) (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) :
    (((ps.map (· - 1)).prod : ℕ) : ℝ) / ((ps.prod : ℕ) : ℝ) =
      ∏ p ∈ ps.toFinset, (1 - 1 / (p : ℝ)) := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
    rw [List.nodup_cons] at hnd
    have hp : p.Prime := hpr p (by simp)
    have htl : ∀ q ∈ tl, Nat.Prime q := fun q hq => hpr q (by simp [hq])
    have hnotin : p ∉ tl.toFinset := by simpa using hnd.1
    rw [List.toFinset_cons, Finset.prod_insert hnotin, ← ih hnd.2 htl]
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hPne : ((tl.prod : ℕ) : ℝ) ≠ 0 := by
      have : 0 < tl.prod := List.prod_pos fun q hq => (htl q hq).pos
      exact Nat.cast_ne_zero.mpr this.ne'
    have hsub : ((p - 1 : ℕ) : ℝ) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
      rw [Nat.cast_sub hp1, Nat.cast_one]
      field_simp [hpR]
    rw [← hsub]
    ring

private lemma primeFactors_list_prod (ps : List ℕ) (hpr : ∀ p ∈ ps, Nat.Prime p) :
    ps.prod.primeFactors = ps.toFinset := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
    have hp : p.Prime := hpr p (by simp)
    have htl : ∀ q ∈ tl, Nat.Prime q := fun q hq => hpr q (by simp [hq])
    have htl_pos : 0 < tl.prod := List.prod_pos fun q hq => (htl q hq).pos
    rw [List.prod_cons, Nat.primeFactors_mul hp.ne_zero htl_pos.ne', hp.primeFactors,
      ih htl, List.toFinset_cons, Finset.singleton_union]

private lemma totient_list_prod (ps : List ℕ) (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) :
    Nat.totient ps.prod = (ps.map (· - 1)).prod := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
    rw [List.nodup_cons] at hnd
    have hp : p.Prime := hpr p (by simp)
    have htl : ∀ q ∈ tl, Nat.Prime q := fun q hq => hpr q (by simp [hq])
    have htl_pos : 0 < tl.prod := List.prod_pos fun q hq => (htl q hq).pos
    have hcop : Nat.Coprime p tl.prod := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hdvd
      have hmem : p ∈ tl.prod.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, htl_pos.ne'⟩
      rw [primeFactors_list_prod tl htl, List.mem_toFinset] at hmem
      exact hnd.1 hmem
    rw [List.prod_cons, Nat.totient_mul hcop, Nat.totient_prime hp,
      ih hnd.2 htl, List.map_cons, List.prod_cons]

private lemma coprimePrefix_full_period (ps : List ℕ) (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) :
    coprimePrefix ps ps.prod = (ps.map (· - 1)).prod := by
  have hPpos : 0 < ps.prod := List.prod_pos fun q hq => (hpr q hq).pos
  rw [coprimePrefix_eq_coprimeCount, ← primeFactors_list_prod ps hpr,
    coprimeCount_eq_coprime_card ps.prod ps.prod hPpos]
  have htot_eq : ((Finset.Icc 1 ps.prod).filter fun k => Nat.Coprime k ps.prod).card =
      Nat.totient ps.prod := by
    by_cases hP1 : ps.prod = 1
    · rw [hP1]; decide
    · rw [Nat.totient]
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, hcop⟩
        refine ⟨?_, hcop.symm⟩
        by_contra hge
        have hkeq : k = ps.prod := by omega
        subst hkeq; rw [Nat.coprime_self] at hcop; exact hP1 hcop
      · rintro ⟨hk, hcop⟩
        refine ⟨⟨?_, by omega⟩, hcop.symm⟩
        by_contra hk0
        have : k = 0 := by omega
        subst this; rw [Nat.coprime_zero_right] at hcop; exact hP1 hcop
  rw [htot_eq, totient_list_prod ps hnd hpr]

                                                                                              
theorem discrepancy_of_checkHalfTree (ps : List ℕ) (d : ℕ)
    (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) (hne : ps ≠ [])
    (h2d : ps.prod / 2 + 1 ≤ 2 ^ d)
    (hcheck : (checkHalfTree ps ps.prod (ps.map (· - 1)).prod d 1 (ps.prod / 2 + 2) 0).2 = true) :
    ∀ y : ℕ, |(coprimeCount y ps.toFinset : ℝ) -
      (y : ℝ) * ∏ p ∈ ps.toFinset, (1 - 1 / (p : ℝ))| ≤ DQ := by
  set P := ps.prod
  set phi := (ps.map (· - 1)).prod
  have hPpos : 0 < P := List.prod_pos fun q hq => (hpr q hq).pos
  have hP_dvd : ∀ p ∈ ps, p ∣ P := fun p hp => List.dvd_prod hp
  have hP_not_cop : coprimeList ps P = false := by
    cases ps with
    | nil => exact absurd rfl hne
    | cons p tl =>
      unfold coprimeList
      simp only [List.all_eq_false]
      refine ⟨p, by simp, ?_⟩
      simp [Nat.mod_eq_zero_of_dvd (hP_dvd p (by simp))]
  have hphi_eq : coprimePrefix ps P = phi := coprimePrefix_full_period ps hnd hpr
  have hprod_eq : (phi : ℝ) / (P : ℝ) = ∏ p ∈ ps.toFinset, (1 - 1 / (p : ℝ)) :=
    prod_one_sub_inv_of_list ps hnd hpr
  have hspec := (checkHalfTree_spec ps P phi d 1 (P / 2 + 2) (by omega)
    (by simpa [coprimePrefix_zero] using hcheck)).2
  have hrem : ∀ r < P,
      1001 * (phi * r) ≤ 1001 * (P * coprimePrefix ps r) + 3551 * P ∧
      1001 * (P * coprimePrefix ps r) ≤ 1001 * (phi * r) + 3551 * P := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simp [coprimePrefix_zero]
    by_cases hlo : r ≤ P / 2 + 1
    · exact (hspec r (by omega) (by omega)).2
    · set k := P - r
      have hk1 : 1 ≤ k := by omega
      have hk2 : k < min (P / 2 + 2) (1 + 2 ^ d) := by omega
      have hsymm := coprimePrefix_symm ps P (k - 1) hP_dvd hP_not_cop (by omega)
      have hkr : P - 1 - (k - 1) = r := by omega
      rw [hkr, hphi_eq] at hsymm
      have hk_spec := (hspec k hk1 hk2).1
      have h1 : P * coprimePrefix ps r + P * coprimePrefix ps (k - 1) = P * phi := by
        rw [← mul_add, add_comm, hsymm]
      have h2 : phi * r + phi * k = P * phi := by
        have : r + k = P := by omega
        calc phi * r + phi * k = phi * (r + k) := by ring
          _ = phi * P := by rw [this]
          _ = P * phi := by ring
      omega
  intro y
  rw [← coprimePrefix_eq_coprimeCount, ← hprod_eq]
  set q := y / P
  set r := y % P
  have hy_eq : y = q * P + r := by
    have := Nat.div_add_mod y P
    rw [mul_comm] at this
    exact this.symm
  have hr_lt : r < P := Nat.mod_lt y hPpos
  have hpref : coprimePrefix ps y = q * phi + coprimePrefix ps r := by
    rw [hy_eq, coprimePrefix_add_mul ps P q r hP_dvd, hphi_eq]
  have hdiff : (coprimePrefix ps y : ℝ) - (y : ℝ) * ((phi : ℝ) / (P : ℝ)) =
      (coprimePrefix ps r : ℝ) - (r : ℝ) * ((phi : ℝ) / (P : ℝ)) := by
    rw [hpref, hy_eq]
    have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPpos.ne'
    push_cast
    field_simp [hPne]
    ring
  rw [hdiff, abs_le]
  have ⟨hb1, hb2⟩ := hrem r hr_lt
  have hb1R : (1001 : ℝ) * ((phi : ℝ) * (r : ℝ)) ≤
      1001 * ((P : ℝ) * (coprimePrefix ps r : ℝ)) + 3551 * (P : ℝ) := by exact_mod_cast hb1
  have hb2R : (1001 : ℝ) * ((P : ℝ) * (coprimePrefix ps r : ℝ)) ≤
      1001 * ((phi : ℝ) * (r : ℝ)) + 3551 * (P : ℝ) := by exact_mod_cast hb2
  have hPposR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPpos
  have hdiv_eq : 1001 * ((P : ℝ) * (coprimePrefix ps r : ℝ) - (phi : ℝ) * (r : ℝ)) / (P : ℝ) =
      1001 * ((coprimePrefix ps r : ℝ) - (r : ℝ) * ((phi : ℝ) / (P : ℝ))) := by
    field_simp [hPposR.ne']
  unfold DQ
  constructor
  · have h1 : -(3551 * (P : ℝ)) / (P : ℝ) ≤
        1001 * ((P : ℝ) * (coprimePrefix ps r : ℝ) - (phi : ℝ) * (r : ℝ)) / (P : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hPposR.le
    rw [hdiv_eq] at h1
    have hlhs : -(3551 * (P : ℝ)) / (P : ℝ) = -3551 := by field_simp [hPposR.ne']
    linarith
  · have h2 : 1001 * ((P : ℝ) * (coprimePrefix ps r : ℝ) - (phi : ℝ) * (r : ℝ)) / (P : ℝ) ≤
        3551 * (P : ℝ) / (P : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hPposR.le
    rw [hdiv_eq] at h2
    have hrhs : 3551 * (P : ℝ) / (P : ℝ) = 3551 := by field_simp [hPposR.ne']
    linarith

                                                                                            

private lemma check_P30030 :
    (checkHalfTree [2, 3, 5, 7, 11, 13] 30030 5760 14 1 15017 0).2 = true := by decide

                                                                                                   
theorem period30030_discrepancy (y : ℕ) :
    |(coprimeCount y ({2, 3, 5, 7, 11, 13} : Finset ℕ) : ℝ) - kappa5 * (y : ℝ)| ≤ DQ := by
  have h := discrepancy_of_checkHalfTree [2, 3, 5, 7, 11, 13] 14
    (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide) check_P30030 y
  have hset : ([2, 3, 5, 7, 11, 13] : List ℕ).toFinset = {2, 3, 5, 7, 11, 13} := by decide
  have hprod : ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (1 - 1 / (p : ℝ)) = kappa5 := by
    unfold kappa5; norm_num
  rw [hset, hprod, mul_comm] at h
  exact h

                                                            
def subsetListQ5 (mask : Fin 32) : List ℕ :=
  (if (mask.val >>> 0) % 2 == 1 then [3] else []) ++
  (if (mask.val >>> 1) % 2 == 1 then [5] else []) ++
  (if (mask.val >>> 2) % 2 == 1 then [7] else []) ++
  (if (mask.val >>> 3) % 2 == 1 then [11] else []) ++
  (if (mask.val >>> 4) % 2 == 1 then [13] else [])

private def depthForMask (m : Fin 32) : ℕ :=
  if m.val < 16 then 10 else if m.val < 31 then 12 else 13

private def checkOneMask (m : Fin 32) : Bool :=
  if m.val == 0 then true
  else
    let ps := subsetListQ5 m
    let P := ps.prod
    let phi := (ps.map (· - 1)).prod
    (checkHalfTree ps P phi (depthForMask m) 1 (P / 2 + 2) 0).2

private lemma check_Q5_part1 : ∀ i : Fin 16, checkOneMask ⟨i.val, by omega⟩ = true := by decide
private lemma check_Q5_part2 : ∀ i : Fin 8, checkOneMask ⟨16 + i.val, by omega⟩ = true := by decide
private lemma check_Q5_part3 : ∀ i : Fin 7, checkOneMask ⟨24 + i.val, by omega⟩ = true := by decide
private lemma check_Q5_part4 : checkOneMask ⟨31, by omega⟩ = true := by decide

private lemma check_all_Q5_masks (m : Fin 32) : checkOneMask m = true := by
  by_cases h1 : m.val < 16
  · simpa using check_Q5_part1 ⟨m.val, h1⟩
  by_cases h2 : m.val < 24
  · have h := check_Q5_part2 ⟨m.val - 16, by omega⟩
    have hm : (⟨16 + (m.val - 16), by omega⟩ : Fin 32) = m := Fin.ext (by dsimp; omega)
    rwa [hm] at h
  by_cases h3 : m.val < 31
  · have h := check_Q5_part3 ⟨m.val - 24, by omega⟩
    have hm : (⟨24 + (m.val - 24), by omega⟩ : Fin 32) = m := Fin.ext (by dsimp; omega)
    rwa [hm] at h
  · have hm : m = ⟨31, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hm]; exact check_Q5_part4

private lemma subsetListQ5_mem_iff : ∀ m : Fin 32,
    (∀ x, x ∈ subsetListQ5 m ↔
      (x = 3 ∧ (m.val >>> 0) % 2 = 1) ∨
      (x = 5 ∧ (m.val >>> 1) % 2 = 1) ∨
      (x = 7 ∧ (m.val >>> 2) % 2 = 1) ∨
      (x = 11 ∧ (m.val >>> 3) % 2 = 1) ∨
      (x = 13 ∧ (m.val >>> 4) % 2 = 1)) := by
  intro m x
  simp only [subsetListQ5, List.mem_append, List.mem_ite_nil_right, List.mem_singleton, beq_iff_eq]
  tauto

private def pack5 (b0 b1 b2 b3 b4 : Bool) : Fin 32 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0), by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide⟩

private lemma pack5_bits : ∀ b0 b1 b2 b3 b4 : Bool,
    ((pack5 b0 b1 b2 b3 b4).val >>> 0) % 2 = 1 ↔ b0 = true := by decide
private lemma pack5_bit1 : ∀ b0 b1 b2 b3 b4 : Bool,
    ((pack5 b0 b1 b2 b3 b4).val >>> 1) % 2 = 1 ↔ b1 = true := by decide
private lemma pack5_bit2 : ∀ b0 b1 b2 b3 b4 : Bool,
    ((pack5 b0 b1 b2 b3 b4).val >>> 2) % 2 = 1 ↔ b2 = true := by decide
private lemma pack5_bit3 : ∀ b0 b1 b2 b3 b4 : Bool,
    ((pack5 b0 b1 b2 b3 b4).val >>> 3) % 2 = 1 ↔ b3 = true := by decide
private lemma pack5_bit4 : ∀ b0 b1 b2 b3 b4 : Bool,
    ((pack5 b0 b1 b2 b3 b4).val >>> 4) % 2 = 1 ↔ b4 = true := by decide

                                                                                              
theorem subsetQ5_discrepancy {S : Finset ℕ} (hS : S ⊆ Q5) (y : ℕ) :
    |(coprimeCount y S : ℝ) - (y : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ))| ≤ DQ := by
  let b0 := decide (3 ∈ S)
  let b1 := decide (5 ∈ S)
  let b2 := decide (7 ∈ S)
  let b3 := decide (11 ∈ S)
  let b4 := decide (13 ∈ S)
  have hbit0 : ((pack5 b0 b1 b2 b3 b4).val >>> 0) % 2 = 1 ↔ 3 ∈ S :=
    (pack5_bits b0 b1 b2 b3 b4).trans decide_eq_true_iff
  have hbit1 : ((pack5 b0 b1 b2 b3 b4).val >>> 1) % 2 = 1 ↔ 5 ∈ S :=
    (pack5_bit1 b0 b1 b2 b3 b4).trans decide_eq_true_iff
  have hbit2 : ((pack5 b0 b1 b2 b3 b4).val >>> 2) % 2 = 1 ↔ 7 ∈ S :=
    (pack5_bit2 b0 b1 b2 b3 b4).trans decide_eq_true_iff
  have hbit3 : ((pack5 b0 b1 b2 b3 b4).val >>> 3) % 2 = 1 ↔ 11 ∈ S :=
    (pack5_bit3 b0 b1 b2 b3 b4).trans decide_eq_true_iff
  have hbit4 : ((pack5 b0 b1 b2 b3 b4).val >>> 4) % 2 = 1 ↔ 13 ∈ S :=
    (pack5_bit4 b0 b1 b2 b3 b4).trans decide_eq_true_iff
  generalize hm : pack5 b0 b1 b2 b3 b4 = m at hbit0 hbit1 hbit2 hbit3 hbit4
  clear hm b0 b1 b2 b3 b4
  have hSeq : S = (subsetListQ5 m).toFinset := by
    ext x
    rw [List.mem_toFinset, subsetListQ5_mem_iff m x, hbit0, hbit1, hbit2, hbit3, hbit4]
    constructor
    · intro hx
      have hxQ := hS hx
      simp only [Q5, Finset.mem_insert, Finset.mem_singleton] at hxQ
      rcases hxQ with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, hx⟩
      · exact Or.inr (Or.inl ⟨rfl, hx⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hx⟩)))
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h
  rw [hSeq]
  by_cases hm0 : m.val = 0
  · have hnil : subsetListQ5 m = [] := by
      have : m = 0 := Fin.ext hm0
      rw [this]; rfl
    rw [hnil]; simp [coprimeCount_empty, DQ]; norm_num
  · have hm_ok := check_all_Q5_masks m
    simp only [checkOneMask, beq_iff_eq, hm0, ↓reduceIte] at hm_ok
    have hnd : ∀ k : Fin 32, (subsetListQ5 k).Nodup := by decide
    have hpr : ∀ k : Fin 32, ∀ p ∈ subsetListQ5 k, Nat.Prime p := by
      intro k p hp
      have hmem : p ∈ [3, 5, 7, 11, 13] := by
        have : ∀ j : Fin 32, ∀ q ∈ subsetListQ5 j, q ∈ [3, 5, 7, 11, 13] := by decide
        exact this k p hp
      simp at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hne : subsetListQ5 m ≠ [] := by
      have : ∀ k : Fin 32, k.val ≠ 0 → subsetListQ5 k ≠ [] := by decide
      exact this m hm0
    have h2d : (subsetListQ5 m).prod / 2 + 1 ≤ 2 ^ depthForMask m := by
      have : ∀ k : Fin 32, (subsetListQ5 k).prod / 2 + 1 ≤ 2 ^ depthForMask k := by decide
      exact this m
    exact discrepancy_of_checkHalfTree (subsetListQ5 m) (depthForMask m) (hnd m) (hpr m) hne h2d hm_ok y

                                                                                                          
theorem quad_bonferroni_pair_bound_Q5 {u v x : ℕ} (hu : 0 < u) (hv : 0 < v) (hx : 0 < x)
    {c0 t : ℝ} (hc0 : 0 < c0) (ht : c0 ≤ t)
    (hwu : t ≤ quadBonfWeight x c0 u) (hwv : t ≤ quadBonfWeight x c0 v) :
    (x : ℝ) * t ^ 2 <
      (((Finset.Icc 1 x).filter fun k => Nat.Coprime k (u * v)).card : ℝ) :=
  quad_bonferroni_pair_bound (fun _ hS y => subsetQ5_discrepancy hS y) hu hv hx hc0 ht hwu hwv

end Erdos883
end P883SectionPeriodBound

section P883SectionMidRangeWeights

namespace Erdos883.MidRange
open Finset

private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | f+1, k => if n < k*k then n else if n % k = 0 then k else trial n f (k+2)

private theorem trial_eq (n f k : ℕ) (h : n < (k + 2*f)^2) :
    trial n f k = n.minFacAux k := by
  induction f generalizing k with
  | zero => simp only [Nat.mul_zero, add_zero, sq] at h; rw [trial, Nat.minFacAux, if_pos h]
  | succ f ih =>
    rw [trial, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> first | rfl | apply ih; convert h using 2; ring

private def factors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if n < 2 then [] else
      let p := if n % 2 = 0 then 2 else trial n 35 3
      p :: factors f (n/p)

private theorem factors_eq (f n : ℕ) (hn : n ≤ 5000) (hf : n < 2^f) :
    factors f n = n.primeFactorsList := by
  induction f generalizing n with
  | zero =>
    have : n = 0 := by simpa using hf
    subst n
    simp [factors]
  | succ f ih =>
    rcases n with _ | _ | n
    · simp [factors]
    · simp [factors]
    · let v := n+2
      have hp : (if v % 2 = 0 then 2 else trial v 35 3) = v.minFac := by
        rw [Nat.minFac_eq, trial_eq v 35 3 (by dsimp [v]; omega)]
        simp only [Nat.dvd_iff_mod_eq_zero]
      rw [factors, if_neg (by omega), Nat.primeFactorsList_add_two]
      change (if v % 2 = 0 then 2 else trial v 35 3) ::
        factors f (v / (if v % 2 = 0 then 2 else trial v 35 3)) = v.minFac :: _
      simp only [hp]
      congr 1
      apply ih
      · exact (Nat.div_le_self ..).trans hn
      · have : 2 ≤ v.minFac := Nat.minFac_prime (by dsimp [v]; omega) |>.two_le
        have := Nat.div_le_div_left this (by decide : 0 < 2) (a := v)
        rw [pow_succ] at hf
        dsimp [v] at *
        omega

private def rationalAlpha (F : Finset ℕ) : ℚ :=
  let s := ∑ p ∈ F \ Q5, (1 : ℚ) / p
  if s ≤ 1/2 then (∏ p ∈ F ∩ Q5, (1 - 1 / (p : ℚ))) * (1-s-2*s^2) else 0

private theorem rationalAlpha_eq (v : ℕ) :
    (rationalAlpha v.primeFactors : ℝ) = alphaQ v := by
  have hs : ((∑ p ∈ v.primeFactors \ Q5, (1 : ℚ) / p : ℚ) : ℝ) = sLarge v := by
    simp [sLarge]
  have he : (∑ p ∈ v.primeFactors \ Q5, (1 : ℚ) / p) ≤ 1/2 ↔ sLarge v ≤ 1/2 := by
    rw [← hs]
    rw [← Rat.cast_le (K := ℝ)]
    norm_num
  simp only [rationalAlpha, alphaQ, he]
  split <;> simp [sLarge]

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => p i && every p i

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih hr i hi
    · exact hl

                                                                           
                                                                               
private def word : ℕ → ℕ
  | 0 => 0x37cd8600095ff1d3d5114705c5fbe93cd2d53b485f7d5341545f4795f2853c1885edfd42f6c3b2f85e4d95e0e5411a84e2005d0a937cd85bf995b3c5341545a24c58c74411a853b484e200411a861a80
  | 1 => 0x60e014e2003f70558c744e33d3c1884a6ed60c6d3f3fd60be560b9d2ca4860b0960ab93b2f860a0d499493ede54d4406088d3eb4548fd160739411a8606394c1883415460481603dd3e07160279481d8
  | 2 => 0x6123937cd852f114be6140005611c5611ad3ff6942f6c6115d3d5115a24c611092f590610c94fbfd3fd45610694b7113cd2d6100160fdd37cd84b3ed51f303fa8d60f1960eed341544ed6160e613f851
  | 3 => 0x30a895495161439404d154e6542f6c411a8613f5613e9404254c645613bd32bb06139d6138d341546136d5437d4030150d494c3954029561305539d13e0714c205509e9401a5612916127d3013861251
  | 4 => 0x55819615892ca48615796157140759615614ccd54072551ab155e253b2f84cc1961521406b55b3c551905310d9614f1614e53ede5614d14705c3382c614b1614a5405b14c985614813eb45515216145d
  | 5 => 0x61665409556165956d253415461649521113f705616394d0693b2f85bf996161d342294cfe56160d3c188615fd615f9319f153b4855bad40849615d54cec93f3fd615c151d91407ed481d85458a407bd
  | 6 => 0x40a954d3a1616f537cd8616ed567763229d616dd616d936a205249d48fd13fa8d616c5616c140a114d291523d1409f1616a9563fd34154570c561695348e9616894d1c540995559f2616753f8513ce04
  | 7 => 0x5286d617693c1884d5616176140b5961759527e52f59056d826174d40b31617454d4d9352a957939617393fd4549949569e140af1526b161721324b56171d617193cd2d617113dd0040aad5681d61701
  | 8 => 0x4a6ed40c25617c1617bd37cd84d6bd617b5374b557f35617ad32995529e557aaa40005617a14d65140bd9617994c18840bc94d61957d693ff695d0a9572422ca48617816177d40b9156cf14d5a13d511
  | 9 => 0x402954d4404d80140cad6180557d5237be14e20052be53e071617f5617f532c05617f15825135bf1617e94705c401a5617e5617e140c613e8fd617d940c5157f56617d530138570a552ac140c35617c9
  | 10 => 0x58a366184140d29582d64d8e132bb0618395861140d154d8bd6183540d0952d316182d34154618295746540cf558db23f11938251618216181d403014d84d6181935e31573916181132d0d6180d6180d
  | 11 => 0x5890930a8952ec561871386356186d4d99d40d796186952e89404d14d97d6186538999618615769d2ca486185d58532411a8618594b3ed40d4d52e056185140d45418f05923e404256184952dc132ed9
  | 12 => 0x40de16189d618992f59061899618953382c591ee4da3d40dc9618916189140dc13fcc957875405b15894a6188933105589e152f3940dad618814d9ed3eb45577e158f9e363694b7116187940d9561875
  | 13 => 0x4daf1595f23b2f853091618bd332b9618b9618b940e15618b542f6c406b558c2157a053cd2d4dab1618ad36605618ad618ad310d9618a959cce40df54c188481d840ded5e0e5618a13ede54da6d4e33d
  | 14 => 0x5315d390114db61618d940e5d58e01618d92ca485a20e618d540e51618d5425a540e494ed61618d1407594be6158d6940e41618c9530e53333957aed618c540725618c54db053672158e3e5a44e39419
  | 15 => 0x39271618f5618f540849407ed618f540e8d618f159ace334855922a463e03f3fd618ed4dba540e81618e95a44e3690d4db95618e9407ed57c21618e53013853181618e1383b2618e14db75407bd5e4d9
  | 16 => 0x6190d40aa13d5115a8365908140ebd4c3955ae92342296190957d8133541619056190540eb15324d4dc053c188619016190140ea942e415322d40ea5618fd5934a319f1618fd618f937cd858f954c205
  | 17 => 0x6192140eed5b2e24dc7d40955532f55964640ee54dc7157e6539e196191d4fbfd341546191959ea640ed9619194dc5936b6157e1d619153f705435fd6191540ed1532a5619113359961911619113b2f8
  | 18 => 0x3415461935533753a085597fa4dcc540f0d6193157f2d348e94dcb96193140f055b3ae6192d336854d4406192d4099557eed4c6453914e619295332940ef94dc95619253f85159fc2591bd2895861925
  | 19 => 0x619456194530a895a2ae5b7f63fa8d533cd43aa940f2d593216194140f294dcf9533b940a116193d5b5de3370d57fa9598be36d356193d43eb9409f1619396193940f1942f6c61939397fd5acee61935
  | 20 => 0x59ad640a955940953431337c15ba2258c7440f4d619514c98537cd8619516195140f494dd35593bd39a4e4717d6194d3229d6194d6194d40f3d61949410e540f3d619496194936a204dd196194536dbd
  | 21 => 0x36f214dd855b1be40f6d6196158115324b55347d5949140f695a51e4dd7540f656195d534693cd2d4705c6195d40f615edfd61959293545b9aa6195940aad5b0aa4dd5939abd534455a45a40f554dd51
  | 22 => 0x6196d5955140b314ddb547ab540f856196d5bde6338916196d61969352a96196948fd13a625581716196940f7941405619693fd456196561965310d961965509e939bed594d54dd8d40af159c1261961
  | 23 => 0x4dde537049619795821540f9d4ccd5619793c18850d495c1e6338e959db26197540f95581ed4155940b595a72a6197540f9144b516197136fed61971619712f590619716197139e56534e14cc1940f89
  | 24 => 0x3a8f161985446793ff695c40a535553e0714de09619813a182619815a85e2ca4851f306198140fa9619814ddf940fa9535396197d40b914ddf56197d39df56197d482fd339156197d5b4963d5115be3e
  | 25 => 0x6198d582ed371456198d4de313a71e596c559f8a40005417a95c27240fc1582c9619893398d5b6365357d40bd961989481d840fb9619896198932bb0437a26198540bc96198561985339655356161985
  | 26 => 0x58349319f1619956199540c255a05a42f6c40fd55c1de6199540fd5449555972137cd86199561995339d5619915a9f640fcd535ad4de45374b55f2855b6f23aa214cec9535a140fc9619916198d32995
  | 27 => 0x40c61619a16199d29b516199d597a140fe56199d4cfe540c51487fd5c2ea3aa3a4de715c8f640fe16199d535e930138619995a0be3a06d619994de65371d5619995c7ba40c354de616199940fd948c59
  | 28 => 0x41a715a1ce40ff95f479619a532c055abc65362540ff5583d94de913ac35619a55c60e35bf14d069619a540ff15a1765b8f22f59051521619a1401a5597c94994940fed619a15360940fe94de7d583a1
  | 29 => 0x5ac92402954deb9619ad3382c5ba1a619ad33aa958425619ad40cad5364d4dead410015c716619ad3a8e2457515364537be1619a9619a934154619a9619a937299619a94dea13e071619a951f3040ff9
  | 30 => 0x4101553685619b5410154d1c5619b5403015846d5367d33add598a15cc36410115acf2447f635e31619b1619b13a2614dec55c5aa4100d536695987d32d0d619b1619b1410095cca23ce04410095a272
  | 31 => 0x5bba64deed40d0959901619b93737544ffd5adaa4101d619b9619b9341544e33d5ceba4101d619b945a393a2ed619b95190540cf54dedd619b93b3ca619b5619b52a0bd619b55848538251619b54ded5
  | 32 => 0x619c13b17a51ab14df054102d584f1619c140d294df01499d53ac8e619c1619c133b41619bd619bd32bb05c9d24d291410255adfe619bd3aeb541ca5619bd40d155c73e52f1133b29619bd536ad41021
  | 33 => 0x3229d5d10e5999140d4d585294df1937405619c55a462410354df15619c540d45536e55ae9e2bb4c619c5619c53b6d2619c541d4940425619c5619c14103148fd158505373d5599595c7f632ed9619c1
  | 34 => 0x619cd619cd33ba9494a55bd6a410415a4da4d3a138999619c953709410414df29619c93a4695f7d5619c92ca48619c95cb624103d5a24c4df213ae22536f95853d411a8452c65cfbe41039619c9536f1
  | 35 => 0x51d913b0b1539d1619d130a89619d15c9e637481619d14df4141049619d15d322386353dd00619cd41049619cd619cd33bbd5cc16484be40d795d0c24534941045619cd599dd374594df35619cd404d1
  | 36 => 0x40dad454b55a5ba4105553749619d533bf559a41619d53eb45619d541ef53a541619d5619d53b5124df4d619d5363695a58659a29324b55be32585a941051537354df4940d95619d1619d14104d4df45
  | 37 => 0x4c8fd53765410614d4d9619d940dc15d492619d92a8855b086619d93a5a55cb06460f9405b153b48619d93b0de4df61619d941059619d9497b933105619d9619d53b141619d549949374d1619d55be8e
  | 38 => 0x4df7d40de15d6be5b0fe4106941fe959aad410655d372619dd2f590619dd5377941065619dd4579a410655bf3e619dd3382c4df71586053b69e5ce02619dd33c295376d619d940dc9619d94df6d41061
  | 39 => 0x41071619e1420593bdde619e1619e140df54df89619e132bb0619e15d6a2301385a6ae619e140ded4ed614d5613eb45619e1586314106d4df81537893ede559ac15bf9233c49619e15d5923422958625
  | 40 => 0x5d7a2619e5406b5619e54df993b2c1537ad619e53a6ad4df955b1a23cd2d5c02e5211133c75619e5619e54107559afd45729366055cc8a619e5410714d5a15cf22410715379d5a6da310d95864d59ae9
  | 41 => 0x619e933ca1619e9537c53b94e619e94d6193b2f8619e95a75a375b546455619e94107d619e9619e9332b9537b95868141079619e94a6ed410795b1d64a6b140e1545b6a619e541079586755d4fa2ca48
  | 42 => 0x375ed619ed5d83e3333959b69619ed3a7494963e4dfb541085619ed619ed407254d651537d141085619ed4d2e933cad619ed619ed36721619ed4dfad3b42a5d5ae619e93c2de3ce04619e939419619e9
  | 43 => 0x4dfc55ce3e4108d5fbe9537ed2c3c5619f1619f140e49619f1465c1348e9619f1619f1410894dfbd5495140759537e5619ed329955da365a7d23b39d619ed4218540e41586c15d0a24108546222619ed
  | 44 => 0x619f53763d4a6ed5437d390115b2f25db3633ced537fd619f541091619f14dfcd40e5d619f149ed93b4014dfc9619f1410915a81a619f12ca48619f15b2c63c15e586e14d6bd4108d4a9cd619f140e51
  | 45 => 0x407ed5a882619f53a8154dfdd53811410995cefe619f5301385d7925c20637655619f545a1d410955d9c2619f5383b242235619f54109559bc9619f533cf958701523d1407bd619f54dfd13ede55da4a
  | 46 => 0x5d2524dfe92ed40619f9619f93f3fd4dfe55da724109d5249d5cf5a33d195b36e5872d40e8159bf53e8fd4109d619f9619f93c2de4dfe1619f93690d58721619f933d0d619f959be54109953815465de
  | 47 => 0x5d8ae39271619fd4dff5410a5619fd4a1d2410a5468415dbce40849619fd587492aff55a8e6619fd410a1619fd4dfed40e8d5382d59c11410a14705c619f93bc8a619f953829334855c27a619f93b6c6
  | 48 => 0x2c98159c455d312376c95de864e20040ea5619fd619fd410a94231d587653b786619fd59c39319f15d0025383d410a95b3e24dff9410a55875d619fd37cd84dff5619fd3b50d619fd5a90632c0553839
  | 49 => 0x538555c34e335415d36e61a01410ad61a013dd00410ad61a0152f1140eb14d8015b42a376dd61a0161a0133d5961a015d0563c1884a2614e001410ad5c31a5ddd6410a9464425384940ea95dc7e61a01
  | 50 => 0x59c85410b561a0561a052b1c161a0561a053d5115a99645c713c57a538615dc523b5ad4e00d5df8640ebd61a055385d32d0d5879161a013c9b661a014e00d3422954e6561a01410b14e00961a013a901
  | 51 => 0x410b93f11961a053f70561a055d4162cea961a054a3e5410b961a054e01940ed161a0561a05377194e0195da22410b54e1395b49233599526b15a9b2410b55d0ee4d84d410b561a05538653b2f84e015
  | 52 => 0x61a0961a09410bd4e0255a9fe352a95d466587cd3415461a0961a09410bd4b1094e0213bf1a61a0961a0940ed945d1d53879410b95a9e661a0933d9161a0959ca536b615df564715a3a96961a0561a05
  | 53 => 0x4e02d410c14a70261a0940eed46b41587e13cc965b50e5388d33da961a095e006409555c4364d8bd3774d587d959cc93b9824e02961a0940ee55388561a0933da15dd6a5b4f23a9995de5a4242539e19
  | 54 => 0x3914e61a0d46e92410c561a0d55819377714e0355d4fe40ef961a0d59ce533db95389561a0d410c5587f1468aa3f8515ff1d527e53bfd64d8e15c45e3b67d61a0d61a0d2895861a0d61a0d410c161a0d
  | 55 => 0x61a1161a11410c95286d418f040f0561a0d5df723cd1e474fe538a5410c961a0d61a0d336854cada5e2223382c61a0d4e039410c961a0d61a0d409954249d61a0d3a9f561a0d61a0d32ed959cf15389d
  | 56 => 0x538b53415461a1158821410cd61a114e045377a161a115b59e3a0854b3ed61a113baa64a68561a1133dd961a115c4da40f0d61a11424d1410cd59d115e2ee3aa1d4e04161a11348e95dbce5aa8e33dd1
  | 57 => 0x410d161a15588352d4794fbfd61a11409f161a114e04d410d161a114ab16410d145ee55d2b640f1959d2d61a112ca4861a1161a11410d15b5ba4e049397fd538b561a113c89e46a8e59d21410cd5dede
  | 58 => 0x4d99d4c18840f2961a1561a1533dfd5e39e61a15377d15437d4e05540a1155bad5c54a410d5425395b5ee3ce9261a155dc8a3370d61a154b4a13aa7161a154d97d3bb2a6000961a1536d354e0515e1e2
  | 59 => 0x5885d410d946da161a15410d9538d55e0e230a8961a1561a153c1ca58855425693cffa5dce259d593fa8d4e05961a15377dd5d32661a152d1c561a155ab0e40f2d538cd4e0593b7695b60661a15410d5
  | 60 => 0x410dd5e2f6538dd40f3d472e65ab4a410dd61a1955e252b5ed5886961a1940f3d61a194b711410d9529e55e44e410d94e06161a1936a205ab364b24a33e1161a1961a19410d961a154e05d36dbd5c58e
  | 61 => 0x61a1946e4d410e15ab6e5dd8a410e1425c55e58640f495887961a1933e2561a19538e53b7d55d6c24e06939a4e61a1961a192f6514d9ed61a19410dd61a1961a193229d4b62d61a19410dd61a1945fe9
  | 62 => 0x5d3f23bc8e61a1d3fcc940a9561a1d61a1d3b8054605d61a1d378215b69261a1d337c161a1d61a193d16a538ed46dd63b2f859d9561a1940f4d4e06d538ed410e15c5f25e086331055d3c2539d137cd8
  | 63 => 0x2935461a1d61a1d3d11a5e67e474be410e54a9b161a1d40aad4da3d61a1d3cb1e59da952ac133e3d5aba65d73239abd61a1d4e0753782d61a1d61a1d3c2e64e07159da140f55538f55889133e355ddd6
  | 64 => 0x61a1d61a1d33e4d61a1d5390540f654eed94e07d410e95e13e61a1d378454e07d61a1d3cd2d61a1d61a1d2f5904b64a59db9410e95c6524e07940f6161a1d538fd3f3fd4e079588a1410e561a1d5abb6
  | 65 => 0x5e19636f2161a2161a2133e59588b961a213cbd65390d4b3ed40f6d61a214ddba410e94e081539093ab655e7025e622324b55e4665de6a3785161a214da6d3b8615e28a588ad40f693e8fd5c66e3c36a
  | 66 => 0x410ed4e08961a21410ed588c94b8d5310d961a2161a21410ed5ac0a4e08535bf161a2161a2139bed47d7261a213b88d539115d7ce33e5d61a2161a2140af15b70e3ce043bd6261a2161a21410ed481d8
  | 67 => 0x5b74a61a21352a94619d5e342410f161a2161a2130a895391d5e7fa3a62561a214dab13aba15d4d653919410f14e08d5b73640f795d7fe5e7ae2b80159ded4dd6a410f161a214e0893fd455391961a21
  | 68 => 0x4e095410f5588e561a253b8e14e0914b49240b315e73661a2533e795c6fa61a252fc795e23a4e09140f8559e015d4fe410f142f6c61a253d3ee5ac36588d93389161a2552be5410f161a254701d410f1
  | 69 => 0x410f5563fd4daf136fed5ac665e28a410f5477f661a25410f54d44061a252f5905e8a661a25410f561a25426d9410f561a255c71239e564e0954f229378955e39a5b76e332b961a2561a2540f8953929
  | 70 => 0x4ac315b7a23be7659e254e09d410f95c7465393540f954db0561a253abf561a2561a252b8e561a2559e2140b5961a25471ca3c4c653931588f5410f94837261a2540f9160279539312dce161a2561a25
  | 71 => 0x5ac9e33e9961a295e43e3704961a294e0a1410fd61a2959e313ac0d4271d61a2940f9d5b7b65c75e333395ac8e53939410f961a29462553c18861a295e60635e314e09d5d5763d69a61a2961a25338e9
  | 72 => 0x40b914c29659e4533ea161a295e97e410fd61a293f11939df561a2961a29410fd4e0a561a29301fd61a2961a29339155e31e58911410fd539414be613cdba61a295d8de3d511471215393d3d42a5890d
  | 73 => 0x4e0ad61a293c59261a295d5e22ca4861a2961a2936a205e8a2481a641101539495acc640fa94e0a961a29411015e02a4ace933ea554e6561a2940fa95e48a4e0a9378d15d90661a29410fd425a561a29
  | 74 => 0x61a2d3a8f14277d61a2d4110161a2d61a2d2d9a561a2d539513ff695acde4db613d80659e595b806378e14e0ad589293e07161a295ea8a33eb152d3161a29411015e6be471993a182589255394d41101
  | 75 => 0x4110561a2d5e51e411054e0b55c7e632bb059e695e0962cfc25d6265e71641105539554e0b540bc961a2d58935411054db754bc0d411055ea7a61a2d3396561a2d5acea378ed4e9b24b7114110161a2d
  | 76 => 0x59e794db9540fc14bf9a61a2d3ac854e0b95b3c54110561a2d5395d3398d61a2d56d253cece5ea924634d378fd5eb3661a2d40bd94e0b55b832411054b94a61a2d301385893961a2d40fb95d97a4279d
  | 77 => 0x4c67e4110961a2d4e0bd3ac9d5ad2659e85371454dba561a2d4110961a2d61a2d33ecd539655681d3a71e61a2d4e0bd3b9d961a2d52dc13bfb24837261a2d400055894561a2d2ba7161a2d61a2d3d6f6
  | 78 => 0x61a2d5b85e3299561a2d
  | _ => 0

def entry (i : ℕ) := (word (i/32) >>> (20*(i % 32))) % 1048576

private def checkEntry (i : ℕ) : Bool :=
  let F := (factors 13 (2*i+1)).toFinset
  decide (entry i % 4 = (F \ Q5).card ∧ (entry i / 4 : ℕ) ≤ 100000 * rationalAlpha F)

private theorem entries : ∀ b : Fin 79,
    every (fun j => checkEntry (32*b.val+j)) (min 32 (2500-32*b.val)) = true := by
  decide +kernel

theorem entry_spec {i : ℕ} (hi : i < 2500) :
    entry i % 4 = ((2*i+1).primeFactors \ Q5).card ∧
      ((entry i / 4 : ℕ) : ℝ) ≤ 100000 * alphaQ (2*i+1) := by
  have hj : i % 32 < min 32 (2500-32*(i/32)) := lt_min (by omega) (by omega)
  have h := every_spec (entries ⟨i/32, by omega⟩) (i % 32) hj
  change checkEntry (32*(i/32)+i % 32) = true at h
  rw [show 32*(i/32)+i % 32 = i by omega] at h
  unfold checkEntry at h
  simp only [factors_eq 13 (2*i+1) (by omega) (by omega), decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  rw [← rationalAlpha_eq]
  exact_mod_cast h.2

private def penalty (x i : ℕ) :=
  3551*(1+2*(entry i % 4))*50*100000 / (1001*33*x) + 1

def scaled (x i : ℕ) := entry i / 4 - penalty x i

noncomputable def weight (x v : ℕ) : ℝ := (scaled x (v/2) : ℝ) / 100000

                                                                           
                                                                       
theorem pair_bound {n hi x q : ℕ} (hn : n ≤ hi) (hhi : hi ≤ 5000)
    (hx : 0 < x) (hxq : x ≤ q)
    (hmin : ∀ i < (hi+1)/2, 33000 ≤ scaled x i) : weightPairBound n q (weight x) := by
  have bounds {v : ℕ} (hv : v ∈ odds n) :
      0 < v ∧ 33/100 ≤ weight x v ∧ weight x v ≤ quadBonfWeight q (33/100) v := by
    obtain ⟨hv, i, rfl⟩ := mem_filter.mp hv
    obtain ⟨hv₁, hv₂⟩ := mem_Icc.mp hv
    have hm := hmin i (by omega)
    obtain ⟨hc, ha⟩ := entry_spec (i := i) (by omega)
    have he : (2*i+1)/2 = i := by omega
    simp only [weight, he]
    have hmr : (33000 : ℝ) ≤ scaled x i := by exact_mod_cast hm
    refine ⟨hv₁, by linarith, ?_⟩
    have hp : 3551*(1+2*(entry i % 4))*50*100000 ≤ (1001*33*q) * penalty x i :=
      (Nat.lt_mul_div_succ _ (show 0 < 1001*33*x by omega)).le.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hxq))
    have hpr : (3551 : ℝ)*(1+2*(entry i % 4 : ℕ))*50*100000 ≤
        (1001*33*(q : ℝ)) * (penalty x i : ℝ) := by exact_mod_cast hp
    have hqp : (0 : ℝ) < q := by exact_mod_cast (hx.trans_le hxq)
    have hpen : DQ * (1+2*((entry i % 4 : ℕ) : ℝ)) / (2*(33/100)*(q : ℝ)) ≤
        (penalty x i : ℝ)/100000 := by
      rw [div_le_iff₀ (by positivity)]
      unfold DQ
      linarith
    have hsub : penalty x i ≤ entry i / 4 := by unfold scaled at hm; omega
    rw [quadBonfWeight, ← hc, scaled, Nat.cast_sub hsub]
    linarith
  intro u hu v hv _ t ht htu htv
  obtain ⟨hu₁, hu₂, hu₃⟩ := bounds hu
  obtain ⟨hv₁, hv₂, hv₃⟩ := bounds hv
  have h := quad_bonferroni_pair_bound_Q5 hu₁ hv₁ (hx.trans_le hxq)
    (by norm_num : (0 : ℝ) < 33/100) (le_max_right t (33/100))
    ((max_le htu hu₂).trans hu₃) ((max_le htv hv₂).trans hv₃)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht (le_max_left t (33/100)) 2) (Nat.cast_nonneg q)) h

end Erdos883.MidRange
end P883SectionMidRangeWeights

section P883SectionMidRangeHistogram

namespace Erdos883.MidRange
open Finset

private def sumFrom (f : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumFrom f s k + f (s+k)

private theorem sumFrom_eq (f : ℕ → ℕ) (s m : ℕ) :
    sumFrom f s m = ∑ i ∈ range m, f (s+i) := by
  induction m with
  | zero => simp [sumFrom]
  | succ m ih => rw [sumFrom, ih, sum_range_succ]

private def sumBlocks (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => sumBlocks f b + sumFrom f (32*b) 32

private theorem sumBlocks_eq (f : ℕ → ℕ) (b : ℕ) :
    sumBlocks f b = ∑ i ∈ range (32*b), f i := by
  induction b with
  | zero => simp [sumBlocks]
  | succ b ih => rw [sumBlocks, ih, sumFrom_eq, Nat.mul_succ, sum_range_add]

                                                                               
def histogram (m : ℕ) (level : ℕ → ℕ) : ℕ :=
  let f i := 4096 ^ level i
  sumBlocks f (m/32) + sumFrom f (32*(m/32)) (m % 32)

                                                                                    
def prefixCount (hist y : ℕ) := hist % (4096^(y+1)) % 4095

theorem prefixCount_eq (m y : ℕ) (level : ℕ → ℕ) (hm : m < 4095) :
    prefixCount (histogram m level) y = ((range m).filter (fun i => level i ≤ y)).card := by
  let s := (range m).filter (fun i => level i ≤ y)
  let t := (range m).filter (fun i => ¬level i ≤ y)
  let f (i : ℕ) := 4096 ^ level i
  have he : histogram m level = ∑ i ∈ range m, f i := by
    rw [histogram, sumBlocks_eq, sumFrom_eq, ← sum_range_add]
    rw [show 32*(m/32)+m % 32 = m by omega]
  have hs : s.card ≤ m := (card_le_card (filter_subset ..)).trans_eq (card_range _)
  have hlow : ∑ i ∈ s, f i < 4096^(y+1) := calc
    _ ≤ ∑ _i ∈ s, 4096^y := sum_le_sum fun i hi =>
      Nat.pow_le_pow_right (by decide) (mem_filter.mp hi).2
    _ = s.card * 4096^y := by simp
    _ < 4096^(y+1) := by rw [pow_succ, mul_comm]; gcongr; omega
  have hdvd : 4096^(y+1) ∣ ∑ i ∈ t, f i :=
    Finset.dvd_sum fun i hi => pow_dvd_pow _ (by have := (mem_filter.mp hi).2; omega)
  have hsum : (∑ i ∈ s, f i) + (∑ i ∈ t, f i) = ∑ i ∈ range m, f i :=
    sum_filter_add_sum_filter_not ..
  rw [prefixCount, he, ← hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd,
    (add_zero), Nat.mod_mod, Nat.mod_eq_of_lt hlow, sum_nat_mod]
  have hpow (i : ℕ) : f i % 4095 = 1 := by
    have h : Nat.ModEq 4095 4096 1 := by decide
    simpa [f, Nat.ModEq] using h.pow (level i)
  simp only [hpow, sum_const, smul_eq_mul, mul_one]
  exact Nat.mod_eq_of_lt (by omega)

end Erdos883.MidRange
end P883SectionMidRangeHistogram

section P883SectionMidRangeChecks

namespace Erdos883.MidRange

                                                                                  
def level (x denom offset i : ℕ) :=
  (denom * scaled x i ^ 2 + 9999999999) / 10000000000 - offset

                                                                          
                                                                         
def blockCheck (lo hi b : ℕ) : Bool :=
  let m := (hi+1)/2
  let q := lo/2
  let e := histogram m (level q q 0)
  let a := histogram m (level lo (2*lo) lo)
  every (fun i => decide (33000 ≤ scaled q i ∧ 33000 ≤ scaled lo i)) m &&
    (every (fun y => decide (prefixCount e y ≤ y-1)) (b+hi/6) &&
     every (fun i => decide (prefixCount a (2*(i+1)-1) ≤ b+(i+1-2))) (hi/6))

private def checkRanges (lo : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (5000 < lo)
  | (hi,b)::rest => decide (lo ≤ hi ∧ hi ≤ 5000) && blockCheck lo hi b && checkRanges (hi+1) rest

private theorem findRange {n : ℕ} (hn : n ≤ 5000) (rs : List (ℕ × ℕ))
    (lo : ℕ) (hl : lo ≤ n) (h : checkRanges lo rs = true) :
    ∃ L H b, lo ≤ L ∧ L ≤ n ∧ n ≤ H ∧ H ≤ 5000 ∧ blockCheck L H b = true := by
  induction rs generalizing lo with
  | nil => simp [checkRanges] at h; omega
  | cons r rs ih =>
    rcases r with ⟨hi,b⟩
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨he, hb⟩ := Bool.and_eq_true_iff.mp hh
    obtain ⟨hstart, hend⟩ := of_decide_eq_true he
    by_cases hle : n ≤ hi
    · exact ⟨lo, hi, b, le_rfl, hl, hle, hend, hb⟩
    · obtain ⟨L,H,b,hL,hrest⟩ := ih (hi+1) (by omega) ht
      exact ⟨L,H,b,by omega,hrest⟩

private def ranges : List (ℕ × ℕ) :=
  [(257,54), (258,53), (260,53), (264,54), (266,54), (272,55), (278,56), (286,57),
   (296,58), (304,59), (314,60), (326,61), (338,62), (356,65), (384,69), (416,75),
   (454,82), (500,88), (552,97), (620,109), (704,124), (802,142), (924,164),
   (1076,192), (1260,227), (1500,271), (1804,328), (2188,401), (2684,492),
   (3344,610), (4226,764), (5000,900)]

private theorem checked : checkRanges 256 ranges = true := by decide +kernel

theorem range_spec {n : ℕ} (hl : 256 ≤ n) (hh : n ≤ 5000) :
    ∃ lo hi b, 256 ≤ lo ∧ lo ≤ n ∧ n ≤ hi ∧ hi ≤ 5000 ∧ blockCheck lo hi b = true :=
  findRange hh ranges 256 hl checked

end Erdos883.MidRange
end P883SectionMidRangeChecks

section P883SectionMidRange

namespace Erdos883
namespace MidRange
open Finset

private theorem upper_count {n hi x denom u offset : ℕ} (hn : n ≤ hi) (hh : hi ≤ 5000)
    (hd : 0 < denom) {t : ℝ} (ht : t ≤ Real.sqrt ((u : ℝ)/denom)) :
    N_A n (weight x) t ≤
      prefixCount (histogram ((hi+1)/2) (level x denom offset)) (u-offset) := by
  rw [prefixCount_eq _ _ _ (by omega)]
  apply card_le_card_of_injOn (fun v => v/2)
  · intro v hv
    obtain ⟨ho, hw⟩ := mem_filter.mp hv
    obtain ⟨hI, i, rfl⟩ := mem_filter.mp ho
    have := (mem_Icc.mp hI).2
    dsimp only
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    apply Nat.sub_le_sub_right
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10000000000)).mpr
    have hpos : (0 : ℝ) < denom := by exact_mod_cast hd
    have hsq := (Real.le_sqrt (by unfold weight; positivity) (by positivity)).mp (hw.trans ht)
    have hmul := (le_div_iff₀ hpos).mp hsq
    unfold weight at hmul
    have hreal : (denom : ℝ) * (scaled x ((2*i+1)/2) : ℝ)^2 ≤ (u : ℝ)*10000000000 := by
      linarith
    have hnat : denom * scaled x ((2*i+1)/2)^2 ≤ u*10000000000 := by exact_mod_cast hreal
    omega
  · intro v hv w hw he
    obtain ⟨_, i, rfl⟩ := mem_filter.mp (mem_filter.mp hv).1
    obtain ⟨_, j, rfl⟩ := mem_filter.mp (mem_filter.mp hw).1
    dsimp at he
    omega

private theorem all_cut {lo n j : ℕ} (hlo : 0 < lo) (hn : lo ≤ n) (hj : 1 ≤ j) :
    allThreshold n (n/6) j ≤ Real.sqrt (((lo+2*j-1 : ℕ) : ℝ)/(2*lo : ℕ)) := by
  apply Real.sqrt_le_sqrt
  have hd : 2*(n-threshold n+n/6+j-1) ≤ n+(2*j-1) := by unfold threshold; omega
  have hcross : (n-threshold n+n/6+j-1)*(2*lo) ≤ (lo+2*j-1)*n := calc
    _ = (2*(n-threshold n+n/6+j-1))*lo := by ring
    _ ≤ (n+(2*j-1))*lo := Nat.mul_le_mul_right _ hd
    _ ≤ (lo+(2*j-1))*n := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm n lo]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _
    _ = _ := by congr 1; omega
  change ((n-threshold n+n/6+j-1 : ℕ) : ℝ)/n ≤ _
  apply (div_le_div_iff₀ (by exact_mod_cast (hlo.trans_le hn))
    (by exact_mod_cast (show 0 < 2*lo by omega))).mpr
  exact_mod_cast hcross

end MidRange

open MidRange in
theorem erdos_883_part_i_mid {n : ℕ} (hn1 : 256 ≤ n) (hn2 : n ≤ 5000)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) (hc : threshold n < A.card)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (hkn : k ≤ n/3+1) :
    k ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  obtain ⟨lo, hi, b, hlo, hln, hnh, hhi, cert⟩ := range_spec hn1 hn2
  let q := lo/2
  have hq : 0 < q := by dsimp [q]; omega
  obtain ⟨hm, checks⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨he, ha⟩ := Bool.and_eq_true_iff.mp checks
  have lower i (hi' : i < (hi+1)/2) :
      33000 ≤ scaled q i ∧ 33000 ≤ scaled lo i := of_decide_eq_true (every_spec hm i hi')
  have evenCount (y : ℕ) (hy : y < b+hi/6) : Ntilde n (weight q) y ≤ y-1 := by
    apply (upper_count (x := q) (denom := q) (offset := 0) (u := y) hnh hhi hq ?_).trans
      (of_decide_eq_true (every_spec he y hy))
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg y) (by exact_mod_cast hq)
    exact_mod_cast (show q ≤ n/2 by dsimp [q]; omega)
  have hz : Ntilde n (weight q) 0 = 0 := by have := evenCount 0 (by omega); omega
  apply odd_cycle_of_G_GA_overlap (by omega) (weight q) (weight lo)
    (pair_bound hnh hhi hq (by dsimp [q]; omega) (fun i h => (lower i h).1))
    (pair_bound hnh hhi (by omega) hln (fun i h => (lower i h).2)) hz _ hA hc hk_odd hk3 hkn
  · have allCount (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ n/6) :
        N_A n (weight lo) (allThreshold n (n/6) j) ≤ b+(j-2) := by
      have h := of_decide_eq_true (every_spec ha (j-1) (by omega))
      have hidx : j-1+1 = j := by omega
      change prefixCount _ (2*(j-1+1)-1) ≤ b+(j-1+1-2) at h
      rw [hidx] at h
      apply (upper_count (offset := lo) hnh hhi (by omega : 0 < 2*lo)
        (all_cut (by omega) hln hj)).trans
      simpa only [show lo+2*j-1-lo = 2*j-1 by omega] using h
    have hb : b_A n (weight lo) ≤ b := by
      apply max_le (by simpa using allCount 1 (by omega) (by omega))
      apply Finset.sup_le
      intro j hj
      obtain ⟨h₂, hm⟩ := Finset.mem_Icc.mp hj
      have := allCount j (by omega) hm
      omega
    have hy : ((b+hi/6 : ℕ) : ℕ∞) ≤ y1 n (weight q) := by
      simp only [y1,hz,lt_self_iff_false,if_false]
      apply le_sInf
      rintro _ ⟨y, ⟨hy₁,hy₂⟩, rfl⟩
      apply Nat.cast_le.mpr
      by_contra! h
      have := evenCount y h
      omega
    cases hfirst : y1 n (weight q) using ENat.recTopCoe with
    | top => simp
    | coe z =>
      rw [hfirst] at hy
      rw [← ENat.natCast_sub]
      have : b+hi/6 ≤ z := by exact_mod_cast hy
      exact_mod_cast (show b_A n (weight lo) ≤ z-n/6 by omega)

end Erdos883
end P883SectionMidRange

section P883SectionAnalyticMidCommon

namespace Erdos883.AnalyticMid
open Finset

def small (v : ℕ) := v.primeFactors ∩ Q5
def large (v : ℕ) := v.primeFactors \ Q5
def divisor (S : Finset ℕ) := ∏ p ∈ S, p
def survival (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 - 1 / (p : ℚ))

theorem small_sub (v : ℕ) : small v ⊆ Q5 := inter_subset_right

theorem large_prime {p v : ℕ} (h : p ∈ large v) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1

theorem large_ge {p v : ℕ} (hv : Odd v) (h : p ∈ large v) : 17 ≤ p := by
  have hp := large_prime h
  have hnd := (mem_sdiff.mp h).2
  have hpd := Nat.dvd_of_mem_primeFactors (mem_sdiff.mp h).1
  have h2 : p ≠ 2 := by rintro rfl; obtain ⟨i, rfl⟩ := hv; omega
  by_contra! hlt
  have prime_cases : ∀ i : Fin 17, i.val.Prime → i.val = 2 ∨ i.val ∈ Q5 := by decide
  exact (prime_cases ⟨p,hlt⟩ hp).elim h2 hnd

theorem divisor_dvd {v : ℕ} {T : Finset ℕ} (h : T ⊆ v.primeFactors) : divisor T ∣ v :=
  (prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd v)

theorem split_dvd {v : ℕ} {T : Finset ℕ} (h : T ⊆ large v) :
    divisor (small v) * divisor T ∣ v := by
  have hd : Disjoint (small v) T := by
    rw [disjoint_left]
    intro p hp ht
    exact (mem_sdiff.mp (h ht)).2 (mem_inter.mp hp).2
  unfold divisor
  rw [← prod_union hd]
  exact divisor_dvd (union_subset inter_subset_left (h.trans sdiff_subset))

def basePrime (i : ℕ) : ℕ :=
  [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,
   109,113,127,131,137,139,149][i]?.getD 151
def baseProd (j m : ℕ) := ∏ i ∈ range m, basePrime (j+i)
def baseSum (j m : ℕ) : ℚ := ∑ i ∈ range m, 1 / (basePrime (j+i) : ℚ)

private theorem base_le {v j : ℕ} (hj : j < 22) (hcut : ∀ p ∈ large v, basePrime j ≤ p)
    (i : Fin (large v).card) (hi : i.val < 8) :
    basePrime (j+i) ≤ (large v).orderEmbOfFin rfl i := by
  let e := (large v).orderEmbOfFin rfl
  by_contra! h
  have test : ∀ a : Fin 22, ∀ b : Fin 8, ((range (basePrime (a.val+b.val))).filter
      fun p => basePrime a ≤ p ∧ p.Prime).card ≤ b.val := by decide +kernel
  have bound : (univ : Finset (Fin (i.val+1))).card ≤
      ((range (basePrime (j+i))).filter fun p => basePrime j ≤ p ∧ p.Prime).card := by
    apply card_le_card_of_injOn (fun j => e ⟨j.val, by omega⟩)
    · intro j _
      have hm := (large v).orderEmbOfFin_mem rfl (⟨j.val, by omega⟩ : Fin (large v).card)
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hcut _ hm, large_prime hm⟩
      exact (e.monotone (show (⟨j.val, by omega⟩ : Fin (large v).card) ≤ i from
        Fin.le_def.mpr (show j.val ≤ i.val by omega))).trans_lt h
    · intro a _ b _ hab
      exact Fin.ext (congrArg (fun z : Fin (large v).card => z.val) (e.injective hab))
  simp at bound
  have ht := test ⟨j,hj⟩ ⟨i.val,hi⟩
  dsimp only at ht
  omega

theorem shape {n v j : ℕ} (hv : v ∈ odds n) (hn : n ≤ 1000000000)
    (hj : j < 22) (hcut : ∀ p ∈ large v, basePrime j ≤ p) :
    (large v).card < 8 ∧ divisor (small v) * baseProd j (large v).card ≤ n ∧
      sLarge v ≤ (baseSum j (large v).card : ℝ) := by
  obtain ⟨hI, ho⟩ := mem_filter.mp hv
  obtain ⟨hv₁,hvn⟩ := mem_Icc.mp hI
  have hprod := Nat.le_of_dvd hv₁ (split_dvd (v := v) (Subset.rfl : large v ⊆ large v))
  have hp : divisor (large v) ≤ v := Nat.le_of_dvd hv₁ (divisor_dvd sdiff_subset)
  have powBound : 17^(large v).card ≤ divisor (large v) :=
    le_trans (by simp) (prod_le_prod' (s := large v) (f := fun _ => 17) (g := id)
      (fun p h => large_ge ho h))
  have hm : (large v).card < 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  let e := (large v).orderEmbOfFin rfl
  have he (i : Fin (large v).card) : basePrime (j+i) ≤ e i := base_le hj hcut i (by omega)
  have hpos : ∀ a : Fin 22, ∀ i : Fin 8, 0 < basePrime (a.val+i.val) := by decide
  refine ⟨hm, ?_, ?_⟩
  · apply le_trans _ (hprod.trans hvn)
    apply Nat.mul_le_mul_left
    unfold divisor baseProd
    rw [← Fin.prod_univ_eq_prod_range]
    conv_rhs => rw [← (large v).map_orderEmbOfFin_univ rfl, prod_map]
    exact prod_le_prod' (fun i _ => he i)
  · unfold sLarge
    change (∑ p ∈ large v, (1 : ℝ) / p) ≤ _
    unfold baseSum
    push_cast
    rw [← Fin.sum_univ_eq_sum_range]
    conv_lhs => rw [← (large v).map_orderEmbOfFin_univ rfl, sum_map]
    apply sum_le_sum
    intro i _
    apply one_div_le_one_div_of_le
    · exact_mod_cast hpos ⟨j,hj⟩ ⟨i.val, by omega⟩
    · exact_mod_cast he i

def lowerWeight (x : ℕ) (S : Finset ℕ) (m : ℕ) (s : ℚ) : ℚ :=
  survival S * (1 - s - 2*s^2) - (3551/1001)*(1+2*m)/((3/5)*x)

theorem weight_ge {v x m : ℕ} {s : ℚ} (hm : (large v).card ≤ m)
    (hs : sLarge v ≤ (s : ℝ)) (hs' : s ≤ 1/2) :
    (lowerWeight x (small v) m s : ℝ) ≤ quadBonfWeight x (3/10) v := by
  have hs₀ : 0 ≤ sLarge v := sum_nonneg (fun _ _ => by positivity)
  have hs₁ : sLarge v ≤ 1/2 := hs.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr hs')
  have hmul := prod_one_sub_inv_nonneg (S := small v) (fun p h =>
    Nat.prime_of_mem_primeFactors (mem_inter.mp h).1)
  have hquad : 1 - (s:ℝ) - 2*(s:ℝ)^2 ≤ 1 - sLarge v - 2*(sLarge v)^2 := by
    nlinarith [sq_le_sq' (by linarith : -(s:ℝ) ≤ sLarge v) hs]
  unfold lowerWeight survival quadBonfWeight alphaQ
  rw [if_pos hs₁]
  push_cast
  apply sub_le_sub (mul_le_mul_of_nonneg_left hquad hmul)
  unfold DQ
  change (3551/1001 : ℝ) * (1+2*((large v).card:ℝ)) / _ ≤ _
  rw [show (2:ℝ)*(3/10) = 3/5 by norm_num]
  gcongr

end Erdos883.AnalyticMid
end P883SectionAnalyticMidCommon

section P883SectionAnalyticMidCount

namespace Erdos883.AnalyticMid
open Finset

def classMultiples (n : ℕ) (S : Finset ℕ) (a : ℕ) :=
  (odds n).filter fun v => small v = S ∧ a ∣ v

private theorem complement_prime {S : Finset ℕ} {p : ℕ} (h : p ∈ Q5 \ S) : p.Prime :=
  (show ∀ p ∈ Q5, Nat.Prime p by decide) p (mem_sdiff.mp h).1

theorem class_injection (n : ℕ) (S : Finset ℕ) {a : ℕ} (ha : 0 < a) :
    (classMultiples n S a).card ≤ coprimeCount (n/a) (insert 2 (Q5 \ S)) := by
  apply card_le_card_of_injOn (fun v => v/a)
  · intro v hv
    obtain ⟨ho, hclass, hd⟩ := mem_filter.mp hv
    obtain ⟨hI, hodd⟩ := mem_filter.mp ho
    obtain ⟨hv₁,hvn⟩ := mem_Icc.mp hI
    have he := Nat.div_mul_cancel hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hv₁ hd) ha,
      Nat.div_le_div_right hvn⟩, ?_⟩
    intro p hp hpd
    have hpv : p ∣ v := he ▸ dvd_mul_of_dvd_left hpd _
    rcases mem_insert.mp hp with rfl | hp
    · obtain ⟨i,rfl⟩ := hodd
      omega
    · apply (mem_sdiff.mp hp).2
      rw [← hclass]
      exact mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨complement_prime hp,hpv,by omega⟩,
        (mem_sdiff.mp hp).1⟩
  · intro u hu v hv he
    exact (Nat.div_mul_cancel (mem_filter.mp hu).2.2).symm.trans
      ((congrArg (· * a) he).trans (Nat.div_mul_cancel (mem_filter.mp hv).2.2))

theorem zero_error (n : ℕ) (S : Finset ℕ) {a : ℕ} (ha : 0 < a) :
    ((classMultiples n S a).card : ℚ) ≤ n / (a : ℚ) := by
  apply (le_div_iff₀ (by exact_mod_cast ha)).mpr
  exact_mod_cast (Nat.mul_le_mul_right a ((class_injection n S ha).trans
    (coprimeCount_le _ _))).trans (Nat.div_mul_le_self n a)

def multipleRate (lo : ℕ) (S : Finset ℕ) (a : ℕ) : ℚ :=
  min (1/a) (survival (Q5 \ S)/(2*a)+(38/5)/lo)

theorem class_bound {n lo a : ℕ} (hl : 0 < lo) (hn : lo ≤ n) (ha : 0 < a) (S : Finset ℕ) :
    ((classMultiples n S a).card : ℚ) ≤ multipleRate lo S a * n := by
  let R := Q5 \ S
  let Y := n/a
  have hr : R ⊆ Q5 := sdiff_subset
  have hs : ∀ p ∈ R, Nat.Prime p := fun _ h => complement_prime h
  have h2 : 2 ∉ R := fun h => (by decide : 2 ∉ Q5) (hr h)
  have he := coprimeCount_insert_add Y 2 R Nat.prime_two hs h2
  have d₁ := (abs_le.mp (subsetQ5_discrepancy hr Y)).2
  have d₂ := (abs_le.mp (subsetQ5_discrepancy hr (Y/2))).1
  have hsurv : (survival R : ℝ) = ∏ p ∈ R, (1-1/(p:ℝ)) := by simp [survival]
  rw [← hsurv] at d₁ d₂
  have hnon := prod_one_sub_inv_nonneg hs
  have hone := prod_one_sub_inv_le_one hs
  rw [← hsurv] at hnon hone
  have hhalf : (Y:ℝ) ≤ 2*((Y/2 : ℕ):ℝ)+1 := by exact_mod_cast (show Y ≤ 2*(Y/2)+1 by omega)
  have he' : (coprimeCount Y (insert 2 R):ℝ) + coprimeCount (Y/2) R = coprimeCount Y R := by
    exact_mod_cast he
  have hi : ((classMultiples n S a).card : ℝ) ≤ coprimeCount Y (insert 2 R) := by
    exact_mod_cast class_injection n S ha
  unfold DQ at d₁ d₂
  have hh : ((classMultiples n S a).card : ℝ) ≤ (Y:ℝ)*(survival R:ℝ)/2+38/5 := by
    nlinarith [mul_le_mul_of_nonneg_right hhalf hnon]
  have hhq : ((classMultiples n S a).card : ℚ) ≤ (Y:ℚ)*survival R/2+38/5 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hh
  have hY : (Y:ℚ) ≤ n/(a:ℚ) := by
    apply (le_div_iff₀ (by exact_mod_cast ha)).mpr
    exact_mod_cast Nat.div_mul_le_self n a
  have hR : 0 ≤ survival R := by exact_mod_cast hnon
  have hL : (0:ℚ) < lo := by exact_mod_cast hl
  have hN : (lo:ℚ) ≤ n := by exact_mod_cast hn
  rw [multipleRate, min_mul_of_nonneg _ _ (Nat.cast_nonneg n)]
  apply le_min
  · simpa [div_eq_mul_inv, mul_comm] using zero_error n S ha
  · change _ ≤ (survival R / (2*a) + (38/5)/lo) * n
    have hfrac : (38/5:ℚ) ≤ (38/5)/lo*n := by
      calc (38/5:ℚ) = (38/5)/(lo:ℚ)*lo := (div_mul_cancel₀ _ hL.ne').symm
           _ ≤ (38/5)/(lo:ℚ)*n := by gcongr
    calc
      _ ≤ (Y:ℚ)*survival R/2+38/5 := hhq
      _ ≤ (n/(a:ℚ))*survival R/2 + ((38/5)/lo)*n := by gcongr
      _ = _ := by ring

end Erdos883.AnalyticMid
end P883SectionAnalyticMidCount

section P883SectionAnalyticMidDivisors

namespace Erdos883.AnalyticMid
open Finset

private theorem divisor_pos {S : Finset ℕ} (hS : S ⊆ Q5) : 0 < divisor S :=
  prod_pos (fun p h => (show ∀ x ∈ Q5, 0 < x by decide) p (hS h))

def maxFactors (hi : ℕ) (S : Finset ℕ) (j : ℕ) :=
  ((range 8).filter fun m => divisor S * baseProd j m ≤ hi).sup id

def cutWeight (lo hi : ℕ) (S : Finset ℕ) (j : ℕ) :=
  let m := maxFactors hi S j
  lowerWeight (lo/2) S m (baseSum j m)

theorem cut_sound {lo hi n v j : ℕ} (hv : v ∈ odds n) (hn : n ≤ hi)
    (hh : hi ≤ 1000000000) (hj : j < 22) (hc : ∀ p ∈ large v, basePrime j ≤ p) :
    (cutWeight lo hi (small v) j : ℝ) ≤ quadBonfWeight (lo/2) (3/10) v := by
  obtain ⟨hl,hd,hs⟩ := shape hv (hn.trans hh) hj hc
  let M := maxFactors hi (small v) j
  have hM : (large v).card ≤ M := le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr hl, hd.trans hn⟩)
  have h8 : M < 8 := Nat.lt_succ_of_le (Finset.sup_le fun m hm =>
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1))
  have hsum : baseSum j (large v).card ≤ baseSum j M :=
    sum_le_sum_of_subset_of_nonneg (range_mono hM) (fun _ _ _ => by positivity)
  have hhalf : ∀ a : Fin 22, ∀ b : Fin 8, baseSum a b ≤ 1/2 := by decide +kernel
  exact weight_ge hM (hs.trans (by exact_mod_cast hsum)) (hhalf ⟨j,hj⟩ ⟨M,h8⟩)

private theorem prefix_mem {j p : ℕ} (hj : j < 22) (hp : p.Prime)
    (hlo : 17 ≤ p) (hhi : p < basePrime j) : ∃ i < j, basePrime i = p := by
  have hmax : ∀ a : Fin 22, basePrime a ≤ 107 := by decide
  have htest : ∀ a : Fin 22, ∀ b : Fin 107, b.val.Prime → 17 ≤ b.val →
      b.val < basePrime a → ∃ i : Fin a.val, basePrime i = b.val := by decide +kernel
  obtain ⟨i,he⟩ := htest ⟨j,hj⟩ ⟨p,hhi.trans_le (hmax ⟨j,hj⟩)⟩ hp hlo hhi
  exact ⟨i.val,i.isLt,he⟩

def hits (v j : ℕ) := (range j).filter fun i => basePrime i ∈ large v

theorem hits_pos {lo hi n v j : ℕ} (hv : v ∈ odds n) (hn : n ≤ hi) (hh : hi ≤ 1000000000)
    (hj : j < 22) {t : ℝ} (hw : quadBonfWeight (lo/2) (3/10) v ≤ t)
    (ht : t < (cutWeight lo hi (small v) j : ℝ)) : 0 < (hits v j).card := by
  by_contra! h
  apply ht.not_ge
  apply (cut_sound hv hn hh hj ?_).trans hw
  intro p hp
  by_contra! hlt
  obtain ⟨i,hi,he⟩ := prefix_mem hj (large_prime hp) (large_ge (mem_filter.mp hv).2 hp) hlt
  have : (hits v j).Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,he ▸ hp⟩⟩
  exact (not_lt_of_ge h) (card_pos.mpr this)

                                                                                           
def moment (r : ℕ) : ℚ := ((1+1/10000000 : ℚ)^r-1)*10000000

def remainder (lo : ℕ) : ℚ := if lo < 50000 then 0 else 1/10000

def prefixRate (lo : ℕ) (S : Finset ℕ) (j : ℕ) : ℚ :=
  (∑ i ∈ range j, multipleRate lo S (divisor S * basePrime i)) + remainder lo / divisor S

theorem prefix_bound {lo n j : ℕ} (hl : 0 < lo) (hn : lo ≤ n) (hj : j < 22)
    {S B : Finset ℕ} (hS : S ⊆ Q5) (hc : ∀ v ∈ B, v ∈ odds n ∧ small v = S)
    (hhit : ∀ v ∈ B, 0 < (hits v j).card) : (B.card : ℚ) ≤ prefixRate lo S j * n := by
  have hd := divisor_pos hS
  have hB : B ⊆ classMultiples n S (divisor S) := by
    intro v hv
    obtain ⟨ho,he⟩ := hc v hv
    exact mem_filter.mpr ⟨ho,he,he ▸ divisor_dvd inter_subset_left⟩
                                                                                        
  let score (v : ℕ) : ℚ := if lo < 50000 then (hits v j).card else moment (hits v j).card
  have htable : ∀ r : Fin 22, 0 < r.val →
      1 ≤ moment r ∧ moment r ≤ r.val + (1/10000:ℚ) := by decide +kernel
  have point v (hv : v ∈ B) :
      1 ≤ score v ∧ score v ≤ (hits v j).card + remainder lo := by
    have hpos := hhit v hv
    have hlt : (hits v j).card < 22 :=
      ((card_filter_le _ _).trans (card_range j).le).trans_lt hj
    by_cases h : lo < 50000
    · simpa [score,remainder,h] using (show (1:ℚ) ≤ (hits v j).card by exact_mod_cast hpos)
    · simpa [score,remainder,h] using htable ⟨_,hlt⟩ hpos
  have hsum : ∑ v ∈ B, (hits v j).card =
      ∑ i ∈ range j, (B.filter fun v => basePrime i ∈ large v).card := by
    simp only [hits, card_eq_sum_ones, sum_filter, sum_comm (s := B) (t := range j)]
  have hterms (i : ℕ) (hi : i ∈ range j) :
      ((B.filter fun v => basePrime i ∈ large v).card : ℚ) ≤
        multipleRate lo S (divisor S * basePrime i) * n := by
    have hip : ∀ a : Fin 22, 0 < basePrime a := by decide
    apply le_trans _ (class_bound hl hn (Nat.mul_pos hd (hip ⟨i,(mem_range.mp hi).trans hj⟩)) S)
    apply Nat.cast_le.mpr <| card_le_card ?_
    intro v hv
    obtain ⟨hv,hp⟩ := mem_filter.mp hv
    obtain ⟨ho,he⟩ := hc v hv
    have hdiv := split_dvd (singleton_subset_iff.mpr hp)
    exact mem_filter.mpr ⟨ho,he,by simpa [he,divisor] using hdiv⟩
  have rem_nonneg : 0 ≤ remainder lo := by unfold remainder; split <;> norm_num
  have hzero := (Nat.cast_le (α := ℚ)).mpr (card_le_card hB) |>.trans (zero_error n S hd)
  calc
    (B.card : ℚ) = ∑ _v ∈ B, (1:ℚ) := by simp
    _ ≤ ∑ v ∈ B, score v := sum_le_sum (fun v hv => (point v hv).1)
    _ ≤ ∑ v ∈ B, ((hits v j).card + remainder lo) := sum_le_sum (fun v hv => (point v hv).2)
    _ = (∑ i ∈ range j, ((B.filter fun v => basePrime i ∈ large v).card : ℚ))
        + B.card * remainder lo := by rw [sum_add_distrib]; simp [← Nat.cast_sum,hsum]
    _ ≤ (∑ i ∈ range j, multipleRate lo S (divisor S * basePrime i)*n) +
        (n/divisor S)*remainder lo := add_le_add (sum_le_sum hterms)
          (mul_le_mul_of_nonneg_right hzero rem_nonneg)
    _ = _ := by rw [← sum_mul]; unfold prefixRate; ring

end Erdos883.AnalyticMid
end P883SectionAnalyticMidDivisors

section P883SectionAnalyticMidGrid

namespace Erdos883.AnalyticMid
open Finset

                                                                                
private def search (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | k+1, a, b =>
    let m := (a+b)/2
    if test m then search test k a m else search test k (m+1) b

private def candidate (lo hi u : ℕ) (S : Finset ℕ) : ℕ :=
  let t := (u : ℚ)/1000
  if survival S ≤ t then 22 else search (fun j => decide (t < cutWeight lo hi S j)) 5 0 22

def rowRate (lo hi u : ℕ) (S : Finset ℕ) : ℚ :=
  let t := (u : ℚ)/1000
  let cap := multipleRate lo S (divisor S)
  let j := candidate lo hi u S
  if j < 22 ∧ t < cutWeight lo hi S j then min cap (prefixRate lo S j) else cap

def totalRate (lo hi u : ℕ) : ℚ := ∑ S ∈ Q5.powerset, rowRate lo hi u S

theorem rate_sound {lo hi n u : ℕ} (hl : 0 < lo) (hln : lo ≤ n) (hnh : n ≤ hi)
    (hh : hi ≤ 1000000000) {t : ℝ} (ht : t ≤ u/1000) :
    (N_A n (quadBonfWeight (lo/2) (3/10)) t : ℝ) ≤ (totalRate lo hi u : ℝ)*n := by
  classical
  let B := (odds n).filter (fun v => quadBonfWeight (lo/2) (3/10) v ≤ t)
  have hr (S : Finset ℕ) (hs : S ∈ Q5.powerset) :
      ((B.filter (fun v => small v = S)).card : ℚ) ≤ rowRate lo hi u S * n := by
    let C := B.filter (fun v => small v = S)
    have hc v (h : v ∈ C) := mem_filter.mp h
    have hS := mem_powerset.mp hs
    have hd : 0 < divisor S := prod_pos (fun p h => (show ∀ x ∈ Q5, 0 < x by decide) p (hS h))
    have hcap : (C.card : ℚ) ≤ multipleRate lo S (divisor S) * n := by
      apply le_trans _ (class_bound hl hln hd S)
      apply Nat.cast_le.mpr <| card_le_card ?_
      intro v hv
      obtain ⟨hb,he⟩ := hc v hv
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1,he,he ▸ divisor_dvd inter_subset_left⟩
    unfold rowRate
    dsimp only
    split
    next h =>
      rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg n)]
      refine le_min hcap (prefix_bound hl hln h.1 hS (fun v hv =>
        ⟨(mem_filter.mp (hc v hv).1).1,(hc v hv).2⟩) ?_)
      intro v hv
      obtain ⟨hb,he⟩ := hc v hv
      obtain ⟨ho,hw⟩ := mem_filter.mp hb
      apply hits_pos ho hnh hh h.1 hw
      rw [he]
      apply ht.trans_lt
      simpa using (Rat.cast_lt (K := ℝ)).mpr h.2
    next => exact hcap
  have he := card_eq_sum_card_fiberwise (s := B) (t := Q5.powerset)
    (f := small) (fun v _ => mem_powerset.mpr (small_sub v))
  have hq : (B.card : ℚ) ≤ totalRate lo hi u * n := by
    rw [he,Nat.cast_sum,totalRate,sum_mul]
    exact sum_le_sum hr
  simpa [B,N_A] using (Rat.cast_le (K := ℝ)).mpr hq

def gridCheck (lo hi : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (900 ≤ a)
  | a, u::us =>
    let z := ((a:ℚ)/1000)^2
    let rate := totalRate lo hi u
    decide (rate ≤ z/2 - 1/lo ∧ rate ≤ 237/1000 + max 0 (z-1/2) - 3/lo) &&
      gridCheck lo hi u us

def blockCheck (lo hi : ℕ) (grid : List ℕ) : Bool :=
  decide (∀ S ∈ Q5.powerset, 3/10 < cutWeight lo hi S 0) && gridCheck lo hi 300 grid

theorem grid_spec {lo hi a : ℕ} {grid : List ℕ} (hg : gridCheck lo hi a grid = true)
    {t : ℝ} (ha : (a:ℝ)/1000 < t) (ht : t ≤ 9/10) :
    ∃ p u : ℕ, (p:ℝ)/1000 < t ∧ t ≤ u/1000 ∧
      (totalRate lo hi u : ℝ) ≤ ((p:ℝ)/1000)^2/2 - 1/lo ∧
      (totalRate lo hi u : ℝ) ≤ 237/1000 + max 0 (((p:ℝ)/1000)^2-1/2) - 3/lo := by
  induction grid generalizing a with
  | nil =>
    have hh : 900 ≤ a := of_decide_eq_true hg
    have hh' : (900 : ℝ) ≤ a := by exact_mod_cast hh
    linarith
  | cons u us ih =>
    obtain ⟨h,hs⟩ := Bool.and_eq_true_iff.mp hg
    by_cases htu : t ≤ u/1000
    · obtain ⟨he,hall⟩ := of_decide_eq_true h
      refine ⟨a,u,ha,htu,?_,?_⟩
      · simpa using (Rat.cast_le (K := ℝ)).mpr he
      · simpa using (Rat.cast_le (K := ℝ)).mpr hall
    · exact ih hs (lt_of_not_ge htu)

end Erdos883.AnalyticMid
end P883SectionAnalyticMidGrid

section P883SectionAnalyticMidChecks

namespace Erdos883.AnalyticMid

private theorem first : blockCheck 5000 10000
    [517,625,655,696,735,779,788,805,829,873,898,900] = true := by decide +kernel

private theorem second : blockCheck 10000 20000 [522,642,713,784,827,892,900] = true := by
  decide +kernel

private theorem third : blockCheck 20000 50000 [526,649,743,805,861,900] = true := by
  decide +kernel

private theorem fourth : blockCheck 50000 200000 [529,652,745,832,900] = true := by
  decide +kernel

private theorem fifth : blockCheck 200000 1000000000
    [513,626,640,660,693,719,767,809,838,882,900] = true := by decide +kernel

theorem blocks {n : ℕ} (h₁ : 5000 ≤ n) (h₂ : n ≤ 1000000000) :
    ∃ lo hi grid, 5000 ≤ lo ∧ lo ≤ n ∧ n ≤ hi ∧ hi ≤ 1000000000 ∧ blockCheck lo hi grid = true := by
  by_cases a : n ≤ 10000
  · exact ⟨_,_,_,by decide,h₁,a,by decide,first⟩
  by_cases b : n ≤ 20000
  · exact ⟨_,_,_,by decide,by omega,b,by decide,second⟩
  by_cases c : n ≤ 50000
  · exact ⟨_,_,_,by decide,by omega,c,by decide,third⟩
  by_cases d : n ≤ 200000
  · exact ⟨_,_,_,by decide,by omega,d,by decide,fourth⟩
  exact ⟨_,_,_,by decide,by omega,h₂,by decide,fifth⟩

end Erdos883.AnalyticMid
end P883SectionAnalyticMidChecks

section P883SectionAnalyticMid

namespace Erdos883
namespace AnalyticMid
open Finset

private theorem pair_bound {n x q : ℕ} (hx : 0 < x) (hxq : x ≤ q)
    (hmin : ∀ v ∈ odds n, 3/10 < quadBonfWeight x (3/10) v) :
    weightPairBound n q (quadBonfWeight x (3/10)) := by
  intro u hu v hv _ t ht htu htv
  have mono (z : ℕ) : quadBonfWeight x (3/10) z ≤ quadBonfWeight q (3/10) z := by
    unfold quadBonfWeight DQ
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
  have h := quad_bonferroni_pair_bound_Q5 (mem_Icc.mp (mem_filter.mp hu).1).1
    (mem_Icc.mp (mem_filter.mp hv).1).1 (hx.trans_le hxq) (by norm_num : (0:ℝ) < 3/10)
    (le_max_right t (3/10)) ((max_le htu (hmin u hu).le).trans (mono u))
    ((max_le htv (hmin v hv).le).trans (mono v))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht (le_max_left t (3/10)) 2) (Nat.cast_nonneg q)) h

private theorem cutoff_bound {d q : ℕ} (hq : 0 < q) (h : 100*d ≤ 81*q) :
    Real.sqrt ((d:ℝ)/q) ≤ 9/10 := by
  apply (Real.sqrt_le_left (by norm_num)).mpr
  apply (div_le_iff₀ (by exact_mod_cast hq)).mpr
  have : (100:ℝ)*d ≤ 81*q := by exact_mod_cast h
  linarith

end AnalyticMid

open Finset AnalyticMid in
theorem erdos_883_part_i_analytic_mid {n : ℕ} (hn1 : 5000 ≤ n) (hn2 : n ≤ 1000000000)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) (hc : threshold n < A.card)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (hkn : k ≤ n/3+1) :
    k ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  obtain ⟨lo,hi,grid,hlo,hln,hnh,hhi,check⟩ := blocks hn1 hn2
  obtain ⟨hm,hgrid⟩ := Bool.and_eq_true_iff.mp check
  let w := quadBonfWeight (lo/2) (3/10)
  let b := 237*n/1000
  have hmin v (hv : v ∈ odds n) : 3/10 < w v := by
    have h := of_decide_eq_true hm (small v) (mem_powerset.mpr (small_sub v))
    have h' : (3:ℝ)/10 < (cutWeight lo hi (small v) 0 : ℝ) := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr h
    exact h'.trans_le (cut_sound hv hnh hhi (by decide)
      (fun p hp => large_ge (mem_filter.mp hv).2 hp))
  have low {t : ℝ} (ht : t ≤ 3/10) : N_A n w t = 0 := by
    apply card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr ?_
    intro v hv
    obtain ⟨ho,hw⟩ := mem_filter.mp hv
    exact (hmin v ho).not_ge (hw.trans ht)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have envelope {t : ℝ} (hl : 3/10 < t) (ht : t ≤ 9/10) :
      (N_A n w t : ℝ) ≤ t^2/2*n-1 ∧
      (N_A n w t : ℝ) ≤ (237/1000+max 0 (t^2-1/2))*n-3 := by
    obtain ⟨p,u,hp,hu,he,ha⟩ := grid_spec hgrid (by norm_num; linarith : (300:ℝ)/1000 < t) ht
    have hcount := rate_sound (by omega : 0 < lo) hln hnh hhi hu
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (p:ℝ)/1000) hp.le 2
    have scale (c : ℝ) (hc : 0 ≤ c) : c ≤ c/(lo:ℝ)*n := by
      calc c = c/(lo:ℝ)*lo := (div_mul_cancel₀ _ (by positivity)).symm
           _ ≤ c/(lo:ℝ)*n := by gcongr
    constructor
    · apply hcount.trans
      have h := mul_le_mul_of_nonneg_right he hnR.le
      rw [sub_mul] at h
      exact h.trans (sub_le_sub (by gcongr) (scale 1 (by norm_num)))
    · apply hcount.trans
      have h := mul_le_mul_of_nonneg_right ha hnR.le
      rw [sub_mul] at h
      exact h.trans (sub_le_sub (by gcongr) (scale 3 (by norm_num)))
  have evenCount (y : ℕ) (hy : y < b+n/6) : Ntilde n w y ≤ y-1 := by
    let q := n/2
    let t := Real.sqrt ((y:ℝ)/q)
    change N_A n w t ≤ y-1
    by_cases h : t ≤ 3/10
    · rw [low h]; omega
    have hq : 0 < q := by dsimp [q]; omega
    have ht : t ≤ 9/10 := cutoff_bound hq (by dsimp [b] at hy; dsimp [q]; omega)
    have he := (envelope (lt_of_not_ge h) ht).1
    have hid : t^2*(q:ℝ) = y := by
      rw [show t^2 = (y:ℝ)/q from Real.sq_sqrt (by positivity), div_mul_cancel₀]
      exact_mod_cast hq.ne'
    have hN : (n:ℝ) ≤ 2*q+1 := by exact_mod_cast (show n ≤ 2*q+1 by dsimp [q]; omega)
    have hs := mul_le_mul_of_nonneg_left hN (sq_nonneg t)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
    have : (N_A n w t : ℝ) < y := by nlinarith
    exact Nat.le_pred_of_lt (by exact_mod_cast this)
  have allCount (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ n/6) :
      N_A n w (allThreshold n (n/6) j) ≤ b+(j-2) := by
    let d := n-threshold n+n/6+j-1
    let t := Real.sqrt ((d:ℝ)/n)
    change N_A n w t ≤ _
    by_cases h : t ≤ 3/10
    · rw [low h]; omega
    have hd : 2*d ≤ n+2*j := by dsimp [d,threshold]; omega
    have ht : t ≤ 9/10 := cutoff_bound (by omega) (by omega)
    have ha := (envelope (lt_of_not_ge h) ht).2
    have hid : t^2*(n:ℝ) = d := by
      rw [show t^2 = (d:ℝ)/n from Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hnR.ne']
    have hd' : (2:ℝ)*d ≤ n+2*j := by exact_mod_cast hd
    have hmax : max 0 (t^2-1/2)*(n:ℝ) ≤ j := by
      rw [max_mul_of_nonneg _ _ hnR.le]
      exact max_le (by simp) (by linarith)
    have hb : (237:ℝ)*n < 1000*(b+1) := by
      exact_mod_cast (show 237*n < 1000*(b+1) by dsimp [b]; omega)
    have : (N_A n w t : ℝ)+2 ≤ b+j := by linarith
    have : N_A n w t + 2 ≤ b+j := by exact_mod_cast this
    omega
  have hz : Ntilde n w 0 = 0 := by have := evenCount 0 (by omega); omega
  apply odd_cycle_of_G_GA_overlap (by omega) w w
    (pair_bound (by omega) (by omega) hmin) (pair_bound (by omega) (by omega) hmin) hz _
    hA hc hk_odd hk3 hkn
  have hb : b_A n w ≤ b := by
    apply max_le (by simpa using allCount 1 (by omega) (by omega))
    apply Finset.sup_le
    intro j hj
    obtain ⟨hj,hjm⟩ := mem_Icc.mp hj
    have := allCount j (by omega) hjm
    omega
  have hy : ((b+n/6 : ℕ) : ℕ∞) ≤ y1 n w := by
    simp only [y1,hz,lt_self_iff_false,if_false]
    apply le_sInf
    rintro _ ⟨y,⟨hy₁,hy₂⟩,rfl⟩
    apply Nat.cast_le.mpr
    by_contra! h
    have := evenCount y h
    omega
  cases he : y1 n w using ENat.recTopCoe with
  | top => simp
  | coe z =>
    rw [he] at hy
    rw [← ENat.natCast_sub]
    have : b+n/6 ≤ z := by exact_mod_cast hy
    exact_mod_cast (show b_A n w ≤ z-n/6 by omega)

end Erdos883
end P883SectionAnalyticMid

section P883SectionAnalyticTailWeights

                                                                          
                                                 

namespace Erdos883.AnalyticTail
open Finset

private def firstEight : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23}

                                                                        
                                        
private theorem compare_product {v : ℕ} (ho : Odd v) (f : ℕ → ℝ)
    (hpos : ∀ p, 2 ≤ p → 0 ≤ f p)
    (hsmall : ∀ p ∈ firstEight, f p ≤ 1) (hlarge : ∀ p, 29 ≤ p → 1 ≤ f p) :
    ∏ p ∈ firstEight, f p ≤ ∏ p ∈ v.primeFactors, f p := by
  have hb : ∀ p ∈ firstEight, 2 ≤ p := by decide
  have hlist : ∀ i : Fin 29, i.val.Prime → i.val ≠ 2 → i.val ∈ firstEight := by decide
  calc
    _ ≤ ∏ p ∈ firstEight ∩ v.primeFactors, f p :=
        prod_le_prod_of_subset_of_le_one₀ inter_subset_left
          (fun p hp => hpos p (hb p hp))
          (fun p hp _ => hsmall p hp)
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_one_le₀ inter_subset_right
      · intro p hp
        exact hpos p (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).2).two_le
      · intro p hp hi
        apply hlarge
        by_contra! h
        have hne : p ≠ 2 := by
          rintro rfl
          exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        exact hi (mem_inter.mpr ⟨hlist ⟨p,h⟩ (Nat.prime_of_mem_primeFactors hp) hne,hp⟩)

private theorem primorial_bounds {v : ℕ} (hv : 0 < v) (ho : Odd v) :
    111546435 / (29:ℝ)^8 ≤ v / (29:ℝ)^v.primeFactors.card ∧
    (36495360 / 111546435 : ℝ) / (28/29:ℝ)^8 ≤ rho v / (28/29:ℝ)^v.primeFactors.card := by
  have hsmall : ∀ p ∈ firstEight, 2 ≤ p ∧ p ≤ 29 := by decide
  have h := compare_product ho (fun p => (p:ℝ)/29) (by intros; positivity)
    (fun p hp => (div_le_one (by norm_num)).mpr (by exact_mod_cast (hsmall p hp).2))
    (fun p hp => (one_le_div (by norm_num)).mpr (by exact_mod_cast hp))
  have h' := compare_product ho (fun p => (1-1/(p:ℝ))/(28/29))
    (by intro p hp; have : (2:ℝ) ≤ p := by exact_mod_cast hp
        exact div_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))) (by norm_num))
    (by intro p hp
        obtain ⟨a,b⟩ := hsmall p hp
        have ha : (2:ℝ) ≤ p := by exact_mod_cast a
        have hb : (p:ℝ) ≤ 29 := by exact_mod_cast b
        rw [div_le_iff₀ (by norm_num)]
        linarith [(le_div_iff₀ (by linarith : 0 < (p:ℝ))).mpr
          (show (1/29:ℝ)*p ≤ 1 by linarith)])
    (by intro p hp
        have ha : (29:ℝ) ≤ p := by exact_mod_cast hp
        rw [le_div_iff₀ (by norm_num)]
        linarith [(div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr
          (show (1:ℝ) ≤ 1/29*p by linarith)])
  have prod_le : (∏ p ∈ v.primeFactors, (p:ℝ)) ≤ v := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v)
  simp only [prod_div_distrib, prod_const] at h h'
  rw [← rho_eq_prod hv] at h'
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right prod_le (by positivity))
    norm_num [firstEight] at h ⊢
    exact h
  · norm_num [firstEight, div_pow] at h' ⊢
    exact h'

theorem weight_bounds {n v : ℕ} (hn : 1000000000 ≤ n) (hv : v ∈ odds n) :
    971/1000 * rho v ≤ wt (n/2) v ∧
    rho v - 91/10000 ≤ wt (n/2) v ∧ rho v - 65/10000 ≤ wt n v := by
  obtain ⟨hi,ho⟩ := mem_filter.mp hv
  obtain ⟨hv₀,hvn⟩ := mem_Icc.mp hi
  obtain ⟨hprod,hrho⟩ := primorial_bounds hv₀ ho
  let k := v.primeFactors.card
  let z := Real.sqrt (2*((n/2:ℕ):ℝ))
  have hq : 999999999 ≤ 2*(n/2) := by omega
  have hz : (31500:ℝ) ≤ z := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    exact le_trans (by norm_num : (31500:ℝ)^2 ≤ 999999999) (by exact_mod_cast hq)
  have hmain : (2:ℝ)^k ≤ 91/10000*z ∧ (2:ℝ)^k ≤ 29/1000*rho v*z := by
    by_cases hk : k ≤ 8
    · have hpow : (2:ℝ)^k ≤ 256 := by
        calc
          (2:ℝ)^k ≤ (2:ℝ)^8 := pow_le_pow_right₀ (by norm_num) hk
          _ = 256 := by norm_num
      have hbase := (le_div_iff₀ (by positivity)).mp hrho
      have hscale := pow_le_pow_of_le_one (by norm_num : 0 ≤ (28/29:ℝ)) (by norm_num) hk
      change _ ≤ (28/29:ℝ)^k at hscale
      change _ * (28/29:ℝ)^k ≤ rho v at hbase
      have hr : 32/100 ≤ rho v := by norm_num at hbase hscale; linarith
      constructor
      · linarith
      · nlinarith [mul_le_mul hr hz (by norm_num) (rho_pos hv₀).le]
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 9 ≤ k by omega)
      change _ ≤ (v:ℝ) / 29^k at hprod
      change _ ≤ rho v / (28/29)^k at hrho
      rw [hj,pow_add] at hprod hrho ⊢
      have hp := (le_div_iff₀ (by positivity)).mp hprod
      have hr := (le_div_iff₀ (by positivity)).mp hrho
      norm_num1 at hp hr
      have hcmp : 999 * v ≤ 1000 * (2 * (n/2)) := by omega
      have hcmpR : 999*(v:ℝ) ≤ 1000*(2*((n/2:ℕ):ℝ)) := by exact_mod_cast hcmp
      have hl : 56600*(3:ℝ)^j ≤ z := by
        apply (Real.le_sqrt (by positivity) (by positivity)).mpr
        rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul]
        have h9 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3^2) (by norm_num : (3:ℝ)^2 ≤ 29) j
        norm_num1 at h9 ⊢
        linarith only [hp,hcmpR,h9,pow_nonneg (by norm_num : (0:ℝ) ≤ 29) j]
      have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) j
      have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 28/29*3) j
      rw [mul_pow] at h3
      have hm := mul_le_mul hr hl (by positivity) (rho_pos hv₀).le
      constructor <;> nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j]
  have hfull : 7/5*z ≤ Real.sqrt (2*(n:ℝ)) := by
    have hhalf : 2 * (n/2) ≤ n := by omega
    have hhalfR : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast hhalf
    apply (Real.le_sqrt (by dsimp [z]; positivity) (by positivity)).mpr
    dsimp [z]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  have hz' : 0 < z := by linarith
  obtain ⟨ha,hm⟩ := hmain
  have ha' := (div_le_iff₀ hz').mpr ha
  have hm' := (div_le_iff₀ hz').mpr hm
  have hf := (div_le_iff₀ (show 0 < Real.sqrt (2*(n:ℝ)) by linarith)).mpr
    (show (2:ℝ)^k ≤ 65/10000*Real.sqrt (2*(n:ℝ)) by linarith)
  change _ ≤ rho v - (2:ℝ)^k/z ∧ _ ≤ rho v - (2:ℝ)^k/z ∧ _ ≤ rho v - _ / _
  exact ⟨by linarith, by linarith, by linarith⟩

theorem pair_bound {n x : ℕ} (hx : 0 < x) : weightPairBound n x (wt x) := by
  intro u hu v hv huv t ht htu htv
  have h := adjusted_product_bound (mem_Icc.mp (mem_filter.mp hu).1).1
    (mem_Icc.mp (mem_filter.mp hv).1).1 huv hx (ht.trans htu) (ht.trans htv)
  calc
    (x:ℝ)*t^2 = (x:ℝ)*(t*t) := by ring
    _ ≤ (x:ℝ)*(wt x u*wt x v) := mul_le_mul_of_nonneg_left (mul_le_mul htu htv ht (ht.trans htu)) (by positivity)
    _ < _ := by simpa [mul_assoc, pairPool] using h

end Erdos883.AnalyticTail
end P883SectionAnalyticTailWeights

section P883SectionAnalyticTailMoment

                                                                            
                                                                                    

namespace Erdos883.AnalyticTail
open Finset

def primesFrom (a n : ℕ) := (Icc a n).filter Nat.Prime

noncomputable def gain (s p : ℕ) : ℝ := ((p:ℝ)/(p-1))^s - 1

theorem gain_nonneg (s : ℕ) {p : ℕ} (hp : 2 ≤ p) : 0 ≤ gain s p := by
  have : (2:ℝ) ≤ p := by exact_mod_cast hp
  exact sub_nonneg.mpr (one_le_pow₀ ((le_div_iff₀ (by linarith)).mpr (by linarith)))

def divisor (T : Finset ℕ) := ∏ p ∈ T, p

theorem divisor_count {n : ℕ} {V : Finset ℕ} (hV : V ⊆ Icc 1 n) (d : ℕ) :
    (((V.filter (d ∣ ·)).card : ℕ) : ℝ) ≤ n / (d:ℝ) := by
  refine le_trans ?_ Nat.cast_div_le
  apply Nat.cast_le.mpr
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  apply card_le_card
  intro v hv
  obtain ⟨hi,hd⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨mem_Ioc.mpr (mem_Icc.mp (hV hi)),hd⟩

theorem expand_moment (V P : Finset ℕ) (g : ℕ → ℝ) :
    ∑ v ∈ V, ∏ p ∈ P ∩ v.primeFactors, (1 + g p) =
      ∑ T ∈ P.powerset, (∏ p ∈ T, g p) * ((V.filter (T ⊆ ·.primeFactors)).card : ℝ) := by
  classical
  have h (v : ℕ) : (P ∩ v.primeFactors).powerset =
      P.powerset.filter (· ⊆ v.primeFactors) := by
    ext T
    simp [subset_inter_iff]
  simp_rw [prod_one_add,h,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  rw [← sum_filter]
  simp [mul_comm]

theorem coarse_moment {n : ℕ} {V : Finset ℕ} (hV : V ⊆ Icc 1 n)
    {P : Finset ℕ} (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p) :
    ∑ v ∈ V, ∏ p ∈ P ∩ v.primeFactors, (1 + g p) ≤
      n * ∏ p ∈ P, (1 + g p / p) := by
  rw [expand_moment,prod_one_add,mul_sum]
  apply sum_le_sum
  intro T hT
  have hsub := mem_powerset.mp hT
  have hs : V.filter (T ⊆ ·.primeFactors) ⊆ V.filter (divisor T ∣ ·) := by
    intro v hv
    obtain ⟨hi,hp⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hi,(prod_dvd_prod_of_subset _ _ id hp).trans (Nat.prod_primeFactors_dvd _)⟩
  have hcount := (Nat.cast_le (α := ℝ)).mpr (card_le_card hs) |>.trans (divisor_count hV _)
  have hmul := mul_le_mul_of_nonneg_left hcount (prod_nonneg fun p hp => hg p (hsub hp))
  rw [prod_div_distrib,← Nat.cast_prod]
  simpa [divisor,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using hmul

private theorem odds_factors {n v : ℕ} (hv : v ∈ odds n) :
    v.primeFactors ⊆ primesFrom 3 n := by
  obtain ⟨hi,ho⟩ := mem_filter.mp hv
  intro p hp
  obtain ⟨hprime,hd,hv0⟩ := Nat.mem_primeFactors.mp hp
  have h2 : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hprime.two_le; omega,
    (Nat.le_of_dvd (by omega) hd).trans (mem_Icc.mp hi).2⟩,hprime⟩

theorem inverse_factors {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (s : ℕ) :
    (∏ p ∈ S, (1-1/(p:ℝ)))⁻¹ ^ s = ∏ p ∈ S, (1 + gain s p) := by
  rw [← prod_inv_distrib,← prod_pow]
  apply prod_congr rfl
  intro p hp
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (hs p hp).pos
  have he : (1 - 1/(p:ℝ))⁻¹ = (p:ℝ)/(p-1) := by
    rw [show 1 - 1/(p:ℝ) = (p-1)/p by field_simp, inv_div]
  rw [he,gain]
  ring

theorem rankin_four {n : ℕ} (t : ℝ) :
    (N_A n rho t : ℝ) ≤ t^4 * (n * ∏ p ∈ primesFrom 3 n, (1 + gain 4 p / p)) := by
  classical
  let V := (odds n).filter (rho · ≤ t)
  have hV : V ⊆ Icc 1 n := (filter_subset _ _).trans (filter_subset _ _)
  have hm := coarse_moment hV (P := primesFrom 3 n) (gain 4)
    (fun p hp => gain_nonneg _ (mem_filter.mp hp).2.two_le)
  calc
    _ = ∑ _v ∈ V, (1:ℝ) := by simp [V,N_A]
    _ ≤ ∑ v ∈ V, t^4 * ∏ p ∈ primesFrom 3 n ∩ v.primeFactors, (1 + gain 4 p) := by
      apply sum_le_sum
      intro v hv
      have h₀ := (mem_Icc.mp (hV hv)).1
      rw [inter_eq_right.mpr (odds_factors (mem_filter.mp hv).1),
        ← inverse_factors (fun _ hp => Nat.prime_of_mem_primeFactors hp),← rho_eq_prod h₀,← mul_pow]
      apply one_le_pow₀
      rw [← div_eq_mul_inv,le_div_iff₀ (rho_pos h₀),one_mul]
      exact (mem_filter.mp hv).2
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hm (by positivity)

end Erdos883.AnalyticTail
end P883SectionAnalyticTailMoment

section P883SectionAnalyticTailEuler

                                                                                
                                                                               

namespace Erdos883.AnalyticTail
open Finset

private def num (s p : ℕ) := (p-1)^(s+1) + p^s
private def den (s p : ℕ) := p*(p-1)^s

private theorem euler_head {s a b L K : ℕ} (hK : 0 < K)
    (h : K * ∏ p ∈ primesFrom a b, num s p ≤ L * ∏ p ∈ primesFrom a b, den s p) :
    ∏ p ∈ primesFrom a b, (1 + gain s p / p) ≤ (L:ℝ)/K := by
  have hp p (hi : p ∈ primesFrom a b) : 1 < p := (mem_filter.mp hi).2.one_lt
  have e p (hi : p ∈ primesFrom a b) : 1 + gain s p / p = (num s p : ℝ) / den s p := by
    have h₁ : (1:ℝ) < p := by exact_mod_cast hp p hi
    have h₂ : (p:ℝ)-1 ≠ 0 := by linarith
    simp only [num,den,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_sub (hp p hi).le,
      Nat.cast_one,gain,div_pow,pow_succ]
    field_simp
    ring
  have hpos : 0 < ∏ p ∈ primesFrom a b, (den s p : ℝ) := by
    apply prod_pos
    intro p hi
    have := hp p hi
    exact_mod_cast (Nat.mul_pos (by omega) (pow_pos (show 0 < p-1 by omega) s) : 0 < den s p)
  rw [prod_congr rfl e,prod_div_distrib,div_le_div_iff₀ hpos (Nat.cast_pos.mpr hK)]
  rw [← Nat.cast_prod,← Nat.cast_prod]
  exact_mod_cast (by simpa only [mul_comm] using h : (∏ p ∈ primesFrom a b, num s p)*K ≤ _)

private theorem gain_bound {p s C : ℕ} (hp : 2 ≤ p) (hC : s*p+C*s ≤ C*p) :
    gain s p / p ≤ C * (1/(p:ℝ)^2) := by
  have hp₁ : (1:ℝ) < p := by exact_mod_cast hp
  have hp₀ : (0:ℝ) < p := by linarith
  have hCr : (s:ℝ)*p+C*s ≤ C*p := by exact_mod_cast hC
  have hinv : (1:ℝ)/p ≤ 1 := (div_le_one hp₀).mpr hp₁.le
  have hbern := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -(1/(p:ℝ))) s
  have he : (p:ℝ)/(p-1) = (1 + -(1/(p:ℝ)))⁻¹ := by
    rw [← sub_eq_add_neg,show 1-1/(p:ℝ) = (p-1)/p by field_simp,inv_div]
  have hmul := mul_le_mul_of_nonneg_left hbern
    (show (0:ℝ) ≤ 1+C/(p:ℝ) by positivity)
  have hnum : 1 ≤ (1+C/(p:ℝ))*(1+(s:ℝ)* -(1/(p:ℝ))) := by
    field_simp
    nlinarith
  have hbase : 0 < (1:ℝ) + -(1/(p:ℝ)) := by
    have := (div_lt_one hp₀).mpr hp₁; linarith
  have hu := (div_le_iff₀ (pow_pos hbase s)).mpr (hnum.trans hmul)
  unfold gain
  rw [he,inv_pow,← one_div]
  calc
    _ ≤ ((C:ℝ)/p)/p := div_le_div_of_nonneg_right (by linarith) hp₀.le
    _ = _ := by ring

private theorem euler_bound {s a M n C : ℕ} (hM : 2 ≤ M) (hMn : M ≤ n)
    (hC : ∀ p ≥ M, s*p+C*s ≤ C*p) (hCM : (C:ℝ) / (M-1:ℕ) < 1)
    {L : ℝ} (hhead : ∏ p ∈ primesFrom a (M-1), (1 + gain s p/p) ≤ L) :
    ∏ p ∈ primesFrom a n, (1 + gain s p / p) ≤ L * (1/(1-(C:ℝ)/(M-1:ℕ))) := by
  let P := primesFrom a n
  let H := primesFrom a (M-1)
  have hHP : H ⊆ P := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,hp⟩
  have htail : P \ H ⊆ Icc M n := by
    intro p hp
    obtain ⟨h,hh⟩ := mem_sdiff.mp hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    apply mem_Icc.mpr
    refine ⟨?_,hb⟩
    by_contra! h
    exact hh (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,hp'⟩)
  let g p := gain s p / (p:ℝ)
  have hg p (hp : p ∈ P) : 0 ≤ g p := div_nonneg
    (gain_nonneg _ (mem_filter.mp hp).2.two_le) (by positivity)
  have hsum : ∑ p ∈ P \ H, g p ≤ (C:ℝ)/(M-1:ℕ) := calc
    _ ≤ ∑ p ∈ P \ H, (C:ℝ)*(1/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p hp
      have hm := (mem_Icc.mp (htail hp)).1
      exact gain_bound (hM.trans hm) (hC p hm)
    _ ≤ ∑ p ∈ Icc M n, (C:ℝ)*(1/(p:ℝ)^2) :=
      sum_le_sum_of_subset_of_nonneg htail (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_inv]
      simpa only [one_div] using mul_le_mul_of_nonneg_left (sum_inv_sq_le (b := n) hM) (Nat.cast_nonneg (α := ℝ) C)
  have hprod : ∏ p ∈ P \ H, (1+g p) ≤ Real.exp ((C:ℝ)/(M-1:ℕ)) := calc
    _ ≤ ∏ p ∈ P \ H, Real.exp (g p) := Finset.prod_le_prod₀
      (fun p hp => by have := hg p (mem_sdiff.mp hp).1; linarith)
      (fun p _ => by linarith [Real.add_one_le_exp (g p)])
    _ ≤ _ := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr hsum
  change ∏ p ∈ P, (1+g p) ≤ _
  rw [← prod_sdiff hHP,mul_comm]
  apply mul_le_mul hhead (hprod.trans (Real.exp_bound_div_one_sub_of_interval (by positivity) hCM))
    (prod_nonneg fun p hp => by have := hg p (mem_sdiff.mp hp).1; linarith)
  exact (prod_nonneg fun p hp => by have := hg p (hHP hp); change 0 ≤ 1+g p; linarith).trans hhead

private def smallPrime (p : ℕ) :=
  decide (2 ≤ p) && (List.range 30).all (fun i => p % (i+2) != 0 || p == i+2)

private theorem smallPrime_spec {p : ℕ} (hp : p < 1000) : smallPrime p ↔ p.Prime := by
  simp only [smallPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · rintro ⟨hp₂,h⟩
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega) hn
    have hl := Nat.minFac_prime (by omega : p ≠ 1) |>.two_le
    have hu : p.minFac < 32 := by nlinarith
    have hd := h (p.minFac-2) (by omega)
    rw [Nat.sub_add_cancel hl] at hd
    exact hn ((Nat.prime_def_minFac).mpr ⟨hp₂,(hd.resolve_left
      (not_not_intro (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _)))).symm⟩)
  · intro h
    refine ⟨h.two_le, fun i _ => ?_⟩
    by_cases hd : p % (i+2) = 0
    · exact Or.inr (((Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hd)).resolve_left (by omega)).symm
    · exact Or.inl hd

private theorem head_set {a b : ℕ} (hb : b < 1000) :
    primesFrom a b = (Icc a b).filter (smallPrime ·) := by
  ext p
  simp only [primesFrom,mem_filter]
  exact and_congr_right (fun h => (smallPrime_spec ((mem_Icc.mp h).2.trans_lt hb)).symm)

set_option maxRecDepth 8192 in
private theorem head4 : 10 * ∏ p ∈ primesFrom 3 99, num 4 p ≤
    39 * ∏ p ∈ primesFrom 3 99, den 4 p := by
  rw [head_set (by decide : 99 < 1000)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem head36 : 100 * ∏ p ∈ primesFrom 17 999, num 36 p ≤
    356 * ∏ p ∈ primesFrom 17 999, den 36 p := by
  rw [head_set (by decide : 999 < 1000)]
  decide +kernel

theorem euler_four {n : ℕ} (hn : 100 ≤ n) :
    ∏ p ∈ primesFrom 3 n, (1 + gain 4 p / p) ≤ 42/10 :=
  (euler_bound (M := 100) (C := 5) (by decide) hn (by omega) (by norm_num)
    (euler_head (by decide) head4)).trans (by norm_num)

theorem euler_thirtysix {n : ℕ} (hn : 1000 ≤ n) :
    ∏ p ∈ primesFrom 17 n, (1 + gain 36 p / p) ≤ 371/100 :=
  (euler_bound (s := 36) (a := 17) (M := 1000) (C := 38) (by decide) hn (by omega) (by norm_num)
    (euler_head (s := 36) (a := 17) (b := 999) (L := 356) (K := 100) (by decide) head36)).trans (by norm_num)

end Erdos883.AnalyticTail
end P883SectionAnalyticTailEuler

section P883SectionAnalyticTailClasses

                                                                         
                                                                            
                                                                        

namespace Erdos883.AnalyticTail
open Finset

def pattern (v : ℕ) := Q5 ∩ v.primeFactors
def tot (S : Finset ℕ) := ∏ p ∈ S, (p-1)
def fraction (S : Finset ℕ) : ℚ := (tot S : ℚ) / divisor S
def density (S : Finset ℕ) : ℚ := fraction (Q5 \ S) / (2 * divisor S)

theorem qprime : ∀ p ∈ Q5, p.Prime := by decide

private theorem dpos {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) : 0 < divisor S :=
  prod_pos fun p hp => (hs p hp).pos

theorem fraction_eq {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    (fraction S : ℝ) = ∏ p ∈ S, (1-1/(p:ℝ)) := by
  unfold fraction
  push_cast
  simp only [tot,divisor,Nat.cast_prod,← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hs p hp).one_lt.le,Nat.cast_one]
  field_simp [(Nat.cast_ne_zero.mpr (hs p hp).ne_zero : (p:ℝ) ≠ 0)]

private theorem pattern_dvd {S T : Finset ℕ} {n v : ℕ} (he : pattern v = S)
    (hT : T ⊆ primesFrom 17 n) (hvT : T ⊆ v.primeFactors) :
    divisor S * divisor T ∣ v := by
  have hdis : Disjoint S T := by
    rw [disjoint_left]
    intro p hp ht
    have hq : p ∈ Q5 := (mem_inter.mp (he ▸ hp : p ∈ pattern v)).1
    have h₁ : ∀ q ∈ Q5, q < 17 := by decide
    have h₂ := (mem_Icc.mp (mem_filter.mp (hT ht)).1).1
    exact (h₁ p hq).not_ge h₂
  have hu : S ∪ T ⊆ v.primeFactors := union_subset
    (he ▸ (inter_subset_right : pattern v ⊆ v.primeFactors)) hvT
  unfold divisor
  rw [← prod_union hdis]
  exact (prod_dvd_prod_of_subset _ _ id hu).trans (Nat.prod_primeFactors_dvd _)

private theorem odd_class_count {n D : ℕ} (hd : 0 < D) {V S : Finset ℕ}
    (hV : V ⊆ odds n) (he : ∀ v ∈ V, pattern v = S) (hD : ∀ v ∈ V, D ∣ v) :
    (V.card : ℝ) ≤ (fraction (Q5 \ S):ℝ) * (n:ℝ) / (2 * D) + 9 := by
  let R := Q5 \ S
  let x := n / D
  have hR : R ⊆ Q5 := sdiff_subset
  have hpr p (hp : p ∈ R) := qprime p (hR hp)
  have htwo : 2 ∉ R := fun h => (by decide : 2 ∉ Q5) (hR h)
  have hc : V.card ≤ coprimeCount x (insert 2 R) := by
    apply card_le_card_of_injOn (fun v => v/D)
    · intro v hv
      obtain ⟨hi,ho⟩ := mem_filter.mp (hV hv)
      obtain ⟨hv₀,hvn⟩ := mem_Icc.mp hi
      have hmul := Nat.div_mul_cancel (hD v hv)
      have hvd : 1 ≤ v/D := Nat.div_pos (Nat.le_of_dvd hv₀ (hD v hv)) hd
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hvd,Nat.div_le_div_right hvn⟩,?_⟩
      intro p hp hpd
      have hpv : p ∣ v := hmul ▸ dvd_mul_of_dvd_left hpd D
      rcases mem_insert.mp hp with rfl | hr
      · exact ho.not_two_dvd_nat hpv
      · have hnot := (mem_sdiff.mp hr).2
        apply hnot
        rw [← he v hv]
        exact mem_inter.mpr ⟨hR hr,Nat.mem_primeFactors.mpr ⟨hpr _ hr,hpv,by omega⟩⟩
    · intro a ha b hb hab
      exact (Nat.div_mul_cancel (hD a ha)).symm.trans
        ((congrArg (· * D) hab).trans (Nat.div_mul_cancel (hD b hb)))
  have hsum : (coprimeCount x (insert 2 R):ℝ) + coprimeCount (x/2) R = coprimeCount x R := by
    exact_mod_cast coprimeCount_insert_add x 2 R Nat.prime_two hpr htwo
  have h₁ := (abs_le.mp (subsetQ5_discrepancy hR x)).2
  have h₂ := (abs_le.mp (subsetQ5_discrepancy hR (x/2))).1
  let f : ℝ := fraction R
  have hfrac : f = ∏ p ∈ R, (1-1/(p:ℝ)) := fraction_eq hpr
  rw [← hfrac] at h₁ h₂
  have hf : 0 ≤ f := hfrac ▸ prod_one_sub_inv_nonneg hpr
  have hf₁ : f ≤ 1 := hfrac ▸ prod_one_sub_inv_le_one hpr
  have hround : (x:ℝ) ≤ 2*((x/2:ℕ):ℝ)+1 := by exact_mod_cast (show x ≤ 2*(x/2)+1 by omega)
  have hx : (x:ℝ) ≤ n/(D:ℝ) := Nat.cast_div_le
  change _ ≤ f * n / (2*D) + 9
  rw [show f * n / (2*(D:ℝ)) = f * (n/D)/2 by ring]
  unfold DQ at h₁ h₂
  nlinarith only [h₁,h₂,hsum,Nat.cast_le (α := ℝ) |>.mpr hc,
    mul_le_mul_of_nonneg_right hround hf,mul_le_mul_of_nonneg_right hx hf,hf₁]

private def fiber (V : Finset ℕ) (T : Finset ℕ) := V.filter (T ⊆ ·.primeFactors)

theorem class_moment {n : ℕ} (hn : 1000000000 ≤ n) {S V : Finset ℕ} (hS : S ⊆ Q5)
    (hV : V ⊆ odds n) (he : ∀ v ∈ V, pattern v = S) :
    ∑ v ∈ V, ∏ p ∈ primesFrom 17 n ∩ v.primeFactors, (1 + gain 36 p) ≤
      n * ((147/100:ℝ)*density S + (225/100)/(divisor S:ℝ) + 81/1000000000) := by
  let P := primesFrom 17 n
  let G : Finset (Finset ℕ) := {∅,{17}}
  have h17 : 17 ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,by decide⟩
  have hG : G ⊆ P.powerset := by
    intro T ht
    rcases mem_insert.mp ht with rfl | h
    · exact mem_powerset.mpr (empty_subset _)
    · rw [mem_singleton.mp h]
      exact mem_powerset.mpr (singleton_subset_iff.mpr h17)
  let g := gain 36
  let w (T : Finset ℕ) := ∏ p ∈ T, g p
  let u (T : Finset ℕ) := ∏ p ∈ T, (g p / p)
  have hw {T} (hT : T ⊆ P) : 0 ≤ w T := prod_nonneg fun p hp =>
    gain_nonneg _ (mem_filter.mp (hT hp)).2.two_le
  have hu T : u T = w T / divisor T := by simp [u,w,divisor,prod_div_distrib]
  have hf {T} (hT : T ⊆ P) (v) (hv : v ∈ fiber V T) : divisor S * divisor T ∣ v :=
    pattern_dvd (he v (mem_filter.mp hv).1) hT (mem_filter.mp hv).2
  have hdS := dpos (fun p hp => qprime p (hS hp))
  have hd : (0:ℝ) < divisor S := by exact_mod_cast hdS
  have hc {T} (hT : T ⊆ P) : w T * ((fiber V T).card : ℝ) ≤ n / (divisor S:ℝ) * u T := by
    have hsub : fiber V T ⊆ (odds n).filter (divisor S * divisor T ∣ ·) := fun v hv =>
      mem_filter.mpr ⟨hV (mem_filter.mp hv).1,hf hT v hv⟩
    have h := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub) |>.trans
      (divisor_count (n := n) (filter_subset _ _) _)
    rw [Nat.cast_mul] at h
    rw [hu]
    simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left h (hw hT)
  have hr {T} (hT : T ⊆ P) :
      ((fiber V T).card : ℝ) ≤ n / (divisor T:ℝ) * density S + 9 := by
    have hdT := dpos (fun p hp => (mem_filter.mp (hT hp)).2)
    have h := odd_class_count (hd := Nat.mul_pos hdS hdT)
      ((filter_subset _ V).trans hV) (fun v hv => he v (mem_filter.mp hv).1) (hf hT)
    simpa [fiber,density,Rat.cast_div,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h
  have hr₀ := hr (empty_subset P)
  have hr₁ := hr (singleton_subset_iff.mpr h17)
  simp only [divisor,prod_empty,prod_singleton,Nat.cast_one,div_one] at hr₀ hr₁
  have huEuler := euler_thirtysix (by omega : 1000 ≤ n)
  rw [prod_one_add] at huEuler
  change ∑ T ∈ P.powerset, u T ≤ _ at huEuler
  rw [← sum_sdiff hG] at huEuler
  have hex : ∑ T ∈ P.powerset \ G, w T * ((fiber V T).card : ℝ) ≤
      n / (divisor S:ℝ) * (∑ T ∈ P.powerset \ G, u T) := by
    rw [mul_sum]
    exact sum_le_sum fun T h => hc (mem_powerset.mp (mem_sdiff.mp h).1)
  rw [expand_moment]
  change ∑ T ∈ P.powerset, w T * ((fiber V T).card : ℝ) ≤ _
  rw [← sum_sdiff hG]
  have hUG : ∑ T ∈ G, u T = 1+g 17/17 := by simp [G,u]
  have hWG : (∑ T ∈ G, w T * ((fiber V T).card : ℝ)) =
      (fiber V ∅).card + g 17 * ((fiber V {17}).card : ℝ) := by simp [G,w]
  rw [hUG] at huEuler
  rw [hWG]
  have hg : 786/100 ≤ g 17 ∧ g 17 ≤ 787/100 := by norm_num [g,gain]
  have hg₀ := gain_nonneg 36 (by decide : 2 ≤ 17)
  have hnR : (1000000000:ℝ) ≤ n := by exact_mod_cast hn
  have hdens : 0 ≤ (density S : ℝ) := by unfold density fraction; push_cast; positivity
  have hsum : ∑ T ∈ P.powerset \ G, u T ≤ 225/100 := by
    linarith only [huEuler,hg.1]
  have hres := hex.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hweighted := mul_le_mul hg.2 hr₁ (by positivity) (by norm_num)
  norm_num1 at hweighted
  refine (add_le_add hres (add_le_add hr₀ hweighted)).trans ?_
  ring_nf
  linarith only [hnR,mul_nonneg (Nat.cast_nonneg n) hdens]

def classBound (t : ℚ) (S : Finset ℕ) : ℚ :=
  min (density S + 9/1000000000)
    ((t / fraction S)^36 * (147/100 * density S + (225/100)/divisor S + 81/1000000000))

def bound (t : ℚ) := ∑ S ∈ Q5.powerset, classBound t S

private theorem split_factors {n v : ℕ} (hv : v ∈ odds n) :
    v.primeFactors = pattern v ∪ (primesFrom 17 n ∩ v.primeFactors) := by
  have hsmall : ∀ i : Fin 17, i.val.Prime → i.val ≠ 2 → i.val ∈ Q5 := by decide
  ext p
  simp only [pattern,mem_union,mem_inter]
  constructor
  · intro hp
    obtain ⟨hi,ho⟩ := mem_filter.mp hv
    obtain ⟨hpr,hd,h₀⟩ := Nat.mem_primeFactors.mp hp
    by_cases h : p < 17
    · exact Or.inl ⟨hsmall ⟨p,h⟩ hpr (by rintro rfl; exact ho.not_two_dvd_nat hd),hp⟩
    · exact Or.inr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
        (Nat.le_of_dvd (by omega) hd).trans (mem_Icc.mp hi).2⟩,hpr⟩,hp⟩
  · tauto

private theorem one_class {n : ℕ} (hn : 1000000000 ≤ n) {S V : Finset ℕ} (hS : S ⊆ Q5)
    (hV : V ⊆ odds n) (he : ∀ v ∈ V, pattern v = S) (t : ℚ) (ht : ∀ v ∈ V, rho v ≤ t) :
    (V.card:ℝ) ≤ n * (classBound t S : ℝ) := by
  have hpr p (hp : p ∈ S) := qprime p (hS hp)
  have hdS := dpos hpr
  have hsplit : Disjoint S (primesFrom 17 n) := by
    apply disjoint_left.mpr
    intro p hp h
    exact ((by decide : ∀ q ∈ Q5, q < 17) p (hS hp)).not_ge (mem_Icc.mp (mem_filter.mp h).1).1
  have raw := odd_class_count hdS hV he (fun v hv =>
    (prod_dvd_prod_of_subset _ _ id ((he v hv) ▸ (inter_subset_right : pattern v ⊆ v.primeFactors))).trans
      (Nat.prod_primeFactors_dvd _))
  have hraw : (V.card:ℝ) ≤ n * ((density S:ℝ) + 9/1000000000) := by
    unfold density
    push_cast
    have hn' : (1000000000:ℝ) ≤ n := by exact_mod_cast hn
    ring_nf at raw ⊢
    linarith
  have rank : (V.card:ℝ) ≤ (((t:ℝ) / fraction S)^36) *
      (∑ v ∈ V, ∏ p ∈ primesFrom 17 n ∩ v.primeFactors, (1 + gain 36 p)) := by
    rw [mul_sum]
    calc
      _ = ∑ _v ∈ V, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro v hv
        let R := primesFrom 17 n ∩ v.primeFactors
        have h₀ := (mem_Icc.mp (mem_filter.mp (hV hv)).1).1
        have hprod : rho v = (fraction S:ℝ) * ∏ p ∈ R, (1-1/(p:ℝ)) := by
          rw [fraction_eq hpr,rho_eq_prod h₀]
          conv_lhs => rw [split_factors (hV hv),he v hv,prod_union (hsplit.mono_right inter_subset_left)]
        change 1 ≤ ((t:ℝ)/fraction S)^36 * ∏ p ∈ R, (1+gain 36 p)
        rw [← inverse_factors (fun p hp => Nat.prime_of_mem_primeFactors (mem_inter.mp hp).2),
          ← mul_pow, ← div_eq_mul_inv, div_div, ← hprod]
        apply one_le_pow₀
        exact (le_div_iff₀ (rho_pos h₀)).mpr (by simpa using ht v hv)
  have hmoment := rank.trans (mul_le_mul_of_nonneg_left (class_moment hn hS hV he) (by positivity))
  unfold classBound
  push_cast
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
  exact le_min hraw (by convert hmoment using 1; ring)

theorem distribution {n : ℕ} (hn : 1000000000 ≤ n) {V : Finset ℕ} (hV : V ⊆ odds n)
    (t : ℚ) (ht : ∀ v ∈ V, rho v ≤ t) : (V.card:ℝ) ≤ n * (bound t : ℝ) := by
  classical
  have he := card_eq_sum_card_fiberwise (s := V) (t := Q5.powerset) (f := pattern)
    (fun _ _ => mem_powerset.mpr inter_subset_left)
  rw [he,bound,Nat.cast_sum,Rat.cast_sum,mul_sum]
  apply sum_le_sum
  intro S hs
  exact one_class hn (mem_powerset.mp hs) ((filter_subset _ V).trans hV)
    (fun v hv => (mem_filter.mp hv).2) t (fun v hv => ht v (mem_filter.mp hv).1)

end Erdos883.AnalyticTail
end P883SectionAnalyticTailClasses

section P883SectionAnalyticTailGrid

                                                                          
                                                                

namespace Erdos883.AnalyticTail

def evenLo (i : ℕ) : ℚ := (30+i)/100
def evenHi (i : ℕ) : ℚ := (31+i)/100
def allHi (i : ℕ) : ℚ := ((Nat.sqrt ((121+i)*100000000/240) + 1 : ℕ) : ℚ)/10000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem even_grid : ∀ i : Fin 60,
    bound (evenHi i + 91/10000) ≤ (4999/10000) * (evenLo i)^2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem all_grid : ∀ i : Fin 40,
    1/2 + (i.val+1:ℚ)/240 ≤ (allHi i)^2 ∧
    bound (allHi i + 65/10000) ≤ 236/1000 + (i.val:ℚ)/240 := by decide +kernel

end Erdos883.AnalyticTail
end P883SectionAnalyticTailGrid

section P883SectionAnalyticTail

                                                                           
                                                                             

namespace Erdos883
namespace AnalyticTail
open Finset

private theorem grid_cell {x : ℝ} {a b : ℕ} (hab : a < b) (ha : a ≤ x) (hb : x ≤ b) :
    ∃ i : ℕ, a ≤ i ∧ i < b ∧ i ≤ x ∧ x ≤ i+1 := by
  have hx : 0 ≤ x := (Nat.cast_nonneg a).trans ha
  have hfloor := Nat.floor_le hx
  have hf := Nat.le_floor ha
  by_cases h : ⌊x⌋₊ < b
  · exact ⟨_,hf,h,hfloor,(Nat.lt_floor_add_one x).le⟩
  · refine ⟨b-1,by omega,by omega,?_,?_⟩
    · exact (Nat.cast_le.mpr (by omega : b-1 ≤ ⌊x⌋₊)).trans hfloor
    · simpa [Nat.cast_sub (show 1 ≤ b by omega)] using hb

private theorem even_zero {n : ℕ} (hn : 1000000000 ≤ n) : Ntilde n (wt (n/2)) 0 = 0 := by
  change ((odds n).filter (fun v => wt (n/2) v ≤ Real.sqrt ((0:ℕ)/((n/2:ℕ):ℝ)))).card = 0
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro v hv
  have hw := (weight_bounds hn hv).1
  have hr := rho_pos (mem_Icc.mp (mem_filter.mp hv).1).1
  simp only [Nat.cast_zero,zero_div,Real.sqrt_zero]
  linarith

private theorem even_low {n : ℕ} (hn : 1000000000 ≤ n) {t : ℝ} (ht : 0 ≤ t) (hlo : t ≤ 3/10) :
    (N_A n (wt (n/2)) t : ℝ) ≤ (86/100) * (t^2 * ((n/2:ℕ):ℝ)) := by
  let u := 1000/971*t
  have hs : N_A n (wt (n/2)) t ≤ N_A n rho u := by
    apply card_le_card
    intro v hv
    obtain ⟨ho,hw⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨ho,?_⟩
    dsimp [u]
    linarith [(weight_bounds hn ho).1]
  have hq : (n:ℝ) ≤ 2001/1000*((n/2:ℕ):ℝ) := by
    have h : 1000*n ≤ 2001*(n/2) := by omega
    have : (1000:ℝ)*n ≤ 2001*((n/2:ℕ):ℝ) := by exact_mod_cast h
    linarith
  have ht2 : t^2 ≤ 9/100 := by nlinarith [mul_self_le_mul_self ht hlo]
  calc
    _ ≤ _ := Nat.cast_le.mpr hs
    _ ≤ _ := rankin_four u
    _ ≤ u^4 * (n * (42/10:ℝ)) := by
      gcongr; exact euler_four (by omega)
    _ = ((1000/971:ℝ)^4 * (42/10)) * t^2 * (t^2 * n) := by dsimp [u]; ring
    _ ≤ ((1000/971:ℝ)^4 * (42/10)) * (9/100) * (t^2 * (2001/1000*((n/2:ℕ):ℝ))) := by gcongr
    _ ≤ _ := by
      have h := mul_nonneg (sq_nonneg t) (Nat.cast_nonneg (α := ℝ) (n/2))
      nlinarith only [h]

private theorem even_count {n y : ℕ} (hn : 1000000000 ≤ n) (hy : 0 < y)
    (hcut : Real.sqrt ((y:ℝ)/((n/2:ℕ):ℝ)) ≤ 9/10) : Ntilde n (wt (n/2)) y < y := by
  let t := Real.sqrt ((y:ℝ)/((n/2:ℕ):ℝ))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hq : (0:ℝ) < (n/2:ℕ) := by exact_mod_cast (show 0 < n/2 by omega)
  have hty : t^2 * ((n/2:ℕ):ℝ) = y := by
    dsimp [t]
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hq.ne']
  change N_A n (wt (n/2)) t < y
  apply (Nat.cast_lt (α := ℝ)).mp
  by_cases low : t ≤ 3/10
  · have h := even_low hn ht low
    rw [hty] at h
    linarith [(Nat.cast_pos (α := ℝ)).mpr hy]
  · obtain ⟨j,hj,hj',hl,hu⟩ := grid_cell (x := 100*t) (a := 30) (b := 90)
      (by decide) (by norm_num; linarith) (by change t ≤ _ at hcut; norm_num; linarith)
    let i : Fin 60 := ⟨j-30,by omega⟩
    have hi : (i.val:ℝ) = (j:ℝ)-30 := by dsimp [i]; rw [Nat.cast_sub hj]; norm_num
    have hlow : (evenLo i : ℝ) ≤ t := by unfold evenLo; push_cast; linarith
    have hhi : t ≤ (evenHi i : ℝ) := by unfold evenHi; push_cast; linarith
    let V := (odds n).filter (wt (n/2) · ≤ t)
    have hd := distribution hn (V := V) (filter_subset _ _) (evenHi i + 91/10000) (by
      intro v hv
      obtain ⟨ho,hw⟩ := mem_filter.mp hv
      push_cast
      linarith [(weight_bounds hn ho).2.1])
    have hg : (bound (evenHi i + 91/10000) : ℝ) ≤ (4999/10000) * (evenLo i : ℝ)^2 := by
      simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_mul] using
        (Rat.cast_le (K := ℝ)).mpr (even_grid i)
    have hepos : 0 ≤ (evenLo i : ℝ) := by unfold evenLo; push_cast; positivity
    have hn' : 4999*(n:ℝ) < 10000*((n/2:ℕ):ℝ) := by
      exact_mod_cast (show 4999*n < 10000*(n/2) by omega)
    have htpos : 0 < t^2 := by positivity [show 0 < t by linarith]
    calc
      (V.card:ℝ) ≤ _ := hd
      _ ≤ n * ((4999/10000:ℝ) * t^2) := by
        apply mul_le_mul_of_nonneg_left (hg.trans ?_) (Nat.cast_nonneg n)
        gcongr
      _ < _ := by
        rw [← hty]
        nlinarith only [mul_lt_mul_of_pos_right hn' htpos]

private theorem all_count {n j : ℕ} (hn : 1000000000 ≤ n) (hj : 1 ≤ j) (hjm : j ≤ n/6) :
    N_A n (wt n) (allThreshold n (n/6) j) ≤ 237*n/1000 + (j-2) := by
  let x := 240*(j:ℝ)/(n:ℝ)
  have hnR : (1000000000:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hx : x ≤ 40 := by
    apply (div_le_iff₀ hn₀).mpr
    exact_mod_cast (show 240*j ≤ 40*n by omega)
  obtain ⟨i,_,hi,hl,hu⟩ := grid_cell (x := x) (a := 0) (b := 40)
    (by decide) (by rw [Nat.cast_zero]; dsimp [x]; positivity) hx
  have hlo := (le_div_iff₀ hn₀).mp hl
  have hhi := (div_le_iff₀ hn₀).mp hu
  obtain ⟨hc₁,hc₂⟩ := all_grid ⟨i,hi⟩
  have hs : (1/2:ℝ) + ((i:ℝ)+1)/240 ≤ (allHi i:ℝ)^2 := by
    simpa only [Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_pow]
      using (Rat.cast_le (K := ℝ)).mpr hc₁
  have hg : (bound (allHi i+65/10000):ℝ) ≤ 236/1000 + (i:ℝ)/240 := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast]
      using (Rat.cast_le (K := ℝ)).mpr hc₂
  have hcut : allThreshold n (n/6) j ≤ (allHi i:ℝ) := by
    apply (Real.sqrt_le_left (by unfold allHi; push_cast; positivity)).mpr
    apply le_trans _ hs
    apply (div_le_iff₀ hn₀).mpr
    have h : 2*(n-threshold n+n/6+j-1) ≤ n+2*j := by unfold threshold; omega
    have h' : (2:ℝ)*((n-threshold n+n/6+j-1:ℕ):ℝ) ≤ n+2*(j:ℝ) := by exact_mod_cast h
    linarith only [h',hhi]
  let V := (odds n).filter (wt n · ≤ allThreshold n (n/6) j)
  have hd := distribution hn (V := V) (filter_subset _ _) (allHi i+65/10000) (by
    intro v hv
    obtain ⟨ho,hw⟩ := mem_filter.mp hv
    push_cast
    linarith [(weight_bounds hn ho).2.2])
  have hle := hd.trans (mul_le_mul_of_nonneg_left hg hn₀.le)
  have h : 1000*V.card ≤ 236*n + 1000*j := by
    have : 1000*(V.card:ℝ) ≤ 236*n + 1000*(j:ℝ) := by linarith only [hle,hlo]
    exact_mod_cast this
  change V.card ≤ _
  omega

private theorem overlap {n : ℕ} (hn : 1000000000 ≤ n) (hz : Ntilde n (wt (n/2)) 0 = 0) :
    (b_A n (wt n) : ℕ∞) ≤ y1 n (wt (n/2)) - ↑(n/6) := by
  let b := 237*n/1000
  have hb : b_A n (wt n) ≤ b := by
    apply max_le (by simpa using all_count hn (j := 1) le_rfl (by omega))
    apply Finset.sup_le
    intro j hj
    obtain ⟨hj,hjm⟩ := mem_Icc.mp hj
    have := all_count hn (by omega : 1 ≤ j) hjm
    dsimp [b]
    omega
  have hy : (((81*(n/2)+99)/100:ℕ):ℕ∞) ≤ y1 n (wt (n/2)) := by
    simp only [y1,hz,lt_self_iff_false,if_false]
    apply le_sInf
    rintro _ ⟨y,⟨hy,hfail⟩,rfl⟩
    apply Nat.cast_le.mpr
    by_contra! h
    apply (even_count hn hy _).not_ge hfail
    apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 9/10)).mpr
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < n/2 by omega))).mpr
    have hnat : 100*y ≤ 81*(n/2) := by omega
    have : 100*(y:ℝ) ≤ 81*((n/2:ℕ):ℝ) := by exact_mod_cast hnat
    linarith
  cases hfirst : y1 n (wt (n/2)) using ENat.recTopCoe with
  | top => simp
  | coe z =>
    rw [hfirst] at hy
    rw [← ENat.natCast_sub]
    have hceil : (81*(n/2)+99)/100 ≤ z := by exact_mod_cast hy
    have : b+n/6 ≤ z := by dsimp [b]; omega
    exact_mod_cast (show b_A n (wt n) ≤ z-n/6 by omega)

end AnalyticTail

open AnalyticTail in
theorem erdos_883_part_i_tail {n : ℕ} (hn : 1000000000 ≤ n)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) (hc : threshold n < A.card)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (hkn : k ≤ n/3 + 1) :
    k ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths :=
  odd_cycle_of_G_GA_overlap (by omega) (wt (n/2)) (wt n)
    (pair_bound (by omega)) (pair_bound (by omega)) (even_zero hn)
    (overlap hn (even_zero hn)) hA hc hk_odd hk3 hkn

end Erdos883
end P883SectionAnalyticTail

section P883SectionPart2

   
                                                

                                                               
                                                                    
                                                                          
                           

                                                                        
  

open scoped BigOperators
open Filter

namespace Erdos883

                                                                      

                                                                                       
                                                                                           
                                                                    
lemma exists_kll_of_min_deg {α : Type*} [DecidableEq α]
    (adj : α → α → Prop) [DecidableRel adj]
    (U V : Finset α) (l d : ℕ) (hl : 1 ≤ l)
    (hdeg : ∀ u ∈ U, d ≤ (V.filter fun v => adj u v).card)
    (hkst : (l - 1) * Nat.choose V.card l < U.card * Nat.choose d l) :
    ∃ SU TV : Finset α, SU ⊆ U ∧ TV ⊆ V ∧ SU.card = l ∧ TV.card = l ∧
      ∀ u ∈ SU, ∀ v ∈ TV, adj u v := by
                                                                                 
  have h1 : U.card * Nat.choose d l ≤
      ∑ u ∈ U, ((V.powersetCard l).filter fun T => ∀ v ∈ T, adj u v).card := by
    calc U.card * Nat.choose d l
        = ∑ _u ∈ U, Nat.choose d l := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ U, ((V.powersetCard l).filter fun T => ∀ v ∈ T, adj u v).card := by
          apply Finset.sum_le_sum
          intro u hu
          have hsub : ((V.filter fun v => adj u v).powersetCard l) ⊆
              (V.powersetCard l).filter fun T => ∀ v ∈ T, adj u v := by
            intro T hT
            rw [Finset.mem_powersetCard] at hT
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨hT.1.trans (Finset.filter_subset _ _), hT.2⟩, ?_⟩
            intro v hv
            exact (Finset.mem_filter.mp (hT.1 hv)).2
          calc Nat.choose d l
              ≤ Nat.choose (V.filter fun v => adj u v).card l := Nat.choose_le_choose l (hdeg u hu)
            _ = ((V.filter fun v => adj u v).powersetCard l).card := (Finset.card_powersetCard l _).symm
            _ ≤ ((V.powersetCard l).filter fun T => ∀ v ∈ T, adj u v).card := Finset.card_le_card hsub
  have hswap :
      ∑ u ∈ U, ((V.powersetCard l).filter fun T => ∀ v ∈ T, adj u v).card =
      ∑ T ∈ V.powersetCard l, (U.filter fun u => ∀ v ∈ T, adj u v).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have h2 : ∑ T ∈ V.powersetCard l, (l - 1) <
      ∑ T ∈ V.powersetCard l, (U.filter fun u => ∀ v ∈ T, adj u v).card := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, mul_comm, ← hswap]
    exact lt_of_lt_of_le hkst h1
  obtain ⟨TV, hTV_mem, hTV_lt⟩ := Finset.exists_lt_of_sum_lt h2
  rw [Finset.mem_powersetCard] at hTV_mem
  have hcard_ge : l ≤ (U.filter fun u => ∀ v ∈ TV, adj u v).card := by omega
  obtain ⟨SU, hSU_sub, hSU_card⟩ := Finset.exists_subset_card_eq hcard_ge
  refine ⟨SU, TV, hSU_sub.trans (Finset.filter_subset _ _), hTV_mem.1, hSU_card, hTV_mem.2, ?_⟩
  intro u hu v hv
  exact (Finset.mem_filter.mp (hSU_sub hu)).2 v hv

                                                                                        
                                                                                              
lemma isContained_K1ll_of_sets {A : Finset ℕ} {l : ℕ} {a : ℕ} {SU TV : Finset ℕ}
    (ha : a ∈ A) (hSU : SU ⊆ A) (hTV : TV ⊆ A)
    (hSU_card : SU.card = l) (hTV_card : TV.card = l)
    (ha_SU : a ∉ SU) (ha_TV : a ∉ TV) (hdisj : Disjoint SU TV)
    (ha_U : ∀ u ∈ SU, Nat.Coprime a u)
    (ha_V : ∀ v ∈ TV, Nat.Coprime a v)
    (hUV : ∀ u ∈ SU, ∀ v ∈ TV, Nat.Coprime u v) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![1, l, l] i))).IsContained
      (coprimeGraph.induce (A : Set ℕ)) := by
  classical
  have eSU : Fin l ≃ {x // x ∈ SU} :=
    (Fintype.equivFinOfCardEq (by simp [hSU_card])).symm
  have eTV : Fin l ≃ {x // x ∈ TV} :=
    (Fintype.equivFinOfCardEq (by simp [hTV_card])).symm
  let f : (Σ i : Fin 3, Fin (![1, l, l] i)) → {x : ℕ // x ∈ (A : Set ℕ)} := fun p =>
    match p with
    | ⟨⟨0, _⟩, _⟩ => ⟨a, Finset.mem_coe.mpr ha⟩
    | ⟨⟨1, _⟩, j⟩ => ⟨(eSU j).1, Finset.mem_coe.mpr (hSU (eSU j).2)⟩
    | ⟨⟨2, _⟩, j⟩ => ⟨(eTV j).1, Finset.mem_coe.mpr (hTV (eTV j).2)⟩
  have hfinj : Function.Injective f := by
    rintro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ h
    have hv : (f ⟨⟨i₁, hi₁⟩, j₁⟩).1 = (f ⟨⟨i₂, hi₂⟩, j₂⟩).1 := congrArg Subtype.val h
    match i₁, i₂ with
    | 0, 0 =>
      have hj : j₁ = j₂ := Fin.ext (by
        have h1 := j₁.isLt; have h2 := j₂.isLt
        dsimp at h1 h2; omega)
      subst hj; rfl
    | 1, 1 =>
      have hj : eSU j₁ = eSU j₂ := Subtype.ext hv
      have := eSU.injective hj
      subst this; rfl
    | 2, 2 =>
      have hj : eTV j₁ = eTV j₂ := Subtype.ext hv
      have := eTV.injective hj
      subst this; rfl
    | 0, 1 => dsimp [f] at hv; exact absurd (hv.symm ▸ (eSU j₂).2) ha_SU
    | 1, 0 => dsimp [f] at hv; exact absurd (hv ▸ (eSU j₁).2) ha_SU
    | 0, 2 => dsimp [f] at hv; exact absurd (hv.symm ▸ (eTV j₂).2) ha_TV
    | 2, 0 => dsimp [f] at hv; exact absurd (hv ▸ (eTV j₁).2) ha_TV
    | 1, 2 => dsimp [f] at hv; exact absurd (hv.symm ▸ (eTV j₂).2) (Finset.disjoint_left.mp hdisj (eSU j₁).2)
    | 2, 1 => dsimp [f] at hv; exact absurd (hv ▸ (eTV j₁).2) (Finset.disjoint_left.mp hdisj (eSU j₂).2)
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  rintro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hadj
  have hne : i₁ ≠ i₂ := by
    intro heq
    apply hadj
    exact Fin.ext heq
  change (coprimeGraph.induce (A : Set ℕ)).Adj (f ⟨⟨i₁, hi₁⟩, j₁⟩) (f ⟨⟨i₂, hi₂⟩, j₂⟩)
  rw [SimpleGraph.induce_adj]
  unfold coprimeGraph
  rw [SimpleGraph.fromRel_adj]
  have hvne : (f ⟨⟨i₁, hi₁⟩, j₁⟩).1 ≠ (f ⟨⟨i₂, hi₂⟩, j₂⟩).1 := by
    intro heq
    have := hfinj (Subtype.ext heq)
    exact hne (congrArg (fun x => x.1.1) this)
  refine ⟨hvne, Or.inl ?_⟩
  match i₁, i₂ with
  | 0, 1 => exact ha_U _ (eSU j₂).2
  | 1, 0 => exact (ha_U _ (eSU j₁).2).symm
  | 0, 2 => exact ha_V _ (eTV j₂).2
  | 2, 0 => exact (ha_V _ (eTV j₁).2).symm
  | 1, 2 => exact hUV _ (eSU j₁).2 _ (eTV j₂).2
  | 2, 1 => exact (hUV _ (eSU j₂).2 _ (eTV j₁).2).symm
  | 0, 0 => exact absurd rfl hne
  | 1, 1 => exact absurd rfl hne
  | 2, 2 => exact absurd rfl hne

                                                                          

                                                                             
lemma two_pow_omega_le {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 0 < m) :
    (2 : ℝ) ^ m.primeFactors.card ≤ (2 : ℝ) ^ (2 ^ k) * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  set S_small := m.primeFactors.filter (· < 2 ^ k)
  set S_big := m.primeFactors.filter (fun p => ¬ p < 2 ^ k)
  have hcard : m.primeFactors.card = S_small.card + S_big.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq]
  have hsmall_le : S_small.card ≤ 2 ^ k := by
    calc S_small.card ≤ (Finset.range (2 ^ k)).card := by
          apply Finset.card_le_card
          intro p hp
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = 2 ^ k := Finset.card_range _
  have hbig_prod_le : (∏ p ∈ S_big, (p : ℝ)) ≤ (m : ℝ) := by
    have hdvd : (∏ p ∈ S_big, p) ∣ m := by
      have h1 : (∏ p ∈ S_big, p) ∣ (∏ p ∈ m.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      exact h1.trans (Nat.prod_primeFactors_dvd m)
    have hnat : ∏ p ∈ S_big, p ≤ m := Nat.le_of_dvd hm hdvd
    have hcast : ((∏ p ∈ S_big, p : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_prod] using hcast
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hbig_pow : (2 : ℝ) ^ S_big.card ≤ (∏ p ∈ S_big, (p : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
    have hpow_k : ((2 : ℝ) ^ S_big.card) ^ k ≤ ∏ p ∈ S_big, (p : ℝ) := by
      calc ((2 : ℝ) ^ S_big.card) ^ k = ((2 : ℝ) ^ k) ^ S_big.card := by rw [← pow_mul, mul_comm, pow_mul]
        _ = ∏ _p ∈ S_big, ((2 : ℝ) ^ k) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S_big, (p : ℝ) := by
            apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
            intro p hp
            have hge : 2 ^ k ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
            exact_mod_cast hge
    have hnonneg : 0 ≤ ∏ p ∈ S_big, (p : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    calc (2 : ℝ) ^ S_big.card
        = (((2 : ℝ) ^ S_big.card) ^ (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hkpos.ne', Real.rpow_one]
      _ = (((2 : ℝ) ^ S_big.card) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by rw [Real.rpow_natCast]
      _ ≤ (∏ p ∈ S_big, (p : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hpow_k (by positivity)
  rw [hcard, pow_add]
  have h1 : (2 : ℝ) ^ S_small.card ≤ (2 : ℝ) ^ (2 ^ k) := pow_le_pow_right₀ (by norm_num) hsmall_le
  have h2 : (2 : ℝ) ^ S_big.card ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    hbig_pow.trans (Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      hbig_prod_le (by positivity))
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

                                                                                                      
lemma rho_ge_const_rpow {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → C * (m : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) ≤ rho m := by
  let B := 2 ^ k
  let C : ℝ := ∏ p ∈ (Finset.range B).filter Nat.Prime, (1 - 1 / (p : ℝ))
  have hC_pos : 0 < C := by
    apply Finset.prod_pos
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  refine ⟨C, hC_pos, fun m hm => ?_⟩
  rw [rho_eq_prod hm]
  set S_small := m.primeFactors.filter (· < B)
  set S_big := m.primeFactors.filter (fun p => ¬ p < B)
  have hpart : ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ S_small, (1 - 1 / (p : ℝ))) * (∏ p ∈ S_big, (1 - 1 / (p : ℝ))) := by
    rw [← Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq]
  rw [hpart]
  have hsmall_ge : C ≤ ∏ p ∈ S_small, (1 - 1 / (p : ℝ)) := by
    have hsub : S_small ⊆ (Finset.range B).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_range.mpr hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
    dsimp only [C]
    rw [← Finset.prod_sdiff hsub]
    have hle1 : ∏ p ∈ ((Finset.range B).filter Nat.Prime) \ S_small, (1 - 1 / (p : ℝ)) ≤ 1 :=
      prod_one_sub_inv_le_one fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hpos2 : 0 ≤ ∏ p ∈ S_small, (1 - 1 / (p : ℝ)) :=
      prod_one_sub_inv_nonneg fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    nlinarith
  have hbig_ge : (m : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) ≤ ∏ p ∈ S_big, (1 - 1 / (p : ℝ)) := by
    have hinv_le : (∏ p ∈ S_big, (1 - 1 / (p : ℝ)))⁻¹ ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [← Finset.prod_inv_distrib]
      have hterm : ∀ p ∈ S_big, (1 - 1 / (p : ℝ))⁻¹ ≤ (2 : ℝ) := by
        intro p hp
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hpos : 0 < 1 - 1 / (p : ℝ) := by
          rw [sub_pos, div_lt_one (by positivity)]; linarith
        rw [inv_le_comm₀ hpos (by norm_num)]
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      have h1 : ∏ p ∈ S_big, (1 - 1 / (p : ℝ))⁻¹ ≤ (2 : ℝ) ^ S_big.card := by
        calc ∏ p ∈ S_big, (1 - 1 / (p : ℝ))⁻¹
            ≤ ∏ _p ∈ S_big, (2 : ℝ) :=
              Finset.prod_le_prod₀ (fun p hp => by
                have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
                exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by positivity)]; linarith)) hterm
          _ = (2 : ℝ) ^ S_big.card := Finset.prod_const _
      have hbig_prod_le : (∏ p ∈ S_big, (p : ℝ)) ≤ (m : ℝ) := by
        have hdvd : (∏ p ∈ S_big, p) ∣ m :=
          (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
            (Nat.prod_primeFactors_dvd m)
        have hnat : ∏ p ∈ S_big, p ≤ m := Nat.le_of_dvd hm hdvd
        have hcast : ((∏ p ∈ S_big, p : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
        simpa [Nat.cast_prod] using hcast
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hpow_k : ((2 : ℝ) ^ S_big.card) ^ k ≤ ∏ p ∈ S_big, (p : ℝ) := by
        calc ((2 : ℝ) ^ S_big.card) ^ k = ((2 : ℝ) ^ k) ^ S_big.card := by rw [← pow_mul, mul_comm, pow_mul]
          _ = ∏ _p ∈ S_big, ((2 : ℝ) ^ k) := by rw [Finset.prod_const]
          _ ≤ ∏ p ∈ S_big, (p : ℝ) := by
              apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
              intro p hp
              have hge : 2 ^ k ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
              exact_mod_cast hge
      have h2 : (2 : ℝ) ^ S_big.card ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        calc (2 : ℝ) ^ S_big.card
            = (((2 : ℝ) ^ S_big.card) ^ (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
                rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hkpos.ne', Real.rpow_one]
          _ = (((2 : ℝ) ^ S_big.card) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by rw [Real.rpow_natCast]
          _ ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
                Real.rpow_le_rpow (by positivity) (hpow_k.trans hbig_prod_le) (by positivity)
      exact h1.trans h2
    have hprod_pos : 0 < ∏ p ∈ S_big, (1 - 1 / (p : ℝ)) := by
      apply Finset.prod_pos
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [neg_div, Real.rpow_neg hm_pos.le]
    exact (inv_le_comm₀ hprod_pos (Real.rpow_pos_of_pos hm_pos _)).mp hinv_le
  exact mul_le_mul hsmall_ge hbig_ge (by positivity) (by
    exact prod_one_sub_inv_nonneg fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)

                                                                                         

                                                                                        
lemma bernoulli_prod_one_sub {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hf1 : ∀ x ∈ S, f x ≤ 1) :
    1 - ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 - f x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
      (fun x hx => hf1 x (Finset.mem_insert_of_mem hx))
    have hsum0 : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg fun x hx => hf0 x (Finset.mem_insert_of_mem hx)
    nlinarith

                                                                     
lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  rw [Real.exp_neg] at h1
  have hpos : 0 < 1 - x := by linarith
  exact (le_inv_comm₀ hpos (Real.exp_pos x)).mp h1

                                                                             
lemma sum_inv_pred_mul_sqrt_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ m ∈ Finset.Icc a b, (1 : ℝ) / (((m : ℝ) - 1) * Real.sqrt (m : ℝ)) ≤
      3 / Real.sqrt ((a : ℝ) - 1) := by
  by_cases hab : a ≤ b
  · have hterm : ∀ m ∈ Finset.Icc a b,
        (1 : ℝ) / (((m : ℝ) - 1) * Real.sqrt (m : ℝ)) ≤
          3 / Real.sqrt ((m : ℝ) - 1) - 3 / Real.sqrt (m : ℝ) := by
      intro m hm
      have hm2 : 2 ≤ m := ha.trans (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hs1 : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr hm1_pos
      have hs2 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsq1 : Real.sqrt ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1) = (m : ℝ) - 1 :=
        Real.mul_self_sqrt hm1_pos.le
      have hsq2 : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt hm_pos.le
      have hdiff : (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) = 1 := by
        nlinarith [hsq1, hsq2]
      have hratio : Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) - 1) := by
        have hsq : (m : ℝ) ≤ (2 * Real.sqrt ((m : ℝ) - 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hm1_pos.le]
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          linarith
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      have hsum_le : Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1) ≤ 3 * Real.sqrt ((m : ℝ) - 1) := by
        linarith
      have hrhs : 3 / Real.sqrt ((m : ℝ) - 1) - 3 / Real.sqrt (m : ℝ) =
          3 * (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) /
            (Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ)) := by
        field_simp
      rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsub_pos : 0 < Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1) := by
        have hlt : (m : ℝ) - 1 < (m : ℝ) := by linarith
        exact sub_pos.mpr (Real.sqrt_lt_sqrt hm1_pos.le hlt)
      have h1 : (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) *
          (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) = 1 := by linarith
      have h2 : 1 ≤ 3 * Real.sqrt ((m : ℝ) - 1) * (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) := by
        nlinarith
      have h3 : Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) ≤
          ((m : ℝ) - 1) * Real.sqrt (m : ℝ) * (3 * (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1))) := by
        calc Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ)
            = 1 * (Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ)) := by ring
          _ ≤ (3 * Real.sqrt ((m : ℝ) - 1) * (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1))) *
              (Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ)) := by
                exact mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = ((Real.sqrt ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1)) * Real.sqrt (m : ℝ)) *
              (3 * (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1))) := by ring
          _ = ((m : ℝ) - 1) * Real.sqrt (m : ℝ) *
              (3 * (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1))) := by rw [hsq1]
      linarith
    calc ∑ m ∈ Finset.Icc a b, (1 : ℝ) / (((m : ℝ) - 1) * Real.sqrt (m : ℝ))
        ≤ ∑ m ∈ Finset.Icc a b, (3 / Real.sqrt ((m : ℝ) - 1) - 3 / Real.sqrt (m : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 3 / Real.sqrt ((a : ℝ) - 1) - 3 / Real.sqrt (b : ℝ) := by
          clear hterm
          induction b, hab using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [Finset.sum_Icc_succ_top (by omega : a ≤ k + 1), ih]
            push_cast
            have hsub : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
            rw [hsub]
            ring
      _ ≤ 3 / Real.sqrt ((a : ℝ) - 1) := by
          have : 0 ≤ 3 / Real.sqrt (b : ℝ) := by positivity
          linarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    positivity

                                                                           
lemma pow_one_add_inv_pred_sub_one_le {k M : ℕ} {C : ℝ} (hM : 2 ≤ M)
    (hC : ∑ i ∈ Finset.range k, (1 + 1 / ((M : ℝ) - 1)) ^ i ≤ C)
    {p : ℕ} (hp : M ≤ p) :
    (1 + 1 / ((p : ℝ) - 1)) ^ k - 1 ≤ C / ((p : ℝ) - 1) := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hM.trans hp
    linarith
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have ht_le : 1 / ((p : ℝ) - 1) ≤ 1 / ((M : ℝ) - 1) :=
    one_div_le_one_div_of_le hM1_pos (by
      have : (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith)
  have hgeom : (1 + 1 / ((p : ℝ) - 1)) ^ k - 1 =
      (1 / ((p : ℝ) - 1)) * ∑ i ∈ Finset.range k, (1 + 1 / ((p : ℝ) - 1)) ^ i := by
    have h := geom_sum_mul (1 + 1 / ((p : ℝ) - 1)) k
    linarith
  rw [hgeom]
  have hsum_le : ∑ i ∈ Finset.range k, (1 + 1 / ((p : ℝ) - 1)) ^ i ≤ C := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hC
    exact pow_le_pow_left₀ (by positivity) (by linarith) i
  calc (1 / ((p : ℝ) - 1)) * ∑ i ∈ Finset.range k, (1 + 1 / ((p : ℝ) - 1)) ^ i
      ≤ (1 / ((p : ℝ) - 1)) * C := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = C / ((p : ℝ) - 1) := by ring

                                                                                             
private def prodUbStep (k p acc : ℕ) : ℕ :=
  let den := p * (p - 1) ^ k
  let num := den + p ^ k - (p - 1) ^ k
  (acc * num + den - 1) / den

private def prodUbList (k scale : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (fun acc p => prodUbStep k p acc) scale

private lemma prodUbStep_spec {k p acc : ℕ} (hp : 2 ≤ p) :
    ((acc : ℝ) * (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ))) ≤ (prodUbStep k p acc : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hinv : (1 - 1 / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    field_simp
  have hfac : 1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ) =
      (((p : ℝ) * ((p : ℝ) - 1) ^ k + (p : ℝ) ^ k - ((p : ℝ) - 1) ^ k) /
        ((p : ℝ) * ((p : ℝ) - 1) ^ k)) := by
    rw [hinv, div_pow]
    have hpow_ne : ((p : ℝ) - 1) ^ k ≠ 0 := pow_ne_zero k hp1_pos.ne'
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    field_simp
    ring
  rw [hfac]
  set den : ℕ := p * (p - 1) ^ k
  set num : ℕ := den + p ^ k - (p - 1) ^ k
  have hden_pos : 0 < den := Nat.mul_pos (by omega) (pow_pos (by omega) k)
  have hpow_le : (p - 1) ^ k ≤ p ^ k := Nat.pow_le_pow_left (by omega) k
  have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
  have hnum_cast : (num : ℝ) = (p : ℝ) * ((p : ℝ) - 1) ^ k + (p : ℝ) ^ k - ((p : ℝ) - 1) ^ k := by
    have h2 : (p - 1) ^ k ≤ den + p ^ k := le_trans hpow_le (Nat.le_add_left _ _)
    rw [show num = den + p ^ k - (p - 1) ^ k from rfl, Nat.cast_sub h2, Nat.cast_add]
    simp only [den, Nat.cast_mul, Nat.cast_pow, hsub]
  have hden_cast : (den : ℝ) = (p : ℝ) * ((p : ℝ) - 1) ^ k := by
    simp only [den, Nat.cast_mul, Nat.cast_pow, hsub]
  rw [← hnum_cast, ← hden_cast]
  have hceil : acc * num ≤ ((acc * num + den - 1) / den) * den := by
    have hmod := Nat.div_add_mod (acc * num + den - 1) den
    have hlt := Nat.mod_lt (acc * num + den - 1) hden_pos
    rw [mul_comm] at hmod
    omega
  have hceil_r : (acc : ℝ) * (num : ℝ) ≤ ((prodUbStep k p acc : ℕ) : ℝ) * (den : ℝ) := by
    exact_mod_cast hceil
  have hden_rpos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  calc (acc : ℝ) * ((num : ℝ) / (den : ℝ))
      = ((acc : ℝ) * (num : ℝ)) / (den : ℝ) := by ring
    _ ≤ (((prodUbStep k p acc : ℕ) : ℝ) * (den : ℝ)) / (den : ℝ) :=
        div_le_div_of_nonneg_right hceil_r hden_rpos.le
    _ = (prodUbStep k p acc : ℝ) := by field_simp

private lemma prodUbList_spec (k : ℕ) (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) :
    ∀ acc : ℕ, (acc : ℝ) * (ps.map fun (p : ℕ) => 1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)).prod ≤
      (prodUbList k acc ps : ℝ) := by
  induction ps with
  | nil => intro acc; simp [prodUbList]
  | cons p tl ih =>
    intro acc
    simp only [prodUbList, List.foldl_cons, List.map_cons, List.prod_cons]
    have hstep := prodUbStep_spec (k := k) (p := p) (acc := acc) (hps p (by simp))
    have hnonneg : 0 ≤ (tl.map fun (q : ℕ) => 1 + ((1 - 1 / (q : ℝ))⁻¹ ^ k - 1) / (q : ℝ)).prod := by
      apply List.prod_nonneg
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hps q (List.mem_cons_of_mem p hq)
      have h1 : (1 : ℝ) ≤ (1 - 1 / (q : ℝ))⁻¹ := by
        rw [one_le_inv₀ (by rw [sub_pos, div_lt_one (by positivity)]; linarith)]
        have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
        linarith
      have h2 : (1 : ℝ) ≤ (1 - 1 / (q : ℝ))⁻¹ ^ k := one_le_pow₀ h1
      have : 0 ≤ ((1 - 1 / (q : ℝ))⁻¹ ^ k - 1) / (q : ℝ) := div_nonneg (by linarith) (by positivity)
      linarith
    calc (acc : ℝ) * ((1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)) *
            (tl.map fun (q : ℕ) => 1 + ((1 - 1 / (q : ℝ))⁻¹ ^ k - 1) / (q : ℝ)).prod)
        = ((acc : ℝ) * (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ))) *
            (tl.map fun (q : ℕ) => 1 + ((1 - 1 / (q : ℝ))⁻¹ ^ k - 1) / (q : ℝ)).prod := by ring
      _ ≤ (prodUbStep k p acc : ℝ) *
            (tl.map fun (q : ℕ) => 1 + ((1 - 1 / (q : ℝ))⁻¹ ^ k - 1) / (q : ℝ)).prod :=
          mul_le_mul_of_nonneg_right hstep hnonneg
      _ ≤ (prodUbList k (prodUbStep k p acc) tl : ℝ) :=
          ih (fun q hq => hps q (List.mem_cons_of_mem p hq)) (prodUbStep k p acc)

                                                                            
private def noDivUpTo (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
      if d * d > n then true
      else if n % d == 0 then false
      else noDivUpTo n fuel (d + 2)

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else noDivUpTo n 20 3

private lemma noDivUpTo_of_prime {n : ℕ} (hn : n.Prime) :
    ∀ fuel d, 2 ≤ d → noDivUpTo n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [noDivUpTo]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      rcases hn.eq_one_or_self_of_dvd d hdvd with h_one | h_self
      · omega
      · subst h_self
        have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hn.two_le
        omega
    · exact ih (d + 2) (by omega)

private lemma isPrimeFast_of_prime {n : ℕ} (hn : n.Prime) : isPrimeFast n = true := by
  unfold isPrimeFast
  split_ifs with h1 h2 h3
  · exact absurd hn.two_le (by omega)
  · rfl
  · exfalso
    have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)
    rcases hn.eq_one_or_self_of_dvd 2 h2n with h | h
    · omega
    · exact h2 (beq_iff_eq.mpr h.symm)
  · exact noDivUpTo_of_prime hn 20 3 (by omega)

private lemma isPrimeFast_two_le {n : ℕ} (h : isPrimeFast n = true) : 2 ≤ n := by
  by_contra hlt
  unfold isPrimeFast at h
  rw [if_pos (by omega)] at h
  cases h

private def primesInIcoList (lo hi : ℕ) : List ℕ :=
  ((List.range (hi - lo)).map (lo + ·)).filter isPrimeFast

private lemma primesInIcoList_nodup (lo hi : ℕ) : (primesInIcoList lo hi).Nodup := by
  refine List.Nodup.filter _ (List.Nodup.map (fun a b h => by omega) List.nodup_range)

private lemma primesIco_subset_toFinset (lo hi : ℕ) :
    (Finset.Ico lo hi).filter Nat.Prime ⊆ (primesInIcoList lo hi).toFinset := by
  intro p hp
  simp only [primesInIcoList, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
    Finset.mem_filter, Finset.mem_Ico] at hp ⊢
  exact ⟨⟨p - lo, by omega, by omega⟩, isPrimeFast_of_prime hp.2⟩

private lemma prod_primesIco_le_of_prodUb {k lo hi scale bound : ℕ} (hs : 0 < scale)
    (hcheck : prodUbList k scale (primesInIcoList lo hi) ≤ bound) :
    ∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)) ≤ (bound : ℝ) / (scale : ℝ) := by
  have hps : ∀ p ∈ primesInIcoList lo hi, 2 ≤ p := by
    intro p hp
    simp only [primesInIcoList, List.mem_filter] at hp
    exact isPrimeFast_two_le hp.2
  have hsub_le : ∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)) ≤
      ∏ p ∈ (primesInIcoList lo hi).toFinset,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)) := by
    rw [← Finset.prod_sdiff (primesIco_subset_toFinset lo hi)]
    have hge1 : 1 ≤ ∏ p ∈ (primesInIcoList lo hi).toFinset \ ((Finset.Ico lo hi).filter Nat.Prime),
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)) := by
      apply Finset.one_le_prod₀
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast hps p (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1)
      have h1 : (1 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
        rw [one_le_inv₀ (by rw [sub_pos, div_lt_one (by positivity)]; linarith)]
        have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        linarith
      have h2 : (1 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ ^ k := one_le_pow₀ h1
      have : 0 ≤ ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ) := div_nonneg (by linarith) (by positivity)
      linarith
    have hpos : 0 ≤ ∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have h1 : (1 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
        rw [one_le_inv₀ (by rw [sub_pos, div_lt_one (by positivity)]; linarith)]
        have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        linarith
      have h2 : (1 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ ^ k := one_le_pow₀ h1
      have : 0 ≤ ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ) := div_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  refine hsub_le.trans ?_
  rw [List.prod_toFinset _ (primesInIcoList_nodup lo hi)]
  have h1 := prodUbList_spec k (primesInIcoList lo hi) hps scale
  have h2 : (prodUbList k scale (primesInIcoList lo hi) : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hcheck
  have h3 : (scale : ℝ) * ((primesInIcoList lo hi).map fun (p : ℕ) =>
      1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)).prod ≤ (bound : ℝ) := h1.trans h2
  have hs_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs
  rw [le_div_iff₀ hs_pos, mul_comm]
  exact h3

                                                                      
private def sumInvSqUbList (scale : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (fun acc p => acc + (scale + p * p - 1) / (p * p)) 0

private lemma sumInvSqUbList_spec (scale : ℕ) (ps : List ℕ) (hps : ∀ p ∈ ps, 1 ≤ p) :
    ∀ acc : ℕ, (acc : ℝ) + (scale : ℝ) * (ps.map fun (p : ℕ) => (1 : ℝ) / ((p : ℝ) ^ 2)).sum ≤
      ((ps.foldl (fun a p => a + (scale + p * p - 1) / (p * p)) acc : ℕ) : ℝ) := by
  induction ps with
  | nil => intro acc; simp
  | cons p tl ih =>
    intro acc
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    have hp1 : 1 ≤ p := hps p (by simp)
    have hpp : 0 < p * p := Nat.mul_pos hp1 hp1
    have hceil : scale ≤ ((scale + p * p - 1) / (p * p)) * (p * p) := by
      have hmod := Nat.div_add_mod (scale + p * p - 1) (p * p)
      have hlt := Nat.mod_lt (scale + p * p - 1) hpp
      rw [mul_comm] at hmod
      omega
    have hstep : (scale : ℝ) * (1 / ((p : ℝ) ^ 2)) ≤ (((scale + p * p - 1) / (p * p) : ℕ) : ℝ) := by
      have hcr : (scale : ℝ) ≤ (((scale + p * p - 1) / (p * p) : ℕ) : ℝ) * ((p : ℝ) ^ 2) := by
        have : (scale : ℝ) ≤ (((scale + p * p - 1) / (p * p) : ℕ) : ℝ) * ((p * p : ℕ) : ℝ) := by
          exact_mod_cast hceil
        simpa [sq, Nat.cast_mul] using this
      have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      calc (scale : ℝ) * (1 / ((p : ℝ) ^ 2)) = (scale : ℝ) / ((p : ℝ) ^ 2) := by ring
        _ ≤ _ := (div_le_iff₀ hp2_pos).mpr hcr
    have hih := ih (fun q hq => hps q (List.mem_cons_of_mem p hq)) (acc + (scale + p * p - 1) / (p * p))
    push_cast at hih ⊢
    linarith

private lemma sum_inv_sq_primesIco_le {lo hi scale bound : ℕ} (hs : 0 < scale)
    (hcheck : sumInvSqUbList scale (primesInIcoList lo hi) ≤ bound) :
    ∑ p ∈ (Finset.Ico lo hi).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      (bound : ℝ) / (scale : ℝ) := by
  have hsub_le : ∑ p ∈ (Finset.Ico lo hi).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      ∑ p ∈ (primesInIcoList lo hi).toFinset, (1 : ℝ) / ((p : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (primesIco_subset_toFinset lo hi) fun _ _ _ => by positivity
  refine hsub_le.trans ?_
  rw [List.sum_toFinset _ (primesInIcoList_nodup lo hi)]
  have hps : ∀ p ∈ primesInIcoList lo hi, 1 ≤ p := by
    intro p hp
    simp only [primesInIcoList, List.mem_filter] at hp
    have := isPrimeFast_two_le hp.2; omega
  have h1 := sumInvSqUbList_spec scale (primesInIcoList lo hi) hps 0
  simp only [Nat.cast_zero, zero_add] at h1
  change (scale : ℝ) * ((primesInIcoList lo hi).map fun (p : ℕ) => (1 : ℝ) / ((p : ℝ) ^ 2)).sum ≤
      (sumInvSqUbList scale (primesInIcoList lo hi) : ℝ) at h1
  have h2 : (sumInvSqUbList scale (primesInIcoList lo hi) : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hcheck
  have h3 : (scale : ℝ) * ((primesInIcoList lo hi).map fun (p : ℕ) => (1 : ℝ) / ((p : ℝ) ^ 2)).sum ≤
      (bound : ℝ) := h1.trans h2
  have hs_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs
  rw [le_div_iff₀ hs_pos, mul_comm]
  exact h3

private lemma coprimeCount_nat_legendre_le {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hne : P.Nonempty) (n : ℕ) :
    |(coprimeCount n P : ℝ) - (n : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ))| ≤ (2 : ℝ) ^ P.card := by
  have hlt := coprimeCount_nat_legendre hP hne n
  have hle : (2 : ℝ) ^ (P.card - 1) ≤ (2 : ℝ) ^ P.card :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  exact hlt.le.trans hle

                                                           

                                                                                          
                                                          
lemma card_coprime_filter_dvd {n d : ℕ} {B : Finset ℕ} (hd : 0 < d)
    (hB : ∀ p ∈ B, Nat.Prime p) (hcop : ∀ p ∈ B, ¬ p ∣ d) :
    (((Finset.Icc 1 n).filter fun x => (∀ p ∈ B, ¬ p ∣ x) ∧ d ∣ x).card) =
      coprimeCount (n / d) B := by
  unfold coprimeCount
  refine Finset.card_bij (fun x _ => x / d) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    obtain ⟨⟨hx1, hxn⟩, hB_x, hdx⟩ := hx
    refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hx1 hdx) hd, Nat.div_le_div_right hxn⟩, ?_⟩
    intro p hp hpd
    exact hB_x p hp (hpd.trans (Nat.div_dvd_of_dvd hdx))
  · intro x₁ hx₁ x₂ hx₂ heq
    have hd1 : d ∣ x₁ := (Finset.mem_filter.mp hx₁).2.2
    have hd2 : d ∣ x₂ := (Finset.mem_filter.mp hx₂).2.2
    calc x₁ = d * (x₁ / d) := (Nat.mul_div_cancel' hd1).symm
      _ = d * (x₂ / d) := by rw [heq]
      _ = x₂ := Nat.mul_div_cancel' hd2
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hy
    obtain ⟨⟨hy1, hyn⟩, hBy⟩ := hy
    refine ⟨d * y, ?_, Nat.mul_div_cancel_left y hd⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' (by omega)), ?_⟩, ?_, dvd_mul_right d y⟩
    · exact (Nat.le_div_iff_mul_le hd).mp hyn |> fun h => by rwa [mul_comm] at h
    · intro p hp hpd
      have hpr := hB p hp
      rcases hpr.dvd_mul.mp hpd with h1 | h2
      · exact hcop p hp h1
      · exact hBy p hp h2

                                                                                           
theorem rankin_moment_bound {B : Finset ℕ} (hB_prime : ∀ p ∈ B, Nat.Prime p) (hB_ne : B.Nonempty)
    {k M : ℕ} (_hk : 1 ≤ k) (hM : 2 ≤ M) (_hB_lt : ∀ p ∈ B, p < M)
    {C : ℝ} (hC0 : 0 ≤ C) (hC_lt : C < (M : ℝ) - 1)
    (hC_tail : ∑ i ∈ Finset.range k, (1 + 1 / ((M : ℝ) - 1)) ^ i ≤ C) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ, ∀ t : ℝ, 0 < t →
      ((((Finset.Icc 1 n).filter fun x => (∀ p ∈ B, ¬ p ∣ x) ∧ rho x ≤ t).card : ℝ) ≤
        t ^ k * ((∏ p ∈ B, (1 - 1 / (p : ℝ))) *
          (∏ p ∈ ((Finset.range M).filter fun p => p.Prime ∧ p ∉ B),
            (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ))) *
          (1 - C / ((M : ℝ) - 1))⁻¹ * (n : ℝ) + E * Real.sqrt (n : ℝ))) := by
  let g : ℕ → ℝ := fun p => (1 - 1 / (p : ℝ))⁻¹ ^ k - 1
  have hg_nonneg : ∀ p : ℕ, p.Prime → 0 ≤ g p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hinv : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
      rw [one_le_inv₀ (by rw [sub_pos, div_lt_one (by positivity)]; linarith)]
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
    have := one_le_pow₀ (n := k) hinv
    dsimp [g]; linarith
  let P_small := (Finset.range M).filter fun p => p.Prime ∧ p ∉ B
  let E_err : ℝ := (2 : ℝ) ^ B.card *
    (∏ p ∈ P_small, (1 + g p / Real.sqrt (p : ℝ))) *
    Real.exp (3 * C / Real.sqrt ((M : ℝ) - 1))
  have hE_nonneg : 0 ≤ E_err := by
    apply mul_nonneg (mul_nonneg (by positivity) _) (Real.exp_pos _).le
    apply Finset.prod_nonneg
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2.1
    have := hg_nonneg p hpr
    positivity
  refine ⟨E_err, hE_nonneg, fun n t ht => ?_⟩
  let X_B := (Finset.Icc 1 n).filter fun x => ∀ p ∈ B, ¬ p ∣ x
  let X_bad := (Finset.Icc 1 n).filter fun x => (∀ p ∈ B, ¬ p ∣ x) ∧ rho x ≤ t
                                      
  have hmarkov : (X_bad.card : ℝ) ≤ t ^ k * ∑ x ∈ X_B, (rho x)⁻¹ ^ k := by
    have h1 : (X_bad.card : ℝ) ≤ ∑ x ∈ X_bad, t ^ k * (rho x)⁻¹ ^ k := by
      calc (X_bad.card : ℝ) = ∑ _x ∈ X_bad, (1 : ℝ) := by simp
        _ ≤ ∑ x ∈ X_bad, t ^ k * (rho x)⁻¹ ^ k := by
            apply Finset.sum_le_sum
            intro x hx
            have hx1 : 0 < x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
            have hrho_pos : 0 < rho x := rho_pos hx1
            have hrho_le : rho x ≤ t := (Finset.mem_filter.mp hx).2.2
            have hdiv : 1 ≤ t * (rho x)⁻¹ := by
              rw [← div_eq_mul_inv, one_le_div hrho_pos]; exact hrho_le
            calc (1 : ℝ) = 1 ^ k := by simp
              _ ≤ (t * (rho x)⁻¹) ^ k := pow_le_pow_left₀ (by norm_num) hdiv k
              _ = t ^ k * (rho x)⁻¹ ^ k := mul_pow _ _ _
    rw [← Finset.mul_sum] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [X_bad, X_B, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    · intro x _ _
      exact pow_nonneg (inv_nonneg.mpr (by
        by_cases hx0 : x = 0
        · simp [rho, hx0]
        · exact (rho_pos (Nat.pos_of_ne_zero hx0)).le)) k
                                                                      
  let P_n := (Finset.Icc 1 n).filter fun p => p.Prime ∧ p ∉ B
  have hsum_expand : ∑ x ∈ X_B, (rho x)⁻¹ ^ k ≤
      ∑ S ∈ P_n.powerset, (∏ p ∈ S, g p) * ((X_B.filter fun x => (∏ p ∈ S, p) ∣ x).card : ℝ) := by
    have hpt : ∀ x ∈ X_B, (rho x)⁻¹ ^ k =
        ∑ S ∈ P_n.powerset, if (∏ p ∈ S, p) ∣ x then ∏ p ∈ S, g p else 0 := by
      intro x hx
      have hx_mem := Finset.mem_filter.mp hx
      have hx_pos : 0 < x := (Finset.mem_Icc.mp hx_mem.1).1
      have hx_le : x ≤ n := (Finset.mem_Icc.mp hx_mem.1).2
      rw [rho_eq_prod hx_pos, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
      have h1add : ∏ p ∈ x.primeFactors, (1 - 1 / (p : ℝ))⁻¹ ^ k =
          ∏ p ∈ x.primeFactors, (1 + g p) := by
        apply Finset.prod_congr rfl; intro p _; dsimp [g]; ring
      rw [h1add, Finset.prod_one_add]
      have hpf_sub : x.primeFactors ⊆ P_n := by
        intro p hp
        simp only [P_n, Finset.mem_filter, Finset.mem_Icc]
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        refine ⟨⟨hpr.one_lt.le, (Nat.le_of_dvd hx_pos hdvd).trans hx_le⟩, hpr, ?_⟩
        intro hpB
        exact hx_mem.2 p hpB hdvd
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext S
        simp only [Finset.mem_powerset, Finset.mem_filter]
        constructor
        · intro hS
          refine ⟨hS.trans hpf_sub, ?_⟩
          exact (Finset.prod_dvd_prod_of_subset _ _ _ hS).trans (Nat.prod_primeFactors_dvd x)
        · rintro ⟨hSP, hdvd⟩
          intro p hpS
          have hpr := (Finset.mem_filter.mp (hSP hpS)).2.1
          have hpx : p ∣ x := (Finset.dvd_prod_of_mem _ hpS).trans hdvd
          exact Nat.mem_primeFactors.mpr ⟨hpr, hpx, hx_pos.ne'⟩
      · intro _ _; rfl
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
                                                           
  have hdiv_bound : ∀ S ∈ P_n.powerset,
      (∏ p ∈ S, g p) * ((X_B.filter fun x => (∏ p ∈ S, p) ∣ x).card : ℝ) ≤
        (∏ p ∈ B, (1 - 1 / (p : ℝ))) * (n : ℝ) * (∏ p ∈ S, (g p / (p : ℝ))) +
        (2 : ℝ) ^ B.card * Real.sqrt (n : ℝ) * (∏ p ∈ S, (g p / Real.sqrt (p : ℝ))) := by
    intro S hS
    have hSP : S ⊆ P_n := Finset.mem_powerset.mp hS
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hSP hp)).2.1
    have hgS_nonneg : 0 ≤ ∏ p ∈ S, g p :=
      Finset.prod_nonneg fun p hp => hg_nonneg p (hS_prime p hp)
    set d := ∏ p ∈ S, p
    have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hS_prime p hp).pos
    have hcop : ∀ p ∈ B, ¬ p ∣ d := by
      intro p hpB hpd
      have hpr := hB_prime p hpB
      obtain ⟨q, hqS, hpq⟩ := (hpr.prime.dvd_finsetProd_iff id).mp hpd
      have hqpr := hS_prime q hqS
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq
      exact (Finset.mem_filter.mp (hSP hqS)).2.2 (heq ▸ hpB)
    have hcard_eq : (X_B.filter fun x => d ∣ x).card = coprimeCount (n / d) B := by
      have heq : X_B.filter (fun x => d ∣ x) =
          (Finset.Icc 1 n).filter fun x => (∀ p ∈ B, ¬ p ∣ x) ∧ d ∣ x := by
        ext x; simp [X_B, and_assoc]
      rw [heq]
      exact card_coprime_filter_dvd hd_pos hB_prime hcop
    rw [hcard_eq]
    have hprod_div : (∏ p ∈ S, g p) / (d : ℝ) = ∏ p ∈ S, (g p / (p : ℝ)) := by
      rw [Finset.prod_div_distrib]; simp [d, Nat.cast_prod]
    have hprod_sqrt : (∏ p ∈ S, g p) / Real.sqrt (d : ℝ) = ∏ p ∈ S, (g p / Real.sqrt (p : ℝ)) := by
      rw [Finset.prod_div_distrib]
      congr 1
      have hsq : Real.sqrt (d : ℝ) = ∏ p ∈ S, Real.sqrt (p : ℝ) := by
        simp only [d, Nat.cast_prod]
        clear hprod_div hcard_eq hcop hd_pos hgS_nonneg hS_prime hSP hS
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.sqrt_mul (by positivity), ih]
      exact hsq
    have hB_nonneg : 0 ≤ ∏ p ∈ B, (1 - 1 / (p : ℝ)) := prod_one_sub_inv_nonneg hB_prime
    by_cases hnd : n / d = 0
    · rw [hnd, coprimeCount_zero, Nat.cast_zero, mul_zero]
      have h1 : 0 ≤ ∏ p ∈ S, (g p / (p : ℝ)) :=
        Finset.prod_nonneg fun p hp => div_nonneg (hg_nonneg p (hS_prime p hp)) (by positivity)
      have h2 : 0 ≤ ∏ p ∈ S, (g p / Real.sqrt (p : ℝ)) :=
        Finset.prod_nonneg fun p hp => div_nonneg (hg_nonneg p (hS_prime p hp)) (by positivity)
      positivity
    · have hnd_pos : 1 ≤ n / d := Nat.pos_of_ne_zero hnd
      have hdn : d ≤ n := by
        have := Nat.div_pos_iff.mp hnd_pos; exact this.2
      have hleg := coprimeCount_nat_legendre_le hB_prime hB_ne (n / d)
      have h1 : (coprimeCount (n / d) B : ℝ) ≤
          ((n / d : ℕ) : ℝ) * (∏ p ∈ B, (1 - 1 / (p : ℝ))) + (2 : ℝ) ^ B.card := by
        have := (abs_le.mp hleg).2; linarith
      have hfloor : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) :=
        Nat.cast_div_le
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / (d : ℝ)) := by
        rw [Real.one_le_sqrt, one_le_div (by exact_mod_cast hd_pos)]
        exact_mod_cast hdn
      have hsqrt_div : Real.sqrt ((n : ℝ) / (d : ℝ)) = Real.sqrt (n : ℝ) / Real.sqrt (d : ℝ) :=
        Real.sqrt_div (Nat.cast_nonneg n) (d : ℝ)
      have h2 : (coprimeCount (n / d) B : ℝ) ≤
          (∏ p ∈ B, (1 - 1 / (p : ℝ))) * ((n : ℝ) / (d : ℝ)) +
          (2 : ℝ) ^ B.card * (Real.sqrt (n : ℝ) / Real.sqrt (d : ℝ)) := by
        rw [← hsqrt_div]
        have ha : ((n / d : ℕ) : ℝ) * (∏ p ∈ B, (1 - 1 / (p : ℝ))) ≤
            (∏ p ∈ B, (1 - 1 / (p : ℝ))) * ((n : ℝ) / (d : ℝ)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hfloor hB_nonneg
        have hb : (2 : ℝ) ^ B.card ≤ (2 : ℝ) ^ B.card * Real.sqrt ((n : ℝ) / (d : ℝ)) := by
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) B.card]
        linarith
      calc (∏ p ∈ S, g p) * (coprimeCount (n / d) B : ℝ)
          ≤ (∏ p ∈ S, g p) * ((∏ p ∈ B, (1 - 1 / (p : ℝ))) * ((n : ℝ) / (d : ℝ)) +
              (2 : ℝ) ^ B.card * (Real.sqrt (n : ℝ) / Real.sqrt (d : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 hgS_nonneg
        _ = (∏ p ∈ B, (1 - 1 / (p : ℝ))) * (n : ℝ) * ((∏ p ∈ S, g p) / (d : ℝ)) +
            (2 : ℝ) ^ B.card * Real.sqrt (n : ℝ) * ((∏ p ∈ S, g p) / Real.sqrt (d : ℝ)) := by ring
        _ = _ := by rw [hprod_div, hprod_sqrt]
                                                                       
  have hsum_factored : ∑ x ∈ X_B, (rho x)⁻¹ ^ k ≤
      (∏ p ∈ B, (1 - 1 / (p : ℝ))) * (n : ℝ) * (∏ p ∈ P_n, (1 + g p / (p : ℝ))) +
      (2 : ℝ) ^ B.card * Real.sqrt (n : ℝ) * (∏ p ∈ P_n, (1 + g p / Real.sqrt (p : ℝ))) := by
    calc ∑ x ∈ X_B, (rho x)⁻¹ ^ k
        ≤ ∑ S ∈ P_n.powerset, ((∏ p ∈ B, (1 - 1 / (p : ℝ))) * (n : ℝ) * (∏ p ∈ S, (g p / (p : ℝ))) +
            (2 : ℝ) ^ B.card * Real.sqrt (n : ℝ) * (∏ p ∈ S, (g p / Real.sqrt (p : ℝ)))) :=
          hsum_expand.trans (Finset.sum_le_sum hdiv_bound)
      _ = (∏ p ∈ B, (1 - 1 / (p : ℝ))) * (n : ℝ) * (∑ S ∈ P_n.powerset, ∏ p ∈ S, (g p / (p : ℝ))) +
          (2 : ℝ) ^ B.card * Real.sqrt (n : ℝ) *
            (∑ S ∈ P_n.powerset, ∏ p ∈ S, (g p / Real.sqrt (p : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [← Finset.prod_one_add, ← Finset.prod_one_add]
                                                                  
  let P_n_sm := P_n.filter (· < M)
  let P_n_bg := P_n.filter (fun p => ¬ p < M)
  have hPn_split : ∀ f : ℕ → ℝ, ∏ p ∈ P_n, f p = (∏ p ∈ P_n_sm, f p) * (∏ p ∈ P_n_bg, f p) := by
    intro f
    rw [← Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq]
  have hsm_sub : P_n_sm ⊆ P_small := by
    intro p hp
    simp only [P_n_sm, P_n, P_small, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨hp.2, hp.1.2⟩
  have hbg_sub : P_n_bg ⊆ Finset.Icc M n := by
    intro p hp
    simp only [P_n_bg, P_n, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨Nat.le_of_not_lt hp.2, hp.1.1.2⟩
  have hg_tail : ∀ p ∈ P_n_bg, g p ≤ C / ((p : ℝ) - 1) := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    have hge : M ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    have hinv : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have : (p : ℝ) ≠ 0 := by linarith
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    dsimp [g]; rw [hinv]
    exact pow_one_add_inv_pred_sub_one_le hM hC_tail hge
                             
  have hmain_prod : ∏ p ∈ P_n, (1 + g p / (p : ℝ)) ≤
      (∏ p ∈ P_small, (1 + g p / (p : ℝ))) * (1 - C / ((M : ℝ) - 1))⁻¹ := by
    rw [hPn_split]
    have hsm_le : ∏ p ∈ P_n_sm, (1 + g p / (p : ℝ)) ≤ ∏ p ∈ P_small, (1 + g p / (p : ℝ)) := by
      rw [← Finset.prod_sdiff hsm_sub]
      have hge1 : 1 ≤ ∏ p ∈ P_small \ P_n_sm, (1 + g p / (p : ℝ)) := by
        apply Finset.one_le_prod₀
        intro p hp
        have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
        have := hg_nonneg p hpr
        have : 0 ≤ g p / (p : ℝ) := by positivity
        linarith
      have hpos : 0 ≤ ∏ p ∈ P_n_sm, (1 + g p / (p : ℝ)) := by
        apply Finset.prod_nonneg
        intro p hp
        have hpr := (Finset.mem_filter.mp (hsm_sub hp)).2.1
        have := hg_nonneg p hpr
        have : 0 ≤ g p / (p : ℝ) := by positivity
        linarith
      nlinarith
    have hbg_le : ∏ p ∈ P_n_bg, (1 + g p / (p : ℝ)) ≤ (1 - C / ((M : ℝ) - 1))⁻¹ := by
      have h1 : ∏ p ∈ P_n_bg, (1 + g p / (p : ℝ)) ≤
          ∏ p ∈ P_n_bg, Real.exp (C / (((p : ℝ) - 1) * (p : ℝ))) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
          have := hg_nonneg p hpr
          have : 0 ≤ g p / (p : ℝ) := by positivity
          linarith
        · intro p hp
          have hle := hg_tail p hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1.pos
          have h2 : g p / (p : ℝ) ≤ C / (((p : ℝ) - 1) * (p : ℝ)) := by
            calc g p / (p : ℝ) ≤ (C / ((p : ℝ) - 1)) / (p : ℝ) :=
                  div_le_div_of_nonneg_right hle hp_pos.le
              _ = C / (((p : ℝ) - 1) * (p : ℝ)) := div_div _ _ _
          calc 1 + g p / (p : ℝ) ≤ 1 + C / (((p : ℝ) - 1) * (p : ℝ)) := by linarith
            _ ≤ Real.exp (C / (((p : ℝ) - 1) * (p : ℝ))) := by
                have := Real.add_one_le_exp (C / (((p : ℝ) - 1) * (p : ℝ))); linarith
      rw [← Real.exp_sum] at h1
      have hsum_le : ∑ p ∈ P_n_bg, C / (((p : ℝ) - 1) * (p : ℝ)) ≤ C / ((M : ℝ) - 1) := by
        calc ∑ p ∈ P_n_bg, C / (((p : ℝ) - 1) * (p : ℝ))
            ≤ ∑ m ∈ Finset.Icc M n, C / (((m : ℝ) - 1) * (m : ℝ)) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg hbg_sub
              intro m hm _
              have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM.trans (Finset.mem_Icc.mp hm).1
              have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
              positivity
          _ = C * ∑ m ∈ Finset.Icc M n, (1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ)) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
          _ ≤ C * (1 / ((M : ℝ) - 1)) := by
              apply mul_le_mul_of_nonneg_left _ hC0
              by_cases hMn : M ≤ n
              · have htele := sum_inv_mul_succ (a := M - 1) (b := n - 1) (by omega) (by omega)
                have hbij : ∑ m ∈ Finset.Icc M n, (1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ)) =
                    ∑ j ∈ Finset.Icc (M - 1) (n - 1), (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) := by
                  refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
                  · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
                  · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
                  · intro j hj; simp only [Finset.mem_Icc] at hj
                    refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro m hm
                    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
                    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1]; simp
                    rw [hsub]; ring_nf
                rw [hbij, htele]
                have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ M)]; simp
                rw [hMsub]
                have : 0 ≤ (1 : ℝ) / (((n - 1 : ℕ) : ℝ) + 1) := by positivity
                linarith
              · rw [Finset.Icc_eq_empty hMn, Finset.sum_empty]
                have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
                have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by linarith
                positivity
          _ = C / ((M : ℝ) - 1) := by ring
      have hxlt : C / ((M : ℝ) - 1) < 1 := by
        have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by linarith
        exact (div_lt_one hM1).mpr hC_lt
      exact (h1.trans (Real.exp_le_exp.mpr hsum_le)).trans (exp_le_inv_one_sub hxlt)
    have hsm_pos : 0 ≤ ∏ p ∈ P_small, (1 + g p / (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpr := (Finset.mem_filter.mp hp).2.1
      have := hg_nonneg p hpr
      have : 0 ≤ g p / (p : ℝ) := by positivity
      linarith
    have hbg_pos : 0 ≤ ∏ p ∈ P_n_bg, (1 + g p / (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      have := hg_nonneg p hpr
      have : 0 ≤ g p / (p : ℝ) := by positivity
      linarith
    exact mul_le_mul hsm_le hbg_le hbg_pos hsm_pos
                              
  have herr_prod : ∏ p ∈ P_n, (1 + g p / Real.sqrt (p : ℝ)) ≤
      (∏ p ∈ P_small, (1 + g p / Real.sqrt (p : ℝ))) *
        Real.exp (3 * C / Real.sqrt ((M : ℝ) - 1)) := by
    rw [hPn_split]
    have hsm_le : ∏ p ∈ P_n_sm, (1 + g p / Real.sqrt (p : ℝ)) ≤
        ∏ p ∈ P_small, (1 + g p / Real.sqrt (p : ℝ)) := by
      rw [← Finset.prod_sdiff hsm_sub]
      have hge1 : 1 ≤ ∏ p ∈ P_small \ P_n_sm, (1 + g p / Real.sqrt (p : ℝ)) := by
        apply Finset.one_le_prod₀
        intro p hp
        have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
        have := hg_nonneg p hpr
        have : 0 ≤ g p / Real.sqrt (p : ℝ) := by positivity
        linarith
      have hpos : 0 ≤ ∏ p ∈ P_n_sm, (1 + g p / Real.sqrt (p : ℝ)) := by
        apply Finset.prod_nonneg
        intro p hp
        have hpr := (Finset.mem_filter.mp (hsm_sub hp)).2.1
        have := hg_nonneg p hpr
        have : 0 ≤ g p / Real.sqrt (p : ℝ) := by positivity
        linarith
      nlinarith
    have hbg_le : ∏ p ∈ P_n_bg, (1 + g p / Real.sqrt (p : ℝ)) ≤
        Real.exp (3 * C / Real.sqrt ((M : ℝ) - 1)) := by
      have h1 : ∏ p ∈ P_n_bg, (1 + g p / Real.sqrt (p : ℝ)) ≤
          ∏ p ∈ P_n_bg, Real.exp (C / (((p : ℝ) - 1) * Real.sqrt (p : ℝ))) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
          have := hg_nonneg p hpr
          have : 0 ≤ g p / Real.sqrt (p : ℝ) := by positivity
          linarith
        · intro p hp
          have hle := hg_tail p hp
          have h2 : g p / Real.sqrt (p : ℝ) ≤ C / (((p : ℝ) - 1) * Real.sqrt (p : ℝ)) := by
            calc g p / Real.sqrt (p : ℝ) ≤ (C / ((p : ℝ) - 1)) / Real.sqrt (p : ℝ) :=
                  div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
              _ = C / (((p : ℝ) - 1) * Real.sqrt (p : ℝ)) := div_div _ _ _
          calc 1 + g p / Real.sqrt (p : ℝ)
              ≤ 1 + C / (((p : ℝ) - 1) * Real.sqrt (p : ℝ)) := by linarith
            _ ≤ Real.exp (C / (((p : ℝ) - 1) * Real.sqrt (p : ℝ))) := by
                have := Real.add_one_le_exp (C / (((p : ℝ) - 1) * Real.sqrt (p : ℝ))); linarith
      rw [← Real.exp_sum] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      calc ∑ p ∈ P_n_bg, C / (((p : ℝ) - 1) * Real.sqrt (p : ℝ))
          ≤ ∑ m ∈ Finset.Icc M n, C / (((m : ℝ) - 1) * Real.sqrt (m : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hbg_sub
            intro m hm _
            have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM.trans (Finset.mem_Icc.mp hm).1
            have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
            positivity
        _ = C * ∑ m ∈ Finset.Icc M n, (1 : ℝ) / (((m : ℝ) - 1) * Real.sqrt (m : ℝ)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
        _ ≤ C * (3 / Real.sqrt ((M : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_pred_mul_sqrt_le hM) hC0
        _ = 3 * C / Real.sqrt ((M : ℝ) - 1) := by ring
    have hsm_pos : 0 ≤ ∏ p ∈ P_small, (1 + g p / Real.sqrt (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpr := (Finset.mem_filter.mp hp).2.1
      have := hg_nonneg p hpr
      have : 0 ≤ g p / Real.sqrt (p : ℝ) := by positivity
      linarith
    have hbg_pos : 0 ≤ ∏ p ∈ P_n_bg, (1 + g p / Real.sqrt (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      have := hg_nonneg p hpr
      have : 0 ≤ g p / Real.sqrt (p : ℝ) := by positivity
      linarith
    exact mul_le_mul hsm_le hbg_le hbg_pos hsm_pos
                     
  refine hmarkov.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hB_nonneg : 0 ≤ ∏ p ∈ B, (1 - 1 / (p : ℝ)) := prod_one_sub_inv_nonneg hB_prime
  have hterm1 : (∏ p ∈ B, (1 - 1 / (p : ℝ))) * (n : ℝ) * (∏ p ∈ P_n, (1 + g p / (p : ℝ))) ≤
      (∏ p ∈ B, (1 - 1 / (p : ℝ))) * (∏ p ∈ P_small, (1 + g p / (p : ℝ))) *
        (1 - C / ((M : ℝ) - 1))⁻¹ * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hmain_prod (mul_nonneg hB_nonneg (Nat.cast_nonneg n))
    linarith
  have hterm2 : (2 : ℝ) ^ B.card * Real.sqrt (n : ℝ) *
        (∏ p ∈ P_n, (1 + g p / Real.sqrt (p : ℝ))) ≤ E_err * Real.sqrt (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left herr_prod (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ B.card * Real.sqrt (n : ℝ))
    dsimp [E_err]; linarith
  exact hsum_factored.trans (add_le_add hterm1 hterm2)

                                                                             

private lemma check_prod_ge5_k8 : prodUbList 8 10000 (primesInIcoList 5 100) ≤ 36509 := by decide
private lemma check_prod_ge7_k12 : prodUbList 12 10000 (primesInIcoList 7 100) ≤ 29889 := by decide
private lemma check_prod_ge3_k8 : prodUbList 8 10000 (primesInIcoList 3 100) ≤ 336140 := by decide
private lemma check_sum_5_100 : sumInvSqUbList 1000000 (primesInIcoList 5 100) ≤ 89330 := by decide
private lemma check_sum_17_150 : sumInvSqUbList 1000000 (primesInIcoList 17 150) ≤ 15458 := by decide
private lemma check_sum_150_300 : sumInvSqUbList 1000000 (primesInIcoList 150 300) ≤ 629 := by decide

private lemma sum_inv_sq_17_300_le :
    ∑ p ∈ (Finset.Ico 17 300).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 16087 / 1000000 := by
  have hpart : (Finset.Ico 17 300).filter Nat.Prime =
      (Finset.Ico 17 150).filter Nat.Prime ∪ (Finset.Ico 150 300).filter Nat.Prime := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr⟩
      by_cases h : p < 150
      · left; exact ⟨⟨h1, h⟩, hpr⟩
      · right; exact ⟨⟨by omega, h2⟩, hpr⟩
    · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩) <;> exact ⟨⟨by omega, by omega⟩, hpr⟩
  have hdisj : Disjoint ((Finset.Ico 17 150).filter Nat.Prime) ((Finset.Ico 150 300).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have h1 := sum_inv_sq_primesIco_le (by norm_num : 0 < 1000000) check_sum_17_150
  have h2 := sum_inv_sq_primesIco_le (by norm_num : 0 < 1000000) check_sum_150_300
  linarith

private lemma tail_k8_M100 :
    ∑ i ∈ Finset.range 8, (1 + 1 / ((100 : ℝ) - 1)) ^ i ≤ (9 : ℝ) := by
  norm_num [Finset.sum_range_succ]

private lemma tail_k12_M100 :
    ∑ i ∈ Finset.range 12, (1 + 1 / ((100 : ℝ) - 1)) ^ i ≤ (13 : ℝ) := by
  norm_num [Finset.sum_range_succ]

set_option maxRecDepth 4096 in
                                                                                        
lemma rankin_C6_k8 :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ, ∀ t : ℝ, 0 < t →
      ((((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ t).card : ℝ) ≤
        (41 / 30 : ℝ) * t ^ 8 * (n : ℝ) + E * Real.sqrt (n : ℝ)) := by
  classical
  have hB_pr : ∀ p ∈ ({2, 3} : Finset ℕ), Nat.Prime p := by
    intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num
  have hB_lt : ∀ p ∈ ({2, 3} : Finset ℕ), p < 100 := by
    intro p hp; simp at hp; omega
  obtain ⟨E0, hE0, hbound⟩ := rankin_moment_bound hB_pr (by simp) (k := 8) (M := 100)
    (by omega) (by omega) hB_lt (C := 9) (by norm_num) (by norm_num) tail_k8_M100
  refine ⟨E0, hE0, fun n t ht => ?_⟩
  by_cases ht1 : t ≤ 1
  · have hb := hbound n t ht
    have hfilt : ((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ t).card =
        ((Finset.Icc 1 n).filter fun x => (∀ p ∈ ({2, 3} : Finset ℕ), ¬ p ∣ x) ∧ rho x ≤ t).card := by
      congr 1; ext x; simp
    rw [hfilt]
    have hprod_B : ∏ p ∈ ({2, 3} : Finset ℕ), (1 - 1 / (p : ℝ)) = 1 / 3 := by
      rw [Finset.prod_pair (by norm_num)]; norm_num
    have hset_eq : ((Finset.range 100).filter fun p => p.Prime ∧ p ∉ ({2, 3} : Finset ℕ)) =
        (Finset.Ico 5 100).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hlt, hpr, h2, h3⟩
        have := hpr.two_le
        refine ⟨⟨?_, hlt⟩, hpr⟩
        by_contra hlt5
        interval_cases p <;> (try norm_num at hpr) <;> (try contradiction)
      · rintro ⟨⟨hge5, hlt⟩, hpr⟩
        exact ⟨hlt, hpr, by omega, by omega⟩
    rw [hprod_B, hset_eq] at hb
    have hpub := prod_primesIco_le_of_prodUb (by norm_num : 0 < 10000) check_prod_ge5_k8
    have hinv : (1 - (9 : ℝ) / (((100 : ℕ) : ℝ) - 1))⁻¹ = 11 / 10 := by norm_num
    rw [hinv] at hb
    have ht8_le1 : t ^ 8 ≤ 1 := pow_le_one₀ ht.le ht1
    have hcoeff : (1 / 3 : ℝ) * (∏ p ∈ (Finset.Ico 5 100).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 8 - 1) / (p : ℝ))) * (11 / 10 : ℝ) ≤ 41 / 30 := by
      have : (36509 : ℝ) / 10000 * (11 / 10) ≤ 41 / 10 := by norm_num
      linarith
    have hmain_le : t ^ 8 * ((1 / 3 : ℝ) *
        (∏ p ∈ (Finset.Ico 5 100).filter Nat.Prime,
          (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 8 - 1) / (p : ℝ))) * (11 / 10 : ℝ) * (n : ℝ)) ≤
        (41 / 30 : ℝ) * t ^ 8 * (n : ℝ) := by
      have : 0 ≤ t ^ 8 * (n : ℝ) := by positivity
      nlinarith
    have herr_le : t ^ 8 * (E0 * Real.sqrt (n : ℝ)) ≤ E0 * Real.sqrt (n : ℝ) := by
      nlinarith [mul_nonneg hE0 (Real.sqrt_nonneg (n : ℝ))]
    rw [mul_add] at hb
    have hcard_eq :
        (((Finset.Icc 1 n).filter fun x => (∀ p ∈ ({2, 3} : Finset ℕ), ¬ p ∣ x) ∧ rho x ≤ t).card : ℝ) ≤
        t ^ 8 * ((1 / 3 : ℝ) *
          (∏ p ∈ (Finset.Ico 5 100).filter Nat.Prime,
            (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 8 - 1) / (p : ℝ))) * (11 / 10 : ℝ) * (n : ℝ)) +
        t ^ 8 * (E0 * Real.sqrt (n : ℝ)) := by
      refine le_trans (le_of_eq ?_) hb
      congr 2
    linarith
  · push Not at ht1
    have hcard : (((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ t).card : ℝ) ≤ (n : ℝ) := by
      have hle : ((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ t).card ≤ n := by
        calc _ ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
          _ = n := by simp
      exact_mod_cast hle
    have ht8 : (1 : ℝ) ≤ t ^ 8 := one_le_pow₀ ht1.le
    have : 0 ≤ E0 * Real.sqrt (n : ℝ) := mul_nonneg hE0 (Real.sqrt_nonneg _)
    nlinarith

                                                                                   
lemma rankin_C30_k12 :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ,
      ((((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ ¬ 5 ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)).card : ℝ) ≤
        (3 / 100 : ℝ) * (n : ℝ) + E * Real.sqrt (n : ℝ)) := by
  classical
  have hB_pr : ∀ p ∈ ({2, 3, 5} : Finset ℕ), Nat.Prime p := by
    intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num
  have hB_lt : ∀ p ∈ ({2, 3, 5} : Finset ℕ), p < 100 := by
    intro p hp; simp at hp; omega
  obtain ⟨E0, hE0, hbound⟩ := rankin_moment_bound hB_pr (by simp) (k := 12) (M := 100)
    (by omega) (by omega) hB_lt (C := 13) (by norm_num) (by norm_num) tail_k12_M100
  refine ⟨E0, hE0, fun n => ?_⟩
  have hfilt : ((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ ¬ 5 ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)) =
      ((Finset.Icc 1 n).filter fun x => (∀ p ∈ ({2, 3, 5} : Finset ℕ), ¬ p ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)) := by
    ext x; simp [and_assoc]
  rw [hfilt]
  have hb := hbound n (3 / 4 : ℝ) (by norm_num)
  have hprod_B : ∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 - 1 / (p : ℝ)) = 4 / 15 := by
    rw [Finset.prod_insert (by simp), Finset.prod_pair (by norm_num)]; norm_num
  have hset_eq : ((Finset.range 100).filter fun p => p.Prime ∧ p ∉ ({2, 3, 5} : Finset ℕ)) =
      (Finset.Ico 7 100).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨hlt, hpr, h2, h3, h5⟩
      have := hpr.two_le
      refine ⟨⟨?_, hlt⟩, hpr⟩
      by_contra hlt7
      interval_cases p <;> (try norm_num at hpr) <;> (try contradiction)
    · rintro ⟨⟨hge7, hlt⟩, hpr⟩
      exact ⟨hlt, hpr, by omega, by omega, by omega⟩
  rw [hprod_B, hset_eq] at hb
  have hpub := prod_primesIco_le_of_prodUb (by norm_num : 0 < 10000) check_prod_ge7_k12
  have hinv : (1 - (13 : ℝ) / (((100 : ℕ) : ℝ) - 1))⁻¹ = 99 / 86 := by norm_num
  rw [hinv] at hb
  have hcoeff : (3 / 4 : ℝ) ^ 12 * ((4 / 15 : ℝ) *
      (∏ p ∈ (Finset.Ico 7 100).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 12 - 1) / (p : ℝ))) * (99 / 86 : ℝ)) ≤ 3 / 100 := by
    have : (3 / 4 : ℝ) ^ 12 * ((4 / 15 : ℝ) * ((29889 : ℝ) / 10000) * (99 / 86 : ℝ)) ≤ 3 / 100 := by
      norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 12]
  have herr_le : (3 / 4 : ℝ) ^ 12 * (E0 * Real.sqrt (n : ℝ)) ≤ E0 * Real.sqrt (n : ℝ) := by
    have : (3 / 4 : ℝ) ^ 12 ≤ 1 := by norm_num
    nlinarith [mul_nonneg hE0 (Real.sqrt_nonneg (n : ℝ))]
  rw [mul_add] at hb
  have hmain_le : (3 / 4 : ℝ) ^ 12 * ((4 / 15 : ℝ) *
      (∏ p ∈ (Finset.Ico 7 100).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 12 - 1) / (p : ℝ))) * (99 / 86 : ℝ) * (n : ℝ)) ≤
      (3 / 100 : ℝ) * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)
    linarith
  have hb' : (((Finset.Icc 1 n).filter fun x => (∀ p ∈ ({2, 3, 5} : Finset ℕ), ¬ p ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)).card : ℝ) ≤
      (3 / 4 : ℝ) ^ 12 * ((4 / 15 : ℝ) *
        (∏ p ∈ (Finset.Ico 7 100).filter Nat.Prime,
          (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 12 - 1) / (p : ℝ))) * (99 / 86 : ℝ) * (n : ℝ)) +
      (3 / 4 : ℝ) ^ 12 * (E0 * Real.sqrt (n : ℝ)) := by
    refine le_trans (le_of_eq ?_) hb
    congr 2
  linarith

                                                                    
lemma rankin_odd_k8 :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ,
      ((((Finset.Icc 1 n).filter fun x => Odd x ∧ rho x ≤ (9 / 20 : ℝ)).card : ℝ) ≤
        (32 / 1000 : ℝ) * (n : ℝ) + E * Real.sqrt (n : ℝ)) := by
  classical
  have hB_pr : ∀ p ∈ ({2} : Finset ℕ), Nat.Prime p := by
    intro p hp; simp at hp; subst hp; norm_num
  have hB_lt : ∀ p ∈ ({2} : Finset ℕ), p < 100 := by
    intro p hp; simp at hp; omega
  obtain ⟨E0, hE0, hbound⟩ := rankin_moment_bound hB_pr (by simp) (k := 8) (M := 100)
    (by omega) (by omega) hB_lt (C := 9) (by norm_num) (by norm_num) tail_k8_M100
  refine ⟨E0, hE0, fun n => ?_⟩
  have hfilt : ((Finset.Icc 1 n).filter fun x => Odd x ∧ rho x ≤ (9 / 20 : ℝ)) =
      ((Finset.Icc 1 n).filter fun x => (∀ p ∈ ({2} : Finset ℕ), ¬ p ∣ x) ∧ rho x ≤ (9 / 20 : ℝ)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, forall_eq, Nat.odd_iff]
    constructor <;> rintro ⟨hx, h1, h2⟩ <;> refine ⟨hx, ?_, h2⟩ <;> omega
  rw [hfilt]
  have hb := hbound n (9 / 20 : ℝ) (by norm_num)
  have hprod_B : ∏ p ∈ ({2} : Finset ℕ), (1 - 1 / (p : ℝ)) = 1 / 2 := by
    simp; norm_num
  have hset_eq : ((Finset.range 100).filter fun p => p.Prime ∧ p ∉ ({2} : Finset ℕ)) =
      (Finset.Ico 3 100).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hpr, h2⟩
      have := hpr.two_le
      exact ⟨⟨by omega, hlt⟩, hpr⟩
    · rintro ⟨⟨hge3, hlt⟩, hpr⟩
      exact ⟨hlt, hpr, by omega⟩
  rw [hprod_B, hset_eq] at hb
  have hpub := prod_primesIco_le_of_prodUb (by norm_num : 0 < 10000) check_prod_ge3_k8
  have hinv : (1 - (9 : ℝ) / (((100 : ℕ) : ℝ) - 1))⁻¹ = 11 / 10 := by norm_num
  rw [hinv] at hb
  have hcoeff : (9 / 20 : ℝ) ^ 8 * ((1 / 2 : ℝ) *
      (∏ p ∈ (Finset.Ico 3 100).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 8 - 1) / (p : ℝ))) * (11 / 10 : ℝ)) ≤ 32 / 1000 := by
    have : (9 / 20 : ℝ) ^ 8 * ((1 / 2 : ℝ) * ((336140 : ℝ) / 10000) * (11 / 10 : ℝ)) ≤ 32 / 1000 := by
      norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20) 8]
  have herr_le : (9 / 20 : ℝ) ^ 8 * (E0 * Real.sqrt (n : ℝ)) ≤ E0 * Real.sqrt (n : ℝ) := by
    have : (9 / 20 : ℝ) ^ 8 ≤ 1 := by norm_num
    nlinarith [mul_nonneg hE0 (Real.sqrt_nonneg (n : ℝ))]
  rw [mul_add] at hb
  have hmain_le : (9 / 20 : ℝ) ^ 8 * ((1 / 2 : ℝ) *
      (∏ p ∈ (Finset.Ico 3 100).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 8 - 1) / (p : ℝ))) * (11 / 10 : ℝ) * (n : ℝ)) ≤
      (32 / 1000 : ℝ) * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)
    linarith
  have hb' : (((Finset.Icc 1 n).filter fun x => (∀ p ∈ ({2} : Finset ℕ), ¬ p ∣ x) ∧ rho x ≤ (9 / 20 : ℝ)).card : ℝ) ≤
      (9 / 20 : ℝ) ^ 8 * ((1 / 2 : ℝ) *
        (∏ p ∈ (Finset.Ico 3 100).filter Nat.Prime,
          (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 8 - 1) / (p : ℝ))) * (11 / 10 : ℝ) * (n : ℝ)) +
      (9 / 20 : ℝ) ^ 8 * (E0 * Real.sqrt (n : ℝ)) := by
    refine le_trans (le_of_eq ?_) hb
    congr 2
  linarith

                                                                                    
lemma subcase_1b_div5 (n : ℕ) :
    ((((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ 5 ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)).card : ℝ) ≤
      (5 / 100 : ℝ) * (n : ℝ) + 20000) := by
  classical
  let S_all := (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ 5 ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)
  let S7 := (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ 35 ∣ x
  let S11 := (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ 55 ∣ x
  let S13 := (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ 65 ∣ x
  let S_rem := (Finset.Icc 1 n).filter fun x =>
    (¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ 5 ∣ x ∧ ¬ 7 ∣ x ∧ ¬ 11 ∣ x ∧ ¬ 13 ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)
  have hsub : S_all ⊆ S7 ∪ S11 ∪ S13 ∪ S_rem := by
    intro x hx
    simp only [S_all, S7, S11, S13, S_rem, Finset.mem_union, Finset.mem_filter] at hx ⊢
    obtain ⟨hxI, ⟨h2, h3, h5⟩, hrho⟩ := hx
    by_cases h7 : 7 ∣ x
    · left; left; left; exact ⟨hxI, ⟨h2, h3⟩, Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h5 h7⟩
    · by_cases h11 : 11 ∣ x
      · left; left; right; exact ⟨hxI, ⟨h2, h3⟩, Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h5 h11⟩
      · by_cases h13 : 13 ∣ x
        · left; right; exact ⟨hxI, ⟨h2, h3⟩, Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h5 h13⟩
        · right; exact ⟨hxI, ⟨h2, h3, h5, h7, h11, h13⟩, hrho⟩
  have hB23_pr : ∀ p ∈ ({2, 3} : Finset ℕ), Nat.Prime p := by
    intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num
  have hB23_prod : ∏ p ∈ ({2, 3} : Finset ℕ), (1 - 1 / (p : ℝ)) = 1 / 3 := by
    rw [Finset.prod_pair (by norm_num)]; norm_num
  have hcount_d : ∀ d : ℕ, 0 < d → ¬ 2 ∣ d → ¬ 3 ∣ d →
      ((((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ d ∣ x).card : ℝ) ≤
        (n : ℝ) / (3 * (d : ℝ)) + 4) := by
    intro d hd h2d h3d
    have heq : ((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ d ∣ x).card =
        coprimeCount (n / d) {2, 3} := by
      have hcd := card_coprime_filter_dvd (n := n) hd hB23_pr
        (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption)
      convert hcd using 2
      ext x; simp
    rw [heq]
    have hleg := (abs_le.mp (coprimeCount_nat_legendre_le hB23_pr (by simp) (n / d))).2
    rw [hB23_prod] at hleg
    have hcard23 : (2 : ℝ) ^ ({2, 3} : Finset ℕ).card = 4 := by
      have : ({2, 3} : Finset ℕ).card = 2 := by decide
      rw [this]; norm_num
    rw [hcard23] at hleg
    have hfl : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := Nat.cast_div_le
    have hdiv : ((n : ℝ) / (d : ℝ)) * (1 / 3 : ℝ) = (n : ℝ) / (3 * (d : ℝ)) := by ring
    linarith
  have hS7 : (S7.card : ℝ) ≤ (n : ℝ) / 105 + 4 := by
    have h := hcount_d 35 (by norm_num) (by decide) (by decide)
    have h3 : (3 : ℝ) * ((35 : ℕ) : ℝ) = 105 := by norm_num
    rw [h3] at h; exact h
  have hS11 : (S11.card : ℝ) ≤ (n : ℝ) / 165 + 4 := by
    have h := hcount_d 55 (by norm_num) (by decide) (by decide)
    have h3 : (3 : ℝ) * ((55 : ℕ) : ℝ) = 165 := by norm_num
    rw [h3] at h; exact h
  have hS13 : (S13.card : ℝ) ≤ (n : ℝ) / 195 + 4 := by
    have h := hcount_d 65 (by norm_num) (by decide) (by decide)
    have h3 : (3 : ℝ) * ((65 : ℕ) : ℝ) = 195 := by norm_num
    rw [h3] at h; exact h
                                                                  
  have hSrem : (S_rem.card : ℝ) ≤ (29 / 1000 : ℝ) * (n : ℝ) + 19200 := by
    have hpt : ∀ x ∈ S_rem, (1 / 16 : ℝ) ≤
        ∑ p ∈ (Finset.Icc 17 n).filter Nat.Prime, if p ∣ x then (1 : ℝ) / (p : ℝ) else 0 := by
      intro x hx
      simp only [S_rem, Finset.mem_filter, Finset.mem_Icc] at hx
      obtain ⟨⟨hx1, hxn⟩, ⟨h2, h3, h5, h7, h11, h13⟩, hrho⟩ := hx
      have hx_pos : 0 < x := by omega
      have h5mem : 5 ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hx_pos.ne'⟩
      rw [rho_eq_prod hx_pos, ← Finset.mul_prod_erase _ _ h5mem] at hrho
      have hprod_le : ∏ p ∈ x.primeFactors.erase 5, (1 - 1 / (p : ℝ)) ≤ 15 / 16 := by
        have : (1 - 1 / ((5 : ℕ) : ℝ)) = 4 / 5 := by norm_num
        rw [this] at hrho; linarith
      have hbern := bernoulli_prod_one_sub (x.primeFactors.erase 5) (fun p => 1 / (p : ℝ))
        (fun p _ => by positivity) (fun p hp => by
          have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
          rw [div_le_one (by positivity)]; linarith)
      have hsum_ge : (1 / 16 : ℝ) ≤ ∑ p ∈ x.primeFactors.erase 5, (1 : ℝ) / (p : ℝ) := by linarith
      rw [← Finset.sum_filter]
      refine hsum_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
      intro p hp
      have hp_ne5 : p ≠ 5 := (Finset.mem_erase.mp hp).1
      have hp_pf : p ∈ x.primeFactors := Finset.mem_of_mem_erase hp
      have hpr := Nat.prime_of_mem_primeFactors hp_pf
      have hdvd := Nat.dvd_of_mem_primeFactors hp_pf
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨?_, (Nat.le_of_dvd hx_pos hdvd).trans hxn⟩, hpr⟩, hdvd⟩
      by_contra hlt17
      have hp2 := hpr.two_le
      interval_cases p <;> (try exact h2 hdvd) <;> (try exact h3 hdvd) <;> (try exact hp_ne5 rfl) <;>
        (try exact h7 hdvd) <;> (try exact h11 hdvd) <;> (try exact h13 hdvd) <;> (try norm_num at hpr)
    have hsum1 : (1 / 16 : ℝ) * (S_rem.card : ℝ) ≤
        ∑ p ∈ (Finset.Icc 17 n).filter Nat.Prime,
          ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ) := by
      calc (1 / 16 : ℝ) * (S_rem.card : ℝ)
          = ∑ _x ∈ S_rem, (1 / 16 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ S_rem, ∑ p ∈ (Finset.Icc 17 n).filter Nat.Prime,
              if p ∣ x then (1 : ℝ) / (p : ℝ) else 0 := Finset.sum_le_sum hpt
        _ = ∑ p ∈ (Finset.Icc 17 n).filter Nat.Prime,
              ∑ x ∈ S_rem, if p ∣ x then (1 : ℝ) / (p : ℝ) else 0 := Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro p _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
                          
    let P_lo := ((Finset.Icc 17 n).filter Nat.Prime).filter (· < 300)
    let P_hi := ((Finset.Icc 17 n).filter Nat.Prime).filter (fun p => ¬ p < 300)
    have hsplit : ∑ p ∈ (Finset.Icc 17 n).filter Nat.Prime,
          ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ) =
        (∑ p ∈ P_lo, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ)) +
        (∑ p ∈ P_hi, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ)) := by
      rw [← Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _),
        Finset.filter_union_filter_not_eq]
    have hlo : ∑ p ∈ P_lo, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤
        ((n : ℝ) / 15) * (16087 / 1000000 : ℝ) + 1200 := by
      have hterm : ∀ p ∈ P_lo, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤
          ((n : ℝ) / 15) * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 4 := by
        intro p hp
        have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hp17 : 17 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        have hsubp : S_rem.filter (fun x => p ∣ x) ⊆
            (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ (5 * p) ∣ x := by
          intro x hx
          simp only [S_rem, Finset.mem_filter] at hx ⊢
          have hcop5p : Nat.Coprime 5 p :=
            (Nat.coprime_primes (by norm_num) hpr).mpr (by omega)
          exact ⟨hx.1.1, ⟨hx.1.2.1.1, hx.1.2.1.2.1⟩, hcop5p.mul_dvd_of_dvd_of_dvd hx.1.2.1.2.2.1 hx.2⟩
        have hcard_le : ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤ (n : ℝ) / (3 * ((5 * p : ℕ) : ℝ)) + 4 := by
          have hc1 : ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤
              (((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ (5 * p) ∣ x).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsubp
          have h2nd : ¬ 2 ∣ (5 * p) := by
            intro h; rcases (by norm_num : Nat.Prime 2).dvd_mul.mp h with h1 | h2
            · norm_num at h1
            · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hpr).mp h2; omega
          have h3nd : ¬ 3 ∣ (5 * p) := by
            intro h; rcases (by norm_num : Nat.Prime 3).dvd_mul.mp h with h1 | h2
            · norm_num at h1
            · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hpr).mp h2; omega
          exact hc1.trans (hcount_d (5 * p) (by omega) h2nd h3nd)
        have hinv_le1 : (1 : ℝ) / (p : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ p)
        calc ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ)
            ≤ ((1 : ℝ) / (p : ℝ)) * ((n : ℝ) / (3 * ((5 * p : ℕ) : ℝ)) + 4) :=
              mul_le_mul_of_nonneg_left hcard_le (by positivity)
          _ = ((n : ℝ) / 15) * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 4 * ((1 : ℝ) / (p : ℝ)) := by
              push_cast; field_simp; ring
          _ ≤ ((n : ℝ) / 15) * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 4 := by linarith
      have hP_sub : P_lo ⊆ (Finset.Ico 17 300).filter Nat.Prime := by
        intro p hp
        simp only [P_lo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hp ⊢
        exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩
      have hsum_inv := sum_inv_sq_17_300_le
      have hcard_Plo : (P_lo.card : ℝ) ≤ 300 := by
        have h1 : P_lo.card ≤ (Finset.Ico 17 300).card :=
          Finset.card_le_card (hP_sub.trans (Finset.filter_subset _ _))
        have h2 : (Finset.Ico 17 300).card ≤ 300 := by simp
        exact_mod_cast h1.trans h2
      calc ∑ p ∈ P_lo, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ)
          ≤ ∑ p ∈ P_lo, (((n : ℝ) / 15) * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 4) :=
            Finset.sum_le_sum hterm
        _ = ((n : ℝ) / 15) * (∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) ^ 2)) + 4 * (P_lo.card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((n : ℝ) / 15) * (∑ p ∈ (Finset.Ico 17 300).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)) + 1200 := by
            have hs1 : ∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
                ∑ p ∈ (Finset.Ico 17 300).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => by positivity
            have hm1 := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ (n : ℝ) / 15)
            linarith
        _ ≤ ((n : ℝ) / 15) * (16087 / 1000000 : ℝ) + 1200 := by
            have hm2 := mul_le_mul_of_nonneg_left hsum_inv (by positivity : 0 ≤ (n : ℝ) / 15)
            linarith
    have hhi : ∑ p ∈ P_hi, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤
        ((n : ℝ) / 5) * (1 / 299 : ℝ) := by
      have hterm : ∀ p ∈ P_hi, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤
          ((n : ℝ) / 5) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
        intro p hp
        have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hp300 : 300 ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
        have hcop5p : Nat.Coprime 5 p := (Nat.coprime_primes (by norm_num) hpr).mpr (by omega)
        have hsubp : S_rem.filter (fun x => p ∣ x) ⊆ (Finset.Icc 1 n).filter fun x => (5 * p) ∣ x := by
          intro x hx
          simp only [S_rem, Finset.mem_filter] at hx ⊢
          exact ⟨hx.1.1, hcop5p.mul_dvd_of_dvd_of_dvd hx.1.2.1.2.2.1 hx.2⟩
        have hcard_div : ((Finset.Icc 1 n).filter fun x => (5 * p) ∣ x).card ≤ n / (5 * p) := by
          have hinj : ∀ x ∈ (Finset.Icc 1 n).filter fun x => (5 * p) ∣ x, x / (5 * p) ∈ Finset.Icc 1 (n / (5 * p)) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
            exact ⟨Nat.div_pos (Nat.le_of_dvd hx.1.1 hx.2) (by omega), Nat.div_le_div_right hx.1.2⟩
          have hc := Finset.card_le_card_of_injOn (fun x => x / (5 * p)) hinj (by
            intro x₁ hx₁ x₂ hx₂ heq
            dsimp at heq
            have h1 := (Finset.mem_filter.mp hx₁).2
            have h2 := (Finset.mem_filter.mp hx₂).2
            calc x₁ = (5 * p) * (x₁ / (5 * p)) := (Nat.mul_div_cancel' h1).symm
              _ = (5 * p) * (x₂ / (5 * p)) := by rw [heq]
              _ = x₂ := Nat.mul_div_cancel' h2)
          simpa using hc
        have hcard_r : ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤ (n : ℝ) / ((5 * p : ℕ) : ℝ) := by
          have hc1 : ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤ ((n / (5 * p) : ℕ) : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsubp).trans hcard_div
          exact hc1.trans Nat.cast_div_le
        calc ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ)
            ≤ ((1 : ℝ) / (p : ℝ)) * ((n : ℝ) / ((5 * p : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hcard_r (by positivity)
          _ = ((n : ℝ) / 5) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
              push_cast; field_simp
      have hPhi_sub : P_hi ⊆ Finset.Icc 300 n := by
        intro p hp
        simp only [P_hi, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨Nat.le_of_not_lt hp.2, hp.1.1.2⟩
      calc ∑ p ∈ P_hi, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ)
          ≤ ∑ p ∈ P_hi, ((n : ℝ) / 5) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := Finset.sum_le_sum hterm
        _ = ((n : ℝ) / 5) * ∑ p ∈ P_hi, (1 : ℝ) / ((p : ℝ) ^ 2) := by rw [← Finset.mul_sum]
        _ ≤ ((n : ℝ) / 5) * ∑ m ∈ Finset.Icc 300 n, (1 : ℝ) / ((m : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg hPhi_sub fun _ _ _ => by positivity
        _ ≤ ((n : ℝ) / 5) * (1 / ((300 : ℝ) - 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h2 := sum_inv_sq_le (a := 300) (b := n) (by omega)
            have h3 : (1 : ℝ) / (((300 - 1 : ℕ) : ℝ)) = 1 / ((300 : ℝ) - 1) := by norm_num
            linarith
        _ = ((n : ℝ) / 5) * (1 / 299 : ℝ) := by norm_num
    rw [hsplit] at hsum1
    have hnum : (16 : ℝ) * (((n : ℝ) / 15) * (16087 / 1000000 : ℝ) + ((n : ℝ) / 5) * (1 / 299 : ℝ)) ≤
        (29 / 1000 : ℝ) * (n : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    linarith
  have hcard_union : (S_all.card : ℝ) ≤ (S7.card : ℝ) + (S11.card : ℝ) + (S13.card : ℝ) + (S_rem.card : ℝ) := by
    have h1 : S_all.card ≤ S7.card + S11.card + S13.card + S_rem.card := by
      calc S_all.card ≤ (S7 ∪ S11 ∪ S13 ∪ S_rem).card := Finset.card_le_card hsub
        _ ≤ (S7 ∪ S11 ∪ S13).card + S_rem.card := Finset.card_union_le _ _
        _ ≤ (S7 ∪ S11).card + S13.card + S_rem.card := by linarith [Finset.card_union_le (S7 ∪ S11) S13]
        _ ≤ S7.card + S11.card + S13.card + S_rem.card := by linarith [Finset.card_union_le S7 S11]
    exact_mod_cast h1
  have hnum_tot : (n : ℝ) / 105 + (n : ℝ) / 165 + (n : ℝ) / 195 + (29 / 1000 : ℝ) * (n : ℝ) ≤
      (5 / 100 : ℝ) * (n : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  linarith

                                                                                                           
lemma N_C6_bound_lt_three_fourths :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ, ∀ t : ℝ, 0 < t → t < 3 / 4 →
      ((((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ t).card : ℝ) ≤
        (13 / 100 : ℝ) * t * (n : ℝ) + E * Real.sqrt (n : ℝ) + 20000) := by
  obtain ⟨E1, hE1, h1⟩ := rankin_C6_k8
  obtain ⟨E2, hE2, h2⟩ := rankin_C30_k12
  refine ⟨max E1 E2, le_max_of_le_left hE1, fun n t ht0 ht34 => ?_⟩
  by_cases hts : t ≤ 17 / 25
  · have hb := h1 n t ht0
    have hpow : t ^ 7 ≤ (17 / 25 : ℝ) ^ 7 := pow_le_pow_left₀ ht0.le hts 7
    have hnum : (41 / 30 : ℝ) * t ^ 8 ≤ (13 / 100 : ℝ) * t := by
      have : (41 / 30 : ℝ) * (17 / 25 : ℝ) ^ 7 ≤ 13 / 100 := by norm_num
      have : t ^ 8 = t * t ^ 7 := by ring
      nlinarith
    have hE : E1 * Real.sqrt (n : ℝ) ≤ max E1 E2 * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    nlinarith
  · push Not at hts
    let S_t := (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ t
    let S_no5 := (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ ¬ 5 ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)
    let S_5 := (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ 5 ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)
    have hsub : S_t ⊆ S_no5 ∪ S_5 := by
      intro x hx
      simp only [S_t, S_no5, S_5, Finset.mem_union, Finset.mem_filter] at hx ⊢
      by_cases h5 : 5 ∣ x
      · right; exact ⟨hx.1, ⟨hx.2.1.1, hx.2.1.2, h5⟩, hx.2.2.trans ht34.le⟩
      · left; exact ⟨hx.1, ⟨hx.2.1.1, hx.2.1.2, h5⟩, hx.2.2.trans ht34.le⟩
    have hcard_le : (S_t.card : ℝ) ≤ (S_no5.card : ℝ) + (S_5.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hb2 := h2 n
    have hb5 := subcase_1b_div5 n
    have hnum : (3 / 100 : ℝ) + (5 / 100 : ℝ) ≤ (13 / 100 : ℝ) * t := by linarith
    have hE : E2 * Real.sqrt (n : ℝ) ≤ max E1 E2 * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    nlinarith

                                                                         

                                                                                             
lemma card_filter_dvd2_or_dvd3 (n : ℕ) :
    ((Finset.Icc 1 n).filter fun x => 2 ∣ x ∨ 3 ∣ x).card = threshold n := by
  have hmul : ∀ d : ℕ, 0 < d → ((Finset.Icc 1 n).filter fun x => d ∣ x).card = n / d := by
    intro d hd
    have heq : ((Finset.Icc 1 n).filter fun x => d ∣ x).card = (Finset.Icc 1 (n / d)).card := by
      refine Finset.card_bij (fun x _ => x / d) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd hx.1.1 hx.2) hd, Nat.div_le_div_right hx.1.2⟩
      · intro x₁ hx₁ x₂ hx₂ h
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        calc x₁ = d * (x₁ / d) := (Nat.mul_div_cancel' h1).symm
          _ = d * (x₂ / d) := by rw [h]
          _ = x₂ := Nat.mul_div_cancel' h2
      · intro y hy
        simp only [Finset.mem_Icc] at hy
        refine ⟨d * y, ?_, Nat.mul_div_cancel_left y hd⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' (by omega)), ?_⟩, dvd_mul_right d y⟩
        have := (Nat.le_div_iff_mul_le hd).mp hy.2; rwa [mul_comm] at this
    simpa using heq
  let S2 := (Finset.Icc 1 n).filter fun x => 2 ∣ x
  let S3 := (Finset.Icc 1 n).filter fun x => 3 ∣ x
  have hunion : ((Finset.Icc 1 n).filter fun x => 2 ∣ x ∨ 3 ∣ x) = S2 ∪ S3 := by
    ext x; simp [S2, S3, and_or_left]
  have hinter : S2 ∩ S3 = (Finset.Icc 1 n).filter fun x => 6 ∣ x := by
    ext x; simp only [S2, S3, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, h2⟩, ⟨_, h3⟩⟩
      exact ⟨hx, Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3⟩
    · rintro ⟨hx, h6⟩
      exact ⟨⟨hx, (by decide : 2 ∣ 6).trans h6⟩, ⟨hx, (by decide : 3 ∣ 6).trans h6⟩⟩
  have hiu := Finset.card_union_add_card_inter S2 S3
  rw [← hunion, hinter, hmul 2 (by norm_num), hmul 3 (by norm_num), hmul 6 (by norm_num)] at hiu
  unfold threshold
  omega

                                                                                            
                                                             
lemma eventually_kst_rpow (l : ℕ) (hl : 1 ≤ l) {cU cD : ℝ} (hcU : 0 < cU) (hcD : 0 < cD) :
    ∀ᶠ n : ℕ in atTop, ∀ U V d : ℕ,
      V ≤ n →
      cU * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (U : ℝ) →
      cD * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (d : ℝ) →
      (l - 1) * Nat.choose V l < U * Nat.choose d l := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < 1 - 1 / (8 * (l : ℝ)) := by
    have : 1 ≤ (l : ℝ) := by exact_mod_cast hl
    have : 1 / (8 * (l : ℝ)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
                                                                   
  have hgain : (3 / 4 : ℝ) ≤ (1 - 1 / (8 * (l : ℝ))) + (l : ℝ) * (1 - 1 / (8 * (l : ℝ))) - (l : ℝ) := by
    have h1 : (l : ℝ) * (1 / (8 * (l : ℝ))) = 1 / 8 := by field_simp
    have h2 : 1 / (8 * (l : ℝ)) ≤ 1 / 8 := by
      have : 1 ≤ (l : ℝ) := by exact_mod_cast hl
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
                                                                                  
  let K : ℝ := ((l : ℝ) * (Nat.factorial l : ℝ)) / (cU * (cD / 2) ^ l)
  have hK_pos : 0 < K := by positivity
  have h1 : ∀ᶠ n : ℕ in atTop, 2 * (l : ℝ) ≤ cD * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) := by
    have htend : Tendsto (fun n : ℕ => cD * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) atTop atTop :=
      Tendsto.const_mul_atTop hcD
        ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop)
    exact htend.eventually_ge_atTop (2 * (l : ℝ))
  have h2 : ∀ᶠ n : ℕ in atTop, K < (n : ℝ) ^ (3 / 4 : ℝ) := by
    have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact htend.eventually_gt_atTop K
  have h3 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
  intro U V d hVn hU hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hd_ge2l : 2 * l ≤ d := by
    have : (2 * l : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
                                                       
  have hlhs : ((l - 1 : ℕ) * Nat.choose V l : ℝ) ≤ (l : ℝ) * (n : ℝ) ^ l := by
    have hch : Nat.choose V l ≤ V ^ l := by
      calc Nat.choose V l ≤ Nat.descFactorial V l := Nat.choose_le_descFactorial V l
        _ ≤ V ^ l := Nat.descFactorial_le_pow V l
    have hVn' : V ^ l ≤ n ^ l := Nat.pow_le_pow_left hVn l
    have hlm : l - 1 ≤ l := Nat.sub_le l 1
    exact_mod_cast Nat.mul_le_mul hlm (hch.trans hVn')
                                                                     
  have hdesc : (d - l) ^ l ≤ Nat.descFactorial d l := by
    have hdesc_eq : Nat.descFactorial d l = ∏ i ∈ Finset.range l, (d - i) :=
      Nat.descFactorial_eq_prod_range d l
    rw [hdesc_eq]
    calc (d - l) ^ l = ∏ _i ∈ Finset.range l, (d - l) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range l, (d - i) := by
          apply Finset.prod_le_prod'
          intro i hi
          have : i < l := Finset.mem_range.mp hi
          omega
  have hch_lb : ((d : ℝ) / 2) ^ l / (Nat.factorial l : ℝ) ≤ (Nat.choose d l : ℝ) := by
    have hfac : Nat.choose d l * Nat.factorial l = Nat.descFactorial d l := by
      rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose d l).symm
    have h1' : ((d - l : ℕ) : ℝ) ^ l ≤ (Nat.choose d l : ℝ) * (Nat.factorial l : ℝ) := by
      have : (d - l) ^ l ≤ Nat.choose d l * Nat.factorial l := hfac.symm ▸ hdesc
      exact_mod_cast this
    have hd2 : (d : ℝ) / 2 ≤ ((d - l : ℕ) : ℝ) := by
      have : ((d - l : ℕ) : ℝ) = (d : ℝ) - (l : ℝ) := Nat.cast_sub (by omega)
      rw [this]
      have : (2 * l : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2l
      linarith
    have h2' : ((d : ℝ) / 2) ^ l ≤ (Nat.choose d l : ℝ) * (Nat.factorial l : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hd2 l).trans h1'
    exact (div_le_iff₀ (by positivity)).mpr h2'
  have hrhs : (cU * (cD / 2) ^ l / (Nat.factorial l : ℝ)) * (n : ℝ) ^ ((l : ℝ) + 3 / 4) ≤
      ((U * Nat.choose d l : ℕ) : ℝ) := by
    have hpow_d : (cD / 2) ^ l * ((n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) ^ l ≤ ((d : ℝ) / 2) ^ l := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hcomb : (cU * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) *
        (((cD / 2) ^ l * ((n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) ^ l) / (Nat.factorial l : ℝ)) ≤
        (U : ℝ) * (Nat.choose d l : ℝ) := by
      apply mul_le_mul hU ((div_le_div_of_nonneg_right hpow_d (by positivity)).trans hch_lb)
        (by positivity) (by positivity)
    have hrpow_id : (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) * ((n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) ^ l =
        (n : ℝ) ^ ((1 - 1 / (8 * (l : ℝ))) + (l : ℝ) * (1 - 1 / (8 * (l : ℝ)))) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_add hn_pos, mul_comm (1 - 1 / (8 * (l : ℝ))) (l : ℝ)]
    have hmon : (n : ℝ) ^ ((l : ℝ) + 3 / 4) ≤
        (n : ℝ) ^ ((1 - 1 / (8 * (l : ℝ))) + (l : ℝ) * (1 - 1 / (8 * (l : ℝ)))) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hcast : ((U * Nat.choose d l : ℕ) : ℝ) = (U : ℝ) * (Nat.choose d l : ℝ) := by push_cast; rfl
    rw [hcast]
    calc (cU * (cD / 2) ^ l / (Nat.factorial l : ℝ)) * (n : ℝ) ^ ((l : ℝ) + 3 / 4)
        ≤ (cU * (cD / 2) ^ l / (Nat.factorial l : ℝ)) *
            (n : ℝ) ^ ((1 - 1 / (8 * (l : ℝ))) + (l : ℝ) * (1 - 1 / (8 * (l : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmon (by positivity)
      _ = (cU * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) *
            (((cD / 2) ^ l * ((n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) ^ l) / (Nat.factorial l : ℝ)) := by
          rw [← hrpow_id]; ring
      _ ≤ (U : ℝ) * (Nat.choose d l : ℝ) := hcomb
  have hstrict : (l : ℝ) * (n : ℝ) ^ l <
      (cU * (cD / 2) ^ l / (Nat.factorial l : ℝ)) * (n : ℝ) ^ ((l : ℝ) + 3 / 4) := by
    rw [Real.rpow_add hn_pos, Real.rpow_natCast]
    have hK_mul : (l : ℝ) < (cU * (cD / 2) ^ l / (Nat.factorial l : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial l : ℝ) := by positivity
      have hcd_pos : 0 < cU * (cD / 2) ^ l := by positivity
      have hmul := (div_lt_iff₀ hcd_pos).mp hn2
      have : (l : ℝ) * (Nat.factorial l : ℝ) < (cU * (cD / 2) ^ l) * (n : ℝ) ^ (3 / 4 : ℝ) := by
        linarith
      calc (l : ℝ) = ((l : ℝ) * (Nat.factorial l : ℝ)) / (Nat.factorial l : ℝ) := by field_simp
        _ < ((cU * (cD / 2) ^ l) * (n : ℝ) ^ (3 / 4 : ℝ)) / (Nat.factorial l : ℝ) :=
            div_lt_div_of_pos_right this hfac_pos
        _ = _ := by ring
    have hnl_pos : (0 : ℝ) < (n : ℝ) ^ l := pow_pos hn_pos l
    calc (l : ℝ) * (n : ℝ) ^ l
        < ((cU * (cD / 2) ^ l / (Nat.factorial l : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ)) * (n : ℝ) ^ l :=
          mul_lt_mul_of_pos_right hK_mul hnl_pos
      _ = _ := by ring
  have hfinal : (((l - 1) * Nat.choose V l : ℕ) : ℝ) < ((U * Nat.choose d l : ℕ) : ℝ) := by
    have hc : (((l - 1) * Nat.choose V l : ℕ) : ℝ) = ((l - 1 : ℕ) * Nat.choose V l : ℝ) := by push_cast; rfl
    rw [hc]
    exact lt_of_le_of_lt hlhs (lt_of_lt_of_le hstrict hrhs)
  exact_mod_cast hfinal

                                                                            

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
                                                  
                                                          
                                                                                 
theorem erdos_883_part_ii (l : ℕ) (hl : 1 ≤ l) :
    ∀ᶠ n in atTop, ∀ A ⊆ Finset.Icc 1 n, threshold n < A.card →
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![1, l, l] i))).IsContained
        (coprimeGraph.induce (A : Set ℕ)) := by
  classical
                                                   
  obtain ⟨C_rho, hC_rho_pos, hrho_lb⟩ := rho_ge_const_rpow (k := 8 * l) (by omega)
  obtain ⟨E_C6, hE_C6, hC6_bound⟩ := N_C6_bound_lt_three_fourths
  obtain ⟨E_odd, hE_odd, hodd_bound⟩ := rankin_odd_k8
                                         
  have hkst1 := eventually_kst_rpow l hl
    (cU := C_rho / 100) (cD := C_rho / 600) (by positivity) (by positivity)
  have hkst2 := eventually_kst_rpow l hl
    (cU := 1 / 200) (cD := 1 / 500) (by norm_num) (by norm_num)
                                                                                                  
                                       
  have h18_tend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h14_tend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
                                                                                         
  obtain ⟨C_om, hC_om_pos, hC_om_eq⟩ : ∃ C : ℝ, 0 < C ∧ C = (2 : ℝ) ^ (2 ^ 16) :=
    ⟨(2 : ℝ) ^ (2 ^ 16), by positivity, rfl⟩
  let B_err : ℝ := (E_C6 + E_odd + 100 * C_om + 20 * C_om ^ 2 + 30000)
  have hB_err_pos : 0 < B_err := by positivity
  have hdom1 : ∀ᶠ n : ℕ in atTop,
      B_err * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * C_rho * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) := by
    have hgt : ∀ᶠ n : ℕ in atTop, B_err / ((1 / 1000 : ℝ) * C_rho) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      h18_tend.eventually_ge_atTop _
    filter_upwards [hgt, eventually_ge_atTop 1] with n hn hge1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge1
    have hexp : (3 / 4 : ℝ) + 1 / 8 ≤ 1 - 1 / (8 * (l : ℝ)) := by
      have : 1 ≤ (l : ℝ) := by exact_mod_cast hl
      have : 1 / (8 * (l : ℝ)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hmon : (n : ℝ) ^ ((3 / 4 : ℝ) + 1 / 8) ≤ (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hexp
    rw [Real.rpow_add hn_pos] at hmon
    have h1 : B_err ≤ ((1 / 1000 : ℝ) * C_rho) * (n : ℝ) ^ (1 / 8 : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * C_rho)).mp hn
      linarith
    calc B_err * (n : ℝ) ^ (3 / 4 : ℝ)
        ≤ (((1 / 1000 : ℝ) * C_rho) * (n : ℝ) ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((1 / 1000 : ℝ) * C_rho) * ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ ≤ ((1 / 1000 : ℝ) * C_rho) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) :=
          mul_le_mul_of_nonneg_left hmon (by positivity)
  have hdom2 : ∀ᶠ n : ℕ in atTop,
      B_err * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * (n : ℝ) := by
    have hgt : ∀ᶠ n : ℕ in atTop, B_err / (1 / 1000 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      h14_tend.eventually_ge_atTop _
    filter_upwards [hgt, eventually_ge_atTop 1] with n hn hge1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : B_err ≤ (1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have := (div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 1000 : ℝ))).mp hn
      linarith
    calc B_err * (n : ℝ) ^ (3 / 4 : ℝ)
        ≤ ((1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / 1000 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by ring
      _ = (1 / 1000 : ℝ) * (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
  filter_upwards [hkst1, hkst2, hdom1, hdom2, eventually_ge_atTop 10000] with n hK1 hK2 hD1 hD2 hn10k
  intro A hA hcA
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
                                        
  have hrpow_le : ∀ {p q : ℝ}, p ≤ q → (n : ℝ) ^ p ≤ (n : ℝ) ^ q :=
    fun h => Real.rpow_le_rpow_of_exponent_le hn_ge1 h
                                                   
  have hom_le : ∀ x : ℕ, 1 ≤ x → x ≤ n → (2 : ℝ) ^ x.primeFactors.card ≤ C_om * (n : ℝ) ^ (1 / 16 : ℝ) := by
    intro x hx1 hxn
    rw [hC_om_eq]
    have h1 := two_pow_omega_le (k := 16) (by omega) (by omega : 0 < x)
    have h2 : (x : ℝ) ^ ((1 : ℝ) / (16 : ℝ)) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxn) (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
                                                                 
  let D23 := (Finset.Icc 1 n).filter fun x => 2 ∣ x ∨ 3 ∣ x
  let C6 := (Finset.Icc 1 n).filter fun x => ¬ 2 ∣ x ∧ ¬ 3 ∣ x
  have hpart : D23 ∪ C6 = Finset.Icc 1 n := by
    ext x; simp only [D23, C6, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj_DC : Disjoint D23 C6 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [D23, C6, Finset.mem_filter] at h1 h2; tauto
  have hD23_card : D23.card = threshold n := card_filter_dvd2_or_dvd3 n
  have hA_split : A.card = (A ∩ D23).card + (A ∩ C6).card := by
    rw [← Finset.card_union_of_disjoint (hdisj_DC.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, hpart, Finset.inter_eq_left.mpr hA]
  have hmissing_lt : (D23 \ A).card < (A ∩ C6).card := by
    have h1 : (D23 \ A).card + (A ∩ D23).card = D23.card := by
      have := Finset.card_sdiff_add_card_inter D23 A
      rwa [Finset.inter_comm] at this
    omega
  have hAC6_ne : (A ∩ C6).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image (A ∩ C6) rho hAC6_ne
  have ha_A : a ∈ A := (Finset.mem_inter.mp ha_mem).1
  have ha_C6 : a ∈ C6 := (Finset.mem_inter.mp ha_mem).2
  have ha_Icc : a ∈ Finset.Icc 1 n := (Finset.mem_filter.mp ha_C6).1
  have ha_pos : 0 < a := (Finset.mem_Icc.mp ha_Icc).1
  have ha_le_n : a ≤ n := (Finset.mem_Icc.mp ha_Icc).2
  have ha_n2 : ¬ 2 ∣ a := (Finset.mem_filter.mp ha_C6).2.1
  have ha_n3 : ¬ 3 ∣ a := (Finset.mem_filter.mp ha_C6).2.2
  have ha_odd : Odd a := Nat.odd_iff.mpr (by omega)
  have hrho_a_pos : 0 < rho a := rho_pos ha_pos
  have hrho_a_lb : C_rho * (n : ℝ) ^ (-(1 / (8 * (l : ℝ)))) ≤ rho a := by
    have h1 := hrho_lb a ha_pos
    have hcast8l : (-(1 : ℝ) / ((8 * l : ℕ) : ℝ)) = -(1 / (8 * (l : ℝ))) := by
      push_cast; ring
    rw [hcast8l] at h1
    have h2 : (n : ℝ) ^ (-(1 / (8 * (l : ℝ)))) ≤ (a : ℝ) ^ (-(1 / (8 * (l : ℝ)))) := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast ha_le_n) (by positivity))
    exact (mul_le_mul_of_nonneg_left h2 hC_rho_pos.le).trans h1
  have hrho_a_n_lb : C_rho * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ rho a * (n : ℝ) := by
    have h1 : (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) = (n : ℝ) ^ (-(1 / (8 * (l : ℝ)))) * (n : ℝ) := by
      have hsub : (1 : ℝ) - 1 / (8 * (l : ℝ)) = -(1 / (8 * (l : ℝ))) + 1 := by ring
      rw [hsub, Real.rpow_add hn_pos, Real.rpow_one]
    rw [h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hrho_a_lb hn_pos.le
                                         
  by_cases hcase : rho a < 3 / 4
  ·                                                                    
                                                                                   
    let E6 := (Finset.Icc 1 n).filter fun x => 2 ∣ x ∧ ¬ 3 ∣ x
    let M3 := (Finset.Icc 1 n).filter fun x => ¬ 2 ∣ x ∧ 3 ∣ x
    have hE6_sub_D : E6 ⊆ D23 := by
      intro x hx; simp only [E6, D23, Finset.mem_filter] at hx ⊢; exact ⟨hx.1, Or.inl hx.2.1⟩
    have hM3_sub_D : M3 ⊆ D23 := by
      intro x hx; simp only [M3, D23, Finset.mem_filter] at hx ⊢; exact ⟨hx.1, Or.inr hx.2.2⟩
    have hdisj_EM : Disjoint (E6 \ A) (M3 \ A) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have h1' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.1
      have h2' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2.1
      exact h2' h1'
    have hbc_lt : (E6 \ A).card + (M3 \ A).card < (A ∩ C6).card := by
      have hu : (E6 \ A) ∪ (M3 \ A) ⊆ D23 \ A := by
        intro x hx; simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢
        rcases hx with ⟨h, hna⟩ | ⟨h, hna⟩
        · exact ⟨hE6_sub_D h, hna⟩
        · exact ⟨hM3_sub_D h, hna⟩
      rw [← Finset.card_union_of_disjoint hdisj_EM]
      exact (Finset.card_le_card hu).trans_lt hmissing_lt
    have hAC6_sub_N : A ∩ C6 ⊆ (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ rho a := by
      intro x hx
      have hxC6 := (Finset.mem_inter.mp hx).2
      simp only [C6, Finset.mem_filter] at hxC6 ⊢
      exact ⟨hxC6.1, hxC6.2, ha_max x hx⟩
    have hbc_bound : ((E6 \ A).card : ℝ) + ((M3 \ A).card : ℝ) ≤
        (13 / 100 : ℝ) * rho a * (n : ℝ) + E_C6 * Real.sqrt (n : ℝ) + 20000 := by
      have h1 : ((E6 \ A).card : ℝ) + ((M3 \ A).card : ℝ) ≤
          (((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ rho a).card : ℝ) := by
        exact_mod_cast (hbc_lt.le).trans (Finset.card_le_card hAC6_sub_N)
      exact h1.trans (hC6_bound n (rho a) hrho_a_pos hcase)
                                                                            
    let Pa := insert 3 a.primeFactors
    have h3_nmem : 3 ∉ a.primeFactors := by
      intro h; exact ha_n3 (Nat.dvd_of_mem_primeFactors h)
    have hPa_pr : ∀ p ∈ Pa, Nat.Prime p := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · norm_num
      · exact Nat.prime_of_mem_primeFactors hp'
    have hPa_prod : ∏ p ∈ Pa, (1 - 1 / (p : ℝ)) = (2 / 3 : ℝ) * rho a := by
      rw [Finset.prod_insert h3_nmem, ← rho_eq_prod ha_pos]; norm_num
    have hPa_card : Pa.card = a.primeFactors.card + 1 := Finset.card_insert_of_notMem h3_nmem
    let E_a := (Finset.Icc 1 (n / 2)).filter fun k => ∀ p ∈ Pa, ¬ p ∣ k
    have hEa_card : (E_a.card : ℝ) ≥ (1 / 3 : ℝ) * rho a * (n : ℝ) - 1 - 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) := by
      have hleg := (abs_le.mp (coprimeCount_nat_legendre_le hPa_pr (Finset.insert_nonempty _ _) (n / 2))).1
      change -(2 : ℝ) ^ Pa.card ≤ (E_a.card : ℝ) - ((n / 2 : ℕ) : ℝ) * (∏ p ∈ Pa, (1 - 1 / (p : ℝ))) at hleg
      rw [hPa_prod, hPa_card, pow_succ] at hleg
      have hhalf : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
        have h1 : n ≤ 2 * (n / 2) + 1 := by omega
        have h2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        linarith
      have h2om := hom_le a ha_pos ha_le_n
      have hrho1 : rho a ≤ 1 := rho_le_one a
      have hmul : ((n : ℝ) / 2 - 1) * ((2 / 3 : ℝ) * rho a) ≤
          ((n / 2 : ℕ) : ℝ) * ((2 / 3 : ℝ) * rho a) := by
        apply mul_le_mul_of_nonneg_right hhalf
        rw [← hPa_prod]
        refine Finset.prod_nonneg fun p hp => ?_
        have hp1 : 1 ≤ p := by
          have := (hPa_pr p hp).one_lt
          omega
        have hp0 : (0 : ℝ) < (p : ℝ) := by
          exact_mod_cast (by omega : 0 < p)
        have hp1' : (1 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast hp1
        rw [sub_nonneg, div_le_one hp0]
        exact hp1'
      have halg : ((n : ℝ) / 2 - 1) * ((2 / 3 : ℝ) * rho a) =
          (n : ℝ) / 3 * rho a - (2 / 3 : ℝ) * rho a := by
        ring
      linarith only [hleg, hmul, halg, hrho1, h2om]
                                                            
    let oddP : ℕ → Finset ℕ := fun k => k.primeFactors.filter (· ≠ 2)
    let badE := E_a.filter fun k => (1 / 5 : ℝ) < ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ)
    let Q := Nat.sqrt (Nat.sqrt n)
    have hQ_pos : 10 ≤ Q := by
      have h1 : 100 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
      exact Nat.le_sqrt.mpr (by omega)
    have hQ_le : (Q : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Q ^ 4 ≤ n := by
        have ha : Q * Q ≤ Nat.sqrt n := Nat.sqrt_le _
        have hb : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le _
        have hc : (Q * Q) * (Q * Q) ≤ n := (Nat.mul_le_mul ha ha).trans hb
        simpa [pow_succ, mul_assoc] using hc
      have h2 : ((Q : ℝ) ^ (4 : ℝ)) ≤ (n : ℝ) := by
        rw [Real.rpow_ofNat]; exact_mod_cast h1
      calc (Q : ℝ) = ((Q : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have hQ_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (Q : ℝ) := by
      have h1 : n < (Q + 1) ^ 4 := by
        have ha : Nat.sqrt n < (Q + 1) * (Q + 1) := Nat.lt_succ_sqrt _
        have hb : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt _
        have hc : Nat.sqrt n + 1 ≤ (Q + 1) * (Q + 1) := ha
        have hd : n < ((Q + 1) * (Q + 1)) * ((Q + 1) * (Q + 1)) :=
          hb.trans_le (Nat.mul_le_mul hc hc)
        simpa [pow_succ, mul_assoc] using hd
      have h2 : (n : ℝ) ≤ ((Q : ℝ) + 1) ^ (4 : ℝ) := by
        rw [Real.rpow_ofNat]; exact_mod_cast h1.le
      have h3 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (Q : ℝ) + 1 := by
        calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (((Q : ℝ) + 1) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h2 (by norm_num)
          _ = (Q : ℝ) + 1 := by rw [← Real.rpow_mul (by positivity)]; norm_num
      have hQ10 : (10 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
      linarith
    have hbadE_bound : (badE.card : ℝ) ≤
        (1 / 6 : ℝ) * rho a * (n : ℝ) + 10 * C_om * (n : ℝ) ^ (5 / 16 : ℝ) + 15 * (n : ℝ) ^ (3 / 4 : ℝ) := by
                                                                    
      have htail_k : ∀ k ∈ E_a, ∑ p ∈ (oddP k).filter (fun p => Q < p), (1 : ℝ) / (p : ℝ) ≤ 3 / (Q : ℝ) := by
        intro k hk
        set S_hi := (oddP k).filter (fun p => Q < p)
        have hcard_le3 : S_hi.card ≤ 3 := by
          by_contra hgt3
          have hge4 : 4 ≤ S_hi.card := by omega
          have hk_pos : 0 < k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
          have hk_le : k ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2.trans (Nat.div_le_self n 2)
          have hdvd : (∏ p ∈ S_hi, p) ∣ k := by
            have hsub1 : S_hi ⊆ k.primeFactors :=
              (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
            exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub1).trans (Nat.prod_primeFactors_dvd k)
          have hprod_ge : (Q + 1) ^ 4 ≤ ∏ p ∈ S_hi, p := by
            calc (Q + 1) ^ 4 ≤ (Q + 1) ^ S_hi.card := Nat.pow_le_pow_right (by omega) hge4
              _ = ∏ _p ∈ S_hi, (Q + 1) := by rw [Finset.prod_const]
              _ ≤ ∏ p ∈ S_hi, p := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
          have hlt_n : n < (Q + 1) ^ 4 := by
            have ha : Nat.sqrt n < (Q + 1) * (Q + 1) := Nat.lt_succ_sqrt _
            have hb : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt _
            have hc : Nat.sqrt n + 1 ≤ (Q + 1) * (Q + 1) := ha
            have hd : n < ((Q + 1) * (Q + 1)) * ((Q + 1) * (Q + 1)) :=
              hb.trans_le (Nat.mul_le_mul hc hc)
            simpa [pow_succ, mul_assoc] using hd
          have := (hprod_ge.trans (Nat.le_of_dvd hk_pos hdvd)).trans hk_le
          omega
        calc ∑ p ∈ S_hi, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ S_hi, (1 : ℝ) / (Q : ℝ) := by
              apply Finset.sum_le_sum; intro p hp
              have hQp : Q < p := (Finset.mem_filter.mp hp).2
              exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hQp.le)
          _ = (S_hi.card : ℝ) * (1 / (Q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * (1 / (Q : ℝ)) := by
              have : (S_hi.card : ℝ) ≤ 3 := by exact_mod_cast hcard_le3
              exact mul_le_mul_of_nonneg_right this (by positivity)
          _ = 3 / (Q : ℝ) := by ring
                              
      have hsum_bad : (1 / 5 : ℝ) * (badE.card : ℝ) ≤
          ∑ k ∈ E_a, ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ) := by
        calc (1 / 5 : ℝ) * (badE.card : ℝ)
            = ∑ _k ∈ badE, (1 / 5 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ k ∈ badE, ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ) := by
              apply Finset.sum_le_sum; intro k hk
              exact (Finset.mem_filter.mp hk).2.le
          _ ≤ ∑ k ∈ E_a, ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have hsum_split : ∑ k ∈ E_a, ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ) ≤
          (∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime,
            ((1 : ℝ) / (p : ℝ)) * ((E_a.filter fun k => p ∣ k).card : ℝ)) +
          (E_a.card : ℝ) * (3 / (Q : ℝ)) := by
        have hpt : ∀ k ∈ E_a, ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ) ≤
            (∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime, if p ∣ k then (1 : ℝ) / (p : ℝ) else 0) +
            3 / (Q : ℝ) := by
          intro k hk
          have hsp : ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ) =
              (∑ p ∈ (oddP k).filter (· ≤ Q), (1 : ℝ) / (p : ℝ)) +
              (∑ p ∈ (oddP k).filter (fun p => ¬ p ≤ Q), (1 : ℝ) / (p : ℝ)) := by
            rw [← Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _),
              Finset.filter_union_filter_not_eq]
          rw [hsp]
          have hlo : ∑ p ∈ (oddP k).filter (· ≤ Q), (1 : ℝ) / (p : ℝ) ≤
              ∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime, if p ∣ k then (1 : ℝ) / (p : ℝ) else 0 := by
            rw [← Finset.sum_filter]
            apply Finset.sum_le_sum_of_subset_of_nonneg _ fun _ _ _ => by positivity
            intro p hp
            simp only [oddP, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
            have hpr := Nat.prime_of_mem_primeFactors hp.1.1
            have hdvd := Nat.dvd_of_mem_primeFactors hp.1.1
            have hne2 : p ≠ 2 := hp.1.2
            have hne3 : p ≠ 3 := by
              intro h3; subst h3
              exact (Finset.mem_filter.mp hk).2 3 (Finset.mem_insert_self _ _) hdvd
            have hp5 : 5 ≤ p := by
              have := hpr.two_le; by_contra hlt5; interval_cases p <;> (try norm_num at hpr) <;> (try contradiction)
            exact ⟨⟨⟨hp5, hp.2⟩, hpr⟩, hdvd⟩
          have hhi_eq : (oddP k).filter (fun p => ¬ p ≤ Q) = (oddP k).filter (fun p => Q < p) := by
            ext p; simp [not_le]
          rw [hhi_eq]
          exact add_le_add hlo (htail_k k hk)
        calc ∑ k ∈ E_a, ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ)
            ≤ ∑ k ∈ E_a, ((∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime,
                if p ∣ k then (1 : ℝ) / (p : ℝ) else 0) + 3 / (Q : ℝ)) := Finset.sum_le_sum hpt
          _ = (∑ k ∈ E_a, ∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime,
                if p ∣ k then (1 : ℝ) / (p : ℝ) else 0) + (E_a.card : ℝ) * (3 / (Q : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          _ = _ := by
              congr 1; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro p _
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
                               
      have hlow_sum : ∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime,
            ((1 : ℝ) / (p : ℝ)) * ((E_a.filter fun k => p ∣ k).card : ℝ) ≤
          ((n : ℝ) / 3) * rho a * (1 / 10 : ℝ) + 2 * C_om * (n : ℝ) ^ (5 / 16 : ℝ) := by
        have hpt_p : ∀ p ∈ (Finset.Icc 5 Q).filter Nat.Prime,
            ((1 : ℝ) / (p : ℝ)) * ((E_a.filter fun k => p ∣ k).card : ℝ) ≤
            ((n : ℝ) / 3) * rho a * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) := by
          intro p hp
          have hpr : p.Prime := (Finset.mem_filter.mp hp).2
          have hp5 : 5 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          by_cases hpPa : p ∈ Pa
          · have hemp : E_a.filter (fun k => p ∣ k) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro k hk hpk; exact (Finset.mem_filter.mp hk).2 p hpPa hpk
            rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
          · have hcop : ∀ q ∈ Pa, ¬ q ∣ p := by
              intro q hq hqp
              have hqpr := hPa_pr q hq
              have heq := (Nat.prime_dvd_prime_iff_eq hqpr hpr).mp hqp
              exact hpPa (heq ▸ hq)
            have heq : E_a.filter (fun k => p ∣ k) =
                (Finset.Icc 1 (n / 2)).filter fun k => (∀ q ∈ Pa, ¬ q ∣ k) ∧ p ∣ k := by
              ext k; simp [E_a, and_assoc]
            rw [heq, card_coprime_filter_dvd hpr.pos hPa_pr hcop]
            have hleg := (abs_le.mp (coprimeCount_nat_legendre_le hPa_pr (Finset.insert_nonempty _ _)
              ((n / 2) / p))).2
            rw [hPa_prod, hPa_card, pow_succ] at hleg
            have hfl1 : (((n / 2) / p : ℕ) : ℝ) ≤ (n : ℝ) / (2 * (p : ℝ)) := by
              have h1 : ((n / 2) / p) * (2 * p) ≤ n := by
                calc ((n / 2) / p) * (2 * p) = (((n / 2) / p) * p) * 2 := by ring
                  _ ≤ (n / 2) * 2 := Nat.mul_le_mul_right 2 (Nat.div_mul_le_self _ _)
                  _ ≤ n := Nat.div_mul_le_self n 2
              have h2 : (((n / 2) / p : ℕ) : ℝ) * (2 * (p : ℝ)) ≤ (n : ℝ) := by exact_mod_cast h1
              exact (le_div_iff₀ (by positivity)).mpr h2
            have h2om := hom_le a ha_pos ha_le_n
            have hcard_le : (coprimeCount ((n / 2) / p) Pa : ℝ) ≤
                ((n : ℝ) / (3 * (p : ℝ))) * rho a + 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) := by
              have hprod_le : (((n / 2) / p : ℕ) : ℝ) * ((2 / 3 : ℝ) * rho a) ≤
                  ((n : ℝ) / (3 * (p : ℝ))) * rho a := by
                have := mul_le_mul_of_nonneg_right hfl1 (by positivity : 0 ≤ (2 / 3 : ℝ) * rho a)
                have hsimp : (n : ℝ) / (2 * (p : ℝ)) * ((2 / 3 : ℝ) * rho a) =
                    (n : ℝ) / (3 * (p : ℝ)) * rho a := by field_simp
                linarith
              linarith only [hleg, hprod_le, h2om]
            have hinv1 : (1 : ℝ) / (p : ℝ) ≤ 1 := by
              rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ p)
            calc ((1 : ℝ) / (p : ℝ)) * (coprimeCount ((n / 2) / p) Pa : ℝ)
                ≤ ((1 : ℝ) / (p : ℝ)) * (((n : ℝ) / (3 * (p : ℝ))) * rho a + 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hcard_le (by positivity)
              _ = ((n : ℝ) / 3) * rho a * ((1 : ℝ) / ((p : ℝ) ^ 2)) +
                    ((1 : ℝ) / (p : ℝ)) * (2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ)) := by field_simp
              _ ≤ ((n : ℝ) / 3) * rho a * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) := by
                  have hnn : 0 ≤ 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) := by positivity
                  have := mul_le_mul_of_nonneg_right hinv1 hnn
                  linarith
                                                  
        have hsum_inv_ge5 : ∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 10 := by
          let A_lo := ((Finset.Icc 5 Q).filter Nat.Prime).filter (· < 100)
          let A_hi := ((Finset.Icc 5 Q).filter Nat.Prime).filter (fun p => ¬ p < 100)
          rw [← Finset.filter_union_filter_not_eq (· < 100) ((Finset.Icc 5 Q).filter Nat.Prime),
            Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
          have hAlo : ∑ p ∈ A_lo, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 89330 / 1000000 := by
            have hsub : A_lo ⊆ (Finset.Ico 5 100).filter Nat.Prime := by
              intro p hp; simp only [A_lo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hp ⊢
              exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
              (sum_inv_sq_primesIco_le (by norm_num : 0 < 1000000) check_sum_5_100)
          have hAhi : ∑ p ∈ A_hi, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 99 := by
            have hsub : A_hi ⊆ Finset.Icc 100 Q := by
              intro p hp; simp only [A_hi, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
              exact ⟨Nat.le_of_not_lt hp.2, hp.1.1.2⟩
            have h1 : ∑ p ∈ A_hi, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
                ∑ p ∈ Finset.Icc 100 Q, (1 : ℝ) / ((p : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            have h2 := sum_inv_sq_le (a := 100) (b := Q) (by omega)
            have h3 : (1 : ℝ) / (((100 - 1 : ℕ) : ℝ)) = 1 / 99 := by norm_num
            linarith
          linarith
        have hcard_Q : (((Finset.Icc 5 Q).filter Nat.Prime).card : ℝ) ≤ (Q : ℝ) := by
          have h1 : ((Finset.Icc 5 Q).filter Nat.Prime).card ≤ (Finset.Icc 5 Q).card :=
            Finset.card_filter_le _ _
          have h2 : (Finset.Icc 5 Q).card ≤ Q := by simp
          exact_mod_cast h1.trans h2
        have hQ_rpow : (Q : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (5 / 16 : ℝ) := by
          calc (Q : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)
              ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) :=
                mul_le_mul_of_nonneg_right hQ_le (by positivity)
            _ = (n : ℝ) ^ (5 / 16 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        calc ∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime,
              ((1 : ℝ) / (p : ℝ)) * ((E_a.filter fun k => p ∣ k).card : ℝ)
            ≤ ∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime,
                (((n : ℝ) / 3) * rho a * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ)) :=
              Finset.sum_le_sum hpt_p
          _ = ((n : ℝ) / 3) * rho a * (∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)) +
              (((Finset.Icc 5 Q).filter Nat.Prime).card : ℝ) * (2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((n : ℝ) / 3) * rho a * (1 / 10 : ℝ) + 2 * C_om * (n : ℝ) ^ (5 / 16 : ℝ) := by
              have ha1 := mul_le_mul_of_nonneg_left hsum_inv_ge5 (by positivity : 0 ≤ ((n : ℝ) / 3) * rho a)
              have ha2 : (((Finset.Icc 5 Q).filter Nat.Prime).card : ℝ) * (2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ)) ≤
                  2 * C_om * ((Q : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) := by
                have := mul_le_mul_of_nonneg_right hcard_Q (by positivity : 0 ≤ 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ))
                linarith
              have ha3 := mul_le_mul_of_nonneg_left hQ_rpow (by positivity : 0 ≤ 2 * C_om)
              linarith
                                                 
      have hEa_le_half : (E_a.card : ℝ) ≤ (n : ℝ) / 2 := by
        have h1 : E_a.card ≤ n / 2 := by
          calc E_a.card ≤ (Finset.Icc 1 (n / 2)).card := Finset.card_filter_le _ _
            _ = n / 2 := by simp
        have h1r : (E_a.card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h1
        have h2r : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / ((2 : ℕ) : ℝ) := Nat.cast_div_le
        norm_num at h2r
        linarith
      have htail_tot : (E_a.card : ℝ) * (3 / (Q : ℝ)) ≤ 3 * (n : ℝ) ^ (3 / 4 : ℝ) := by
        have hinvQ : 1 / (Q : ℝ) ≤ 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have h34 : (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
          have h1 : (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          conv_lhs => arg 1; rw [h1]
          rw [← Real.rpow_sub hn_pos]; norm_num
        calc (E_a.card : ℝ) * (3 / (Q : ℝ))
            ≤ ((n : ℝ) / 2) * (3 * (2 / (n : ℝ) ^ (1 / 4 : ℝ))) := by
              have h3q : 3 / (Q : ℝ) = 3 * (1 / (Q : ℝ)) := by ring
              have h3m := mul_le_mul_of_nonneg_left hinvQ (by norm_num : (0 : ℝ) ≤ 3)
              have : 3 / (Q : ℝ) ≤ 3 * (2 / (n : ℝ) ^ (1 / 4 : ℝ)) := by linarith
              exact mul_le_mul hEa_le_half this (by positivity) (by positivity)
          _ = 3 * ((n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = 3 * (n : ℝ) ^ (3 / 4 : ℝ) := by rw [h34]
      linarith
                                                                                      
    let U := (E_a \ badE).image (2 * ·) ∩ A
    let V := (Finset.Icc 1 n).filter fun x => x ∈ A ∧ ¬ 2 ∣ x ∧ 3 ∣ x ∧ Nat.Coprime a x
                          
    have hU_card : (C_rho / 100 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (U.card : ℝ) := by
      have himg_sub : (E_a \ badE).image (2 * ·) ⊆ E6 := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        have hkE := (Finset.mem_sdiff.mp hk).1
        simp only [E_a, E6, Finset.mem_filter, Finset.mem_Icc] at hkE ⊢
        refine ⟨⟨by omega, by omega⟩, dvd_mul_right 2 k, ?_⟩
        intro h3
        rcases (by norm_num : Nat.Prime 3).dvd_mul.mp h3 with h32 | h3k
        · norm_num at h32
        · exact hkE.2 3 (Finset.mem_insert_self _ _) h3k
      have hmiss_U : ((E_a \ badE).image (2 * ·) \ A).card ≤ (E6 \ A).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff himg_sub Finset.Subset.rfl)
      have himg_card : ((E_a \ badE).image (2 * ·)).card = (E_a \ badE).card :=
        Finset.card_image_of_injective _ (fun x y h => by omega)
      have hbad_sub : badE ⊆ E_a := Finset.filter_subset _ _
      have hU_ge_nat : E_a.card ≤ U.card + badE.card + (E6 \ A).card := by
        have h1 : U.card + ((E_a \ badE).image (2 * ·) \ A).card = ((E_a \ badE).image (2 * ·)).card := by
          have := Finset.card_sdiff_add_card_inter ((E_a \ badE).image (2 * ·)) A
          rw [add_comm] at this; exact this
        have h2 : (E_a \ badE).card + badE.card = E_a.card := Finset.card_sdiff_add_card_eq_card hbad_sub
        omega
      have hU_ge : (U.card : ℝ) ≥ (E_a.card : ℝ) - (badE.card : ℝ) - ((E6 \ A).card : ℝ) := by
        have : (E_a.card : ℝ) ≤ (U.card : ℝ) + (badE.card : ℝ) + ((E6 \ A).card : ℝ) := by exact_mod_cast hU_ge_nat
        linarith
      have hE6_le : ((E6 \ A).card : ℝ) ≤
          (13 / 100 : ℝ) * rho a * (n : ℝ) + E_C6 * Real.sqrt (n : ℝ) + 20000 := by
        have : (0 : ℝ) ≤ ((M3 \ A).card : ℝ) := Nat.cast_nonneg _
        linarith
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]; exact hrpow_le (by norm_num)
      have h16_le : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hrpow_le (by norm_num)
      have h516_le : (n : ℝ) ^ (5 / 16 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hrpow_le (by norm_num)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_zero (n : ℝ)]; exact hrpow_le (by norm_num)
      have herr_tot : 1 + 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) + 10 * C_om * (n : ℝ) ^ (5 / 16 : ℝ) +
          15 * (n : ℝ) ^ (3 / 4 : ℝ) + E_C6 * Real.sqrt (n : ℝ) + 20000 ≤
          B_err * (n : ℝ) ^ (3 / 4 : ℝ) := by
        have ht1 : 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) ≤ 2 * C_om * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h16_le (by positivity)
        have ht2 : 10 * C_om * (n : ℝ) ^ (5 / 16 : ℝ) ≤ 10 * C_om * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h516_le (by positivity)
        have ht3 : E_C6 * Real.sqrt (n : ℝ) ≤ E_C6 * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_le hE_C6
        have ht4 : (0 : ℝ) ≤ (E_odd + 88 * C_om + 20 * C_om ^ 2 + 9984) * (n : ℝ) ^ (3 / 4 : ℝ) := by
          positivity
        dsimp [B_err]
        linarith
      have hU_ge2 : (U.card : ℝ) ≥ (1 / 3 - 1 / 6 - 13 / 100 : ℝ) * rho a * (n : ℝ) - B_err * (n : ℝ) ^ (3 / 4 : ℝ) := by
        linarith
                                                        
      have hmain : (11 / 300 : ℝ) * (C_rho * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) ≤
          (11 / 300 : ℝ) * (rho a * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hrho_a_n_lb (by norm_num)
      have hpos_term : (0 : ℝ) ≤ C_rho * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) := by positivity
      linarith
                                                   
    let d1 : ℕ := Nat.ceil ((C_rho / 600 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))))
    have hd1_ge : (C_rho / 600 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (d1 : ℝ) :=
      Nat.le_ceil _
    have hdeg1 : ∀ u ∈ U, d1 ≤ (V.filter fun v => Nat.Coprime u v).card := by
      intro u hu
      have hu_img := (Finset.mem_inter.mp hu).1
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu_img
      have hkE := (Finset.mem_sdiff.mp hk).1
      have hk_nbad := (Finset.mem_sdiff.mp hk).2
      have hk_pos : 0 < k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkE).1).1
      have hk_le : k ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkE).1).2.trans (Nat.div_le_self n 2)
      have hsum_le15 : ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ) ≤ 1 / 5 := by
        by_contra hgt; push Not at hgt
        exact hk_nbad (Finset.mem_filter.mpr ⟨hkE, hgt⟩)
      have hoddP_prod : (4 / 5 : ℝ) ≤ ∏ p ∈ oddP k, (1 - 1 / (p : ℝ)) := by
        have hb := bernoulli_prod_one_sub (oddP k) (fun p => 1 / (p : ℝ))
          (fun _ _ => by positivity) (fun p hp => by
            have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
            rw [div_le_one (by positivity)]; linarith)
        linarith
                                                                                       
      let Pu := insert 2 (a.primeFactors ∪ oddP k)
      have hPu_pr : ∀ p ∈ Pu, Nat.Prime p := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · norm_num
        · rcases Finset.mem_union.mp hp' with h1 | h2
          · exact Nat.prime_of_mem_primeFactors h1
          · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1
      have hPu_prod : (2 / 5 : ℝ) * rho a ≤ ∏ p ∈ Pu, (1 - 1 / (p : ℝ)) := by
        have h2_nmem : 2 ∉ a.primeFactors ∪ oddP k := by
          simp only [Finset.mem_union, oddP, Finset.mem_filter, not_or]
          exact ⟨fun h => ha_n2 (Nat.dvd_of_mem_primeFactors h), fun h => h.2 rfl⟩
        rw [Finset.prod_insert h2_nmem]
        have hu_ge := prod_one_sub_inv_union_ge (S₁ := a.primeFactors) (S₂ := oddP k)
          (fun p hp => Nat.prime_of_mem_primeFactors hp)
          (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
        rw [← rho_eq_prod ha_pos] at hu_ge
        have h1 : (1 - 1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
        rw [h1]
        have hm := mul_le_mul_of_nonneg_left hoddP_prod hrho_a_pos.le
        linarith
      have hPu_card : Pu.card ≤ 1 + a.primeFactors.card + k.primeFactors.card := by
        calc Pu.card ≤ 1 + (a.primeFactors ∪ oddP k).card := by
              dsimp only [Pu]
              have := Finset.card_insert_le 2 (a.primeFactors ∪ oddP k); omega
          _ ≤ 1 + (a.primeFactors.card + (oddP k).card) := by
              linarith [Finset.card_union_le a.primeFactors (oddP k)]
          _ ≤ 1 + a.primeFactors.card + k.primeFactors.card := by
              have : (oddP k).card ≤ k.primeFactors.card := Finset.card_filter_le _ _
              omega
      let M_pool := (Finset.Icc 1 (n / 3)).filter fun m => ∀ p ∈ Pu, ¬ p ∣ m
      have hM_pool_img : M_pool.image (3 * ·) ⊆ M3 := by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        simp only [M_pool, M3, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        refine ⟨⟨by omega, by omega⟩, ?_, dvd_mul_right 3 m⟩
        intro h2
        rcases (by norm_num : Nat.Prime 2).dvd_mul.mp h2 with h23 | h2m
        · norm_num at h23
        · exact hm.2 2 (Finset.mem_insert_self _ _) h2m
      have hM_pool_in_V : (M_pool.image (3 * ·)) ∩ A ⊆ V.filter fun v => Nat.Coprime (2 * k) v := by
        intro x hx
        obtain ⟨hx_img, hxA⟩ := Finset.mem_inter.mp hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx_img
        simp only [M_pool, V, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        have hm_n2 : ¬ 2 ∣ m := hm.2 2 (Finset.mem_insert_self _ _)
        have h3m_n2 : ¬ 2 ∣ (3 * m) := by
          intro h2; rcases (by norm_num : Nat.Prime 2).dvd_mul.mp h2 with h23 | h2m
          · norm_num at h23
          · exact hm_n2 h2m
        have hcop_am : Nat.Coprime a m := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨p, hpr, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hpa : p ∣ a := hpd.trans (Nat.gcd_dvd_left a m)
          have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_right a m)
          have hp_mem : p ∈ Pu := Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Nat.mem_primeFactors.mpr ⟨hpr, hpa, ha_pos.ne'⟩))
          exact hm.2 p hp_mem hpm
        have hcop_a3 : Nat.Coprime a 3 :=
          ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr ha_n3).symm
        have hcop_km : Nat.Coprime k m := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨p, hpr, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hpk : p ∣ k := hpd.trans (Nat.gcd_dvd_left k m)
          have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_right k m)
          by_cases hp2 : p = 2
          · subst hp2; exact hm_n2 hpm
          · have hp_mem : p ∈ Pu := Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpk, hk_pos.ne'⟩, hp2⟩))
            exact hm.2 p hp_mem hpm
        have hcop_k3 : Nat.Coprime k 3 :=
          ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
            ((Finset.mem_filter.mp hkE).2 3 (Finset.mem_insert_self _ _))).symm
        have hcop_2_3m : Nat.Coprime 2 (3 * m) :=
          (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h3m_n2
        exact ⟨⟨⟨by omega, by omega⟩, hxA, h3m_n2, dvd_mul_right 3 m, hcop_a3.mul_right hcop_am⟩,
          hcop_2_3m.mul_left (hcop_k3.mul_right hcop_km)⟩
      have hdeg_nat : M_pool.card ≤ (V.filter fun v => Nat.Coprime (2 * k) v).card + (M3 \ A).card := by
        have h1 : ((M_pool.image (3 * ·)) ∩ A).card + ((M_pool.image (3 * ·)) \ A).card =
            (M_pool.image (3 * ·)).card := by
          have := Finset.card_sdiff_add_card_inter (M_pool.image (3 * ·)) A
          rw [add_comm] at this; exact this
        have h2 : (M_pool.image (3 * ·)).card = M_pool.card :=
          Finset.card_image_of_injective _ (fun x y h => by omega)
        have h3 := Finset.card_le_card hM_pool_in_V
        have h4 : ((M_pool.image (3 * ·)) \ A).card ≤ (M3 \ A).card :=
          Finset.card_le_card (Finset.sdiff_subset_sdiff hM_pool_img Finset.Subset.rfl)
        omega
      have hleg := (abs_le.mp (coprimeCount_nat_legendre_le hPu_pr (Finset.insert_nonempty _ _) (n / 3))).1
      change -(2 : ℝ) ^ Pu.card ≤ (M_pool.card : ℝ) - ((n / 3 : ℕ) : ℝ) * (∏ p ∈ Pu, (1 - 1 / (p : ℝ))) at hleg
      have hthird : (n : ℝ) / 3 - 1 ≤ ((n / 3 : ℕ) : ℝ) := by
        have h1 : n ≤ 3 * (n / 3) + 2 := by omega
        have h2 : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h1
        linarith
      have h2Pu : (2 : ℝ) ^ Pu.card ≤ 2 * C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by
        calc (2 : ℝ) ^ Pu.card
            ≤ (2 : ℝ) ^ (1 + a.primeFactors.card + k.primeFactors.card) :=
              pow_le_pow_right₀ (by norm_num) hPu_card
          _ = 2 * ((2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ k.primeFactors.card) := by
              rw [pow_add, pow_add, pow_one]; ring
          _ ≤ 2 * ((C_om * (n : ℝ) ^ (1 / 16 : ℝ)) * (C_om * (n : ℝ) ^ (1 / 16 : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul (hom_le a ha_pos ha_le_n) (hom_le k hk_pos hk_le) (by positivity) (by positivity)
          _ = 2 * C_om ^ 2 * ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) := by ring
          _ = 2 * C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hM3_le : ((M3 \ A).card : ℝ) ≤
          (13 / 100 : ℝ) * rho a * (n : ℝ) + E_C6 * Real.sqrt (n : ℝ) + 20000 := by
        have : (0 : ℝ) ≤ ((E6 \ A).card : ℝ) := Nat.cast_nonneg _
        linarith
      have hdeg_r : (C_rho / 600 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤
          ((V.filter fun v => Nat.Coprime (2 * k) v).card : ℝ) := by
        have hdeg_cast : (M_pool.card : ℝ) ≤
            ((V.filter fun v => Nat.Coprime (2 * k) v).card : ℝ) + ((M3 \ A).card : ℝ) := by
          exact_mod_cast hdeg_nat
        have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow]; exact hrpow_le (by norm_num)
        have h18_le : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hrpow_le (by norm_num)
        have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_zero (n : ℝ)]; exact hrpow_le (by norm_num)
        have herr_tot : 1 + 2 * C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) + E_C6 * Real.sqrt (n : ℝ) + 20000 ≤
            B_err * (n : ℝ) ^ (3 / 4 : ℝ) := by
          have ht1 : 2 * C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) ≤ 2 * C_om ^ 2 * (n : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left h18_le (by positivity)
          have ht2 : E_C6 * Real.sqrt (n : ℝ) ≤ E_C6 * (n : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_le hE_C6
          have ht3 : (0 : ℝ) ≤ (E_odd + 100 * C_om + 18 * C_om ^ 2 + 9999) * (n : ℝ) ^ (3 / 4 : ℝ) := by
            positivity
          dsimp [B_err]
          linarith
        have hprod_le1 : ∏ p ∈ Pu, (1 - 1 / (p : ℝ)) ≤ 1 := prod_one_sub_inv_le_one hPu_pr
        have hprod_nn : 0 ≤ ∏ p ∈ Pu, (1 - 1 / (p : ℝ)) := prod_one_sub_inv_nonneg hPu_pr
        have hmp1 : ((n : ℝ) / 3 - 1) * (∏ p ∈ Pu, (1 - 1 / (p : ℝ))) ≤
            ((n / 3 : ℕ) : ℝ) * (∏ p ∈ Pu, (1 - 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_right hthird hprod_nn
        have hmp2 : ((n : ℝ) / 3) * ((2 / 5 : ℝ) * rho a) ≤ ((n : ℝ) / 3) * (∏ p ∈ Pu, (1 - 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hPu_prod (by positivity)
        have hmp3 : (2 / 15 : ℝ) * (rho a * (n : ℝ)) - 1 ≤ ((n / 3 : ℕ) : ℝ) * (∏ p ∈ Pu, (1 - 1 / (p : ℝ))) := by
          linarith
        have hmain : (1 / 300 : ℝ) * (C_rho * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) ≤
            (1 / 300 : ℝ) * (rho a * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hrho_a_n_lb (by norm_num)
        have hpos_term : (0 : ℝ) ≤ C_rho * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) := by positivity
        linarith
      exact Nat.ceil_le.mpr hdeg_r
    have hV_le : V.card ≤ n := by
      calc V.card ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
        _ = n := by simp
    have hkst_apply := hK1 U.card V.card d1 hV_le hU_card hd1_ge
    obtain ⟨SU, TV, hSU_U, hTV_V, hSU_card, hTV_card, hUV⟩ :=
      exists_kll_of_min_deg Nat.Coprime U V l d1 hl hdeg1 hkst_apply
    have hU_sub_A : U ⊆ A := Finset.inter_subset_right
    have hV_sub_A : V ⊆ A := fun v hv => (Finset.mem_filter.mp hv).2.1
    have hU_even : ∀ u ∈ U, 2 ∣ u := by
      intro u hu
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).1
      exact dvd_mul_right 2 k
    have hV_n2 : ∀ v ∈ V, ¬ 2 ∣ v := fun v hv => (Finset.mem_filter.mp hv).2.2.1
    have hV_3 : ∀ v ∈ V, 3 ∣ v := fun v hv => (Finset.mem_filter.mp hv).2.2.2.1
    have ha_U : ∀ u ∈ SU, Nat.Coprime a u := by
      intro u hu
      have hu_img := (Finset.mem_inter.mp (hSU_U hu)).1
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu_img
      have hkE := (Finset.mem_sdiff.mp hk).1
      have hcop_a2 : Nat.Coprime a 2 :=
        ((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr ha_n2).symm
      have hcop_ak : Nat.Coprime a k := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hpr, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hpa : p ∣ a := hpd.trans (Nat.gcd_dvd_left a k)
        have hpk : p ∣ k := hpd.trans (Nat.gcd_dvd_right a k)
        have hp_mem : p ∈ Pa := Finset.mem_insert_of_mem
          (Nat.mem_primeFactors.mpr ⟨hpr, hpa, ha_pos.ne'⟩)
        exact (Finset.mem_filter.mp hkE).2 p hp_mem hpk
      exact hcop_a2.mul_right hcop_ak
    have ha_V : ∀ v ∈ TV, Nat.Coprime a v := fun v hv =>
      (Finset.mem_filter.mp (hTV_V hv)).2.2.2.2
    refine isContained_K1ll_of_sets ha_A (hSU_U.trans hU_sub_A) (hTV_V.trans hV_sub_A)
      hSU_card hTV_card ?_ ?_ ?_ ha_U ha_V hUV
    · intro h; exact ha_n2 (hU_even a (hSU_U h))
    · intro h; exact ha_n3 (hV_3 a (hTV_V h))
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hV_n2 x (hTV_V hx2) (hU_even x (hSU_U hx1))
  ·                                                                    
    push Not at hcase
    let S := A.filter fun x => Nat.Coprime a x
    let S_E := S.filter fun x => 2 ∣ x
    let S_O := S.filter fun x => Odd x
    let V := S.erase a
    let U := S_O.filter fun y => 1 < y ∧ (9 / 20 : ℝ) ≤ rho y
                                      
    have hcomp_le : (((Finset.Icc 1 n) \ A).card : ℝ) ≤ (n : ℝ) / 3 + 2 := by
      have h1 : ((Finset.Icc 1 n) \ A).card + A.card = n := by
        have := Finset.card_sdiff_add_card_eq_card hA
        simpa using this
      have hth_ge : (2 : ℝ) * (n : ℝ) / 3 - 2 ≤ (threshold n : ℝ) := by
        have h2 : n ≤ 2 * (n / 2) + 1 := by omega
        have h3 : n ≤ 3 * (n / 3) + 2 := by omega
        have h6 : 6 * (n / 6) ≤ n := Nat.mul_div_le n 6
        have h2r : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
        have h3r : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h3
        have h6r : 6 * ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h6
        have hth : (threshold n : ℝ) = ((n / 2 : ℕ) : ℝ) + ((n / 3 : ℕ) : ℝ) - ((n / 6 : ℕ) : ℝ) := by
          unfold threshold
          have hsub : n / 6 ≤ n / 2 + n / 3 := by omega
          rw [Nat.cast_sub hsub, Nat.cast_add]
        linarith
      have h1r : (((Finset.Icc 1 n) \ A).card : ℝ) + (A.card : ℝ) = (n : ℝ) := by exact_mod_cast h1
      have hcAr : (threshold n : ℝ) < (A.card : ℝ) := by exact_mod_cast hcA
      linarith
                                                               
    have hS_lb : (S.card : ℝ) ≥ (rho a - 1 / 3 : ℝ) * (n : ℝ) - C_om * (n : ℝ) ^ (1 / 16 : ℝ) - 2 := by
      let Na := (Finset.Icc 1 n).filter fun x => Nat.Coprime x a
      have hNa_eq : Na.card = coprimeCount n a.primeFactors := (coprimeCount_eq_coprime_card n a ha_pos).symm
      have hNa_lb : (Na.card : ℝ) ≥ (n : ℝ) * rho a - (2 : ℝ) ^ a.primeFactors.card := by
        rw [hNa_eq]
        by_cases ha1 : a.primeFactors.Nonempty
        · have hleg := (abs_le.mp (coprimeCount_nat_legendre_le
            (fun p hp => Nat.prime_of_mem_primeFactors hp) ha1 n)).1
          rw [← rho_eq_prod ha_pos] at hleg
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at ha1
          rw [ha1, coprimeCount_empty, Finset.card_empty, pow_zero]
          have : rho a = 1 := by rw [rho_eq_prod ha_pos, ha1, Finset.prod_empty]
          rw [this]; linarith
      have hNa_sub : Na ⊆ S ∪ ((Finset.Icc 1 n) \ A) := by
        intro x hx
        simp only [Na, S, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at hx ⊢
        by_cases hxA : x ∈ A
        · left; exact ⟨hxA, hx.2.symm⟩
        · right; exact ⟨hx.1, hxA⟩
      have hnat : Na.card ≤ S.card + ((Finset.Icc 1 n) \ A).card :=
        (Finset.card_le_card hNa_sub).trans (Finset.card_union_le _ _)
      have hnr : (Na.card : ℝ) ≤ (S.card : ℝ) + (((Finset.Icc 1 n) \ A).card : ℝ) := by exact_mod_cast hnat
      have h2om := hom_le a ha_pos ha_le_n
      linarith
                                                             
    have hSE_ub : (S_E.card : ℝ) ≤ ((n : ℝ) / 2) * rho a + C_om * (n : ℝ) ^ (1 / 16 : ℝ) := by
      let Na2 := (Finset.Icc 1 (n / 2)).filter fun k => Nat.Coprime k a
      have hSE_le_Na2 : S_E.card ≤ Na2.card := by
        refine Finset.card_le_card_of_injOn (· / 2) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe] at hx ⊢
          simp only [S_E, S, Na2, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
          obtain ⟨⟨hxA, hcop⟩, h2x⟩ := hx
          have hxI := Finset.mem_Icc.mp (hA hxA)
          refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hxI.1 h2x) (by norm_num), Nat.div_le_div_right hxI.2⟩, ?_⟩
          have hmul : 2 * (x / 2) = x := Nat.mul_div_cancel' h2x
          rw [← hmul] at hcop
          exact (Nat.coprime_mul_iff_right.mp hcop).2.symm
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_coe] at hx₁ hx₂
          dsimp at heq
          have h1 : 2 ∣ x₁ := (Finset.mem_filter.mp hx₁).2
          have h2 : 2 ∣ x₂ := (Finset.mem_filter.mp hx₂).2
          calc x₁ = 2 * (x₁ / 2) := (Nat.mul_div_cancel' h1).symm
            _ = 2 * (x₂ / 2) := by rw [heq]
            _ = x₂ := Nat.mul_div_cancel' h2
      have hNa2_eq : Na2.card = coprimeCount (n / 2) a.primeFactors :=
        (coprimeCount_eq_coprime_card (n / 2) a ha_pos).symm
      have hNa2_ub : (Na2.card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * rho a + (2 : ℝ) ^ a.primeFactors.card := by
        rw [hNa2_eq]
        by_cases ha1 : a.primeFactors.Nonempty
        · have hleg := (abs_le.mp (coprimeCount_nat_legendre_le
            (fun p hp => Nat.prime_of_mem_primeFactors hp) ha1 (n / 2))).2
          rw [← rho_eq_prod ha_pos] at hleg
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at ha1
          rw [ha1, coprimeCount_empty, Finset.card_empty, pow_zero]
          have : rho a = 1 := by rw [rho_eq_prod ha_pos, ha1, Finset.prod_empty]
          rw [this]; linarith
      have hfl : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
      have h2om := hom_le a ha_pos ha_le_n
      have hSE_r : (S_E.card : ℝ) ≤ (Na2.card : ℝ) := by exact_mod_cast hSE_le_Na2
      have hfl_rho : (↑(n / 2) : ℝ) * rho a ≤ (↑n / 2 : ℝ) * rho a :=
        mul_le_mul_of_nonneg_right hfl (le_of_lt hrho_a_pos)
      linarith only [hNa2_ub, hfl_rho, h2om, hSE_r]
                                                                                
    have hSO_lb : (S_O.card : ℝ) ≥ (1 / 24 : ℝ) * (n : ℝ) - 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) - 2 := by
      have hpartS : S_E ∪ S_O = S := by
        ext x; simp only [S_E, S_O, Finset.mem_union, Finset.mem_filter, Nat.odd_iff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases h2 : 2 ∣ x
          · left; exact ⟨h, h2⟩
          · right; exact ⟨h, by omega⟩
      have hdisjS : Disjoint S_E S_O := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := Nat.odd_iff.mp (Finset.mem_filter.mp h2).2
        omega
      have hcardS : S_E.card + S_O.card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisjS, hpartS]
      have hcardSr : (S_E.card : ℝ) + (S_O.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hcardS
      have hcase_n : (3 / 4 : ℝ) * (n : ℝ) ≤ rho a * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcase (le_of_lt hn_pos)
      nlinarith only [hS_lb, hSE_ub, hcardSr, hcase_n]
                                            
    have hU2_card : (1 / 200 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (U.card : ℝ) := by
      let BadOdd := (Finset.Icc 1 n).filter fun x => Odd x ∧ rho x ≤ (9 / 20 : ℝ)
      have hSO_sub : S_O ⊆ U ∪ ({1} : Finset ℕ) ∪ BadOdd := by
        intro y hy
        have hy' := Finset.mem_filter.mp hy
        have hyA : y ∈ A := (Finset.mem_filter.mp hy'.1).1
        have hyI : y ∈ Finset.Icc 1 n := hA hyA
        have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hyI).1
        simp only [U, BadOdd, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
        by_cases hy_eq1 : y = 1
        · left; right; exact hy_eq1
        · by_cases hrho : (9 / 20 : ℝ) ≤ rho y
          · left; left; exact ⟨hy, by omega, hrho⟩
          · right; exact ⟨hyI, hy'.2, le_of_not_ge hrho⟩
      have hnat : S_O.card ≤ U.card + 1 + BadOdd.card := by
        calc S_O.card ≤ (U ∪ {1} ∪ BadOdd).card := Finset.card_le_card hSO_sub
          _ ≤ (U ∪ {1}).card + BadOdd.card := Finset.card_union_le _ _
          _ ≤ U.card + ({1} : Finset ℕ).card + BadOdd.card := by linarith [Finset.card_union_le U {1}]
          _ = U.card + 1 + BadOdd.card := by simp
      have hnr : (S_O.card : ℝ) ≤ (U.card : ℝ) + 1 + (BadOdd.card : ℝ) := by exact_mod_cast hnat
      have hbo := hodd_bound n
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]; exact hrpow_le (by norm_num)
      have h16_le : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hrpow_le (by norm_num)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_zero (n : ℝ)]; exact hrpow_le (by norm_num)
      have herr_tot : 3 + 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) + E_odd * Real.sqrt (n : ℝ) ≤
          B_err * (n : ℝ) ^ (3 / 4 : ℝ) := by
        have ht1 : 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) ≤ 2 * C_om * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h16_le (by positivity)
        have ht2 : E_odd * Real.sqrt (n : ℝ) ≤ E_odd * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_le hE_odd
        have ht3 : (0 : ℝ) ≤ (E_C6 + 98 * C_om + 20 * C_om ^ 2 + 29997) * (n : ℝ) ^ (3 / 4 : ℝ) := by
          positivity
        dsimp [B_err]
        linarith
      have hn_rpow_le : (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (n : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (n : ℝ)]
        exact hrpow_le (by
          have : (0 : ℝ) ≤ 1 / (8 * (l : ℝ)) := by positivity
          linarith)
                                                                              
      linarith
                                                                             
    let d2 : ℕ := Nat.ceil ((1 / 500 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))))
    have hd2_ge : (1 / 500 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (d2 : ℝ) := Nat.le_ceil _
    have hdeg2 : ∀ y ∈ U, d2 ≤ (V.filter fun z => Nat.Coprime y z).card := by
      intro y hy
      have hySO := (Finset.mem_filter.mp hy).1
      have hy_gt1 : 1 < y := (Finset.mem_filter.mp hy).2.1
      have hrho_y : (9 / 20 : ℝ) ≤ rho y := (Finset.mem_filter.mp hy).2.2
      have hyS := (Finset.mem_filter.mp hySO).1
      have hyA : y ∈ A := (Finset.mem_filter.mp hyS).1
      have hyI := Finset.mem_Icc.mp (hA hyA)
      have hy_pos : 0 < y := by omega
      have hy_le : y ≤ n := hyI.2
      let Nay := (Finset.Icc 1 n).filter fun z => Nat.Coprime z (a * y)
      have hNay_eq : Nay.card = coprimeCount n (a * y).primeFactors :=
        (coprimeCount_eq_coprime_card n (a * y) (Nat.mul_pos ha_pos hy_pos)).symm
      have hNay_lb : (Nay.card : ℝ) ≥ (n : ℝ) * rho a * rho y - (2 : ℝ) ^ (a * y).primeFactors.card := by
        rw [hNay_eq]
        have hrm := rho_mul_ge ha_pos hy_pos
        by_cases hne : (a * y).primeFactors.Nonempty
        · have hleg := (abs_le.mp (coprimeCount_nat_legendre_le
            (fun p hp => Nat.prime_of_mem_primeFactors hp) hne n)).1
          rw [← rho_eq_prod (Nat.mul_pos ha_pos hy_pos)] at hleg
          have hm1 : (n : ℝ) * (rho a * rho y) ≤ (n : ℝ) * rho (a * y) :=
            mul_le_mul_of_nonneg_left hrm hn_pos.le
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, coprimeCount_empty, Finset.card_empty, pow_zero]
          have h1 : rho (a * y) = 1 := by
            rw [rho_eq_prod (Nat.mul_pos ha_pos hy_pos), hne, Finset.prod_empty]
          have h2 : rho a * rho y ≤ 1 := by
            have := rho_le_one a; have := rho_le_one y
            nlinarith only [rho_le_one a, rho_le_one y, rho_pos ha_pos, rho_pos hy_pos]
          have hn_rho_mul_le : (n : ℝ) * rho a * rho y ≤ (n : ℝ) := by
            nlinarith only [h2, hn_pos]
          linarith only [hn_rho_mul_le]
      have hNay_sub : Nay ⊆ (V.filter fun z => Nat.Coprime y z) ∪ ((Finset.Icc 1 n) \ A) ∪ {a} := by
        intro z hz
        simp only [Nay, V, S, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_erase, Finset.mem_singleton] at hz ⊢
        obtain ⟨hzI, hcop_zay⟩ := hz
        have hcop_za : Nat.Coprime z a := (Nat.coprime_mul_iff_right.mp hcop_zay).1
        have hcop_zy : Nat.Coprime z y := (Nat.coprime_mul_iff_right.mp hcop_zay).2
        by_cases hza : z = a
        · right; exact hza
        · by_cases hzA : z ∈ A
          · left; left; exact ⟨⟨hza, ⟨hzA, hcop_za.symm⟩⟩, hcop_zy.symm⟩
          · left; right; exact ⟨hzI, hzA⟩
      have hnat : Nay.card ≤ (V.filter fun z => Nat.Coprime y z).card + ((Finset.Icc 1 n) \ A).card + 1 := by
        calc Nay.card ≤ ((V.filter fun z => Nat.Coprime y z) ∪ ((Finset.Icc 1 n) \ A) ∪ {a}).card :=
              Finset.card_le_card hNay_sub
          _ ≤ ((V.filter fun z => Nat.Coprime y z) ∪ ((Finset.Icc 1 n) \ A)).card + ({a} : Finset ℕ).card :=
              Finset.card_union_le _ _
          _ ≤ (V.filter fun z => Nat.Coprime y z).card + ((Finset.Icc 1 n) \ A).card + 1 := by
              have := Finset.card_union_le (V.filter fun z => Nat.Coprime y z) ((Finset.Icc 1 n) \ A)
              simp; omega
      have hpf_ay : (a * y).primeFactors.card ≤ a.primeFactors.card + y.primeFactors.card := by
        rw [Nat.primeFactors_mul ha_pos.ne' hy_pos.ne']
        exact Finset.card_union_le _ _
      have h2ay : (2 : ℝ) ^ (a * y).primeFactors.card ≤ C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by
        calc (2 : ℝ) ^ (a * y).primeFactors.card
            ≤ (2 : ℝ) ^ (a.primeFactors.card + y.primeFactors.card) :=
              pow_le_pow_right₀ (by norm_num) hpf_ay
          _ = (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ y.primeFactors.card := pow_add _ _ _
          _ ≤ (C_om * (n : ℝ) ^ (1 / 16 : ℝ)) * (C_om * (n : ℝ) ^ (1 / 16 : ℝ)) :=
              mul_le_mul (hom_le a ha_pos ha_le_n) (hom_le y hy_pos hy_le) (by positivity) (by positivity)
          _ = C_om ^ 2 * ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) := by ring
          _ = C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have h18_le : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hrpow_le (by norm_num)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_zero (n : ℝ)]; exact hrpow_le (by norm_num)
      have herr_tot : 3 + C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) ≤ B_err * (n : ℝ) ^ (3 / 4 : ℝ) := by
        have ht1 : C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) ≤ C_om ^ 2 * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h18_le (by positivity)
        have ht2 : (0 : ℝ) ≤ (E_C6 + E_odd + 100 * C_om + 19 * C_om ^ 2 + 29997) * (n : ℝ) ^ (3 / 4 : ℝ) := by
          positivity
        dsimp [B_err]
        linarith
      have hn_rpow_le : (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (n : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (n : ℝ)]
        exact hrpow_le (by
          have : (0 : ℝ) ≤ 1 / (8 * (l : ℝ)) := by positivity
          linarith)
      have hnr : (Nay.card : ℝ) ≤ ((V.filter fun z => Nat.Coprime y z).card : ℝ) +
          (((Finset.Icc 1 n) \ A).card : ℝ) + 1 := by exact_mod_cast hnat
                                                                                                         
      have hdeg_r : (1 / 500 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤
          ((V.filter fun z => Nat.Coprime y z).card : ℝ) := by
        have hprod_ge : (27 / 80 : ℝ) ≤ rho a * rho y := by
          have : (3 / 4 : ℝ) * (9 / 20 : ℝ) ≤ rho a * rho y :=
            mul_le_mul hcase hrho_y (by norm_num) hrho_a_pos.le
          linarith
        have hm1 : (27 / 80 : ℝ) * (n : ℝ) ≤ (n : ℝ) * rho a * rho y := by
          have := mul_le_mul_of_nonneg_left hprod_ge hn_pos.le
          linarith
        linarith
      exact Nat.ceil_le.mpr hdeg_r
    have hV2_le : V.card ≤ n := by
      have hV_sub_A : V ⊆ A := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
      calc V.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card (hV_sub_A.trans hA)
        _ = n := by simp
    have hkst_apply := hK2 U.card V.card d2 hV2_le hU2_card hd2_ge
    obtain ⟨SU, TV, hSU_U, hTV_V, hSU_card, hTV_card, hUV⟩ :=
      exists_kll_of_min_deg Nat.Coprime U V l d2 hl hdeg2 hkst_apply
    have hU2_sub_S : U ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hV2_sub_S : V ⊆ S := Finset.erase_subset _ _
    have hS_sub_A : S ⊆ A := Finset.filter_subset _ _
    have ha_U : ∀ u ∈ SU, Nat.Coprime a u := fun u hu => (Finset.mem_filter.mp (hU2_sub_S (hSU_U hu))).2
    have ha_V : ∀ v ∈ TV, Nat.Coprime a v := fun v hv => (Finset.mem_filter.mp (hV2_sub_S (hTV_V hv))).2
    refine isContained_K1ll_of_sets ha_A (hSU_U.trans (hU2_sub_S.trans hS_sub_A))
      (hTV_V.trans (hV2_sub_S.trans hS_sub_A)) hSU_card hTV_card ?_ ?_ ?_ ha_U ha_V hUV
    · intro haSU
      have h1 : 1 < a := (Finset.mem_filter.mp (hSU_U haSU)).2.1
      have hcop : Nat.Coprime a a := ha_U a haSU
      have hgcd : a.gcd a = 1 := hcop.gcd_eq_one
      rw [Nat.gcd_self] at hgcd
      omega
    · intro haTV
      exact (Finset.mem_erase.mp (hTV_V haTV)).1 rfl
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hgt1 : 1 < x := (Finset.mem_filter.mp (hSU_U hx1)).2.1
      have hcop : Nat.Coprime x x := hUV x hx1 x hx2
      have hgcd : x.gcd x = 1 := hcop.gcd_eq_one
      rw [Nat.gcd_self] at hgcd
      omega

end Erdos883
end P883SectionPart2

section P883SectionMain

   
                                                                              

                                                                       
                                                                                
                                                                                 

                                                                             
                                                                               
                                               
  

open Filter

namespace Erdos883

                                                        
                                                                             
                                                                       
                           
theorem erdos_883_part_i :
    ∀ (n : ℕ) (A : Finset ℕ),
      A ⊆ Finset.Icc 1 n →
      n / 2 + n / 3 - n / 6 < A.card →
      ∀ l : ℕ, Odd l → 3 ≤ l → l ≤ n / 3 + 1 →
        l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  intro n A hA hc l hl_odd hl3 hln
  have hth : threshold n < A.card := hc
  by_cases h1 : n ≤ 255
  · exact erdos_883_part_i_le_255 h1 hA hth hl_odd hl3 hln
  · by_cases h2 : n ≤ 5000
    · exact erdos_883_part_i_mid (by omega) h2 hA hth hl_odd hl3 hln
    · by_cases h3 : n ≤ 1000000000
      · exact erdos_883_part_i_analytic_mid (by omega) h3 hA hth hl_odd hl3 hln
      · exact erdos_883_part_i_tail (by omega) hA hth hl_odd hl3 hln

                                                                                  
theorem erdos_883.parts.i :
    ∀ (n : ℕ) (A : Finset ℕ),
      A ⊆ Finset.Icc 1 n →
      n / 2 + n / 3 - n / 6 < A.card →
      ∀ l : ℕ, Odd l → 3 ≤ l → l ≤ n / 3 + 1 →
        l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths :=
  erdos_883_part_i

                                                                                   
theorem erdos_883.parts.ii :
    ∀ l : ℕ, 1 ≤ l → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 n →
      n / 2 + n / 3 - n / 6 < A.card →
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![1, l, l] i))).IsContained
        (coprimeGraph.induce (A : Set ℕ)) :=
  erdos_883_part_ii

end Erdos883
end P883SectionMain

theorem Conjectures.Erdos.P883 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let coprimeGraph : SimpleGraph ℕ := SimpleGraph.fromRel Nat.Coprime;
(∀ (n : ℕ) (A : Finset ℕ),
      A ⊆ Finset.Icc 1 n →
      n / 2 + n / 3 - n / 6 < A.card →
      ∀ l : ℕ, Odd l → 3 ≤ l → l ≤ n / 3 + 1 →
        (SimpleGraph.cycleGraph l).IsContained (coprimeGraph.induce (A : Set ℕ))) ∧
(∀ l : ℕ, 1 ≤ l → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 n →
      n / 2 + n / 3 - n / 6 < A.card →
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![1, l, l] i))).IsContained
        (coprimeGraph.induce (A : Set ℕ)))
) := by
  constructor
  · intro n A hA hcard l hOdd hl3 hle
    have t := Erdos883.erdos_883.parts.i n A hA hcard l hOdd hl3 hle
    have hl : 2 < l := by omega
    exact (SimpleGraph.cycleGraph_isContained_iff hl).mpr t.1
  · exact Erdos883.erdos_883.parts.ii

/-
Copyright 2026 Chris Hamilton. Chris Hamilton formalized both parts. The mathematics is due to Paul Erdős and Gábor N. Sárközy, Gábor N. Sárközy, and the finite-range work credited to Cecil Jentges. Full attributions and upstream license: https://github.com/hamiltoneyeinc/erdos883-lean/tree/7309ba560c2096927bc793d872201b6924f1f811
Apache License 2.0 applies. See LICENSE at the repository root. The problem statement draws on Google DeepMind Formal Conjectures. This port adapts the existing proof to Mathlib 4.36 and expresses cycles by graph containment.
-/
