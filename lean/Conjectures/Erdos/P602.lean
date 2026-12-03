import Mathlib

/-!
# Erdos Problem 602

Adapted from lefttosolve2/open-math-agents (proofs/Erdos602.erdos_602.lean, Apache License 2.0 / MIT).
The upstream statement definitions (IsMonochromatic, HasPropertyB, and Erdos602.erdos_602) are
inlined from google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/602.lean,
commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53), Copyright 2026 The Formal Conjectures Authors,
Apache License 2.0, and ported for standalone Mathlib-only verification.
-/

open Set Bool WellFounded Nat Or in
private theorem p602_core :
(
∀ {α : Type*} {I : Type*} (A : I → Set α),
  (∀ i, (A i).Countable ∧ (A i).Infinite) →
  (∀ i j, i ≠ j → (A i ∩ A j).Finite) →
  (∀ i j, i ≠ j → Set.ncard (A i ∩ A j) ≠ 1) →
  let IsMonochromatic (f : α → Fin 2) (S : Set α) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, f x = f y;
  let HasPropertyB (A : I → Set α) : Prop :=
    ∃ f : α → Fin 2, ∀ i, ¬ IsMonochromatic f (A i);
  HasPropertyB A
) := by
  classical
  intro α I A H F D
  let M := Bool → Set α
  let S (f : M) i := ∀ c, ∃ x ∈ A i, x ∈ f c
  let O (f : M) := ∀ x ∈ f false, x ∉ f true
  let C f := O f ∧ ∀ c, ∀ y ∈ f c, ∀ i, y ∈ A i → S f i
  let G f (l : I → Bool) c z K :=
    Set.Finite K ∧ (∀ k ∈ K, S f k ∧ l k = c) ∧
      ∀ i, z ∈ A i → ¬S f i → ∃ k ∈ K, ∃ x ∈ A i ∩ A k, ∀ d, x ∉ f d
  have m {f g : M} (h : f ≤ g) {i} (k : S f i) : S g i :=
    λ c ↦ let ⟨x, a, b⟩ := k c
    ⟨x, a, h c b⟩
  have T {i j u} (p : u ∈ A i ∩ A j) (h : i ≠ j) : ∃ x ∈ A i ∩ A j, x ≠ u := by
    by_contra k
    push Not at k
    exact D i j h (ncard_eq_one.2 ⟨u, Set.ext λ x ↦ ⟨k x, λ h ↦ h.symm ▸ p⟩⟩)
  have W {f : M} {i} c {x z} (a : x ∈ A i) (b : x ∈ f c) (e : z ∈ A i) (k : z ∈ f !c) : S f i :=
    λ d ↦ (eq_or_eq_not d c).elim (λ h ↦ ⟨x, a, h ▸ b⟩) λ h ↦ ⟨z, e, h ▸ k⟩
  have L {f l c k w} (a : S f k) (b : l k = c) (e : w ∈ A k) (p : w ∈ f c)
      (q : ∀ x ∈ A k, x ∈ f c → x = w) : G f l c w {k} :=
    ⟨toFinite _, λ _ h ↦ h.symm ▸ ⟨a, b⟩, λ i r s ↦
      let ⟨x, t, v⟩ := T ⟨r, e⟩ λ h ↦ s (h ▸ a)
      ⟨k, rfl, x, t, λ d u ↦ (eq_or_eq_not d c).elim
        (λ h ↦ v (q x t.2 (h ▸ u))) λ h ↦ s (W _ r p t.1 (h ▸ u))⟩⟩
  have ⟨f, z⟩ := zorn_le₀ {f | C f} λ T h c ↦
    ⟨sSup T,
      ⟨λ x ⟨_, ⟨⟨_, a⟩, rfl⟩, p⟩ ⟨_, ⟨⟨_, b⟩, rfl⟩, q⟩ ↦
        (c.total a b).elim (λ k ↦ (h b).1 x (k _ p) q) λ k ↦ (h a).1 x p (k _ q),
       λ d y ⟨_, ⟨⟨_, a⟩, rfl⟩, p⟩ i j ↦ m (le_sSup a) ((h a).2 d y p i j)⟩,
      λ _ ↦ le_sSup⟩
  have P a : S f a := by
    by_contra Y
    have B {i} (s : ¬S f i) {x} (p : x ∈ A i) d : x ∉ f d := λ h ↦ s (z.1.2 d x h i p)
    let u v w d := f d ∪ {cond d w v}
    have K {v w} (p : v ∈ A a) (q : w ∈ A a) (r : v ≠ w) : O (u v w) ∧ S (u v w) a :=
      ⟨by rintro x (h | rfl) (k | rfl)
          exact z.1.1 x h k
          exact B Y q _ h
          exact B Y p _ k
          exact r rfl,
       W false p (inr rfl) q (inr rfl)⟩
    by_cases X : ∃ b, b ≠ a ∧ ¬S f b ∧ (A a ∩ A b).Nonempty
    have ⟨b, r, n, w, p, q⟩ := X
    have ⟨v, ⟨s, t⟩, e⟩ := T ⟨p, q⟩ r.symm
    let Q := Σ g, {l // O g ∧ (⋃ c, g c \ f c).Countable ∧ ∀ c, ∀ z ∈ g c \ f c, ∃ K, G g l c z K}
    have ⟨o, j⟩ := K s p e
    let Z : Q := ⟨u v w, λ i ↦ decide (i ≠ a), o,
      ((countable_singleton w).insert v).mono (by
        rintro z ⟨_, ⟨d, rfl⟩, h | rfl, k⟩
        cases k h
        cases d <;> simp),
      by rintro c z ⟨h | rfl, k⟩
         cases k h
         cases c
         exact ⟨{a}, L j (by simp) s (inr rfl) λ _ y h ↦ h.elim (absurd · (B Y y _)) id⟩
         exact ⟨{b}, L (W false t (inr rfl) q (inr rfl)) (by simp [r]) q
           (inr rfl) λ _ y h ↦ h.elim (absurd · (B n y _)) id⟩⟩
    have N (s : Q) y : ∃ t : Q, s.1 ≤ t.1 ∧ ∀ c, y ∈ s.1 c \ f c → ∀ i, y ∈ A i → S t.1 i :=
      if h : ∃ c, y ∈ s.1 c \ f c then by
        rcases s with ⟨g, l, o, p, r⟩
        have ⟨c, e⟩ := h
        have ⟨K, u, v, w⟩ := r c y e
        let U := {x | (∀ d, x ∉ g d) ∧ ∃ k ∈ K, x ∈ A k}
        have E i (j : i ∉ K) : (A i ∩ U).Finite :=
          (u.biUnion λ k h ↦ F i k λ p ↦ j (p ▸ h)).subset
            λ _ ⟨p, _, k, h, q⟩ ↦ mem_biUnion h ⟨p, q⟩
        obtain ⟨_, _⟩ := exists_wellFoundedLT α
        let R (x : α) (t : ∀ u < x, Prop) :=
          ∃ i, y ∈ A i ∧ ¬S g i ∧ IsGreatest (A i ∩ U) x ∧ ∀ u ∈ A i ∩ U, ∀ h, ¬t u h
        let J := wellFounded_lt.fix R
        have D x : J x = R x λ u _ ↦ J u := fix_eq ..
        have k {x} (h : J x) : x ∈ U := (D x ▸ h).choose_spec.2.2.1.1.2
        let g' d := g d ∪ {x | d = !c ∧ J x}
        let l' i := if S g i then l i else !c
        have t : g ≤ g' := λ _ _ ↦ inl
        have Z i (p : y ∈ A i) : S g' i :=
          if h : S g i then m t h else
            let ⟨k, r, z, b, d⟩ := w i p h
            let ⟨x, q, o⟩ := exists_max_image (A i ∩ U) id
              (E i λ j ↦ h (v i j).1) ⟨z, b.1, d, k, r, b.2⟩
            by_contra λ j ↦
              have s {u} (q : u ∈ A i) r := j (W _ p (inl e.1) q (inr ⟨rfl, r⟩))
              s q.1 ((D x).symm ▸ ⟨i, p, h, ⟨q, o⟩, λ u q _ ↦ s q.1⟩)
        let q x := if h : J x then (D x ▸ h).choose else a
        have V {x} (h : J x) : G g' l' (!c) x {q x} := by
          dsimp [q]
          rw [dite_eq_left h]
          have ⟨p, r, ⟨⟨t, _⟩, o⟩, b⟩ := (D x ▸ h).choose_spec
          exact L (Z _ p) (ite_eq_right r) t (inr ⟨rfl, h⟩) λ u j d ↦
            d.elim (λ s ↦ absurd (W _ p e.1 j s) r) λ ⟨_, s⟩ ↦
              by_contra λ i ↦ b u ⟨j, k s⟩ ((o ⟨j, k s⟩).lt_of_ne i) s
        have Y {k d} (h : S g k ∧ l k = d) : S g' k ∧ l' k = d :=
          ⟨m t h.1, (ite_eq_left h.1).trans h.2⟩
        refine ⟨⟨g', l',
          λ x a b ↦ a.elim (λ a ↦ b.elim (o x a) λ h ↦ (k h.2).1 _ a)
            λ ⟨h, j⟩ ↦ b.elim ((k j).1 _) λ ⟨i, _⟩ ↦ (nomatch h.trans i.symm),
          (p.union (u.countable.biUnion λ k _ ↦ (H k).1)).mono
            λ _ ⟨_, ⟨d, rfl⟩, a, b⟩ ↦ a.elim (λ a ↦ inl ⟨_, ⟨d, rfl⟩, a, b⟩)
              λ ⟨_, j⟩ ↦ let ⟨_, _, h, p⟩ := k j
              inr (mem_biUnion h p),
          by rintro d z ⟨a | ⟨rfl, j⟩, b⟩
             have ⟨B, p, s, u⟩ := r d z ⟨a, b⟩
             rcases eq_or_eq_not d c with h | rfl
             exact ⟨B, p, λ k ↦ Y ∘ s k, λ i p r ↦
               let ⟨k, w, x, u, v⟩ := u i p (r ∘ m t)
               ⟨k, w, x, u, λ e b ↦ b.elim (v e) λ ⟨_, j⟩ ↦
                 r (W _ p (inl (h ▸ a)) u.1 (inr ⟨rfl, j⟩))⟩⟩
             exact ⟨B ∪ q '' ⋃ k ∈ B, A k ∩ {x | J x},
               p.union ((p.biUnion λ i w ↦
                 (E i λ h ↦ c.not_ne_self ((s i w).2 ▸ (v i h).2)).subset
                   (λ _ h ↦ ⟨h.1, k h.2⟩ : A i ∩ {x | J x} ⊆ A i ∩ U)).image q),
               λ i h ↦ h.elim (Y ∘ s i) λ ⟨_, ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, j⟩, h⟩ ↦
                 h ▸ (V j).2.1 _ rfl,
               λ i p r ↦
                 let ⟨k, w, x, u, v⟩ := u i p (r ∘ m t)
                 if j : J x then
                   let ⟨_, e, b⟩ := (V j).2.2 i u.1 r
                   ⟨q x, inr ⟨x, mem_biUnion w ⟨u.2, j⟩, rfl⟩, e ▸ b⟩
                 else ⟨k, inl w, x, u, λ e b ↦ b.elim (v e) (absurd ·.2 j)⟩⟩
             exact ⟨{q z}, V j⟩⟩,
          t, λ _ _ ↦ Z⟩
      else ⟨s, le_rfl, λ c k ↦ (h ⟨c, k⟩).elim⟩
    choose K k h using N
    choose e d using λ s : Q ↦ (@countable_iff_exists_subset_range _ ⟨v⟩ _).1 s.2.2.2.1
    let s : ℕ → Q := wellFounded_lt.fix λ
      | 0, _ => Z
      | n + 1, h => K (h n (by omega))
          (e (h n.unpair.1 (lt_succ_of_le n.unpair_left_le)) n.unpair.2)
    have q : s 0 = Z := fix_eq ..
    have t n : s (n + 1) = K (s n) (e (s n.unpair.1) n.unpair.2) := fix_eq ..
    have o : Monotone λ n ↦ (s n).1 := monotone_nat_of_le_succ λ n ↦ t n ▸ k _ _
    let g c := ⋃ n, (s n).1 c
    have l n : (s n).1 ≤ g := λ c x h ↦ ⟨_, ⟨n, rfl⟩, h⟩
    have p : Z.1 ≤ g := q ▸ l 0
    have r : f ≤ g := λ c x h ↦ p c (inl h)
    exact Y (m (z.le_of_ge (y := g)
      ⟨λ x ⟨_, ⟨i, rfl⟩, a⟩ ⟨_, ⟨j, rfl⟩, b⟩ ↦
        (s (i ⊔ j)).2.2.1 x (o le_sup_left _ a) (o le_sup_right _ b),
       λ c y ⟨_, ⟨i, rfl⟩, a⟩ k j ↦
        if b : y ∈ f c then m r (z.1.2 c y b k j)
        else
          let ⟨w, u⟩ := d (s i) ⟨_, ⟨c, rfl⟩, a, b⟩
          m (l _) (by
            rw [t, unpair_pair, u]
            exact h _ _ c ⟨o (i.left_le_pair w) c a, b⟩ k j)⟩ r) (m p j))
    have ⟨v, p, w, q, r⟩ := (H a).2.nontrivial
    have ⟨o, j⟩ := K p q r
    have l : f ≤ u v w := λ _ _ ↦ inl
    exact Y (m (z.le_of_ge (y := u v w) ⟨o, λ c y h i k ↦
      h.elim (λ h ↦ m l (z.1.2 c y h i k)) λ h ↦
        if e : i = a then e ▸ j
        else by_contra λ s ↦
          X ⟨i, e, s ∘ m l, y, by cases c <;> exact h ▸ ‹_›, k⟩⟩ l) j)
  exact ⟨λ x ↦ if x ∈ f true then 1 else 0, λ i h ↦
    let ⟨x, a, b⟩ := P i true
    let ⟨y, c, d⟩ := P i false
    by simpa [b, z.1.1 y d] using h x a y c⟩

theorem Conjectures.Erdos.P602 :
(
open scoped Classical in
letI := Classical.propDecidable;
open Set in
let IsMonochromatic {α : Type} (f : α → Fin 2) (A : Set α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, f x = f y;
let HasPropertyB {α : Type} (I : Type) (A : I → Set α) : Prop :=
  ∃ f : α → Fin 2, ∀ i, ¬IsMonochromatic f (A i);
∀ {α : Type} {I : Type} (A : I → Set α),
      (∀ i, (A i).Countable ∧ (A i).Infinite) →
      (∀ i j, i ≠ j → (A i ∩ A j).Finite) →
      (∀ i j, i ≠ j → Set.ncard (A i ∩ A j) ≠ 1) →
      HasPropertyB I A
) := by
  dsimp only
  exact p602_core
