import Mathlib

/-!
  Refutation of L-erdos-p584 via the affine plane AG(2, q) point-line
  incidence graph (n = 2 * q^2 vertices, m = q^3 edges, C_4-free).
-/

namespace RefuteP584_aux

private def incAdj (q : ℕ) :
    (ZMod q × ZMod q) ⊕ (ZMod q × ZMod q) →
    (ZMod q × ZMod q) ⊕ (ZMod q × ZMod q) → Prop
  | Sum.inl (x, y), Sum.inr (a, b) => y = a * x + b
  | Sum.inr (a, b), Sum.inl (x, y) => y = a * x + b
  | _, _ => False

private def incGraph (q : ℕ) :
    SimpleGraph ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) where
  Adj := incAdj q
  symm := ⟨by
    intro u v h
    rcases u with ⟨x, y⟩ | ⟨a, b⟩ <;> rcases v with ⟨x', y'⟩ | ⟨a', b'⟩ <;> exact h⟩
  loopless := ⟨by
    intro u h
    rcases u with ⟨x, y⟩ | ⟨a, b⟩ <;> exact h⟩

private lemma four_cycle_inl_eq (q : ℕ) [Fact q.Prime]
    {x1 y1 a1 b1 x2 y2 a2 b2 : ZMod q}
    (h1 : y1 = a1 * x1 + b1) (h2 : y2 = a1 * x2 + b1)
    (h3 : y2 = a2 * x2 + b2) (h4 : y1 = a2 * x1 + b2) :
    (x1 = x2 ∧ y1 = y2) ∨ (a1 = a2 ∧ b1 = b2) := by
  have hmul : (a1 - a2) * (x1 - x2) = 0 := by
    calc
      (a1 - a2) * (x1 - x2)
          = (a1 * x1 + b1 - (a1 * x2 + b1)) - (a2 * x1 + b2 - (a2 * x2 + b2)) := by ring
      _ = (y1 - y2) - (y1 - y2) := by rw [← h1, ← h2, ← h3, ← h4]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hmul with ha | hx
  · right
    have ha' : a1 = a2 := sub_eq_zero.mp ha
    refine ⟨ha', ?_⟩
    have hb : a1 * x1 + b1 = a1 * x1 + b2 := by
      rw [← h1, h4, ha']
    exact add_left_cancel hb
  · left
    have hx' : x1 = x2 := sub_eq_zero.mp hx
    refine ⟨hx', ?_⟩
    rw [h1, h2, hx']

private lemma no_four_cycle_incGraph (q : ℕ) [Fact q.Prime]
    {u0 u1 u2 u3 : (ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)}
    (h01 : (incGraph q).Adj u0 u1) (h12 : (incGraph q).Adj u1 u2)
    (h23 : (incGraph q).Adj u2 u3) (h30 : (incGraph q).Adj u3 u0)
    (hne02 : u0 ≠ u2) (hne13 : u1 ≠ u3) : False := by
  rcases u0 with ⟨x1, y1⟩ | ⟨a1, b1⟩ <;>
  rcases u1 with ⟨x2, y2⟩ | ⟨a2, b2⟩ <;>
  rcases u2 with ⟨x3, y3⟩ | ⟨a3, b3⟩ <;>
  rcases u3 with ⟨x4, y4⟩ | ⟨a4, b4⟩
  all_goals try exact False.elim h01
  all_goals try exact False.elim h12
  all_goals try exact False.elim h23
  · change y1 = a2 * x1 + b2 at h01
    change y3 = a2 * x3 + b2 at h12
    change y3 = a4 * x3 + b4 at h23
    change y1 = a4 * x1 + b4 at h30
    rcases four_cycle_inl_eq q h01 h12 h23 h30 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne02 rfl
    · exact hne13 rfl
  · change y2 = a1 * x2 + b1 at h01
    change y2 = a3 * x2 + b3 at h12
    change y4 = a3 * x4 + b3 at h23
    change y4 = a1 * x4 + b1 at h30
    rcases four_cycle_inl_eq q h01 h30 h23 h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne13 rfl
    · exact hne02 rfl

private lemma edgeSet_ncard_incGraph_comap (q : ℕ) [Fact q.Prime]
    (e : ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) ≃ Fin (2 * q * q)) :
    (((incGraph q).comap e.symm).edgeSet).ncard = q ^ 3 := by
  let f : ZMod q × ZMod q × ZMod q → Sym2 (Fin (2 * q * q)) :=
    fun p => s(e (Sum.inl (p.1, p.2.1 * p.1 + p.2.2)), e (Sum.inr (p.2.1, p.2.2)))
  have hf_inj : Function.Injective f := by
    intro p1 p2 hp
    rcases p1 with ⟨x1, a1, b1⟩
    rcases p2 with ⟨x2, a2, b2⟩
    dsimp [f] at hp
    rw [Sym2.eq_iff] at hp
    rcases hp with ⟨hL, hR⟩ | ⟨hL, _⟩
    · have hL' := Sum.inl.inj (e.injective hL)
      have hR' := Sum.inr.inj (e.injective hR)
      obtain ⟨rfl, _⟩ := Prod.mk.inj hL'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hR'
      rfl
    · exact False.elim (Sum.inl_ne_inr (e.injective hL))
  have hf_range : Set.range f = ((incGraph q).comap e.symm).edgeSet := by
    ext s
    induction s using Sym2.ind with
    | _ u v =>
      constructor
      · rintro ⟨⟨x, a, b⟩, hs⟩
        rw [← hs]
        change (incGraph q).Adj (e.symm (e (Sum.inl (x, a * x + b))))
          (e.symm (e (Sum.inr (a, b))))
        simp only [Equiv.symm_apply_apply]
        change a * x + b = a * x + b
        rfl
      · intro hs
        change (incGraph q).Adj (e.symm u) (e.symm v) at hs
        obtain ⟨u', hu'⟩ : ∃ u', e.symm u = u' := ⟨_, rfl⟩
        obtain ⟨v', hv'⟩ : ∃ v', e.symm v = v' := ⟨_, rfl⟩
        have hu : u = e u' := by rw [← hu', e.apply_symm_apply]
        have hv : v = e v' := by rw [← hv', e.apply_symm_apply]
        rw [hu', hv'] at hs
        rw [hu, hv]
        rcases u' with ⟨x, y⟩ | ⟨a, b⟩ <;> rcases v' with ⟨x', y'⟩ | ⟨a', b'⟩
        · exact False.elim hs
        · change y = a' * x + b' at hs
          refine ⟨⟨x, a', b'⟩, ?_⟩
          dsimp [f]
          rw [← hs]
        · change y' = a * x' + b at hs
          refine ⟨⟨x', a, b⟩, ?_⟩
          dsimp [f]
          rw [← hs, Sym2.eq_swap]
        · exact False.elim hs
  rw [← hf_range, Set.ncard_range_of_injective hf_inj]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  ring

theorem disproof : ¬ (
(
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let common {n : ℕ} (H : SimpleGraph (Fin n)) (e f : Sym2 (Fin n)) (k : ℕ) :=
  ∃ (v : Fin n) (w : H.Walk v v), w.IsCycle ∧ w.length=k ∧ e ∈ w.edges ∧ f ∈ w.edges;
∃ c > (0 : ℝ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (δ : ℝ), 0 ≤ δ →
  (G.edgeSet.ncard : ℝ)=δ*(n : ℝ)^2 →
  (∃ H : SimpleGraph (Fin n), H ≤ G ∧ c*δ^3*(n : ℝ)^2 ≤ H.edgeSet.ncard ∧
    ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e≠f →
      (∃ k ≤ 6, common H e f k) ∧ ((∃ v : Fin n, v∈e ∧ v∈f) → common H e f 4)) ∧
  (∃ H : SimpleGraph (Fin n), H ≤ G ∧ c*δ^2*(n : ℝ)^2 ≤ H.edgeSet.ncard ∧
    ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e≠f → ∃ k ≤ 8, common H e f k)
)
) := by
  intro h
  rcases h with ⟨c, hc, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / c)
  obtain ⟨q, hNq, hq_prime⟩ := Nat.exists_infinite_primes N
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_pos : 0 < q := hq_prime.pos
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hq_gt : 16 / c < (q : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hNq)
  have hV_card :
      Fintype.card ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) = 2 * q * q := by
    simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card]
    ring
  let e := Fintype.equivFinOfCardEq hV_card
  let n : ℕ := 2 * q * q
  let G : SimpleGraph (Fin n) := (incGraph q).comap e.symm
  let δ : ℝ := (1 : ℝ) / (4 * (q : ℝ))
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hG_ncard : G.edgeSet.ncard = q ^ 3 := edgeSet_ncard_incGraph_comap q e
  have hG_eq : (G.edgeSet.ncard : ℝ) = δ * (n : ℝ) ^ 2 := by
    rw [hG_ncard]
    dsimp [δ, n]
    push_cast
    field_simp
    ring
  obtain ⟨⟨H, hHG, hH_card, hH_cond⟩, _⟩ := h n G δ hδ_nonneg hG_eq
  have h_one_lt_real : (1 : ℝ) < (H.edgeSet.ncard : ℝ) := by
    have h1 : (1 : ℝ) < c * δ ^ 3 * (n : ℝ) ^ 2 := by
      have h_eq : c * δ ^ 3 * (n : ℝ) ^ 2 = c * (q : ℝ) / 16 := by
        dsimp [δ, n]
        push_cast
        field_simp
        ring
      rw [h_eq]
      have h16 : (16 : ℝ) < (q : ℝ) * c := (div_lt_iff₀ hc).mp hq_gt
      linarith
    exact lt_of_lt_of_le h1 hH_card
  have h_one_lt_nat : 1 < H.edgeSet.ncard := by exact_mod_cast h_one_lt_real
  have hH_fin : H.edgeSet.Finite := Set.toFinite _
  obtain ⟨e1, e2, he1, he2, he12⟩ := (Set.one_lt_ncard_iff hH_fin).mp h_one_lt_nat
  obtain ⟨⟨k, _, v, w, hw_cyc, _, _, _⟩, _⟩ := hH_cond e1 he1 e2 he2 he12
  have hw_len : 3 ≤ w.length := hw_cyc.three_le_length
  cases w with
  | nil =>
    simp at hw_len
  | @cons _ u _ h1 w1 =>
    cases w1 with
    | nil =>
      simp at hw_len
    | @cons _ x _ h2 w2 =>
      let f1 : Sym2 (Fin n) := s(v, u)
      let f2 : Sym2 (Fin n) := s(u, x)
      have hf1 : f1 ∈ H.edgeSet := h1
      have hf2 : f2 ∈ H.edgeSet := h2
      have hf12 : f1 ≠ f2 := by
        have hnodup := hw_cyc.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
        intro heq
        exact hnodup.1 (List.mem_cons.mpr (Or.inl heq))
      have hu : ∃ z : Fin n, z ∈ f1 ∧ z ∈ f2 :=
        ⟨u, Sym2.mem_mk_right v u, Sym2.mem_mk_left u x⟩
      obtain ⟨v0, c4, hc4_cyc, hc4_len, _, _⟩ := (hH_cond f1 hf1 f2 hf2 hf12).2 hu
      cases c4 with
      | nil => simp at hc4_len
      | @cons _ v1 _ a1 c3 =>
        cases c3 with
        | nil => simp at hc4_len
        | @cons _ v2 _ a2 c2 =>
          cases c2 with
          | nil => simp at hc4_len
          | @cons _ v3 _ a3 c1 =>
            cases c1 with
            | nil => simp at hc4_len
            | @cons _ v4 _ a4 c0 =>
              cases c0 with
              | cons _ _ => simp at hc4_len
              | nil =>
                have hsup := hc4_cyc.support_nodup
                simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil,
                  or_false, not_or] at hsup
                have hv02 : v0 ≠ v2 := fun heq => hsup.2.1.2 heq.symm
                have hv13 : v1 ≠ v3 := hsup.1.2.1
                exact no_four_cycle_incGraph q
                  (hHG a1) (hHG a2) (hHG a3) (hHG a4)
                  (fun heq => hv02 (e.symm.injective heq))
                  (fun heq => hv13 (e.symm.injective heq))

end RefuteP584_aux

theorem Conjectures.Cuts.Refute199a3d4ffe490e1a43eb83d0 : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let common {n : ℕ} (H : SimpleGraph (Fin n)) (e f : Sym2 (Fin n)) (k : ℕ) :=
  ∃ (v : Fin n) (w : H.Walk v v), w.IsCycle ∧ w.length=k ∧ e ∈ w.edges ∧ f ∈ w.edges;
∃ c > (0 : ℝ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (δ : ℝ), 0 ≤ δ →
  (G.edgeSet.ncard : ℝ)=δ*(n : ℝ)^2 →
  (∃ H : SimpleGraph (Fin n), H ≤ G ∧ c*δ^3*(n : ℝ)^2 ≤ H.edgeSet.ncard ∧
    ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e≠f →
      (∃ k ≤ 6, common H e f k) ∧ ((∃ v : Fin n, v∈e ∧ v∈f) → common H e f 4)) ∧
  (∃ H : SimpleGraph (Fin n), H ≤ G ∧ c*δ^2*(n : ℝ)^2 ≤ H.edgeSet.ncard ∧
    ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e≠f → ∃ k ≤ 8, common H e f k)
)) := by
  dsimp only
  exact RefuteP584_aux.disproof
