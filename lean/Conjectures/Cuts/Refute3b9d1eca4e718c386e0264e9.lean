import Mathlib

/-!
  Refutation of L-erdos-p638.
  Taking the isomorphism-invariant family of nonempty finite graphs (0 < m),
  finite Ramsey numbers boundR n witness the finite-color triangle-forcing
  hypothesis on complete graphs, whereas every host graph embeds the empty
  graph on Fin 0, forcing 0 < 0.
  Attribution: Kevin Barreto noted on erdosproblems.com/forum/thread/638 that
  omitting hereditary subgraph closure yields counterexamples to the universal
  statement over all graph families.
-/

namespace RefuteP638_aux

private def boundR : ℕ → ℕ
  | 0 => 2
  | n + 1 => (n + 1) * boundR n + 2

private theorem tricolor {V C : Type} [DecidableEq V] [DecidableEq C]
    (col : Sym2 V → C) (k : ℕ) (S : Finset V) (T : Finset C)
    (ht : T.card = k) (hs : boundR k ≤ S.card)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col s(x, y) ∈ T) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      col s(x, y) = col s(y, z) ∧ col s(y, z) = col s(x, z) := by
  classical
  induction k generalizing S T with
  | zero =>
    have : 1 < S.card := by change 2 ≤ S.card at hs; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp this
    have h := hc x hx y hy hxy
    simp_all
  | succ k ih =>
    have hsize : (k + 1) * boundR k + 2 ≤ S.card := hs
    have hn : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hn
    let f := fun x : V => col s(v, x)
    have hmaps : ∀ x ∈ S.erase v, f x ∈ T := by
      intro x hx
      exact hc v hv x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1.symm
    have hcount : T.card * boundR k < (S.erase v).card := by
      rw [Finset.card_erase_of_mem hv, ht]; omega
    obtain ⟨j, hj, hU⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcount
    let U := (S.erase v).filter (fun x => f x = j)
    have memU {x : V} (h : x ∈ U) : x ≠ v ∧ x ∈ S ∧ col s(v, x) = j := by
      obtain ⟨hx, he⟩ := Finset.mem_filter.mp h
      exact ⟨(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hx).2, he⟩
    by_cases he : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ col s(x, y) = j
    · obtain ⟨x, hx, y, hy, hxy, hcol⟩ := he
      exact ⟨v, hv, x, (memU hx).2.1, y, (memU hy).2.1, (memU hx).1.symm, hxy, (memU hy).1.symm,
        (memU hx).2.2.trans hcol.symm, hcol.trans (memU hy).2.2.symm⟩
    · have hm : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → col s(x, y) ∈ T.erase j := by
        intro x hx y hy hxy
        exact Finset.mem_erase.mpr ⟨fun e => he ⟨x, hx, y, hy, hxy, e⟩,
          hc x (memU hx).2.1 y (memU hy).2.1 hxy⟩
      obtain ⟨x, hx, y, hy, z, hz, h⟩ := ih U (T.erase j) (by simp [hj, ht]) (Nat.le_of_lt hU) hm
      exact ⟨x, (memU hx).2.1, y, (memU hy).2.1, z, (memU hz).2.1, h⟩

theorem disproof : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let forces {V C : Type} (G : SimpleGraph V) :=
  ∀ color : Sym2 V → C, ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
    color s(x,y) = color s(y,z) ∧ color s(y,z) = color s(x,z);
let extendsFamily (family : (m : ℕ) → SimpleGraph (Fin m) → Prop) :=
  (∀ (m : ℕ) (H K : SimpleGraph (Fin m)), Nonempty (H ≃g K) → (family m H ↔ family m K)) →
  (∀ n : ℕ, 0 < n → ∃ (m : ℕ) (H : SimpleGraph (Fin m)), family m H ∧ @forces _ (Fin n) H) →
  ∀ C : Type, Infinite C → ∃ (V : Type) (G : SimpleGraph V),
    (∀ (m : ℕ) (H : SimpleGraph (Fin m)), (∃ e : Fin m ↪ V,
      ∀ x y, H.Adj x y → G.Adj (e x) (e y)) → family m H) ∧ @forces V C G;
∀ family, extendsFamily family
)) := by
  classical
  intro h
  let family := fun (m : ℕ) (_ : SimpleGraph (Fin m)) => 0 < m
  have hi : ∀ (m : ℕ) (H K : SimpleGraph (Fin m)), Nonempty (H ≃g K) → (family m H ↔ family m K) := by
    intros; rfl
  have hf : ∀ n : ℕ, 0 < n → ∃ (m : ℕ) (H : SimpleGraph (Fin m)), family m H ∧
      ∀ color : Sym2 (Fin m) → Fin n, ∃ x y z, H.Adj x y ∧ H.Adj y z ∧ H.Adj x z ∧
      color s(x, y) = color s(y, z) ∧ color s(y, z) = color s(x, z) := by
    intro n _
    have hp : 0 < boundR n := by cases n <;> simp [boundR]
    refine ⟨boundR n, ⊤, hp, ?_⟩
    intro c
    obtain ⟨x, _, y, _, z, _, hh⟩ := tricolor c n Finset.univ Finset.univ (by simp) (by simp) (by simp)
    exact ⟨x, y, z, hh⟩
  obtain ⟨V, G, hsub, _⟩ := h family hi hf ℕ inferInstance
  have bad := hsub 0 ⊥ ⟨⟨Fin.elim0, fun x => Fin.elim0 x⟩, fun x => Fin.elim0 x⟩
  exact (Nat.lt_irrefl 0) bad

end RefuteP638_aux

theorem Conjectures.Cuts.Refute3b9d1eca4e718c386e0264e9 : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let forces {V C : Type} (G : SimpleGraph V) :=
  ∀ color : Sym2 V → C, ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
    color s(x,y) = color s(y,z) ∧ color s(y,z) = color s(x,z);
let extendsFamily (family : (m : ℕ) → SimpleGraph (Fin m) → Prop) :=
  (∀ (m : ℕ) (H K : SimpleGraph (Fin m)), Nonempty (H ≃g K) → (family m H ↔ family m K)) →
  (∀ n : ℕ, 0 < n → ∃ (m : ℕ) (H : SimpleGraph (Fin m)), family m H ∧ @forces _ (Fin n) H) →
  ∀ C : Type, Infinite C → ∃ (V : Type) (G : SimpleGraph V),
    (∀ (m : ℕ) (H : SimpleGraph (Fin m)), (∃ e : Fin m ↪ V,
      ∀ x y, H.Adj x y → G.Adj (e x) (e y)) → family m H) ∧ @forces V C G;
∀ family, extendsFamily family
)) := by
  dsimp only
  exact RefuteP638_aux.disproof
