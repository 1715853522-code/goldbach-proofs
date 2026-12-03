import Mathlib

open Filter

namespace Set

/-- Copied from `google-deepmind/formal-conjectures`. -/
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- Copied from `google-deepmind/formal-conjectures`. -/
noncomputable def upperDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.limsup fun (b : β) ↦ S.partialDensity A b

end Set

namespace Erdos332

/-- Copied from `google-deepmind/formal-conjectures`. -/
noncomputable def D_A (A : Set ℕ) : Set ℤ :=
  { d : ℤ | Set.Infinite { (a, b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d } }

/-- Copied from `google-deepmind/formal-conjectures`. -/
def HasBoundedGaps (S : Set ℤ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ S, z ≤ s ∧ s < z + (M : ℤ)

/-- The proposed answer: positive upper density. -/
def answer : Set ℕ → Prop := fun A => 0 < A.upperDensity

end Erdos332



/-! Positive upper density implies `D_A A` has bounded gaps (Prikry, Stewart, Tijdeman). -/

def OMA.answer : Set ℕ → Prop := fun A => 0 < A.upperDensity

open Filter Finset in
theorem OMA.solution : Erdos332.answer = OMA.answer → ∀ (A : Set ℕ), Erdos332.answer A → Erdos332.HasBoundedGaps (Erdos332.D_A A) := by
  classical
  intro hans A hA
  rw [hans] at hA
  by_contra hns
  rw [Erdos332.HasBoundedGaps] at hns
  push Not at hns
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / A.upperDensity)
  have ⟨f, C, hC, hfD⟩ : ∃ (f : ℕ → ℤ) (C : ℕ),
      (∀ i < m, (f i).natAbs ≤ C) ∧ ∀ i < m, ∀ j < i, f i - f j ∉ Erdos332.D_A A := by
    clear hm
    induction m with
    | zero => exact ⟨0, 0, by omega, by omega⟩
    | succ n ih =>
      obtain ⟨f, C, hC, hf⟩ := ih
      obtain ⟨z, hz⟩ := hns (2 * C + 1) (by omega)
      refine ⟨fun i => if i = n then z + C else f i, C + z.natAbs, fun i hi => ?_, fun i hi j hj => ?_⟩
      · dsimp; split_ifs; omega; have := hC i (by omega); omega
      · dsimp; split_ifs <;> try omega
        · intro hm; have := hC j (by omega); have := hz _ hm (by omega); omega
        · exact hf i (by omega) j hj
  have hm0 : (0 : ℝ) < m := (div_pos two_pos hA).trans hm
  have hf := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_le atTop fun _ => by positivity) ((div_lt_comm₀ hA hm0).1 hm)
  obtain ⟨⟨B, _⟩, hB⟩ := (Set.finite_iUnion fun p : {p : Fin m × Fin m // p.2 < p.1} =>
    Set.not_infinite.1 (hfD _ p.1.1.2 _ p.2)).bddAbove
  obtain ⟨N, hNbig, hN⟩ := frequently_atTop.1 hf (m * (B + 1) + 2 * C + 1)
  have hN : 2 * N < (A ∩ Set.Iio N).ncard * m := by
    simp [Set.partialDensity, div_lt_div_iff₀ hm0 (Nat.cast_pos.2 (show 0 < N by omega))] at hN
    exact_mod_cast hN
  let A' := (Ioo B N).filter (· ∈ A)
  have h1 : m * A'.card ≤ N + 2 * C := by
    have hc := card_le_card_of_injOn (s := univ ×ˢ A') (t := Ico (-(C : ℤ)) (N + C))
      (fun p : Fin m × ℕ => (p.2 : ℤ) + f p.1)
      (fun p hp => by simp [A'] at hp ⊢; have := hC p.1 p.1.2; omega)
      (fun ⟨i, a⟩ ha ⟨j, b⟩ hb heq => by
        simp [A'] at ha hb heq
        rcases lt_trichotomy i j with h | rfl | h
        · have := (@hB (a, b) (Set.mem_iUnion.2 ⟨⟨(j, i), h⟩, ha.2, hb.2, by dsimp; omega⟩)).1; omega
        · simp; omega
        · have := (@hB (b, a) (Set.mem_iUnion.2 ⟨⟨(i, j), h⟩, hb.2, ha.2, by dsimp; omega⟩)).1; omega)
    simp at hc; omega
  have h2 : (A ∩ Set.Iio N).ncard ≤ B + 1 + A'.card := by
    have hss : A ∩ Set.Iio N ⊆ ↑(range (B + 1) ∪ A') := fun a ⟨ha, h⟩ => by
      simp [A', ha] at h ⊢; omega
    grw [Set.ncard_le_ncard hss, Set.ncard_coe_finset, card_union_le, card_range]
  nlinarith

open Set in
open scoped Classical in
/-- The frozen statement spells the upper density with `Finset.range` and `card`; this bridges it
to the `Set.partialDensity` version the proof below uses. -/
theorem card_filter_range_eq_ncard (A : Set ℕ) (N : ℕ) :
    ((Finset.range N).filter (· ∈ A)).card = (A ∩ Set.Iio N).ncard := by
  have hfin : (A ∩ Set.Iio N).Finite :=
    (Set.finite_lt_nat N).subset Set.inter_subset_right
  rw [Set.ncard_eq_toFinset_card (A ∩ Set.Iio N) hfin]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Set.mem_inter_iff, Set.mem_Iio,
    hfin.mem_toFinset]
  exact and_comm

open Set in
open scoped Classical in
theorem upperDensity_bridge (A : Set ℕ) :
    limsup (fun N : ℕ => (((Finset.range N).filter (· ∈ A)).card : ℝ) / N) atTop
      = Set.upperDensity A := by
  unfold Set.upperDensity
  congr 1
  ext N
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  rw [card_filter_range_eq_ncard A N, Set.ncard_Iio_nat]

open Filter in
/-- The frozen target of `L-erdos-p332`: positive upper density is a sufficient condition for the
recurrent differences `D(A)` to have bounded gaps (Prikry, Stewart, Tijdeman). -/
theorem Conjectures.Erdos.P332 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let upperDensity (A : Set ℕ) := limsup (fun N : ℕ => (((Finset.range N).filter (· ∈ A)).card : ℝ) / N) atTop;
let differences (A : Set ℕ) := {d : ℤ | {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - p.2 = d}.Infinite};
∀ A : Set ℕ, 0 < upperDensity A → ∃ M : ℕ, 0 < M ∧ ∀ z : ℤ, ∃ s ∈ differences A, z ≤ s ∧ s < z + M
) := by
  dsimp only
  intro A hA
  have hA' : 0 < Set.upperDensity A := by
    rw [← upperDensity_bridge A]
    exact hA
  exact OMA.solution rfl A hA'
