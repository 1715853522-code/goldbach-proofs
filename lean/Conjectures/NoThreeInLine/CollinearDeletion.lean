import Mathlib

/- Deleting the least point of every listed triple: stated for an arbitrary decidable
   property P of ordered triples, since only the shape of the construction matters. -/
namespace NtilDeletion

theorem core (S : Finset (ℕ × ℕ)) (P : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Prop) [DecidablePred P]
    (T : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))) (D : Finset (ℕ × ℕ))
    (hT : T = ((S ×ˢ S) ×ˢ S).filter P) (hD : D = T.image (fun t => t.1.1)) :
    D ⊆ S ∧ D.card ≤ T.card ∧ (((S \ D) ×ˢ (S \ D)) ×ˢ (S \ D)).filter P = ∅ ∧
      (S \ D).card + T.card ≥ S.card := by
  have hmemT : ∀ t, t ∈ T ↔ t ∈ (S ×ˢ S) ×ˢ S ∧ P t := by
    intro t
    rw [hT]
    exact Finset.mem_filter
  have hmemD : ∀ a, a ∈ D ↔ ∃ t ∈ T, t.1.1 = a := by
    intro a
    rw [hD]
    exact Finset.mem_image
  have hcard : D.card ≤ T.card := by
    rw [hD]
    exact Finset.card_image_le
  have hDS : D ⊆ S := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := (hmemD a).mp ha
    exact (Finset.mem_product.mp (Finset.mem_product.mp ((hmemT t).mp ht).1).1).1
  refine ⟨hDS, hcard, ?_, ?_⟩
  · rw [Finset.filter_eq_empty_iff]
    intro t ht hP
    have h1 := Finset.mem_product.mp ht
    have h2 := Finset.mem_product.mp h1.1
    have ha := Finset.mem_sdiff.mp h2.1
    have hb := Finset.mem_sdiff.mp h2.2
    have hc := Finset.mem_sdiff.mp h1.2
    exact ha.2 ((hmemD _).mpr ⟨t, (hmemT t).mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha.1, hb.1⟩, hc.1⟩, hP⟩, rfl⟩)
  · have h3 := Finset.card_sdiff_add_card_eq_card hDS
    omega

end NtilDeletion

theorem Conjectures.NoThreeInLine.CollinearDeletion : (∀ S : Finset (ℕ × ℕ), let T := ({t ∈ (S ×ˢ S) ×ˢ S | (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧ (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧ ((↑t.1.2.1 : ℤ) - (↑t.1.1.1 : ℤ)) * ((↑t.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) = ((↑t.1.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) * ((↑t.2.1 : ℤ) - (↑t.1.1.1 : ℤ))}); let D := (T.image (fun t => t.1.1)); (D ⊆ S ∧ D.card ≤ T.card ∧ {t ∈ ((S \ D) ×ˢ (S \ D)) ×ˢ (S \ D) | (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧ (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧ ((↑t.1.2.1 : ℤ) - (↑t.1.1.1 : ℤ)) * ((↑t.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) = ((↑t.1.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) * ((↑t.2.1 : ℤ) - (↑t.1.1.1 : ℤ))} = ∅ ∧ (S \ D).card + T.card ≥ S.card)) := by
  intro S
  exact NtilDeletion.core S _ _ _ rfl rfl
