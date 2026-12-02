import Mathlib

namespace NTILExtremal

/-- The lexicographically increasing collinear triples of `S`, exactly as counted in the cut. -/
def trip (S : Finset (ℕ × ℕ)) : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) :=
  {t ∈ (S ×ˢ S) ×ˢ S | (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧ (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧ ((↑t.1.2.1 : ℤ) - (↑t.1.1.1 : ℤ)) * ((↑t.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) = ((↑t.1.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) * ((↑t.2.1 : ℤ) - (↑t.1.1.1 : ℤ))}

theorem mem_trip (S : Finset (ℕ × ℕ)) (a b c : ℕ × ℕ) :
    ((a, b), c) ∈ trip S ↔ (a ∈ S ∧ b ∈ S ∧ c ∈ S) ∧ (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2) ∧
      (b.1 < c.1 ∨ b.1 = c.1 ∧ b.2 < c.2) ∧
      ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) = ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)) := by
  unfold trip
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, hc⟩, h⟩
    exact ⟨⟨ha, hb, hc⟩, h⟩
  · rintro ⟨⟨ha, hb, hc⟩, h⟩
    exact ⟨⟨⟨ha, hb⟩, hc⟩, h⟩

/-- A set with no three collinear points has no counted triple. -/
theorem trip_eq_empty (S : Finset (ℕ × ℕ))
    (hv : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠ ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))) :
    trip S = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨⟨a, b⟩, c⟩ ht
  rw [mem_trip] at ht
  obtain ⟨⟨ha, hb, hc⟩, hab, hbc, hdet⟩ := ht
  refine hv a ha b hb c hc ?_ ?_ ?_ hdet
  · intro h
    subst h
    omega
  · intro h
    subst h
    omega
  · intro h
    subst h
    omega

/-- Grid upper bound: a set in the `n × n` grid with no three collinear points has at most `2 n`
points, because a column holds at most two of them. -/
theorem card_le_two_mul (n : ℕ) (S : Finset (ℕ × ℕ)) (hS : ∀ z ∈ S, z.1 < n ∧ z.2 < n)
    (hv : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠ ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))) :
    S.card ≤ 2 * n := by
  classical
  have h1 : S.card ≤ 2 * (S.image Prod.fst).card := by
    apply Finset.card_le_mul_card_image
    intro x _
    by_contra hcon
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (not_le.mp hcon)
    rw [Finset.mem_filter] at ha hb hc
    refine hv a ha.1 b hb.1 c hc.1 hab hac hbc ?_
    rw [ha.2, hb.2, hc.2]
    ring
  have h2 : (S.image Prod.fst).card ≤ n := by
    calc (S.image Prod.fst).card ≤ (Finset.range n).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨z, hz, rfl⟩ := hx
          exact Finset.mem_range.mpr (hS z hz).1
      _ = n := Finset.card_range n
  omega

/-- Deleting the first point of every counted triple leaves a set with no three collinear points
and loses at most as many points as there are counted triples. -/
theorem key (n : ℕ) (S : Finset (ℕ × ℕ)) (hS : ∀ z ∈ S, z.1 < n ∧ z.2 < n)
    (h : 2 * n + (trip S).card ≤ S.card) :
    ∃ S' : Finset (ℕ × ℕ), ((∀ z ∈ S', z.1 < n ∧ z.2 < n) ∧
      (∀ a ∈ S', ∀ b ∈ S', ∀ c ∈ S', a ≠ b → a ≠ c → b ≠ c →
        ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠ ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)))) ∧
      S'.card = 2 * n := by
  classical
  let D : Finset (ℕ × ℕ) := (trip S).image (fun t => t.1.1)
  have hD : D.card ≤ (trip S).card := Finset.card_image_le
  have hsub : ∀ z ∈ S \ D, z ∈ S := fun z hz => (Finset.mem_sdiff.mp hz).1
  have hcard : S.card - D.card ≤ (S \ D).card := Finset.le_card_sdiff D S
  have hord : ∀ a ∈ S \ D, ∀ b ∈ S \ D, ∀ c ∈ S \ D, (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2) →
      (b.1 < c.1 ∨ b.1 = c.1 ∧ b.2 < c.2) →
      ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) = ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)) →
      False := by
    intro a ha b hb c hc hab hbc hdet
    have ht : ((a, b), c) ∈ trip S :=
      (mem_trip S a b c).mpr ⟨⟨hsub a ha, hsub b hb, hsub c hc⟩, hab, hbc, hdet⟩
    have haD : a ∈ D := Finset.mem_image.mpr ⟨((a, b), c), ht, rfl⟩
    exact (Finset.mem_sdiff.mp ha).2 haD
  have tri : ∀ p q : ℕ × ℕ, p ≠ q →
      (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∨ q.1 = p.1 ∧ q.2 < p.2) := by
    intro p q hpq
    have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hpq (Prod.ext hcon.1 hcon.2)
    omega
  have hvalid : ∀ a ∈ S \ D, ∀ b ∈ S \ D, ∀ c ∈ S \ D, a ≠ b → a ≠ c → b ≠ c →
      ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠ ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)) := by
    intro a ha b hb c hc hab hac hbc hdet
    rcases tri a b hab with h1 | h1 <;> rcases tri a c hac with h2 | h2 <;>
      rcases tri b c hbc with h3 | h3
    · exact hord a ha b hb c hc h1 h3 hdet
    · exact hord a ha c hc b hb h2 h3 (by linear_combination (-1 : ℤ) * hdet)
    · omega
    · exact hord c hc a ha b hb h2 h1 (by linear_combination hdet)
    · exact hord b hb a ha c hc h1 h2 (by linear_combination (-1 : ℤ) * hdet)
    · omega
    · exact hord b hb c hc a ha h3 h2 (by linear_combination hdet)
    · exact hord c hc b hb a ha h3 h1 (by linear_combination (-1 : ℤ) * hdet)
  have hbound : ∀ z ∈ S \ D, z.1 < n ∧ z.2 < n := fun z hz => hS z (hsub z hz)
  have hle : (S \ D).card ≤ 2 * n := card_le_two_mul n (S \ D) hbound hvalid
  exact ⟨S \ D, ⟨hbound, hvalid⟩, by omega⟩

end NTILExtremal

theorem Conjectures.NoThreeInLine.ExtremalCutEquivalence : (let valid := (fun (n : ℕ) (S : Finset (ℕ × ℕ)) => (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠ ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)))); ((∀ x1 : ℕ, ∃ x2 : ℕ, x1 < x2 ∧ ∃ S : Finset (ℕ × ℕ), (∀ z ∈ S, z.1 < x2 ∧ z.2 < x2) ∧ (2 : ℝ) * (x2 : ℝ) + (↑{t ∈ (S ×ˢ S) ×ˢ S | (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧ (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧ ((↑t.1.2.1 : ℤ) - (↑t.1.1.1 : ℤ)) * ((↑t.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) = ((↑t.1.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) * ((↑t.2.1 : ℤ) - (↑t.1.1.1 : ℤ))}.card : ℝ) ≤ (↑S.card : ℝ)) ↔ (∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ S : Finset (ℕ × ℕ), valid n S ∧ S.card = 2 * n))) := by
  intro valid
  constructor
  · intro h B
    obtain ⟨n, hn, S, hS, hle⟩ := h B
    have hle' : (2 : ℝ) * (n : ℝ) + ((NTILExtremal.trip S).card : ℝ) ≤ (S.card : ℝ) := hle
    have hle2 : 2 * n + (NTILExtremal.trip S).card ≤ S.card := by exact_mod_cast hle'
    obtain ⟨S', hv, hc⟩ := NTILExtremal.key n S hS hle2
    exact ⟨n, hn, S', hv, hc⟩
  · intro h x1
    obtain ⟨n, hn, S, hv, hc⟩ := h x1
    obtain ⟨hv1, hv2⟩ := hv
    refine ⟨n, hn, S, hv1, ?_⟩
    have h0 : NTILExtremal.trip S = ∅ := NTILExtremal.trip_eq_empty S hv2
    have h1 : (2 : ℝ) * (n : ℝ) + ((NTILExtremal.trip S).card : ℝ) ≤ (S.card : ℝ) := by
      rw [h0, hc]
      push_cast
      simp
    exact h1
