import Mathlib

open Filter

namespace Erdos1084

noncomputable def contacts (d n : ℕ) : ℕ :=
  letI := Classical.propDecidable
  sSup {m : ℕ | ∃ A : Finset (EuclideanSpace ℝ (Fin d)),
    A.card = n ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) ∧
    ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card = 2 * m}

noncomputable def unitPairs {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  letI := Classical.propDecidable
  (A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)

lemma mem_unitPairs {d : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    p ∈ unitPairs A ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ dist p.1 p.2 = 1 := by
  unfold unitPairs
  let := Classical.propDecidable
  simp only [Finset.mem_filter, Finset.mem_product, and_assoc]

lemma unitPairs_card_eq {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d)))
    [DecidablePred (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => dist p.1 p.2 = 1)] :
    ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card = (unitPairs A).card := by
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, mem_unitPairs, and_assoc]

lemma unitPairs_card_even {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ m : ℕ, (unitPairs A).card = 2 * m := by
  classical
  let s := unitPairs A
  have hcard : s.card = 2 * (s.image (fun p => s(p.1, p.2))).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun p => s(p.1, p.2)) (t := s.image (fun p => s(p.1, p.2)))
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    have h2 : ∀ e ∈ s.image (fun p => s(p.1, p.2)),
        (∑ _x ∈ s.filter (fun p => s(p.1, p.2) = e), (1 : ℕ)) = 2 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
      have hab' : a ∈ A ∧ b ∈ A ∧ dist a b = 1 := mem_unitPairs.mp hab
      have hne : a ≠ b := by
        intro h
        subst h
        have := hab'.2.2
        simp at this
      have hba : (b, a) ∈ s :=
        mem_unitPairs.mpr ⟨hab'.2.1, hab'.1, by rw [dist_comm]; exact hab'.2.2⟩
      have hfilt : s.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Sym2.eq_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hxy⟩
          exact hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hba, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfilt, Finset.sum_pair]
      intro h
      exact hne (Prod.mk.inj h).1
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨(s.image (fun p => s(p.1, p.2))).card, hcard⟩

lemma contacts_bddAbove (d n : ℕ) :
    BddAbove {m : ℕ | ∃ A : Finset (EuclideanSpace ℝ (Fin d)),
      A.card = n ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) ∧
      letI := Classical.propDecidable
      ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card = 2 * m} := by
  refine ⟨n * n, ?_⟩
  rintro m ⟨A, hcard, _, hm⟩
  have h1 : (unitPairs A).card ≤ (A ×ˢ A).card := by
    unfold unitPairs
    exact Finset.card_filter_le _ _
  rw [Finset.card_product, hcard] at h1
  have hm' : (unitPairs A).card = 2 * m := by
    rw [← unitPairs_card_eq A]
    exact hm
  omega

lemma le_contacts_of_witness {d n m : ℕ}
    (A : Finset (EuclideanSpace ℝ (Fin d)))
    (hcard : A.card = n)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    (hm : 2 * m ≤ (unitPairs A).card) :
    m ≤ contacts d n := by
  rcases unitPairs_card_even A with ⟨m', hm'⟩
  have hmem : m' ∈ {k : ℕ | ∃ B : Finset (EuclideanSpace ℝ (Fin d)),
      B.card = n ∧ (∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1 ≤ dist x y) ∧
      letI := Classical.propDecidable
      ((B ×ˢ B).filter (fun p => dist p.1 p.2 = 1)).card = 2 * k} := by
    refine ⟨A, hcard, hsep, ?_⟩
    rw [unitPairs_card_eq A]
    exact hm'
  have hle : m' ≤ contacts d n := le_csSup (contacts_bddAbove d n) hmem
  omega

lemma contacts_le_of_upper {d n B : ℕ}
    (hB : ∀ A : Finset (EuclideanSpace ℝ (Fin d)),
      A.card = n → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) →
      (unitPairs A).card ≤ 2 * B) :
    contacts d n ≤ B := by
  unfold contacts
  by_cases hne : ({m : ℕ | ∃ A : Finset (EuclideanSpace ℝ (Fin d)),
      A.card = n ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) ∧
      letI := Classical.propDecidable
      ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card = 2 * m}).Nonempty
  · refine csSup_le hne ?_
    rintro m ⟨A, hcard, hsep, hm⟩
    have hu := hB A hcard hsep
    rw [unitPairs_card_eq A] at hm
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le B

/-! ### Part 1: 1D contact number -/

lemma dist_fin1 (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x.ofLp 0 - y.ofLp 0| := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

lemma unitPairs_card_le_1d_line (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) :
    letI := Classical.propDecidable
    ((S ×ˢ S).filter (fun p => |p.1 - p.2| = 1)).card ≤ 2 * (S.card - 1) := by
  classical
  set n := S.card
  let e : Fin n ↪o ℝ := S.orderEmbOfFin rfl
  have hstep : ∀ i : ℕ, (hi : i + 1 < n) → 1 ≤ e ⟨i + 1, hi⟩ - e ⟨i, by omega⟩ := by
    intro i hi
    have hlt : e ⟨i, by omega⟩ < e ⟨i + 1, hi⟩ := e.strictMono (by simp)
    have h1 := hsep (e ⟨i + 1, hi⟩) (S.orderEmbOfFin_mem rfl _)
      (e ⟨i, by omega⟩) (S.orderEmbOfFin_mem rfl _) (ne_of_gt hlt)
    rw [abs_of_pos (sub_pos.mpr hlt)] at h1
    exact h1
  have hgap : ∀ i j : Fin n, i < j → ((j.val - i.val : ℕ) : ℝ) ≤ e j - e i := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    obtain ⟨k, rfl⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
    induction k with
    | zero =>
      simp only [zero_add, add_tsub_cancel_left, Nat.cast_one]
      exact hstep i hj
    | succ k ih =>
      have hj' : i + (k + 1) < n := by omega
      have h1 := ih hj' (by omega)
      have h2 := hstep (i + (k + 1)) hj
      have hsub : i + (k + 1 + 1) - i = (i + (k + 1) - i) + 1 := by omega
      change ((i + (k + 1) - i : ℕ) : ℝ) ≤ e ⟨i + (k + 1), hj'⟩ - e ⟨i, hi⟩ at h1
      change ((i + (k + 1 + 1) - i : ℕ) : ℝ) ≤ e ⟨i + (k + 1 + 1), hj⟩ - e ⟨i, hi⟩
      rw [hsub, Nat.cast_add, Nat.cast_one]
      have h2' : 1 ≤ e ⟨i + (k + 1 + 1), hj⟩ - e ⟨i + (k + 1), hj'⟩ := h2
      linarith
  by_cases hn0 : n = 0
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp hn0
    subst hS0
    simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hbij : ((S ×ˢ S).filter (fun p => |p.1 - p.2| = 1)).card ≤
      (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = p.1.val + 1 ∨ p.1.val = p.2.val + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p =>
      if h : p.1 ∈ S ∧ p.2 ∈ S then
        ((Finset.orderIsoOfFin S rfl).symm ⟨p.1, h.1⟩,
         (Finset.orderIsoOfFin S rfl).symm ⟨p.2, h.2⟩)
      else (⟨0, hn_pos⟩, ⟨0, hn_pos⟩)) ?_ ?_
    · intro ⟨x, y⟩ hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hxy
      obtain ⟨⟨hx, hy⟩, hdist⟩ := hxy
      simp only [hx, hy, and_self, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      set i := (Finset.orderIsoOfFin S rfl).symm ⟨x, hx⟩
      set j := (Finset.orderIsoOfFin S rfl).symm ⟨y, hy⟩
      have hei : e i = x := by
        change ((Finset.orderIsoOfFin S rfl) i : ℝ) = x
        simp [i]
      have hej : e j = y := by
        change ((Finset.orderIsoOfFin S rfl) j : ℝ) = y
        simp [j]
      rcases lt_trichotomy i j with hij | heq | hji
      · left
        have hlt : x < y := by rw [← hei, ← hej]; exact e.strictMono hij
        have hg := hgap i j hij
        rw [hei, hej] at hg
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hdist
        have hnat : j.val - i.val ≤ 1 := by
          have : ((j.val - i.val : ℕ) : ℝ) ≤ 1 := by linarith
          exact_mod_cast this
        have : i.val < j.val := hij
        omega
      · rw [heq, hej] at hei
        rw [hei, sub_self, abs_zero] at hdist
        norm_num at hdist
      · right
        have hlt : y < x := by rw [← hei, ← hej]; exact e.strictMono hji
        have hg := hgap j i hji
        rw [hei, hej] at hg
        rw [abs_of_pos (sub_pos.mpr hlt)] at hdist
        have hnat : i.val - j.val ≤ 1 := by
          have : ((i.val - j.val : ℕ) : ℝ) ≤ 1 := by linarith
          exact_mod_cast this
        have : j.val < i.val := hji
        omega
    · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
      simp only [h₁.1.1, h₁.1.2, h₂.1.1, h₂.1.2, and_self, ↓reduceDIte, Prod.mk.injEq] at heq
      have hx : x₁ = x₂ := congrArg Subtype.val ((Finset.orderIsoOfFin S rfl).symm.injective heq.1)
      have hy : y₁ = y₂ := congrArg Subtype.val ((Finset.orderIsoOfFin S rfl).symm.injective heq.2)
      exact Prod.ext hx hy
  have hcount : (Finset.univ.filter (fun p : Fin n × Fin n =>
      p.2.val = p.1.val + 1 ∨ p.1.val = p.2.val + 1)).card ≤ 2 * (n - 1) := by
    have hsub : Finset.univ.filter (fun p : Fin n × Fin n =>
        p.2.val = p.1.val + 1 ∨ p.1.val = p.2.val + 1) ⊆
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = p.1.val + 1)) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val = p.2.val + 1)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hp ⊢
      exact hp
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = p.1.val + 1)).card +
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val = p.2.val + 1)).card :=
        Finset.card_union_le _ _
      _ ≤ (n - 1) + (n - 1) := by
        apply add_le_add
        · refine (Finset.card_le_card_of_injOn (fun p => p.1.val) ?_ ?_).trans
            (le_of_eq (Finset.card_range (n - 1)))
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp only [Finset.mem_coe, Finset.mem_range]
            omega
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            dsimp only at h
            exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
        · refine (Finset.card_le_card_of_injOn (fun p => p.2.val) ?_ ?_).trans
            (le_of_eq (Finset.card_range (n - 1)))
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp only [Finset.mem_coe, Finset.mem_range]
            omega
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            dsimp only at h
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext h)
      _ = 2 * (n - 1) := by omega
  have hdec : (letI := Classical.propDecidable; ((S ×ˢ S).filter (fun p => |p.1 - p.2| = 1)).card) =
      ((S ×ˢ S).filter (fun p => |p.1 - p.2| = 1)).card := by
    congr 1
  rw [hdec]
  exact hbij.trans hcount

lemma contacts_one_eq (n : ℕ) : contacts 1 n = n - 1 := by
  classical
  apply le_antisymm
  · refine contacts_le_of_upper fun A hcard hsep => ?_
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => x.ofLp 0
    have hinj : Function.Injective f := by
      intro x y h
      apply (WithLp.equiv 2 (Fin 1 → ℝ)).injective
      ext i
      fin_cases i
      exact h
    let S := A.image f
    have hScard : S.card = n := by rw [Finset.card_image_of_injective _ hinj, hcard]
    have hSsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y| := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg f h)
      simpa [f, dist_fin1] using hsep a ha b hb hab
    have hle : (unitPairs A).card ≤ ((S ×ˢ S).filter (fun p => |p.1 - p.2| = 1)).card := by
      refine Finset.card_le_card_of_injOn (fun p => (f p.1, f p.2)) ?_ ?_
      · intro p hp
        obtain ⟨h1, h2, hd⟩ := mem_unitPairs.mp hp
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem f h1, Finset.mem_image_of_mem f h2⟩, ?_⟩)
        simpa [f, dist_fin1] using hd
      · intro p₁ _ p₂ _ h
        exact Prod.ext (hinj (Prod.mk.inj h).1) (hinj (Prod.mk.inj h).2)
    have h1d := unitPairs_card_le_1d_line S hSsep
    have hdec : ((S ×ˢ S).filter (fun p => |p.1 - p.2| = 1)).card =
        (letI := Classical.propDecidable; ((S ×ˢ S).filter (fun p => |p.1 - p.2| = 1)).card) := by
      congr 1
    rw [hScard] at h1d
    exact hle.trans (hdec ▸ h1d)
  · let pt : ℕ → EuclideanSpace ℝ (Fin 1) := fun k => WithLp.toLp 2 (fun _ => (k : ℝ))
    have hdist : ∀ a b : ℕ, dist (pt a) (pt b) = |(a : ℝ) - (b : ℝ)| := by
      intro a b
      rw [dist_fin1]
    have hinj : Function.Injective pt := by
      intro a b h
      have h0 : (a : ℝ) = (b : ℝ) := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x.ofLp 0) h
      exact_mod_cast h0
    let A := (Finset.range n).image pt
    refine le_contacts_of_witness A ?_ ?_ ?_
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg pt h)
      rw [hdist]
      have : (1 : ℝ) ≤ |((a : ℤ) - (b : ℤ) : ℝ)| := by
        have hne : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
        have h1 : (1 : ℤ) ≤ |(a : ℤ) - (b : ℤ)| := Int.one_le_abs hne
        exact_mod_cast h1
      simpa using this
    · let fwd := (Finset.range (n - 1)).image (fun k => (pt k, pt (k + 1)))
      let bwd := (Finset.range (n - 1)).image (fun k => (pt (k + 1), pt k))
      have hdisj : Disjoint fwd bwd := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨k₂, _, heq⟩
        have h1 := hinj (Prod.mk.inj heq).1
        have h2 := hinj (Prod.mk.inj heq).2
        omega
      have hsub : fwd ∪ bwd ⊆ unitPairs A := by
        intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk
          refine mem_unitPairs.mpr ⟨Finset.mem_image_of_mem pt (Finset.mem_range.mpr (by omega)),
            Finset.mem_image_of_mem pt (Finset.mem_range.mpr (by omega)), ?_⟩
          rw [hdist, Nat.cast_add, Nat.cast_one]
          norm_num
        · rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk
          refine mem_unitPairs.mpr ⟨Finset.mem_image_of_mem pt (Finset.mem_range.mpr (by omega)),
            Finset.mem_image_of_mem pt (Finset.mem_range.mpr (by omega)), ?_⟩
          rw [hdist, Nat.cast_add, Nat.cast_one]
          norm_num
      have hcard_f : fwd.card = n - 1 := by
        rw [Finset.card_image_of_injective, Finset.card_range]
        intro a b h
        exact hinj (Prod.mk.inj h).1
      have hcard_b : bwd.card = n - 1 := by
        rw [Finset.card_image_of_injective, Finset.card_range]
        intro a b h
        exact hinj (Prod.mk.inj h).2
      calc 2 * (n - 1) = fwd.card + bwd.card := by omega
        _ = (fwd ∪ bwd).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (unitPairs A).card := Finset.card_le_card hsub

/-! ### Part 3: High-dimensional asymptotic bounds -/

lemma contacts_upper_pow (d n : ℕ) (hd : 1 ≤ d) :
    (contacts d n : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) * (d : ℝ)) * (n : ℝ) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hnat : contacts d n ≤ 3 ^ d * n := by
    refine contacts_le_of_upper fun A hcard hsep => ?_
    have hdeg : ∀ x ∈ A, (A.filter (fun y => dist x y = 1)).card ≤ 3 ^ d := by
      intro x _
      set N := A.filter (fun y => dist x y = 1)
      have hdisj : Set.PairwiseDisjoint (N : Set (EuclideanSpace ℝ (Fin d)))
          (fun y => Metric.ball y (1 / 2)) := by
        intro y₁ hy₁ y₂ hy₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro z hz₁ hz₂
        rw [Metric.mem_ball] at hz₁ hz₂
        have h1 : 1 ≤ dist y₁ y₂ := hsep y₁ (Finset.mem_filter.mp hy₁).1
          y₂ (Finset.mem_filter.mp hy₂).1 hne
        have htri : dist y₁ y₂ ≤ dist y₁ z + dist z y₂ := dist_triangle y₁ z y₂
        rw [dist_comm y₁ z] at htri
        linarith
      have hsub : (⋃ y ∈ N, Metric.ball y (1 / 2)) ⊆ Metric.ball x (3 / 2) := by
        intro z hz
        simp only [Set.mem_iUnion, Metric.mem_ball] at hz ⊢
        rcases hz with ⟨y, hy, hzy⟩
        have hxy : dist x y = 1 := (Finset.mem_filter.mp hy).2
        have htri : dist z x ≤ dist z y + dist y x := dist_triangle z y x
        rw [dist_comm y x, hxy] at htri
        linarith
      have hvol_le : MeasureTheory.volume (⋃ y ∈ N, Metric.ball y (1 / 2)) ≤
          MeasureTheory.volume (Metric.ball x (3 / 2)) :=
        MeasureTheory.measure_mono hsub
      rw [MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at hvol_le
      have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
      have hball : ∀ (p : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 ≤ r →
          MeasureTheory.volume (Metric.ball p r) =
            ENNReal.ofReal (r ^ d) * MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        intro p r hr
        simpa [hfr] using MeasureTheory.Measure.addHaar_ball
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) p hr
      simp_rw [hball _ (1 / 2) (by norm_num)] at hvol_le
      rw [Finset.sum_const, nsmul_eq_mul, hball x (3 / 2) (by norm_num)] at hvol_le
      set μB := MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      have hpos : 0 < μB := Metric.measure_ball_pos _ _ zero_lt_one
      have hfin : μB ≠ ⊤ := (MeasureTheory.measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).ne
      have hfin_rhs : ENNReal.ofReal ((3 / 2 : ℝ) ^ d) * μB ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
      have htoReal : ((N.card : ENNReal) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * μB)).toReal ≤
          (ENNReal.ofReal ((3 / 2 : ℝ) ^ d) * μB).toReal :=
        ENNReal.toReal_mono hfin_rhs hvol_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)] at htoReal
      have hμ_pos : 0 < μB.toReal := ENNReal.toReal_pos hpos.ne' hfin
      have hle_real : (N.card : ℝ) * (1 / 2 : ℝ) ^ d ≤ (3 / 2 : ℝ) ^ d := by
        rw [← mul_assoc] at htoReal
        exact le_of_mul_le_mul_right htoReal hμ_pos
      have hle3 : (N.card : ℝ) ≤ (3 : ℝ) ^ d := by
        have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
        have hmul : (N.card : ℝ) * (1 / 2 : ℝ) ^ d ≤ (3 : ℝ) ^ d * (1 / 2 : ℝ) ^ d := by
          have heq : (3 / 2 : ℝ) ^ d = (3 : ℝ) ^ d * (1 / 2 : ℝ) ^ d := by
            rw [← mul_pow]; ring_nf
          linarith
        exact le_of_mul_le_mul_right hmul hpos2
      exact_mod_cast hle3
    have hsum : (unitPairs A).card = ∑ x ∈ A, (A.filter (fun y => dist x y = 1)).card := by
      have h1 : unitPairs A = A.biUnion (fun x => (A.filter (fun y => dist x y = 1)).image (fun y => (x, y))) := by
        ext ⟨x, y⟩
        simp [mem_unitPairs]
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_image_of_injective]
        intro a b h
        exact (Prod.mk.inj h).2
      · intro x₁ _ x₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    calc (unitPairs A).card = ∑ x ∈ A, (A.filter (fun y => dist x y = 1)).card := hsum
      _ ≤ ∑ _x ∈ A, 3 ^ d := Finset.sum_le_sum hdeg
      _ = n * 3 ^ d := by rw [Finset.sum_const, smul_eq_mul, hcard]
      _ ≤ 2 * (3 ^ d * n) := by ring_nf; omega
  have hpow : ((3 ^ d : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) * (d : ℝ)) := by
    have h1 : ((3 : ℝ) ^ d) ≤ ((4 : ℝ) ^ d) := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    have h2 : (4 : ℝ) ^ d = (2 : ℝ) ^ ((2 : ℝ) * (d : ℝ)) := by
      rw [show (2 : ℝ) * (d : ℝ) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_mul]
      norm_num
    push_cast
    linarith
  calc (contacts d n : ℝ) ≤ ((3 ^ d * n : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = ((3 ^ d : ℕ) : ℝ) * (n : ℝ) := by push_cast; ring
    _ ≤ (2 : ℝ) ^ ((2 : ℝ) * (d : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg n)

lemma contacts_grid_lower {d n m : ℕ} (hd : 1 ≤ d) (hm1 : 1 ≤ m) (hmd : m ^ d ≤ n) :
    d * m ^ (d - 1) * (m - 1) ≤ contacts d n := by
  classical
  let i0 : Fin d := ⟨0, hd⟩
  let gridPt : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) :=
    fun f => WithLp.toLp 2 (fun i => (f i : ℝ))
  let tailPt : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun k => WithLp.toLp 2 (fun i => if i = i0 then (m + 2 + k : ℝ) else 0)
  let GBox : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ : Fin d => Finset.range m)
  let G : Finset (EuclideanSpace ℝ (Fin d)) := GBox.image gridPt
  let T : Finset (EuclideanSpace ℝ (Fin d)) := (Finset.range (n - m ^ d)).image tailPt
  have hgrid_inj : Function.Injective gridPt := by
    intro f g h
    ext i
    have hi : (f i : ℝ) = (g i : ℝ) := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x.ofLp i) h
    exact_mod_cast hi
  have htail_inj : Function.Injective tailPt := by
    intro a b h
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x.ofLp i0) h
    simp [tailPt] at hi
    exact_mod_cast hi
  have hGcard : G.card = m ^ d := by
    rw [Finset.card_image_of_injective _ hgrid_inj, Fintype.card_piFinset_const, Finset.card_range]
  have hTcard : T.card = n - m ^ d := by
    rw [Finset.card_image_of_injective _ htail_inj, Finset.card_range]
  have hdist_ge_coord : ∀ (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      |x.ofLp i - y.ofLp i| ≤ dist x y := by
    intro x y i
    rw [EuclideanSpace.dist_eq]
    have hle : dist (x.ofLp i) (y.ofLp i) ^ 2 ≤ ∑ j, dist (x.ofLp j) (y.ofLp j) ^ 2 :=
      Finset.single_le_sum (f := fun j => dist (x.ofLp j) (y.ofLp j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    calc |x.ofLp i - y.ofLp i| = √(dist (x.ofLp i) (y.ofLp i) ^ 2) := by
          rw [Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]
      _ ≤ √(∑ j, dist (x.ofLp j) (y.ofLp j) ^ 2) := Real.sqrt_le_sqrt hle
  have hdisj : Disjoint G T := by
    rw [Finset.disjoint_left]
    intro x hxG hxT
    rcases Finset.mem_image.mp hxG with ⟨f, hf, rfl⟩
    rcases Finset.mem_image.mp hxT with ⟨k, _, heq⟩
    have hf0 : f i0 < m := Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i0)
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp i0) heq
    simp [gridPt, tailPt] at h0
    have : (f i0 : ℝ) < (m : ℝ) := by exact_mod_cast hf0
    linarith
  have hsep : ∀ x ∈ G ∪ T, ∀ y ∈ G ∪ T, x ≠ y → 1 ≤ dist x y := by
    have hint : ∀ a b : ℕ, a ≠ b → (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
      intro a b hab
      have hne : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
      have h1 : (1 : ℤ) ≤ |(a : ℤ) - (b : ℤ)| := Int.one_le_abs hne
      have h2 : (1 : ℝ) ≤ |((a : ℤ) - (b : ℤ) : ℝ)| := by exact_mod_cast h1
      simpa using h2
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxG | hxT <;>
    rcases Finset.mem_union.mp hy with hyG | hyT
    · rcases Finset.mem_image.mp hxG with ⟨f, _, rfl⟩
      rcases Finset.mem_image.mp hyG with ⟨g, _, rfl⟩
      have hne : ∃ i, f i ≠ g i := by
        by_contra h
        push Not at h
        exact hxy (congrArg gridPt (funext h))
      rcases hne with ⟨i, hi⟩
      exact (hint (f i) (g i) hi).trans (hdist_ge_coord _ _ i)
    · rcases Finset.mem_image.mp hxG with ⟨f, hf, rfl⟩
      rcases Finset.mem_image.mp hyT with ⟨k, _, rfl⟩
      have hf0 : f i0 < m := Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i0)
      have h0 : 1 ≤ |(gridPt f).ofLp i0 - (tailPt k).ofLp i0| := by
        simp only [gridPt, tailPt, ↓reduceIte]
        have hf0' : (f i0 : ℝ) < (m : ℝ) := by exact_mod_cast hf0
        rw [abs_of_neg (by linarith)]
        linarith
      exact h0.trans (hdist_ge_coord _ _ i0)
    · rcases Finset.mem_image.mp hxT with ⟨k, _, rfl⟩
      rcases Finset.mem_image.mp hyG with ⟨f, hf, rfl⟩
      have hf0 : f i0 < m := Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i0)
      have h0 : 1 ≤ |(tailPt k).ofLp i0 - (gridPt f).ofLp i0| := by
        simp only [gridPt, tailPt, ↓reduceIte]
        have hf0' : (f i0 : ℝ) < (m : ℝ) := by exact_mod_cast hf0
        rw [abs_of_pos (by linarith)]
        linarith
      exact h0.trans (hdist_ge_coord _ _ i0)
    · rcases Finset.mem_image.mp hxT with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hyT with ⟨b, _, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg tailPt h)
      have h0 : 1 ≤ |(tailPt a).ofLp i0 - (tailPt b).ofLp i0| := by
        simp only [tailPt, ↓reduceIte]
        have := hint a b hab
        have hsub : ((m : ℝ) + 2 + (a : ℝ)) - ((m : ℝ) + 2 + (b : ℝ)) = (a : ℝ) - (b : ℝ) := by ring
        rw [hsub]
        exact this
      exact h0.trans (hdist_ge_coord _ _ i0)
  refine le_contacts_of_witness (G ∪ T) ?_ hsep ?_
  · rw [Finset.card_union_of_disjoint hdisj, hGcard, hTcard]
    omega
  · let stepIdx : Finset (Fin d × (Fin d → ℕ)) :=
      (Finset.univ ×ˢ GBox).filter (fun p => p.2 p.1 + 1 < m)
    let fwdMap : (Fin d × (Fin d → ℕ)) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun p => (gridPt p.2, gridPt (Function.update p.2 p.1 (p.2 p.1 + 1)))
    let bwdMap : (Fin d × (Fin d → ℕ)) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun p => (gridPt (Function.update p.2 p.1 (p.2 p.1 + 1)), gridPt p.2)
    have hstep_dist : ∀ p : Fin d × (Fin d → ℕ),
        dist (gridPt p.2) (gridPt (Function.update p.2 p.1 (p.2 p.1 + 1))) = 1 := by
      intro ⟨i, f⟩
      rw [EuclideanSpace.dist_eq]
      have hsum : ∑ j : Fin d, dist ((gridPt f).ofLp j)
          ((gridPt (Function.update f i (f i + 1))).ofLp j) ^ 2 = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [gridPt]
        · intro j _ hji
          simp [gridPt, Function.update_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, Real.sqrt_one]
    have hfwd_inj : Function.Injective fwdMap := by
      intro ⟨i₁, f₁⟩ ⟨i₂, f₂⟩ h
      have hf : f₁ = f₂ := hgrid_inj (Prod.mk.inj h).1
      subst hf
      have hu : Function.update f₁ i₁ (f₁ i₁ + 1) = Function.update f₁ i₂ (f₁ i₂ + 1) :=
        hgrid_inj (Prod.mk.inj h).2
      have hi : i₁ = i₂ := by
        by_contra hne
        have := congrFun hu i₁
        simp [Function.update_of_ne hne] at this
      subst hi; rfl
    have hbwd_inj : Function.Injective bwdMap := by
      intro ⟨i₁, f₁⟩ ⟨i₂, f₂⟩ h
      have hf : f₁ = f₂ := hgrid_inj (Prod.mk.inj h).2
      subst hf
      have hu : Function.update f₁ i₁ (f₁ i₁ + 1) = Function.update f₁ i₂ (f₁ i₂ + 1) :=
        hgrid_inj (Prod.mk.inj h).1
      have hi : i₁ = i₂ := by
        by_contra hne
        have := congrFun hu i₁
        simp [Function.update_of_ne hne] at this
      subst hi; rfl
    have hdisj_fb : Disjoint (stepIdx.image fwdMap) (stepIdx.image bwdMap) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨⟨i₁, f₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨⟨i₂, f₂⟩, _, heq⟩
      have h1 : f₁ = Function.update f₂ i₂ (f₂ i₂ + 1) := (hgrid_inj (Prod.mk.inj heq).1).symm
      have h2 : Function.update f₁ i₁ (f₁ i₁ + 1) = f₂ := (hgrid_inj (Prod.mk.inj heq).2).symm
      have hs1 : ∑ j : Fin d, f₁ j = (∑ j : Fin d, f₂ j) + 1 := by
        rw [h1]
        have : ∑ j : Fin d, Function.update f₂ i₂ (f₂ i₂ + 1) j =
            (∑ j ∈ Finset.univ.erase i₂, f₂ j) + (f₂ i₂ + 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂)]
          simp only [Function.update_self]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [this, ← Finset.add_sum_erase _ f₂ (Finset.mem_univ i₂)]
        omega
      have hs2 : ∑ j : Fin d, f₂ j = (∑ j : Fin d, f₁ j) + 1 := by
        rw [← h2]
        have : ∑ j : Fin d, Function.update f₁ i₁ (f₁ i₁ + 1) j =
            (∑ j ∈ Finset.univ.erase i₁, f₁ j) + (f₁ i₁ + 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
          simp only [Function.update_self]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [this, ← Finset.add_sum_erase _ f₁ (Finset.mem_univ i₁)]
        omega
      omega
    have hsub_u : stepIdx.image fwdMap ∪ stepIdx.image bwdMap ⊆ unitPairs (G ∪ T) := by
      have hupd_mem : ∀ (i : Fin d) (f : Fin d → ℕ), f ∈ GBox → f i + 1 < m →
          Function.update f i (f i + 1) ∈ GBox := by
        intro i f hf hfi
        rw [Fintype.mem_piFinset] at hf ⊢
        intro j
        by_cases hji : j = i
        · subst hji; simp [Finset.mem_range, hfi]
        · rw [Function.update_of_ne hji]; exact hf j
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_image.mp hx with ⟨⟨i, f⟩, hif, rfl⟩
        simp only [stepIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hif
        exact mem_unitPairs.mpr ⟨Finset.mem_union_left T (Finset.mem_image_of_mem gridPt hif.1),
          Finset.mem_union_left T (Finset.mem_image_of_mem gridPt (hupd_mem i f hif.1 hif.2)),
          hstep_dist (i, f)⟩
      · rcases Finset.mem_image.mp hx with ⟨⟨i, f⟩, hif, rfl⟩
        simp only [stepIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hif
        exact mem_unitPairs.mpr ⟨Finset.mem_union_left T (Finset.mem_image_of_mem gridPt (hupd_mem i f hif.1 hif.2)),
          Finset.mem_union_left T (Finset.mem_image_of_mem gridPt hif.1),
          by rw [dist_comm]; exact hstep_dist (i, f)⟩
    have hstep_card : stepIdx.card = d * m ^ (d - 1) * (m - 1) := by
      have h1 : stepIdx = Finset.univ.biUnion (fun i : Fin d =>
          (GBox.filter (fun f => f i + 1 < m)).image (fun f => (i, f))) := by
        ext ⟨i, f⟩
        simp [stepIdx]
      rw [h1, Finset.card_biUnion]
      · have hslice : ∀ i : Fin d,
            ((GBox.filter (fun f => f i + 1 < m)).image (fun f => (i, f))).card =
              m ^ (d - 1) * (m - 1) := by
          intro i
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
          have hfilt : GBox.filter (fun f => f i + 1 < m) =
              Fintype.piFinset (fun j : Fin d => if j = i then Finset.range (m - 1) else Finset.range m) := by
            ext f
            simp only [Finset.mem_filter, GBox, Fintype.mem_piFinset]
            constructor
            · rintro ⟨hf, hfi⟩ j
              by_cases hji : j = i
              · subst hji; simp only [↓reduceIte, Finset.mem_range]; omega
              · simp only [hji, ↓reduceIte]; exact hf j
            · intro hf
              refine ⟨fun j => ?_, ?_⟩
              · have hj := hf j
                by_cases hji : j = i
                · subst hji; simp only [↓reduceIte, Finset.mem_range] at hj ⊢; omega
                · simp only [hji, ↓reduceIte] at hj; exact hj
              · have hi := hf i
                simp only [↓reduceIte, Finset.mem_range] at hi
                omega
          rw [hfilt, Fintype.card_piFinset]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, Finset.card_range]
          rw [mul_comm]
          congr 1
          have hprod : ∏ x ∈ Finset.univ.erase i, (if x = i then Finset.range (m - 1) else Finset.range m).card =
              ∏ _x ∈ Finset.univ.erase i, m := by
            refine Finset.prod_congr rfl fun j hj => ?_
            simp [Finset.ne_of_mem_erase hj]
          rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_congr rfl (fun i _ => hslice i), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_assoc]
      · intro i₁ _ i₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    calc 2 * (d * m ^ (d - 1) * (m - 1))
        = (stepIdx.image fwdMap).card + (stepIdx.image bwdMap).card := by
          rw [Finset.card_image_of_injective _ hfwd_inj, Finset.card_image_of_injective _ hbwd_inj,
            hstep_card]
          ring
      _ = (stepIdx.image fwdMap ∪ stepIdx.image bwdMap).card :=
          (Finset.card_union_of_disjoint hdisj_fb).symm
      _ ≤ (unitPairs (G ∪ T)).card := Finset.card_le_card hsub_u

lemma contacts_asymptotic_lower (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((d : ℝ) - ε) * (n : ℝ) ≤ (contacts d n : ℝ) := by
  let M : ℕ := max 2 (Nat.ceil (2 * (d : ℝ) ^ 2 / ε))
  refine Filter.eventually_atTop.mpr ⟨M ^ d, fun n hn => ?_⟩
  let S := (Finset.range (n + 1)).filter (fun k => k ^ d ≤ n)
  have hM_le : M ≤ n := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ d := Nat.pow_le_pow_right (by omega) hd
      _ ≤ n := hn
  have hS_ne : S.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩⟩
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  have hmd : m ^ d ≤ n := (Finset.mem_filter.mp hm_mem).2
  have hMm : M ≤ m := Finset.le_max' S M (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩)
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hMm
  have hn_lt : n < (m + 1) ^ d := by
    by_contra hle
    push Not at hle
    have hm1_le : m + 1 ≤ n := by
      calc m + 1 = (m + 1) ^ 1 := (pow_one _).symm
        _ ≤ (m + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
        _ ≤ n := hle
    have hmem1 : m + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
    have := Finset.le_max' S (m + 1) hmem1
    omega
  have hgrid : d * m ^ (d - 1) * (m - 1) ≤ contacts d n :=
    contacts_grid_lower hd (by omega) hmd
  have hgridR : (d : ℝ) * (m : ℝ) ^ (d - 1) * ((m : ℝ) - 1) ≤ (contacts d n : ℝ) := by
    have h1 : ((d * m ^ (d - 1) * (m - 1) : ℕ) : ℝ) ≤ (contacts d n : ℝ) := by exact_mod_cast hgrid
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one] at h1
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hM_eps : 2 * (d : ℝ) ^ 2 / ε ≤ (m : ℝ) := by
    have h1 : Nat.ceil (2 * (d : ℝ) ^ 2 / ε) ≤ M := le_max_right 2 _
    have h1R : (Nat.ceil (2 * (d : ℝ) ^ 2 / ε) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
    have h2 : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hMm
    exact (Nat.le_ceil _).trans (h1R.trans h2)
  have hbern : 1 - 2 * (d : ℝ) / ((m : ℝ) + 1) ≤ (((m : ℝ) - 1) / ((m : ℝ) + 1)) ^ d := by
    have ha : (-2 : ℝ) ≤ -(2 / ((m : ℝ) + 1)) := by
      have : 2 / ((m : ℝ) + 1) ≤ 2 := by
        rw [div_le_iff₀ hm_pos]
        linarith
      linarith
    have hb := one_add_mul_le_pow ha d
    have hrew : 1 + -(2 / ((m : ℝ) + 1)) = ((m : ℝ) - 1) / ((m : ℝ) + 1) := by
      field_simp
      ring
    have hrew2 : 1 + (d : ℝ) * -(2 / ((m : ℝ) + 1)) = 1 - 2 * (d : ℝ) / ((m : ℝ) + 1) := by ring
    rw [hrew, hrew2] at hb
    exact hb
  have hpow_le : (((m : ℝ) - 1) / ((m : ℝ) + 1)) ^ d ≤
      (m : ℝ) ^ (d - 1) * ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ d := by
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub : ((m : ℝ) - 1) ^ d = ((m : ℝ) - 1) ^ (d - 1) * ((m : ℝ) - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    rw [hsub]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith)
  have h2d_le : 2 * (d : ℝ) ^ 2 / ((m : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have h1 : 2 * (d : ℝ) ^ 2 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hM_eps
    linarith
  have hkey : ((d : ℝ) - ε) * ((m : ℝ) + 1) ^ d ≤ (d : ℝ) * (m : ℝ) ^ (d - 1) * ((m : ℝ) - 1) := by
    have h1 : (d : ℝ) - ε ≤ (d : ℝ) * (1 - 2 * (d : ℝ) / ((m : ℝ) + 1)) := by
      have : (d : ℝ) * (2 * (d : ℝ) / ((m : ℝ) + 1)) = 2 * (d : ℝ) ^ 2 / ((m : ℝ) + 1) := by ring
      linarith
    have h2 : (d : ℝ) * (1 - 2 * (d : ℝ) / ((m : ℝ) + 1)) ≤
        (d : ℝ) * ((m : ℝ) ^ (d - 1) * ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ d) :=
      mul_le_mul_of_nonneg_left (hbern.trans hpow_le) (Nat.cast_nonneg d)
    have h3 : ((d : ℝ) - ε) ≤
        (d : ℝ) * (m : ℝ) ^ (d - 1) * ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ d := by
      have : (d : ℝ) * ((m : ℝ) ^ (d - 1) * ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ d) =
          (d : ℝ) * (m : ℝ) ^ (d - 1) * ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ d := by ring
      linarith
    exact (le_div_iff₀ (by positivity)).mp h3
  by_cases hde : 0 ≤ (d : ℝ) - ε
  · have hn_le : (n : ℝ) ≤ ((m : ℝ) + 1) ^ d := by
      have : ((n : ℕ) : ℝ) ≤ (((m + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast le_of_lt hn_lt
      simpa using this
    exact (mul_le_mul_of_nonneg_left hn_le hde).trans (hkey.trans hgridR)
  · push Not at hde
    have h1 : ((d : ℝ) - ε) * (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hde) (Nat.cast_nonneg n)
    exact h1.trans (Nat.cast_nonneg _)

/-! ### Part 2A: 2D lower bound via triangular lattice spiral -/

noncomputable def triEmbed (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((p.1 : ℝ) + (p.2 : ℝ) / 2), ((p.2 : ℝ) * Real.sqrt 3 / 2)]

lemma triEmbed_dist_sq (p q : ℤ × ℤ) :
    dist (triEmbed p) (triEmbed q) ^ 2 =
      (((p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Fin.sum_univ_two]
  simp only [triEmbed, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_sub]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq3]

lemma triEmbed_dist_ge_one {p q : ℤ × ℤ} (h : p ≠ q) :
    1 ≤ dist (triEmbed p) (triEmbed q) := by
  have hq_int : (1 : ℤ) ≤ (p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 := by
    set a := p.1 - q.1
    set b := p.2 - q.2
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0
      push Not at h0
      exact h (Prod.ext (by omega) (by omega))
    have h4 : 0 < 4 * (a ^ 2 + a * b + b ^ 2) := by
      have hid : 4 * (a ^ 2 + a * b + b ^ 2) = (2 * a + b) ^ 2 + 3 * b ^ 2 := by ring
      rw [hid]
      rcases hne with ha | hb
      · by_cases hb0 : b = 0
        · rw [hb0]; nlinarith [sq_pos_of_ne_zero ha]
        · nlinarith [sq_nonneg (2 * a + b), sq_pos_of_ne_zero hb0]
      · nlinarith [sq_nonneg (2 * a + b), sq_pos_of_ne_zero hb]
    omega
  have hsq : (1 : ℝ) ≤ dist (triEmbed p) (triEmbed q) ^ 2 := by
    rw [triEmbed_dist_sq]
    exact_mod_cast hq_int
  nlinarith [dist_nonneg (x := triEmbed p) (y := triEmbed q)]

lemma triEmbed_injective : Function.Injective triEmbed := by
  intro p q h
  by_contra hne
  have h1 := triEmbed_dist_ge_one hne
  rw [h, dist_self] at h1
  linarith

lemma triEmbed_dist_eq_one_iff (p q : ℤ × ℤ) :
    dist (triEmbed p) (triEmbed q) = 1 ↔
      (p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 = 1 := by
  constructor
  · intro h
    have hsq := triEmbed_dist_sq p q
    rw [h, one_pow] at hsq
    exact_mod_cast hsq.symm
  · intro h
    have hsq := triEmbed_dist_sq p q
    rw [h, Int.cast_one] at hsq
    nlinarith [dist_nonneg (x := triEmbed p) (y := triEmbed q)]

def hexDir (s : ℕ) : ℤ × ℤ :=
  match Nat.mod s 6 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | _ => (1, -1)

@[simp] lemma hexDir_0 : hexDir 0 = (1, 0) := rfl
@[simp] lemma hexDir_1 : hexDir 1 = (0, 1) := rfl
@[simp] lemma hexDir_2 : hexDir 2 = (-1, 1) := rfl
@[simp] lemma hexDir_3 : hexDir 3 = (-1, 0) := rfl
@[simp] lemma hexDir_4 : hexDir 4 = (0, -1) := rfl
@[simp] lemma hexDir_5 : hexDir 5 = (1, -1) := rfl
@[simp] lemma hexDir_6 : hexDir 6 = (1, 0) := rfl
@[simp] lemma hexDir_7 : hexDir 7 = (0, 1) := rfl

lemma hexDir_quad (s : ℕ) :
    (hexDir s).1 ^ 2 + (hexDir s).1 * (hexDir s).2 + (hexDir s).2 ^ 2 = 1 := by
  unfold hexDir
  have hm : Nat.mod s 6 < 6 := Nat.mod_lt s (by omega)
  generalize Nat.mod s 6 = r at hm
  interval_cases r <;> decide

def hexPt (k s j : ℕ) : ℤ × ℤ :=
  let d1 := hexDir s
  let d2 := hexDir (s + 1)
  (((k - j : ℕ) : ℤ) * d1.1 + (j : ℤ) * d2.1,
   ((k - j : ℕ) : ℤ) * d1.2 + (j : ℤ) * d2.2)

def hexNorm (p : ℤ × ℤ) : ℤ :=
  max (max |p.1| |p.2|) |p.1 + p.2|

lemma hexNorm_hexPt {k s j : ℕ} (hs : s < 6) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    hexNorm (hexPt k s j) = (k : ℤ) := by
  have hkj : ((k - j : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) := by omega
  have hj1' : (1 : ℤ) ≤ j := by omega
  have hjk' : (j : ℤ) ≤ k := by omega
  dsimp only [hexNorm, hexPt]
  rw [hkj]
  interval_cases s <;>
    (simp only [Nat.reduceAdd, hexDir_0, hexDir_1, hexDir_2, hexDir_3, hexDir_4, hexDir_5,
      hexDir_6, mul_one, mul_zero, mul_neg, add_zero, zero_add];
     simp only [abs_eq_max_neg, max_def]; split_ifs <;> omega)

lemma hexPt_injective {k₁ k₂ s₁ s₂ j₁ j₂ : ℕ}
    (hs₁ : s₁ < 6) (hj₁1 : 1 ≤ j₁) (hj₁k : j₁ ≤ k₁)
    (hs₂ : s₂ < 6) (hj₂1 : 1 ≤ j₂) (hj₂k : j₂ ≤ k₂)
    (heq : hexPt k₁ s₁ j₁ = hexPt k₂ s₂ j₂) :
    k₁ = k₂ ∧ s₁ = s₂ ∧ j₁ = j₂ := by
  have hk : k₁ = k₂ := by
    have h1 := hexNorm_hexPt hs₁ hj₁1 hj₁k
    have h2 := hexNorm_hexPt hs₂ hj₂1 hj₂k
    rw [heq] at h1
    omega
  subst hk
  have hkj₁ : ((k₁ - j₁ : ℕ) : ℤ) = (k₁ : ℤ) - (j₁ : ℤ) := by omega
  have hkj₂ : ((k₁ - j₂ : ℕ) : ℤ) = (k₁ : ℤ) - (j₂ : ℤ) := by omega
  have hj1' : (1 : ℤ) ≤ j₁ := by omega
  have hj1k' : (j₁ : ℤ) ≤ k₁ := by omega
  have hj2' : (1 : ℤ) ≤ j₂ := by omega
  have hj2k' : (j₂ : ℤ) ≤ k₁ := by omega
  dsimp only [hexPt] at heq
  rw [hkj₁, hkj₂, Prod.mk.injEq] at heq
  interval_cases s₁ <;> interval_cases s₂ <;> simp at heq <;> omega

def spiralIdx (k s j : ℕ) : ℕ :=
  1 + 3 * k * (k - 1) + s * k + (j - 1)

lemma three_mul_shell_step (k : ℕ) (hk : 1 ≤ k) :
    3 * (k + 1) * k = 3 * k * (k - 1) + 6 * k := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  simp only [Nat.add_sub_cancel_left]
  ring

lemma exists_spiral_coords (m : ℕ) (hm : 1 ≤ m) :
    ∃ k s j : ℕ, 1 ≤ k ∧ s < 6 ∧ 1 ≤ j ∧ j ≤ k ∧ spiralIdx k s j = m := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ m < 1 + 3 * (k + 1) * k := ⟨m, hm, by nlinarith⟩
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk1 : 1 ≤ k := hk_spec.1
  have hk_hi : m < 1 + 3 * (k + 1) * k := hk_spec.2
  have hk_lo : 1 + 3 * k * (k - 1) ≤ m := by
    by_cases h1 : k = 1
    · rw [h1]; omega
    · have hmin := Nat.find_min hex (show k - 1 < k by omega)
      push Not at hmin
      have hge := hmin (by omega)
      rwa [show k - 1 + 1 = k by omega] at hge
  set r := m - (1 + 3 * k * (k - 1))
  have hr_lt : r < 6 * k := by
    have := three_mul_shell_step k hk1
    omega
  have hmod_lt : Nat.mod r k < k := Nat.mod_lt r (by omega)
  have hdiv : r / k * k + Nat.mod r k = r := by
    rw [mul_comm]
    exact Nat.div_add_mod r k
  refine ⟨k, r / k, Nat.mod r k + 1, hk1, ?_, by omega, by omega, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  · simp only [spiralIdx, Nat.add_sub_cancel]
    omega

noncomputable def spiralPt (m : ℕ) : ℤ × ℤ :=
  if h : 1 ≤ m then
    let k := Classical.choose (exists_spiral_coords m h)
    let h1 := Classical.choose_spec (exists_spiral_coords m h)
    let s := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let j := Classical.choose h2
    hexPt k s j
  else (0, 0)

lemma spiralPt_zero : spiralPt 0 = (0, 0) := by
  simp [spiralPt]

lemma spiralPt_eq_hexPt {m k s j : ℕ} (hk : 1 ≤ k) (hs : s < 6) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hm : spiralIdx k s j = m) : spiralPt m = hexPt k s j := by
  have hm1 : 1 ≤ m := by rw [← hm]; unfold spiralIdx; omega
  simp only [spiralPt, hm1, ↓reduceDIte]
  set k' := Classical.choose (exists_spiral_coords m hm1)
  have h1 := Classical.choose_spec (exists_spiral_coords m hm1)
  set s' := Classical.choose h1
  have h2 := Classical.choose_spec h1
  set j' := Classical.choose h2
  obtain ⟨hk', hs', hj1', hjk', hm'⟩ := Classical.choose_spec h2
  have huniq : k' = k ∧ s' = s ∧ j' = j := by
    have hlo : ∀ a b c : ℕ, 1 ≤ a → b < 6 → 1 ≤ c → c ≤ a →
        1 + 3 * a * (a - 1) ≤ spiralIdx a b c ∧ spiralIdx a b c < 1 + 3 * (a + 1) * a := by
      intro a b c ha hb hc1 hca
      simp only [spiralIdx]
      have hid := three_mul_shell_step a ha
      have hbk : b * a + (c - 1) < 6 * a := by
        have : b * a ≤ 5 * a := Nat.mul_le_mul_right a (by omega)
        omega
      omega
    have hk_eq : k' = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1b := (hlo k' s' j' hk' hs' hj1' hjk').2
        have h2b := (hlo k s j hk hs hj1 hjk).1
        rw [hm'] at h1b
        rw [hm] at h2b
        have hmono : 3 * (k' + 1) * k' ≤ 3 * k * (k - 1) := by
          have : k' + 1 ≤ k := hlt
          have : k' ≤ k - 1 := by omega
          nlinarith
        omega
      · have h1b := (hlo k s j hk hs hj1 hjk).2
        have h2b := (hlo k' s' j' hk' hs' hj1' hjk').1
        rw [hm] at h1b
        rw [hm'] at h2b
        have hmono : 3 * (k + 1) * k ≤ 3 * k' * (k' - 1) := by
          have : k + 1 ≤ k' := hgt
          have : k ≤ k' - 1 := by omega
          nlinarith
        omega
    have hm'' : spiralIdx k s' j' = m := hk_eq ▸ hm'
    have hjk'' : j' ≤ k := hk_eq ▸ hjk'
    have heq : s' * k + (j' - 1) = s * k + (j - 1) := by
      unfold spiralIdx at hm hm''
      omega
    have hs_eq : s' = s := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (s' + 1) * k ≤ s * k := Nat.mul_le_mul_right k hlt
        have h2 : (s' + 1) * k = s' * k + k := by ring
        omega
      · have h1 : (s + 1) * k ≤ s' * k := Nat.mul_le_mul_right k hgt
        have h2 : (s + 1) * k = s * k + k := by ring
        omega
    have hj_eq : j' = j := by
      rw [hs_eq] at heq
      omega
    exact ⟨hk_eq, hs_eq, hj_eq⟩
  rcases huniq with ⟨hke, hse, hje⟩
  change hexPt k' s' j' = hexPt k s j
  rw [hke, hse, hje]

lemma spiralPt_injective : Function.Injective spiralPt := by
  intro m₁ m₂ heq
  by_cases h1 : 1 ≤ m₁ <;> by_cases h2 : 1 ≤ m₂
  · rcases exists_spiral_coords m₁ h1 with ⟨k₁, s₁, j₁, hk₁, hs₁, hj₁1, hj₁k, hm₁⟩
    rcases exists_spiral_coords m₂ h2 with ⟨k₂, s₂, j₂, hk₂, hs₂, hj₂1, hj₂k, hm₂⟩
    rw [spiralPt_eq_hexPt hk₁ hs₁ hj₁1 hj₁k hm₁,
      spiralPt_eq_hexPt hk₂ hs₂ hj₂1 hj₂k hm₂] at heq
    rcases hexPt_injective hs₁ hj₁1 hj₁k hs₂ hj₂1 hj₂k heq with ⟨rfl, rfl, rfl⟩
    omega
  · rcases exists_spiral_coords m₁ h1 with ⟨k₁, s₁, j₁, hk₁, hs₁, hj₁1, hj₁k, hm₁⟩
    have hm20 : m₂ = 0 := by omega
    subst hm20
    rw [spiralPt_eq_hexPt hk₁ hs₁ hj₁1 hj₁k hm₁, spiralPt_zero] at heq
    have hn := hexNorm_hexPt hs₁ hj₁1 hj₁k
    rw [heq] at hn
    simp [hexNorm] at hn
    omega
  · rcases exists_spiral_coords m₂ h2 with ⟨k₂, s₂, j₂, hk₂, hs₂, hj₂1, hj₂k, hm₂⟩
    have hm10 : m₁ = 0 := by omega
    subst hm10
    rw [spiralPt_eq_hexPt hk₂ hs₂ hj₂1 hj₂k hm₂, spiralPt_zero] at heq
    have hn := hexNorm_hexPt hs₂ hj₂1 hj₂k
    rw [← heq] at hn
    simp [hexNorm] at hn
    omega
  · omega

noncomputable def spiralGain (m : ℕ) : ℕ :=
  if h : 1 ≤ m then
    let k := Classical.choose (exists_spiral_coords m h)
    let h1 := Classical.choose_spec (exists_spiral_coords m h)
    let s := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let j := Classical.choose h2
    if k = 1 ∧ s = 0 ∧ j = 1 then 1
    else if (s = 0 ∧ j = 1) ∨ (s < 5 ∧ j = k) then 2
    else 3
  else 0

lemma spiralGain_eq {m k s j : ℕ} (hk : 1 ≤ k) (hs : s < 6) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hm : spiralIdx k s j = m) :
    spiralGain m =
      if k = 1 ∧ s = 0 ∧ j = 1 then 1
      else if (s = 0 ∧ j = 1) ∨ (s < 5 ∧ j = k) then 2
      else 3 := by
  have hm1 : 1 ≤ m := by rw [← hm]; unfold spiralIdx; omega
  simp only [spiralGain, hm1, ↓reduceDIte]
  set k' := Classical.choose (exists_spiral_coords m hm1)
  have h1 := Classical.choose_spec (exists_spiral_coords m hm1)
  set s' := Classical.choose h1
  have h2 := Classical.choose_spec h1
  set j' := Classical.choose h2
  obtain ⟨hk', hs', hj1', hjk', hm'⟩ := Classical.choose_spec h2
  have heq : hexPt k' s' j' = hexPt k s j := by
    rw [← spiralPt_eq_hexPt hk' hs' hj1' hjk' hm', ← spiralPt_eq_hexPt hk hs hj1 hjk hm]
  rcases hexPt_injective hs' hj1' hjk' hs hj1 hjk heq with ⟨rfl, rfl, rfl⟩
  rfl

lemma hexAdj_of_diff_dir {p q : ℤ × ℤ} {s : ℕ}
    (h : (p.1 - q.1 = -(hexDir s).1 ∧ p.2 - q.2 = -(hexDir s).2) ∨
         (p.1 - q.1 = (hexDir s).1 ∧ p.2 - q.2 = (hexDir s).2)) :
    dist (triEmbed p) (triEmbed q) = 1 := by
  rw [triEmbed_dist_eq_one_iff]
  have hq := hexDir_quad s
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> linarith

lemma spiral_prior_neighbors (m : ℕ) :
    spiralGain m ≤ ((Finset.range m).filter (fun i =>
      dist (triEmbed (spiralPt i)) (triEmbed (spiralPt m)) = 1)).card := by
  by_cases hm : 1 ≤ m
  · rcases exists_spiral_coords m hm with ⟨k, s, j, hk, hs, hj1, hjk, hidx⟩
    rw [spiralGain_eq hk hs hj1 hjk hidx]
    set S := (Finset.range m).filter (fun i =>
      dist (triEmbed (spiralPt i)) (triEmbed (spiralPt m)) = 1)
    have hptm : spiralPt m = hexPt k s j := spiralPt_eq_hexPt hk hs hj1 hjk hidx
    -- Neighbor 1 (prev on shell k, when ¬(s = 0 ∧ j = 1)): offset -hexDir (s + 2)
    have hN1 : ¬(s = 0 ∧ j = 1) →
        ∃ i₁ ∈ S, (spiralPt i₁).1 - (hexPt k s j).1 = -(hexDir (s + 2)).1 ∧
                  (spiralPt i₁).2 - (hexPt k s j).2 = -(hexDir (s + 2)).2 := by
      intro hne
      by_cases hj : 1 < j
      · have hi : spiralIdx k s (j - 1) < m := by rw [← hidx]; unfold spiralIdx; omega
        have hp : spiralPt (spiralIdx k s (j - 1)) = hexPt k s (j - 1) :=
          spiralPt_eq_hexPt hk hs (by omega) (by omega) rfl
        have hdiff : (spiralPt (spiralIdx k s (j - 1))).1 - (hexPt k s j).1 = -(hexDir (s + 2)).1 ∧
            (spiralPt (spiralIdx k s (j - 1))).2 - (hexPt k s j).2 = -(hexDir (s + 2)).2 := by
          rw [hp]
          have hkj1 : ((k - (j - 1) : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) + 1 := by omega
          have hkj2 : ((k - j : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) := by omega
          have hj' : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
          dsimp only [hexPt]
          rw [hkj1, hkj2, hj']
          interval_cases s <;> constructor <;> simp <;> ring
        refine ⟨spiralIdx k s (j - 1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, hdiff⟩
        rw [hptm]; exact hexAdj_of_diff_dir (Or.inl hdiff)
      · have hj_eq : j = 1 := by omega
        have hs_pos : 1 ≤ s := by omega
        subst hj_eq
        have hi : spiralIdx k (s - 1) k < m := by
          rw [← hidx]; unfold spiralIdx
          have : (s - 1) * k + (k - 1) < s * k := by
            cases s with | zero => omega | succ t => simp [add_mul]; omega
          omega
        have hp : spiralPt (spiralIdx k (s - 1) k) = hexPt k (s - 1) k :=
          spiralPt_eq_hexPt hk (by omega) hk (le_refl k) rfl
        have hdiff : (spiralPt (spiralIdx k (s - 1) k)).1 - (hexPt k s 1).1 = -(hexDir (s + 2)).1 ∧
            (spiralPt (spiralIdx k (s - 1) k)).2 - (hexPt k s 1).2 = -(hexDir (s + 2)).2 := by
          rw [hp]
          have hkj : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          dsimp only [hexPt]
          rw [Nat.sub_self, Nat.cast_zero, Nat.cast_one, hkj]
          interval_cases s <;> constructor <;> simp <;> ring
        refine ⟨spiralIdx k (s - 1) k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, hdiff⟩
        rw [hptm]; exact hexAdj_of_diff_dir (Or.inl hdiff)
    have h3_step : ∀ a : ℕ, 2 ≤ a → 3 * (a - 1) * (a - 1 - 1) + 6 * (a - 1) = 3 * a * (a - 1) := by
      intro a ha
      cases a with
      | zero => omega
      | succ a1 =>
        cases a1 with
        | zero => omega
        | succ t => simp; ring
    -- Neighbor 2 (j < k): offset -hexDir s
    have hN2_lt : j < k →
        ∃ i₂ ∈ S, (spiralPt i₂).1 - (hexPt k s j).1 = -(hexDir s).1 ∧
                  (spiralPt i₂).2 - (hexPt k s j).2 = -(hexDir s).2 := by
      intro hlt
      have hk2 : 2 ≤ k := by omega
      have h3 := h3_step k hk2
      have hi : spiralIdx (k - 1) s j < m := by
        rw [← hidx]; unfold spiralIdx
        have : s * (k - 1) + (j - 1) < 6 * (k - 1) := by
          have : s * (k - 1) ≤ 5 * (k - 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        omega
      have hp : spiralPt (spiralIdx (k - 1) s j) = hexPt (k - 1) s j :=
        spiralPt_eq_hexPt (by omega) hs hj1 (by omega) rfl
      have hdiff : (spiralPt (spiralIdx (k - 1) s j)).1 - (hexPt k s j).1 = -(hexDir s).1 ∧
          (spiralPt (spiralIdx (k - 1) s j)).2 - (hexPt k s j).2 = -(hexDir s).2 := by
        rw [hp]
        have h1 : ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - (j : ℤ) := by omega
        have h2 : ((k - j : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) := by omega
        dsimp only [hexPt]
        rw [h1, h2]
        interval_cases s <;> constructor <;> simp
      refine ⟨spiralIdx (k - 1) s j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, hdiff⟩
      rw [hptm]; exact hexAdj_of_diff_dir (Or.inl hdiff)
    -- Neighbor 2 (j = k): offset -hexDir (s + 1)
    have hN2_eq : j = k →
        ∃ i₂ ∈ S, (spiralPt i₂).1 - (hexPt k s j).1 = -(hexDir (s + 1)).1 ∧
                  (spiralPt i₂).2 - (hexPt k s j).2 = -(hexDir (s + 1)).2 := by
      intro hjk_eq
      subst j
      by_cases hk1 : k = 1
      · subst hk1
        have hdiff : (spiralPt 0).1 - (hexPt 1 s 1).1 = -(hexDir (s + 1)).1 ∧
            (spiralPt 0).2 - (hexPt 1 s 1).2 = -(hexDir (s + 1)).2 := by
          rw [spiralPt_zero]
          dsimp only [hexPt]
          rw [Nat.sub_self, Nat.cast_zero, Nat.cast_one]
          interval_cases s <;> constructor <;> simp
        refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, hdiff⟩
        rw [hptm]; exact hexAdj_of_diff_dir (Or.inl hdiff)
      · have hk2 : 2 ≤ k := by omega
        have h3 := h3_step k hk2
        have hi : spiralIdx (k - 1) s (k - 1) < m := by
          rw [← hidx]; unfold spiralIdx
          have : s * (k - 1) + (k - 1 - 1) < 6 * (k - 1) := by
            have : s * (k - 1) ≤ 5 * (k - 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          omega
        have hp : spiralPt (spiralIdx (k - 1) s (k - 1)) = hexPt (k - 1) s (k - 1) :=
          spiralPt_eq_hexPt (by omega) hs (by omega) (le_refl _) rfl
        have hdiff : (spiralPt (spiralIdx (k - 1) s (k - 1))).1 - (hexPt k s k).1 = -(hexDir (s + 1)).1 ∧
            (spiralPt (spiralIdx (k - 1) s (k - 1))).2 - (hexPt k s k).2 = -(hexDir (s + 1)).2 := by
          rw [hp]
          have hk' : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          dsimp only [hexPt]
          rw [Nat.sub_self, Nat.cast_zero, hk']
          interval_cases s <;> constructor <;> simp
        refine ⟨spiralIdx (k - 1) s (k - 1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, hdiff⟩
        rw [hptm]; exact hexAdj_of_diff_dir (Or.inl hdiff)
    -- Neighbor 3 (j < k): offset -hexDir (s + 1)
    have hN3 : j < k →
        ∃ i₃ ∈ S, (spiralPt i₃).1 - (hexPt k s j).1 = -(hexDir (s + 1)).1 ∧
                  (spiralPt i₃).2 - (hexPt k s j).2 = -(hexDir (s + 1)).2 := by
      intro hlt
      have hk2 : 2 ≤ k := by omega
      have h3 := h3_step k hk2
      by_cases hj : 1 < j
      · have hi : spiralIdx (k - 1) s (j - 1) < m := by
          rw [← hidx]; unfold spiralIdx
          have : s * (k - 1) + (j - 1 - 1) < 6 * (k - 1) := by
            have : s * (k - 1) ≤ 5 * (k - 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          omega
        have hp : spiralPt (spiralIdx (k - 1) s (j - 1)) = hexPt (k - 1) s (j - 1) :=
          spiralPt_eq_hexPt (by omega) hs (by omega) (by omega) rfl
        have hdiff : (spiralPt (spiralIdx (k - 1) s (j - 1))).1 - (hexPt k s j).1 = -(hexDir (s + 1)).1 ∧
            (spiralPt (spiralIdx (k - 1) s (j - 1))).2 - (hexPt k s j).2 = -(hexDir (s + 1)).2 := by
          rw [hp]
          have h1 : ((k - 1 - (j - 1) : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) := by omega
          have h2 : ((k - j : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) := by omega
          have h3' : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
          dsimp only [hexPt]
          rw [h1, h2, h3']
          interval_cases s <;> constructor <;> simp <;> ring
        refine ⟨spiralIdx (k - 1) s (j - 1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, hdiff⟩
        rw [hptm]; exact hexAdj_of_diff_dir (Or.inl hdiff)
      · clear hN1 hN2_lt hN2_eq
        have hj_eq : j = 1 := by omega
        subst hj_eq
        obtain ⟨s', hs'_eq⟩ : ∃ s', s' = if s = 0 then 5 else s - 1 := ⟨_, rfl⟩
        have hs' : s' < 6 := by rw [hs'_eq]; split_ifs <;> omega
        have hk1_le : 1 ≤ k - 1 := by omega
        have hi : spiralIdx (k - 1) s' (k - 1) < m := by
          rw [← hidx]; unfold spiralIdx
          have hmul : s' * (k - 1) ≤ 5 * (k - 1) := Nat.mul_le_mul_right _ (by omega)
          have hlt6 : s' * (k - 1) + (k - 1 - 1) < 6 * (k - 1) := by omega
          omega
        have hp : spiralPt (spiralIdx (k - 1) s' (k - 1)) = hexPt (k - 1) s' (k - 1) :=
          spiralPt_eq_hexPt hk1_le hs' hk1_le (le_refl _) rfl
        have hdiff : (spiralPt (spiralIdx (k - 1) s' (k - 1))).1 - (hexPt k s 1).1 = -(hexDir (s + 1)).1 ∧
            (spiralPt (spiralIdx (k - 1) s' (k - 1))).2 - (hexPt k s 1).2 = -(hexDir (s + 1)).2 := by
          rw [hp, hs'_eq]
          have hk' : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          dsimp only [hexPt]
          rw [Nat.sub_self, Nat.cast_zero, Nat.cast_one, hk']
          interval_cases s <;> constructor <;> simp
        refine ⟨spiralIdx (k - 1) s' (k - 1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, hdiff⟩
        rw [hptm]; exact hexAdj_of_diff_dir (Or.inl hdiff)
    -- Neighbor 4 (s = 5 ∧ j = k): offset hexDir 2
    have hN4 : s = 5 → j = k →
        ∃ i₄ ∈ S, (spiralPt i₄).1 - (hexPt k s j).1 = (hexDir 2).1 ∧
                  (spiralPt i₄).2 - (hexPt k s j).2 = (hexDir 2).2 := by
      intro hs5 hjk_eq
      subst hs5
      subst j
      have hi : spiralIdx k 0 1 < m := by
        rw [← hidx]; unfold spiralIdx
        have : 0 < 5 * k := by omega
        omega
      have hp : spiralPt (spiralIdx k 0 1) = hexPt k 0 1 :=
        spiralPt_eq_hexPt hk (by omega) (le_refl 1) hk rfl
      have hdiff : (spiralPt (spiralIdx k 0 1)).1 - (hexPt k 5 k).1 = (hexDir 2).1 ∧
          (spiralPt (spiralIdx k 0 1)).2 - (hexPt k 5 k).2 = (hexDir 2).2 := by
        rw [hp]
        have hk' : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        dsimp only [hexPt]
        rw [Nat.sub_self, Nat.cast_zero, Nat.cast_one, hk']
        constructor <;> simp
      refine ⟨spiralIdx k 0 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, hdiff⟩
      rw [hptm]; exact hexAdj_of_diff_dir (Or.inr hdiff)
    split_ifs with hcase1 hcase2
    · rcases hN2_eq (by omega) with ⟨i₂, hi₂, _⟩
      exact Finset.one_le_card.mpr ⟨i₂, hi₂⟩
    · rcases hcase2 with ⟨hs0, hj1_eq⟩ | ⟨hs5, hjk_eq⟩
      · have hlt : j < k := by omega
        rcases hN2_lt hlt with ⟨i₂, hi₂, ho₂⟩
        rcases hN3 hlt with ⟨i₃, hi₃, ho₃⟩
        have hne : i₂ ≠ i₃ := by
          intro h; subst h
          have : hexDir s = hexDir (s + 1) := Prod.ext (by linarith) (by linarith)
          subst hs0; simp at this
        have hsub : ({i₂, i₃} : Finset ℕ) ⊆ S := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        calc 2 = ({i₂, i₃} : Finset ℕ).card := (Finset.card_pair hne).symm
          _ ≤ S.card := Finset.card_le_card hsub
      · have hnot01 : ¬(s = 0 ∧ j = 1) := by omega
        rcases hN1 hnot01 with ⟨i₁, hi₁, ho₁⟩
        rcases hN2_eq hjk_eq with ⟨i₂, hi₂, ho₂⟩
        have hne : i₁ ≠ i₂ := by
          intro h; subst h
          have : hexDir (s + 2) = hexDir (s + 1) := Prod.ext (by linarith) (by linarith)
          interval_cases s <;> simp at this
        have hsub : ({i₁, i₂} : Finset ℕ) ⊆ S := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        calc 2 = ({i₁, i₂} : Finset ℕ).card := (Finset.card_pair hne).symm
          _ ≤ S.card := Finset.card_le_card hsub
    · by_cases hjk_eq : j = k
      · have hs5 : s = 5 := by omega
        have hnot01 : ¬(s = 0 ∧ j = 1) := by omega
        rcases hN1 hnot01 with ⟨i₁, hi₁, ho₁⟩
        rcases hN2_eq hjk_eq with ⟨i₂, hi₂, ho₂⟩
        rcases hN4 hs5 hjk_eq with ⟨i₄, hi₄, ho₄⟩
        have h12 : i₁ ≠ i₂ := by
          intro h; subst h; subst hs5
          have : -(hexDir 7).1 = -(hexDir 6).1 ∧ -(hexDir 7).2 = -(hexDir 6).2 :=
            ⟨by linarith, by linarith⟩
          simp at this
        have h14 : i₁ ≠ i₄ := by
          intro h; subst h; subst hs5
          have : -(hexDir 7).1 = (hexDir 2).1 ∧ -(hexDir 7).2 = (hexDir 2).2 :=
            ⟨by linarith, by linarith⟩
          simp at this
        have h24 : i₂ ≠ i₄ := by
          intro h; subst h; subst hs5
          have : -(hexDir 6).1 = (hexDir 2).1 ∧ -(hexDir 6).2 = (hexDir 2).2 :=
            ⟨by linarith, by linarith⟩
          simp at this
        have hsub : ({i₁, i₂, i₄} : Finset ℕ) ⊆ S := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
        have hc3 : ({i₁, i₂, i₄} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h14]), Finset.card_pair h24]
        exact hc3 ▸ Finset.card_le_card hsub
      · have hlt : j < k := by omega
        have hnot01 : ¬(s = 0 ∧ j = 1) := by omega
        rcases hN1 hnot01 with ⟨i₁, hi₁, ho₁⟩
        rcases hN2_lt hlt with ⟨i₂, hi₂, ho₂⟩
        rcases hN3 hlt with ⟨i₃, hi₃, ho₃⟩
        have h12 : i₁ ≠ i₂ := by
          intro h; subst h
          have : hexDir (s + 2) = hexDir s := Prod.ext (by linarith) (by linarith)
          interval_cases s <;> simp at this
        have h13 : i₁ ≠ i₃ := by
          intro h; subst h
          have : hexDir (s + 2) = hexDir (s + 1) := Prod.ext (by linarith) (by linarith)
          interval_cases s <;> simp at this
        have h23 : i₂ ≠ i₃ := by
          intro h; subst h
          have : hexDir s = hexDir (s + 1) := Prod.ext (by linarith) (by linarith)
          interval_cases s <;> simp at this
        have hsub : ({i₁, i₂, i₃} : Finset ℕ) ⊆ S := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
        have hc3 : ({i₁, i₂, i₃} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        exact hc3 ▸ Finset.card_le_card hsub
  · have hm0 : m = 0 := by omega
    subst hm0
    simp [spiralGain]

lemma spiral_deficit_sum (n : ℕ) (hn : 2 ≤ n) :
    ∀ k s j : ℕ, 1 ≤ k → s < 6 → 1 ≤ j → j ≤ k →
      spiralIdx k s j + 1 = n →
      3 * n - (∑ m ∈ Finset.range n, spiralGain m) =
        if j < k ∨ s = 5 then 6 * k - 2 + s else 6 * k - 1 + s := by
  intro k s j hk hs hj1 hjk hidx
  have hmain : ∀ m : ℕ, 1 ≤ m → ∀ k' s' j' : ℕ, 1 ≤ k' → s' < 6 → 1 ≤ j' → j' ≤ k' →
      spiralIdx k' s' j' = m →
      (∑ i ∈ Finset.range (m + 1), spiralGain i) +
        (if j' < k' ∨ s' = 5 then 6 * k' - 2 + s' else 6 * k' - 1 + s') = 3 * (m + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro k' s' j' hk' hs' hj1' hjk' hidx'
      have hcoords : k' = 1 ∧ s' = 0 ∧ j' = 1 := by
        have := hexPt_injective hs' hj1' hjk' (show 0 < 6 by omega) (le_refl 1) (le_refl 1)
        rw [← spiralPt_eq_hexPt hk' hs' hj1' hjk' hidx',
            ← spiralPt_eq_hexPt (le_refl 1) (show 0 < 6 by omega) (le_refl 1) (le_refl 1)
              (show spiralIdx 1 0 1 = 1 by rfl)] at this
        exact this rfl
      rcases hcoords with ⟨rfl, rfl, rfl⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      have hg0 : spiralGain 0 = 0 := by simp [spiralGain]
      have hg1 : spiralGain 1 = 1 := by
        rw [spiralGain_eq (le_refl 1) (by omega) (le_refl 1) (le_refl 1) (by rfl)]
        simp
      rw [hg0, hg1]
      norm_num
    | succ m hm ih =>
      intro k' s' j' hk' hs' hj1' hjk' hidx'
      rw [Finset.sum_range_succ, spiralGain_eq hk' hs' hj1' hjk' hidx']
      by_cases hj : 1 < j'
      · have hprev : spiralIdx k' s' (j' - 1) = m := by
          unfold spiralIdx at hidx' ⊢; omega
        have hih := ih k' s' (j' - 1) hk' hs' (by omega) (by omega) hprev
        split_ifs at hih ⊢ <;> omega
      · have hj_eq : j' = 1 := by omega
        subst hj_eq
        by_cases hs0 : s' = 0
        · subst hs0
          have hk2 : 2 ≤ k' := by
            by_contra hlt
            have hk1 : k' = 1 := by omega
            subst hk1
            unfold spiralIdx at hidx'
            omega
          have hprev : spiralIdx (k' - 1) 5 (k' - 1) = m := by
            unfold spiralIdx at hidx' ⊢
            have h3 : 3 * (k' - 1) * (k' - 1 - 1) + 6 * (k' - 1) = 3 * k' * (k' - 1) := by
              cases k' with
              | zero => omega
              | succ a1 =>
                cases a1 with
                | zero => omega
                | succ t => simp; ring
            omega
          have hih := ih (k' - 1) 5 (k' - 1) (by omega) (by omega) (by omega) (le_refl _) hprev
          split_ifs at hih ⊢ <;> omega
        · have hprev : spiralIdx k' (s' - 1) k' = m := by
            unfold spiralIdx at hidx' ⊢
            have : (s' - 1) * k' + k' = s' * k' := by
              cases s' with | zero => omega | succ t => simp [add_mul]
            omega
          have hih := ih k' (s' - 1) k' hk' (by omega) hk' (le_refl _) hprev
          split_ifs at hih ⊢ <;> omega
  have h := hmain (n - 1) (by omega) k s j hk hs hj1 hjk (by omega)
  rw [show n - 1 + 1 = n by omega] at h
  omega

lemma contacts_two_lower (n : ℕ) (hn : 2 ≤ n) :
    ⌊3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3)⌋₊ ≤ contacts 2 n := by
  classical
  let A := (Finset.range n).image (fun m => triEmbed (spiralPt m))
  have hinj : Function.Injective (fun m => triEmbed (spiralPt m)) :=
    triEmbed_injective.comp spiralPt_injective
  have hAcard : A.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    exact triEmbed_dist_ge_one (fun h => hxy (congrArg triEmbed h))
  have hpairs : 2 * (∑ m ∈ Finset.range n, spiralGain m) ≤ (unitPairs A).card := by
    let P_lt := ((Finset.range n) ×ˢ (Finset.range n)).filter
      (fun p => p.1 < p.2 ∧ dist (triEmbed (spiralPt p.1)) (triEmbed (spiralPt p.2)) = 1)
    let P_gt := ((Finset.range n) ×ˢ (Finset.range n)).filter
      (fun p => p.2 < p.1 ∧ dist (triEmbed (spiralPt p.1)) (triEmbed (spiralPt p.2)) = 1)
    have hdisj : Disjoint P_lt P_gt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [P_lt, P_gt, Finset.mem_filter] at hp1 hp2
      omega
    have hcard_eq : P_lt.card = P_gt.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [P_lt, P_gt, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, by rw [dist_comm]; exact hp.2.2⟩
      · intro a _ b _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp
        simp only [P_gt, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2.1, by rw [dist_comm]; exact hp.2.2⟩, rfl⟩
    have hlt_ge : ∑ m ∈ Finset.range n, spiralGain m ≤ P_lt.card := by
      have hdecomp : P_lt = (Finset.range n).biUnion (fun m =>
          ((Finset.range m).filter (fun i =>
            dist (triEmbed (spiralPt i)) (triEmbed (spiralPt m)) = 1)).image (fun i => (i, m))) := by
        ext ⟨i, m⟩
        simp only [P_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, hm⟩, him, hd⟩
          exact ⟨m, hm, i, ⟨him, hd⟩, rfl, rfl⟩
        · rintro ⟨m', hm', i', ⟨hi'm, hd⟩, rfl, rfl⟩
          exact ⟨⟨by omega, hm'⟩, hi'm, hd⟩
      rw [hdecomp, Finset.card_biUnion]
      · refine Finset.sum_le_sum fun m _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
        exact spiral_prior_neighbors m
      · intro m₁ _ m₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
    have hmap : (P_lt ∪ P_gt).card ≤ (unitPairs A).card := by
      refine Finset.card_le_card_of_injOn (fun p =>
        (triEmbed (spiralPt p.1), triEmbed (spiralPt p.2))) ?_ ?_
      · intro p hp
        rcases Finset.mem_union.mp hp with hp | hp <;>
        · simp only [P_lt, P_gt, Finset.mem_filter, Finset.mem_product] at hp
          exact mem_unitPairs.mpr ⟨Finset.mem_image_of_mem _ hp.1.1,
            Finset.mem_image_of_mem _ hp.1.2, hp.2.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (hinj (Prod.mk.inj h).1) (hinj (Prod.mk.inj h).2)
    calc 2 * (∑ m ∈ Finset.range n, spiralGain m)
        ≤ P_lt.card + P_gt.card := by omega
      _ = (P_lt ∪ P_gt).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (unitPairs A).card := hmap
  have hle_c : ∑ m ∈ Finset.range n, spiralGain m ≤ contacts 2 n :=
    le_contacts_of_witness A hAcard hAsep hpairs
  rcases exists_spiral_coords (n - 1) (by omega) with ⟨k, s, j, hk, hs, hj1, hjk, hidx⟩
  have hidx' : spiralIdx k s j + 1 = n := by omega
  have hdef := spiral_deficit_sum n hn k s j hk hs hj1 hjk hidx'
  set E := ∑ m ∈ Finset.range n, spiralGain m
  set D := if j < k ∨ s = 5 then 6 * k - 2 + s else 6 * k - 1 + s
  have hE_le : E ≤ 3 * n := by
    have h1 : ∀ m, spiralGain m ≤ 3 := by
      intro m
      by_cases hm : 1 ≤ m
      · simp only [spiralGain, hm, ↓reduceDIte]
        split_ifs <;> omega
      · simp [spiralGain, hm]
    calc E ≤ ∑ _m ∈ Finset.range n, 3 := Finset.sum_le_sum (fun m _ => h1 m)
      _ = 3 * n := by simp [mul_comm]
  have hDE : E + D = 3 * n := by omega
  have hD1 : 1 ≤ D := by
    simp only [D]; split_ifs <;> omega
  have hn_eq : n = 3 * k * (k - 1) + 1 + s * k + j := by
    unfold spiralIdx at hidx'
    omega
  have hsq_lt : ((D - 1 : ℕ) : ℝ) ^ 2 < 12 * (n : ℝ) - 3 := by
    have hnat_lt : (D - 1) ^ 2 + 3 < 12 * n := by
      rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
      have h12n : 12 * n = 36 * (1 + t) * t + 12 + 12 * s * (1 + t) + 12 * j := by
        have hsub : 1 + t - 1 = t := Nat.add_sub_cancel_left 1 t
        rw [hsub] at hn_eq
        nlinarith
      simp only [D]
      split_ifs with hc
      · have hD' : 6 * (1 + t) - 2 + s - 1 = 6 * t + 3 + s := by omega
        rw [hD']
        nlinarith
      · have hjk_eq : j = 1 + t := by omega
        have hs4 : s ≤ 4 := by omega
        have hD' : 6 * (1 + t) - 1 + s - 1 = 6 * t + 4 + s := by omega
        rw [hD']
        nlinarith
    have hreal : (((D - 1) ^ 2 + 3 : ℕ) : ℝ) < ((12 * n : ℕ) : ℝ) := by exact_mod_cast hnat_lt
    push_cast at hreal
    linarith
  have hlt_sqrt : ((D - 1 : ℕ) : ℝ) < Real.sqrt (12 * (n : ℝ) - 3) := by
    rw [Real.lt_sqrt (Nat.cast_nonneg _)]
    exact hsq_lt
  have hfloor : ⌊3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3)⌋₊ ≤ E := by
    by_cases hx : 0 ≤ 3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3)
    · apply Nat.le_of_lt_succ
      rw [Nat.floor_lt hx]
      have hDcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
        rw [Nat.cast_sub hD1, Nat.cast_one]
      have hDE' : (E : ℝ) + (D : ℝ) = 3 * (n : ℝ) := by exact_mod_cast hDE
      push_cast
      linarith
    · rw [Nat.floor_of_nonpos (le_of_not_ge hx)]
      exact Nat.zero_le E
  exact hfloor.trans hle_c

end Erdos1084

namespace Harborth

/-! ### 4.1: 2D Complex Geometry, Barycentric Coordinates, and CCW Angles -/

def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

lemma cross_self (u : ℂ) : cross u u = 0 := by unfold cross; ring
lemma cross_anticomm (u v : ℂ) : cross u v = -cross v u := by unfold cross; ring
lemma cross_add_left (u₁ u₂ v : ℂ) : cross (u₁ + u₂) v = cross u₁ v + cross u₂ v := by
  unfold cross; simp; ring
lemma cross_add_right (u v₁ v₂ : ℂ) : cross u (v₁ + v₂) = cross u v₁ + cross u v₂ := by
  unfold cross; simp; ring
lemma cross_sub_left (u₁ u₂ v : ℂ) : cross (u₁ - u₂) v = cross u₁ v - cross u₂ v := by
  unfold cross; simp; ring
lemma cross_sub_right (u v₁ v₂ : ℂ) : cross u (v₁ - v₂) = cross u v₁ - cross u v₂ := by
  unfold cross; simp; ring
lemma cross_smul_left (t : ℝ) (u v : ℂ) : cross ((t : ℂ) * u) v = t * cross u v := by
  unfold cross; simp; ring
lemma cross_smul_right (t : ℝ) (u v : ℂ) : cross u ((t : ℂ) * v) = t * cross u v := by
  unfold cross; simp; ring
lemma cross_neg_left (u v : ℂ) : cross (-u) v = -cross u v := by unfold cross; simp; ring
lemma cross_neg_right (u v : ℂ) : cross u (-v) = -cross u v := by unfold cross; simp; ring

lemma cross_cycle (a b c : ℂ) :
    cross (b - a) (c - a) = cross (c - b) (a - b) ∧
    cross (b - a) (c - a) = cross (a - c) (b - c) := by
  unfold cross; simp; constructor <;> ring

lemma div_im_eq_cross (u v : ℂ) : (v / u).im = cross u v / Complex.normSq u := by
  rw [Complex.div_im]
  unfold cross
  ring

lemma div_re_eq_dot (u v : ℂ) : (v / u).re = dot u v / Complex.normSq u := by
  rw [Complex.div_re]
  unfold dot
  ring

lemma normSq_sub_eq_dot (u v : ℂ) :
    Complex.normSq (u - v) = Complex.normSq u + Complex.normSq v - 2 * dot u v := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, dot]
  ring

lemma norm_sq_eq_normSq (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z := by
  rw [Complex.sq_norm]

def openSeg (a b : ℂ) : Set ℂ :=
  {p | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b}

lemma openSeg_symm (a b : ℂ) : openSeg a b = openSeg b a := by
  ext p
  simp only [openSeg, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨t, ht0, ht1, rfl⟩
  · refine ⟨1 - t, by linarith, by linarith, ?_⟩
    push_cast; ring
  · refine ⟨1 - t, by linarith, by linarith, ?_⟩
    push_cast; ring

lemma openSeg_subset_openSeg {a b p : ℂ} (hp : p ∈ openSeg a b) :
    openSeg p b ⊆ openSeg a b := by
  rcases hp with ⟨t, ht0, ht1, rfl⟩
  rintro q ⟨s, hs0, hs1, rfl⟩
  refine ⟨t + s * (1 - t), by nlinarith, by nlinarith, ?_⟩
  push_cast; ring

lemma openSeg_subset_openSeg_left {a b p : ℂ} (hp : p ∈ openSeg a b) :
    openSeg a p ⊆ openSeg a b := by
  rw [openSeg_symm a p, openSeg_symm a b]
  rw [openSeg_symm] at hp
  exact openSeg_subset_openSeg hp

lemma cross_eq_zero_of_mem_openSeg {a b p : ℂ} (hp : p ∈ openSeg a b) :
    cross (b - a) (p - a) = 0 := by
  rcases hp with ⟨t, _, _, rfl⟩
  have h : ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b - a = (t : ℂ) * (b - a) := by push_cast; ring
  rw [h, cross_smul_right, cross_self, mul_zero]

lemma not_mem_openSeg_self_left (a b : ℂ) (hne : a ≠ b) : a ∉ openSeg a b := by
  rintro ⟨t, ht0, _, heq⟩
  have h1 : (t : ℂ) * (b - a) = 0 := by
    have : ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b - a = (t : ℂ) * (b - a) := by push_cast; ring
    rw [← this, ← heq, sub_self]
  rcases mul_eq_zero.mp h1 with ht | hba
  · exact ht0.ne' (by exact_mod_cast ht)
  · exact hne (sub_eq_zero.mp hba).symm

lemma not_mem_openSeg_self_right (a b : ℂ) (hne : a ≠ b) : b ∉ openSeg a b := by
  rw [openSeg_symm]
  exact not_mem_openSeg_self_left b a hne.symm

def closedTri (a b c : ℂ) : Set ℂ :=
  {p | ∃ la lb lc : ℝ, 0 ≤ la ∧ 0 ≤ lb ∧ 0 ≤ lc ∧ la + lb + lc = 1 ∧
       p = (la : ℂ) * a + (lb : ℂ) * b + (lc : ℂ) * c}

def openTri (a b c : ℂ) : Set ℂ :=
  {p | ∃ la lb lc : ℝ, 0 < la ∧ 0 < lb ∧ 0 < lc ∧ la + lb + lc = 1 ∧
       p = (la : ℂ) * a + (lb : ℂ) * b + (lc : ℂ) * c}

noncomputable def baryA (a b c p : ℂ) : ℝ := cross (c - b) (p - b) / cross (b - a) (c - a)
noncomputable def baryB (a b c p : ℂ) : ℝ := cross (a - c) (p - c) / cross (b - a) (c - a)
noncomputable def baryC (a b c p : ℂ) : ℝ := cross (b - a) (p - a) / cross (b - a) (c - a)

lemma bary_sum {a b c : ℂ} (h : cross (b - a) (c - a) ≠ 0) (p : ℂ) :
    baryA a b c p + baryB a b c p + baryC a b c p = 1 := by
  unfold baryA baryB baryC
  rw [← add_div, ← add_div, div_eq_one_iff_eq h]
  unfold cross
  simp
  ring

lemma bary_comb {a b c : ℂ} (h : cross (b - a) (c - a) ≠ 0) (p : ℂ) :
    (baryA a b c p : ℂ) * a + (baryB a b c p : ℂ) * b + (baryC a b c p : ℂ) * c = p := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, baryA, baryB, baryC]
    field_simp [h]
    unfold cross
    simp
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, baryA, baryB, baryC]
    field_simp [h]
    unfold cross
    simp
    ring

lemma bary_unique {a b c p : ℂ} (h : cross (b - a) (c - a) ≠ 0) {la lb lc : ℝ}
    (hsum : la + lb + lc = 1) (hp : p = (la : ℂ) * a + (lb : ℂ) * b + (lc : ℂ) * c) :
    la = baryA a b c p ∧ lb = baryB a b c p ∧ lc = baryC a b c p := by
  have hcomb := bary_comb h p
  have hpA : p - b = (la : ℂ) * (a - b) + (lc : ℂ) * (c - b) := by
    rw [hp]
    have : (1 : ℂ) = (la : ℂ) + (lb : ℂ) + (lc : ℂ) := by exact_mod_cast hsum.symm
    calc (la : ℂ) * a + (lb : ℂ) * b + (lc : ℂ) * c - b
        = (la : ℂ) * a + (lb : ℂ) * b + (lc : ℂ) * c - ((la : ℂ) + (lb : ℂ) + (lc : ℂ)) * b := by
          rw [← this, one_mul]
      _ = (la : ℂ) * (a - b) + (lc : ℂ) * (c - b) := by ring
  have hpB : p - c = (la : ℂ) * (a - c) + (lb : ℂ) * (b - c) := by
    rw [hp]
    have : (1 : ℂ) = (la : ℂ) + (lb : ℂ) + (lc : ℂ) := by exact_mod_cast hsum.symm
    calc (la : ℂ) * a + (lb : ℂ) * b + (lc : ℂ) * c - c
        = (la : ℂ) * a + (lb : ℂ) * b + (lc : ℂ) * c - ((la : ℂ) + (lb : ℂ) + (lc : ℂ)) * c := by
          rw [← this, one_mul]
      _ = (la : ℂ) * (a - c) + (lb : ℂ) * (b - c) := by ring
  have hpC : p - a = (lb : ℂ) * (b - a) + (lc : ℂ) * (c - a) := by
    rw [hp]
    have : (1 : ℂ) = (la : ℂ) + (lb : ℂ) + (lc : ℂ) := by exact_mod_cast hsum.symm
    calc (la : ℂ) * a + (lb : ℂ) * b + (lc : ℂ) * c - a
        = (la : ℂ) * a + (lb : ℂ) * b + (lc : ℂ) * c - ((la : ℂ) + (lb : ℂ) + (lc : ℂ)) * a := by
          rw [← this, one_mul]
      _ = (lb : ℂ) * (b - a) + (lc : ℂ) * (c - a) := by ring
  have hcyc := cross_cycle a b c
  refine ⟨?_, ?_, ?_⟩
  · unfold baryA
    rw [hpA, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, add_zero,
      ← hcyc.1, mul_div_cancel_right₀ _ h]
  · unfold baryB
    rw [hpB, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, zero_add,
      ← hcyc.2, mul_div_cancel_right₀ _ h]
  · unfold baryC
    rw [hpC, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, zero_add,
      mul_div_cancel_right₀ _ h]

lemma mem_closedTri_iff {a b c p : ℂ} (h : cross (b - a) (c - a) ≠ 0) :
    p ∈ closedTri a b c ↔ 0 ≤ baryA a b c p ∧ 0 ≤ baryB a b c p ∧ 0 ≤ baryC a b c p := by
  constructor
  · rintro ⟨la, lb, lc, hla, hlb, hlc, hsum, hp⟩
    rcases bary_unique h hsum hp with ⟨rfl, rfl, rfl⟩
    exact ⟨hla, hlb, hlc⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨baryA a b c p, baryB a b c p, baryC a b c p, ha, hb, hc, bary_sum h p, (bary_comb h p).symm⟩

lemma mem_openTri_iff {a b c p : ℂ} (h : cross (b - a) (c - a) ≠ 0) :
    p ∈ openTri a b c ↔ 0 < baryA a b c p ∧ 0 < baryB a b c p ∧ 0 < baryC a b c p := by
  constructor
  · rintro ⟨la, lb, lc, hla, hlb, hlc, hsum, hp⟩
    rcases bary_unique h hsum hp with ⟨rfl, rfl, rfl⟩
    exact ⟨hla, hlb, hlc⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨baryA a b c p, baryB a b c p, baryC a b c p, ha, hb, hc, bary_sum h p, (bary_comb h p).symm⟩

lemma bary_affine {a b c p q : ℂ} (t : ℝ) :
    baryA a b c (((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q) = (1 - t) * baryA a b c p + t * baryA a b c q ∧
    baryB a b c (((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q) = (1 - t) * baryB a b c p + t * baryB a b c q ∧
    baryC a b c (((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q) = (1 - t) * baryC a b c p + t * baryC a b c q := by
  have hlin : ∀ (u v : ℂ),
      cross u (((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q - v) =
        (1 - t) * cross u (p - v) + t * cross u (q - v) := by
    intro u v
    have h1 : ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q - v =
        ((1 - t : ℝ) : ℂ) * (p - v) + (t : ℂ) * (q - v) := by push_cast; ring
    rw [h1, cross_add_right, cross_smul_right, cross_smul_right]
  unfold baryA baryB baryC
  refine ⟨?_, ?_, ?_⟩ <;> rw [hlin] <;> ring

lemma bary_self {a b c : ℂ} (h : cross (b - a) (c - a) ≠ 0) :
    (baryA a b c a = 1 ∧ baryB a b c a = 0 ∧ baryC a b c a = 0) ∧
    (baryA a b c b = 0 ∧ baryB a b c b = 1 ∧ baryC a b c b = 0) ∧
    (baryA a b c c = 0 ∧ baryB a b c c = 0 ∧ baryC a b c c = 1) := by
  have h1 := bary_unique (p := a) h (la := 1) (lb := 0) (lc := 0) (by ring) (by simp)
  have h2 := bary_unique (p := b) h (la := 0) (lb := 1) (lc := 0) (by ring) (by simp)
  have h3 := bary_unique (p := c) h (la := 0) (lb := 0) (lc := 1) (by ring) (by simp)
  exact ⟨⟨h1.1.symm, h1.2.1.symm, h1.2.2.symm⟩,
         ⟨h2.1.symm, h2.2.1.symm, h2.2.2.symm⟩,
         ⟨h3.1.symm, h3.2.1.symm, h3.2.2.symm⟩⟩

lemma closedTri_perm (a b c : ℂ) :
    closedTri a b c = closedTri b c a ∧ closedTri a b c = closedTri c a b := by
  constructor <;> (ext p; simp only [closedTri, Set.mem_ofPred_eq]; constructor)
  · rintro ⟨la, lb, lc, ha, hb, hc, hsum, rfl⟩
    exact ⟨lb, lc, la, hb, hc, ha, by linarith, by ring⟩
  · rintro ⟨lb, lc, la, hb, hc, ha, hsum, rfl⟩
    exact ⟨la, lb, lc, ha, hb, hc, by linarith, by ring⟩
  · rintro ⟨la, lb, lc, ha, hb, hc, hsum, rfl⟩
    exact ⟨lc, la, lb, hc, ha, hb, by linarith, by ring⟩
  · rintro ⟨lc, la, lb, hc, ha, hb, hsum, rfl⟩
    exact ⟨la, lb, lc, ha, hb, hc, by linarith, by ring⟩

lemma openTri_perm (a b c : ℂ) :
    openTri a b c = openTri b c a ∧ openTri a b c = openTri c a b := by
  constructor <;> (ext p; simp only [openTri, Set.mem_ofPred_eq]; constructor)
  · rintro ⟨la, lb, lc, ha, hb, hc, hsum, rfl⟩
    exact ⟨lb, lc, la, hb, hc, ha, by linarith, by ring⟩
  · rintro ⟨lb, lc, la, hb, hc, ha, hsum, rfl⟩
    exact ⟨la, lb, lc, ha, hb, hc, by linarith, by ring⟩
  · rintro ⟨la, lb, lc, ha, hb, hc, hsum, rfl⟩
    exact ⟨lc, la, lb, hc, ha, hb, by linarith, by ring⟩
  · rintro ⟨lc, la, lb, hc, ha, hb, hsum, rfl⟩
    exact ⟨la, lb, lc, ha, hb, hc, by linarith, by ring⟩

/-! #### CCW angle on ℂ -/

noncomputable def ccwAngle (u v : ℂ) : ℝ :=
  if 0 < Complex.arg (v / u) then Complex.arg (v / u) else Complex.arg (v / u) + 2 * Real.pi

lemma ccwAngle_pos (u v : ℂ) : 0 < ccwAngle u v := by
  unfold ccwAngle
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg (v / u), Real.pi_pos]

lemma ccwAngle_le_two_pi (u v : ℂ) : ccwAngle u v ≤ 2 * Real.pi := by
  unfold ccwAngle
  split_ifs with h
  · linarith [Complex.arg_le_pi (v / u), Real.pi_pos]
  · linarith

lemma ccwAngle_lt_pi_iff {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ccwAngle u v < Real.pi ↔ 0 < cross u v := by
  have hnsq : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
  have hne : v / u ≠ 0 := div_ne_zero hv hu
  unfold ccwAngle
  split_ifs with hpos
  · constructor
    · intro hlt
      have hne_pi : (v / u).arg ≠ Real.pi := hlt.ne
      have him_nonneg : 0 ≤ (v / u).im := Complex.arg_nonneg_iff.mp (le_of_lt hpos)
      have him_ne : (v / u).im ≠ 0 := by
        intro him0
        rcases lt_or_gt_of_ne (show (v / u).re ≠ 0 by
          intro hre0; exact hne (Complex.ext hre0 him0)) with hre | hre
        · exact hne_pi (Complex.arg_eq_pi_iff.mpr ⟨hre, him0⟩)
        · have := Complex.arg_eq_zero_iff.mpr ⟨le_of_lt hre, him0⟩
          linarith
      have him_pos : 0 < (v / u).im := lt_of_le_of_ne him_nonneg him_ne.symm
      rw [div_im_eq_cross] at him_pos
      exact (div_pos_iff_of_pos_right hnsq).mp him_pos
    · intro hcross
      have him_pos : 0 < (v / u).im := by rw [div_im_eq_cross]; exact div_pos hcross hnsq
      have hne_pi : (v / u).arg ≠ Real.pi := by
        intro hpi
        have := (Complex.arg_eq_pi_iff.mp hpi).2
        linarith
      exact lt_of_le_of_ne (Complex.arg_le_pi _) hne_pi
  · constructor
    · intro hlt
      linarith [Complex.neg_pi_lt_arg (v / u)]
    · intro hcross
      have him_pos : 0 < (v / u).im := by rw [div_im_eq_cross]; exact div_pos hcross hnsq
      have hnonneg : 0 ≤ (v / u).arg := Complex.arg_nonneg_iff.mpr (le_of_lt him_pos)
      have hne0 : (v / u).arg ≠ 0 := by
        intro h0
        have := (Complex.arg_eq_zero_iff.mp h0).2
        linarith
      exact absurd (lt_of_le_of_ne hnonneg hne0.symm) hpos

lemma ccwAngle_eq_two_pi_iff {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ccwAngle u v = 2 * Real.pi ↔ cross u v = 0 ∧ 0 < dot u v := by
  have hnsq : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
  have hne : v / u ≠ 0 := div_ne_zero hv hu
  unfold ccwAngle
  split_ifs with hpos
  · constructor
    · intro h
      linarith [Complex.arg_le_pi (v / u), Real.pi_pos]
    · rintro ⟨hc, hd⟩
      have him : (v / u).im = 0 := by rw [div_im_eq_cross, hc, zero_div]
      have hre : 0 < (v / u).re := by rw [div_re_eq_dot]; exact div_pos hd hnsq
      have := Complex.arg_eq_zero_iff.mpr ⟨le_of_lt hre, him⟩
      linarith
  · constructor
    · intro h
      have h0 : (v / u).arg = 0 := by linarith
      obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.mp h0
      have hc : cross u v = 0 := by
        rw [div_im_eq_cross] at him
        exact (div_eq_zero_iff.mp him).resolve_right hnsq.ne'
      have hre_pos : 0 < (v / u).re := by
        refine lt_of_le_of_ne hre (fun h0' => hne (Complex.ext h0'.symm him))
      rw [div_re_eq_dot] at hre_pos
      exact ⟨hc, (div_pos_iff_of_pos_right hnsq).mp hre_pos⟩
    · rintro ⟨hc, hd⟩
      have him : (v / u).im = 0 := by rw [div_im_eq_cross, hc, zero_div]
      have hre : 0 ≤ (v / u).re := by rw [div_re_eq_dot]; exact le_of_lt (div_pos hd hnsq)
      rw [Complex.arg_eq_zero_iff.mpr ⟨hre, him⟩, zero_add]

lemma exp_ccwAngle_mul_I {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Complex.exp ((ccwAngle u v : ℂ) * Complex.I) = (v / (‖v‖ : ℂ)) / (u / (‖u‖ : ℂ)) := by
  have hnorm_div : (‖v / u‖ : ℂ) * Complex.exp (((v / u).arg : ℂ) * Complex.I) = v / u :=
    Complex.norm_mul_exp_arg_mul_I (v / u)
  have hexp_eq : Complex.exp ((ccwAngle u v : ℂ) * Complex.I) =
      Complex.exp (((v / u).arg : ℂ) * Complex.I) := by
    unfold ccwAngle
    split_ifs
    · rfl
    · push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp_eq]
  have hu' : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hu
  have hv' : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  have hvu' : (‖v / u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (div_ne_zero hv hu)
  have h1 : Complex.exp (((v / u).arg : ℂ) * Complex.I) = (v / u) / (‖v / u‖ : ℂ) := by
    rw [eq_div_iff hvu', mul_comm]; exact hnorm_div
  rw [h1, norm_div, Complex.ofReal_div]
  field_simp [hu, hv, hu', hv']

lemma exp_real_mul_I_eq_one_iff (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = 1 ↔ ∃ k : ℤ, x = (k : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hI := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at hI
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast; ring

lemma ccwAngle_of_arg_lt {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h : u.arg < v.arg) :
    ccwAngle u v = v.arg - u.arg := by
  have hexp1 := exp_ccwAngle_mul_I hu hv
  have hu_e : u / (‖u‖ : ℂ) = Complex.exp ((u.arg : ℂ) * Complex.I) := by
    have hu' : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hu
    rw [div_eq_iff hu', mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I u).symm
  have hv_e : v / (‖v‖ : ℂ) = Complex.exp ((v.arg : ℂ) * Complex.I) := by
    have hv' : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
    rw [div_eq_iff hv', mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I v).symm
  rw [hu_e, hv_e, ← Complex.exp_sub] at hexp1
  have hdiv : Complex.exp (((ccwAngle u v - (v.arg - u.arg) : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    rw [sub_mul, Complex.exp_sub, hexp1]
    have : ((v.arg : ℂ) - (u.arg : ℂ)) * Complex.I = (v.arg : ℂ) * Complex.I - (u.arg : ℂ) * Complex.I := by ring
    rw [this, div_self (Complex.exp_ne_zero _)]
  rcases (exp_real_mul_I_eq_one_iff _).mp hdiv with ⟨k, hreal⟩
  have hdiff_pos : 0 < v.arg - u.arg := by linarith
  have hdiff_lt : v.arg - u.arg < 2 * Real.pi := by
    linarith [Complex.neg_pi_lt_arg u, Complex.arg_le_pi v]
  have hccw_pos := ccwAngle_pos u v
  have hccw_le := ccwAngle_le_two_pi u v
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have hk_gt' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_lt' : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  subst hk0
  simp at hreal
  linarith

lemma ccwAngle_of_arg_gt {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h : v.arg < u.arg) :
    ccwAngle u v = v.arg - u.arg + 2 * Real.pi := by
  have hexp1 := exp_ccwAngle_mul_I hu hv
  have hu_e : u / (‖u‖ : ℂ) = Complex.exp ((u.arg : ℂ) * Complex.I) := by
    have hu' : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hu
    rw [div_eq_iff hu', mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I u).symm
  have hv_e : v / (‖v‖ : ℂ) = Complex.exp ((v.arg : ℂ) * Complex.I) := by
    have hv' : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
    rw [div_eq_iff hv', mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I v).symm
  rw [hu_e, hv_e, ← Complex.exp_sub] at hexp1
  have hdiv : Complex.exp (((ccwAngle u v - (v.arg - u.arg + 2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    have h1 : ((ccwAngle u v : ℂ) - ((v.arg : ℂ) - (u.arg : ℂ) + 2 * Real.pi)) * Complex.I =
        ((ccwAngle u v : ℂ) * Complex.I - ((v.arg : ℂ) * Complex.I - (u.arg : ℂ) * Complex.I)) -
        2 * Real.pi * Complex.I := by ring
    rw [h1, Complex.exp_sub, Complex.exp_sub, hexp1, div_self (Complex.exp_ne_zero _),
      Complex.exp_two_pi_mul_I, div_one]
  rcases (exp_real_mul_I_eq_one_iff _).mp hdiv with ⟨k, hreal⟩
  have hdiff_pos : 0 < v.arg - u.arg + 2 * Real.pi := by
    linarith [Complex.neg_pi_lt_arg v, Complex.arg_le_pi u]
  have hdiff_lt : v.arg - u.arg + 2 * Real.pi < 2 * Real.pi := by linarith
  have hccw_pos := ccwAngle_pos u v
  have hccw_le := ccwAngle_le_two_pi u v
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have hk_gt' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_lt' : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  subst hk0
  simp at hreal
  linarith

lemma tri_angle_sum {a b c : ℂ} (h : 0 < cross (b - a) (c - a)) :
    ccwAngle (b - a) (c - a) + ccwAngle (c - b) (a - b) + ccwAngle (a - c) (b - c) = Real.pi := by
  have hcyc := cross_cycle a b c
  have hba : b - a ≠ 0 := by intro heq; rw [heq] at h; simp [cross] at h
  have hca : c - a ≠ 0 := by intro heq; rw [heq] at h; simp [cross] at h
  have hcb : c - b ≠ 0 := by intro heq; rw [hcyc.1, heq] at h; simp [cross] at h
  have hab : a - b ≠ 0 := by intro heq; rw [hcyc.1, heq] at h; simp [cross] at h
  have hac : a - c ≠ 0 := by intro heq; rw [hcyc.2, heq] at h; simp [cross] at h
  have hbc : b - c ≠ 0 := by intro heq; rw [hcyc.2, heq] at h; simp [cross] at h
  have h1 := (ccwAngle_lt_pi_iff hba hca).mpr h
  have h2 := (ccwAngle_lt_pi_iff hcb hab).mpr (hcyc.1 ▸ h)
  have h3 := (ccwAngle_lt_pi_iff hac hbc).mpr (hcyc.2 ▸ h)
  have hp1 := ccwAngle_pos (b - a) (c - a)
  have hp2 := ccwAngle_pos (c - b) (a - b)
  have hp3 := ccwAngle_pos (a - c) (b - c)
  have hexp : Complex.exp (((ccwAngle (b - a) (c - a) + ccwAngle (c - b) (a - b) +
      ccwAngle (a - c) (b - c) - Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    rw [sub_mul, add_mul, add_mul, Complex.exp_sub, Complex.exp_add, Complex.exp_add,
      Complex.exp_pi_mul_I, exp_ccwAngle_mul_I hba hca, exp_ccwAngle_mul_I hcb hab,
      exp_ccwAngle_mul_I hac hbc]
    have hnab : (‖a - b‖ : ℂ) = (‖b - a‖ : ℂ) := by rw [norm_sub_rev]
    have hnbc : (‖b - c‖ : ℂ) = (‖c - b‖ : ℂ) := by rw [norm_sub_rev]
    have hnca : (‖c - a‖ : ℂ) = (‖a - c‖ : ℂ) := by rw [norm_sub_rev]
    have hba' : (‖b - a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hba
    have hcb' : (‖c - b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hcb
    have hac' : (‖a - c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hac
    rw [hnab, hnbc, hnca]
    have hab_neg : a - b = -(b - a) := by ring
    have hbc_neg : b - c = -(c - b) := by ring
    have hca_neg : c - a = -(a - c) := by ring
    rw [hab_neg, hbc_neg, hca_neg]
    field_simp [hba, hcb, hac, hba', hcb', hac']
  rcases (exp_real_mul_I_eq_one_iff _).mp hexp with ⟨k, hreal⟩
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have hk_gt' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_lt' : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  subst hk0
  simp at hreal
  linarith

lemma cos_ccwAngle_eq_dot {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.cos (ccwAngle u v) = dot u v := by
  have hu0 : u ≠ 0 := by intro h; subst h; simp at hu
  have hv0 : v ≠ 0 := by intro h; subst h; simp at hv
  have hexp := exp_ccwAngle_mul_I hu0 hv0
  rw [hu, hv, Complex.ofReal_one, div_one, div_one] at hexp
  have hre := congrArg Complex.re hexp
  rw [Complex.exp_ofReal_mul_I_re, div_re_eq_dot] at hre
  have hnsq : Complex.normSq u = 1 := by rw [← norm_sq_eq_normSq, hu, one_pow]
  rw [hnsq, div_one] at hre
  exact hre

lemma ccwAngle_ge_pi_div_three {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hsep : 1 ≤ ‖u - v‖) :
    Real.pi / 3 ≤ ccwAngle u v := by
  by_cases hlt : ccwAngle u v < Real.pi
  · have hcos : Real.cos (ccwAngle u v) ≤ Real.cos (Real.pi / 3) := by
      rw [cos_ccwAngle_eq_dot hu hv, Real.cos_pi_div_three]
      have hsq : (1 : ℝ) ≤ Complex.normSq (u - v) := by
        rw [← norm_sq_eq_normSq]; nlinarith
      rw [normSq_sub_eq_dot, ← norm_sq_eq_normSq, ← norm_sq_eq_normSq, hu, hv] at hsq
      linarith
    by_contra hlt3
    push Not at hlt3
    have hgt : Real.cos (Real.pi / 3) < Real.cos (ccwAngle u v) :=
      Real.strictAntiOn_cos ⟨le_of_lt (ccwAngle_pos u v), le_of_lt hlt⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt3
    linarith
  · push Not at hlt
    linarith [Real.pi_pos]

/-! ### 4.2: Valid Non-Crossing Graphs & Penny Graph Validity -/

structure ValidGraph (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : Prop where
  sub_verts : ∀ e ∈ E, ∀ x ∈ e, x ∈ V
  no_loops : ∀ e ∈ E, ¬e.IsDiag
  no_vert_on_edge : ∀ a b : ℂ, s(a, b) ∈ E → ∀ c ∈ V, c ∉ openSeg a b
  no_crossing : ∀ a b c d : ℂ, s(a, b) ∈ E → s(c, d) ∈ E → s(a, b) ≠ s(c, d) →
    Disjoint (openSeg a b) (openSeg c d)

noncomputable def unitEdges (V : Finset ℂ) : Finset (Sym2 ℂ) :=
  letI := Classical.propDecidable
  (V.offDiag.filter (fun p => ‖p.1 - p.2‖ = 1)).image (fun p => s(p.1, p.2))

lemma mem_unitEdges {V : Finset ℂ} {a b : ℂ} :
    s(a, b) ∈ unitEdges V ↔ a ∈ V ∧ b ∈ V ∧ ‖a - b‖ = 1 := by
  classical
  unfold unitEdges
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy, _⟩, hd⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hx, hy, hd⟩
    · exact ⟨hy, hx, by rw [norm_sub_rev]; exact hd⟩
  · rintro ⟨ha, hb, hd⟩
    have hne : a ≠ b := by intro h; subst h; simp at hd
    exact ⟨(a, b), ⟨⟨ha, hb, hne⟩, hd⟩, Or.inl ⟨rfl, rfl⟩⟩

lemma unitEdges_card (V : Finset ℂ) :
    letI := Classical.propDecidable
    ((V ×ˢ V).filter (fun p => ‖p.1 - p.2‖ = 1)).card = 2 * (unitEdges V).card := by
  classical
  let s := (V ×ˢ V).filter (fun p => ‖p.1 - p.2‖ = 1)
  have hdec : (letI := Classical.propDecidable; ((V ×ˢ V).filter (fun p => ‖p.1 - p.2‖ = 1)).card) =
      s.card := by congr 1
  rw [hdec]
  have himg : s.image (fun p => s(p.1, p.2)) = unitEdges V := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_unitEdges]
      simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_product, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hd⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨hx, hy, hd⟩
        · exact ⟨hy, hx, by rw [norm_sub_rev]; exact hd⟩
      · rintro ⟨ha, hb, hd⟩
        exact ⟨(a, b), ⟨⟨ha, hb⟩, hd⟩, Or.inl ⟨rfl, rfl⟩⟩
  rw [← himg, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
    (g := fun p => s(p.1, p.2)) (t := s.image (fun p => s(p.1, p.2)))
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  have h2 : ∀ e ∈ s.image (fun p => s(p.1, p.2)),
      (∑ _x ∈ s.filter (fun p => s(p.1, p.2) = e), (1 : ℕ)) = 2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
    have hab' : (a ∈ V ∧ b ∈ V) ∧ ‖a - b‖ = 1 := by simpa [s] using hab
    have hne : a ≠ b := by intro h; subst h; simp at hab'
    have hba : (b, a) ∈ s := by
      simp only [s, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hab'.1.2, hab'.1.1⟩, by rw [norm_sub_rev]; exact hab'.2⟩
    have hfilt : s.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Sym2.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hxy⟩; exact hxy
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hba, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfilt, Finset.sum_pair (fun h => hne (Prod.mk.inj h).1)]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

lemma unitEdges_valid (V : Finset ℂ) (hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 ≤ ‖x - y‖) :
    ValidGraph V (unitEdges V) where
  sub_verts := by
    intro e he x hx
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha, hb, _⟩ := mem_unitEdges.mp he
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  no_loops := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨_, _, hd⟩ := mem_unitEdges.mp he
      rw [Sym2.mk_isDiag_iff]
      intro h; subst h; simp at hd
  no_vert_on_edge := by
    intro a b hab c hc hmem
    obtain ⟨ha, _, hd⟩ := mem_unitEdges.mp hab
    rcases hmem with ⟨t, ht0, ht1, rfl⟩
    have hca : ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b - a = (t : ℂ) * (b - a) := by push_cast; ring
    have hnorm : ‖((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b - a‖ = t := by
      rw [hca, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), norm_sub_rev, hd, mul_one]
    have hne : ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b ≠ a := by
      intro h; rw [h, sub_self, norm_zero] at hnorm; linarith
    have h1 := hsep _ hc a ha hne
    linarith
  no_crossing := by
    intro a b c d hab hcd hne_e
    rw [Set.disjoint_left]
    rintro p ⟨t, ht0, ht1, hp1⟩ ⟨s, hs0, hs1, hp2⟩
    obtain ⟨ha, hb, hdab⟩ := mem_unitEdges.mp hab
    obtain ⟨hc, hd, hdcd⟩ := mem_unitEdges.mp hcd
    have hba : ‖b - a‖ = 1 := by rw [norm_sub_rev]; exact hdab
    have hdc : ‖d - c‖ = 1 := by rw [norm_sub_rev]; exact hdcd
    have hpa : ‖a - p‖ = t := by
      rw [hp1]
      have : a - (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b) = (t : ℂ) * (a - b) := by push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), hdab, mul_one]
    have hpb : ‖b - p‖ = 1 - t := by
      rw [hp1]
      have : b - (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b) = ((1 - t : ℝ) : ℂ) * (b - a) := by push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hba, mul_one]
    have hpc : ‖c - p‖ = s := by
      rw [hp2]
      have : c - (((1 - s : ℝ) : ℂ) * c + (s : ℂ) * d) = (s : ℂ) * (c - d) := by push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs0), hdcd, mul_one]
    have hpd : ‖d - p‖ = 1 - s := by
      rw [hp2]
      have : d - (((1 - s : ℝ) : ℂ) * c + (s : ℂ) * d) = ((1 - s : ℝ) : ℂ) * (d - c) := by push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hdc, mul_one]
    -- Helper: if two unit edges share an endpoint and intersect in open segments, they are equal
    have hshare : ∀ x y z : ℂ, ‖y - x‖ = 1 → ‖z - x‖ = 1 →
        ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
        ((1 - r₁ : ℝ) : ℂ) * x + (r₁ : ℂ) * y = ((1 - r₂ : ℝ) : ℂ) * x + (r₂ : ℂ) * z →
        y = z := by
      intro x y z hxy hxz r₁ r₂ hr₁ hr₂ heq
      have h1 : (r₁ : ℂ) * (y - x) = (r₂ : ℂ) * (z - x) := by
        have := congrArg (fun w => w - x) heq
        push_cast at this
        linear_combination this
      have hn : r₁ = r₂ := by
        have := congrArg norm h1
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hr₁), Real.norm_of_nonneg (le_of_lt hr₂),
          hxy, hxz, mul_one, mul_one] at this
        exact this
      subst hn
      have hr1c : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁.ne'
      have h2 := mul_left_cancel₀ hr1c h1
      linear_combination h2
    by_cases hac : a = c
    · subst hac
      have := hshare a b d hba hdc t s ht0 hs0 (hp1.symm.trans hp2)
      subst this; exact hne_e rfl
    by_cases had : a = d
    · subst had
      have hp2' : p = ((1 - (1 - s) : ℝ) : ℂ) * a + ((1 - s : ℝ) : ℂ) * c := by
        rw [hp2]; push_cast; ring
      have := hshare a b c hba hdcd t (1 - s) ht0 (by linarith) (hp1.symm.trans hp2')
      subst this; exact hne_e (by rw [Sym2.eq_swap])
    by_cases hbc : b = c
    · subst hbc
      have hp1' : p = ((1 - (1 - t) : ℝ) : ℂ) * b + ((1 - t : ℝ) : ℂ) * a := by
        rw [hp1]; push_cast; ring
      have := hshare b a d hdab hdc (1 - t) s (by linarith) hs0 (hp1'.symm.trans hp2)
      subst this; exact hne_e (by rw [Sym2.eq_swap])
    by_cases hbd : b = d
    · subst hbd
      have hp1' : p = ((1 - (1 - t) : ℝ) : ℂ) * b + ((1 - t : ℝ) : ℂ) * a := by
        rw [hp1]; push_cast; ring
      have hp2' : p = ((1 - (1 - s) : ℝ) : ℂ) * b + ((1 - s : ℝ) : ℂ) * c := by
        rw [hp2]; push_cast; ring
      have := hshare b a c hdab hdcd (1 - t) (1 - s) (by linarith) (by linarith) (hp1'.symm.trans hp2')
      subst this; exact hne_e rfl
    -- Disjoint endpoints: parallelogram law!
    have h1ac : 1 ≤ ‖a - c‖ := hsep a ha c hc hac
    have h1bd : 1 ≤ ‖b - d‖ := hsep b hb d hd hbd
    have h1ad : 1 ≤ ‖a - d‖ := hsep a ha d hd had
    have h1bc : 1 ≤ ‖b - c‖ := hsep b hb c hc hbc
    have htri1 : ‖a - c‖ ≤ t + s := by
      calc ‖a - c‖ = ‖(a - p) - (c - p)‖ := by ring_nf
        _ ≤ ‖a - p‖ + ‖c - p‖ := norm_sub_le _ _
        _ = t + s := by rw [hpa, hpc]
    have htri2 : ‖b - d‖ ≤ (1 - t) + (1 - s) := by
      calc ‖b - d‖ = ‖(b - p) - (d - p)‖ := by ring_nf
        _ ≤ ‖b - p‖ + ‖d - p‖ := norm_sub_le _ _
        _ = (1 - t) + (1 - s) := by rw [hpb, hpd]
    have htri3 : ‖a - d‖ ≤ t + (1 - s) := by
      calc ‖a - d‖ = ‖(a - p) - (d - p)‖ := by ring_nf
        _ ≤ ‖a - p‖ + ‖d - p‖ := norm_sub_le _ _
        _ = t + (1 - s) := by rw [hpa, hpd]
    have htri4 : ‖b - c‖ ≤ (1 - t) + s := by
      calc ‖b - c‖ = ‖(b - p) - (c - p)‖ := by ring_nf
        _ ≤ ‖b - p‖ + ‖c - p‖ := norm_sub_le _ _
        _ = (1 - t) + s := by rw [hpb, hpc]
    have ht_half : t = 1 / 2 := by linarith
    have hs_half : s = 1 / 2 := by linarith
    -- Now c - p = -(d - p), so ‖a - c‖^2 + ‖a - d‖^2 = 2‖a - p‖^2 + 2‖c - p‖^2 = 1 < 2!
    have hcd_mid : (c - p) + (d - p) = 0 := by
      rw [hp2, hs_half]; push_cast; ring
    have hpara : ‖a - c‖ ^ 2 + ‖a - d‖ ^ 2 = 2 * ‖a - p‖ ^ 2 + 2 * ‖c - p‖ ^ 2 := by
      have hd_eq : d - p = -(c - p) := eq_neg_of_add_eq_zero_right hcd_mid
      have h1 : a - c = (a - p) - (c - p) := by ring
      have h2 : a - d = (a - p) + (c - p) := by
        calc a - d = (a - p) - (d - p) := by ring
          _ = (a - p) + (c - p) := by rw [hd_eq]; ring
      rw [h1, h2, norm_sq_eq_normSq, norm_sq_eq_normSq, norm_sq_eq_normSq, norm_sq_eq_normSq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      ring
    rw [hpa, hpc, ht_half, hs_half] at hpara
    nlinarith

def IsMaxValid (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : Prop :=
  ValidGraph V E ∧
  ∀ a ∈ V, ∀ b ∈ V, a ≠ b → s(a, b) ∉ E →
    (∃ c ∈ V, c ∈ openSeg a b) ∨
    (∃ c d : ℂ, s(c, d) ∈ E ∧ (openSeg a b ∩ openSeg c d).Nonempty)

lemma exists_max_valid (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (hE : ValidGraph V E) :
    ∃ E' : Finset (Sym2 ℂ), E ⊆ E' ∧ IsMaxValid V E' := by
  classical
  let allPairs : Finset (Sym2 ℂ) := V.offDiag.image (fun p => s(p.1, p.2))
  have hE_sub : E ⊆ allPairs := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∈ V := hE.sub_verts _ he a (Sym2.mem_mk_left a b)
      have hb : b ∈ V := hE.sub_verts _ he b (Sym2.mem_mk_right a b)
      have hne : a ≠ b := by
        have := hE.no_loops _ he
        rwa [Sym2.mk_isDiag_iff] at this
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩, rfl⟩
  let cands := allPairs.powerset.filter (fun F => E ⊆ F ∧ ValidGraph V F)
  have hcands_ne : cands.Nonempty :=
    ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE_sub, subset_rfl, hE⟩⟩
  obtain ⟨E', hE'_mem, hE'_max⟩ := Finset.exists_max_image cands Finset.card hcands_ne
  obtain ⟨_, hEE', hE'_val⟩ := Finset.mem_filter.mp hE'_mem
  refine ⟨E', hEE', hE'_val, ?_⟩
  intro a ha b hb hab hnot
  by_contra hnone
  push Not at hnone
  obtain ⟨hnov, hnoc⟩ := hnone
  let E'' := insert s(a, b) E'
  have hE''_sub : E'' ⊆ allPairs := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
    · exact Finset.mem_powerset.mp (Finset.mem_filter.mp hE'_mem).1 he'
  have hE''_val : ValidGraph V E'' := {
    sub_verts := by
      intro e he x hx
      rcases Finset.mem_insert.mp he with rfl | he'
      · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
      · exact hE'_val.sub_verts e he' x hx
    no_loops := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · rwa [Sym2.mk_isDiag_iff]
      · exact hE'_val.no_loops e he'
    no_vert_on_edge := by
      intro x y hxy c hc
      rcases Finset.mem_insert.mp hxy with heq | hxy'
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnov c hc
        · rw [openSeg_symm]; exact hnov c hc
      · exact hE'_val.no_vert_on_edge x y hxy' c hc
    no_crossing := by
      intro x y z w hxy hzw hne_e
      rcases Finset.mem_insert.mp hxy with h1 | h1 <;>
      rcases Finset.mem_insert.mp hzw with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_e
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Set.disjoint_iff_inter_eq_empty.mpr (hnoc z w h2)
        · rw [openSeg_symm]
          exact Set.disjoint_iff_inter_eq_empty.mpr (hnoc z w h2)
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (Set.disjoint_iff_inter_eq_empty.mpr (hnoc x y h1)).symm
        · rw [openSeg_symm z w]
          exact (Set.disjoint_iff_inter_eq_empty.mpr (hnoc x y h1)).symm
      · exact hE'_val.no_crossing x y z w h1 h2 hne_e
  }
  have hE''_mem : E'' ∈ cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE''_sub, hEE'.trans (Finset.subset_insert _ _), hE''_val⟩
  have hcard_le := hE'_max E'' hE''_mem
  rw [Finset.card_insert_of_notMem hnot] at hcard_le
  omega

/-! ### 4.3: Fundamental Triangulation Lemma -/

lemma openSeg_collinear_eq {a b c d : ℂ} (hab : a ≠ b) (hcd : c ≠ d)
    (hinter : (openSeg a b ∩ openSeg c d).Nonempty)
    (hcol_c : cross (b - a) (c - a) = 0) (hcol_d : cross (b - a) (d - a) = 0)
    (hno_a : a ∉ openSeg c d) (hno_b : b ∉ openSeg c d)
    (hno_c : c ∉ openSeg a b) (hno_d : d ∉ openSeg a b) :
    s(a, b) = s(c, d) := by
  have hba0 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hparam : ∀ z : ℂ, cross (b - a) (z - a) = 0 → ∃ r : ℝ, z - a = (r : ℂ) * (b - a) := by
    intro z hz
    refine ⟨dot (b - a) (z - a) / Complex.normSq (b - a), ?_⟩
    have hnsq : Complex.normSq (b - a) ≠ 0 := (Complex.normSq_pos.mpr hba0).ne'
    unfold cross at hz
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hnsq]
      unfold dot
      simp only [Complex.sub_re, Complex.sub_im, Complex.normSq_apply] at hz ⊢
      linear_combination -(b.im - a.im) * hz
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp [hnsq]
      unfold dot
      simp only [Complex.sub_re, Complex.sub_im, Complex.normSq_apply] at hz ⊢
      linear_combination (b.re - a.re) * hz
  rcases hparam c hcol_c with ⟨rc, hrc⟩
  rcases hparam d hcol_d with ⟨rd, hrd⟩
  have hrc_not : ¬(0 < rc ∧ rc < 1) := by
    rintro ⟨h0, h1⟩
    exact hno_c ⟨rc, h0, h1, by push_cast; linear_combination hrc⟩
  have hrd_not : ¬(0 < rd ∧ rd < 1) := by
    rintro ⟨h0, h1⟩
    exact hno_d ⟨rd, h0, h1, by push_cast; linear_combination hrd⟩
  have hrc_ne_rd : rc ≠ rd := by
    intro h; subst h; exact hcd (by linear_combination hrc - hrd)
  rcases hinter with ⟨p, ⟨t, ht0, ht1, hp1⟩, ⟨s, hs0, hs1, hp2⟩⟩
  have hp_ba : p - a = (t : ℂ) * (b - a) := by rw [hp1]; push_cast; ring
  have hp_ba2 : p - a = (((1 - s) * rc + s * rd : ℝ) : ℂ) * (b - a) := by
    rw [hp2]
    have hc' : c = a + (rc : ℂ) * (b - a) := by linear_combination hrc
    have hd' : d = a + (rd : ℂ) * (b - a) := by linear_combination hrd
    rw [hc', hd']; push_cast; ring
  have ht_eq : t = (1 - s) * rc + s * rd := by
    have h0 : ((t - ((1 - s) * rc + s * rd) : ℝ) : ℂ) * (b - a) = 0 := by
      have heq := hp_ba.symm.trans hp_ba2
      push_cast at heq ⊢
      linear_combination heq
    have := (mul_eq_zero.mp h0).resolve_right hba0
    have : t - ((1 - s) * rc + s * rd) = 0 := by exact_mod_cast this
    linarith
  have hnot_between : ∀ (x : ℝ) (z : ℂ), z - a = (x : ℂ) * (b - a) → z ∉ openSeg c d →
      ¬((rc < x ∧ x < rd) ∨ (rd < x ∧ x < rc)) := by
    intro x z hzx hnot hbet
    apply hnot
    have hc' : c = a + (rc : ℂ) * (b - a) := by linear_combination hrc
    have hd' : d = a + (rd : ℂ) * (b - a) := by linear_combination hrd
    have hkey : ∀ hne : (rd - rc : ℝ) ≠ 0,
        z = ((1 - (x - rc) / (rd - rc) : ℝ) : ℂ) * c + (((x - rc) / (rd - rc) : ℝ) : ℂ) * d := by
      intro hne
      rw [hc', hd']
      have hz : z = a + (x : ℂ) * (b - a) := by linear_combination hzx
      rw [hz]
      have hneC : ((rd : ℂ) - (rc : ℂ)) ≠ 0 := by
        intro h0; apply hne
        have : ((rd - rc : ℝ) : ℂ) = 0 := by push_cast; exact h0
        exact_mod_cast this
      push_cast
      field_simp [hneC]
      ring
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(x - rc) / (rd - rc), div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith), hkey (by linarith)⟩
    · exact ⟨(x - rc) / (rd - rc), div_pos_of_neg_of_neg (by linarith) (by linarith),
        (div_lt_one_of_neg (by linarith)).mpr (by linarith), hkey (by linarith)⟩
  have h0_not := hnot_between 0 a (by simp) hno_a
  have h1_not := hnot_between 1 b (by simp) hno_b
  -- Now rc, rd ∉ (0, 1), 0 and 1 not strictly between rc and rd, and (1-s)*rc + s*rd ∈ (0, 1)!
  have hcases : (rc = 0 ∧ rd = 1) ∨ (rc = 1 ∧ rd = 0) := by
    rcases lt_or_gt_of_ne hrc_ne_rd with hlt | hgt
    · -- rc < t < rd, so rc < 1 and 0 < rd
      have ht_lo : rc < t := by nlinarith
      have ht_hi : t < rd := by nlinarith
      have hrc_le0 : rc ≤ 0 := by
        by_contra h; push Not at h; exact hrc_not ⟨h, by linarith⟩
      have hrd_ge1 : 1 ≤ rd := by
        by_contra h; push Not at h; exact hrd_not ⟨by linarith, h⟩
      have hrc0 : rc = 0 := by
        by_contra h; exact h0_not (Or.inl ⟨lt_of_le_of_ne hrc_le0 h, by linarith⟩)
      have hrd1 : rd = 1 := by
        by_contra h; exact h1_not (Or.inl ⟨by linarith, lt_of_le_of_ne hrd_ge1 (Ne.symm h)⟩)
      exact Or.inl ⟨hrc0, hrd1⟩
    · have ht_lo : rd < t := by nlinarith
      have ht_hi : t < rc := by nlinarith
      have hrd_le0 : rd ≤ 0 := by
        by_contra h; push Not at h; exact hrd_not ⟨h, by linarith⟩
      have hrc_ge1 : 1 ≤ rc := by
        by_contra h; push Not at h; exact hrc_not ⟨by linarith, h⟩
      have hrd0 : rd = 0 := by
        by_contra h; exact h0_not (Or.inr ⟨lt_of_le_of_ne hrd_le0 h, by linarith⟩)
      have hrc1 : rc = 1 := by
        by_contra h; exact h1_not (Or.inr ⟨by linarith, lt_of_le_of_ne hrc_ge1 (Ne.symm h)⟩)
      exact Or.inr ⟨hrc1, hrd0⟩
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hc_eq : c = a := by simp at hrc; exact sub_eq_zero.mp hrc
    have hd_eq : d = b := by simp at hrd; linear_combination hrd
    rw [hc_eq, hd_eq]
  · have hc_eq : c = b := by simp at hrc; linear_combination hrc
    have hd_eq : d = a := by simp at hrd; exact sub_eq_zero.mp hrd
    rw [hc_eq, hd_eq, Sym2.eq_swap]

-- Core barycentric visibility lemma!
-- Given non-collinear (u, q, b) with u, b ∈ V, no V-vertex on (u, q] or [q, b),
-- no E'-edge meeting (u, q), and any E'-edge meeting (q, b) lying on line qb:
-- there exists x ∈ V ∩ (closedTri u q b \ {u}) with s(u, x) ∈ E' (and x ∉ (u, q], x ≠ q).
lemma exists_edge_in_tri {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hmax : IsMaxValid V E')
    {u q b : ℂ} (hu : u ∈ V) (hb : b ∈ V) (hnc : cross (q - u) (b - u) ≠ 0)
    (hnoV_uq : ∀ c ∈ V, c ∉ openSeg u q) (hqV : q ∉ V)
    (hnoE_uq : ∀ c d : ℂ, s(c, d) ∈ E' → Disjoint (openSeg c d) (openSeg u q))
    (hnoE_qb : ∀ c d : ℂ, s(c, d) ∈ E' → (openSeg c d ∩ insert q (openSeg q b)).Nonempty →
      cross (b - q) (c - q) = 0 ∧ cross (b - q) (d - q) = 0) :
    ∃ x ∈ V, x ∈ closedTri u q b ∧ x ≠ u ∧ x ≠ q ∧ x ∉ openSeg u q ∧ s(u, x) ∈ E' := by
  classical
  let W := V.filter (fun x => x ∈ closedTri u q b ∧ x ≠ u)
  have hself := bary_self hnc
  have hb_in_tri : b ∈ closedTri u q b := (mem_closedTri_iff hnc).mpr
    ⟨by linarith [hself.2.2.1], by linarith [hself.2.2.2.1], by linarith [hself.2.2.2.2]⟩
  have hbu : b ≠ u := by
    intro h; subst h; simp [cross] at hnc
  have hW_ne : W.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, hb_in_tri, hbu⟩⟩
  -- For every x ∈ W: baryC u q b x > 0 (since baryC = 0 would put x on [u, q])
  have hW_baryC_pos : ∀ x ∈ W, 0 < baryC u q b x := by
    intro x hx
    obtain ⟨hxV, hxtri, hxu⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha, hq, hbb⟩ := (mem_closedTri_iff hnc).mp hxtri
    refine lt_of_le_of_ne hbb (fun h0 => ?_)
    have hsum := bary_sum hnc x
    have hcomb := bary_comb hnc x
    rw [← h0, Complex.ofReal_zero, zero_mul, add_zero] at hcomb
    have haq : baryA u q b x + baryB u q b x = 1 := by linarith
    have hq_pos : 0 < baryB u q b x := by
      refine lt_of_le_of_ne hq (fun hq0 => hxu ?_)
      have ha1 : baryA u q b x = 1 := by linarith
      rw [ha1, ← hq0] at hcomb; simp at hcomb; exact hcomb.symm
    have hq_lt1 : baryB u q b x < 1 := by
      refine lt_of_le_of_ne (by linarith) (fun hq1 => hqV ?_)
      have ha0 : baryA u q b x = 0 := by linarith
      rw [ha0, hq1] at hcomb; simp at hcomb; rwa [hcomb]
    exact hnoV_uq x hxV ⟨baryB u q b x, hq_pos, hq_lt1, by
      have : 1 - baryB u q b x = baryA u q b x := by linarith
      rw [this]; exact hcomb.symm⟩
  -- Ratio r(x) = baryC x / (baryB x + baryC x) ∈ (0, 1]
  let ratio : ℂ → ℝ := fun x => baryC u q b x / (baryB u q b x + baryC u q b x)
  obtain ⟨x₀, hx₀W, hx₀_min⟩ := Finset.exists_min_image W ratio hW_ne
  let r₀ := ratio x₀
  let W_tie := W.filter (fun x => ratio x = r₀)
  have hW_tie_ne : W_tie.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀W, rfl⟩⟩
  obtain ⟨x, hx_tie, hx_maxA⟩ := Finset.exists_max_image W_tie (baryA u q b) hW_tie_ne
  obtain ⟨hxW, hrx_eq⟩ := Finset.mem_filter.mp hx_tie
  obtain ⟨hxV, hxtri, hxu⟩ := Finset.mem_filter.mp hxW
  have hxbC : 0 < baryC u q b x := hW_baryC_pos x hxW
  obtain ⟨hxbA, hxbB, _⟩ := (mem_closedTri_iff hnc).mp hxtri
  have hx_sum : baryA u q b x + baryB u q b x + baryC u q b x = 1 := bary_sum hnc x
  have hx_denom : 0 < baryB u q b x + baryC u q b x := by linarith
  have hr₀_pos : 0 < r₀ := by rw [← hrx_eq]; exact div_pos hxbC hx_denom
  have hr₀_le1 : r₀ ≤ 1 := by rw [← hrx_eq]; exact (div_le_one hx_denom).mpr (by linarith)
  have hxbA_lt1 : baryA u q b x < 1 := by linarith
  have hxq : x ≠ q := fun h => hqV (h ▸ hxV)
  have hx_not_uq : x ∉ openSeg u q := hnoV_uq x hxV
  -- Linear form L(p) = (1 - r₀) * baryC(p) - r₀ * baryB(p)
  let L : ℂ → ℝ := fun p => (1 - r₀) * baryC u q b p - r₀ * baryB u q b p
  have hLx : L x = 0 := by
    dsimp only [L]
    have : r₀ * (baryB u q b x + baryC u q b x) = baryC u q b x := by
      rw [← hrx_eq]; exact div_mul_cancel₀ _ hx_denom.ne'
    linarith
  have hLu : L u = 0 := by simp [L, hself.1.2.1, hself.1.2.2]
  have hL_affine : ∀ (p₁ p₂ : ℂ) (t : ℝ),
      L (((1 - t : ℝ) : ℂ) * p₁ + (t : ℂ) * p₂) = (1 - t) * L p₁ + t * L p₂ := by
    intro p₁ p₂ t
    have ha := bary_affine (a := u) (b := q) (c := b) (p := p₁) (q := p₂) t
    dsimp only [L]
    rw [ha.2.1, ha.2.2]
    ring
  -- Check: no vertex of V lies on openSeg u x
  have hnoV_ux : ∀ y ∈ V, y ∉ openSeg u x := by
    rintro y hyV ⟨t, ht0, ht1, rfl⟩
    have ha := bary_affine (a := u) (b := q) (c := b) (p := u) (q := x) t
    rw [hself.1.1, hself.1.2.1, hself.1.2.2] at ha
    have hyA : baryA u q b (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * x) = 1 - t + t * baryA u q b x := by
      linarith [ha.1]
    have hyB : baryB u q b (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * x) = t * baryB u q b x := by
      linarith [ha.2.1]
    have hyC : baryC u q b (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * x) = t * baryC u q b x := by
      linarith [ha.2.2]
    have hy_tri : (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * x) ∈ closedTri u q b :=
      (mem_closedTri_iff hnc).mpr ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hy_ne_u : (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * x) ≠ u :=
      fun h => not_mem_openSeg_self_left u x hxu.symm ⟨t, ht0, ht1, h.symm⟩
    have hyW : (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * x) ∈ W :=
      Finset.mem_filter.mpr ⟨hyV, hy_tri, hy_ne_u⟩
    have hy_ratio : ratio (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * x) = r₀ := by
      dsimp only [ratio]
      rw [hyB, hyC, ← mul_add, mul_div_mul_left _ _ ht0.ne']
      exact hrx_eq
    have hy_tie : (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * x) ∈ W_tie :=
      Finset.mem_filter.mpr ⟨hyW, hy_ratio⟩
    have hmax_le := hx_maxA _ hy_tie
    rw [hyA] at hmax_le
    nlinarith
  -- Show s(u, x) ∈ E'!
  refine ⟨x, hxV, hxtri, hxu, hxq, hx_not_uq, ?_⟩
  by_contra hnotE
  rcases hmax.2 u hu x hxV hxu.symm hnotE with ⟨c, hcV, hcseg⟩ | ⟨c, d, hcdE, ⟨p, hp_ux, hp_cd⟩⟩
  · exact hnoV_ux c hcV hcseg
  · -- Edge s(c, d) ∈ E' meets openSeg u x at p
    have hcV : c ∈ V := hmax.1.sub_verts _ hcdE c (Sym2.mem_mk_left c d)
    have hdV : d ∈ V := hmax.1.sub_verts _ hcdE d (Sym2.mem_mk_right c d)
    have hcd_ne : c ≠ d := by
      have := hmax.1.no_loops _ hcdE
      rwa [Sym2.mk_isDiag_iff] at this
    rcases hp_ux with ⟨tp, htp0, htp1, hp_eq⟩
    have ha_p := bary_affine (a := u) (b := q) (c := b) (p := u) (q := x) tp
    rw [hself.1.1, hself.1.2.1, hself.1.2.2] at ha_p
    have hpA : 0 < baryA u q b p := by rw [hp_eq]; nlinarith [ha_p.1]
    have hpC : 0 < baryC u q b p := by rw [hp_eq]; nlinarith [ha_p.2.2]
    have hpL : L p = 0 := by rw [hp_eq, hL_affine, hLu, hLx]; ring
    -- First check if L c = 0 and L d = 0 (collinear with ux!)
    by_cases hL0 : L c = 0 ∧ L d = 0
    · -- Express cross (x - u) (z - u) in terms of L z!
      have hcross_L : ∀ z : ℂ,
          cross (x - u) (z - u) =
            cross (q - u) (b - u) * (baryB u q b x + baryC u q b x) * L z := by
        intro z
        have hx_c := bary_comb hnc x
        have hz_c := bary_comb hnc z
        have hx_sub : x - u = (baryB u q b x : ℂ) * (q - u) + (baryC u q b x : ℂ) * (b - u) := by
          have hs : (1 : ℂ) = (baryA u q b x : ℂ) + (baryB u q b x : ℂ) + (baryC u q b x : ℂ) := by
            exact_mod_cast hx_sum.symm
          have h1 : x - u = ((baryA u q b x : ℂ) * u + (baryB u q b x : ℂ) * q + (baryC u q b x : ℂ) * b) -
              ((baryA u q b x : ℂ) + (baryB u q b x : ℂ) + (baryC u q b x : ℂ)) * u := by
            rw [hx_c, ← hs, one_mul]
          rw [h1]; ring
        have hz_sum := bary_sum hnc z
        have hz_sub : z - u = (baryB u q b z : ℂ) * (q - u) + (baryC u q b z : ℂ) * (b - u) := by
          have hs : (1 : ℂ) = (baryA u q b z : ℂ) + (baryB u q b z : ℂ) + (baryC u q b z : ℂ) := by
            exact_mod_cast hz_sum.symm
          have h1 : z - u = ((baryA u q b z : ℂ) * u + (baryB u q b z : ℂ) * q + (baryC u q b z : ℂ) * b) -
              ((baryA u q b z : ℂ) + (baryB u q b z : ℂ) + (baryC u q b z : ℂ)) * u := by
            rw [hz_c, ← hs, one_mul]
          rw [h1]; ring
        rw [hx_sub, hz_sub, cross_add_left, cross_add_right, cross_add_right,
          cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero,
          cross_smul_left, cross_smul_right,
          cross_smul_left, cross_smul_right, cross_anticomm (b - u) (q - u),
          cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
        dsimp only [L]
        have hr_mul : r₀ * (baryB u q b x + baryC u q b x) = baryC u q b x := by
          rw [← hrx_eq]; exact div_mul_cancel₀ _ hx_denom.ne'
        have hr_mul2 : (1 - r₀) * (baryB u q b x + baryC u q b x) = baryB u q b x := by linarith
        linear_combination cross (q - u) (b - u) * baryC u q b z * hr_mul2.symm -
          cross (q - u) (b - u) * baryB u q b z * hr_mul.symm
      have hcol_c : cross (x - u) (c - u) = 0 := by rw [hcross_L, hL0.1, mul_zero]
      have hcol_d : cross (x - u) (d - u) = 0 := by rw [hcross_L, hL0.2, mul_zero]
      have heq_e := openSeg_collinear_eq hxu.symm hcd_ne ⟨p, ⟨tp, htp0, htp1, hp_eq⟩, hp_cd⟩
        hcol_c hcol_d (hmax.1.no_vert_on_edge c d hcdE u hu) (hmax.1.no_vert_on_edge c d hcdE x hxV)
        (hnoV_ux c hcV) (hnoV_ux d hdV)
      exact hnotE (heq_e ▸ hcdE)
    · -- Not both L c = 0 and L d = 0; since p ∈ openSeg c d and L p = 0, one of L c, L d is < 0!
      rcases hp_cd with ⟨sp, hsp0, hsp1, hp_cd_eq⟩
      have hLp_cd : (1 - sp) * L c + sp * L d = 0 := by
        rw [← hL_affine, ← hp_cd_eq]; exact hpL
      have hex_neg : ∃ e_end ∈ ({c, d} : Finset ℂ), L e_end < 0 ∧
          openSeg p e_end ⊆ openSeg c d := by
        by_cases hLc : L c < 0
        · refine ⟨c, by simp, hLc, ?_⟩
          rw [openSeg_symm p c]
          exact openSeg_subset_openSeg_left ⟨sp, hsp0, hsp1, hp_cd_eq⟩
        · have hLd : L d < 0 := by
            by_contra hLd0
            push Not at hLc hLd0
            have h1 : L c = 0 := by nlinarith only [hsp0, hsp1, hLp_cd, hLc, hLd0]
            have h2 : L d = 0 := by nlinarith only [hsp0, hsp1, hLp_cd, hLc, hLd0]
            exact hL0 ⟨h1, h2⟩
          refine ⟨d, by simp, hLd, openSeg_subset_openSeg ⟨sp, hsp0, hsp1, hp_cd_eq⟩⟩
      rcases hex_neg with ⟨w, hw_mem, hLw, hseg_sub⟩
      have hwV : w ∈ V := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
        rcases hw_mem with rfl | rfl <;> assumption
      -- Check baryA u q b w ≥ 0 and baryC u q b w ≥ 0!
      have hw_nonneg : 0 ≤ baryA u q b w ∧ 0 ≤ baryC u q b w := by
        by_contra hneg
        push Not at hneg
        -- Pick smallest t ∈ (0, 1) where baryA or baryC hits 0 along (p, w)
        let tA : ℝ := if baryA u q b w < 0 then baryA u q b p / (baryA u q b p - baryA u q b w) else 2
        let tC : ℝ := if baryC u q b w < 0 then baryC u q b p / (baryC u q b p - baryC u q b w) else 2
        let t₀ := min tA tC
        have htA_spec : baryA u q b w < 0 → 0 < tA ∧ tA < 1 ∧
            (1 - tA) * baryA u q b p + tA * baryA u q b w = 0 := by
          intro h; simp only [tA, h, ↓reduceIte]
          refine ⟨div_pos hpA (by linarith), (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
          field_simp [show baryA u q b p - baryA u q b w ≠ 0 by linarith]; ring
        have htC_spec : baryC u q b w < 0 → 0 < tC ∧ tC < 1 ∧
            (1 - tC) * baryC u q b p + tC * baryC u q b w = 0 := by
          intro h; simp only [tC, h, ↓reduceIte]
          refine ⟨div_pos hpC (by linarith), (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
          field_simp [show baryC u q b p - baryC u q b w ≠ 0 by linarith]; ring
        have ht₀_pos : 0 < t₀ := by
          dsimp only [t₀]
          apply lt_min
          · by_cases h : baryA u q b w < 0
            · exact (htA_spec h).1
            · simp [tA, h]
          · by_cases h : baryC u q b w < 0
            · exact (htC_spec h).1
            · simp [tC, h]
        have ht₀_lt1 : t₀ < 1 := by
          dsimp only [t₀]
          by_cases hA : baryA u q b w < 0
          · exact lt_of_le_of_lt (min_le_left _ _) (htA_spec hA).2.1
          · push Not at hA
            exact lt_of_le_of_lt (min_le_right _ _) (htC_spec (hneg hA)).2.1
        let y := ((1 - t₀ : ℝ) : ℂ) * p + (t₀ : ℂ) * w
        have hy_cd : y ∈ openSeg c d := hseg_sub ⟨t₀, ht₀_pos, ht₀_lt1, rfl⟩
        have hay := bary_affine (a := u) (b := q) (c := b) (p := p) (q := w) t₀
        have hyA_nonneg : 0 ≤ baryA u q b y := by
          rw [hay.1]
          by_cases hA : baryA u q b w < 0
          · have ht_le : t₀ ≤ tA := min_le_left _ _
            have h0 := (htA_spec hA).2.2
            nlinarith only [hpA, hA, ht_le, h0]
          · push Not at hA; nlinarith only [hpA, hA, ht₀_pos, ht₀_lt1]
        have hyC_nonneg : 0 ≤ baryC u q b y := by
          rw [hay.2.2]
          by_cases hC : baryC u q b w < 0
          · have ht_le : t₀ ≤ tC := min_le_right _ _
            have h0 := (htC_spec hC).2.2
            nlinarith only [hpC, hC, ht_le, h0]
          · push Not at hC; nlinarith only [hpC, hC, ht₀_pos, ht₀_lt1]
        have hyL : L y < 0 := by
          rw [hL_affine, hpL]; nlinarith only [ht₀_pos, hLw]
        have hyB_pos : 0 < baryB u q b y := by
          dsimp only [L] at hyL
          nlinarith only [hyL, hr₀_pos, hr₀_le1, hyC_nonneg]
        have hy_zero : baryA u q b y = 0 ∨ baryC u q b y = 0 := by
          rcases min_cases tA tC with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · left
            have hA : baryA u q b w < 0 := by
              by_contra h
              have ht0_eq : t₀ = 2 := by
                change min tA tC = 2
                rw [hmin]; simp [tA, h]
              linarith
            rw [hay.1]; change (1 - min tA tC) * baryA u q b p + min tA tC * baryA u q b w = 0
            rw [hmin]; exact (htA_spec hA).2.2
          · right
            have hC : baryC u q b w < 0 := by
              by_contra h
              have ht0_eq : t₀ = 2 := by
                change min tA tC = 2
                rw [hmin]; simp [tC, h]
              linarith
            rw [hay.2.2]; change (1 - min tA tC) * baryC u q b p + min tA tC * baryC u q b w = 0
            rw [hmin]; exact (htC_spec hC).2.2
        have hy_sum := bary_sum hnc y
        have hy_comb := bary_comb hnc y
        have hnot_q : y ≠ q := by
          intro hyq
          have hcol := hnoE_qb c d hcdE ⟨q, hyq ▸ hy_cd, Set.mem_insert _ _⟩
          have hA0 : baryA u q b c = 0 ∧ baryA u q b d = 0 := by
            unfold baryA
            rw [hcol.1, hcol.2, zero_div]
            exact ⟨rfl, rfl⟩
          have hpA0 : baryA u q b p = 0 := by
            rw [hp_cd_eq, (bary_affine sp).1, hA0.1, hA0.2]; ring
          linarith
        rcases hy_zero with hyA0 | hyC0
        · rw [hyA0] at hy_sum hy_comb
          by_cases hyC0' : baryC u q b y = 0
          · have hyB1 : baryB u q b y = 1 := by linarith
            rw [hyC0', hyB1] at hy_comb; simp at hy_comb
            exact hnot_q hy_comb.symm
          · have hyC_pos : 0 < baryC u q b y := lt_of_le_of_ne hyC_nonneg (Ne.symm hyC0')
            have hy_qb : y ∈ openSeg q b := ⟨baryC u q b y, hyC_pos, by linarith, by
              have h1 : 1 - baryC u q b y = baryB u q b y := by linarith
              rw [h1]; simpa using hy_comb.symm⟩
            have hcol := hnoE_qb c d hcdE ⟨y, hy_cd, Set.mem_insert_of_mem _ hy_qb⟩
            have hA0 : baryA u q b c = 0 ∧ baryA u q b d = 0 := by
              unfold baryA
              rw [hcol.1, hcol.2, zero_div]
              exact ⟨rfl, rfl⟩
            have hpA0 : baryA u q b p = 0 := by
              rw [hp_cd_eq, (bary_affine sp).1, hA0.1, hA0.2]; ring
            linarith
        · rw [hyC0] at hy_sum hy_comb
          by_cases hyA0' : baryA u q b y = 0
          · have hyB1 : baryB u q b y = 1 := by linarith
            rw [hyA0', hyB1] at hy_comb; simp at hy_comb
            exact hnot_q hy_comb.symm
          · have hyA_pos : 0 < baryA u q b y := lt_of_le_of_ne hyA_nonneg (Ne.symm hyA0')
            have hy_uq : y ∈ openSeg u q := ⟨baryB u q b y, hyB_pos, by linarith, by
              have h1 : 1 - baryB u q b y = baryA u q b y := by linarith
              rw [h1]; simpa using hy_comb.symm⟩
            exact Set.disjoint_left.mp (hnoE_uq c d hcdE) hy_cd hy_uq
      -- Now baryA w ≥ 0, baryC w ≥ 0, L w < 0 ⇒ baryB w > 0, so w ∈ W and ratio w < r₀!
      have hwB_pos : 0 < baryB u q b w := by
        dsimp only [L] at hLw
        nlinarith only [hLw, hr₀_pos, hr₀_le1, hw_nonneg.2]
      have hw_tri : w ∈ closedTri u q b :=
        (mem_closedTri_iff hnc).mpr ⟨hw_nonneg.1, le_of_lt hwB_pos, hw_nonneg.2⟩
      have hw_ne_u : w ≠ u := by
        intro h; subst h; linarith
      have hwW : w ∈ W := Finset.mem_filter.mpr ⟨hwV, hw_tri, hw_ne_u⟩
      have hw_ratio_lt : ratio w < r₀ := by
        dsimp only [ratio]
        rw [div_lt_iff₀ (by linarith [hw_nonneg.2])]
        dsimp only [L] at hLw
        linarith
      linarith [hx₀_min w hwW]

lemma ccwAngle_lt_of_cross_pos {u v w : ℂ}
    (huv : 0 < cross u v) (hvw : 0 < cross v w) (huw : 0 < cross u w) :
    ccwAngle u v < ccwAngle u w := by
  have hu0 : u ≠ 0 := by intro h; subst h; simp [cross] at huv
  have hv0 : v ≠ 0 := by intro h; subst h; simp [cross] at huv
  have hw0 : w ≠ 0 := by intro h; subst h; simp [cross] at huw
  have h1 := (ccwAngle_lt_pi_iff hu0 hv0).mpr huv
  have h2 := (ccwAngle_lt_pi_iff hv0 hw0).mpr hvw
  have h3 := (ccwAngle_lt_pi_iff hu0 hw0).mpr huw
  have hp1 := ccwAngle_pos u v
  have hp2 := ccwAngle_pos v w
  have hp3 := ccwAngle_pos u w
  have hexp : Complex.exp (((ccwAngle u v + ccwAngle v w - ccwAngle u w : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    rw [sub_mul, add_mul, Complex.exp_sub, Complex.exp_add,
      exp_ccwAngle_mul_I hu0 hv0, exp_ccwAngle_mul_I hv0 hw0, exp_ccwAngle_mul_I hu0 hw0]
    have hu' : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hu0
    have hv' : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv0
    have hw' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw0
    field_simp [hu0, hv0, hw0, hu', hv', hw']
  rcases (exp_real_mul_I_eq_one_iff _).mp hexp with ⟨k, hreal⟩
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have hk_gt' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_lt' : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  subst hk0
  simp at hreal
  linarith

-- Shrink z₀ along (u, z₀] to a vertex z ∈ V with no V-vertex on (u, z)
lemma shrink_to_first_vert {V : Finset ℂ} {u z₀ : ℂ} (hz₀ : z₀ ∈ V) (hne : z₀ ≠ u) :
    ∃ z ∈ V, ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧ z - u = (lam : ℂ) * (z₀ - u) ∧
      ∀ c ∈ V, c ∉ openSeg u z := by
  classical
  let S := V.filter (fun y => y = z₀ ∨ y ∈ openSeg u z₀)
  have hS_ne : S.Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨hz₀, Or.inl rfl⟩⟩
  obtain ⟨z, hzS, hz_min⟩ := Finset.exists_min_image S (fun y => ‖y - u‖) hS_ne
  obtain ⟨hzV, hz_on⟩ := Finset.mem_filter.mp hzS
  have hlam : ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧ z - u = (lam : ℂ) * (z₀ - u) := by
    rcases hz_on with rfl | ⟨t, ht0, ht1, rfl⟩
    · exact ⟨1, zero_lt_one, le_refl 1, by simp⟩
    · exact ⟨t, ht0, le_of_lt ht1, by push_cast; ring⟩
  rcases hlam with ⟨lam, hlam0, hlam1, hzu⟩
  refine ⟨z, hzV, lam, hlam0, hlam1, hzu, ?_⟩
  rintro c hcV ⟨t, ht0, ht1, rfl⟩
  have hc_on : ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * z ∈ openSeg u z₀ := by
    refine ⟨t * lam, by nlinarith, by nlinarith, ?_⟩
    have hz_eq : z = u + (lam : ℂ) * (z₀ - u) := by linear_combination hzu
    rw [hz_eq]; push_cast; ring
  have hcS : ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * z ∈ S :=
    Finset.mem_filter.mpr ⟨hcV, Or.inr hc_on⟩
  have hle := hz_min _ hcS
  have hnorm_c : ‖((1 - t : ℝ) : ℂ) * u + (t : ℂ) * z - u‖ = t * ‖z - u‖ := by
    have : ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * z - u = (t : ℂ) * (z - u) := by push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
  have hzu_pos : 0 < ‖z - u‖ := by
    rw [hzu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hlam0)]
    exact mul_pos hlam0 (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [hnorm_c] at hle
  nlinarith

-- Find the crossing edge closest to u along openSeg u z (when s(u, z) ∉ E' and no vertex on (u, z))
lemma first_crossing_edge {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hmax : IsMaxValid V E')
    {u z : ℂ} (hu : u ∈ V) (hz : z ∈ V) (huz : u ≠ z) (hnot : s(u, z) ∉ E')
    (hnoV : ∀ c ∈ V, c ∉ openSeg u z) :
    ∃ a b : ℂ, s(a, b) ∈ E' ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      let q := ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * z
      q ∈ openSeg a b ∧ cross (q - u) (b - u) ≠ 0 ∧ cross (q - u) (a - u) ≠ 0 ∧
      (∀ c d : ℂ, s(c, d) ∈ E' → Disjoint (openSeg c d) (openSeg u q)) := by
  classical
  let Scross := E'.filter (fun e => ∃ a b : ℂ, e = s(a, b) ∧ (openSeg u z ∩ openSeg a b).Nonempty)
  have hScross_ne : Scross.Nonempty := by
    rcases hmax.2 u hu z hz huz hnot with ⟨c, hcV, hcseg⟩ | ⟨a, b, habE, hinter⟩
    · exact absurd hcseg (hnoV c hcV)
    · exact ⟨s(a, b), Finset.mem_filter.mpr ⟨habE, a, b, rfl, hinter⟩⟩
  -- For each e ∈ Scross, the parameter t ∈ (0, 1) of openSeg u z ∩ openSeg a b is unique!
  have htrans : ∀ a b : ℂ, s(a, b) ∈ E' → (openSeg u z ∩ openSeg a b).Nonempty →
      cross (z - u) (a - u) ≠ 0 ∧ cross (z - u) (b - u) ≠ 0 := by
    intro a b habE hinter
    have haV : a ∈ V := hmax.1.sub_verts _ habE a (Sym2.mem_mk_left a b)
    have hbV : b ∈ V := hmax.1.sub_verts _ habE b (Sym2.mem_mk_right a b)
    have hab_ne : a ≠ b := by
      have := hmax.1.no_loops _ habE; rwa [Sym2.mk_isDiag_iff] at this
    rcases hinter with ⟨p, ⟨t, ht0, ht1, hp1⟩, ⟨s, hs0, hs1, hp2⟩⟩
    have hlin : (1 - s) * cross (z - u) (a - u) + s * cross (z - u) (b - u) = 0 := by
      have hp_sub : p - u = ((1 - s : ℝ) : ℂ) * (a - u) + (s : ℂ) * (b - u) := by
        rw [hp2]; push_cast; ring
      have hp_sub2 : p - u = (t : ℂ) * (z - u) := by rw [hp1]; push_cast; ring
      have h0 : cross (z - u) (p - u) = 0 := by
        rw [hp_sub2, cross_smul_right, cross_self, mul_zero]
      rw [hp_sub, cross_add_right, cross_smul_right, cross_smul_right] at h0
      exact h0
    have hnot_both : ¬(cross (z - u) (a - u) = 0 ∧ cross (z - u) (b - u) = 0) := by
      rintro ⟨ha0, hb0⟩
      have heq := openSeg_collinear_eq huz hab_ne ⟨p, ⟨t, ht0, ht1, hp1⟩, ⟨s, hs0, hs1, hp2⟩⟩
        ha0 hb0 (hmax.1.no_vert_on_edge a b habE u hu) (hmax.1.no_vert_on_edge a b habE z hz)
        (hnoV a haV) (hnoV b hbV)
      exact hnot (heq ▸ habE)
    constructor
    · intro ha0
      have hb0 : cross (z - u) (b - u) = 0 := by nlinarith
      exact hnot_both ⟨ha0, hb0⟩
    · intro hb0
      have ha0 : cross (z - u) (a - u) = 0 := by nlinarith
      exact hnot_both ⟨ha0, hb0⟩
  have huniq_t : ∀ a b : ℂ, s(a, b) ∈ E' →
      ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < 1 → 0 < t₂ → t₂ < 1 →
      (((1 - t₁ : ℝ) : ℂ) * u + (t₁ : ℂ) * z) ∈ openSeg a b →
      (((1 - t₂ : ℝ) : ℂ) * u + (t₂ : ℂ) * z) ∈ openSeg a b → t₁ = t₂ := by
    intro a b habE t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 h1 h2
    have htr := htrans a b habE ⟨_, ⟨t₁, ht₁0, ht₁1, rfl⟩, h1⟩
    rcases h1 with ⟨s₁, _, _, hp1⟩
    rcases h2 with ⟨s₂, _, _, hp2⟩
    have hcr1 : (1 - s₁) * cross (z - u) (a - u) + s₁ * cross (z - u) (b - u) = 0 := by
      have h0 : cross (z - u) ((((1 - t₁ : ℝ) : ℂ) * u + (t₁ : ℂ) * z) - u) = 0 := by
        have : ((1 - t₁ : ℝ) : ℂ) * u + (t₁ : ℂ) * z - u = (t₁ : ℂ) * (z - u) := by push_cast; ring
        rw [this, cross_smul_right, cross_self, mul_zero]
      rw [hp1] at h0
      have hsub : ((1 - s₁ : ℝ) : ℂ) * a + (s₁ : ℂ) * b - u =
          ((1 - s₁ : ℝ) : ℂ) * (a - u) + (s₁ : ℂ) * (b - u) := by push_cast; ring
      rw [hsub, cross_add_right, cross_smul_right, cross_smul_right] at h0
      exact h0
    have hcr2 : (1 - s₂) * cross (z - u) (a - u) + s₂ * cross (z - u) (b - u) = 0 := by
      have h0 : cross (z - u) ((((1 - t₂ : ℝ) : ℂ) * u + (t₂ : ℂ) * z) - u) = 0 := by
        have : ((1 - t₂ : ℝ) : ℂ) * u + (t₂ : ℂ) * z - u = (t₂ : ℂ) * (z - u) := by push_cast; ring
        rw [this, cross_smul_right, cross_self, mul_zero]
      rw [hp2] at h0
      have hsub : ((1 - s₂ : ℝ) : ℂ) * a + (s₂ : ℂ) * b - u =
          ((1 - s₂ : ℝ) : ℂ) * (a - u) + (s₂ : ℂ) * (b - u) := by push_cast; ring
      rw [hsub, cross_add_right, cross_smul_right, cross_smul_right] at h0
      exact h0
    -- Notice cross(z-u)(a-u) and cross(z-u)(b-u) have opposite signs so their difference ≠ 0!
    have hdiff_ne : cross (z - u) (b - u) - cross (z - u) (a - u) ≠ 0 := by
      intro h0
      have hAB : cross (z - u) (b - u) = cross (z - u) (a - u) := by linarith
      rw [hAB] at hcr1
      exact htr.1 (by linarith)
    have hs_eq : s₁ = s₂ := by
      have : (s₁ - s₂) * (cross (z - u) (b - u) - cross (z - u) (a - u)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hdiff_ne)
    subst hs_eq
    have hp_eq : ((1 - t₁ : ℝ) : ℂ) * u + (t₁ : ℂ) * z = ((1 - t₂ : ℝ) : ℂ) * u + (t₂ : ℂ) * z :=
      hp1.trans hp2.symm
    have h0 : ((t₁ - t₂ : ℝ) : ℂ) * (z - u) = 0 := by
      push_cast at hp_eq ⊢; linear_combination hp_eq
    have := (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr huz.symm)
    have : t₁ - t₂ = 0 := by exact_mod_cast this
    linarith
  let tVal : Sym2 ℂ → ℝ := fun e =>
    if h : ∃ a b : ℂ, e = s(a, b) ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * z) ∈ openSeg a b then
      Classical.choose (Classical.choose_spec (Classical.choose_spec h)).2
    else 2
  have htVal_eq : ∀ a b : ℂ, s(a, b) ∈ E' → ∀ t : ℝ, 0 < t → t < 1 →
      (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * z) ∈ openSeg a b → tVal s(a, b) = t := by
    intro a b habE t ht0 ht1 hmem
    have hex : ∃ a' b' : ℂ, s(a, b) = s(a', b') ∧ ∃ t' : ℝ, 0 < t' ∧ t' < 1 ∧
        (((1 - t' : ℝ) : ℂ) * u + (t' : ℂ) * z) ∈ openSeg a' b' := ⟨a, b, rfl, t, ht0, ht1, hmem⟩
    simp only [tVal, hex, ↓reduceDIte]
    set a' := Classical.choose hex
    have h1 := Classical.choose_spec hex
    set b' := Classical.choose h1
    have h2 := Classical.choose_spec h1
    set t' := Classical.choose h2.2
    obtain ⟨ht'0, ht'1, hmem'⟩ := Classical.choose_spec h2.2
    have hseg_eq : openSeg a' b' = openSeg a b := by
      rcases Sym2.eq_iff.mp h2.1 with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · exact congrArg₂ openSeg ha'.symm hb'.symm
      · exact (openSeg_symm _ _).trans (congrArg₂ openSeg ha'.symm hb'.symm)
    have hmem'' : (((1 - t' : ℝ) : ℂ) * u + (t' : ℂ) * z) ∈ openSeg a b := hseg_eq ▸ hmem'
    exact huniq_t a b habE t' t ht'0 ht'1 ht0 ht1 hmem'' hmem
  obtain ⟨e₀, he₀_mem, he₀_min⟩ := Finset.exists_min_image Scross tVal hScross_ne
  obtain ⟨he₀E, a, b, rfl, ⟨q, ⟨t₀, ht₀0, ht₀1, rfl⟩, hq_ab⟩⟩ := Finset.mem_filter.mp he₀_mem
  have htr := htrans a b he₀E ⟨_, ⟨t₀, ht₀0, ht₀1, rfl⟩, hq_ab⟩
  refine ⟨a, b, he₀E, t₀, ht₀0, ht₀1, hq_ab, ?_, ?_, ?_⟩
  · have hqsub : ((1 - t₀ : ℝ) : ℂ) * u + (t₀ : ℂ) * z - u = (t₀ : ℂ) * (z - u) := by push_cast; ring
    rw [hqsub, cross_smul_left]; exact mul_ne_zero ht₀0.ne' htr.2
  · have hqsub : ((1 - t₀ : ℝ) : ℂ) * u + (t₀ : ℂ) * z - u = (t₀ : ℂ) * (z - u) := by push_cast; ring
    rw [hqsub, cross_smul_left]; exact mul_ne_zero ht₀0.ne' htr.1
  · intro c d hcdE
    rw [Set.disjoint_left]
    rintro r hr_cd ⟨s, hs0, hs1, rfl⟩
    have hr_uz : ((1 - s : ℝ) : ℂ) * u + (s : ℂ) * (((1 - t₀ : ℝ) : ℂ) * u + (t₀ : ℂ) * z) =
        ((1 - s * t₀ : ℝ) : ℂ) * u + ((s * t₀ : ℝ) : ℂ) * z := by push_cast; ring
    rw [hr_uz] at hr_cd
    have hst0 : 0 < s * t₀ := mul_pos hs0 ht₀0
    have hst1 : s * t₀ < 1 := by nlinarith
    have hcd_cross : s(c, d) ∈ Scross :=
      Finset.mem_filter.mpr ⟨hcdE, c, d, rfl, ⟨_, ⟨s * t₀, hst0, hst1, rfl⟩, hr_cd⟩⟩
    have hle := he₀_min s(c, d) hcd_cross
    rw [htVal_eq a b he₀E t₀ ht₀0 ht₀1 hq_ab, htVal_eq c d hcdE (s * t₀) hst0 hst1 hr_cd] at hle
    nlinarith

-- Sublemma 1: If s(u, v) ∈ E' and some vertex z₀ ∈ V lies in H^+(u, v), then u has a neighbor in H^+(u, v)
lemma exists_nbr_left {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hmax : IsMaxValid V E')
    {u v : ℂ} (huv : s(u, v) ∈ E') (hleft : ∃ z₀ ∈ V, 0 < cross (v - u) (z₀ - u)) :
    ∃ z ∈ V, 0 < cross (v - u) (z - u) ∧ s(u, z) ∈ E' := by
  have hu : u ∈ V := hmax.1.sub_verts _ huv u (Sym2.mem_mk_left u v)
  rcases hleft with ⟨z₀, hz₀V, hz₀_pos⟩
  have hz₀_ne : z₀ ≠ u := by intro h; subst h; simp [cross] at hz₀_pos
  rcases shrink_to_first_vert hz₀V hz₀_ne with ⟨z, hzV, lam, hlam0, _, hzu, hnoV⟩
  have hz_pos : 0 < cross (v - u) (z - u) := by
    rw [hzu, cross_smul_right]; exact mul_pos hlam0 hz₀_pos
  have huz_ne : u ≠ z := by intro h; subst h; simp [cross] at hz_pos
  by_cases huzE : s(u, z) ∈ E'
  · exact ⟨z, hzV, hz_pos, huzE⟩
  · rcases first_crossing_edge hmax hu hzV huz_ne huzE hnoV with
      ⟨a, b, habE, t₀, ht₀0, ht₀1, hq_ab, hnc_b, hnc_a, hnoE_uq⟩
    set q := ((1 - t₀ : ℝ) : ℂ) * u + (t₀ : ℂ) * z
    have hq_pos : 0 < cross (v - u) (q - u) := by
      have : q - u = (t₀ : ℂ) * (z - u) := by simp only [q]; push_cast; ring
      rw [this, cross_smul_right]; exact mul_pos ht₀0 hz_pos
    have haV : a ∈ V := hmax.1.sub_verts _ habE a (Sym2.mem_mk_left a b)
    have hbV : b ∈ V := hmax.1.sub_verts _ habE b (Sym2.mem_mk_right a b)
    -- At least one of a, b lies in H^+(u, v)
    rcases hq_ab with ⟨s₀, hs₀0, hs₀1, hq_eq⟩
    have hq_lin : (1 - s₀) * cross (v - u) (a - u) + s₀ * cross (v - u) (b - u) =
        cross (v - u) (q - u) := by
      have : q - u = ((1 - s₀ : ℝ) : ℂ) * (a - u) + (s₀ : ℂ) * (b - u) := by
        rw [hq_eq]; push_cast; ring
      rw [this, cross_add_right, cross_smul_right, cross_smul_right]
    -- Helper: given an endpoint w ∈ {a, b} with cross(v - u)(w - u) > 0 and q ∈ openSeg w' w
    have hfinish : ∀ a' b' : ℂ, s(a', b') ∈ E' → b' ∈ V → q ∈ openSeg a' b' →
        cross (q - u) (b' - u) ≠ 0 → 0 < cross (v - u) (b' - u) →
        ∃ x ∈ V, 0 < cross (v - u) (x - u) ∧ s(u, x) ∈ E' := by
      intro a' b' hab'E hb'V hq_ab' hnc' hb'_pos
      have hnoV_uq : ∀ c ∈ V, c ∉ openSeg u q := fun c hc hmem =>
        hnoV c hc (openSeg_subset_openSeg_left ⟨t₀, ht₀0, ht₀1, rfl⟩ hmem)
      have hqV : q ∉ V := fun hq_in => hmax.1.no_vert_on_edge a' b' hab'E q hq_in hq_ab'
      have hnoE_qb' : ∀ c d : ℂ, s(c, d) ∈ E' → (openSeg c d ∩ insert q (openSeg q b')).Nonempty →
          cross (b' - q) (c - q) = 0 ∧ cross (b' - q) (d - q) = 0 := by
        intro c d hcdE ⟨r, hr_cd, hr_qb⟩
        have hr_ab' : r ∈ openSeg a' b' := by
          rcases Set.mem_insert_iff.mp hr_qb with rfl | hr_s
          · exact hq_ab'
          · exact openSeg_subset_openSeg hq_ab' hr_s
        have heq_e : s(c, d) = s(a', b') := by
          by_contra hne
          exact Set.disjoint_left.mp (hmax.1.no_crossing c d a' b' hcdE hab'E hne) hr_cd hr_ab'
        have ha'_col : cross (b' - q) (a' - q) = 0 := by
          rcases hq_ab' with ⟨s, hs0, hs1, hq'⟩
          have h1 : b' - q = ((1 - s : ℝ) : ℂ) * (b' - a') := by rw [hq']; push_cast; ring
          have h2 : a' - q = ((-s : ℝ) : ℂ) * (b' - a') := by rw [hq']; push_cast; ring
          rw [h1, h2, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
        rcases Sym2.eq_iff.mp heq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ha'_col, cross_self _⟩
        · exact ⟨cross_self _, ha'_col⟩
      rcases exists_edge_in_tri hmax hu hb'V hnc' hnoV_uq hqV hnoE_uq hnoE_qb' with
        ⟨x, hxV, hxtri, hxu, _, _, huxE⟩
      rcases hxtri with ⟨la, lq, lb, hla, hlq, hlb, hsum, rfl⟩
      have hx_pos : 0 < cross (v - u) ((la : ℂ) * u + (lq : ℂ) * q + (lb : ℂ) * b' - u) := by
        have hsub : (la : ℂ) * u + (lq : ℂ) * q + (lb : ℂ) * b' - u =
            (lq : ℂ) * (q - u) + (lb : ℂ) * (b' - u) := by
          have hs : (1 : ℂ) = (la : ℂ) + (lq : ℂ) + (lb : ℂ) := by exact_mod_cast hsum.symm
          have : (la : ℂ) * u + (lq : ℂ) * q + (lb : ℂ) * b' - u =
              (la : ℂ) * u + (lq : ℂ) * q + (lb : ℂ) * b' -
                ((la : ℂ) + (lq : ℂ) + (lb : ℂ)) * u := by rw [← hs, one_mul]
          rw [this]; ring
        rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
        have hlqb : 0 < lq + lb := by
          by_contra h0
          have hlq0 : lq = 0 := by linarith
          have hlb0 : lb = 0 := by linarith
          have hla1 : la = 1 := by linarith
          apply hxu; rw [hla1, hlq0, hlb0]; simp
        rcases lt_or_eq_of_le hlq with h | h
        · nlinarith only [h, hlb, hq_pos, hb'_pos]
        · have hlb_pos : 0 < lb := by linarith
          nlinarith only [h, hlb_pos, hq_pos, hb'_pos]
      exact ⟨_, hxV, hx_pos, huxE⟩
    by_cases hb_pos : 0 < cross (v - u) (b - u)
    · exact hfinish a b habE hbV ⟨s₀, hs₀0, hs₀1, hq_eq⟩ hnc_b hb_pos
    · have ha_pos : 0 < cross (v - u) (a - u) := by nlinarith
      have hbaE : s(b, a) ∈ E' := by rwa [Sym2.eq_swap]
      have hq_ba : q ∈ openSeg b a := by rw [openSeg_symm]; exact ⟨s₀, hs₀0, hs₀1, hq_eq⟩
      exact hfinish b a hbaE haV hq_ba hnc_a ha_pos

-- Reusable baryA > 0 exit helper inside triangle (u, v, w) when s(u, v), s(u, w) ∈ E'
lemma endpoint_in_closedTri_of_baryA_pos {V : Finset ℂ} {E' : Finset (Sym2 ℂ)}
    (hval : ValidGraph V E') {u v w a b q : ℂ}
    (huv : s(u, v) ∈ E') (huw : s(u, w) ∈ E') (hab : s(a, b) ∈ E')
    (hnc : cross (v - u) (w - u) ≠ 0)
    (hq_tri : q ∈ openTri u v w) (hq_ab : q ∈ openSeg a b) (hbA : 0 < baryA u v w b) :
    b ∈ closedTri u v w := by
  obtain ⟨hqA, hqB, hqC⟩ := (mem_openTri_iff hnc).mp hq_tri
  have hseg_sub : openSeg q b ⊆ openSeg a b := openSeg_subset_openSeg hq_ab
  refine (mem_closedTri_iff hnc).mpr ⟨le_of_lt hbA, ?_⟩
  by_contra hneg
  push Not at hneg
  let tB : ℝ := if baryB u v w b < 0 then baryB u v w q / (baryB u v w q - baryB u v w b) else 2
  let tC : ℝ := if baryC u v w b < 0 then baryC u v w q / (baryC u v w q - baryC u v w b) else 2
  let t₀ := min tB tC
  have htB : baryB u v w b < 0 → 0 < tB ∧ tB < 1 ∧ (1 - tB) * baryB u v w q + tB * baryB u v w b = 0 := by
    intro h; simp only [tB, h, ↓reduceIte]
    refine ⟨div_pos hqB (by linarith), (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
    field_simp [show baryB u v w q - baryB u v w b ≠ 0 by linarith]; ring
  have htC : baryC u v w b < 0 → 0 < tC ∧ tC < 1 ∧ (1 - tC) * baryC u v w q + tC * baryC u v w b = 0 := by
    intro h; simp only [tC, h, ↓reduceIte]
    refine ⟨div_pos hqC (by linarith), (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
    field_simp [show baryC u v w q - baryC u v w b ≠ 0 by linarith]; ring
  have ht₀_pos : 0 < t₀ := by
    dsimp only [t₀]; apply lt_min
    · by_cases h : baryB u v w b < 0; exact (htB h).1; simp [tB, h]
    · by_cases h : baryC u v w b < 0; exact (htC h).1; simp [tC, h]
  have ht₀_lt1 : t₀ < 1 := by
    dsimp only [t₀]
    by_cases hB : baryB u v w b < 0
    · exact lt_of_le_of_lt (min_le_left _ _) (htB hB).2.1
    · push Not at hB; exact lt_of_le_of_lt (min_le_right _ _) (htC (hneg hB)).2.1
  let y := ((1 - t₀ : ℝ) : ℂ) * q + (t₀ : ℂ) * b
  have hy_ab : y ∈ openSeg a b := hseg_sub ⟨t₀, ht₀_pos, ht₀_lt1, rfl⟩
  have hay := bary_affine (a := u) (b := v) (c := w) (p := q) (q := b) t₀
  have hyA : 0 < baryA u v w y := by rw [hay.1]; nlinarith only [hqA, hbA, ht₀_pos, ht₀_lt1]
  have hyB_nn : 0 ≤ baryB u v w y := by
    rw [hay.2.1]
    by_cases hB : baryB u v w b < 0
    · have := min_le_left tB tC; have h0 := (htB hB).2.2; nlinarith only [hqB, hB, this, h0]
    · push Not at hB; nlinarith only [hqB, hB, ht₀_pos, ht₀_lt1]
  have hyC_nn : 0 ≤ baryC u v w y := by
    rw [hay.2.2]
    by_cases hC : baryC u v w b < 0
    · have := min_le_right tB tC; have h0 := (htC hC).2.2; nlinarith only [hqC, hC, this, h0]
    · push Not at hC; nlinarith only [hqC, hC, ht₀_pos, ht₀_lt1]
  have hy_zero : baryB u v w y = 0 ∨ baryC u v w y = 0 := by
    rcases min_cases tB tC with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · left
      have hB : baryB u v w b < 0 := by
        by_contra h
        have : t₀ = 2 := by change min tB tC = 2; rw [hmin]; simp [tB, h]
        linarith
      rw [hay.2.1]; change (1 - min tB tC) * baryB u v w q + min tB tC * baryB u v w b = 0
      rw [hmin]; exact (htB hB).2.2
    · right
      have hC : baryC u v w b < 0 := by
        by_contra h
        have : t₀ = 2 := by change min tB tC = 2; rw [hmin]; simp [tC, h]
        linarith
      rw [hay.2.2]; change (1 - min tB tC) * baryC u v w q + min tB tC * baryC u v w b = 0
      rw [hmin]; exact (htC hC).2.2
  have hy_sum := bary_sum hnc y
  have hy_comb := bary_comb hnc y
  have huV : u ∈ V := hval.sub_verts _ huv u (Sym2.mem_mk_left u v)
  have hnot_u : y ≠ u := fun h => hval.no_vert_on_edge a b hab u huV (h ▸ hy_ab)
  have hab_ne_uv : s(a, b) ≠ s(u, v) := by
    intro heq
    have hq_uv : q ∈ openSeg u v := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hq_ab
      · rwa [openSeg_symm] at hq_ab
    have h0 := cross_eq_zero_of_mem_openSeg hq_uv
    have : baryC u v w q = 0 := by unfold baryC; rw [h0, zero_div]
    linarith
  have hab_ne_uw : s(a, b) ≠ s(u, w) := by
    intro heq
    have hq_uw : q ∈ openSeg u w := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hq_ab
      · rwa [openSeg_symm] at hq_ab
    have h0 := cross_eq_zero_of_mem_openSeg hq_uw
    have h0' : cross (u - w) (q - w) = 0 := by
      have : cross (u - w) (q - w) = -cross (w - u) (q - u) := by unfold cross; simp; ring
      rw [this, h0, neg_zero]
    have : baryB u v w q = 0 := by unfold baryB; rw [h0', zero_div]
    linarith
  rcases hy_zero with hyB0 | hyC0
  · rw [hyB0] at hy_sum hy_comb
    by_cases hyC0' : baryC u v w y = 0
    · have hyA1 : baryA u v w y = 1 := by linarith
      rw [hyC0', hyA1] at hy_comb; simp at hy_comb; exact hnot_u hy_comb.symm
    · have hyC_pos : 0 < baryC u v w y := lt_of_le_of_ne hyC_nn (Ne.symm hyC0')
      have hy_uw : y ∈ openSeg u w := ⟨baryC u v w y, hyC_pos, by linarith, by
        have h1 : 1 - baryC u v w y = baryA u v w y := by linarith
        rw [h1]; simpa using hy_comb.symm⟩
      exact Set.disjoint_left.mp (hval.no_crossing a b u w hab huw hab_ne_uw) hy_ab hy_uw
  · rw [hyC0] at hy_sum hy_comb
    by_cases hyB0' : baryB u v w y = 0
    · have hyA1 : baryA u v w y = 1 := by linarith
      rw [hyB0', hyA1] at hy_comb; simp at hy_comb; exact hnot_u hy_comb.symm
    · have hyB_pos : 0 < baryB u v w y := lt_of_le_of_ne hyB_nn (Ne.symm hyB0')
      have hy_uv : y ∈ openSeg u v := ⟨baryB u v w y, hyB_pos, by linarith, by
        have h1 : 1 - baryB u v w y = baryA u v w y := by linarith
        rw [h1]; simpa using hy_comb.symm⟩
      exact Set.disjoint_left.mp (hval.no_crossing a b u v hab huv hab_ne_uv) hy_ab hy_uv

def IsEmptyTri (V : Finset ℂ) (E' : Finset (Sym2 ℂ)) (a b c : ℂ) : Prop :=
  a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ 0 < cross (b - a) (c - a) ∧
  s(a, b) ∈ E' ∧ s(b, c) ∈ E' ∧ s(c, a) ∈ E' ∧
  (∀ x ∈ V, x ∈ closedTri a b c → x = a ∨ x = b ∨ x = c) ∧
  (∀ x y : ℂ, s(x, y) ∈ E' → Disjoint (openSeg x y) (openTri a b c))

lemma isEmptyTri_cycle {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} {a b c : ℂ}
    (h : IsEmptyTri V E' a b c) : IsEmptyTri V E' b c a := by
  obtain ⟨ha, hb, hc, hcr, hab, hbc, hca, hnov, hnoe⟩ := h
  refine ⟨hb, hc, ha, (cross_cycle a b c).1 ▸ hcr, hbc, hca, hab, ?_, ?_⟩
  · intro x hx hxtri
    rw [← (closedTri_perm a b c).1] at hxtri
    rcases hnov x hx hxtri with rfl | rfl | rfl <;> tauto
  · intro x y hxy
    rw [← (openTri_perm a b c).1]
    exact hnoe x y hxy

lemma cross_pos_of_ccwAngle_lt {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hlt : ccwAngle u v < ccwAngle u w) (hpi : ccwAngle u w < Real.pi) :
    0 < cross v w := by
  have hexp : Complex.exp (((ccwAngle u w - ccwAngle u v : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((ccwAngle v w : ℂ) * Complex.I) := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, exp_ccwAngle_mul_I hu hw,
      exp_ccwAngle_mul_I hu hv, exp_ccwAngle_mul_I hv hw]
    have hd : (u / (‖u‖ : ℂ)) ≠ 0 := div_ne_zero hu (by exact_mod_cast norm_ne_zero_iff.mpr hu)
    exact div_div_div_cancel_right₀ hd _ _
  have hdiv : Complex.exp (((ccwAngle v w - (ccwAngle u w - ccwAngle u v) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, ← hexp, div_self (Complex.exp_ne_zero _)]
  rcases (exp_real_mul_I_eq_one_iff _).mp hdiv with ⟨k, hreal⟩
  have hp := ccwAngle_pos u v
  have hp2 := ccwAngle_pos v w
  have hle2 := ccwAngle_le_two_pi v w
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith only [hreal, hp, hp2, hle2, hpi, hlt, Real.pi_pos]
  have hk_lt : (k : ℝ) < 1 := by nlinarith only [hreal, hp, hp2, hle2, hpi, hlt, Real.pi_pos]
  have hk0 : k = 0 := by
    have hk_gt' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_lt' : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  subst hk0
  have hlt_pi' : ccwAngle v w < Real.pi := by
    simp only [Int.cast_zero, zero_mul] at hreal
    linarith only [hreal, hp, hpi]
  exact (ccwAngle_lt_pi_iff hv hw).mp hlt_pi'

-- Step 1+2+3 of Fundamental Triangulation Lemma: the minimal-ccwAngle left neighbor forms an empty triangle!
lemma empty_tri_of_min_angle {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hmax : IsMaxValid V E')
    {u v w : ℂ} (huv : s(u, v) ∈ E') (hwV : w ∈ V) (hw_pos : 0 < cross (v - u) (w - u))
    (huwE : s(u, w) ∈ E')
    (hw_min : ∀ z ∈ V, 0 < cross (v - u) (z - u) → s(u, z) ∈ E' →
      ccwAngle (v - u) (w - u) ≤ ccwAngle (v - u) (z - u)) :
    IsEmptyTri V E' u v w := by
  have huV : u ∈ V := hmax.1.sub_verts _ huv u (Sym2.mem_mk_left u v)
  have hvV : v ∈ V := hmax.1.sub_verts _ huv v (Sym2.mem_mk_right u v)
  have hnc : cross (v - u) (w - u) ≠ 0 := hw_pos.ne'
  -- Step 1: no vertex of V lies in closedTri u v w \ {u, v, w}
  have hnoV_tri : ∀ z₀ ∈ V, z₀ ∈ closedTri u v w → z₀ = u ∨ z₀ = v ∨ z₀ = w := by
    intro z₀ hz₀V hz₀tri
    by_contra hnot3
    push Not at hnot3
    obtain ⟨hz₀u, hz₀v, hz₀w⟩ := hnot3
    obtain ⟨hA0, hB0, hC0⟩ := (mem_closedTri_iff hnc).mp hz₀tri
    have hz₀_not_uv : z₀ ∉ openSeg u v := hmax.1.no_vert_on_edge u v huv z₀ hz₀V
    have hz₀_not_uw : z₀ ∉ openSeg u w := hmax.1.no_vert_on_edge u w huwE z₀ hz₀V
    have hB0_pos : 0 < baryB u v w z₀ := by
      refine lt_of_le_of_ne hB0 (fun h0 => ?_)
      have hsum := bary_sum hnc z₀; have hcomb := bary_comb hnc z₀
      rw [← h0] at hsum hcomb
      have hA_pos : 0 < baryA u v w z₀ := by
        refine lt_of_le_of_ne hA0 (fun ha0 => hz₀w ?_)
        have hc1 : baryC u v w z₀ = 1 := by linarith
        rw [← ha0, hc1] at hcomb; simp at hcomb; exact hcomb.symm
      have hC_pos : 0 < baryC u v w z₀ := by
        refine lt_of_le_of_ne hC0 (fun hc0 => hz₀u ?_)
        have ha1 : baryA u v w z₀ = 1 := by linarith
        rw [← hc0, ha1] at hcomb; simp at hcomb; exact hcomb.symm
      exact hz₀_not_uw ⟨baryC u v w z₀, hC_pos, by linarith, by
        have h1 : 1 - baryC u v w z₀ = baryA u v w z₀ := by linarith
        rw [h1]; simpa using hcomb.symm⟩
    have hC0_pos : 0 < baryC u v w z₀ := by
      refine lt_of_le_of_ne hC0 (fun h0 => ?_)
      have hsum := bary_sum hnc z₀; have hcomb := bary_comb hnc z₀
      rw [← h0] at hsum hcomb
      have hA_pos : 0 < baryA u v w z₀ := by
        refine lt_of_le_of_ne hA0 (fun ha0 => hz₀v ?_)
        have hb1 : baryB u v w z₀ = 1 := by linarith
        rw [← ha0, hb1] at hcomb; simp at hcomb; exact hcomb.symm
      exact hz₀_not_uv ⟨baryB u v w z₀, hB0_pos, by linarith, by
        have h1 : 1 - baryB u v w z₀ = baryA u v w z₀ := by linarith
        rw [h1]; simpa using hcomb.symm⟩
    rcases shrink_to_first_vert hz₀V hz₀u with ⟨z, hzV, lam, hlam0, hlam1, hzu, hnoV_uz⟩
    have hz_eq : z = ((1 - lam : ℝ) : ℂ) * u + (lam : ℂ) * z₀ := by
      have : z = u + (lam : ℂ) * (z₀ - u) := by linear_combination hzu
      rw [this]; push_cast; ring
    have hself := bary_self hnc
    have haz := bary_affine (a := u) (b := v) (c := w) (p := u) (q := z₀) lam
    rw [hself.1.1, hself.1.2.1, hself.1.2.2] at haz
    have hzB : 0 < baryB u v w z := by rw [hz_eq, haz.2.1]; nlinarith
    have hzC : 0 < baryC u v w z := by rw [hz_eq, haz.2.2]; nlinarith
    have hz_pos_v : 0 < cross (v - u) (z - u) := by
      unfold baryC at hzC; exact (div_pos_iff_of_pos_right hw_pos).mp hzC
    have hz_pos_w : 0 < cross (z - u) (w - u) := by
      unfold baryB at hzB
      have h1 : cross (u - w) (z - w) = cross (z - u) (w - u) := by unfold cross; simp; ring
      rw [h1] at hzB; exact (div_pos_iff_of_pos_right hw_pos).mp hzB
    have huz_ne : u ≠ z := by intro h; subst h; simp [cross] at hz_pos_v
    have hcontra_nbr : ∀ x ∈ V, 0 < cross (v - u) (x - u) → 0 < cross (x - u) (w - u) →
        s(u, x) ∈ E' → False := by
      intro x hxV hxv hxw huxE
      have hle := hw_min x hxV hxv huxE
      have hlt := ccwAngle_lt_of_cross_pos hxv hxw hw_pos
      linarith
    by_cases huzE : s(u, z) ∈ E'
    · exact hcontra_nbr z hzV hz_pos_v hz_pos_w huzE
    · rcases first_crossing_edge hmax huV hzV huz_ne huzE hnoV_uz with
        ⟨a, b, habE, t₀, ht₀0, ht₀1, hq_ab, hnc_b, hnc_a, hnoE_uq⟩
      set q := ((1 - t₀ : ℝ) : ℂ) * u + (t₀ : ℂ) * z
      have haq := bary_affine (a := u) (b := v) (c := w) (p := u) (q := z) t₀
      rw [hself.1.1, hself.1.2.1, hself.1.2.2] at haq
      have hzA_nn : 0 ≤ baryA u v w z := by rw [hz_eq, haz.1]; nlinarith
      have hq_tri : q ∈ openTri u v w := (mem_openTri_iff hnc).mpr
        ⟨by rw [haq.1]; nlinarith, by rw [haq.2.1]; nlinarith, by rw [haq.2.2]; nlinarith⟩
      rcases hq_ab with ⟨s₀, hs₀0, hs₀1, hq_eq⟩
      have hqA_pos : 0 < baryA u v w q := ((mem_openTri_iff hnc).mp hq_tri).1
      have hqA_lin : (1 - s₀) * baryA u v w a + s₀ * baryA u v w b = baryA u v w q := by
        rw [← (bary_affine (a := u) (b := v) (c := w) s₀).1, ← hq_eq]
      have hstep : ∀ a' b' : ℂ, s(a', b') ∈ E' → q ∈ openSeg a' b' →
          cross (q - u) (b' - u) ≠ 0 → 0 < baryA u v w b' → False := by
        intro a' b' hab'E hq_ab' hnc' hb'A
        have hb'V : b' ∈ V := hmax.1.sub_verts _ hab'E b' (Sym2.mem_mk_right a' b')
        have hb'_tri : b' ∈ closedTri u v w :=
          endpoint_in_closedTri_of_baryA_pos hmax.1 huv huwE hab'E hnc hq_tri hq_ab' hb'A
        obtain ⟨_, hb'B_nn, hb'C_nn⟩ := (mem_closedTri_iff hnc).mp hb'_tri
        have hb'_ne_u : b' ≠ u := by intro h; subst h; simp [cross] at hnc'
        have hb'_ne_v : b' ≠ v := by intro h; subst h; linarith [hself.2.1.1]
        have hb'_ne_w : b' ≠ w := by intro h; subst h; linarith [hself.2.2.1]
        have hb'B_pos : 0 < baryB u v w b' := by
          refine lt_of_le_of_ne hb'B_nn (fun h0 => ?_)
          have hsum := bary_sum hnc b'; have hcomb := bary_comb hnc b'
          rw [← h0] at hsum hcomb
          have hC_pos : 0 < baryC u v w b' := by
            refine lt_of_le_of_ne hb'C_nn (fun hc0 => hb'_ne_u ?_)
            have ha1 : baryA u v w b' = 1 := by linarith
            rw [← hc0, ha1] at hcomb; simp at hcomb; exact hcomb.symm
          exact hmax.1.no_vert_on_edge u w huwE b' hb'V ⟨baryC u v w b', hC_pos, by linarith, by
            have h1 : 1 - baryC u v w b' = baryA u v w b' := by linarith
            rw [h1]; simpa using hcomb.symm⟩
        have hb'C_pos : 0 < baryC u v w b' := by
          refine lt_of_le_of_ne hb'C_nn (fun h0 => ?_)
          have hsum := bary_sum hnc b'; have hcomb := bary_comb hnc b'
          rw [← h0] at hsum hcomb
          exact hmax.1.no_vert_on_edge u v huv b' hb'V ⟨baryB u v w b', hb'B_pos, by linarith, by
            have h1 : 1 - baryB u v w b' = baryA u v w b' := by linarith
            rw [h1]; simpa using hcomb.symm⟩
        have hnoV_uq : ∀ c ∈ V, c ∉ openSeg u q := fun c hc hmem =>
          hnoV_uz c hc (openSeg_subset_openSeg_left ⟨t₀, ht₀0, ht₀1, rfl⟩ hmem)
        have hqV : q ∉ V := fun hq_in => hmax.1.no_vert_on_edge a' b' hab'E q hq_in hq_ab'
        have hnoE_qb' : ∀ c d : ℂ, s(c, d) ∈ E' → (openSeg c d ∩ insert q (openSeg q b')).Nonempty →
            cross (b' - q) (c - q) = 0 ∧ cross (b' - q) (d - q) = 0 := by
          intro c d hcdE ⟨r, hr_cd, hr_qb⟩
          have hr_ab' : r ∈ openSeg a' b' := by
            rcases Set.mem_insert_iff.mp hr_qb with rfl | hr_s
            · exact hq_ab'
            · exact openSeg_subset_openSeg hq_ab' hr_s
          have heq_e : s(c, d) = s(a', b') := by
            by_contra hne
            exact Set.disjoint_left.mp (hmax.1.no_crossing c d a' b' hcdE hab'E hne) hr_cd hr_ab'
          have ha'_col : cross (b' - q) (a' - q) = 0 := by
            rcases hq_ab' with ⟨s, _, _, hq'⟩
            have h1 : b' - q = ((1 - s : ℝ) : ℂ) * (b' - a') := by rw [hq']; push_cast; ring
            have h2 : a' - q = ((-s : ℝ) : ℂ) * (b' - a') := by rw [hq']; push_cast; ring
            rw [h1, h2, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
          rcases Sym2.eq_iff.mp heq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨ha'_col, cross_self _⟩
          · exact ⟨cross_self _, ha'_col⟩
        rcases exists_edge_in_tri hmax huV hb'V hnc' hnoV_uq hqV hnoE_uq hnoE_qb' with
          ⟨x, hxV, hxtri, hxu, _, _, huxE⟩
        rcases hxtri with ⟨la, lq, lb, hla, hlq, hlb, hsum, rfl⟩
        have hlqb : 0 < lq + lb := by
          by_contra h0
          have hlq0 : lq = 0 := by linarith
          have hlb0 : lb = 0 := by linarith
          have hla1 : la = 1 := by linarith
          apply hxu; rw [hla1, hlq0, hlb0]; simp
        have hqB_pos : 0 < baryB u v w q := ((mem_openTri_iff hnc).mp hq_tri).2.1
        have hqC_pos : 0 < baryC u v w q := ((mem_openTri_iff hnc).mp hq_tri).2.2
        have hxv : 0 < cross (v - u) ((la : ℂ) * u + (lq : ℂ) * q + (lb : ℂ) * b' - u) := by
          have h1 : cross (v - u) (q - u) > 0 := (div_pos_iff_of_pos_right hw_pos).mp hqC_pos
          have h2 : cross (v - u) (b' - u) > 0 := (div_pos_iff_of_pos_right hw_pos).mp hb'C_pos
          have hsub : (la : ℂ) * u + (lq : ℂ) * q + (lb : ℂ) * b' - u =
              (lq : ℂ) * (q - u) + (lb : ℂ) * (b' - u) := by
            have hs : (1 : ℂ) = (la : ℂ) + (lq : ℂ) + (lb : ℂ) := by exact_mod_cast hsum.symm
            have : (la : ℂ) * u + (lq : ℂ) * q + (lb : ℂ) * b' - u =
                (la : ℂ) * u + (lq : ℂ) * q + (lb : ℂ) * b' -
                  ((la : ℂ) + (lq : ℂ) + (lb : ℂ)) * u := by rw [← hs, one_mul]
            rw [this]; ring
          rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
          rcases lt_or_eq_of_le hlq with h | h
          · nlinarith only [h, hlb, h1, h2]
          · have hlb_pos : 0 < lb := by linarith
            nlinarith only [h, hlb_pos, h1, h2]
        have hxw : 0 < cross ((la : ℂ) * u + (lq : ℂ) * q + (lb : ℂ) * b' - u) (w - u) := by
          have h1 : cross (q - u) (w - u) > 0 := by
            unfold baryB at hqB_pos
            have : cross (u - w) (q - w) = cross (q - u) (w - u) := by unfold cross; simp; ring
            rw [this] at hqB_pos; exact (div_pos_iff_of_pos_right hw_pos).mp hqB_pos
          have h2 : cross (b' - u) (w - u) > 0 := by
            unfold baryB at hb'B_pos
            have : cross (u - w) (b' - w) = cross (b' - u) (w - u) := by unfold cross; simp; ring
            rw [this] at hb'B_pos; exact (div_pos_iff_of_pos_right hw_pos).mp hb'B_pos
          have hsub : (la : ℂ) * u + (lq : ℂ) * q + (lb : ℂ) * b' - u =
              (lq : ℂ) * (q - u) + (lb : ℂ) * (b' - u) := by
            have hs : (1 : ℂ) = (la : ℂ) + (lq : ℂ) + (lb : ℂ) := by exact_mod_cast hsum.symm
            have : (la : ℂ) * u + (lq : ℂ) * q + (lb : ℂ) * b' - u =
                (la : ℂ) * u + (lq : ℂ) * q + (lb : ℂ) * b' -
                  ((la : ℂ) + (lq : ℂ) + (lb : ℂ)) * u := by rw [← hs, one_mul]
            rw [this]; ring
          rw [hsub, cross_add_left, cross_smul_left, cross_smul_left]
          rcases lt_or_eq_of_le hlq with h | h
          · nlinarith only [h, hlb, h1, h2]
          · have hlb_pos : 0 < lb := by linarith
            nlinarith only [h, hlb_pos, h1, h2]
        exact hcontra_nbr _ hxV hxv hxw huxE
      by_cases hbA : 0 < baryA u v w b
      · exact hstep a b habE ⟨s₀, hs₀0, hs₀1, hq_eq⟩ hnc_b hbA
      · have haA : 0 < baryA u v w a := by nlinarith only [hs₀0, hs₀1, hqA_pos, hqA_lin, hbA]
        have hbaE : s(b, a) ∈ E' := by rwa [Sym2.eq_swap]
        have hq_ba : q ∈ openSeg b a := by rw [openSeg_symm]; exact ⟨s₀, hs₀0, hs₀1, hq_eq⟩
        exact hstep b a hbaE hq_ba hnc_a haA
  -- Step 2: no edge of E' intersects openTri u v w
  have hnoE_tri : ∀ x y : ℂ, s(x, y) ∈ E' → Disjoint (openSeg x y) (openTri u v w) := by
    intro x y hxyE
    rw [Set.disjoint_left]
    intro q hq_xy hq_tri
    have hqA_pos : 0 < baryA u v w q := ((mem_openTri_iff hnc).mp hq_tri).1
    have hqB_pos : 0 < baryB u v w q := ((mem_openTri_iff hnc).mp hq_tri).2.1
    have hqC_pos : 0 < baryC u v w q := ((mem_openTri_iff hnc).mp hq_tri).2.2
    rcases hq_xy with ⟨s₀, hs₀0, hs₀1, hq_eq⟩
    have hqA_lin : (1 - s₀) * baryA u v w x + s₀ * baryA u v w y = baryA u v w q := by
      rw [← (bary_affine (a := u) (b := v) (c := w) s₀).1, ← hq_eq]
    have hself := bary_self hnc
    have hstep2 : ∀ a' b' : ℂ, s(a', b') ∈ E' → q ∈ openSeg a' b' → 0 < baryA u v w b' → False := by
      intro a' b' hab'E hq_ab' hb'A
      have ha'V : a' ∈ V := hmax.1.sub_verts _ hab'E a' (Sym2.mem_mk_left a' b')
      have hb'V : b' ∈ V := hmax.1.sub_verts _ hab'E b' (Sym2.mem_mk_right a' b')
      have hb'_tri : b' ∈ closedTri u v w :=
        endpoint_in_closedTri_of_baryA_pos hmax.1 huv huwE hab'E hnc hq_tri hq_ab' hb'A
      have hb'_eq_u : b' = u := by
        rcases hnoV_tri b' hb'V hb'_tri with rfl | rfl | rfl
        · rfl
        · linarith [hself.2.1.1]
        · linarith [hself.2.2.1]
      subst b'
      rcases hq_ab' with ⟨s, hs0, hs1, hq_s⟩
      have ha'_sub : q - u = ((1 - s : ℝ) : ℂ) * (a' - u) := by rw [hq_s]; push_cast; ring
      have h1 : 0 < cross (v - u) (q - u) := (div_pos_iff_of_pos_right hw_pos).mp hqC_pos
      have h2 : 0 < cross (q - u) (w - u) := by
        unfold baryB at hqB_pos
        have : cross (u - w) (q - w) = cross (q - u) (w - u) := by unfold cross; simp; ring
        rw [this] at hqB_pos; exact (div_pos_iff_of_pos_right hw_pos).mp hqB_pos
      rw [ha'_sub, cross_smul_right] at h1
      rw [ha'_sub, cross_smul_left] at h2
      have ha'_v : 0 < cross (v - u) (a' - u) := (mul_pos_iff_of_pos_left (by linarith)).mp h1
      have ha'_w : 0 < cross (a' - u) (w - u) := (mul_pos_iff_of_pos_left (by linarith)).mp h2
      have hua'E : s(u, a') ∈ E' := by rwa [Sym2.eq_swap]
      have hle := hw_min a' ha'V ha'_v hua'E
      have hlt := ccwAngle_lt_of_cross_pos ha'_v ha'_w hw_pos
      linarith
    by_cases hyA : 0 < baryA u v w y
    · exact hstep2 x y hxyE ⟨s₀, hs₀0, hs₀1, hq_eq⟩ hyA
    · have hxA : 0 < baryA u v w x := by nlinarith only [hs₀0, hs₀1, hqA_pos, hqA_lin, hyA]
      have hyxE : s(y, x) ∈ E' := by rwa [Sym2.eq_swap]
      have hq_yx : q ∈ openSeg y x := by rw [openSeg_symm]; exact ⟨s₀, hs₀0, hs₀1, hq_eq⟩
      exact hstep2 y x hyxE hq_yx hxA
  -- Step 3: s(v, w) ∈ E'
  have hvw_ne : v ≠ w := by
    intro h; subst h; rw [cross_self] at hw_pos; linarith
  have hnoV_vw : ∀ c ∈ V, c ∉ openSeg v w := by
    rintro c hcV ⟨t, ht0, ht1, rfl⟩
    have htri : ((1 - t : ℝ) : ℂ) * v + (t : ℂ) * w ∈ closedTri u v w :=
      ⟨0, 1 - t, t, le_refl 0, by linarith, le_of_lt ht0, by ring, by simp⟩
    rcases hnoV_tri _ hcV htri with h | h | h
    · have h0 := cross_eq_zero_of_mem_openSeg ⟨t, ht0, ht1, h.symm⟩
      have : cross (w - v) (u - v) = cross (v - u) (w - u) := by unfold cross; simp; ring
      linarith
    · exact not_mem_openSeg_self_left v w hvw_ne ⟨t, ht0, ht1, h.symm⟩
    · exact not_mem_openSeg_self_right v w hvw_ne ⟨t, ht0, ht1, h.symm⟩
  have hvwE : s(v, w) ∈ E' := by
    by_contra hnot_vw
    rcases hmax.2 v hvV w hwV hvw_ne hnot_vw with ⟨c, hcV, hcseg⟩ | ⟨a, b, habE, ⟨p, hp_vw, hp_ab⟩⟩
    · exact hnoV_vw c hcV hcseg
    · have haV : a ∈ V := hmax.1.sub_verts _ habE a (Sym2.mem_mk_left a b)
      have hbV : b ∈ V := hmax.1.sub_verts _ habE b (Sym2.mem_mk_right a b)
      have hab_ne : a ≠ b := by
        have := hmax.1.no_loops _ habE; rwa [Sym2.mk_isDiag_iff] at this
      rcases hp_vw with ⟨tp, htp0, htp1, hp_vw_eq⟩
      have hself := bary_self hnc
      have hap := bary_affine (a := u) (b := v) (c := w) (p := v) (q := w) tp
      rw [hself.2.1.1, hself.2.1.2.1, hself.2.1.2.2, hself.2.2.1, hself.2.2.2.1, hself.2.2.2.2] at hap
      have hpA0 : baryA u v w p = 0 := by rw [hp_vw_eq, hap.1]; ring
      have hpB_pos : 0 < baryB u v w p := by rw [hp_vw_eq, hap.2.1]; linarith
      have hpC_pos : 0 < baryC u v w p := by rw [hp_vw_eq, hap.2.2]; linarith
      by_cases hA0 : baryA u v w a = 0 ∧ baryA u v w b = 0
      · have hcol_a : cross (w - v) (a - v) = 0 := by
          unfold baryA at hA0; exact (div_eq_zero_iff.mp hA0.1).resolve_right hnc
        have hcol_b : cross (w - v) (b - v) = 0 := by
          unfold baryA at hA0; exact (div_eq_zero_iff.mp hA0.2).resolve_right hnc
        have heq := openSeg_collinear_eq hvw_ne hab_ne ⟨p, ⟨tp, htp0, htp1, hp_vw_eq⟩, hp_ab⟩
          hcol_a hcol_b (hmax.1.no_vert_on_edge a b habE v hvV) (hmax.1.no_vert_on_edge a b habE w hwV)
          (hnoV_vw a haV) (hnoV_vw b hbV)
        exact hnot_vw (heq ▸ habE)
      · rcases hp_ab with ⟨sp, hsp0, hsp1, hp_ab_eq⟩
        have hpA_lin : (1 - sp) * baryA u v w a + sp * baryA u v w b = 0 := by
          rw [← (bary_affine (a := u) (b := v) (c := w) sp).1, ← hp_ab_eq]; exact hpA0
        have hex_pos : ∃ e_end : ℂ, 0 < baryA u v w e_end ∧ openSeg p e_end ⊆ openSeg a b := by
          by_cases hbA : 0 < baryA u v w b
          · exact ⟨b, hbA, openSeg_subset_openSeg ⟨sp, hsp0, hsp1, hp_ab_eq⟩⟩
          · have haA : 0 < baryA u v w a := by
              by_contra haA0; push Not at haA0 hbA
              have h1 : baryA u v w a = 0 := by nlinarith only [hsp0, hsp1, hpA_lin, haA0, hbA]
              have h2 : baryA u v w b = 0 := by nlinarith only [hsp0, hsp1, hpA_lin, haA0, hbA]
              exact hA0 ⟨h1, h2⟩
            refine ⟨a, haA, ?_⟩
            rw [openSeg_symm p a]
            exact openSeg_subset_openSeg_left ⟨sp, hsp0, hsp1, hp_ab_eq⟩
        rcases hex_pos with ⟨e_end, heA, hsub_ab⟩
        let dB := |baryB u v w e_end - baryB u v w p| + 1
        let dC := |baryC u v w e_end - baryC u v w p| + 1
        let ε := min (1 / 2) (min (baryB u v w p / (2 * dB)) (baryC u v w p / (2 * dC)))
        have hdB_pos : 0 < dB := by dsimp only [dB]; linarith [abs_nonneg (baryB u v w e_end - baryB u v w p)]
        have hdC_pos : 0 < dC := by dsimp only [dC]; linarith [abs_nonneg (baryC u v w e_end - baryC u v w p)]
        have hε_pos : 0 < ε := by
          dsimp only [ε]
          exact lt_min (by norm_num) (lt_min (div_pos hpB_pos (by linarith)) (div_pos hpC_pos (by linarith)))
        have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let q' := ((1 - ε : ℝ) : ℂ) * p + (ε : ℂ) * e_end
        have hq'_ab : q' ∈ openSeg a b := hsub_ab ⟨ε, hε_pos, hε_lt1, rfl⟩
        have haq' := bary_affine (a := u) (b := v) (c := w) (p := p) (q := e_end) ε
        have hq'A : 0 < baryA u v w q' := by rw [haq'.1, hpA0]; nlinarith
        have hq'B : 0 < baryB u v w q' := by
          rw [haq'.2.1]
          have hεB : ε ≤ baryB u v w p / (2 * dB) := (min_le_right _ _).trans (min_le_left _ _)
          have h1 : ε * dB ≤ baryB u v w p / 2 := by
            have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * dB)).mp hεB
            linarith
          have h2 : -(baryB u v w e_end - baryB u v w p) ≤ dB := by
            dsimp only [dB]; linarith [neg_le_abs (baryB u v w e_end - baryB u v w p)]
          nlinarith only [hε_pos, hpB_pos, h1, h2]
        have hq'C : 0 < baryC u v w q' := by
          rw [haq'.2.2]
          have hεC : ε ≤ baryC u v w p / (2 * dC) := (min_le_right _ _).trans (min_le_right _ _)
          have h1 : ε * dC ≤ baryC u v w p / 2 := by
            have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * dC)).mp hεC
            linarith
          have h2 : -(baryC u v w e_end - baryC u v w p) ≤ dC := by
            dsimp only [dC]; linarith [neg_le_abs (baryC u v w e_end - baryC u v w p)]
          nlinarith only [hε_pos, hpC_pos, h1, h2]
        exact Set.disjoint_left.mp (hnoE_tri a b habE) hq'_ab
          ((mem_openTri_iff hnc).mpr ⟨hq'A, hq'B, hq'C⟩)
  exact ⟨huV, hvV, hwV, hw_pos, huv, hvwE, by rwa [Sym2.eq_swap], hnoV_tri, hnoE_tri⟩

lemma empty_tri_unique {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hval : ValidGraph V E')
    {u v w w' : ℂ} (ht1 : IsEmptyTri V E' u v w) (ht2 : IsEmptyTri V E' u v w') : w = w' := by
  obtain ⟨_, _, hwV, hw_pos, _, _, hwu, _, hnoE⟩ := ht1
  obtain ⟨_, _, hw'V, hw'_pos, _, _, hw'u, _, hnoE'⟩ := ht2
  have huwE : s(u, w) ∈ E' := by rwa [Sym2.eq_swap] at hwu
  have huw'E : s(u, w') ∈ E' := by rwa [Sym2.eq_swap] at hw'u
  have hvu_ne : v - u ≠ 0 := by intro h; rw [h] at hw_pos; simp [cross] at hw_pos
  have hwu_ne : w - u ≠ 0 := by intro h; rw [h] at hw_pos; simp [cross] at hw_pos
  have hw'u_ne : w' - u ≠ 0 := by intro h; rw [h] at hw'_pos; simp [cross] at hw'_pos
  by_contra hne
  have hnot_lt : ∀ x y : ℂ, x ∈ V → y ∈ V → 0 < cross (v - u) (x - u) → 0 < cross (v - u) (y - u) →
      s(u, x) ∈ E' → (∀ a b, s(a, b) ∈ E' → Disjoint (openSeg a b) (openTri u v y)) →
      ccwAngle (v - u) (x - u) < ccwAngle (v - u) (y - u) → False := by
    intro x y _ _ hx_pos hy_pos huxE hnoEy hlt_ang
    have hxu_ne : x - u ≠ 0 := by intro h; rw [h] at hx_pos; simp [cross] at hx_pos
    have hyu_ne : y - u ≠ 0 := by intro h; rw [h] at hy_pos; simp [cross] at hy_pos
    have hlt_pi := (ccwAngle_lt_pi_iff hvu_ne hyu_ne).mpr hy_pos
    have hxy_pos := cross_pos_of_ccwAngle_lt hvu_ne hxu_ne hyu_ne hlt_ang hlt_pi
    have hnc' : cross (v - u) (y - u) ≠ 0 := hy_pos.ne'
    have hxB : 0 < baryB u v y x := by
      unfold baryB
      have : cross (u - y) (x - y) = cross (x - u) (y - u) := by unfold cross; simp; ring
      rw [this]; exact div_pos hxy_pos hy_pos
    have hxC : 0 < baryC u v y x := by unfold baryC; exact div_pos hx_pos hy_pos
    let t := min (1 / 2) (1 / (2 * (|baryA u v y x| + 1)))
    have ht_pos : 0 < t := by
      dsimp only [t]
      exact lt_min (by norm_num) (div_pos one_pos (by linarith [abs_nonneg (baryA u v y x)]))
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let p := ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * x
    have hself' := bary_self hnc'
    have hap := bary_affine (a := u) (b := v) (c := y) (p := u) (q := x) t
    rw [hself'.1.1, hself'.1.2.1, hself'.1.2.2] at hap
    have hpA : 0 < baryA u v y p := by
      rw [hap.1]
      have ht_le : t ≤ 1 / (2 * (|baryA u v y x| + 1)) := min_le_right _ _
      have hden : (0 : ℝ) < 2 * (|baryA u v y x| + 1) := by linarith [abs_nonneg (baryA u v y x)]
      have h1 : t * (|baryA u v y x| + 1) ≤ 1 / 2 := by
        have := (le_div_iff₀ hden).mp ht_le; linarith
      have h2 : -baryA u v y x ≤ |baryA u v y x| := neg_le_abs _
      nlinarith only [ht_pos, ht_lt1, h1, h2]
    have hpB : 0 < baryB u v y p := by rw [hap.2.1]; nlinarith only [ht_pos, hxB]
    have hpC : 0 < baryC u v y p := by rw [hap.2.2]; nlinarith only [ht_pos, hxC]
    exact Set.disjoint_left.mp (hnoEy u x huxE) ⟨t, ht_pos, ht_lt1, rfl⟩
      ((mem_openTri_iff hnc').mpr ⟨hpA, hpB, hpC⟩)
  rcases lt_trichotomy (ccwAngle (v - u) (w - u)) (ccwAngle (v - u) (w' - u)) with hlt | heq_ang | hgt
  · exact hnot_lt w w' hwV hw'V hw_pos hw'_pos huwE hnoE' hlt
  · have hexp_eq : (w - u) / (‖w - u‖ : ℂ) = (w' - u) / (‖w' - u‖ : ℂ) := by
      have h1 := exp_ccwAngle_mul_I hvu_ne hwu_ne
      have h2 := exp_ccwAngle_mul_I hvu_ne hw'u_ne
      rw [heq_ang] at h1
      have hd : ((v - u) / (‖v - u‖ : ℂ)) ≠ 0 :=
        div_ne_zero hvu_ne (by exact_mod_cast norm_ne_zero_iff.mpr hvu_ne)
      exact (div_left_inj₀ hd).mp (h1.symm.trans h2)
    have hnw_pos : 0 < ‖w - u‖ := norm_pos_iff.mpr hwu_ne
    have hnw'_pos : 0 < ‖w' - u‖ := norm_pos_iff.mpr hw'u_ne
    have hnw_ne : ‖w - u‖ ≠ ‖w' - u‖ := by
      intro hne_n
      rw [hne_n] at hexp_eq
      have h0 : (‖w' - u‖ : ℂ) ≠ 0 := by exact_mod_cast hnw'_pos.ne'
      have := (div_left_inj₀ h0).mp hexp_eq
      exact hne (by linear_combination this)
    rcases lt_or_gt_of_ne hnw_ne with hlt_n | hgt_n
    · have hw_on : w ∈ openSeg u w' := by
        refine ⟨‖w - u‖ / ‖w' - u‖, div_pos hnw_pos hnw'_pos, (div_lt_one hnw'_pos).mpr hlt_n, ?_⟩
        have h0 : (‖w - u‖ : ℂ) ≠ 0 := by exact_mod_cast hnw_pos.ne'
        have h1 : (‖w' - u‖ : ℂ) ≠ 0 := by exact_mod_cast hnw'_pos.ne'
        have h2 : w - u = ((‖w - u‖ : ℂ) / (‖w' - u‖ : ℂ)) * (w' - u) := by
          rw [div_eq_div_iff h0 h1] at hexp_eq
          field_simp [h1]; linear_combination hexp_eq
        push_cast; linear_combination h2
      exact hval.no_vert_on_edge u w' huw'E w hwV hw_on
    · have hw'_on : w' ∈ openSeg u w := by
        refine ⟨‖w' - u‖ / ‖w - u‖, div_pos hnw'_pos hnw_pos, (div_lt_one hnw_pos).mpr hgt_n, ?_⟩
        have h0 : (‖w - u‖ : ℂ) ≠ 0 := by exact_mod_cast hnw_pos.ne'
        have h1 : (‖w' - u‖ : ℂ) ≠ 0 := by exact_mod_cast hnw'_pos.ne'
        have h2 : w' - u = ((‖w' - u‖ : ℂ) / (‖w - u‖ : ℂ)) * (w - u) := by
          rw [div_eq_div_iff h0 h1] at hexp_eq
          field_simp [h0]; linear_combination hexp_eq.symm
        push_cast; linear_combination h2
      exact hval.no_vert_on_edge u w huwE w' hw'V hw'_on
  · exact hnot_lt w' w hw'V hwV hw'_pos hw_pos huw'E hnoE hgt

-- Sublemma 2 (Fundamental Triangulation Lemma):
lemma exists_unique_empty_tri {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hmax : IsMaxValid V E')
    {u v : ℂ} (huv : s(u, v) ∈ E') (hleft : ∃ z₀ ∈ V, 0 < cross (v - u) (z₀ - u)) :
    ∃! w : ℂ, IsEmptyTri V E' u v w := by
  classical
  let Nleft := V.filter (fun z => 0 < cross (v - u) (z - u) ∧ s(u, z) ∈ E')
  have hN_ne : Nleft.Nonempty := by
    rcases exists_nbr_left hmax huv hleft with ⟨z, hzV, hpos, huzE⟩
    exact ⟨z, Finset.mem_filter.mpr ⟨hzV, hpos, huzE⟩⟩
  obtain ⟨w, hwN, hw_min⟩ := Finset.exists_min_image Nleft (fun z => ccwAngle (v - u) (z - u)) hN_ne
  obtain ⟨hwV, hw_pos, huwE⟩ := Finset.mem_filter.mp hwN
  have ht := empty_tri_of_min_angle hmax huv hwV hw_pos huwE
    (fun z hzV hpos huz => hw_min z (Finset.mem_filter.mpr ⟨hzV, hpos, huz⟩))
  exact ⟨w, ht, fun w' hw' => empty_tri_unique hmax.1 hw' ht⟩

/-! ### 4.4: Reflection Symmetry, Face Map, Cyclic Sectors, and Hull Angle Bound -/

lemma cross_conj (u v : ℂ) : cross (star u) (star v) = -cross u v := by
  unfold cross
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma mem_openSeg_conj {a b p : ℂ} :
    star p ∈ openSeg (star a) (star b) ↔ p ∈ openSeg a b := by
  constructor <;> rintro ⟨t, ht0, ht1, heq⟩
  · refine ⟨t, ht0, ht1, ?_⟩
    have h1 := congrArg star heq
    simp only [star_add, star_mul', star_star] at h1
    simpa [Complex.star_def, Complex.conj_ofReal] using h1
  · refine ⟨t, ht0, ht1, ?_⟩
    rw [heq]
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]

lemma exists_nbr_right {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hmax : IsMaxValid V E')
    {u v : ℂ} (huv : s(u, v) ∈ E') (hright : ∃ z₀ ∈ V, cross (v - u) (z₀ - u) < 0) :
    ∃ z ∈ V, cross (v - u) (z - u) < 0 ∧ s(u, z) ∈ E' := by
  classical
  let V' := V.image (star : ℂ → ℂ)
  let E'' := E'.image (Sym2.map (star : ℂ → ℂ))
  have hmemE'' : ∀ a b : ℂ, s(a, b) ∈ E'' ↔ s(star a, star b) ∈ E' := by
    intro a b
    simp only [E'', Finset.mem_image]
    constructor
    · rintro ⟨e, he, hmap⟩
      induction e using Sym2.ind with
      | _ x y =>
        change s(star x, star y) = s(a, b) at hmap
        rw [Sym2.eq_iff] at hmap
        rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hx : star a = x := by rw [← h1, star_star]
          have hy : star b = y := by rw [← h2, star_star]
          rwa [hx, hy]
        · have hx : star a = y := by rw [← h2, star_star]
          have hy : star b = x := by rw [← h1, star_star]
          rw [hx, hy, Sym2.eq_swap]; exact he
    · intro h
      refine ⟨s(star a, star b), h, ?_⟩
      change s(star (star a), star (star b)) = s(a, b)
      simp only [star_star]
  have hmemV' : ∀ x : ℂ, x ∈ V' ↔ star x ∈ V := by
    intro x
    simp only [V', Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [star_star]
    · intro h; exact ⟨star x, h, star_star x⟩
  have hmax' : IsMaxValid V' E'' := by
    refine ⟨{
      sub_verts := by
        intro e he x hx
        induction e using Sym2.ind with
        | _ a b =>
          have hab := (hmemE'' a b).mp he
          rw [hmemV']
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact hmax.1.sub_verts _ hab _ (Sym2.mem_mk_left _ _)
          · exact hmax.1.sub_verts _ hab _ (Sym2.mem_mk_right _ _)
      no_loops := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hab := (hmemE'' a b).mp he
          have hne := hmax.1.no_loops _ hab
          rw [Sym2.mk_isDiag_iff] at hne ⊢
          exact fun h => hne (congrArg star h)
      no_vert_on_edge := by
        intro a b hab c hc hcseg
        have hab' := (hmemE'' a b).mp hab
        have hc' := (hmemV' c).mp hc
        exact hmax.1.no_vert_on_edge _ _ hab' _ hc' (mem_openSeg_conj.mpr hcseg)
      no_crossing := by
        intro a b c d hab hcd hne
        rw [Set.disjoint_left]
        intro p hp1 hp2
        have hab' := (hmemE'' a b).mp hab
        have hcd' := (hmemE'' c d).mp hcd
        have hne' : s(star a, star b) ≠ s(star c, star d) := by
          intro h; apply hne
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [star_injective h1, star_injective h2]
          · rw [star_injective h1, star_injective h2, Sym2.eq_swap]
        exact Set.disjoint_left.mp (hmax.1.no_crossing _ _ _ _ hab' hcd' hne')
          (mem_openSeg_conj.mpr hp1) (mem_openSeg_conj.mpr hp2)
    }, ?_⟩
    intro a ha b hb hab hnot
    have ha' := (hmemV' a).mp ha
    have hb' := (hmemV' b).mp hb
    have hab' : star a ≠ star b := fun h => hab (star_injective h)
    have hnot' : s(star a, star b) ∉ E' := fun h => hnot ((hmemE'' a b).mpr h)
    rcases hmax.2 _ ha' _ hb' hab' hnot' with ⟨c, hcV, hcseg⟩ | ⟨c, d, hcdE, ⟨p, hp1, hp2⟩⟩
    · left
      refine ⟨star c, (hmemV' (star c)).mpr (by rwa [star_star]), ?_⟩
      exact mem_openSeg_conj.mp (by rwa [star_star])
    · right
      refine ⟨star c, star d, (hmemE'' _ _).mpr (by simpa), ⟨star p, ?_, ?_⟩⟩
      · exact mem_openSeg_conj.mp (by rwa [star_star])
      · exact mem_openSeg_conj.mpr hp2
  have huv' : s(star u, star v) ∈ E'' := (hmemE'' _ _).mpr (by simpa)
  have hleft' : ∃ z₀' ∈ V', 0 < cross (star v - star u) (z₀' - star u) := by
    rcases hright with ⟨z₀, hz₀V, hz₀neg⟩
    refine ⟨star z₀, (hmemV' (star z₀)).mpr (by rwa [star_star]), ?_⟩
    rw [← star_sub, ← star_sub, cross_conj]; linarith
  rcases exists_nbr_left hmax' huv' hleft' with ⟨z', hz'V', hpos', huz'E''⟩
  refine ⟨star z', (hmemV' z').mp hz'V', ?_, ?_⟩
  · have h1 : cross (star v - star u) (z' - star u) = -cross (v - u) (star z' - u) := by
      have : z' = star (star z') := (star_star z').symm
      conv_lhs => rw [this, ← star_sub, ← star_sub, cross_conj]
    linarith
  · have := (hmemE'' (star u) z').mp huz'E''
    rwa [star_star] at this

lemma noncollinear_exists_off_line {V : Finset ℂ}
    (hnc : ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, cross (b - a) (c - a) ≠ 0)
    {u v : ℂ} (huv : u ≠ v) :
    ∃ z ∈ V, cross (v - u) (z - u) ≠ 0 := by
  by_contra h
  push Not at h
  rcases hnc with ⟨a, ha, b, hb, c, hc, hne⟩
  have hba0 : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hnsq : Complex.normSq (v - u) ≠ 0 := (Complex.normSq_pos.mpr hba0).ne'
  have hparam : ∀ z ∈ V, ∃ r : ℝ, z - u = (r : ℂ) * (v - u) := by
    intro z hz
    have hz0 := h z hz
    refine ⟨dot (v - u) (z - u) / Complex.normSq (v - u), ?_⟩
    unfold cross at hz0
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hnsq]; unfold dot
      simp only [Complex.sub_re, Complex.sub_im, Complex.normSq_apply] at hz0 ⊢
      linear_combination -(v.im - u.im) * hz0
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp [hnsq]; unfold dot
      simp only [Complex.sub_re, Complex.sub_im, Complex.normSq_apply] at hz0 ⊢
      linear_combination (v.re - u.re) * hz0
  rcases hparam a ha with ⟨ra, hra⟩
  rcases hparam b hb with ⟨rb, hrb⟩
  rcases hparam c hc with ⟨rc, hrc⟩
  have h1 : b - a = ((rb - ra : ℝ) : ℂ) * (v - u) := by push_cast; linear_combination hrb - hra
  have h2 : c - a = ((rc - ra : ℝ) : ℂ) * (v - u) := by push_cast; linear_combination hrc - hra
  rw [h1, h2, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero] at hne
  exact hne rfl

noncomputable def emptyTris (V : Finset ℂ) (E' : Finset (Sym2 ℂ)) : Finset (Finset ℂ) :=
  letI := Classical.propDecidable
  (V.powersetCard 3).filter (fun t => ∃ a b c : ℂ, t = {a, b, c} ∧ IsEmptyTri V E' a b c)

noncomputable def dirEdges (V : Finset ℂ) (E' : Finset (Sym2 ℂ)) : Finset (ℂ × ℂ) :=
  letI := Classical.propDecidable
  (V ×ˢ V).filter (fun p => s(p.1, p.2) ∈ E')

noncomputable def leftFace (V : Finset ℂ) (E' : Finset (Sym2 ℂ)) (p : ℂ × ℂ) : Option (Finset ℂ) :=
  letI := Classical.propDecidable
  if h : ∃ w : ℂ, IsEmptyTri V E' p.1 p.2 w then
    some {p.1, p.2, Classical.choose h}
  else none

lemma mem_dirEdges {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hval : ValidGraph V E') {u v : ℂ} :
    (u, v) ∈ dirEdges V E' ↔ s(u, v) ∈ E' := by
  classical
  unfold dirEdges
  simp only [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨hval.sub_verts _ h u (Sym2.mem_mk_left u v),
    hval.sub_verts _ h v (Sym2.mem_mk_right u v)⟩, h⟩⟩

lemma isEmptyTri_distinct {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} {a b c : ℂ}
    (h : IsEmptyTri V E' a b c) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  have hcr := h.2.2.2.1
  have hcyc := cross_cycle a b c
  refine ⟨?_, ?_, ?_⟩
  · intro heq; subst heq; simp [cross] at hcr
  · intro heq; subst heq; rw [hcyc.1] at hcr; simp [cross] at hcr
  · intro heq; subst heq; rw [hcyc.2] at hcr; simp [cross] at hcr

lemma emptyTri_card_three {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} {a b c : ℂ}
    (h : IsEmptyTri V E' a b c) : ({a, b, c} : Finset ℂ).card = 3 := by
  classical
  obtain ⟨hab, hbc, hca⟩ := isEmptyTri_distinct h
  rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hbc]

lemma mem_emptyTris_of_isEmptyTri {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} {a b c : ℂ}
    (h : IsEmptyTri V E' a b c) : ({a, b, c} : Finset ℂ) ∈ emptyTris V E' := by
  classical
  unfold emptyTris
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, emptyTri_card_three h⟩, a, b, c, rfl, h⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

lemma leftFace_eq_some_iff {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hval : ValidGraph V E')
    {u v : ℂ} {t : Finset ℂ} :
    leftFace V E' (u, v) = some t ↔ ∃ w : ℂ, IsEmptyTri V E' u v w ∧ t = {u, v, w} := by
  classical
  unfold leftFace
  by_cases h : ∃ w : ℂ, IsEmptyTri V E' u v w
  · simp only [h, ↓reduceDIte, Option.some.injEq]
    constructor
    · intro heq; exact ⟨Classical.choose h, Classical.choose_spec h, heq.symm⟩
    · rintro ⟨w, hw, rfl⟩
      have heq := empty_tri_unique hval (Classical.choose_spec h) hw
      rw [heq]
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨w, hw, _⟩; exact h ⟨w, hw⟩

lemma leftFace_eq_none_iff {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hmax : IsMaxValid V E')
    {u v : ℂ} (huv : s(u, v) ∈ E') :
    leftFace V E' (u, v) = none ↔ ∀ z ∈ V, cross (v - u) (z - u) ≤ 0 := by
  classical
  unfold leftFace
  constructor
  · intro hnone z hzV
    by_contra hpos
    push Not at hpos
    obtain ⟨w, hw, _⟩ := exists_unique_empty_tri hmax huv ⟨z, hzV, hpos⟩
    have hex : ∃ w, IsEmptyTri V E' u v w := ⟨w, hw⟩
    simp only [hex, ↓reduceDIte] at hnone
    exact Option.some_ne_none _ hnone
  · intro hle
    have hnot : ¬∃ w, IsEmptyTri V E' u v w := by
      rintro ⟨w, hw⟩
      linarith [hle w hw.2.2.1, hw.2.2.2.1]
    simp [hnot]

lemma leftFace_ne_swap {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hmax : IsMaxValid V E')
    (hnc : ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, cross (b - a) (c - a) ≠ 0)
    {u v : ℂ} (huv : s(u, v) ∈ E') :
    leftFace V E' (u, v) ≠ leftFace V E' (v, u) ∧
    ¬(leftFace V E' (u, v) = none ∧ leftFace V E' (v, u) = none) := by
  have hne_uv : u ≠ v := by
    have := hmax.1.no_loops _ huv; rwa [Sym2.mk_isDiag_iff] at this
  have hvu : s(v, u) ∈ E' := by rwa [Sym2.eq_swap]
  have hnot_both_none : ¬(leftFace V E' (u, v) = none ∧ leftFace V E' (v, u) = none) := by
    rintro ⟨h1, h2⟩
    rw [leftFace_eq_none_iff hmax huv] at h1
    rw [leftFace_eq_none_iff hmax hvu] at h2
    rcases noncollinear_exists_off_line hnc hne_uv with ⟨z, hzV, hz_ne⟩
    have hz1 := h1 z hzV
    have hz2 := h2 z hzV
    have hrev : cross (u - v) (z - v) = -cross (v - u) (z - u) := by unfold cross; simp; ring
    rcases lt_or_gt_of_ne hz_ne with h | h <;> linarith
  refine ⟨?_, hnot_both_none⟩
  intro heq
  cases hf : leftFace V E' (u, v) with
  | none => exact hnot_both_none ⟨hf, heq.symm.trans hf⟩
  | some t =>
    obtain ⟨w₁, hw₁, ht₁⟩ := (leftFace_eq_some_iff hmax.1).mp hf
    obtain ⟨w₂, hw₂, ht₂⟩ := (leftFace_eq_some_iff hmax.1).mp (heq.symm.trans hf)
    have hset : ({u, v, w₁} : Finset ℂ) = {v, u, w₂} := ht₁.symm.trans ht₂
    have hw1_in : w₁ ∈ ({v, u, w₂} : Finset ℂ) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
    obtain ⟨_, hvw1, hw1u⟩ := isEmptyTri_distinct hw₁
    have hw12 : w₁ = w₂ := by
      rcases hw1_in with h | h | h
      · exact absurd h.symm hvw1
      · exact absurd h hw1u
      · exact h
    subst hw12
    have h1 := hw₁.2.2.2.1
    have h2 := hw₂.2.2.2.1
    have hrev : cross (u - v) (w₁ - v) = -cross (v - u) (w₁ - u) := by unfold cross; simp; ring
    linarith

lemma dirEdges_fiber_emptyTri {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hval : ValidGraph V E')
    {a b c : ℂ} (ht : IsEmptyTri V E' a b c) :
    letI := Classical.propDecidable
    (dirEdges V E').filter (fun p => leftFace V E' p = some {a, b, c}) = {(a, b), (b, c), (c, a)} := by
  classical
  have hdec : (letI := Classical.propDecidable;
      (dirEdges V E').filter (fun p => leftFace V E' p = some {a, b, c})) =
      (dirEdges V E').filter (fun p => leftFace V E' p = some {a, b, c}) := by ext p; simp
  rw [hdec]
  have ht2 := isEmptyTri_cycle ht
  have ht3 := isEmptyTri_cycle ht2
  obtain ⟨hab, hbc, hca⟩ := isEmptyTri_distinct ht
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, mem_dirEdges hval, leftFace_eq_some_iff hval,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨_, z, hxyz, hset⟩
    obtain ⟨hxy, hyz, hzx⟩ := isEmptyTri_distinct hxyz
    have hx_in : x ∈ ({a, b, c} : Finset ℂ) := hset ▸ by simp
    have hy_in : y ∈ ({a, b, c} : Finset ℂ) := hset ▸ by simp
    have hz_in : z ∈ ({a, b, c} : Finset ℂ) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in hz_in
    have hcr1 := ht.2.2.2.1
    have hcr2 := hxyz.2.2.2.1
    rcases hx_in with hx | hx | hx <;>
    rcases hy_in with hy | hy | hy <;>
    rcases hz_in with hz | hz | hz <;>
    (rw [hx, hy] at hxy; rw [hy, hz] at hyz; rw [hz, hx] at hzx; rw [hx, hy, hz] at hcr2;
     try exact absurd rfl hxy;
     try exact absurd rfl hyz;
     try exact absurd rfl hzx)
    · exact Or.inl ⟨hx, hy⟩
    · have : cross (c - a) (b - a) = -cross (b - a) (c - a) := cross_anticomm _ _
      linarith
    · have : cross (a - b) (c - b) = -cross (b - a) (c - a) := by unfold cross; simp; ring
      linarith
    · exact Or.inr (Or.inl ⟨hx, hy⟩)
    · exact Or.inr (Or.inr ⟨hx, hy⟩)
    · have : cross (b - c) (a - c) = -cross (b - a) (c - a) := by unfold cross; simp; ring
      linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨ht.2.2.2.2.1, c, ht, rfl⟩
    · refine ⟨ht.2.2.2.2.2.1, a, ht2, ?_⟩
      ext z; simp; tauto
    · refine ⟨ht.2.2.2.2.2.2.1, b, ht3, ?_⟩
      ext z; simp; tauto

lemma dirEdges_fiber_card {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hval : ValidGraph V E')
    {t : Finset ℂ} (ht : t ∈ emptyTris V E') :
    letI := Classical.propDecidable
    ((dirEdges V E').filter (fun p => leftFace V E' p = some t)).card = 3 := by
  classical
  have hdec : (letI := Classical.propDecidable;
      ((dirEdges V E').filter (fun p => leftFace V E' p = some t)).card) =
      ((dirEdges V E').filter (fun p => leftFace V E' p = some t)).card := by congr 1; ext p; simp
  rw [hdec]
  unfold emptyTris at ht
  obtain ⟨_, a, b, c, rfl, habc⟩ := Finset.mem_filter.mp ht
  have hf := dirEdges_fiber_emptyTri hval habc
  have hdec2 : (dirEdges V E').filter (fun p => leftFace V E' p = some {a, b, c}) =
      {(a, b), (b, c), (c, a)} := by
    have h1 : (dirEdges V E').filter (fun p => leftFace V E' p = some {a, b, c}) =
        (letI := Classical.propDecidable; (dirEdges V E').filter (fun p => leftFace V E' p = some {a, b, c})) := by
      ext p; simp
    have h2 : (letI := Classical.propDecidable; ({(a, b), (b, c), (c, a)} : Finset (ℂ × ℂ))) =
        {(a, b), (b, c), (c, a)} := by ext p; simp
    exact h1.trans (hf.trans h2)
  rw [hdec2]
  obtain ⟨hab, hbc, hca⟩ := isEmptyTri_distinct habc
  rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
    Finset.card_pair (fun h => hbc (Prod.mk.inj h).1)]

/-! #### Cyclic neighbor ordering around a vertex v -/

noncomputable def nbrs (V : Finset ℂ) (E' : Finset (Sym2 ℂ)) (v : ℂ) : Finset ℂ :=
  letI := Classical.propDecidable
  V.filter (fun u => s(v, u) ∈ E')

lemma mem_nbrs {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hval : ValidGraph V E') {v u : ℂ} :
    u ∈ nbrs V E' v ↔ s(v, u) ∈ E' := by
  unfold nbrs
  let := Classical.propDecidable
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hval.sub_verts _ h u (Sym2.mem_mk_right v u), h⟩⟩

lemma mem_nbrs_vert {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} {v u : ℂ} (h : u ∈ nbrs V E' v) :
    u ∈ V := by
  unfold nbrs at h
  let := Classical.propDecidable
  exact (Finset.mem_filter.mp h).1

lemma arg_inj_on_nbrs {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hval : ValidGraph V E') (v : ℂ) :
    Set.InjOn (fun u => (u - v).arg) (nbrs V E' v : Set ℂ) := by
  intro u₁ hu₁ u₂ hu₂ harg
  dsimp only at harg
  have h1 : s(v, u₁) ∈ E' := (mem_nbrs hval).mp hu₁
  have h2 : s(v, u₂) ∈ E' := (mem_nbrs hval).mp hu₂
  have hv1 : v ≠ u₁ := by have := hval.no_loops _ h1; rwa [Sym2.mk_isDiag_iff] at this
  have hv2 : v ≠ u₂ := by have := hval.no_loops _ h2; rwa [Sym2.mk_isDiag_iff] at this
  have hne1 : u₁ - v ≠ 0 := sub_ne_zero.mpr hv1.symm
  have hne2 : u₂ - v ≠ 0 := sub_ne_zero.mpr hv2.symm
  have hu1V : u₁ ∈ V := hval.sub_verts _ h1 u₁ (Sym2.mem_mk_right v u₁)
  have hu2V : u₂ ∈ V := hval.sub_verts _ h2 u₂ (Sym2.mem_mk_right v u₂)
  by_contra hne
  have hexp : (u₁ - v) / (‖u₁ - v‖ : ℂ) = (u₂ - v) / (‖u₂ - v‖ : ℂ) := by
    have ha : (‖u₁ - v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hne1
    have hb : (‖u₂ - v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hne2
    have e1 : (u₁ - v) / (‖u₁ - v‖ : ℂ) = Complex.exp (((u₁ - v).arg : ℂ) * Complex.I) := by
      rw [div_eq_iff ha, mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
    have e2 : (u₂ - v) / (‖u₂ - v‖ : ℂ) = Complex.exp (((u₂ - v).arg : ℂ) * Complex.I) := by
      rw [div_eq_iff hb, mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
    rw [e1, e2, harg]
  have hn1 : 0 < ‖u₁ - v‖ := norm_pos_iff.mpr hne1
  have hn2 : 0 < ‖u₂ - v‖ := norm_pos_iff.mpr hne2
  have hn_ne : ‖u₁ - v‖ ≠ ‖u₂ - v‖ := by
    intro h; rw [h] at hexp
    have h0 : (‖u₂ - v‖ : ℂ) ≠ 0 := by exact_mod_cast hn2.ne'
    exact hne (by linear_combination (div_left_inj₀ h0).mp hexp)
  rcases lt_or_gt_of_ne hn_ne with hlt | hgt
  · have hon : u₁ ∈ openSeg v u₂ := by
      refine ⟨‖u₁ - v‖ / ‖u₂ - v‖, div_pos hn1 hn2, (div_lt_one hn2).mpr hlt, ?_⟩
      have h0 : (‖u₁ - v‖ : ℂ) ≠ 0 := by exact_mod_cast hn1.ne'
      have h1' : (‖u₂ - v‖ : ℂ) ≠ 0 := by exact_mod_cast hn2.ne'
      have h2' : u₁ - v = ((‖u₁ - v‖ : ℂ) / (‖u₂ - v‖ : ℂ)) * (u₂ - v) := by
        rw [div_eq_div_iff h0 h1'] at hexp; field_simp [h1']; linear_combination hexp
      push_cast; linear_combination h2'
    exact hval.no_vert_on_edge v u₂ h2 u₁ hu1V hon
  · have hon : u₂ ∈ openSeg v u₁ := by
      refine ⟨‖u₂ - v‖ / ‖u₁ - v‖, div_pos hn2 hn1, (div_lt_one hn1).mpr hgt, ?_⟩
      have h0 : (‖u₁ - v‖ : ℂ) ≠ 0 := by exact_mod_cast hn1.ne'
      have h1' : (‖u₂ - v‖ : ℂ) ≠ 0 := by exact_mod_cast hn2.ne'
      have h2' : u₂ - v = ((‖u₂ - v‖ : ℂ) / (‖u₁ - v‖ : ℂ)) * (u₁ - v) := by
        rw [div_eq_div_iff h0 h1'] at hexp; field_simp [h0]; linear_combination hexp.symm
      push_cast; linear_combination h2'
    exact hval.no_vert_on_edge v u₁ h1 u₂ hu2V hon

lemma mod_eq_of_lt' {a b : ℕ} (h : a < b) : Nat.mod a b = a := Nat.mod_eq_of_lt h
lemma mod_self' (a : ℕ) : Nat.mod a a = 0 := Nat.mod_self a

def nextFin {d : ℕ} (hd : 0 < d) (i : Fin d) : Fin d :=
  ⟨Nat.mod (i.val + 1) d, Nat.mod_lt _ hd⟩

lemma nextFin_bijective {d : ℕ} (hd : 0 < d) : Function.Bijective (nextFin hd) := by
  have hinj : Function.Injective (nextFin hd) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have hval : Nat.mod (a + 1) d = Nat.mod (b + 1) d := congrArg Fin.val heq
    apply Fin.ext; dsimp only
    by_cases ha1 : a + 1 < d <;> by_cases hb1 : b + 1 < d
    · rw [mod_eq_of_lt' ha1, mod_eq_of_lt' hb1] at hval; omega
    · have hb_eq : b + 1 = d := by omega
      rw [mod_eq_of_lt' ha1, hb_eq, mod_self'] at hval; omega
    · have ha_eq : a + 1 = d := by omega
      rw [ha_eq, mod_self', mod_eq_of_lt' hb1] at hval; omega
    · omega
  exact Finite.injective_iff_bijective.mp hinj

-- Ordered neighbors around v (given any bijection sorted by arg)
lemma exists_sorted_nbrs {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hval : ValidGraph V E') (v : ℂ) :
    ∃ u : Fin (nbrs V E' v).card → ℂ,
      (∀ i, u i ∈ nbrs V E' v) ∧
      Function.Injective u ∧
      (∀ w ∈ nbrs V E' v, ∃ i, u i = w) ∧
      (∀ i j : Fin (nbrs V E' v).card, i < j → (u i - v).arg < (u j - v).arg) := by
  classical
  let N := nbrs V E' v
  let A := N.image (fun x => (x - v).arg)
  have hinj := arg_inj_on_nbrs hval v
  have hAcard : A.card = N.card := Finset.card_image_of_injOn hinj
  let emb : Fin N.card ↪o ℝ := A.orderEmbOfFin hAcard
  have hex : ∀ i : Fin N.card, ∃ x ∈ N, (x - v).arg = emb i := fun i =>
    Finset.mem_image.mp (A.orderEmbOfFin_mem hAcard i)
  let u : Fin N.card → ℂ := fun i => Classical.choose (hex i)
  have hu_spec : ∀ i, u i ∈ N ∧ (u i - v).arg = emb i := fun i => Classical.choose_spec (hex i)
  refine ⟨u, fun i => (hu_spec i).1, ?_, ?_, ?_⟩
  · intro i j heq
    have h1 : emb i = emb j := by rw [← (hu_spec i).2, ← (hu_spec j).2, heq]
    exact emb.injective h1
  · intro w hw
    have hmem : (w - v).arg ∈ A := Finset.mem_image_of_mem _ hw
    let i := (A.orderIsoOfFin hAcard).symm ⟨(w - v).arg, hmem⟩
    have hi : emb i = (w - v).arg := by
      change ((A.orderIsoOfFin hAcard) i : ℝ) = (w - v).arg
      simp [i]
    refine ⟨i, hinj (hu_spec i).1 hw ((hu_spec i).2.trans hi)⟩
  · intro i j hij
    rw [(hu_spec i).2, (hu_spec j).2]
    exact emb.strictMono hij

-- Key cyclic sector theorem around a vertex v with deg ≥ 2
lemma cyclic_sectors_properties {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hmax : IsMaxValid V E')
    {v : ℂ} {d : ℕ} (hd2 : 2 ≤ d) (u : Fin d → ℂ)
    (hu_mem : ∀ i, u i ∈ nbrs V E' v) (hu_surj : ∀ w ∈ nbrs V E' v, ∃ i, u i = w)
    (hu_mono : ∀ i j : Fin d, i < j → (u i - v).arg < (u j - v).arg) :
    let hd0 : 0 < d := by omega
    let β := fun i : Fin d => ccwAngle (u i - v) (u (nextFin hd0 i) - v)
    (∑ i : Fin d, β i = 2 * Real.pi) ∧
    (∀ i : Fin d, β i < Real.pi →
      IsEmptyTri V E' v (u i) (u (nextFin hd0 i)) ∧
      leftFace V E' (v, u i) = some {v, u i, u (nextFin hd0 i)} ∧
      leftFace V E' (u (nextFin hd0 i), v) = some {v, u i, u (nextFin hd0 i)}) ∧
    (∀ i : Fin d, Real.pi ≤ β i →
      leftFace V E' (v, u i) = none ∧ leftFace V E' (u (nextFin hd0 i), v) = none) := by
  have hd0 : 0 < d := by omega
  let β := fun i : Fin d => ccwAngle (u i - v) (u (nextFin hd0 i) - v)
  have hne : ∀ i : Fin d, u i - v ≠ 0 := by
    intro i
    have hE : s(v, u i) ∈ E' := (mem_nbrs hmax.1).mp (hu_mem i)
    have hdiag := hmax.1.no_loops _ hE
    rw [Sym2.mk_isDiag_iff] at hdiag
    exact sub_ne_zero.mpr (Ne.symm hdiag)
  have hβ_lt : ∀ i : Fin d, i.val + 1 < d →
      β i = (u (nextFin hd0 i) - v).arg - (u i - v).arg := by
    intro i hi
    have hlt : i < nextFin hd0 i := by
      change i.val < Nat.mod (i.val + 1) d
      rw [mod_eq_of_lt' hi]; omega
    exact ccwAngle_of_arg_lt (hne i) (hne _) (hu_mono i _ hlt)
  have hβ_last : ∀ i : Fin d, i.val + 1 = d →
      β i = (u ⟨0, hd0⟩ - v).arg - (u i - v).arg + 2 * Real.pi := by
    intro i hi
    have hnxt : nextFin hd0 i = ⟨0, hd0⟩ := by
      apply Fin.ext; simp [nextFin, hi, mod_self']
    have hgt : (⟨0, hd0⟩ : Fin d) < i := by
      change 0 < i.val; omega
    dsimp only [β]; rw [hnxt]
    exact ccwAngle_of_arg_gt (hne i) (hne _) (hu_mono ⟨0, hd0⟩ i hgt)
  -- 1. Telescoping sum = 2π
  have hsum : ∑ i : Fin d, β i = 2 * Real.pi := by
    have htele : ∀ k : ℕ, (hk : k < d) →
        ∑ i ∈ (Finset.univ.filter (fun j : Fin d => j.val < k)), β i =
          (u ⟨k, hk⟩ - v).arg - (u ⟨0, hd0⟩ - v).arg := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : m < d := by omega
        have hsplit : Finset.univ.filter (fun j : Fin d => j.val < m + 1) =
            insert ⟨m, hm'⟩ (Finset.univ.filter (fun j : Fin d => j.val < m)) := by
          ext ⟨x, hx⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Fin.mk.injEq]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih hm', hβ_lt ⟨m, hm'⟩ hm]
        have hnxt : nextFin hd0 ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := by
          apply Fin.ext; simp [nextFin, mod_eq_of_lt' hm]
        rw [hnxt]; ring
    have hsplit_all : (Finset.univ : Finset (Fin d)) =
        insert ⟨d - 1, by omega⟩ (Finset.univ.filter (fun j : Fin d => j.val < d - 1)) := by
      ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.mk.injEq, true_iff]; omega
    rw [hsplit_all, Finset.sum_insert (by simp), htele (d - 1) (by omega),
      hβ_last ⟨d - 1, by omega⟩ (by change d - 1 + 1 = d; omega)]
    ring
  -- Helper: for EVERY i, j : Fin d, β i ≤ ccwAngle (u i - v) (u j - v)
  have hβ_min_fwd : ∀ i j : Fin d, β i ≤ ccwAngle (u i - v) (u j - v) := by
    intro i j
    by_cases hij : j = i
    · subst j
      have h2pi : ccwAngle (u i - v) (u i - v) = 2 * Real.pi := by
        rw [ccwAngle_eq_two_pi_iff (hne i) (hne i)]
        refine ⟨cross_self _, ?_⟩
        unfold dot
        have := Complex.normSq_pos.mpr (hne i)
        rw [Complex.normSq_apply] at this; linarith
      rw [h2pi]; exact ccwAngle_le_two_pi _ _
    by_cases hlast : i.val + 1 < d
    · rw [hβ_lt i hlast]
      have hnxt_val : (nextFin hd0 i).val = i.val + 1 := mod_eq_of_lt' hlast
      rcases lt_or_gt_of_ne hij with hjlt | hjgt
      · rw [ccwAngle_of_arg_gt (hne i) (hne j) (hu_mono j i hjlt)]
        have h1 := Complex.neg_pi_lt_arg (u j - v)
        have h2 := Complex.arg_le_pi (u (nextFin hd0 i) - v)
        linarith
      · rw [ccwAngle_of_arg_lt (hne i) (hne j) (hu_mono i j hjgt)]
        have hle_j : nextFin hd0 i ≤ j := by
          change (nextFin hd0 i).val ≤ j.val
          have : i.val < j.val := hjgt
          omega
        rcases eq_or_lt_of_le hle_j with heq | hlt
        · rw [heq]
        · linarith [hu_mono (nextFin hd0 i) j hlt]
    · have hi_eq : i.val + 1 = d := by omega
      rw [hβ_last i hi_eq]
      have hjlt : j < i := by
        have : j.val ≠ i.val := fun h => hij (Fin.ext h)
        change j.val < i.val; omega
      rw [ccwAngle_of_arg_gt (hne i) (hne j) (hu_mono j i hjlt)]
      have h0le : (⟨0, hd0⟩ : Fin d) ≤ j := Nat.zero_le j.val
      rcases eq_or_lt_of_le h0le with heq | hlt
      · rw [heq]
      · linarith [hu_mono ⟨0, hd0⟩ j hlt]
  -- Helper: for EVERY i, j : Fin d, β i ≤ ccwAngle (u j - v) (u (nextFin hd0 i) - v)
  have hβ_min_bwd : ∀ i j : Fin d, β i ≤ ccwAngle (u j - v) (u (nextFin hd0 i) - v) := by
    intro i j
    set w := nextFin hd0 i
    by_cases hjw : j = w
    · subst j
      have h2pi : ccwAngle (u w - v) (u w - v) = 2 * Real.pi := by
        rw [ccwAngle_eq_two_pi_iff (hne w) (hne w)]
        refine ⟨cross_self _, ?_⟩
        unfold dot
        have := Complex.normSq_pos.mpr (hne w)
        rw [Complex.normSq_apply] at this; linarith
      rw [h2pi]; exact ccwAngle_le_two_pi _ _
    by_cases hlast : i.val + 1 < d
    · rw [hβ_lt i hlast]
      have hw_val : w.val = i.val + 1 := mod_eq_of_lt' hlast
      rcases lt_or_gt_of_ne hjw with hjlt | hjgt
      · rw [ccwAngle_of_arg_lt (hne j) (hne w) (hu_mono j w hjlt)]
        have hj_le_i : j ≤ i := by
          change j.val ≤ i.val
          have : j.val < w.val := hjlt; omega
        rcases eq_or_lt_of_le hj_le_i with rfl | hlt
        · linarith
        · linarith [hu_mono j i hlt]
      · rw [ccwAngle_of_arg_gt (hne j) (hne w) (hu_mono w j hjgt)]
        have h1 := Complex.neg_pi_lt_arg (u i - v)
        have h2 := Complex.arg_le_pi (u j - v)
        linarith
    · have hi_eq : i.val + 1 = d := by omega
      rw [hβ_last i hi_eq]
      have hw0 : w = ⟨0, hd0⟩ := by apply Fin.ext; simp [w, nextFin, hi_eq, mod_self']
      rw [hw0] at hjw ⊢
      have h0lt : (⟨0, hd0⟩ : Fin d) < j := by
        change 0 < j.val
        have : j.val ≠ 0 := fun h => hjw (Fin.ext h)
        omega
      rw [ccwAngle_of_arg_gt (hne j) (hne ⟨0, hd0⟩) (hu_mono ⟨0, hd0⟩ j h0lt)]
      have hj_le_i : j ≤ i := by change j.val ≤ i.val; omega
      rcases eq_or_lt_of_le hj_le_i with rfl | hlt
      · linarith
      · linarith [hu_mono j i hlt]
  refine ⟨hsum, ?_, ?_⟩
  · intro i hlt
    have hvi : s(v, u i) ∈ E' := (mem_nbrs hmax.1).mp (hu_mem i)
    have hvw : s(v, u (nextFin hd0 i)) ∈ E' := (mem_nbrs hmax.1).mp (hu_mem (nextFin hd0 i))
    have hwV : u (nextFin hd0 i) ∈ V := mem_nbrs_vert (hu_mem (nextFin hd0 i))
    have hcr : 0 < cross (u i - v) (u (nextFin hd0 i) - v) :=
      (ccwAngle_lt_pi_iff (hne i) (hne (nextFin hd0 i))).mp hlt
    have ht : IsEmptyTri V E' v (u i) (u (nextFin hd0 i)) := by
      refine empty_tri_of_min_angle hmax hvi hwV hcr hvw ?_
      intro z hzV _ hvz
      obtain ⟨j, rfl⟩ := hu_surj z ((mem_nbrs hmax.1).mpr hvz)
      exact hβ_min_fwd i j
    have ht2 := isEmptyTri_cycle (isEmptyTri_cycle ht)
    refine ⟨ht, (leftFace_eq_some_iff hmax.1).mpr ⟨_, ht, rfl⟩,
      (leftFace_eq_some_iff hmax.1).mpr ⟨_, ht2, ?_⟩⟩
    ext x; simp; tauto
  · -- π ≤ β i ⇒ both leftFace (v, u i) and leftFace (u (nextFin i), v) are none!
    intro i hge
    have hvi : s(v, u i) ∈ E' := (mem_nbrs hmax.1).mp (hu_mem i)
    have hvw : s(v, u (nextFin hd0 i)) ∈ E' := (mem_nbrs hmax.1).mp (hu_mem (nextFin hd0 i))
    have hwv : s(u (nextFin hd0 i), v) ∈ E' := by rwa [Sym2.eq_swap]
    constructor
    · rw [leftFace_eq_none_iff hmax hvi]
      intro z hzV
      by_contra hpos; push Not at hpos
      rcases exists_nbr_left hmax hvi ⟨z, hzV, hpos⟩ with ⟨z', hz'V, hz'_pos, hvz'⟩
      obtain ⟨j, rfl⟩ := hu_surj z' ((mem_nbrs hmax.1).mpr hvz')
      have hlt := (ccwAngle_lt_pi_iff (hne i) (hne j)).mpr hz'_pos
      linarith [hβ_min_fwd i j]
    · rw [leftFace_eq_none_iff hmax hwv]
      intro z hzV
      by_contra hpos; push Not at hpos
      have hneg : cross (u (nextFin hd0 i) - v) (z - v) < 0 := by
        have : cross (v - u (nextFin hd0 i)) (z - u (nextFin hd0 i)) =
            -cross (u (nextFin hd0 i) - v) (z - v) := by unfold cross; simp; ring
        linarith
      rcases exists_nbr_right hmax hvw ⟨z, hzV, hneg⟩ with ⟨z', _, hz'_neg, hvz'⟩
      obtain ⟨j, rfl⟩ := hu_surj z' ((mem_nbrs hmax.1).mpr hvz')
      have hcr : 0 < cross (u j - v) (u (nextFin hd0 i) - v) := by
        rw [cross_anticomm]; linarith
      have hlt := (ccwAngle_lt_pi_iff (hne j) (hne (nextFin hd0 i))).mpr hcr
      linarith [hβ_min_bwd i j]

-- Universal angle sum over ANY subset S of emptyTris!
-- For every v ∈ V with deg ≥ 2, sum of sectorAngle over sectors whose face is in S equals
-- the sum of interior angles at v of triangles in S!
noncomputable def vertAngleIn (V : Finset ℂ) (E' : Finset (Sym2 ℂ))
    (S : Finset (Finset ℂ)) (v : ℂ) : ℝ :=
  letI := Classical.propDecidable
  ∑ u ∈ (nbrs V E' v).filter (fun u => ∃ t ∈ S, leftFace V E' (v, u) = some t),
    if h : ∃ w : ℂ, IsEmptyTri V E' v u w then ccwAngle (u - v) (Classical.choose h - v) else 0

lemma sum_vertAngleIn_eq_pi_mul_card {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hval : ValidGraph V E')
    (S : Finset (Finset ℂ)) (hS : S ⊆ emptyTris V E') :
    ∑ v ∈ V, vertAngleIn V E' S v = Real.pi * (S.card : ℝ) := by
  classical
  -- Rewrite LHS as sum over directed edges (v, u) with leftFace (v, u) ∈ S.image some!
  let D_S := (dirEdges V E').filter (fun p => ∃ t ∈ S, leftFace V E' p = some t)
  let ang : ℂ × ℂ → ℝ := fun p =>
    if h : ∃ w : ℂ, IsEmptyTri V E' p.1 p.2 w then ccwAngle (p.2 - p.1) (Classical.choose h - p.1) else 0
  have hlhs : ∑ v ∈ V, vertAngleIn V E' S v = ∑ p ∈ D_S, ang p := by
    have hdecomp : D_S = V.biUnion (fun v =>
        ((nbrs V E' v).filter (fun u => ∃ t ∈ S, leftFace V E' (v, u) = some t)).image (fun u => (v, u))) := by
      ext ⟨v, u⟩
      simp only [D_S, Finset.mem_filter, mem_dirEdges hval, Finset.mem_biUnion, Finset.mem_image,
        mem_nbrs hval, Prod.mk.injEq]
      constructor
      · rintro ⟨hvu, hS'⟩
        exact ⟨v, hval.sub_verts _ hvu v (Sym2.mem_mk_left v u), u, ⟨hvu, hS'⟩, rfl, rfl⟩
      · rintro ⟨v', _, u', ⟨hvu', hS'⟩, rfl, rfl⟩
        exact ⟨hvu', hS'⟩
    rw [hdecomp, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
      unfold vertAngleIn
      have hfilt_eq : (letI := Classical.propDecidable;
          (nbrs V E' v).filter (fun u => ∃ t ∈ S, leftFace V E' (v, u) = some t)) =
          (nbrs V E' v).filter (fun u => ∃ t ∈ S, leftFace V E' (v, u) = some t) := by ext p; simp
      rw [hfilt_eq]
    · intro v₁ _ v₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hlhs]
  -- Group D_S by leftFace p ∈ S.image some!
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => leftFace V E' p) (t := S.image some)]
  · rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    have htri_pi : ∀ t ∈ S, ∑ p ∈ D_S.filter (fun p => leftFace V E' p = some t), ang p = Real.pi := by
      intro t htS
      have htE : t ∈ emptyTris V E' := hS htS
      unfold emptyTris at htE
      obtain ⟨_, a, b, c, rfl, habc⟩ := Finset.mem_filter.mp htE
      have hfilt : D_S.filter (fun p => leftFace V E' p = some {a, b, c}) = {(a, b), (b, c), (c, a)} := by
        have hf := dirEdges_fiber_emptyTri hval habc
        have h1 : D_S.filter (fun p => leftFace V E' p = some {a, b, c}) =
            (letI := Classical.propDecidable;
              (dirEdges V E').filter (fun p => leftFace V E' p = some {a, b, c})) := by
          ext p
          simp only [D_S, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hp, _⟩, hf'⟩; exact ⟨hp, hf'⟩
          · rintro ⟨hp, hf'⟩; exact ⟨⟨hp, {a, b, c}, htS, hf'⟩, hf'⟩
        have h2 : (letI := Classical.propDecidable; ({(a, b), (b, c), (c, a)} : Finset (ℂ × ℂ))) =
            {(a, b), (b, c), (c, a)} := by ext p; simp
        exact h1.trans (hf.trans h2)
      rw [hfilt]
      obtain ⟨hab, hbc, hca⟩ := isEmptyTri_distinct habc
      rw [Finset.sum_insert (by simp [hab, hca.symm]),
        Finset.sum_pair (fun h => hbc (Prod.mk.inj h).1)]
      have ht2 := isEmptyTri_cycle habc
      have ht3 := isEmptyTri_cycle ht2
      have ha1 : ang (a, b) = ccwAngle (b - a) (c - a) := by
        have hex : ∃ w, IsEmptyTri V E' a b w := ⟨c, habc⟩
        simp only [ang, hex, ↓reduceDIte]
        rw [empty_tri_unique hval (Classical.choose_spec hex) habc]
      have ha2 : ang (b, c) = ccwAngle (c - b) (a - b) := by
        have hex : ∃ w, IsEmptyTri V E' b c w := ⟨a, ht2⟩
        simp only [ang, hex, ↓reduceDIte]
        rw [empty_tri_unique hval (Classical.choose_spec hex) ht2]
      have ha3 : ang (c, a) = ccwAngle (a - c) (b - c) := by
        have hex : ∃ w, IsEmptyTri V E' c a w := ⟨b, ht3⟩
        simp only [ang, hex, ↓reduceDIte]
        rw [empty_tri_unique hval (Classical.choose_spec hex) ht3]
      rw [ha1, ha2, ha3, ← add_assoc]
      exact tri_angle_sum habc.2.2.2.1
    rw [Finset.sum_congr rfl htri_pi, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · intro p hp
    obtain ⟨_, t, htS, hfp⟩ := Finset.mem_filter.mp hp
    rw [hfp]; exact Finset.mem_image_of_mem some htS

-- Hull vertices & hull directed edges bound: |𝒯| ≤ 2*n - h - 2 AND 3 ≤ h!
noncomputable def hullVerts (V : Finset ℂ) (E' : Finset (Sym2 ℂ)) : Finset ℂ :=
  letI := Classical.propDecidable
  V.filter (fun v => ∃ u ∈ V, s(v, u) ∈ E' ∧ leftFace V E' (v, u) = none)

lemma mem_hullVerts {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} {v : ℂ} :
    v ∈ hullVerts V E' ↔ v ∈ V ∧ ∃ u ∈ V, s(v, u) ∈ E' ∧ leftFace V E' (v, u) = none := by
  unfold hullVerts
  let := Classical.propDecidable
  exact Finset.mem_filter

lemma hull_bound {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hmax : IsMaxValid V E')
    (hVne : V.Nonempty) (hdeg3 : ∀ v ∈ V, 3 ≤ (nbrs V E' v).card) :
    let h := (hullVerts V E').card
    3 ≤ h ∧
    (letI := Classical.propDecidable;
      ((dirEdges V E').filter (fun p => leftFace V E' p = none)).card = h) ∧
    (emptyTris V E').card + h + 2 ≤ 2 * V.card := by
  classical
  have hvertex : ∀ v ∈ V,
      ((∀ u ∈ nbrs V E' v, leftFace V E' (v, u) ≠ none ∧ leftFace V E' (u, v) ≠ none) ∧
        vertAngleIn V E' (emptyTris V E') v = 2 * Real.pi) ∨
      (∃ u_out u_in : ℂ, u_out ∈ nbrs V E' v ∧ u_in ∈ nbrs V E' v ∧
        leftFace V E' (v, u_out) = none ∧ leftFace V E' (u_in, v) = none ∧
        (∀ u ∈ nbrs V E' v, leftFace V E' (v, u) = none → u = u_out) ∧
        (∀ u ∈ nbrs V E' v, leftFace V E' (u, v) = none → u = u_in) ∧
        Real.pi ≤ ccwAngle (u_out - v) (u_in - v) ∧
        ccwAngle (u_out - v) (u_in - v) < 2 * Real.pi ∧
        vertAngleIn V E' (emptyTris V E') v = 2 * Real.pi - ccwAngle (u_out - v) (u_in - v)) := by
    intro v hv
    have hd3 : 3 ≤ (nbrs V E' v).card := hdeg3 v hv
    set d := (nbrs V E' v).card
    have hd0 : 0 < d := by omega
    rcases exists_sorted_nbrs hmax.1 v with ⟨u, hu_mem, hu_inj, hu_surj, hu_mono⟩
    obtain ⟨hsum, hlt_tri, hge_none⟩ := cyclic_sectors_properties hmax (by omega) u hu_mem hu_surj hu_mono
    let β := fun i : Fin d => ccwAngle (u i - v) (u (nextFin hd0 i) - v)
    have hatmost1 : ∀ i₁ i₂ : Fin d, Real.pi ≤ β i₁ → Real.pi ≤ β i₂ → i₁ = i₂ := by
      intro i₁ i₂ h1 h2
      by_contra hne
      have hex3 : ∃ i₃ : Fin d, i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by
        have hlt : ({i₁, i₂} : Finset (Fin d)).card < (Finset.univ : Finset (Fin d)).card := by
          rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨i₃, _, hi3⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨i₃, by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi3; exact hi3⟩
      rcases hex3 with ⟨i₃, h31, h32⟩
      have hsub : ({i₁, i₂, i₃} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := β) hsub (fun i _ _ => le_of_lt (ccwAngle_pos _ _))
      rw [Finset.sum_insert (by simp [hne, h31.symm]), Finset.sum_pair h32.symm] at hle
      linarith [ccwAngle_pos (u i₃ - v) (u (nextFin hd0 i₃) - v)]
    have hvert_sum : vertAngleIn V E' (emptyTris V E') v =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => β i < Real.pi), β i := by
      unfold vertAngleIn
      have hfilt_eq : (letI := Classical.propDecidable;
          (nbrs V E' v).filter (fun x => ∃ t ∈ emptyTris V E', leftFace V E' (v, x) = some t)) =
          (Finset.univ.filter (fun i : Fin d => β i < Real.pi)).image u := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxN, t, _, hfx⟩
          obtain ⟨i, rfl⟩ := hu_surj x hxN
          refine ⟨i, ?_, rfl⟩
          by_contra hge; push Not at hge
          rw [(hge_none i hge).1] at hfx; exact Option.some_ne_none _ hfx.symm
        · rintro ⟨i, hlt, rfl⟩
          refine ⟨hu_mem i, {v, u i, u (nextFin hd0 i)},
            mem_emptyTris_of_isEmptyTri (hlt_tri i hlt).1, (hlt_tri i hlt).2.1⟩
      rw [hfilt_eq, Finset.sum_image (fun a _ b _ h => hu_inj h)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : β i < Real.pi := (Finset.mem_filter.mp hi).2
      have ht := (hlt_tri i hlt).1
      have hex : ∃ w, IsEmptyTri V E' v (u i) w := ⟨u (nextFin hd0 i), ht⟩
      simp only [hex, ↓reduceDIte]
      rw [empty_tri_unique hmax.1 (Classical.choose_spec hex) ht]
    by_cases hex_big : ∃ i : Fin d, Real.pi ≤ β i
    · right
      rcases hex_big with ⟨i₀, hi₀⟩
      have hlt_other : ∀ i : Fin d, i ≠ i₀ → β i < Real.pi := by
        intro i hne; by_contra hge; push Not at hge; exact hne (hatmost1 i i₀ hge hi₀)
      have hβ_lt_2pi : β i₀ < 2 * Real.pi := by
        have hex2 : ∃ i₁ : Fin d, i₁ ≠ i₀ := by
          have : ({i₀} : Finset (Fin d)).card < (Finset.univ : Finset (Fin d)).card := by
            simp [d]; omega
          obtain ⟨i₁, _, hi1⟩ := Finset.exists_mem_notMem_of_card_lt_card this
          exact ⟨i₁, by simpa using hi1⟩
        rcases hex2 with ⟨i₁, h10⟩
        have hsub : ({i₀, i₁} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := β) hsub (fun i _ _ => le_of_lt (ccwAngle_pos _ _))
        rw [Finset.sum_pair h10.symm] at hle
        linarith [ccwAngle_pos (u i₁ - v) (u (nextFin hd0 i₁) - v)]
      refine ⟨u i₀, u (nextFin hd0 i₀), hu_mem i₀, hu_mem (nextFin hd0 i₀),
        (hge_none i₀ hi₀).1, (hge_none i₀ hi₀).2, ?_, ?_, hi₀, hβ_lt_2pi, ?_⟩
      · intro x hxN hnone
        obtain ⟨i, rfl⟩ := hu_surj x hxN
        by_contra hne
        have hi_ne : i ≠ i₀ := fun h => hne (congrArg u h)
        rw [(hlt_tri i (hlt_other i hi_ne)).2.1] at hnone
        exact Option.some_ne_none _ hnone
      · intro x hxN hnone
        obtain ⟨j, rfl⟩ := hu_surj x hxN
        obtain ⟨i, hi_eq⟩ := (nextFin_bijective hd0).2 j
        subst hi_eq
        by_contra hne
        have hi_ne : i ≠ i₀ := fun h => hne (congrArg (fun k => u (nextFin hd0 k)) h)
        rw [(hlt_tri i (hlt_other i hi_ne)).2.2] at hnone
        exact Option.some_ne_none _ hnone
      · rw [hvert_sum]
        have hfilt : Finset.univ.filter (fun i : Fin d => β i < Real.pi) = Finset.univ.erase i₀ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          exact ⟨fun h h0 => by subst h0; linarith, hlt_other i⟩
        rw [hfilt]
        have := Finset.add_sum_erase Finset.univ β (Finset.mem_univ i₀)
        linarith
    · left
      push Not at hex_big
      refine ⟨?_, ?_⟩
      · intro x hxN
        obtain ⟨i, rfl⟩ := hu_surj x hxN
        obtain ⟨j, hj⟩ := (nextFin_bijective hd0).2 i
        refine ⟨?_, ?_⟩
        · rw [(hlt_tri i (hex_big i)).2.1]; exact Option.some_ne_none _
        · rw [← hj, (hlt_tri j (hex_big j)).2.2]; exact Option.some_ne_none _
      · rw [hvert_sum]
        have hfilt : Finset.univ.filter (fun i : Fin d => β i < Real.pi) = Finset.univ := by
          ext i; simp [hex_big i]
        rw [hfilt, hsum]
  -- Step B: hullVerts V E' is nonempty (pick lexicographically leftmost vertex!)
  have hH_ne : (hullVerts V E').Nonempty := by
    obtain ⟨v₁, hv₁V, hv₁_min⟩ := Finset.exists_min_image V (fun z => z.re) hVne
    let Vleft := V.filter (fun z => z.re = v₁.re)
    have hVl_ne : Vleft.Nonempty := ⟨v₁, Finset.mem_filter.mpr ⟨hv₁V, rfl⟩⟩
    obtain ⟨v₀, hv₀L, hv₀_min⟩ := Finset.exists_min_image Vleft (fun z => z.im) hVl_ne
    obtain ⟨hv₀V, hv₀_re⟩ := Finset.mem_filter.mp hv₀L
    have hd3 : 3 ≤ (nbrs V E' v₀).card := hdeg3 v₀ hv₀V
    set d := (nbrs V E' v₀).card
    have hd0 : 0 < d := by omega
    rcases exists_sorted_nbrs hmax.1 v₀ with ⟨u, hu_mem, _, hu_surj, hu_mono⟩
    obtain ⟨_, _, hge_none⟩ := cyclic_sectors_properties hmax (by omega) u hu_mem hu_surj hu_mono
    have harg_range : ∀ i : Fin d, -(Real.pi / 2) < (u i - v₀).arg ∧ (u i - v₀).arg ≤ Real.pi / 2 := by
      intro i
      have huV : u i ∈ V := mem_nbrs_vert (hu_mem i)
      have hre_le : v₀.re ≤ (u i).re := by rw [hv₀_re]; exact hv₁_min (u i) huV
      have hE : s(v₀, u i) ∈ E' := (mem_nbrs hmax.1).mp (hu_mem i)
      have hne_u : u i ≠ v₀ := by
        have := hmax.1.no_loops _ hE; rw [Sym2.mk_isDiag_iff] at this; exact Ne.symm this
      have hsub_re : 0 ≤ (u i - v₀).re := by simp; linarith
      rcases eq_or_lt_of_le hsub_re with hre0 | hre_pos
      · have hre_eq : (u i).re = v₁.re := by simp at hre0; linarith
        have him_le : v₀.im ≤ (u i).im := hv₀_min (u i) (Finset.mem_filter.mpr ⟨huV, hre_eq⟩)
        have him_ne : (u i).im ≠ v₀.im := by
          intro him0; exact hne_u (Complex.ext (by linarith) him0)
        have him_pos : 0 < (u i - v₀).im := by simp; exact lt_of_le_of_ne him_le him_ne.symm
        have harg_pi2 : (u i - v₀).arg = Real.pi / 2 := by
          rw [Complex.arg_eq_pi_div_two_iff]; exact ⟨hre0.symm, him_pos⟩
        rw [harg_pi2]; exact ⟨by linarith [Real.pi_pos], le_refl _⟩
      · have hcos_pos : 0 < Real.cos (u i - v₀).arg := by
          rw [Complex.cos_arg (sub_ne_zero.mpr hne_u)]
          exact div_pos hre_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_u))
        have hlt1 : -(Real.pi / 2) < (u i - v₀).arg := by
          by_contra hle; push Not at hle
          have h1 : Real.cos (u i - v₀).arg ≤ 0 := by
            have := Complex.neg_pi_lt_arg (u i - v₀)
            rw [← Real.cos_neg]
            exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
          linarith
        have hlt2 : (u i - v₀).arg < Real.pi / 2 := by
          by_contra hle; push Not at hle
          have h1 : Real.cos (u i - v₀).arg ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [Complex.arg_le_pi (u i - v₀), Real.pi_pos])
          linarith
        exact ⟨hlt1, le_of_lt hlt2⟩
    let ilast : Fin d := ⟨d - 1, by omega⟩
    have hnxt : nextFin hd0 ilast = ⟨0, hd0⟩ := by
      apply Fin.ext; simp [nextFin, ilast, Nat.sub_add_cancel hd0, mod_self']
    have hne_last : u ilast - v₀ ≠ 0 := by
      have := hmax.1.no_loops _ ((mem_nbrs hmax.1).mp (hu_mem ilast))
      rw [Sym2.mk_isDiag_iff] at this; exact sub_ne_zero.mpr (Ne.symm this)
    have hne_0 : u ⟨0, hd0⟩ - v₀ ≠ 0 := by
      have := hmax.1.no_loops _ ((mem_nbrs hmax.1).mp (hu_mem ⟨0, hd0⟩))
      rw [Sym2.mk_isDiag_iff] at this; exact sub_ne_zero.mpr (Ne.symm this)
    have hβ_big : Real.pi ≤ ccwAngle (u ilast - v₀) (u (nextFin hd0 ilast) - v₀) := by
      rw [hnxt, ccwAngle_of_arg_gt hne_last hne_0 (hu_mono ⟨0, hd0⟩ ilast (by change 0 < d - 1; omega))]
      linarith [(harg_range ⟨0, hd0⟩).1, (harg_range ilast).2]
    have hnone := (hge_none ilast hβ_big).1
    refine ⟨v₀, mem_hullVerts.mpr ⟨hv₀V, u ilast, mem_nbrs_vert (hu_mem ilast),
      (mem_nbrs hmax.1).mp (hu_mem ilast), hnone⟩⟩
  -- Step C: Define nextHull, prevHull, gapAngle on hullVerts V E'
  have hH_char : ∀ v ∈ hullVerts V E',
      ∃ u_out u_in : ℂ, u_out ∈ nbrs V E' v ∧ u_in ∈ nbrs V E' v ∧
        leftFace V E' (v, u_out) = none ∧ leftFace V E' (u_in, v) = none ∧
        (∀ u ∈ nbrs V E' v, leftFace V E' (v, u) = none → u = u_out) ∧
        (∀ u ∈ nbrs V E' v, leftFace V E' (u, v) = none → u = u_in) ∧
        Real.pi ≤ ccwAngle (u_out - v) (u_in - v) ∧
        ccwAngle (u_out - v) (u_in - v) < 2 * Real.pi ∧
        vertAngleIn V E' (emptyTris V E') v = 2 * Real.pi - ccwAngle (u_out - v) (u_in - v) := by
    intro v hvH
    obtain ⟨hvV, u, _, hvu, hnone⟩ := mem_hullVerts.mp hvH
    rcases hvertex v hvV with ⟨hall, _⟩ | hgood
    · exact absurd hnone (hall u ((mem_nbrs hmax.1).mpr hvu)).1
    · exact hgood
  let nextHull : ℂ → ℂ := fun v =>
    if h : v ∈ hullVerts V E' then Classical.choose (hH_char v h) else v
  let prevHull : ℂ → ℂ := fun v =>
    if h : v ∈ hullVerts V E' then Classical.choose (Classical.choose_spec (hH_char v h)) else v
  have hnext_spec : ∀ v ∈ hullVerts V E',
      nextHull v ∈ nbrs V E' v ∧ prevHull v ∈ nbrs V E' v ∧
      leftFace V E' (v, nextHull v) = none ∧ leftFace V E' (prevHull v, v) = none ∧
      (∀ u ∈ nbrs V E' v, leftFace V E' (v, u) = none → u = nextHull v) ∧
      (∀ u ∈ nbrs V E' v, leftFace V E' (u, v) = none → u = prevHull v) ∧
      Real.pi ≤ ccwAngle (nextHull v - v) (prevHull v - v) ∧
      ccwAngle (nextHull v - v) (prevHull v - v) < 2 * Real.pi ∧
      vertAngleIn V E' (emptyTris V E') v = 2 * Real.pi - ccwAngle (nextHull v - v) (prevHull v - v) := by
    intro v hv
    simp only [nextHull, prevHull, hv, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hH_char v hv))
  have hnext_mem : ∀ v ∈ hullVerts V E', nextHull v ∈ hullVerts V E' := by
    intro v hv
    have hs := hnext_spec v hv
    have huV : nextHull v ∈ V := mem_nbrs_vert hs.1
    have hvu : s(v, nextHull v) ∈ E' := (mem_nbrs hmax.1).mp hs.1
    have huv : s(nextHull v, v) ∈ E' := by rwa [Sym2.eq_swap]
    rcases hvertex (nextHull v) huV with ⟨hall, _⟩ | ⟨u_out, _, hu_outN, _, hu_out_none, _⟩
    · exact absurd hs.2.2.1 (hall v ((mem_nbrs hmax.1).mpr huv)).2
    · exact mem_hullVerts.mpr ⟨huV, u_out, mem_nbrs_vert hu_outN,
        (mem_nbrs hmax.1).mp hu_outN, hu_out_none⟩
  have hprev_next : ∀ v ∈ hullVerts V E', prevHull (nextHull v) = v := by
    intro v hv
    have hs := hnext_spec v hv
    have hnv := hnext_mem v hv
    have hns := hnext_spec (nextHull v) hnv
    have hvu : s(v, nextHull v) ∈ E' := (mem_nbrs hmax.1).mp hs.1
    have hvN : v ∈ nbrs V E' (nextHull v) := (mem_nbrs hmax.1).mpr (by rwa [Sym2.eq_swap])
    exact (hns.2.2.2.2.2.1 v hvN hs.2.2.1).symm
  have hcard_hull_edges :
      ((dirEdges V E').filter (fun p => leftFace V E' p = none)).card = (hullVerts V E').card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨v, u⟩ hp
      simp only [Finset.mem_filter, mem_dirEdges hmax.1] at hp
      exact mem_hullVerts.mpr ⟨hmax.1.sub_verts _ hp.1 v (Sym2.mem_mk_left v u),
        u, hmax.1.sub_verts _ hp.1 u (Sym2.mem_mk_right v u), hp.1, hp.2⟩
    · intro ⟨v₁, u₁⟩ hp₁ ⟨v₂, u₂⟩ hp₂ heq
      dsimp only at heq; subst heq
      simp only [Finset.mem_filter, mem_dirEdges hmax.1] at hp₁ hp₂
      have hvH : v₁ ∈ hullVerts V E' := mem_hullVerts.mpr
        ⟨hmax.1.sub_verts _ hp₁.1 v₁ (Sym2.mem_mk_left v₁ u₁),
         u₁, hmax.1.sub_verts _ hp₁.1 u₁ (Sym2.mem_mk_right v₁ u₁), hp₁.1, hp₁.2⟩
      have h1 := (hnext_spec v₁ hvH).2.2.2.2.1 u₁ ((mem_nbrs hmax.1).mpr hp₁.1) hp₁.2
      have h2 := (hnext_spec v₁ hvH).2.2.2.2.1 u₂ ((mem_nbrs hmax.1).mpr hp₂.1) hp₂.2
      exact Prod.ext rfl (h1.trans h2.symm)
    · intro v hvH
      have hs := hnext_spec v hvH
      exact ⟨(v, nextHull v), Finset.mem_filter.mpr ⟨(mem_dirEdges hmax.1).mpr
        ((mem_nbrs hmax.1).mp hs.1), hs.2.2.1⟩, rfl⟩
  -- Step D: Orbit cycle of v₀ ∈ hullVerts under nextHull ⇒ ∑_{v ∈ hullVerts} τ_v ≥ 2π!
  let τ : ℂ → ℝ := fun v => ccwAngle (nextHull v - v) (prevHull v - v) - Real.pi
  have hτ_nn : ∀ v ∈ hullVerts V E', 0 ≤ τ v := fun v hv => by
    dsimp only [τ]; linarith [(hnext_spec v hv).2.2.2.2.2.2.1]
  have hτ_lt_pi : ∀ v ∈ hullVerts V E', τ v < Real.pi := fun v hv => by
    dsimp only [τ]; linarith [(hnext_spec v hv).2.2.2.2.2.2.2.1]
  have hsum_τ_ge : 2 * Real.pi ≤ ∑ v ∈ hullVerts V E', τ v := by
    rcases hH_ne with ⟨v₀, hv₀H⟩
    have hiter_mem : ∀ k : ℕ, nextHull^[k] v₀ ∈ hullVerts V E' := by
      intro k; induction k with
      | zero => exact hv₀H
      | succ k ih => rw [Function.iterate_succ_apply' nextHull k v₀]; exact hnext_mem _ ih
    have hinj_H : Set.InjOn nextHull (hullVerts V E' : Set ℂ) := by
      intro a ha b hb hab
      rw [← hprev_next a ha, ← hprev_next b hb, hab]
    have hex_per : ∃ L : ℕ, 1 ≤ L ∧ nextHull^[L] v₀ = v₀ := by
      have hnotinj : ¬Set.InjOn (fun k : ℕ => nextHull^[k] v₀)
          (Finset.range ((hullVerts V E').card + 1) : Set ℕ) := by
        intro hinj
        have hle := Finset.card_le_card_of_injOn (fun k => nextHull^[k] v₀)
          (fun k _ => hiter_mem k) hinj
        rw [Finset.card_range] at hle; omega
      simp only [Set.InjOn, not_forall, Finset.mem_coe] at hnotinj
      rcases hnotinj with ⟨i, _, j, _, heq, hne⟩
      have hcancel : ∀ a b : ℕ, a < b → nextHull^[a] v₀ = nextHull^[b] v₀ →
          nextHull^[b - a] v₀ = v₀ := by
        intro a b hab heq'
        induction a generalizing b with
        | zero => simpa using heq'.symm
        | succ a ih =>
          have hb1 : 1 ≤ b := by omega
          have heq1 : nextHull (nextHull^[a] v₀) = nextHull (nextHull^[b - 1] v₀) := by
            rw [← Function.iterate_succ_apply' nextHull a v₀,
              ← Function.iterate_succ_apply' nextHull (b - 1) v₀,
              show (b - 1).succ = b by omega]
            exact heq'
          have heq2 : nextHull^[a] v₀ = nextHull^[b - 1] v₀ :=
            hinj_H (hiter_mem a) (hiter_mem (b - 1)) heq1
          have := ih (b - 1) (by omega) heq2
          rwa [show b - 1 - a = b - (a + 1) by omega] at this
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨j - i, by omega, hcancel i j hlt heq⟩
      · exact ⟨i - j, by omega, hcancel j i hgt heq.symm⟩
    let L := Nat.find hex_per
    have hL_spec := Nat.find_spec hex_per
    have hL1 : 1 ≤ L := hL_spec.1
    have hL_eq : nextHull^[L] v₀ = v₀ := hL_spec.2
    let c : Fin L → ℂ := fun k => nextHull^[k.val] v₀
    have hc_inj : Function.Injective c := by
      intro ⟨a, ha⟩ ⟨b, hb⟩ heq
      apply Fin.ext
      by_contra hne
      have hcancel : ∀ x y : ℕ, x < y → y < L → nextHull^[x] v₀ = nextHull^[y] v₀ → False := by
        intro x y hxy hyL hxy_eq
        have hper : nextHull^[y - x] v₀ = v₀ := by
          clear hyL
          induction x generalizing y with
          | zero => simpa using hxy_eq.symm
          | succ x ih =>
            have heq1 : nextHull (nextHull^[x] v₀) = nextHull (nextHull^[y - 1] v₀) := by
              rw [← Function.iterate_succ_apply' nextHull x v₀,
                ← Function.iterate_succ_apply' nextHull (y - 1) v₀,
                show (y - 1).succ = y by omega]
              exact hxy_eq
            have heq2 := hinj_H (hiter_mem x) (hiter_mem (y - 1)) heq1
            have := ih (y - 1) (by omega) heq2
            rwa [show y - 1 - x = y - (x + 1) by omega] at this
        exact Nat.find_min hex_per (show y - x < L by omega) ⟨by omega, hper⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcancel a b hlt hb heq
      · exact hcancel b a hgt ha heq.symm
    have hc_next : ∀ k : Fin L, nextHull (c k) = c (nextFin hL1 k) := by
      intro ⟨k, hk⟩
      simp only [c, nextFin]
      rw [← Function.iterate_succ_apply' nextHull k v₀]
      by_cases hk1 : k + 1 < L
      · rw [mod_eq_of_lt' hk1]
      · have : k.succ = L := by omega
        rw [show k + 1 = L by omega, mod_self', this, hL_eq]; rfl
    have hc_prev : ∀ k : Fin L, prevHull (c (nextFin hL1 k)) = c k := by
      intro k; rw [← hc_next k]; exact hprev_next (c k) (hiter_mem k.val)
    let evec : Fin L → ℂ := fun k => c (nextFin hL1 k) - c k
    have hevec_ne : ∀ k : Fin L, evec k ≠ 0 := by
      intro k
      have hE := (mem_nbrs hmax.1).mp (hnext_spec (c k) (hiter_mem k.val)).1
      rw [hc_next k] at hE
      have hdiag := hmax.1.no_loops _ hE
      rw [Sym2.mk_isDiag_iff] at hdiag
      exact sub_ne_zero.mpr (Ne.symm hdiag)
    let uvec : Fin L → ℂ := fun k => evec k / (‖evec k‖ : ℂ)
    have huvec_ne : ∀ k : Fin L, uvec k ≠ 0 := fun k =>
      div_ne_zero (hevec_ne k) (by exact_mod_cast norm_ne_zero_iff.mpr (hevec_ne k))
    have hexp_step : ∀ k : Fin L,
        Complex.exp ((τ (c (nextFin hL1 k)) : ℂ) * Complex.I) =
          uvec k / uvec (nextFin hL1 k) := by
      intro k
      dsimp only [τ]
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
      rw [hc_next (nextFin hL1 k), hc_prev k]
      have h1 : c (nextFin hL1 (nextFin hL1 k)) - c (nextFin hL1 k) = evec (nextFin hL1 k) := rfl
      have h2 : c k - c (nextFin hL1 k) = -evec k := by dsimp only [evec]; ring
      rw [h1, h2, exp_ccwAngle_mul_I (hevec_ne _) (neg_ne_zero.mpr (hevec_ne k)), norm_neg]
      dsimp only [uvec]
      ring
    have hexp_prod : Complex.exp (((∑ k : Fin L, τ (c k) : ℝ) : ℂ) * Complex.I) = 1 := by
      have hperm : ∑ k : Fin L, τ (c k) = ∑ k : Fin L, τ (c (nextFin hL1 k)) :=
        (Equiv.ofBijective (nextFin hL1) (nextFin_bijective hL1)).sum_comp (fun k => τ (c k)) |>.symm
      rw [hperm, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      simp_rw [hexp_step]
      rw [Finset.prod_div_distrib]
      have hperm2 : ∏ k : Fin L, uvec (nextFin hL1 k) = ∏ k : Fin L, uvec k :=
        (Equiv.ofBijective (nextFin hL1) (nextFin_bijective hL1)).prod_comp uvec
      rw [hperm2, div_self (Finset.prod_ne_zero_iff.mpr (fun k _ => huvec_ne k))]
    rcases (exp_real_mul_I_eq_one_iff _).mp hexp_prod with ⟨m, hm⟩
    have hsum_pos : 0 < ∑ k : Fin L, τ (c k) := by
      by_contra hle0; push Not at hle0
      have hall0 : ∀ k : Fin L, τ (c k) = 0 := by
        have h0 : ∑ k : Fin L, τ (c k) = 0 :=
          le_antisymm hle0 (Finset.sum_nonneg (fun k _ => hτ_nn (c k) (hiter_mem k.val)))
        intro k
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hτ_nn (c j) (hiter_mem j.val))).mp h0 k (Finset.mem_univ k)
      have hu_const : ∀ k : Fin L, uvec (nextFin hL1 k) = uvec k := by
        intro k
        have hstep := hexp_step k
        rw [hall0 (nextFin hL1 k)] at hstep
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hstep
        exact (eq_div_iff (huvec_ne _)).mp hstep |>.symm.trans (one_mul _) |>.symm
      have hu_all : ∀ k : Fin L, uvec k = uvec ⟨0, hL1⟩ := by
        intro ⟨k, hk⟩
        induction k with
        | zero => rfl
        | succ m ih =>
          have h1 := hu_const ⟨m, by omega⟩
          have hnxt : nextFin hL1 ⟨m, by omega⟩ = ⟨m + 1, hk⟩ := by
            apply Fin.ext; simp [nextFin, mod_eq_of_lt' hk]
          rw [hnxt] at h1
          exact h1.trans (ih (by omega))
      have hsum_e0 : ∑ k : Fin L, evec k = 0 := by
        have h1 : ∑ k : Fin L, evec k = (∑ k : Fin L, c (nextFin hL1 k)) - ∑ k : Fin L, c k := by
          dsimp only [evec]; rw [Finset.sum_sub_distrib]
        have hperm : ∑ k : Fin L, c (nextFin hL1 k) = ∑ k : Fin L, c k :=
          (Equiv.ofBijective (nextFin hL1) (nextFin_bijective hL1)).sum_comp c
        rw [h1, hperm, sub_self]
      have hsum_e_ne : ∑ k : Fin L, evec k ≠ 0 := by
        have hrew : ∀ k : Fin L, evec k = (‖evec k‖ : ℂ) * uvec ⟨0, hL1⟩ := by
          intro k; rw [← hu_all k]; dsimp only [uvec]
          have h0 : (‖evec k‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hevec_ne k)
          exact (mul_div_cancel₀ _ h0).symm
        rw [Finset.sum_congr rfl (fun k _ => hrew k), ← Finset.sum_mul, ← Complex.ofReal_sum]
        refine mul_ne_zero ?_ (huvec_ne ⟨0, hL1⟩)
        have hpos_s : 0 < ∑ k : Fin L, ‖evec k‖ := by
          refine Finset.sum_pos (fun k _ => norm_pos_iff.mpr (hevec_ne k)) ?_
          exact ⟨⟨0, hL1⟩, Finset.mem_univ _⟩
        exact_mod_cast hpos_s.ne'
      exact hsum_e_ne hsum_e0
    have hm_pos : 1 ≤ m := by
      have hm_gt : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
      have hm_gt' : (0 : ℤ) < m := by exact_mod_cast hm_gt
      omega
    have hcycle_ge : 2 * Real.pi ≤ ∑ k : Fin L, τ (c k) := by
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      nlinarith [Real.pi_pos]
    have hsub : (Finset.univ.image c) ⊆ hullVerts V E' := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact hiter_mem k.val
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v hv _ => hτ_nn v hv)
    rw [Finset.sum_image (fun a _ b _ h => hc_inj h)] at hle
    linarith
  have h3_le : 3 ≤ (hullVerts V E').card := by
    have hlt : ∑ v ∈ hullVerts V E', τ v < ((hullVerts V E').card : ℝ) * Real.pi := by
      calc ∑ v ∈ hullVerts V E', τ v < ∑ _v ∈ hullVerts V E', Real.pi :=
            Finset.sum_lt_sum_of_nonempty hH_ne hτ_lt_pi
        _ = ((hullVerts V E').card : ℝ) * Real.pi := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2lt : (2 : ℝ) < ((hullVerts V E').card : ℝ) := by nlinarith [Real.pi_pos]
    have h2lt' : 2 < (hullVerts V E').card := by exact_mod_cast h2lt
    omega
  have htri_bound : (emptyTris V E').card + (hullVerts V E').card + 2 ≤ 2 * V.card := by
    have hsum_all := sum_vertAngleIn_eq_pi_mul_card hmax.1 (emptyTris V E') subset_rfl
    have hH_sub : hullVerts V E' ⊆ V := fun v hv => (mem_hullVerts.mp hv).1
    have hsplit : ∑ v ∈ V, vertAngleIn V E' (emptyTris V E') v =
        (∑ v ∈ hullVerts V E', vertAngleIn V E' (emptyTris V E') v) +
        (∑ v ∈ V \ hullVerts V E', vertAngleIn V E' (emptyTris V E') v) :=
      (Finset.sum_sdiff hH_sub).symm.trans (add_comm _ _)
    have hsum_in : ∑ v ∈ V \ hullVerts V E', vertAngleIn V E' (emptyTris V E') v =
        ((V \ hullVerts V E').card : ℝ) * (2 * Real.pi) := by
      have heq : ∀ v ∈ V \ hullVerts V E', vertAngleIn V E' (emptyTris V E') v = 2 * Real.pi := by
        intro v hv
        obtain ⟨hvV, hvNotH⟩ := Finset.mem_sdiff.mp hv
        rcases hvertex v hvV with ⟨_, h2pi⟩ | ⟨u_out, _, hu_outN, _, hnone, _⟩
        · exact h2pi
        · exact absurd (mem_hullVerts.mpr ⟨hvV, u_out, mem_nbrs_vert hu_outN,
            (mem_nbrs hmax.1).mp hu_outN, hnone⟩) hvNotH
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
    have hsum_H : ∑ v ∈ hullVerts V E', vertAngleIn V E' (emptyTris V E') v =
        ((hullVerts V E').card : ℝ) * Real.pi - ∑ v ∈ hullVerts V E', τ v := by
      have heq : ∀ v ∈ hullVerts V E', vertAngleIn V E' (emptyTris V E') v = Real.pi - τ v := by
        intro v hv
        dsimp only [τ]
        linarith [(hnext_spec v hv).2.2.2.2.2.2.2.2]
      rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, hsum_in, hsum_H] at hsum_all
    have hcard_sdiff : (V \ hullVerts V E').card + (hullVerts V E').card = V.card :=
      Finset.card_sdiff_add_card_eq_card hH_sub
    have hcard_sdiffR : ((V \ hullVerts V E').card : ℝ) + ((hullVerts V E').card : ℝ) = (V.card : ℝ) := by
      exact_mod_cast hcard_sdiff
    have hineqR : ((emptyTris V E').card : ℝ) + ((hullVerts V E').card : ℝ) + 2 ≤ 2 * (V.card : ℝ) := by
      nlinarith [Real.pi_pos]
    exact_mod_cast hineqR
  have hdec : (letI := Classical.propDecidable;
      ((dirEdges V E').filter (fun p => leftFace V E' p = none)).card) =
      ((dirEdges V E').filter (fun p => leftFace V E' p = none)).card := by congr 1; ext p; simp
  exact ⟨h3_le, hdec.trans hcard_hull_edges, htri_bound⟩

/-! ### 4.5: Blue Dual Component, Euler Bound, and Boundary Peeling -/

-- Connected multigraph edge lower bound: any finite connected multigraph on S has at least |S| - 1 edges.
lemma connected_edge_card_ge {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (M : Finset β) (ends : β → Sym2 α)
    (v₀ : α) (hv₀ : v₀ ∈ S)
    (hsub : ∀ e ∈ M, ∀ z ∈ ends e, z ∈ S)
    (hconn : ∀ x ∈ S, Relation.ReflTransGen
      (fun a b => ∃ e ∈ M, ends e = s(a, b)) v₀ x) :
    S.card - 1 ≤ M.card := by
  have hcross : ∀ (C : Finset α), v₀ ∈ C → ∀ x,
      Relation.ReflTransGen (fun a b => ∃ e ∈ M, ends e = s(a, b)) v₀ x →
      x ∉ C → ∃ a ∈ C, ∃ b ∉ C, ∃ e ∈ M, ends e = s(a, b) := by
    intro C hvC x hpath
    induction hpath with
    | refl => intro hx; exact absurd hvC hx
    | @tail y z _ hstep ih =>
      intro hzC
      by_cases hyC : y ∈ C
      · rcases hstep with ⟨e, heM, hends⟩
        exact ⟨y, hyC, z, hzC, e, heM, hends⟩
      · exact ih hyC
  have hgrow : ∀ k : ℕ, 1 ≤ k → k ≤ S.card →
      ∃ C ⊆ S, ∃ T ⊆ M, C.card = k ∧ T.card + 1 = k ∧ v₀ ∈ C ∧
        (∀ e ∈ T, ∀ z ∈ ends e, z ∈ C) := by
    intro k hk1
    induction k with
    | zero => omega
    | succ m ih =>
      intro hmS
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨{v₀}, Finset.singleton_subset_iff.mpr hv₀, ∅, Finset.empty_subset _,
          Finset.card_singleton v₀, rfl, Finset.mem_singleton_self v₀, ?_⟩
        intro e he; exact absurd he (Finset.notMem_empty e)
      · obtain ⟨C, hCS, T, hTM, hCk, hTk, hvC, hTin⟩ := ih (by omega) (by omega)
        have hlt : C.card < S.card := by omega
        obtain ⟨x, hxS, hxC⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        obtain ⟨a, haC, b, hbC, e, heM, hends⟩ := hcross C hvC x (hconn x hxS) hxC
        have hbS : b ∈ S := hsub e heM b (hends ▸ Sym2.mem_mk_right a b)
        have heT : e ∉ T := fun h => hbC (hTin e h b (hends ▸ Sym2.mem_mk_right a b))
        refine ⟨insert b C, Finset.insert_subset hbS hCS, insert e T, Finset.insert_subset heM hTM,
          ?_, ?_, Finset.mem_insert_of_mem hvC, ?_⟩
        · rw [Finset.card_insert_of_notMem hbC, hCk]
        · rw [Finset.card_insert_of_notMem heT]; omega
        · intro e' he' z hz
          rcases Finset.mem_insert.mp he' with rfl | he'T
          · rw [hends, Sym2.mem_iff] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_insert_of_mem haC
            · exact Finset.mem_insert_self _ C
          · exact Finset.mem_insert_of_mem (hTin e' he'T z hz)
  have hS1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  obtain ⟨_, _, T, hTM, _, hTcard, _, _⟩ := hgrow S.card hS1 le_rfl
  have hle : T.card ≤ M.card := Finset.card_le_card hTM
  omega

-- Helper: leftFace is always either none or some t with t ∈ emptyTris.
lemma leftFace_eq_none_or_mem_emptyTris {V : Finset ℂ} {E' : Finset (Sym2 ℂ)}
    (hval : ValidGraph V E') (p : ℂ × ℂ) :
    leftFace V E' p = none ∨ ∃ t ∈ emptyTris V E', leftFace V E' p = some t := by
  by_cases h : leftFace V E' p = none
  · exact Or.inl h
  · rcases Option.ne_none_iff_exists'.mp h with ⟨t, ht⟩
    obtain ⟨z, hz, rfl⟩ := (leftFace_eq_some_iff hval).mp ht
    exact Or.inr ⟨{p.1, p.2, z}, mem_emptyTris_of_isEmptyTri hz, ht⟩

-- Dual adjacency across BLUE edges (edges in E' \ E).
def blueAdj (V : Finset ℂ) (E E' : Finset (Sym2 ℂ))
    (X Y : Option (Finset ℂ)) : Prop :=
  ∃ u v : ℂ, s(u, v) ∈ E' \ E ∧ leftFace V E' (u, v) = X ∧ leftFace V E' (v, u) = Y

lemma blueAdj_symm {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} {X Y : Option (Finset ℂ)}
    (h : blueAdj V E E' X Y) : blueAdj V E E' Y X := by
  rcases h with ⟨u, v, huv, h1, h2⟩
  exact ⟨v, u, by rwa [Sym2.eq_swap], h2, h1⟩

def isOutFace (V : Finset ℂ) (E E' : Finset (Sym2 ℂ)) (X : Option (Finset ℂ)) : Prop :=
  Relation.ReflTransGen (blueAdj V E E') none X

lemma isOutFace_none (V : Finset ℂ) (E E' : Finset (Sym2 ℂ)) :
    isOutFace V E E' none := Relation.ReflTransGen.refl

lemma isOutFace_iff_of_blueAdj {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)}
    {X Y : Option (Finset ℂ)} (h : blueAdj V E E' X Y) :
    isOutFace V E E' X ↔ isOutFace V E E' Y :=
  ⟨fun hx => Relation.ReflTransGen.tail hx h,
   fun hy => Relation.ReflTransGen.tail hy (blueAdj_symm h)⟩

noncomputable def outTris (V : Finset ℂ) (E E' : Finset (Sym2 ℂ)) : Finset (Finset ℂ) :=
  letI := Classical.propDecidable
  (emptyTris V E').filter (fun t => isOutFace V E E' (some t))

noncomputable def inTris (V : Finset ℂ) (E E' : Finset (Sym2 ℂ)) : Finset (Finset ℂ) :=
  letI := Classical.propDecidable
  (emptyTris V E').filter (fun t => ¬isOutFace V E E' (some t))

lemma mem_outTris {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} {t : Finset ℂ} :
    t ∈ outTris V E E' ↔ t ∈ emptyTris V E' ∧ isOutFace V E E' (some t) := by
  unfold outTris; simp

lemma mem_inTris {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} {t : Finset ℂ} :
    t ∈ inTris V E E' ↔ t ∈ emptyTris V E' ∧ ¬isOutFace V E E' (some t) := by
  unfold inTris; simp

noncomputable def outFaces (V : Finset ℂ) (E E' : Finset (Sym2 ℂ)) : Finset (Option (Finset ℂ)) :=
  letI := Classical.propDecidable
  insert none ((outTris V E E').image some)

lemma mem_outFaces_iff {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (hval : ValidGraph V E')
    {X : Option (Finset ℂ)} :
    X ∈ outFaces V E E' ↔ isOutFace V E E' X := by
  unfold outFaces
  simp only [Finset.mem_insert, Finset.mem_image, mem_outTris]
  constructor
  · rintro (rfl | ⟨t, ⟨_, ht⟩, rfl⟩)
    · exact isOutFace_none V E E'
    · exact ht
  · intro hX
    cases X with
    | none => exact Or.inl rfl
    | some t =>
      right
      refine ⟨t, ⟨?_, hX⟩, rfl⟩
      rcases Relation.ReflTransGen.cases_tail hX with h0 | ⟨Y, _, hstep⟩
      · exact absurd h0 (Option.some_ne_none t)
      · rcases hstep with ⟨u, v, _, _, hvu⟩
        rcases leftFace_eq_none_or_mem_emptyTris hval (v, u) with hnone | ⟨t', ht', hsome⟩
        · rw [hnone] at hvu; exact absurd hvu (Option.some_ne_none t).symm
        · rw [hsome] at hvu; exact Option.some.inj hvu ▸ ht'

noncomputable def edgeFaces (V : Finset ℂ) (E' : Finset (Sym2 ℂ)) :
    Sym2 ℂ → Sym2 (Option (Finset ℂ)) :=
  Sym2.lift ⟨fun u v => s(leftFace V E' (u, v), leftFace V E' (v, u)),
    fun _ _ => Sym2.eq_swap⟩

noncomputable def redDirOut (V : Finset ℂ) (E E' : Finset (Sym2 ℂ)) : Finset (ℂ × ℂ) :=
  letI := Classical.propDecidable
  (dirEdges V E).filter (fun p => isOutFace V E E' (leftFace V E' p))

lemma mem_redDirOut {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (hvalE : ValidGraph V E) {p : ℂ × ℂ} :
    p ∈ redDirOut V E E' ↔ s(p.1, p.2) ∈ E ∧ isOutFace V E E' (leftFace V E' p) := by
  unfold redDirOut
  simp only [Finset.mem_filter, mem_dirEdges hvalE]

-- Double-counting helper: |dirEdges V F| = 2 * |F| for any subset F ⊆ E'.
lemma dirEdges_card_eq_two_mul {V : Finset ℂ} {E' : Finset (Sym2 ℂ)} (hval : ValidGraph V E')
    {F : Finset (Sym2 ℂ)} (hF : F ⊆ E') :
    letI := Classical.propDecidable
    ((dirEdges V E').filter (fun p => s(p.1, p.2) ∈ F)).card = 2 * F.card := by
  classical
  let D := (dirEdges V E').filter (fun p => s(p.1, p.2) ∈ F)
  have hdec : (letI := Classical.propDecidable;
      ((dirEdges V E').filter (fun p => s(p.1, p.2) ∈ F)).card) = D.card := by
    congr 1; ext p; simp [D]
  rw [hdec, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℂ × ℂ => s(p.1, p.2))
    (t := F) (fun p hp => (Finset.mem_filter.mp hp).2)]
  have h2 : ∀ e ∈ F, (∑ _p ∈ D.filter (fun p => s(p.1, p.2) = e), (1 : ℕ)) = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have he' : s(a, b) ∈ E' := hF he
      have hab : a ≠ b := by
        have := hval.no_loops _ he'; rwa [Sym2.mk_isDiag_iff] at this
      have hfilt : D.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [D, Finset.mem_filter, mem_dirEdges hval, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hxy⟩; exact hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨he', he⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfilt, Finset.sum_pair (fun h => hab (Prod.mk.inj h).1)]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

-- Helper: partition cardinality by predicate
lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬p x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

-- Euler & inner-triangle bound via blue dual connected component.
lemma euler_out_bound {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)}
    (hmax : IsMaxValid V E') (hvalE : ValidGraph V E) (hEE' : E ⊆ E')
    (hVne : V.Nonempty) (hdeg3 : ∀ v ∈ V, 3 ≤ (nbrs V E' v).card) :
    (inTris V E E').card + (redDirOut V E E').card + 2 ≤ 2 * V.card ∧
    E.card + (redDirOut V E E').card + 3 ≤ 3 * V.card := by
  classical
  obtain ⟨_, hhull_card, htri_bound⟩ := hull_bound hmax hVne hdeg3
  -- Partition emptyTris into outTris and inTris
  have htri_split : (inTris V E E').card + (outTris V E E').card = (emptyTris V E').card := by
    have hdisj : Disjoint (inTris V E E') (outTris V E E') := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      exact (mem_inTris.mp ht1).2 (mem_outTris.mp ht2).2
    have hunion : inTris V E E' ∪ outTris V E E' = emptyTris V E' := by
      ext t; simp only [Finset.mem_union, mem_inTris, mem_outTris]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Blue edges touching outFaces
  let M_blue : Finset (Sym2 ℂ) :=
    (E' \ E).filter (fun e => ∀ X ∈ edgeFaces V E' e, isOutFace V E E' X)
  have hM_sub : M_blue ⊆ E' := fun e he => (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
  have hM_mem : ∀ u v : ℂ, s(u, v) ∈ M_blue ↔
      s(u, v) ∈ E' \ E ∧ isOutFace V E E' (leftFace V E' (u, v)) := by
    intro u v
    simp only [M_blue, Finset.mem_filter]
    constructor
    · rintro ⟨huv, hall⟩
      exact ⟨huv, hall _ (by change leftFace V E' (u, v) ∈ s(leftFace V E' (u, v), leftFace V E' (v, u)); exact Sym2.mem_mk_left _ _)⟩
    · rintro ⟨huv, hout⟩
      refine ⟨huv, fun X hX => ?_⟩
      change X ∈ s(leftFace V E' (u, v), leftFace V E' (v, u)) at hX
      rw [Sym2.mem_iff] at hX
      rcases hX with rfl | rfl
      · exact hout
      · exact (isOutFace_iff_of_blueAdj ⟨u, v, huv, rfl, rfl⟩).mp hout
  -- Step 1: |outTris| ≤ |M_blue| via connected_edge_card_ge on outFaces
  have hFout_le_M : (outTris V E E').card ≤ M_blue.card := by
    have hconn : ∀ X ∈ outFaces V E E', Relation.ReflTransGen
        (fun A B => ∃ e ∈ M_blue, edgeFaces V E' e = s(A, B)) none X := by
      intro X hX
      have hpath : isOutFace V E E' X := (mem_outFaces_iff hmax.1).mp hX
      clear hX
      induction hpath with
      | refl => exact Relation.ReflTransGen.refl
      | tail hpre hstep ih =>
        rcases hstep with ⟨u, v, huv, rfl, rfl⟩
        refine Relation.ReflTransGen.tail ih ⟨s(u, v), (hM_mem u v).mpr ⟨huv, hpre⟩, rfl⟩
    have hcard_ge := connected_edge_card_ge (outFaces V E E') M_blue (edgeFaces V E')
      none ((mem_outFaces_iff hmax.1).mpr (isOutFace_none V E E'))
      (fun e he X hX => (mem_outFaces_iff hmax.1).mpr ((Finset.mem_filter.mp he).2 X hX))
      hconn
    have hcard_outFaces : (outFaces V E E').card = (outTris V E E').card + 1 := by
      have hdec_of : outFaces V E E' = insert none ((outTris V E E').image some) := by
        unfold outFaces; ext X; simp
      have hnot : (none : Option (Finset ℂ)) ∉ (outTris V E E').image some := by simp
      rw [hdec_of, Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (Option.some_injective _)]
    omega
  -- Step 2: Double-count D_out = {p ∈ dirEdges V E' | isOutFace (leftFace p)}
  let D_out := (dirEdges V E').filter (fun p => isOutFace V E E' (leftFace V E' p))
  -- 2a: By face: D_out.card = h + 3 * outTris.card
  have hDout_face : D_out.card = (hullVerts V E').card + 3 * (outTris V E E').card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun p => leftFace V E' p) (t := outFaces V E E')
      (fun p hp => (mem_outFaces_iff hmax.1).mpr (Finset.mem_filter.mp hp).2)]
    have hdec_of : outFaces V E E' = insert none ((outTris V E E').image some) := by
      unfold outFaces; ext X; simp
    rw [hdec_of, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    have hnone_cnt : (∑ _p ∈ D_out.filter (fun p => leftFace V E' p = none), (1 : ℕ)) =
        (hullVerts V E').card := by
      rw [← Finset.card_eq_sum_ones]
      have hfilt : D_out.filter (fun p => leftFace V E' p = none) =
          (letI := Classical.propDecidable; (dirEdges V E').filter (fun p => leftFace V E' p = none)) := by
        ext p; simp only [D_out, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hp, _⟩, hn⟩; exact ⟨hp, hn⟩
        · rintro ⟨hp, hn⟩; exact ⟨⟨hp, hn ▸ isOutFace_none V E E'⟩, hn⟩
      rw [hfilt]; exact hhull_card
    have htri_cnt : ∀ t ∈ outTris V E E',
        (∑ _p ∈ D_out.filter (fun p => leftFace V E' p = some t), (1 : ℕ)) = 3 := by
      intro t ht
      rw [← Finset.card_eq_sum_ones]
      have hfilt : D_out.filter (fun p => leftFace V E' p = some t) =
          (letI := Classical.propDecidable; (dirEdges V E').filter (fun p => leftFace V E' p = some t)) := by
        ext p; simp only [D_out, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hp, _⟩, hs⟩; exact ⟨hp, hs⟩
        · rintro ⟨hp, hs⟩; exact ⟨⟨hp, hs ▸ (mem_outTris.mp ht).2⟩, hs⟩
      rw [hfilt]; exact dirEdges_fiber_card hmax.1 (mem_outTris.mp ht).1
    rw [hnone_cnt, Finset.sum_congr rfl htri_cnt, Finset.sum_const, smul_eq_mul, mul_comm]
  -- 2b: By edge color: D_out.card = redDirOut.card + 2 * M_blue.card
  have hDout_edge : D_out.card = (redDirOut V E E').card + 2 * M_blue.card := by
    let D_out_R := D_out.filter (fun p => s(p.1, p.2) ∈ E)
    let D_out_B := D_out.filter (fun p => s(p.1, p.2) ∉ E)
    have hpart : D_out.card = D_out_R.card + D_out_B.card :=
      (card_filter_add_not D_out (fun p => s(p.1, p.2) ∈ E)).symm
    have hR : D_out_R = redDirOut V E E' := by
      ext ⟨u, v⟩
      simp only [D_out_R, D_out, Finset.mem_filter, mem_dirEdges hmax.1, mem_redDirOut hvalE]
      exact ⟨fun ⟨⟨_, hout⟩, hE⟩ => ⟨hE, hout⟩, fun ⟨hE, hout⟩ => ⟨⟨hEE' hE, hout⟩, hE⟩⟩
    have hB : D_out_B = (letI := Classical.propDecidable;
        (dirEdges V E').filter (fun p => s(p.1, p.2) ∈ M_blue)) := by
      ext ⟨u, v⟩
      simp only [D_out_B, D_out, Finset.mem_filter, mem_dirEdges hmax.1, hM_mem, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨hE', hout⟩, hnotE⟩ => ⟨hE', ⟨hE', hnotE⟩, hout⟩,
        fun ⟨hE', ⟨_, hnotE⟩, hout⟩ => ⟨⟨hE', hout⟩, hnotE⟩⟩
    rw [hpart, hR, hB, dirEdges_card_eq_two_mul hmax.1 hM_sub]
  -- Combine Step 1 & Step 2 ⇒ inTris.card + redDirOut.card + 2 ≤ 2 * V.card
  have hin_bound : (inTris V E E').card + (redDirOut V E E').card + 2 ≤ 2 * V.card := by omega
  -- Step 3: D_in_R ⊆ D_in gives 2 * E.card - redDirOut.card ≤ 3 * inTris.card
  let D_in := (dirEdges V E').filter (fun p => ¬isOutFace V E E' (leftFace V E' p))
  have hDin_card : D_in.card = 3 * (inTris V E E').card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun p => leftFace V E' p) (t := (inTris V E E').image some)]
    · rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      have h3 : ∀ t ∈ inTris V E E',
          (∑ _p ∈ D_in.filter (fun p => leftFace V E' p = some t), (1 : ℕ)) = 3 := by
        intro t ht
        rw [← Finset.card_eq_sum_ones]
        have hfilt : D_in.filter (fun p => leftFace V E' p = some t) =
            (letI := Classical.propDecidable; (dirEdges V E').filter (fun p => leftFace V E' p = some t)) := by
          ext p; simp only [D_in, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hp, _⟩, hs⟩; exact ⟨hp, hs⟩
          · rintro ⟨hp, hs⟩; exact ⟨⟨hp, hs ▸ (mem_inTris.mp ht).2⟩, hs⟩
        rw [hfilt]; exact dirEdges_fiber_card hmax.1 (mem_inTris.mp ht).1
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro p hp
      have hnot : ¬isOutFace V E E' (leftFace V E' p) := (Finset.mem_filter.mp hp).2
      rcases leftFace_eq_none_or_mem_emptyTris hmax.1 p with hnone | ⟨t, ht, hsome⟩
      · exact absurd (hnone ▸ isOutFace_none V E E') hnot
      · rw [hsome]; exact Finset.mem_image_of_mem some (mem_inTris.mpr ⟨ht, hsome ▸ hnot⟩)
  let D_in_R := (dirEdges V E).filter (fun p => ¬isOutFace V E E' (leftFace V E' p))
  have hDinR_sub : D_in_R ⊆ D_in := by
    intro ⟨u, v⟩ hp
    simp only [D_in_R, D_in, Finset.mem_filter, mem_dirEdges hvalE, mem_dirEdges hmax.1] at hp ⊢
    exact ⟨hEE' hp.1, hp.2⟩
  have hDirE_split : (redDirOut V E E').card + D_in_R.card = (dirEdges V E).card := by
    have hdec : (redDirOut V E E').card =
        ((dirEdges V E).filter (fun p => isOutFace V E E' (leftFace V E' p))).card := by
      unfold redDirOut; congr 1
    rw [hdec]
    exact card_filter_add_not (dirEdges V E) (fun p => isOutFace V E E' (leftFace V E' p))
  have hDirE_card : (dirEdges V E).card = 2 * E.card := by
    have h1 : dirEdges V E = (letI := Classical.propDecidable;
        (dirEdges V E').filter (fun p => s(p.1, p.2) ∈ E)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, mem_dirEdges hvalE, mem_dirEdges hmax.1]
      exact ⟨fun h => ⟨hEE' h, h⟩, fun h => h.2⟩
    rw [h1, dirEdges_card_eq_two_mul hmax.1 hEE']
  have hDinR_le : D_in_R.card ≤ D_in.card := Finset.card_le_card hDinR_sub
  exact ⟨hin_bound, by omega⟩

-- Boundary vertices, RED edge classifications, and vertex-wise counts
noncomputable def boundVerts (V : Finset ℂ) (E E' : Finset (Sym2 ℂ)) : Finset ℂ :=
  letI := Classical.propDecidable
  V.filter (fun v => ∃ u ∈ nbrs V E' v, isOutFace V E E' (leftFace V E' (v, u)))

lemma mem_boundVerts {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} {v : ℂ} :
    v ∈ boundVerts V E E' ↔
      v ∈ V ∧ ∃ u ∈ nbrs V E' v, isOutFace V E E' (leftFace V E' (v, u)) := by
  unfold boundVerts; simp

noncomputable def dOutFwd (V : Finset ℂ) (E E' : Finset (Sym2 ℂ)) (v : ℂ) : ℕ :=
  letI := Classical.propDecidable
  ((nbrs V E v).filter (fun u => isOutFace V E E' (leftFace V E' (v, u)))).card

noncomputable def dOO (V : Finset ℂ) (E E' : Finset (Sym2 ℂ)) (v : ℂ) : ℕ :=
  letI := Classical.propDecidable
  ((nbrs V E v).filter (fun u =>
    isOutFace V E E' (leftFace V E' (v, u)) ∧ isOutFace V E E' (leftFace V E' (u, v)))).card

noncomputable def dOI (V : Finset ℂ) (E E' : Finset (Sym2 ℂ)) (v : ℂ) : ℕ :=
  letI := Classical.propDecidable
  ((nbrs V E v).filter (fun u =>
    (isOutFace V E E' (leftFace V E' (v, u)) ∧ ¬isOutFace V E E' (leftFace V E' (u, v))) ∨
    (¬isOutFace V E E' (leftFace V E' (v, u)) ∧ isOutFace V E E' (leftFace V E' (u, v))))).card

def prevFin {d : ℕ} (hd : 0 < d) (i : Fin d) : Fin d :=
  if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else ⟨d - 1, by omega⟩

lemma nextFin_prevFin {d : ℕ} (hd : 0 < d) (i : Fin d) :
    nextFin hd (prevFin hd i) = i := by
  apply Fin.ext
  unfold prevFin nextFin
  by_cases h : 0 < i.val
  · simp only [h, ↓reduceDIte]
    have h1 : i.val - 1 + 1 = i.val := by omega
    rw [h1, mod_eq_of_lt' i.isLt]
  · simp only [h, ↓reduceDIte]
    have h1 : d - 1 + 1 = d := by omega
    have h2 : i.val = 0 := by omega
    rw [h1, mod_self', h2]

lemma prevFin_nextFin {d : ℕ} (hd : 0 < d) (i : Fin d) :
    prevFin hd (nextFin hd i) = i := by
  have := (nextFin_bijective hd).1 (nextFin_prevFin hd (nextFin hd i))
  exact this

lemma prevFin_bijective {d : ℕ} (hd : 0 < d) : Function.Bijective (prevFin hd) :=
  ⟨fun a b h => by rw [← nextFin_prevFin hd a, ← nextFin_prevFin hd b, h],
   fun b => ⟨nextFin hd b, prevFin_nextFin hd b⟩⟩

-- Purely combinatorial cyclic Bool lemma on Fin r (r ≥ 3):
-- If at least one arc is true, then 5 * dOO + 3 * dOI ≥ 6.
lemma cyclic_bool_peel {r : ℕ} (hr3 : 3 ≤ r) (f : Fin r → Bool)
    (hex : ∃ a₀ : Fin r, f a₀ = true) :
    let hr0 : 0 < r := by omega
    let cOO := (Finset.univ.filter (fun a : Fin r => f a = true ∧ f (prevFin hr0 a) = true)).card
    let cOI := (Finset.univ.filter (fun a : Fin r =>
      (f a = true ∧ f (prevFin hr0 a) = false) ∨ (f a = false ∧ f (prevFin hr0 a) = true))).card
    6 ≤ 5 * cOO + 3 * cOI := by
  have hr0 : 0 < r := by omega
  let cOO := (Finset.univ.filter (fun a : Fin r => f a = true ∧ f (prevFin hr0 a) = true)).card
  let cOI := (Finset.univ.filter (fun a : Fin r =>
    (f a = true ∧ f (prevFin hr0 a) = false) ∨ (f a = false ∧ f (prevFin hr0 a) = true))).card
  let kOut := (Finset.univ.filter (fun a : Fin r => f a = true)).card
  have hk1 : 1 ≤ kOut := Finset.card_pos.mpr (let ⟨a₀, ha₀⟩ := hex; ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩)
  -- 2 * kOut = 2 * cOO + cOI
  have h2k : 2 * kOut = 2 * cOO + cOI := by
    have hk_prev : kOut = (Finset.univ.filter (fun a : Fin r => f (prevFin hr0 a) = true)).card := by
      refine Finset.card_bij (fun a _ => nextFin hr0 a) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rwa [prevFin_nextFin hr0 a]
      · intro a _ b _ h; exact (nextFin_bijective hr0).1 h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨prevFin hr0 b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, nextFin_prevFin hr0 b⟩
    have hsum1 : kOut = ∑ a : Fin r, if f a = true then 1 else 0 := by
      dsimp only [kOut]; rw [Finset.card_filter]
    have hsum2 : kOut = ∑ a : Fin r, if f (prevFin hr0 a) = true then 1 else 0 := by
      rw [hk_prev, Finset.card_filter]
    have hsumOO : cOO = ∑ a : Fin r, if f a = true ∧ f (prevFin hr0 a) = true then 1 else 0 := by
      dsimp only [cOO]; rw [Finset.card_filter]
    have hsumOI : cOI = ∑ a : Fin r,
        if (f a = true ∧ f (prevFin hr0 a) = false) ∨ (f a = false ∧ f (prevFin hr0 a) = true)
        then 1 else 0 := by
      dsimp only [cOI]; rw [Finset.card_filter]
    have hpt : ∀ a : Fin r,
        (if f a = true then 1 else 0) + (if f (prevFin hr0 a) = true then 1 else 0) =
        2 * (if f a = true ∧ f (prevFin hr0 a) = true then 1 else 0) +
        (if (f a = true ∧ f (prevFin hr0 a) = false) ∨ (f a = false ∧ f (prevFin hr0 a) = true)
          then 1 else 0) := by
      intro a; cases f a <;> cases f (prevFin hr0 a) <;> rfl
    calc 2 * kOut = kOut + kOut := by omega
      _ = ∑ a : Fin r, ((if f a = true then 1 else 0) + (if f (prevFin hr0 a) = true then 1 else 0)) := by
            rw [Finset.sum_add_distrib, ← hsum1, ← hsum2]
      _ = ∑ a : Fin r, (2 * (if f a = true ∧ f (prevFin hr0 a) = true then 1 else 0) +
            (if (f a = true ∧ f (prevFin hr0 a) = false) ∨ (f a = false ∧ f (prevFin hr0 a) = true)
              then 1 else 0)) := Finset.sum_congr rfl fun a _ => hpt a
      _ = 2 * cOO + cOI := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hsumOO, ← hsumOI]
  -- If cOI = 0 then f is constant = true, so kOut = r ≥ 3, hence cOO ≥ 3
  by_cases hcOI0 : cOI = 0
  · have hconst : ∀ a : Fin r, f a = f (prevFin hr0 a) := by
      intro a
      have ha_not : a ∉ Finset.univ.filter (fun b : Fin r =>
          (f b = true ∧ f (prevFin hr0 b) = false) ∨ (f b = false ∧ f (prevFin hr0 b) = true)) := by
        rw [Finset.card_eq_zero.mp hcOI0]; exact Finset.notMem_empty a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha_not
      cases h1 : f a <;> cases h2 : f (prevFin hr0 a) <;> simp_all
    have hstep : ∀ a : Fin r, f (nextFin hr0 a) = f a := fun a => by
      have := hconst (nextFin hr0 a); rwa [prevFin_nextFin hr0 a] at this
    have hall : ∀ a : Fin r, f a = true := by
      rcases hex with ⟨a₀, ha₀⟩
      have h0 : ∀ k : ℕ, f ((nextFin hr0)^[k] a₀) = true := by
        intro k; induction k with
        | zero => exact ha₀
        | succ k ih => rw [Function.iterate_succ_apply' (nextFin hr0) k a₀, hstep, ih]
      -- First reach 0 from a₀, then reach any a from 0
      have hiter_val : ∀ (x : Fin r) (k : ℕ), x.val + k < r →
          ((nextFin hr0)^[k] x).val = x.val + k := by
        intro x k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Function.iterate_succ_apply' (nextFin hr0) k x]
          have hval : ((nextFin hr0)^[k] x).val = x.val + k := ih (by omega)
          change Nat.mod (((nextFin hr0)^[k] x).val + 1) r = x.val + (k + 1)
          rw [hval, mod_eq_of_lt' (by omega)]; omega
      have hreach0 : f ⟨0, hr0⟩ = true := by
        by_cases ha0 : a₀.val = 0
        · have : a₀ = ⟨0, hr0⟩ := Fin.ext ha0; rwa [← this]
        · have h1 := h0 (r - a₀.val)
          have hlast : (nextFin hr0)^[r - a₀.val - 1] a₀ = ⟨r - 1, by omega⟩ := by
            apply Fin.ext; dsimp only
            rw [hiter_val a₀ (r - a₀.val - 1) (by omega)]; omega
          have hzero : (nextFin hr0)^[r - a₀.val] a₀ = ⟨0, hr0⟩ := by
            have hsucc : r - a₀.val = (r - a₀.val - 1).succ := by omega
            rw [hsucc, Function.iterate_succ_apply', hlast]
            apply Fin.ext; simp [nextFin, show r - 1 + 1 = r by omega, mod_self']
          rwa [hzero] at h1
      intro a
      have hfrom0 : ∀ k : ℕ, (hk : k < r) → f ⟨k, hk⟩ = true := by
        intro k
        induction k with
        | zero => intro _; exact hreach0
        | succ k ih =>
          intro hk
          have h1 := hstep ⟨k, by omega⟩
          have hnxt : nextFin hr0 ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
            apply Fin.ext; simp [nextFin, mod_eq_of_lt' hk]
          rw [hnxt] at h1
          exact h1.trans (ih (by omega))
      exact hfrom0 a.val a.isLt
    have hk_eq : kOut = r := by
      have : Finset.univ.filter (fun a : Fin r => f a = true) = Finset.univ := by
        ext a; simp [hall a]
      simp [kOut, this]
    omega
  · omega

-- Local RED-arc geometry & combinatorics around a single vertex v ∈ V with RED degree ≥ 3.
lemma red_arc_vertex_bound {V : Finset ℂ} {E' : Finset (Sym2 ℂ)}
    (hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 ≤ ‖x - y‖)
    (hmax : IsMaxValid V E') (hEE' : unitEdges V ⊆ E')
    {v : ℂ} (hvV : v ∈ V) (hdegR : 3 ≤ (nbrs V (unitEdges V) v).card) :
    (v ∉ boundVerts V (unitEdges V) E' →
      vertAngleIn V E' (inTris V (unitEdges V) E') v = 2 * Real.pi) ∧
    (v ∈ boundVerts V (unitEdges V) E' →
      1 ≤ dOutFwd V (unitEdges V) E' v ∧
      6 ≤ 5 * dOO V (unitEdges V) E' v + 3 * dOI V (unitEdges V) E' v ∧
      (((nbrs V (unitEdges V) v).card : ℝ) - (dOutFwd V (unitEdges V) E' v : ℝ)) * (Real.pi / 3) ≤
        vertAngleIn V E' (inTris V (unitEdges V) E') v) ∧
    (∀ w ∈ nbrs V (unitEdges V) v,
      isOutFace V (unitEdges V) E' (leftFace V E' (v, w)) →
        v ∈ boundVerts V (unitEdges V) E' ∧ w ∈ boundVerts V (unitEdges V) E') := by
  classical
  set E := unitEdges V
  have hvalE : ValidGraph V E := unitEdges_valid V hsep
  have hNR_sub : nbrs V E v ⊆ nbrs V E' v := fun w hw =>
    (mem_nbrs hmax.1).mpr (hEE' ((mem_nbrs hvalE).mp hw))
  set d := (nbrs V E' v).card
  have hd3 : 3 ≤ d := le_trans hdegR (Finset.card_le_card hNR_sub)
  have hd0 : 0 < d := by omega
  rcases exists_sorted_nbrs hmax.1 v with ⟨u, hu_mem, hu_inj, hu_surj, hu_mono⟩
  obtain ⟨hsum_β, hlt_tri, hge_none⟩ := cyclic_sectors_properties hmax (by omega) u hu_mem hu_surj hu_mono
  let β : Fin d → ℝ := fun i => ccwAngle (u i - v) (u (nextFin hd0 i) - v)
  have hne : ∀ i : Fin d, u i - v ≠ 0 := by
    intro i
    have hdiag := hmax.1.no_loops _ ((mem_nbrs hmax.1).mp (hu_mem i))
    rw [Sym2.mk_isDiag_iff] at hdiag
    exact sub_ne_zero.mpr (Ne.symm hdiag)
  -- Property 1: leftFace (u (nextFin i), v) = leftFace (v, u i) for every i : Fin d
  have hface_match : ∀ i : Fin d, leftFace V E' (u (nextFin hd0 i), v) = leftFace V E' (v, u i) := by
    intro i
    by_cases hlt : β i < Real.pi
    · rw [(hlt_tri i hlt).2.1, (hlt_tri i hlt).2.2]
    · push Not at hlt
      rw [(hge_none i hlt).1, (hge_none i hlt).2]
  -- Property 2: Across any BLUE ray u (nextFin i), sectorOut is invariant!
  let sectorOut : Fin d → Prop := fun i => isOutFace V E E' (leftFace V E' (v, u i))
  have hblue_step : ∀ i : Fin d, s(v, u (nextFin hd0 i)) ∉ E →
      (sectorOut (nextFin hd0 i) ↔ sectorOut i) := by
    intro i hnotE
    have hblue : s(v, u (nextFin hd0 i)) ∈ E' \ E :=
      Finset.mem_sdiff.mpr ⟨(mem_nbrs hmax.1).mp (hu_mem (nextFin hd0 i)), hnotE⟩
    have hadj : blueAdj V E E'
        (leftFace V E' (v, u (nextFin hd0 i)))
        (leftFace V E' (u (nextFin hd0 i), v)) :=
      ⟨v, u (nextFin hd0 i), hblue, rfl, rfl⟩
    have hiff := isOutFace_iff_of_blueAdj hadj
    rw [hface_match i] at hiff
    exact hiff
  -- Express vertAngleIn V E' (inTris V E E') v as sum of β i over ¬sectorOut i
  have hvert_in : vertAngleIn V E' (inTris V E E') v =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬sectorOut i), β i := by
    unfold vertAngleIn
    have hfilt_eq : (letI := Classical.propDecidable;
        (nbrs V E' v).filter (fun x => ∃ t ∈ inTris V E E', leftFace V E' (v, x) = some t)) =
        (Finset.univ.filter (fun i : Fin d => ¬sectorOut i)).image u := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, mem_inTris]
      constructor
      · rintro ⟨hxN, t, ⟨_, hnotOut⟩, hfx⟩
        obtain ⟨i, rfl⟩ := hu_surj x hxN
        exact ⟨i, by dsimp only [sectorOut]; rwa [hfx], rfl⟩
      · rintro ⟨i, hnotOut, rfl⟩
        have hlt : β i < Real.pi := by
          by_contra hge; push Not at hge
          have hn := (hge_none i hge).1
          exact hnotOut (by dsimp only [sectorOut]; rw [hn]; exact isOutFace_none V E E')
        refine ⟨hu_mem i, {v, u i, u (nextFin hd0 i)},
          ⟨mem_emptyTris_of_isEmptyTri (hlt_tri i hlt).1, ?_⟩, (hlt_tri i hlt).2.1⟩
        rw [← (hlt_tri i hlt).2.1]; exact hnotOut
    rw [hfilt_eq, Finset.sum_image (fun a _ b _ h => hu_inj h)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hnotOut : ¬sectorOut i := (Finset.mem_filter.mp hi).2
    have hlt : β i < Real.pi := by
      by_contra hge; push Not at hge
      exact hnotOut (by dsimp only [sectorOut]; rw [(hge_none i hge).1]; exact isOutFace_none V E E')
    have ht := (hlt_tri i hlt).1
    have hex : ∃ w, IsEmptyTri V E' v (u i) w := ⟨u (nextFin hd0 i), ht⟩
    simp only [hex, ↓reduceDIte]
    rw [empty_tri_unique hmax.1 (Classical.choose_spec hex) ht]
  -- Part 1: v ∉ boundVerts ⇒ vertAngleIn = 2π
  have hpart1 : v ∉ boundVerts V E E' → vertAngleIn V E' (inTris V E E') v = 2 * Real.pi := by
    intro hvNotB
    have hall_not : ∀ i : Fin d, ¬sectorOut i := by
      intro i hout
      exact hvNotB (mem_boundVerts.mpr ⟨hvV, u i, hu_mem i, hout⟩)
    rw [hvert_in]
    have hfilt : Finset.univ.filter (fun i : Fin d => ¬sectorOut i) = Finset.univ := by
      ext i; simp [hall_not i]
    rw [hfilt, hsum_β]
  -- Part 3: Every RED directed edge (v, w) with isOutFace (leftFace (v, w)) has v ∈ B ∧ w ∈ B
  -- (Proof for w ∈ B uses cyclic_sectors_properties around w — wait: we only know deg_E(v) ≥ 3 here!
  -- Actually we don't even need cyclic_sectors at w to prove w ∈ B! Look!)
  have hpart3 : ∀ w ∈ nbrs V E v, isOutFace V E E' (leftFace V E' (v, w)) →
      v ∈ boundVerts V E E' ∧ w ∈ boundVerts V E E' := by
    intro w hwR hout
    have hwN' : w ∈ nbrs V E' v := hNR_sub hwR
    have hvB : v ∈ boundVerts V E E' := mem_boundVerts.mpr ⟨hvV, w, hwN', hout⟩
    have hwV : w ∈ V := mem_nbrs_vert hwN'
    have hvwE' : s(v, w) ∈ E' := (mem_nbrs hmax.1).mp hwN'
    have hwB : w ∈ boundVerts V E E' := by
      -- Either leftFace (v, w) = some t (then (w, z) has the same leftFace some t!)
      -- or leftFace (v, w) = none!
      rcases leftFace_eq_none_or_mem_emptyTris hmax.1 (v, w) with hnone | ⟨t, _, hsome⟩
      · -- leftFace (v, w) = none: use sorted neighbors around w (at least 1? wait: what if deg_E'(w)=1?)
        -- Wait: if deg_E'(w) ≥ 2, cyclic_sectors at w gives a neighbor z of w with leftFace (w, z) = none!
        -- What if deg_E'(w) = 1? Then w's ONLY neighbor in E' is v, so leftFace (w, v) = none too!
        by_cases hdw2 : 2 ≤ (nbrs V E' w).card
        · rcases exists_sorted_nbrs hmax.1 w with ⟨uw, huw_mem, _, huw_surj, huw_mono⟩
          have hdw0 : 0 < (nbrs V E' w).card := by omega
          obtain ⟨_, hlt_w, hge_w⟩ := cyclic_sectors_properties hmax hdw2 uw huw_mem huw_surj huw_mono
          have hvNw : v ∈ nbrs V E' w := (mem_nbrs hmax.1).mpr (by rwa [Sym2.eq_swap])
          obtain ⟨j, hj⟩ := huw_surj v hvNw
          let i := prevFin hdw0 j
          have hnxt : nextFin hdw0 i = j := nextFin_prevFin hdw0 j
          have hmatch : leftFace V E' (w, uw i) = leftFace V E' (v, w) := by
            rw [← hj, ← hnxt]
            by_cases hlt : ccwAngle (uw i - w) (uw (nextFin hdw0 i) - w) < Real.pi
            · rw [(hlt_w i hlt).2.1, (hlt_w i hlt).2.2]
            · push Not at hlt
              rw [(hge_w i hlt).1, (hge_w i hlt).2]
          exact mem_boundVerts.mpr ⟨hwV, uw i, huw_mem i, hmatch ▸ hout⟩
        · -- deg_E'(w) < 2, and v ∈ nbrs V E' w, so nbrs V E' w = {v}, hence leftFace (w, v) = none!
          have hvNw : v ∈ nbrs V E' w := (mem_nbrs hmax.1).mpr (by rwa [Sym2.eq_swap])
          have hcard1 : (nbrs V E' w).card = 1 := by
            have := Finset.card_pos.mpr ⟨v, hvNw⟩; omega
          have hnone_wv : leftFace V E' (w, v) = none := by
            by_contra hne_n
            rcases Option.ne_none_iff_exists'.mp hne_n with ⟨t, ht⟩
            obtain ⟨z, hz, _⟩ := (leftFace_eq_some_iff hmax.1).mp ht
            have hzN : z ∈ nbrs V E' w := (mem_nbrs hmax.1).mpr (by rw [Sym2.eq_swap]; exact hz.2.2.2.2.2.2.1)
            have hzv : z ≠ v := (isEmptyTri_distinct hz).2.1.symm
            have h2 : 2 ≤ (nbrs V E' w).card := by
              have hsub : ({v, z} : Finset ℂ) ⊆ nbrs V E' w := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              have := Finset.card_le_card hsub
              rw [Finset.card_pair hzv.symm] at this; exact this
            omega
          exact mem_boundVerts.mpr ⟨hwV, v, hvNw, hnone_wv ▸ isOutFace_none V E E'⟩
      · obtain ⟨z, hz, rfl⟩ := (leftFace_eq_some_iff hmax.1).mp hsome
        have hz_cyc := isEmptyTri_cycle hz
        have hlf : leftFace V E' (w, z) = some {v, w, z} := by
          rw [leftFace_eq_some_iff hmax.1]
          refine ⟨v, hz_cyc, ?_⟩
          ext x; simp; tauto
        have hzN : z ∈ nbrs V E' w := (mem_nbrs hmax.1).mpr hz.2.2.2.2.2.1
        exact mem_boundVerts.mpr ⟨hwV, z, hzN, by rw [hlf, ← hsome]; exact hout⟩
    exact ⟨hvB, hwB⟩
  -- Part 2: RED-arc decomposition when v ∈ boundVerts V E E'
  have hpart2 : v ∈ boundVerts V E E' →
      1 ≤ dOutFwd V E E' v ∧
      6 ≤ 5 * dOO V E E' v + 3 * dOI V E E' v ∧
      (((nbrs V E v).card : ℝ) - (dOutFwd V E E' v : ℝ)) * (Real.pi / 3) ≤
        vertAngleIn V E' (inTris V E E') v := by
    intro hvB
    let I_R : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => s(v, u i) ∈ E)
    have hIR_card : I_R.card = (nbrs V E v).card := by
      refine Finset.card_bij (fun i _ => u i) ?_ ?_ ?_
      · intro i hi
        exact (mem_nbrs hvalE).mpr (Finset.mem_filter.mp hi).2
      · intro a _ b _ h; exact hu_inj h
      · intro w hw
        obtain ⟨i, rfl⟩ := hu_surj w (hNR_sub hw)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_nbrs hvalE).mp hw⟩, rfl⟩
    set r := I_R.card
    have hr3 : 3 ≤ r := by omega
    have hr0 : 0 < r := by omega
    let emb : Fin r ↪o Fin d := I_R.orderEmbOfFin rfl
    let idx : Fin r → Fin d := fun a => emb a
    have hidx_mem : ∀ a : Fin r, idx a ∈ I_R := fun a => I_R.orderEmbOfFin_mem rfl a
    have hidx_red : ∀ a : Fin r, s(v, u (idx a)) ∈ E := fun a => (Finset.mem_filter.mp (hidx_mem a)).2
    have hidx_mono : ∀ a b : Fin r, a < b → idx a < idx b := fun a b h => emb.strictMono h
    have hidx_surj : ∀ i ∈ I_R, ∃ a : Fin r, idx a = i := by
      intro i hi
      let a := (I_R.orderIsoOfFin rfl).symm ⟨i, hi⟩
      refine ⟨a, ?_⟩
      change ((I_R.orderIsoOfFin rfl) a : Fin d) = i
      simp [a]
    -- Helper: strictly between consecutive idx's (or outside [idx 0, idx (r-1)]) means NOT in I_R
    have hnot_IR_between : ∀ (a : Fin r) (h : a.val + 1 < r) (j : Fin d),
        idx a < j → j < idx ⟨a.val + 1, h⟩ → j ∉ I_R := by
      intro a h j h1 h2 hj
      obtain ⟨b, rfl⟩ := hidx_surj j hj
      have hab : a < b := emb.lt_iff_lt.mp h1
      have hba1 : b < ⟨a.val + 1, h⟩ := emb.lt_iff_lt.mp h2
      have : a.val < b.val := hab
      have : b.val < a.val + 1 := hba1
      omega
    have hnot_IR_wrap_hi : ∀ (a : Fin r), a.val + 1 = r → ∀ j : Fin d, idx a < j → j ∉ I_R := by
      intro a ha j h1 hj
      obtain ⟨b, rfl⟩ := hidx_surj j hj
      have : a < b := emb.lt_iff_lt.mp h1
      have : a.val < b.val := this
      have : b.val < r := b.isLt
      omega
    have hnot_IR_wrap_lo : ∀ j : Fin d, j < idx ⟨0, hr0⟩ → j ∉ I_R := by
      intro j h1 hj
      obtain ⟨b, rfl⟩ := hidx_surj j hj
      have : b < ⟨0, hr0⟩ := emb.lt_iff_lt.mp h1
      have : b.val < 0 := this
      omega
    -- Define the r arcs partitioning Fin d
    let arc : Fin r → Finset (Fin d) := fun a =>
      if h : a.val + 1 < r then
        Finset.univ.filter (fun j : Fin d => idx a ≤ j ∧ j < idx ⟨a.val + 1, h⟩)
      else
        Finset.univ.filter (fun j : Fin d => idx a ≤ j ∨ j < idx ⟨0, hr0⟩)
    -- Step 2.1: sectorOut is constant on each arc a
    have harc_const : ∀ (a : Fin r) (j : Fin d), j ∈ arc a → (sectorOut j ↔ sectorOut (idx a)) := by
      intro a j hj
      -- Helper: walking upward from x to y without hitting I_R preserves sectorOut
      have hwalk : ∀ (x y : Fin d), x ≤ y →
          (∀ z : Fin d, x < z → z ≤ y → z ∉ I_R) → (sectorOut y ↔ sectorOut x) := by
        intro x y hxy hno
        have hstep_k : ∀ k : ℕ, (hk : x.val + k ≤ y.val) →
            (sectorOut ⟨x.val + k, by omega⟩ ↔ sectorOut x) := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have hk1 : x.val + k < d := by omega
            have hk2 : x.val + k + 1 < d := by omega
            have hnxt : nextFin hd0 ⟨x.val + k, hk1⟩ = ⟨x.val + (k + 1), hk2⟩ := by
              apply Fin.ext; simp [nextFin, mod_eq_of_lt' hk2]; omega
            have hnotE : s(v, u (nextFin hd0 ⟨x.val + k, hk1⟩)) ∉ E := by
              intro hE
              have hz : nextFin hd0 ⟨x.val + k, hk1⟩ ∈ I_R :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩
              refine hno _ ?_ ?_ hz
              · rw [hnxt]; change x.val < x.val + (k + 1); omega
              · rw [hnxt]; change x.val + (k + 1) ≤ y.val; omega
            have h1 := hblue_step ⟨x.val + k, hk1⟩ hnotE
            rw [hnxt] at h1
            exact h1.trans (ih (by omega))
        have hfin : (⟨x.val + (y.val - x.val), by omega⟩ : Fin d) = y := by
          apply Fin.ext; dsimp only; omega
        have := hstep_k (y.val - x.val) (by omega)
        rwa [hfin] at this
      by_cases ha : a.val + 1 < r
      · simp only [arc, ha, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hwalk (idx a) j hj.1 (fun z hz1 hz2 =>
          hnot_IR_between a ha z hz1 (lt_of_le_of_lt hz2 hj.2))
      · have ha_last : a.val + 1 = r := by omega
        simp only [arc, ha, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases hj with hj1 | hj2
        · exact hwalk (idx a) j hj1 (fun z hz1 _ => hnot_IR_wrap_hi a ha_last z hz1)
        · -- Walk idx a → d - 1 → 0 → j
          have h1 : sectorOut ⟨d - 1, by omega⟩ ↔ sectorOut (idx a) :=
            hwalk (idx a) ⟨d - 1, by omega⟩ (by change (idx a).val ≤ d - 1; omega)
              (fun z hz1 _ => hnot_IR_wrap_hi a ha_last z hz1)
          have hnxt0 : nextFin hd0 ⟨d - 1, by omega⟩ = ⟨0, hd0⟩ := by
            apply Fin.ext; simp [nextFin, show d - 1 + 1 = d by omega, mod_self']
          have h0not : s(v, u (nextFin hd0 ⟨d - 1, by omega⟩)) ∉ E := by
            rw [hnxt0]
            intro hE
            have h0lt : (⟨0, hd0⟩ : Fin d) < idx ⟨0, hr0⟩ :=
              lt_of_le_of_lt (show (0 : ℕ) ≤ j.val by omega) hj2
            exact hnot_IR_wrap_lo ⟨0, hd0⟩ h0lt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩)
          have h2 : sectorOut ⟨0, hd0⟩ ↔ sectorOut ⟨d - 1, by omega⟩ := by
            have := hblue_step ⟨d - 1, by omega⟩ h0not
            rwa [hnxt0] at this
          have h3 : sectorOut j ↔ sectorOut ⟨0, hd0⟩ :=
            hwalk ⟨0, hd0⟩ j (by change 0 ≤ j.val; omega)
              (fun z _ hz2 => hnot_IR_wrap_lo z (lt_of_le_of_lt hz2 hj2))
          exact h3.trans (h2.trans h1)
    -- Step 2.2: prevFin (idx (nextFin hr0 a)) ∈ arc a, giving backward face = prev arc!
    have hprev_in_arc : ∀ a : Fin r, prevFin hd0 (idx (nextFin hr0 a)) ∈ arc a := by
      intro a
      by_cases ha : a.val + 1 < r
      · have hnxt : nextFin hr0 a = ⟨a.val + 1, ha⟩ := by
          apply Fin.ext; simp [nextFin, mod_eq_of_lt' ha]
        simp only [arc, ha, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, hnxt]
        have hlt : idx a < idx ⟨a.val + 1, ha⟩ := hidx_mono a ⟨a.val + 1, ha⟩ (by change a.val < a.val + 1; omega)
        have hpos : 0 < (idx ⟨a.val + 1, ha⟩).val := by
          have : (idx a).val < (idx ⟨a.val + 1, ha⟩).val := hlt; omega
        unfold prevFin; simp only [hpos, ↓reduceDIte]
        have : (idx a).val < (idx ⟨a.val + 1, ha⟩).val := hlt
        exact ⟨by change (idx a).val ≤ (idx ⟨a.val + 1, ha⟩).val - 1; omega,
               by change (idx ⟨a.val + 1, ha⟩).val - 1 < (idx ⟨a.val + 1, ha⟩).val; omega⟩
      · have ha_last : a.val + 1 = r := by omega
        have hnxt : nextFin hr0 a = ⟨0, hr0⟩ := by
          apply Fin.ext; simp [nextFin, ha_last, mod_self']
        simp only [arc, ha, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, hnxt]
        unfold prevFin
        by_cases hpos : 0 < (idx ⟨0, hr0⟩).val
        · simp only [hpos, ↓reduceDIte]
          right; change (idx ⟨0, hr0⟩).val - 1 < (idx ⟨0, hr0⟩).val; omega
        · simp only [hpos, ↓reduceDIte]
          left; change (idx a).val ≤ d - 1; omega
    have hbwd_face : ∀ a : Fin r,
        isOutFace V E E' (leftFace V E' (u (idx a), v)) ↔ sectorOut (idx (prevFin hr0 a)) := by
      intro a
      let b := prevFin hr0 a
      have hnb : nextFin hr0 b = a := nextFin_prevFin hr0 a
      let j := prevFin hd0 (idx a)
      have hj_arc : j ∈ arc b := by
        have := hprev_in_arc b; rwa [hnb] at this
      have h1 : leftFace V E' (u (idx a), v) = leftFace V E' (v, u j) := by
        have := hface_match j
        rwa [nextFin_prevFin hd0 (idx a)] at this
      rw [h1]
      exact harc_const b j hj_arc
    -- Step 2.3: {arc a | a : Fin r} is a pairwise disjoint partition of Finset.univ
    have harc_cover : ∀ j : Fin d, ∃ a : Fin r, j ∈ arc a := by
      intro j
      by_cases hlo : j < idx ⟨0, hr0⟩
      · refine ⟨⟨r - 1, by omega⟩, ?_⟩
        have hnot : ¬((r - 1) + 1 < r) := by omega
        simp only [arc, hnot, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr hlo
      · push Not at hlo
        let S := Finset.univ.filter (fun a : Fin r => idx a ≤ j)
        have hSne : S.Nonempty := ⟨⟨0, hr0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩⟩
        obtain ⟨a, haS, ha_max⟩ := Finset.exists_max_image S (fun x : Fin r => x.val) hSne
        have haj : idx a ≤ j := (Finset.mem_filter.mp haS).2
        refine ⟨a, ?_⟩
        by_cases ha : a.val + 1 < r
        · simp only [arc, ha, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨haj, ?_⟩
          by_contra hge; push Not at hge
          have hmem : (⟨a.val + 1, ha⟩ : Fin r) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
          have hle := ha_max ⟨a.val + 1, ha⟩ hmem
          dsimp only at hle; omega
        · simp only [arc, ha, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inl haj
    have harc_disj : ∀ a b : Fin r, a ≠ b → Disjoint (arc a) (arc b) := by
      have hlt_disj : ∀ a b : Fin r, a < b → Disjoint (arc a) (arc b) := by
        intro a b hab
        rw [Finset.disjoint_left]
        intro j hja hjb
        have ha : a.val + 1 < r := by
          have : a.val < b.val := hab; have : b.val < r := b.isLt; omega
        simp only [arc, ha, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hja
        have ha1_le_b : (⟨a.val + 1, ha⟩ : Fin r) ≤ b := by
          change a.val + 1 ≤ b.val; have : a.val < b.val := hab; omega
        have hidx_le : idx ⟨a.val + 1, ha⟩ ≤ idx b := emb.monotone ha1_le_b
        by_cases hb : b.val + 1 < r
        · simp only [arc, hb, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hjb
          exact not_lt_of_ge (le_trans hidx_le hjb.1) hja.2
        · simp only [arc, hb, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hjb
          rcases hjb with hjb1 | hjb2
          · exact not_lt_of_ge (le_trans hidx_le hjb1) hja.2
          · have h0_le : idx ⟨0, hr0⟩ ≤ idx a := emb.monotone (by change 0 ≤ a.val; omega)
            exact not_lt_of_ge (le_trans h0_le hja.1) hjb2
      intro a b hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hlt_disj a b hlt
      · exact (hlt_disj b a hgt).symm
    -- Step 2.4: Connect dOutFwd, dOO, dOI to Bool function f(a) = decide (sectorOut (idx a))
    let f : Fin r → Bool := fun a => decide (sectorOut (idx a))
    have hf_true : ∀ a : Fin r, f a = true ↔ sectorOut (idx a) := fun a => by
      simp [f]
    have hf_false : ∀ a : Fin r, f a = false ↔ ¬sectorOut (idx a) := fun a => by
      simp [f]
    have hex_f : ∃ a₀ : Fin r, f a₀ = true := by
      obtain ⟨_, w, hwN', hout⟩ := mem_boundVerts.mp hvB
      obtain ⟨j, rfl⟩ := hu_surj w hwN'
      obtain ⟨a₀, hj_arc⟩ := harc_cover j
      exact ⟨a₀, (hf_true a₀).mpr ((harc_const a₀ j hj_arc).mp hout)⟩
    -- Bijection between Fin r and nbrs V E v via a ↦ u (idx a)
    have hbij_u : ∀ (P : ℂ → Prop) [DecidablePred P] (Q : Fin r → Prop) [DecidablePred Q],
        (∀ a : Fin r, Q a ↔ P (u (idx a))) →
        ((nbrs V E v).filter P).card = (Finset.univ.filter Q).card := by
      intro P _ Q _ hPQ
      refine (Finset.card_bij (fun a _ => u (idx a)) ?_ ?_ ?_).symm
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ⟨(mem_nbrs hvalE).mpr (hidx_red a), (hPQ a).mp ha⟩
      · intro a _ b _ h; exact emb.injective (hu_inj h)
      · intro w hw
        obtain ⟨hwN, hPw⟩ := Finset.mem_filter.mp hw
        obtain ⟨i, rfl⟩ := hu_surj w (hNR_sub hwN)
        have hiR : i ∈ I_R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_nbrs hvalE).mp hwN⟩
        obtain ⟨a, rfl⟩ := hidx_surj i hiR
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ a).mpr hPw⟩, rfl⟩
    have hdOutFwd_eq : dOutFwd V E E' v = (Finset.univ.filter (fun a : Fin r => f a = true)).card := by
      unfold dOutFwd
      exact hbij_u (fun w => isOutFace V E E' (leftFace V E' (v, w)))
        (fun a : Fin r => f a = true) (fun a => hf_true a)
    have hdOO_eq : dOO V E E' v =
        (Finset.univ.filter (fun a : Fin r => f a = true ∧ f (prevFin hr0 a) = true)).card := by
      have hdec : dOO V E E' v = ((nbrs V E v).filter (fun w =>
          isOutFace V E E' (leftFace V E' (v, w)) ∧ isOutFace V E E' (leftFace V E' (w, v)))).card := by
        unfold dOO; apply congrArg Finset.card; ext w; simp
      rw [hdec]
      exact hbij_u (fun w => isOutFace V E E' (leftFace V E' (v, w)) ∧ isOutFace V E E' (leftFace V E' (w, v)))
        (fun a : Fin r => f a = true ∧ f (prevFin hr0 a) = true)
        (fun a => by rw [hf_true, hf_true, hbwd_face])
    have hdOI_eq : dOI V E E' v =
        (Finset.univ.filter (fun a : Fin r =>
          (f a = true ∧ f (prevFin hr0 a) = false) ∨ (f a = false ∧ f (prevFin hr0 a) = true))).card := by
      have hdec : dOI V E E' v = ((nbrs V E v).filter (fun w =>
          (isOutFace V E E' (leftFace V E' (v, w)) ∧ ¬isOutFace V E E' (leftFace V E' (w, v))) ∨
          (¬isOutFace V E E' (leftFace V E' (v, w)) ∧ isOutFace V E E' (leftFace V E' (w, v))))).card := by
        unfold dOI; apply congrArg Finset.card; ext w; simp
      rw [hdec]
      exact hbij_u (fun w =>
          (isOutFace V E E' (leftFace V E' (v, w)) ∧ ¬isOutFace V E E' (leftFace V E' (w, v))) ∨
          (¬isOutFace V E E' (leftFace V E' (v, w)) ∧ isOutFace V E E' (leftFace V E' (w, v))))
        (fun a : Fin r =>
          (f a = true ∧ f (prevFin hr0 a) = false) ∨ (f a = false ∧ f (prevFin hr0 a) = true))
        (fun a => by rw [hf_true, hf_false, hf_true, hf_false, hbwd_face])
    have hdOut1 : 1 ≤ dOutFwd V E E' v := by
      rw [hdOutFwd_eq]
      rcases hex_f with ⟨a₀, ha₀⟩
      exact Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
    have hpeel6 : 6 ≤ 5 * dOO V E E' v + 3 * dOI V E E' v := by
      rw [hdOO_eq, hdOI_eq]
      exact cyclic_bool_peel hr3 f hex_f
    -- Step 2.5: Each arc a has angle sum = ccwAngle (u (idx a) - v) (u (idx (nextFin a)) - v) ≥ π/3!
    have hβ_lt : ∀ j : Fin d, j.val + 1 < d →
        β j = (u (nextFin hd0 j) - v).arg - (u j - v).arg := by
      intro j hj
      have hlt : j < nextFin hd0 j := by
        change j.val < Nat.mod (j.val + 1) d; rw [mod_eq_of_lt' hj]; omega
      exact ccwAngle_of_arg_lt (hne j) (hne _) (hu_mono j _ hlt)
    have hβ_last : ∀ j : Fin d, j.val + 1 = d →
        β j = (u ⟨0, hd0⟩ - v).arg - (u j - v).arg + 2 * Real.pi := by
      intro j hj
      have hnxt : nextFin hd0 j = ⟨0, hd0⟩ := by
        apply Fin.ext; simp [nextFin, hj, mod_self']
      dsimp only [β]; rw [hnxt]
      exact ccwAngle_of_arg_gt (hne j) (hne _) (hu_mono ⟨0, hd0⟩ j (by change 0 < j.val; omega))
    -- Telescoping sum over an interval [lo, hi) in Fin d
    have hinterval_sum : ∀ (lo hi : ℕ), (hle : lo ≤ hi) → (hhi : hi < d) →
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => lo ≤ j.val ∧ j.val < hi), β j =
          (u ⟨hi, hhi⟩ - v).arg - (u ⟨lo, by omega⟩ - v).arg := by
      intro lo hi hle
      induction hi with
      | zero =>
        intro _
        have hlo0 : lo = 0 := by omega
        subst hlo0; simp
      | succ m ih =>
        intro hm
        by_cases hlo : lo = m + 1
        · subst hlo
          have hemp : Finset.univ.filter (fun j : Fin d => m + 1 ≤ j.val ∧ j.val < m + 1) = ∅ := by
            ext j; simp
          rw [hemp, Finset.sum_empty, sub_self]
        · have hsplit : Finset.univ.filter (fun j : Fin d => lo ≤ j.val ∧ j.val < m + 1) =
              insert ⟨m, by omega⟩ (Finset.univ.filter (fun j : Fin d => lo ≤ j.val ∧ j.val < m)) := by
            ext ⟨x, hx⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Fin.mk.injEq]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih (by omega) (by omega),
            hβ_lt ⟨m, by omega⟩ hm]
          have hnxt : nextFin hd0 ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
            apply Fin.ext; simp [nextFin, mod_eq_of_lt' hm]
          rw [hnxt]; ring
    have harc_angle : ∀ a : Fin r,
        ∑ j ∈ arc a, β j = ccwAngle (u (idx a) - v) (u (idx (nextFin hr0 a)) - v) := by
      intro a
      by_cases ha : a.val + 1 < r
      · have hnxt : nextFin hr0 a = ⟨a.val + 1, ha⟩ := by
          apply Fin.ext; simp [nextFin, mod_eq_of_lt' ha]
        rw [hnxt]
        have hlt : idx a < idx ⟨a.val + 1, ha⟩ := hidx_mono a ⟨a.val + 1, ha⟩ (by change a.val < a.val + 1; omega)
        have hfilt : arc a = Finset.univ.filter (fun j : Fin d =>
            (idx a).val ≤ j.val ∧ j.val < (idx ⟨a.val + 1, ha⟩).val) := by
          ext j; simp only [arc, ha, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.le_def, Fin.lt_def]
        rw [hfilt, hinterval_sum (idx a).val (idx ⟨a.val + 1, ha⟩).val (le_of_lt hlt) (idx ⟨a.val + 1, ha⟩).isLt]
        rw [Fin.eta, Fin.eta, ccwAngle_of_arg_lt (hne _) (hne _) (hu_mono _ _ hlt)]
      · have ha_last : a.val + 1 = r := by omega
        have hnxt : nextFin hr0 a = ⟨0, hr0⟩ := by
          apply Fin.ext; simp [nextFin, ha_last, mod_self']
        rw [hnxt]
        have hgt : idx ⟨0, hr0⟩ < idx a := hidx_mono ⟨0, hr0⟩ a (by change 0 < a.val; omega)
        -- Split arc a = {j | idx a ≤ j < d - 1} ∪ {d - 1} ∪ {j | 0 ≤ j < idx 0}
        let s1 := Finset.univ.filter (fun j : Fin d => (idx a).val ≤ j.val ∧ j.val < d - 1)
        let s2 := Finset.univ.filter (fun j : Fin d => 0 ≤ j.val ∧ j.val < (idx ⟨0, hr0⟩).val)
        have harc_eq : arc a = insert ⟨d - 1, by omega⟩ (s1 ∪ s2) := by
          ext ⟨x, hx⟩
          simp only [arc, ha, ↓reduceDIte, s1, s2, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_union, Fin.mk.injEq, Fin.le_def, Fin.lt_def]
          have : (idx ⟨0, hr0⟩).val < (idx a).val := hgt
          omega
        have hdisj12 : Disjoint s1 s2 := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          have : (idx ⟨0, hr0⟩).val < (idx a).val := hgt
          omega
        have hnot_last : (⟨d - 1, by omega⟩ : Fin d) ∉ s1 ∪ s2 := by
          simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          have : (idx ⟨0, hr0⟩).val < (idx a).val := hgt
          have : (idx a).val < d := (idx a).isLt
          omega
        rw [harc_eq, Finset.sum_insert hnot_last, Finset.sum_union hdisj12,
          hinterval_sum (idx a).val (d - 1) (by omega) (by omega),
          hinterval_sum 0 (idx ⟨0, hr0⟩).val (Nat.zero_le _) (idx ⟨0, hr0⟩).isLt,
          hβ_last ⟨d - 1, by omega⟩ (by change d - 1 + 1 = d; omega),
          Fin.eta, Fin.eta, ccwAngle_of_arg_gt (hne _) (hne _) (hu_mono _ _ hgt)]
        ring
    have harc_ge_pi3 : ∀ a : Fin r, Real.pi / 3 ≤ ∑ j ∈ arc a, β j := by
      intro a
      rw [harc_angle a]
      have h1 := (mem_unitEdges.mp (hidx_red a)).2.2
      have h2 := (mem_unitEdges.mp (hidx_red (nextFin hr0 a))).2.2
      rw [norm_sub_rev] at h1 h2
      have hne_a : a ≠ nextFin hr0 a := by
        intro h
        have hval := congrArg Fin.val h
        by_cases ha : a.val + 1 < r
        · simp [nextFin, mod_eq_of_lt' ha] at hval
        · have : a.val + 1 = r := by omega
          simp [nextFin, this, mod_self'] at hval; omega
      have hne_u : u (idx a) ≠ u (idx (nextFin hr0 a)) :=
        fun h => hne_a (emb.injective (hu_inj h))
      have hdist : 1 ≤ ‖(u (idx a) - v) - (u (idx (nextFin hr0 a)) - v)‖ := by
        have hsub : (u (idx a) - v) - (u (idx (nextFin hr0 a)) - v) =
            u (idx a) - u (idx (nextFin hr0 a)) := by ring
        rw [hsub]
        exact hsep _ (mem_nbrs_vert (hu_mem _)) _ (mem_nbrs_vert (hu_mem _)) hne_u
      exact ccwAngle_ge_pi_div_three h1 h2 hdist
    -- Step 2.6: Sum over IN arcs gives (r - dOutFwd) * (π / 3) ≤ vertAngleIn V E' (inTris V E E') v!
    let A_in := Finset.univ.filter (fun a : Fin r => ¬sectorOut (idx a))
    have hfilt_biUnion : Finset.univ.filter (fun j : Fin d => ¬sectorOut j) = A_in.biUnion arc := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, A_in]
      constructor
      · intro hj
        obtain ⟨a, hja⟩ := harc_cover j
        exact ⟨a, fun h => hj ((harc_const a j hja).mpr h), hja⟩
      · rintro ⟨a, ha, hja⟩
        exact fun h => ha ((harc_const a j hja).mp h)
    have hvert_ge : (A_in.card : ℝ) * (Real.pi / 3) ≤ vertAngleIn V E' (inTris V E E') v := by
      rw [hvert_in, hfilt_biUnion, Finset.sum_biUnion (fun a _ b _ h => harc_disj a b h)]
      calc (A_in.card : ℝ) * (Real.pi / 3)
          = ∑ _a ∈ A_in, (Real.pi / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ A_in, ∑ j ∈ arc a, β j := Finset.sum_le_sum fun a _ => harc_ge_pi3 a
    have hAin_card : A_in.card + dOutFwd V E E' v = (nbrs V E v).card := by
      rw [hdOutFwd_eq, ← hIR_card]
      have h1 : (Finset.univ.filter (fun a : Fin r => f a = true)).card =
          (Finset.univ.filter (fun a : Fin r => sectorOut (idx a))).card := by
        apply congrArg Finset.card; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf_true]
      rw [h1, add_comm]
      have hpart := card_filter_add_not (Finset.univ : Finset (Fin r)) (fun a : Fin r => sectorOut (idx a))
      rwa [Finset.card_univ, Fintype.card_fin] at hpart
    have hAin_cast : (A_in.card : ℝ) = ((nbrs V E v).card : ℝ) - (dOutFwd V E E' v : ℝ) := by
      have : (A_in.card : ℝ) + (dOutFwd V E E' v : ℝ) = ((nbrs V E v).card : ℝ) := by
        exact_mod_cast hAin_card
      linarith
    rw [hAin_cast] at hvert_ge
    exact ⟨hdOut1, hpeel6, hvert_ge⟩
  exact ⟨hpart1, hpart2, hpart3⟩

-- Main peeling theorem for Subsection 4.5!
lemma peeling_step {V : Finset ℂ}
    (hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 ≤ ‖x - y‖)
    (hVne : V.Nonempty)
    (hdeg3 : ∀ v ∈ V, 3 ≤ (nbrs V (unitEdges V) v).card) :
    ∃ B ⊆ V, 3 ≤ B.card ∧
      (unitEdges V).card + B.card + 3 ≤ 3 * V.card ∧
      (unitEdges V).card + 6 ≤ (unitEdges (V \ B)).card + 3 * B.card := by
  classical
  set E := unitEdges V
  have hvalE : ValidGraph V E := unitEdges_valid V hsep
  obtain ⟨E', hEE', hmax⟩ := exists_max_valid V E hvalE
  have hdeg3' : ∀ v ∈ V, 3 ≤ (nbrs V E' v).card := fun v hv =>
    le_trans (hdeg3 v hv) (Finset.card_le_card fun w hw => (mem_nbrs hmax.1).mpr (hEE' ((mem_nbrs hvalE).mp hw)))
  obtain ⟨h3_hull, _, _⟩ := hull_bound hmax hVne hdeg3'
  obtain ⟨hin_bound, heuler_bound⟩ := euler_out_bound hmax hvalE hEE' hVne hdeg3'
  let B := boundVerts V E E'
  have hB_sub : B ⊆ V := fun v hv => (mem_boundVerts.mp hv).1
  -- 1. 3 ≤ B.card (since hullVerts V E' ⊆ B)
  have h3_B : 3 ≤ B.card := by
    have hsub : hullVerts V E' ⊆ B := by
      intro v hv
      obtain ⟨hvV, u, _, hvu, hnone⟩ := mem_hullVerts.mp hv
      exact mem_boundVerts.mpr ⟨hvV, u, (mem_nbrs hmax.1).mpr hvu, hnone ▸ isOutFace_none V E E'⟩
    exact le_trans h3_hull (Finset.card_le_card hsub)
  -- Per-vertex consequences from red_arc_vertex_bound
  have hv_all := fun v hv => red_arc_vertex_bound hsep hmax hEE' hv (hdeg3 v hv)
  -- 2. ∑ v ∈ B, dOutFwd V E E' v = (redDirOut V E E').card
  have hsum_dOut : ∑ v ∈ B, dOutFwd V E E' v = (redDirOut V E E').card := by
    have hdecomp : redDirOut V E E' =
        B.biUnion (fun v => ((nbrs V E v).filter (fun u => isOutFace V E E' (leftFace V E' (v, u)))).image (fun u => (v, u))) := by
      ext ⟨v, u⟩
      simp only [mem_redDirOut hvalE, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        mem_nbrs hvalE, Prod.mk.injEq]
      constructor
      · rintro ⟨hvu, hout⟩
        have hvV : v ∈ V := hvalE.sub_verts _ hvu v (Sym2.mem_mk_left v u)
        have hvB : v ∈ B := ((hv_all v hvV).2.2 u ((mem_nbrs hvalE).mpr hvu) hout).1
        exact ⟨v, hvB, u, ⟨hvu, hout⟩, rfl, rfl⟩
      · rintro ⟨v', _, u', ⟨hvu', hout'⟩, rfl, rfl⟩
        exact ⟨hvu', hout'⟩
    rw [hdecomp, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      rfl
    · intro v₁ _ v₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- 3. B.card ≤ (redDirOut V E E').card ⇒ E.card + B.card + 3 ≤ 3 * V.card
  have hB_le_btot : B.card ≤ (redDirOut V E E').card := by
    rw [← hsum_dOut]
    calc B.card = ∑ _v ∈ B, 1 := by simp
      _ ≤ ∑ v ∈ B, dOutFwd V E E' v := Finset.sum_le_sum fun v hv => ((hv_all v (hB_sub hv)).2.1 hv).1
  have hbound1 : E.card + B.card + 3 ≤ 3 * V.card := by omega
  -- 4. Angle sum over B via sum_vertAngleIn_eq_pi_mul_card on inTris V E E'
  have hangle_B : ∑ v ∈ B, vertAngleIn V E' (inTris V E E') v +
      Real.pi * (((redDirOut V E E').card : ℝ) + 2) ≤ Real.pi * (2 * (B.card : ℝ)) := by
    have hsum_in := sum_vertAngleIn_eq_pi_mul_card hmax.1 (inTris V E E') (fun t ht => (mem_inTris.mp ht).1)
    have hsplit : ∑ v ∈ V, vertAngleIn V E' (inTris V E E') v =
        (∑ v ∈ B, vertAngleIn V E' (inTris V E E') v) +
        (∑ v ∈ V \ B, vertAngleIn V E' (inTris V E E') v) :=
      (Finset.sum_sdiff hB_sub).symm.trans (add_comm _ _)
    have hnotB : ∑ v ∈ V \ B, vertAngleIn V E' (inTris V E E') v =
        ((V \ B).card : ℝ) * (2 * Real.pi) := by
      have hpt : ∀ v ∈ V \ B, vertAngleIn V E' (inTris V E E') v = 2 * Real.pi := by
        intro v hv
        obtain ⟨hvV, hvNotB⟩ := Finset.mem_sdiff.mp hv
        exact (hv_all v hvV).1 hvNotB
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, hnotB] at hsum_in
    have hcard_sdiff : ((V \ B).card : ℝ) + (B.card : ℝ) = (V.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hB_sub
    have hinR : ((inTris V E E').card : ℝ) + ((redDirOut V E E').card : ℝ) + 2 ≤ 2 * (V.card : ℝ) := by
      exact_mod_cast hin_bound
    nlinarith [Real.pi_pos]
  -- 5. Combine angle bound with per-vertex RED-arc bound:
  --    ∑ v ∈ B, deg_R(v) + 2 * b_tot + 6 ≤ 6 * B.card
  have hdeg_B_bound : (∑ v ∈ B, (nbrs V E v).card) + 2 * (redDirOut V E E').card + 6 ≤ 6 * B.card := by
    have hsum_red : (((∑ v ∈ B, (nbrs V E v).card : ℕ) : ℝ) - ((redDirOut V E E').card : ℝ)) * (Real.pi / 3) ≤
        ∑ v ∈ B, vertAngleIn V E' (inTris V E E') v := by
      have hcast1 : ((∑ v ∈ B, (nbrs V E v).card : ℕ) : ℝ) = ∑ v ∈ B, ((nbrs V E v).card : ℝ) := by push_cast; rfl
      have hcast2 : ((redDirOut V E E').card : ℝ) = ∑ v ∈ B, (dOutFwd V E E' v : ℝ) := by
        rw [← hsum_dOut]; push_cast; rfl
      rw [hcast1, hcast2, ← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_le_sum fun v hv => ((hv_all v (hB_sub hv)).2.1 hv).2.2
    have hR : ((∑ v ∈ B, (nbrs V E v).card : ℕ) : ℝ) + 2 * ((redDirOut V E E').card : ℝ) + 6 ≤
        6 * (B.card : ℝ) := by
      nlinarith [Real.pi_pos]
    exact_mod_cast hR
  -- 6. Classify RED undirected edges into E_OO, E_OI, and E_2 = edges with both endpoints in B
  let isOO : Sym2 ℂ → Prop := Sym2.lift ⟨fun u v =>
    isOutFace V E E' (leftFace V E' (u, v)) ∧ isOutFace V E E' (leftFace V E' (v, u)),
    fun _ _ => propext and_comm⟩
  let isOI : Sym2 ℂ → Prop := Sym2.lift ⟨fun u v =>
    (isOutFace V E E' (leftFace V E' (u, v)) ∧ ¬isOutFace V E E' (leftFace V E' (v, u))) ∨
    (¬isOutFace V E E' (leftFace V E' (u, v)) ∧ isOutFace V E E' (leftFace V E' (v, u))),
    fun _ _ => propext (by tauto)⟩
  let E_OO := E.filter isOO
  let E_OI := E.filter isOI
  let E_2 := E.filter (fun e => ∀ x ∈ e, x ∈ B)
  -- Every e ∈ E_OO ∪ E_OI has BOTH endpoints in B (so E_OO ∪ E_OI ⊆ E_2)
  have hOO_sub : E_OO ⊆ E_2 := by
    intro e he
    obtain ⟨heE, hoo⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨heE, ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huV : u ∈ V := hvalE.sub_verts _ heE u (Sym2.mem_mk_left u v)
      have hboth := (hv_all u huV).2.2 v ((mem_nbrs hvalE).mpr heE) hoo.1
      intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl; exact hboth.1; exact hboth.2
  have hOI_sub : E_OI ⊆ E_2 := by
    intro e he
    obtain ⟨heE, hoi⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨heE, ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      intro x hx; rw [Sym2.mem_iff] at hx
      rcases hoi with ⟨h1, _⟩ | ⟨_, h2⟩
      · have huV : u ∈ V := hvalE.sub_verts _ heE u (Sym2.mem_mk_left u v)
        have hboth := (hv_all u huV).2.2 v ((mem_nbrs hvalE).mpr heE) h1
        rcases hx with rfl | rfl; exact hboth.1; exact hboth.2
      · have hvV : v ∈ V := hvalE.sub_verts _ heE v (Sym2.mem_mk_right u v)
        have hvuE : s(v, u) ∈ E := by rwa [Sym2.eq_swap]
        have hboth := (hv_all v hvV).2.2 u ((mem_nbrs hvalE).mpr hvuE) h2
        rcases hx with rfl | rfl; exact hboth.2; exact hboth.1
  have hOO_OI_disj : Disjoint E_OO E_OI := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hoo := (Finset.mem_filter.mp h1).2
    have hoi := (Finset.mem_filter.mp h2).2
    induction e using Sym2.ind with
    | _ u v =>
      rcases hoo with ⟨a, b⟩
      rcases hoi with ⟨_, nb⟩ | ⟨na, _⟩
      · exact nb b
      · exact na a
  have hOO_OI_le_E2 : E_OO.card + E_OI.card ≤ E_2.card := by
    rw [← Finset.card_union_of_disjoint hOO_OI_disj]
    exact Finset.card_le_card (Finset.union_subset hOO_sub hOI_sub)
  -- Double count: b_tot = 2 * E_OO.card + E_OI.card
  have hbtot_eq : (redDirOut V E E').card = 2 * E_OO.card + E_OI.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun p : ℂ × ℂ => s(p.1, p.2)) (t := E_OO ∪ E_OI)]
    · rw [Finset.sum_union hOO_OI_disj]
      have hOO2 : ∀ e ∈ E_OO,
          (∑ _p ∈ (redDirOut V E E').filter (fun p => s(p.1, p.2) = e), (1 : ℕ)) = 2 := by
        intro e he
        obtain ⟨heE, hoo⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by
            have := hvalE.no_loops _ heE; rwa [Sym2.mk_isDiag_iff] at this
          have hfilt : (redDirOut V E E').filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, mem_redDirOut hvalE, Finset.mem_insert,
              Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
            constructor
            · rintro ⟨_, hxy⟩; exact hxy
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨heE, hoo.1⟩, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨⟨by rwa [Sym2.eq_swap], hoo.2⟩, Or.inr ⟨rfl, rfl⟩⟩
          rw [hfilt, Finset.sum_pair (fun h => hab (Prod.mk.inj h).1)]
      have hOI1 : ∀ e ∈ E_OI,
          (∑ _p ∈ (redDirOut V E E').filter (fun p => s(p.1, p.2) = e), (1 : ℕ)) = 1 := by
        intro e he
        obtain ⟨heE, hoi⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ a b =>
          rcases hoi with ⟨h1, hn2⟩ | ⟨hn1, h2⟩
          · have hfilt : (redDirOut V E E').filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b)} := by
              ext ⟨x, y⟩
              simp only [Finset.mem_filter, mem_redDirOut hvalE, Finset.mem_singleton,
                Sym2.eq_iff, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨_, hout⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · exact ⟨rfl, rfl⟩
                · exact absurd hout hn2
              · rintro ⟨rfl, rfl⟩; exact ⟨⟨heE, h1⟩, Or.inl ⟨rfl, rfl⟩⟩
            rw [hfilt, Finset.sum_singleton]
          · have hfilt : (redDirOut V E E').filter (fun p => s(p.1, p.2) = s(a, b)) = {(b, a)} := by
              ext ⟨x, y⟩
              simp only [Finset.mem_filter, mem_redDirOut hvalE, Finset.mem_singleton,
                Sym2.eq_iff, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨_, hout⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · exact absurd hout hn1
                · exact ⟨rfl, rfl⟩
              · rintro ⟨rfl, rfl⟩; exact ⟨⟨by rwa [Sym2.eq_swap], h2⟩, Or.inr ⟨rfl, rfl⟩⟩
            rw [hfilt, Finset.sum_singleton]
      rw [Finset.sum_congr rfl hOO2, Finset.sum_congr rfl hOI1,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      omega
    · intro ⟨u, v⟩ hp
      obtain ⟨huv, hout⟩ := (mem_redDirOut hvalE).mp hp
      rw [Finset.mem_union]
      by_cases h2 : isOutFace V E E' (leftFace V E' (v, u))
      · exact Or.inl (Finset.mem_filter.mpr ⟨huv, ⟨hout, h2⟩⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨huv, Or.inl ⟨hout, h2⟩⟩)
  -- Double count: ∑ v ∈ B, dOO v = 2 * E_OO.card and ∑ v ∈ B, dOI v = 2 * E_OI.card
  have hsum_deg_sub : ∀ (F : Finset (Sym2 ℂ)), F ⊆ E_2 →
      (∑ v ∈ B, ((nbrs V E v).filter (fun u => s(v, u) ∈ F)).card) = 2 * F.card := by
    intro F hF
    have hFE : F ⊆ E := fun e he => (Finset.mem_filter.mp (hF he)).1
    let DF := (dirEdges V E).filter (fun p => s(p.1, p.2) ∈ F)
    have hDF_card : DF.card = 2 * F.card := by
      have h1 : DF = (letI := Classical.propDecidable; (dirEdges V E').filter (fun p => s(p.1, p.2) ∈ F)) := by
        ext ⟨u, v⟩
        simp only [DF, Finset.mem_filter, mem_dirEdges hvalE, mem_dirEdges hmax.1]
        exact ⟨fun ⟨hE, hF'⟩ => ⟨hEE' hE, hF'⟩, fun ⟨_, hF'⟩ => ⟨hFE hF', hF'⟩⟩
      rw [h1, dirEdges_card_eq_two_mul hmax.1 (fun e he => hEE' (hFE he))]
    have hdecomp : DF = B.biUnion (fun v => ((nbrs V E v).filter (fun u => s(v, u) ∈ F)).image (fun u => (v, u))) := by
      ext ⟨v, u⟩
      simp only [DF, Finset.mem_filter, mem_dirEdges hvalE, Finset.mem_biUnion, Finset.mem_image,
        mem_nbrs hvalE, Prod.mk.injEq]
      constructor
      · rintro ⟨hvuE, hvuF⟩
        have hvB : v ∈ B := (Finset.mem_filter.mp (hF hvuF)).2 v (Sym2.mem_mk_left v u)
        exact ⟨v, hvB, u, ⟨hvuE, hvuF⟩, rfl, rfl⟩
      · rintro ⟨v', _, u', ⟨hvuE, hvuF⟩, rfl, rfl⟩
        exact ⟨hvuE, hvuF⟩
    rw [← hDF_card, hdecomp, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
    · intro v₁ _ v₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hsum_dOO : ∑ v ∈ B, dOO V E E' v = 2 * E_OO.card := by
    have h1 : ∀ v ∈ B, dOO V E E' v = ((nbrs V E v).filter (fun u => s(v, u) ∈ E_OO)).card := by
      intro v _
      unfold dOO; congr 1; ext u
      simp only [E_OO, Finset.mem_filter, mem_nbrs hvalE]
      exact ⟨fun ⟨hE, h⟩ => ⟨hE, hE, h⟩, fun ⟨hE, _, h⟩ => ⟨hE, h⟩⟩
    rw [Finset.sum_congr rfl h1, hsum_deg_sub E_OO hOO_sub]
  have hsum_dOI : ∑ v ∈ B, dOI V E E' v = 2 * E_OI.card := by
    have h1 : ∀ v ∈ B, dOI V E E' v = ((nbrs V E v).filter (fun u => s(v, u) ∈ E_OI)).card := by
      intro v _
      unfold dOI; congr 1; ext u
      simp only [E_OI, Finset.mem_filter, mem_nbrs hvalE]
      exact ⟨fun ⟨hE, h⟩ => ⟨hE, hE, h⟩, fun ⟨hE, _, h⟩ => ⟨hE, h⟩⟩
    rw [Finset.sum_congr rfl h1, hsum_deg_sub E_OI hOI_sub]
  -- 3 * B.card ≤ 5 * E_OO.card + 3 * E_OI.card
  have h3B_le : 3 * B.card ≤ 5 * E_OO.card + 3 * E_OI.card := by
    have h6B : 6 * B.card ≤ ∑ v ∈ B, (5 * dOO V E E' v + 3 * dOI V E E' v) := by
      calc 6 * B.card = ∑ _v ∈ B, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ B, (5 * dOO V E E' v + 3 * dOI V E E' v) :=
          Finset.sum_le_sum fun v hv => ((hv_all v (hB_sub hv)).2.1 hv).2.1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_dOO, hsum_dOI] at h6B
    omega
  -- Edge removal identity: E.card + E_2.card = (unitEdges (V \ B)).card + ∑ v ∈ B, (nbrs V E v).card
  have hrem_id : E.card + E_2.card = (unitEdges (V \ B)).card + ∑ v ∈ B, (nbrs V E v).card := by
    let D_B := (dirEdges V E).filter (fun p => p.1 ∈ B)
    have hDB_sum : D_B.card = ∑ v ∈ B, (nbrs V E v).card := by
      have hdecomp : D_B = B.biUnion (fun v => (nbrs V E v).image (fun u => (v, u))) := by
        ext ⟨v, u⟩
        simp only [D_B, Finset.mem_filter, mem_dirEdges hvalE, Finset.mem_biUnion,
          Finset.mem_image, mem_nbrs hvalE, Prod.mk.injEq]
        exact ⟨fun ⟨hvu, hvB⟩ => ⟨v, hvB, u, hvu, rfl, rfl⟩,
          fun ⟨_, hvB, _, hvu, h1, h2⟩ => h1 ▸ h2 ▸ ⟨hvu, hvB⟩⟩
      rw [hdecomp, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ =>
          Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
      · intro v₁ _ v₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    let E_0 := E.filter (fun e => ∀ x ∈ e, x ∉ B)
    let E_1 := E.filter (fun e => (∃ x ∈ e, x ∈ B) ∧ (∃ x ∈ e, x ∉ B))
    have hE0_eq : E_0 = unitEdges (V \ B) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [E_0, Finset.mem_filter, E, mem_unitEdges, Finset.mem_sdiff, Sym2.mem_iff]
        constructor
        · rintro ⟨⟨ha, hb, hd⟩, hall⟩
          exact ⟨⟨ha, hall a (Or.inl rfl)⟩, ⟨hb, hall b (Or.inr rfl)⟩, hd⟩
        · rintro ⟨⟨ha, haB⟩, ⟨hb, hbB⟩, hd⟩
          exact ⟨⟨ha, hb, hd⟩, fun x hx => by rcases hx with rfl | rfl; exact haB; exact hbB⟩
    have hE_part : E.card = E_0.card + E_1.card + E_2.card := by
      have hd01 : Disjoint E_0 E_1 := by
        rw [Finset.disjoint_left]; intro e h0 h1
        rcases (Finset.mem_filter.mp h1).2.1 with ⟨x, hx, hxB⟩
        exact (Finset.mem_filter.mp h0).2 x hx hxB
      have hd02 : Disjoint E_0 E_2 := by
        rw [Finset.disjoint_left]; intro e h0 h2
        induction e using Sym2.ind with
        | _ a b =>
          exact (Finset.mem_filter.mp h0).2 a (Sym2.mem_mk_left a b)
            ((Finset.mem_filter.mp h2).2 a (Sym2.mem_mk_left a b))
      have hd12 : Disjoint E_1 E_2 := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases (Finset.mem_filter.mp h1).2.2 with ⟨x, hx, hxNotB⟩
        exact hxNotB ((Finset.mem_filter.mp h2).2 x hx)
      have hunion : E = E_0 ∪ E_1 ∪ E_2 := by
        ext e
        simp only [E_0, E_1, E_2, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro he
          by_cases h2 : ∀ x ∈ e, x ∈ B
          · exact Or.inr ⟨he, h2⟩
          · push Not at h2
            by_cases h0 : ∀ x ∈ e, x ∉ B
            · exact Or.inl (Or.inl ⟨he, h0⟩)
            · push Not at h0
              exact Or.inl (Or.inr ⟨he, h0, h2⟩)
        · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
      rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
        Finset.card_union_of_disjoint hd01]
    have hDB_edges : D_B.card = E_1.card + 2 * E_2.card := by
      have hd12 : Disjoint E_1 E_2 := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases (Finset.mem_filter.mp h1).2.2 with ⟨x, hx, hxNotB⟩
        exact hxNotB ((Finset.mem_filter.mp h2).2 x hx)
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (g := fun p : ℂ × ℂ => s(p.1, p.2)) (t := E_1 ∪ E_2)]
      · rw [Finset.sum_union hd12]
        have h1 : ∀ e ∈ E_1, (∑ _p ∈ D_B.filter (fun p => s(p.1, p.2) = e), (1 : ℕ)) = 1 := by
          intro e he
          obtain ⟨heE, ⟨x, hx, hxB⟩, ⟨y, hy, hyNotB⟩⟩ := Finset.mem_filter.mp he
          induction e using Sym2.ind with
          | _ a b =>
            rw [Sym2.mem_iff] at hx hy
            by_cases haB : a ∈ B
            · have hbNotB : b ∉ B := by rcases hy with rfl | rfl; exact absurd haB hyNotB; exact hyNotB
              have hfilt : D_B.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b)} := by
                ext ⟨u, w⟩
                simp only [D_B, Finset.mem_filter, mem_dirEdges hvalE, Finset.mem_singleton,
                  Sym2.eq_iff, Prod.mk.injEq]
                constructor
                · rintro ⟨⟨_, huB⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                  · exact ⟨rfl, rfl⟩
                  · exact absurd huB hbNotB
                · rintro ⟨rfl, rfl⟩; exact ⟨⟨heE, haB⟩, Or.inl ⟨rfl, rfl⟩⟩
              rw [hfilt, Finset.sum_singleton]
            · have hbB : b ∈ B := by rcases hx with rfl | rfl; exact absurd hxB haB; exact hxB
              have hfilt : D_B.filter (fun p => s(p.1, p.2) = s(a, b)) = {(b, a)} := by
                ext ⟨u, w⟩
                simp only [D_B, Finset.mem_filter, mem_dirEdges hvalE, Finset.mem_singleton,
                  Sym2.eq_iff, Prod.mk.injEq]
                constructor
                · rintro ⟨⟨_, huB⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                  · exact absurd huB haB
                  · exact ⟨rfl, rfl⟩
                · rintro ⟨rfl, rfl⟩; exact ⟨⟨by rwa [Sym2.eq_swap], hbB⟩, Or.inr ⟨rfl, rfl⟩⟩
              rw [hfilt, Finset.sum_singleton]
        have h2 : ∀ e ∈ E_2, (∑ _p ∈ D_B.filter (fun p => s(p.1, p.2) = e), (1 : ℕ)) = 2 := by
          intro e he
          obtain ⟨heE, hallB⟩ := Finset.mem_filter.mp he
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := by
              have := hvalE.no_loops _ heE; rwa [Sym2.mk_isDiag_iff] at this
            have hfilt : D_B.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
              ext ⟨u, w⟩
              simp only [D_B, Finset.mem_filter, mem_dirEdges hvalE, Finset.mem_insert,
                Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
              constructor
              · rintro ⟨_, huw⟩; exact huw
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨heE, hallB _ (Sym2.mem_mk_left _ _)⟩, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨⟨by rwa [Sym2.eq_swap], hallB _ (Sym2.mem_mk_right _ _)⟩, Or.inr ⟨rfl, rfl⟩⟩
            rw [hfilt, Finset.sum_pair (fun h => hab (Prod.mk.inj h).1)]
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
          Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        omega
      · intro ⟨u, w⟩ hp
        obtain ⟨huwE, huB⟩ := Finset.mem_filter.mp hp
        rw [mem_dirEdges hvalE] at huwE
        rw [Finset.mem_union]
        by_cases hwB : w ∈ B
        · refine Or.inr (Finset.mem_filter.mpr ⟨huwE, fun x hx => ?_⟩)
          rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl; exact huB; exact hwB
        · exact Or.inl (Finset.mem_filter.mpr ⟨huwE,
            ⟨u, Sym2.mem_mk_left u w, huB⟩, ⟨w, Sym2.mem_mk_right u w, hwB⟩⟩)
    rw [← hE0_eq, ← hDB_sum, hDB_edges, hE_part]; omega
  refine ⟨B, hB_sub, h3_B, hbound1, by omega⟩

/-! ### 4.6: Harborth's Upper Bound by Strong Induction -/

theorem harborth_upper : ∀ n : ℕ, 1 ≤ n →
    ∀ V : Finset ℂ, V.card = n →
      (∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 ≤ ‖x - y‖) →
      ((unitEdges V).card : ℝ) ≤ 3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1 V hcard hsep
    classical
    -- Case 1: n ≤ 3
    by_cases hn3 : n ≤ 3
    · have he_le : 2 * (unitEdges V).card ≤ n * (n - 1) := by
        have h1 := unitEdges_card V
        have hsub : (letI := Classical.propDecidable;
            (V ×ˢ V).filter (fun p => ‖p.1 - p.2‖ = 1)) ⊆ V.offDiag := by
          intro ⟨a, b⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag] at hp ⊢
          refine ⟨hp.1.1, hp.1.2, ?_⟩
          intro h; subst h; simp at hp
        have hle := Finset.card_le_card hsub
        rw [h1, Finset.offDiag_card, hcard] at hle
        have : n * n - n = n * (n - 1) := by
          cases n with
          | zero => simp
          | succ m => simp [Nat.mul_succ, Nat.succ_mul]
        omega
      interval_cases n
      · have he0 : (unitEdges V).card = 0 := by omega
        rw [he0]
        have hsq : Real.sqrt (12 * (1 : ℝ) - 3) ≤ 3 := by
          rw [Real.sqrt_le_iff]; norm_num
        push_cast; linarith
      · have he1 : (unitEdges V).card ≤ 1 := by omega
        have he1R : ((unitEdges V).card : ℝ) ≤ 1 := by exact_mod_cast he1
        have hsq : Real.sqrt (12 * (2 : ℝ) - 3) ≤ 5 := by
          rw [Real.sqrt_le_iff]; norm_num
        push_cast; linarith
      · have he3 : (unitEdges V).card ≤ 3 := by omega
        have he3R : ((unitEdges V).card : ℝ) ≤ 3 := by exact_mod_cast he3
        have hsq : Real.sqrt (12 * (3 : ℝ) - 3) ≤ 6 := by
          rw [Real.sqrt_le_iff]; norm_num
        push_cast; linarith
    -- Case 2: n ≥ 4
    have hn4 : 4 ≤ n := by omega
    by_cases hlow : ∃ v ∈ V, (nbrs V (unitEdges V) v).card ≤ 2
    · -- Subcase 2a: some vertex v has RED degree ≤ 2; delete v and apply IH
      rcases hlow with ⟨v, hvV, hdv⟩
      let V' := V.erase v
      have hV'card : V'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hvV, hcard]
      have hsep' : ∀ x ∈ V', ∀ y ∈ V', x ≠ y → 1 ≤ ‖x - y‖ := fun x hx y hy hne =>
        hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hne
      have hIH := ih (n - 1) (by omega) (by omega) V' hV'card hsep'
      -- Bound (unitEdges V).card ≤ (unitEdges V').card + (nbrs V (unitEdges V) v).card
      have he_del : (unitEdges V).card ≤ (unitEdges V').card + (nbrs V (unitEdges V) v).card := by
        have hvalE := unitEdges_valid V hsep
        have hsub : unitEdges V ⊆ unitEdges V' ∪ (nbrs V (unitEdges V) v).image (fun u => s(v, u)) := by
          intro e he
          rw [Finset.mem_union]
          induction e using Sym2.ind with
          | _ a b =>
            obtain ⟨ha, hb, hd⟩ := mem_unitEdges.mp he
            by_cases hav : a = v
            · subst hav
              exact Or.inr (Finset.mem_image.mpr ⟨b, (mem_nbrs hvalE).mpr he, rfl⟩)
            · by_cases hbv : b = v
              · subst hbv
                refine Or.inr (Finset.mem_image.mpr ⟨a, (mem_nbrs hvalE).mpr (by rwa [Sym2.eq_swap]), Sym2.eq_swap⟩)
              · exact Or.inl (mem_unitEdges.mpr ⟨Finset.mem_erase.mpr ⟨hav, ha⟩,
                  Finset.mem_erase.mpr ⟨hbv, hb⟩, hd⟩)
        calc (unitEdges V).card
            ≤ (unitEdges V' ∪ (nbrs V (unitEdges V) v).image (fun u => s(v, u))).card :=
                Finset.card_le_card hsub
          _ ≤ (unitEdges V').card + ((nbrs V (unitEdges V) v).image (fun u => s(v, u))).card :=
                Finset.card_union_le _ _
          _ ≤ (unitEdges V').card + (nbrs V (unitEdges V) v).card :=
                Nat.add_le_add_left Finset.card_image_le _
      have he_delR : ((unitEdges V).card : ℝ) ≤ ((unitEdges V').card : ℝ) + 2 := by
        have : (unitEdges V).card ≤ (unitEdges V').card + 2 := by omega
        exact_mod_cast this
      have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hn1_cast] at hIH
      have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hsqrt_step : Real.sqrt (12 * (n : ℝ) - 3) ≤ 1 + Real.sqrt (12 * ((n : ℝ) - 1) - 3) := by
        have hnn1 : 0 ≤ 12 * ((n : ℝ) - 1) - 3 := by linarith
        have hnn2 : 0 ≤ 1 + Real.sqrt (12 * ((n : ℝ) - 1) - 3) := by
          linarith [Real.sqrt_nonneg (12 * ((n : ℝ) - 1) - 3)]
        rw [Real.sqrt_le_iff]
        refine ⟨hnn2, ?_⟩
        have hsq_eq : (Real.sqrt (12 * ((n : ℝ) - 1) - 3)) ^ 2 = 12 * ((n : ℝ) - 1) - 3 :=
          Real.sq_sqrt hnn1
        have h11 : (11 : ℝ) ≤ 2 * Real.sqrt (12 * ((n : ℝ) - 1) - 3) := by
          have h121 : (11 : ℝ) ^ 2 ≤ (2 * Real.sqrt (12 * ((n : ℝ) - 1) - 3)) ^ 2 := by
            nlinarith
          nlinarith [Real.sqrt_nonneg (12 * ((n : ℝ) - 1) - 3)]
        nlinarith
      linarith
    · -- Subcase 2b: every vertex has RED degree ≥ 3; apply peeling_step!
      push Not at hlow
      have hdeg3 : ∀ v ∈ V, 3 ≤ (nbrs V (unitEdges V) v).card := fun v hv => by
        have := hlow v hv; omega
      have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨B, hB_sub, h3B, hb1, hb2⟩ := peeling_step hsep hVne hdeg3
      set b := B.card
      have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hb3R : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h3B
      by_cases hcase : Real.sqrt (12 * (n : ℝ) - 3) ≤ (b : ℝ) + 3
      · have hb1R : ((unitEdges V).card : ℝ) + (b : ℝ) + 3 ≤ 3 * (n : ℝ) := by
          rw [← hcard]; exact_mod_cast hb1
        linarith
      · push Not at hcase
        have hsq_lt : ((b : ℝ) + 3) ^ 2 < 12 * (n : ℝ) - 3 := by
          have h1 : Real.sqrt (((b : ℝ) + 3) ^ 2) = (b : ℝ) + 3 :=
            Real.sqrt_sq (by linarith)
          rw [← h1] at hcase
          exact (Real.sqrt_lt_sqrt_iff (sq_nonneg _)).mp hcase
        have hbn_lt : b < n := by
          have hbnR : (b : ℝ) < (n : ℝ) := by nlinarith
          exact_mod_cast hbnR
        have hVB_card : (V \ B).card = n - b := by
          rw [Finset.card_sdiff_of_subset hB_sub, hcard]
        have hsep' : ∀ x ∈ V \ B, ∀ y ∈ V \ B, x ≠ y → 1 ≤ ‖x - y‖ := fun x hx y hy hne =>
          hsep x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 hne
        have hIH := ih (n - b) (by omega) (by omega) (V \ B) hVB_card hsep'
        have hnb_cast : ((n - b : ℕ) : ℝ) = (n : ℝ) - (b : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hbn_lt)]
        rw [hnb_cast] at hIH
        have hb2R : ((unitEdges V).card : ℝ) + 6 ≤ ((unitEdges (V \ B)).card : ℝ) + 3 * (b : ℝ) := by
          exact_mod_cast hb2
        have hsqrt_step : Real.sqrt (12 * (n : ℝ) - 3) ≤ 6 + Real.sqrt (12 * ((n : ℝ) - (b : ℝ)) - 3) := by
          have hnn1 : 0 ≤ 12 * ((n : ℝ) - (b : ℝ)) - 3 := by nlinarith
          have hnn2 : 0 ≤ 6 + Real.sqrt (12 * ((n : ℝ) - (b : ℝ)) - 3) := by
            linarith [Real.sqrt_nonneg (12 * ((n : ℝ) - (b : ℝ)) - 3)]
          rw [Real.sqrt_le_iff]
          refine ⟨hnn2, ?_⟩
          have hsq_eq : (Real.sqrt (12 * ((n : ℝ) - (b : ℝ)) - 3)) ^ 2 = 12 * ((n : ℝ) - (b : ℝ)) - 3 :=
            Real.sq_sqrt hnn1
          have hb3_lt : (b : ℝ) - 3 ≤ Real.sqrt (12 * ((n : ℝ) - (b : ℝ)) - 3) := by
            rw [Real.le_sqrt (by linarith) hnn1]; nlinarith
          nlinarith
        linarith

-- Isometric embedding of EuclideanSpace ℝ (Fin 2) into ℂ
def euclidToComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨x 0, x 1⟩

lemma euclidToComplex_inj : Function.Injective euclidToComplex := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

lemma euclidToComplex_norm_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖euclidToComplex x - euclidToComplex y‖ = dist x y := by
  have h1 : ‖euclidToComplex x - euclidToComplex y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [norm_sq_eq_normSq, Complex.normSq_apply]
    simp [euclidToComplex]; ring
  have h2 : (dist x y) ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have hnn1 : 0 ≤ ‖euclidToComplex x - euclidToComplex y‖ := norm_nonneg _
  have hnn2 : 0 ≤ dist x y := dist_nonneg
  nlinarith

theorem harborth_upper_euclid {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 1 ≤ A.card)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    {m : ℕ}
    (hm : letI := Classical.propDecidable
      ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card = 2 * m) :
    m ≤ ⌊3 * (A.card : ℝ) - Real.sqrt (12 * (A.card : ℝ) - 3)⌋₊ := by
  classical
  let V := A.image euclidToComplex
  have hVcard : V.card = A.card := Finset.card_image_of_injective A euclidToComplex_inj
  have hVsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 ≤ ‖x - y‖ := by
    intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    rw [euclidToComplex_norm_sub]
    exact hsep a ha b hb (fun h => hne (congrArg euclidToComplex h))
  have hpairs : (letI := Classical.propDecidable;
      ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card) =
      (letI := Classical.propDecidable;
      ((V ×ˢ V).filter (fun p => ‖p.1 - p.2‖ = 1)).card) := by
    refine Finset.card_bij (fun p _ => (euclidToComplex p.1, euclidToComplex p.2)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨Finset.mem_image_of_mem _ hp.1.1, Finset.mem_image_of_mem _ hp.1.2⟩,
        by rw [euclidToComplex_norm_sub]; exact hp.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      exact Prod.ext (euclidToComplex_inj (Prod.mk.inj heq).1)
        (euclidToComplex_inj (Prod.mk.inj heq).2)
    · intro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      rcases Finset.mem_image.mp hp.1.1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hp.1.2 with ⟨b, hb, rfl⟩
      refine ⟨(a, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, hb⟩, by rw [← euclidToComplex_norm_sub]; exact hp.2⟩
  have hm_eq : m = (unitEdges V).card := by
    have h1 := unitEdges_card V
    omega
  have hub := harborth_upper V.card (by omega) V rfl hVsep
  rw [hVcard] at hub
  rw [hm_eq]
  exact Nat.le_floor hub

end Harborth

namespace Erdos1084

lemma contacts_two_upper (n : ℕ) (hn : 2 ≤ n) :
    contacts 2 n ≤ ⌊3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3)⌋₊ := by
  refine contacts_le_of_upper fun A hcard hsep => ?_
  rcases unitPairs_card_even A with ⟨m, hm⟩
  have hdec : (letI := Classical.propDecidable;
      ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card) = 2 * m := by
    rw [unitPairs_card_eq A, hm]
  have hub := Harborth.harborth_upper_euclid (by omega : 1 ≤ A.card) hsep hdec
  rw [hcard] at hub
  omega

lemma contacts_two_eq (n : ℕ) (hn : 2 ≤ n) :
    contacts 2 n = ⌊3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3)⌋₊ :=
  le_antisymm (contacts_two_upper n hn) (contacts_two_lower n hn)

end Erdos1084

theorem Conjectures.Erdos.P1084 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let contacts (d n : ℕ) := sSup {m : ℕ | ∃ A : Finset (EuclideanSpace ℝ (Fin d)),
  A.card=n ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) ∧
  ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card = 2*m};
(∀ n : ℕ, contacts 1 n = n-1) ∧
(∀ n : ℕ, 2 ≤ n → contacts 2 n = ⌊3*(n : ℝ) - Real.sqrt (12*n-3)⌋₊) ∧
(∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ((d : ℝ)-ε)*n ≤ contacts d n ∧ (contacts d n : ℝ) ≤ 2^(C*d)*n)
) := by
  change (∀ n : ℕ, Erdos1084.contacts 1 n = n - 1) ∧
    (∀ n : ℕ, 2 ≤ n → Erdos1084.contacts 2 n = ⌊3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3)⌋₊) ∧
    (∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      ((d : ℝ) - ε) * (n : ℝ) ≤ (Erdos1084.contacts d n : ℝ) ∧
      (Erdos1084.contacts d n : ℝ) ≤ (2 : ℝ) ^ (C * (d : ℝ)) * (n : ℝ))
  refine ⟨Erdos1084.contacts_one_eq, Erdos1084.contacts_two_eq, 2, by norm_num, ?_⟩
  intro d hd ε hε
  filter_upwards [Erdos1084.contacts_asymptotic_lower d hd ε hε] with n hlo
  exact ⟨hlo, Erdos1084.contacts_upper_pow d n hd⟩
