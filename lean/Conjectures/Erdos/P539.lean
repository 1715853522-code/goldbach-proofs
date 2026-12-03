import Mathlib

/-!
Erdos Problem 539: distinct quotients a / gcd(a, b) for positive integer sets A of size n.

Attribution:
- Lower bound sqrt(n) <= h(n) (with c = 1) follows Erdos (1973, p. 125 eq. (5.2),
  crediting Erdos and Szemeredi) via the injective map a |-> (a / gcd(a, b0), b0 / gcd(a, b0)).
- Upper bound h(n) <= exp(C * sqrt(log n)) * sqrt(n) (with C = 7) follows the two-dimensional
  anti-diagonal strip and separating-suspension iteration of Johannes Schmitt et al.
  (ProofCouncil, arXiv:2607.09474, Appendix A; paper proof of the exp(C * sqrt(log n)) bound),
  combined here with explicit closed-form envelopes c_s = 2^(-(2^s)) and M_s = 18^(2^s) / 3.
-/

namespace Conjectures.Erdos.P539_aux

private noncomputable def quotients (A : Finset ℕ) : Finset ℕ :=
  open scoped Classical in
  letI := Classical.propDecidable
  (A ×ˢ A).image (fun p => p.1 / p.1.gcd p.2)

private noncomputable def hNat (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : Finset ℕ, 0 ∉ A ∧ A.card = n ∧ (quotients A).card = k}

private lemma mem_quotients_iff {A : Finset ℕ} {q : ℕ} :
    q ∈ quotients A ↔ ∃ a ∈ A, ∃ b ∈ A, a / a.gcd b = q := by
  classical
  unfold quotients
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

private lemma hNat_mem (n : ℕ) :
    ∃ A : Finset ℕ, 0 ∉ A ∧ A.card = n ∧ (quotients A).card = hNat n := by
  have hne : {k : ℕ | ∃ A : Finset ℕ, 0 ∉ A ∧ A.card = n ∧ (quotients A).card = k}.Nonempty := by
    refine ⟨(quotients (Finset.Icc 1 n)).card, Finset.Icc 1 n, ?_, ?_, rfl⟩
    · simp [Finset.mem_Icc]
    · simp [Nat.card_Icc]
  exact Nat.sInf_mem hne

private lemma hNat_le_of_set {n : ℕ} {A : Finset ℕ} (h0 : 0 ∉ A) (hcard : A.card = n) :
    hNat n ≤ (quotients A).card := by
  exact Nat.sInf_le ⟨A, h0, hcard, rfl⟩

private lemma quotients_eq_of_inst (inst : DecidableEq ℕ) (A : Finset ℕ) :
    @Finset.image (ℕ × ℕ) ℕ inst (fun p => p.1 / p.1.gcd p.2) (A ×ˢ A) = quotients A := by
  ext q
  rw [Finset.mem_image, mem_quotients_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product] at hab
    exact ⟨a, hab.1, b, hab.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

private lemma hNat_eq (inst : DecidableEq ℕ) (n : ℕ) :
    sInf {k : ℕ | ∃ A : Finset ℕ, 0 ∉ A ∧ A.card = n ∧
      (@Finset.image (ℕ × ℕ) ℕ inst (fun p => p.1 / p.1.gcd p.2) (A ×ˢ A)).card = k} = hNat n := by
  simp only [quotients_eq_of_inst]
  rfl

/-! ### Part 1: Lower bound (c = 1) -/

private lemma lower_bound {n : ℕ} (hn : 1 ≤ n) : Real.sqrt n ≤ (hNat n : ℝ) := by
  obtain ⟨A, h0, hcard, hq⟩ := hNat_mem n
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b₀, hb₀⟩ := hAne
  have hb₀pos : 0 < b₀ := Nat.pos_of_ne_zero (fun hb => h0 (hb ▸ hb₀))
  let φ : ℕ → ℕ × ℕ := fun a => (a / a.gcd b₀, b₀ / a.gcd b₀)
  have himg : A.image φ ⊆ quotients A ×ˢ quotients A := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact mem_quotients_iff.mpr ⟨a, ha, b₀, hb₀, rfl⟩
    · exact mem_quotients_iff.mpr ⟨b₀, hb₀, a, ha, by rw [Nat.gcd_comm]⟩
  have hinj : Set.InjOn φ A := by
    intro a₁ ha₁ a₂ ha₂ heq
    have h1 : a₁ / a₁.gcd b₀ = a₂ / a₂.gcd b₀ := congrArg Prod.fst heq
    have h2 : b₀ / a₁.gcd b₀ = b₀ / a₂.gcd b₀ := congrArg Prod.snd heq
    have hg1_pos : 0 < a₁.gcd b₀ := Nat.gcd_pos_of_pos_right a₁ hb₀pos
    have hg1_le : a₁.gcd b₀ ≤ b₀ := Nat.le_of_dvd hb₀pos (Nat.gcd_dvd_right a₁ b₀)
    have hq_pos : 0 < b₀ / a₁.gcd b₀ := Nat.div_pos hg1_le hg1_pos
    have hmul1 : (b₀ / a₁.gcd b₀) * a₁.gcd b₀ = b₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right a₁ b₀)
    have hmul2 : (b₀ / a₂.gcd b₀) * a₂.gcd b₀ = b₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right a₂ b₀)
    have hgcd_eq : a₁.gcd b₀ = a₂.gcd b₀ := by
      apply Nat.mul_left_cancel hq_pos
      rw [hmul1, h2, hmul2]
    calc a₁ = (a₁ / a₁.gcd b₀) * a₁.gcd b₀ := (Nat.div_mul_cancel (Nat.gcd_dvd_left a₁ b₀)).symm
      _ = (a₂ / a₂.gcd b₀) * a₂.gcd b₀ := by rw [h1, hgcd_eq]
      _ = a₂ := Nat.div_mul_cancel (Nat.gcd_dvd_left a₂ b₀)
  have hle_nat : n ≤ (hNat n) ^ 2 := by
    calc n = A.card := hcard.symm
      _ = (A.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (quotients A ×ˢ quotients A).card := Finset.card_le_card himg
      _ = (quotients A).card * (quotients A).card := Finset.card_product _ _
      _ = (hNat n) ^ 2 := by rw [hq, sq]
  have hle_real : (n : ℝ) ≤ (hNat n : ℝ) ^ 2 := by exact_mod_cast hle_nat
  calc Real.sqrt n ≤ Real.sqrt ((hNat n : ℝ) ^ 2) := Real.sqrt_le_sqrt hle_real
    _ = (hNat n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

/-! ### Part 2: Prime-power bridge from integer vectors to quotients -/

private def posDiff {d : ℕ} (F : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (F ×ˢ F).image (fun p i => max (p.1 i - p.2 i) 0)

private def diffSet {d : ℕ} (F : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (F ×ˢ F).image (fun p i => p.1 i - p.2 i)

private noncomputable def primeOf {d : ℕ} (i : Fin d) : ℕ :=
  Nat.nth Nat.Prime i.1

private lemma primeOf_prime {d : ℕ} (i : Fin d) : (primeOf i).Prime :=
  Nat.prime_nth_prime i.1

private lemma primeOf_inj {d : ℕ} : Function.Injective (primeOf (d := d)) := by
  intro i j hij
  have h := Nat.nth_injective Nat.infinite_setOfPred_prime hij
  exact Fin.ext h

private noncomputable def enc {d : ℕ} (v : Fin d → ℕ) : ℕ :=
  ∏ i : Fin d, (primeOf i) ^ (v i)

private lemma enc_pos {d : ℕ} (v : Fin d → ℕ) : 0 < enc v :=
  Finset.prod_pos (fun i _ => pow_pos (primeOf_prime i).pos _)

private lemma enc_ne_zero {d : ℕ} (v : Fin d → ℕ) : enc v ≠ 0 :=
  (enc_pos v).ne'

private lemma finsupp_sum_apply {ι α β : Type*} [DecidableEq ι] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx _ => simp [Finset.sum_insert hx]

private lemma enc_factorization_at {d : ℕ} (v : Fin d → ℕ) (j : Fin d) :
    (enc v).factorization (primeOf j) = v j := by
  unfold enc
  rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (primeOf_prime i).ne_zero)]
  rw [finsupp_sum_apply]
  rw [Finset.sum_eq_single j]
  · rw [Nat.Prime.factorization_pow (primeOf_prime j), Finsupp.single_eq_same]
  · intro i _ hij
    rw [Nat.Prime.factorization_pow (primeOf_prime i), Finsupp.single_apply]
    split_ifs with h
    · exact absurd (primeOf_inj h) hij
    · rfl
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma enc_factorization_not_mem {d : ℕ} (v : Fin d → ℕ) {q : ℕ}
    (hq : ∀ i : Fin d, primeOf i ≠ q) :
    (enc v).factorization q = 0 := by
  unfold enc
  rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (primeOf_prime i).ne_zero)]
  rw [finsupp_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [Nat.Prime.factorization_pow (primeOf_prime i), Finsupp.single_apply]
  split_ifs with h
  · exact absurd h (hq i)
  · rfl

private lemma enc_inj {d : ℕ} : Function.Injective (enc (d := d)) := by
  intro u v huv
  ext j
  have := congrArg (fun m => m.factorization (primeOf j)) huv
  simpa [enc_factorization_at] using this

private lemma enc_gcd {d : ℕ} (u v : Fin d → ℕ) :
    (enc u).gcd (enc v) = enc (fun i => min (u i) (v i)) := by
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left (enc_ne_zero u)) (enc_ne_zero _)
  intro q
  rw [Nat.factorization_gcd (enc_ne_zero u) (enc_ne_zero v)]
  simp only [Finsupp.inf_apply]
  by_cases hq : ∃ i : Fin d, primeOf i = q
  · obtain ⟨i, rfl⟩ := hq
    rw [enc_factorization_at, enc_factorization_at, enc_factorization_at]
  · simp only [not_exists] at hq
    rw [enc_factorization_not_mem u hq, enc_factorization_not_mem v hq,
      enc_factorization_not_mem _ hq]
    simp

private lemma enc_quot {d : ℕ} (u v : Fin d → ℕ) :
    enc u / (enc u).gcd (enc v) = enc (fun i => u i - v i) := by
  have hmul : (enc u).gcd (enc v) * enc (fun i => u i - v i) = enc u := by
    rw [enc_gcd]
    unfold enc
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← pow_add]
    congr 1
    dsimp only
    omega
  conv_lhs => arg 1; rw [← hmul]
  rw [Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left _ (enc_pos u))]

private lemma hNat_le_posDiff {d n : ℕ} (F : Finset (Fin d → ℤ)) (hcard : n ≤ F.card) :
    hNat n ≤ (posDiff F).card := by
  obtain ⟨F', hF'sub, hF'card⟩ := Finset.exists_subset_card_eq hcard
  let C₀Nat : ℕ := ∑ x ∈ F, ∑ i : Fin d, (x i).natAbs
  let C₀ : ℤ := (C₀Nat : ℤ)
  have hC₀ : ∀ x ∈ F, ∀ i : Fin d, 0 ≤ x i + C₀ := by
    intro x hx i
    have h1 : (x i).natAbs ≤ ∑ j : Fin d, (x j).natAbs :=
      Finset.single_le_sum (f := fun j => (x j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : ∑ j : Fin d, (x j).natAbs ≤ C₀Nat :=
      Finset.single_le_sum (f := fun y => ∑ j : Fin d, (y j).natAbs) (fun _ _ => Nat.zero_le _) hx
    have hle : (x i).natAbs ≤ C₀Nat := h1.trans h2
    dsimp only [C₀]
    omega
  let toNatVec : (Fin d → ℤ) → (Fin d → ℕ) := fun x i => (x i + C₀).toNat
  let ψ : (Fin d → ℤ) → ℕ := fun x => enc (toNatVec x)
  have hψ_inj : Set.InjOn ψ F' := by
    intro x hx y hy hxy
    have hv : toNatVec x = toNatVec y := enc_inj hxy
    ext i
    have hxi := congrFun hv i
    dsimp only [toNatVec] at hxi
    have hx0 := hC₀ x (hF'sub hx) i
    have hy0 := hC₀ y (hF'sub hy) i
    omega
  let A : Finset ℕ := F'.image ψ
  have hA0 : 0 ∉ A := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
    exact (enc_ne_zero _) hx
  have hAcard : A.card = n := by
    rw [Finset.card_image_of_injOn hψ_inj, hF'card]
  let encInt : (Fin d → ℤ) → ℕ := fun z => enc (fun i => (z i).toNat)
  have hqsub : quotients A ⊆ (posDiff F).image encInt := by
    intro q hq
    rcases mem_quotients_iff.mp hq with ⟨a, ha, b, hb, rfl⟩
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    refine Finset.mem_image.mpr ⟨fun i => max (x i - y i) 0, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hF'sub hx, hF'sub hy⟩, rfl⟩
    · dsimp only [ψ, encInt]
      rw [enc_quot]
      congr 1
      ext i
      dsimp only [toNatVec]
      have hx0 := hC₀ x (hF'sub hx) i
      have hy0 := hC₀ y (hF'sub hy) i
      omega
  calc hNat n ≤ (quotients A).card := hNat_le_of_set hA0 hAcard
    _ ≤ ((posDiff F).image encInt).card := Finset.card_le_card hqsub
    _ ≤ (posDiff F).card := Finset.card_image_le

/-! ### Part 3: Base anti-diagonal strip B_W -/

private def pair2 (a b : ℤ) : Fin 2 → ℤ := fun i => if i = 0 then a else b

private lemma pair2_inj : Function.Injective (fun p : ℤ × ℤ => pair2 p.1 p.2) := by
  intro p q hpq
  have h0 := congrFun hpq 0
  have h1 := congrFun hpq 1
  simp [pair2] at h0 h1
  exact Prod.ext h0 h1

private def baseStrip (W : ℕ) : Finset (Fin 2 → ℤ) :=
  (((Finset.Icc (0 : ℤ) (W ^ 2 : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (W ^ 2 : ℤ))).filter
    (fun p => (W : ℤ) ^ 2 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ (W : ℤ) ^ 2 + (W : ℤ) - 1)).image
    (fun p => pair2 p.1 p.2)

private lemma mem_baseStrip_iff {W : ℕ} {x : Fin 2 → ℤ} :
    x ∈ baseStrip W ↔
      0 ≤ x 0 ∧ x 0 ≤ (W : ℤ) ^ 2 ∧
      0 ≤ x 1 ∧ x 1 ≤ (W : ℤ) ^ 2 ∧
      (W : ℤ) ^ 2 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ (W : ℤ) ^ 2 + (W : ℤ) - 1 := by
  unfold baseStrip
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, hs1, hs2⟩, rfl⟩
    refine ⟨by simp [pair2]; exact ha0, by simp [pair2]; exact ha1,
      by simp [pair2]; exact hb0, by simp [pair2]; exact hb1,
      by simp [pair2]; exact hs1, by simp [pair2]; omega⟩
  · rintro ⟨h0, h1, h2, h3, hs1, hs2⟩
    refine ⟨x 0, x 1, ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, hs1, hs2⟩, ?_⟩
    ext i
    fin_cases i <;> rfl

private lemma baseStrip_card_lower {W : ℕ} (hW : 1 ≤ W) :
    W ^ 3 ≤ 2 * (baseStrip W).card := by
  let R := Finset.range W ×ˢ Finset.Icc ((W : ℤ) - 1) ((W : ℤ) ^ 2)
  let f : ℕ × ℤ → (Fin 2 → ℤ) := fun p => pair2 p.2 ((W : ℤ) ^ 2 + (p.1 : ℤ) - p.2)
  have hsub : R.image f ⊆ baseStrip W := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨t, i⟩, hti, rfl⟩
    rcases Finset.mem_product.mp hti with ⟨ht, hi⟩
    rw [Finset.mem_range] at ht
    rw [Finset.mem_Icc] at hi
    rw [mem_baseStrip_iff]
    have hW2 : (W : ℤ) ≤ (W : ℤ) ^ 2 := by nlinarith
    simp only [f, pair2, Fin.isValue, ↓reduceIte, one_ne_zero]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hinj : Set.InjOn f R := by
    intro ⟨t₁, i₁⟩ _ ⟨t₂, i₂⟩ _ heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    simp only [f, pair2, Fin.isValue, ↓reduceIte, one_ne_zero] at h0 h1
    have ht : t₁ = t₂ := by omega
    exact Prod.ext ht h0
  have hWle : W ≤ W ^ 2 + 2 := by
    zify
    nlinarith
  have hRcard : R.card = W * (W ^ 2 + 2 - W) := by
    rw [Finset.card_product, Finset.card_range, Int.card_Icc]
    have hnonneg : 0 ≤ (W : ℤ) ^ 2 + 1 - ((W : ℤ) - 1) := by nlinarith
    have hnat : ((W : ℤ) ^ 2 + 1 - ((W : ℤ) - 1)).toNat = W ^ 2 + 2 - W := by
      zify [hWle]
      rw [Int.toNat_of_nonneg hnonneg]
      ring
    rw [hnat]
  have hle_card : W * (W ^ 2 + 2 - W) ≤ (baseStrip W).card := by
    calc W * (W ^ 2 + 2 - W) = R.card := hRcard.symm
      _ = (R.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (baseStrip W).card := Finset.card_le_card hsub
  have hpoly : W ^ 3 ≤ 2 * (W * (W ^ 2 + 2 - W)) := by
    zify [hWle]
    nlinarith
  omega

private lemma baseStrip_posDiff_upper {W : ℕ} (hW : 1 ≤ W) :
    (posDiff (baseStrip W)).card ≤ 3 * W ^ 2 := by
  let S₁ := (Finset.Icc (0 : ℤ) (W ^ 2 : ℤ)).image (fun u => pair2 0 u)
  let S₂ := (Finset.Icc (1 : ℤ) (W ^ 2 : ℤ)).image (fun u => pair2 u 0)
  let S₃ := (Finset.Icc (1 : ℤ) ((W : ℤ) - 1) ×ˢ Finset.Icc (1 : ℤ) ((W : ℤ) - 1)).image
    (fun p => pair2 p.1 p.2)
  have hsub : posDiff (baseStrip W) ⊆ S₁ ∪ (S₂ ∪ S₃) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    rw [mem_baseStrip_iff] at hx hy
    have hz_eq : (fun i => max (p.1 i - p.2 i) 0) =
        pair2 (max (p.1 0 - p.2 0) 0) (max (p.1 1 - p.2 1) 0) := by
      ext i
      fin_cases i <;> rfl
    rw [hz_eq]
    by_cases h0 : max (p.1 0 - p.2 0) 0 = 0
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨max (p.1 1 - p.2 1) 0, ?_, ?_⟩)
      · rw [Finset.mem_Icc]; omega
      · rw [h0]
    · by_cases h1 : max (p.1 1 - p.2 1) 0 = 0
      · refine Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨max (p.1 0 - p.2 0) 0, ?_, ?_⟩))
        · rw [Finset.mem_Icc]; omega
        · rw [h1]
      · refine Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(max (p.1 0 - p.2 0) 0, max (p.1 1 - p.2 1) 0), ?_, rfl⟩))
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        omega
  have hS1 : S₁.card ≤ W ^ 2 + 1 := by
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    have hnonneg : (0 : ℤ) ≤ (W : ℤ) ^ 2 + 1 - 0 := by nlinarith
    zify
    rw [Int.toNat_of_nonneg hnonneg]
    ring_nf
    omega
  have hS2 : S₂.card ≤ W ^ 2 := by
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    have hnonneg : (0 : ℤ) ≤ (W : ℤ) ^ 2 + 1 - 1 := by nlinarith
    zify
    rw [Int.toNat_of_nonneg hnonneg]
    ring_nf
    omega
  have hS3 : S₃.card ≤ (W - 1) ^ 2 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Int.card_Icc]
    have hnat : ((W : ℤ) - 1 + 1 - 1).toNat = W - 1 := by omega
    rw [hnat, sq]
  have hpoly : (W ^ 2 + 1) + W ^ 2 + (W - 1) ^ 2 ≤ 3 * W ^ 2 := by
    zify [hW]
    nlinarith
  calc (posDiff (baseStrip W)).card
      ≤ (S₁ ∪ (S₂ ∪ S₃)).card := Finset.card_le_card hsub
    _ ≤ S₁.card + (S₂ ∪ S₃).card := Finset.card_union_le _ _
    _ ≤ S₁.card + (S₂.card + S₃.card) := by gcongr; exact Finset.card_union_le _ _
    _ ≤ (W ^ 2 + 1) + (W ^ 2 + (W - 1) ^ 2) := by omega
    _ ≤ 3 * W ^ 2 := by omega

private lemma baseStrip_diffSet_upper {W : ℕ} (hW : 1 ≤ W) :
    (diffSet (baseStrip W)).card ≤ 6 * W ^ 3 := by
  let I₁ := Finset.Icc (-(W : ℤ) ^ 2) ((W : ℤ) ^ 2)
  let I₂ := Finset.Icc (-((W : ℤ) - 1)) ((W : ℤ) - 1)
  let S := (I₁ ×ˢ I₂).image (fun p => pair2 p.1 (p.2 - p.1))
  have hsub : diffSet (baseStrip W) ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    rw [mem_baseStrip_iff] at hx hy
    refine Finset.mem_image.mpr ⟨(p.1 0 - p.2 0, (p.1 0 - p.2 0) + (p.1 1 - p.2 1)), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      omega
    · ext i
      fin_cases i
      · rfl
      · simp [pair2]
  have hI1 : I₁.card = 2 * W ^ 2 + 1 := by
    rw [Int.card_Icc]
    have hnonneg : (0 : ℤ) ≤ (W : ℤ) ^ 2 + 1 - -(W : ℤ) ^ 2 := by nlinarith
    zify
    rw [Int.toNat_of_nonneg hnonneg]
    ring
  have hI2 : I₂.card = 2 * W - 1 := by
    rw [Int.card_Icc]
    omega
  have h2W : 1 ≤ 2 * W := by omega
  have hpoly : (2 * W ^ 2 + 1) * (2 * W - 1) ≤ 6 * W ^ 3 := by
    zify [h2W]
    nlinarith
  calc (diffSet (baseStrip W)).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ (I₁ ×ˢ I₂).card := Finset.card_image_le
    _ = (2 * W ^ 2 + 1) * (2 * W - 1) := by rw [Finset.card_product, hI1, hI2]
    _ ≤ 6 * W ^ 3 := hpoly

/-! ### Part 4: Separating suspension S_K(F) -/

private def pack {d : ℕ} (j : ℤ) (u v : Fin d → ℤ) : Fin (2 * d + 1) → ℤ :=
  fun k =>
    if h0 : k.1 = 0 then j
    else if h1 : k.1 ≤ d then u ⟨k.1 - 1, by omega⟩
    else v ⟨k.1 - d - 1, by omega⟩

@[simp]
private lemma pack_zero {d : ℕ} (j : ℤ) (u v : Fin d → ℤ) :
    pack j u v ⟨0, by omega⟩ = j := by
  simp [pack]

@[simp]
private lemma pack_left {d : ℕ} (j : ℤ) (u v : Fin d → ℤ) (i : Fin d) :
    pack j u v ⟨i.1 + 1, by omega⟩ = u i := by
  simp only [pack, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    show i.1 + 1 ≤ d from i.isLt, Nat.add_sub_cancel]

@[simp]
private lemma pack_right {d : ℕ} (j : ℤ) (u v : Fin d → ℤ) (i : Fin d) :
    pack j u v ⟨i.1 + d + 1, by omega⟩ = v i := by
  have hnot : ¬ (i.1 + d + 1 ≤ d) := by omega
  have hne : i.1 + d + 1 ≠ 0 := by omega
  simp only [pack, hne, ↓reduceDIte, hnot]
  exact congrArg v (Fin.ext (by dsimp; omega))

private lemma pack_inj {d : ℕ} {j₁ j₂ : ℤ} {u₁ u₂ v₁ v₂ : Fin d → ℤ}
    (h : pack j₁ u₁ v₁ = pack j₂ u₂ v₂) : j₁ = j₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := congrFun h ⟨0, by omega⟩
    rw [pack_zero, pack_zero] at h0
    exact h0
  · ext i
    have hi := congrFun h ⟨i.1 + 1, by omega⟩
    rw [pack_left, pack_left] at hi
    exact hi
  · ext i
    have hi := congrFun h ⟨i.1 + d + 1, by omega⟩
    rw [pack_right, pack_right] at hi
    exact hi

private lemma pack_sub {d : ℕ} (j₁ j₂ : ℤ) (u₁ u₂ v₁ v₂ : Fin d → ℤ) :
    (fun k => pack j₁ u₁ v₁ k - pack j₂ u₂ v₂ k) =
      pack (j₁ - j₂) (fun i => u₁ i - u₂ i) (fun i => v₁ i - v₂ i) := by
  ext k
  unfold pack
  split_ifs <;> rfl

private lemma pack_posDiff {d : ℕ} (j₁ j₂ : ℤ) (u₁ u₂ v₁ v₂ : Fin d → ℤ) :
    (fun k => max (pack j₁ u₁ v₁ k - pack j₂ u₂ v₂ k) 0) =
      pack (max (j₁ - j₂) 0) (fun i => max (u₁ i - u₂ i) 0) (fun i => max (v₁ i - v₂ i) 0) := by
  ext k
  unfold pack
  split_ifs <;> rfl

private def suspShiftNat {d : ℕ} (F : Finset (Fin d → ℤ)) : ℕ :=
  1 + ∑ x ∈ F, ∑ y ∈ F, ∑ i : Fin d, (x i - y i).natAbs

private def suspShift {d : ℕ} (F : Finset (Fin d → ℤ)) : ℤ :=
  (suspShiftNat F : ℤ)

private lemma suspShift_bound {d : ℕ} {F : Finset (Fin d → ℤ)}
    {x y : Fin d → ℤ} (hx : x ∈ F) (hy : y ∈ F) (i : Fin d) :
    ((x i - y i).natAbs : ℤ) < suspShift F := by
  have h1 : (x i - y i).natAbs ≤ ∑ j : Fin d, (x j - y j).natAbs :=
    Finset.single_le_sum (f := fun j => (x j - y j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ∑ j : Fin d, (x j - y j).natAbs ≤ ∑ y' ∈ F, ∑ j : Fin d, (x j - y' j).natAbs :=
    Finset.single_le_sum (f := fun y' => ∑ j : Fin d, (x j - y' j).natAbs)
      (fun _ _ => Nat.zero_le _) hy
  have h3 : ∑ y' ∈ F, ∑ j : Fin d, (x j - y' j).natAbs ≤
      ∑ x' ∈ F, ∑ y' ∈ F, ∑ j : Fin d, (x' j - y' j).natAbs :=
    Finset.single_le_sum (f := fun x' => ∑ y' ∈ F, ∑ j : Fin d, (x' j - y' j).natAbs)
      (fun _ _ => Nat.zero_le _) hx
  have hnat : (x i - y i).natAbs < suspShiftNat F := by
    unfold suspShiftNat
    have h13 : (x i - y i).natAbs ≤ ∑ x' ∈ F, ∑ y' ∈ F, ∑ j : Fin d, (x' j - y' j).natAbs :=
      h1.trans (h2.trans h3)
    omega
  have hres : ((x i - y i).natAbs : ℤ) < (suspShiftNat F : ℤ) := by
    exact_mod_cast hnat
  exact hres

private def susp {d : ℕ} (K : ℕ) (F : Finset (Fin d → ℤ)) : Finset (Fin (2 * d + 1) → ℤ) :=
  let M := suspShift F
  ((Finset.range K) ×ˢ (F ×ˢ F)).image
    (fun p => pack (p.1 : ℤ) (fun i => p.2.1 i + (p.1 : ℤ) * M)
      (fun i => p.2.2 i - (p.1 : ℤ) * M))

private lemma susp_card {d : ℕ} (K : ℕ) (F : Finset (Fin d → ℤ)) :
    (susp K F).card = K * F.card ^ 2 := by
  unfold susp
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_product, Finset.card_range, sq]
  · intro p q hpq
    obtain ⟨hj, hu, hv⟩ := pack_inj hpq
    have h1 : p.1 = q.1 := by omega
    have h2 : p.2.1 = q.2.1 := by
      ext i
      have hi := congrFun hu i
      rw [h1] at hi
      omega
    have h3 : p.2.2 = q.2.2 := by
      ext i
      have hi := congrFun hv i
      rw [h1] at hi
      omega
    exact Prod.ext h1 (Prod.ext h2 h3)

private lemma susp_posDiff_upper {d : ℕ} (K : ℕ) (F : Finset (Fin d → ℤ)) :
    (posDiff (susp K F)).card ≤ (posDiff F).card ^ 2 + 2 * (K - 1) * (diffSet F).card := by
  let M := suspShift F
  let S₀ := (posDiff F ×ˢ posDiff F).image (fun p => pack 0 p.1 p.2)
  let S₁ := (Finset.Icc 1 (K - 1) ×ˢ diffSet F).image
    (fun p => pack (p.1 : ℤ) (fun i => p.2 i + (p.1 : ℤ) * M) (fun _ => 0))
  let S₂ := (Finset.Icc 1 (K - 1) ×ˢ diffSet F).image
    (fun p => pack 0 (fun _ => 0) (fun i => p.2 i + (p.1 : ℤ) * M))
  have hMpos : 0 < M := by dsimp only [M]; unfold suspShift suspShiftNat; omega
  have hsub : posDiff (susp K F) ⊆ S₀ ∪ (S₁ ∪ S₂) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨w₁, w₂⟩, hw, rfl⟩
    rcases Finset.mem_product.mp hw with ⟨hw₁, hw₂⟩
    dsimp only at hw₁ hw₂
    unfold susp at hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨⟨j, x, y⟩, hjxy, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨⟨ℓ, x', y'⟩, hℓxy', rfl⟩
    rcases Finset.mem_product.mp hjxy with ⟨hj, hxy⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rcases Finset.mem_product.mp hℓxy' with ⟨hℓ, hxy'⟩
    rcases Finset.mem_product.mp hxy' with ⟨hx', hy'⟩
    dsimp only at hj hx hy hℓ hx' hy'
    rw [Finset.mem_range] at hj hℓ
    rw [pack_posDiff]
    rcases lt_trichotomy j ℓ with hlt | rfl | hgt
    · refine Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(ℓ - j, fun i => y i - y' i), ?_, ?_⟩))
      · refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨(y, y'), Finset.mem_product.mpr ⟨hy, hy'⟩, rfl⟩
      · have hzero : max ((j : ℤ) - (ℓ : ℤ)) 0 = 0 := by omega
        have ha : (1 : ℤ) ≤ ((ℓ - j : ℕ) : ℤ) := by omega
        have hu : (fun i => max ((x i + (j : ℤ) * M) - (x' i + (ℓ : ℤ) * M)) 0) = fun _ => 0 := by
          ext i
          have hbd := suspShift_bound hx hx' i
          have hle : (x i + (j : ℤ) * M) - (x' i + (ℓ : ℤ) * M) ≤ 0 := by
            have h1 : x i - x' i < M := by dsimp only [M]; omega
            have h2 : ((ℓ - j : ℕ) : ℤ) * M ≥ 1 * M := by nlinarith
            have h3 : (j : ℤ) - (ℓ : ℤ) = -((ℓ - j : ℕ) : ℤ) := by omega
            nlinarith
          exact max_eq_right hle
        have hv : (fun i => max ((y i - (j : ℤ) * M) - (y' i - (ℓ : ℤ) * M)) 0) =
            fun i => (y i - y' i) + ((ℓ - j : ℕ) : ℤ) * M := by
          ext i
          have hbd := suspShift_bound hy hy' i
          have hge : 0 ≤ (y i - (j : ℤ) * M) - (y' i - (ℓ : ℤ) * M) := by
            have h1 : -M < y i - y' i := by dsimp only [M]; omega
            have h2 : ((ℓ - j : ℕ) : ℤ) * M ≥ 1 * M := by nlinarith
            have h3 : (ℓ : ℤ) - (j : ℤ) = ((ℓ - j : ℕ) : ℤ) := by omega
            nlinarith
          rw [max_eq_left hge]
          have h3 : (ℓ : ℤ) - (j : ℤ) = ((ℓ - j : ℕ) : ℤ) := by omega
          nlinarith
        rw [hzero, hu, hv]
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(fun i => max (x i - x' i) 0, fun i => max (y i - y' i) 0), ?_, ?_⟩)
      · refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨(x, x'), Finset.mem_product.mpr ⟨hx, hx'⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨(y, y'), Finset.mem_product.mpr ⟨hy, hy'⟩, rfl⟩
      · simp [sub_self, max_self]
    · refine Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(j - ℓ, fun i => x i - x' i), ?_, ?_⟩))
      · refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨(x, x'), Finset.mem_product.mpr ⟨hx, hx'⟩, rfl⟩
      · have hpos : max ((j : ℤ) - (ℓ : ℤ)) 0 = ((j - ℓ : ℕ) : ℤ) := by omega
        have ha : (1 : ℤ) ≤ ((j - ℓ : ℕ) : ℤ) := by omega
        have hu : (fun i => max ((x i + (j : ℤ) * M) - (x' i + (ℓ : ℤ) * M)) 0) =
            fun i => (x i - x' i) + ((j - ℓ : ℕ) : ℤ) * M := by
          ext i
          have hbd := suspShift_bound hx hx' i
          have hge : 0 ≤ (x i + (j : ℤ) * M) - (x' i + (ℓ : ℤ) * M) := by
            have h1 : -M < x i - x' i := by dsimp only [M]; omega
            have h2 : ((j - ℓ : ℕ) : ℤ) * M ≥ 1 * M := by nlinarith
            have h3 : (j : ℤ) - (ℓ : ℤ) = ((j - ℓ : ℕ) : ℤ) := by omega
            nlinarith
          rw [max_eq_left hge]
          have h3 : (j : ℤ) - (ℓ : ℤ) = ((j - ℓ : ℕ) : ℤ) := by omega
          nlinarith
        have hv : (fun i => max ((y i - (j : ℤ) * M) - (y' i - (ℓ : ℤ) * M)) 0) = fun _ => 0 := by
          ext i
          have hbd := suspShift_bound hy hy' i
          have hle : (y i - (j : ℤ) * M) - (y' i - (ℓ : ℤ) * M) ≤ 0 := by
            have h1 : y i - y' i < M := by dsimp only [M]; omega
            have h2 : ((j - ℓ : ℕ) : ℤ) * M ≥ 1 * M := by nlinarith
            have h3 : (ℓ : ℤ) - (j : ℤ) = -((j - ℓ : ℕ) : ℤ) := by omega
            nlinarith
          exact max_eq_right hle
        rw [hpos, hu, hv]
  have hS₀ : S₀.card ≤ (posDiff F).card ^ 2 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, sq]
  have hS₁ : S₁.card ≤ (K - 1) * (diffSet F).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Icc]
    simp
  have hS₂ : S₂.card ≤ (K - 1) * (diffSet F).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Icc]
    simp
  calc (posDiff (susp K F)).card
      ≤ (S₀ ∪ (S₁ ∪ S₂)).card := Finset.card_le_card hsub
    _ ≤ S₀.card + (S₁ ∪ S₂).card := Finset.card_union_le _ _
    _ ≤ S₀.card + (S₁.card + S₂.card) := by gcongr; exact Finset.card_union_le _ _
    _ ≤ (posDiff F).card ^ 2 + ((K - 1) * (diffSet F).card + (K - 1) * (diffSet F).card) := by gcongr
    _ = (posDiff F).card ^ 2 + 2 * (K - 1) * (diffSet F).card := by ring

private lemma susp_diffSet_upper {d : ℕ} {K : ℕ} (hK : 1 ≤ K) (F : Finset (Fin d → ℤ)) :
    (diffSet (susp K F)).card ≤ (2 * K - 1) * (diffSet F).card ^ 2 := by
  let M := suspShift F
  let I := Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ)
  let S := (I ×ˢ (diffSet F ×ˢ diffSet F)).image
    (fun p => pack p.1 (fun i => p.2.1 i + p.1 * M) (fun i => p.2.2 i - p.1 * M))
  have hsub : diffSet (susp K F) ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨w₁, w₂⟩, hw, rfl⟩
    rcases Finset.mem_product.mp hw with ⟨hw₁, hw₂⟩
    unfold susp at hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨⟨j, x, y⟩, hjxy, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨⟨ℓ, x', y'⟩, hℓxy', rfl⟩
    rcases Finset.mem_product.mp hjxy with ⟨hj, hxy⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rcases Finset.mem_product.mp hℓxy' with ⟨hℓ, hxy'⟩
    rcases Finset.mem_product.mp hxy' with ⟨hx', hy'⟩
    rw [Finset.mem_range] at hj hℓ
    rw [pack_sub]
    refine Finset.mem_image.mpr ⟨((j : ℤ) - (ℓ : ℤ), (fun i => x i - x' i, fun i => y i - y' i)), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_image.mpr ⟨(x, x'), Finset.mem_product.mpr ⟨hx, hx'⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(y, y'), Finset.mem_product.mpr ⟨hy, hy'⟩, rfl⟩
    · congr 1
      · ext i; ring
      · ext i; ring
  have hI : I.card = 2 * K - 1 := by
    rw [Int.card_Icc]
    omega
  calc (diffSet (susp K F)).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ (I ×ˢ (diffSet F ×ˢ diffSet F)).card := Finset.card_image_le
    _ = (2 * K - 1) * (diffSet F).card ^ 2 := by
        rw [Finset.card_product, Finset.card_product, hI, sq]

/-! ### Part 5: Explicit inductive family and closed-form envelopes -/

private def dim : ℕ → ℕ
  | 0 => 2
  | s + 1 => 2 * dim s + 1

private def Ffam : (s : ℕ) → ℕ → Finset (Fin (dim s) → ℤ)
  | 0, W => baseStrip W
  | s + 1, W => susp W (Ffam s W)

private def aExp (s : ℕ) : ℕ := 2 ^ (s + 2) - 1

private def bExp (s : ℕ) : ℕ := 2 ^ (s + 1)

private lemma aExp_succ (s : ℕ) : 2 * aExp s + 1 = aExp (s + 1) := by
  unfold aExp
  have h1 : 1 ≤ 2 ^ (s + 2) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 2 ^ (s + 1 + 2) = 2 * 2 ^ (s + 2) := by ring
  omega

private lemma bExp_succ (s : ℕ) : 2 * bExp s = bExp (s + 1) := by
  unfold bExp
  ring

private lemma aExp_add_one (s : ℕ) : aExp s + 1 = 2 * bExp s := by
  unfold aExp bExp
  have h1 : 1 ≤ 2 ^ (s + 2) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by ring
  omega

private lemma Ffam_card_lower (s : ℕ) {W : ℕ} (hW : 1 ≤ W) :
    W ^ aExp s ≤ 2 ^ (2 ^ s) * (Ffam s W).card := by
  induction s with
  | zero =>
    change W ^ aExp 0 ≤ 2 ^ (2 ^ 0) * (baseStrip W).card
    simpa [aExp] using baseStrip_card_lower hW
  | succ s ih =>
    rw [← aExp_succ]
    change W ^ (2 * aExp s + 1) ≤ 2 ^ (2 ^ (s + 1)) * (susp W (Ffam s W)).card
    rw [susp_card]
    have hpow : 2 ^ (2 ^ (s + 1)) = (2 ^ (2 ^ s)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    rw [hpow]
    calc W ^ (2 * aExp s + 1)
        = W * (W ^ aExp s) ^ 2 := by ring
      _ ≤ W * (2 ^ (2 ^ s) * (Ffam s W).card) ^ 2 := by gcongr
      _ = (2 ^ (2 ^ s)) ^ 2 * (W * (Ffam s W).card ^ 2) := by ring

private lemma Ffam_env_upper (s : ℕ) {W : ℕ} (hW : 1 ≤ W) :
    3 * (posDiff (Ffam s W)).card ≤ 18 ^ (2 ^ s) * W ^ bExp s ∧
    3 * (diffSet (Ffam s W)).card ≤ 18 ^ (2 ^ s) * W ^ aExp s := by
  induction s with
  | zero =>
    constructor
    · change 3 * (posDiff (baseStrip W)).card ≤ 18 ^ (2 ^ 0) * W ^ bExp 0
      have h1 := baseStrip_posDiff_upper hW
      simpa [bExp] using (by omega : 3 * (posDiff (baseStrip W)).card ≤ 18 * W ^ 2)
    · change 3 * (diffSet (baseStrip W)).card ≤ 18 ^ (2 ^ 0) * W ^ aExp 0
      have h2 := baseStrip_diffSet_upper hW
      simpa [aExp] using (by omega : 3 * (diffSet (baseStrip W)).card ≤ 18 * W ^ 3)
  | succ s ih =>
    obtain ⟨ihP, ihD⟩ := ih
    let M : ℕ := 18 ^ (2 ^ s)
    have hMge : 6 ≤ M := by
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
      calc 6 ≤ 18 ^ 1 := by norm_num
        _ ≤ 18 ^ (2 ^ s) := Nat.pow_le_pow_right (by norm_num) h1
    have hM2 : 18 ^ (2 ^ (s + 1)) = M ^ 2 := by
      dsimp only [M]
      rw [← pow_mul, pow_succ]
    constructor
    · change 3 * (posDiff (susp W (Ffam s W))).card ≤ 18 ^ (2 ^ (s + 1)) * W ^ bExp (s + 1)
      have hp := susp_posDiff_upper W (Ffam s W)
      have h9 : 9 * (posDiff (susp W (Ffam s W))).card ≤
          (3 * (posDiff (Ffam s W)).card) ^ 2 + 6 * W * (3 * (diffSet (Ffam s W)).card) := by
        calc 9 * (posDiff (susp W (Ffam s W))).card
            ≤ 9 * ((posDiff (Ffam s W)).card ^ 2 + 2 * (W - 1) * (diffSet (Ffam s W)).card) := by
              gcongr
          _ ≤ 9 * ((posDiff (Ffam s W)).card ^ 2 + 2 * W * (diffSet (Ffam s W)).card) := by
              gcongr; omega
          _ = (3 * (posDiff (Ffam s W)).card) ^ 2 + 6 * W * (3 * (diffSet (Ffam s W)).card) := by
              ring
      have hstep : 9 * (posDiff (susp W (Ffam s W))).card ≤ 3 * (M ^ 2 * W ^ bExp (s + 1)) := by
        calc 9 * (posDiff (susp W (Ffam s W))).card
            ≤ (3 * (posDiff (Ffam s W)).card) ^ 2 + 6 * W * (3 * (diffSet (Ffam s W)).card) := h9
          _ ≤ (M * W ^ bExp s) ^ 2 + 6 * W * (M * W ^ aExp s) := by gcongr
          _ = M ^ 2 * W ^ (2 * bExp s) + 6 * M * W ^ (aExp s + 1) := by ring
          _ = (M ^ 2 + 6 * M) * W ^ bExp (s + 1) := by
              rw [bExp_succ, aExp_add_one, ← bExp_succ]
              ring
          _ ≤ 3 * (M ^ 2 * W ^ bExp (s + 1)) := by
              have hMM : M ^ 2 + 6 * M ≤ 3 * M ^ 2 := by nlinarith
              calc (M ^ 2 + 6 * M) * W ^ bExp (s + 1)
                  ≤ (3 * M ^ 2) * W ^ bExp (s + 1) := by gcongr
                _ = 3 * (M ^ 2 * W ^ bExp (s + 1)) := by ring
      rw [hM2]
      have hstep' : 3 * (3 * (posDiff (susp W (Ffam s W))).card) ≤
          3 * (M ^ 2 * W ^ bExp (s + 1)) := by linarith [hstep]
      exact Nat.le_of_mul_le_mul_left hstep' (by norm_num)
    · change 3 * (diffSet (susp W (Ffam s W))).card ≤ 18 ^ (2 ^ (s + 1)) * W ^ aExp (s + 1)
      have hd := susp_diffSet_upper hW (Ffam s W)
      have h9 : 9 * (diffSet (susp W (Ffam s W))).card ≤
          2 * W * (3 * (diffSet (Ffam s W)).card) ^ 2 := by
        calc 9 * (diffSet (susp W (Ffam s W))).card
            ≤ 9 * ((2 * W - 1) * (diffSet (Ffam s W)).card ^ 2) := by gcongr
          _ ≤ 9 * (2 * W * (diffSet (Ffam s W)).card ^ 2) := by gcongr; omega
          _ = 2 * W * (3 * (diffSet (Ffam s W)).card) ^ 2 := by ring
      have hstep : 9 * (diffSet (susp W (Ffam s W))).card ≤ 3 * (M ^ 2 * W ^ aExp (s + 1)) := by
        calc 9 * (diffSet (susp W (Ffam s W))).card
            ≤ 2 * W * (3 * (diffSet (Ffam s W)).card) ^ 2 := h9
          _ ≤ 2 * W * (M * W ^ aExp s) ^ 2 := by gcongr
          _ = 2 * (M ^ 2 * W ^ (2 * aExp s + 1)) := by ring
          _ = 2 * (M ^ 2 * W ^ aExp (s + 1)) := by rw [aExp_succ]
          _ ≤ 3 * (M ^ 2 * W ^ aExp (s + 1)) := by gcongr; norm_num
      rw [hM2]
      have hstep' : 3 * (3 * (diffSet (susp W (Ffam s W))).card) ≤
          3 * (M ^ 2 * W ^ aExp (s + 1)) := by linarith [hstep]
      exact Nat.le_of_mul_le_mul_left hstep' (by norm_num)

/-! ### Part 6: Upper bound optimization (C = 7) -/

private lemma upper_bound {n : ℕ} (hn : 10 ≤ n) :
    (hNat n : ℝ) ≤ Real.exp (7 * Real.sqrt (Real.log n)) * Real.sqrt n := by
  have hn_real : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_gt1 : 1 < Real.log n := by
    rw [← Real.exp_lt_exp, Real.exp_log hn_pos]
    linarith [Real.exp_one_lt_d9]
  set L : ℝ := Real.sqrt (Real.log n)
  have hL_gt1 : 1 < L :=
    Real.lt_sqrt_of_sq_lt (by linarith : (1 : ℝ) ^ 2 < Real.log n)
  have hL_pos : 0 < L := by linarith
  let k : ℕ := Nat.floor L
  have hk_ge1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hL_gt1.le)
  let s : ℕ := Nat.log 2 k
  have h2s_le_k : 2 ^ s ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hk_lt_2s1 : k < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have h2s_le_L : (2 ^ s : ℝ) ≤ L := by
    have hkL : (k : ℝ) ≤ L := Nat.floor_le hL_pos.le
    have h2sk : (2 ^ s : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2s_le_k
    linarith
  have hL_lt_2s1 : L < (2 ^ (s + 1) : ℝ) := by
    have hLk : L < (k : ℝ) + 1 := Nat.lt_floor_add_one L
    have hk2 : k + 1 ≤ 2 ^ (s + 1) := hk_lt_2s1
    have hk2r : (k : ℝ) + 1 ≤ (2 ^ (s + 1) : ℝ) := by exact_mod_cast hk2
    linarith
  have h2s1_le_a : 2 ^ (s + 1) ≤ aExp s := by
    unfold aExp
    have h1 : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by ring
    omega
  have hL_lt_a : L < (aExp s : ℝ) := by
    have ha : (2 ^ (s + 1) : ℝ) ≤ (aExp s : ℝ) := by exact_mod_cast h2s1_le_a
    linarith
  have ha_pos : (0 : ℝ) < (aExp s : ℝ) := by linarith
  have ha_ne : aExp s ≠ 0 := by
    have : 2 ^ (s + 1) ≥ 2 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let Y : ℝ := (2 ^ (2 ^ s) : ℝ) * (n : ℝ)
  have hY_ge1 : 1 ≤ Y := by
    have h2ge1 : (1 : ℝ) ≤ (2 ^ (2 ^ s) : ℝ) := by exact_mod_cast Nat.one_le_pow (2 ^ s) 2 (by norm_num)
    nlinarith
  let X : ℝ := Y ^ (1 / (aExp s : ℝ))
  have hX_ge1 : 1 ≤ X := by
    exact Real.one_le_rpow hY_ge1 (by positivity)
  let W : ℕ := Nat.ceil X
  have hW_ge1 : 1 ≤ W := by
    have : (1 : ℝ) ≤ (W : ℝ) := hX_ge1.trans (Nat.le_ceil X)
    exact_mod_cast this
  have hX_pow : X ^ aExp s = Y := by
    dsimp only [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  have hW_pow_real : Y ≤ (W : ℝ) ^ aExp s := by
    rw [← hX_pow]
    exact pow_le_pow_left₀ (by linarith) (Nat.le_ceil X) (aExp s)
  have hW_pow_nat : 2 ^ (2 ^ s) * n ≤ W ^ aExp s := by
    dsimp only [Y] at hW_pow_real
    exact_mod_cast hW_pow_real
  have hcard_ge : n ≤ (Ffam s W).card := by
    have hlow := Ffam_card_lower s hW_ge1
    have hmul : 2 ^ (2 ^ s) * n ≤ 2 ^ (2 ^ s) * (Ffam s W).card := hW_pow_nat.trans hlow
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by norm_num) _)
  have h_le_pos : hNat n ≤ (posDiff (Ffam s W)).card := hNat_le_posDiff (Ffam s W) hcard_ge
  have h_pos_env := (Ffam_env_upper s hW_ge1).1
  have h_le_M : hNat n ≤ 18 ^ (2 ^ s) * W ^ bExp s := by
    have h3 : 3 * hNat n ≤ 3 * (posDiff (Ffam s W)).card := Nat.mul_le_mul_left 3 h_le_pos
    have h4 : 3 * hNat n ≤ 18 ^ (2 ^ s) * W ^ bExp s := h3.trans h_pos_env
    omega
  have hW_lt_2X : (W : ℝ) ≤ 2 * X := by
    have hc : (W : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hb_eq_2_2s : bExp s = 2 * 2 ^ s := by
    unfold bExp
    ring
  have h2_b : (2 : ℝ) ^ bExp s = (4 : ℝ) ^ (2 ^ s) := by
    rw [hb_eq_2_2s, pow_mul]
    norm_num
  have hX_b : X ^ bExp s = Y ^ ((bExp s : ℝ) / (aExp s : ℝ)) := by
    dsimp only [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    ring
  have hb_le_a : bExp s ≤ aExp s := by
    unfold bExp aExp
    have h1 : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by ring
    omega
  have hba_le1 : (bExp s : ℝ) / (aExp s : ℝ) ≤ 1 := by
    rw [div_le_one ha_pos]
    exact_mod_cast hb_le_a
  have hba_nonneg : 0 ≤ (bExp s : ℝ) / (aExp s : ℝ) := by positivity
  have hY_split : Y ^ ((bExp s : ℝ) / (aExp s : ℝ)) =
      (2 ^ (2 ^ s) : ℝ) ^ ((bExp s : ℝ) / (aExp s : ℝ)) *
      (n : ℝ) ^ ((bExp s : ℝ) / (aExp s : ℝ)) := by
    dsimp only [Y]
    exact Real.mul_rpow (by positivity) (by positivity)
  have h2s_rpow : (2 ^ (2 ^ s) : ℝ) ^ ((bExp s : ℝ) / (aExp s : ℝ)) ≤ (2 ^ (2 ^ s) : ℝ) := by
    have h2ge1 : (1 : ℝ) ≤ (2 ^ (2 ^ s) : ℝ) := by exact_mod_cast Nat.one_le_pow (2 ^ s) 2 (by norm_num)
    calc (2 ^ (2 ^ s) : ℝ) ^ ((bExp s : ℝ) / (aExp s : ℝ))
        ≤ (2 ^ (2 ^ s) : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2ge1 hba_le1
      _ = (2 ^ (2 ^ s) : ℝ) := Real.rpow_one _
  have hba_split : (bExp s : ℝ) / (aExp s : ℝ) = 1 / 2 + 1 / (2 * (aExp s : ℝ)) := by
    have ha_b : (aExp s : ℝ) + 1 = 2 * (bExp s : ℝ) := by exact_mod_cast aExp_add_one s
    field_simp
    linarith
  have hn_rpow : (n : ℝ) ^ ((bExp s : ℝ) / (aExp s : ℝ)) =
      Real.sqrt n * Real.exp (Real.log n / (2 * (aExp s : ℝ))) := by
    rw [hba_split, Real.rpow_add hn_pos, ← Real.sqrt_eq_rpow]
    congr 1
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1
    ring
  have hlog_div : Real.log n / (2 * (aExp s : ℝ)) ≤ (1 / 2) * L := by
    have hLsq : L * L = Real.log n := Real.mul_self_sqrt (by linarith)
    rw [div_le_iff₀ (by positivity)]
    calc Real.log n = L * L := hLsq.symm
      _ ≤ (aExp s : ℝ) * L := by gcongr
      _ = (1 / 2) * L * (2 * (aExp s : ℝ)) := by ring
  have h144 : (18 : ℝ) ^ (2 ^ s) * (2 : ℝ) ^ bExp s * (2 ^ (2 ^ s) : ℝ) =
      Real.exp ((2 ^ s : ℝ) * Real.log 144) := by
    rw [h2_b]
    have hprod : (18 : ℝ) ^ (2 ^ s) * (4 : ℝ) ^ (2 ^ s) * (2 ^ (2 ^ s) : ℝ) = (144 : ℝ) ^ (2 ^ s) := by
      have h2cast : (2 ^ (2 ^ s) : ℝ) = (2 : ℝ) ^ (2 ^ s) := rfl
      rw [h2cast, ← mul_pow, ← mul_pow]
      norm_num
    rw [hprod, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    congr 1
    push_cast
    ring
  have hlog144 : Real.log 144 + 1 / 2 ≤ 7 := by
    have hle : Real.log 144 ≤ Real.log ((2 : ℝ) ^ 8) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hle
    norm_num at hle
    linarith [Real.log_two_lt_d9]
  calc (hNat n : ℝ)
      ≤ (18 : ℝ) ^ (2 ^ s) * (W : ℝ) ^ bExp s := by exact_mod_cast h_le_M
    _ ≤ (18 : ℝ) ^ (2 ^ s) * (2 * X) ^ bExp s := by gcongr
    _ = (18 : ℝ) ^ (2 ^ s) * (2 : ℝ) ^ bExp s * X ^ bExp s := by rw [mul_pow]; ring
    _ = (18 : ℝ) ^ (2 ^ s) * (2 : ℝ) ^ bExp s *
          ((2 ^ (2 ^ s) : ℝ) ^ ((bExp s : ℝ) / (aExp s : ℝ)) *
          (n : ℝ) ^ ((bExp s : ℝ) / (aExp s : ℝ))) := by rw [hX_b, hY_split]
    _ ≤ (18 : ℝ) ^ (2 ^ s) * (2 : ℝ) ^ bExp s *
          ((2 ^ (2 ^ s) : ℝ) * (n : ℝ) ^ ((bExp s : ℝ) / (aExp s : ℝ))) := by
        gcongr
    _ = Real.exp ((2 ^ s : ℝ) * Real.log 144) *
          (Real.sqrt n * Real.exp (Real.log n / (2 * (aExp s : ℝ)))) := by
        rw [hn_rpow, ← h144]
        ring
    _ = Real.exp ((2 ^ s : ℝ) * Real.log 144 + Real.log n / (2 * (aExp s : ℝ))) * Real.sqrt n := by
        rw [Real.exp_add]
        ring
    _ ≤ Real.exp (7 * L) * Real.sqrt n := by
        gcongr
        have hlog144_nonneg : 0 ≤ Real.log 144 := Real.log_nonneg (by norm_num)
        calc (2 ^ s : ℝ) * Real.log 144 + Real.log n / (2 * (aExp s : ℝ))
            ≤ L * Real.log 144 + (1 / 2) * L := by gcongr
          _ = (Real.log 144 + 1 / 2) * L := by ring
          _ ≤ 7 * L := by gcongr

end Conjectures.Erdos.P539_aux

theorem Conjectures.Erdos.P539 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let quotients (A : Finset ℕ) := (A ×ˢ A).image (fun p => p.1 / p.1.gcd p.2);
let h (n : ℕ) := sInf {k : ℕ | ∃ A : Finset ℕ, 0 ∉ A ∧ A.card = n ∧ (quotients A).card = k};
∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  c * Real.sqrt n ≤ h n ∧ (h n : ℝ) ≤ Real.exp (C * Real.sqrt (Real.log n)) * Real.sqrt n
)) := by
  refine ⟨1, by norm_num, 7, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨10, fun n hn => ?_⟩
  dsimp only
  rw [Conjectures.Erdos.P539_aux.hNat_eq]
  constructor
  · simpa [one_mul] using Conjectures.Erdos.P539_aux.lower_bound (by omega : 1 ≤ n)
  · exact Conjectures.Erdos.P539_aux.upper_bound hn
