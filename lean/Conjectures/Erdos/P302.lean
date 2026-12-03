import Mathlib

/-!
Erdos Problem 302: density bounds and non-convergence to 1/2 for sets avoiding
unit fraction equations 1/a = 1/b + 1/c with distinct a, b, c in [1, N].

Attribution:
- Lower bound construction (N/2, N] union odd integers in [1, N/4] is due to Stijn Cambie.
- Upper bound density strategy is inspired by Wouter van Doorn, adapted here to a
  pure {2, 3}-smooth five-tier disjoint triple-counting certificate.
-/

namespace Conjectures.Erdos.P302_aux

private def ok (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → b ≠ c → a ≠ c →
    (1 : ℚ) / a ≠ (1 : ℚ) / b + (1 : ℚ) / c

/-! ### Part 1: Lower bound -/

private def highSet (N : ℕ) : Finset ℕ :=
  Finset.Icc (N / 2 + 1) N

private def lowSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N / 4)).filter Odd

private def lowerSet (N : ℕ) : Finset ℕ :=
  highSet N ∪ lowSet N

private lemma lowerSet_subset_Icc (N : ℕ) : lowerSet N ⊆ Finset.Icc 1 N := by
  refine Finset.union_subset ?_ ?_
  · intro x hx
    rw [highSet, Finset.mem_Icc] at hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x hx
    rw [lowSet, Finset.mem_filter, Finset.mem_Icc] at hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma lowerSet_disjoint (N : ℕ) : Disjoint (highSet N) (lowSet N) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hxH hxL
  rw [highSet, Finset.mem_Icc] at hxH
  rw [lowSet, Finset.mem_filter, Finset.mem_Icc] at hxL
  omega

private lemma lowerSet_card (N : ℕ) : 5 * N ≤ 8 * (lowerSet N).card + 7 := by
  have hcard : (lowerSet N).card = (highSet N).card + (lowSet N).card :=
    Finset.card_union_of_disjoint (lowerSet_disjoint N)
  have hhigh : (highSet N).card = N + 1 - (N / 2 + 1) := by
    rw [highSet, Nat.card_Icc]
  have hinj : Function.Injective (fun i : ℕ => 2 * i + 1) := by
    intro i j hij
    dsimp only at hij
    omega
  have himg : (Finset.range (N / 8)).image (fun i : ℕ => 2 * i + 1) ⊆ lowSet N := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨i, rfl⟩⟩
  have hlow : N / 8 ≤ (lowSet N).card := by
    calc
      N / 8 = (Finset.range (N / 8)).card := (Finset.card_range (N / 8)).symm
      _ = ((Finset.range (N / 8)).image (fun i : ℕ => 2 * i + 1)).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (lowSet N).card := Finset.card_le_card himg
  omega

private lemma unit_frac_to_nat {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : (1 : ℚ) / a = (1 : ℚ) / b + (1 : ℚ) / c) :
    b * c = a * (b + c) := by
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : (b * c : ℚ) = a * (b + c) := by
    field_simp at h
    linarith
  exact_mod_cast hq

private lemma lowerSet_ok (N : ℕ) : ok (lowerSet N) := by
  intro a ha b hb c hc _ _ _ heq
  have haI := Finset.mem_Icc.mp (lowerSet_subset_Icc N ha)
  have hbI := Finset.mem_Icc.mp (lowerSet_subset_Icc N hb)
  have hcI := Finset.mem_Icc.mp (lowerSet_subset_Icc N hc)
  have hbc : b * c = a * (b + c) :=
    unit_frac_to_nat haI.1 hbI.1 hcI.1 heq
  have hab : a < b := by nlinarith
  have hac : a < c := by nlinarith
  rcases Finset.mem_union.mp ha with haH | haL
  · rw [highSet, Finset.mem_Icc] at haH
    have ha2 : N + 1 ≤ 2 * a := by omega
    nlinarith
  · rw [lowSet, Finset.mem_filter, Finset.mem_Icc] at haL
    rcases Finset.mem_union.mp hb with hbH | hbL
    · rcases Finset.mem_union.mp hc with hcH | hcL
      · rw [highSet, Finset.mem_Icc] at hbH hcH
        have ha4 : 4 * a ≤ N := by omega
        have hb2 : N + 1 ≤ 2 * b := by omega
        have hc2 : N + 1 ≤ 2 * c := by omega
        nlinarith
      · rw [lowSet, Finset.mem_filter] at hcL
        have ha2 : a % 2 = 1 := Nat.odd_iff.mp haL.2
        have hc2 : c % 2 = 1 := Nat.odd_iff.mp hcL.2
        have hmod := congrArg (fun z : ℕ => z % 2) hbc
        rw [Nat.mul_mod, Nat.mul_mod a (b + c), Nat.add_mod b c, ha2, hc2] at hmod
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm <;> rw [hbm] at hmod <;> omega
    · rw [lowSet, Finset.mem_filter] at hbL
      have ha2 : a % 2 = 1 := Nat.odd_iff.mp haL.2
      have hb2 : b % 2 = 1 := Nat.odd_iff.mp hbL.2
      have hmod := congrArg (fun z : ℕ => z % 2) hbc
      rw [Nat.mul_mod, Nat.mul_mod a (b + c), Nat.add_mod b c, ha2, hb2] at hmod
      rcases Nat.mod_two_eq_zero_or_one c with hcm | hcm <;> rw [hcm] at hmod <;> omega

private lemma lower_bound (N : ℕ) [DecidablePred ok] :
    (lowerSet N).card ≤ ((Finset.Icc 1 N).powerset.filter ok).sup Finset.card := by
  refine Finset.le_sup (f := Finset.card) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (lowerSet_subset_Icc N), lowerSet_ok N⟩

/-! ### Part 2: Upper bound via five-tier {2,3}-smooth certificate -/

private theorem hole3 (a b c : ℕ) (h : 1 ≤ a ∨ 1 ≤ b ∨ 1 ≤ c) : 1 ≤ a + b + c := by omega

private theorem hits6 (x2 x3 x6 : ℕ)
    (h0 : 1 ≤ x2 ∨ 1 ≤ x3 ∨ 1 ≤ x6) :
    1 ≤ x2 + x3 + x6 := by
  omega

private theorem hits12 (x2 x3 x4 x6 x12 : ℕ)
    (h0 : 1 ≤ x2 ∨ 1 ≤ x3 ∨ 1 ≤ x6)
    (h1 : 1 ≤ x3 ∨ 1 ≤ x4 ∨ 1 ≤ x12)
    (h2 : 1 ≤ x4 ∨ 1 ≤ x6 ∨ 1 ≤ x12) :
    2 ≤ x2 + x3 + x4 + x6 + x12 := by
  omega

private theorem hits48 (x2 x3 x6 x9 x12 x16 x24 x36 x48 : ℕ)
    (h0 : 1 ≤ x2 ∨ 1 ≤ x3 ∨ 1 ≤ x6)
    (h1 : 1 ≤ x9 ∨ 1 ≤ x12 ∨ 1 ≤ x36)
    (h2 : 1 ≤ x16 ∨ 1 ≤ x24 ∨ 1 ≤ x48) :
    3 ≤ x2 + x3 + x6 + x9 + x12 + x16 + x24 + x36 + x48 := by
  have b0 := hole3 x2 x3 x6 h0
  have b1 := hole3 x9 x12 x36 h1
  have b2 := hole3 x16 x24 x48 h2
  clear h0 h1 h2
  omega

private theorem hits54 (x2 x3 x6 x9 x12 x16 x18 x24 x27 x36 x48 x54 : ℕ)
    (h0 : 1 ≤ x2 ∨ 1 ≤ x3 ∨ 1 ≤ x6)
    (h1 : 1 ≤ x9 ∨ 1 ≤ x12 ∨ 1 ≤ x36)
    (h2 : 1 ≤ x16 ∨ 1 ≤ x24 ∨ 1 ≤ x48)
    (h3 : 1 ≤ x18 ∨ 1 ≤ x27 ∨ 1 ≤ x54) :
    4 ≤ x2 + x3 + x6 + x9 + x12 + x16 + x18 + x24 + x27 + x36 + x48 + x54 := by
  have b0 := hole3 x2 x3 x6 h0
  have b1 := hole3 x9 x12 x36 h1
  have b2 := hole3 x16 x24 x48 h2
  have b3 := hole3 x18 x27 x54 h3
  clear h0 h1 h2 h3
  omega

private theorem hits72 (x2 x3 x4 x6 x8 x9 x12 x16 x18 x24 x27 x48 x54 x72 : ℕ)
    (h0 : 1 ≤ x2 ∨ 1 ≤ x3 ∨ 1 ≤ x6)
    (h1 : 1 ≤ x3 ∨ 1 ≤ x4 ∨ 1 ≤ x12)
    (h2 : 1 ≤ x4 ∨ 1 ≤ x6 ∨ 1 ≤ x12)
    (h3 : 1 ≤ x8 ∨ 1 ≤ x9 ∨ 1 ≤ x72)
    (h4 : 1 ≤ x16 ∨ 1 ≤ x24 ∨ 1 ≤ x48)
    (h5 : 1 ≤ x18 ∨ 1 ≤ x27 ∨ 1 ≤ x54) :
    5 ≤ x2 + x3 + x4 + x6 + x8 + x9 + x12 + x16 + x18 + x24 + x27 + x48 + x54 + x72 := by
  have firstTwo := hits12 x2 x3 x4 x6 x12 h0 h1 h2
  have b3 := hole3 x8 x9 x72 h3
  have b4 := hole3 x16 x24 x48 h4
  have b5 := hole3 x18 x27 x54 h5
  clear h0 h1 h2 h3 h4 h5
  omega

private def K15 : Finset ℕ :=
  {2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 36, 48, 54, 72}

private lemma k15_dvd_432 : ∀ k ∈ K15, k ∣ 432 := by
  decide

private lemma coprime_432_of_mod6 {m : ℕ} (hm : m % 6 = 1 ∨ m % 6 = 5) :
    Nat.Coprime m 432 := by
  have hc2 : Nat.Coprime m 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
  have hc3 : Nat.Coprime m 3 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)).symm
  have hpow : Nat.Coprime m (2 ^ 4 * 3 ^ 3) :=
    (hc2.pow_right 4).mul_right (hc3.pow_right 3)
  simpa using hpow

private def block (M : Finset ℕ) (m : ℕ) : Finset ℕ :=
  (K15.image (fun k => m * k)) ∩ M

private lemma block_subset (M : Finset ℕ) (m : ℕ) : block M m ⊆ M :=
  Finset.inter_subset_right

private lemma block_disjoint (M : Finset ℕ) {m₁ m₂ : ℕ}
    (hm₁ : m₁ % 6 = 1 ∨ m₁ % 6 = 5) (hm₂ : m₂ % 6 = 1 ∨ m₂ % 6 = 5)
    (hne : m₁ ≠ m₂) : Disjoint (block M m₁) (block M m₂) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx1 hx2
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hx1).1 with ⟨k₁, hk₁, hkx₁⟩
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨k₂, hk₂, hkx₂⟩
  have heq : m₁ * k₁ = m₂ * k₂ := hkx₁.trans hkx₂.symm
  have hc12 : Nat.Coprime m₁ k₂ :=
    (coprime_432_of_mod6 hm₁).coprime_dvd_right (k15_dvd_432 k₂ hk₂)
  have hc21 : Nat.Coprime m₂ k₁ :=
    (coprime_432_of_mod6 hm₂).coprime_dvd_right (k15_dvd_432 k₁ hk₁)
  have hd1 : m₁ ∣ m₂ := hc12.dvd_of_dvd_mul_right ⟨k₁, heq.symm⟩
  have hd2 : m₂ ∣ m₁ := hc21.dvd_of_dvd_mul_right ⟨k₂, heq⟩
  exact hne (Nat.dvd_antisymm hd1 hd2)

private lemma triple_miss {N m a b c : ℕ} {A : Finset ℕ}
    (hok : ok A)
    (hm : 1 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (heq : b * c = a * (b + c))
    (hma : m * a ≤ N) (hmb : m * b ≤ N) (hmc : m * c ≤ N) :
    1 ≤ (if m * a ∈ Finset.Icc 1 N \ A then 1 else 0) ∨
    1 ≤ (if m * b ∈ Finset.Icc 1 N \ A then 1 else 0) ∨
    1 ≤ (if m * c ∈ Finset.Icc 1 N \ A then 1 else 0) := by
  by_contra hnot
  push Not at hnot
  have hna : m * a ∉ Finset.Icc 1 N \ A := by
    intro hmem
    simp [hmem] at hnot
  have hnb : m * b ∉ Finset.Icc 1 N \ A := by
    intro hmem
    simp [hmem] at hnot
  have hnc : m * c ∉ Finset.Icc 1 N \ A := by
    intro hmem
    simp [hmem] at hnot
  have haI : m * a ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by nlinarith, hma⟩
  have hbI : m * b ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by nlinarith, hmb⟩
  have hcI : m * c ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by nlinarith, hmc⟩
  have haA : m * a ∈ A := by
    by_contra h
    exact hna (Finset.mem_sdiff.mpr ⟨haI, h⟩)
  have hbA : m * b ∈ A := by
    by_contra h
    exact hnb (Finset.mem_sdiff.mpr ⟨hbI, h⟩)
  have hcA : m * c ∈ A := by
    by_contra h
    exact hnc (Finset.mem_sdiff.mpr ⟨hcI, h⟩)
  have hmab : m * a ≠ m * b := fun h => hab (Nat.mul_left_cancel hm h)
  have hmbc : m * b ≠ m * c := fun h => hbc (Nat.mul_left_cancel hm h)
  have hmac : m * a ≠ m * c := fun h => hac (Nat.mul_left_cancel hm h)
  have hne := hok (m * a) haA (m * b) hbA (m * c) hcA hmab hmbc hmac
  have hma0 : ((m * a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
  have hmb0 : ((m * b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
  have hmc0 : ((m * c : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
  apply hne
  field_simp [hma0, hmb0, hmc0]
  have hnat : (m * b) * (m * c) = (m * a) * (m * c + m * b) := by
    calc
      (m * b) * (m * c) = m * m * (b * c) := by ring
      _ = m * m * (a * (b + c)) := by rw [heq]
      _ = (m * a) * (m * c + m * b) := by ring
  exact_mod_cast hnat

private lemma block_card_eq_sum (M : Finset ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (block M m).card = ∑ k ∈ K15, (if m * k ∈ M then 1 else 0) := by
  have heq : block M m = (K15.filter (fun k => m * k ∈ M)).image (fun k => m * k) := by
    ext x
    simp only [block, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hxM⟩
      exact ⟨k, ⟨hk, hxM⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hxM⟩, rfl⟩
      exact ⟨⟨k, hk, rfl⟩, hxM⟩
  have hinj : Function.Injective (fun k : ℕ => m * k) :=
    fun k₁ k₂ h => Nat.mul_left_cancel hm h
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_filter]

private lemma sum_K15 (g : ℕ → ℕ) :
    ∑ k ∈ K15, g k =
      g 2 + g 3 + g 4 + g 6 + g 8 + g 9 + g 12 + g 16 +
      g 18 + g 24 + g 27 + g 36 + g 48 + g 54 + g 72 := by
  unfold K15
  norm_num
  ac_rfl

private lemma block_five_tiers {N m : ℕ} {A : Finset ℕ}
    (hok : ok A) (hm : 1 ≤ m) :
    (if 6 * m ≤ N then 1 else 0) +
    (if 12 * m ≤ N then 1 else 0) +
    (if 48 * m ≤ N then 1 else 0) +
    (if 54 * m ≤ N then 1 else 0) +
    (if 72 * m ≤ N then 1 else 0) ≤ (block (Finset.Icc 1 N \ A) m).card := by
  let M := Finset.Icc 1 N \ A
  let x := fun k : ℕ => if m * k ∈ M then 1 else 0
  have hsum : (block M m).card =
      x 2 + x 3 + x 4 + x 6 + x 8 + x 9 + x 12 + x 16 +
      x 18 + x 24 + x 27 + x 36 + x 48 + x 54 + x 72 := by
    rw [block_card_eq_sum M hm]
    exact sum_K15 x
  rw [show (block (Finset.Icc 1 N \ A) m).card = (block M m).card from rfl, hsum]
  have hit236 (h : 6 * m ≤ N) : 1 ≤ x 2 ∨ 1 ≤ x 3 ∨ 1 ≤ x 6 :=
    triple_miss hok hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hit3412 (h : 12 * m ≤ N) : 1 ≤ x 3 ∨ 1 ≤ x 4 ∨ 1 ≤ x 12 :=
    triple_miss hok hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hit4612 (h : 12 * m ≤ N) : 1 ≤ x 4 ∨ 1 ≤ x 6 ∨ 1 ≤ x 12 :=
    triple_miss hok hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hit91236 (h : 48 * m ≤ N) : 1 ≤ x 9 ∨ 1 ≤ x 12 ∨ 1 ≤ x 36 :=
    triple_miss hok hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hit162448 (h : 48 * m ≤ N) : 1 ≤ x 16 ∨ 1 ≤ x 24 ∨ 1 ≤ x 48 :=
    triple_miss hok hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hit182754 (h : 54 * m ≤ N) : 1 ≤ x 18 ∨ 1 ≤ x 27 ∨ 1 ≤ x 54 :=
    triple_miss hok hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hit8972 (h : 72 * m ≤ N) : 1 ≤ x 8 ∨ 1 ≤ x 9 ∨ 1 ≤ x 72 :=
    triple_miss hok hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h72 : 72 * m ≤ N
  · have hb := hits72 (x 2) (x 3) (x 4) (x 6) (x 8) (x 9) (x 12) (x 16)
      (x 18) (x 24) (x 27) (x 48) (x 54) (x 72)
      (hit236 (by omega)) (hit3412 (by omega)) (hit4612 (by omega))
      (hit8972 h72) (hit162448 (by omega)) (hit182754 (by omega))
    have h6 : 6 * m ≤ N := by omega
    have h12 : 12 * m ≤ N := by omega
    have h48 : 48 * m ≤ N := by omega
    have h54 : 54 * m ≤ N := by omega
    simp only [h6, h12, h48, h54, h72, ↓reduceIte]
    omega
  · by_cases h54 : 54 * m ≤ N
    · have hb := hits54 (x 2) (x 3) (x 6) (x 9) (x 12) (x 16) (x 18)
        (x 24) (x 27) (x 36) (x 48) (x 54)
        (hit236 (by omega)) (hit91236 (by omega)) (hit162448 (by omega)) (hit182754 h54)
      have h6 : 6 * m ≤ N := by omega
      have h12 : 12 * m ≤ N := by omega
      have h48 : 48 * m ≤ N := by omega
      simp only [h6, h12, h48, h54, h72, ↓reduceIte]
      omega
    · by_cases h48 : 48 * m ≤ N
      · have hb := hits48 (x 2) (x 3) (x 6) (x 9) (x 12) (x 16) (x 24) (x 36) (x 48)
          (hit236 (by omega)) (hit91236 h48) (hit162448 h48)
        have h6 : 6 * m ≤ N := by omega
        have h12 : 12 * m ≤ N := by omega
        simp only [h6, h12, h48, h54, h72, ↓reduceIte]
        omega
      · by_cases h12 : 12 * m ≤ N
        · have hb := hits12 (x 2) (x 3) (x 4) (x 6) (x 12)
            (hit236 (by omega)) (hit3412 h12) (hit4612 h12)
          have h6 : 6 * m ≤ N := by omega
          simp only [h6, h12, h48, h54, h72, ↓reduceIte]
          omega
        · by_cases h6 : 6 * m ≤ N
          · have hb := hits6 (x 2) (x 3) (x 6) (hit236 h6)
            simp only [h6, h12, h48, h54, h72, ↓reduceIte]
            omega
          · simp only [h6, h12, h48, h54, h72, ↓reduceIte]
            omega

private def coprime6Set (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m => m % 6 = 1 ∨ m % 6 = 5)

private lemma tier_count_lower (N d K : ℕ) (hd : 6 ≤ d) (hprod : 6 * d * K = 2592) :
    2 * K * (N / 2592) ≤ ∑ m ∈ coprime6Set N, (if d * m ≤ N then 1 else 0) := by
  let g : ℕ → ℕ := fun t => 6 * (t / 2) + (if t % 2 = 0 then 1 else 5)
  have hinj : Function.Injective g := by
    intro t₁ t₂ h
    dsimp [g] at h
    split_ifs at h with h1 h2 <;> omega
  let q := N / 2592
  let X := K * q
  have himg : (Finset.range (2 * X)).image g ⊆
      (coprime6Set N).filter (fun m => d * m ≤ N) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    have hdiv : t / 2 < X := by omega
    have hgm_bound : g t < 6 * X := by
      dsimp [g]
      split_ifs <;> omega
    have hdgm : d * g t ≤ 2592 * q := by
      calc
        d * g t ≤ d * (6 * X) := Nat.mul_le_mul_left d (Nat.le_of_lt hgm_bound)
        _ = (6 * d * K) * q := by dsimp [X]; ring
        _ = 2592 * q := by rw [hprod]
    have hqN : 2592 * q ≤ N := Nat.mul_div_le N 2592
    have hdmN : d * g t ≤ N := le_trans hdgm hqN
    have hgm_pos : 1 ≤ g t := by
      dsimp [g]
      split_ifs <;> omega
    have hgm_le : g t ≤ N := by
      calc
        g t ≤ d * g t := Nat.le_mul_of_pos_left (g t) (by omega)
        _ ≤ N := hdmN
    have hmod : g t % 6 = 1 ∨ g t % 6 = 5 := by
      dsimp [g]
      split_ifs <;> omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgm_pos, hgm_le⟩, hmod⟩, hdmN⟩
  calc
    2 * K * (N / 2592) = 2 * X := by dsimp [X, q]; ring
    _ = (Finset.range (2 * X)).card := (Finset.card_range _).symm
    _ = ((Finset.range (2 * X)).image g).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((coprime6Set N).filter (fun m => d * m ≤ N)).card := Finset.card_le_card himg
    _ = ∑ m ∈ coprime6Set N, (if d * m ≤ N then 1 else 0) := Finset.card_filter _ _

private lemma upper_bound (N : ℕ) [DecidablePred ok] :
    ((Finset.Icc 1 N).powerset.filter ok).sup Finset.card ≤ N - 262 * (N / 2592) := by
  refine Finset.sup_le ?_
  intro A hA
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  rcases hA with ⟨hsub, hok⟩
  let M := Finset.Icc 1 N \ A
  have hdisj : ∀ m₁ ∈ coprime6Set N, ∀ m₂ ∈ coprime6Set N,
      m₁ ≠ m₂ → Disjoint (block M m₁) (block M m₂) := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [coprime6Set, Finset.mem_filter] at hm₁ hm₂
    exact block_disjoint M hm₁.2 hm₂.2 hne
  have hbi_sub : (coprime6Set N).biUnion (block M) ⊆ M := by
    refine Finset.biUnion_subset.mpr ?_
    intro m _
    exact block_subset M m
  have hsum_le : ∑ m ∈ coprime6Set N, (block M m).card ≤ M.card := by
    calc
      ∑ m ∈ coprime6Set N, (block M m).card
          = ((coprime6Set N).biUnion (block M)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ M.card := Finset.card_le_card hbi_sub
  have htier_sum :
      (∑ m ∈ coprime6Set N, (if 6 * m ≤ N then 1 else 0)) +
      (∑ m ∈ coprime6Set N, (if 12 * m ≤ N then 1 else 0)) +
      (∑ m ∈ coprime6Set N, (if 48 * m ≤ N then 1 else 0)) +
      (∑ m ∈ coprime6Set N, (if 54 * m ≤ N then 1 else 0)) +
      (∑ m ∈ coprime6Set N, (if 72 * m ≤ N then 1 else 0)) ≤
      ∑ m ∈ coprime6Set N, (block M m).card := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro m hm
    rw [coprime6Set, Finset.mem_filter, Finset.mem_Icc] at hm
    exact block_five_tiers hok hm.1.1
  have h6 := tier_count_lower N 6 72 (by omega) (by norm_num)
  have h12 := tier_count_lower N 12 36 (by omega) (by norm_num)
  have h48 := tier_count_lower N 48 9 (by omega) (by norm_num)
  have h54 := tier_count_lower N 54 8 (by omega) (by norm_num)
  have h72 := tier_count_lower N 72 6 (by omega) (by norm_num)
  have hM : 262 * (N / 2592) ≤ M.card := by omega
  have hAM : M.card + A.card = N := by
    have hunion : M ∪ A = Finset.Icc 1 N := Finset.sdiff_union_of_subset hsub
    have hdisjMA : Disjoint M A :=
      Finset.disjoint_left.mpr (fun _ hxM hxA => (Finset.mem_sdiff.mp hxM).2 hxA)
    have hcard : M.card + A.card = (Finset.Icc 1 N).card := by
      rw [← Finset.card_union_of_disjoint hdisjMA, hunion]
    rw [Nat.card_Icc] at hcard
    omega
  omega

/-! ### Part 3: Asymptotic density bounds and exclusion of 1/2 limit -/

private noncomputable def fNat (N : ℕ) : ℕ :=
  letI := Classical.propDecidable
  ((Finset.Icc 1 N).powerset.filter ok).sup Finset.card

private lemma fNat_lower_real (N : ℕ) :
    (5 / 8 : ℝ) * N - 7 / 8 ≤ (fNat N : ℝ) := by
  have h1 : 5 * N ≤ 8 * (lowerSet N).card + 7 := lowerSet_card N
  have h2 : (lowerSet N).card ≤ fNat N :=
    @lower_bound N (fun A => Classical.propDecidable (ok A))
  have h3 : 5 * N ≤ 8 * fNat N + 7 := by omega
  have h3r : (5 : ℝ) * N ≤ 8 * (fNat N : ℝ) + 7 := by exact_mod_cast h3
  linarith

private lemma fNat_upper_real (N : ℕ) :
    (fNat N : ℝ) ≤ (1165 / 1296 : ℝ) * N + 262 := by
  have h1 : fNat N ≤ N - 262 * (N / 2592) :=
    @upper_bound N (fun A => Classical.propDecidable (ok A))
  have h2 : 2592 * fNat N + 262 * (2592 * (N / 2592)) ≤ 2592 * N := by omega
  have h3 : N ≤ 2592 * (N / 2592) + 2591 := by omega
  have h4 : 2592 * fNat N + 262 * N ≤ 2592 * N + 262 * 2591 := by omega
  have h4r : (2592 : ℝ) * (fNat N : ℝ) + 262 * N ≤ 2592 * N + 262 * 2591 := by exact_mod_cast h4
  linarith

private lemma main_bounds :
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in Filter.atTop,
      (5 / 8 - ε) * (N : ℝ) ≤ (fNat N : ℝ) ∧ (fNat N : ℝ) ≤ (9 / 10 + ε) * N := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (1 / ε)
  refine Filter.eventually_atTop.mpr ⟨max N₀ 242538, ?_⟩
  intro N hN
  have hN1 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 242538 ≤ N := le_trans (le_max_right _ _) hN
  have hNr1 : (1 / ε : ℝ) ≤ (N : ℝ) := le_trans hN₀ (by exact_mod_cast hN1)
  have hεN : 1 ≤ ε * (N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hNr1 (le_of_lt hε)
    rwa [mul_one_div_cancel (ne_of_gt hε)] at this
  have hNr2 : (242538 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hlow := fNat_lower_real N
  have hupp := fNat_upper_real N
  constructor
  · linarith
  · have hεN_nonneg : 0 ≤ ε * (N : ℝ) := mul_nonneg (le_of_lt hε) hN_nonneg
    linarith

private lemma not_tendsto_half :
    ¬ Filter.Tendsto (fun N : ℕ => (fNat N : ℝ) / N) Filter.atTop (nhds ((1 : ℝ) / 2)) := by
  intro hlim
  have h1 : ∀ᶠ N : ℕ in Filter.atTop, (fNat N : ℝ) / N < 9 / 16 :=
    hlim.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) / 2 < 9 / 16))
  have h2 : ∀ᶠ N : ℕ in Filter.atTop,
      (5 / 8 - (1 / 32 : ℝ)) * N ≤ (fNat N : ℝ) ∧
      (fNat N : ℝ) ≤ (9 / 10 + (1 / 32 : ℝ)) * N :=
    main_bounds (1 / 32) (by norm_num)
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N := Filter.eventually_ge_atTop 1
  obtain ⟨N, hN1, hN2, hN3⟩ := (h1.and (h2.and h3)).exists
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN3
  have hlt : (fNat N : ℝ) < (9 / 16 : ℝ) * N := (div_lt_iff₀ hNpos).mp hN1
  have hge : (19 / 32 : ℝ) * N ≤ (fNat N : ℝ) := by linarith [hN2.1]
  nlinarith

end Conjectures.Erdos.P302_aux

theorem Conjectures.Erdos.P302 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let ok (A : Finset ℕ) := ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → b ≠ c → a ≠ c →
  (1 : ℚ)/a ≠ (1 : ℚ)/b + (1 : ℚ)/c;
let f (N : ℕ) := ((Finset.Icc 1 N).powerset.filter ok).sup Finset.card;
(∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
  (5/8-ε)*(N : ℝ) ≤ f N ∧ (f N : ℝ) ≤ (9/10+ε)*N) ∧
  ¬ Tendsto (fun N : ℕ => (f N : ℝ)/N) atTop (𝓝 ((1 : ℝ)/2))
)) := by
  exact ⟨Conjectures.Erdos.P302_aux.main_bounds, Conjectures.Erdos.P302_aux.not_tendsto_half⟩
