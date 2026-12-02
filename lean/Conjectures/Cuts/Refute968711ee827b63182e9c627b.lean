import Mathlib

/-!
# Refutation of Erdős Problem 624

Formalizes a constant-gap upper bound H_0(2^d) <= d + 1217 for all sufficiently large multiples
d of 100, refuting the Erdős-Hajnal conjecture that H(n) - log_2 n -> +infty.

Mathematical construction due to Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
A constant-gap bound for the Erdős-Hajnal set-mapping problem (November 2026),
formalized here via elementary finite-type counting, ZMod 2 linear algebra over GaloisField 2 m
and GaloisField 2 r, Vandermonde binomial supermultiplicativity, and Bernoulli bounds.
-/

namespace Erdos624Refute

noncomputable section

open scoped BigOperators Classical
open Finset

/-! ## Section 1: Elementary Combinatorial and Arithmetic Bounds -/

section CombArith

lemma choose_add_ge_mul (a b c d : ℕ) :
    Nat.choose a c * Nat.choose b d ≤ Nat.choose (a + b) (c + d) := by
  rw [Nat.add_choose_eq]
  have hmem : (c, d) ∈ Finset.HasAntidiagonal.antidiagonal (c + d) := by simp
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => Nat.choose a p.1 * Nat.choose b p.2)
    (fun _ _ => Nat.zero_le _) hmem

lemma two_pow_mul_half_pow_lt_one {a b : ℕ} (h : a < b) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b < 1 := by
  have hb : (0 : ℝ) < (2 : ℝ) ^ b := pow_pos (by norm_num) b
  rw [one_div, inv_pow, mul_inv_lt_iff₀ hb, one_mul]
  exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) h

lemma two_pow_mul_half_pow_eq {a b : ℕ} (h : a ≤ b) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b = (1 / 2 : ℝ) ^ (b - a) := by
  have h1 : (2 : ℝ) ^ a * (2 : ℝ) ^ (b - a) = (2 : ℝ) ^ b := by
    rw [← pow_add, Nat.add_sub_of_le h]
  have ha : (2 : ℝ) ^ a ≠ 0 := by positivity
  have hb : (2 : ℝ) ^ b ≠ 0 := by positivity
  have hba : (2 : ℝ) ^ (b - a) ≠ 0 := by positivity
  rw [one_div, inv_pow, inv_pow]
  field_simp
  linarith

lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hprod : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hprod hfs (hfa.trans hga)

lemma card_filter_add_of_iff_not {α : Type*} (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ s, q x ↔ ¬ p x) :
    (s.filter p).card + (s.filter q).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases hp : p x
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hx, (h x hx).mpr hp⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx := (Finset.mem_filter.mp hx1).1
    exact ((h x hx).mp (Finset.mem_filter.mp hx2).2) (Finset.mem_filter.mp hx1).2

lemma choose_mul_ge_pow (a c t : ℕ) :
    (Nat.choose a c) ^ t ≤ Nat.choose (a * t) (c * t) := by
  induction t with
  | zero => simp
  | succ k ih =>
    calc (Nat.choose a c) ^ (k + 1)
        = (Nat.choose a c) ^ k * Nat.choose a c := pow_succ _ _
      _ ≤ Nat.choose (a * k) (c * k) * Nat.choose a c := Nat.mul_le_mul_right _ ih
      _ ≤ Nat.choose (a * k + a) (c * k + c) := choose_add_ge_mul _ _ _ _
      _ = Nat.choose (a * (k + 1)) (c * (k + 1)) := by ring_nf

lemma choose_step_ge {n k : ℕ} (h : 2 * k + 1 ≤ n) :
    Nat.choose n k ≤ Nat.choose n (k + 1) := by
  have hmul : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := by
    simpa [Nat.mul_comm] using Nat.choose_succ_right_eq n k
  have hle : k + 1 ≤ n - k := by omega
  have h1 : Nat.choose n k * (k + 1) ≤ Nat.choose n (k + 1) * (k + 1) := by
    rw [hmul]
    exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos k)

lemma choose_45_20_ge : 2 ^ 41 ≤ Nat.choose 45 20 := by decide

lemma choose_10_4_ge : 2 ^ 7 ≤ Nat.choose 10 4 := by decide

lemma choose_case1_ge (t : ℕ) (ht : 1 ≤ t) :
    2 ^ (41 * t) ≤ Nat.choose (45 * t) (20 * t + 1) := by
  calc 2 ^ (41 * t)
      = (2 ^ 41) ^ t := by rw [pow_mul]
    _ ≤ (Nat.choose 45 20) ^ t := Nat.pow_le_pow_left choose_45_20_ge t
    _ ≤ Nat.choose (45 * t) (20 * t) := choose_mul_ge_pow 45 20 t
    _ ≤ Nat.choose (45 * t) (20 * t + 1) := choose_step_ge (by omega)

lemma choose_case2_even_ge (t : ℕ) :
    2 ^ (7 * t) ≤ Nat.choose (10 * t) (4 * t) := by
  calc 2 ^ (7 * t)
      = (2 ^ 7) ^ t := by rw [pow_mul]
    _ ≤ (Nat.choose 10 4) ^ t := Nat.pow_le_pow_left choose_10_4_ge t
    _ ≤ Nat.choose (10 * t) (4 * t) := choose_mul_ge_pow 10 4 t

lemma choose_case2_odd_ge (t : ℕ) (ht : 1 ≤ t) :
    2 ^ (7 * t) ≤ Nat.choose (10 * t) (4 * t + 1) :=
  (choose_case2_even_ge t).trans (choose_step_ge (by omega))

lemma one_sub_inv_pow_le_half (Q : ℕ) (hQ : 1 ≤ Q) :
    (1 - (1 : ℝ) / (Q : ℝ)) ^ Q ≤ (1 / 2 : ℝ) := by
  have hQp : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbern : (2 : ℝ) ≤ (1 + 1 / (Q : ℝ)) ^ Q := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (Q : ℝ) by
      linarith [div_nonneg zero_le_one hQp.le]) Q
    have h2 : (Q : ℝ) * (1 / (Q : ℝ)) = 1 := by field_simp
    linarith
  have hprod : (1 - 1 / (Q : ℝ)) * (1 + 1 / (Q : ℝ)) ≤ 1 := by
    nlinarith [sq_nonneg (1 / (Q : ℝ))]
  have hnn : (0 : ℝ) ≤ 1 - 1 / (Q : ℝ) := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have : 1 / (Q : ℝ) ≤ 1 := (div_le_one hQp).mpr this
    linarith
  have hprod_pow : (1 - 1 / (Q : ℝ)) ^ Q * (1 + 1 / (Q : ℝ)) ^ Q ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) hprod
  have hle : (1 - 1 / (Q : ℝ)) ^ Q * 2 ≤ (1 - 1 / (Q : ℝ)) ^ Q * (1 + 1 / (Q : ℝ)) ^ Q :=
    mul_le_mul_of_nonneg_left hbern (pow_nonneg hnn Q)
  linarith

lemma one_sub_inv_pow_mul_le (Q K M : ℕ) (hQ : 1 ≤ Q) (hM : K * Q ≤ M) :
    (1 - (1 : ℝ) / (Q : ℝ)) ^ M ≤ (1 / 2 : ℝ) ^ K := by
  have hQp : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1le : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hnn : (0 : ℝ) ≤ 1 - 1 / (Q : ℝ) := by
    have : 1 / (Q : ℝ) ≤ 1 := (div_le_one hQp).mpr h1le
    linarith
  have hle1 : 1 - 1 / (Q : ℝ) ≤ 1 := by linarith [div_nonneg zero_le_one hQp.le]
  calc (1 - 1 / (Q : ℝ)) ^ M
      ≤ (1 - 1 / (Q : ℝ)) ^ (K * Q) := pow_le_pow_of_le_one hnn hle1 hM
    _ = ((1 - 1 / (Q : ℝ)) ^ Q) ^ K := by rw [mul_comm, pow_mul]
    _ ≤ (1 / 2 : ℝ) ^ K := pow_le_pow_left₀ (pow_nonneg hnn Q) (one_sub_inv_pow_le_half Q hQ) K

lemma poly_le_two_pow (t : ℕ) (ht : 500 ≤ t) :
    400000000 * t ^ 3 ≤ 2 ^ t := by
  have hbase : 400000000 * 64 ^ 3 ≤ 2 ^ 64 := by decide
  have hstep : ∀ n, 64 ≤ n → 400000000 * n ^ 3 ≤ 2 ^ n →
      400000000 * (n + 1) ^ 3 ≤ 2 ^ (n + 1) := by
    intro n hn ih
    have hsq : 64 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have hcube : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      have : n ^ 3 = n * (n * n) := by ring
      have : (n + 1) ^ 3 = n * (n * n) + 3 * (n * n) + 3 * n + 1 := by ring
      nlinarith
    calc 400000000 * (n + 1) ^ 3
        ≤ 400000000 * (2 * n ^ 3) := Nat.mul_le_mul_left _ hcube
      _ = 2 * (400000000 * n ^ 3) := by ring
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring
  have hgen : ∀ k, 400000000 * (64 + k) ^ 3 ≤ 2 ^ (64 + k) := by
    intro k
    induction k with
    | zero => exact hbase
    | succ k ih =>
      have := hstep (64 + k) (by omega) ih
      simpa [Nat.add_assoc] using this
  have h := hgen (t - 64)
  have ht' : 64 + (t - 64) = t := by omega
  rwa [ht'] at h

end CombArith

/-! ## Section 2: Finite-Type Fraction Counting -/

section FiniteProb

def frac {Ω : Type*} (P : Ω → Prop) : ℝ :=
  (Nat.card {ω : Ω // P ω} : ℝ) / (Nat.card Ω : ℝ)

lemma card_filter_eq_natCard {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = Nat.card {ω : Ω // P ω} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma frac_eq_filter {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    frac P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold frac
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma frac_nonneg {Ω : Type*} (P : Ω → Prop) : 0 ≤ frac P := by
  unfold frac
  positivity

lemma frac_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) : frac P ≤ 1 := by
  rw [frac_eq_filter]
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hpos]
  exact_mod_cast (Finset.card_filter_le Finset.univ P).trans (by simp)

lemma frac_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    frac P ≤ frac Q := by
  rw [frac_eq_filter, frac_eq_filter]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter Q := by
    intro ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ω (Finset.mem_filter.mp hω).2⟩
  exact_mod_cast Finset.card_le_card hsub

lemma exists_not_of_frac_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : Ω → Prop}
    (h : frac P < 1) : ∃ ω : Ω, ¬ P ω := by
  rw [frac_eq_filter] at h
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : ((Finset.univ.filter P).card : ℝ) < (Fintype.card Ω : ℝ) :=
    (div_lt_one hcard_pos).mp h
  have hlt_nat : (Finset.univ.filter P).card < (Finset.univ : Finset Ω).card := by
    rw [Finset.card_univ]
    exact_mod_cast hlt
  by_contra hall
  push Not at hall
  have heq : Finset.univ.filter P = Finset.univ := Finset.filter_eq_self.mpr (fun x _ => hall x)
  rw [heq] at hlt_nat
  exact lt_irrefl _ hlt_nat

lemma frac_exists_le {Ω ι : Type*} [Fintype Ω] (S : Finset ι) (P : ι → Ω → Prop) :
    frac (fun ω => ∃ i ∈ S, P i ω) ≤ ∑ i ∈ S, frac (P i) := by
  rw [frac_eq_filter]
  have hsum : ∑ i ∈ S, frac (P i) =
      (∑ i ∈ S, ((Finset.univ.filter (P i)).card : ℝ)) / (Fintype.card Ω : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => frac_eq_filter (P i))
  rw [hsum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun ω => ∃ i ∈ S, P i ω) ⊆
      S.biUnion (fun i => Finset.univ.filter (P i)) := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨i, hi, hPi⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi⟩⟩
  have hle : (Finset.univ.filter (fun ω => ∃ i ∈ S, P i ω)).card ≤
      ∑ i ∈ S, (Finset.univ.filter (P i)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hle' : ((Finset.univ.filter (fun ω => ∃ i ∈ S, P i ω)).card : ℝ) ≤
      ((∑ i ∈ S, (Finset.univ.filter (P i)).card : ℕ) : ℝ) := by exact_mod_cast hle
  simpa only [Nat.cast_sum] using hle'

lemma frac_or_le {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) :
    frac (fun ω => P ω ∨ Q ω) ≤ frac P + frac Q := by
  have h := frac_exists_le (Ω := Ω) (Finset.univ : Finset Bool)
    (fun b ω => if b then P ω else Q ω)
  have heq : (fun ω => ∃ b ∈ (Finset.univ : Finset Bool), (if b then P ω else Q ω)) =
      (fun ω => P ω ∨ Q ω) := by
    ext ω
    simp [or_comm]
  rw [heq] at h
  simpa [add_comm] using h

lemma frac_pi_all {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (S : Finset ι) (P : ∀ i, α i → Prop) :
    frac (fun f : (∀ i, α i) => ∀ i ∈ S, P i (f i)) = ∏ i ∈ S, frac (P i) := by
  rw [frac_eq_filter]
  let T : ∀ i, Finset (α i) := fun i =>
    if i ∈ S then Finset.univ.filter (P i) else Finset.univ
  have hfilt : Finset.univ.filter (fun f : (∀ i, α i) => ∀ i ∈ S, P i (f i)) =
      Fintype.piFinset T := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, T]
    constructor
    · intro hf i
      by_cases hi : i ∈ S
      · simp [hi, hf i hi]
      · simp [hi]
    · intro hf i hi
      have hfi := hf i
      simp [hi] at hfi
      exact hfi
  rw [hfilt, Fintype.card_piFinset, Fintype.card_pi]
  push_cast
  rw [← Finset.prod_div_distrib]
  have hterm : ∀ i : ι, ((T i).card : ℝ) / (Fintype.card (α i) : ℝ) =
      if i ∈ S then frac (P i) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [T, hi, ↓reduceIte]
      exact (frac_eq_filter (P i)).symm
    · have hpos : (Fintype.card (α i) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [T, hi, hpos]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1
  ext i
  simp

lemma frac_pi_card_ge {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (P : ∀ i, α i → Prop) (R : ℕ) :
    frac (fun f : (∀ i, α i) => R ≤ (Finset.univ.filter (fun i => P i (f i))).card) ≤
      (∑ i : ι, frac (P i)) ^ R := by
  let injTuples : Finset (Fin R → ι) := Finset.univ.filter Function.Injective
  have hsub : ∀ f : (∀ i, α i),
      R ≤ (Finset.univ.filter (fun i => P i (f i))).card →
      ∃ g ∈ injTuples, ∀ j : Fin R, P (g j) (f (g j)) := by
    intro f hcard
    set A := Finset.univ.filter (fun i => P i (f i))
    have heq : R ≤ Fintype.card {i // i ∈ A} := by simpa [Fintype.card_coe] using hcard
    have hfin : Fintype.card (Fin R) ≤ Fintype.card {i // i ∈ A} := by simpa using heq
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hfin
    refine ⟨fun j => (emb j).1, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro j₁ j₂ hjj
      exact emb.injective (Subtype.ext hjj)
    · intro j
      exact (Finset.mem_filter.mp (emb j).2).2
  calc frac (fun f : (∀ i, α i) => R ≤ (Finset.univ.filter (fun i => P i (f i))).card)
      ≤ frac (fun f : (∀ i, α i) => ∃ g ∈ injTuples, ∀ j : Fin R, P (g j) (f (g j))) :=
        frac_mono hsub
    _ ≤ ∑ g ∈ injTuples, frac (fun f : (∀ i, α i) => ∀ j : Fin R, P (g j) (f (g j))) :=
        frac_exists_le injTuples _
    _ = ∑ g ∈ injTuples, ∏ j : Fin R, frac (P (g j)) := by
        refine Finset.sum_congr rfl (fun g hg => ?_)
        have hinj : Function.Injective g := (Finset.mem_filter.mp hg).2
        have heq : (fun f : (∀ i, α i) => ∀ j : Fin R, P (g j) (f (g j))) =
            (fun f : (∀ i, α i) => ∀ i ∈ Finset.univ.image g, P i (f i)) := by
          ext f
          simp
        rw [heq, frac_pi_all, Finset.prod_image (fun a _ b _ h => hinj h)]
    _ ≤ ∑ g : Fin R → ι, ∏ j : Fin R, frac (P (g j)) := by
        exact Finset.sum_le_univ_sum_of_nonneg (fun g =>
          Finset.prod_nonneg (fun j _ => frac_nonneg _))
    _ = (∑ i : ι, frac (P i)) ^ R := by
        have hps := Fintype.prod_sum (fun (_ : Fin R) (i : ι) => frac (P i))
        rw [← hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma frac_pi_of_sub {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (i₀ : ι) (P : α i₀ → Prop) :
    frac (fun f : (∀ i, α i) => P (f i₀)) = frac P := by
  have h := frac_pi_all (α := α) ({i₀} : Finset ι)
    (fun i a => if h : i = i₀ then P (h ▸ a) else True)
  simp only [Finset.mem_singleton, forall_eq, dite_true, Finset.prod_singleton] at h
  exact h

/-- Projecting a table `T : α → V` onto a subset `B : Finset α` preserves fractions. -/
lemma frac_restrict_eq {α V : Type*} [Fintype α] [Fintype V] [Nonempty V]
    (B : Finset α) (P : (B → V) → Prop) :
    frac (fun T : α → V => P (fun z : B => T z.1)) = frac P := by
  rw [frac_eq_filter, frac_eq_filter]
  let e : (α → V) ≃ (B → V) × ({z : α // z ∉ B} → V) :=
    { toFun := fun T => (fun z => T z.1, fun z => T z.1)
      invFun := fun p z => if hz : z ∈ B then p.1 ⟨z, hz⟩ else p.2 ⟨z, hz⟩
      left_inv := fun T => by ext z; by_cases hz : z ∈ B <;> simp [hz]
      right_inv := fun p => by
        ext z
        · simp [z.2]
        · simp [z.2] }
  have hcard_num : (Finset.univ.filter (fun T : α → V => P (fun z : B => T z.1))).card =
      (Finset.univ.filter P).card * Fintype.card ({z : α // z ∉ B} → V) := by
    have hbij : (Finset.univ.filter (fun T : α → V => P (fun z : B => T z.1))).card =
        ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset ({z : α // z ∉ B} → V))).card := by
      refine Finset.card_bij (fun T _ => e T) ?_ ?_ ?_
      · intro T hT
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2⟩
      · intro T₁ _ T₂ _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hp1 : P p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        have hfun : (fun z : B => e.symm p z.1) = p.1 := by
          ext z; simp [e, z.2]
        rwa [hfun]
    rw [hbij, Finset.card_product, Finset.card_univ]
  have hcard_den : Fintype.card (α → V) =
      Fintype.card (B → V) * Fintype.card ({z : α // z ∉ B} → V) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  rw [hcard_num, hcard_den]
  have hpos : (Fintype.card ({z : α // z ∉ B} → V) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  field_simp

/-- Averaging over a product space: if every fiber `ω₂` has fraction `≤ c`, total fraction `≤ c`. -/
lemma frac_prod_le_of_fiber {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    (P : Ω₁ × Ω₂ → Prop) {c : ℝ}
    (h : ∀ ω₂ : Ω₂, frac (fun ω₁ : Ω₁ => P (ω₁, ω₂)) ≤ c) :
    frac P ≤ c := by
  rw [frac_eq_filter]
  have hcard : (Finset.univ.filter P).card =
      ∑ ω₂ : Ω₂, (Finset.univ.filter (fun ω₁ : Ω₁ => P (ω₁, ω₂))).card := by
    have hbij : (Finset.univ.filter P).card =
        ((Finset.univ : Finset Ω₂).sigma
          (fun ω₂ => Finset.univ.filter (fun ω₁ : Ω₁ => P (ω₁, ω₂)))).card := by
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩
      · intro p₁ _ p₂ _ h
        ext
        · exact congrArg Sigma.snd h
        · exact congrArg Sigma.fst h
      · rintro ⟨ω₂, ω₁⟩ hmem
        refine ⟨(ω₁, ω₂), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2⟩
    rw [hbij, Finset.card_sigma]
  rw [hcard, Fintype.card_prod]
  have hsum : ((∑ ω₂ : Ω₂, (Finset.univ.filter (fun ω₁ : Ω₁ => P (ω₁, ω₂))).card : ℕ) : ℝ) /
      ((Fintype.card Ω₁ * Fintype.card Ω₂ : ℕ) : ℝ) =
      (∑ ω₂ : Ω₂, frac (fun ω₁ : Ω₁ => P (ω₁, ω₂))) / (Fintype.card Ω₂ : ℝ) := by
    push_cast
    rw [Finset.sum_div]
    have hterm : ∀ ω₂ : Ω₂,
        ((Finset.univ.filter (fun ω₁ : Ω₁ => P (ω₁, ω₂))).card : ℝ) /
          ((Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ)) =
        frac (fun ω₁ : Ω₁ => P (ω₁, ω₂)) / (Fintype.card Ω₂ : ℝ) := by
      intro ω₂
      rw [frac_eq_filter, div_div]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun ω₂ _ => hterm ω₂)
  rw [hsum]
  have h2pos : (0 : ℝ) < (Fintype.card Ω₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ h2pos]
  calc ∑ ω₂ : Ω₂, frac (fun ω₁ : Ω₁ => P (ω₁, ω₂))
      ≤ ∑ _ω₂ : Ω₂, c := Finset.sum_le_sum (fun ω₂ _ => h ω₂)
    _ = c * (Fintype.card Ω₂ : ℝ) := by simp [mul_comm]

lemma frac_congr_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (P : Ω₁ → Prop) (Q : Ω₂ → Prop) (h : ∀ ω, P ω ↔ Q (e ω)) :
    frac P = frac Q := by
  rw [frac_eq_filter, frac_eq_filter, Fintype.card_congr e]
  congr 1
  norm_cast
  refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
  · intro ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h ω).mp (Finset.mem_filter.mp hω).2⟩
  · intro ω₁ _ ω₂ _ heq; exact e.injective heq
  · intro ω₂ hω₂
    refine ⟨e.symm ω₂, ?_, e.apply_symm_apply ω₂⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h (e.symm ω₂)).mpr ?_⟩
    rw [e.apply_symm_apply]
    exact (Finset.mem_filter.mp hω₂).2

end FiniteProb

/-! ## Section 3: ZMod 2 Linear Algebra and Finite Field Lemmas -/

section LinearZMod2

abbrev F2 := ZMod 2

lemma f2_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma f2_add_self (x : F2) : x + x = 0 := by
  fin_cases x <;> rfl

/-- Cardinality of a finite-dimensional `F2`-vector space equals `2 ^ finrank`. -/
lemma card_eq_two_pow_finrank {E : Type*} [AddCommGroup E] [Module F2 E] [Fintype E] :
    Fintype.card E = 2 ^ Module.finrank F2 E := by
  have h := Module.card_eq_pow_finrank (K := F2) (V := E)
  rw [ZMod.card 2] at h
  exact h

lemma natCard_eq_two_pow_finrank {E : Type*} [AddCommGroup E] [Module F2 E] [Finite E] :
    Nat.card E = 2 ^ Module.finrank F2 E := by
  let _ := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, card_eq_two_pow_finrank]

/-- Evaluate a table `T : B → V` linearly at a binary vector `w : B → F2`. -/
def evalSum {B V : Type*} [Fintype B] [AddCommGroup V] [Module F2 V]
    (T : B → V) (w : B → F2) : V :=
  ∑ z : B, (w z) • T z

/-- `evalSum T` as a linear map `(B → F2) →ₗ[F2] V`. -/
def evalSumLM {B V : Type*} [Fintype B] [AddCommGroup V] [Module F2 V]
    (T : B → V) : (B → F2) →ₗ[F2] V where
  toFun := evalSum T
  map_add' w₁ w₂ := by
    simp only [evalSum, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [evalSum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- For fixed `w`, `T ↦ evalSum T w` is linear in `T`. -/
def evalAtLM {B V : Type*} [Fintype B] [AddCommGroup V] [Module F2 V]
    (w : B → F2) : (B → V) →ₗ[F2] V where
  toFun T := evalSum T w
  map_add' T₁ T₂ := by
    simp only [evalSum, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    simp only [evalSum, Pi.smul_apply, smul_comm c, RingHom.id_apply, Finset.smul_sum]

/-- Evaluation at a tuple `v : Fin L → (B → F2)` as a linear map `(B → V) →ₗ[F2] (Fin L → V)`. -/
def evalTupleLM {B V : Type*} [Fintype B] [AddCommGroup V] [Module F2 V] {L : ℕ}
    (v : Fin L → (B → F2)) : (B → V) →ₗ[F2] (Fin L → V) :=
  LinearMap.pi (fun j => evalAtLM (v j))

lemma evalTupleLM_surjective {B V : Type*} [Fintype B] [AddCommGroup V] [Module F2 V] {L : ℕ}
    (v : Fin L → (B → F2)) (hv : LinearIndependent F2 v) :
    Function.Surjective (evalTupleLM (V := V) v) := by
  let S : Submodule F2 (B → F2) := Submodule.span F2 (Set.range v)
  obtain ⟨S', hcompl⟩ := Submodule.exists_isCompl S
  let proj : (B → F2) →ₗ[F2] S := Submodule.projectionOnto S S' hcompl
  let bS : Module.Basis (Fin L) F2 S := Module.Basis.span hv
  have hdual : ∀ j : Fin L, ∃ c : B → F2,
      ∀ i : Fin L, ∑ z : B, v i z * c z = if i = j then 1 else 0 := by
    intro j
    let φ : (B → F2) →ₗ[F2] F2 := (bS.coord j).comp proj
    refine ⟨fun z => φ (Pi.single z 1), fun i => ?_⟩
    have hv_eq : v i = ∑ z : B, (v i z) • Pi.single z (1 : F2) := by
      ext z₀
      simp [Finset.sum_apply, Pi.single_apply]
    have hcalc : φ (v i) = ∑ z : B, v i z * φ (Pi.single z 1) := by
      conv_lhs => rw [hv_eq]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [← hcalc]
    have hvS : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hproj : proj (v i) = ⟨v i, hvS⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨v i, hvS⟩
    have hbS : bS i = ⟨v i, hvS⟩ := Module.Basis.span_apply hv i
    change bS.coord j (proj (v i)) = _
    rw [hproj, ← hbS, bS.coord_apply, bS.repr_self, Finsupp.single_apply]
  choose c hc using hdual
  intro y
  refine ⟨fun z => ∑ j : Fin L, (c j z) • y j, ?_⟩
  ext i
  simp only [evalTupleLM, LinearMap.pi_apply, evalAtLM, LinearMap.coe_mk, AddHom.coe_mk, evalSum]
  calc ∑ z : B, v i z • ∑ j : Fin L, c j z • y j
      = ∑ z : B, ∑ j : Fin L, (v i z * c j z) • y j := by
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun j _ => by rw [mul_smul])
    _ = ∑ j : Fin L, (∑ z : B, v i z * c j z) • y j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_smul])
    _ = ∑ j : Fin L, (if i = j then (1 : F2) else 0) • y j := by
        refine Finset.sum_congr rfl (fun j _ => by rw [hc j i])
    _ = y i := by simp

/-- Exact fraction of tables `T : B → V` solving an affine system on linearly independent vectors. -/
lemma frac_evalTuple_eq {B V : Type*} [Fintype B] [AddCommGroup V] [Module F2 V]
    [Fintype V] {L : ℕ} (v : Fin L → (B → F2)) (hv : LinearIndependent F2 v)
    (y : Fin L → V) :
    frac (fun T : B → V => ∀ j : Fin L, evalSum T (v j) = y j) =
      (1 : ℝ) / ((Fintype.card V : ℝ) ^ L) := by
  have hsurj : Function.Surjective (evalTupleLM (V := V) v) := evalTupleLM_surjective v hv
  obtain ⟨T₀, hT₀⟩ := hsurj y
  have hcard_eq : (Finset.univ.filter (fun T : B → V => ∀ j, evalSum T (v j) = y j)).card =
      Fintype.card (LinearMap.ker (evalTupleLM (V := V) v)) := by
    have hbij : (Finset.univ.filter (fun T : B → V => ∀ j, evalSum T (v j) = y j)).card =
        (Finset.univ.filter (fun T : B → V => evalTupleLM (V := V) v T = 0)).card := by
      refine Finset.card_bij (fun T _ => T - T₀) ?_ ?_ ?_
      · intro T hT
        have hTy : evalTupleLM (V := V) v T = y := by
          ext j
          exact (Finset.mem_filter.mp hT).2 j
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [map_sub, hTy, hT₀, sub_self]
      · intro T₁ _ T₂ _ h
        exact sub_left_inj.mp h
      · intro K hK
        refine ⟨K + T₀, ?_, add_sub_cancel_right K T₀⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hK0 : evalTupleLM (V := V) v K = 0 := (Finset.mem_filter.mp hK).2
        have hsum : evalTupleLM (V := V) v (K + T₀) = y := by
          rw [map_add, hK0, hT₀, zero_add]
        intro j
        exact congr_fun hsum j
    rw [hbij]
    refine Finset.card_bij (fun T hT => (⟨T, (Finset.mem_filter.mp hT).2⟩ :
        LinearMap.ker (evalTupleLM (V := V) v))) ?_ ?_ ?_
    · intro T _; exact Finset.mem_univ _
    · intro T₁ _ T₂ _ h; exact congrArg Subtype.val h
    · rintro ⟨T, hT⟩ _
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩, rfl⟩
  have hmul : Fintype.card (B → V) =
      Fintype.card (LinearMap.ker (evalTupleLM (V := V) v)) * Fintype.card (Fin L → V) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (evalTupleLM (V := V) v)
    have hrange : LinearMap.range (evalTupleLM (V := V) v) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top] at hrk
    rw [card_eq_two_pow_finrank, card_eq_two_pow_finrank, card_eq_two_pow_finrank,
        ← pow_add, add_comm, hrk]
  rw [frac_eq_filter, hcard_eq, hmul, Fintype.card_fun, Fintype.card_fin]
  have hker_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker (evalTupleLM (V := V) v)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hV_pos : (0 : ℝ) < ((Fintype.card V : ℝ) ^ L) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) L
  push_cast
  field_simp

/-- A vector space is not the union of two proper subspaces. -/
lemma not_union_two_subspaces {E : Type*} [AddCommGroup E] [Module F2 E]
    (K K₁ K₂ : Submodule F2 E) (h : ∀ w ∈ K, w ∈ K₁ ∨ w ∈ K₂) :
    (∀ w ∈ K, w ∈ K₁) ∨ (∀ w ∈ K, w ∈ K₂) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨w₁, hw₁K, hw₁⟩, ⟨w₂, hw₂K, hw₂⟩⟩
  have hw₁₂ : w₁ + w₂ ∈ K := K.add_mem hw₁K hw₂K
  have hw₁K₂ : w₁ ∈ K₂ := (h w₁ hw₁K).resolve_left hw₁
  have hw₂K₁ : w₂ ∈ K₁ := (h w₂ hw₂K).resolve_right hw₂
  rcases h (w₁ + w₂) hw₁₂ with h1 | h2
  · have : w₁ = (w₁ + w₂) - w₂ := (add_sub_cancel_right w₁ w₂).symm
    exact hw₁ (this ▸ K₁.sub_mem h1 hw₂K₁)
  · have : w₂ = (w₁ + w₂) - w₁ := (add_sub_cancel_left w₁ w₂).symm
    exact hw₂ (this ▸ K₂.sub_mem h2 hw₁K₂)

/-- Every `d`-dimensional subspace contains an `r`-dimensional subspace when `r ≤ d`. -/
lemma exists_submodule_finrank_eq {E : Type*} [AddCommGroup E] [Module F2 E] [FiniteDimensional F2 E]
    (K : Submodule F2 E) {r : ℕ} (hr : r ≤ Module.finrank F2 K) :
    ∃ L : Submodule F2 E, L ≤ K ∧ Module.finrank F2 L = r := by
  let b := Module.finBasis F2 K
  let f : Fin r → E := fun i => (b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩).1
  have hfinj : Function.Injective (fun i : Fin r =>
      (⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ : Fin (Module.finrank F2 K))) := by
    intro i j hij
    exact Fin.ext (by simpa using congrArg Fin.val hij)
  have hli_K : LinearIndependent F2 (fun i : Fin r => b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) :=
    b.linearIndependent.comp _ hfinj
  have hli : LinearIndependent F2 f :=
    hli_K.map' K.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨Submodule.span F2 (Set.range f), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩).2
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- Number of ordered linearly independent triples in an `n`-dimensional `F2`-vector space. -/
lemma card_indep_triples {E : Type*} [AddCommGroup E] [Module F2 E] [Finite E] {n : ℕ}
    (hcard_nat : Nat.card E = 2 ^ n) :
    Nat.card {v : Fin 3 → E // LinearIndependent F2 v} =
      (2 ^ n - 1) * (2 ^ n - 2) * (2 ^ n - 4) := by
  let _ := Fintype.ofFinite E
  have hcard : Fintype.card E = 2 ^ n := by rwa [← Nat.card_eq_fintype_card]
  rw [← card_filter_eq_natCard]
  have hiff : ∀ v : Fin 3 → E, LinearIndependent F2 v ↔
      v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ v 1 ≠ v 0 ∧
      v 2 ≠ 0 ∧ v 2 ≠ v 0 ∧ v 2 ≠ v 1 ∧ v 2 ≠ v 0 + v 1 := by
    intro v
    rw [Fintype.linearIndependent_iff]
    constructor
    · intro h
      have h0 : v 0 ≠ 0 := by
        intro hz
        have := h (fun i => if i = 0 then 1 else 0) (by simp [hz]) 0
        simp at this
      have h10 : v 1 ≠ 0 := by
        intro hz
        have := h (fun i => if i = 1 then 1 else 0) (by simp [hz]) 1
        simp at this
      have h11 : v 1 ≠ v 0 := by
        intro heq
        have hsum : (1 : F2) • v 0 + (1 : F2) • v 1 + (0 : F2) • v 2 = 0 := by
          simp only [one_smul, zero_smul, add_zero, heq]
          simpa [two_smul] using (add_smul (1 : F2) (1 : F2) (v 0)).symm.trans (by simp [f2_add_self])
        have := h (fun i => if i = 2 then 0 else 1) (by simpa [Fin.sum_univ_three] using hsum) 0
        simp at this
      have h20 : v 2 ≠ 0 := by
        intro hz
        have := h (fun i => if i = 2 then 1 else 0) (by simp [hz]) 2
        simp at this
      have h21 : v 2 ≠ v 0 := by
        intro heq
        have hsum : (1 : F2) • v 0 + (0 : F2) • v 1 + (1 : F2) • v 2 = 0 := by
          simp only [one_smul, zero_smul, add_zero, heq]
          simpa [two_smul] using (add_smul (1 : F2) (1 : F2) (v 0)).symm.trans (by simp [f2_add_self])
        have := h (fun i => if i = 1 then 0 else 1) (by simpa [Fin.sum_univ_three] using hsum) 0
        simp at this
      have h22 : v 2 ≠ v 1 := by
        intro heq
        have hsum : (0 : F2) • v 0 + (1 : F2) • v 1 + (1 : F2) • v 2 = 0 := by
          simp only [one_smul, zero_smul, zero_add, heq]
          simpa [two_smul] using (add_smul (1 : F2) (1 : F2) (v 1)).symm.trans (by simp [f2_add_self])
        have := h (fun i => if i = 0 then 0 else 1) (by simpa [Fin.sum_univ_three] using hsum) 1
        simp at this
      have h23 : v 2 ≠ v 0 + v 1 := by
        intro heq
        have hsum : (1 : F2) • v 0 + (1 : F2) • v 1 + (1 : F2) • v 2 = 0 := by
          simp only [one_smul, heq]
          simpa [two_smul] using
            (add_smul (1 : F2) (1 : F2) (v 0 + v 1)).symm.trans (by simp [f2_add_self])
        have := h (fun _ => 1) (by simpa [Fin.sum_univ_three] using hsum) 0
        simp at this
      exact ⟨h0, h10, h11, h20, h21, h22, h23⟩
    · rintro ⟨h0, h10, h11, h20, h21, h22, h23⟩ g hg i
      rw [Fin.sum_univ_three] at hg
      have hadd2 : ∀ x : E, x + x = 0 := fun x => by
        simpa using (add_smul (1 : F2) (1 : F2) x).symm.trans (by simp [f2_add_self])
      have hsub_eq : ∀ x y : E, x + y = 0 → x = y := fun x y hxy => by
        calc x = x + (y + y) := by rw [hadd2, add_zero]
          _ = (x + y) + y := by rw [add_assoc]
          _ = y := by rw [hxy, zero_add]
      rcases f2_eq_zero_or_one (g 0) with hg0 | hg0 <;>
      rcases f2_eq_zero_or_one (g 1) with hg1 | hg1 <;>
      rcases f2_eq_zero_or_one (g 2) with hg2 | hg2
      · fin_cases i <;> assumption
      · simp [hg0, hg1, hg2] at hg; exact absurd hg h20
      · simp [hg0, hg1, hg2] at hg; exact absurd hg h10
      · simp [hg0, hg1, hg2] at hg; exact absurd (hsub_eq _ _ hg).symm h22
      · simp [hg0, hg1, hg2] at hg; exact absurd hg h0
      · simp [hg0, hg1, hg2] at hg; exact absurd (hsub_eq _ _ hg).symm h21
      · simp [hg0, hg1, hg2] at hg; exact absurd (hsub_eq _ _ hg).symm h11
      · simp [hg0, hg1, hg2] at hg; exact absurd (hsub_eq _ _ hg).symm h23
  let S0 : Finset E := Finset.univ.erase 0
  let S1 (v0 : E) : Finset E := Finset.univ \ {0, v0}
  let S2 (v0 v1 : E) : Finset E := Finset.univ \ {0, v0, v1, v0 + v1}
  have hcard_S0 : S0.card = 2 ^ n - 1 := by
    simp [S0, hcard]
  have hcard_S1 : ∀ v0 ∈ S0, (S1 v0).card = 2 ^ n - 2 := by
    intro v0 hv0
    have h0 : v0 ≠ 0 := (Finset.mem_erase.mp hv0).1
    have h2 : ({0, v0} : Finset E).card = 2 := by
      rw [Finset.card_pair h0.symm]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, h2]
  have hcard_S2 : ∀ v0 ∈ S0, ∀ v1 ∈ S1 v0, (S2 v0 v1).card = 2 ^ n - 4 := by
    intro v0 hv0 v1 hv1
    have h0 : v0 ≠ 0 := (Finset.mem_erase.mp hv0).1
    have hv1' : v1 ≠ 0 ∧ v1 ≠ v0 := by
      have := (Finset.mem_sdiff.mp hv1).2
      simpa using this
    have hadd2 : ∀ x : E, x + x = 0 := fun x => by
      simpa using (add_smul (1 : F2) (1 : F2) x).symm.trans (by simp [f2_add_self])
    have hne_sum0 : v0 + v1 ≠ 0 := by
      intro h
      have : v0 = v1 := by
        calc v0 = v0 + (v1 + v1) := by rw [hadd2, add_zero]
          _ = (v0 + v1) + v1 := by rw [add_assoc]
          _ = v1 := by rw [h, zero_add]
      exact hv1'.2 this.symm
    have hne_sum1 : v0 + v1 ≠ v0 := by
      intro h
      have : v1 = 0 := by simpa using congrArg (fun x => x - v0) h
      exact hv1'.1 this
    have hne_sum2 : v0 + v1 ≠ v1 := by
      intro h
      have : v0 = 0 := by simpa using congrArg (fun x => x - v1) h
      exact h0 this
    have h4 : ({0, v0, v1, v0 + v1} : Finset E).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne_sum2.symm]
      · simp [hv1'.2.symm, hne_sum1.symm]
      · simp [h0.symm, hv1'.1.symm, hne_sum0.symm]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, h4]
  let Sig := S0.sigma (fun v0 => (S1 v0).sigma (fun v1 => S2 v0 v1))
  have hbij : (Finset.univ.filter (fun v : Fin 3 → E => LinearIndependent F2 v)).card = Sig.card := by
    refine Finset.card_bij (fun v _ => ⟨v 0, ⟨v 1, v 2⟩⟩) ?_ ?_ ?_
    · intro v hv
      have h := (hiff v).mp (Finset.mem_filter.mp hv).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩, ?_⟩
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · simp [S1, h.2.1, h.2.2.1]
      · simp [S2, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]
    · intro v₁ _ v₂ _ heq
      ext i
      have h0 : v₁ 0 = v₂ 0 := congrArg Sigma.fst heq
      have h12 : (⟨v₁ 1, v₁ 2⟩ : Σ _ : E, E) = ⟨v₂ 1, v₂ 2⟩ := by
        simpa using congrArg Sigma.snd heq
      have h1 : v₁ 1 = v₂ 1 := congrArg Sigma.fst h12
      have h2 : v₁ 2 = v₂ 2 := by simpa using congrArg Sigma.snd h12
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · rintro ⟨v0, ⟨v1, v2⟩⟩ hmem
      refine ⟨![v0, v1, v2], ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff ![v0, v1, v2]).mpr ?_⟩
      have hv0 := Finset.mem_sigma.mp hmem
      have hv12 := Finset.mem_sigma.mp hv0.2
      have h0 : v0 ≠ 0 := (Finset.mem_erase.mp hv0.1).1
      have h1 : v1 ≠ 0 ∧ v1 ≠ v0 := by simpa [S1] using hv12.1
      have h2 : v2 ≠ 0 ∧ v2 ≠ v0 ∧ v2 ≠ v1 ∧ v2 ≠ v0 + v1 := by simpa [S2] using hv12.2
      exact ⟨h0, h1.1, h1.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
  rw [hbij, Finset.card_sigma]
  have hinner : ∀ v0 ∈ S0, ((S1 v0).sigma (fun v1 => S2 v0 v1)).card = (2 ^ n - 2) * (2 ^ n - 4) := by
    intro v0 hv0
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (fun v1 hv1 => hcard_S2 v0 hv0 v1 hv1)]
    rw [Finset.sum_const, smul_eq_mul, hcard_S1 v0 hv0]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hcard_S0, mul_assoc]

lemma char2_ratio_iff {K : Type*} [Field K] [CharP K 2] (u v a : K) (hv : v ≠ 0) :
    u + a * v = 0 ↔ u / v = a := by
  rw [CharTwo.add_eq_zero, div_eq_iff hv]

/-- Support of a binary vector `w : B → F2`. -/
def vecSupp {B : Type*} [Fintype B] (w : B → F2) : Finset B :=
  Finset.univ.filter (fun z => w z ≠ 0)

lemma sum_eq_zero_iff_even_supp {B : Type*} [Fintype B] (w : B → F2) :
    (∑ z : B, w z) = 0 ↔ Even (vecSupp w).card := by
  have hsum : (∑ z : B, w z) = ((vecSupp w).card : F2) := by
    rw [← Finset.sum_filter_ne_zero]
    have h1 : ∀ z ∈ Finset.univ.filter (fun z : B => w z ≠ 0), w z = 1 := by
      intro z hz
      have hne : w z ≠ 0 := (Finset.mem_filter.mp hz).2
      exact (f2_eq_zero_or_one (w z)).resolve_left hne
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hsum, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- Zero-extension of a binary vector along a subset inclusion `B₁ ⊆ B₂`. -/
def extVec {α : Type*} {B₁ B₂ : Finset α} (_hsub : B₁ ⊆ B₂) : (B₁ → F2) →ₗ[F2] (B₂ → F2) where
  toFun w z := if hz : z.1 ∈ B₁ then w ⟨z.1, hz⟩ else 0
  map_add' w₁ w₂ := by
    ext z; by_cases hz : z.1 ∈ B₁ <;> simp [hz]
  map_smul' c w := by
    ext z; by_cases hz : z.1 ∈ B₁ <;> simp [hz]

lemma extVec_injective {α : Type*} {B₁ B₂ : Finset α} (hsub : B₁ ⊆ B₂) :
    Function.Injective (extVec hsub) := by
  intro w₁ w₂ h
  ext ⟨z, hz⟩
  have := congr_fun h ⟨z, hsub hz⟩
  simpa [extVec, hz] using this

lemma evalSum_extVec {α V : Type*} [AddCommGroup V] [Module F2 V]
    {B₁ B₂ : Finset α} (hsub : B₁ ⊆ B₂) (T : α → V) (w : B₁ → F2) :
    evalSum (fun z : B₂ => T z.1) (extVec hsub w) =
      evalSum (fun z : B₁ => T z.1) w := by
  unfold evalSum
  simp only [extVec, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∑ z : B₂, (if hz : z.1 ∈ B₁ then w ⟨z.1, hz⟩ else 0) • T z.1 =
      ∑ z ∈ (Finset.univ : Finset B₂).filter (fun z : B₂ => z.1 ∈ B₁),
        (if hz : z.1 ∈ B₁ then w ⟨z.1, hz⟩ else 0) • T z.1 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z _ hz
    have hnot : z.1 ∉ B₁ := by simpa using hz
    simp [hnot]
  rw [h1]
  refine Finset.sum_bij (fun z hz => (⟨z.1, (Finset.mem_filter.mp hz).2⟩ : B₁)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro z₁ _ z₂ _ h
    exact Subtype.ext (by simpa using congrArg Subtype.val h)
  · intro z _
    exact ⟨⟨z.1, hsub z.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩
  · intro z hz
    have hz1 : z.1 ∈ B₁ := (Finset.mem_filter.mp hz).2
    simp [hz1]

end LinearZMod2

/-! ## Section 4: Parameters, Outer Labels (Lemma 3.1), and Failure Dichotomy (Prop 4.1) -/

section MainConstruction

def dParam (t : ℕ) : ℕ := 100 * t
def NParam (t : ℕ) : ℕ := 2 ^ dParam t
def hParam (t : ℕ) : ℕ := dParam t + 1217
def JParam : ℕ := 1200
def mParam (t : ℕ) : ℕ := 60 * t
def rParam (t : ℕ) : ℕ := 40 * t
def tauParam (t : ℕ) : ℕ := 3 * t
def RParam (t : ℕ) : ℕ := 10000 * t

abbrev Fm (t : ℕ) := GaloisField 2 (mParam t)
abbrev Fr (t : ℕ) := GaloisField 2 (rParam t)
abbrev Color (t : ℕ) := Fm t × Fr t
abbrev Suffix (t : ℕ) (x : Fin (NParam t)) := {z : Fin (NParam t) // x < z}
abbrev OuterTable (t : ℕ) := ∀ x : Fin (NParam t), Suffix t x → Fm t × Fm t
abbrev InnerTable (t : ℕ) := ∀ x : Fin (NParam t), Fm t → Suffix t x → Fr t × Fr t

/-- The suffix of `Y` strictly above `x`. -/
def suffixOf {t : ℕ} (Y : Finset (Fin (NParam t))) (x : Fin (NParam t)) : Finset (Suffix t x) :=
  Finset.univ.filter (fun z : Suffix t x => z.1 ∈ Y)

lemma card_Fm {t : ℕ} [Fintype (Fm t)] (ht : 1 ≤ t) :
    Fintype.card (Fm t) = 2 ^ mParam t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (mParam t) (by unfold mParam; omega)]

lemma card_Fr {t : ℕ} [Fintype (Fr t)] (ht : 1 ≤ t) :
    Fintype.card (Fr t) = 2 ^ rParam t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (rParam t) (by unfold rParam; omega)]

lemma finrank_Fm {t : ℕ} [Fintype (Fm t)] (ht : 1 ≤ t) :
    Module.finrank F2 (Fm t) = mParam t := by
  have h := card_eq_two_pow_finrank (E := Fm t)
  rw [card_Fm ht] at h
  exact (Nat.pow_right_injective (by norm_num : 1 < 2) h).symm

lemma finrank_Fr {t : ℕ} [Fintype (Fr t)] (ht : 1 ≤ t) :
    Module.finrank F2 (Fr t) = rParam t := by
  have h := card_eq_two_pow_finrank (E := Fr t)
  rw [card_Fr ht] at h
  exact (Nat.pow_right_injective (by norm_num : 1 < 2) h).symm

lemma card_Color {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)] (ht : 1 ≤ t) :
    Fintype.card (Color t) = NParam t := by
  rw [Fintype.card_prod, card_Fm ht, card_Fr ht, ← pow_add]
  unfold NParam dParam mParam rParam
  congr 1
  omega

/-- Outer linear evaluations at a suffix `B`. -/
def evalU {t : ℕ} (outer : OuterTable t) (x : Fin (NParam t)) (B : Finset (Suffix t x))
    (w : B → F2) : Fm t :=
  evalSum (fun z : B => (outer x z.1).1) w

def evalV {t : ℕ} (outer : OuterTable t) (x : Fin (NParam t)) (B : Finset (Suffix t x))
    (w : B → F2) : Fm t :=
  evalSum (fun z : B => (outer x z.1).2) w

/-- Common outer kernel `W_x(B)`. -/
def WSub {t : ℕ} (outer : OuterTable t) (x : Fin (NParam t)) (B : Finset (Suffix t x)) :
    Submodule F2 (B → F2) :=
  LinearMap.ker (evalSumLM (fun z : B => outer x z.1))

lemma mem_WSub_iff {t : ℕ} (outer : OuterTable t) (x : Fin (NParam t)) (B : Finset (Suffix t x))
    (w : B → F2) :
    w ∈ WSub outer x B ↔ evalU outer x B w = 0 ∧ evalV outer x B w = 0 := by
  change evalSum (fun z : B => outer x z.1) w = (0, 0) ↔ _
  rw [Prod.ext_iff]
  have h1 : (evalSum (fun z : B => outer x z.1) w).1 = evalU outer x B w := by
    simp only [evalSum, evalU, Prod.fst_sum, Prod.smul_fst]
  have h2 : (evalSum (fun z : B => outer x z.1) w).2 = evalV outer x B w := by
    simp only [evalSum, evalV, Prod.snd_sum, Prod.smul_snd]
  rw [h1, h2]

def IsGood {t : ℕ} (outer : OuterTable t) (x : Fin (NParam t)) (B : Finset (Suffix t x)) : Prop :=
  Module.finrank F2 (WSub outer x B) ≤ tauParam t

lemma IsGood.mono {t : ℕ} {outer : OuterTable t} {x : Fin (NParam t)}
    {B₁ B₂ : Finset (Suffix t x)} (hsub : B₁ ⊆ B₂) (hgood : IsGood outer x B₂) :
    IsGood outer x B₁ := by
  have hmaps : ∀ w ∈ WSub outer x B₁, extVec hsub w ∈ WSub outer x B₂ := by
    intro w hw
    change evalSum (fun z : B₂ => outer x z.1) (extVec hsub w) = 0
    rw [evalSum_extVec hsub (fun z => outer x z) w]
    exact hw
  let f : WSub outer x B₁ →ₗ[F2] WSub outer x B₂ :=
    (extVec hsub).restrict hmaps
  have hinj : Function.Injective f := by
    intro w₁ w₂ h
    exact Subtype.ext (extVec_injective hsub (congrArg Subtype.val h))
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans hgood

/-- Inner linear evaluations at a suffix `B` and group `a`. -/
def evalUa {t : ℕ} (inner : InnerTable t) (x : Fin (NParam t)) (a : Fm t)
    (B : Finset (Suffix t x)) (w : B → F2) : Fr t :=
  evalSum (fun z : B => (inner x a z.1).1) w

def evalVa {t : ℕ} (inner : InnerTable t) (x : Fin (NParam t)) (a : Fm t)
    (B : Finset (Suffix t x)) (w : B → F2) : Fr t :=
  evalSum (fun z : B => (inner x a z.1).2) w

/-- Cardinality of subsets of `Fin N` of size `k` is at most `N ^ k`. -/
lemma card_powersetCard_le_pow {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α] (k : ℕ) :
    (Finset.powersetCard k (Finset.univ : Finset α)).card ≤ (Fintype.card α) ^ k := by
  have hinj : (Finset.powersetCard k (Finset.univ : Finset α)).card ≤
      (Finset.univ : Finset (Fin k → α)).card := by
    refine Finset.card_le_card_of_injOn
      (fun S => if h : S.card = k then (fun i : Fin k => S.orderEmbOfFin h i) else fun _ =>
        Classical.arbitrary _) ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : S₁.card = k := (Finset.mem_powersetCard.mp hS₁).2
      have h2 : S₂.card = k := (Finset.mem_powersetCard.mp hS₂).2
      simp only [h1, h2, ↓reduceDIte] at heq
      ext x
      constructor
      · intro hx
        have hmem : x ∈ Set.range (S₁.orderEmbOfFin h1) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hmem with ⟨i, rfl⟩
        rw [congr_fun heq i]
        exact Finset.orderEmbOfFin_mem S₂ h2 i
      · intro hx
        have hmem : x ∈ Set.range (S₂.orderEmbOfFin h2) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hmem with ⟨i, rfl⟩
        rw [← congr_fun heq i]
        exact Finset.orderEmbOfFin_mem S₁ h1 i
  simpa [Fintype.card_fun, Fintype.card_fin] using hinj

/-- Cardinality of subsets of `Fin N` of size at most `h` is at most `(h + 1) * N ^ h`. -/
lemma card_subsets_le_card {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α] (h : ℕ) :
    (Finset.univ.filter (fun S : Finset α => S.card ≤ h)).card ≤ (h + 1) * (Fintype.card α) ^ h := by
  have hsub : Finset.univ.filter (fun S : Finset α => S.card ≤ h) ⊆
      (Finset.range (h + 1)).biUnion (fun k => Finset.powersetCard k Finset.univ) := by
    intro S hS
    have hle : S.card ≤ h := (Finset.mem_filter.mp hS).2
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  calc (Finset.univ.filter (fun S : Finset α => S.card ≤ h)).card
      ≤ ∑ k ∈ Finset.range (h + 1), (Finset.powersetCard k (Finset.univ : Finset α)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (h + 1), (Fintype.card α) ^ h := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hk' : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact (card_powersetCard_le_pow k).trans
          (Nat.pow_le_pow_right Fintype.card_pos hk')
    _ = (h + 1) * (Fintype.card α) ^ h := by simp

/-- Single-branch failure bound for Lemma 3.1:
fraction of `T : Suffix t x → Fm t × Fm t` with `dim W_x(B) > tau` is `≤ 2^((|B| - 2m) * (tau + 1))`. -/
lemma frac_bad_single_outer {t : ℕ} [Fintype (Fm t)] (ht : 500 ≤ t)
    (x : Fin (NParam t)) (B : Finset (Suffix t x)) (hB : B.card ≤ hParam t) :
    frac (fun T : Suffix t x → Fm t × Fm t =>
      tauParam t + 1 ≤ Module.finrank F2 (LinearMap.ker (evalSumLM (fun z : B => T z.1)))) ≤
      (1 / 2 : ℝ) ^ ((2 * mParam t - hParam t) * (tauParam t + 1)) := by
  set L := tauParam t + 1
  -- Project T onto B.
  rw [frac_restrict_eq B (fun T : B → Fm t × Fm t =>
    L ≤ Module.finrank F2 (LinearMap.ker (evalSumLM T)))]
  let indTuples : Finset (Fin L → (B → F2)) :=
    Finset.univ.filter (fun v : Fin L → (B → F2) => LinearIndependent F2 v)
  have hsub : ∀ T : B → Fm t × Fm t,
      L ≤ Module.finrank F2 (LinearMap.ker (evalSumLM T)) →
      ∃ v ∈ indTuples, ∀ j : Fin L, evalSum T (v j) = 0 := by
    intro T hdim
    obtain ⟨W, hWle, hWdim⟩ := exists_submodule_finrank_eq (LinearMap.ker (evalSumLM T)) hdim
    let b := Module.finBasis F2 W
    let v : Fin L → (B → F2) := fun j => (b (j.cast hWdim.symm)).1
    have hli : LinearIndependent F2 v := by
      have h1 : LinearIndependent F2 (fun j : Fin L => b (j.cast hWdim.symm)) :=
        b.linearIndependent.comp _ (fun i j hij => by
          ext; simpa using congrArg Fin.val hij)
      exact h1.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli⟩, fun j => ?_⟩
    exact hWle (b (j.cast hWdim.symm)).2
  have hcardV : Fintype.card (Fm t × Fm t) = 2 ^ (2 * mParam t) := by
    rw [Fintype.card_prod, card_Fm (by omega), ← pow_add, two_mul]
  calc frac (fun T : B → Fm t × Fm t => L ≤ Module.finrank F2 (LinearMap.ker (evalSumLM T)))
      ≤ frac (fun T : B → Fm t × Fm t => ∃ v ∈ indTuples, ∀ j : Fin L, evalSum T (v j) = 0) :=
        frac_mono hsub
    _ ≤ ∑ v ∈ indTuples, frac (fun T : B → Fm t × Fm t => ∀ j : Fin L, evalSum T (v j) = 0) :=
        frac_exists_le indTuples _
    _ = ∑ _v ∈ indTuples, (1 : ℝ) / ((2 ^ (2 * mParam t) : ℝ) ^ L) := by
        refine Finset.sum_congr rfl (fun v hv => ?_)
        have hli : LinearIndependent F2 v := (Finset.mem_filter.mp hv).2
        rw [frac_evalTuple_eq v hli (fun _ => 0), hcardV]
        push_cast
        rfl
    _ = (indTuples.card : ℝ) / ((2 : ℝ) ^ (2 * mParam t * L)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← pow_mul, mul_one_div]
    _ ≤ ((2 : ℝ) ^ (hParam t * L)) / ((2 : ℝ) ^ (2 * mParam t * L)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hcard_le : indTuples.card ≤ (2 ^ hParam t) ^ L := by
          calc indTuples.card
              ≤ Fintype.card (Fin L → (B → F2)) := by
                simpa using Finset.card_filter_le Finset.univ
                  (fun v : Fin L → (B → F2) => LinearIndependent F2 v)
            _ = (2 ^ B.card) ^ L := by
                rw [Fintype.card_fun, Fintype.card_fun, ZMod.card 2,
                    Fintype.card_coe, Fintype.card_fin]
            _ ≤ (2 ^ hParam t) ^ L :=
                Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hB) L
        rw [← pow_mul] at hcard_le
        exact_mod_cast hcard_le
    _ = (1 / 2 : ℝ) ^ ((2 * mParam t - hParam t) * L) := by
        have hle : hParam t ≤ 2 * mParam t := by unfold hParam dParam mParam; omega
        have hexp : hParam t * L + (2 * mParam t - hParam t) * L = 2 * mParam t * L := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hle]
        rw [one_div, inv_pow, ← hexp, pow_add]
        have hp1 : (2 : ℝ) ^ (hParam t * L) ≠ 0 := by positivity
        field_simp

lemma outer_exp_lt {t : ℕ} (ht : 500 ≤ t) :
    dParam t * hParam t < (2 * mParam t - hParam t) * (tauParam t + 1) * JParam := by
  unfold hParam dParam mParam tauParam JParam
  have hsub : 2 * (60 * t) - (100 * t + 1217) = 20 * t - 1217 := by omega
  rw [hsub]
  have hge : 17 * t ≤ 20 * t - 1217 := by omega
  have hmul1 : (17 * t) * (3 * t + 1) * 1200 ≤ (20 * t - 1217) * (3 * t + 1) * 1200 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hge)
  nlinarith

lemma lt_one_of_le_two_pow_mul_half_pow {x : ℝ} {a b : ℕ}
    (hle : x ≤ (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) (hab : a < b) : x < 1 :=
  lt_of_le_of_lt hle (two_pow_mul_half_pow_lt_one hab)

/-- Per-h-set failure bound for Lemma 3.1. -/
lemma frac_bad_hset_outer {t : ℕ} [Fintype (Fm t)] (ht : 500 ≤ t)
    (Y : Finset (Fin (NParam t))) (hYcard : Y.card = hParam t) :
    frac (fun outer : OuterTable t => ∀ x ∈ Y,
      ¬ (IsGood outer x (suffixOf Y x) ∧
        dParam t + 17 ≤ (suffixOf Y x).card ∧ (suffixOf Y x).card ≤ hParam t)) ≤
    (1 / 2 : ℝ) ^ ((2 * mParam t - hParam t) * (tauParam t + 1) * JParam) := by
  have : Nonempty (Fm t) := ⟨0⟩
  let emb := Y.orderEmbOfFin hYcard
  have hJlt : JParam ≤ hParam t := by unfold JParam hParam dParam; omega
  let xOf : Fin JParam → Fin (NParam t) := fun i => emb ⟨i.1, Nat.lt_of_lt_of_le i.2 hJlt⟩
  have hx_inj : Function.Injective xOf := by
    intro i j hij
    have h1 := emb.injective hij
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hx_mem : ∀ i : Fin JParam, xOf i ∈ Y :=
    fun i => Finset.orderEmbOfFin_mem Y hYcard _
  have hsuf_card : ∀ i : Fin JParam, (suffixOf Y (xOf i)).card = hParam t - (i.1 + 1) := by
    intro i
    let idxSet : Finset (Fin (hParam t)) := Finset.univ.filter (fun j => i.1 < j.1)
    have hbij : (suffixOf Y (xOf i)).card = idxSet.card := by
      refine Finset.card_bij
        (fun z hz => (Y.orderIsoOfFin hYcard).symm ⟨z.1, (Finset.mem_filter.mp hz).2⟩) ?_ ?_ ?_
      · intro z hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hltz : xOf i < z.1 := z.2
        set j := (Y.orderIsoOfFin hYcard).symm ⟨z.1, (Finset.mem_filter.mp hz).2⟩
        have hjval : emb j = z.1 := by
          have := (Y.orderIsoOfFin hYcard).apply_symm_apply ⟨z.1, (Finset.mem_filter.mp hz).2⟩
          exact congrArg Subtype.val this
        rw [← hjval] at hltz
        exact (emb.lt_iff_lt.mp hltz)
      · intro z₁ hz₁ z₂ hz₂ heq
        have := (Y.orderIsoOfFin hYcard).symm.injective heq
        exact Subtype.ext (by simpa using congrArg Subtype.val this)
      · intro j hj
        have hltj : i.1 < j.1 := (Finset.mem_filter.mp hj).2
        have hlt_x : xOf i < emb j := emb.lt_iff_lt.mpr hltj
        refine ⟨⟨emb j, hlt_x⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.orderEmbOfFin_mem Y hYcard j⟩
        · exact (Y.orderIsoOfFin hYcard).symm_apply_apply j
    rw [hbij]
    have hidx : idxSet.card = hParam t - (i.1 + 1) := by
      have hbij2 : idxSet.card = (Finset.Ico (i.1 + 1) (hParam t)).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          have hltj : i.1 < j.1 := (Finset.mem_filter.mp hj).2
          exact Finset.mem_Ico.mpr ⟨by omega, j.2⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
          exact ⟨⟨k, hk2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
      rw [hbij2, Nat.card_Ico]
    exact hidx
  let Sx : Finset (Fin (NParam t)) := Finset.univ.image xOf
  let BadAt (x : Fin (NParam t)) (T : Suffix t x → Fm t × Fm t) : Prop :=
    tauParam t + 1 ≤
      Module.finrank F2 (LinearMap.ker (evalSumLM (fun z : suffixOf Y x => T z.1)))
  have hsub_fail : ∀ outer : OuterTable t,
      (∀ x ∈ Y, ¬ (IsGood outer x (suffixOf Y x) ∧
        dParam t + 17 ≤ (suffixOf Y x).card ∧ (suffixOf Y x).card ≤ hParam t)) →
      ∀ x ∈ Sx, BadAt x (outer x) := by
    intro outer hfail x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    have hsc := hsuf_card i
    have hlo : dParam t + 17 ≤ (suffixOf Y (xOf i)).card := by
      rw [hsc]; unfold hParam JParam at *; omega
    have hhi : (suffixOf Y (xOf i)).card ≤ hParam t := by
      rw [hsc]; omega
    have hng := hfail (xOf i) (hx_mem i)
    have hnotgood : ¬ IsGood outer (xOf i) (suffixOf Y (xOf i)) :=
      fun hg => hng ⟨hg, hlo, hhi⟩
    unfold IsGood WSub at hnotgood
    exact Nat.lt_of_not_ge hnotgood
  calc frac (fun outer : OuterTable t => ∀ x ∈ Y,
        ¬ (IsGood outer x (suffixOf Y x) ∧
          dParam t + 17 ≤ (suffixOf Y x).card ∧ (suffixOf Y x).card ≤ hParam t))
      ≤ frac (fun outer : OuterTable t => ∀ x ∈ Sx, BadAt x (outer x)) :=
        frac_mono hsub_fail
    _ = ∏ x ∈ Sx, frac (BadAt x) :=
        @frac_pi_all (Fin (NParam t)) _ (fun x => Suffix t x → Fm t × Fm t) _ _ Sx BadAt
    _ ≤ ∏ _x ∈ Sx, (1 / 2 : ℝ) ^ ((2 * mParam t - hParam t) * (tauParam t + 1)) := by
        refine prod_le_prod_nonneg Sx _ _ (fun x _ => frac_nonneg (BadAt x)) (fun x hx => ?_)
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact frac_bad_single_outer ht (xOf i) (suffixOf Y (xOf i)) (by rw [hsuf_card i]; omega)
    _ = (1 / 2 : ℝ) ^ ((2 * mParam t - hParam t) * (tauParam t + 1) * JParam) := by
        have hSx_card : Sx.card = JParam := by
          rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_const, hSx_card, ← pow_mul]

/-- Lemma 3.1: Existence of outer labels giving a good suffix of size in `[d + 17, h]` for every `h`-set. -/
lemma exists_good_outer {t : ℕ} [Fintype (Fm t)] (ht : 500 ≤ t) :
    ∃ outer : OuterTable t,
      ∀ Y : Finset (Fin (NParam t)), Y.card = hParam t →
        ∃ x ∈ Y, IsGood outer x (suffixOf Y x) ∧
          dParam t + 17 ≤ (suffixOf Y x).card ∧ (suffixOf Y x).card ≤ hParam t := by
  have : Nonempty (Fm t) := ⟨0⟩
  let hSets : Finset (Finset (Fin (NParam t))) :=
    Finset.powersetCard (hParam t) Finset.univ
  let BadOuter (outer : OuterTable t) : Prop :=
    ∃ Y ∈ hSets, ∀ x ∈ Y,
      ¬ (IsGood outer x (suffixOf Y x) ∧
        dParam t + 17 ≤ (suffixOf Y x).card ∧ (suffixOf Y x).card ≤ hParam t)
  suffices hlt : frac BadOuter < 1 by
    obtain ⟨outer, hgood⟩ := exists_not_of_frac_lt_one hlt
    refine ⟨outer, fun Y hY => ?_⟩
    have hYmem : Y ∈ hSets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hY⟩
    by_contra hnone
    exact hgood ⟨Y, hYmem, fun x hx h => hnone ⟨x, hx, h⟩⟩
  have hNpos : 0 < NParam t := by unfold NParam; positivity
  have : Nonempty (Fin (NParam t)) := ⟨⟨0, hNpos⟩⟩
  refine lt_one_of_le_two_pow_mul_half_pow ?_ (outer_exp_lt ht)
  calc frac BadOuter
      ≤ ∑ Y ∈ hSets, frac (fun outer : OuterTable t => ∀ x ∈ Y,
          ¬ (IsGood outer x (suffixOf Y x) ∧
            dParam t + 17 ≤ (suffixOf Y x).card ∧ (suffixOf Y x).card ≤ hParam t)) :=
        frac_exists_le hSets _
    _ ≤ ∑ _Y ∈ hSets, (1 / 2 : ℝ) ^ ((2 * mParam t - hParam t) * (tauParam t + 1) * JParam) :=
        Finset.sum_le_sum (fun Y hY => frac_bad_hset_outer ht Y (Finset.mem_powersetCard.mp hY).2)
    _ = (hSets.card : ℝ) * (1 / 2 : ℝ) ^ ((2 * mParam t - hParam t) * (tauParam t + 1) * JParam) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (dParam t * hParam t) *
          (1 / 2 : ℝ) ^ ((2 * mParam t - hParam t) * (tauParam t + 1) * JParam) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hle : hSets.card ≤ (NParam t) ^ (hParam t) := by
          have h0 := card_powersetCard_le_pow (α := Fin (NParam t)) (hParam t)
          rwa [Fintype.card_fin] at h0
        have hle2 : hSets.card ≤ 2 ^ (dParam t * hParam t) := by
          calc hSets.card
              ≤ (NParam t) ^ (hParam t) := hle
            _ = (2 ^ dParam t) ^ hParam t := rfl
            _ = 2 ^ (dParam t * hParam t) := (pow_mul 2 _ _).symm
        exact_mod_cast hle2

/-- Helper for Proposition 4.1 Case 1: a 5-dimensional subspace of `B → F2` contains a nonzero
vector of support at most `16 * |B| / 31`. -/
lemma exists_small_supp_of_finrank_five {B : Type*} [Fintype B]
    (E : Submodule F2 (B → F2)) (hEdim : Module.finrank F2 E = 5) :
    ∃ w : B → F2, w ∈ E ∧ w ≠ 0 ∧ 31 * (vecSupp w).card ≤ 16 * Fintype.card B := by
  have hEcard : Fintype.card E = 32 := by
    rw [card_eq_two_pow_finrank, hEdim]; norm_num
  let Enz : Finset E := Finset.univ.erase 0
  have hEnz_card : Enz.card = 31 := by simp [Enz, hEcard]
  have hcoord : ∀ z : B, (Enz.filter (fun w : E => w.1 z ≠ 0)).card ≤ 16 := by
    intro z
    let ev : E →ₗ[F2] F2 :=
      { toFun := fun w => w.1 z
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    by_cases hzero : ev = 0
    · have hempty : Enz.filter (fun w : E => w.1 z ≠ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _
        have : ev w = 0 := by rw [hzero]; rfl
        simpa [ev] using this
      rw [hempty]; simp
    · have hsurj : Function.Surjective ev := by
        have hne : ∃ w : E, ev w ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hzero; ext w; exact hall w
        rcases hne with ⟨w₀, hw₀⟩
        have hw₀1 : ev w₀ = 1 := (f2_eq_zero_or_one (ev w₀)).resolve_left hw₀
        intro y
        rcases f2_eq_zero_or_one y with rfl | rfl
        · exact ⟨0, map_zero ev⟩
        · exact ⟨w₀, hw₀1⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker ev
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hEdim] at hrk
      have hker_card : Fintype.card (LinearMap.ker ev) = 16 := by
        rw [card_eq_two_pow_finrank]
        have : Module.finrank F2 (LinearMap.ker ev) = 4 := by omega
        rw [this]; norm_num
      have hfilt_ker : (Finset.univ.filter (fun w : E => w.1 z = 0)).card = 16 := by
        rw [← hker_card]
        refine Finset.card_bij (fun w hw => (⟨w, (Finset.mem_filter.mp hw).2⟩ : LinearMap.ker ev))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨w, hw⟩ _ => ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
      have htot : (Finset.univ.filter (fun w : E => w.1 z = 0)).card +
          (Finset.univ.filter (fun w : E => w.1 z ≠ 0)).card = 32 := by
        have := card_filter_add_of_iff_not (Finset.univ : Finset E)
          (fun w : E => w.1 z = 0) (fun w : E => w.1 z ≠ 0) (fun _ _ => Iff.rfl)
        simpa [hEcard] using this
      have hsub_le : (Enz.filter (fun w : E => w.1 z ≠ 0)).card ≤
          (Finset.univ.filter (fun w : E => w.1 z ≠ 0)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      omega
  have hdouble : ∑ w ∈ Enz, (vecSupp w.1).card ≤ 16 * Fintype.card B := by
    have hswap : ∑ w ∈ Enz, (vecSupp w.1).card =
        ∑ z : B, (Enz.filter (fun w : E => w.1 z ≠ 0)).card := by
      simp only [vecSupp, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    calc ∑ z : B, (Enz.filter (fun w : E => w.1 z ≠ 0)).card
        ≤ ∑ _z : B, 16 := Finset.sum_le_sum (fun z _ => hcoord z)
      _ = 16 * Fintype.card B := by simp [mul_comm]
  by_contra hall
  push Not at hall
  have hge : ∑ w ∈ Enz, (16 * Fintype.card B + 1) ≤ ∑ w ∈ Enz, 31 * (vecSupp w.1).card := by
    refine Finset.sum_le_sum (fun w hw => ?_)
    have hw_ne : w.1 ≠ 0 := fun hz => (Finset.mem_erase.mp hw).1 (Subtype.ext hz)
    exact hall w.1 w.2 hw_ne
  rw [Finset.sum_const, smul_eq_mul, hEnz_card, ← Finset.mul_sum] at hge
  omega

/-- Helper: count of linearly independent triples in `K₀` whose union support contains `z`. -/
lemma card_triples_hit_coord_le {B : Type*} [Fintype B]
    (K₀ : Submodule F2 (B → F2)) (hK₀dim : Module.finrank F2 K₀ = 16) (z : B) :
    ((Finset.univ.filter (fun v : Fin 3 → K₀ => LinearIndependent F2 v)).filter
        (fun v : Fin 3 → K₀ => ∃ j : Fin 3, (v j).1 z ≠ 0)).card ≤
      (2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) -
      (2 ^ 15 - 1) * (2 ^ 15 - 2) * (2 ^ 15 - 4) := by
  have hK₀card : Nat.card K₀ = 2 ^ 16 := by
    rw [natCard_eq_two_pow_finrank, hK₀dim]
  have hTcard : (Finset.univ.filter (fun v : Fin 3 → K₀ => LinearIndependent F2 v)).card =
      (2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) := by
    rw [card_filter_eq_natCard]
    exact card_indep_triples hK₀card
  let ev : K₀ →ₗ[F2] F2 :=
    { toFun := fun w => w.1 z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  by_cases hzero : ev = 0
  · have hempty :
        (Finset.univ.filter (fun v : Fin 3 → K₀ => LinearIndependent F2 v)).filter
          (fun v : Fin 3 → K₀ => ∃ j : Fin 3, (v j).1 z ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _
      push Not
      intro j
      have : ev (v j) = 0 := by rw [hzero]; rfl
      exact this
    rw [hempty]; simp
  · have hsurj : Function.Surjective ev := by
      have hne : ∃ w : K₀, ev w ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hzero; ext w; exact hall w
      rcases hne with ⟨w₀, hw₀⟩
      have hw₀1 : ev w₀ = 1 := (f2_eq_zero_or_one (ev w₀)).resolve_left hw₀
      intro y
      rcases f2_eq_zero_or_one y with rfl | rfl
      · exact ⟨0, map_zero ev⟩
      · exact ⟨w₀, hw₀1⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hK₀dim] at hrk
    let evAll : (B → F2) →ₗ[F2] F2 :=
      { toFun := fun w => w z
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let Kz : Submodule F2 (B → F2) := K₀ ⊓ LinearMap.ker evAll
    have hKz_equiv : LinearMap.ker ev ≃ₗ[F2] Kz :=
      { toFun := fun w => ⟨w.1.1, w.1.2, w.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨⟨w.1, w.2.1⟩, w.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hKz_dim : Module.finrank F2 Kz = 15 := by
      rw [← hKz_equiv.finrank_eq]; omega
    have hKz_card : Nat.card Kz = 2 ^ 15 := by
      rw [natCard_eq_two_pow_finrank, hKz_dim]
    have hKT : (Finset.univ.filter (fun u : Fin 3 → Kz => LinearIndependent F2 u)).card =
        (2 ^ 15 - 1) * (2 ^ 15 - 2) * (2 ^ 15 - 4) := by
      rw [card_filter_eq_natCard]
      exact card_indep_triples hKz_card
    have hker_triples :
        ((Finset.univ.filter (fun v : Fin 3 → K₀ => LinearIndependent F2 v)).filter
          (fun v : Fin 3 → K₀ => ∀ j : Fin 3, (v j).1 z = 0)).card =
        (Finset.univ.filter (fun u : Fin 3 → Kz => LinearIndependent F2 u)).card := by
      refine Finset.card_bij
        (fun v hv => fun j : Fin 3 =>
          (⟨(v j).1, (v j).2, (Finset.mem_filter.mp hv).2 j⟩ : Kz))
        ?_ ?_ ?_
      · intro v hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hli : LinearIndependent F2 v :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        have hli' : LinearIndependent F2 (fun j : Fin 3 => (v j).1) :=
          hli.map' K₀.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
        exact LinearIndependent.of_comp Kz.subtype hli'
      · intro v₁ _ v₂ _ heq
        funext j
        exact Subtype.ext (congrArg (fun x : Kz => x.1) (congr_fun heq j))
      · intro u hu
        have hli : LinearIndependent F2 u := (Finset.mem_filter.mp hu).2
        have hli' : LinearIndependent F2 (fun j : Fin 3 => (u j).1) :=
          hli.map' Kz.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
        refine ⟨fun j => ⟨(u j).1, (u j).2.1⟩, ?_, funext (fun _ => rfl)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          fun j => (u j).2.2⟩
        exact LinearIndependent.of_comp K₀.subtype hli'
    have hsplit := card_filter_add_of_iff_not
      (Finset.univ.filter (fun v : Fin 3 → K₀ => LinearIndependent F2 v))
      (fun v : Fin 3 → K₀ => ∃ j : Fin 3, (v j).1 z ≠ 0)
      (fun v : Fin 3 → K₀ => ∀ j : Fin 3, (v j).1 z = 0)
      (fun _ _ => by simp)
    rw [hker_triples, hKT, hTcard] at hsplit
    omega

/-- Helper for Proposition 4.1 Case 2: a 16-dimensional subspace `K₀` with `dim(K₀ ⊓ K_bad) ≤ 4`
contains a linearly independent triple not lying inside `K_bad` with small union support. -/
lemma exists_small_triple_of_finrank_sixteen {B : Type*} [Fintype B]
    (K₀ K_bad : Submodule F2 (B → F2))
    (hK₀dim : Module.finrank F2 K₀ = 16)
    (hbad : Module.finrank F2 (K₀ ⊓ K_bad : Submodule F2 (B → F2)) ≤ 4) :
    ∃ v : Fin 3 → (B → F2), LinearIndependent F2 v ∧
      (∀ j, v j ∈ K₀) ∧
      (∃ j, v j ∉ K_bad) ∧
      ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) - 16 ^ 3) *
        (Finset.univ.filter (fun z : B => ∃ j : Fin 3, v j z ≠ 0)).card ≤
      Fintype.card B *
        ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) -
          (2 ^ 15 - 1) * (2 ^ 15 - 2) * (2 ^ 15 - 4)) := by
  have hK₀card : Nat.card K₀ = 2 ^ 16 := by
    rw [natCard_eq_two_pow_finrank, hK₀dim]
  let Triples : Finset (Fin 3 → K₀) :=
    Finset.univ.filter (fun v : Fin 3 → K₀ => LinearIndependent F2 v)
  have hTcard : Triples.card = (2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) := by
    rw [card_filter_eq_natCard]
    exact card_indep_triples hK₀card
  let GoodT : Finset (Fin 3 → K₀) :=
    Triples.filter (fun v => ∃ j : Fin 3, (v j).1 ∉ K_bad)
  have hBad_card : (Triples.filter (fun v => ¬ ∃ j : Fin 3, (v j).1 ∉ K_bad)).card ≤ 16 ^ 3 := by
    let subK : Submodule F2 (B → F2) := K₀ ⊓ K_bad
    have hsubK_card : Fintype.card subK ≤ 16 := by
      rw [card_eq_two_pow_finrank]
      exact (Nat.pow_le_pow_right (by norm_num : 0 < 2) hbad).trans (by norm_num)
    have hle : (Triples.filter (fun v => ¬ ∃ j : Fin 3, (v j).1 ∉ K_bad)).card ≤
        Fintype.card (Fin 3 → subK) := by
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn
        (fun v => fun j : Fin 3 =>
          if h : (v j).1 ∈ subK then (⟨(v j).1, h⟩ : subK) else 0)
        (fun _ _ => Finset.mem_univ _) ?_
      intro v₁ hv₁ v₂ hv₂ heq
      have hv1 : ∀ j, (v₁ j).1 ∈ subK := by
        intro j
        have hnot := (Finset.mem_filter.mp hv₁).2
        push Not at hnot
        exact ⟨(v₁ j).2, hnot j⟩
      have hv2 : ∀ j, (v₂ j).1 ∈ subK := by
        intro j
        have hnot := (Finset.mem_filter.mp hv₂).2
        push Not at hnot
        exact ⟨(v₂ j).2, hnot j⟩
      funext j
      apply Subtype.ext
      have hj := congr_fun heq j
      simp only [hv1 j, hv2 j, ↓reduceDIte] at hj
      exact by simpa using congrArg Subtype.val hj
    calc (Triples.filter (fun v => ¬ ∃ j : Fin 3, (v j).1 ∉ K_bad)).card
        ≤ Fintype.card (Fin 3 → subK) := hle
      _ = (Fintype.card subK) ^ 3 := by rw [Fintype.card_fun, Fintype.card_fin]
      _ ≤ 16 ^ 3 := Nat.pow_le_pow_left hsubK_card 3
  have hGood_ge : (2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) - 16 ^ 3 ≤ GoodT.card := by
    have hsplit := card_filter_add_of_iff_not Triples
      (fun v : Fin 3 → K₀ => ∃ j : Fin 3, (v j).1 ∉ K_bad)
      (fun v : Fin 3 → K₀ => ¬ ∃ j : Fin 3, (v j).1 ∉ K_bad)
      (fun _ _ => Iff.rfl)
    rw [hTcard] at hsplit
    change _ ≤ (Triples.filter _).card
    omega
  have hdouble :
      ∑ v ∈ GoodT, (Finset.univ.filter (fun z : B => ∃ j : Fin 3, (v j).1 z ≠ 0)).card ≤
        Fintype.card B * ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) -
          (2 ^ 15 - 1) * (2 ^ 15 - 2) * (2 ^ 15 - 4)) := by
    have hswap : ∑ v ∈ GoodT, (Finset.univ.filter (fun z : B => ∃ j : Fin 3, (v j).1 z ≠ 0)).card =
        ∑ z : B, (GoodT.filter (fun v : Fin 3 → K₀ => ∃ j : Fin 3, (v j).1 z ≠ 0)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    calc ∑ z : B, (GoodT.filter (fun v : Fin 3 → K₀ => ∃ j : Fin 3, (v j).1 z ≠ 0)).card
        ≤ ∑ z : B, (Triples.filter (fun v : Fin 3 → K₀ => ∃ j : Fin 3, (v j).1 z ≠ 0)).card :=
          Finset.sum_le_sum (fun z _ =>
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
      _ ≤ ∑ _z : B, ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) -
            (2 ^ 15 - 1) * (2 ^ 15 - 2) * (2 ^ 15 - 4)) :=
          Finset.sum_le_sum (fun z _ => card_triples_hit_coord_le K₀ hK₀dim z)
      _ = Fintype.card B * ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) -
            (2 ^ 15 - 1) * (2 ^ 15 - 2) * (2 ^ 15 - 4)) := by simp
  have hGood_pos : 0 < GoodT.card := by omega
  have hex : ∃ v ∈ GoodT,
      GoodT.card * (Finset.univ.filter (fun z : B => ∃ j : Fin 3, (v j).1 z ≠ 0)).card ≤
        Fintype.card B * ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) -
          (2 ^ 15 - 1) * (2 ^ 15 - 2) * (2 ^ 15 - 4)) := by
    by_contra hall
    push Not at hall
    have hgt : GoodT.card * (Fintype.card B * ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) -
          (2 ^ 15 - 1) * (2 ^ 15 - 2) * (2 ^ 15 - 4))) <
        GoodT.card * ∑ v ∈ GoodT,
          (Finset.univ.filter (fun z : B => ∃ j : Fin 3, (v j).1 z ≠ 0)).card := by
      have hne : GoodT.Nonempty := Finset.card_pos.mp hGood_pos
      calc GoodT.card * (Fintype.card B * ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) -
              (2 ^ 15 - 1) * (2 ^ 15 - 2) * (2 ^ 15 - 4)))
          = ∑ _v ∈ GoodT, (Fintype.card B * ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) -
              (2 ^ 15 - 1) * (2 ^ 15 - 2) * (2 ^ 15 - 4))) := by simp
        _ < ∑ v ∈ GoodT, GoodT.card *
              (Finset.univ.filter (fun z : B => ∃ j : Fin 3, (v j).1 z ≠ 0)).card :=
            Finset.sum_lt_sum_of_nonempty hne (fun v hv => hall v hv)
        _ = GoodT.card * ∑ v ∈ GoodT,
              (Finset.univ.filter (fun z : B => ∃ j : Fin 3, (v j).1 z ≠ 0)).card := by
            rw [← Finset.mul_sum]
    have hle := Nat.mul_le_mul_left GoodT.card hdouble
    omega
  rcases hex with ⟨v, hvGood, hbound⟩
  have hvT : v ∈ Triples := (Finset.mem_filter.mp hvGood).1
  have hli : LinearIndependent F2 (fun j : Fin 3 => (v j).1) :=
    ((Finset.mem_filter.mp hvT).2).map' K₀.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨fun j => (v j).1, hli, fun j => (v j).2, (Finset.mem_filter.mp hvGood).2, ?_⟩
  exact (Nat.mul_le_mul_right _ hGood_ge).trans hbound

/-- Proposition 4.1: Deterministic linear-algebra dichotomy for a missed color `(a, b)`. -/
lemma prop_4_1 {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)] (ht : 500 ≤ t)
    (outer : OuterTable t) (inner : InnerTable t) (x : Fin (NParam t))
    (Y' : Finset (Suffix t x)) (hlo : dParam t + 17 ≤ Y'.card) (hhi : Y'.card ≤ hParam t)
    (a : Fm t) (b : Fr t) :
    (∃ w : Y' → F2, w ≠ 0 ∧ Even (vecSupp w).card ∧
      evalV outer x Y' w ≠ 0 ∧ evalU outer x Y' w / evalV outer x Y' w = a ∧
      evalVa inner x a Y' w ≠ 0 ∧ evalUa inner x a Y' w / evalVa inner x a Y' w = b) ∨
    (∃ w : Y' → F2, w ≠ 0 ∧ Even (vecSupp w).card ∧ (vecSupp w).card ≤ 55 * t ∧
      evalU outer x Y' w + a * evalV outer x Y' w = 0 ∧
      evalUa inner x a Y' w = 0 ∧ evalVa inner x a Y' w = 0) ∨
    (∃ v : Fin 3 → (Y' → F2), LinearIndependent F2 v ∧
      (∀ j, v j ∈ WSub outer x Y') ∧
      (Finset.univ.filter (fun z : Y' => ∃ j : Fin 3, v j z ≠ 0)).card ≤ 90 * t ∧
      (∀ j, evalUa inner x a Y' (v j) + b * evalVa inner x a Y' (v j) = 0) ∧
      (∃ j, evalVa inner x a Y' (v j) ≠ 0)) := by
  let LM_par : (Y' → F2) →ₗ[F2] F2 :=
    { toFun := fun w => ∑ z : Y', w z
      map_add' := fun w₁ w₂ => by simp [Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [Finset.mul_sum] }
  let LM_out : (Y' → F2) →ₗ[F2] Fm t :=
    evalSumLM (fun z : Y' => (outer x z.1).1 + a * (outer x z.1).2)
  let LM_in : (Y' → F2) →ₗ[F2] Fr t :=
    evalSumLM (fun z : Y' => (inner x a z.1).1 + b * (inner x a z.1).2)
  have hLM_out : ∀ w : Y' → F2, LM_out w = evalU outer x Y' w + a * evalV outer x Y' w := by
    intro w
    change ∑ z : Y', w z • ((outer x z.1).1 + a * (outer x z.1).2) =
      (∑ z : Y', w z • (outer x z.1).1) + a * (∑ z : Y', w z • (outer x z.1).2)
    simp_rw [smul_add]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rcases f2_eq_zero_or_one (w z) with hw | hw <;> simp [hw]
  have hLM_in : ∀ w : Y' → F2, LM_in w = evalUa inner x a Y' w + b * evalVa inner x a Y' w := by
    intro w
    change ∑ z : Y', w z • ((inner x a z.1).1 + b * (inner x a z.1).2) =
      (∑ z : Y', w z • (inner x a z.1).1) + b * (∑ z : Y', w z • (inner x a z.1).2)
    simp_rw [smul_add]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rcases f2_eq_zero_or_one (w z) with hw | hw <;> simp [hw]
  let LM_all : (Y' → F2) →ₗ[F2] (F2 × Fm t × Fr t) :=
    LM_par.prod (LM_out.prod LM_in)
  let K : Submodule F2 (Y' → F2) := LinearMap.ker LM_all
  have hK_mem : ∀ w, w ∈ K ↔ Even (vecSupp w).card ∧
      evalU outer x Y' w + a * evalV outer x Y' w = 0 ∧
      evalUa inner x a Y' w + b * evalVa inner x a Y' w = 0 := by
    intro w
    change (LM_par w, (LM_out w, LM_in w)) = (0, (0, 0)) ↔ _
    rw [Prod.ext_iff, Prod.ext_iff, hLM_out, hLM_in]
    have hpar : LM_par w = 0 ↔ Even (vecSupp w).card := sum_eq_zero_iff_even_supp w
    rw [hpar]
  have hK_dim : 16 ≤ Module.finrank F2 K := by
    have hrk := LinearMap.finrank_range_add_finrank_ker LM_all
    have hdom : Module.finrank F2 (Y' → F2) = Y'.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    have hcod : Module.finrank F2 (F2 × Fm t × Fr t) = dParam t + 1 := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
          finrank_Fm (by omega), finrank_Fr (by omega)]
      unfold dParam mParam rParam
      omega
    have hrange_le : Module.finrank F2 (LinearMap.range LM_all) ≤ dParam t + 1 :=
      (Submodule.finrank_le _).trans hcod.le
    rw [hdom] at hrk
    change 16 ≤ Module.finrank F2 (LinearMap.ker LM_all)
    omega
  let K_V : Submodule F2 (Y' → F2) := LinearMap.ker (evalSumLM (fun z : Y' => (outer x z.1).2))
  let K_Va : Submodule F2 (Y' → F2) := LinearMap.ker (evalSumLM (fun z : Y' => (inner x a z.1).2))
  by_cases hhit : ∃ w ∈ K, evalV outer x Y' w ≠ 0 ∧ evalVa inner x a Y' w ≠ 0
  · left
    rcases hhit with ⟨w, hwK, hV, hVa⟩
    rcases (hK_mem w).mp hwK with ⟨heven, hout, hin⟩
    have hw_ne : w ≠ 0 := by
      intro hz; subst hz; apply hV; simp [evalV, evalSum]
    refine ⟨w, hw_ne, heven, hV, (char2_ratio_iff _ _ _ hV).mp hout,
      hVa, (char2_ratio_iff _ _ _ hVa).mp hin⟩
  · right
    push Not at hhit
    have hunion : ∀ w ∈ K, w ∈ K_V ∨ w ∈ K_Va := by
      intro w hwK
      by_cases hV : evalV outer x Y' w = 0
      · left; exact hV
      · right; exact hhit w hwK hV
    have hor := not_union_two_subspaces K K_V K_Va hunion
    by_cases h5 : 5 ≤ Module.finrank F2 (K ⊓ K_Va : Submodule F2 (Y' → F2))
    · left
      obtain ⟨E, hEle, hEdim⟩ := exists_submodule_finrank_eq (K ⊓ K_Va) h5
      obtain ⟨w, hwE, hw_ne, hbound⟩ := exists_small_supp_of_finrank_five E hEdim
      rw [Fintype.card_coe] at hbound
      have hsupp : (vecSupp w).card ≤ 55 * t := by
        have h16 : 16 * Y'.card ≤ 16 * hParam t := Nat.mul_le_mul_left 16 hhi
        have hcmp : 16 * hParam t < 31 * (55 * t + 1) := by unfold hParam dParam; omega
        omega
      have hwKKVa : w ∈ K ⊓ K_Va := hEle hwE
      rcases (hK_mem w).mp hwKKVa.1 with ⟨heven, hout, hin⟩
      have hVa0 : evalVa inner x a Y' w = 0 := hwKKVa.2
      have hUa0 : evalUa inner x a Y' w = 0 := by
        rw [hVa0, mul_zero, add_zero] at hin; exact hin
      exact ⟨w, hw_ne, heven, hsupp, hout, hUa0, hVa0⟩
    · right
      have h4 : Module.finrank F2 (K ⊓ K_Va : Submodule F2 (Y' → F2)) ≤ 4 := by omega
      have hKleV : ∀ w ∈ K, w ∈ K_V := by
        rcases hor with hV | hVa
        · exact hV
        · exfalso
          have hinf : K ⊓ K_Va = K := inf_eq_left.mpr hVa
          rw [hinf] at h4
          omega
      obtain ⟨K₀, hK₀le, hK₀dim⟩ := exists_submodule_finrank_eq K hK_dim
      have hbad0 : Module.finrank F2 (K₀ ⊓ K_Va : Submodule F2 (Y' → F2)) ≤ 4 :=
        (Submodule.finrank_mono (inf_le_inf_right K_Va hK₀le)).trans h4
      obtain ⟨v, hli, hvK₀, hvVa, hbound⟩ :=
        exists_small_triple_of_finrank_sixteen K₀ K_Va hK₀dim hbad0
      rw [Fintype.card_coe] at hbound
      have hsupp : (Finset.univ.filter (fun z : Y' => ∃ j : Fin 3, v j z ≠ 0)).card ≤ 90 * t := by
        have hM : ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) -
              (2 ^ 15 - 1) * (2 ^ 15 - 2) * (2 ^ 15 - 4)) * hParam t <
            ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) - 16 ^ 3) * (90 * t + 1) := by
          unfold hParam dParam; omega
        have h1 : Y'.card * ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) -
              (2 ^ 15 - 1) * (2 ^ 15 - 2) * (2 ^ 15 - 4)) ≤
            ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) -
              (2 ^ 15 - 1) * (2 ^ 15 - 2) * (2 ^ 15 - 4)) * hParam t := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ hhi
        by_contra hgt
        push Not at hgt
        have h2 : ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) - 16 ^ 3) * (90 * t + 1) ≤
            ((2 ^ 16 - 1) * (2 ^ 16 - 2) * (2 ^ 16 - 4) - 16 ^ 3) *
              (Finset.univ.filter (fun z : Y' => ∃ j : Fin 3, v j z ≠ 0)).card :=
          Nat.mul_le_mul_left _ hgt
        omega
      refine ⟨v, hli, ?_, hsupp, ?_, hvVa⟩
      · intro j
        have hvK : v j ∈ K := hK₀le (hvK₀ j)
        have hvV : evalV outer x Y' (v j) = 0 := hKleV (v j) hvK
        have hvout : evalU outer x Y' (v j) + a * evalV outer x Y' (v j) = 0 :=
          ((hK_mem (v j)).mp hvK).2.1
        have hvU : evalU outer x Y' (v j) = 0 := by rw [hvV, mul_zero, add_zero] at hvout; exact hvout
        exact (mem_WSub_iff outer x Y' (v j)).mpr ⟨hvU, hvV⟩
      · intro j
        exact ((hK_mem (v j)).mp (hK₀le (hvK₀ j))).2.2

/-! ## Section 5: Sparse Candidate Lists and Existence of Good Inner Labels (Proposition 5.2) -/

def L1Cap (t : ℕ) : ℕ := 75 * t + 1

def evalU_at {t : ℕ} (x : Fin (NParam t)) (T : Suffix t x → Fr t × Fr t)
    (B : Finset (Suffix t x)) (w : B → F2) : Fr t :=
  evalSum (fun z : B => (T z.1).1) w

def evalV_at {t : ℕ} (x : Fin (NParam t)) (T : Suffix t x → Fr t × Fr t)
    (B : Finset (Suffix t x)) (w : B → F2) : Fr t :=
  evalSum (fun z : B => (T z.1).2) w

def GroupInL1_at {t : ℕ} (outer : OuterTable t) (x : Fin (NParam t))
    (B : Finset (Suffix t x)) (a : Fm t) (T : Suffix t x → Fr t × Fr t) : Prop :=
  IsGood outer x B ∧ B.card ≤ L1Cap t ∧
    ∃ w : B → F2, w ≠ 0 ∧
      evalU outer x B w + a * evalV outer x B w = 0 ∧
      evalU_at x T B w = 0 ∧ evalV_at x T B w = 0

def InL2_at {t : ℕ} (outer : OuterTable t) (x : Fin (NParam t))
    (B : Finset (Suffix t x)) (T : Suffix t x → Fr t × Fr t) (b : Fr t) : Prop :=
  IsGood outer x B ∧ B.card ≤ hParam t ∧
    ∃ v : Fin 3 → (B → F2), LinearIndependent F2 v ∧
      (∀ j, v j ∈ WSub outer x B) ∧
      (∀ j, evalU_at x T B (v j) + b * evalV_at x T B (v j) = 0) ∧
      (∃ j, evalV_at x T B (v j) ≠ 0)

def GroupInL2_at {t : ℕ} (outer : OuterTable t) (x : Fin (NParam t))
    (B : Finset (Suffix t x)) (T : Suffix t x → Fr t × Fr t) : Prop :=
  ∃ b : Fr t, InL2_at outer x B T b

def L1Set {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)]
    (outer : OuterTable t) (inner : InnerTable t)
    (x : Fin (NParam t)) (B : Finset (Suffix t x)) : Finset (Color t) :=
  Finset.univ.filter (fun c : Color t => GroupInL1_at outer x B c.1 (inner x c.1))

def L2Set {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)]
    (outer : OuterTable t) (inner : InnerTable t)
    (x : Fin (NParam t)) (B : Finset (Suffix t x)) : Finset (Color t) :=
  Finset.univ.filter (fun c : Color t => InL2_at outer x B (inner x c.1) c.2)

/-- Helper: `frac` of a single nonzero vector hitting `0` in `Fr t × Fr t` is `(1/2)^(2*r)`. -/
lemma frac_eval_zero_Fr2 {t : ℕ} [Fintype (Fr t)] (ht : 1 ≤ t)
    {B : Type*} [Fintype B] (w : B → F2) (hw : w ≠ 0) :
    frac (fun T : B → Fr t × Fr t =>
      evalSum (fun z => (T z).1) w = 0 ∧ evalSum (fun z => (T z).2) w = 0) =
      (1 / 2 : ℝ) ^ (2 * rParam t) := by
  have hiff : ∀ T : B → Fr t × Fr t,
      (evalSum (fun z => (T z).1) w = 0 ∧ evalSum (fun z => (T z).2) w = 0) ↔
      (∀ _ : Fin 1, evalSum T w = (0 : Fr t × Fr t)) := by
    intro T
    simp only [forall_const]
    have h1 : (evalSum T w).1 = evalSum (fun z => (T z).1) w := by
      simp only [evalSum, Prod.fst_sum, Prod.smul_fst]
    have h2 : (evalSum T w).2 = evalSum (fun z => (T z).2) w := by
      simp only [evalSum, Prod.snd_sum, Prod.smul_snd]
    rw [Prod.ext_iff, h1, h2]
    rfl
  have hli : LinearIndependent F2 (fun _ : Fin 1 => w) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    rcases f2_eq_zero_or_one (g 0) with h0 | h0
    · fin_cases i; exact h0
    · simp [h0] at hg; exact absurd hg hw
  have heq : frac (fun T : B → Fr t × Fr t =>
        evalSum (fun z => (T z).1) w = 0 ∧ evalSum (fun z => (T z).2) w = 0) =
      frac (fun T : B → Fr t × Fr t => ∀ j : Fin 1, evalSum T ((fun _ : Fin 1 => w) j) = (0, 0)) := by
    congr 1; ext T; exact hiff T
  rw [heq, frac_evalTuple_eq (fun _ : Fin 1 => w) hli (fun _ => (0, 0))]
  rw [Fintype.card_prod, card_Fr ht, pow_one, ← pow_add, ← two_mul]
  rw [one_div, one_div, inv_pow]
  push_cast
  rfl

/-- Lemma 5.1 (L1 part): sum over groups `a` of `Pr[a ∈ G1]` is at most `(1/2)^(4*t)`. -/
lemma lemma_5_1_L1 {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)] (ht : 500 ≤ t)
    (outer : OuterTable t) (x : Fin (NParam t)) (B : Finset (Suffix t x)) :
    ∑ a : Fm t, frac (GroupInL1_at outer x B a) ≤ (1 / 2 : ℝ) ^ (4 * t) := by
  have : Nonempty (Fr t) := ⟨0⟩
  by_cases hcond : IsGood outer x B ∧ B.card ≤ L1Cap t
  · rcases hcond with ⟨hgood, hB⟩
    let Sa (a : Fm t) : Finset (B → F2) :=
      Finset.univ.filter (fun w : B → F2 => w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0)
    have hper : ∀ a : Fm t,
        frac (GroupInL1_at outer x B a) ≤ ((Sa a).card : ℝ) * (1 / 2 : ℝ) ^ (2 * rParam t) := by
      intro a
      have hsub : ∀ T : Suffix t x → Fr t × Fr t,
          GroupInL1_at outer x B a T →
          ∃ w ∈ Sa a, evalSum (fun z : B => (T z.1).1) w = 0 ∧
            evalSum (fun z : B => (T z.1).2) w = 0 := by
        rintro T ⟨_, _, w, hw, hout, hu, hv⟩
        exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hout⟩, hu, hv⟩
      calc frac (GroupInL1_at outer x B a)
          ≤ frac (fun T : Suffix t x → Fr t × Fr t =>
              ∃ w ∈ Sa a, evalSum (fun z : B => (T z.1).1) w = 0 ∧
                evalSum (fun z : B => (T z.1).2) w = 0) := frac_mono hsub
        _ = frac (fun T : B → Fr t × Fr t =>
              ∃ w ∈ Sa a, evalSum (fun z : B => (T z).1) w = 0 ∧
                evalSum (fun z : B => (T z).2) w = 0) :=
            frac_restrict_eq B (fun T : B → Fr t × Fr t =>
              ∃ w ∈ Sa a, evalSum (fun z : B => (T z).1) w = 0 ∧
                evalSum (fun z : B => (T z).2) w = 0)
        _ ≤ ∑ w ∈ Sa a, frac (fun T : B → Fr t × Fr t =>
              evalSum (fun z : B => (T z).1) w = 0 ∧
                evalSum (fun z : B => (T z).2) w = 0) :=
            frac_exists_le (Sa a) _
        _ = ∑ _w ∈ Sa a, (1 / 2 : ℝ) ^ (2 * rParam t) := by
            refine Finset.sum_congr rfl (fun w hw => ?_)
            exact frac_eval_zero_Fr2 (by omega) w (Finset.mem_filter.mp hw).2.1
        _ = ((Sa a).card : ℝ) * (1 / 2 : ℝ) ^ (2 * rParam t) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcount : ∑ a : Fm t, (Sa a).card ≤ 2 ^ (75 * t + 1) + 2 ^ (mParam t + tauParam t) := by
      have hswap : ∑ a : Fm t, (Sa a).card =
          ∑ w : B → F2,
            (Finset.univ.filter (fun a : Fm t =>
              w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0)).card := by
        simp only [Sa, Finset.card_filter]
        rw [Finset.sum_comm]
      rw [hswap]
      let Wnz : Finset (B → F2) := Finset.univ.filter (fun w => evalV outer x B w ≠ 0)
      let Wz : Finset (B → F2) := Finset.univ.filter (fun w => evalV outer x B w = 0)
      have hsplit : ∑ w : B → F2,
            (Finset.univ.filter (fun a : Fm t =>
              w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0)).card =
          (∑ w ∈ Wnz,
            (Finset.univ.filter (fun a : Fm t =>
              w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0)).card) +
          (∑ w ∈ Wz,
            (Finset.univ.filter (fun a : Fm t =>
              w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0)).card) := by
        rw [← Finset.sum_union]
        · congr 1
          ext w
          simp only [Finset.mem_univ, Finset.mem_union, Wnz, Wz, Finset.mem_filter, true_and]
          tauto
        · rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
      rw [hsplit]
      have h1 : ∑ w ∈ Wnz,
            (Finset.univ.filter (fun a : Fm t =>
              w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0)).card ≤
          2 ^ (75 * t + 1) := by
        calc ∑ w ∈ Wnz,
              (Finset.univ.filter (fun a : Fm t =>
                w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0)).card
            ≤ ∑ _w ∈ Wnz, 1 := by
              refine Finset.sum_le_sum (fun w hw => ?_)
              have hV : evalV outer x B w ≠ 0 := (Finset.mem_filter.mp hw).2
              have hsub1 : Finset.univ.filter (fun a : Fm t =>
                    w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0) ⊆
                  {evalU outer x B w / evalV outer x B w} := by
                intro a ha
                rw [Finset.mem_singleton]
                exact ((char2_ratio_iff _ _ _ hV).mp (Finset.mem_filter.mp ha).2.2).symm
              exact (Finset.card_le_card hsub1).trans (by simp)
          _ = Wnz.card := by simp
          _ ≤ Fintype.card (B → F2) := Finset.card_filter_le _ _
          _ = 2 ^ B.card := by rw [Fintype.card_fun, ZMod.card 2, Fintype.card_coe]
          _ ≤ 2 ^ (75 * t + 1) := Nat.pow_le_pow_right (by norm_num) hB
      have h2 : ∑ w ∈ Wz,
            (Finset.univ.filter (fun a : Fm t =>
              w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0)).card ≤
          2 ^ (mParam t + tauParam t) := by
        let Wf : Finset (B → F2) := Finset.univ.filter (fun w => w ∈ WSub outer x B)
        have hsum_le : ∑ w ∈ Wz,
              (Finset.univ.filter (fun a : Fm t =>
                w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0)).card ≤
            ∑ _w ∈ Wf, Fintype.card (Fm t) := by
          have hsub_sum : ∑ w ∈ Wz,
                (Finset.univ.filter (fun a : Fm t =>
                  w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0)).card =
              ∑ w ∈ Wz.filter (fun w => w ∈ WSub outer x B),
                (Finset.univ.filter (fun a : Fm t =>
                  w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0)).card := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro w hw hwnot
            have hV0 : evalV outer x B w = 0 := (Finset.mem_filter.mp hw).2
            have hnotW : w ∉ WSub outer x B := by simpa [hw] using hwnot
            have hU_ne : evalU outer x B w ≠ 0 := by
              intro hU0
              exact hnotW ((mem_WSub_iff outer x B w).mpr ⟨hU0, hV0⟩)
            have hempty : Finset.univ.filter (fun a : Fm t =>
                w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro a _ ⟨_, heq⟩
              rw [hV0, mul_zero, add_zero] at heq
              exact hU_ne heq
            rw [hempty]; simp
          rw [hsub_sum]
          calc ∑ w ∈ Wz.filter (fun w => w ∈ WSub outer x B),
                (Finset.univ.filter (fun a : Fm t =>
                  w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0)).card
              ≤ ∑ _w ∈ Wz.filter (fun w => w ∈ WSub outer x B), Fintype.card (Fm t) :=
                Finset.sum_le_sum (fun _ _ => Finset.card_filter_le _ _)
            _ ≤ ∑ _w ∈ Wf, Fintype.card (Fm t) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro w hw
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
                · intro _ _ _; exact Nat.zero_le _
        have hWf_card : Wf.card = Fintype.card (WSub outer x B) := (Fintype.card_subtype _).symm
        calc ∑ w ∈ Wz,
              (Finset.univ.filter (fun a : Fm t =>
                w ≠ 0 ∧ evalU outer x B w + a * evalV outer x B w = 0)).card
            ≤ ∑ _w ∈ Wf, Fintype.card (Fm t) := hsum_le
          _ = Wf.card * Fintype.card (Fm t) := by simp
          _ = 2 ^ Module.finrank F2 (WSub outer x B) * 2 ^ mParam t := by
              rw [hWf_card, card_eq_two_pow_finrank, card_Fm (by omega)]
          _ ≤ 2 ^ tauParam t * 2 ^ mParam t :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hgood)
          _ = 2 ^ (mParam t + tauParam t) := by rw [mul_comm, ← pow_add]
      exact Nat.add_le_add h1 h2
    have hcount2 : ∑ a : Fm t, (Sa a).card ≤ 2 ^ (75 * t + 2) := by
      have hle : mParam t + tauParam t ≤ 75 * t + 1 := by unfold mParam tauParam; omega
      have hpow : 2 ^ (mParam t + tauParam t) ≤ 2 ^ (75 * t + 1) :=
        Nat.pow_le_pow_right (by norm_num) hle
      have h2 : 2 ^ (75 * t + 1) + 2 ^ (75 * t + 1) = 2 ^ (75 * t + 2) := by
        rw [← two_mul, ← pow_succ']
      omega
    calc ∑ a : Fm t, frac (GroupInL1_at outer x B a)
        ≤ ∑ a : Fm t, ((Sa a).card : ℝ) * (1 / 2 : ℝ) ^ (2 * rParam t) :=
          Finset.sum_le_sum (fun a _ => hper a)
      _ = ((∑ a : Fm t, (Sa a).card : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * rParam t) := by
          rw [← Finset.sum_mul, Nat.cast_sum]
      _ ≤ (2 : ℝ) ^ (75 * t + 2) * (1 / 2 : ℝ) ^ (2 * rParam t) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcount2
      _ = (1 / 2 : ℝ) ^ (2 * rParam t - (75 * t + 2)) :=
          two_pow_mul_half_pow_eq (by unfold rParam; omega)
      _ ≤ (1 / 2 : ℝ) ^ (4 * t) := by
          apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
          unfold rParam; omega
  · have hzero : ∀ a : Fm t, frac (GroupInL1_at outer x B a) = 0 := by
      intro a
      rw [frac_eq_filter]
      have hempty : Finset.univ.filter (GroupInL1_at outer x B a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro T _ hT
        exact hcond ⟨hT.1, hT.2.1⟩
      rw [hempty]; simp
    simp_rw [hzero]
    simp only [Finset.sum_const_zero]
    positivity

/-- Helper: for a fixed linearly independent triple `v` and `b : Fr t`, the fraction of
`T : B → Fr t × Fr t` satisfying `U(v_j) + b * V(v_j) = 0` for all `j` is at most `(1/2)^(3*r)`. -/
lemma frac_triple_L2_le {t : ℕ} [Fintype (Fr t)] (ht : 1 ≤ t)
    {B : Type*} [Fintype B] (v : Fin 3 → (B → F2)) (hli : LinearIndependent F2 v) (b : Fr t) :
    frac (fun T : B → Fr t × Fr t =>
      ∀ j : Fin 3, evalSum (fun z => (T z).1) (v j) + b * evalSum (fun z => (T z).2) (v j) = 0) ≤
      (1 / 2 : ℝ) ^ (3 * rParam t) := by
  have : Nonempty (Fr t) := ⟨0⟩
  let e : (B → Fr t × Fr t) ≃ (B → Fr t) × (B → Fr t) :=
    { toFun := fun T => (fun z => (T z).1, fun z => (T z).2)
      invFun := fun p z => (p.1 z, p.2 z)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcongr : frac (fun T : B → Fr t × Fr t =>
        ∀ j : Fin 3, evalSum (fun z => (T z).1) (v j) + b * evalSum (fun z => (T z).2) (v j) = 0) =
      frac (fun p : (B → Fr t) × (B → Fr t) =>
        ∀ j : Fin 3, evalSum p.1 (v j) = b * evalSum p.2 (v j)) := by
    refine frac_congr_equiv e _ _ (fun T => ?_)
    constructor
    · intro h j
      exact CharTwo.add_eq_zero.mp (h j)
    · intro h j
      exact CharTwo.add_eq_zero.mpr (h j)
  rw [hcongr]
  refine frac_prod_le_of_fiber _ (fun TV => ?_)
  rw [frac_evalTuple_eq v hli (fun j => b * evalSum TV (v j)), card_Fr ht]
  push_cast
  rw [one_div, one_div, inv_pow, ← pow_mul, mul_comm (rParam t) 3]

/-- Lemma 5.1 (L2 part): sum over groups `a` of `Pr[a ∈ G2]` is at most `(1/2)^(4*t)`. -/
lemma lemma_5_1_L2 {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)] (ht : 500 ≤ t)
    (outer : OuterTable t) (x : Fin (NParam t)) (B : Finset (Suffix t x)) :
    ∑ _a : Fm t, frac (GroupInL2_at outer x B) ≤ (1 / 2 : ℝ) ^ (4 * t) := by
  have : Nonempty (Fr t) := ⟨0⟩
  by_cases hcond : IsGood outer x B ∧ B.card ≤ hParam t
  · rcases hcond with ⟨hgood, _⟩
    let Idx : Finset (Fr t × (Fin 3 → WSub outer x B)) :=
      Finset.univ.filter (fun p => LinearIndependent F2 (fun j : Fin 3 => (p.2 j).1))
    have hsingle : frac (GroupInL2_at outer x B) ≤
        (Idx.card : ℝ) * (1 / 2 : ℝ) ^ (3 * rParam t) := by
      have hsub : ∀ T : Suffix t x → Fr t × Fr t,
          GroupInL2_at outer x B T →
          ∃ p ∈ Idx, ∀ j : Fin 3,
            evalSum (fun z : B => (T z.1).1) (p.2 j).1 +
              p.1 * evalSum (fun z : B => (T z.1).2) (p.2 j).1 = 0 := by
        rintro T ⟨b, _, _, v, hli, hvW, heq, _⟩
        refine ⟨(b, fun j => ⟨v j, hvW j⟩), ?_, heq⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli⟩
      calc frac (GroupInL2_at outer x B)
          ≤ frac (fun T : Suffix t x → Fr t × Fr t =>
              ∃ p ∈ Idx, ∀ j : Fin 3,
                evalSum (fun z : B => (T z.1).1) (p.2 j).1 +
                  p.1 * evalSum (fun z : B => (T z.1).2) (p.2 j).1 = 0) := frac_mono hsub
        _ = frac (fun T : B → Fr t × Fr t =>
              ∃ p ∈ Idx, ∀ j : Fin 3,
                evalSum (fun z : B => (T z).1) (p.2 j).1 +
                  p.1 * evalSum (fun z : B => (T z).2) (p.2 j).1 = 0) :=
            frac_restrict_eq B (fun T : B → Fr t × Fr t =>
              ∃ p ∈ Idx, ∀ j : Fin 3,
                evalSum (fun z : B => (T z).1) (p.2 j).1 +
                  p.1 * evalSum (fun z : B => (T z).2) (p.2 j).1 = 0)
        _ ≤ ∑ p ∈ Idx, frac (fun T : B → Fr t × Fr t =>
              ∀ j : Fin 3,
                evalSum (fun z : B => (T z).1) (p.2 j).1 +
                  p.1 * evalSum (fun z : B => (T z).2) (p.2 j).1 = 0) :=
            frac_exists_le Idx _
        _ ≤ ∑ _p ∈ Idx, (1 / 2 : ℝ) ^ (3 * rParam t) := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            exact frac_triple_L2_le (by omega) (fun j => (p.2 j).1) (Finset.mem_filter.mp hp).2 p.1
        _ = (Idx.card : ℝ) * (1 / 2 : ℝ) ^ (3 * rParam t) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hIdx_card : Idx.card ≤ 2 ^ (rParam t + 3 * tauParam t) := by
      calc Idx.card
          ≤ Fintype.card (Fr t × (Fin 3 → WSub outer x B)) := Finset.card_filter_le _ _
        _ = Fintype.card (Fr t) * (Fintype.card (WSub outer x B)) ^ 3 := by
            rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        _ = 2 ^ rParam t * (2 ^ Module.finrank F2 (WSub outer x B)) ^ 3 := by
            rw [card_Fr (by omega), card_eq_two_pow_finrank]
        _ ≤ 2 ^ rParam t * (2 ^ tauParam t) ^ 3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hgood) 3)
        _ = 2 ^ (rParam t + 3 * tauParam t) := by rw [← pow_mul, mul_comm (tauParam t) 3, ← pow_add]
    calc ∑ _a : Fm t, frac (GroupInL2_at outer x B)
        = (Fintype.card (Fm t) : ℝ) * frac (GroupInL2_at outer x B) := by simp
      _ ≤ (Fintype.card (Fm t) : ℝ) * ((Idx.card : ℝ) * (1 / 2 : ℝ) ^ (3 * rParam t)) :=
          mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg _)
      _ = ((Fintype.card (Fm t) * Idx.card : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (3 * rParam t) := by
          push_cast; ring
      _ ≤ (2 : ℝ) ^ (mParam t + rParam t + 3 * tauParam t) * (1 / 2 : ℝ) ^ (3 * rParam t) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hmul : Fintype.card (Fm t) * Idx.card ≤ 2 ^ (mParam t + rParam t + 3 * tauParam t) := by
            calc Fintype.card (Fm t) * Idx.card
                ≤ 2 ^ mParam t * 2 ^ (rParam t + 3 * tauParam t) := by
                  rw [card_Fm (by omega)]
                  exact Nat.mul_le_mul_left _ hIdx_card
              _ = 2 ^ (mParam t + rParam t + 3 * tauParam t) := by rw [← pow_add, add_assoc]
          exact_mod_cast hmul
      _ = (1 / 2 : ℝ) ^ (3 * rParam t - (mParam t + rParam t + 3 * tauParam t)) :=
          two_pow_mul_half_pow_eq (by unfold mParam rParam tauParam; omega)
      _ ≤ (1 / 2 : ℝ) ^ (4 * t) := by
          apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
          unfold mParam rParam tauParam; omega
  · have hzero : frac (GroupInL2_at outer x B) = 0 := by
      rw [frac_eq_filter]
      have hempty : Finset.univ.filter (GroupInL2_at outer x B) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro T _ ⟨_, h1, h2, _⟩
        exact hcond ⟨h1, h2⟩
      rw [hempty]; simp
    simp [hzero]

/-- Within each group `a`, at most `2 ^ tau` values `b : Fr t` satisfy `InL2_at`. -/
lemma card_L2_in_group_le {t : ℕ} [Fintype (Fr t)]
    (outer : OuterTable t) (x : Fin (NParam t)) (B : Finset (Suffix t x))
    (T : Suffix t x → Fr t × Fr t) :
    (Finset.univ.filter (fun b : Fr t => InL2_at outer x B T b)).card ≤ 2 ^ tauParam t := by
  by_cases hgood : IsGood outer x B
  · let f : WSub outer x B → Fr t := fun w => evalU_at x T B w.1 / evalV_at x T B w.1
    have hsub : Finset.univ.filter (fun b : Fr t => InL2_at outer x B T b) ⊆
        Finset.univ.image f := by
      intro b hb
      rcases (Finset.mem_filter.mp hb).2 with ⟨_, _, v, _, hvW, heq, ⟨j, hVne⟩⟩
      refine Finset.mem_image.mpr ⟨⟨v j, hvW j⟩, Finset.mem_univ _, ?_⟩
      exact (char2_ratio_iff _ _ _ hVne).mp (heq j)
    calc (Finset.univ.filter (fun b : Fr t => InL2_at outer x B T b)).card
        ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (WSub outer x B)).card := Finset.card_image_le
      _ = 2 ^ Module.finrank F2 (WSub outer x B) := by
          rw [Finset.card_univ, card_eq_two_pow_finrank]
      _ ≤ 2 ^ tauParam t := Nat.pow_le_pow_right (by norm_num) hgood
  · have hempty : Finset.univ.filter (fun b : Fr t => InL2_at outer x B T b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b _ hb
      exact hgood hb.1
    rw [hempty]; simp

lemma card_L1Set_le {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)] (ht : 1 ≤ t)
    (outer : OuterTable t) (inner : InnerTable t)
    (x : Fin (NParam t)) (B : Finset (Suffix t x))
    (hG : (Finset.univ.filter (fun a : Fm t => GroupInL1_at outer x B a (inner x a))).card ≤ RParam t) :
    (L1Set outer inner x B).card ≤ RParam t * 2 ^ rParam t := by
  let G1 := Finset.univ.filter (fun a : Fm t => GroupInL1_at outer x B a (inner x a))
  have heq : L1Set outer inner x B = G1 ×ˢ (Finset.univ : Finset (Fr t)) := by
    ext ⟨a, b⟩
    simp [L1Set, G1]
  rw [heq, Finset.card_product, Finset.card_univ, card_Fr ht]
  exact Nat.mul_le_mul_right _ hG

lemma card_L2Set_le {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)]
    (outer : OuterTable t) (inner : InnerTable t)
    (x : Fin (NParam t)) (B : Finset (Suffix t x))
    (hG : (Finset.univ.filter (fun a : Fm t => GroupInL2_at outer x B (inner x a))).card ≤ RParam t) :
    (L2Set outer inner x B).card ≤ RParam t * 2 ^ tauParam t := by
  let G2 := Finset.univ.filter (fun a : Fm t => GroupInL2_at outer x B (inner x a))
  have hbij : (L2Set outer inner x B).card =
      (G2.sigma (fun a => Finset.univ.filter (fun b : Fr t => InL2_at outer x B (inner x a) b))).card := by
    refine Finset.card_bij (fun c _ => ⟨c.1, c.2⟩) ?_ ?_ ?_
    · intro c hc
      have hIn : InL2_at outer x B (inner x c.1) c.2 := (Finset.mem_filter.mp hc).2
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c.2, hIn⟩⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIn⟩⟩
    · intro c₁ _ c₂ _ h
      ext
      · exact congrArg Sigma.fst h
      · exact congrArg Sigma.snd h
    · rintro ⟨a, b⟩ hab
      have hIn : InL2_at outer x B (inner x a) b :=
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hab).2).2
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIn⟩, rfl⟩
  rw [hbij, Finset.card_sigma]
  calc ∑ a ∈ G2, (Finset.univ.filter (fun b : Fr t => InL2_at outer x B (inner x a) b)).card
      ≤ ∑ _a ∈ G2, 2 ^ tauParam t := Finset.sum_le_sum (fun a _ => card_L2_in_group_le outer x B (inner x a))
    _ = G2.card * 2 ^ tauParam t := by simp
    _ ≤ RParam t * 2 ^ tauParam t := Nat.mul_le_mul_right _ hG

/-- Count of pairs `(x, B)` with `B ⊆ Suffix t x` and `B.card ≤ hParam t`. -/
abbrev SmallSuffixPair (t : ℕ) :=
  Σ x : Fin (NParam t), {B : Finset (Suffix t x) // B.card ≤ hParam t}

lemma card_smallSuffixPair_le {t : ℕ} (ht : 1 ≤ t) :
    Fintype.card (SmallSuffixPair t) ≤ 2 ^ (dParam t + hParam t + dParam t * hParam t) := by
  have hNpos : 0 < NParam t := by unfold NParam; positivity
  have : Nonempty (Fin (NParam t)) := ⟨⟨0, hNpos⟩⟩
  have hper : ∀ x : Fin (NParam t),
      Fintype.card {B : Finset (Suffix t x) // B.card ≤ hParam t} ≤
        (hParam t + 1) * (NParam t) ^ hParam t := by
    intro x
    have hinj : Fintype.card {B : Finset (Suffix t x) // B.card ≤ hParam t} ≤
        (Finset.univ.filter (fun S : Finset (Fin (NParam t)) => S.card ≤ hParam t)).card := by
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun B => B.1.image Subtype.val) ?_ ?_
      · intro B _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.card_image_of_injective _ Subtype.val_injective]
        exact B.2
      · intro B₁ _ B₂ _ heq
        apply Subtype.ext
        ext z
        have hmem := Finset.ext_iff.mp heq z.1
        simp only [Finset.mem_image] at hmem
        constructor
        · intro hz
          rcases hmem.mp ⟨z, hz, rfl⟩ with ⟨z', hz', hval⟩
          exact Subtype.ext hval ▸ hz'
        · intro hz
          rcases hmem.mpr ⟨z, hz, rfl⟩ with ⟨z', hz', hval⟩
          exact Subtype.ext hval ▸ hz'
    have hcard := card_subsets_le_card (α := Fin (NParam t)) (hParam t)
    rw [Fintype.card_fin] at hcard
    exact hinj.trans hcard
  have hle_pow : hParam t + 1 ≤ 2 ^ hParam t := by
    have h1 : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; norm_num
        · have := ih (by omega)
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
    exact h1 (hParam t) (by unfold hParam dParam; omega)
  calc Fintype.card (SmallSuffixPair t)
      = ∑ x : Fin (NParam t), Fintype.card {B : Finset (Suffix t x) // B.card ≤ hParam t} :=
        Fintype.card_sigma
    _ ≤ ∑ _x : Fin (NParam t), ((hParam t + 1) * (NParam t) ^ hParam t) :=
        Finset.sum_le_sum (fun x _ => hper x)
    _ = NParam t * ((hParam t + 1) * (NParam t) ^ hParam t) := by simp
    _ ≤ 2 ^ dParam t * (2 ^ hParam t * (2 ^ dParam t) ^ hParam t) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul_right _ hle_pow
    _ = 2 ^ (dParam t + hParam t + dParam t * hParam t) := by
        rw [← pow_mul, ← pow_add, ← pow_add, add_assoc]

lemma inner_exp_lt {t : ℕ} (ht : 500 ≤ t) :
    1 + (dParam t + hParam t + dParam t * hParam t) < 4 * t * RParam t := by
  unfold hParam dParam RParam
  nlinarith

/-- Proposition 5.2: For any outer table, there exist inner labels making every `L1Set` and
`L2Set` uniformly sparse. -/
lemma exists_good_inner {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)] (ht : 500 ≤ t)
    (outer : OuterTable t) :
    ∃ inner : InnerTable t,
      ∀ (x : Fin (NParam t)) (B : Finset (Suffix t x)), B.card ≤ hParam t →
        (L1Set outer inner x B).card ≤ RParam t * 2 ^ rParam t ∧
        (L2Set outer inner x B).card ≤ RParam t * 2 ^ tauParam t := by
  have : Nonempty (Fr t) := ⟨0⟩
  have hNpos : 0 < NParam t := by unfold NParam; positivity
  have : Nonempty (Fin (NParam t)) := ⟨⟨0, hNpos⟩⟩
  let BadPair (p : SmallSuffixPair t) (inner : InnerTable t) : Prop :=
    RParam t ≤ (Finset.univ.filter (fun a : Fm t => GroupInL1_at outer p.1 p.2.1 a (inner p.1 a))).card ∨
    RParam t ≤ (Finset.univ.filter (fun a : Fm t => GroupInL2_at outer p.1 p.2.1 (inner p.1 a))).card
  let BadInner (inner : InnerTable t) : Prop :=
    ∃ p ∈ (Finset.univ : Finset (SmallSuffixPair t)), BadPair p inner
  suffices hlt : frac BadInner < 1 by
    obtain ⟨inner, hgood⟩ := exists_not_of_frac_lt_one hlt
    refine ⟨inner, fun x B hB => ?_⟩
    have hnot : ¬ BadPair ⟨x, ⟨B, hB⟩⟩ inner := fun hb => hgood ⟨⟨x, ⟨B, hB⟩⟩, Finset.mem_univ _, hb⟩
    have hnot1 : ¬ RParam t ≤
        (Finset.univ.filter (fun a : Fm t => GroupInL1_at outer x B a (inner x a))).card :=
      fun h => hnot (Or.inl h)
    have hnot2 : ¬ RParam t ≤
        (Finset.univ.filter (fun a : Fm t => GroupInL2_at outer x B (inner x a))).card :=
      fun h => hnot (Or.inr h)
    exact ⟨card_L1Set_le (by omega) outer inner x B (by omega),
           card_L2Set_le outer inner x B (by omega)⟩
  have hper : ∀ p : SmallSuffixPair t,
      frac (BadPair p) ≤ 2 * (1 / 2 : ℝ) ^ (4 * t * RParam t) := by
    intro p
    have h1 : frac (fun inner : InnerTable t =>
          RParam t ≤ (Finset.univ.filter (fun a : Fm t =>
            GroupInL1_at outer p.1 p.2.1 a (inner p.1 a))).card) ≤
        (1 / 2 : ℝ) ^ (4 * t * RParam t) := by
      have hproj := @frac_pi_of_sub (Fin (NParam t)) _
        (fun x => Fm t → Suffix t x → Fr t × Fr t) _ _ p.1
        (fun f : Fm t → Suffix t p.1 → Fr t × Fr t =>
          RParam t ≤ (Finset.univ.filter (fun a : Fm t =>
            GroupInL1_at outer p.1 p.2.1 a (f a))).card)
      rw [hproj]
      calc frac (fun f : Fm t → Suffix t p.1 → Fr t × Fr t =>
              RParam t ≤ (Finset.univ.filter (fun a : Fm t =>
                GroupInL1_at outer p.1 p.2.1 a (f a))).card)
          ≤ (∑ a : Fm t, frac (GroupInL1_at outer p.1 p.2.1 a)) ^ RParam t :=
            frac_pi_card_ge (fun a => GroupInL1_at outer p.1 p.2.1 a) (RParam t)
        _ ≤ ((1 / 2 : ℝ) ^ (4 * t)) ^ RParam t :=
            pow_le_pow_left₀ (Finset.sum_nonneg (fun a _ => frac_nonneg _))
              (lemma_5_1_L1 ht outer p.1 p.2.1) (RParam t)
        _ = (1 / 2 : ℝ) ^ (4 * t * RParam t) := by rw [← pow_mul]
    have h2 : frac (fun inner : InnerTable t =>
          RParam t ≤ (Finset.univ.filter (fun a : Fm t =>
            GroupInL2_at outer p.1 p.2.1 (inner p.1 a))).card) ≤
        (1 / 2 : ℝ) ^ (4 * t * RParam t) := by
      have hproj := @frac_pi_of_sub (Fin (NParam t)) _
        (fun x => Fm t → Suffix t x → Fr t × Fr t) _ _ p.1
        (fun f : Fm t → Suffix t p.1 → Fr t × Fr t =>
          RParam t ≤ (Finset.univ.filter (fun a : Fm t =>
            GroupInL2_at outer p.1 p.2.1 (f a))).card)
      rw [hproj]
      calc frac (fun f : Fm t → Suffix t p.1 → Fr t × Fr t =>
              RParam t ≤ (Finset.univ.filter (fun a : Fm t =>
                GroupInL2_at outer p.1 p.2.1 (f a))).card)
          ≤ (∑ _a : Fm t, frac (GroupInL2_at outer p.1 p.2.1)) ^ RParam t :=
            frac_pi_card_ge (fun _ => GroupInL2_at outer p.1 p.2.1) (RParam t)
        _ ≤ ((1 / 2 : ℝ) ^ (4 * t)) ^ RParam t :=
            pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => frac_nonneg _))
              (lemma_5_1_L2 ht outer p.1 p.2.1) (RParam t)
        _ = (1 / 2 : ℝ) ^ (4 * t * RParam t) := by rw [← pow_mul]
    calc frac (BadPair p)
        ≤ frac (fun inner : InnerTable t =>
            RParam t ≤ (Finset.univ.filter (fun a : Fm t =>
              GroupInL1_at outer p.1 p.2.1 a (inner p.1 a))).card) +
          frac (fun inner : InnerTable t =>
            RParam t ≤ (Finset.univ.filter (fun a : Fm t =>
              GroupInL2_at outer p.1 p.2.1 (inner p.1 a))).card) :=
          frac_or_le _ _
      _ ≤ (1 / 2 : ℝ) ^ (4 * t * RParam t) + (1 / 2 : ℝ) ^ (4 * t * RParam t) := add_le_add h1 h2
      _ = 2 * (1 / 2 : ℝ) ^ (4 * t * RParam t) := by ring
  refine lt_one_of_le_two_pow_mul_half_pow ?_ (inner_exp_lt ht)
  calc frac BadInner
      ≤ ∑ p ∈ (Finset.univ : Finset (SmallSuffixPair t)), frac (BadPair p) :=
        frac_exists_le Finset.univ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (SmallSuffixPair t)), (2 * (1 / 2 : ℝ) ^ (4 * t * RParam t)) :=
        Finset.sum_le_sum (fun p _ => hper p)
    _ = ((2 * Fintype.card (SmallSuffixPair t) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (4 * t * RParam t) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (2 : ℝ) ^ (1 + (dParam t + hParam t + dParam t * hParam t)) *
          (1 / 2 : ℝ) ^ (4 * t * RParam t) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hle : 2 * Fintype.card (SmallSuffixPair t) ≤
            2 ^ (1 + (dParam t + hParam t + dParam t * hParam t)) := by
          rw [pow_add, pow_one]
          exact Nat.mul_le_mul_left 2 (card_smallSuffixPair_le (by omega))
        exact_mod_cast hle

/-! ## Section 6: Odd-Set Extensions (Lemma 6.1) and Odd-Set Coloring (Lemma 6.2) -/

abbrev OddKey (t : ℕ) :=
  Σ x : Fin (NParam t), {B : Finset (Suffix t x) // Odd B.card ∧ B.card ≤ hParam t}

def pickFromFinset {α : Type*} (S : Finset α) (defVal : α) (i : Fin (max 1 S.card)) : α :=
  if h : i.1 < S.card then
    ((S.equivFin).symm ⟨i.1, h⟩).1
  else defVal

lemma exists_pickFromFinset_eq {α : Type*} (S : Finset α) (defVal : α) {a : α} (ha : a ∈ S) :
    ∃ i : Fin (max 1 S.card), pickFromFinset S defVal i = a := by
  let j : Fin S.card := S.equivFin ⟨a, ha⟩
  have hlt : j.1 < max 1 S.card := Nat.lt_of_lt_of_le j.2 (le_max_right 1 S.card)
  refine ⟨⟨j.1, hlt⟩, ?_⟩
  unfold pickFromFinset
  simp only [j.2, ↓reduceDIte]
  have h1 : (S.equivFin).symm j = ⟨a, ha⟩ := (S.equivFin).symm_apply_apply ⟨a, ha⟩
  exact congrArg Subtype.val h1

abbrev ChoiceSpace {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)]
    (outer : OuterTable t) (inner : InnerTable t) (k : OddKey t) :=
  Bool × Fin (max 1 (L1Set outer inner k.1 k.2.1).card) ×
    Fin (max 1 (L2Set outer inner k.1 k.2.1).card)

def pickColor {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)]
    (outer : OuterTable t) (inner : InnerTable t) (k : OddKey t)
    (ch : ChoiceSpace outer inner k) : Color t :=
  if ch.1 then
    pickFromFinset (L1Set outer inner k.1 k.2.1) (0, 0) ch.2.1
  else
    pickFromFinset (L2Set outer inner k.1 k.2.1) (0, 0) ch.2.2

lemma frac_miss_L1 {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)]
    (outer : OuterTable t) (inner : InnerTable t) (k : OddKey t)
    {Q1 : ℕ} (hQ1 : (L1Set outer inner k.1 k.2.1).card ≤ Q1)
    {col : Color t} (hcol : col ∈ L1Set outer inner k.1 k.2.1) :
    frac (fun ch : ChoiceSpace outer inner k => pickColor outer inner k ch ≠ col) ≤
      1 - (1 : ℝ) / ((2 * Q1 : ℕ) : ℝ) := by
  set c1 := (L1Set outer inner k.1 k.2.1).card
  set c2 := (L2Set outer inner k.1 k.2.1).card
  set m2 := max 1 c2
  have hc1_pos : 1 ≤ c1 := Finset.card_pos.mpr ⟨col, hcol⟩
  have hmax1 : max 1 c1 = c1 := max_eq_right hc1_pos
  have hm2_pos_nat : 1 ≤ m2 := le_max_left 1 c2
  obtain ⟨i₁, hi₁⟩ := exists_pickFromFinset_eq (L1Set outer inner k.1 k.2.1) (0, 0) hcol
  let hitImg : Finset (ChoiceSpace outer inner k) :=
    (Finset.univ : Finset (Fin m2)).image (fun i₂ => (true, i₁, i₂))
  have hhit_sub : hitImg ⊆
      Finset.univ.filter (fun ch : ChoiceSpace outer inner k => pickColor outer inner k ch = col) := by
    intro ch hch
    rcases Finset.mem_image.mp hch with ⟨i₂, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [pickColor] using hi₁
  have hhit_card : m2 ≤
      (Finset.univ.filter (fun ch : ChoiceSpace outer inner k => pickColor outer inner k ch = col)).card := by
    have hinj : Function.Injective (fun i₂ : Fin m2 => ((true, i₁, i₂) : ChoiceSpace outer inner k)) := by
      intro a b hab
      exact congrArg (fun p : ChoiceSpace outer inner k => p.2.2) hab
    have hcard : hitImg.card = m2 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    calc m2 = hitImg.card := hcard.symm
      _ ≤ (Finset.univ.filter (fun ch : ChoiceSpace outer inner k => pickColor outer inner k ch = col)).card :=
        Finset.card_le_card hhit_sub
  have htot : Fintype.card (ChoiceSpace outer inner k) = 2 * c1 * m2 := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, c1, m2, c2, hmax1]
    ring
  have hsplit := card_filter_add_of_iff_not (Finset.univ : Finset (ChoiceSpace outer inner k))
    (fun ch => pickColor outer inner k ch = col)
    (fun ch => pickColor outer inner k ch ≠ col)
    (fun _ _ => Iff.rfl)
  rw [Finset.card_univ, htot] at hsplit
  rw [frac_eq_filter, htot]
  have hmiss_le : ((Finset.univ.filter (fun ch : ChoiceSpace outer inner k =>
        pickColor outer inner k ch ≠ col)).card : ℝ) ≤
      ((2 * c1 * m2 : ℕ) : ℝ) - (m2 : ℝ) := by
    have hnat : (Finset.univ.filter (fun ch : ChoiceSpace outer inner k =>
          pickColor outer inner k ch ≠ col)).card + m2 ≤ 2 * c1 * m2 := by omega
    have hreal : ((Finset.univ.filter (fun ch : ChoiceSpace outer inner k =>
          pickColor outer inner k ch ≠ col)).card : ℝ) + (m2 : ℝ) ≤
        ((2 * c1 * m2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hden_pos : (0 : ℝ) < ((2 * c1 * m2 : ℕ) : ℝ) := by
    have : 0 < 2 * c1 * m2 := by positivity
    exact_mod_cast this
  have hm2_pos : (0 : ℝ) < (m2 : ℝ) := by exact_mod_cast hm2_pos_nat
  have hc1_rpos : (0 : ℝ) < (2 * c1 : ℝ) := by
    have : 0 < 2 * c1 := by omega
    exact_mod_cast this
  have hQ1_r : (2 * c1 : ℝ) ≤ ((2 * Q1 : ℕ) : ℝ) := by
    have : 2 * c1 ≤ 2 * Q1 := Nat.mul_le_mul_left 2 hQ1
    exact_mod_cast this
  calc ((Finset.univ.filter (fun ch : ChoiceSpace outer inner k =>
          pickColor outer inner k ch ≠ col)).card : ℝ) / ((2 * c1 * m2 : ℕ) : ℝ)
      ≤ (((2 * c1 * m2 : ℕ) : ℝ) - (m2 : ℝ)) / ((2 * c1 * m2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hmiss_le hden_pos.le
    _ = 1 - (1 : ℝ) / (2 * c1 : ℝ) := by
        push_cast
        field_simp
    _ ≤ 1 - (1 : ℝ) / ((2 * Q1 : ℕ) : ℝ) := by
        have hinv : (1 : ℝ) / ((2 * Q1 : ℕ) : ℝ) ≤ (1 : ℝ) / (2 * c1 : ℝ) :=
          one_div_le_one_div_of_le hc1_rpos hQ1_r
        linarith

lemma frac_miss_L2 {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)]
    (outer : OuterTable t) (inner : InnerTable t) (k : OddKey t)
    {Q2 : ℕ} (hQ2 : (L2Set outer inner k.1 k.2.1).card ≤ Q2)
    {col : Color t} (hcol : col ∈ L2Set outer inner k.1 k.2.1) :
    frac (fun ch : ChoiceSpace outer inner k => pickColor outer inner k ch ≠ col) ≤
      1 - (1 : ℝ) / ((2 * Q2 : ℕ) : ℝ) := by
  set c1 := (L1Set outer inner k.1 k.2.1).card
  set c2 := (L2Set outer inner k.1 k.2.1).card
  set m1 := max 1 c1
  have hc2_pos : 1 ≤ c2 := Finset.card_pos.mpr ⟨col, hcol⟩
  have hmax2 : max 1 c2 = c2 := max_eq_right hc2_pos
  have hm1_pos_nat : 1 ≤ m1 := le_max_left 1 c1
  obtain ⟨i₂, hi₂⟩ := exists_pickFromFinset_eq (L2Set outer inner k.1 k.2.1) (0, 0) hcol
  let hitImg : Finset (ChoiceSpace outer inner k) :=
    (Finset.univ : Finset (Fin m1)).image (fun i₁ => (false, i₁, i₂))
  have hhit_sub : hitImg ⊆
      Finset.univ.filter (fun ch : ChoiceSpace outer inner k => pickColor outer inner k ch = col) := by
    intro ch hch
    rcases Finset.mem_image.mp hch with ⟨i₁, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [pickColor] using hi₂
  have hhit_card : m1 ≤
      (Finset.univ.filter (fun ch : ChoiceSpace outer inner k => pickColor outer inner k ch = col)).card := by
    have hinj : Function.Injective (fun i₁ : Fin m1 => ((false, i₁, i₂) : ChoiceSpace outer inner k)) := by
      intro a b hab
      exact congrArg (fun p : ChoiceSpace outer inner k => p.2.1) hab
    have hcard : hitImg.card = m1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    calc m1 = hitImg.card := hcard.symm
      _ ≤ (Finset.univ.filter (fun ch : ChoiceSpace outer inner k => pickColor outer inner k ch = col)).card :=
        Finset.card_le_card hhit_sub
  have htot : Fintype.card (ChoiceSpace outer inner k) = 2 * c2 * m1 := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, c1, m1, c2, hmax2]
    ring
  have hsplit := card_filter_add_of_iff_not (Finset.univ : Finset (ChoiceSpace outer inner k))
    (fun ch => pickColor outer inner k ch = col)
    (fun ch => pickColor outer inner k ch ≠ col)
    (fun _ _ => Iff.rfl)
  rw [Finset.card_univ, htot] at hsplit
  rw [frac_eq_filter, htot]
  have hmiss_le : ((Finset.univ.filter (fun ch : ChoiceSpace outer inner k =>
        pickColor outer inner k ch ≠ col)).card : ℝ) ≤
      ((2 * c2 * m1 : ℕ) : ℝ) - (m1 : ℝ) := by
    have hnat : (Finset.univ.filter (fun ch : ChoiceSpace outer inner k =>
          pickColor outer inner k ch ≠ col)).card + m1 ≤ 2 * c2 * m1 := by omega
    have hreal : ((Finset.univ.filter (fun ch : ChoiceSpace outer inner k =>
          pickColor outer inner k ch ≠ col)).card : ℝ) + (m1 : ℝ) ≤
        ((2 * c2 * m1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hden_pos : (0 : ℝ) < ((2 * c2 * m1 : ℕ) : ℝ) := by
    have : 0 < 2 * c2 * m1 := by positivity
    exact_mod_cast this
  have hm1_pos : (0 : ℝ) < (m1 : ℝ) := by exact_mod_cast hm1_pos_nat
  have hc2_rpos : (0 : ℝ) < (2 * c2 : ℝ) := by
    have : 0 < 2 * c2 := by omega
    exact_mod_cast this
  have hQ2_r : (2 * c2 : ℝ) ≤ ((2 * Q2 : ℕ) : ℝ) := by
    have : 2 * c2 ≤ 2 * Q2 := Nat.mul_le_mul_left 2 hQ2
    exact_mod_cast this
  calc ((Finset.univ.filter (fun ch : ChoiceSpace outer inner k =>
          pickColor outer inner k ch ≠ col)).card : ℝ) / ((2 * c2 * m1 : ℕ) : ℝ)
      ≤ (((2 * c2 * m1 : ℕ) : ℝ) - (m1 : ℝ)) / ((2 * c2 * m1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hmiss_le hden_pos.le
    _ = 1 - (1 : ℝ) / (2 * c2 : ℝ) := by
        push_cast
        field_simp
    _ ≤ 1 - (1 : ℝ) / ((2 * Q2 : ℕ) : ℝ) := by
        have hinv : (1 : ℝ) / ((2 * Q2 : ℕ) : ℝ) ≤ (1 : ℝ) / (2 * c2 : ℝ) :=
          one_div_le_one_div_of_le hc2_rpos hQ2_r
        linarith

/-- Odd keys inside `Y'` whose `L1Set` contains `col`. -/
def OddExtL1 {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)]
    (outer : OuterTable t) (inner : InnerTable t)
    (x : Fin (NParam t)) (Y' : Finset (Suffix t x)) (col : Color t) : Finset (OddKey t) :=
  Finset.univ.filter (fun k : OddKey t =>
    k.1 = x ∧ (∀ z ∈ k.2.1, z.1 ∈ Y'.image Subtype.val) ∧ col ∈ L1Set outer inner k.1 k.2.1)

/-- Odd keys inside `Y'` whose `L2Set` contains `col`. -/
def OddExtL2 {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)]
    (outer : OuterTable t) (inner : InnerTable t)
    (x : Fin (NParam t)) (Y' : Finset (Suffix t x)) (col : Color t) : Finset (OddKey t) :=
  Finset.univ.filter (fun k : OddKey t =>
    k.1 = x ∧ (∀ z ∈ k.2.1, z.1 ∈ Y'.image Subtype.val) ∧ col ∈ L2Set outer inner k.1 k.2.1)

/-- Helper: membership equivalence `z.1 ∈ Y'.image Subtype.val ↔ z ∈ Y'`. -/
lemma mem_image_val_iff {t : ℕ} {x : Fin (NParam t)} {Y' : Finset (Suffix t x)} (z : Suffix t x) :
    z.1 ∈ Y'.image Subtype.val ↔ z ∈ Y' := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨z', hz', hval⟩
    exact Subtype.ext hval ▸ hz'
  · intro hz
    exact ⟨z, hz, rfl⟩

/-- Lemma 6.1 (Case 1): A Case 1 witness yields at least `2 ^ (41 * t)` odd extensions in `L1Set`. -/
lemma lemma_6_1_case1 {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)] (ht : 500 ≤ t)
    (outer : OuterTable t) (inner : InnerTable t) (x : Fin (NParam t))
    (Y' : Finset (Suffix t x)) (hgood : IsGood outer x Y')
    (hlo : dParam t + 17 ≤ Y'.card) (hhi : Y'.card ≤ hParam t)
    (a : Fm t) (b : Fr t)
    (w : Y' → F2) (hw_ne : w ≠ 0) (heven : Even (vecSupp w).card) (hsupp : (vecSupp w).card ≤ 55 * t)
    (hout : evalU outer x Y' w + a * evalV outer x Y' w = 0)
    (hUa0 : evalUa inner x a Y' w = 0) (hVa0 : evalVa inner x a Y' w = 0) :
    2 ^ (41 * t) ≤ (OddExtL1 outer inner x Y' (a, b)).card := by
  let Supp : Finset (Suffix t x) := (vecSupp w).image Subtype.val
  have hSupp_sub : Supp ⊆ Y' := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨z', _, rfl⟩
    exact z'.2
  have hSupp_card : Supp.card = (vecSupp w).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  let Rem : Finset (Suffix t x) := Y' \ Supp
  have hRem_card : 45 * t ≤ Rem.card := by
    have hs : Rem.card = Y'.card - Supp.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSupp_sub]
    unfold dParam at hlo
    omega
  obtain ⟨z0, _⟩ : Rem.Nonempty := Finset.card_pos.mp (by omega)
  let dummySub : {B : Finset (Suffix t x) // Odd B.card ∧ B.card ≤ hParam t} :=
    ⟨{z0}, by simp, by simp [hParam, dParam]⟩
  let cands : Finset (Finset (Suffix t x)) := Rem.powersetCard (20 * t + 1)
  let mkSub (C : Finset (Suffix t x)) : {B : Finset (Suffix t x) // Odd B.card ∧ B.card ≤ hParam t} :=
    if h : C ∈ cands then
      have hCsub : C ⊆ Rem := (Finset.mem_powersetCard.mp h).1
      have hCcard : C.card = 20 * t + 1 := (Finset.mem_powersetCard.mp h).2
      have hdisj : Disjoint Supp C := Finset.disjoint_sdiff.mono_right hCsub
      have hBsub : Supp ∪ C ⊆ Y' := Finset.union_subset hSupp_sub (hCsub.trans Finset.sdiff_subset)
      have hBcard : (Supp ∪ C).card = Supp.card + (20 * t + 1) := by
        rw [Finset.card_union_of_disjoint hdisj, hCcard]
      have hodd : Odd (Supp ∪ C).card := by
        rw [hBcard]
        rcases heven with ⟨k, hk⟩
        refine ⟨k + 10 * t, ?_⟩
        omega
      have hBle : (Supp ∪ C).card ≤ hParam t := (Finset.card_le_card hBsub).trans hhi
      ⟨Supp ∪ C, hodd, hBle⟩
    else dummySub
  have hmk_val : ∀ C ∈ cands, (mkSub C).1 = Supp ∪ C := by
    intro C hC; simp only [mkSub, hC, ↓reduceDIte]
  have hle : cands.card ≤ (OddExtL1 outer inner x Y' (a, b)).card := by
    refine Finset.card_le_card_of_injOn (fun C => (⟨x, mkSub C⟩ : OddKey t)) ?_ ?_
    · intro C hC
      have hCsub : C ⊆ Rem := (Finset.mem_powersetCard.mp hC).1
      have hCcard : C.card = 20 * t + 1 := (Finset.mem_powersetCard.mp hC).2
      have hdisj : Disjoint Supp C := Finset.disjoint_sdiff.mono_right hCsub
      have hBsub : Supp ∪ C ⊆ Y' := Finset.union_subset hSupp_sub (hCsub.trans Finset.sdiff_subset)
      have hBcard : (Supp ∪ C).card = Supp.card + (20 * t + 1) := by
        rw [Finset.card_union_of_disjoint hdisj, hCcard]
      rw [Finset.mem_coe]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_, ?_⟩
      · intro z hz
        rw [hmk_val C hC] at hz
        exact (mem_image_val_iff z).mpr (hBsub hz)
      · rw [hmk_val C hC]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        refine ⟨IsGood.mono hBsub hgood, ?_, ?_⟩
        · unfold L1Cap; omega
        · let wB : (Supp ∪ C : Finset (Suffix t x)) → F2 := fun z => w ⟨z.1, hBsub z.2⟩
          have hext : extVec hBsub wB = w := by
            ext z
            by_cases hz : z.1 ∈ Supp ∪ C
            · simp only [extVec, LinearMap.coe_mk, AddHom.coe_mk, hz, ↓reduceDIte, wB]
            · simp only [extVec, LinearMap.coe_mk, AddHom.coe_mk, hz, ↓reduceDIte]
              by_contra hne
              have hzS : z.1 ∈ Supp := Finset.mem_image.mpr
                ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩, rfl⟩
              exact hz (Finset.mem_union_left C hzS)
          have hwB_ne : wB ≠ 0 := by
            intro h0
            apply hw_ne
            rw [← hext, h0, map_zero]
          have hUeq : evalU outer x (Supp ∪ C) wB = evalU outer x Y' w := by
            rw [← hext]; exact (evalSum_extVec hBsub (fun z => (outer x z).1) wB).symm
          have hVeq : evalV outer x (Supp ∪ C) wB = evalV outer x Y' w := by
            rw [← hext]; exact (evalSum_extVec hBsub (fun z => (outer x z).2) wB).symm
          have hUaeq : evalU_at x (inner x a) (Supp ∪ C) wB = evalUa inner x a Y' w := by
            rw [← hext]; exact (evalSum_extVec hBsub (fun z => (inner x a z).1) wB).symm
          have hVaeq : evalV_at x (inner x a) (Supp ∪ C) wB = evalVa inner x a Y' w := by
            rw [← hext]; exact (evalSum_extVec hBsub (fun z => (inner x a z).2) wB).symm
          refine ⟨wB, hwB_ne, ?_, ?_, ?_⟩
          · rw [hUeq, hVeq]; exact hout
          · rw [hUaeq]; exact hUa0
          · rw [hVaeq]; exact hVa0
    · intro C₁ hC₁ C₂ hC₂ heq
      have hsub_eq : mkSub C₁ = mkSub C₂ := by simpa using heq
      have hB : Supp ∪ C₁ = Supp ∪ C₂ := by
        rw [← hmk_val C₁ hC₁, ← hmk_val C₂ hC₂, hsub_eq]
      have hd1 : Disjoint Supp C₁ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.mp hC₁).1
      have hd2 : Disjoint Supp C₂ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.mp hC₂).1
      have h1 : (Supp ∪ C₁) \ Supp = C₁ := Finset.union_sdiff_cancel_left hd1
      have h2 : (Supp ∪ C₂) \ Supp = C₂ := Finset.union_sdiff_cancel_left hd2
      rw [← h1, ← h2, hB]
  calc 2 ^ (41 * t)
      ≤ Nat.choose (45 * t) (20 * t + 1) := choose_case1_ge t (by omega)
    _ ≤ Nat.choose Rem.card (20 * t + 1) := Nat.choose_le_choose _ hRem_card
    _ = cands.card := (Finset.card_powersetCard _ _).symm
    _ ≤ (OddExtL1 outer inner x Y' (a, b)).card := hle

/-- Lemma 6.1 (Case 2): A Case 2 witness yields at least `2 ^ (7 * t)` odd extensions in `L2Set`. -/
lemma lemma_6_1_case2 {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)] (ht : 500 ≤ t)
    (outer : OuterTable t) (inner : InnerTable t) (x : Fin (NParam t))
    (Y' : Finset (Suffix t x)) (hgood : IsGood outer x Y')
    (hlo : dParam t + 17 ≤ Y'.card) (hhi : Y'.card ≤ hParam t)
    (a : Fm t) (b : Fr t)
    (v : Fin 3 → (Y' → F2)) (hli : LinearIndependent F2 v)
    (hvW : ∀ j, v j ∈ WSub outer x Y')
    (hsupp : (Finset.univ.filter (fun z : Y' => ∃ j : Fin 3, v j z ≠ 0)).card ≤ 90 * t)
    (heq_in : ∀ j, evalUa inner x a Y' (v j) + b * evalVa inner x a Y' (v j) = 0)
    (hVne : ∃ j, evalVa inner x a Y' (v j) ≠ 0) :
    2 ^ (7 * t) ≤ (OddExtL2 outer inner x Y' (a, b)).card := by
  let U : Finset (Suffix t x) :=
    (Finset.univ.filter (fun z : Y' => ∃ j : Fin 3, v j z ≠ 0)).image Subtype.val
  have hU_sub : U ⊆ Y' := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨z', _, rfl⟩
    exact z'.2
  have hU_card : U.card ≤ 90 * t := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hsupp
  let Rem : Finset (Suffix t x) := Y' \ U
  have hRem_card : 10 * t ≤ Rem.card := by
    have hs : Rem.card = Y'.card - U.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub]
    unfold dParam at hlo
    omega
  obtain ⟨z0, _⟩ : Rem.Nonempty := Finset.card_pos.mp (by omega)
  let dummySub : {B : Finset (Suffix t x) // Odd B.card ∧ B.card ≤ hParam t} :=
    ⟨{z0}, by simp, by simp [hParam, dParam]⟩
  let cSize : ℕ := if Even U.card then 4 * t + 1 else 4 * t
  have hcSize_odd : Odd (U.card + cSize) := by
    by_cases he : Even U.card
    · simp only [cSize, he, ↓reduceIte]
      rcases he with ⟨k, hk⟩
      exact ⟨k + 2 * t, by omega⟩
    · simp only [cSize, he, ↓reduceIte]
      rcases Nat.not_even_iff_odd.mp he with ⟨k, hk⟩
      exact ⟨k + 2 * t, by omega⟩
  have hchoose_ge : 2 ^ (7 * t) ≤ Nat.choose (10 * t) cSize := by
    by_cases he : Even U.card
    · simp only [cSize, he, ↓reduceIte]
      exact choose_case2_odd_ge t (by omega)
    · simp only [cSize, he, ↓reduceIte]
      exact choose_case2_even_ge t
  let cands : Finset (Finset (Suffix t x)) := Rem.powersetCard cSize
  let mkSub (C : Finset (Suffix t x)) : {B : Finset (Suffix t x) // Odd B.card ∧ B.card ≤ hParam t} :=
    if h : C ∈ cands then
      have hCsub : C ⊆ Rem := (Finset.mem_powersetCard.mp h).1
      have hCcard : C.card = cSize := (Finset.mem_powersetCard.mp h).2
      have hdisj : Disjoint U C := Finset.disjoint_sdiff.mono_right hCsub
      have hBsub : U ∪ C ⊆ Y' := Finset.union_subset hU_sub (hCsub.trans Finset.sdiff_subset)
      have hBcard : (U ∪ C).card = U.card + cSize := by
        rw [Finset.card_union_of_disjoint hdisj, hCcard]
      have hodd : Odd (U ∪ C).card := hBcard ▸ hcSize_odd
      have hBle : (U ∪ C).card ≤ hParam t := (Finset.card_le_card hBsub).trans hhi
      ⟨U ∪ C, hodd, hBle⟩
    else dummySub
  have hmk_val : ∀ C ∈ cands, (mkSub C).1 = U ∪ C := by
    intro C hC; simp only [mkSub, hC, ↓reduceDIte]
  have hle : cands.card ≤ (OddExtL2 outer inner x Y' (a, b)).card := by
    refine Finset.card_le_card_of_injOn (fun C => (⟨x, mkSub C⟩ : OddKey t)) ?_ ?_
    · intro C hC
      have hCsub : C ⊆ Rem := (Finset.mem_powersetCard.mp hC).1
      have hBsub : U ∪ C ⊆ Y' := Finset.union_subset hU_sub (hCsub.trans Finset.sdiff_subset)
      have hBle : (U ∪ C).card ≤ hParam t := (Finset.card_le_card hBsub).trans hhi
      rw [Finset.mem_coe]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_, ?_⟩
      · intro z hz
        rw [hmk_val C hC] at hz
        exact (mem_image_val_iff z).mpr (hBsub hz)
      · rw [hmk_val C hC]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        refine ⟨IsGood.mono hBsub hgood, hBle, ?_⟩
        let vB : Fin 3 → ((U ∪ C : Finset (Suffix t x)) → F2) :=
          fun j z => v j ⟨z.1, hBsub z.2⟩
        have hext : ∀ j : Fin 3, extVec hBsub (vB j) = v j := by
          intro j
          ext z
          by_cases hz : z.1 ∈ U ∪ C
          · simp only [extVec, LinearMap.coe_mk, AddHom.coe_mk, hz, ↓reduceDIte, vB]
          · simp only [extVec, LinearMap.coe_mk, AddHom.coe_mk, hz, ↓reduceDIte]
            by_contra hne
            have hzU : z.1 ∈ U := Finset.mem_image.mpr
              ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, Ne.symm hne⟩⟩, rfl⟩
            exact hz (Finset.mem_union_left C hzU)
        have hliB : LinearIndependent F2 vB := by
          have hcomp : extVec hBsub ∘ vB = v := funext hext
          rw [← hcomp] at hli
          exact LinearIndependent.of_comp (extVec hBsub) hli
        have hW : ∀ j, vB j ∈ WSub outer x (U ∪ C) := by
          intro j
          rw [mem_WSub_iff]
          have h1 := (mem_WSub_iff outer x Y' (v j)).mp (hvW j)
          have hUeq : evalU outer x (U ∪ C) (vB j) = evalU outer x Y' (v j) := by
            rw [← hext j]; exact (evalSum_extVec hBsub (fun z => (outer x z).1) (vB j)).symm
          have hVeq : evalV outer x (U ∪ C) (vB j) = evalV outer x Y' (v j) := by
            rw [← hext j]; exact (evalSum_extVec hBsub (fun z => (outer x z).2) (vB j)).symm
          rw [hUeq, hVeq]; exact h1
        have hUaeq : ∀ j, evalU_at x (inner x a) (U ∪ C) (vB j) = evalUa inner x a Y' (v j) := by
          intro j
          rw [← hext j]; exact (evalSum_extVec hBsub (fun z => (inner x a z).1) (vB j)).symm
        have hVaeq : ∀ j, evalV_at x (inner x a) (U ∪ C) (vB j) = evalVa inner x a Y' (v j) := by
          intro j
          rw [← hext j]; exact (evalSum_extVec hBsub (fun z => (inner x a z).2) (vB j)).symm
        refine ⟨vB, hliB, hW, ?_, ?_⟩
        · intro j; rw [hUaeq j, hVaeq j]; exact heq_in j
        · rcases hVne with ⟨j, hj⟩
          exact ⟨j, by rw [hVaeq j]; exact hj⟩
    · intro C₁ hC₁ C₂ hC₂ heq
      have hsub_eq : mkSub C₁ = mkSub C₂ := by simpa using heq
      have hB : U ∪ C₁ = U ∪ C₂ := by
        rw [← hmk_val C₁ hC₁, ← hmk_val C₂ hC₂, hsub_eq]
      have hd1 : Disjoint U C₁ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.mp hC₁).1
      have hd2 : Disjoint U C₂ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.mp hC₂).1
      have h1 : (U ∪ C₁) \ U = C₁ := Finset.union_sdiff_cancel_left hd1
      have h2 : (U ∪ C₂) \ U = C₂ := Finset.union_sdiff_cancel_left hd2
      rw [← h1, ← h2, hB]
  calc 2 ^ (7 * t)
      ≤ Nat.choose (10 * t) cSize := hchoose_ge
    _ ≤ Nat.choose Rem.card cSize := Nat.choose_le_choose _ hRem_card
    _ = cands.card := (Finset.card_powersetCard _ _).symm
    _ ≤ (OddExtL2 outer inner x Y' (a, b)).card := hle

lemma odd_exp_lt {t : ℕ} (ht : 500 ≤ t) :
    1 + (dParam t + hParam t + dParam t * hParam t + dParam t) < 20000 * t ^ 2 := by
  unfold hParam dParam
  nlinarith

/-- Lemma 6.2: Given sparse `L1Set` and `L2Set`, there exists an odd-set coloring covering every
Case 1 and Case 2 request. -/
lemma exists_odd_colors {t : ℕ} [Fintype (Fm t)] [Fintype (Fr t)] (ht : 500 ≤ t)
    (outer : OuterTable t) (inner : InnerTable t)
    (hsparse : ∀ (x : Fin (NParam t)) (B : Finset (Suffix t x)), B.card ≤ hParam t →
      (L1Set outer inner x B).card ≤ RParam t * 2 ^ rParam t ∧
      (L2Set outer inner x B).card ≤ RParam t * 2 ^ tauParam t) :
    ∃ g : OddKey t → Color t,
      ∀ (x : Fin (NParam t)) (Y' : Finset (Suffix t x)), Y'.card ≤ hParam t →
        ∀ col : Color t,
          (2 ^ (41 * t) ≤ (OddExtL1 outer inner x Y' col).card →
            ∃ k ∈ OddExtL1 outer inner x Y' col, g k = col) ∧
          (2 ^ (7 * t) ≤ (OddExtL2 outer inner x Y' col).card →
            ∃ k ∈ OddExtL2 outer inner x Y' col, g k = col) := by
  have : ∀ k : OddKey t, Nonempty (ChoiceSpace outer inner k) := fun k =>
    ⟨(true, ⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  set K := 20000 * t ^ 2
  set Q1 := 2 * (RParam t * 2 ^ rParam t)
  set Q2 := 2 * (RParam t * 2 ^ tauParam t)
  have hQ1_pos : 1 ≤ Q1 := by
    have h1 : 0 < RParam t := by unfold RParam; omega
    have h2 : 0 < 2 ^ rParam t := by positivity
    exact Nat.succ_le_of_lt (by positivity)
  have hQ2_pos : 1 ≤ Q2 := by
    have h1 : 0 < RParam t := by unfold RParam; omega
    have h2 : 0 < 2 ^ tauParam t := by positivity
    exact Nat.succ_le_of_lt (by positivity)
  have hKQ1 : K * Q1 ≤ 2 ^ (41 * t) := by
    have hpoly := poly_le_two_pow t ht
    have heq : K * Q1 = (400000000 * t ^ 3) * 2 ^ (40 * t) := by
      simp only [K, Q1, RParam, rParam]
      ring
    rw [heq]
    calc (400000000 * t ^ 3) * 2 ^ (40 * t)
        ≤ 2 ^ t * 2 ^ (40 * t) := Nat.mul_le_mul_right _ hpoly
      _ = 2 ^ (41 * t) := by rw [← pow_add]; congr 1; omega
  have hKQ2 : K * Q2 ≤ 2 ^ (7 * t) := by
    have hpoly := poly_le_two_pow t ht
    have heq : K * Q2 = (400000000 * t ^ 3) * 2 ^ (3 * t) := by
      simp only [K, Q2, RParam, tauParam]
      ring
    rw [heq]
    calc (400000000 * t ^ 3) * 2 ^ (3 * t)
        ≤ 2 ^ t * 2 ^ (3 * t) := Nat.mul_le_mul_right _ hpoly
      _ = 2 ^ (4 * t) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (7 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let BadReq1 (req : SmallSuffixPair t × Color t)
      (f : ∀ k : OddKey t, ChoiceSpace outer inner k) : Prop :=
    2 ^ (41 * t) ≤ (OddExtL1 outer inner req.1.1 req.1.2.1 req.2).card ∧
      ∀ k ∈ OddExtL1 outer inner req.1.1 req.1.2.1 req.2, pickColor outer inner k (f k) ≠ req.2
  let BadReq2 (req : SmallSuffixPair t × Color t)
      (f : ∀ k : OddKey t, ChoiceSpace outer inner k) : Prop :=
    2 ^ (7 * t) ≤ (OddExtL2 outer inner req.1.1 req.1.2.1 req.2).card ∧
      ∀ k ∈ OddExtL2 outer inner req.1.1 req.1.2.1 req.2, pickColor outer inner k (f k) ≠ req.2
  let BadAll (f : ∀ k : OddKey t, ChoiceSpace outer inner k) : Prop :=
    ∃ req ∈ (Finset.univ : Finset (SmallSuffixPair t × Color t)), BadReq1 req f ∨ BadReq2 req f
  suffices hlt : frac BadAll < 1 by
    obtain ⟨f, hf⟩ := exists_not_of_frac_lt_one hlt
    refine ⟨fun k => pickColor outer inner k (f k), fun x Y' hY' col => ?_⟩
    have hnot : ¬ (BadReq1 (⟨x, ⟨Y', hY'⟩⟩, col) f ∨ BadReq2 (⟨x, ⟨Y', hY'⟩⟩, col) f) :=
      fun h => hf ⟨(⟨x, ⟨Y', hY'⟩⟩, col), Finset.mem_univ _, h⟩
    constructor
    · intro hcard
      by_contra hnone
      push Not at hnone
      exact hnot (Or.inl ⟨hcard, hnone⟩)
    · intro hcard
      by_contra hnone
      push Not at hnone
      exact hnot (Or.inr ⟨hcard, hnone⟩)
  have hper1 : ∀ req : SmallSuffixPair t × Color t,
      frac (BadReq1 req) ≤ (1 / 2 : ℝ) ^ K := by
    intro req
    set S := OddExtL1 outer inner req.1.1 req.1.2.1 req.2
    by_cases hcard : 2 ^ (41 * t) ≤ S.card
    · calc frac (BadReq1 req)
          ≤ frac (fun f : (∀ k : OddKey t, ChoiceSpace outer inner k) =>
              ∀ k ∈ S, pickColor outer inner k (f k) ≠ req.2) :=
            frac_mono (fun _ hf => hf.2)
        _ = ∏ k ∈ S, frac (fun ch : ChoiceSpace outer inner k =>
              pickColor outer inner k ch ≠ req.2) :=
            @frac_pi_all (OddKey t) _ (fun k => ChoiceSpace outer inner k) _ _ S
              (fun k ch => pickColor outer inner k ch ≠ req.2)
        _ ≤ ∏ _k ∈ S, (1 - (1 : ℝ) / (Q1 : ℝ)) := by
            refine prod_le_prod_nonneg S _ _ (fun k _ => frac_nonneg _) (fun k hk => ?_)
            have hcol : req.2 ∈ L1Set outer inner k.1 k.2.1 := (Finset.mem_filter.mp hk).2.2.2
            exact frac_miss_L1 outer inner k (hsparse k.1 k.2.1 k.2.2.2).1 hcol
        _ = (1 - (1 : ℝ) / (Q1 : ℝ)) ^ S.card := by rw [Finset.prod_const]
        _ ≤ (1 / 2 : ℝ) ^ K := one_sub_inv_pow_mul_le Q1 K S.card hQ1_pos (hKQ1.trans hcard)
    · have hzero : frac (BadReq1 req) = 0 := by
        rw [frac_eq_filter]
        have hempty : Finset.univ.filter (BadReq1 req) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro f _ hf
          exact hcard hf.1
        rw [hempty]; simp
      rw [hzero]; positivity
  have hper2 : ∀ req : SmallSuffixPair t × Color t,
      frac (BadReq2 req) ≤ (1 / 2 : ℝ) ^ K := by
    intro req
    set S := OddExtL2 outer inner req.1.1 req.1.2.1 req.2
    by_cases hcard : 2 ^ (7 * t) ≤ S.card
    · calc frac (BadReq2 req)
          ≤ frac (fun f : (∀ k : OddKey t, ChoiceSpace outer inner k) =>
              ∀ k ∈ S, pickColor outer inner k (f k) ≠ req.2) :=
            frac_mono (fun _ hf => hf.2)
        _ = ∏ k ∈ S, frac (fun ch : ChoiceSpace outer inner k =>
              pickColor outer inner k ch ≠ req.2) :=
            @frac_pi_all (OddKey t) _ (fun k => ChoiceSpace outer inner k) _ _ S
              (fun k ch => pickColor outer inner k ch ≠ req.2)
        _ ≤ ∏ _k ∈ S, (1 - (1 : ℝ) / (Q2 : ℝ)) := by
            refine prod_le_prod_nonneg S _ _ (fun k _ => frac_nonneg _) (fun k hk => ?_)
            have hcol : req.2 ∈ L2Set outer inner k.1 k.2.1 := (Finset.mem_filter.mp hk).2.2.2
            exact frac_miss_L2 outer inner k (hsparse k.1 k.2.1 k.2.2.2).2 hcol
        _ = (1 - (1 : ℝ) / (Q2 : ℝ)) ^ S.card := by rw [Finset.prod_const]
        _ ≤ (1 / 2 : ℝ) ^ K := one_sub_inv_pow_mul_le Q2 K S.card hQ2_pos (hKQ2.trans hcard)
    · have hzero : frac (BadReq2 req) = 0 := by
        rw [frac_eq_filter]
        have hempty : Finset.univ.filter (BadReq2 req) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro f _ hf
          exact hcard hf.1
        rw [hempty]; simp
      rw [hzero]; positivity
  refine lt_one_of_le_two_pow_mul_half_pow ?_ (odd_exp_lt ht)
  calc frac BadAll
      ≤ ∑ req ∈ (Finset.univ : Finset (SmallSuffixPair t × Color t)),
          frac (fun f => BadReq1 req f ∨ BadReq2 req f) :=
        frac_exists_le Finset.univ _
    _ ≤ ∑ _req ∈ (Finset.univ : Finset (SmallSuffixPair t × Color t)), (2 * (1 / 2 : ℝ) ^ K) := by
        refine Finset.sum_le_sum (fun req _ => ?_)
        calc frac (fun f => BadReq1 req f ∨ BadReq2 req f)
            ≤ frac (BadReq1 req) + frac (BadReq2 req) := frac_or_le _ _
          _ ≤ (1 / 2 : ℝ) ^ K + (1 / 2 : ℝ) ^ K := add_le_add (hper1 req) (hper2 req)
          _ = 2 * (1 / 2 : ℝ) ^ K := by ring
    _ = ((2 * Fintype.card (SmallSuffixPair t × Color t) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ K := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (2 : ℝ) ^ (1 + (dParam t + hParam t + dParam t * hParam t + dParam t)) *
          (1 / 2 : ℝ) ^ (20000 * t ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hle : 2 * Fintype.card (SmallSuffixPair t × Color t) ≤
            2 ^ (1 + (dParam t + hParam t + dParam t * hParam t + dParam t)) := by
          rw [Fintype.card_prod, card_Color (by omega)]
          calc 2 * (Fintype.card (SmallSuffixPair t) * NParam t)
              ≤ 2 * (2 ^ (dParam t + hParam t + dParam t * hParam t) * 2 ^ dParam t) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (card_smallSuffixPair_le (by omega)))
            _ = 2 ^ (1 + (dParam t + hParam t + dParam t * hParam t + dParam t)) := by
                rw [← pow_add, ← pow_succ']
                congr 1; omega
        exact_mod_cast hle

/-! ## Section 7: Final Covering Coloring and Refutation of Erdős Problem 624 -/

/-- Reconstruct the subset `S = {x} ∪ B` of `Fin (NParam t)` from `x` and `B ⊆ Suffix t x`. -/
def mkSuffixSet {t : ℕ} (x : Fin (NParam t)) (B : Finset (Suffix t x)) :
    Finset (Fin (NParam t)) :=
  insert x (B.image Subtype.val)

lemma mkSuffixSet_nonempty {t : ℕ} (x : Fin (NParam t)) (B : Finset (Suffix t x)) :
    (mkSuffixSet x B).Nonempty :=
  ⟨x, Finset.mem_insert_self x _⟩

lemma mkSuffixSet_min' {t : ℕ} (x : Fin (NParam t)) (B : Finset (Suffix t x)) :
    (mkSuffixSet x B).min' (mkSuffixSet_nonempty x B) = x := by
  rw [Finset.min'_eq_iff]
  refine ⟨Finset.mem_insert_self x _, fun y hy => ?_⟩
  rcases Finset.mem_insert.mp hy with rfl | hyB
  · exact le_rfl
  · rcases Finset.mem_image.mp hyB with ⟨z, _, rfl⟩
    exact le_of_lt z.2

lemma suffixOf_mkSuffixSet {t : ℕ} (x : Fin (NParam t)) (B : Finset (Suffix t x)) :
    suffixOf (mkSuffixSet x B) x = B := by
  ext z
  simp only [suffixOf, mkSuffixSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  have hne : z.1 ≠ x := ne_of_gt z.2
  simp only [hne, false_or]
  exact mem_image_val_iff z

lemma mkSuffixSet_subset_of_subset_suffixOf {t : ℕ} {Y : Finset (Fin (NParam t))}
    {x : Fin (NParam t)} (hx : x ∈ Y) {B : Finset (Suffix t x)} (hB : B ⊆ suffixOf Y x) :
    mkSuffixSet x B ⊆ Y := by
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hyB
  · exact hx
  · rcases Finset.mem_image.mp hyB with ⟨z, hz, rfl⟩
    exact (Finset.mem_filter.mp (hB hz)).2

/-- Main constant-gap theorem: for every `t ≥ 500`, there exists a coloring of subsets of
`Fin (2^(100*t))` that is surjective on the powerset of every `(100*t + 1217)`-element subset. -/
lemma exists_covering_coloring (t : ℕ) (ht : 500 ≤ t) :
    ∃ f : Finset (Fin (NParam t)) → Fin (NParam t),
      ∀ Y : Finset (Fin (NParam t)), hParam t ≤ Y.card →
        Y.powerset.image f = Finset.univ := by
  let _ : Fintype (Fm t) := Fintype.ofFinite (Fm t)
  let _ : Fintype (Fr t) := Fintype.ofFinite (Fr t)
  obtain ⟨outer, houter⟩ := exists_good_outer (t := t) ht
  obtain ⟨inner, hinner⟩ := exists_good_inner (t := t) ht outer
  obtain ⟨g, hg⟩ := exists_odd_colors (t := t) ht outer inner hinner
  let colAt (x : Fin (NParam t)) (B : Finset (Suffix t x)) : Color t :=
    if hodd : Odd B.card ∧ B.card ≤ hParam t then
      g ⟨x, ⟨B, hodd⟩⟩
    else
      let w1 : B → F2 := fun _ => 1
      let a := evalU outer x B w1 / evalV outer x B w1
      let b := evalUa inner x a B w1 / evalVa inner x a B w1
      (a, b)
  let colFun : Finset (Fin (NParam t)) → Color t := fun S =>
    if hS : S.Nonempty then colAt (S.min' hS) (suffixOf S (S.min' hS)) else (0, 0)
  have hcolFun_mk : ∀ (x : Fin (NParam t)) (B : Finset (Suffix t x)),
      colFun (mkSuffixSet x B) = colAt x B := by
    intro x B
    have hSne : (mkSuffixSet x B).Nonempty := mkSuffixSet_nonempty x B
    have hmin : (mkSuffixSet x B).min' hSne = x := mkSuffixSet_min' x B
    change (if hS : (mkSuffixSet x B).Nonempty then
        colAt ((mkSuffixSet x B).min' hS) (suffixOf (mkSuffixSet x B) ((mkSuffixSet x B).min' hS))
      else (0, 0)) = colAt x B
    simp only [hSne, ↓reduceDIte]
    have hgen : ∀ (x' : Fin (NParam t)), x' = x →
        colAt x' (suffixOf (mkSuffixSet x B) x') = colAt x B := by
      intro x' hx'
      subst hx'
      rw [suffixOf_mkSuffixSet]
    exact hgen ((mkSuffixSet x B).min' hSne) hmin
  let e : Color t ≃ Fin (NParam t) := Fintype.equivFinOfCardEq (card_Color (by omega))
  refine ⟨fun S => e (colFun S), fun Y hY => ?_⟩
  ext y
  simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_univ, iff_true]
  obtain ⟨Y0, hY0sub, hY0card⟩ := Finset.exists_subset_card_eq hY
  obtain ⟨x, hxY0, hgood, hlo, hhi⟩ := houter Y0 hY0card
  set Y' := suffixOf Y0 x
  rcases hcol_def : e.symm y with ⟨a, b⟩
  have hcol_eq : e (a, b) = y := by rw [← hcol_def, e.apply_symm_apply]
  rcases prop_4_1 ht outer inner x Y' hlo hhi a b with
    ⟨w, hw_ne, heven, hVne, ha_eq, hVane, hb_eq⟩ |
    ⟨w, hw_ne, heven, hsupp, hout, hUa0, hVa0⟩ |
    ⟨v, hli, hvW, hsupp, heq_in, hVne⟩
  · -- Hit case: even-cardinality support `B = vecSupp w`
    let B : Finset (Suffix t x) := (vecSupp w).image Subtype.val
    have hBsub : B ⊆ Y' := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨z', _, rfl⟩
      exact z'.2
    have hBcard : B.card = (vecSupp w).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hnot_odd : ¬ (Odd B.card ∧ B.card ≤ hParam t) := by
      intro ⟨hodd, _⟩
      rw [hBcard] at hodd
      exact (Nat.not_odd_iff_even.mpr heven) hodd
    let w1 : B → F2 := fun _ => 1
    have hext : extVec hBsub w1 = w := by
      ext z
      by_cases hz : z.1 ∈ B
      · simp only [extVec, LinearMap.coe_mk, AddHom.coe_mk, hz, ↓reduceDIte, w1]
        rcases Finset.mem_image.mp hz with ⟨z', hz', hval⟩
        have hz_eq : z' = z := Subtype.ext hval
        rw [hz_eq] at hz'
        have hne : w z ≠ 0 := (Finset.mem_filter.mp hz').2
        exact ((f2_eq_zero_or_one (w z)).resolve_left hne).symm
      · simp only [extVec, LinearMap.coe_mk, AddHom.coe_mk, hz, ↓reduceDIte]
        by_contra hne
        have hzB : z.1 ∈ B := Finset.mem_image.mpr
          ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩, rfl⟩
        exact hz hzB
    have hUeq : evalU outer x B w1 = evalU outer x Y' w := by
      rw [← hext]; exact (evalSum_extVec hBsub (fun z => (outer x z).1) w1).symm
    have hVeq : evalV outer x B w1 = evalV outer x Y' w := by
      rw [← hext]; exact (evalSum_extVec hBsub (fun z => (outer x z).2) w1).symm
    have hUaeq : evalUa inner x a B w1 = evalUa inner x a Y' w := by
      rw [← hext]; exact (evalSum_extVec hBsub (fun z => (inner x a z).1) w1).symm
    have hVaeq : evalVa inner x a B w1 = evalVa inner x a Y' w := by
      rw [← hext]; exact (evalSum_extVec hBsub (fun z => (inner x a z).2) w1).symm
    let S := mkSuffixSet x B
    have hSsub : S ⊆ Y := (mkSuffixSet_subset_of_subset_suffixOf hxY0 hBsub).trans hY0sub
    refine ⟨S, hSsub, ?_⟩
    have hcolS : colFun S = (a, b) := by
      rw [hcolFun_mk]
      simp only [colAt, hnot_odd, ↓reduceDIte]
      have ha1 : evalU outer x B w1 / evalV outer x B w1 = a := by rw [hUeq, hVeq, ha_eq]
      ext
      · exact ha1
      · change evalUa inner x (evalU outer x B w1 / evalV outer x B w1) B w1 /
            evalVa inner x (evalU outer x B w1 / evalV outer x B w1) B w1 = b
        rw [ha1, hUaeq, hVaeq, hb_eq]
    rw [hcolS, hcol_eq]
  · -- Case 1: odd extensions in `L1Set`
    have hcnt := lemma_6_1_case1 ht outer inner x Y' hgood hlo hhi a b w hw_ne heven hsupp hout hUa0 hVa0
    obtain ⟨k, hkmem, hgk⟩ := (hg x Y' hhi (a, b)).1 hcnt
    rcases k with ⟨xk, ⟨B, hodd, hle⟩⟩
    rcases (Finset.mem_filter.mp hkmem).2 with ⟨hkx, hBim, _⟩
    dsimp only at hkx hBim
    cases hkx
    have hBsub : B ⊆ Y' := fun z hz => (mem_image_val_iff z).mp (hBim z hz)
    let S := mkSuffixSet x B
    have hSsub : S ⊆ Y := (mkSuffixSet_subset_of_subset_suffixOf hxY0 hBsub).trans hY0sub
    refine ⟨S, hSsub, ?_⟩
    have hcolS : colFun S = (a, b) := by
      rw [hcolFun_mk]
      simp only [colAt, hodd, hle, and_self, ↓reduceDIte]
      exact hgk
    rw [hcolS, hcol_eq]
  · -- Case 2: odd extensions in `L2Set`
    have hcnt := lemma_6_1_case2 ht outer inner x Y' hgood hlo hhi a b v hli hvW hsupp heq_in hVne
    obtain ⟨k, hkmem, hgk⟩ := (hg x Y' hhi (a, b)).2 hcnt
    rcases k with ⟨xk, ⟨B, hodd, hle⟩⟩
    rcases (Finset.mem_filter.mp hkmem).2 with ⟨hkx, hBim, _⟩
    dsimp only at hkx hBim
    cases hkx
    have hBsub : B ⊆ Y' := fun z hz => (mem_image_val_iff z).mp (hBim z hz)
    let S := mkSuffixSet x B
    have hSsub : S ⊆ Y := (mkSuffixSet_subset_of_subset_suffixOf hxY0 hBsub).trans hY0sub
    refine ⟨S, hSsub, ?_⟩
    have hcolS : colFun S = (a, b) := by
      rw [hcolFun_mk]
      simp only [colAt, hodd, hle, and_self, ↓reduceDIte]
      exact hgk
    rw [hcolS, hcol_eq]

end MainConstruction

end

end Erdos624Refute

theorem Conjectures.Cuts.Refute968711ee827b63182e9c627b : ¬ (open Filter Finset in
let ExistsEventuallySurjective (n m : ℕ) : Prop :=
  ∃ (f : Finset (Fin n) → Fin n),
    ∀ (Y : Finset (Fin n)), #Y ≥ m →
      Y.powerset.image f = Finset.univ;
let H (n : ℕ) : ℕ :=
  if 0 < n then
    sInf {m : ℕ | ExistsEventuallySurjective n m}
  else 0;
atTop.Tendsto (fun n : ℕ => H n - Real.logb 2 (n : ℝ)) atTop) := by
  intro hlim
  have hev := (Filter.tendsto_atTop.mp hlim) (1218 : ℝ)
  rcases Filter.eventually_atTop.mp hev with ⟨N0, hN0⟩
  let t : ℕ := max 500 N0
  have ht500 : 500 ≤ t := le_max_left 500 N0
  have htN0 : N0 ≤ t := le_max_right 500 N0
  let n : ℕ := Erdos624Refute.NParam t
  have hn_ge : N0 ≤ n := by
    have h1 : t < 2 ^ (100 * t) := by
      calc t < 2 ^ t := Nat.lt_two_pow_self
        _ ≤ 2 ^ (100 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    change N0 ≤ 2 ^ (100 * t)
    omega
  have hlo : (1218 : ℝ) ≤
      ((if 0 < n then
          sInf {m : ℕ | ∃ (f : Finset (Fin n) → Fin n),
            ∀ (Y : Finset (Fin n)), Y.card ≥ m → Y.powerset.image f = Finset.univ}
        else 0 : ℕ) : ℝ) - Real.logb 2 (n : ℝ) := hN0 n hn_ge
  have hn_pos : 0 < n := by
    change 0 < 2 ^ (100 * t)
    positivity
  simp only [hn_pos, ↓reduceIte] at hlo
  have hcov : ∃ (f : Finset (Fin n) → Fin n),
      ∀ (Y : Finset (Fin n)), Y.card ≥ Erdos624Refute.hParam t →
        Y.powerset.image f = Finset.univ :=
    Erdos624Refute.exists_covering_coloring t ht500
  have hH_le :
      sInf {m : ℕ | ∃ (f : Finset (Fin n) → Fin n),
        ∀ (Y : Finset (Fin n)), Y.card ≥ m → Y.powerset.image f = Finset.univ} ≤
      Erdos624Refute.hParam t :=
    Nat.sInf_le hcov
  have hH_real :
      ((sInf {m : ℕ | ∃ (f : Finset (Fin n) → Fin n),
        ∀ (Y : Finset (Fin n)), Y.card ≥ m → Y.powerset.image f = Finset.univ} : ℕ) : ℝ) ≤
      (100 * t : ℝ) + 1217 := by
    have h1 : ((sInf {m : ℕ | ∃ (f : Finset (Fin n) → Fin n),
          ∀ (Y : Finset (Fin n)), Y.card ≥ m → Y.powerset.image f = Finset.univ} : ℕ) : ℝ) ≤
        ((Erdos624Refute.hParam t : ℕ) : ℝ) := by exact_mod_cast hH_le
    have h2 : ((Erdos624Refute.hParam t : ℕ) : ℝ) = (100 * t : ℝ) + 1217 := by
      unfold Erdos624Refute.hParam Erdos624Refute.dParam
      push_cast
      ring
    linarith
  have hlog : Real.logb 2 (n : ℝ) = (100 * t : ℝ) := by
    have hn_eq : (n : ℝ) = (2 : ℝ) ^ (100 * t) := by
      change ((2 ^ (100 * t) : ℕ) : ℝ) = (2 : ℝ) ^ (100 * t)
      push_cast
      rfl
    rw [hn_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    push_cast
    rfl
  linarith
