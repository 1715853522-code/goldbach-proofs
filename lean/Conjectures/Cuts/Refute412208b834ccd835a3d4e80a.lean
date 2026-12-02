import Mathlib

namespace Erdos579Refute

noncomputable section

open scoped BigOperators Classical
open Finset

/-! ## Shared Core Definitions & Inter-Module Interface -/

structure FiniteProb (X : Type*) [Fintype X] where
  weight : X → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  sum_one : ∑ x, weight x = 1

namespace FiniteProb

def expect {X : Type*} [Fintype X] (μ : FiniteProb X) (f : X → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

def event {X : Type*} [Fintype X] (μ : FiniteProb X) (P : X → Prop) : ℝ :=
  μ.expect (fun x => if P x then 1 else 0)

def uniform (X : Type*) [Fintype X] [Nonempty X] : FiniteProb X where
  weight _ := (Fintype.card X : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact mul_inv_cancel₀ hpos

def bernoulli (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : FiniteProb Bool where
  weight b := if b then q else 1 - q
  nonneg b := by cases b <;> dsimp <;> linarith
  sum_one := by simp

def prod {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : FiniteProb X) (ν : FiniteProb Y) : FiniteProb (X × Y) where
  weight p := μ.weight p.1 * ν.weight p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_one, mul_one]
    exact μ.sum_one

def pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, FiniteProb (X i)) : FiniteProb (∀ i, X i) where
  weight f := ∏ i, (μ i).weight (f i)
  nonneg f := Finset.prod_nonneg (fun i _ => (μ i).nonneg (f i))
  sum_one := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp [fun i => (μ i).sum_one]

lemma expect_nonneg {X : Type*} [Fintype X] (μ : FiniteProb X) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ μ.expect f :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (hf x))

lemma expect_mono {X : Type*} [Fintype X] (μ : FiniteProb X) {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) : μ.expect f ≤ μ.expect g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))

lemma expect_const {X : Type*} [Fintype X] (μ : FiniteProb X) (c : ℝ) :
    μ.expect (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, μ.sum_one, one_mul]

lemma expect_add {X : Type*} [Fintype X] (μ : FiniteProb X) (f g : X → ℝ) :
    μ.expect (fun x => f x + g x) = μ.expect f + μ.expect g := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expect_const_mul {X : Type*} [Fintype X] (μ : FiniteProb X) (c : ℝ) (f : X → ℝ) :
    μ.expect (fun x => c * f x) = c * μ.expect f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => by ring)

lemma event_le_of_imp {X : Type*} [Fintype X] (μ : FiniteProb X) {P Q : X → Prop}
    (h : ∀ x, P x → Q x) : μ.event P ≤ μ.event Q := by
  apply expect_mono
  intro x
  by_cases hP : P x
  · simp [hP, h x hP]
  · simp only [hP, ↓reduceIte]
    split_ifs <;> norm_num

lemma exists_outside_event {X : Type*} [Fintype X] (μ : FiniteProb X) {P : X → Prop}
    (hlt : μ.event P < 1) : ∃ x : X, ¬ P x := by
  by_contra hall
  push Not at hall
  have h1 : μ.event P = 1 := by
    unfold event expect
    have : ∀ x : X, μ.weight x * (if P x then (1 : ℝ) else 0) = μ.weight x := by
      intro x; simp [hall x]
    simp_rw [this]
    exact μ.sum_one
  linarith

lemma markov {X : Type*} [Fintype X] (μ : FiniteProb X) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    μ.event (fun x => t ≤ f x) ≤ μ.expect f / t := by
  rw [le_div_iff₀ ht, mul_comm, event, ← expect_const_mul]
  apply expect_mono
  intro x
  by_cases h : t ≤ f x
  · simp [h]
  · simp [h, hf x]

lemma event_or_le {X : Type*} [Fintype X] (μ : FiniteProb X) (P Q : X → Prop) :
    μ.event (fun x => P x ∨ Q x) ≤ μ.event P + μ.event Q := by
  unfold event
  rw [← expect_add]
  apply expect_mono
  intro x
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ]

lemma event_exists_le {X ι : Type*} [Fintype X] (μ : FiniteProb X) (S : Finset ι)
    (P : ι → X → Prop) :
    μ.event (fun x => ∃ i ∈ S, P i x) ≤ ∑ i ∈ S, μ.event (P i) := by
  unfold event expect
  have hswap : ∑ i ∈ S, ∑ x : X, μ.weight x * (if P i x then (1 : ℝ) else 0) =
      ∑ x : X, μ.weight x * ∑ i ∈ S, (if P i x then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (μ.nonneg x))
  by_cases hex : ∃ i ∈ S, P i x
  · simp only [hex, ↓reduceIte]
    rcases hex with ⟨i₀, hi₀, hPi₀⟩
    have hle := Finset.single_le_sum (f := fun i => if P i x then (1 : ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) hi₀
    simpa [hPi₀] using hle
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)

end FiniteProb

/-- Biased product distribution `μ_q` on Boolean masks `B → Bool`. -/
def biasMaskLaw {B : Type*} [Fintype B] (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    FiniteProb (B → Bool) :=
  FiniteProb.pi (fun _ : B => FiniteProb.bernoulli q hq0 hq1)

/-- Single-coordinate disjoint pair law on `Bool × Bool` with marginals `Ber(q)` and
zero mass on `(true, true)`. -/
def disjointPairBitLaw (q : ℝ) (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2) :
    FiniteProb (Bool × Bool) where
  weight p :=
    match p with
    | (false, false) => 1 - 2 * q
    | (true, false) => q
    | (false, true) => q
    | (true, true) => 0
  nonneg p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> dsimp <;> linarith
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp
    ring

/-- Deterministic point mass on `Bool × Bool` at `(b, b)`. -/
def diagBitLaw (b : Bool) : FiniteProb (Bool × Bool) where
  weight p := if p = (b, b) then 1 else 0
  nonneg p := by split_ifs <;> norm_num
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    cases b <;> simp

/-- Residual disjoint pair law on `(B → Bool) × (B → Bool)`: agrees with `(z b, z b)` on `J`,
and is independent `disjointPairBitLaw q` outside `J`. -/
def biasResidualPairLaw {B : Type*} [Fintype B]
    (q : ℝ) (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2) (J : Finset B) (z : B → Bool) :
    FiniteProb ((B → Bool) × (B → Bool)) where
  weight p :=
    ∏ b : B,
      if b ∈ J then (diagBitLaw (z b)).weight (p.1 b, p.2 b)
      else (disjointPairBitLaw q hq0 hq2).weight (p.1 b, p.2 b)
  nonneg p := by
    refine Finset.prod_nonneg (fun b _ => ?_)
    split_ifs
    · exact (diagBitLaw (z b)).nonneg _
    · exact (disjointPairBitLaw q hq0 hq2).nonneg _
  sum_one := by
    let e : ((B → Bool) × (B → Bool)) ≃ (B → Bool × Bool) :=
      { toFun := fun p b => (p.1 b, p.2 b)
        invFun := fun g => (fun b => (g b).1, fun b => (g b).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let μ := FiniteProb.pi (fun b : B =>
      if b ∈ J then diagBitLaw (z b) else disjointPairBitLaw q hq0 hq2)
    have hsum : ∑ p : (B → Bool) × (B → Bool),
        (∏ b : B, if b ∈ J then (diagBitLaw (z b)).weight (p.1 b, p.2 b)
          else (disjointPairBitLaw q hq0 hq2).weight (p.1 b, p.2 b)) =
        ∑ g : B → Bool × Bool, μ.weight g := by
      refine Fintype.sum_equiv e _ _ (fun p => ?_)
      simp only [μ, FiniteProb.pi, e, Equiv.coe_fn_mk]
      refine Finset.prod_congr rfl (fun b _ => ?_)
      split_ifs <;> rfl
    rw [hsum]
    exact μ.sum_one

/-- Abstract stage data produced by the hypercube Cayley stage (Module 3) and consumed by
the masked compatibility + random realization + octahedron exclusion stages (Modules 4-6). -/
structure StageData where
  B : Type
  instFintype : Fintype B
  instNonempty : Nonempty B
  HB : SimpleGraph B
  triangleFree : ∀ u v w : B, ¬ (HB.Adj u v ∧ HB.Adj v w ∧ HB.Adj u w)
  commonCenters_le : ∀ w z : B, w ≠ z →
    ((@Finset.univ B instFintype).filter (fun b : B => HB.Adj b w ∧ HB.Adj b z)).card ≤ 2
  cap : B → B → Prop
  cap_mass : ∀ b : B,
    (((@Finset.univ B instFintype).filter (fun a : B => cap a b)).card : ℝ) /
      (@Fintype.card B instFintype : ℝ) ≥ 3 / 32
  star_mass_bound : ℝ
  star_mass_nonneg : 0 ≤ star_mass_bound
  star_mass : ∀ b w : B, HB.Adj b w →
    (((@Finset.univ B instFintype).filter (fun a : B => cap a b ∧ cap a w)).card : ℝ) /
      (@Fintype.card B instFintype : ℝ) ≤ star_mass_bound
  indep_ratio : ℝ
  indep_ratio_nonneg : 0 ≤ indep_ratio
  indep_le : (HB.indepNum : ℝ) ≤ indep_ratio * (@Fintype.card B instFintype : ℝ)

/-- Interface Statement 1 (proved in Part A, consumed in Part B). -/
def MaskCorrelationProp : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (R : ℕ) (d : ℝ), 0 < d ∧
      ∀ {B : Type*} [Fintype B] (f : (B → Bool) → ℝ),
        (∀ γ, 0 ≤ f γ ∧ f γ ≤ 1) →
        (∀ γ₁ γ₂, γ₁ ≤ γ₂ → f γ₁ ≤ f γ₂) →
        (∀ (q : ℝ) (hq0 : 1 / 4 ≤ q) (hq2 : q ≤ 2 / 5)
           (J : Finset B) (z : B → Bool), J.card ≤ R →
             (biasResidualPairLaw q (by linarith) (by linarith) J z).expect
               (fun p => f p.1 * f p.2) ≤ d) →
        (biasMaskLaw (1 / 4) (by norm_num) (by norm_num)).expect f < ε

/-- Interface Statement 2 (proved in Part A, consumed in Part B). -/
def ExistsStageProp : Prop :=
  ∀ η₀ r₀ : ℝ, 0 < η₀ → 0 < r₀ →
    ∃ S : StageData,
      1 / (@Fintype.card S.B S.instFintype : ℝ) ≤ η₀ ∧
      S.star_mass_bound ≤ η₀ ∧
      S.indep_ratio ≤ r₀


namespace PartA

/-! ## Module 1: Boolean Fourier Analysis, Reverse Bonami-Beckner, Hypercontractivity, and Uniform Friedgut -/

abbrev BoolCube (n : ℕ) := Fin n → Bool

def boolSign (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma boolSign_false : boolSign false = 1 := rfl
@[simp] lemma boolSign_true : boolSign true = -1 := rfl

lemma boolSign_sq (b : Bool) : (boolSign b) ^ 2 = 1 := by
  cases b <;> norm_num

lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num

lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num

def cubeExpect {n : ℕ} (f : BoolCube n → ℝ) : ℝ :=
  ((2 : ℝ)⁻¹) ^ n * ∑ x : BoolCube n, f x

def cubeInner {n : ℕ} (f g : BoolCube n → ℝ) : ℝ :=
  cubeExpect (fun x => f x * g x)

def chi {n : ℕ} (S : Finset (Fin n)) (x : BoolCube n) : ℝ :=
  ∏ i ∈ S, boolSign (x i)

def fourierCoeff {n : ℕ} (f : BoolCube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  cubeInner f (chi S)

def noiseOp {n : ℕ} (ρ : ℝ) (f : BoolCube n → ℝ) (x : BoolCube n) : ℝ :=
  ∑ S : Finset (Fin n), ρ ^ S.card * fourierCoeff f S * chi S x

def pMean {n : ℕ} (p : ℝ) (f : BoolCube n → ℝ) : ℝ :=
  (cubeExpect (fun x => (f x) ^ p)) ^ (1 / p)

def cubeInf {n : ℕ} (i : Fin n) (h : BoolCube n → Bool) : ℝ :=
  cubeExpect (fun x => if h x ≠ h (Function.update x i !(x i)) then 1 else 0)

def totalInf {n : ℕ} (h : BoolCube n → Bool) : ℝ :=
  ∑ i : Fin n, cubeInf i h

def DependsOn {n : ℕ} (g : BoolCube n → Bool) (J : Finset (Fin n)) : Prop :=
  ∀ x y : BoolCube n, (∀ i ∈ J, x i = y i) → g x = g y

lemma cubeExpect_zero (f : BoolCube 0 → ℝ) :
    cubeExpect f = f Fin.elim0 := by
  unfold cubeExpect
  simp only [pow_zero, one_mul]
  rw [Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

lemma cubeExpect_succ {n : ℕ} (f : BoolCube (n + 1) → ℝ) :
    cubeExpect f =
      (cubeExpect (fun y => f (Fin.cons false y)) +
       cubeExpect (fun y => f (Fin.cons true y))) / 2 := by
  unfold cubeExpect
  have hsum : ∑ x : BoolCube (n + 1), f x =
      ∑ p : Bool × BoolCube n, f (Fin.cons p.1 p.2) := by
    symm
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) _ _ (fun p => rfl)
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

lemma cubeExpect_const {n : ℕ} (c : ℝ) : cubeExpect (n := n) (fun _ => c) = c := by
  unfold cubeExpect
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ← mul_pow]
  norm_num

lemma cubeExpect_nonneg {n : ℕ} {f : BoolCube n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ cubeExpect f := by
  unfold cubeExpect
  exact mul_nonneg (pow_nonneg (by norm_num) _) (Finset.sum_nonneg (fun x _ => hf x))

lemma cubeExpect_mono {n : ℕ} {f g : BoolCube n → ℝ} (h : ∀ x, f x ≤ g x) :
    cubeExpect f ≤ cubeExpect g := by
  unfold cubeExpect
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h x)) (pow_nonneg (by norm_num) _)

lemma cubeExpect_add {n : ℕ} (f g : BoolCube n → ℝ) :
    cubeExpect (fun x => f x + g x) = cubeExpect f + cubeExpect g := by
  unfold cubeExpect
  rw [Finset.sum_add_distrib, mul_add]

lemma cubeExpect_sub {n : ℕ} (f g : BoolCube n → ℝ) :
    cubeExpect (fun x => f x - g x) = cubeExpect f - cubeExpect g := by
  unfold cubeExpect
  rw [Finset.sum_sub_distrib, mul_sub]

lemma cubeExpect_const_mul {n : ℕ} (c : ℝ) (f : BoolCube n → ℝ) :
    cubeExpect (fun x => c * f x) = c * cubeExpect f := by
  unfold cubeExpect
  rw [← Finset.mul_sum]
  ring

lemma cubeExpect_sum {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → BoolCube n → ℝ) :
    cubeExpect (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, cubeExpect (f i) := by
  unfold cubeExpect
  rw [Finset.sum_comm, Finset.mul_sum]

lemma cubeExpect_cauchy_schwarz {n : ℕ} (f g : BoolCube n → ℝ) :
    (cubeExpect (fun x => f x * g x)) ^ 2 ≤
      cubeExpect (fun x => (f x) ^ 2) * cubeExpect (fun x => (g x) ^ 2) := by
  unfold cubeExpect
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BoolCube n)) f g
  have h2 : (0 : ℝ) ≤ (((2 : ℝ)⁻¹) ^ n) ^ 2 := sq_nonneg _
  calc (((2 : ℝ)⁻¹) ^ n * ∑ x, f x * g x) ^ 2
      = (((2 : ℝ)⁻¹) ^ n) ^ 2 * (∑ x, f x * g x) ^ 2 := by ring
    _ ≤ (((2 : ℝ)⁻¹) ^ n) ^ 2 * ((∑ x, (f x) ^ 2) * (∑ x, (g x) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs h2
    _ = (((2 : ℝ)⁻¹) ^ n * ∑ x, (f x) ^ 2) * (((2 : ℝ)⁻¹) ^ n * ∑ x, (g x) ^ 2) := by ring

lemma chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : BoolCube n) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have h1 : ∏ i ∈ S, boolSign (x i) =
      (∏ i ∈ S \ T, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i)) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have h2 : ∏ i ∈ T, boolSign (x i) =
      (∏ i ∈ T \ S, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i)) := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter T S),
        Finset.sdiff_union_inter]
  rw [h1, h2]
  have hsq : (∏ i ∈ S ∩ T, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => boolSign_mul_self (x i))
  have hdisj : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr (fun i hi1 hi2 =>
      (Finset.mem_sdiff.mp hi1).2 (Finset.mem_sdiff.mp hi2).1)
  calc (∏ i ∈ S \ T, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i)) *
        ((∏ i ∈ T \ S, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i)))
      = (∏ i ∈ S \ T, boolSign (x i)) * (∏ i ∈ T \ S, boolSign (x i)) *
        ((∏ i ∈ S ∩ T, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i))) := by ring
    _ = (∏ i ∈ S \ T, boolSign (x i)) * (∏ i ∈ T \ S, boolSign (x i)) := by rw [hsq, mul_one]
    _ = ∏ i ∈ (S \ T) ∪ (T \ S), boolSign (x i) := (Finset.prod_union hdisj).symm
    _ = ∏ i ∈ symmDiff S T, boolSign (x i) := by rw [Finset.symmDiff_def]

lemma cubeExpect_chi {n : ℕ} (S : Finset (Fin n)) :
    cubeExpect (chi S) = if S = ∅ then 1 else 0 := by
  unfold cubeExpect chi
  have hprod : ∑ x : BoolCube n, ∏ i ∈ S, boolSign (x i) =
      ∏ i : Fin n, ∑ b : Bool, (if i ∈ S then boolSign b else 1) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1
    ext i
    simp
  rw [hprod]
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, nsmul_eq_mul, mul_one, Finset.prod_const, Fintype.card_fin]
    rw [← mul_pow]
    norm_num
  · simp only [hS, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hzero : ∏ i : Fin n, ∑ b : Bool, (if i ∈ S then boolSign b else 1) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hi₀]
    rw [hzero, mul_zero]

lemma chi_orthonormal {n : ℕ} (S T : Finset (Fin n)) :
    cubeInner (chi S) (chi T) = if S = T then 1 else 0 := by
  unfold cubeInner
  simp_rw [chi_mul_chi]
  rw [cubeExpect_chi]
  simp

lemma sum_chi_mul_chi {n : ℕ} (x y : BoolCube n) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h1 : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i ∈ S, (boolSign (x i) * boolSign (y i)) := by
    intro S
    unfold chi
    rw [Finset.prod_mul_distrib]
  simp_rw [h1]
  have hpow : ∑ S : Finset (Fin n), ∏ i ∈ S, (boolSign (x i) * boolSign (y i)) =
      ∏ i : Fin n, (1 + boolSign (x i) * boolSign (y i)) := by
    simpa [Finset.powerset_univ] using
      (Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
        (f := fun i => boolSign (x i) * boolSign (y i))).symm
  rw [hpow]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have h2 : ∀ i : Fin n, 1 + boolSign (x i) * boolSign (x i) = 2 := by
      intro i; rw [boolSign_mul_self]; norm_num
    simp [h2]
  · simp only [hxy, ↓reduceIte]
    have hne : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hne with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hx : x i₀ <;> cases hy : y i₀ <;> simp_all

lemma walsh_expansion {n : ℕ} (f : BoolCube n → ℝ) (x : BoolCube n) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * chi S x := by
  unfold fourierCoeff cubeInner cubeExpect
  have hswap : ∑ S : Finset (Fin n), (((2 : ℝ)⁻¹) ^ n * ∑ y : BoolCube n, f y * chi S y) * chi S x =
      ((2 : ℝ)⁻¹) ^ n * ∑ y : BoolCube n, f y * ∑ S : Finset (Fin n), chi S y * chi S x := by
    have h1 : ∀ S : Finset (Fin n),
        (((2 : ℝ)⁻¹) ^ n * ∑ y : BoolCube n, f y * chi S y) * chi S x =
        ∑ y : BoolCube n, ((2 : ℝ)⁻¹) ^ n * (f y * (chi S y * chi S x)) := by
      intro S
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hswap]
  simp_rw [sum_chi_mul_chi]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← mul_assoc, mul_comm (((2 : ℝ)⁻¹) ^ n), mul_assoc, ← mul_pow]
  norm_num

lemma plancherel {n : ℕ} (f g : BoolCube n → ℝ) :
    cubeInner f g = ∑ S : Finset (Fin n), fourierCoeff f S * fourierCoeff g S := by
  unfold cubeInner
  have hf : ∀ x, f x * g x = ∑ S : Finset (Fin n), fourierCoeff f S * (chi S x * g x) := by
    intro x
    conv_lhs => rw [walsh_expansion f x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun S _ => by ring)
  simp_rw [hf]
  rw [cubeExpect_sum]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [cubeExpect_const_mul]
  congr 1
  unfold fourierCoeff cubeInner
  refine congrArg cubeExpect (funext fun x => mul_comm _ _)

lemma parseval {n : ℕ} (f : BoolCube n → ℝ) :
    cubeExpect (fun x => (f x) ^ 2) = ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 := by
  have h := plancherel f f
  unfold cubeInner at h
  simp_rw [sq]
  exact h

lemma fourierCoeff_noiseOp {n : ℕ} (ρ : ℝ) (f : BoolCube n → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (noiseOp ρ f) T = ρ ^ T.card * fourierCoeff f T := by
  change cubeExpect (fun x => noiseOp ρ f x * chi T x) = ρ ^ T.card * fourierCoeff f T
  unfold noiseOp
  have h1 : ∀ x, (∑ S : Finset (Fin n), ρ ^ S.card * fourierCoeff f S * chi S x) * chi T x =
      ∑ S : Finset (Fin n), (ρ ^ S.card * fourierCoeff f S) * (chi S x * chi T x) := by
    intro x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun S _ => by ring)
  simp_rw [h1]
  rw [cubeExpect_sum]
  have h2 : ∀ S : Finset (Fin n),
      cubeExpect (fun x => (ρ ^ S.card * fourierCoeff f S) * (chi S x * chi T x)) =
      if S = T then ρ ^ S.card * fourierCoeff f S else 0 := by
    intro S
    rw [cubeExpect_const_mul]
    have ho := chi_orthonormal S T
    unfold cubeInner at ho
    rw [ho]
    split_ifs <;> ring
  simp_rw [h2]
  simp

lemma noiseOp_self_adjoint {n : ℕ} (ρ : ℝ) (f g : BoolCube n → ℝ) :
    cubeInner f (noiseOp ρ g) = cubeInner (noiseOp ρ f) g := by
  rw [plancherel, plancherel]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [fourierCoeff_noiseOp, fourierCoeff_noiseOp]
  ring

lemma noiseOp_add {n : ℕ} (ρ : ℝ) (f g : BoolCube n → ℝ) (x : BoolCube n) :
    noiseOp ρ (fun y => f y + g y) x = noiseOp ρ f x + noiseOp ρ g x := by
  unfold noiseOp fourierCoeff cubeInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  have hadd : cubeExpect (fun y => (f y + g y) * chi S y) =
      cubeExpect (fun y => f y * chi S y) + cubeExpect (fun y => g y * chi S y) := by
    simp_rw [add_mul]
    exact cubeExpect_add _ _
  rw [hadd]
  ring

lemma noiseOp_const_mul {n : ℕ} (ρ c : ℝ) (f : BoolCube n → ℝ) (x : BoolCube n) :
    noiseOp ρ (fun y => c * f y) x = c * noiseOp ρ f x := by
  unfold noiseOp fourierCoeff cubeInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  have hmul : cubeExpect (fun y => c * f y * chi S y) =
      c * cubeExpect (fun y => f y * chi S y) := by
    simp_rw [mul_assoc]
    exact cubeExpect_const_mul c _
  rw [hmul]
  ring

lemma noiseOp_kernel {n : ℕ} (ρ : ℝ) (f : BoolCube n → ℝ) (x : BoolCube n) :
    noiseOp ρ f x =
      ((2 : ℝ)⁻¹) ^ n * ∑ y : BoolCube n, f y *
        ∏ i : Fin n, (1 + ρ * boolSign (x i) * boolSign (y i)) := by
  unfold noiseOp fourierCoeff cubeInner cubeExpect
  have hswap : ∑ S : Finset (Fin n),
      ρ ^ S.card * (((2 : ℝ)⁻¹) ^ n * ∑ y : BoolCube n, f y * chi S y) * chi S x =
      ((2 : ℝ)⁻¹) ^ n * ∑ y : BoolCube n, f y *
        ∑ S : Finset (Fin n), ρ ^ S.card * chi S x * chi S y := by
    have h1 : ∀ S : Finset (Fin n),
        ρ ^ S.card * (((2 : ℝ)⁻¹) ^ n * ∑ y : BoolCube n, f y * chi S y) * chi S x =
        ∑ y : BoolCube n, ((2 : ℝ)⁻¹) ^ n * (f y * (ρ ^ S.card * chi S x * chi S y)) := by
      intro S
      rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hswap]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  congr 1
  have hterm : ∀ S : Finset (Fin n),
      ρ ^ S.card * chi S x * chi S y =
        ∏ i ∈ S, (ρ * boolSign (x i) * boolSign (y i)) := by
    intro S
    unfold chi
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  simpa [Finset.powerset_univ] using
    (Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => ρ * boolSign (x i) * boolSign (y i))).symm

lemma noiseOp_zero (ρ : ℝ) (f : BoolCube 0 → ℝ) (x : BoolCube 0) :
    noiseOp ρ f x = f x := by
  rw [noiseOp_kernel]
  simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [Fintype.sum_unique]
  congr 1
  funext i
  exact Fin.elim0 i

lemma noiseOp_succ {n : ℕ} (ρ : ℝ) (f : BoolCube (n + 1) → ℝ) (b : Bool) (y : BoolCube n) :
    noiseOp ρ f (Fin.cons b y) =
      ((1 + ρ * boolSign b) / 2) * noiseOp ρ (fun z => f (Fin.cons false z)) y +
      ((1 - ρ * boolSign b) / 2) * noiseOp ρ (fun z => f (Fin.cons true z)) y := by
  rw [noiseOp_kernel, noiseOp_kernel, noiseOp_kernel]
  have hsum : ∑ z : BoolCube (n + 1),
      f z * ∏ i : Fin (n + 1), (1 + ρ * boolSign (Fin.cons (α := fun _ => Bool) b y i) * boolSign (z i)) =
      ∑ p : Bool × BoolCube n,
        f (Fin.cons p.1 p.2) *
          ∏ i : Fin (n + 1),
            (1 + ρ * boolSign (Fin.cons (α := fun _ => Bool) b y i) *
              boolSign (Fin.cons (α := fun _ => Bool) p.1 p.2 i)) := by
    symm
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) _ _ (fun _ => rfl)
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool]
  have hprod : ∀ (c : Bool) (z : BoolCube n),
      ∏ i : Fin (n + 1),
        (1 + ρ * boolSign (Fin.cons (α := fun _ => Bool) b y i) *
          boolSign (Fin.cons (α := fun _ => Bool) c z i)) =
      (1 + ρ * boolSign b * boolSign c) *
        ∏ i : Fin n, (1 + ρ * boolSign (y i) * boolSign (z i)) := by
    intro c z
    rw [Fin.prod_univ_succ]
    simp
  simp_rw [hprod, boolSign_false, boolSign_true, mul_one, mul_neg_one]
  have hpull : ∀ (c : ℝ) (g : BoolCube n → ℝ),
      ∑ z : BoolCube n, g z * (c * ∏ i : Fin n, (1 + ρ * boolSign (y i) * boolSign (z i))) =
      c * ∑ z : BoolCube n, g z * ∏ i : Fin n, (1 + ρ * boolSign (y i) * boolSign (z i)) := by
    intro c g
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => by ring)
  rw [hpull, hpull]
  ring

lemma cubeInner_noiseOp_succ {n : ℕ} (ρ : ℝ) (f g : BoolCube (n + 1) → ℝ) :
    cubeInner f (noiseOp ρ g) =
      ((1 + ρ) / 4) *
        (cubeInner (fun y => f (Fin.cons false y)) (noiseOp ρ (fun y => g (Fin.cons false y))) +
         cubeInner (fun y => f (Fin.cons true y)) (noiseOp ρ (fun y => g (Fin.cons true y)))) +
      ((1 - ρ) / 4) *
        (cubeInner (fun y => f (Fin.cons false y)) (noiseOp ρ (fun y => g (Fin.cons true y))) +
         cubeInner (fun y => f (Fin.cons true y)) (noiseOp ρ (fun y => g (Fin.cons false y)))) := by
  unfold cubeInner
  rw [cubeExpect_succ]
  simp_rw [noiseOp_succ, boolSign_false, boolSign_true, mul_one, mul_neg_one]
  have hf0 : cubeExpect (fun y =>
      f (Fin.cons false y) *
        ((1 + ρ) / 2 * noiseOp ρ (fun z => g (Fin.cons false z)) y +
         (1 - ρ) / 2 * noiseOp ρ (fun z => g (Fin.cons true z)) y)) =
      (1 + ρ) / 2 * cubeExpect (fun y => f (Fin.cons false y) * noiseOp ρ (fun z => g (Fin.cons false z)) y) +
      (1 - ρ) / 2 * cubeExpect (fun y => f (Fin.cons false y) * noiseOp ρ (fun z => g (Fin.cons true z)) y) := by
    have : ∀ y, f (Fin.cons false y) *
        ((1 + ρ) / 2 * noiseOp ρ (fun z => g (Fin.cons false z)) y +
         (1 - ρ) / 2 * noiseOp ρ (fun z => g (Fin.cons true z)) y) =
        (1 + ρ) / 2 * (f (Fin.cons false y) * noiseOp ρ (fun z => g (Fin.cons false z)) y) +
        (1 - ρ) / 2 * (f (Fin.cons false y) * noiseOp ρ (fun z => g (Fin.cons true z)) y) := by
      intro y; ring
    simp_rw [this]
    rw [cubeExpect_add, cubeExpect_const_mul, cubeExpect_const_mul]
  have hf1 : cubeExpect (fun y =>
      f (Fin.cons true y) *
        ((1 + -ρ) / 2 * noiseOp ρ (fun z => g (Fin.cons false z)) y +
         (1 - -ρ) / 2 * noiseOp ρ (fun z => g (Fin.cons true z)) y)) =
      (1 - ρ) / 2 * cubeExpect (fun y => f (Fin.cons true y) * noiseOp ρ (fun z => g (Fin.cons false z)) y) +
      (1 + ρ) / 2 * cubeExpect (fun y => f (Fin.cons true y) * noiseOp ρ (fun z => g (Fin.cons true z)) y) := by
    have : ∀ y, f (Fin.cons true y) *
        ((1 + -ρ) / 2 * noiseOp ρ (fun z => g (Fin.cons false z)) y +
         (1 - -ρ) / 2 * noiseOp ρ (fun z => g (Fin.cons true z)) y) =
        (1 - ρ) / 2 * (f (Fin.cons true y) * noiseOp ρ (fun z => g (Fin.cons false z)) y) +
        (1 + ρ) / 2 * (f (Fin.cons true y) * noiseOp ρ (fun z => g (Fin.cons true z)) y) := by
      intro y; ring
    simp_rw [this]
    rw [cubeExpect_add, cubeExpect_const_mul, cubeExpect_const_mul]
  rw [hf0, hf1]
  ring

/-! ### Reverse Bonami-Beckner (2-Function Direct Induction) -/

private lemma one_bit_phi_nonneg {ρ x : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (1 - x) ^ ρ * (1 + ρ * x) ≤ (1 + x) ^ ρ * (1 - ρ * x) := by
  let φ : ℝ → ℝ := fun t =>
    ρ * Real.log (1 + t) + Real.log (1 - ρ * t) - ρ * Real.log (1 - t) - Real.log (1 + ρ * t)
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt φ (2 * ρ * (1 - ρ ^ 2) * t ^ 2 / ((1 - t ^ 2) * (1 - ρ ^ 2 * t ^ 2))) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := ht.2
    have h1 : 0 < 1 + t := by linarith
    have h2 : 0 < 1 - t := by linarith
    have h3 : 0 < 1 - ρ * t := by nlinarith
    have h4 : 0 < 1 + ρ * t := by nlinarith
    have d1 : HasDerivAt (fun s => ρ * Real.log (1 + s)) (ρ * (1 / (1 + t))) t := by
      have ha : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have hb := ha.log (ne_of_gt h1)
      exact hb.const_mul ρ
    have d2 : HasDerivAt (fun s => Real.log (1 - ρ * s)) (-ρ / (1 - ρ * t)) t := by
      have ha : HasDerivAt (fun s => 1 - ρ * s) (-ρ) t := by
        simpa using ((hasDerivAt_id t).const_mul ρ).const_sub 1
      exact ha.log (ne_of_gt h3)
    have d3 : HasDerivAt (fun s => ρ * Real.log (1 - s)) (ρ * (-1 / (1 - t))) t := by
      have ha : HasDerivAt (fun s => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      exact (ha.log (ne_of_gt h2)).const_mul ρ
    have d4 : HasDerivAt (fun s => Real.log (1 + ρ * s)) (ρ / (1 + ρ * t)) t := by
      have ha : HasDerivAt (fun s => 1 + ρ * s) ρ t := by
        simpa using ((hasDerivAt_id t).const_mul ρ).const_add 1
      exact ha.log (ne_of_gt h4)
    have dall := ((d1.add d2).sub d3).sub d4
    convert dall using 1
    have h12 : (1 - t ^ 2) ≠ 0 := by nlinarith
    have h34 : (1 - ρ ^ 2 * t ^ 2) ≠ 0 := by nlinarith
    have h1ne : (1 + t) ≠ 0 := ne_of_gt h1
    have h2ne : (1 - t) ≠ 0 := ne_of_gt h2
    have h3ne : (1 - ρ * t) ≠ 0 := ne_of_gt h3
    have h4ne : (1 + ρ * t) ≠ 0 := ne_of_gt h4
    field_simp
    ring
  have hmono : MonotoneOn φ (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
      rw [(hderiv t ht').deriv]
      have ht0 : 0 ≤ t := ht'.1
      have ht1 : t < 1 := ht'.2
      have h1r : 0 < 1 - ρ ^ 2 := by nlinarith
      have h1t : 0 < 1 - t ^ 2 := by nlinarith
      have h1rt : 0 < 1 - ρ ^ 2 * t ^ 2 := by nlinarith
      have hnum : 0 ≤ 2 * ρ * (1 - ρ ^ 2) * t ^ 2 := by positivity
      have hden : 0 < (1 - t ^ 2) * (1 - ρ ^ 2 * t ^ 2) := mul_pos h1t h1rt
      exact div_nonneg hnum (le_of_lt hden)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφx : 0 ≤ φ x := by
    rw [← hφ0]
    exact hmono (by simp) ⟨hx0, hx1⟩ hx0
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have h3 : 0 < 1 - ρ * x := by nlinarith
  have h4 : 0 < 1 + ρ * x := by nlinarith
  have hlog : Real.log ((1 - x) ^ ρ * (1 + ρ * x)) ≤ Real.log ((1 + x) ^ ρ * (1 - ρ * x)) := by
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos h2 ρ)) (ne_of_gt h4),
        Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos h1 ρ)) (ne_of_gt h3),
        Real.log_rpow h2, Real.log_rpow h1]
    dsimp [φ] at hφx
    linarith
  exact (Real.log_le_log_iff
    (mul_pos (Real.rpow_pos_of_pos h2 ρ) h4)
    (mul_pos (Real.rpow_pos_of_pos h1 ρ) h3)).mp hlog

private lemma one_bit_calculus_Ico {ρ x : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ((1 + x) ^ (1 - ρ) + (1 - x) ^ (1 - ρ)) / 2 ≤ (1 - ρ * x ^ 2) ^ ((1 - ρ) / 2) := by
  let p : ℝ := 1 - ρ
  have hp0 : 0 < p := by dsimp [p]; linarith
  let h : ℝ → ℝ := fun t =>
    Real.log (((1 + t) ^ p + (1 - t) ^ p) / 2) - (p / 2) * Real.log (1 - ρ * t ^ 2)
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt h
        (p * ((1 + t) ^ (-ρ) * (1 + ρ * t) - (1 - t) ^ (-ρ) * (1 - ρ * t)) /
          (((1 + t) ^ p + (1 - t) ^ p) * (1 - ρ * t ^ 2))) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := ht.2
    have h1 : 0 < 1 + t := by linarith
    have h2 : 0 < 1 - t := by linarith
    have h3 : 0 < 1 - ρ * t ^ 2 := by nlinarith
    have hsum_pos : 0 < ((1 + t) ^ p + (1 - t) ^ p) / 2 := by
      have ha : 0 < (1 + t) ^ p := Real.rpow_pos_of_pos h1 p
      have hb : 0 < (1 - t) ^ p := Real.rpow_pos_of_pos h2 p
      linarith
    have d1 : HasDerivAt (fun s => (1 + s) ^ p) (p * (1 + t) ^ (p - 1)) t := by
      have ha : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      simpa using ha.rpow_const (Or.inl (ne_of_gt h1))
    have d2 : HasDerivAt (fun s => (1 - s) ^ p) (-(p * (1 - t) ^ (p - 1))) t := by
      have ha : HasDerivAt (fun s => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      have hb := ha.rpow_const (p := p) (Or.inl (ne_of_gt h2))
      convert hb using 1
      ring
    have dnum : HasDerivAt (fun s => ((1 + s) ^ p + (1 - s) ^ p) / 2)
        ((p * (1 + t) ^ (p - 1) - p * (1 - t) ^ (p - 1)) / 2) t := by
      convert (d1.add d2).div_const 2 using 1
    have dlog1 := dnum.log (ne_of_gt hsum_pos)
    have dquad : HasDerivAt (fun s => 1 - ρ * s ^ 2) (-2 * ρ * t) t := by
      have ha : HasDerivAt (fun s => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hb := (ha.const_mul ρ).const_sub 1
      convert hb using 1
      ring
    have dlog2 := (dquad.log (ne_of_gt h3)).const_mul (p / 2)
    have dall := dlog1.sub dlog2
    convert dall using 1
    have hp1 : p - 1 = -ρ := by dsimp [p]; ring
    have hpow1 : (1 + t) ^ p = (1 + t) ^ (-ρ) * (1 + t) := by
      rw [← Real.rpow_add_one (ne_of_gt h1)]
      congr 1; dsimp [p]; ring
    have hpow2 : (1 - t) ^ p = (1 - t) ^ (-ρ) * (1 - t) := by
      rw [← Real.rpow_add_one (ne_of_gt h2)]
      congr 1; dsimp [p]; ring
    have hden1 : ((1 + t) ^ p + (1 - t) ^ p) ≠ 0 := by linarith
    have hden2 : (1 - ρ * t ^ 2) ≠ 0 := ne_of_gt h3
    rw [hp1]
    have hden1' : (1 + t) ^ (-ρ) * (1 + t) + (1 - t) ^ (-ρ) * (1 - t) ≠ 0 := by
      rw [← hpow1, ← hpow2]; exact hden1
    rw [hpow1, hpow2]
    have hden2' : 1 - t ^ 2 * ρ ≠ 0 := by rw [mul_comm]; exact hden2
    field_simp [hden1', hden2, hden2']
    ring
  have hanti : AntitoneOn h (Set.Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
      rw [(hderiv t ht').deriv]
      have ht0 : 0 ≤ t := ht'.1
      have ht1 : t < 1 := ht'.2
      have h1 : 0 < 1 + t := by linarith
      have h2 : 0 < 1 - t := by linarith
      have h3 : 0 < 1 - ρ * t ^ 2 := by nlinarith
      have hden : 0 < ((1 + t) ^ p + (1 - t) ^ p) * (1 - ρ * t ^ 2) := by
        have ha : 0 < (1 + t) ^ p := Real.rpow_pos_of_pos h1 p
        have hb : 0 < (1 - t) ^ p := Real.rpow_pos_of_pos h2 p
        positivity
      refine div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt hden)
      refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp0) ?_
      have hphi := one_bit_phi_nonneg hρ0 hρ1 ht0 ht1
      have hprod_pos : 0 < (1 + t) ^ ρ * (1 - t) ^ ρ :=
        mul_pos (Real.rpow_pos_of_pos h1 ρ) (Real.rpow_pos_of_pos h2 ρ)
      have hmul : ((1 + t) ^ (-ρ) * (1 + ρ * t) - (1 - t) ^ (-ρ) * (1 - ρ * t)) *
          ((1 + t) ^ ρ * (1 - t) ^ ρ) ≤ 0 := by
        have ha : (1 + t) ^ (-ρ) * (1 + t) ^ ρ = 1 := by
          rw [← Real.rpow_add h1, neg_add_cancel, Real.rpow_zero]
        have hb : (1 - t) ^ (-ρ) * (1 - t) ^ ρ = 1 := by
          rw [← Real.rpow_add h2, neg_add_cancel, Real.rpow_zero]
        have heq : ((1 + t) ^ (-ρ) * (1 + ρ * t) - (1 - t) ^ (-ρ) * (1 - ρ * t)) *
            ((1 + t) ^ ρ * (1 - t) ^ ρ) =
            (1 - t) ^ ρ * (1 + ρ * t) - (1 + t) ^ ρ * (1 - ρ * t) := by
          calc ((1 + t) ^ (-ρ) * (1 + ρ * t) - (1 - t) ^ (-ρ) * (1 - ρ * t)) *
                ((1 + t) ^ ρ * (1 - t) ^ ρ)
              = ((1 + t) ^ (-ρ) * (1 + t) ^ ρ) * ((1 - t) ^ ρ * (1 + ρ * t)) -
                ((1 - t) ^ (-ρ) * (1 - t) ^ ρ) * ((1 + t) ^ ρ * (1 - ρ * t)) := by ring
            _ = (1 - t) ^ ρ * (1 + ρ * t) - (1 + t) ^ ρ * (1 - ρ * t) := by rw [ha, hb]; ring
        rw [heq]
        linarith
      nlinarith
  have hh0 : h 0 = 0 := by simp [h]
  have hhx : h x ≤ 0 := by
    rw [← hh0]
    exact hanti (by simp) ⟨hx0, hx1⟩ hx0
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have h3 : 0 < 1 - ρ * x ^ 2 := by nlinarith
  have hsum_pos : 0 < ((1 + x) ^ p + (1 - x) ^ p) / 2 := by
    have ha : 0 < (1 + x) ^ p := Real.rpow_pos_of_pos h1 p
    have hb : 0 < (1 - x) ^ p := Real.rpow_pos_of_pos h2 p
    linarith
  have hlog : Real.log (((1 + x) ^ p + (1 - x) ^ p) / 2) ≤
      Real.log ((1 - ρ * x ^ 2) ^ (p / 2)) := by
    rw [Real.log_rpow h3]
    dsimp [h] at hhx
    linarith
  exact (Real.log_le_log_iff hsum_pos (Real.rpow_pos_of_pos h3 (p / 2))).mp hlog

lemma one_bit_calculus {ρ x : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ((1 + x) ^ (1 - ρ) + (1 - x) ^ (1 - ρ)) / 2 ≤ (1 - ρ * x ^ 2) ^ ((1 - ρ) / 2) := by
  have hp0 : 0 < 1 - ρ := by linarith
  have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 + t) ^ (1 - ρ) + (1 - t) ^ (1 - ρ)) / 2 ≤ (1 - ρ * t ^ 2) ^ ((1 - ρ) / 2) := by
    intro t ht
    have hclosed : IsClosed {s : ℝ | ((1 + s) ^ (1 - ρ) + (1 - s) ^ (1 - ρ)) / 2 ≤
        (1 - ρ * s ^ 2) ^ ((1 - ρ) / 2)} := by
      refine isClosed_le ?_ ?_
      · refine Continuous.div_const ?_ 2
        refine Continuous.add ?_ ?_
        · exact (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (le_of_lt hp0))
        · exact (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (le_of_lt hp0))
      · exact (continuous_const.sub (continuous_const.mul (continuous_pow 2))).rpow_const
          (fun _ => Or.inr (by linarith))
    have hsub : Set.Ico (0 : ℝ) 1 ⊆
        {s : ℝ | ((1 + s) ^ (1 - ρ) + (1 - s) ^ (1 - ρ)) / 2 ≤
          (1 - ρ * s ^ 2) ^ ((1 - ρ) / 2)} :=
      fun s hs => one_bit_calculus_Ico hρ0 hρ1 hs.1 hs.2
    have hcl := hclosed.closure_subset_iff.mpr hsub
    rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)] at hcl
    exact hcl ht
  by_cases hx0 : 0 ≤ x
  · exact hnonneg x ⟨hx0, hx.2⟩
  · have hnx := hnonneg (-x) ⟨by linarith, by linarith [hx.1]⟩
    have h1 : 1 + -x = 1 - x := by ring
    have h2 : 1 - -x = 1 + x := by ring
    have h3 : (-x) ^ 2 = x ^ 2 := by ring
    rw [h1, h2, h3, add_comm ((1 - x) ^ (1 - ρ))] at hnx
    exact hnx

lemma reverse_bb_one_bit {ρ a b c d : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ((a ^ (1 - ρ) + b ^ (1 - ρ)) / 2) ^ (1 / (1 - ρ)) *
      ((c ^ (1 - ρ) + d ^ (1 - ρ)) / 2) ^ (1 / (1 - ρ)) ≤
      ((1 + ρ) / 4) * (a * c + b * d) + ((1 - ρ) / 4) * (a * d + b * c) := by
  set p : ℝ := 1 - ρ
  have hp0 : 0 < p := by dsimp [p]; linarith
  have h1p0 : 0 < 1 / p := by positivity
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    rw [Real.zero_rpow (ne_of_gt hp0)]
    simp only [add_zero, zero_div, Real.zero_rpow (ne_of_gt h1p0), zero_mul]
    nlinarith
  · by_cases hcd : c + d = 0
    · have hc0 : c = 0 := by linarith
      have hd0 : d = 0 := by linarith
      subst hc0; subst hd0
      rw [Real.zero_rpow (ne_of_gt hp0)]
      simp only [add_zero, zero_div, Real.zero_rpow (ne_of_gt h1p0), mul_zero]
      nlinarith
    · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
      have hcd_pos : 0 < c + d := lt_of_le_of_ne (by linarith) (Ne.symm hcd)
      set u : ℝ := (a + b) / 2
      set v : ℝ := (c + d) / 2
      set x : ℝ := (a - b) / (a + b)
      set y : ℝ := (c - d) / (c + d)
      have hu : 0 < u := by dsimp [u]; linarith
      have hv : 0 < v := by dsimp [v]; linarith
      have hx : x ∈ Set.Icc (-1 : ℝ) 1 := by
        constructor <;> dsimp [x]
        · rw [le_div_iff₀ hab_pos]; linarith
        · rw [div_le_iff₀ hab_pos]; linarith
      have hy : y ∈ Set.Icc (-1 : ℝ) 1 := by
        constructor <;> dsimp [y]
        · rw [le_div_iff₀ hcd_pos]; linarith
        · rw [div_le_iff₀ hcd_pos]; linarith
      have ha_eq : a = u * (1 + x) := by dsimp [u, x]; field_simp; ring
      have hb_eq : b = u * (1 - x) := by dsimp [u, x]; field_simp; ring
      have hc_eq : c = v * (1 + y) := by dsimp [v, y]; field_simp; ring
      have hd_eq : d = v * (1 - y) := by dsimp [v, y]; field_simp; ring
      have hfactor : ∀ (w t : ℝ), 0 < w → t ∈ Set.Icc (-1 : ℝ) 1 →
          (((w * (1 + t)) ^ p + (w * (1 - t)) ^ p) / 2) ^ (1 / p) ≤
            w * Real.sqrt (1 - ρ * t ^ 2) := by
        intro w t hw ht
        have h1t : 0 ≤ 1 + t := by linarith [ht.1]
        have h2t : 0 ≤ 1 - t := by linarith [ht.2]
        rw [Real.mul_rpow (le_of_lt hw) h1t, Real.mul_rpow (le_of_lt hw) h2t]
        have hfact : (w ^ p * (1 + t) ^ p + w ^ p * (1 - t) ^ p) / 2 =
            w ^ p * (((1 + t) ^ p + (1 - t) ^ p) / 2) := by ring
        rw [hfact, Real.mul_rpow (Real.rpow_nonneg (le_of_lt hw) p)
            (div_nonneg (add_nonneg (Real.rpow_nonneg h1t p) (Real.rpow_nonneg h2t p)) (by norm_num))]
        rw [← Real.rpow_mul (le_of_lt hw), mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hw)
        have hcalc := one_bit_calculus hρ0 hρ1 ht
        have hbase : 0 ≤ ((1 + t) ^ p + (1 - t) ^ p) / 2 :=
          div_nonneg (add_nonneg (Real.rpow_nonneg h1t p) (Real.rpow_nonneg h2t p)) (by norm_num)
        have hle := Real.rpow_le_rpow hbase hcalc (le_of_lt h1p0)
        have h1rt : 0 ≤ 1 - ρ * t ^ 2 := by nlinarith [ht.1, ht.2]
        rw [← Real.rpow_mul h1rt] at hle
        have hexp : (1 - ρ) / 2 * (1 / p) = 1 / 2 := by
          dsimp [p]; field_simp
        rw [hexp, ← Real.sqrt_eq_rpow] at hle
        exact hle
      have hf1 : ((a ^ p + b ^ p) / 2) ^ (1 / p) ≤ u * Real.sqrt (1 - ρ * x ^ 2) := by
        rw [ha_eq, hb_eq]; exact hfactor u x hu hx
      have hf2 : ((c ^ p + d ^ p) / 2) ^ (1 / p) ≤ v * Real.sqrt (1 - ρ * y ^ 2) := by
        rw [hc_eq, hd_eq]; exact hfactor v y hv hy
      have hnonneg1 : 0 ≤ ((a ^ p + b ^ p) / 2) ^ (1 / p) :=
        Real.rpow_nonneg (div_nonneg (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p)) (by norm_num)) _
      have hnonneg2 : 0 ≤ ((c ^ p + d ^ p) / 2) ^ (1 / p) :=
        Real.rpow_nonneg (div_nonneg (add_nonneg (Real.rpow_nonneg hc p) (Real.rpow_nonneg hd p)) (by norm_num)) _
      have hmul := mul_le_mul hf1 hf2 hnonneg2 (mul_nonneg (le_of_lt hu) (Real.sqrt_nonneg _))
      have hsqrt_le : Real.sqrt (1 - ρ * x ^ 2) * Real.sqrt (1 - ρ * y ^ 2) ≤ 1 + ρ * x * y := by
        have h1rx : 0 ≤ 1 - ρ * x ^ 2 := by nlinarith [hx.1, hx.2]
        have h1ry : 0 ≤ 1 - ρ * y ^ 2 := by nlinarith [hy.1, hy.2]
        have hxy_ge : -1 ≤ x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2]
        have hxy_pos : 0 ≤ 1 + ρ * x * y := by nlinarith
        rw [← Real.sqrt_mul h1rx]
        rw [Real.sqrt_le_left hxy_pos]
        have hsq : 0 ≤ ρ * (x + y) ^ 2 := mul_nonneg (le_of_lt hρ0) (sq_nonneg _)
        nlinarith
      have hrhs : ((1 + ρ) / 4) * (a * c + b * d) + ((1 - ρ) / 4) * (a * d + b * c) =
          u * v * (1 + ρ * x * y) := by
        rw [ha_eq, hb_eq, hc_eq, hd_eq]
        ring
      rw [hrhs]
      calc ((a ^ p + b ^ p) / 2) ^ (1 / p) * ((c ^ p + d ^ p) / 2) ^ (1 / p)
          ≤ (u * Real.sqrt (1 - ρ * x ^ 2)) * (v * Real.sqrt (1 - ρ * y ^ 2)) := hmul
        _ = u * v * (Real.sqrt (1 - ρ * x ^ 2) * Real.sqrt (1 - ρ * y ^ 2)) := by ring
        _ ≤ u * v * (1 + ρ * x * y) :=
            mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg (le_of_lt hu) (le_of_lt hv))

lemma pMean_nonneg {n : ℕ} {p : ℝ} {f : BoolCube n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ pMean p f := by
  unfold pMean
  exact Real.rpow_nonneg (cubeExpect_nonneg (fun x => Real.rpow_nonneg (hf x) p)) _

lemma pMean_succ {n : ℕ} {p : ℝ} (hp : 0 < p) {f : BoolCube (n + 1) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    pMean p f =
      (((pMean p (fun y => f (Fin.cons false y))) ^ p +
        (pMean p (fun y => f (Fin.cons true y))) ^ p) / 2) ^ (1 / p) := by
  unfold pMean
  have h0 : 0 ≤ cubeExpect (fun y => (f (Fin.cons false y)) ^ p) :=
    cubeExpect_nonneg (fun y => Real.rpow_nonneg (hf _) p)
  have h1 : 0 ≤ cubeExpect (fun y => (f (Fin.cons true y)) ^ p) :=
    cubeExpect_nonneg (fun y => Real.rpow_nonneg (hf _) p)
  rw [← Real.rpow_mul h0, ← Real.rpow_mul h1, one_div_mul_cancel (ne_of_gt hp),
      Real.rpow_one, Real.rpow_one]
  congr 1
  exact cubeExpect_succ (fun x => (f x) ^ p)

lemma reverse_bb_two_fn :
    ∀ {n : ℕ} {ρ : ℝ} (_hρ0 : 0 < ρ) (_hρ1 : ρ < 1)
      {f g : BoolCube n → ℝ} (_hf : ∀ x, 0 ≤ f x) (_hg : ∀ x, 0 ≤ g x),
      pMean (1 - ρ) f * pMean (1 - ρ) g ≤ cubeInner f (noiseOp ρ g) := by
  intro n
  induction n with
  | zero =>
    intro ρ hρ0 hρ1 f g hf hg
    have hp : 0 < 1 - ρ := by linarith
    unfold pMean cubeInner
    rw [cubeExpect_zero, cubeExpect_zero, cubeExpect_zero, noiseOp_zero]
    rw [← Real.rpow_mul (hf Fin.elim0), ← Real.rpow_mul (hg Fin.elim0),
        mul_one_div_cancel (ne_of_gt hp), Real.rpow_one, Real.rpow_one]
  | succ n ih =>
    intro ρ hρ0 hρ1 f g hf hg
    have hp : 0 < 1 - ρ := by linarith
    let f0 : BoolCube n → ℝ := fun y => f (Fin.cons false y)
    let f1 : BoolCube n → ℝ := fun y => f (Fin.cons true y)
    let g0 : BoolCube n → ℝ := fun y => g (Fin.cons false y)
    let g1 : BoolCube n → ℝ := fun y => g (Fin.cons true y)
    rw [pMean_succ hp hf, pMean_succ hp hg]
    have hstep := reverse_bb_one_bit hρ0 hρ1
      (pMean_nonneg (p := 1 - ρ) (fun y => hf (Fin.cons false y)))
      (pMean_nonneg (p := 1 - ρ) (fun y => hf (Fin.cons true y)))
      (pMean_nonneg (p := 1 - ρ) (fun y => hg (Fin.cons false y)))
      (pMean_nonneg (p := 1 - ρ) (fun y => hg (Fin.cons true y)))
    have h00 := ih hρ0 hρ1 (fun y => hf (Fin.cons false y)) (fun y => hg (Fin.cons false y))
    have h11 := ih hρ0 hρ1 (fun y => hf (Fin.cons true y)) (fun y => hg (Fin.cons true y))
    have h01 := ih hρ0 hρ1 (fun y => hf (Fin.cons false y)) (fun y => hg (Fin.cons true y))
    have h10 := ih hρ0 hρ1 (fun y => hf (Fin.cons true y)) (fun y => hg (Fin.cons false y))
    rw [cubeInner_noiseOp_succ]
    have h1p : 0 ≤ (1 + ρ) / 4 := by linarith
    have h1m : 0 ≤ (1 - ρ) / 4 := by linarith
    calc ((pMean (1 - ρ) f0 ^ (1 - ρ) + pMean (1 - ρ) f1 ^ (1 - ρ)) / 2) ^ (1 / (1 - ρ)) *
          ((pMean (1 - ρ) g0 ^ (1 - ρ) + pMean (1 - ρ) g1 ^ (1 - ρ)) / 2) ^ (1 / (1 - ρ))
        ≤ ((1 + ρ) / 4) * (pMean (1 - ρ) f0 * pMean (1 - ρ) g0 + pMean (1 - ρ) f1 * pMean (1 - ρ) g1) +
          ((1 - ρ) / 4) * (pMean (1 - ρ) f0 * pMean (1 - ρ) g1 + pMean (1 - ρ) f1 * pMean (1 - ρ) g0) := hstep
      _ ≤ ((1 + ρ) / 4) * (cubeInner f0 (noiseOp ρ g0) + cubeInner f1 (noiseOp ρ g1)) +
          ((1 - ρ) / 4) * (cubeInner f0 (noiseOp ρ g1) + cubeInner f1 (noiseOp ρ g0)) := by
            linarith [mul_le_mul_of_nonneg_left (add_le_add h00 h11) h1p,
                      mul_le_mul_of_nonneg_left (add_le_add h01 h10) h1m]

lemma cube_set_mixing_same_mass {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {A B : Finset (BoolCube n)} (hcard : A.card = B.card) :
    ((A.card : ℝ) / (2 : ℝ) ^ n) ^ (2 / (1 - ρ)) ≤
      cubeInner (fun x => if x ∈ A then 1 else 0) (noiseOp ρ (fun x => if x ∈ B then 1 else 0)) := by
  have hp : 0 < 1 - ρ := by linarith
  let f : BoolCube n → ℝ := fun x => if x ∈ A then 1 else 0
  let g : BoolCube n → ℝ := fun x => if x ∈ B then 1 else 0
  have hf : ∀ x, 0 ≤ f x := fun x => by dsimp [f]; split_ifs <;> norm_num
  have hg : ∀ x, 0 ≤ g x := fun x => by dsimp [g]; split_ifs <;> norm_num
  have hmean : ∀ C : Finset (BoolCube n),
      cubeExpect (fun x => (if x ∈ C then (1 : ℝ) else 0) ^ (1 - ρ)) =
        (C.card : ℝ) / (2 : ℝ) ^ n := by
    intro C
    unfold cubeExpect
    have hpt : ∀ x, (if x ∈ C then (1 : ℝ) else 0) ^ (1 - ρ) = if x ∈ C then 1 else 0 := by
      intro x
      split_ifs
      · exact Real.one_rpow _
      · exact Real.zero_rpow (ne_of_gt hp)
    simp_rw [hpt, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [inv_pow, div_eq_inv_mul]
  have hA_nonneg : 0 ≤ (A.card : ℝ) / (2 : ℝ) ^ n := by positivity
  have hbb := reverse_bb_two_fn hρ0 hρ1 hf hg
  have hpA : pMean (1 - ρ) f = ((A.card : ℝ) / (2 : ℝ) ^ n) ^ (1 / (1 - ρ)) := by
    unfold pMean; rw [hmean A]
  have hpB : pMean (1 - ρ) g = ((A.card : ℝ) / (2 : ℝ) ^ n) ^ (1 / (1 - ρ)) := by
    unfold pMean; rw [hmean B, hcard]
  rw [hpA, hpB] at hbb
  have hcomb : ((A.card : ℝ) / (2 : ℝ) ^ n) ^ (2 / (1 - ρ)) =
      ((A.card : ℝ) / (2 : ℝ) ^ n) ^ (1 / (1 - ρ)) *
        ((A.card : ℝ) / (2 : ℝ) ^ n) ^ (1 / (1 - ρ)) := by
    by_cases hA0 : (A.card : ℝ) / (2 : ℝ) ^ n = 0
    · rw [hA0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
    · have hpos : 0 < (A.card : ℝ) / (2 : ℝ) ^ n := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      rw [← Real.rpow_add hpos]
      congr 1; ring
  rw [hcomb]
  exact hbb

/-! ### (2,4)-Hypercontractivity, Trivalent Dual (4/3,2)-HC, and Uniform Friedgut -/

lemma hypercontractive_2_4 :
    ∀ {n : ℕ} (g : BoolCube n → ℝ),
      cubeExpect (fun x => (noiseOp (1 / Real.sqrt 3) g x) ^ 4) ≤
        (cubeExpect (fun x => (g x) ^ 2)) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro g
    rw [cubeExpect_zero, cubeExpect_zero, noiseOp_zero]
    ring_nf
    exact le_refl _
  | succ n ih =>
    intro g
    set ρ : ℝ := 1 / Real.sqrt 3
    have hρ2 : ρ ^ 2 = 1 / 3 := by
      dsimp [ρ]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hρ4 : ρ ^ 4 = 1 / 9 := by
      calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
        _ = (1 / 3) ^ 2 := by rw [hρ2]
        _ = 1 / 9 := by norm_num
    let g0 : BoolCube n → ℝ := fun y => g (Fin.cons false y)
    let g1 : BoolCube n → ℝ := fun y => g (Fin.cons true y)
    let A : BoolCube n → ℝ := fun y => (g0 y + g1 y) / 2
    let B : BoolCube n → ℝ := fun y => (g0 y - g1 y) / 2
    let u : BoolCube n → ℝ := noiseOp ρ A
    let v : BoolCube n → ℝ := noiseOp ρ B
    have hg0 : ∀ y, g0 y = A y + B y := fun y => by dsimp [A, B]; ring
    have hg1 : ∀ y, g1 y = A y - B y := fun y => by dsimp [A, B]; ring
    have hT0 : ∀ y, noiseOp ρ g (Fin.cons false y) = u y + ρ * v y := by
      intro y
      rw [noiseOp_succ, boolSign_false, mul_one]
      have hlin0 : noiseOp ρ g0 y = u y + v y := by
        have : g0 = fun z => A z + B z := funext hg0
        rw [this, noiseOp_add]
      have hlin1 : noiseOp ρ g1 y = u y - v y := by
        have : g1 = fun z => A z + (-1) * B z := funext fun z => by rw [hg1 z]; ring
        rw [this, noiseOp_add, noiseOp_const_mul]
        ring
      change ((1 + ρ) / 2) * noiseOp ρ g0 y + ((1 - ρ) / 2) * noiseOp ρ g1 y = u y + ρ * v y
      rw [hlin0, hlin1]
      ring
    have hT1 : ∀ y, noiseOp ρ g (Fin.cons true y) = u y - ρ * v y := by
      intro y
      rw [noiseOp_succ, boolSign_true, mul_neg_one]
      have hlin0 : noiseOp ρ g0 y = u y + v y := by
        have : g0 = fun z => A z + B z := funext hg0
        rw [this, noiseOp_add]
      have hlin1 : noiseOp ρ g1 y = u y - v y := by
        have : g1 = fun z => A z + (-1) * B z := funext fun z => by rw [hg1 z]; ring
        rw [this, noiseOp_add, noiseOp_const_mul]
        ring
      change ((1 + -ρ) / 2) * noiseOp ρ g0 y + ((1 - -ρ) / 2) * noiseOp ρ g1 y = u y - ρ * v y
      rw [hlin0, hlin1]
      ring
    have havg : cubeExpect (fun x => (noiseOp ρ g x) ^ 4) =
        cubeExpect (fun y => (u y) ^ 4) + 2 * cubeExpect (fun y => (u y) ^ 2 * (v y) ^ 2) +
          (1 / 9) * cubeExpect (fun y => (v y) ^ 4) := by
      rw [cubeExpect_succ]
      simp_rw [hT0, hT1]
      have hcomb : (cubeExpect (fun y => (u y + ρ * v y) ^ 4) +
          cubeExpect (fun y => (u y - ρ * v y) ^ 4)) / 2 =
          cubeExpect (fun y => ((u y + ρ * v y) ^ 4 + (u y - ρ * v y) ^ 4) / 2) := by
        rw [← cubeExpect_add, div_eq_inv_mul, ← cubeExpect_const_mul]
        congr 1; funext y; ring
      rw [hcomb]
      have hexp : ∀ y, ((u y + ρ * v y) ^ 4 + (u y - ρ * v y) ^ 4) / 2 =
          (u y) ^ 4 + 2 * ((u y) ^ 2 * (v y) ^ 2) + (1 / 9) * (v y) ^ 4 := by
        intro y
        have h1 : ((u y + ρ * v y) ^ 4 + (u y - ρ * v y) ^ 4) / 2 =
            (u y) ^ 4 + 6 * ρ ^ 2 * ((u y) ^ 2 * (v y) ^ 2) + ρ ^ 4 * (v y) ^ 4 := by ring
        rw [h1, hρ2, hρ4]
        ring
      simp_rw [hexp]
      rw [cubeExpect_add, cubeExpect_add, cubeExpect_const_mul, cubeExpect_const_mul]
    have hEu : cubeExpect (fun y => (u y) ^ 4) ≤ (cubeExpect (fun y => (A y) ^ 2)) ^ 2 := ih A
    have hEv : cubeExpect (fun y => (v y) ^ 4) ≤ (cubeExpect (fun y => (B y) ^ 2)) ^ 2 := ih B
    have hEA : 0 ≤ cubeExpect (fun y => (A y) ^ 2) := cubeExpect_nonneg (fun y => sq_nonneg _)
    have hEB : 0 ≤ cubeExpect (fun y => (B y) ^ 2) := cubeExpect_nonneg (fun y => sq_nonneg _)
    have hEv0 : 0 ≤ cubeExpect (fun y => (v y) ^ 4) := cubeExpect_nonneg (fun y => by positivity)
    have hcs := cubeExpect_cauchy_schwarz (fun y => (u y) ^ 2) (fun y => (v y) ^ 2)
    have hcs' : (cubeExpect (fun y => (u y) ^ 2 * (v y) ^ 2)) ^ 2 ≤
        (cubeExpect (fun y => (A y) ^ 2) * cubeExpect (fun y => (B y) ^ 2)) ^ 2 := by
      have hu4 : ∀ y, ((u y) ^ 2) ^ 2 = (u y) ^ 4 := fun y => by ring
      have hv4 : ∀ y, ((v y) ^ 2) ^ 2 = (v y) ^ 4 := fun y => by ring
      simp_rw [hu4, hv4] at hcs
      calc (cubeExpect (fun y => (u y) ^ 2 * (v y) ^ 2)) ^ 2
          ≤ cubeExpect (fun y => (u y) ^ 4) * cubeExpect (fun y => (v y) ^ 4) := hcs
        _ ≤ (cubeExpect (fun y => (A y) ^ 2)) ^ 2 * (cubeExpect (fun y => (B y) ^ 2)) ^ 2 :=
            mul_le_mul hEu hEv hEv0 (sq_nonneg _)
        _ = (cubeExpect (fun y => (A y) ^ 2) * cubeExpect (fun y => (B y) ^ 2)) ^ 2 := by ring
    have hcross : cubeExpect (fun y => (u y) ^ 2 * (v y) ^ 2) ≤
        cubeExpect (fun y => (A y) ^ 2) * cubeExpect (fun y => (B y) ^ 2) := by
      have hnn : 0 ≤ cubeExpect (fun y => (A y) ^ 2) * cubeExpect (fun y => (B y) ^ 2) :=
        mul_nonneg hEA hEB
      nlinarith [sq_nonneg (cubeExpect (fun y => (u y) ^ 2 * (v y) ^ 2) -
        cubeExpect (fun y => (A y) ^ 2) * cubeExpect (fun y => (B y) ^ 2))]
    have hg_sq : cubeExpect (fun x => (g x) ^ 2) =
        cubeExpect (fun y => (A y) ^ 2) + cubeExpect (fun y => (B y) ^ 2) := by
      rw [cubeExpect_succ, ← cubeExpect_add]
      rw [div_eq_inv_mul, ← cubeExpect_add, ← cubeExpect_const_mul]
      congr 1; funext y
      dsimp [A, B, g0, g1]
      ring
    rw [havg, hg_sq]
    nlinarith

lemma dual_hc_trivalent {n : ℕ} (h : BoolCube n → ℝ)
    (htri : ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1) :
    (cubeExpect (fun x => (noiseOp (1 / Real.sqrt 3) h x) ^ 2)) ^ 2 ≤
      (cubeExpect (fun x => (h x) ^ 2)) ^ 3 := by
  set ρ : ℝ := 1 / Real.sqrt 3
  let u : BoolCube n → ℝ := noiseOp ρ h
  let a : BoolCube n → ℝ := fun x => (h x) ^ 2
  have ha_id : ∀ x, a x * a x = a x := by
    intro x
    dsimp [a]
    rcases htri x with hx | hx | hx <;> rw [hx] <;> norm_num
  have hha : ∀ x, h x * a x = h x := by
    intro x
    dsimp [a]
    rcases htri x with hx | hx | hx <;> rw [hx] <;> norm_num
  have hEu2_nn : 0 ≤ cubeExpect (fun x => (u x) ^ 2) := cubeExpect_nonneg (fun x => sq_nonneg _)
  have hEh2_nn : 0 ≤ cubeExpect (fun x => (h x) ^ 2) := cubeExpect_nonneg (fun x => sq_nonneg _)
  by_cases hEu0 : cubeExpect (fun x => (u x) ^ 2) = 0
  · rw [hEu0, zero_pow (by norm_num)]
    exact pow_nonneg hEh2_nn 3
  · have hEu_pos : 0 < cubeExpect (fun x => (u x) ^ 2) := lt_of_le_of_ne hEu2_nn (Ne.symm hEu0)
    have hself : cubeExpect (fun x => (u x) ^ 2) =
        cubeExpect (fun x => h x * (a x * noiseOp ρ u x)) := by
      have h1 : cubeExpect (fun x => (u x) ^ 2) = cubeInner (noiseOp ρ h) u := by
        unfold cubeInner u
        congr 1; funext x; ring
      rw [h1, ← noiseOp_self_adjoint]
      unfold cubeInner
      congr 1; funext x
      rw [← mul_assoc, hha x]
    have hcs1 := cubeExpect_cauchy_schwarz h (fun x => a x * noiseOp ρ u x)
    rw [← hself] at hcs1
    have hsq_a : ∀ x, (a x * noiseOp ρ u x) ^ 2 = a x * (noiseOp ρ u x) ^ 2 := by
      intro x
      calc (a x * noiseOp ρ u x) ^ 2 = (a x * a x) * (noiseOp ρ u x) ^ 2 := by ring
        _ = a x * (noiseOp ρ u x) ^ 2 := by rw [ha_id x]
    simp_rw [hsq_a] at hcs1
    have hcs2 := cubeExpect_cauchy_schwarz a (fun x => (noiseOp ρ u x) ^ 2)
    have ha2 : ∀ x, (a x) ^ 2 = (h x) ^ 2 := by
      intro x; rw [sq, ha_id x]
    have hTu4 : ∀ x, ((noiseOp ρ u x) ^ 2) ^ 2 = (noiseOp ρ u x) ^ 4 := fun x => by ring
    simp_rw [ha2, hTu4] at hcs2
    have hhc := hypercontractive_2_4 u
    have hmid_nn : 0 ≤ cubeExpect (fun x => a x * (noiseOp ρ u x) ^ 2) :=
      cubeExpect_nonneg (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have h4 : ((cubeExpect (fun x => (u x) ^ 2)) ^ 2) ^ 2 ≤
        (cubeExpect (fun x => (h x) ^ 2)) ^ 3 * (cubeExpect (fun x => (u x) ^ 2)) ^ 2 := by
      calc ((cubeExpect (fun x => (u x) ^ 2)) ^ 2) ^ 2
          ≤ (cubeExpect (fun x => (h x) ^ 2) * cubeExpect (fun x => a x * (noiseOp ρ u x) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (cubeExpect (fun x => (h x) ^ 2)) ^ 2 *
            (cubeExpect (fun x => a x * (noiseOp ρ u x) ^ 2)) ^ 2 := by ring
        _ ≤ (cubeExpect (fun x => (h x) ^ 2)) ^ 2 *
            (cubeExpect (fun x => (h x) ^ 2) * cubeExpect (fun x => (noiseOp ρ u x) ^ 4)) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ ≤ (cubeExpect (fun x => (h x) ^ 2)) ^ 2 *
            (cubeExpect (fun x => (h x) ^ 2) * (cubeExpect (fun x => (u x) ^ 2)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhc hEh2_nn) (sq_nonneg _)
        _ = (cubeExpect (fun x => (h x) ^ 2)) ^ 3 * (cubeExpect (fun x => (u x) ^ 2)) ^ 2 := by ring
    have hsq_pos : 0 < (cubeExpect (fun x => (u x) ^ 2)) ^ 2 := pow_pos hEu_pos 2
    nlinarith

private lemma cubeExpect_flip {n : ℕ} (i : Fin n) (f : BoolCube n → ℝ) :
    cubeExpect (fun x => f (Function.update x i !(x i))) = cubeExpect f := by
  unfold cubeExpect
  congr 1
  let e : BoolCube n ≃ BoolCube n :=
    { toFun := fun x => Function.update x i !(x i)
      invFun := fun x => Function.update x i !(x i)
      left_inv := fun x => by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      right_inv := fun x => by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj] }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma chi_flip {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (x : BoolCube n) :
    chi S (Function.update x i !(x i)) = if i ∈ S then -chi S x else chi S x := by
  unfold chi
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
    simp only [Function.update_self, boolSign_not, neg_mul]
    congr 2
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hji]
  · simp only [hi, ↓reduceIte]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [hji]

private lemma fourierCoeff_deriv {n : ℕ} (i : Fin n) (f : BoolCube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x - f (Function.update x i !(x i))) S =
      if i ∈ S then 2 * fourierCoeff f S else 0 := by
  unfold fourierCoeff cubeInner
  have hsub : cubeExpect (fun x => (f x - f (Function.update x i !(x i))) * chi S x) =
      cubeExpect (fun x => f x * chi S x) -
      cubeExpect (fun x => f (Function.update x i !(x i)) * chi S x) := by
    simp_rw [sub_mul]
    exact cubeExpect_sub _ _
  rw [hsub]
  have hflip : cubeExpect (fun x => f (Function.update x i !(x i)) * chi S x) =
      cubeExpect (fun x => f x * chi S (Function.update x i !(x i))) := by
    have h := cubeExpect_flip i (fun x => f x * chi S (Function.update x i !(x i)))
    rw [← h]
    congr 1; funext x
    congr 2
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hflip]
  simp_rw [chi_flip]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, mul_neg]
    have hneg : cubeExpect (fun x => -(f x * chi S x)) = -cubeExpect (fun x => f x * chi S x) := by
      have := cubeExpect_const_mul (-1) (fun x => f x * chi S x)
      simpa using this
    rw [hneg]
    ring
  · simp only [hi, ↓reduceIte, sub_self]

lemma cubeInf_eq_fourier {n : ℕ} (i : Fin n) (h : BoolCube n → Bool) :
    cubeInf i h =
      4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
        (fourierCoeff (fun x => if h x then 1 else 0) S) ^ 2 := by
  let f : BoolCube n → ℝ := fun x => if h x then 1 else 0
  let D : BoolCube n → ℝ := fun x => f x - f (Function.update x i !(x i))
  have hinf : cubeInf i h = cubeExpect (fun x => (D x) ^ 2) := by
    unfold cubeInf
    congr 1; funext x
    dsimp [D, f]
    cases hx : h x <;> cases hy : h (Function.update x i !(x i)) <;> norm_num
  rw [hinf, parseval]
  simp_rw [D, fourierCoeff_deriv]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  split_ifs <;> ring

lemma totalInf_eq_fourier {n : ℕ} (h : BoolCube n → Bool) :
    totalInf h =
      4 * ∑ S : Finset (Fin n), (S.card : ℝ) *
        (fourierCoeff (fun x => if h x then 1 else 0) S) ^ 2 := by
  unfold totalInf
  simp_rw [cubeInf_eq_fourier]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun i : Fin n => i ∈ S)) = S := by
    ext i; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]

lemma cubeInf_nonneg {n : ℕ} (i : Fin n) (h : BoolCube n → Bool) : 0 ≤ cubeInf i h := by
  unfold cubeInf
  exact cubeExpect_nonneg (fun x => by split_ifs <;> norm_num)

lemma totalInf_nonneg {n : ℕ} (h : BoolCube n → Bool) : 0 ≤ totalInf h :=
  Finset.sum_nonneg (fun i _ => cubeInf_nonneg i h)

theorem uniform_friedgut {n : ℕ} (h : BoolCube n → Bool) {M ε : ℝ}
    (hM : totalInf h ≤ M) (hε : 0 < ε) :
    ∃ (J : Finset (Fin n)) (g : BoolCube n → Bool),
      J.card ≤ Nat.ceil (4 * M ^ 3 / ε ^ 2 * 9 ^ Nat.ceil (2 * M / ε)) ∧
      DependsOn g J ∧
      cubeExpect (fun x => if h x ≠ g x then 1 else 0) ≤ ε := by
  let f : BoolCube n → ℝ := fun x => if h x then 1 else 0
  have hM0 : 0 ≤ M := le_trans (totalInf_nonneg h) hM
  -- Helper: truncating Fourier expansion to J gives a J-junta g with L2 error bound
  have hround : ∀ J : Finset (Fin n),
      ∃ g : BoolCube n → Bool, DependsOn g J ∧
        cubeExpect (fun x => if h x ≠ g x then 1 else 0) ≤
          4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S ⊆ J),
            (fourierCoeff f S) ^ 2 := by
    intro J
    let fJ : BoolCube n → ℝ := fun x =>
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ J),
        fourierCoeff f S * chi S x
    let g : BoolCube n → Bool := fun x => decide (1 / 2 ≤ fJ x)
    refine ⟨g, ?_, ?_⟩
    · intro x y hxy
      have hfJ : fJ x = fJ y := by
        dsimp [fJ]
        refine Finset.sum_congr rfl (fun S hS => ?_)
        have hSJ : S ⊆ J := (Finset.mem_filter.mp hS).2
        congr 1
        unfold chi
        refine Finset.prod_congr rfl (fun i hi => by rw [hxy i (hSJ hi)])
      dsimp [g]
      rw [hfJ]
    · have hpt : ∀ x, (if h x ≠ g x then (1 : ℝ) else 0) ≤ 4 * (f x - fJ x) ^ 2 := by
        intro x
        by_cases hne : h x ≠ g x
        · simp [hne]
          dsimp [f, g] at hne ⊢
          cases hx : h x
          · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, neg_sq]
            have hge : 1 / 2 ≤ fJ x := by
              have : decide (1 / 2 ≤ fJ x) = true := by
                cases hd : decide (1 / 2 ≤ fJ x)
                · exact False.elim (hne (by rw [hx, hd]))
                · rfl
              exact of_decide_eq_true this
            nlinarith
          · simp only [↓reduceIte]
            have hlt : ¬ (1 / 2 ≤ fJ x) := by
              have : decide (1 / 2 ≤ fJ x) = false := by
                cases hd : decide (1 / 2 ≤ fJ x)
                · rfl
                · exact False.elim (hne (by rw [hx, hd]))
              exact of_decide_eq_false this
            push Not at hlt
            nlinarith
        · simp [hne]
          positivity
      have hdiff : ∀ x, f x - fJ x =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S ⊆ J),
            fourierCoeff f S * chi S x := by
        intro x
        conv_lhs => rw [walsh_expansion f x]
        dsimp [fJ]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S ⊆ J)]
        ring
      have hfc_diff : ∀ T : Finset (Fin n),
          fourierCoeff (fun x => f x - fJ x) T =
            if ¬ T ⊆ J then fourierCoeff f T else 0 := by
        intro T
        change cubeExpect (fun x => (f x - fJ x) * chi T x) =
          if ¬ T ⊆ J then fourierCoeff f T else 0
        simp_rw [hdiff]
        have h1 : ∀ x, (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S ⊆ J),
            fourierCoeff f S * chi S x) * chi T x =
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S ⊆ J),
              fourierCoeff f S * (chi S x * chi T x) := by
          intro x; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun S _ => by ring)
        simp_rw [h1]
        rw [cubeExpect_sum]
        have h2 : ∀ S, cubeExpect (fun x => fourierCoeff f S * (chi S x * chi T x)) =
            if S = T then fourierCoeff f S else 0 := by
          intro S
          rw [cubeExpect_const_mul]
          have ho := chi_orthonormal S T
          unfold cubeInner at ho
          rw [ho]
          split_ifs <;> ring
        simp_rw [h2]
        simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
      calc cubeExpect (fun x => if h x ≠ g x then 1 else 0)
          ≤ cubeExpect (fun x => 4 * (f x - fJ x) ^ 2) := cubeExpect_mono hpt
        _ = 4 * cubeExpect (fun x => (f x - fJ x) ^ 2) := cubeExpect_const_mul 4 _
        _ = 4 * ∑ S : Finset (Fin n), (fourierCoeff (fun x => f x - fJ x) S) ^ 2 := by
            rw [parseval]
        _ = 4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S ⊆ J),
              (fourierCoeff f S) ^ 2 := by
            congr 1
            simp_rw [hfc_diff]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun S _ => ?_)
            split_ifs <;> ring
  by_cases hMzero : M = 0
  · subst hMzero
    rcases hround ∅ with ⟨g, hdep, herr⟩
    refine ⟨∅, g, by simp, hdep, ?_⟩
    have hinf0 : totalInf h = 0 := le_antisymm hM (totalInf_nonneg h)
    have hzero : 4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S ⊆ (∅ : Finset (Fin n))),
        (fourierCoeff f S) ^ 2 ≤ totalInf h := by
      rw [totalInf_eq_fourier]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum (fun S _ => ?_)
      split_ifs with hS
      · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      · have hne : S ≠ ∅ := fun hemp => hS (by rw [hemp])
        have hcard1 : (1 : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        nlinarith [sq_nonneg (fourierCoeff f S)]
    linarith
  · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hMzero)
    set d : ℕ := Nat.ceil (2 * M / ε)
    have hd_ge : 2 * M / ε ≤ (d : ℝ) := Nat.le_ceil _
    have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by positivity) hd_ge
    set τ : ℝ := ε ^ 2 / (4 * M ^ 2 * (9 : ℝ) ^ d)
    have hτ_pos : 0 < τ := by positivity
    let J : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => τ < cubeInf i h)
    rcases hround J with ⟨g, hdep, herr⟩
    refine ⟨J, g, ?_, hdep, ?_⟩
    · -- Bound J.card
      have hmarkov : (J.card : ℝ) * τ ≤ totalInf h := by
        calc (J.card : ℝ) * τ
            = ∑ _i ∈ J, τ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ J, cubeInf i h :=
              Finset.sum_le_sum (fun i hi => le_of_lt (Finset.mem_filter.mp hi).2)
          _ ≤ ∑ i : Fin n, cubeInf i h :=
              Finset.sum_le_univ_sum_of_nonneg (fun i => cubeInf_nonneg i h)
      have hcard_le : (J.card : ℝ) ≤ 4 * M ^ 3 / ε ^ 2 * 9 ^ d := by
        have h1 : (J.card : ℝ) ≤ M / τ := by
          rw [le_div_iff₀ hτ_pos]
          linarith
        have h2 : M / τ = 4 * M ^ 3 / ε ^ 2 * 9 ^ d := by
          dsimp [τ]
          field_simp
        linarith
      exact Nat.cast_le.mp (le_trans hcard_le (Nat.le_ceil _))
    · -- Split S ⊄ J into |S| > d and |S| ≤ d
      have hsplit : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S ⊆ J),
            (fourierCoeff f S) ^ 2 ≤
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card),
            (fourierCoeff f S) ^ 2) +
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S ⊆ J ∧ S.card ≤ d),
            (fourierCoeff f S) ^ 2) := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun S _ => ?_)
        by_cases hSJ : ¬ S ⊆ J <;> by_cases hSd : d < S.card
        · have hnot : ¬ S.card ≤ d := by omega
          simp [hSJ, hSd, hnot]
        · have hle : S.card ≤ d := by omega
          simp [hSJ, hSd, hle]
        · simp only [hSJ, hSd, ↓reduceIte, false_and, add_zero]
          exact sq_nonneg _
        · simp only [hSJ, hSd, ↓reduceIte, false_and, add_zero, le_refl]
      -- High-degree bound: 4 * ∑_{|S| > d} fhat(S)^2 ≤ ε / 2
      have hhigh : 4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card),
          (fourierCoeff f S) ^ 2 ≤ ε / 2 := by
        have h1 : (d : ℝ) * (4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card),
            (fourierCoeff f S) ^ 2) ≤ totalInf h := by
          rw [totalInf_eq_fourier]
          have hmul : (d : ℝ) * (4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card),
              (fourierCoeff f S) ^ 2) =
              4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card),
                (d : ℝ) * (fourierCoeff f S) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun S _ => by ring)
          rw [hmul]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum (fun S _ => ?_)
          split_ifs with hSd
          · have hdlt : (d : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast le_of_lt hSd
            exact mul_le_mul_of_nonneg_right hdlt (sq_nonneg _)
          · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        have h2 : 4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card),
            (fourierCoeff f S) ^ 2 ≤ M / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos]
          linarith
        have h3 : M / (d : ℝ) ≤ ε / 2 := by
          rw [div_le_iff₀ hd_pos]
          have h4 := (div_le_iff₀ hε).mp hd_ge
          linarith
        linarith
      -- Low-degree bound outside J
      have hlow_cover : 4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S ⊆ J ∧ S.card ≤ d),
          (fourierCoeff f S) ^ 2 ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ J),
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ d),
              4 * (fourierCoeff f S) ^ 2 := by
        rw [Finset.mul_sum]
        have hswap : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ J),
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ d),
              4 * (fourierCoeff f S) ^ 2 =
            ∑ S : Finset (Fin n),
              ∑ i : Fin n,
                if i ∉ J ∧ i ∈ S ∧ S.card ≤ d then 4 * (fourierCoeff f S) ^ 2 else 0 := by
          simp_rw [Finset.sum_filter]
          have hpush : ∀ i : Fin n,
              (if i ∉ J then ∑ S : Finset (Fin n),
                  if i ∈ S ∧ S.card ≤ d then 4 * (fourierCoeff f S) ^ 2 else 0 else 0) =
              ∑ S : Finset (Fin n),
                if i ∉ J ∧ i ∈ S ∧ S.card ≤ d then 4 * (fourierCoeff f S) ^ 2 else 0 := by
            intro i
            by_cases hi : i ∉ J
            · simp [hi]
            · simp [hi]
          simp_rw [hpush]
          rw [Finset.sum_comm]
        rw [hswap, Finset.sum_filter]
        refine Finset.sum_le_sum (fun S _ => ?_)
        by_cases hcond : ¬ S ⊆ J ∧ S.card ≤ d
        · simp only [hcond]
          have hex : ∃ i ∈ S, i ∉ J := by
            by_contra hall
            push Not at hall
            exact hcond.1 (fun i hi => hall i hi)
          rcases hex with ⟨i₀, hi₀S, hi₀J⟩
          have hsingle := Finset.single_le_sum
            (f := fun i : Fin n => if i ∉ J ∧ i ∈ S ∧ S.card ≤ d then 4 * (fourierCoeff f S) ^ 2 else 0)
            (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ i₀)
          simpa [hi₀J, hi₀S, hcond.2] using hsingle
        · simp only [hcond]
          exact Finset.sum_nonneg (fun i _ => by split_ifs <;> positivity)
      -- Per-coordinate dual HC bound
      have hcoord : ∀ i : Fin n, i ∉ J →
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ d),
            4 * (fourierCoeff f S) ^ 2 ≤
          (3 : ℝ) ^ d * Real.sqrt τ * cubeInf i h := by
        intro i hiJ
        let D : BoolCube n → ℝ := fun x => f x - f (Function.update x i !(x i))
        have htri : ∀ x, D x = -1 ∨ D x = 0 ∨ D x = 1 := by
          intro x
          dsimp [D, f]
          cases h x <;> cases h (Function.update x i !(x i)) <;> norm_num
        have hDsq : cubeExpect (fun x => (D x) ^ 2) = cubeInf i h := by
          unfold cubeInf
          congr 1; funext x
          dsimp [D, f]
          cases h x <;> cases h (Function.update x i !(x i)) <;> norm_num
        set ρ : ℝ := 1 / Real.sqrt 3
        have hρ2 : ρ ^ 2 = 1 / 3 := by
          dsimp [ρ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have hTsq : cubeExpect (fun x => (noiseOp ρ D x) ^ 2) =
            ∑ S : Finset (Fin n), ((1 / 3 : ℝ) ^ S.card) * (fourierCoeff D S) ^ 2 := by
          rw [parseval]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, hρ2]
        have hsum_le : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ d),
            4 * (fourierCoeff f S) ^ 2 ≤
            (3 : ℝ) ^ d * cubeExpect (fun x => (noiseOp ρ D x) ^ 2) := by
          rw [hTsq, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_le_sum (fun S _ => ?_)
          split_ifs with hcond
          · have hfc : (fourierCoeff D S) ^ 2 = 4 * (fourierCoeff f S) ^ 2 := by
              dsimp [D]; rw [fourierCoeff_deriv]; simp only [hcond.1, ↓reduceIte]; ring
            rw [hfc]
            have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ d * (1 / 3 : ℝ) ^ S.card := by
              have h3 : (3 : ℝ) ^ S.card ≤ (3 : ℝ) ^ d :=
                pow_le_pow_right₀ (by norm_num) hcond.2
              have h3pos : (0 : ℝ) < (3 : ℝ) ^ S.card := by positivity
              rw [one_div_pow, mul_one_div, one_le_div h3pos]
              exact h3
            nlinarith [sq_nonneg (fourierCoeff f S)]
          · positivity
        have hdual := dual_hc_trivalent D htri
        rw [hDsq] at hdual
        have hinf_le : cubeInf i h ≤ τ := by
          have : ¬ (τ < cubeInf i h) := by
            intro hlt
            exact hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
          linarith
        have hsqrt_le : Real.sqrt (cubeInf i h) ≤ Real.sqrt τ := Real.sqrt_le_sqrt hinf_le
        have hET_le : cubeExpect (fun x => (noiseOp ρ D x) ^ 2) ≤
            Real.sqrt τ * cubeInf i h := by
          have hET_nn : 0 ≤ cubeExpect (fun x => (noiseOp ρ D x) ^ 2) :=
            cubeExpect_nonneg (fun x => sq_nonneg _)
          have hinf_nn : 0 ≤ cubeInf i h := cubeInf_nonneg i h
          have hsq_bound : (cubeExpect (fun x => (noiseOp ρ D x) ^ 2)) ^ 2 ≤
              (Real.sqrt τ * cubeInf i h) ^ 2 := by
            calc (cubeExpect (fun x => (noiseOp ρ D x) ^ 2)) ^ 2
                ≤ (cubeInf i h) ^ 3 := hdual
              _ = cubeInf i h * (cubeInf i h) ^ 2 := by ring
              _ ≤ τ * (cubeInf i h) ^ 2 := mul_le_mul_of_nonneg_right hinf_le (sq_nonneg _)
              _ = (Real.sqrt τ) ^ 2 * (cubeInf i h) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hτ_pos)]
              _ = (Real.sqrt τ * cubeInf i h) ^ 2 := by ring
          have hrhs_nn : 0 ≤ Real.sqrt τ * cubeInf i h :=
            mul_nonneg (Real.sqrt_nonneg _) hinf_nn
          nlinarith [sq_nonneg (cubeExpect (fun x => (noiseOp ρ D x) ^ 2) -
            Real.sqrt τ * cubeInf i h)]
        calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ d),
              4 * (fourierCoeff f S) ^ 2
            ≤ (3 : ℝ) ^ d * cubeExpect (fun x => (noiseOp ρ D x) ^ 2) := hsum_le
          _ ≤ (3 : ℝ) ^ d * (Real.sqrt τ * cubeInf i h) :=
              mul_le_mul_of_nonneg_left hET_le (by positivity)
          _ = (3 : ℝ) ^ d * Real.sqrt τ * cubeInf i h := by ring
      have hlow : 4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S ⊆ J ∧ S.card ≤ d),
          (fourierCoeff f S) ^ 2 ≤ ε / 2 := by
        have hsum_coords : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ J),
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ d),
              4 * (fourierCoeff f S) ^ 2 ≤
            (3 : ℝ) ^ d * Real.sqrt τ * totalInf h := by
          calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ J),
                ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ d),
                  4 * (fourierCoeff f S) ^ 2
              ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ J),
                  (3 : ℝ) ^ d * Real.sqrt τ * cubeInf i h :=
                Finset.sum_le_sum (fun i hi => hcoord i (Finset.mem_filter.mp hi).2)
            _ = (3 : ℝ) ^ d * Real.sqrt τ *
                  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ J), cubeInf i h := by
                rw [← Finset.mul_sum]
            _ ≤ (3 : ℝ) ^ d * Real.sqrt τ * totalInf h := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact Finset.sum_le_univ_sum_of_nonneg (fun i => cubeInf_nonneg i h)
        have hsqrt_τ : (3 : ℝ) ^ d * Real.sqrt τ * M = ε / 2 := by
          have h9 : (9 : ℝ) ^ d = ((3 : ℝ) ^ d) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have hsq : Real.sqrt τ = ε / (2 * M * (3 : ℝ) ^ d) := by
            dsimp [τ]
            rw [h9]
            have hrewrite : ε ^ 2 / (4 * M ^ 2 * ((3 : ℝ) ^ d) ^ 2) =
                (ε / (2 * M * (3 : ℝ) ^ d)) ^ 2 := by ring
            rw [hrewrite, Real.sqrt_sq (by positivity)]
          rw [hsq]
          field_simp
        have hleM : (3 : ℝ) ^ d * Real.sqrt τ * totalInf h ≤ (3 : ℝ) ^ d * Real.sqrt τ * M :=
          mul_le_mul_of_nonneg_left hM (by positivity)
        linarith
      linarith

/-! ## Module 2: Biased Junta Approximation, Disjoint-Pair Spectral Barrier, and Mask Correlation -/

def biasWeight {n : ℕ} (p : ℝ) (x : BoolCube n) : ℝ :=
  ∏ i : Fin n, if x i then p else 1 - p

def biasPoly {n : ℕ} (f : BoolCube n → ℝ) (p : ℝ) : ℝ :=
  ∑ x : BoolCube n, biasWeight p x * f x

def biasCoordDeriv {n : ℕ} (f : BoolCube n → ℝ) (i : Fin n) (p : ℝ) : ℝ :=
  ∑ x : BoolCube n,
    if x i = false then
      (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
        (f (Function.update x i true) - f (Function.update x i false))
    else 0

def biasTotalDeriv {n : ℕ} (f : BoolCube n → ℝ) (p : ℝ) : ℝ :=
  ∑ i : Fin n, biasCoordDeriv f i p

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℝ → ℝ) (g' : ι → ℝ) (p : ℝ)
    (hg : ∀ i ∈ s, HasDerivAt (g i) (g' i) p) :
    HasDerivAt (fun t => ∏ i ∈ s, g i t)
      (∑ i ∈ s, (∏ j ∈ s.erase i, g j p) * g' i) p := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const p (1 : ℝ)
  | insert a s ha ih =>
    have ha_d : HasDerivAt (g a) (g' a) p := hg a (Finset.mem_insert_self a s)
    have hs_d := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hmul := ha_d.mul hs_d
    have hfun : (fun t => ∏ i ∈ insert a s, g i t) = fun t => g a t * ∏ i ∈ s, g i t := by
      funext t; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have hrest : ∑ i ∈ s, (∏ j ∈ (insert a s).erase i, g j p) * g' i =
        g a p * ∑ i ∈ s, (∏ j ∈ s.erase i, g j p) * g' i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      ring
    rw [hrest]
    ring

lemma biasWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : BoolCube n) :
    0 ≤ biasWeight p x := by
  unfold biasWeight
  refine Finset.prod_nonneg (fun i _ => ?_)
  cases x i <;> dsimp <;> linarith

lemma biasWeight_sum_one {n : ℕ} (p : ℝ) :
    ∑ x : BoolCube n, biasWeight p x = 1 := by
  unfold biasWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then p else 1 - p)]
  simp

lemma biasPoly_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : BoolCube n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ biasPoly f p :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (biasWeight_nonneg hp0 hp1 x) (hf x))

lemma biasPoly_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : BoolCube n → ℝ} (hf : ∀ x, f x ≤ 1) :
    biasPoly f p ≤ 1 := by
  calc biasPoly f p
      ≤ ∑ x : BoolCube n, biasWeight p x * 1 :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hf x) (biasWeight_nonneg hp0 hp1 x))
    _ = 1 := by simp [biasWeight_sum_one]

lemma biasPoly_hasDerivAt {n : ℕ} (f : BoolCube n → ℝ) (p : ℝ) :
    HasDerivAt (biasPoly f) (biasTotalDeriv f p) p := by
  unfold biasPoly biasTotalDeriv
  have hterm : ∀ x : BoolCube n,
      HasDerivAt (fun t => biasWeight t x * f x)
        ((∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
          (if x i then (1 : ℝ) else -1)) * f x) p := by
    intro x
    have hprod : HasDerivAt (fun t => ∏ i : Fin n, if x i then t else 1 - t)
        (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
          (if x i then (1 : ℝ) else -1)) p := by
      refine hasDerivAt_finset_prod Finset.univ
        (fun i t => if x i then t else 1 - t)
        (fun i => if x i then (1 : ℝ) else -1) p ?_
      intro i _
      cases x i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
      · simp only [↓reduceIte]
        exact hasDerivAt_id p
    exact hprod.mul_const (f x)
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (BoolCube n))) (fun x _ => hterm x)
  convert hsum using 1
  symm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold biasCoordDeriv
  have hsplit : ∑ x : BoolCube n,
      (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
        (if x i then (1 : ℝ) else -1) * f x =
      (∑ x ∈ Finset.univ.filter (fun x : BoolCube n => x i = true),
        (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) * f x) -
      (∑ x ∈ Finset.univ.filter (fun x : BoolCube n => x i = false),
        (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) * f x) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : BoolCube n => x i = true)]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : BoolCube n => x i = true),
        (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
          (if x i then (1 : ℝ) else -1) * f x =
        ∑ x ∈ Finset.univ.filter (fun x : BoolCube n => x i = true),
          (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) * f x := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hxt : x i = true := (Finset.mem_filter.mp hx).2
      simp [hxt]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : BoolCube n => ¬ x i = true),
        (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) *
          (if x i then (1 : ℝ) else -1) * f x =
        - ∑ x ∈ Finset.univ.filter (fun x : BoolCube n => x i = false),
          (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) * f x := by
      have hfilt : Finset.univ.filter (fun x : BoolCube n => ¬ x i = true) =
          Finset.univ.filter (fun x : BoolCube n => x i = false) := by
        ext x; simp
      rw [hfilt, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hxf : x i = false := (Finset.mem_filter.mp hx).2
      simp [hxf]
    rw [h1, h2]
    ring
  rw [hsplit]
  have hbij : ∑ x ∈ Finset.univ.filter (fun x : BoolCube n => x i = true),
      (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) * f x =
      ∑ x ∈ Finset.univ.filter (fun x : BoolCube n => x i = false),
        (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) * f (Function.update x i true) := by
    refine Finset.sum_bij (fun x _ => Function.update x i false) ?_ ?_ ?_ ?_
    · intro x _
      simp
    · intro x1 hx1 x2 hx2 heq
      have h1t : x1 i = true := (Finset.mem_filter.mp hx1).2
      have h2t : x2 i = true := (Finset.mem_filter.mp hx2).2
      funext j
      by_cases hj : j = i
      · subst hj; rw [h1t, h2t]
      · have := congrFun heq j
        simpa [hj] using this
    · intro y hy
      have hyf : y i = false := (Finset.mem_filter.mp hy).2
      refine ⟨Function.update y i true, by simp, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp [hyf]
      · simp [hj]
    · intro x hx
      have hxt : x i = true := (Finset.mem_filter.mp hx).2
      have hprod : ∏ j ∈ Finset.univ.erase i, (if x j then p else 1 - p) =
          ∏ j ∈ Finset.univ.erase i, (if Function.update x i false j then p else 1 - p) := by
        refine Finset.prod_congr rfl (fun j hj => ?_)
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hji]
      have hupd : Function.update (Function.update x i false) i true = x := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hxt]
        · simp [hj]
      rw [hprod, hupd]
  rw [hbij, ← Finset.sum_sub_distrib, ← Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hxf : x i = false := (Finset.mem_filter.mp hx).2
  have hupd : Function.update x i false = x := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [hxf]
    · simp [hj]
  rw [hupd]
  ring

private lemma continuous_finset_sum_aux {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun t => ∑ i ∈ s, g i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun t => ∑ i ∈ insert a s, g i t) = fun t => g a t + ∑ i ∈ s, g i t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma continuous_finset_prod_aux {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun t => ∏ i ∈ s, g i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun t => ∏ i ∈ insert a s, g i t) = fun t => g a t * ∏ i ∈ s, g i t := by
      funext t; exact Finset.prod_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).mul (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

lemma biasTotalDeriv_continuous {n : ℕ} (f : BoolCube n → ℝ) :
    Continuous (biasTotalDeriv f) := by
  unfold biasTotalDeriv biasCoordDeriv
  refine continuous_finset_sum_aux _ _ (fun i _ => continuous_finset_sum_aux _ _ (fun x _ => ?_))
  by_cases hxf : x i = false
  · simp only [hxf, ↓reduceIte]
    refine Continuous.mul ?_ continuous_const
    change Continuous (fun p => ∏ j ∈ Finset.univ.erase i, if x j = true then p else 1 - p)
    refine continuous_finset_prod_aux _ _ (fun j _ => ?_)
    cases x j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact continuous_const.sub continuous_id
    · simp only [↓reduceIte]
      exact continuous_id
  · simp only [hxf]
    exact continuous_const

lemma biasCoordDeriv_nonneg {n : ℕ} {f : BoolCube n → ℝ}
    (hmono : ∀ x y : BoolCube n, x ≤ y → f x ≤ f y)
    (i : Fin n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ biasCoordDeriv f i p := by
  unfold biasCoordDeriv
  refine Finset.sum_nonneg (fun x _ => ?_)
  split_ifs
  · refine mul_nonneg ?_ ?_
    · refine Finset.prod_nonneg (fun j _ => ?_)
      cases x j <;> dsimp <;> linarith
    · have hle : Function.update x i false ≤ Function.update x i true := by
        intro j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      linarith [hmono _ _ hle]
  · exact le_refl 0

lemma biasTotalDeriv_nonneg {n : ℕ} {f : BoolCube n → ℝ}
    (hmono : ∀ x y : BoolCube n, x ≤ y → f x ≤ f y)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ biasTotalDeriv f p :=
  Finset.sum_nonneg (fun i _ => biasCoordDeriv_nonneg hmono i hp0 hp1)

lemma biasPoly_mono {n : ℕ} {f : BoolCube n → ℝ}
    (hmono : ∀ x y : BoolCube n, x ≤ y → f x ≤ f y) :
    MonotoneOn (biasPoly f) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
  · exact fun p _ => (biasPoly_hasDerivAt f p).continuousAt.continuousWithinAt
  · exact fun p _ => (biasPoly_hasDerivAt f p).differentiableAt.differentiableWithinAt
  · intro p hp
    have hp' : p ∈ Set.Icc (0 : ℝ) 1 := interior_subset hp
    rw [(biasPoly_hasDerivAt f p).deriv]
    exact biasTotalDeriv_nonneg hmono hp'.1 hp'.2

lemma exists_dyadic_small_deriv {n : ℕ} (h : BoolCube n → Bool)
    (hmono : ∀ x y : BoolCube n, x ≤ y → h x ≤ h y)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    ∃ (ℓ k : ℕ), 0 < k ∧ k < 2 ^ ℓ ∧
      a < (k : ℝ) / (2 : ℝ) ^ ℓ ∧ (k : ℝ) / (2 : ℝ) ^ ℓ < b ∧
      biasTotalDeriv (fun x => if h x then 1 else 0) ((k : ℝ) / (2 : ℝ) ^ ℓ) < 2 / (b - a) := by
  let f : BoolCube n → ℝ := fun x => if h x then 1 else 0
  have hf_mono : ∀ x y : BoolCube n, x ≤ y → f x ≤ f y := by
    intro x y hxy
    have hle := hmono x y hxy
    dsimp [f]
    cases hx : h x <;> cases hy : h y
    · norm_num
    · norm_num
    · rw [hx, hy] at hle; exact absurd hle (by decide)
    · norm_num
  have hcont : ContinuousOn (biasPoly f) (Set.Icc a b) :=
    fun p _ => (biasPoly_hasDerivAt f p).continuousAt.continuousWithinAt
  have hderiv : ∀ p ∈ Set.Ioo a b, HasDerivAt (biasPoly f) (biasTotalDeriv f p) p :=
    fun p _ => biasPoly_hasDerivAt f p
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (biasPoly f) (biasTotalDeriv f) hab hcont hderiv
  have hFa : 0 ≤ biasPoly f a :=
    biasPoly_nonneg ha0 (by linarith) (fun x => by dsimp [f]; split_ifs <;> norm_num)
  have hFb : biasPoly f b ≤ 1 :=
    biasPoly_le_one (by linarith) hb1 (fun x => by dsimp [f]; split_ifs <;> norm_num)
  have hFc_lt : biasTotalDeriv f c < 2 / (b - a) := by
    rw [hslope]
    have hba : 0 < b - a := by linarith
    rw [div_lt_div_iff_of_pos_right hba]
    linarith
  have hopen : IsOpen {p : ℝ | biasTotalDeriv f p < 2 / (b - a)} :=
    isOpen_lt (biasTotalDeriv_continuous f) continuous_const
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen c hFc_lt
  set r : ℝ := min (c - a) (min (b - c) δ)
  have hr : 0 < r := lt_min (by linarith [hc.1]) (lt_min (by linarith [hc.2]) hδpos)
  obtain ⟨ℓ, hℓ⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  set k : ℕ := Nat.floor (c * (2 : ℝ) ^ ℓ)
  have hk_le : (k : ℝ) ≤ c * (2 : ℝ) ^ ℓ := Nat.floor_le (by nlinarith [hc.1, ha0])
  have hk_gt : c * (2 : ℝ) ^ ℓ - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one (c * (2 : ℝ) ^ ℓ)
    linarith
  have hq_le : (k : ℝ) / (2 : ℝ) ^ ℓ ≤ c := (div_le_iff₀ hpow_pos).mpr hk_le
  have hq_gt : c - (1 / 2 : ℝ) ^ ℓ < (k : ℝ) / (2 : ℝ) ^ ℓ := by
    rw [one_div_pow, lt_div_iff₀ hpow_pos]
    have h1 : (c - 1 / (2 : ℝ) ^ ℓ) * (2 : ℝ) ^ ℓ = c * (2 : ℝ) ^ ℓ - 1 := by
      field_simp
    linarith
  have hq_a : a < (k : ℝ) / (2 : ℝ) ^ ℓ := by
    have : (1 / 2 : ℝ) ^ ℓ < c - a := lt_of_lt_of_le hℓ (min_le_left _ _)
    linarith
  have hq_b : (k : ℝ) / (2 : ℝ) ^ ℓ < b := lt_of_le_of_lt hq_le hc.2
  have hq_ball : (k : ℝ) / (2 : ℝ) ^ ℓ ∈ Metric.ball c δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : (1 / 2 : ℝ) ^ ℓ < δ := lt_of_lt_of_le hℓ (le_trans (min_le_right _ _) (min_le_right _ _))
    constructor <;> linarith
  have hk_pos : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := by
      have : (0 : ℝ) < (k : ℝ) / (2 : ℝ) ^ ℓ := lt_of_le_of_lt ha0 hq_a
      exact (div_pos_iff_of_pos_right hpow_pos).mp this
    exact_mod_cast this
  have hk_lt : k < 2 ^ ℓ := by
    have : (k : ℝ) < (2 : ℝ) ^ ℓ := by
      have : (k : ℝ) / (2 : ℝ) ^ ℓ < 1 := lt_of_lt_of_le hq_b hb1
      exact (div_lt_one hpow_pos).mp this
    exact_mod_cast this
  exact ⟨ℓ, k, hk_pos, hk_lt, hq_a, hq_b, hball hq_ball⟩

/-! ### Lexicographic Threshold and Uniform Lift -/

def lexThreshold : (ℓ : ℕ) → ℕ → BoolCube ℓ → Bool
  | 0, k, _ => decide (1 ≤ k)
  | ℓ + 1, k, x =>
    if k ≤ 2 ^ ℓ then
      if x 0 then lexThreshold ℓ k (Fin.tail x) else false
    else
      if x 0 then true else lexThreshold ℓ (k - 2 ^ ℓ) (Fin.tail x)

lemma lexThreshold_mean :
    ∀ (ℓ k : ℕ), k ≤ 2 ^ ℓ →
      cubeExpect (fun x : BoolCube ℓ => if lexThreshold ℓ k x then 1 else 0) =
        (k : ℝ) / (2 : ℝ) ^ ℓ := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro k hk
    rw [cubeExpect_zero]
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [lexThreshold]
  | succ ℓ ih =>
    intro k hk
    rw [cubeExpect_succ]
    by_cases hle : k ≤ 2 ^ ℓ
    · have h0 : ∀ y : BoolCube ℓ, lexThreshold (ℓ + 1) k (Fin.cons false y) = false := by
        intro y; simp [lexThreshold, hle]
      have h1 : ∀ y : BoolCube ℓ, lexThreshold (ℓ + 1) k (Fin.cons true y) = lexThreshold ℓ k y := by
        intro y; simp [lexThreshold, hle]
      simp_rw [h0, h1]
      have hz : cubeExpect (fun _ : BoolCube ℓ => if (false : Bool) = true then (1 : ℝ) else 0) = 0 := by
        simpa using cubeExpect_const (n := ℓ) (0 : ℝ)
      rw [hz, ih k hle, pow_succ]
      ring
    · have hgt : 2 ^ ℓ < k := by omega
      have hsub : k - 2 ^ ℓ ≤ 2 ^ ℓ := by
        have : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by ring
        omega
      have h0 : ∀ y : BoolCube ℓ,
          lexThreshold (ℓ + 1) k (Fin.cons false y) = lexThreshold ℓ (k - 2 ^ ℓ) y := by
        intro y; simp [lexThreshold, hle]
      have h1 : ∀ y : BoolCube ℓ, lexThreshold (ℓ + 1) k (Fin.cons true y) = true := by
        intro y; simp [lexThreshold, hle]
      simp_rw [h0, h1]
      have ho : cubeExpect (fun _ : BoolCube ℓ => (1 : ℝ)) = 1 := cubeExpect_const 1
      simp only [↓reduceIte]
      rw [ho, ih (k - 2 ^ ℓ) hsub]
      have hcast : ((k - 2 ^ ℓ : ℕ) : ℝ) = (k : ℝ) - (2 : ℝ) ^ ℓ := by
        rw [Nat.cast_sub (le_of_lt hgt), Nat.cast_pow, Nat.cast_ofNat]
      rw [hcast, pow_succ]
      have hpos : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
      field_simp [hpos]
      ring

lemma cubeInf_le_one {n : ℕ} (i : Fin n) (h : BoolCube n → Bool) : cubeInf i h ≤ 1 := by
  unfold cubeInf
  calc cubeExpect (fun x => if h x ≠ h (Function.update x i !(x i)) then 1 else 0)
      ≤ cubeExpect (fun _ : BoolCube n => (1 : ℝ)) :=
        cubeExpect_mono (fun x => by split_ifs <;> norm_num)
    _ = 1 := cubeExpect_const 1

lemma lexThreshold_totalInf_le_two :
    ∀ (ℓ k : ℕ), totalInf (lexThreshold ℓ k) ≤ 2 := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro k
    unfold totalInf
    simp
  | succ ℓ ih =>
    intro k
    unfold totalInf
    rw [Fin.sum_univ_succ]
    have h0 : cubeInf 0 (lexThreshold (ℓ + 1) k) ≤ 1 := cubeInf_le_one 0 _
    have hsucc_update : ∀ (j : Fin ℓ) (b : Bool) (y : BoolCube ℓ),
        Function.update (Fin.cons (α := fun _ => Bool) b y) j.succ
          (!(Fin.cons (α := fun _ => Bool) b y j.succ)) =
        Fin.cons b (Function.update y j !(y j)) := by
      intro j b y
      funext idx
      refine Fin.cases ?_ ?_ idx
      · simp only [Fin.cons_zero]
        rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero]
      · intro i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
    by_cases hle : k ≤ 2 ^ ℓ
    · have htail : ∀ j : Fin ℓ,
          cubeInf j.succ (lexThreshold (ℓ + 1) k) = (1 / 2 : ℝ) * cubeInf j (lexThreshold ℓ k) := by
        intro j
        unfold cubeInf
        rw [cubeExpect_succ]
        simp_rw [hsucc_update]
        have hf0 : ∀ y : BoolCube ℓ,
            lexThreshold (ℓ + 1) k (Fin.cons false y) = false := by
          intro y; simp [lexThreshold, hle]
        have hf1 : ∀ y : BoolCube ℓ,
            lexThreshold (ℓ + 1) k (Fin.cons true y) = lexThreshold ℓ k y := by
          intro y; simp [lexThreshold, hle]
        simp_rw [hf0, hf1]
        have hz : cubeExpect (fun _ : BoolCube ℓ =>
            if (false : Bool) ≠ false then (1 : ℝ) else 0) = 0 := by
          simpa using cubeExpect_const (n := ℓ) (0 : ℝ)
        rw [hz]
        ring
      simp_rw [htail]
      rw [← Finset.mul_sum]
      have hih : totalInf (lexThreshold ℓ k) ≤ 2 := ih k
      unfold totalInf at hih
      linarith
    · have htail : ∀ j : Fin ℓ,
          cubeInf j.succ (lexThreshold (ℓ + 1) k) =
            (1 / 2 : ℝ) * cubeInf j (lexThreshold ℓ (k - 2 ^ ℓ)) := by
        intro j
        unfold cubeInf
        rw [cubeExpect_succ]
        simp_rw [hsucc_update]
        have hf0 : ∀ y : BoolCube ℓ,
            lexThreshold (ℓ + 1) k (Fin.cons false y) = lexThreshold ℓ (k - 2 ^ ℓ) y := by
          intro y; simp [lexThreshold, hle]
        have hf1 : ∀ y : BoolCube ℓ,
            lexThreshold (ℓ + 1) k (Fin.cons true y) = true := by
          intro y; simp [lexThreshold, hle]
        simp_rw [hf0, hf1]
        have hz : cubeExpect (fun _ : BoolCube ℓ =>
            if (true : Bool) ≠ true then (1 : ℝ) else 0) = 0 := by
          simpa using cubeExpect_const (n := ℓ) (0 : ℝ)
        rw [hz]
        ring
      simp_rw [htail]
      rw [← Finset.mul_sum]
      have hih : totalInf (lexThreshold ℓ (k - 2 ^ ℓ)) ≤ 2 := ih (k - 2 ^ ℓ)
      unfold totalInf at hih
      linarith

def blockEquiv (n ℓ : ℕ) : (Fin n → BoolCube ℓ) ≃ BoolCube (n * ℓ) where
  toFun X idx := X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  invFun x i j := x (finProdFinEquiv (i, j))
  left_inv X := by
    funext i j
    simp only [Equiv.symm_apply_apply]
  right_inv x := by
    funext idx
    change x (finProdFinEquiv (finProdFinEquiv.symm idx)) = x idx
    rw [Equiv.apply_symm_apply]

def blockMap {n : ℕ} (ℓ k : ℕ) (X : Fin n → BoolCube ℓ) : BoolCube n :=
  fun i => lexThreshold ℓ k (X i)

def lexLift {n : ℕ} (ℓ k : ℕ) (h : BoolCube n → Bool) : BoolCube (n * ℓ) → Bool :=
  fun x => h (blockMap ℓ k ((blockEquiv n ℓ).symm x))

lemma lexThreshold_eq_bool_expect (ℓ k : ℕ) (hk : k ≤ 2 ^ ℓ) (b : Bool) :
    cubeExpect (fun z : BoolCube ℓ => if lexThreshold ℓ k z = b then (1 : ℝ) else 0) =
      if b then (k : ℝ) / (2 : ℝ) ^ ℓ else 1 - (k : ℝ) / (2 : ℝ) ^ ℓ := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpt : ∀ z : BoolCube ℓ,
        (if lexThreshold ℓ k z = false then (1 : ℝ) else 0) =
        1 - (if lexThreshold ℓ k z = true then 1 else 0) := by
      intro z; cases lexThreshold ℓ k z <;> norm_num
    simp_rw [hpt]
    rw [cubeExpect_sub, cubeExpect_const, lexThreshold_mean ℓ k hk]
  · simp only [↓reduceIte]
    exact lexThreshold_mean ℓ k hk

lemma lexLift_expect {n : ℕ} (ℓ k : ℕ) (hk : k ≤ 2 ^ ℓ) (F : BoolCube n → ℝ) :
    cubeExpect (fun x : BoolCube (n * ℓ) => F (blockMap ℓ k ((blockEquiv n ℓ).symm x))) =
      biasPoly F ((k : ℝ) / (2 : ℝ) ^ ℓ) := by
  unfold cubeExpect biasPoly biasWeight
  have hreindex : ∑ x : BoolCube (n * ℓ), F (blockMap ℓ k ((blockEquiv n ℓ).symm x)) =
      ∑ X : Fin n → BoolCube ℓ, F (blockMap ℓ k X) := by
    symm
    refine Fintype.sum_equiv (blockEquiv n ℓ) _ _ (fun X => ?_)
    simp
  rw [hreindex]
  have hgroup : ∀ X : Fin n → BoolCube ℓ,
      F (blockMap ℓ k X) =
      ∑ y : BoolCube n, (∏ i : Fin n, if lexThreshold ℓ k (X i) = y i then (1 : ℝ) else 0) * F y := by
    intro X
    have hprod : ∀ y : BoolCube n,
        (∏ i : Fin n, if lexThreshold ℓ k (X i) = y i then (1 : ℝ) else 0) =
        if y = blockMap ℓ k X then 1 else 0 := by
      intro y
      by_cases hy : y = blockMap ℓ k X
      · subst hy
        simp [blockMap]
      · simp only [hy, ↓reduceIte]
        have hne : ∃ i : Fin n, lexThreshold ℓ k (X i) ≠ y i := by
          by_contra hall
          push Not at hall
          exact hy (funext fun i => (hall i).symm)
        rcases hne with ⟨i₀, hi₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    simp_rw [hprod]
    simp
  simp_rw [hgroup]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.sum_mul, ← mul_assoc]
  congr 1
  rw [← Fintype.prod_sum (fun (i : Fin n) (z : BoolCube ℓ) =>
    if lexThreshold ℓ k z = y i then (1 : ℝ) else 0)]
  have hpow : ((2 : ℝ)⁻¹) ^ (n * ℓ) = ∏ _i : Fin n, ((2 : ℝ)⁻¹) ^ ℓ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hm := lexThreshold_eq_bool_expect ℓ k hk (y i)
  unfold cubeExpect at hm
  exact hm

lemma lexLift_totalInf_le {n : ℕ} (ℓ k : ℕ) (hk : k ≤ 2 ^ ℓ)
    (h : BoolCube n → Bool) (hmono : ∀ x y : BoolCube n, x ≤ y → h x ≤ h y) :
    totalInf (lexLift ℓ k h) ≤
      2 * biasTotalDeriv (fun x => if h x then 1 else 0) ((k : ℝ) / (2 : ℝ) ^ ℓ) := by
  let indh : BoolCube n → ℝ := fun x => if h x then 1 else 0
  set q : ℝ := (k : ℝ) / (2 : ℝ) ^ ℓ
  have hcoord : ∀ (i : Fin n) (j : Fin ℓ),
      cubeInf (finProdFinEquiv (i, j)) (lexLift ℓ k h) =
        cubeInf j (lexThreshold ℓ k) * biasCoordDeriv indh i q := by
    intro i j
    unfold cubeInf
    unfold cubeExpect
    have hreindex : ∑ x : BoolCube (n * ℓ),
        (if lexLift ℓ k h x ≠ lexLift ℓ k h (Function.update x (finProdFinEquiv (i, j))
            !(x (finProdFinEquiv (i, j)))) then (1 : ℝ) else 0) =
        ∑ X : Fin n → BoolCube ℓ,
          (if h (blockMap ℓ k X) ≠
            h (blockMap ℓ k (Function.update X i (Function.update (X i) j !(X i j))))
           then (1 : ℝ) else 0) := by
      symm
      refine Fintype.sum_equiv (blockEquiv n ℓ) _ _ (fun X => ?_)
      have hupd : (blockEquiv n ℓ).symm
          (Function.update (blockEquiv n ℓ X) (finProdFinEquiv (i, j))
            !((blockEquiv n ℓ X) (finProdFinEquiv (i, j)))) =
          Function.update X i (Function.update (X i) j !(X i j)) := by
        funext i' j'
        dsimp [blockEquiv]
        by_cases h1 : i' = i
        · subst h1
          by_cases h2 : j' = j
          · subst h2
            simp only [Function.update_self, Equiv.symm_apply_apply]
          · have hne : finProdFinEquiv (i', j') ≠ finProdFinEquiv (i', j) := by
              intro heq
              have := finProdFinEquiv.injective heq
              exact h2 (Prod.mk.inj this).2
            simp only [Function.update_of_ne hne, Function.update_self, Function.update_of_ne h2,
              Equiv.symm_apply_apply]
        · have hne : finProdFinEquiv (i', j') ≠ finProdFinEquiv (i, j) := by
            intro heq
            have := finProdFinEquiv.injective heq
            exact h1 (Prod.mk.inj this).1
          simp only [Function.update_of_ne hne, Function.update_of_ne h1, Equiv.symm_apply_apply]
      simp only [lexLift, Equiv.symm_apply_apply, hupd]
    rw [hreindex]
    have hfactor_pt : ∀ X : Fin n → BoolCube ℓ,
        (if h (blockMap ℓ k X) ≠
          h (blockMap ℓ k (Function.update X i (Function.update (X i) j !(X i j))))
         then (1 : ℝ) else 0) =
        ∑ w : BoolCube n,
          if w i = false then
            (∏ i' : Fin n,
              if i' = i then
                (if lexThreshold ℓ k (X i') ≠
                    lexThreshold ℓ k (Function.update (X i') j !(X i' j))
                 then (1 : ℝ) else 0)
              else
                (if lexThreshold ℓ k (X i') = w i' then (1 : ℝ) else 0)) *
            (indh (Function.update w i true) - indh (Function.update w i false))
          else 0 := by
      intro X
      let y : BoolCube n := Function.update (blockMap ℓ k X) i false
      have hyf : y i = false := by simp [y]
      have hprod_eq : ∀ w : BoolCube n, w i = false →
          (∏ i' : Fin n,
            if i' = i then
              (if lexThreshold ℓ k (X i') ≠
                  lexThreshold ℓ k (Function.update (X i') j !(X i' j))
               then (1 : ℝ) else 0)
            else
              (if lexThreshold ℓ k (X i') = w i' then (1 : ℝ) else 0)) =
          (if w = y then
            (if lexThreshold ℓ k (X i) ≠
                lexThreshold ℓ k (Function.update (X i) j !(X i j))
             then (1 : ℝ) else 0)
          else 0) := by
        intro w hwf
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have hrest : ∏ i' ∈ Finset.univ.erase i,
            (if i' = i then
              (if lexThreshold ℓ k (X i') ≠
                  lexThreshold ℓ k (Function.update (X i') j !(X i' j))
               then (1 : ℝ) else 0)
             else
              (if lexThreshold ℓ k (X i') = w i' then (1 : ℝ) else 0)) =
            if w = y then 1 else 0 := by
          by_cases hwy : w = y
          · subst hwy
            simp only [↓reduceIte]
            refine Finset.prod_eq_one (fun i' hi' => ?_)
            have hne : i' ≠ i := (Finset.mem_erase.mp hi').1
            simp [hne, y, blockMap]
          · simp only [hwy, ↓reduceIte]
            have hex : ∃ i' ∈ Finset.univ.erase i, lexThreshold ℓ k (X i') ≠ w i' := by
              by_contra hall
              push Not at hall
              apply hwy
              funext i'
              by_cases hi' : i' = i
              · subst hi'; rw [hwf, hyf]
              · have := hall i' (Finset.mem_erase.mpr ⟨hi', Finset.mem_univ i'⟩)
                simp [y, blockMap, hi', this]
            rcases hex with ⟨i', hi', hne_val⟩
            have hne : i' ≠ i := (Finset.mem_erase.mp hi').1
            exact Finset.prod_eq_zero hi' (by simp [hne, hne_val])
        rw [hrest]
        split_ifs <;> ring
      have hsum_collapse : ∑ w : BoolCube n,
          (if w i = false then
            (∏ i' : Fin n,
              if i' = i then
                (if lexThreshold ℓ k (X i') ≠
                    lexThreshold ℓ k (Function.update (X i') j !(X i' j))
                 then (1 : ℝ) else 0)
              else
                (if lexThreshold ℓ k (X i') = w i' then (1 : ℝ) else 0)) *
            (indh (Function.update w i true) - indh (Function.update w i false))
          else 0) =
          (if lexThreshold ℓ k (X i) ≠
              lexThreshold ℓ k (Function.update (X i) j !(X i j))
           then (1 : ℝ) else 0) *
          (indh (Function.update y i true) - indh (Function.update y i false)) := by
        have hrew : ∀ w : BoolCube n,
            (if w i = false then
              (∏ i' : Fin n,
                if i' = i then
                  (if lexThreshold ℓ k (X i') ≠
                      lexThreshold ℓ k (Function.update (X i') j !(X i' j))
                   then (1 : ℝ) else 0)
                else
                  (if lexThreshold ℓ k (X i') = w i' then (1 : ℝ) else 0)) *
              (indh (Function.update w i true) - indh (Function.update w i false))
            else 0) =
            if w = y then
              (if lexThreshold ℓ k (X i) ≠
                  lexThreshold ℓ k (Function.update (X i) j !(X i j))
               then (1 : ℝ) else 0) *
              (indh (Function.update w i true) - indh (Function.update w i false))
            else 0 := by
          intro w
          by_cases hwf : w i = false
          · simp only [hwf, ↓reduceIte]
            rw [hprod_eq w hwf]
            split_ifs <;> ring
          · have hne : w ≠ y := fun heq => hwf (heq ▸ hyf)
            simp [hwf, hne]
        simp_rw [hrew]
        simp
      rw [hsum_collapse]
      have hbm1 : blockMap ℓ k X = Function.update y i (lexThreshold ℓ k (X i)) := by
        funext i'
        by_cases hi' : i' = i
        · subst hi'; simp [blockMap]
        · simp [y, hi']
      have hbm2 : blockMap ℓ k (Function.update X i (Function.update (X i) j !(X i j))) =
          Function.update y i (lexThreshold ℓ k (Function.update (X i) j !(X i j))) := by
        funext i'
        by_cases hi' : i' = i
        · subst hi'; simp [blockMap]
        · simp [y, blockMap, hi']
      rw [hbm1, hbm2]
      have hle_y : Function.update y i false ≤ Function.update y i true := by
        intro i'
        by_cases hi' : i' = i
        · subst hi'; simp
        · simp [hi']
      have hmy := hmono _ _ hle_y
      cases hb1 : lexThreshold ℓ k (X i) <;>
        cases hb2 : lexThreshold ℓ k (Function.update (X i) j !(X i j))
      · simp
      · dsimp [indh]
        cases hf : h (Function.update y i false) <;> cases ht : h (Function.update y i true)
        · simp
        · simp
        · rw [hf, ht] at hmy; exact absurd hmy (by decide)
        · simp
      · dsimp [indh]
        cases hf : h (Function.update y i false) <;> cases ht : h (Function.update y i true)
        · simp
        · simp
        · rw [hf, ht] at hmy; exact absurd hmy (by decide)
        · simp
      · simp
    simp_rw [hfactor_pt]
    rw [Finset.sum_comm, Finset.mul_sum]
    unfold biasCoordDeriv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hwf : w i = false
    · simp only [hwf, ↓reduceIte]
      rw [← Finset.sum_mul, ← mul_assoc]
      have hprod_sum : ((2 : ℝ)⁻¹) ^ (n * ℓ) *
          ∑ X : Fin n → BoolCube ℓ,
            ∏ i' : Fin n,
              (if i' = i then
                (if lexThreshold ℓ k (X i') ≠
                    lexThreshold ℓ k (Function.update (X i') j !(X i' j))
                 then (1 : ℝ) else 0)
               else
                (if lexThreshold ℓ k (X i') = w i' then (1 : ℝ) else 0)) =
          cubeExpect (fun z : BoolCube ℓ =>
            if lexThreshold ℓ k z ≠ lexThreshold ℓ k (Function.update z j !(z j)) then 1 else 0) *
            ∏ j' ∈ Finset.univ.erase i, (if w j' then q else 1 - q) := by
        rw [← Fintype.prod_sum (fun (i' : Fin n) (z : BoolCube ℓ) =>
          if i' = i then
            (if lexThreshold ℓ k z ≠ lexThreshold ℓ k (Function.update z j !(z j))
             then (1 : ℝ) else 0)
          else
            (if lexThreshold ℓ k z = w i' then (1 : ℝ) else 0))]
        have hpow : ((2 : ℝ)⁻¹) ^ (n * ℓ) = ∏ _i' : Fin n, ((2 : ℝ)⁻¹) ^ ℓ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
        rw [hpow, ← Finset.prod_mul_distrib]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl (fun i' hi' => ?_)
        have hne : i' ≠ i := (Finset.mem_erase.mp hi').1
        simp only [hne, ↓reduceIte]
        have hm := lexThreshold_eq_bool_expect ℓ k hk (w i')
        unfold cubeExpect at hm
        exact hm
      rw [hprod_sum]
      unfold cubeExpect
      ring
    · simp [hwf]
  unfold totalInf biasTotalDeriv
  have hsum : ∑ idx : Fin (n * ℓ), cubeInf idx (lexLift ℓ k h) =
      ∑ p : Fin n × Fin ℓ, cubeInf (finProdFinEquiv p) (lexLift ℓ k h) := by
    symm
    exact Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [hcoord]
  have hfact : ∑ i : Fin n, ∑ j : Fin ℓ, cubeInf j (lexThreshold ℓ k) * biasCoordDeriv indh i q =
      totalInf (lexThreshold ℓ k) * ∑ i : Fin n, biasCoordDeriv indh i q := by
    unfold totalInf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
  rw [hfact]
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one (by positivity)]
    exact_mod_cast hk
  have hderiv_nn : 0 ≤ ∑ i : Fin n, biasCoordDeriv indh i q := by
    have hf_mono : ∀ x y : BoolCube n, x ≤ y → indh x ≤ indh y := by
      intro x y hxy
      have hle := hmono x y hxy
      dsimp [indh]
      cases hx : h x <;> cases hy : h y
      · norm_num
      · norm_num
      · rw [hx, hy] at hle; exact absurd hle (by decide)
      · norm_num
    exact Finset.sum_nonneg (fun i _ => biasCoordDeriv_nonneg hf_mono i hq0 hq1)
  exact mul_le_mul_of_nonneg_right (lexThreshold_totalInf_le_two ℓ k) hderiv_nn

/-! ### Conditional Biased Expectation and Disjoint-Pair Spectral Lower Bound -/

def biasCondWeight {n : ℕ} (q : ℝ) (J : Finset (Fin n)) (z : BoolCube n) (x : BoolCube n) : ℝ :=
  ∏ i : Fin n, if i ∈ J then (if x i = z i then 1 else 0) else (if x i then q else 1 - q)

def biasCondExpect {n : ℕ} (q : ℝ) (J : Finset (Fin n)) (z : BoolCube n)
    (f : BoolCube n → ℝ) : ℝ :=
  ∑ x : BoolCube n, biasCondWeight q J z x * f x

def disjointBitWeight (q : ℝ) (a b : Bool) : ℝ :=
  match a, b with
  | false, false => 1 - 2 * q
  | true, false => q
  | false, true => q
  | true, true => 0

def biasResPairWeight {n : ℕ} (q : ℝ) (J : Finset (Fin n)) (z : BoolCube n)
    (p : BoolCube n × BoolCube n) : ℝ :=
  ∏ i : Fin n,
    if i ∈ J then (if (p.1 i, p.2 i) = (z i, z i) then 1 else 0)
    else disjointBitWeight q (p.1 i) (p.2 i)

def biasResPairExpect {n : ℕ} (q : ℝ) (J : Finset (Fin n)) (z : BoolCube n)
    (F : BoolCube n × BoolCube n → ℝ) : ℝ :=
  ∑ p : BoolCube n × BoolCube n, biasResPairWeight q J z p * F p

lemma biasCondWeight_nonneg {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (J : Finset (Fin n)) (z x : BoolCube n) : 0 ≤ biasCondWeight q J z x := by
  unfold biasCondWeight
  refine Finset.prod_nonneg (fun i _ => ?_)
  split_ifs <;> linarith

lemma biasCondWeight_sum_one {n : ℕ} (q : ℝ) (J : Finset (Fin n)) (z : BoolCube n) :
    ∑ x : BoolCube n, biasCondWeight q J z x = 1 := by
  unfold biasCondWeight
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    if i ∈ J then (if b = z i then (1 : ℝ) else 0) else (if b then q else 1 - q))]
  refine Finset.prod_eq_one (fun i _ => ?_)
  by_cases hi : i ∈ J
  · simp only [hi, ↓reduceIte, Fintype.sum_bool]
    cases z i <;> norm_num
  · simp only [hi, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]
    ring

lemma biasResPairWeight_nonneg {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2)
    (J : Finset (Fin n)) (z : BoolCube n) (p : BoolCube n × BoolCube n) :
    0 ≤ biasResPairWeight q J z p := by
  unfold biasResPairWeight
  refine Finset.prod_nonneg (fun i _ => ?_)
  by_cases hi : i ∈ J
  · simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [hi, ↓reduceIte, disjointBitWeight]
    cases p.1 i <;> cases p.2 i <;> dsimp <;> linarith

lemma biasCondExpect_const {n : ℕ} (q : ℝ) (J : Finset (Fin n)) (z : BoolCube n) (c : ℝ) :
    biasCondExpect q J z (fun _ => c) = c := by
  unfold biasCondExpect
  rw [← Finset.sum_mul, biasCondWeight_sum_one, one_mul]

lemma biasCondExpect_add {n : ℕ} (q : ℝ) (J : Finset (Fin n)) (z : BoolCube n)
    (f g : BoolCube n → ℝ) :
    biasCondExpect q J z (fun x => f x + g x) =
      biasCondExpect q J z f + biasCondExpect q J z g := by
  unfold biasCondExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma biasCondExpect_const_mul {n : ℕ} (q : ℝ) (J : Finset (Fin n)) (z : BoolCube n)
    (c : ℝ) (f : BoolCube n → ℝ) :
    biasCondExpect q J z (fun x => c * f x) = c * biasCondExpect q J z f := by
  unfold biasCondExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => by ring)

lemma biasResPairExpect_add {n : ℕ} (q : ℝ) (J : Finset (Fin n)) (z : BoolCube n)
    (F G : BoolCube n × BoolCube n → ℝ) :
    biasResPairExpect q J z (fun p => F p + G p) =
      biasResPairExpect q J z F + biasResPairExpect q J z G := by
  unfold biasResPairExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma biasResPairExpect_const_mul {n : ℕ} (q : ℝ) (J : Finset (Fin n)) (z : BoolCube n)
    (c : ℝ) (F : BoolCube n × BoolCube n → ℝ) :
    biasResPairExpect q J z (fun p => c * F p) = c * biasResPairExpect q J z F := by
  unfold biasResPairExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => by ring)

lemma biasResPairExpect_mono {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2)
    (J : Finset (Fin n)) (z : BoolCube n) {F G : BoolCube n × BoolCube n → ℝ}
    (hFG : ∀ p, F p ≤ G p) :
    biasResPairExpect q J z F ≤ biasResPairExpect q J z G :=
  Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hFG p)
    (biasResPairWeight_nonneg hq0 hq2 J z p))

lemma biasResPairExpect_fst_marginal {n : ℕ} (q : ℝ) (J : Finset (Fin n)) (z : BoolCube n)
    (f : BoolCube n → ℝ) :
    biasResPairExpect q J z (fun p => f p.1) = biasCondExpect q J z f := by
  unfold biasResPairExpect biasResPairWeight biasCondExpect biasCondWeight
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  dsimp only
  rw [← Finset.sum_mul]
  congr 1
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    if i ∈ J then (if (x i, b) = (z i, z i) then (1 : ℝ) else 0)
    else disjointBitWeight q (x i) b)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ J
  · simp only [hi, ↓reduceIte, Fintype.sum_bool]
    cases x i <;> cases z i <;> norm_num
  · simp only [hi, ↓reduceIte, Fintype.sum_bool, disjointBitWeight]
    cases x i <;> dsimp <;> ring

lemma biasResPairExpect_snd_marginal {n : ℕ} (q : ℝ) (J : Finset (Fin n)) (z : BoolCube n)
    (f : BoolCube n → ℝ) :
    biasResPairExpect q J z (fun p => f p.2) = biasCondExpect q J z f := by
  unfold biasResPairExpect biasResPairWeight biasCondExpect biasCondWeight
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  dsimp only
  rw [← Finset.sum_mul]
  congr 1
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : Bool) =>
    if i ∈ J then (if (a, y i) = (z i, z i) then (1 : ℝ) else 0)
    else disjointBitWeight q a (y i))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ J
  · simp only [hi, ↓reduceIte, Fintype.sum_bool]
    cases y i <;> cases z i <;> norm_num
  · simp only [hi, ↓reduceIte, Fintype.sum_bool, disjointBitWeight]
    cases y i <;> dsimp <;> ring

lemma biasResPairExpect_const {n : ℕ} (q : ℝ) (J : Finset (Fin n)) (z : BoolCube n) (c : ℝ) :
    biasResPairExpect q J z (fun _ => c) = c := by
  have h := biasResPairExpect_fst_marginal q J z (fun _ => c)
  rw [h, biasCondExpect_const]

lemma biasResPairExpect_prod_le_sq {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2)
    (J : Finset (Fin n)) (z : BoolCube n) (f : BoolCube n → ℝ) :
    biasResPairExpect q J z (fun p => f p.1 * f p.2) ≤
      biasCondExpect q J z (fun x => (f x) ^ 2) := by
  have h1 : biasResPairExpect q J z (fun p => f p.1 * f p.2) ≤
      biasResPairExpect q J z (fun p => ((f p.1) ^ 2 + (f p.2) ^ 2) / 2) := by
    refine biasResPairExpect_mono hq0 hq2 J z (fun p => ?_)
    nlinarith [sq_nonneg (f p.1 - f p.2)]
  have h2 : biasResPairExpect q J z (fun p => ((f p.1) ^ 2 + (f p.2) ^ 2) / 2) =
      biasCondExpect q J z (fun x => (f x) ^ 2) := by
    have hrew : (fun p : BoolCube n × BoolCube n => ((f p.1) ^ 2 + (f p.2) ^ 2) / 2) =
        fun p => (1 / 2 : ℝ) * ((f p.1) ^ 2 + (f p.2) ^ 2) := by funext p; ring
    rw [hrew, biasResPairExpect_const_mul, biasResPairExpect_add,
        biasResPairExpect_fst_marginal (f := fun x => (f x) ^ 2),
        biasResPairExpect_snd_marginal (f := fun x => (f x) ^ 2)]
    ring
  linarith

private def tailFinset {n : ℕ} (J : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.succ ∈ J)

private lemma biasCondExpect_succ {n : ℕ} (q : ℝ)
    (J : Finset (Fin (n + 1))) (z : BoolCube (n + 1)) (f : BoolCube (n + 1) → ℝ) :
    biasCondExpect q J z f =
      if (0 : Fin (n + 1)) ∈ J then
        biasCondExpect q (tailFinset J) (Fin.tail z) (fun y => f (Fin.cons (z 0) y))
      else
        (1 - q) * biasCondExpect q (tailFinset J) (Fin.tail z) (fun y => f (Fin.cons false y)) +
        q * biasCondExpect q (tailFinset J) (Fin.tail z) (fun y => f (Fin.cons true y)) := by
  unfold biasCondExpect biasCondWeight
  have hsum : ∑ x : BoolCube (n + 1),
      (∏ i : Fin (n + 1), if i ∈ J then (if x i = z i then (1 : ℝ) else 0)
        else (if x i then q else 1 - q)) * f x =
      ∑ p : Bool × BoolCube n,
        (if (0 : Fin (n + 1)) ∈ J then (if p.1 = z 0 then (1 : ℝ) else 0)
          else (if p.1 then q else 1 - q)) *
        ((∏ i : Fin n, if i ∈ tailFinset J then (if p.2 i = Fin.tail z i then (1 : ℝ) else 0)
          else (if p.2 i then q else 1 - q)) * f (Fin.cons p.1 p.2)) := by
    symm
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) _ _ (fun p => ?_)
    rw [Fin.prod_univ_succ, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [Fin.consEquiv_apply, Fin.cons_succ, Fin.tail, tailFinset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rfl
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases h0 : (0 : Fin (n + 1)) ∈ J
  · simp only [h0, ↓reduceIte]
    cases hz0 : z 0 <;> simp
  · simp only [h0, ↓reduceIte, Bool.false_eq_true]
    simp_rw [← Finset.mul_sum]
    ring

private lemma biasResPairExpect_succ {n : ℕ} (q : ℝ)
    (J : Finset (Fin (n + 1))) (z : BoolCube (n + 1)) (f : BoolCube (n + 1) → ℝ) :
    biasResPairExpect q J z (fun p => f p.1 * f p.2) =
      if (0 : Fin (n + 1)) ∈ J then
        biasResPairExpect q (tailFinset J) (Fin.tail z)
          (fun p => f (Fin.cons (z 0) p.1) * f (Fin.cons (z 0) p.2))
      else
        (1 - 2 * q) * biasResPairExpect q (tailFinset J) (Fin.tail z)
            (fun p => f (Fin.cons false p.1) * f (Fin.cons false p.2)) +
        q * biasResPairExpect q (tailFinset J) (Fin.tail z)
            (fun p => f (Fin.cons true p.1) * f (Fin.cons false p.2)) +
        q * biasResPairExpect q (tailFinset J) (Fin.tail z)
            (fun p => f (Fin.cons false p.1) * f (Fin.cons true p.2)) := by
  unfold biasResPairExpect biasResPairWeight
  let e : (Bool × Bool) × (BoolCube n × BoolCube n) ≃
      BoolCube (n + 1) × BoolCube (n + 1) :=
    { toFun := fun p => (Fin.cons p.1.1 p.2.1, Fin.cons p.1.2 p.2.2)
      invFun := fun p => ((p.1 0, p.2 0), (Fin.tail p.1, Fin.tail p.2))
      left_inv := fun ⟨⟨a, b⟩, ⟨x, y⟩⟩ => by simp
      right_inv := fun ⟨x, y⟩ => by
        ext i <;> refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i }
  have hsum : ∑ p : BoolCube (n + 1) × BoolCube (n + 1),
      (∏ i : Fin (n + 1),
        if i ∈ J then (if (p.1 i, p.2 i) = (z i, z i) then (1 : ℝ) else 0)
        else disjointBitWeight q (p.1 i) (p.2 i)) * (f p.1 * f p.2) =
      ∑ r : (Bool × Bool) × (BoolCube n × BoolCube n),
        (if (0 : Fin (n + 1)) ∈ J then (if (r.1.1, r.1.2) = (z 0, z 0) then (1 : ℝ) else 0)
          else disjointBitWeight q r.1.1 r.1.2) *
        ((∏ i : Fin n,
          if i ∈ tailFinset J then
            (if (r.2.1 i, r.2.2 i) = (Fin.tail z i, Fin.tail z i) then (1 : ℝ) else 0)
          else disjointBitWeight q (r.2.1 i) (r.2.2 i)) *
          (f (Fin.cons r.1.1 r.2.1) * f (Fin.cons r.1.2 r.2.2))) := by
    symm
    refine Fintype.sum_equiv e _ _ (fun r => ?_)
    dsimp [e]
    rw [Fin.prod_univ_succ, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [Fin.cons_succ, Fin.tail, tailFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  by_cases h0 : (0 : Fin (n + 1)) ∈ J
  · simp only [h0, ↓reduceIte]
    cases hz0 : z 0 <;> simp
  · simp only [h0, ↓reduceIte, disjointBitWeight, zero_mul, Finset.sum_const_zero, zero_add]
    simp_rw [← Finset.mul_sum]
    ring

lemma disjoint_pair_spectral_lower :
    ∀ {n : ℕ} {q : ℝ}, 0 ≤ q → q ≤ 1 / 2 →
      ∀ (J : Finset (Fin n)) (z : BoolCube n) (f : BoolCube n → ℝ),
      biasCondExpect q J z f = 0 →
      -(q / (1 - q)) * biasCondExpect q J z (fun x => (f x) ^ 2) ≤
        biasResPairExpect q J z (fun p => f p.1 * f p.2) := by
  intro n
  induction n with
  | zero =>
    intro q _hq0 _hq2 J z f hmean
    have hval : f Fin.elim0 = 0 := by
      unfold biasCondExpect biasCondWeight at hmean
      rw [Fintype.sum_unique] at hmean
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hmean
      convert hmean using 2
    have hf0 : ∀ x : BoolCube 0, f x = 0 := fun x => by
      rw [Subsingleton.elim x Fin.elim0]; exact hval
    have hlhs : biasCondExpect q J z (fun x => (f x) ^ 2) = 0 := by
      simp_rw [hf0, zero_pow (by norm_num : 2 ≠ 0)]
      exact biasCondExpect_const q J z 0
    have hrhs : biasResPairExpect q J z (fun p => f p.1 * f p.2) = 0 := by
      simp_rw [hf0, mul_zero]
      exact biasResPairExpect_const q J z 0
    rw [hlhs, hrhs, mul_zero]
  | succ n ih =>
    intro q hq0 hq2 J z f hmean
    have h1q : 0 < 1 - q := by linarith
    by_cases h0 : (0 : Fin (n + 1)) ∈ J
    · rw [biasCondExpect_succ] at hmean ⊢
      rw [biasResPairExpect_succ]
      simp only [h0, ↓reduceIte] at hmean ⊢
      exact ih hq0 hq2 (tailFinset J) (Fin.tail z) (fun y => f (Fin.cons (z 0) y)) hmean
    · rw [biasCondExpect_succ] at hmean
      simp only [h0, ↓reduceIte] at hmean
      let f0 : BoolCube n → ℝ := fun y => f (Fin.cons false y)
      let f1 : BoolCube n → ℝ := fun y => f (Fin.cons true y)
      let A : BoolCube n → ℝ := fun y => (1 - q) * f0 y + q * f1 y
      let B : BoolCube n → ℝ := fun y => f1 y - f0 y
      have hA_mean : biasCondExpect q (tailFinset J) (Fin.tail z) A = 0 := by
        dsimp [A]
        rw [biasCondExpect_add, biasCondExpect_const_mul, biasCondExpect_const_mul]
        exact hmean
      have hf0_eq : ∀ y, f0 y = A y - q * B y := fun y => by dsimp [A, B]; ring
      have hf1_eq : ∀ y, f1 y = A y + (1 - q) * B y := fun y => by dsimp [A, B]; ring
      have hsq_split : biasCondExpect q J z (fun x => (f x) ^ 2) =
          biasCondExpect q (tailFinset J) (Fin.tail z) (fun y => (A y) ^ 2) +
          q * (1 - q) * biasCondExpect q (tailFinset J) (Fin.tail z) (fun y => (B y) ^ 2) := by
        rw [biasCondExpect_succ]
        simp only [h0, ↓reduceIte]
        rw [← biasCondExpect_const_mul, ← biasCondExpect_const_mul, ← biasCondExpect_add,
            ← biasCondExpect_const_mul, ← biasCondExpect_add]
        congr 1; funext y
        change (1 - q) * (f0 y) ^ 2 + q * (f1 y) ^ 2 = (A y) ^ 2 + q * (1 - q) * (B y) ^ 2
        rw [hf0_eq y, hf1_eq y]
        ring
      have hpair_split : biasResPairExpect q J z (fun p => f p.1 * f p.2) =
          biasResPairExpect q (tailFinset J) (Fin.tail z) (fun p => A p.1 * A p.2) -
          q ^ 2 * biasResPairExpect q (tailFinset J) (Fin.tail z) (fun p => B p.1 * B p.2) := by
        rw [biasResPairExpect_succ]
        simp only [h0, ↓reduceIte]
        rw [← biasResPairExpect_const_mul, ← biasResPairExpect_const_mul,
            ← biasResPairExpect_const_mul, ← biasResPairExpect_add, ← biasResPairExpect_add]
        have hsub : ∀ (u v : BoolCube n × BoolCube n → ℝ),
            biasResPairExpect q (tailFinset J) (Fin.tail z) u -
              q ^ 2 * biasResPairExpect q (tailFinset J) (Fin.tail z) v =
            biasResPairExpect q (tailFinset J) (Fin.tail z) (fun p => u p - q ^ 2 * v p) := by
          intro u v
          have : (fun p => u p - q ^ 2 * v p) = fun p => u p + (-q ^ 2) * v p := by
            funext p; ring
          rw [this, biasResPairExpect_add, biasResPairExpect_const_mul]
          ring
        rw [hsub]
        congr 1; funext p
        change (1 - 2 * q) * (f0 p.1 * f0 p.2) + q * (f1 p.1 * f0 p.2) + q * (f0 p.1 * f1 p.2) =
          A p.1 * A p.2 - q ^ 2 * (B p.1 * B p.2)
        rw [hf0_eq p.1, hf0_eq p.2, hf1_eq p.1, hf1_eq p.2]
        ring
      have hihA := ih hq0 hq2 (tailFinset J) (Fin.tail z) A hA_mean
      have hB_le := biasResPairExpect_prod_le_sq hq0 hq2 (tailFinset J) (Fin.tail z) B
      have hq2_eq : q ^ 2 = (q / (1 - q)) * (q * (1 - q)) := by
        field_simp [ne_of_gt h1q]
      rw [hsq_split, hpair_split]
      have hB_bound : -(q ^ 2) * biasCondExpect q (tailFinset J) (Fin.tail z) (fun y => (B y) ^ 2) ≤
          -(q ^ 2) * biasResPairExpect q (tailFinset J) (Fin.tail z) (fun p => B p.1 * B p.2) := by
        nlinarith [sq_nonneg q]
      calc -(q / (1 - q)) *
            (biasCondExpect q (tailFinset J) (Fin.tail z) (fun y => (A y) ^ 2) +
              q * (1 - q) * biasCondExpect q (tailFinset J) (Fin.tail z) (fun y => (B y) ^ 2))
          = -(q / (1 - q)) *
              biasCondExpect q (tailFinset J) (Fin.tail z) (fun y => (A y) ^ 2) -
            q ^ 2 *
              biasCondExpect q (tailFinset J) (Fin.tail z) (fun y => (B y) ^ 2) := by
            rw [hq2_eq]; ring
        _ ≤ biasResPairExpect q (tailFinset J) (Fin.tail z) (fun p => A p.1 * A p.2) -
            q ^ 2 *
              biasResPairExpect q (tailFinset J) (Fin.tail z) (fun p => B p.1 * B p.2) := by
            linarith

lemma disjoint_pair_half_mass_barrier {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 2 / 5)
    (J : Finset (Fin n)) (z : BoolCube n) (h : BoolCube n → Bool)
    (hmass : 1 / 2 ≤ biasCondExpect q J z (fun x => if h x then 1 else 0)) :
    (1 / 12 : ℝ) ≤
      biasResPairExpect q J z
        (fun p => (if h p.1 then (1 : ℝ) else 0) * (if h p.2 then 1 else 0)) := by
  let indh : BoolCube n → ℝ := fun x => if h x then 1 else 0
  set μ : ℝ := biasCondExpect q J z indh
  let g : BoolCube n → ℝ := fun x => indh x - μ
  have hg_mean : biasCondExpect q J z g = 0 := by
    have : g = fun x => indh x + (-μ) := by funext x; dsimp [g]; ring
    rw [this, biasCondExpect_add, biasCondExpect_const]
    ring
  have hg_sq : biasCondExpect q J z (fun x => (g x) ^ 2) = μ * (1 - μ) := by
    have hpt : ∀ x, (g x) ^ 2 = (1 - 2 * μ) * indh x + μ ^ 2 := by
      intro x
      dsimp [g, indh]
      cases h x
      · simp
      · simp; ring
    simp_rw [hpt]
    rw [biasCondExpect_add, biasCondExpect_const_mul, biasCondExpect_const]
    ring
  have hpair : biasResPairExpect q J z (fun p => g p.1 * g p.2) =
      biasResPairExpect q J z (fun p => indh p.1 * indh p.2) - μ ^ 2 := by
    have hpt : ∀ p : BoolCube n × BoolCube n,
        g p.1 * g p.2 = indh p.1 * indh p.2 + (-μ) * indh p.1 + ((-μ) * indh p.2 + μ ^ 2) := by
      intro p; dsimp [g]; ring
    simp_rw [hpt]
    rw [biasResPairExpect_add, biasResPairExpect_add, biasResPairExpect_add,
        biasResPairExpect_const_mul, biasResPairExpect_const_mul, biasResPairExpect_const,
        biasResPairExpect_fst_marginal, biasResPairExpect_snd_marginal]
    ring
  have hspec := disjoint_pair_spectral_lower hq0 (by linarith) J z g hg_mean
  rw [hg_sq, hpair] at hspec
  have hμ1 : μ ≤ 1 := by
    have hle : biasCondExpect q J z indh ≤ biasCondExpect q J z (fun _ => 1) := by
      unfold biasCondExpect
      refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (by dsimp [indh]; split_ifs <;> norm_num)
        (biasCondWeight_nonneg hq0 (by linarith) J z x))
    rwa [biasCondExpect_const] at hle
  have hratio : q / (1 - q) ≤ 2 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hvar_nn : 0 ≤ μ * (1 - μ) := mul_nonneg (by linarith) (by linarith)
  have h1 : -(2 / 3 : ℝ) * (μ * (1 - μ)) ≤ -(q / (1 - q)) * (μ * (1 - μ)) := by
    nlinarith
  have h2 : (1 / 12 : ℝ) ≤ μ ^ 2 - (2 / 3 : ℝ) * (μ * (1 - μ)) := by
    nlinarith
  linarith

/-! ### Main Mask Correlation Theorem (`mask_correlation_proved`) -/

private lemma mask_correlation_bool {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ {n : ℕ} (h : BoolCube n → Bool),
      (∀ x y : BoolCube n, x ≤ y → h x ≤ h y) →
      (∀ (q : ℝ), 1 / 4 ≤ q → q ≤ 2 / 5 →
         ∀ (J : Finset (Fin n)) (z : BoolCube n), J.card ≤ R →
           biasResPairExpect q J z
             (fun p => (if h p.1 then (1 : ℝ) else 0) * (if h p.2 then 1 else 0)) ≤ 1 / 24) →
      biasPoly (fun x => if h x then 1 else 0) (1 / 4) < ε := by
  set R : ℕ := Nat.ceil (4 * (27 : ℝ) ^ 3 / (ε / 8) ^ 2 * (9 : ℝ) ^ Nat.ceil (2 * 27 / (ε / 8)))
  refine ⟨R, ?_⟩
  intro n h hmono hcorr
  by_contra hge
  push Not at hge
  let indh : BoolCube n → ℝ := fun x => if h x then 1 else 0
  have hf_mono : ∀ x y : BoolCube n, x ≤ y → indh x ≤ indh y := by
    intro x y hxy
    have hle := hmono x y hxy
    dsimp [indh]
    cases hx : h x <;> cases hy : h y
    · norm_num
    · norm_num
    · rw [hx, hy] at hle; exact absurd hle (by decide)
    · norm_num
  obtain ⟨ℓ, k, hk_pos, hk_lt, hqa, hqb, hderiv⟩ :=
    exists_dyadic_small_deriv h hmono (a := 1 / 4) (b := 2 / 5)
      (by norm_num) (by norm_num) (by norm_num)
  set q : ℝ := (k : ℝ) / (2 : ℝ) ^ ℓ
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hq2 : q ≤ 2 / 5 := le_of_lt hqb
  have hq14 : 1 / 4 ≤ q := le_of_lt hqa
  have hμq : ε ≤ biasPoly indh q := by
    have h1 : biasPoly indh (1 / 4) ≤ biasPoly indh q :=
      biasPoly_mono hf_mono (by norm_num) ⟨hq0, hq1⟩ hq14
    linarith
  have hinf : totalInf (lexLift ℓ k h) ≤ 27 := by
    have h1 := lexLift_totalInf_le ℓ k (le_of_lt hk_lt) h hmono
    have h2 : 2 / (2 / 5 - 1 / 4 : ℝ) = 40 / 3 := by norm_num
    rw [h2] at hderiv
    linarith
  obtain ⟨J_lift, g_lift, hJcard, hdep, herr⟩ :=
    uniform_friedgut (lexLift ℓ k h) hinf (by positivity : 0 < ε / 8)
  let J : Finset (Fin n) := J_lift.image (fun idx => (finProdFinEquiv.symm idx).1)
  have hJ_le : J.card ≤ R := le_trans Finset.card_image_le hJcard
  let G : (Fin n → BoolCube ℓ) → Bool := fun X => g_lift (blockEquiv n ℓ X)
  let H' : (Fin n → BoolCube ℓ) → Bool := fun X => h (blockMap ℓ k X)
  let ov (X Y : Fin n → BoolCube ℓ) : Fin n → BoolCube ℓ := fun i => if i ∈ J then X i else Y i
  have hG_ov : ∀ X Y, G (ov X Y) = G X := by
    intro X Y
    dsimp [G]
    apply hdep
    intro idx hidx
    dsimp [blockEquiv, ov]
    have hmem : (finProdFinEquiv.symm idx).1 ∈ J :=
      Finset.mem_image.mpr ⟨idx, hidx, rfl⟩
    simp only [hmem, ↓reduceIte]
  have hov_expect : ∀ Φ : (Fin n → BoolCube ℓ) → ℝ,
      ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X : Fin n → BoolCube ℓ, Φ X =
      ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X : Fin n → BoolCube ℓ,
        (((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ Y : Fin n → BoolCube ℓ, Φ (ov X Y)) := by
    intro Φ
    let sw : (Fin n → BoolCube ℓ) × (Fin n → BoolCube ℓ) ≃
        (Fin n → BoolCube ℓ) × (Fin n → BoolCube ℓ) :=
      { toFun := fun p => (ov p.1 p.2, ov p.2 p.1)
        invFun := fun p => (ov p.1 p.2, ov p.2 p.1)
        left_inv := fun ⟨X, Y⟩ => by
          ext i j <;> dsimp [ov] <;> split_ifs <;> rfl
        right_inv := fun ⟨X, Y⟩ => by
          ext i j <;> dsimp [ov] <;> split_ifs <;> rfl }
    have hsum_eq : ∑ X : Fin n → BoolCube ℓ, ∑ Y : Fin n → BoolCube ℓ, Φ (ov X Y) =
        ∑ X : Fin n → BoolCube ℓ, ∑ _Y : Fin n → BoolCube ℓ, Φ X := by
      rw [← Fintype.sum_prod_type (f := fun p => Φ (ov p.1 p.2)),
          ← Fintype.sum_prod_type (f := fun p => Φ p.1)]
      exact Fintype.sum_equiv sw _ _ (fun _ => rfl)
    simp_rw [← Finset.mul_sum]
    rw [hsum_eq]
    have hcard_f : (Fintype.card (Fin n → BoolCube ℓ) : ℝ) = (2 : ℝ) ^ (n * ℓ) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
          ← pow_mul, mul_comm]
      push_cast
      rfl
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_f]
    rw [← Finset.mul_sum]
    have h2 : ((2 : ℝ)⁻¹) ^ (n * ℓ) * (2 : ℝ) ^ (n * ℓ) = 1 := by
      rw [← mul_pow]; norm_num
    calc ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X, Φ X
        = ((2 : ℝ)⁻¹) ^ (n * ℓ) * (((2 : ℝ)⁻¹) ^ (n * ℓ) * (2 : ℝ) ^ (n * ℓ) * ∑ X, Φ X) := by
          rw [h2, one_mul]
      _ = ((2 : ℝ)⁻¹) ^ (n * ℓ) * (((2 : ℝ)⁻¹) ^ (n * ℓ) * ((2 : ℝ) ^ (n * ℓ) * ∑ X, Φ X)) := by
          ring
  have hcond_ov : ∀ X : Fin n → BoolCube ℓ,
      ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ Y : Fin n → BoolCube ℓ, (if H' (ov X Y) then (1 : ℝ) else 0) =
      biasCondExpect q J (blockMap ℓ k X) indh := by
    intro X
    unfold biasCondExpect biasCondWeight
    have hgroup : ∀ Y : Fin n → BoolCube ℓ,
        (if H' (ov X Y) then (1 : ℝ) else 0) =
        ∑ y : BoolCube n,
          (∏ i : Fin n, if blockMap ℓ k (ov X Y) i = y i then (1 : ℝ) else 0) * indh y := by
      intro Y
      have hprod : ∀ y : BoolCube n,
          (∏ i : Fin n, if blockMap ℓ k (ov X Y) i = y i then (1 : ℝ) else 0) =
          if y = blockMap ℓ k (ov X Y) then 1 else 0 := by
        intro y
        by_cases hy : y = blockMap ℓ k (ov X Y)
        · subst hy; simp
        · simp only [hy, ↓reduceIte]
          have hne : ∃ i : Fin n, blockMap ℓ k (ov X Y) i ≠ y i := by
            by_contra hall
            push Not at hall
            exact hy (funext fun i => (hall i).symm)
          rcases hne with ⟨i₀, hi₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      simp_rw [hprod]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    simp_rw [hgroup]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    have hsplit_i : ∀ Y : Fin n → BoolCube ℓ,
        (∏ i : Fin n, if blockMap ℓ k (ov X Y) i = y i then (1 : ℝ) else 0) =
        ∏ i : Fin n,
          if i ∈ J then (if y i = blockMap ℓ k X i then (1 : ℝ) else 0)
          else (if lexThreshold ℓ k (Y i) = y i then (1 : ℝ) else 0) := by
      intro Y
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases hi : i ∈ J
      · simp only [hi, ↓reduceIte, blockMap, ov]
        by_cases heq : lexThreshold ℓ k (X i) = y i
        · simp [heq]
        · have hne : y i ≠ lexThreshold ℓ k (X i) := Ne.symm heq
          simp [heq, hne]
      · simp only [hi, ↓reduceIte, blockMap, ov]
    simp_rw [hsplit_i]
    rw [← Fintype.prod_sum (fun (i : Fin n) (z : BoolCube ℓ) =>
      if i ∈ J then (if y i = blockMap ℓ k X i then (1 : ℝ) else 0)
      else (if lexThreshold ℓ k z = y i then (1 : ℝ) else 0))]
    have hpow : ((2 : ℝ)⁻¹) ^ (n * ℓ) = ∏ _i : Fin n, ((2 : ℝ)⁻¹) ^ ℓ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ J
    · simp only [hi, ↓reduceIte]
      have hconst := cubeExpect_const (n := ℓ) (if y i = blockMap ℓ k X i then (1 : ℝ) else 0)
      unfold cubeExpect at hconst
      exact hconst
    · simp only [hi, ↓reduceIte]
      have hm := lexThreshold_eq_bool_expect ℓ k (le_of_lt hk_lt) (y i)
      unfold cubeExpect at hm
      exact hm
  have hEH : ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X : Fin n → BoolCube ℓ, (if H' X then (1 : ℝ) else 0) =
      biasPoly indh q := by
    have h1 := lexLift_expect ℓ k (le_of_lt hk_lt) indh
    unfold cubeExpect at h1
    rw [← h1]
    congr 1
    refine Fintype.sum_equiv (blockEquiv n ℓ) _ _ (fun X => ?_)
    simp [H', indh]
  have hEerr : ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X : Fin n → BoolCube ℓ,
      (if H' X ≠ G X then (1 : ℝ) else 0) ≤ ε / 8 := by
    have h1 : ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X : Fin n → BoolCube ℓ,
        (if H' X ≠ G X then (1 : ℝ) else 0) =
        cubeExpect (fun x => if lexLift ℓ k h x ≠ g_lift x then 1 else 0) := by
      unfold cubeExpect
      congr 1
      refine Fintype.sum_equiv (blockEquiv n ℓ) _ _ (fun X => ?_)
      simp [H', G, lexLift]
    rw [h1]
    exact herr
  have hEG_lower : 7 * ε / 8 ≤
      ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X : Fin n → BoolCube ℓ, (if G X then (1 : ℝ) else 0) := by
    have hpt : ∀ X : Fin n → BoolCube ℓ,
        (if H' X then (1 : ℝ) else 0) ≤
        (if G X then (1 : ℝ) else 0) + (if H' X ≠ G X then (1 : ℝ) else 0) := by
      intro X; cases H' X <;> cases G X <;> norm_num
    have hsum_le : ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X, (if H' X then (1 : ℝ) else 0) ≤
        ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X, (if G X then (1 : ℝ) else 0) +
        ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X, (if H' X ≠ G X then (1 : ℝ) else 0) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun X _ => hpt X)) (by positivity)
    linarith
  have hG_and_notH : ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X : Fin n → BoolCube ℓ,
      (if G X then (1 : ℝ) else 0) * (1 - (if H' X then (1 : ℝ) else 0)) ≤ ε / 8 := by
    have hpt : ∀ X : Fin n → BoolCube ℓ,
        (if G X then (1 : ℝ) else 0) * (1 - (if H' X then (1 : ℝ) else 0)) ≤
        (if H' X ≠ G X then (1 : ℝ) else 0) := by
      intro X; cases H' X <;> cases G X <;> norm_num
    calc ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X,
            (if G X then (1 : ℝ) else 0) * (1 - (if H' X then (1 : ℝ) else 0))
        ≤ ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X, (if H' X ≠ G X then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun X _ => hpt X)) (by positivity)
      _ ≤ ε / 8 := hEerr
  have hGH_eq : ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X : Fin n → BoolCube ℓ,
      (if G X then (1 : ℝ) else 0) * (if H' X then (1 : ℝ) else 0) =
      ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X : Fin n → BoolCube ℓ,
        (if G X then (1 : ℝ) else 0) * biasCondExpect q J (blockMap ℓ k X) indh := by
    rw [hov_expect (fun X => (if G X then (1 : ℝ) else 0) * (if H' X then (1 : ℝ) else 0))]
    congr 1
    refine Finset.sum_congr rfl (fun X _ => ?_)
    simp_rw [hG_ov X]
    rw [← Finset.mul_sum, mul_left_comm, hcond_ov X]
  have hpos_sum : 0 < ∑ X : Fin n → BoolCube ℓ,
      (if G X then (1 : ℝ) else 0) * (biasCondExpect q J (blockMap ℓ k X) indh - 1 / 2) := by
    have hscaled : 0 < ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X : Fin n → BoolCube ℓ,
        (if G X then (1 : ℝ) else 0) * (biasCondExpect q J (blockMap ℓ k X) indh - 1 / 2) := by
      have hexp : ((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X : Fin n → BoolCube ℓ,
          (if G X then (1 : ℝ) else 0) * (biasCondExpect q J (blockMap ℓ k X) indh - 1 / 2) =
          (1 / 2 : ℝ) * (((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X, (if G X then (1 : ℝ) else 0)) -
          (((2 : ℝ)⁻¹) ^ (n * ℓ) * ∑ X,
            (if G X then (1 : ℝ) else 0) * (1 - (if H' X then (1 : ℝ) else 0))) := by
        have h1 : ∀ X : Fin n → BoolCube ℓ,
            (if G X then (1 : ℝ) else 0) * (biasCondExpect q J (blockMap ℓ k X) indh - 1 / 2) =
            (if G X then (1 : ℝ) else 0) * biasCondExpect q J (blockMap ℓ k X) indh -
            (1 / 2 : ℝ) * (if G X then (1 : ℝ) else 0) := by
          intro X; ring
        have h2 : ∀ X : Fin n → BoolCube ℓ,
            (if G X then (1 : ℝ) else 0) * (1 - (if H' X then (1 : ℝ) else 0)) =
            (if G X then (1 : ℝ) else 0) -
            (if G X then (1 : ℝ) else 0) * (if H' X then (1 : ℝ) else 0) := by
          intro X; ring
        simp_rw [h1, h2]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, mul_sub, mul_sub, hGH_eq]
        rw [← Finset.mul_sum]
        ring
      rw [hexp]
      linarith
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hscaled
  have hexX : ∃ X : Fin n → BoolCube ℓ,
      0 < (if G X then (1 : ℝ) else 0) * (biasCondExpect q J (blockMap ℓ k X) indh - 1 / 2) := by
    by_contra hall
    push Not at hall
    have hle0 := Finset.sum_nonpos (s := Finset.univ) (fun X _ => hall X)
    linarith
  rcases hexX with ⟨X₀, hX₀⟩
  have hmass : 1 / 2 ≤ biasCondExpect q J (blockMap ℓ k X₀) indh := by
    by_cases hGX : G X₀ = true
    · simp only [hGX, ↓reduceIte, one_mul] at hX₀
      linarith
    · simp [hGX] at hX₀
  have hbar := disjoint_pair_half_mass_barrier hq0 hq2 J (blockMap ℓ k X₀) h hmass
  have hup := hcorr q hq14 hq2 J (blockMap ℓ k X₀) hJ_le
  linarith

theorem mask_correlation_proved : MaskCorrelationProp := by
  intro ε hε
  obtain ⟨R, hbool⟩ := mask_correlation_bool (ε := ε / 2) (by positivity)
  refine ⟨R, (1 / 24 : ℝ) * (ε / 2) ^ 2, by positivity, ?_⟩
  intro B _ f hf01 hfmono hcorr
  let n : ℕ := Fintype.card B
  let e : B ≃ Fin n := Fintype.equivFin B
  let f' : BoolCube n → ℝ := fun x => f (fun b => x (e b))
  let h : BoolCube n → Bool := fun x => decide (ε / 2 ≤ f' x)
  have hf'_mono : ∀ x y : BoolCube n, x ≤ y → f' x ≤ f' y := by
    intro x y hxy
    exact hfmono _ _ (fun b => hxy (e b))
  have hh_mono : ∀ x y : BoolCube n, x ≤ y → h x ≤ h y := by
    intro x y hxy
    have hle := hf'_mono x y hxy
    dsimp [h]
    by_cases hx : ε / 2 ≤ f' x
    · have hy : ε / 2 ≤ f' y := le_trans hx hle
      simp [hx, hy]
    · simp [hx]
  have hcorr_h : ∀ (q : ℝ), 1 / 4 ≤ q → q ≤ 2 / 5 →
      ∀ (J : Finset (Fin n)) (z : BoolCube n), J.card ≤ R →
        biasResPairExpect q J z
          (fun p => (if h p.1 then (1 : ℝ) else 0) * (if h p.2 then 1 else 0)) ≤ 1 / 24 := by
    intro q hq0 hq2 J z hJ
    let JB : Finset B := J.map e.symm.toEmbedding
    let zB : B → Bool := fun b => z (e b)
    have hJB : JB.card ≤ R := by simpa [JB] using hJ
    have hup := hcorr q hq0 hq2 JB zB hJB
    have htrans : biasResPairExpect q J z (fun p => f' p.1 * f' p.2) =
        (biasResidualPairLaw q (by linarith) (by linarith) JB zB).expect
          (fun p => f p.1 * f p.2) := by
      let ePair : (BoolCube n × BoolCube n) ≃ ((B → Bool) × (B → Bool)) :=
        { toFun := fun p => (fun b => p.1 (e b), fun b => p.2 (e b))
          invFun := fun p => (fun i => p.1 (e.symm i), fun i => p.2 (e.symm i))
          left_inv := fun ⟨x, y⟩ => by ext i <;> simp
          right_inv := fun ⟨x, y⟩ => by ext b <;> simp }
      unfold biasResPairExpect biasResPairWeight FiniteProb.expect biasResidualPairLaw
      refine Fintype.sum_equiv ePair _ _ (fun p => ?_)
      congr 1
      refine Fintype.prod_equiv e.symm _ _ (fun i => ?_)
      have hmem : i ∈ J ↔ e.symm i ∈ JB := by simp [JB]
      by_cases hi : i ∈ J
      · have hi' : e.symm i ∈ JB := hmem.mp hi
        simp [hi, hi', ePair, zB, diagBitLaw]
      · have hi' : e.symm i ∉ JB := fun h' => hi (hmem.mpr h')
        simp only [hi, hi', ↓reduceIte, disjointBitWeight, disjointPairBitLaw, ePair,
          Equiv.coe_fn_mk, Equiv.apply_symm_apply]
        cases p.1 i <;> cases p.2 i <;> rfl
    have hpt : ∀ p : BoolCube n × BoolCube n,
        (ε / 2) ^ 2 * ((if h p.1 then (1 : ℝ) else 0) * (if h p.2 then 1 else 0)) ≤
        f' p.1 * f' p.2 := by
      intro p
      by_cases h1 : ε / 2 ≤ f' p.1 <;> by_cases h2 : ε / 2 ≤ f' p.2
      · simp only [h, h1, h2, decide_true, ↓reduceIte, mul_one]
        have hpos : 0 ≤ ε / 2 := by positivity
        nlinarith
      · simp only [h, h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
        exact mul_nonneg (hf01 _).1 (hf01 _).1
      · simp only [h, h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, zero_mul,
          mul_zero]
        exact mul_nonneg (hf01 _).1 (hf01 _).1
      · simp only [h, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
        exact mul_nonneg (hf01 _).1 (hf01 _).1
    have hle := biasResPairExpect_mono (q := q) (by linarith) (by linarith) J z hpt
    rw [biasResPairExpect_const_mul, htrans] at hle
    have hε2_pos : 0 < (ε / 2) ^ 2 := by positivity
    nlinarith
  have hlt := hbool h hh_mono hcorr_h
  have htrans_mask : (biasMaskLaw (1 / 4) (by norm_num) (by norm_num)).expect f =
      biasPoly f' (1 / 4) := by
    let eCube : (B → Bool) ≃ BoolCube n :=
      { toFun := fun γ i => γ (e.symm i)
        invFun := fun x b => x (e b)
        left_inv := fun γ => by funext b; simp
        right_inv := fun x => by funext i; simp }
    unfold FiniteProb.expect biasMaskLaw FiniteProb.pi biasPoly biasWeight
    refine Fintype.sum_equiv eCube _ _ (fun γ => ?_)
    congr 1
    · refine Fintype.prod_equiv e _ _ (fun b => ?_)
      simp [eCube, FiniteProb.bernoulli]
    · dsimp [f', eCube]
      congr 1; funext b; simp
  have hpt_f : ∀ x : BoolCube n, f' x ≤ ε / 2 + (if h x then 1 else 0) := by
    intro x
    by_cases hx : ε / 2 ≤ f' x
    · simp only [h, hx, decide_true, ↓reduceIte]
      have hle1 := (hf01 (fun b => x (e b))).2
      linarith
    · simp only [h, hx, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      linarith
  have hle_f : biasPoly f' (1 / 4) ≤ ε / 2 + biasPoly (fun x => if h x then 1 else 0) (1 / 4) := by
    calc biasPoly f' (1 / 4)
        ≤ biasPoly (fun x => ε / 2 + (if h x then 1 else 0)) (1 / 4) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpt_f x)
            (biasWeight_nonneg (by norm_num) (by norm_num) x))
      _ = ε / 2 + biasPoly (fun x => if h x then 1 else 0) (1 / 4) := by
          unfold biasPoly
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, biasWeight_sum_one, one_mul]
  linarith

/-! ## Module 3: Hypercube Cayley Stage (`exists_stage_proved`) -/

def bitXor {m : ℕ} (x y : BoolCube m) : BoolCube m := fun a => xor (x a) (y a)

def nearAntipode {m : ℕ} (t : BoolCube m) : BoolCube m := fun a => !(t a)

def zeroCube (m : ℕ) : BoolCube m := fun _ => false

lemma bitXor_comm {m : ℕ} (x y : BoolCube m) : bitXor x y = bitXor y x := by
  funext a; unfold bitXor; cases x a <;> cases y a <;> rfl

lemma bitXor_assoc {m : ℕ} (x y z : BoolCube m) :
    bitXor (bitXor x y) z = bitXor x (bitXor y z) := by
  funext a; unfold bitXor; cases x a <;> cases y a <;> cases z a <;> rfl

lemma bitXor_self {m : ℕ} (x : BoolCube m) : bitXor x x = zeroCube m := by
  funext a; unfold bitXor zeroCube; cases x a <;> rfl

lemma bitXor_zero_right {m : ℕ} (x : BoolCube m) : bitXor x (zeroCube m) = x := by
  funext a; unfold bitXor zeroCube; cases x a <;> rfl

lemma bitXor_cancel_left {m : ℕ} (x y : BoolCube m) : bitXor x (bitXor x y) = y := by
  rw [← bitXor_assoc, bitXor_self, bitXor_comm, bitXor_zero_right]

lemma bitXor_nearAntipode_nearAntipode {m : ℕ} (t1 t2 : BoolCube m) :
    bitXor (nearAntipode t1) (nearAntipode t2) = bitXor t1 t2 := by
  funext a; unfold bitXor nearAntipode; cases t1 a <;> cases t2 a <;> rfl

lemma boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> norm_num

lemma chi_bitXor {m : ℕ} (S : Finset (Fin m)) (x y : BoolCube m) :
    chi S (bitXor x y) = chi S x * chi S y := by
  unfold chi bitXor
  simp_rw [boolSign_xor]
  exact Finset.prod_mul_distrib

lemma chi_nearAntipode {m : ℕ} (S : Finset (Fin m)) (x : BoolCube m) :
    chi S (nearAntipode x) = (-1 : ℝ) ^ S.card * chi S x := by
  unfold chi nearAntipode
  simp_rw [boolSign_not]
  rw [Finset.prod_neg]

def hammingWeight {m : ℕ} (t : BoolCube m) : ℕ :=
  (Finset.univ.filter (fun a : Fin m => t a = true)).card

def signSum {m : ℕ} (x : BoolCube m) : ℝ :=
  ∑ a : Fin m, boolSign (x a)

def cubeCap {m : ℕ} (a b : BoolCube m) : Prop :=
  Real.sqrt (m : ℝ) / 2 ≤ signSum (bitXor a b)

def stageDim (k : ℕ) : ℕ := k ^ 6
def stageDeg (k : ℕ) : ℕ := 2 ^ (4 * k ^ 3)
def stageTheta (k : ℕ) : ℝ := 1 / (k : ℝ) ^ 2
def stageAccuracy (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k ^ 3)

def cayleyEigenvalue {m D : ℕ} (T : Fin D → BoolCube m) (S : Finset (Fin m)) : ℝ :=
  (1 / (D : ℝ)) * ∑ i : Fin D, chi S (nearAntipode (T i))

def tupleWeight (k : ℕ) (T : Fin (stageDeg k) → BoolCube (stageDim k)) : ℝ :=
  ∏ i : Fin (stageDeg k), biasWeight (stageTheta k) (T i)

def tupleExpect (k : ℕ)
    (F : (Fin (stageDeg k) → BoolCube (stageDim k)) → ℝ) : ℝ :=
  ∑ T : Fin (stageDeg k) → BoolCube (stageDim k), tupleWeight k T * F T

def tupleEvent (k : ℕ)
    (P : (Fin (stageDeg k) → BoolCube (stageDim k)) → Prop) : ℝ :=
  tupleExpect k (fun T => if P T then 1 else 0)

lemma stageTheta_bounds {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ stageTheta k ∧ stageTheta k ≤ 1 / 4 := by
  unfold stageTheta
  constructor
  · positivity
  · have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

lemma tupleWeight_nonneg {k : ℕ} (hk : 2 ≤ k)
    (T : Fin (stageDeg k) → BoolCube (stageDim k)) : 0 ≤ tupleWeight k T := by
  unfold tupleWeight
  have hθ := stageTheta_bounds hk
  exact Finset.prod_nonneg (fun i _ => biasWeight_nonneg hθ.1 (by linarith [hθ.2]) (T i))

lemma tupleExpect_prod (k : ℕ) (g : Fin (stageDeg k) → BoolCube (stageDim k) → ℝ) :
    tupleExpect k (fun T => ∏ i : Fin (stageDeg k), g i (T i)) =
      ∏ i : Fin (stageDeg k), biasPoly (g i) (stageTheta k) := by
  unfold tupleExpect tupleWeight biasPoly
  have h1 : ∀ T : Fin (stageDeg k) → BoolCube (stageDim k),
      (∏ i : Fin (stageDeg k), biasWeight (stageTheta k) (T i)) *
        (∏ i : Fin (stageDeg k), g i (T i)) =
      ∏ i : Fin (stageDeg k), biasWeight (stageTheta k) (T i) * g i (T i) := by
    intro T; exact (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (i : Fin (stageDeg k)) (t : BoolCube (stageDim k)) =>
    biasWeight (stageTheta k) t * g i t)]

lemma tupleWeight_sum_one (k : ℕ) :
    ∑ T : Fin (stageDeg k) → BoolCube (stageDim k), tupleWeight k T = 1 := by
  have h := tupleExpect_prod k (fun _ _ => (1 : ℝ))
  unfold tupleExpect biasPoly at h
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  refine Finset.prod_eq_one (fun i _ => biasWeight_sum_one (stageTheta k))

lemma tupleExpect_mono {k : ℕ} (hk : 2 ≤ k)
    {F G : (Fin (stageDeg k) → BoolCube (stageDim k)) → ℝ} (hFG : ∀ T, F T ≤ G T) :
    tupleExpect k F ≤ tupleExpect k G :=
  Finset.sum_le_sum (fun T _ => mul_le_mul_of_nonneg_left (hFG T) (tupleWeight_nonneg hk T))

lemma tupleEvent_or_le {k : ℕ} (hk : 2 ≤ k)
    (P Q : (Fin (stageDeg k) → BoolCube (stageDim k)) → Prop) :
    tupleEvent k (fun T => P T ∨ Q T) ≤ tupleEvent k P + tupleEvent k Q := by
  unfold tupleEvent tupleExpect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun T _ => ?_)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (tupleWeight_nonneg hk T)
  by_cases hP : P T <;> by_cases hQ : Q T <;> simp [hP, hQ]

lemma tupleEvent_exists_le {k : ℕ} (hk : 2 ≤ k) {ι : Type*} (S : Finset ι)
    (P : ι → (Fin (stageDeg k) → BoolCube (stageDim k)) → Prop) :
    tupleEvent k (fun T => ∃ i ∈ S, P i T) ≤ ∑ i ∈ S, tupleEvent k (P i) := by
  unfold tupleEvent tupleExpect
  have hswap : ∑ i ∈ S, ∑ T, tupleWeight k T * (if P i T then (1 : ℝ) else 0) =
      ∑ T, tupleWeight k T * ∑ i ∈ S, (if P i T then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T _ => (Finset.mul_sum _ _ _).symm)
  rw [hswap]
  refine Finset.sum_le_sum (fun T _ => mul_le_mul_of_nonneg_left ?_ (tupleWeight_nonneg hk T))
  by_cases hex : ∃ i ∈ S, P i T
  · simp only [hex, ↓reduceIte]
    rcases hex with ⟨i₀, hi₀, hPi₀⟩
    have hle := Finset.single_le_sum (f := fun i => if P i T then (1 : ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) hi₀
    simpa [hPi₀] using hle
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)

lemma tupleEvent_markov {k : ℕ} (hk : 2 ≤ k)
    {F : (Fin (stageDeg k) → BoolCube (stageDim k)) → ℝ} (hF : ∀ T, 0 ≤ F T)
    {t : ℝ} (ht : 0 < t) :
    tupleEvent k (fun T => t ≤ F T) ≤ tupleExpect k F / t := by
  rw [le_div_iff₀ ht]
  unfold tupleEvent tupleExpect
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun T _ => ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (tupleWeight_nonneg hk T)
  by_cases h : t ≤ F T
  · simp [h]
  · simp [h, hF T]

lemma tupleExpect_single (k : ℕ) (i₀ : Fin (stageDeg k)) (f : BoolCube (stageDim k) → ℝ) :
    tupleExpect k (fun T => f (T i₀)) = biasPoly f (stageTheta k) := by
  have h := tupleExpect_prod k (fun i t => if i = i₀ then f t else 1)
  have hlhs : ∀ T : Fin (stageDeg k) → BoolCube (stageDim k),
      (∏ i : Fin (stageDeg k), if i = i₀ then f (T i) else 1) = f (T i₀) := by
    intro T; simp
  simp_rw [hlhs] at h
  rw [h]
  have hrhs : ∀ i : Fin (stageDeg k),
      biasPoly (fun t => if i = i₀ then f t else 1) (stageTheta k) =
      if i = i₀ then biasPoly f (stageTheta k) else 1 := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp
    · simp only [hi, ↓reduceIte]
      unfold biasPoly
      simp [biasWeight_sum_one]
  simp_rw [hrhs]
  simp

lemma biasPoly_prod {m : ℕ} (p : ℝ) (g : Fin m → Bool → ℝ) :
    biasPoly (fun t : BoolCube m => ∏ a : Fin m, g a (t a)) p =
      ∏ a : Fin m, ((1 - p) * g a false + p * g a true) := by
  unfold biasPoly biasWeight
  have h1 : ∀ t : BoolCube m,
      (∏ a : Fin m, if t a then p else 1 - p) * (∏ a : Fin m, g a (t a)) =
      ∏ a : Fin m, (if t a then p else 1 - p) * g a (t a) := by
    intro t; exact (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (a : Fin m) (b : Bool) => (if b then p else 1 - p) * g a b)]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-! ### Four Probabilistic Bad-Event Bounds (`k ≥ 17`) -/

private lemma exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := Real.norm_exp_sub_one_sub_id_le (x := u) (by simpa [Real.norm_eq_abs] using hu)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  linarith [(abs_le.mp h).2]

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_two
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

private lemma badSize_lt {k : ℕ} (hk : 17 ≤ k) :
    tupleEvent k (fun T => ∃ i : Fin (stageDeg k), 4 * k ^ 4 < hammingWeight (T i)) < 1 / 8 := by
  have hk2 : 2 ≤ k := by omega
  have h1 : tupleEvent k (fun T => ∃ i ∈ (Finset.univ : Finset (Fin (stageDeg k))),
        4 * k ^ 4 < hammingWeight (T i)) ≤
      ∑ i : Fin (stageDeg k), tupleEvent k (fun T => 4 * k ^ 4 < hammingWeight (T i)) :=
    tupleEvent_exists_le hk2 Finset.univ (fun i T => 4 * k ^ 4 < hammingWeight (T i))
  have hsingle : ∀ i : Fin (stageDeg k),
      tupleEvent k (fun T => 4 * k ^ 4 < hammingWeight (T i)) ≤ (1 / 4 : ℝ) ^ (k ^ 4) := by
    intro i
    have himp : tupleEvent k (fun T => 4 * k ^ 4 < hammingWeight (T i)) ≤
        tupleEvent k (fun T => (2 : ℝ) ^ (4 * k ^ 4) ≤ (2 : ℝ) ^ (hammingWeight (T i))) := by
      unfold tupleEvent
      refine tupleExpect_mono hk2 (fun T => ?_)
      by_cases hlt : 4 * k ^ 4 < hammingWeight (T i)
      · have hpow : (2 : ℝ) ^ (4 * k ^ 4) ≤ (2 : ℝ) ^ (hammingWeight (T i)) :=
          pow_le_pow_right₀ (by norm_num) (le_of_lt hlt)
        simp [hlt, hpow]
      · simp only [hlt, ↓reduceIte]
        split_ifs <;> norm_num
    have hmk := tupleEvent_markov hk2
      (F := fun T => (2 : ℝ) ^ (hammingWeight (T i))) (fun _ => by positivity)
      (t := (2 : ℝ) ^ (4 * k ^ 4)) (by positivity)
    have hmgf : tupleExpect k (fun T => (2 : ℝ) ^ (hammingWeight (T i))) ≤
        Real.exp ((k ^ 4 : ℕ) : ℝ) := by
      rw [tupleExpect_single k i (fun t => (2 : ℝ) ^ (hammingWeight t))]
      have hprod_pt : ∀ t : BoolCube (stageDim k),
          (2 : ℝ) ^ (hammingWeight t) = ∏ a : Fin (stageDim k), if t a then (2 : ℝ) else 1 := by
        intro t
        unfold hammingWeight
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      simp_rw [hprod_pt]
      rw [biasPoly_prod (g := fun _ b => if b then (2 : ℝ) else 1)]
      have hfactor : (1 - stageTheta k) * (if false = true then (2 : ℝ) else 1) +
            stageTheta k * (if true = true then (2 : ℝ) else 1) =
          1 + stageTheta k := by simp; ring
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hfactor]
      have hθ0 : 0 ≤ stageTheta k := (stageTheta_bounds hk2).1
      have hle_exp : (1 + stageTheta k) ^ (stageDim k) ≤
          (Real.exp (stageTheta k)) ^ (stageDim k) :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (stageTheta k)]) _
      rw [← Real.exp_nat_mul] at hle_exp
      have hmul : (stageDim k : ℝ) * stageTheta k = ((k ^ 4 : ℕ) : ℝ) := by
        unfold stageDim stageTheta
        have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hkpos]
      rwa [hmul] at hle_exp
    have hdiv : Real.exp ((k ^ 4 : ℕ) : ℝ) / (2 : ℝ) ^ (4 * k ^ 4) ≤ (1 / 4 : ℝ) ^ (k ^ 4) := by
      have hpow4 : (2 : ℝ) ^ (4 * k ^ 4) = (16 : ℝ) ^ (k ^ 4) := by
        rw [pow_mul]; norm_num
      have hexp_pow : Real.exp ((k ^ 4 : ℕ) : ℝ) = (Real.exp 1) ^ (k ^ 4) := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [hpow4, hexp_pow, ← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ (k ^ 4)
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      linarith
    have hdiv_le : tupleExpect k (fun T => (2 : ℝ) ^ (hammingWeight (T i))) /
        (2 : ℝ) ^ (4 * k ^ 4) ≤ Real.exp ((k ^ 4 : ℕ) : ℝ) / (2 : ℝ) ^ (4 * k ^ 4) :=
      div_le_div_of_nonneg_right hmgf (by positivity)
    linarith
  have hsum_le : tupleEvent k (fun T => ∃ i : Fin (stageDeg k), 4 * k ^ 4 < hammingWeight (T i)) ≤
      (stageDeg k : ℝ) * (1 / 4 : ℝ) ^ (k ^ 4) := by
    have hrew : tupleEvent k (fun T => ∃ i : Fin (stageDeg k), 4 * k ^ 4 < hammingWeight (T i)) =
        tupleEvent k (fun T => ∃ i ∈ (Finset.univ : Finset (Fin (stageDeg k))),
          4 * k ^ 4 < hammingWeight (T i)) := by
      unfold tupleEvent tupleExpect
      refine Finset.sum_congr rfl (fun T _ => by simp)
    rw [hrew]
    calc tupleEvent k (fun T => ∃ i ∈ (Finset.univ : Finset (Fin (stageDeg k))),
            4 * k ^ 4 < hammingWeight (T i))
        ≤ ∑ i : Fin (stageDeg k), tupleEvent k (fun T => 4 * k ^ 4 < hammingWeight (T i)) := h1
      _ ≤ ∑ _i : Fin (stageDeg k), (1 / 4 : ℝ) ^ (k ^ 4) :=
          Finset.sum_le_sum (fun i _ => hsingle i)
      _ = (stageDeg k : ℝ) * (1 / 4 : ℝ) ^ (k ^ 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnum : (stageDeg k : ℝ) * (1 / 4 : ℝ) ^ (k ^ 4) < 1 / 8 := by
    unfold stageDeg
    push_cast
    have hexp_le : 4 * k ^ 3 + 4 ≤ 2 * k ^ 4 := by
      have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ (by omega)
      have h1 : 4 * k ^ 3 + 4 ≤ 8 * k ^ 3 := by omega
      have h2 : 8 * k ^ 3 ≤ 2 * k ^ 4 := by
        have : 2 * k ^ 4 = (2 * k) * k ^ 3 := by ring
        rw [this]
        exact Nat.mul_le_mul_right (k ^ 3) (by omega)
      omega
    have h4 : (1 / 4 : ℝ) ^ (k ^ 4) = ((2 : ℝ) ^ (2 * k ^ 4))⁻¹ := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul]
    rw [h4]
    set a := 4 * k ^ 3
    set b := 2 * k ^ 4
    have hab : a + 4 ≤ b := hexp_le
    have hpow_le : (2 : ℝ) ^ (a + 4) ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hab
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    rw [← div_eq_mul_inv, div_lt_iff₀ hpow_pos]
    have h24 : (2 : ℝ) ^ (a + 4) = 16 * (2 : ℝ) ^ a := by rw [pow_add]; ring
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) a]
  linarith

private lemma badColl_lt {k : ℕ} (hk : 17 ≤ k) :
    tupleEvent k (fun T => ∃ i j : Fin (stageDeg k), i ≠ j ∧ T i = T j) < 1 / 8 := by
  have hk2 : 2 ≤ k := by omega
  have hθ := stageTheta_bounds hk2
  let pairs : Finset (Fin (stageDeg k) × Fin (stageDeg k)) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hrew : tupleEvent k (fun T => ∃ i j : Fin (stageDeg k), i ≠ j ∧ T i = T j) =
      tupleEvent k (fun T => ∃ p ∈ pairs, T p.1 = T p.2) := by
    unfold tupleEvent tupleExpect
    refine Finset.sum_congr rfl (fun T _ => ?_)
    congr 1
    have hiff : (∃ i j : Fin (stageDeg k), i ≠ j ∧ T i = T j) ↔
        (∃ p ∈ pairs, T p.1 = T p.2) := by
      constructor
      · rintro ⟨i, j, hij, heq⟩; exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, heq⟩
      · rintro ⟨⟨i, j⟩, hp, heq⟩; exact ⟨i, j, (Finset.mem_filter.mp hp).2, heq⟩
    dsimp only
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h2))
    · rfl
  rw [hrew]
  have hunion := tupleEvent_exists_le hk2 pairs (fun p T => T p.1 = T p.2)
  have hpair : ∀ p ∈ pairs, tupleEvent k (fun T => T p.1 = T p.2) ≤ Real.exp (-((k ^ 4 : ℕ) : ℝ)) := by
    intro ⟨i, j⟩ hp
    have hij : i ≠ j := (Finset.mem_filter.mp hp).2
    have hpt : ∀ T : Fin (stageDeg k) → BoolCube (stageDim k),
        (if T i = T j then (1 : ℝ) else 0) =
        ∏ a : Fin (stageDim k), (1 + boolSign (T i a) * boolSign (T j a)) / 2 := by
      intro T
      by_cases heq : T i = T j
      · simp only [heq, ↓reduceIte]
        symm
        refine Finset.prod_eq_one (fun a _ => ?_)
        rw [boolSign_mul_self]; norm_num
      · simp only [heq, ↓reduceIte]
        have hex : ∃ a : Fin (stageDim k), T i a ≠ T j a := by
          by_contra hall; push Not at hall; exact heq (funext hall)
        rcases hex with ⟨a₀, ha₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
        cases h1 : T i a₀ <;> cases h2 : T j a₀ <;> simp_all
    have hexp_eq : tupleEvent k (fun T => T i = T j) =
        ((1 + (1 - 2 * stageTheta k) ^ 2) / 2) ^ (stageDim k) := by
      trans (tupleExpect k (fun T =>
        ∏ a : Fin (stageDim k), (1 + boolSign (T i a) * boolSign (T j a)) / 2))
      · unfold tupleEvent tupleExpect
        refine Finset.sum_congr rfl (fun T _ => ?_)
        congr 1; dsimp only; convert hpt T
      have hprod_expand : ∀ T : Fin (stageDeg k) → BoolCube (stageDim k),
          (∏ a : Fin (stageDim k), (1 + boolSign (T i a) * boolSign (T j a)) / 2) =
          ((2 : ℝ)⁻¹) ^ (stageDim k) *
            ∑ S : Finset (Fin (stageDim k)), chi S (T i) * chi S (T j) := by
        intro T
        have h1 : ∀ a : Fin (stageDim k),
            (1 + boolSign (T i a) * boolSign (T j a)) / 2 =
            (2 : ℝ)⁻¹ * (1 + boolSign (T i a) * boolSign (T j a)) := fun _ => by ring
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [Finset.prod_one_add]
        simp only [Finset.powerset_univ]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        unfold chi
        exact Finset.prod_mul_distrib
      simp_rw [hprod_expand]
      unfold tupleExpect
      simp_rw [← mul_assoc]
      have hpull' : ∑ T : Fin (stageDeg k) → BoolCube (stageDim k),
          tupleWeight k T * ((2 : ℝ)⁻¹) ^ (stageDim k) *
            ∑ S : Finset (Fin (stageDim k)), chi S (T i) * chi S (T j) =
          ((2 : ℝ)⁻¹) ^ (stageDim k) * ∑ S : Finset (Fin (stageDim k)),
            ∑ T : Fin (stageDeg k) → BoolCube (stageDim k),
              tupleWeight k T * (chi S (T i) * chi S (T j)) := by
        rw [Finset.mul_sum]
        conv_rhs =>
          arg 2; ext S
          rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun T _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S _ => by ring)
      rw [hpull']
      have hchi_pair : ∀ S : Finset (Fin (stageDim k)),
          (∑ T : Fin (stageDeg k) → BoolCube (stageDim k),
            tupleWeight k T * (chi S (T i) * chi S (T j))) =
          ((1 - 2 * stageTheta k) ^ 2) ^ S.card := by
        intro S
        change tupleExpect k (fun T => chi S (T i) * chi S (T j)) = _
        have hfp := tupleExpect_prod k (fun r t => if r = i ∨ r = j then chi S t else 1)
        have hpt2 : ∀ T : Fin (stageDeg k) → BoolCube (stageDim k),
            (∏ r : Fin (stageDeg k), if r = i ∨ r = j then chi S (T r) else 1) =
            chi S (T i) * chi S (T j) := by
          intro T
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
          simp only [true_or, or_true, ↓reduceIte]
          have hrest : ∏ r ∈ (Finset.univ.erase i).erase j,
              (if r = i ∨ r = j then chi S (T r) else 1) = 1 := by
            refine Finset.prod_eq_one (fun r hr => ?_)
            have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
            have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp [hri, hrj]
          rw [hrest, mul_one]
        simp_rw [hpt2] at hfp
        rw [hfp]
        have hchi_one : biasPoly (chi S) (stageTheta k) = (1 - 2 * stageTheta k) ^ S.card := by
          have hrew_chi : (chi S : BoolCube (stageDim k) → ℝ) =
              fun t => ∏ a : Fin (stageDim k), if a ∈ S then boolSign (t a) else 1 := by
            funext t; unfold chi
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
            congr 1; ext a; simp
          rw [hrew_chi, biasPoly_prod (g := fun a b => if a ∈ S then boolSign b else 1)]
          have hfac : ∀ a : Fin (stageDim k),
              (1 - stageTheta k) * (if a ∈ S then boolSign false else 1) +
                stageTheta k * (if a ∈ S then boolSign true else 1) =
              if a ∈ S then 1 - 2 * stageTheta k else 1 := by
            intro a
            by_cases ha : a ∈ S
            · simp [ha]; ring
            · simp [ha]
          simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          congr 2; ext a; simp
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
        simp only [true_or, or_true, ↓reduceIte]
        have hrest : ∏ r ∈ (Finset.univ.erase i).erase j,
            biasPoly (fun t => if r = i ∨ r = j then chi S t else 1) (stageTheta k) = 1 := by
          refine Finset.prod_eq_one (fun r hr => ?_)
          have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
          have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp only [hri, hrj, or_self, ↓reduceIte]
          unfold biasPoly; simp [biasWeight_sum_one]
        rw [hrest, mul_one, hchi_one, ← sq, ← pow_mul, mul_comm S.card 2, pow_mul]
      simp_rw [hchi_pair]
      have hpow_sum : ∑ S : Finset (Fin (stageDim k)), ((1 - 2 * stageTheta k) ^ 2) ^ S.card =
          (1 + (1 - 2 * stageTheta k) ^ 2) ^ (stageDim k) := by
        have h1 := (Finset.prod_one_add (s := (Finset.univ : Finset (Fin (stageDim k))))
          (f := fun _ => (1 - 2 * stageTheta k) ^ 2)).symm
        simp only [Finset.powerset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      rw [hpow_sum, ← mul_pow]
      congr 1; ring
    rw [hexp_eq]
    have hbase : (1 + (1 - 2 * stageTheta k) ^ 2) / 2 ≤ Real.exp (-stageTheta k) := by
      have h1 : (1 + (1 - 2 * stageTheta k) ^ 2) / 2 ≤ 1 - stageTheta k := by
        nlinarith [hθ.1, hθ.2]
      have h2 : 1 - stageTheta k ≤ Real.exp (-stageTheta k) := by
        linarith [Real.add_one_le_exp (-stageTheta k)]
      linarith
    have hbase_nn : 0 ≤ (1 + (1 - 2 * stageTheta k) ^ 2) / 2 := by positivity
    calc ((1 + (1 - 2 * stageTheta k) ^ 2) / 2) ^ (stageDim k)
        ≤ (Real.exp (-stageTheta k)) ^ (stageDim k) :=
          pow_le_pow_left₀ hbase_nn hbase (stageDim k)
      _ = Real.exp ((stageDim k : ℝ) * (-stageTheta k)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((k ^ 4 : ℕ) : ℝ)) := by
          congr 1
          unfold stageDim stageTheta
          have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast
          field_simp [hkpos]
  have hcard : (pairs.card : ℝ) ≤ ((stageDeg k : ℝ)) ^ 2 := by
    have hle : pairs.card ≤ Fintype.card (Fin (stageDeg k) × Fin (stageDeg k)) :=
      Finset.card_le_univ _
    rw [Fintype.card_prod, Fintype.card_fin] at hle
    exact_mod_cast (by simpa [sq] using hle)
  have hsum_bound : tupleEvent k (fun T => ∃ p ∈ pairs, T p.1 = T p.2) ≤
      ((stageDeg k : ℝ)) ^ 2 * Real.exp (-((k ^ 4 : ℕ) : ℝ)) := by
    calc tupleEvent k (fun T => ∃ p ∈ pairs, T p.1 = T p.2)
        ≤ ∑ p ∈ pairs, tupleEvent k (fun T => T p.1 = T p.2) := hunion
      _ ≤ ∑ _p ∈ pairs, Real.exp (-((k ^ 4 : ℕ) : ℝ)) := Finset.sum_le_sum hpair
      _ = (pairs.card : ℝ) * Real.exp (-((k ^ 4 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((stageDeg k : ℝ)) ^ 2 * Real.exp (-((k ^ 4 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (le_of_lt (Real.exp_pos _))
  have hnum : ((stageDeg k : ℝ)) ^ 2 * Real.exp (-((k ^ 4 : ℕ) : ℝ)) < 1 / 8 := by
    unfold stageDeg
    have hdeg2 : (((2 ^ (4 * k ^ 3) : ℕ) : ℝ)) ^ 2 = (2 : ℝ) ^ (8 * k ^ 3) := by
      push_cast; rw [← pow_mul]; congr 1; ring
    rw [hdeg2]
    have h2e : (2 : ℝ) ^ (8 * k ^ 3) ≤ Real.exp ((8 * k ^ 3 : ℕ) : ℝ) := two_pow_le_exp _
    have hprod : (2 : ℝ) ^ (8 * k ^ 3) * Real.exp (-((k ^ 4 : ℕ) : ℝ)) ≤
        Real.exp (((8 * k ^ 3 : ℕ) : ℝ) - ((k ^ 4 : ℕ) : ℝ)) := by
      calc (2 : ℝ) ^ (8 * k ^ 3) * Real.exp (-((k ^ 4 : ℕ) : ℝ))
          ≤ Real.exp ((8 * k ^ 3 : ℕ) : ℝ) * Real.exp (-((k ^ 4 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h2e (le_of_lt (Real.exp_pos _))
        _ = Real.exp (((8 * k ^ 3 : ℕ) : ℝ) - ((k ^ 4 : ℕ) : ℝ)) := by
            rw [← Real.exp_add, sub_eq_add_neg]
    have hexp_le : ((8 * k ^ 3 : ℕ) : ℝ) - ((k ^ 4 : ℕ) : ℝ) ≤ -4 := by
      have hnat : 8 * k ^ 3 + 4 ≤ k ^ 4 := by
        have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ (by omega)
        have h1 : 8 * k ^ 3 + 4 ≤ 12 * k ^ 3 := by omega
        have h2 : 12 * k ^ 3 ≤ k ^ 4 := by
          have : k ^ 4 = k * k ^ 3 := by ring
          rw [this]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      have hcast : ((8 * k ^ 3 : ℕ) : ℝ) + 4 ≤ ((k ^ 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have he4 : Real.exp (-4 : ℝ) < 1 / 8 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]
      have h24 : (16 : ℝ) ≤ Real.exp 4 := by
        have := two_pow_le_exp 4; norm_num at this; exact this
      linarith
    have hmono := Real.exp_le_exp.mpr hexp_le
    linarith
  linarith

private lemma badFour_lt {k : ℕ} (hk : 17 ≤ k) :
    tupleEvent k (fun T =>
      ∃ i1 i2 i3 i4 : Fin (stageDeg k),
        i1 ≠ i2 ∧ i1 ≠ i3 ∧ i1 ≠ i4 ∧ i2 ≠ i3 ∧ i2 ≠ i4 ∧ i3 ≠ i4 ∧
        bitXor (bitXor (T i1) (T i2)) (bitXor (T i3) (T i4)) = zeroCube (stageDim k)) < 1 / 8 := by
  have hk2 : 2 ≤ k := by omega
  have hθ := stageTheta_bounds hk2
  let quads : Finset ((Fin (stageDeg k) × Fin (stageDeg k)) ×
      (Fin (stageDeg k) × Fin (stageDeg k))) :=
    Finset.univ.filter (fun q =>
      q.1.1 ≠ q.1.2 ∧ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧
      q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2)
  have hrew : tupleEvent k (fun T =>
        ∃ i1 i2 i3 i4 : Fin (stageDeg k),
          i1 ≠ i2 ∧ i1 ≠ i3 ∧ i1 ≠ i4 ∧ i2 ≠ i3 ∧ i2 ≠ i4 ∧ i3 ≠ i4 ∧
          bitXor (bitXor (T i1) (T i2)) (bitXor (T i3) (T i4)) = zeroCube (stageDim k)) =
      tupleEvent k (fun T => ∃ q ∈ quads,
        bitXor (bitXor (T q.1.1) (T q.1.2)) (bitXor (T q.2.1) (T q.2.2)) =
          zeroCube (stageDim k)) := by
    unfold tupleEvent tupleExpect
    refine Finset.sum_congr rfl (fun T _ => ?_)
    congr 1
    have hiff : (∃ i1 i2 i3 i4 : Fin (stageDeg k),
        i1 ≠ i2 ∧ i1 ≠ i3 ∧ i1 ≠ i4 ∧ i2 ≠ i3 ∧ i2 ≠ i4 ∧ i3 ≠ i4 ∧
        bitXor (bitXor (T i1) (T i2)) (bitXor (T i3) (T i4)) = zeroCube (stageDim k)) ↔
        (∃ q ∈ quads,
          bitXor (bitXor (T q.1.1) (T q.1.2)) (bitXor (T q.2.1) (T q.2.2)) =
            zeroCube (stageDim k)) := by
      constructor
      · rintro ⟨i1, i2, i3, i4, h12, h13, h14, h23, h24, h34, heq⟩
        exact ⟨((i1, i2), (i3, i4)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12, h13, h14, h23, h24, h34⟩, heq⟩
      · rintro ⟨⟨⟨i1, i2⟩, ⟨i3, i4⟩⟩, hq, heq⟩
        rcases (Finset.mem_filter.mp hq).2 with ⟨h12, h13, h14, h23, h24, h34⟩
        exact ⟨i1, i2, i3, i4, h12, h13, h14, h23, h24, h34, heq⟩
    dsimp only
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h2))
    · rfl
  rw [hrew]
  have hunion := tupleEvent_exists_le hk2 quads (fun q T =>
    bitXor (bitXor (T q.1.1) (T q.1.2)) (bitXor (T q.2.1) (T q.2.2)) = zeroCube (stageDim k))
  have hquad : ∀ q ∈ quads,
      tupleEvent k (fun T =>
        bitXor (bitXor (T q.1.1) (T q.1.2)) (bitXor (T q.2.1) (T q.2.2)) =
          zeroCube (stageDim k)) ≤ Real.exp (-((k ^ 4 : ℕ) : ℝ)) := by
    intro ⟨⟨i1, i2⟩, ⟨i3, i4⟩⟩ hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨h12, h13, h14, h23, h24, h34⟩
    have hpt : ∀ T : Fin (stageDeg k) → BoolCube (stageDim k),
        (if bitXor (bitXor (T i1) (T i2)) (bitXor (T i3) (T i4)) = zeroCube (stageDim k)
         then (1 : ℝ) else 0) =
        ∏ a : Fin (stageDim k),
          (1 + boolSign (T i1 a) * boolSign (T i2 a) * boolSign (T i3 a) * boolSign (T i4 a)) / 2 := by
      intro T
      have hsign : ∀ a : Fin (stageDim k),
          boolSign (T i1 a) * boolSign (T i2 a) * boolSign (T i3 a) * boolSign (T i4 a) =
          boolSign (bitXor (bitXor (T i1) (T i2)) (bitXor (T i3) (T i4)) a) := by
        intro a; unfold bitXor; simp only [boolSign_xor]; ring
      simp_rw [hsign]
      by_cases heq : bitXor (bitXor (T i1) (T i2)) (bitXor (T i3) (T i4)) = zeroCube (stageDim k)
      · simp only [heq, ↓reduceIte, zeroCube, boolSign_false]
        symm; exact Finset.prod_eq_one (fun a _ => by norm_num)
      · simp only [heq, ↓reduceIte]
        have hex : ∃ a : Fin (stageDim k),
            bitXor (bitXor (T i1) (T i2)) (bitXor (T i3) (T i4)) a = true := by
          by_contra hall; push Not at hall
          apply heq; funext a
          have ha := hall a
          cases hval : bitXor (bitXor (T i1) (T i2)) (bitXor (T i3) (T i4)) a
          · rfl
          · exact False.elim (ha hval)
        rcases hex with ⟨a₀, ha₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
        rw [ha₀, boolSign_true]; norm_num
    have hexp_eq : tupleEvent k (fun T =>
          bitXor (bitXor (T i1) (T i2)) (bitXor (T i3) (T i4)) = zeroCube (stageDim k)) =
        ((1 + (1 - 2 * stageTheta k) ^ 4) / 2) ^ (stageDim k) := by
      trans (tupleExpect k (fun T => ∏ a : Fin (stageDim k),
        (1 + boolSign (T i1 a) * boolSign (T i2 a) * boolSign (T i3 a) * boolSign (T i4 a)) / 2))
      · unfold tupleEvent tupleExpect
        refine Finset.sum_congr rfl (fun T _ => ?_)
        congr 1; dsimp only; convert hpt T
      have hprod_expand : ∀ T : Fin (stageDeg k) → BoolCube (stageDim k),
          (∏ a : Fin (stageDim k),
            (1 + boolSign (T i1 a) * boolSign (T i2 a) * boolSign (T i3 a) * boolSign (T i4 a)) / 2) =
          ((2 : ℝ)⁻¹) ^ (stageDim k) *
            ∑ S : Finset (Fin (stageDim k)),
              chi S (T i1) * chi S (T i2) * chi S (T i3) * chi S (T i4) := by
        intro T
        have h1 : ∀ a : Fin (stageDim k),
            (1 + boolSign (T i1 a) * boolSign (T i2 a) * boolSign (T i3 a) * boolSign (T i4 a)) / 2 =
            (2 : ℝ)⁻¹ *
              (1 + boolSign (T i1 a) * boolSign (T i2 a) * boolSign (T i3 a) * boolSign (T i4 a)) :=
          fun _ => by ring
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [Finset.prod_one_add]
        simp only [Finset.powerset_univ]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        unfold chi
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp_rw [hprod_expand]
      unfold tupleExpect
      simp_rw [← mul_assoc]
      have hpull : ∑ T : Fin (stageDeg k) → BoolCube (stageDim k),
          tupleWeight k T * ((2 : ℝ)⁻¹) ^ (stageDim k) *
            ∑ S : Finset (Fin (stageDim k)),
              chi S (T i1) * chi S (T i2) * chi S (T i3) * chi S (T i4) =
          ((2 : ℝ)⁻¹) ^ (stageDim k) * ∑ S : Finset (Fin (stageDim k)),
            ∑ T : Fin (stageDeg k) → BoolCube (stageDim k),
              tupleWeight k T * (chi S (T i1) * chi S (T i2) * chi S (T i3) * chi S (T i4)) := by
        rw [Finset.mul_sum]
        conv_rhs =>
          arg 2; ext S
          rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun T _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S _ => by ring)
      rw [hpull]
      have hchi_quad : ∀ S : Finset (Fin (stageDim k)),
          (∑ T : Fin (stageDeg k) → BoolCube (stageDim k),
            tupleWeight k T * (chi S (T i1) * chi S (T i2) * chi S (T i3) * chi S (T i4))) =
          ((1 - 2 * stageTheta k) ^ 4) ^ S.card := by
        intro S
        change tupleExpect k (fun T => chi S (T i1) * chi S (T i2) * chi S (T i3) * chi S (T i4)) = _
        let I4 : Finset (Fin (stageDeg k)) := {i1, i2, i3, i4}
        have hfp := tupleExpect_prod k (fun r t => if r ∈ I4 then chi S t else 1)
        have hpt4 : ∀ T : Fin (stageDeg k) → BoolCube (stageDim k),
            (∏ r : Fin (stageDeg k), if r ∈ I4 then chi S (T r) else 1) =
            chi S (T i1) * chi S (T i2) * chi S (T i3) * chi S (T i4) := by
          intro T
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
          have hfilt : Finset.univ.filter (fun r : Fin (stageDeg k) => r ∈ I4) = I4 := by
            ext r; simp
          rw [hfilt]
          dsimp [I4]
          rw [Finset.prod_insert (by simp [h12, h13, h14]),
              Finset.prod_insert (by simp [h23, h24]),
              Finset.prod_insert (by simp [h34]),
              Finset.prod_singleton]
          ring
        simp_rw [hpt4] at hfp
        rw [hfp]
        have hchi_one : biasPoly (chi S) (stageTheta k) = (1 - 2 * stageTheta k) ^ S.card := by
          have hrew_chi : (chi S : BoolCube (stageDim k) → ℝ) =
              fun t => ∏ a : Fin (stageDim k), if a ∈ S then boolSign (t a) else 1 := by
            funext t; unfold chi
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
            congr 1; ext a; simp
          rw [hrew_chi, biasPoly_prod (g := fun a b => if a ∈ S then boolSign b else 1)]
          have hfac : ∀ a : Fin (stageDim k),
              (1 - stageTheta k) * (if a ∈ S then boolSign false else 1) +
                stageTheta k * (if a ∈ S then boolSign true else 1) =
              if a ∈ S then 1 - 2 * stageTheta k else 1 := by
            intro a
            by_cases ha : a ∈ S
            · simp [ha]; ring
            · simp [ha]
          simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          congr 2; ext a; simp
        have hfac_r : ∀ r : Fin (stageDeg k),
            biasPoly (fun t => if r ∈ I4 then chi S t else 1) (stageTheta k) =
            if r ∈ I4 then (1 - 2 * stageTheta k) ^ S.card else 1 := by
          intro r
          by_cases hr : r ∈ I4
          · simp only [hr, ↓reduceIte, hchi_one]
          · simp only [hr, ↓reduceIte]; unfold biasPoly; simp [biasWeight_sum_one]
        simp_rw [hfac_r, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        have hfilt : (Finset.univ.filter (fun r : Fin (stageDeg k) => r ∈ I4)).card = 4 := by
          have : Finset.univ.filter (fun r : Fin (stageDeg k) => r ∈ I4) = I4 := by ext r; simp
          rw [this]
          dsimp [I4]
          rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
              Finset.card_insert_of_notMem (by simp [h23, h24]),
              Finset.card_insert_of_notMem (by simp [h34]),
              Finset.card_singleton]
        rw [hfilt, ← pow_mul, mul_comm S.card 4, pow_mul]
      simp_rw [hchi_quad]
      have hpow_sum : ∑ S : Finset (Fin (stageDim k)), ((1 - 2 * stageTheta k) ^ 4) ^ S.card =
          (1 + (1 - 2 * stageTheta k) ^ 4) ^ (stageDim k) := by
        have h1 := (Finset.prod_one_add (s := (Finset.univ : Finset (Fin (stageDim k))))
          (f := fun _ => (1 - 2 * stageTheta k) ^ 4)).symm
        simp only [Finset.powerset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      rw [hpow_sum, ← mul_pow]
      congr 1; ring
    rw [hexp_eq]
    have hbase : (1 + (1 - 2 * stageTheta k) ^ 4) / 2 ≤ Real.exp (-stageTheta k) := by
      have hsq : (1 - 2 * stageTheta k) ^ 2 ≤ 1 - 3 * stageTheta k := by nlinarith [hθ.1, hθ.2]
      have hsq_nn : 0 ≤ (1 - 2 * stageTheta k) ^ 2 := sq_nonneg _
      have h4 : (1 - 2 * stageTheta k) ^ 4 ≤ (1 - 3 * stageTheta k) ^ 2 := by
        calc (1 - 2 * stageTheta k) ^ 4 = ((1 - 2 * stageTheta k) ^ 2) ^ 2 := by ring
          _ ≤ (1 - 3 * stageTheta k) ^ 2 := pow_le_pow_left₀ hsq_nn hsq 2
      have hlin : (1 - 3 * stageTheta k) ^ 2 ≤ 1 - 3 * stageTheta k := by nlinarith [hθ.1, hθ.2]
      have h1 : (1 + (1 - 2 * stageTheta k) ^ 4) / 2 ≤ 1 - stageTheta k := by linarith [hθ.1]
      have h2 : 1 - stageTheta k ≤ Real.exp (-stageTheta k) := by
        linarith [Real.add_one_le_exp (-stageTheta k)]
      linarith
    have hbase_nn : 0 ≤ (1 + (1 - 2 * stageTheta k) ^ 4) / 2 := by positivity
    calc ((1 + (1 - 2 * stageTheta k) ^ 4) / 2) ^ (stageDim k)
        ≤ (Real.exp (-stageTheta k)) ^ (stageDim k) :=
          pow_le_pow_left₀ hbase_nn hbase (stageDim k)
      _ = Real.exp ((stageDim k : ℝ) * (-stageTheta k)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((k ^ 4 : ℕ) : ℝ)) := by
          congr 1
          unfold stageDim stageTheta
          have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast
          field_simp [hkpos]
  have hcard : (quads.card : ℝ) ≤ ((stageDeg k : ℝ)) ^ 4 := by
    have hle : quads.card ≤
        Fintype.card ((Fin (stageDeg k) × Fin (stageDeg k)) ×
          (Fin (stageDeg k) × Fin (stageDeg k))) :=
      Finset.card_le_univ _
    simp only [Fintype.card_prod, Fintype.card_fin] at hle
    have hcast : (quads.card : ℝ) ≤
        ((stageDeg k : ℝ) * (stageDeg k : ℝ)) * ((stageDeg k : ℝ) * (stageDeg k : ℝ)) := by
      exact_mod_cast hle
    linarith [show ((stageDeg k : ℝ) * (stageDeg k : ℝ)) *
        ((stageDeg k : ℝ) * (stageDeg k : ℝ)) = ((stageDeg k : ℝ)) ^ 4 by ring]
  have hsum_bound : tupleEvent k (fun T => ∃ q ∈ quads,
        bitXor (bitXor (T q.1.1) (T q.1.2)) (bitXor (T q.2.1) (T q.2.2)) =
          zeroCube (stageDim k)) ≤
      ((stageDeg k : ℝ)) ^ 4 * Real.exp (-((k ^ 4 : ℕ) : ℝ)) := by
    calc tupleEvent k (fun T => ∃ q ∈ quads,
            bitXor (bitXor (T q.1.1) (T q.1.2)) (bitXor (T q.2.1) (T q.2.2)) =
              zeroCube (stageDim k))
        ≤ ∑ q ∈ quads, tupleEvent k (fun T =>
            bitXor (bitXor (T q.1.1) (T q.1.2)) (bitXor (T q.2.1) (T q.2.2)) =
              zeroCube (stageDim k)) := hunion
      _ ≤ ∑ _q ∈ quads, Real.exp (-((k ^ 4 : ℕ) : ℝ)) := Finset.sum_le_sum hquad
      _ = (quads.card : ℝ) * Real.exp (-((k ^ 4 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((stageDeg k : ℝ)) ^ 4 * Real.exp (-((k ^ 4 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (le_of_lt (Real.exp_pos _))
  have hnum : ((stageDeg k : ℝ)) ^ 4 * Real.exp (-((k ^ 4 : ℕ) : ℝ)) < 1 / 8 := by
    unfold stageDeg
    have hdeg4 : (((2 ^ (4 * k ^ 3) : ℕ) : ℝ)) ^ 4 = (2 : ℝ) ^ (16 * k ^ 3) := by
      push_cast; rw [← pow_mul]; congr 1; ring
    rw [hdeg4]
    have h2e : (2 : ℝ) ^ (16 * k ^ 3) ≤ Real.exp ((16 * k ^ 3 : ℕ) : ℝ) := two_pow_le_exp _
    have hprod : (2 : ℝ) ^ (16 * k ^ 3) * Real.exp (-((k ^ 4 : ℕ) : ℝ)) ≤
        Real.exp (((16 * k ^ 3 : ℕ) : ℝ) - ((k ^ 4 : ℕ) : ℝ)) := by
      calc (2 : ℝ) ^ (16 * k ^ 3) * Real.exp (-((k ^ 4 : ℕ) : ℝ))
          ≤ Real.exp ((16 * k ^ 3 : ℕ) : ℝ) * Real.exp (-((k ^ 4 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h2e (le_of_lt (Real.exp_pos _))
        _ = Real.exp (((16 * k ^ 3 : ℕ) : ℝ) - ((k ^ 4 : ℕ) : ℝ)) := by
            rw [← Real.exp_add, sub_eq_add_neg]
    have hexp_le : ((16 * k ^ 3 : ℕ) : ℝ) - ((k ^ 4 : ℕ) : ℝ) ≤ -4 := by
      have hnat : 16 * k ^ 3 + 4 ≤ k ^ 4 := by
        have hk3 : 4 ≤ k ^ 3 := by
          have : 17 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
          omega
        have h2 : 17 * k ^ 3 ≤ k ^ 4 := by
          have : k ^ 4 = k * k ^ 3 := by ring
          rw [this]; exact Nat.mul_le_mul_right _ hk
        omega
      have hcast : ((16 * k ^ 3 : ℕ) : ℝ) + 4 ≤ ((k ^ 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have he4 : Real.exp (-4 : ℝ) < 1 / 8 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]
      have h24 : (16 : ℝ) ≤ Real.exp 4 := by
        have := two_pow_le_exp 4; norm_num at this; exact this
      linarith
    have hmono := Real.exp_le_exp.mpr hexp_le
    linarith
  linarith

private lemma badSpec_lt {k : ℕ} (hk : 17 ≤ k) :
    tupleEvent k (fun T =>
      ∃ S : Finset (Fin (stageDim k)),
        stageAccuracy k ≤ |cayleyEigenvalue T S - (-(1 - 2 * stageTheta k)) ^ S.card|) < 1 / 8 := by
  have hk2 : 2 ≤ k := by omega
  have hθ := stageTheta_bounds hk2
  set ξ : ℝ := stageAccuracy k
  have hξ_pos : 0 < ξ := by unfold ξ stageAccuracy; positivity
  have hξ_le1 : ξ ≤ 1 := by
    unfold ξ stageAccuracy
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hrew : tupleEvent k (fun T =>
        ∃ S : Finset (Fin (stageDim k)),
          ξ ≤ |cayleyEigenvalue T S - (-(1 - 2 * stageTheta k)) ^ S.card|) =
      tupleEvent k (fun T =>
        ∃ S ∈ (Finset.univ : Finset (Finset (Fin (stageDim k)))),
          ξ ≤ |cayleyEigenvalue T S - (-(1 - 2 * stageTheta k)) ^ S.card|) := by
    unfold tupleEvent tupleExpect
    refine Finset.sum_congr rfl (fun T _ => by simp)
  rw [hrew]
  have hunion := tupleEvent_exists_le hk2 (Finset.univ : Finset (Finset (Fin (stageDim k))))
    (fun S T => ξ ≤ |cayleyEigenvalue T S - (-(1 - 2 * stageTheta k)) ^ S.card|)
  have hS_bound : ∀ S : Finset (Fin (stageDim k)),
      tupleEvent k (fun T =>
        ξ ≤ |cayleyEigenvalue T S - (-(1 - 2 * stageTheta k)) ^ S.card|) ≤
      2 * Real.exp (-((stageDeg k : ℝ) * ξ ^ 2 / 16)) := by
    intro S
    set μS : ℝ := (-(1 - 2 * stageTheta k)) ^ S.card
    have hμS_mean : biasPoly (fun t : BoolCube (stageDim k) => chi S (nearAntipode t))
        (stageTheta k) = μS := by
      have hrew_chi : (fun t : BoolCube (stageDim k) => chi S (nearAntipode t)) =
          fun t => ∏ a : Fin (stageDim k), if a ∈ S then boolSign (!(t a)) else 1 := by
        funext t; unfold chi nearAntipode
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 1; ext a; simp
      rw [hrew_chi, biasPoly_prod (g := fun a b => if a ∈ S then boolSign (!b) else 1)]
      have hfac : ∀ a : Fin (stageDim k),
          (1 - stageTheta k) * (if a ∈ S then boolSign (!false) else 1) +
            stageTheta k * (if a ∈ S then boolSign (!true) else 1) =
          if a ∈ S then -(1 - 2 * stageTheta k) else 1 := by
        intro a
        by_cases ha : a ∈ S
        · simp [ha]; ring
        · simp [ha]
      simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      dsimp [μS]
      congr 2; ext a; simp
    have hμS_abs : |μS| ≤ 1 := by
      dsimp [μS]
      rw [abs_pow, abs_neg, abs_of_nonneg (by linarith [hθ.1, hθ.2])]
      exact pow_le_one₀ (by linarith [hθ.1, hθ.2]) (by linarith [hθ.1])
    have hone_side : ∀ sgn : ℝ, |sgn| = 1 →
        tupleEvent k (fun T =>
          (stageDeg k : ℝ) * ξ ≤
            ∑ i : Fin (stageDeg k), sgn * (chi S (nearAntipode (T i)) - μS)) ≤
        Real.exp (-((stageDeg k : ℝ) * ξ ^ 2 / 16)) := by
      intro sgn hsgn
      set t : ℝ := ξ / 8
      have ht_pos : 0 < t := by positivity
      have ht_le : t ≤ 1 / 4 := by dsimp [t]; linarith
      have himp : tupleEvent k (fun T =>
            (stageDeg k : ℝ) * ξ ≤
              ∑ i : Fin (stageDeg k), sgn * (chi S (nearAntipode (T i)) - μS)) ≤
          tupleEvent k (fun T =>
            Real.exp (t * ((stageDeg k : ℝ) * ξ)) ≤
              Real.exp (t * ∑ i : Fin (stageDeg k), sgn * (chi S (nearAntipode (T i)) - μS))) := by
        unfold tupleEvent
        refine tupleExpect_mono hk2 (fun T => ?_)
        by_cases hge : (stageDeg k : ℝ) * ξ ≤
            ∑ i : Fin (stageDeg k), sgn * (chi S (nearAntipode (T i)) - μS)
        · have hexp_ge : Real.exp (t * ((stageDeg k : ℝ) * ξ)) ≤
              Real.exp (t * ∑ i : Fin (stageDeg k), sgn * (chi S (nearAntipode (T i)) - μS)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge (le_of_lt ht_pos))
          simp [hge, hexp_ge]
        · simp only [hge, ↓reduceIte]
          split_ifs <;> norm_num
      have hmk := tupleEvent_markov hk2
        (F := fun T =>
          Real.exp (t * ∑ i : Fin (stageDeg k), sgn * (chi S (nearAntipode (T i)) - μS)))
        (fun _ => le_of_lt (Real.exp_pos _))
        (t := Real.exp (t * ((stageDeg k : ℝ) * ξ))) (Real.exp_pos _)
      have hmgf : tupleExpect k (fun T =>
            Real.exp (t * ∑ i : Fin (stageDeg k), sgn * (chi S (nearAntipode (T i)) - μS))) ≤
          Real.exp (4 * (stageDeg k : ℝ) * t ^ 2) := by
        have hprod_pt : ∀ T : Fin (stageDeg k) → BoolCube (stageDim k),
            Real.exp (t * ∑ i : Fin (stageDeg k), sgn * (chi S (nearAntipode (T i)) - μS)) =
            ∏ i : Fin (stageDeg k), Real.exp (t * (sgn * (chi S (nearAntipode (T i)) - μS))) := by
          intro T
          rw [Finset.mul_sum, Real.exp_sum]
        simp_rw [hprod_pt]
        rw [tupleExpect_prod k (fun _ x => Real.exp (t * (sgn * (chi S (nearAntipode x) - μS))))]
        have hone_mgf : biasPoly
            (fun x : BoolCube (stageDim k) => Real.exp (t * (sgn * (chi S (nearAntipode x) - μS))))
            (stageTheta k) ≤ Real.exp (4 * t ^ 2) := by
          have hpt_le : ∀ x : BoolCube (stageDim k),
              Real.exp (t * (sgn * (chi S (nearAntipode x) - μS))) ≤
              1 + t * (sgn * (chi S (nearAntipode x) - μS)) + 4 * t ^ 2 := by
            intro x
            have hchi_abs : |chi S (nearAntipode x)| = 1 := by
              unfold chi
              rw [Finset.abs_prod]
              refine Finset.prod_eq_one (fun a _ => ?_)
              cases nearAntipode x a <;> norm_num
            have hdiff_abs : |chi S (nearAntipode x) - μS| ≤ 2 := by
              have := abs_sub (chi S (nearAntipode x)) μS
              linarith
            have hu_abs : |t * (sgn * (chi S (nearAntipode x) - μS))| ≤ 1 := by
              rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos ht_pos]
              nlinarith
            have hexp1 := exp_le_one_add_add_sq hu_abs
            have hsq : (t * (sgn * (chi S (nearAntipode x) - μS))) ^ 2 ≤ 4 * t ^ 2 := by
              have h1 : (sgn * (chi S (nearAntipode x) - μS)) ^ 2 ≤ 4 := by
                rw [← sq_abs, abs_mul, hsgn, one_mul]
                nlinarith [abs_nonneg (chi S (nearAntipode x) - μS)]
              nlinarith [sq_nonneg t]
            linarith
          have hpoly_le : biasPoly
              (fun x => Real.exp (t * (sgn * (chi S (nearAntipode x) - μS)))) (stageTheta k) ≤
              biasPoly (fun x => 1 + t * (sgn * (chi S (nearAntipode x) - μS)) + 4 * t ^ 2)
                (stageTheta k) :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpt_le x)
              (biasWeight_nonneg hθ.1 (by linarith [hθ.2]) x))
          have hpoly_eval : biasPoly
              (fun x => 1 + t * (sgn * (chi S (nearAntipode x) - μS)) + 4 * t ^ 2)
              (stageTheta k) = 1 + 4 * t ^ 2 := by
            unfold biasPoly
            have hsplit : ∀ x : BoolCube (stageDim k),
                biasWeight (stageTheta k) x *
                  (1 + t * (sgn * (chi S (nearAntipode x) - μS)) + 4 * t ^ 2) =
                (1 + 4 * t ^ 2 - t * sgn * μS) * biasWeight (stageTheta k) x +
                (t * sgn) * (biasWeight (stageTheta k) x * chi S (nearAntipode x)) := by
              intro x; ring
            simp_rw [hsplit]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                biasWeight_sum_one]
            change (1 + 4 * t ^ 2 - t * sgn * μS) * 1 +
              t * sgn * biasPoly (fun x => chi S (nearAntipode x)) (stageTheta k) = 1 + 4 * t ^ 2
            rw [hμS_mean]
            ring
          have h1exp : 1 + 4 * t ^ 2 ≤ Real.exp (4 * t ^ 2) := by
            linarith [Real.add_one_le_exp (4 * t ^ 2)]
          linarith
        have hfac_nn : 0 ≤ biasPoly
            (fun x : BoolCube (stageDim k) => Real.exp (t * (sgn * (chi S (nearAntipode x) - μS))))
            (stageTheta k) :=
          biasPoly_nonneg hθ.1 (by linarith [hθ.2]) (fun _ => le_of_lt (Real.exp_pos _))
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc (biasPoly (fun x => Real.exp (t * (sgn * (chi S (nearAntipode x) - μS))))
                (stageTheta k)) ^ (stageDeg k)
            ≤ (Real.exp (4 * t ^ 2)) ^ (stageDeg k) :=
              pow_le_pow_left₀ hfac_nn hone_mgf (stageDeg k)
          _ = Real.exp ((stageDeg k : ℝ) * (4 * t ^ 2)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (4 * (stageDeg k : ℝ) * t ^ 2) := by congr 1; ring
      have hdiv : Real.exp (4 * (stageDeg k : ℝ) * t ^ 2) /
            Real.exp (t * ((stageDeg k : ℝ) * ξ)) =
          Real.exp (-((stageDeg k : ℝ) * ξ ^ 2 / 16)) := by
        rw [← Real.exp_sub]
        congr 1; dsimp [t]; ring
      have hdiv_le := div_le_div_of_nonneg_right hmgf
        (le_of_lt (Real.exp_pos (t * ((stageDeg k : ℝ) * ξ))))
      linarith
    have hD_pos : (0 : ℝ) < (stageDeg k : ℝ) := by unfold stageDeg; positivity
    have hor : tupleEvent k (fun T =>
          ξ ≤ |cayleyEigenvalue T S - μS|) ≤
        tupleEvent k (fun T =>
          ((stageDeg k : ℝ) * ξ ≤
              ∑ i : Fin (stageDeg k), (1 : ℝ) * (chi S (nearAntipode (T i)) - μS)) ∨
          ((stageDeg k : ℝ) * ξ ≤
              ∑ i : Fin (stageDeg k), (-1 : ℝ) * (chi S (nearAntipode (T i)) - μS))) := by
      unfold tupleEvent
      refine tupleExpect_mono hk2 (fun T => ?_)
      by_cases hge : ξ ≤ |cayleyEigenvalue T S - μS|
      · simp only [hge, ↓reduceIte]
        have hsum_id : (stageDeg k : ℝ) * (cayleyEigenvalue T S - μS) =
            ∑ i : Fin (stageDeg k), (chi S (nearAntipode (T i)) - μS) := by
          unfold cayleyEigenvalue
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
          have hDne : (stageDeg k : ℝ) ≠ 0 := ne_of_gt hD_pos
          field_simp [hDne]
        have hmul : (stageDeg k : ℝ) * ξ ≤ |(stageDeg k : ℝ) * (cayleyEigenvalue T S - μS)| := by
          rw [abs_mul, abs_of_pos hD_pos]
          exact mul_le_mul_of_nonneg_left hge (le_of_lt hD_pos)
        rw [hsum_id] at hmul
        rcases le_abs.mp hmul with hpos | hneg
        · have hdisj : ((stageDeg k : ℝ) * ξ ≤
              ∑ i : Fin (stageDeg k), (1 : ℝ) * (chi S (nearAntipode (T i)) - μS)) ∨
              ((stageDeg k : ℝ) * ξ ≤
              ∑ i : Fin (stageDeg k), (-1 : ℝ) * (chi S (nearAntipode (T i)) - μS)) :=
            Or.inl (by simpa using hpos)
          split_ifs
          exact le_refl 1
        · have hdisj : ((stageDeg k : ℝ) * ξ ≤
              ∑ i : Fin (stageDeg k), (1 : ℝ) * (chi S (nearAntipode (T i)) - μS)) ∨
              ((stageDeg k : ℝ) * ξ ≤
              ∑ i : Fin (stageDeg k), (-1 : ℝ) * (chi S (nearAntipode (T i)) - μS)) := by
            refine Or.inr ?_
            have hrew_neg : ∑ i : Fin (stageDeg k), (-1 : ℝ) * (chi S (nearAntipode (T i)) - μS) =
                -(∑ i : Fin (stageDeg k), (chi S (nearAntipode (T i)) - μS)) := by
              rw [← Finset.mul_sum]; ring
            linarith
          split_ifs
          exact le_refl 1
      · simp only [hge, ↓reduceIte]
        split_ifs <;> norm_num
    have hsplit := tupleEvent_or_le hk2
      (fun T => (stageDeg k : ℝ) * ξ ≤
        ∑ i : Fin (stageDeg k), (1 : ℝ) * (chi S (nearAntipode (T i)) - μS))
      (fun T => (stageDeg k : ℝ) * ξ ≤
        ∑ i : Fin (stageDeg k), (-1 : ℝ) * (chi S (nearAntipode (T i)) - μS))
    have h1 := hone_side 1 (by norm_num)
    have h2 := hone_side (-1) (by norm_num)
    linarith
  have hsum_bound : tupleEvent k (fun T =>
        ∃ S ∈ (Finset.univ : Finset (Finset (Fin (stageDim k)))),
          ξ ≤ |cayleyEigenvalue T S - (-(1 - 2 * stageTheta k)) ^ S.card|) ≤
      (2 : ℝ) ^ (stageDim k) * (2 * Real.exp (-((stageDeg k : ℝ) * ξ ^ 2 / 16))) := by
    calc tupleEvent k (fun T =>
            ∃ S ∈ (Finset.univ : Finset (Finset (Fin (stageDim k)))),
              ξ ≤ |cayleyEigenvalue T S - (-(1 - 2 * stageTheta k)) ^ S.card|)
        ≤ ∑ S : Finset (Fin (stageDim k)),
            tupleEvent k (fun T =>
              ξ ≤ |cayleyEigenvalue T S - (-(1 - 2 * stageTheta k)) ^ S.card|) := hunion
      _ ≤ ∑ _S : Finset (Fin (stageDim k)),
            2 * Real.exp (-((stageDeg k : ℝ) * ξ ^ 2 / 16)) :=
          Finset.sum_le_sum (fun S _ => hS_bound S)
      _ = (2 : ℝ) ^ (stageDim k) * (2 * Real.exp (-((stageDeg k : ℝ) * ξ ^ 2 / 16))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
              nsmul_eq_mul]
          push_cast; rfl
  have hnum : (2 : ℝ) ^ (stageDim k) * (2 * Real.exp (-((stageDeg k : ℝ) * ξ ^ 2 / 16))) < 1 / 8 := by
    have hDξ : (stageDeg k : ℝ) * ξ ^ 2 / 16 = (2 : ℝ) ^ (2 * k ^ 3 - 4) := by
      unfold stageDeg ξ stageAccuracy
      have hge4 : 4 ≤ 2 * k ^ 3 := by
        have : 17 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
        omega
      have hsplit_pow : 4 * k ^ 3 = (2 * k ^ 3 - 4) + (2 * k ^ 3 + 4) := by omega
      push_cast
      rw [hsplit_pow, pow_add, one_div_pow, one_div_pow, ← pow_mul, mul_comm (k ^ 3) 2]
      have h2pow : (2 : ℝ) ^ (2 * k ^ 3 + 4) = (2 : ℝ) ^ (2 * k ^ 3) * 16 := by
        rw [pow_add]; ring
      rw [h2pow]
      have hpos : (2 : ℝ) ^ (2 * k ^ 3) ≠ 0 := by positivity
      field_simp [hpos]
    rw [hDξ]
    have h2e : (2 : ℝ) ^ (stageDim k) ≤ Real.exp ((stageDim k : ℝ)) := two_pow_le_exp _
    have hexp_ge : (stageDim k : ℝ) + 4 ≤ (2 : ℝ) ^ (2 * k ^ 3 - 4) := by
      have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      have h2 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left h1 6
      have h3 : 6 * k ≤ 2 * k ^ 3 - 4 := by
        have hk2_ge : 17 * 17 ≤ k ^ 2 := by
          have : 17 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
          omega
        have hk3_ge : 10 * k ≤ k ^ 3 := by
          have : k ^ 3 = k * k ^ 2 := by ring
          rw [this]
          nlinarith
        omega
      have h4 : (2 ^ k) ^ 6 ≤ 2 ^ (2 * k ^ 3 - 4) := by
        rw [← pow_mul, mul_comm k 6]
        exact Nat.pow_le_pow_right (by omega) h3
      have h5 : k ^ 6 + 4 ≤ (k + 1) ^ 6 := by
        have : (k + 1) ^ 6 = k ^ 6 + 6 * k ^ 5 + 15 * k ^ 4 + 20 * k ^ 3 + 15 * k ^ 2 + 6 * k + 1 := by
          ring
        omega
      have hnat : stageDim k + 4 ≤ 2 ^ (2 * k ^ 3 - 4) := by
        unfold stageDim; omega
      exact_mod_cast hnat
    have hprod : (2 : ℝ) ^ (stageDim k) * (2 * Real.exp (-((2 : ℝ) ^ (2 * k ^ 3 - 4)))) ≤
        2 * Real.exp (-4 : ℝ) := by
      calc (2 : ℝ) ^ (stageDim k) * (2 * Real.exp (-((2 : ℝ) ^ (2 * k ^ 3 - 4))))
          = 2 * ((2 : ℝ) ^ (stageDim k) * Real.exp (-((2 : ℝ) ^ (2 * k ^ 3 - 4)))) := by ring
        _ ≤ 2 * (Real.exp (stageDim k : ℝ) * Real.exp (-((2 : ℝ) ^ (2 * k ^ 3 - 4)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul_of_nonneg_right h2e (le_of_lt (Real.exp_pos _))
        _ = 2 * Real.exp ((stageDim k : ℝ) - (2 : ℝ) ^ (2 * k ^ 3 - 4)) := by
            rw [← Real.exp_add, sub_eq_add_neg]
        _ ≤ 2 * Real.exp (-4 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Real.exp_le_exp.mpr (by linarith)
    have he4 : 2 * Real.exp (-4 : ℝ) < 1 / 8 := by
      rw [Real.exp_neg]
      have h24 : (16 : ℝ) < Real.exp 4 := by
        have hlt : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
          pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hlt
        norm_num at hlt
        exact hlt
      have hinv : (Real.exp 4)⁻¹ < (16 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h24
      linarith
    linarith
  linarith

private lemma exists_good_tuple {k : ℕ} (hk : 17 ≤ k) :
    ∃ T : Fin (stageDeg k) → BoolCube (stageDim k),
      (∀ i : Fin (stageDeg k), hammingWeight (T i) ≤ 4 * k ^ 4) ∧
      (∀ i j : Fin (stageDeg k), i ≠ j → T i ≠ T j) ∧
      (∀ i1 i2 i3 i4 : Fin (stageDeg k),
        i1 ≠ i2 → i1 ≠ i3 → i1 ≠ i4 → i2 ≠ i3 → i2 ≠ i4 → i3 ≠ i4 →
        bitXor (bitXor (T i1) (T i2)) (bitXor (T i3) (T i4)) ≠ zeroCube (stageDim k)) ∧
      (∀ S : Finset (Fin (stageDim k)),
        |cayleyEigenvalue T S - (-(1 - 2 * stageTheta k)) ^ S.card| < stageAccuracy k) := by
  have hk2 : 2 ≤ k := by omega
  let P1 : (Fin (stageDeg k) → BoolCube (stageDim k)) → Prop :=
    fun T => ∃ i : Fin (stageDeg k), 4 * k ^ 4 < hammingWeight (T i)
  let P2 : (Fin (stageDeg k) → BoolCube (stageDim k)) → Prop :=
    fun T => ∃ i j : Fin (stageDeg k), i ≠ j ∧ T i = T j
  let P3 : (Fin (stageDeg k) → BoolCube (stageDim k)) → Prop :=
    fun T => ∃ i1 i2 i3 i4 : Fin (stageDeg k),
      i1 ≠ i2 ∧ i1 ≠ i3 ∧ i1 ≠ i4 ∧ i2 ≠ i3 ∧ i2 ≠ i4 ∧ i3 ≠ i4 ∧
      bitXor (bitXor (T i1) (T i2)) (bitXor (T i3) (T i4)) = zeroCube (stageDim k)
  let P4 : (Fin (stageDeg k) → BoolCube (stageDim k)) → Prop :=
    fun T => ∃ S : Finset (Fin (stageDim k)),
      stageAccuracy k ≤ |cayleyEigenvalue T S - (-(1 - 2 * stageTheta k)) ^ S.card|
  have hlt1 : tupleEvent k (fun T => (P1 T ∨ P2 T) ∨ (P3 T ∨ P4 T)) < 1 := by
    have ha := tupleEvent_or_le hk2 (fun T => P1 T ∨ P2 T) (fun T => P3 T ∨ P4 T)
    have hb := tupleEvent_or_le hk2 P1 P2
    have hc := tupleEvent_or_le hk2 P3 P4
    linarith [badSize_lt hk, badColl_lt hk, badFour_lt hk, badSpec_lt hk]
  have hex : ∃ T : Fin (stageDeg k) → BoolCube (stageDim k),
      ¬ ((P1 T ∨ P2 T) ∨ (P3 T ∨ P4 T)) := by
    by_contra hall
    push Not at hall
    have h1 : tupleEvent k (fun T => (P1 T ∨ P2 T) ∨ (P3 T ∨ P4 T)) = 1 := by
      unfold tupleEvent tupleExpect
      refine (Finset.sum_congr rfl (fun T _ => ?_)).trans (tupleWeight_sum_one k)
      dsimp only
      split_ifs with h
      · exact mul_one _
      · exact False.elim (h (hall T))
    linarith
  rcases hex with ⟨T, hT⟩
  push Not at hT
  rcases hT with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro i; by_contra hgt; push Not at hgt; exact h1 ⟨i, hgt⟩
  · intro i j hij heq; exact h2 ⟨i, j, hij, heq⟩
  · intro i1 i2 i3 i4 h12 h13 h14 h23 h24 h34 heq
    exact h3 ⟨i1, i2, i3, i4, h12, h13, h14, h23, h24, h34, heq⟩
  · intro S; by_contra hge; push Not at hge; exact h4 ⟨S, hge⟩

/-! ### Deterministic Geometry, Independence Bound, and Cap Bounds -/

def cayleyGraph {m D : ℕ} (T : Fin D → BoolCube m)
    (hnonzero : ∀ i : Fin D, nearAntipode (T i) ≠ zeroCube m) : SimpleGraph (BoolCube m) where
  Adj u v := ∃ i : Fin D, bitXor u v = nearAntipode (T i)
  symm := ⟨fun u v ⟨i, hi⟩ => ⟨i, by rw [bitXor_comm, hi]⟩⟩
  loopless := ⟨fun u ⟨i, hi⟩ => by rw [bitXor_self] at hi; exact hnonzero i hi.symm⟩

private lemma cayleyGraph_triangleFree {k : ℕ} (hk : 17 ≤ k)
    (T : Fin (stageDeg k) → BoolCube (stageDim k))
    (hsize : ∀ i, hammingWeight (T i) ≤ 4 * k ^ 4)
    (hnonzero : ∀ i, nearAntipode (T i) ≠ zeroCube (stageDim k)) :
    ∀ u v w : BoolCube (stageDim k),
      ¬ ((cayleyGraph T hnonzero).Adj u v ∧
         (cayleyGraph T hnonzero).Adj v w ∧
         (cayleyGraph T hnonzero).Adj u w) := by
  rintro u v w ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨r, hr⟩⟩
  have hxor : bitXor (bitXor (nearAntipode (T i)) (nearAntipode (T j))) (nearAntipode (T r)) =
      zeroCube (stageDim k) := by
    rw [← hi, ← hj, ← hr]
    funext a; unfold bitXor zeroCube
    cases u a <;> cases v a <;> cases w a <;> rfl
  have hcover : ∀ a : Fin (stageDim k), T i a = true ∨ T j a = true ∨ T r a = true := by
    intro a
    have ha := congrFun hxor a
    unfold bitXor nearAntipode zeroCube at ha
    cases h1 : T i a <;> cases h2 : T j a <;> cases h3 : T r a <;> simp_all
  have hsub : (Finset.univ : Finset (Fin (stageDim k))) ⊆
      (Finset.univ.filter (fun a => T i a = true)) ∪
      (Finset.univ.filter (fun a => T j a = true)) ∪
      (Finset.univ.filter (fun a => T r a = true)) := by
    intro a _
    rcases hcover a with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h3⟩)
  have hcard : stageDim k ≤ hammingWeight (T i) + hammingWeight (T j) + hammingWeight (T r) := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le
      ((Finset.univ.filter (fun a => T i a = true)) ∪ (Finset.univ.filter (fun a => T j a = true)))
      (Finset.univ.filter (fun a => T r a = true))
    have h3 := Finset.card_union_le
      (Finset.univ.filter (fun a => T i a = true))
      (Finset.univ.filter (fun a => T j a = true))
    unfold hammingWeight
    omega
  have hdim_gt : 12 * k ^ 4 < stageDim k := by
    unfold stageDim
    have hk2 : 17 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    have hmul : 12 * k ^ 4 < k ^ 2 * k ^ 4 := by
      have hk4 : 0 < k ^ 4 := Nat.pow_pos (by omega)
      nlinarith
    have heq : k ^ 2 * k ^ 4 = k ^ 6 := by ring
    omega
  linarith [hsize i, hsize j, hsize r]

private lemma cayleyGraph_commonCenters_le {m D : ℕ} (T : Fin D → BoolCube m)
    (hnonzero : ∀ i, nearAntipode (T i) ≠ zeroCube m)
    (hinj : ∀ i j : Fin D, i ≠ j → T i ≠ T j)
    (hfour : ∀ i1 i2 i3 i4 : Fin D,
      i1 ≠ i2 → i1 ≠ i3 → i1 ≠ i4 → i2 ≠ i3 → i2 ≠ i4 → i3 ≠ i4 →
      bitXor (bitXor (T i1) (T i2)) (bitXor (T i3) (T i4)) ≠ zeroCube m) :
    ∀ w z : BoolCube m, w ≠ z →
      (Finset.univ.filter (fun b : BoolCube m =>
        (cayleyGraph T hnonzero).Adj b w ∧ (cayleyGraph T hnonzero).Adj b z)).card ≤ 2 := by
  intro w z hwz
  by_contra hgt
  push Not at hgt
  let C := Finset.univ.filter (fun b : BoolCube m =>
    (cayleyGraph T hnonzero).Adj b w ∧ (cayleyGraph T hnonzero).Adj b z)
  have hcard3 : 2 < C.card := hgt
  obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  have hcard_e1 : 1 < (C.erase b1).card := by rw [Finset.card_erase_of_mem hb1]; omega
  obtain ⟨b2, hb2⟩ := Finset.card_pos.mp (by omega : 0 < (C.erase b1).card)
  have hb21 : b2 ≠ b1 := (Finset.mem_erase.mp hb2).1
  have hb2C : b2 ∈ C := (Finset.mem_erase.mp hb2).2
  have hcard_e2 : 0 < ((C.erase b1).erase b2).card := by
    rw [Finset.card_erase_of_mem hb2]; omega
  obtain ⟨b3, hb3⟩ := Finset.card_pos.mp hcard_e2
  have hb32 : b3 ≠ b2 := (Finset.mem_erase.mp hb3).1
  have hb31 : b3 ≠ b1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3).2).1
  have hb3C : b3 ∈ C := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3).2).2
  rcases (Finset.mem_filter.mp hb1).2 with ⟨⟨i1, hi1⟩, ⟨j1, hj1⟩⟩
  rcases (Finset.mem_filter.mp hb2C).2 with ⟨⟨i2, hi2⟩, ⟨j2, hj2⟩⟩
  rcases (Finset.mem_filter.mp hb3C).2 with ⟨⟨i3, hi3⟩, ⟨j3, hj3⟩⟩
  have hpair_eq : ∀ (b : BoolCube m) (i j : Fin D),
      bitXor b w = nearAntipode (T i) → bitXor b z = nearAntipode (T j) →
      bitXor (T i) (T j) = bitXor w z ∧ i ≠ j := by
    intro b i j hi hj
    have h1 : bitXor (nearAntipode (T i)) (nearAntipode (T j)) = bitXor w z := by
      rw [← hi, ← hj]
      funext a; unfold bitXor; cases b a <;> cases w a <;> cases z a <;> rfl
    rw [bitXor_nearAntipode_nearAntipode] at h1
    refine ⟨h1, ?_⟩
    intro heq; subst heq
    rw [bitXor_self] at h1
    apply hwz
    have : bitXor w (bitXor w z) = bitXor w (zeroCube m) := by rw [← h1]
    rw [bitXor_cancel_left, bitXor_zero_right] at this
    exact this.symm
  have hp1 := hpair_eq b1 i1 j1 hi1 hj1
  have hp2 := hpair_eq b2 i2 j2 hi2 hj2
  have hp3 := hpair_eq b3 i3 j3 hi3 hj3
  have hne_i : ∀ (b b' : BoolCube m) (i i' : Fin D), b ≠ b' →
      bitXor b w = nearAntipode (T i) → bitXor b' w = nearAntipode (T i') → i ≠ i' := by
    intro b b' i i' hbb hi hi' heq
    subst heq
    apply hbb
    have h1 : bitXor (bitXor b w) w = bitXor (bitXor b' w) w := by rw [hi, hi']
    rw [bitXor_assoc, bitXor_self, bitXor_zero_right, bitXor_assoc, bitXor_self,
        bitXor_zero_right] at h1
    exact h1
  have hne_j : ∀ (b b' : BoolCube m) (j j' : Fin D), b ≠ b' →
      bitXor b z = nearAntipode (T j) → bitXor b' z = nearAntipode (T j') → j ≠ j' := by
    intro b b' j j' hbb hj hj' heq
    subst heq
    apply hbb
    have h1 : bitXor (bitXor b z) z = bitXor (bitXor b' z) z := by rw [hj, hj']
    rw [bitXor_assoc, bitXor_self, bitXor_zero_right, bitXor_assoc, bitXor_self,
        bitXor_zero_right] at h1
    exact h1
  have hcheck : ∀ (b' : BoolCube m) (i' j' : Fin D),
      b' ≠ b1 → bitXor b' w = nearAntipode (T i') → bitXor b' z = nearAntipode (T j') →
      bitXor (T i') (T j') = bitXor w z → i' ≠ j' →
      (i' = j1 ∧ j' = i1) ∨ False := by
    intro b' i' j' hbb hi' hj' hxp hij'
    by_cases h1 : i' = j1
    · left
      refine ⟨h1, ?_⟩
      subst h1
      have hTi : T j' = T i1 := by
        have h2 : bitXor (T i') (T j') = bitXor (T i1) (T i') := by rw [hxp, ← hp1.1]
        have h3 : bitXor (T i') (bitXor (T i') (T j')) = bitXor (T i') (bitXor (T i1) (T i')) := by
          rw [h2]
        rw [bitXor_cancel_left, bitXor_comm (T i1) (T i'), bitXor_cancel_left] at h3
        exact h3
      by_contra hne
      exact hinj j' i1 hne hTi
    · right
      have hi'_i1 : i' ≠ i1 := hne_i b' b1 i' i1 hbb hi' hi1
      have hj'_j1 : j' ≠ j1 := hne_j b' b1 j' j1 hbb hj' hj1
      have hj'_i1 : j' ≠ i1 := by
        intro heq
        have hTi : T i' = T j1 := by
          have h2 : bitXor (T i') (T i1) = bitXor (T i1) (T j1) := by rw [← heq, hxp, ← hp1.1, heq]
          have h3 : bitXor (T i1) (bitXor (T i') (T i1)) = bitXor (T i1) (bitXor (T i1) (T j1)) := by
            rw [h2]
          rw [bitXor_comm (T i') (T i1), bitXor_cancel_left, bitXor_cancel_left] at h3
          exact h3
        exact h1 (by by_contra hne; exact hinj i' j1 hne hTi)
      have hzero4 : bitXor (bitXor (T i1) (T j1)) (bitXor (T i') (T j')) = zeroCube m := by
        rw [hp1.1, hxp, bitXor_self]
      exact hfour i1 j1 i' j' hp1.2 hi'_i1.symm hj'_i1.symm (Ne.symm h1) hj'_j1.symm hij' hzero4
  rcases hcheck b2 i2 j2 hb21 hi2 hj2 hp2.1 hp2.2 with ⟨hi2_eq, _⟩ | hF
  · rcases hcheck b3 i3 j3 hb31 hi3 hj3 hp3.1 hp3.2 with ⟨hi3_eq, _⟩ | hF
    · exact hne_i b2 b3 i2 i3 hb32.symm hi2 hi3 (by rw [hi2_eq, hi3_eq])
    · exact hF
  · exact hF

private lemma cayleyGraph_indepNum_le {k : ℕ} (hk : 17 ≤ k)
    (T : Fin (stageDeg k) → BoolCube (stageDim k))
    (hnonzero : ∀ i, nearAntipode (T i) ≠ zeroCube (stageDim k))
    (hspec : ∀ S : Finset (Fin (stageDim k)),
      |cayleyEigenvalue T S - (-(1 - 2 * stageTheta k)) ^ S.card| < stageAccuracy k) :
    ((cayleyGraph T hnonzero).indepNum : ℝ) ≤
      (1 / 2 : ℝ) ^ k * (Fintype.card (BoolCube (stageDim k)) : ℝ) := by
  obtain ⟨I, hI⟩ := (cayleyGraph T hnonzero).exists_isNIndepSet_indepNum
  have hI_card : I.card = (cayleyGraph T hnonzero).indepNum := hI.2
  rw [← hI_card]
  have hcardB : (Fintype.card (BoolCube (stageDim k)) : ℝ) = (2 : ℝ) ^ (stageDim k) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  rw [hcardB]
  let f : BoolCube (stageDim k) → ℝ := fun x => if x ∈ I then 1 else 0
  let Af : BoolCube (stageDim k) → ℝ := fun x =>
    (1 / (stageDeg k : ℝ)) * ∑ i : Fin (stageDeg k), f (bitXor x (nearAntipode (T i)))
  have hzero_inner : cubeInner f Af = 0 := by
    unfold cubeInner cubeExpect
    have hpt : ∀ x : BoolCube (stageDim k), f x * Af x = 0 := by
      intro x
      by_cases hx : x ∈ I
      · have hAf0 : Af x = 0 := by
          unfold Af
          have hsum0 : ∑ i : Fin (stageDeg k), f (bitXor x (nearAntipode (T i))) = 0 := by
            refine Finset.sum_eq_zero (fun i _ => ?_)
            have hnotmem : bitXor x (nearAntipode (T i)) ∉ I := by
              intro hmem
              have hadj : (cayleyGraph T hnonzero).Adj x (bitXor x (nearAntipode (T i))) :=
                ⟨i, bitXor_cancel_left x _⟩
              have hne : x ≠ bitXor x (nearAntipode (T i)) := (cayleyGraph T hnonzero).ne_of_adj hadj
              exact hI.1 hx hmem hne hadj
            simp [f, hnotmem]
          rw [hsum0, mul_zero]
        rw [hAf0, mul_zero]
      · simp [f, hx]
    simp_rw [hpt, Finset.sum_const_zero, mul_zero]
  have hfc_Af : ∀ S : Finset (Fin (stageDim k)),
      fourierCoeff Af S = cayleyEigenvalue T S * fourierCoeff f S := by
    intro S
    unfold fourierCoeff cubeInner Af cayleyEigenvalue
    have h1 : ∀ x : BoolCube (stageDim k),
        (1 / (stageDeg k : ℝ)) * (∑ i : Fin (stageDeg k), f (bitXor x (nearAntipode (T i)))) *
          chi S x =
        ∑ i : Fin (stageDeg k),
          (1 / (stageDeg k : ℝ)) * (f (bitXor x (nearAntipode (T i))) * chi S x) := by
      intro x
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    simp_rw [h1]
    rw [cubeExpect_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [cubeExpect_const_mul]
    have hshift : cubeExpect (fun x => f (bitXor x (nearAntipode (T i))) * chi S x) =
        chi S (nearAntipode (T i)) * cubeExpect (fun x => f x * chi S x) := by
      let e : BoolCube (stageDim k) ≃ BoolCube (stageDim k) :=
        { toFun := fun x => bitXor x (nearAntipode (T i))
          invFun := fun x => bitXor x (nearAntipode (T i))
          left_inv := fun x => by dsimp; rw [bitXor_assoc, bitXor_self, bitXor_zero_right]
          right_inv := fun x => by dsimp; rw [bitXor_assoc, bitXor_self, bitXor_zero_right] }
      unfold cubeExpect
      have hsum : ∑ x : BoolCube (stageDim k), f (bitXor x (nearAntipode (T i))) * chi S x =
          ∑ y : BoolCube (stageDim k), f y * chi S (bitXor y (nearAntipode (T i))) := by
        refine Fintype.sum_equiv e _ _ (fun x => ?_)
        dsimp [e]
        rw [bitXor_assoc, bitXor_self, bitXor_zero_right]
      rw [hsum]
      simp_rw [chi_bitXor]
      have hpull : ∑ y : BoolCube (stageDim k), f y * (chi S y * chi S (nearAntipode (T i))) =
          chi S (nearAntipode (T i)) * ∑ y : BoolCube (stageDim k), f y * chi S y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => by ring)
      rw [hpull]; ring
    rw [hshift]; ring
  set ρ : ℝ := 1 - 2 * stageTheta k
  have hρ0 : 0 < ρ := by
    have hθ := stageTheta_bounds (by omega : 2 ≤ k)
    dsimp [ρ]; linarith [hθ.2]
  have hρ1 : ρ < 1 := by
    have hθ_pos : 0 < stageTheta k := by unfold stageTheta; positivity
    dsimp [ρ]; linarith
  let I' : Finset (BoolCube (stageDim k)) := I.image nearAntipode
  have hcard_eq : I.card = I'.card := by
    symm
    refine Finset.card_image_of_injective I (fun x y hxy => ?_)
    funext a
    have ha := congrFun hxy a
    unfold nearAntipode at ha
    cases hx : x a <;> cases hy : y a <;> simp_all
  have hmix := cube_set_mixing_same_mass hρ0 hρ1 hcard_eq
  have hflip_ind : (fun x : BoolCube (stageDim k) => if x ∈ I' then (1 : ℝ) else 0) =
      fun x => f (nearAntipode x) := by
    funext x
    have hmem : x ∈ I' ↔ nearAntipode x ∈ I := by
      dsimp [I']
      rw [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hinv : nearAntipode (nearAntipode y) = y := by
          funext a; unfold nearAntipode; simp
        rwa [hinv]
      · intro hx
        refine ⟨nearAntipode x, hx, ?_⟩
        funext a; unfold nearAntipode; simp
    simp [f, hmem]
  have hfc_flip : ∀ S : Finset (Fin (stageDim k)),
      fourierCoeff (fun x => f (nearAntipode x)) S = (-1 : ℝ) ^ S.card * fourierCoeff f S := by
    intro S
    unfold fourierCoeff cubeInner cubeExpect
    let e : BoolCube (stageDim k) ≃ BoolCube (stageDim k) :=
      { toFun := nearAntipode
        invFun := nearAntipode
        left_inv := fun x => by funext a; unfold nearAntipode; simp
        right_inv := fun x => by funext a; unfold nearAntipode; simp }
    have hsum : ∑ x : BoolCube (stageDim k), f (nearAntipode x) * chi S x =
        ∑ y : BoolCube (stageDim k), f y * chi S (nearAntipode y) := by
      refine Fintype.sum_equiv e _ _ (fun x => ?_)
      dsimp [e]
      have hinv : nearAntipode (nearAntipode x) = x := by funext a; unfold nearAntipode; simp
      rw [hinv]
    rw [hsum]
    simp_rw [chi_nearAntipode]
    have hpull : ∑ y : BoolCube (stageDim k), f y * ((-1 : ℝ) ^ S.card * chi S y) =
        (-1 : ℝ) ^ S.card * ∑ y : BoolCube (stageDim k), f y * chi S y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [hpull]; ring
  have hmix_fourier : cubeInner f (noiseOp ρ (fun x => if x ∈ I' then 1 else 0)) =
      ∑ S : Finset (Fin (stageDim k)), (-ρ) ^ S.card * (fourierCoeff f S) ^ 2 := by
    rw [hflip_ind, plancherel]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [fourierCoeff_noiseOp, hfc_flip]
    have hneg : (-ρ) ^ S.card = (-1 : ℝ) ^ S.card * ρ ^ S.card := by
      rw [← mul_pow]; congr 1; ring
    rw [hneg]; ring
  have hspec_upper : ∑ S : Finset (Fin (stageDim k)), (-ρ) ^ S.card * (fourierCoeff f S) ^ 2 ≤
      stageAccuracy k := by
    have h0 : ∑ S : Finset (Fin (stageDim k)), cayleyEigenvalue T S * (fourierCoeff f S) ^ 2 = 0 := by
      have hp := plancherel f Af
      rw [hzero_inner] at hp
      symm
      convert hp using 1
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [hfc_Af]; ring
    have hdiff : ∑ S : Finset (Fin (stageDim k)), (-ρ) ^ S.card * (fourierCoeff f S) ^ 2 ≤
        ∑ S : Finset (Fin (stageDim k)),
          (cayleyEigenvalue T S + stageAccuracy k) * (fourierCoeff f S) ^ 2 := by
      refine Finset.sum_le_sum (fun S _ => ?_)
      have hs := hspec S
      have hle : (-ρ) ^ S.card ≤ cayleyEigenvalue T S + stageAccuracy k := by
        linarith [(abs_lt.mp hs).1]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hsplit : ∑ S : Finset (Fin (stageDim k)),
        (cayleyEigenvalue T S + stageAccuracy k) * (fourierCoeff f S) ^ 2 =
        (∑ S, cayleyEigenvalue T S * (fourierCoeff f S) ^ 2) +
        stageAccuracy k * ∑ S, (fourierCoeff f S) ^ 2 := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpars : ∑ S : Finset (Fin (stageDim k)), (fourierCoeff f S) ^ 2 ≤ 1 := by
      rw [← parseval]
      calc cubeExpect (fun x => (f x) ^ 2)
          ≤ cubeExpect (fun _ : BoolCube (stageDim k) => (1 : ℝ)) :=
            cubeExpect_mono (fun x => by dsimp [f]; split_ifs <;> norm_num)
        _ = 1 := cubeExpect_const 1
    have hacc_nn : 0 ≤ stageAccuracy k := by unfold stageAccuracy; positivity
    linarith [mul_le_mul_of_nonneg_left hpars hacc_nn]
  have hpow_bound : ((I.card : ℝ) / (2 : ℝ) ^ (stageDim k)) ^ (k ^ 2) ≤
      ((1 / 2 : ℝ) ^ k) ^ (k ^ 2) := by
    have hexp : 2 / (1 - ρ) = ((k ^ 2 : ℕ) : ℝ) := by
      dsimp [ρ]; unfold stageTheta
      have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hkpos]
      ring
    rw [hmix_fourier] at hmix
    have h1 : ((I.card : ℝ) / (2 : ℝ) ^ (stageDim k)) ^ ((k ^ 2 : ℕ) : ℝ) ≤ stageAccuracy k := by
      rw [← hexp]; linarith
    rw [Real.rpow_natCast] at h1
    have h2 : stageAccuracy k = ((1 / 2 : ℝ) ^ k) ^ (k ^ 2) := by
      unfold stageAccuracy
      rw [← pow_mul]
      congr 1; ring
    linarith
  have hratio : (I.card : ℝ) / (2 : ℝ) ^ (stageDim k) ≤ (1 / 2 : ℝ) ^ k := by
    have hnn1 : 0 ≤ (I.card : ℝ) / (2 : ℝ) ^ (stageDim k) := by positivity
    have hnn2 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    have hne : k ^ 2 ≠ 0 := by positivity
    exact (pow_le_pow_iff_left₀ hnn1 hnn2 hne).mp hpow_bound
  exact (div_le_iff₀ (by positivity)).mp hratio

private lemma signSum_sq_expect (m : ℕ) :
    cubeExpect (fun x : BoolCube m => (signSum x) ^ 2) = (m : ℝ) := by
  have h1 : ∀ x : BoolCube m,
      (signSum x) ^ 2 = ∑ a : Fin m, ∑ b : Fin m, boolSign (x a) * boolSign (x b) := by
    intro x; unfold signSum; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => Finset.mul_sum _ _ _)
  simp_rw [h1]
  rw [cubeExpect_sum]
  have hterm : ∀ a : Fin m,
      cubeExpect (fun x : BoolCube m => ∑ b : Fin m, boolSign (x a) * boolSign (x b)) = 1 := by
    intro a
    rw [cubeExpect_sum]
    have hb : ∀ b : Fin m, cubeExpect (fun x : BoolCube m => boolSign (x a) * boolSign (x b)) =
        if a = b then 1 else 0 := by
      intro b
      have hchi : (fun x : BoolCube m => boolSign (x a) * boolSign (x b)) =
          fun x => chi {a} x * chi {b} x := by
        funext x; simp [chi]
      rw [hchi]
      have ho := chi_orthonormal ({a} : Finset (Fin m)) {b}
      unfold cubeInner at ho
      simpa using ho
    simp_rw [hb]
    simp
  simp_rw [hterm]
  simp

private lemma signSum_fourth_expect_le (m : ℕ) :
    cubeExpect (fun x : BoolCube m => (signSum x) ^ 4) ≤ 3 * (m : ℝ) ^ 2 := by
  have h1 : ∀ x : BoolCube m,
      (signSum x) ^ 4 =
        ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
          boolSign (x a) * boolSign (x b) * boolSign (x c) * boolSign (x d) := by
    intro x
    have h4 : (signSum x) ^ 4 = ((signSum x) ^ 2) * ((signSum x) ^ 2) := by ring
    have h2 : (signSum x) ^ 2 = ∑ a : Fin m, ∑ b : Fin m, boolSign (x a) * boolSign (x b) := by
      unfold signSum; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => Finset.mul_sum _ _ _)
    rw [h4, h2, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => by ring)
  simp_rw [h1]
  rw [cubeExpect_sum]
  have hterm : ∀ a b c d : Fin m,
      cubeExpect (fun x : BoolCube m =>
        boolSign (x a) * boolSign (x b) * boolSign (x c) * boolSign (x d)) ≤
      (if a = b ∧ c = d then (1 : ℝ) else 0) +
      (if a = c ∧ b = d then (1 : ℝ) else 0) +
      (if a = d ∧ b = c then (1 : ℝ) else 0) := by
    intro a b c d
    have hchi : (fun x : BoolCube m =>
        boolSign (x a) * boolSign (x b) * boolSign (x c) * boolSign (x d)) =
        chi (symmDiff (symmDiff {a} {b}) (symmDiff {c} {d})) := by
      funext x
      rw [← chi_mul_chi, ← chi_mul_chi, ← chi_mul_chi]
      simp [chi]; ring
    rw [hchi, cubeExpect_chi]
    by_cases hemp : symmDiff (symmDiff ({a} : Finset (Fin m)) {b}) (symmDiff {c} {d}) = ∅
    · simp only [hemp, ↓reduceIte]
      have heq_sd : symmDiff ({a} : Finset (Fin m)) {b} = symmDiff {c} {d} :=
        symmDiff_eq_bot.mp hemp
      by_cases hab : a = b
      · subst hab
        simp only [symmDiff_self, Finset.bot_eq_empty] at heq_sd
        have hcd : c = d := by
          have := symmDiff_eq_bot.mp heq_sd.symm
          exact Finset.singleton_injective this
        subst hcd
        have h2 : (0 : ℝ) ≤ if a = c then 1 else 0 := by split_ifs <;> norm_num
        simp only [and_self, ↓reduceIte]
        linarith
      · have ha_mem : a ∈ symmDiff ({a} : Finset (Fin m)) {b} := by
          rw [Finset.mem_symmDiff]; left; simp [hab]
        rw [heq_sd, Finset.mem_symmDiff] at ha_mem
        have hb_mem : b ∈ symmDiff ({a} : Finset (Fin m)) {b} := by
          rw [Finset.mem_symmDiff]; right; simp [Ne.symm hab]
        rw [heq_sd, Finset.mem_symmDiff] at hb_mem
        rcases ha_mem with ⟨hac, _⟩ | ⟨had, _⟩
        · have hac' : a = c := Finset.mem_singleton.mp hac
          rcases hb_mem with ⟨hbc, _⟩ | ⟨hbd, _⟩
          · have hbc' : b = c := Finset.mem_singleton.mp hbc
            exact False.elim (hab (by rw [hac', hbc']))
          · have hbd' : b = d := Finset.mem_singleton.mp hbd
            subst hac'; subst hbd'
            have h1 : (0 : ℝ) ≤ if a = b then 1 else 0 := by simp [hab]
            have h2 : (0 : ℝ) ≤ if a = b ∧ b = a then 1 else 0 := by simp [hab]
            simp only [and_self, ↓reduceIte]
            linarith
        · have had' : a = d := Finset.mem_singleton.mp had
          rcases hb_mem with ⟨hbc, _⟩ | ⟨hbd, _⟩
          · have hbc' : b = c := Finset.mem_singleton.mp hbc
            subst had'; subst hbc'
            have h1 : (0 : ℝ) ≤ if a = b ∧ b = a then 1 else 0 := by split_ifs <;> norm_num
            simp only [and_self, ↓reduceIte]
            linarith
          · have hbd' : b = d := Finset.mem_singleton.mp hbd
            exact False.elim (hab (by rw [had', hbd']))
    · simp only [hemp, ↓reduceIte]
      have h1 : (0 : ℝ) ≤ if a = b ∧ c = d then 1 else 0 := by split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ if a = c ∧ b = d then 1 else 0 := by split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ if a = d ∧ b = c then 1 else 0 := by split_ifs <;> norm_num
      linarith
  have hsum4 : ∑ a : Fin m, cubeExpect (fun x : BoolCube m =>
        ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
          boolSign (x a) * boolSign (x b) * boolSign (x c) * boolSign (x d)) ≤
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        ((if a = b ∧ c = d then (1 : ℝ) else 0) +
         (if a = c ∧ b = d then (1 : ℝ) else 0) +
         (if a = d ∧ b = c then (1 : ℝ) else 0)) := by
    refine Finset.sum_le_sum (fun a _ => ?_)
    rw [cubeExpect_sum]
    refine Finset.sum_le_sum (fun b _ => ?_)
    rw [cubeExpect_sum]
    refine Finset.sum_le_sum (fun c _ => ?_)
    rw [cubeExpect_sum]
    exact Finset.sum_le_sum (fun d _ => hterm a b c d)
  have heval : (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        ((if a = b ∧ c = d then (1 : ℝ) else 0) +
         (if a = c ∧ b = d then (1 : ℝ) else 0) +
         (if a = d ∧ b = c then (1 : ℝ) else 0))) = 3 * (m : ℝ) ^ 2 := by
    simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        if a = b ∧ c = d then (1 : ℝ) else 0) = (m : ℝ) ^ 2 := by
      have : ∀ a b : Fin m, (∑ c : Fin m, ∑ d : Fin m, if a = b ∧ c = d then (1 : ℝ) else 0) =
          if a = b then (m : ℝ) else 0 := by
        intro a b
        by_cases hab : a = b
        · simp [hab]
        · simp [hab]
      simp_rw [this]
      simp [sq]
    have h2 : (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        if a = c ∧ b = d then (1 : ℝ) else 0) = (m : ℝ) ^ 2 := by
      have : ∀ a b : Fin m, (∑ c : Fin m, ∑ d : Fin m, if a = c ∧ b = d then (1 : ℝ) else 0) = 1 := by
        intro a b
        have hinner : ∀ c : Fin m, (∑ d : Fin m, if a = c ∧ b = d then (1 : ℝ) else 0) =
            if a = c then 1 else 0 := by
          intro c; by_cases hac : a = c <;> simp [hac]
        simp_rw [hinner]
        simp
      simp_rw [this]
      simp [sq]
    have h3 : (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        if a = d ∧ b = c then (1 : ℝ) else 0) = (m : ℝ) ^ 2 := by
      have : ∀ a b : Fin m, (∑ c : Fin m, ∑ d : Fin m, if a = d ∧ b = c then (1 : ℝ) else 0) = 1 := by
        intro a b
        have hinner : ∀ c : Fin m, (∑ d : Fin m, if a = d ∧ b = c then (1 : ℝ) else 0) =
            if b = c then 1 else 0 := by
          intro c; by_cases hbc : b = c <;> simp [hbc]
        simp_rw [hinner]
        simp
      simp_rw [this]
      simp [sq]
    rw [h1, h2, h3]; ring
  linarith

private lemma cap_mass_lower {m : ℕ} (hm : 0 < m) (b : BoolCube m) :
    ((Finset.univ.filter (fun a : BoolCube m => cubeCap a b)).card : ℝ) /
      (Fintype.card (BoolCube m) : ℝ) ≥ 3 / 32 := by
  have hcardB : (Fintype.card (BoolCube m) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  rw [hcardB]
  have hshift : ((Finset.univ.filter (fun a : BoolCube m => cubeCap a b)).card : ℝ) / (2 : ℝ) ^ m =
      cubeExpect (fun x : BoolCube m => if Real.sqrt (m : ℝ) / 2 ≤ signSum x then 1 else 0) := by
    unfold cubeExpect
    rw [div_eq_inv_mul, ← inv_pow]
    congr 1
    rw [← Finset.sum_boole]
    let e : BoolCube m ≃ BoolCube m :=
      { toFun := fun a => bitXor a b
        invFun := fun x => bitXor x b
        left_inv := fun a => by dsimp; rw [bitXor_assoc, bitXor_self, bitXor_zero_right]
        right_inv := fun x => by dsimp; rw [bitXor_assoc, bitXor_self, bitXor_zero_right] }
    exact Fintype.sum_equiv e _ _ (fun a => by rfl)
  rw [hshift]
  -- Symmetry: Pr[S ≥ √m/2] = Pr[S ≤ -√m/2]
  have hsym : cubeExpect (fun x : BoolCube m => if Real.sqrt (m : ℝ) / 2 ≤ signSum x then 1 else 0) =
      cubeExpect (fun x : BoolCube m => if signSum x ≤ -(Real.sqrt (m : ℝ) / 2) then 1 else 0) := by
    unfold cubeExpect
    congr 1
    let e : BoolCube m ≃ BoolCube m :=
      { toFun := nearAntipode
        invFun := nearAntipode
        left_inv := fun x => by funext a; unfold nearAntipode; simp
        right_inv := fun x => by funext a; unfold nearAntipode; simp }
    refine Fintype.sum_equiv e _ _ (fun x => ?_)
    have hneg : signSum (nearAntipode x) = -signSum x := by
      unfold signSum nearAntipode
      simp_rw [boolSign_not, Finset.sum_neg_distrib]
    have hiff : Real.sqrt (m : ℝ) / 2 ≤ signSum x ↔ signSum (e x) ≤ -(Real.sqrt (m : ℝ) / 2) := by
      dsimp [e]; rw [hneg]; constructor <;> intro h <;> linarith
    exact if_congr hiff rfl rfl
  let P : BoolCube m → Prop := fun x => (m : ℝ) / 4 ≤ (signSum x) ^ 2
  have h2cap : cubeExpect (fun x : BoolCube m => if P x then 1 else 0) ≤
      2 * cubeExpect (fun x : BoolCube m => if Real.sqrt (m : ℝ) / 2 ≤ signSum x then 1 else 0) := by
    have h2eq : 2 * cubeExpect (fun x : BoolCube m => if Real.sqrt (m : ℝ) / 2 ≤ signSum x then 1 else 0) =
        cubeExpect (fun x : BoolCube m =>
          (if Real.sqrt (m : ℝ) / 2 ≤ signSum x then 1 else 0) +
          (if signSum x ≤ -(Real.sqrt (m : ℝ) / 2) then 1 else 0)) := by
      rw [cubeExpect_add, ← hsym]; ring
    rw [h2eq]
    refine cubeExpect_mono (fun x => ?_)
    by_cases hPx : P x
    · simp only [hPx, ↓reduceIte]
      have hsq : (Real.sqrt (m : ℝ) / 2) ^ 2 ≤ (signSum x) ^ 2 := by
        have hmsq : (Real.sqrt (m : ℝ) / 2) ^ 2 = (m : ℝ) / 4 := by
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; norm_num
        dsimp [P] at hPx; linarith
      have habs : Real.sqrt (m : ℝ) / 2 ≤ |signSum x| := by
        have hnn : 0 ≤ Real.sqrt (m : ℝ) / 2 := by positivity
        rw [← sq_abs (signSum x)] at hsq
        nlinarith [abs_nonneg (signSum x)]
      rcases le_abs.mp habs with hpos | hneg
      · have h2 : (0 : ℝ) ≤ if signSum x ≤ -(Real.sqrt (m : ℝ) / 2) then 1 else 0 := by
          split_ifs <;> norm_num
        simp only [hpos, ↓reduceIte]; linarith
      · have hneg' : signSum x ≤ -(Real.sqrt (m : ℝ) / 2) := by linarith
        have h1 : (0 : ℝ) ≤ if Real.sqrt (m : ℝ) / 2 ≤ signSum x then 1 else 0 := by
          split_ifs <;> norm_num
        simp only [hneg', ↓reduceIte]; linarith
    · simp only [hPx, ↓reduceIte]
      have h1 : (0 : ℝ) ≤ if Real.sqrt (m : ℝ) / 2 ≤ signSum x then 1 else 0 := by
        split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ if signSum x ≤ -(Real.sqrt (m : ℝ) / 2) then 1 else 0 := by
        split_ifs <;> norm_num
      linarith
  -- Paley-Zygmund: Pr[P] ≥ 3/16
  have hPZ : (3 / 16 : ℝ) ≤ cubeExpect (fun x => if P x then 1 else 0) := by
    have htrunc : ∀ x : BoolCube m,
        (signSum x) ^ 2 ≤ (m : ℝ) / 4 + (if P x then (1 : ℝ) else 0) * (signSum x) ^ 2 := by
      intro x
      by_cases hPx : P x
      · simp only [hPx, ↓reduceIte, one_mul]; linarith [Nat.cast_nonneg (α := ℝ) m]
      · simp only [hPx, ↓reduceIte, zero_mul, add_zero]
        dsimp [P] at hPx; linarith
    have hE := cubeExpect_mono htrunc
    rw [signSum_sq_expect m, cubeExpect_add, cubeExpect_const] at hE
    have hlow : (3 / 4 : ℝ) * (m : ℝ) ≤
        cubeExpect (fun x => (if P x then (1 : ℝ) else 0) * (signSum x) ^ 2) := by linarith
    have hcs := cubeExpect_cauchy_schwarz
      (fun x : BoolCube m => if P x then (1 : ℝ) else 0)
      (fun x : BoolCube m => (signSum x) ^ 2)
    have h1sq : ∀ x : BoolCube m, ((if P x then (1 : ℝ) else 0)) ^ 2 = if P x then 1 else 0 := by
      intro x; split_ifs <;> norm_num
    have h4sq : ∀ x : BoolCube m, ((signSum x) ^ 2) ^ 2 = (signSum x) ^ 4 := fun x => by ring
    simp_rw [h1sq, h4sq] at hcs
    have hfourth := signSum_fourth_expect_le m
    have hP_nn : 0 ≤ cubeExpect (fun x => if P x then (1 : ℝ) else 0) :=
      cubeExpect_nonneg (fun x => by split_ifs <;> norm_num)
    have hsq_low : ((3 / 4 : ℝ) * (m : ℝ)) ^ 2 ≤
        cubeExpect (fun x => if P x then (1 : ℝ) else 0) * (3 * (m : ℝ) ^ 2) := by
      calc ((3 / 4 : ℝ) * (m : ℝ)) ^ 2
          ≤ (cubeExpect (fun x => (if P x then (1 : ℝ) else 0) * (signSum x) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlow 2
        _ ≤ cubeExpect (fun x => if P x then (1 : ℝ) else 0) *
            cubeExpect (fun x => (signSum x) ^ 4) := hcs
        _ ≤ cubeExpect (fun x => if P x then (1 : ℝ) else 0) * (3 * (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hfourth hP_nn
    have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    nlinarith
  linarith

private lemma star_cap_overlap_le {k : ℕ} (hk : 17 ≤ k)
    (T : Fin (stageDeg k) → BoolCube (stageDim k))
    (hsize : ∀ i, hammingWeight (T i) ≤ 4 * k ^ 4)
    (hnonzero : ∀ i, nearAntipode (T i) ≠ zeroCube (stageDim k))
    (b w : BoolCube (stageDim k)) (hadj : (cayleyGraph T hnonzero).Adj b w) :
    ((Finset.univ.filter (fun a : BoolCube (stageDim k) => cubeCap a b ∧ cubeCap a w)).card : ℝ) /
      (Fintype.card (BoolCube (stageDim k)) : ℝ) ≤ 16 / (k : ℝ) ^ 2 := by
  rcases hadj with ⟨i, hi⟩
  have hcardB : (Fintype.card (BoolCube (stageDim k)) : ℝ) = (2 : ℝ) ^ (stageDim k) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  rw [hcardB]
  let S : Finset (Fin (stageDim k)) := Finset.univ.filter (fun a => T i a = true)
  have hshift : ((Finset.univ.filter (fun a : BoolCube (stageDim k) =>
        cubeCap a b ∧ cubeCap a w)).card : ℝ) / (2 : ℝ) ^ (stageDim k) =
      cubeExpect (fun x : BoolCube (stageDim k) =>
        if Real.sqrt (stageDim k : ℝ) / 2 ≤ signSum x ∧
           Real.sqrt (stageDim k : ℝ) / 2 ≤ signSum (bitXor x (nearAntipode (T i)))
        then 1 else 0) := by
    unfold cubeExpect
    rw [div_eq_inv_mul, ← inv_pow]
    congr 1
    rw [← Finset.sum_boole]
    let e : BoolCube (stageDim k) ≃ BoolCube (stageDim k) :=
      { toFun := fun a => bitXor a b
        invFun := fun x => bitXor x b
        left_inv := fun a => by dsimp; rw [bitXor_assoc, bitXor_self, bitXor_zero_right]
        right_inv := fun x => by dsimp; rw [bitXor_assoc, bitXor_self, bitXor_zero_right] }
    refine Fintype.sum_equiv e _ _ (fun a => ?_)
    have hbw : bitXor (bitXor a b) (nearAntipode (T i)) = bitXor a w := by
      rw [← hi, bitXor_assoc, bitXor_cancel_left]
    have hiff : (cubeCap a b ∧ cubeCap a w) ↔
        (Real.sqrt (stageDim k : ℝ) / 2 ≤ signSum (e a) ∧
         Real.sqrt (stageDim k : ℝ) / 2 ≤ signSum (bitXor (e a) (nearAntipode (T i)))) := by
      dsimp [e, cubeCap]; rw [hbw]
    exact if_congr hiff rfl rfl
  rw [hshift]
  have hsum_pair : ∀ x : BoolCube (stageDim k),
      signSum x + signSum (bitXor x (nearAntipode (T i))) =
      2 * ∑ a ∈ S, boolSign (x a) := by
    intro x
    unfold signSum bitXor nearAntipode
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    cases T i a <;> cases x a <;> norm_num [boolSign]
  have hm_pos : (0 : ℝ) < (stageDim k : ℝ) := by unfold stageDim; positivity
  have hpt : ∀ x : BoolCube (stageDim k),
      (if Real.sqrt (stageDim k : ℝ) / 2 ≤ signSum x ∧
          Real.sqrt (stageDim k : ℝ) / 2 ≤ signSum (bitXor x (nearAntipode (T i)))
       then (1 : ℝ) else 0) ≤
      (4 / (stageDim k : ℝ)) * (∑ a ∈ S, boolSign (x a)) ^ 2 := by
    intro x
    by_cases hcond : Real.sqrt (stageDim k : ℝ) / 2 ≤ signSum x ∧
        Real.sqrt (stageDim k : ℝ) / 2 ≤ signSum (bitXor x (nearAntipode (T i)))
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hcond))]
      have hge : Real.sqrt (stageDim k : ℝ) / 2 ≤ ∑ a ∈ S, boolSign (x a) := by
        linarith [hsum_pair x, hcond.1, hcond.2]
      have hsq : (stageDim k : ℝ) / 4 ≤ (∑ a ∈ S, boolSign (x a)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hge 2
        rw [div_pow, Real.sq_sqrt (le_of_lt hm_pos)] at h1
        linarith
      rw [div_mul_eq_mul_div, one_le_div hm_pos]
      linarith
    · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hcond hp))]
      positivity
  have hE_part : cubeExpect (fun x : BoolCube (stageDim k) => (∑ a ∈ S, boolSign (x a)) ^ 2) =
      (S.card : ℝ) := by
    have h1 : ∀ x : BoolCube (stageDim k),
        (∑ a ∈ S, boolSign (x a)) ^ 2 = ∑ a ∈ S, ∑ c ∈ S, boolSign (x a) * boolSign (x c) := by
      intro x; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => Finset.mul_sum _ _ _)
    simp_rw [h1]
    rw [cubeExpect_sum]
    have hterm : ∀ a ∈ S,
        cubeExpect (fun x : BoolCube (stageDim k) => ∑ c ∈ S, boolSign (x a) * boolSign (x c)) = 1 := by
      intro a ha
      rw [cubeExpect_sum]
      have hc : ∀ c ∈ S,
          cubeExpect (fun x : BoolCube (stageDim k) => boolSign (x a) * boolSign (x c)) =
          if a = c then 1 else 0 := by
        intro c _
        have hchi : (fun x : BoolCube (stageDim k) => boolSign (x a) * boolSign (x c)) =
            fun x => chi {a} x * chi {c} x := by funext x; simp [chi]
        rw [hchi]
        have ho := chi_orthonormal ({a} : Finset (Fin (stageDim k))) {c}
        unfold cubeInner at ho
        simpa using ho
      rw [Finset.sum_congr rfl hc]
      simp [ha]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hle1 : cubeExpect (fun x : BoolCube (stageDim k) =>
        if Real.sqrt (stageDim k : ℝ) / 2 ≤ signSum x ∧
           Real.sqrt (stageDim k : ℝ) / 2 ≤ signSum (bitXor x (nearAntipode (T i)))
        then 1 else 0) ≤
      (4 / (stageDim k : ℝ)) * (S.card : ℝ) := by
    calc cubeExpect (fun x =>
            if Real.sqrt (stageDim k : ℝ) / 2 ≤ signSum x ∧
               Real.sqrt (stageDim k : ℝ) / 2 ≤ signSum (bitXor x (nearAntipode (T i)))
            then 1 else 0)
        ≤ cubeExpect (fun x => (4 / (stageDim k : ℝ)) * (∑ a ∈ S, boolSign (x a)) ^ 2) :=
          cubeExpect_mono hpt
      _ = (4 / (stageDim k : ℝ)) * (S.card : ℝ) := by
          rw [cubeExpect_const_mul, hE_part]
  have hScard : (S.card : ℝ) ≤ 4 * (k : ℝ) ^ 4 := by
    have := hsize i
    unfold hammingWeight at this
    exact_mod_cast this
  have hnum : (4 / (stageDim k : ℝ)) * (4 * (k : ℝ) ^ 4) = 16 / (k : ℝ) ^ 2 := by
    unfold stageDim
    have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hkpos]
    ring
  calc cubeExpect (fun x =>
          if Real.sqrt (stageDim k : ℝ) / 2 ≤ signSum x ∧
             Real.sqrt (stageDim k : ℝ) / 2 ≤ signSum (bitXor x (nearAntipode (T i)))
          then 1 else 0)
      ≤ (4 / (stageDim k : ℝ)) * (S.card : ℝ) := hle1
    _ ≤ (4 / (stageDim k : ℝ)) * (4 * (k : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hScard (by positivity)
    _ = 16 / (k : ℝ) ^ 2 := hnum

/-! ### Main Stage Existence Theorem (`exists_stage_proved`) -/

theorem exists_stage_proved : ExistsStageProp := by
  intro η₀ r₀ hη₀ hr₀
  obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one hr₀ (by norm_num : (1 / 2 : ℝ) < 1)
  set k : ℕ := max 17 (max k1 (Nat.ceil (Real.sqrt (16 / η₀)) + 1))
  have hk17 : 17 ≤ k := le_max_left _ _
  have hkk1 : k1 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hkη : Real.sqrt (16 / η₀) < (k : ℝ) := by
    have h1 : Nat.ceil (Real.sqrt (16 / η₀)) + 1 ≤ k :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : Real.sqrt (16 / η₀) ≤ (Nat.ceil (Real.sqrt (16 / η₀)) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (Real.sqrt (16 / η₀)) : ℝ)) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
    linarith
  obtain ⟨T, hsize, hinj, hfour, hspec⟩ := exists_good_tuple hk17
  have hnonzero : ∀ i : Fin (stageDeg k), nearAntipode (T i) ≠ zeroCube (stageDim k) := by
    intro i heq
    have hall : ∀ a : Fin (stageDim k), T i a = true := by
      intro a
      have ha := congrFun heq a
      unfold nearAntipode zeroCube at ha
      cases ht : T i a <;> simp_all
    have hwt : hammingWeight (T i) = stageDim k := by
      unfold hammingWeight
      have : Finset.univ.filter (fun a : Fin (stageDim k) => T i a = true) = Finset.univ := by
        ext a; simp [hall a]
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hle := hsize i
    rw [hwt] at hle
    unfold stageDim at hle
    have hk2 : 17 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk17 2
    have hgt : 4 * k ^ 4 < k ^ 6 := by
      have : k ^ 6 = k ^ 2 * k ^ 4 := by ring
      rw [this]
      have hk4 : 0 < k ^ 4 := Nat.pow_pos (by omega)
      nlinarith
    omega
  refine ⟨{
    B := BoolCube (stageDim k)
    instFintype := inferInstance
    instNonempty := inferInstance
    HB := cayleyGraph T hnonzero
    triangleFree := cayleyGraph_triangleFree hk17 T hsize hnonzero
    commonCenters_le := cayleyGraph_commonCenters_le T hnonzero hinj hfour
    cap := cubeCap
    cap_mass := cap_mass_lower (by unfold stageDim; positivity)
    star_mass_bound := 16 / (k : ℝ) ^ 2
    star_mass_nonneg := by positivity
    star_mass := star_cap_overlap_le hk17 T hsize hnonzero
    indep_ratio := (1 / 2 : ℝ) ^ k
    indep_ratio_nonneg := by positivity
    indep_le := cayleyGraph_indepNum_le hk17 T hnonzero hspec
  }, ?_, ?_, ?_⟩
  · -- 1 / |B| ≤ η₀
    have hcardB : (Fintype.card (BoolCube (stageDim k)) : ℝ) = (2 : ℝ) ^ (stageDim k) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
    change 1 / (Fintype.card (BoolCube (stageDim k)) : ℝ) ≤ η₀
    rw [hcardB]
    have hk2 : 16 / η₀ < (k : ℝ) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hkη (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hstar : 16 / (k : ℝ) ^ 2 ≤ η₀ := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hη₀).mp hk2
      linarith
    have hpow_ge : (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (stageDim k) := by
      have h1 : k ^ 2 ≤ stageDim k := by
        unfold stageDim
        have : k ^ 6 = k ^ 2 * k ^ 4 := by ring
        rw [this]
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      have h2 : stageDim k ≤ 2 ^ (stageDim k) := le_of_lt Nat.lt_two_pow_self
      exact_mod_cast le_trans h1 h2
    have h1 : 1 / (2 : ℝ) ^ (stageDim k) ≤ 1 / (k : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hpow_ge
    have h2 : 1 / (k : ℝ) ^ 2 ≤ 16 / (k : ℝ) ^ 2 := by
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  · -- 16 / k^2 ≤ η₀
    change 16 / (k : ℝ) ^ 2 ≤ η₀
    have hk2 : 16 / η₀ < (k : ℝ) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hkη (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hη₀).mp hk2
    linarith
  · -- (1/2)^k ≤ r₀
    change (1 / 2 : ℝ) ^ k ≤ r₀
    have h1 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hkk1
    linarith

end PartA

namespace PartB

/-! ## Module 4: Masked Compatibility -/

abbrev StageProfile (S : StageData) := S.B × (S.B → Bool)

def maskedCross (S : StageData) (q : StageProfile S) (b : S.B) : Prop :=
  S.cap q.1 b ∧ q.2 b = true

def fiveCellPattern (S : StageData) (q₁ q₂ : StageProfile S) : Prop :=
  ∃ b w z : S.B,
    S.HB.Adj b w ∧ S.HB.Adj b z ∧ w ≠ z ∧
    maskedCross S q₁ w ∧ maskedCross S q₁ z ∧
    maskedCross S q₂ b ∧ maskedCross S q₂ w ∧ maskedCross S q₂ z

def maskedCompatibilityGraph (S : StageData) : SimpleGraph (StageProfile S) where
  Adj q₁ q₂ := q₁ ≠ q₂ ∧ ¬ fiveCellPattern S q₁ q₂ ∧ ¬ fiveCellPattern S q₂ q₁
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma maskedCompatibility_excludes (S : StageData) {q₁ q₂ : StageProfile S}
    (h : (maskedCompatibilityGraph S).Adj q₁ q₂) :
    ¬ fiveCellPattern S q₁ q₂ ∧ ¬ fiveCellPattern S q₂ q₁ :=
  ⟨h.2.1, h.2.2⟩

def maskUpwardClosure (S : StageData) (F : StageProfile S → Prop) :
    StageProfile S → Prop :=
  fun q => ∃ γ' : S.B → Bool, γ' ≤ q.2 ∧ F (q.1, γ')

def profileFraction (S : StageData) (U : StageProfile S → Prop) (γ : S.B → Bool) : ℝ :=
  letI := S.instFintype
  ((Finset.univ.filter (fun a : S.B => U (a, γ))).card : ℝ) / (Fintype.card S.B : ℝ)

def maskedProfileMass (S : StageData) (F : StageProfile S → Prop) : ℝ :=
  letI := S.instFintype
  letI := S.instNonempty
  (FiniteProb.prod (FiniteProb.uniform S.B)
    (biasMaskLaw (1 / 4) (by norm_num) (by norm_num))).event F

def maskedCrossDensity (S : StageData) : ℝ :=
  letI := S.instFintype
  letI := S.instNonempty
  (FiniteProb.prod
    (FiniteProb.prod (FiniteProb.uniform S.B)
      (biasMaskLaw (1 / 4) (by norm_num) (by norm_num)))
    (FiniteProb.uniform S.B)).event (fun p => maskedCross S p.1 p.2)

def profileMult (S : StageData) (q : StageProfile S) : ℕ :=
  letI := S.instFintype
  3 ^ (Finset.univ.filter (fun b : S.B => q.2 b = false)).card

def profileTotalWeight (S : StageData) : ℕ :=
  letI := S.instFintype
  Fintype.card S.B * 4 ^ Fintype.card S.B

lemma profileMult_pos (S : StageData) (q : StageProfile S) : 0 < profileMult S q := by
  unfold profileMult
  positivity

lemma profileTotalWeight_pos (S : StageData) : 0 < profileTotalWeight S := by
  let _ := S.instFintype
  let _ := S.instNonempty
  unfold profileTotalWeight
  exact Nat.mul_pos Fintype.card_pos (by positivity)

lemma maskedCross_mono (S : StageData) {a b : S.B} {γ₁ γ₂ : S.B → Bool}
    (hle : γ₁ ≤ γ₂) (h : maskedCross S (a, γ₁) b) : maskedCross S (a, γ₂) b := by
  refine ⟨h.1, ?_⟩
  have hle_b := hle b
  have h2 : γ₁ b = true := h.2
  rw [h2] at hle_b
  exact Bool.eq_true_of_true_le hle_b

lemma fiveCellPattern_mono (S : StageData) {a₁ a₂ : S.B} {γ₁ γ₁' γ₂ γ₂' : S.B → Bool}
    (h1 : γ₁ ≤ γ₁') (h2 : γ₂ ≤ γ₂') (h : fiveCellPattern S (a₁, γ₁) (a₂, γ₂)) :
    fiveCellPattern S (a₁, γ₁') (a₂, γ₂') := by
  rcases h with ⟨b, w, z, hbw, hbz, hwz, h1w, h1z, h2b, h2w, h2z⟩
  exact ⟨b, w, z, hbw, hbz, hwz,
    maskedCross_mono S h1 h1w, maskedCross_mono S h1 h1z,
    maskedCross_mono S h2 h2b, maskedCross_mono S h2 h2w, maskedCross_mono S h2 h2z⟩

lemma profileFraction_bounds (S : StageData) (U : StageProfile S → Prop) (γ : S.B → Bool) :
    0 ≤ profileFraction S U γ ∧ profileFraction S U γ ≤ 1 := by
  let _ := S.instFintype
  let _ := S.instNonempty
  unfold profileFraction
  have hpos : (0 : ℝ) < (Fintype.card S.B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · positivity
  · rw [div_le_one hpos]
    exact_mod_cast (Finset.card_filter_le Finset.univ (fun a : S.B => U (a, γ)))

lemma profileFraction_mono (S : StageData) (F : StageProfile S → Prop)
    {γ₁ γ₂ : S.B → Bool} (hle : γ₁ ≤ γ₂) :
    profileFraction S (maskUpwardClosure S F) γ₁ ≤
      profileFraction S (maskUpwardClosure S F) γ₂ := by
  let _ := S.instFintype
  let _ := S.instNonempty
  unfold profileFraction
  have hpos : (0 : ℝ) < (Fintype.card S.B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hpos)
  exact_mod_cast Finset.card_le_card (fun a ha => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases ha with ⟨γ', hγ', hF⟩
    exact ⟨γ', le_trans hγ' hle, hF⟩)

lemma maskedProfileMass_eq_expect_profileFraction (S : StageData) (U : StageProfile S → Prop) :
    letI := S.instFintype
    maskedProfileMass S U =
      (biasMaskLaw (1 / 4) (by norm_num) (by norm_num)).expect (profileFraction S U) := by
  let _ := S.instFintype
  let _ := S.instNonempty
  unfold maskedProfileMass FiniteProb.event FiniteProb.expect FiniteProb.prod
    FiniteProb.uniform profileFraction
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  have h1 : ∑ a : S.B,
      ((Fintype.card S.B : ℝ)⁻¹ * (biasMaskLaw (1 / 4) (by norm_num) (by norm_num)).weight γ) *
        (if U (a, γ) then (1 : ℝ) else 0) =
      (biasMaskLaw (1 / 4) (by norm_num) (by norm_num)).weight γ *
        ((∑ a : S.B, if U (a, γ) then (1 : ℝ) else 0) / (Fintype.card S.B : ℝ)) := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => by ring)
  rw [h1]
  congr 2
  rw [Finset.sum_boole]

lemma maskedProfileMass_le_upward (S : StageData) (F : StageProfile S → Prop) :
    maskedProfileMass S F ≤ maskedProfileMass S (maskUpwardClosure S F) := by
  let _ := S.instFintype
  let _ := S.instNonempty
  unfold maskedProfileMass
  refine FiniteProb.event_le_of_imp _ (fun q hq => ⟨q.2, le_rfl, hq⟩)

lemma separated_fiveCell_card_le (S : StageData) (J : Finset S.B)
    {γ₁ γ₂ : S.B → Bool} (hsep : ∀ b : S.B, γ₁ b = true → γ₂ b = true → b ∈ J) :
    letI := S.instFintype
    ((Finset.univ.filter (fun p : S.B × S.B =>
      fiveCellPattern S (p.1, γ₁) (p.2, γ₂))).card : ℝ) ≤
      2 * (J.card : ℝ) ^ 2 * S.star_mass_bound * (Fintype.card S.B : ℝ) ^ 2 := by
  let _ := S.instFintype
  let _ := S.instNonempty
  have hBpos : (0 : ℝ) < (Fintype.card S.B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let badA2 : Finset S.B :=
    (J ×ˢ J).biUnion (fun wz =>
      if hne : wz.1 ≠ wz.2 then
        (Finset.univ.filter (fun b : S.B => S.HB.Adj b wz.1 ∧ S.HB.Adj b wz.2)).biUnion
          (fun b => Finset.univ.filter (fun a₂ : S.B => S.cap a₂ b ∧ S.cap a₂ wz.1))
      else ∅)
  have hsub : Finset.univ.filter (fun p : S.B × S.B =>
      fiveCellPattern S (p.1, γ₁) (p.2, γ₂)) ⊆ Finset.univ ×ˢ badA2 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨b, w, z, hbw, hbz, hwz, h1w, h1z, h2b, h2w, h2z⟩
    rw [Finset.mem_product]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [badA2, Finset.mem_biUnion, Finset.mem_product]
    refine ⟨(w, z), ⟨hsep w h1w.2 h2w.2, hsep z h1z.2 h2z.2⟩, ?_⟩
    split_ifs with h
    · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨b, ⟨hbw, hbz⟩, h2b.1, h2w.1⟩
    · exact absurd hwz h
  have hcard1 : ((Finset.univ.filter (fun p : S.B × S.B =>
      fiveCellPattern S (p.1, γ₁) (p.2, γ₂))).card : ℝ) ≤
      (Fintype.card S.B : ℝ) * (badA2.card : ℝ) := by
    have hnat := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ] at hnat
    exact_mod_cast hnat
  have hbadA2 : (badA2.card : ℝ) ≤
      2 * (J.card : ℝ) ^ 2 * S.star_mass_bound * (Fintype.card S.B : ℝ) := by
    have h1 : (badA2.card : ℝ) ≤
        ∑ wz ∈ J ×ˢ J,
          ((if hne : wz.1 ≠ wz.2 then
            (Finset.univ.filter (fun b : S.B => S.HB.Adj b wz.1 ∧ S.HB.Adj b wz.2)).biUnion
              (fun b => Finset.univ.filter (fun a₂ : S.B => S.cap a₂ b ∧ S.cap a₂ wz.1))
          else ∅).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine le_trans h1 ?_
    have hterm : ∀ wz ∈ J ×ˢ J,
        ((if hne : wz.1 ≠ wz.2 then
          (Finset.univ.filter (fun b : S.B => S.HB.Adj b wz.1 ∧ S.HB.Adj b wz.2)).biUnion
            (fun b => Finset.univ.filter (fun a₂ : S.B => S.cap a₂ b ∧ S.cap a₂ wz.1))
        else ∅).card : ℝ) ≤ 2 * S.star_mass_bound * (Fintype.card S.B : ℝ) := by
      intro wz _
      split_ifs with hne
      · have h2 : (((Finset.univ.filter (fun b : S.B => S.HB.Adj b wz.1 ∧ S.HB.Adj b wz.2)).biUnion
            (fun b => Finset.univ.filter (fun a₂ : S.B => S.cap a₂ b ∧ S.cap a₂ wz.1))).card : ℝ) ≤
            ∑ b ∈ Finset.univ.filter (fun b : S.B => S.HB.Adj b wz.1 ∧ S.HB.Adj b wz.2),
              ((Finset.univ.filter (fun a₂ : S.B => S.cap a₂ b ∧ S.cap a₂ wz.1)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        refine le_trans h2 ?_
        have h3 : ∑ b ∈ Finset.univ.filter (fun b : S.B => S.HB.Adj b wz.1 ∧ S.HB.Adj b wz.2),
            ((Finset.univ.filter (fun a₂ : S.B => S.cap a₂ b ∧ S.cap a₂ wz.1)).card : ℝ) ≤
            ∑ _b ∈ Finset.univ.filter (fun b : S.B => S.HB.Adj b wz.1 ∧ S.HB.Adj b wz.2),
              (S.star_mass_bound * (Fintype.card S.B : ℝ)) := by
          refine Finset.sum_le_sum (fun b hb => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hsm := S.star_mass b wz.1 hb.1
          rwa [div_le_iff₀ hBpos] at hsm
        refine le_trans h3 ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcc : ((Finset.univ.filter (fun b : S.B => S.HB.Adj b wz.1 ∧ S.HB.Adj b wz.2)).card : ℝ) ≤ 2 := by
          exact_mod_cast S.commonCenters_le wz.1 wz.2 hne
        have hnonneg : 0 ≤ S.star_mass_bound * (Fintype.card S.B : ℝ) :=
          mul_nonneg S.star_mass_nonneg (le_of_lt hBpos)
        nlinarith
      · simp only [Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) S.star_mass_nonneg) (le_of_lt hBpos)
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
    push_cast
    nlinarith
  calc ((Finset.univ.filter (fun p : S.B × S.B =>
        fiveCellPattern S (p.1, γ₁) (p.2, γ₂))).card : ℝ)
      ≤ (Fintype.card S.B : ℝ) * (badA2.card : ℝ) := hcard1
    _ ≤ (Fintype.card S.B : ℝ) * (2 * (J.card : ℝ) ^ 2 * S.star_mass_bound * (Fintype.card S.B : ℝ)) :=
        mul_le_mul_of_nonneg_left hbadA2 (le_of_lt hBpos)
    _ = 2 * (J.card : ℝ) ^ 2 * S.star_mass_bound * (Fintype.card S.B : ℝ) ^ 2 := by ring

lemma separated_masked_pairedFraction_le (S : StageData) (F : StageProfile S → Prop)
    (hF : ∀ q₁ q₂, F q₁ → F q₂ → ¬ (maskedCompatibilityGraph S).Adj q₁ q₂)
    (J : Finset S.B) {γ₁ γ₂ : S.B → Bool}
    (hsep : ∀ b : S.B, γ₁ b = true → γ₂ b = true → b ∈ J) :
    letI := S.instFintype
    profileFraction S (maskUpwardClosure S F) γ₁ *
      profileFraction S (maskUpwardClosure S F) γ₂ ≤
      1 / (Fintype.card S.B : ℝ) + 4 * (J.card : ℝ) ^ 2 * S.star_mass_bound := by
  let _ := S.instFintype
  let _ := S.instNonempty
  have hBpos : (0 : ℝ) < (Fintype.card S.B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB2pos : (0 : ℝ) < (Fintype.card S.B : ℝ) ^ 2 := sq_pos_of_pos hBpos
  let U := maskUpwardClosure S F
  let A₁ := Finset.univ.filter (fun a : S.B => U (a, γ₁))
  let A₂ := Finset.univ.filter (fun a : S.B => U (a, γ₂))
  let D := Finset.univ.filter (fun p : S.B × S.B => p.1 = p.2)
  let P₁ := Finset.univ.filter (fun p : S.B × S.B => fiveCellPattern S (p.1, γ₁) (p.2, γ₂))
  let P₂ := Finset.univ.filter (fun p : S.B × S.B => fiveCellPattern S (p.2, γ₂) (p.1, γ₁))
  have hsub : A₁ ×ˢ A₂ ⊆ D ∪ (P₁ ∪ P₂) := by
    intro p hp
    simp only [A₁, A₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp.1 with ⟨γ₁', hγ₁', hF₁⟩
    rcases hp.2 with ⟨γ₂', hγ₂', hF₂⟩
    have hnadj := hF (p.1, γ₁') (p.2, γ₂') hF₁ hF₂
    simp only [maskedCompatibilityGraph] at hnadj
    by_cases heq : p.1 = p.2
    · exact Finset.mem_union_left _ (by simp [D, heq])
    · have hne : (p.1, γ₁') ≠ (p.2, γ₂') := fun h => heq (congrArg Prod.fst h)
      have hor : fiveCellPattern S (p.1, γ₁') (p.2, γ₂') ∨
          fiveCellPattern S (p.2, γ₂') (p.1, γ₁') := by
        tauto
      rcases hor with h5 | h5
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
          simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fiveCellPattern_mono S hγ₁' hγ₂' h5))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by
          simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fiveCellPattern_mono S hγ₂' hγ₁' h5))
  have hD : D.card = Fintype.card S.B := by
    have hbij : D = Finset.univ.image (fun a : S.B => (a, a)) := by
      ext ⟨a, b⟩
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨a, by simp [h]⟩
      · rintro ⟨c, hc⟩; rcases Prod.mk.inj hc with ⟨rfl, rfl⟩; rfl
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_univ]
  have hP₁ : (P₁.card : ℝ) ≤ 2 * (J.card : ℝ) ^ 2 * S.star_mass_bound * (Fintype.card S.B : ℝ) ^ 2 :=
    separated_fiveCell_card_le S J hsep
  have hP₂_eq : P₂.card = (Finset.univ.filter (fun p : S.B × S.B =>
      fiveCellPattern S (p.1, γ₂) (p.2, γ₁))).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext h2 h1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  have hP₂ : (P₂.card : ℝ) ≤ 2 * (J.card : ℝ) ^ 2 * S.star_mass_bound * (Fintype.card S.B : ℝ) ^ 2 := by
    rw [hP₂_eq]
    exact separated_fiveCell_card_le S J (fun b h2 h1 => hsep b h1 h2)
  have hcard : (A₁.card : ℝ) * (A₂.card : ℝ) ≤
      (Fintype.card S.B : ℝ) + 4 * (J.card : ℝ) ^ 2 * S.star_mass_bound * (Fintype.card S.B : ℝ) ^ 2 := by
    have hnat : A₁.card * A₂.card ≤ D.card + (P₁.card + P₂.card) := by
      calc A₁.card * A₂.card = (A₁ ×ˢ A₂).card := (Finset.card_product A₁ A₂).symm
        _ ≤ (D ∪ (P₁ ∪ P₂)).card := Finset.card_le_card hsub
        _ ≤ D.card + (P₁ ∪ P₂).card := Finset.card_union_le _ _
        _ ≤ D.card + (P₁.card + P₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    have hreal : (A₁.card : ℝ) * (A₂.card : ℝ) ≤ (D.card : ℝ) + (P₁.card : ℝ) + (P₂.card : ℝ) := by
      have : ((A₁.card * A₂.card : ℕ) : ℝ) ≤ ((D.card + (P₁.card + P₂.card) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at this
      linarith
    rw [hD] at hreal
    linarith
  unfold profileFraction
  change ((A₁.card : ℝ) / (Fintype.card S.B : ℝ)) * ((A₂.card : ℝ) / (Fintype.card S.B : ℝ)) ≤ _
  rw [div_mul_div_comm, ← sq, div_le_iff₀ hB2pos]
  have hne : (Fintype.card S.B : ℝ) ≠ 0 := ne_of_gt hBpos
  calc (A₁.card : ℝ) * (A₂.card : ℝ)
      ≤ (Fintype.card S.B : ℝ) +
          4 * (J.card : ℝ) ^ 2 * S.star_mass_bound * (Fintype.card S.B : ℝ) ^ 2 := hcard
    _ = (1 / (Fintype.card S.B : ℝ) + 4 * (J.card : ℝ) ^ 2 * S.star_mass_bound) *
          (Fintype.card S.B : ℝ) ^ 2 := by field_simp [hne]

lemma biasResidualPairLaw_support_separated {B : Type*} [Fintype B]
    (q : ℝ) (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2) (J : Finset B) (z : B → Bool)
    {p : (B → Bool) × (B → Bool)}
    (hw : (biasResidualPairLaw q hq0 hq2 J z).weight p ≠ 0) :
    ∀ b : B, p.1 b = true → p.2 b = true → b ∈ J := by
  intro b h1 h2
  by_contra hbJ
  apply hw
  unfold biasResidualPairLaw
  refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
  simp [hbJ, h1, h2, disjointPairBitLaw]

lemma sum_equiv_any_fintype {α β M : Type*} [AddCommMonoid M]
    (i₁ : Fintype α) (i₂ : Fintype β) (e : α ≃ β) (f : α → M) (g : β → M)
    (h : ∀ x, f x = g (e x)) :
    @Finset.sum α M _ (@Finset.univ α i₁) f = @Finset.sum β M _ (@Finset.univ β i₂) g := by
  let _ := i₁
  let _ := i₂
  exact Fintype.sum_equiv e f g h

lemma maskCorrelation_lower_universe (hMask : MaskCorrelationProp) :
    MaskCorrelationProp.{0} := by
  intro ε hε
  rcases hMask ε hε with ⟨R, d, hd, hCorr⟩
  refine ⟨R, d, hd, fun {B} _ f hf_bnd hf_mono hf_pair => ?_⟩
  let e : ULift B ≃ B := Equiv.ulift
  let eMask : (ULift B → Bool) ≃ (B → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  let f' : (ULift B → Bool) → ℝ := fun γ => f (eMask γ)
  have hf'_bnd : ∀ γ, 0 ≤ f' γ ∧ f' γ ≤ 1 := fun γ => hf_bnd (eMask γ)
  have hf'_mono : ∀ γ₁ γ₂, γ₁ ≤ γ₂ → f' γ₁ ≤ f' γ₂ := fun γ₁ γ₂ hle =>
    hf_mono _ _ (fun b => hle (e.symm b))
  have hlt := hCorr (B := ULift B) f' hf'_bnd hf'_mono (by
    intro q hq0 hq2 J z hJ
    let J₀ : Finset B := J.map e.toEmbedding
    let z₀ : B → Bool := eMask z
    have hJ₀ : J₀.card ≤ R := by simpa [J₀] using hJ
    have hpair₀ := hf_pair q hq0 hq2 J₀ z₀ hJ₀
    refine le_of_eq_of_le ?_ hpair₀
    unfold FiniteProb.expect biasResidualPairLaw
    dsimp only
    refine sum_equiv_any_fintype _ _ (Equiv.prodCongr eMask eMask) _ _ (fun p => ?_)
    congr 1
    refine Fintype.prod_equiv e _ _ (fun b => ?_)
    have hmem : b ∈ J ↔ e b ∈ J₀ := by simp [J₀]
    have hz : z b = z₀ (e b) := by simp [z₀, eMask]
    have hp1 : p.1 b = eMask p.1 (e b) := by simp [eMask]
    have hp2 : p.2 b = eMask p.2 (e b) := by simp [eMask]
    simp only [hmem, hz, hp1, hp2, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd])
  refine lt_of_eq_of_lt ?_ hlt
  unfold FiniteProb.expect biasMaskLaw FiniteProb.pi
  dsimp only
  symm
  refine sum_equiv_any_fintype _ _ eMask _ _ (fun γ => ?_)
  congr 1
  refine Fintype.prod_equiv e _ _ (fun b => ?_)
  simp [eMask]

lemma maskedCompatibility_uniform_indep_bound (hMask : MaskCorrelationProp)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (R : ℕ) (d : ℝ), 0 < d ∧
      ∀ (S : StageData),
        1 / (@Fintype.card S.B S.instFintype : ℝ) +
          4 * (R : ℝ) ^ 2 * S.star_mass_bound ≤ d →
        ∀ (F : StageProfile S → Prop),
          (∀ q₁ q₂, F q₁ → F q₂ → ¬ (maskedCompatibilityGraph S).Adj q₁ q₂) →
          maskedProfileMass S F < ε := by
  rcases maskCorrelation_lower_universe hMask ε hε with ⟨R, d, hd, hCorr⟩
  refine ⟨R, d, hd, fun S hS F hF => ?_⟩
  let _ := S.instFintype
  let _ := S.instNonempty
  have hlt : (biasMaskLaw (1 / 4) (by norm_num) (by norm_num)).expect
      (profileFraction S (maskUpwardClosure S F)) < ε := by
    refine hCorr (profileFraction S (maskUpwardClosure S F))
      (fun γ => profileFraction_bounds S _ γ)
      (fun γ₁ γ₂ hle => profileFraction_mono S F hle) ?_
    intro q hq0 hq2 J z hJ
    let μ := biasResidualPairLaw q (by linarith) (by linarith) J z
    have hle_exp : μ.expect (fun p =>
        profileFraction S (maskUpwardClosure S F) p.1 *
          profileFraction S (maskUpwardClosure S F) p.2) ≤
        μ.expect (fun _ => d) := by
      unfold FiniteProb.expect
      refine Finset.sum_le_sum (fun p _ => ?_)
      by_cases hw : μ.weight p = 0
      · simp [hw]
      · refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg p)
        have hsep := biasResidualPairLaw_support_separated q (by linarith) (by linarith) J z hw
        have hpair := separated_masked_pairedFraction_le S F hF J hsep
        have hJreal : (J.card : ℝ) ≤ (R : ℝ) := by exact_mod_cast hJ
        have hJsq : (J.card : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by nlinarith
        have hstep : 4 * (J.card : ℝ) ^ 2 * S.star_mass_bound ≤
            4 * (R : ℝ) ^ 2 * S.star_mass_bound := by
          have := mul_le_mul_of_nonneg_right hJsq S.star_mass_nonneg
          linarith
        linarith
    rw [FiniteProb.expect_const] at hle_exp
    exact hle_exp
  calc maskedProfileMass S F
      ≤ maskedProfileMass S (maskUpwardClosure S F) := maskedProfileMass_le_upward S F
    _ = (biasMaskLaw (1 / 4) (by norm_num) (by norm_num)).expect
          (profileFraction S (maskUpwardClosure S F)) :=
        maskedProfileMass_eq_expect_profileFraction S _
    _ < ε := hlt

lemma biasMaskLaw_weight_eq (S : StageData) (γ : S.B → Bool) :
    letI := S.instFintype
    (biasMaskLaw (1 / 4) (by norm_num) (by norm_num)).weight γ =
      (profileMult S (S.instNonempty.some, γ) : ℝ) / ((4 : ℝ) ^ Fintype.card S.B) := by
  let _ := S.instFintype
  unfold biasMaskLaw FiniteProb.pi FiniteProb.bernoulli profileMult
  dsimp only
  have hfactor : ∏ b : S.B, (if γ b = true then ((1 : ℝ) / 4) else 1 - (1 : ℝ) / 4) =
      ∏ b : S.B, ((if γ b = false then (3 : ℝ) else 1) / (4 : ℝ)) := by
    refine Finset.prod_congr rfl (fun b _ => ?_)
    cases γ b <;> norm_num
  rw [hfactor, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  rw [← Finset.prod_filter (p := fun b : S.B => γ b = false) (f := fun _ => (3 : ℝ))]
  rw [Finset.prod_const]
  norm_cast

lemma sum_profileMult (S : StageData) :
    letI := S.instFintype
    ∑ q : StageProfile S, profileMult S q = profileTotalWeight S := by
  let _ := S.instFintype
  let _ := S.instNonempty
  have h1 : (∑ q : StageProfile S, (profileMult S q : ℝ)) = (profileTotalWeight S : ℝ) := by
    have hsum1 := (biasMaskLaw (1 / 4) (by norm_num) (by norm_num) (B := S.B)).sum_one
    have hmul : ∑ γ : S.B → Bool, (profileMult S (S.instNonempty.some, γ) : ℝ) =
        (4 : ℝ) ^ Fintype.card S.B := by
      have hrew : ∑ γ : S.B → Bool,
          (biasMaskLaw (1 / 4) (by norm_num) (by norm_num)).weight γ =
          (∑ γ : S.B → Bool, (profileMult S (S.instNonempty.some, γ) : ℝ)) /
            ((4 : ℝ) ^ Fintype.card S.B) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun γ _ => biasMaskLaw_weight_eq S γ)
      rw [hrew] at hsum1
      have hpos : ((4 : ℝ) ^ Fintype.card S.B) ≠ 0 := by positivity
      exact (div_eq_one_iff_eq hpos).mp hsum1
    rw [Fintype.sum_prod_type]
    have hind : ∀ a : S.B, ∑ γ : S.B → Bool, (profileMult S (a, γ) : ℝ) =
        (4 : ℝ) ^ Fintype.card S.B := by
      intro a
      simpa [profileMult] using hmul
    simp_rw [hind, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold profileTotalWeight
    push_cast
    ring
  exact_mod_cast h1

lemma maskedProfileMass_eq_sum_profileMult (S : StageData) (F : StageProfile S → Prop) :
    letI := S.instFintype
    maskedProfileMass S F =
      (∑ q : StageProfile S, if F q then (profileMult S q : ℝ) else 0) /
        (profileTotalWeight S : ℝ) := by
  let _ := S.instFintype
  let _ := S.instNonempty
  unfold maskedProfileMass FiniteProb.event FiniteProb.expect FiniteProb.prod FiniteProb.uniform
  dsimp only
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have hw := biasMaskLaw_weight_eq S q.2
  have hm : profileMult S (S.instNonempty.some, q.2) = profileMult S q := rfl
  rw [hm] at hw
  rw [hw]
  unfold profileTotalWeight
  push_cast
  split_ifs <;> ring

lemma maskedCrossDensity_eq_sum_profileMult (S : StageData) :
    letI := S.instFintype
    maskedCrossDensity S =
      (∑ q : StageProfile S, ∑ b : S.B, if maskedCross S q b then (profileMult S q : ℝ) else 0) /
        ((profileTotalWeight S : ℝ) * (Fintype.card S.B : ℝ)) := by
  let _ := S.instFintype
  let _ := S.instNonempty
  unfold maskedCrossDensity FiniteProb.event FiniteProb.expect FiniteProb.prod FiniteProb.uniform
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hw := biasMaskLaw_weight_eq S q.2
  have hm : profileMult S (S.instNonempty.some, q.2) = profileMult S q := rfl
  rw [hm] at hw
  rw [hw]
  unfold profileTotalWeight
  push_cast
  split_ifs <;> ring

lemma biasMaskLaw_coord_true {B : Type*} [Fintype B] (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (b₀ : B) :
    (biasMaskLaw q hq0 hq1).event (fun γ : B → Bool => γ b₀ = true) = q := by
  unfold FiniteProb.event FiniteProb.expect biasMaskLaw FiniteProb.pi
  dsimp only
  trans (∑ γ : B → Bool, ∏ b : B,
    ((FiniteProb.bernoulli q hq0 hq1).weight (γ b) *
      (if b = b₀ then (if γ b = true then (1 : ℝ) else 0) else 1)))
  · refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hγ : γ b₀ = true <;> simp [hγ]
  · rw [← Fintype.prod_sum (fun b x =>
      (FiniteProb.bernoulli q hq0 hq1).weight x *
        (if b = b₀ then (if x = true then (1 : ℝ) else 0) else 1))]
    have hterm : ∀ b : B,
        ∑ x : Bool, (FiniteProb.bernoulli q hq0 hq1).weight x *
          (if b = b₀ then (if x = true then (1 : ℝ) else 0) else 1) =
        if b = b₀ then q else 1 := by
      intro b
      split_ifs with hb
      · simp [FiniteProb.bernoulli]
      · simp [FiniteProb.bernoulli]
    simp_rw [hterm, Finset.prod_ite_eq']
    simp

lemma masked_cross_density_lower (S : StageData) :
    (3 : ℝ) / 128 ≤ maskedCrossDensity S := by
  let _ := S.instFintype
  let _ := S.instNonempty
  have hBpos : (0 : ℝ) < (Fintype.card S.B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold maskedCrossDensity FiniteProb.event FiniteProb.expect FiniteProb.prod FiniteProb.uniform
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ b : S.B,
      (3 : ℝ) / 128 * (Fintype.card S.B : ℝ)⁻¹ ≤
      ∑ q : StageProfile S,
        ((Fintype.card S.B : ℝ)⁻¹ * (biasMaskLaw (1 / 4) (by norm_num) (by norm_num)).weight q.2 *
          (Fintype.card S.B : ℝ)⁻¹) * (if maskedCross S q b then (1 : ℝ) else 0) := by
    intro b
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ a : S.B, ∑ γ : S.B → Bool,
        ((Fintype.card S.B : ℝ)⁻¹ * (biasMaskLaw (1 / 4) (by norm_num) (by norm_num)).weight γ *
          (Fintype.card S.B : ℝ)⁻¹) * (if maskedCross S (a, γ) b then (1 : ℝ) else 0) =
        (Fintype.card S.B : ℝ)⁻¹ * (Fintype.card S.B : ℝ)⁻¹ *
          ∑ a : S.B, if S.cap a b then
            (biasMaskLaw (1 / 4) (by norm_num) (by norm_num)).event (fun γ => γ b = true)
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases hcap : S.cap a b
      · simp only [maskedCross, hcap, true_and, ↓reduceIte, FiniteProb.event, FiniteProb.expect]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        by_cases hγ : γ b = true
        · simp [hγ]; ring
        · simp [hγ]
      · simp [maskedCross, hcap]
    rw [hsplit]
    have hcoord := biasMaskLaw_coord_true (B := S.B) (1 / 4) (by norm_num) (by norm_num) b
    simp_rw [hcoord]
    have hsum : ∑ a : S.B, (if S.cap a b then ((1 : ℝ) / 4) else 0) =
        ((Finset.univ.filter (fun a : S.B => S.cap a b)).card : ℝ) * ((1 : ℝ) / 4) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hcap := S.cap_mass b
    have hcap' : (3 : ℝ) / 32 * (Fintype.card S.B : ℝ)⁻¹ ≤
        (Fintype.card S.B : ℝ)⁻¹ * (Fintype.card S.B : ℝ)⁻¹ *
          ((Finset.univ.filter (fun a : S.B => S.cap a b)).card : ℝ) := by
      have h1 : (3 : ℝ) / 32 ≤
          ((Finset.univ.filter (fun a : S.B => S.cap a b)).card : ℝ) * (Fintype.card S.B : ℝ)⁻¹ := by
        simpa [div_eq_mul_inv] using hcap
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (le_of_lt hBpos))
      linarith
    linarith
  have htot := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hinner b)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
  have hcancel : (Fintype.card S.B : ℝ) * ((3 : ℝ) / 128 * (Fintype.card S.B : ℝ)⁻¹) = (3 : ℝ) / 128 := by
    have hne : (Fintype.card S.B : ℝ) ≠ 0 := ne_of_gt hBpos
    field_simp [hne]
  linarith

/-! ## Module 5: Random Realization (Cleanup + Side A Bernoulli Blowup) -/

def TriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v w : V, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)

def C4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d → ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)

def orderedTri {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (V × V × V) :=
  Finset.univ.filter (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2)

def orderedC4 {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (V × V × V × V) :=
  Finset.univ.filter (fun t =>
    t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧
    G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧ G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1)

def triVertices {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun u => ∃ v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)

def c4Vertices {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun a =>
    ∃ b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)

def cleanupVertices {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset V :=
  triVertices G ∪ c4Vertices G

def cleanedGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph {v : V // v ∉ cleanupVertices G} where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩

lemma cleanedGraph_triangleFree {V : Type*} [Fintype V] (G : SimpleGraph V) :
    TriangleFree (cleanedGraph G) := by
  intro u v w ⟨huv, hvw, huw⟩
  apply u.2
  exact Finset.mem_union_left _ (by
    simp only [triVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v.1, w.1, huv, hvw, huw⟩)

lemma cleanedGraph_c4Free {V : Type*} [Fintype V] (G : SimpleGraph V) :
    C4Free (cleanedGraph G) := by
  intro a b c d hac hbd ⟨hab, hbc, hcd, hda⟩
  apply a.2
  exact Finset.mem_union_right _ (by
    simp only [c4Vertices, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨b.1, c.1, d.1, fun h => hac (Subtype.ext h), fun h => hbd (Subtype.ext h),
      hab, hbc, hcd, hda⟩)

lemma triVertices_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (triVertices G).card ≤ (orderedTri G).card := by
  have hsub : triVertices G ⊆ (orderedTri G).image Prod.fst := by
    intro u hu
    simp only [triVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨v, w, h1, h2, h3⟩
    rw [Finset.mem_image]
    exact ⟨(u, v, w), by simp [orderedTri, h1, h2, h3], rfl⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

lemma c4Vertices_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (c4Vertices G).card ≤ (orderedC4 G).card := by
  have hsub : c4Vertices G ⊆ (orderedC4 G).image Prod.fst := by
    intro a ha
    simp only [c4Vertices, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨b, c, d, hac, hbd, h1, h2, h3, h4⟩
    rw [Finset.mem_image]
    exact ⟨(a, b, c, d), by simp [orderedC4, hac, hbd, h1, h2, h3, h4], rfl⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

lemma cleanupVertices_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (cleanupVertices G).card ≤ (orderedTri G).card + (orderedC4 G).card := by
  unfold cleanupVertices
  exact le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add (triVertices_card_le G) (c4Vertices_card_le G))

lemma cleanupVertices_card_le_of_triangleFree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (htf : TriangleFree G) :
    (cleanupVertices G).card ≤ (orderedC4 G).card := by
  have hempty : triVertices G = ∅ := by
    ext u
    simp only [triVertices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_exists]
    intro v w h
    exact htf u v w h
  unfold cleanupVertices
  rw [hempty, Finset.empty_union]
  exact c4Vertices_card_le G

lemma cleanedGraph_card_add {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Fintype.card {v : V // v ∉ cleanupVertices G} + (cleanupVertices G).card = Fintype.card V := by
  rw [Fintype.card_subtype_compl (p := fun v : V => v ∈ cleanupVertices G), Fintype.card_coe]
  exact Nat.sub_add_cancel (Finset.card_le_univ _)

def piWithDec {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, FiniteProb (X i)) : FiniteProb (∀ i, X i) where
  weight f := ∏ i, (μ i).weight (f i)
  nonneg f := Finset.prod_nonneg (fun i _ => (μ i).nonneg (f i))
  sum_one := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp [fun i => (μ i).sum_one]

lemma expect_sum_finset {X ι : Type*} [Fintype X] (μ : FiniteProb X)
    (S : Finset ι) (f : ι → X → ℝ) :
    μ.expect (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, μ.expect (f i) := by
  unfold FiniteProb.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [inv_lt_iff_one_lt_mul₀ hpos]
  linarith

lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h1 n
    _ = Real.exp ((n : ℝ) * 1) := (Real.exp_nat_mul 1 n).symm
    _ = Real.exp (n : ℝ) := by ring_nf

lemma one_sub_pow_le_exp {p : ℝ} (hp1 : p ≤ 1) (k : ℕ) :
    (1 - p) ^ k ≤ Real.exp (-(k : ℝ) * p) := by
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  calc (1 - p) ^ k ≤ (Real.exp (-p)) ^ k := pow_le_pow_left₀ h0 h1 k
    _ = Real.exp ((k : ℝ) * (-p)) := (Real.exp_nat_mul (-p) k).symm
    _ = Real.exp (-(k : ℝ) * p) := by ring_nf

lemma bernoulliPi_all_eq {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : Finset α) (b : Bool) :
    (piWithDec (fun _ : α => FiniteProb.bernoulli p hp0 hp1)).event
      (fun ω => ∀ e ∈ E, ω e = b) =
    ((FiniteProb.bernoulli p hp0 hp1).weight b) ^ E.card := by
  unfold FiniteProb.event FiniteProb.expect piWithDec
  dsimp only
  trans (∑ ω : α → Bool, ∏ e : α,
    ((FiniteProb.bernoulli p hp0 hp1).weight (ω e) *
      (if e ∈ E then (if ω e = b then (1 : ℝ) else 0) else 1)))
  · refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [Finset.prod_mul_distrib]
    congr 1
    split_ifs with hall
    · symm
      refine Finset.prod_eq_one (fun e _ => ?_)
      by_cases he : e ∈ E
      · simp [he, hall e he]
      · simp [he]
    · push Not at hall
      rcases hall with ⟨e₀, he₀, hne⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      simp [he₀, hne]
  · rw [← Fintype.prod_sum (fun e x =>
      (FiniteProb.bernoulli p hp0 hp1).weight x *
        (if e ∈ E then (if x = b then (1 : ℝ) else 0) else 1))]
    have hterm : ∀ e : α,
        ∑ x : Bool, (FiniteProb.bernoulli p hp0 hp1).weight x *
          (if e ∈ E then (if x = b then (1 : ℝ) else 0) else 1) =
        if e ∈ E then (FiniteProb.bernoulli p hp0 hp1).weight b else 1 := by
      intro e
      by_cases he : e ∈ E
      · simp only [he, ↓reduceIte]
        cases b <;> simp [FiniteProb.bernoulli]
      · simp only [he, ↓reduceIte, mul_one]
        exact (FiniteProb.bernoulli p hp0 hp1).sum_one
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : Finset.univ.filter (fun e : α => e ∈ E) = E := by
      ext e; simp
    rw [hfilt]

abbrev BlowupVertex {Q : Type*} (m : Q → ℕ) (L : ℕ) := Σ q : Q, Fin (m q * L ^ 5)

def bernoulliGraph {Q : Type*} (H : SimpleGraph Q) (m : Q → ℕ) (L : ℕ)
    (ω : Sym2 (BlowupVertex m L) → Bool) : SimpleGraph (BlowupVertex m L) where
  Adj u v := H.Adj u.1 v.1 ∧ ω s(u, v) = true
  symm := ⟨fun _ _ h => ⟨H.symm.symm _ _ h.1, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => H.loopless.irrefl u.1 h.1⟩

lemma card_blowupVertex {Q : Type*} [Fintype Q] (m : Q → ℕ) (L : ℕ) :
    Fintype.card (BlowupVertex m L) = (∑ q : Q, m q) * L ^ 5 := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  rw [Finset.sum_mul]

lemma card_sym2_triple {V : Type*} [DecidableEq V] {u v w : V}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    ({s(u, v), s(v, w), s(u, w)} : Finset (Sym2 V)).card = 3 := by
  have h1 : s(u, v) ≠ s(v, w) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact huv h1
    · exact huw h1
  have h2 : s(u, v) ≠ s(u, w) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hvw h2
    · exact huv h2.symm
  have h3 : s(v, w) ≠ s(u, w) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact huv h1.symm
    · exact hvw h1
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h3]
  · simp [h1, h2]

lemma card_sym2_quad {V : Type*} [DecidableEq V] {a b c d : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) (hac : a ≠ c) (hbd : b ≠ d) :
    ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 V)).card = 4 := by
  have h12 : s(a, b) ≠ s(b, c) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hac h1
  have h13 : s(a, b) ≠ s(c, d) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hac h1
    · exact hda h1.symm
  have h14 : s(a, b) ≠ s(d, a) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hda h1.symm
    · exact hbd h2
  have h23 : s(b, c) ≠ s(c, d) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hbc h1
    · exact hbd h1
  have h24 : s(b, c) ≠ s(d, a) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hbd h1
    · exact hab h1.symm
  have h34 : s(c, d) ≠ s(d, a) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hcd h1
    · exact hac h1.symm
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

lemma bernoulli_expected_orderedTri_le {Q : Type*} [Fintype Q]
    (H : SimpleGraph Q) (m : Q → ℕ) (L : ℕ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let μ := piWithDec (fun _ : Sym2 (BlowupVertex m L) => FiniteProb.bernoulli p hp0 hp1)
    μ.expect (fun ω => ((orderedTri (bernoulliGraph H m L ω)).card : ℝ)) ≤
      ((Fintype.card (BlowupVertex m L) : ℝ) * p) ^ 3 := by
  intro μ
  have hcard : ∀ ω, ((orderedTri (bernoulliGraph H m L ω)).card : ℝ) =
      ∑ t : BlowupVertex m L × BlowupVertex m L × BlowupVertex m L,
        if (bernoulliGraph H m L ω).Adj t.1 t.2.1 ∧
           (bernoulliGraph H m L ω).Adj t.2.1 t.2.2 ∧
           (bernoulliGraph H m L ω).Adj t.1 t.2.2 then (1 : ℝ) else 0 := by
    intro ω
    rw [Finset.sum_boole]
    rfl
  simp_rw [hcard]
  rw [expect_sum_finset]
  have hterm : ∀ t : BlowupVertex m L × BlowupVertex m L × BlowupVertex m L,
      μ.expect (fun ω => if (bernoulliGraph H m L ω).Adj t.1 t.2.1 ∧
          (bernoulliGraph H m L ω).Adj t.2.1 t.2.2 ∧
          (bernoulliGraph H m L ω).Adj t.1 t.2.2 then (1 : ℝ) else 0) ≤ p ^ 3 := by
    intro t
    by_cases hH : H.Adj t.1.1 t.2.1.1 ∧ H.Adj t.2.1.1 t.2.2.1 ∧ H.Adj t.1.1 t.2.2.1
    · have huv : t.1 ≠ t.2.1 := fun h => H.ne_of_adj hH.1 (congrArg Sigma.fst h)
      have hvw : t.2.1 ≠ t.2.2 := fun h => H.ne_of_adj hH.2.1 (congrArg Sigma.fst h)
      have huw : t.1 ≠ t.2.2 := fun h => H.ne_of_adj hH.2.2 (congrArg Sigma.fst h)
      let E : Finset (Sym2 (BlowupVertex m L)) := {s(t.1, t.2.1), s(t.2.1, t.2.2), s(t.1, t.2.2)}
      have hEcard : E.card = 3 := card_sym2_triple huv hvw huw
      have hle : μ.event (fun ω => (bernoulliGraph H m L ω).Adj t.1 t.2.1 ∧
          (bernoulliGraph H m L ω).Adj t.2.1 t.2.2 ∧
          (bernoulliGraph H m L ω).Adj t.1 t.2.2) ≤
          μ.event (fun ω => ∀ e ∈ E, ω e = true) := by
        refine FiniteProb.event_le_of_imp μ (fun ω hω e he => ?_)
        simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact hω.1.2
        · exact hω.2.1.2
        · exact hω.2.2.2
      have hev : μ.event (fun ω => ∀ e ∈ E, ω e = true) = p ^ 3 := by
        rw [bernoulliPi_all_eq p hp0 hp1 E true, hEcard]
        simp [FiniteProb.bernoulli]
      refine le_trans ?_ (le_trans hle (le_of_eq hev))
      unfold FiniteProb.event
      exact FiniteProb.expect_mono μ (fun ω => by split_ifs <;> norm_num)
    · have hzero : μ.expect (fun ω => if (bernoulliGraph H m L ω).Adj t.1 t.2.1 ∧
          (bernoulliGraph H m L ω).Adj t.2.1 t.2.2 ∧
          (bernoulliGraph H m L ω).Adj t.1 t.2.2 then (1 : ℝ) else 0) = 0 := by
        unfold FiniteProb.expect
        refine Finset.sum_eq_zero (fun ω _ => ?_)
        have hneg : ¬ ((bernoulliGraph H m L ω).Adj t.1 t.2.1 ∧
            (bernoulliGraph H m L ω).Adj t.2.1 t.2.2 ∧
            (bernoulliGraph H m L ω).Adj t.1 t.2.2) := fun h => hH ⟨h.1.1, h.2.1.1, h.2.2.1⟩
        simp [hneg]
      rw [hzero]
      positivity
  refine le_trans (Finset.sum_le_sum (fun t _ => hterm t)) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_prod]
  push_cast
  ring_nf
  exact le_rfl

lemma bernoulli_expected_orderedC4_le {Q : Type*} [Fintype Q]
    (H : SimpleGraph Q) (m : Q → ℕ) (L : ℕ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let μ := piWithDec (fun _ : Sym2 (BlowupVertex m L) => FiniteProb.bernoulli p hp0 hp1)
    μ.expect (fun ω => ((orderedC4 (bernoulliGraph H m L ω)).card : ℝ)) ≤
      ((Fintype.card (BlowupVertex m L) : ℝ) * p) ^ 4 := by
  intro μ
  have hcard : ∀ ω, ((orderedC4 (bernoulliGraph H m L ω)).card : ℝ) =
      ∑ t : BlowupVertex m L × BlowupVertex m L × BlowupVertex m L × BlowupVertex m L,
        if t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧
           (bernoulliGraph H m L ω).Adj t.1 t.2.1 ∧
           (bernoulliGraph H m L ω).Adj t.2.1 t.2.2.1 ∧
           (bernoulliGraph H m L ω).Adj t.2.2.1 t.2.2.2 ∧
           (bernoulliGraph H m L ω).Adj t.2.2.2 t.1 then (1 : ℝ) else 0 := by
    intro ω
    rw [Finset.sum_boole]
    congr 2
    ext t
    simp [orderedC4]
  simp_rw [hcard]
  rw [expect_sum_finset]
  have hterm : ∀ t : BlowupVertex m L × BlowupVertex m L × BlowupVertex m L × BlowupVertex m L,
      μ.expect (fun ω => if t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧
          (bernoulliGraph H m L ω).Adj t.1 t.2.1 ∧
          (bernoulliGraph H m L ω).Adj t.2.1 t.2.2.1 ∧
          (bernoulliGraph H m L ω).Adj t.2.2.1 t.2.2.2 ∧
          (bernoulliGraph H m L ω).Adj t.2.2.2 t.1 then (1 : ℝ) else 0) ≤ p ^ 4 := by
    intro t
    by_cases hH : t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧
        H.Adj t.1.1 t.2.1.1 ∧ H.Adj t.2.1.1 t.2.2.1.1 ∧
        H.Adj t.2.2.1.1 t.2.2.2.1 ∧ H.Adj t.2.2.2.1 t.1.1
    · have hab : t.1 ≠ t.2.1 := fun h => H.ne_of_adj hH.2.2.1 (congrArg Sigma.fst h)
      have hbc : t.2.1 ≠ t.2.2.1 := fun h => H.ne_of_adj hH.2.2.2.1 (congrArg Sigma.fst h)
      have hcd : t.2.2.1 ≠ t.2.2.2 := fun h => H.ne_of_adj hH.2.2.2.2.1 (congrArg Sigma.fst h)
      have hda : t.2.2.2 ≠ t.1 := fun h => H.ne_of_adj hH.2.2.2.2.2 (congrArg Sigma.fst h)
      let E : Finset (Sym2 (BlowupVertex m L)) :=
        {s(t.1, t.2.1), s(t.2.1, t.2.2.1), s(t.2.2.1, t.2.2.2), s(t.2.2.2, t.1)}
      have hEcard : E.card = 4 := card_sym2_quad hab hbc hcd hda hH.1 hH.2.1
      have hle : μ.event (fun ω => t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧
          (bernoulliGraph H m L ω).Adj t.1 t.2.1 ∧
          (bernoulliGraph H m L ω).Adj t.2.1 t.2.2.1 ∧
          (bernoulliGraph H m L ω).Adj t.2.2.1 t.2.2.2 ∧
          (bernoulliGraph H m L ω).Adj t.2.2.2 t.1) ≤
          μ.event (fun ω => ∀ e ∈ E, ω e = true) := by
        refine FiniteProb.event_le_of_imp μ (fun ω hω e he => ?_)
        simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact hω.2.2.1.2
        · exact hω.2.2.2.1.2
        · exact hω.2.2.2.2.1.2
        · exact hω.2.2.2.2.2.2
      have hev : μ.event (fun ω => ∀ e ∈ E, ω e = true) = p ^ 4 := by
        rw [bernoulliPi_all_eq p hp0 hp1 E true, hEcard]
        simp [FiniteProb.bernoulli]
      refine le_trans ?_ (le_trans hle (le_of_eq hev))
      unfold FiniteProb.event
      exact FiniteProb.expect_mono μ (fun ω => by split_ifs <;> norm_num)
    · have hzero : μ.expect (fun ω => if t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧
          (bernoulliGraph H m L ω).Adj t.1 t.2.1 ∧
          (bernoulliGraph H m L ω).Adj t.2.1 t.2.2.1 ∧
          (bernoulliGraph H m L ω).Adj t.2.2.1 t.2.2.2 ∧
          (bernoulliGraph H m L ω).Adj t.2.2.2 t.1 then (1 : ℝ) else 0) = 0 := by
        unfold FiniteProb.expect
        refine Finset.sum_eq_zero (fun ω _ => ?_)
        have hneg : ¬ (t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧
            (bernoulliGraph H m L ω).Adj t.1 t.2.1 ∧
            (bernoulliGraph H m L ω).Adj t.2.1 t.2.2.1 ∧
            (bernoulliGraph H m L ω).Adj t.2.2.1 t.2.2.2 ∧
            (bernoulliGraph H m L ω).Adj t.2.2.2 t.1) :=
          fun h => hH ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.2.1.1, h.2.2.2.2.1.1, h.2.2.2.2.2.1⟩
        simp [hneg]
      rw [hzero]
      positivity
  refine le_trans (Finset.sum_le_sum (fun t _ => hterm t)) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  push_cast
  ring_nf
  exact le_rfl

lemma bernoulli_heavy_cells {Q : Type*} [Fintype Q]
    (H : SimpleGraph Q) (m : Q → ℕ) (hm : ∀ q, 0 < m q)
    (L : ℕ) (hL : 0 < L)
    (a₀ η : ℝ) (hη : 0 < η)
    (hIndep : ∀ F : Finset Q, (∀ q₁ ∈ F, ∀ q₂ ∈ F, ¬ H.Adj q₁ q₂) →
      (∑ q ∈ F, (m q : ℝ)) ≤ a₀ * (∑ q : Q, (m q : ℝ)))
    (hMpos : 0 < ∑ q : Q, m q)
    (I : Finset (BlowupVertex m L))
    (hI : (a₀ + η) * ((∑ q : Q, (m q : ℝ)) * (L : ℝ) ^ 5) ≤ (I.card : ℝ)) :
    ∃ q₁ q₂ : Q, H.Adj q₁ q₂ ∧
      (η / 2) * (L : ℝ) ^ 5 ≤ ((I.filter (fun v => v.1 = q₁)).card : ℝ) ∧
      (η / 2) * (L : ℝ) ^ 5 ≤ ((I.filter (fun v => v.1 = q₂)).card : ℝ) := by
  let heavy : Finset Q := Finset.univ.filter (fun q : Q =>
    (η / 2) * ((m q : ℝ) * (L : ℝ) ^ 5) ≤ ((I.filter (fun v => v.1 = q)).card : ℝ))
  have hnotind : ¬ (∀ q₁ ∈ heavy, ∀ q₂ ∈ heavy, ¬ H.Adj q₁ q₂) := by
    intro hind
    have hsum_part : (I.card : ℝ) = ∑ q : Q, ((I.filter (fun v => v.1 = q)).card : ℝ) := by
      have hnat : I.card = ∑ q : Q, (I.filter (fun v => v.1 = q)).card := by
        simpa using (Finset.card_eq_sum_card_fiberwise
          (f := fun v : BlowupVertex m L => v.1) (s := I) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _))
      exact_mod_cast hnat
    have hsplit : (I.card : ℝ) =
        ∑ q ∈ heavy, ((I.filter (fun v => v.1 = q)).card : ℝ) +
        ∑ q ∈ heavyᶜ, ((I.filter (fun v => v.1 = q)).card : ℝ) := by
      rw [hsum_part, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hheavy_le : ∑ q ∈ heavy, ((I.filter (fun v => v.1 = q)).card : ℝ) ≤
        a₀ * ((∑ q : Q, (m q : ℝ)) * (L : ℝ) ^ 5) := by
      have hcell : ∀ q ∈ heavy, ((I.filter (fun v => v.1 = q)).card : ℝ) ≤
          (m q : ℝ) * (L : ℝ) ^ 5 := by
        intro q _
        have hnat : (I.filter (fun v => v.1 = q)).card ≤ m q * L ^ 5 := by
          let e : Fin (m q * L ^ 5) ↪ BlowupVertex m L :=
            ⟨fun i => ⟨q, i⟩, fun i j h => by injection h⟩
          have hsub : I.filter (fun v => v.1 = q) ⊆ Finset.univ.map e := by
            intro v hv
            simp only [Finset.mem_filter] at hv
            rcases v with ⟨q', i⟩
            rcases hv with ⟨_, hq'⟩
            dsimp only at hq'
            subst hq'
            rw [Finset.mem_map]
            exact ⟨i, Finset.mem_univ _, rfl⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
          exact hc
        exact_mod_cast hnat
      calc ∑ q ∈ heavy, ((I.filter (fun v => v.1 = q)).card : ℝ)
          ≤ ∑ q ∈ heavy, ((m q : ℝ) * (L : ℝ) ^ 5) := Finset.sum_le_sum hcell
        _ = (∑ q ∈ heavy, (m q : ℝ)) * (L : ℝ) ^ 5 := (Finset.sum_mul _ _ _).symm
        _ ≤ (a₀ * ∑ q : Q, (m q : ℝ)) * (L : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_right (hIndep heavy hind) (by positivity)
        _ = a₀ * ((∑ q : Q, (m q : ℝ)) * (L : ℝ) ^ 5) := by ring
    have hlight_le : ∑ q ∈ heavyᶜ, ((I.filter (fun v => v.1 = q)).card : ℝ) ≤
        (η / 2) * ((∑ q : Q, (m q : ℝ)) * (L : ℝ) ^ 5) := by
      have hcell : ∀ q ∈ heavyᶜ, ((I.filter (fun v => v.1 = q)).card : ℝ) ≤
          (η / 2) * ((m q : ℝ) * (L : ℝ) ^ 5) := by
        intro q hq
        simp only [heavy, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] at hq
        exact le_of_lt hq
      calc ∑ q ∈ heavyᶜ, ((I.filter (fun v => v.1 = q)).card : ℝ)
          ≤ ∑ q ∈ heavyᶜ, (η / 2) * ((m q : ℝ) * (L : ℝ) ^ 5) := Finset.sum_le_sum hcell
        _ ≤ ∑ q : Q, (η / 2) * ((m q : ℝ) * (L : ℝ) ^ 5) :=
            Finset.sum_le_univ_sum_of_nonneg (fun q => by positivity)
        _ = (η / 2) * ((∑ q : Q, (m q : ℝ)) * (L : ℝ) ^ 5) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
    have htpos : (0 : ℝ) < (∑ q : Q, (m q : ℝ)) * (L : ℝ) ^ 5 := by
      have hM : (0 : ℝ) < ∑ q : Q, (m q : ℝ) := by exact_mod_cast hMpos
      have hL5 : (0 : ℝ) < (L : ℝ) ^ 5 := by positivity
      exact mul_pos hM hL5
    nlinarith
  push Not at hnotind
  rcases hnotind with ⟨q₁, hq₁, q₂, hq₂, hadj⟩
  simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
  have hm1 : (1 : ℝ) ≤ (m q₁ : ℝ) := by exact_mod_cast hm q₁
  have hm2 : (1 : ℝ) ≤ (m q₂ : ℝ) := by exact_mod_cast hm q₂
  have hL5 : (0 : ℝ) ≤ (L : ℝ) ^ 5 := by positivity
  refine ⟨q₁, q₂, hadj, ?_, ?_⟩
  · nlinarith
  · nlinarith

lemma bernoulli_indep_event_le {Q : Type*} [Fintype Q]
    (H : SimpleGraph Q) (m : Q → ℕ) (hm : ∀ q, 0 < m q)
    (L : ℕ) (hL : 1 ≤ L)
    (a₀ η : ℝ) (hη : 0 < η)
    (hIndep : ∀ F : Finset Q, (∀ q₁ ∈ F, ∀ q₂ ∈ F, ¬ H.Adj q₁ q₂) →
      (∑ q ∈ F, (m q : ℝ)) ≤ a₀ * (∑ q : Q, (m q : ℝ)))
    (hMpos : 0 < ∑ q : Q, m q)
    (I : Finset (BlowupVertex m L))
    (hI : (a₀ + η) * ((∑ q : Q, (m q : ℝ)) * (L : ℝ) ^ 5) ≤ (I.card : ℝ)) :
    let p : ℝ := 1 / (L : ℝ) ^ 4
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL1
      exact div_le_one_of_le₀ hL4 (by positivity)
    let μ := piWithDec (fun _ : Sym2 (BlowupVertex m L) => FiniteProb.bernoulli p hp0 hp1)
    μ.event (fun ω => (bernoulliGraph H m L ω).IsIndepSet (I : Set (BlowupVertex m L))) ≤
      Real.exp (-(η ^ 2 / 4) * (L : ℝ) ^ 6) := by
  intro p hp0 hp1 μ
  rcases bernoulli_heavy_cells H m hm L (by omega) a₀ η hη hIndep hMpos I hI with
    ⟨q₁, q₂, hadj, hI1, hI2⟩
  let I₁ := I.filter (fun v => v.1 = q₁)
  let I₂ := I.filter (fun v => v.1 = q₂)
  let E : Finset (Sym2 (BlowupVertex m L)) := (I₁ ×ˢ I₂).image (fun uv => s(uv.1, uv.2))
  have hqne : q₁ ≠ q₂ := H.ne_of_adj hadj
  have hEcard : E.card = I₁.card * I₂.card := by
    rw [← Finset.card_product]
    refine Finset.card_image_of_injOn (fun x hx y hy hxy => ?_)
    simp only [I₁, I₂, Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hx hy
    rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have : q₁ = q₂ := by rw [← hx.1.2, h1, hy.2.2]
      exact hqne this
  have hle_ev : μ.event (fun ω => (bernoulliGraph H m L ω).IsIndepSet (I : Set (BlowupVertex m L))) ≤
      μ.event (fun ω => ∀ e ∈ E, ω e = false) := by
    refine FiniteProb.event_le_of_imp μ (fun ω hind e he => ?_)
    simp only [E, Finset.mem_image, Finset.mem_product, I₁, I₂, Finset.mem_filter] at he
    rcases he with ⟨⟨u, v⟩, ⟨⟨huI, huq⟩, ⟨hvI, hvq⟩⟩, rfl⟩
    cases hval : ω s(u, v)
    · rfl
    · exfalso
      have huv : u ≠ v := fun h => hqne (by rw [← huq, h, hvq])
      have hnot := hind huI hvI huv
      exact hnot ⟨by rw [huq, hvq]; exact hadj, hval⟩
  have hev := bernoulliPi_all_eq p hp0 hp1 E false
  simp only [FiniteProb.bernoulli, Bool.false_eq_true, ↓reduceIte] at hev
  have hEbound : (η ^ 2 / 4) * (L : ℝ) ^ 10 ≤ (E.card : ℝ) := by
    rw [hEcard]
    push_cast
    have h1 : 0 ≤ (η / 2) * (L : ℝ) ^ 5 := by positivity
    nlinarith
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hexp_le : -(E.card : ℝ) * p ≤ -(η ^ 2 / 4) * (L : ℝ) ^ 6 := by
    have hL4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
    have hmul : (η ^ 2 / 4) * (L : ℝ) ^ 6 ≤ (E.card : ℝ) * p := by
      have : (η ^ 2 / 4) * (L : ℝ) ^ 6 = ((η ^ 2 / 4) * (L : ℝ) ^ 10) * p := by
        dsimp only [p]
        field_simp [ne_of_gt hLpos]
      rw [this]
      exact mul_le_mul_of_nonneg_right hEbound hp0
    linarith
  calc μ.event (fun ω => (bernoulliGraph H m L ω).IsIndepSet (I : Set (BlowupVertex m L)))
      ≤ (1 - p) ^ E.card := le_trans hle_ev (le_of_eq hev)
    _ ≤ Real.exp (-(E.card : ℝ) * p) := one_sub_pow_le_exp hp1 E.card
    _ ≤ Real.exp (-(η ^ 2 / 4) * (L : ℝ) ^ 6) := Real.exp_le_exp.mpr hexp_le

lemma eventually_exists_good_bernoulli {Q : Type*} [Fintype Q]
    (H : SimpleGraph Q) (m : Q → ℕ) (hm : ∀ q, 0 < m q)
    (hMpos : 0 < ∑ q : Q, m q)
    (a₀ η ε : ℝ) (hη : 0 < η) (hε : 0 < ε)
    (hIndep : ∀ F : Finset Q, (∀ q₁ ∈ F, ∀ q₂ ∈ F, ¬ H.Adj q₁ q₂) →
      (∑ q ∈ F, (m q : ℝ)) ≤ a₀ * (∑ q : Q, (m q : ℝ))) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ ω : Sym2 (BlowupVertex m L) → Bool,
        let G := bernoulliGraph H m L ω
        ((cleanupVertices G).card : ℝ) < ε * ((∑ q : Q, (m q : ℝ)) * (L : ℝ) ^ 5) ∧
        ∀ I : Finset (BlowupVertex m L), G.IsIndepSet (I : Set (BlowupVertex m L)) →
          (I.card : ℝ) < (a₀ + η) * ((∑ q : Q, (m q : ℝ)) * (L : ℝ) ^ 5) := by
  let M : ℝ := ∑ q : Q, (m q : ℝ)
  have hM : 0 < M := by
    dsimp only [M]
    exact_mod_cast hMpos
  let L₁ : ℕ := Nat.ceil (4 * (M ^ 2 + M ^ 3) / ε) + 1
  let L₂ : ℕ := Nat.ceil (4 * (M + 1) / η ^ 2) + 1
  refine ⟨max L₁ L₂, fun L hL => ?_⟩
  have hL1 : (L₁ : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hL
  have hL2 : (L₂ : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hL
  have hL_ge1 : 1 ≤ L := by
    have : 1 ≤ L₁ := Nat.succ_le_succ (Nat.zero_le _)
    exact le_trans this (le_trans (le_max_left _ _) hL)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLreal1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
  let p : ℝ := 1 / (L : ℝ) ^ 4
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hLreal1
    exact div_le_one_of_le₀ hL4 (by positivity)
  let μ := piWithDec (fun _ : Sym2 (BlowupVertex m L) => FiniteProb.bernoulli p hp0 hp1)
  let t : ℝ := M * (L : ℝ) ^ 5
  have htpos : 0 < t := by positivity
  have hcardV : (Fintype.card (BlowupVertex m L) : ℝ) = t := by
    rw [card_blowupVertex]
    push_cast
    rfl
  let BadClean : (Sym2 (BlowupVertex m L) → Bool) → Prop :=
    fun ω => ε * t ≤ ((cleanupVertices (bernoulliGraph H m L ω)).card : ℝ)
  let LargeSets : Finset (Finset (BlowupVertex m L)) :=
    Finset.univ.filter (fun I => (a₀ + η) * t ≤ (I.card : ℝ))
  let BadIndep : (Sym2 (BlowupVertex m L) → Bool) → Prop :=
    fun ω => ∃ I ∈ LargeSets,
      (bernoulliGraph H m L ω).IsIndepSet (I : Set (BlowupVertex m L))
  have hBadClean : μ.event BadClean ≤ 1 / 4 := by
    have hmk := FiniteProb.markov μ
      (f := fun ω => ((cleanupVertices (bernoulliGraph H m L ω)).card : ℝ))
      (fun _ => Nat.cast_nonneg _) (mul_pos hε htpos)
    have hexp : μ.expect (fun ω => ((cleanupVertices (bernoulliGraph H m L ω)).card : ℝ)) ≤
        (t * p) ^ 3 + (t * p) ^ 4 := by
      have h1 : μ.expect (fun ω => ((cleanupVertices (bernoulliGraph H m L ω)).card : ℝ)) ≤
          μ.expect (fun ω => ((orderedTri (bernoulliGraph H m L ω)).card : ℝ) +
            ((orderedC4 (bernoulliGraph H m L ω)).card : ℝ)) := by
        refine FiniteProb.expect_mono μ (fun ω => ?_)
        exact_mod_cast cleanupVertices_card_le (bernoulliGraph H m L ω)
      rw [FiniteProb.expect_add] at h1
      have htri := bernoulli_expected_orderedTri_le H m L p hp0 hp1
      have hc4 := bernoulli_expected_orderedC4_le H m L p hp0 hp1
      rw [hcardV] at htri hc4
      linarith
    have htp : t * p = M * (L : ℝ) := by
      dsimp only [t, p]
      field_simp [ne_of_gt hLpos]
    have hnum : ((t * p) ^ 3 + (t * p) ^ 4) / (ε * t) ≤ 1 / 4 := by
      rw [htp]
      have hratio : ((M * (L : ℝ)) ^ 3 + (M * (L : ℝ)) ^ 4) / (ε * t) =
          (M ^ 2 / (L : ℝ) ^ 2 + M ^ 3 / (L : ℝ)) / ε := by
        dsimp only [t]
        field_simp [ne_of_gt hM, ne_of_gt hLpos, ne_of_gt hε]
      rw [hratio]
      have hL2_ge : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      have hdiv1 : M ^ 2 / (L : ℝ) ^ 2 ≤ M ^ 2 / (L : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg M) hLpos hL2_ge
      have hsum_le : (M ^ 2 / (L : ℝ) ^ 2 + M ^ 3 / (L : ℝ)) / ε ≤
          (M ^ 2 + M ^ 3) / (ε * (L : ℝ)) := by
        have hstep : M ^ 2 / (L : ℝ) ^ 2 + M ^ 3 / (L : ℝ) ≤ (M ^ 2 + M ^ 3) / (L : ℝ) := by
          rw [add_div]
          linarith
        have := div_le_div_of_nonneg_right hstep (le_of_lt hε)
        rwa [div_div, mul_comm (L : ℝ) ε] at this
      have hLceil : 4 * (M ^ 2 + M ^ 3) / ε ≤ (L : ℝ) := by
        have hc : 4 * (M ^ 2 + M ^ 3) / ε ≤ (Nat.ceil (4 * (M ^ 2 + M ^ 3) / ε) : ℝ) :=
          Nat.le_ceil _
        have : (Nat.ceil (4 * (M ^ 2 + M ^ 3) / ε) : ℝ) ≤ (L₁ : ℝ) := by
          dsimp only [L₁]; push_cast; linarith
        linarith
      have hbound : (M ^ 2 + M ^ 3) / (ε * (L : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (mul_pos hε hLpos) (by norm_num : (0 : ℝ) < 4)]
        have := (div_le_iff₀ hε).mp hLceil
        linarith
      exact le_trans hsum_le hbound
    exact le_trans hmk (le_trans (div_le_div_of_nonneg_right hexp (le_of_lt (mul_pos hε htpos))) hnum)
  have hBadIndep : μ.event BadIndep < 1 / 2 := by
    have hunion := FiniteProb.event_exists_le μ LargeSets
      (fun I ω => (bernoulliGraph H m L ω).IsIndepSet (I : Set (BlowupVertex m L)))
    have hterm : ∀ I ∈ LargeSets,
        μ.event (fun ω => (bernoulliGraph H m L ω).IsIndepSet (I : Set (BlowupVertex m L))) ≤
          Real.exp (-(η ^ 2 / 4) * (L : ℝ) ^ 6) := by
      intro I hI
      simp only [LargeSets, Finset.mem_filter, Finset.mem_univ, true_and] at hI
      exact bernoulli_indep_event_le H m hm L hL_ge1 a₀ η hη hIndep hMpos I hI
    have hsum_le : μ.event BadIndep ≤
        (LargeSets.card : ℝ) * Real.exp (-(η ^ 2 / 4) * (L : ℝ) ^ 6) := by
      refine le_trans hunion ?_
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_ls : (LargeSets.card : ℝ) ≤ Real.exp t := by
      have h1 : LargeSets.card ≤ Fintype.card (Finset (BlowupVertex m L)) :=
        Finset.card_le_univ _
      rw [Fintype.card_finset] at h1
      have h2 : (LargeSets.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card (BlowupVertex m L)) := by
        exact_mod_cast h1
      have h3 := two_pow_le_exp (Fintype.card (BlowupVertex m L))
      rw [hcardV] at h3
      exact le_trans h2 h3
    have hexp_prod : Real.exp t * Real.exp (-(η ^ 2 / 4) * (L : ℝ) ^ 6) ≤ Real.exp (-1) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hLceil : 4 * (M + 1) / η ^ 2 ≤ (L : ℝ) := by
        have hc : 4 * (M + 1) / η ^ 2 ≤ (Nat.ceil (4 * (M + 1) / η ^ 2) : ℝ) := Nat.le_ceil _
        have : (Nat.ceil (4 * (M + 1) / η ^ 2) : ℝ) ≤ (L₂ : ℝ) := by
          dsimp only [L₂]; push_cast; linarith
        linarith
      have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
      have hmul : 4 * (M + 1) ≤ (L : ℝ) * η ^ 2 := (div_le_iff₀ hη2).mp hLceil
      have hL5_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ 5 := one_le_pow₀ hLreal1
      have hstep : M - (η ^ 2 / 4) * (L : ℝ) ≤ -1 := by linarith
      have hstep2 : (M - (η ^ 2 / 4) * (L : ℝ)) * (L : ℝ) ^ 5 ≤ -1 * (L : ℝ) ^ 5 :=
        mul_le_mul_of_nonneg_right hstep (by positivity)
      have hstep3 : -1 * (L : ℝ) ^ 5 ≤ -1 := by linarith
      dsimp only [t]
      linarith
    calc μ.event BadIndep
        ≤ (LargeSets.card : ℝ) * Real.exp (-(η ^ 2 / 4) * (L : ℝ) ^ 6) := hsum_le
      _ ≤ Real.exp t * Real.exp (-(η ^ 2 / 4) * (L : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_right hcard_ls (le_of_lt (Real.exp_pos _))
      _ ≤ Real.exp (-1) := hexp_prod
      _ < 1 / 2 := exp_neg_one_lt_half
  have hlt1 : μ.event (fun ω => BadClean ω ∨ BadIndep ω) < 1 := by
    have hor := FiniteProb.event_or_le μ BadClean BadIndep
    linarith
  rcases FiniteProb.exists_outside_event μ hlt1 with ⟨ω, hω⟩
  push Not at hω
  refine ⟨ω, ?_, ?_⟩
  · exact lt_of_not_ge hω.1
  · intro I hIind
    by_contra hge
    push Not at hge
    apply hω.2
    exact ⟨I, by
      simp only [LargeSets, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hge, hIind⟩

/-! ## Module 5 (continued): Weighted Turan and Side B Random Matching Cover -/

lemma weighted_turan_aux {B : Type*} [DecidableEq B] (H : SimpleGraph B)
    (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) :
    ∀ k : ℕ, ∀ S : Finset B,
      (∀ T : Finset B, T ⊆ S → H.IsIndepSet (T : Set B) → T.card ≤ k) →
      (∑ v ∈ S, w v) ^ 2 ≤
        (k : ℝ) * ∑ v ∈ S, w v * (w v + ∑ u ∈ S, if H.Adj v u then w u else 0) := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have hEmpty : S = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨v, hv⟩
      have hind : H.IsIndepSet (({v} : Finset B) : Set B) := by
        intro x hx y hy hxy
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      have hle := hS {v} (Finset.singleton_subset_iff.mpr hv) hind
      simp at hle
    simp [hEmpty]
  | succ k ih =>
    intro S hS
    by_cases hEmpty : S = ∅
    · simp [hEmpty]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      let D : Finset B → B → ℝ := fun T v => w v + ∑ u ∈ T, if H.Adj v u then w u else 0
      rcases Finset.exists_min_image S (D S) hne with ⟨v₀, hv₀S, hmin⟩
      let S' : Finset B := S.filter (fun u => u ≠ v₀ ∧ ¬ H.Adj v₀ u)
      let R : Finset B := S \ S'
      have hS'sub : S' ⊆ S := Finset.filter_subset _ S
      have hdisj : Disjoint S' R := Finset.disjoint_sdiff
      have hunion : S' ∪ R = S := Finset.union_sdiff_of_subset hS'sub
      have hS'ind : ∀ T : Finset B, T ⊆ S' → H.IsIndepSet (T : Set B) → T.card ≤ k := by
        intro T hTS' hTind
        have hv₀not : v₀ ∉ T := by
          intro hmem
          have hmem' := hTS' hmem
          simp [S'] at hmem'
        have hins_sub : insert v₀ T ⊆ S :=
          Finset.insert_subset_iff.mpr ⟨hv₀S, Finset.Subset.trans hTS' hS'sub⟩
        have hins_ind : H.IsIndepSet ((insert v₀ T : Finset B) : Set B) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hxT <;> rcases hy with rfl | hyT
          · exact absurd rfl hxy
          · have hmem' := hTS' hyT
            simp only [S', Finset.mem_filter] at hmem'
            exact hmem'.2.2
          · have hmem' := hTS' hxT
            simp only [S', Finset.mem_filter] at hmem'
            intro hadj
            exact hmem'.2.2 (H.symm.symm _ _ hadj)
          · exact hTind hxT hyT hxy
        have hle := hS (insert v₀ T) hins_sub hins_ind
        rw [Finset.card_insert_of_notMem hv₀not] at hle
        omega
      have hIH := ih S' hS'ind
      have hReq : R = insert v₀ (S.filter (fun u => H.Adj v₀ u)) := by
        ext u
        simp only [R, S', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨huS, hnot⟩
          by_cases huv : u = v₀
          · exact Or.inl huv
          · right
            refine ⟨huS, ?_⟩
            by_contra hnadj
            exact hnot ⟨huS, huv, hnadj⟩
        · rintro (rfl | ⟨huS, hadj⟩)
          · exact ⟨hv₀S, fun h => h.2.1 rfl⟩
          · exact ⟨huS, fun h => h.2.2 hadj⟩
      have hsumR : ∑ v ∈ R, w v = D S v₀ := by
        rw [hReq, Finset.sum_insert]
        · dsimp only [D]
          congr 1
          rw [Finset.sum_filter]
        · simp only [Finset.mem_filter, not_and]
          intro _ hadj
          exact H.loopless.irrefl v₀ hadj
      let W' : ℝ := ∑ v ∈ S', w v
      let Δ : ℝ := D S v₀
      let Q' : ℝ := ∑ v ∈ S', w v * D S' v
      let Q : ℝ := ∑ v ∈ S, w v * D S v
      have hWsum : ∑ v ∈ S, w v = W' + Δ := by
        rw [← hunion, Finset.sum_union hdisj, hsumR]
      have hQsplit : Q = ∑ v ∈ S', w v * D S v + ∑ v ∈ R, w v * D S v := by
        dsimp only [Q]
        rw [← hunion, Finset.sum_union hdisj]
      have hQ'_le : Q' ≤ ∑ v ∈ S', w v * D S v := by
        refine Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left ?_ (hw v))
        dsimp only [D]
        exact add_le_add le_rfl
          (Finset.sum_le_sum_of_subset_of_nonneg hS'sub
            (fun u _ _ => by split_ifs <;> [exact hw u; exact le_rfl]))
      have hΔsq : Δ ^ 2 ≤ ∑ v ∈ R, w v * D S v := by
        have h1 : ∑ v ∈ R, w v * Δ ≤ ∑ v ∈ R, w v * D S v := by
          refine Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left ?_ (hw v))
          exact hmin v (Finset.mem_sdiff.mp hv).1
        rw [← Finset.sum_mul, hsumR] at h1
        linarith
      have hQdiff : Δ ^ 2 ≤ Q - Q' := by linarith
      have hQ'_nonneg : 0 ≤ Q' := by
        refine Finset.sum_nonneg (fun v _ => mul_nonneg (hw v) ?_)
        exact add_nonneg (hw v) (Finset.sum_nonneg (fun u _ => by split_ifs <;> [exact hw u; exact le_rfl]))
      rw [hWsum]
      change (W' + Δ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * Q
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hW'0 : W' = 0 := by
          have : W' ^ 2 ≤ 0 := by simpa [W', Q'] using hIH
          nlinarith [sq_nonneg W']
        rw [hW'0]
        push_cast
        linarith
      · have hkreal : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
        have hsq : 0 ≤ (W' - (k : ℝ) * Δ) ^ 2 := sq_nonneg _
        have hIH' : W' ^ 2 ≤ (k : ℝ) * Q' := hIH
        have h1 : ((k : ℝ) + 1) * W' ^ 2 ≤ ((k : ℝ) + 1) * ((k : ℝ) * Q') :=
          mul_le_mul_of_nonneg_left hIH' (by linarith)
        have h2 : (k : ℝ) * ((k : ℝ) + 1) * Δ ^ 2 ≤ (k : ℝ) * ((k : ℝ) + 1) * (Q - Q') :=
          mul_le_mul_of_nonneg_left hQdiff (by positivity)
        have hmul : (k : ℝ) * (W' + Δ) ^ 2 ≤ (k : ℝ) * (((k + 1 : ℕ) : ℝ) * Q) := by
          push_cast
          linarith [hsq, h1, h2]
        exact le_of_mul_le_mul_left hmul hkreal

lemma weighted_turan {B : Type*} [Fintype B] (H : SimpleGraph B)
    (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) :
    (∑ v : B, w v) ^ 2 ≤
      (H.indepNum : ℝ) *
        (∑ v : B, (w v) ^ 2 + ∑ u : B, ∑ v : B, if H.Adj u v then w u * w v else 0) := by
  have haux := weighted_turan_aux H w hw H.indepNum Finset.univ (fun T _ hT =>
    SimpleGraph.IsIndepSet.card_le_indepNum hT)
  have hrhs : ∑ v : B, w v * (w v + ∑ u : B, if H.Adj v u then w u else 0) =
      ∑ v : B, (w v) ^ 2 + ∑ u : B, ∑ v : B, if H.Adj u v then w u * w v else 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← sq, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    split_ifs <;> ring
  rwa [hrhs] at haux

lemma mul_pred_descFactorial (u n : ℕ) :
    u * (u - 1).descFactorial n = u.descFactorial (n + 1) := by
  cases u with
  | zero => simp [Nat.descFactorial_succ]
  | succ m =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, ← ih]
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub]
      ring

lemma descFactorial_mul_factorial_sub (F : ℕ) :
    ∀ k : ℕ, k ≤ F → F.descFactorial k * (F - k).factorial = F.factorial := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Nat.descFactorial_succ]
    have h1 : (F - k) * (F - (k + 1)).factorial = (F - k).factorial := by
      have hsub : F - k = (F - (k + 1)) + 1 := by omega
      conv_rhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub]
    calc (F - k) * F.descFactorial k * (F - (k + 1)).factorial
        = F.descFactorial k * ((F - k) * (F - (k + 1)).factorial) := by ring
      _ = F.descFactorial k * (F - k).factorial := by rw [h1]
      _ = F.factorial := ih (by omega)

lemma perm_maps_into_card_aux :
    ∀ n : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α] (S U : Finset α),
      S.card = n →
      (Finset.univ.filter (fun π : Equiv.Perm α => ∀ x ∈ S, π x ∈ U)).card =
        U.card.descFactorial n * (Fintype.card α - n).factorial := by
  intro n
  induction n with
  | zero =>
    intro α _ _ S U hScard
    rw [Finset.card_eq_zero] at hScard
    subst hScard
    simp [Fintype.card_perm]
  | succ k ih =>
    intro α _ _ S U hScard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hSne with ⟨a, haS⟩
    let S₀ : Finset α := S.erase a
    have hS₀card : S₀.card = k := by
      dsimp only [S₀]
      rw [Finset.card_erase_of_mem haS]
      omega
    have haNot : a ∉ S₀ := Finset.notMem_erase a S
    let A : α → Finset (Equiv.Perm α) := fun y =>
      Finset.univ.filter (fun π : Equiv.Perm α => π a = y ∧ ∀ x ∈ S₀, π x ∈ U)
    have hbi : Finset.univ.filter (fun π : Equiv.Perm α => ∀ x ∈ S, π x ∈ U) =
        U.biUnion A := by
      ext π
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h
        refine ⟨π a, h a haS, rfl, fun x hx => h x (Finset.mem_of_mem_erase hx)⟩
      · rintro ⟨y, hyU, hπa, hS₀⟩ x hx
        by_cases hxa : x = a
        · subst hxa; rwa [hπa]
        · exact hS₀ x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
    have hdisj : (U : Set α).PairwiseDisjoint A := by
      intro y₁ _ y₂ _ hne
      change Disjoint (A y₁) (A y₂)
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
    rw [hbi, Finset.card_biUnion hdisj]
    have hterm : ∀ y ∈ U,
        (A y).card = (U.card - 1).descFactorial k * (Fintype.card α - (k + 1)).factorial := by
      intro y hyU
      let α' := {x : α // x ≠ a}
      let S' : Finset α' := Finset.univ.filter (fun x : α' => x.1 ∈ S₀)
      let U' : Finset α' := Finset.univ.filter (fun x : α' => Equiv.swap a y x.1 ∈ U)
      have hα'card : Fintype.card α' = Fintype.card α - 1 := by
        dsimp only [α']
        rw [Fintype.card_subtype_compl (p := fun x : α => x = a)]
        simp
      have hS'card : S'.card = k := by
        rw [← hS₀card]
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact hx
        · intro x₁ _ x₂ _ h
          exact Subtype.ext h
        · intro x hx
          have hne : x ≠ a := fun h => haNot (h ▸ hx)
          exact ⟨⟨x, hne⟩, by simp [S', hx], rfl⟩
      have hU'card : U'.card = U.card - 1 := by
        have herase : (U.erase y).card = U.card - 1 := Finset.card_erase_of_mem hyU
        rw [← herase]
        refine Finset.card_bij (fun x _ => Equiv.swap a y x.1) ?_ ?_ ?_
        · intro x hx
          simp only [U', Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine Finset.mem_erase.mpr ⟨?_, hx⟩
          intro heq
          have hinj := (Equiv.swap a y).injective
          have hxa : x.1 = a := hinj (by simpa [Equiv.swap_apply_left] using heq)
          exact x.2 hxa
        · intro x₁ _ x₂ _ h
          exact Subtype.ext ((Equiv.swap a y).injective h)
        · intro z hz
          rcases Finset.mem_erase.mp hz with ⟨hzy, hzU⟩
          have hwne : Equiv.swap a y z ≠ a := by
            intro h
            have h' : Equiv.swap a y z = Equiv.swap a y y := by
              rw [Equiv.swap_apply_right]; exact h
            exact hzy ((Equiv.swap a y).injective h')
          refine ⟨⟨Equiv.swap a y z, hwne⟩, ?_, by simp⟩
          simp only [U', Finset.mem_filter, Finset.mem_univ, true_and]
          simpa using hzU
      have hA_eq : (A y).card =
          (Finset.univ.filter (fun σ : Equiv.Perm α' => ∀ x ∈ S', σ x ∈ U')).card := by
        symm
        refine Finset.card_bij
          (fun σ _ => Equiv.swap a y * Equiv.Perm.ofSubtype σ) ?_ ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simp)]
            exact Equiv.swap_apply_left a y
          · intro x hxS₀
            have hne : x ≠ a := fun h => haNot (h ▸ hxS₀)
            have hxS' : (⟨x, hne⟩ : α') ∈ S' := by simp [S', hxS₀]
            have hσx := hσ ⟨x, hne⟩ hxS'
            simp only [U', Finset.mem_filter, Finset.mem_univ, true_and] at hσx
            rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_coe σ ⟨x, hne⟩]
            exact hσx
        · intro σ₁ _ σ₂ _ h
          have h1 : Equiv.Perm.ofSubtype σ₁ = Equiv.Perm.ofSubtype σ₂ := mul_left_cancel h
          ext ⟨x, hx⟩
          rw [← Equiv.Perm.ofSubtype_apply_coe σ₁ ⟨x, hx⟩,
            ← Equiv.Perm.ofSubtype_apply_coe σ₂ ⟨x, hx⟩]
          exact congrArg (fun f : Equiv.Perm α => f x) h1
        · intro π hπ
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
          let τ : Equiv.Perm α := Equiv.swap a y * π
          have hτa : τ a = a := by
            simp [τ, Equiv.Perm.mul_apply, hπ.1]
          have hτpres : ∀ x : α, (τ x ≠ a) ↔ (x ≠ a) := by
            intro x
            constructor
            · intro h hxa; subst hxa; exact h hτa
            · intro h hτx; exact h (τ.injective (hτx.trans hτa.symm))
          let σ : Equiv.Perm α' := Equiv.Perm.subtypePerm τ hτpres
          have hof : Equiv.Perm.ofSubtype σ = τ := by
            ext x
            by_cases hxa : x = a
            · subst hxa
              rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simp), hτa]
            · change (Equiv.Perm.ofSubtype σ) (⟨x, hxa⟩ : α').1 = τ x
              rw [Equiv.Perm.ofSubtype_apply_coe]
              rfl
          refine ⟨σ, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro x hxS'
            simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hxS'
            simp only [U', Finset.mem_filter, Finset.mem_univ, true_and]
            change Equiv.swap a y (τ x.1) ∈ U
            have hinv : Equiv.swap a y (τ x.1) = π x.1 := by
              simp [τ, Equiv.Perm.mul_apply]
            rw [hinv]
            exact hπ.2 x.1 hxS'
          · rw [hof]
            ext x
            simp [τ]
      rw [hA_eq, ih S' U' hS'card, hU'card, hα'card, Nat.sub_sub, add_comm 1 k]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ← mul_assoc,
      mul_pred_descFactorial]

lemma perm_hit_prob {F : ℕ} (hF : 0 < F) (a c : Fin F) :
    (FiniteProb.uniform (Equiv.Perm (Fin F))).event (fun π => π a = c) = (F : ℝ)⁻¹ := by
  unfold FiniteProb.event FiniteProb.expect FiniteProb.uniform
  dsimp only
  rw [← Finset.mul_sum]
  trans ((Fintype.card (Equiv.Perm (Fin F)) : ℝ)⁻¹ *
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin F) => π a = c)).card : ℝ))
  · congr 1
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    by_cases hπ : π a = c
    · simp [hπ]
    · simp [hπ]
  · have hfilt : (Finset.univ.filter (fun π : Equiv.Perm (Fin F) => π a = c)).card =
        (F - 1).factorial := by
      have h := perm_maps_into_card_aux 1 ({a} : Finset (Fin F)) ({c} : Finset (Fin F)) (by simp)
      simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, Nat.descFactorial_one,
        one_mul, Fintype.card_fin] at h
      exact h
    have hcard : Fintype.card (Equiv.Perm (Fin F)) = F.factorial := by
      simp [Fintype.card_perm]
    rw [hfilt, hcard]
    have hfac : F.factorial = F * (F - 1).factorial := by
      cases F with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    rw [hfac]
    push_cast
    have hFne : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfacne : ((F - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hFne, hfacne]

lemma perm_inv_hit_prob {F : ℕ} (hF : 0 < F) (a c : Fin F) :
    (FiniteProb.uniform (Equiv.Perm (Fin F))).event (fun π => π⁻¹ a = c) = (F : ℝ)⁻¹ := by
  have heq : (fun π : Equiv.Perm (Fin F) => π⁻¹ a = c) = (fun π => π c = a) := by
    funext π
    exact propext ⟨fun h => by rw [← h]; exact π.apply_symm_apply a,
      fun h => by rw [← h]; exact π.symm_apply_apply c⟩
  rw [heq]
  exact perm_hit_prob hF c a

lemma descFactorial_div_le_pow (u F : ℕ) (hF : 0 < F) (huF : u ≤ F) :
    ∀ k : ℕ, k ≤ u →
      (u.descFactorial k : ℝ) / (F.descFactorial k : ℝ) ≤ ((u : ℝ) / (F : ℝ)) ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hku
    have hFpos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr hF
    have hFkpos : (0 : ℝ) < ((F - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ']
    push_cast
    rw [mul_div_mul_comm]
    have hstep : ((u - k : ℕ) : ℝ) / ((F - k : ℕ) : ℝ) ≤ (u : ℝ) / (F : ℝ) := by
      rw [div_le_div_iff₀ hFkpos hFpos]
      have h1 : (u - k) * F ≤ u * (F - k) := by
        have hku' : k ≤ u := by omega
        have hkF' : k ≤ F := by omega
        zify [hku', hkF']
        nlinarith
      exact_mod_cast h1
    have hIH := ih (by omega)
    exact mul_le_mul hstep hIH (by positivity) (by positivity)

lemma ite_dec_eq {P : Prop} {α : Type*} (d₁ d₂ : Decidable P) (a b : α) :
    @ite α P d₁ a b = @ite α P d₂ a b := by
  cases Subsingleton.elim d₁ d₂
  rfl

lemma perm_avoid_prob_le {F : ℕ} (hF : 0 < F) (S T : Finset (Fin F)) :
    (FiniteProb.uniform (Equiv.Perm (Fin F))).event (fun π => ∀ x ∈ S, π x ∉ T) ≤
      Real.exp (-((S.card : ℝ) * (T.card : ℝ) / (F : ℝ))) := by
  let U : Finset (Fin F) := Tᶜ
  have hUcard : U.card = F - T.card := by
    simp [U, Finset.card_compl, Fintype.card_fin]
  have hcard_eq : (Finset.univ.filter (fun π : Equiv.Perm (Fin F) => ∀ x ∈ S, π x ∉ T)).card =
      U.card.descFactorial S.card * (F - S.card).factorial := by
    have h1 := perm_maps_into_card_aux S.card S U rfl
    simp only [Fintype.card_fin] at h1
    rw [← h1]
    congr 1
    ext π
    simp [U]
  have hev : (FiniteProb.uniform (Equiv.Perm (Fin F))).event (fun π => ∀ x ∈ S, π x ∉ T) =
      ((U.card.descFactorial S.card * (F - S.card).factorial : ℕ) : ℝ) / (F.factorial : ℝ) := by
    unfold FiniteProb.event FiniteProb.expect FiniteProb.uniform
    dsimp only
    rw [← Finset.mul_sum]
    trans ((Fintype.card (Equiv.Perm (Fin F)) : ℝ)⁻¹ *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin F) => ∀ x ∈ S, π x ∉ T)).card : ℝ))
    · congr 1
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl (fun π _ => ite_dec_eq _ _ _ _)
    · rw [hcard_eq, Fintype.card_perm, Fintype.card_fin]
      ring
  rw [hev]
  by_cases hSU : S.card ≤ U.card
  · have hSF : S.card ≤ F := le_trans hSU (by rw [hUcard]; omega)
    have hfac : F.factorial = F.descFactorial S.card * (F - S.card).factorial :=
      (descFactorial_mul_factorial_sub F S.card hSF).symm
    have hratio : ((U.card.descFactorial S.card * (F - S.card).factorial : ℕ) : ℝ) /
        (F.factorial : ℝ) =
        (U.card.descFactorial S.card : ℝ) / (F.descFactorial S.card : ℝ) := by
      rw [hfac]
      push_cast
      have hne : ((F - S.card).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne]
    rw [hratio]
    have hUleF : U.card ≤ F := by rw [hUcard]; omega
    have h1 := descFactorial_div_le_pow U.card F hF hUleF S.card hSU
    have hTleF : T.card ≤ F := by
      have := Finset.card_le_univ T
      simpa [Fintype.card_fin] using this
    have hUreal : (U.card : ℝ) / (F : ℝ) = 1 - (T.card : ℝ) / (F : ℝ) := by
      rw [hUcard, Nat.cast_sub hTleF]
      have hFne : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hFne]
    have hTdiv : (T.card : ℝ) / (F : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr hF)]
      exact_mod_cast hTleF
    calc (U.card.descFactorial S.card : ℝ) / (F.descFactorial S.card : ℝ)
        ≤ ((U.card : ℝ) / (F : ℝ)) ^ S.card := h1
      _ = (1 - (T.card : ℝ) / (F : ℝ)) ^ S.card := by rw [hUreal]
      _ ≤ Real.exp (-(S.card : ℝ) * ((T.card : ℝ) / (F : ℝ))) :=
          one_sub_pow_le_exp hTdiv S.card
      _ = Real.exp (-((S.card : ℝ) * (T.card : ℝ) / (F : ℝ))) := by ring_nf
  · have hzero : U.card.descFactorial S.card = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hzero]
    simp only [zero_mul, Nat.cast_zero, zero_div]
    exact le_of_lt (Real.exp_pos _)

lemma piWithDec_event_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, FiniteProb (X i)) (P : ∀ i, X i → Prop) :
    (piWithDec μ).event (fun ω => ∀ i, P i (ω i)) = ∏ i, (μ i).event (P i) := by
  unfold FiniteProb.event FiniteProb.expect piWithDec
  dsimp only
  trans (∑ ω : ∀ i, X i, ∏ i : ι, ((μ i).weight (ω i) * if P i (ω i) then (1 : ℝ) else 0))
  · refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [Finset.prod_mul_distrib]
    congr 1
    split_ifs with hall
    · symm
      refine Finset.prod_eq_one (fun i _ => ?_)
      simp [hall i]
    · push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hi₀]
  · rw [← Fintype.prod_sum (fun i x => (μ i).weight x * if P i x then (1 : ℝ) else 0)]

lemma piWithDec_expect_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, FiniteProb (X i)) (i₀ : ι) (f : (∀ i, X i) → ℝ) :
    (piWithDec μ).expect f =
      (piWithDec μ).expect (fun ω => (μ i₀).expect (fun x => f (Function.update ω i₀ x))) := by
  unfold FiniteProb.expect piWithDec
  dsimp only
  let φ : ((∀ i, X i) × X i₀) ≃ ((∀ i, X i) × X i₀) :=
    { toFun := fun p => (Function.update p.1 i₀ p.2, p.1 i₀)
      invFun := fun p => (Function.update p.1 i₀ p.2, p.1 i₀)
      left_inv := fun ⟨ω, x⟩ => by
        ext i
        · by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi]
        · simp
      right_inv := fun ⟨ω, x⟩ => by
        ext i
        · by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi]
        · simp }
  have h1 : ∑ ω : ∀ i, X i, (∏ i, (μ i).weight (ω i)) *
      ∑ x : X i₀, (μ i₀).weight x * f (Function.update ω i₀ x) =
      ∑ p : (∀ i, X i) × X i₀,
        (∏ i, (μ i).weight (p.1 i)) * (μ i₀).weight p.2 * f (Function.update p.1 i₀ p.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [h1]
  have h2 : ∑ p : (∀ i, X i) × X i₀,
      (∏ i, (μ i).weight (p.1 i)) * (μ i₀).weight p.2 * f (Function.update p.1 i₀ p.2) =
      ∑ p : (∀ i, X i) × X i₀,
        (∏ i, (μ i).weight (p.1 i)) * (μ i₀).weight p.2 * f p.1 := by
    refine Fintype.sum_equiv φ _ _ (fun ⟨ω, x⟩ => ?_)
    dsimp only [φ, Equiv.coe_fn_mk]
    congr 1
    have hprod : (∏ i, (μ i).weight (ω i)) * (μ i₀).weight x =
        (∏ i, (μ i).weight (Function.update ω i₀ x i)) * (μ i₀).weight (ω i₀) := by
      have hl := Finset.mul_prod_erase Finset.univ (fun i => (μ i).weight (ω i)) (Finset.mem_univ i₀)
      have hr := Finset.mul_prod_erase Finset.univ
        (fun i => (μ i).weight (Function.update ω i₀ x i)) (Finset.mem_univ i₀)
      rw [← hl, ← hr]
      simp only [Function.update_self]
      have heq : ∏ i ∈ Finset.univ.erase i₀, (μ i).weight (ω i) =
          ∏ i ∈ Finset.univ.erase i₀, (μ i).weight (Function.update ω i₀ x i) := by
        refine Finset.prod_congr rfl (fun i hi => ?_)
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp [hne]
      rw [heq]
      ring
    exact hprod
  rw [h2, Fintype.sum_prod_type]
  symm
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  have hsum1 : ∑ x : X i₀, (∏ i, (μ i).weight (ω i)) * (μ i₀).weight x * f ω =
      (∏ i, (μ i).weight (ω i)) * f ω * ∑ x : X i₀, (μ i₀).weight x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [hsum1, (μ i₀).sum_one, mul_one]

def DirEdge {B : Type*} [Fintype B] (H : SimpleGraph B)
    (ord : B ≃ Fin (Fintype.card B)) : Finset (B × B) :=
  Finset.univ.filter (fun p => H.Adj p.1 p.2 ∧ ord p.1 < ord p.2)

abbrev DirEdgeIdx {B : Type*} [Fintype B] (H : SimpleGraph B)
    (ord : B ≃ Fin (Fintype.card B)) :=
  {p : B × B // p ∈ DirEdge H ord}

def matchingGraph {B : Type*} [Fintype B] (H : SimpleGraph B)
    (ord : B ≃ Fin (Fintype.card B)) (F : ℕ)
    (ω : DirEdgeIdx H ord → Equiv.Perm (Fin F)) : SimpleGraph (B × Fin F) where
  Adj x y :=
    (∃ h : (x.1, y.1) ∈ DirEdge H ord, ω ⟨(x.1, y.1), h⟩ x.2 = y.2) ∨
    (∃ h : (y.1, x.1) ∈ DirEdge H ord, ω ⟨(y.1, x.1), h⟩ y.2 = x.2)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨hmem, _⟩ | ⟨hmem, _⟩ <;>
    · simp only [DirEdge, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact H.loopless.irrefl x.1 hmem.1⟩

lemma matchingGraph_proj {B : Type*} [Fintype B] (H : SimpleGraph B)
    (ord : B ≃ Fin (Fintype.card B)) (F : ℕ)
    (ω : DirEdgeIdx H ord → Equiv.Perm (Fin F)) {x y : B × Fin F}
    (h : (matchingGraph H ord F ω).Adj x y) : H.Adj x.1 y.1 := by
  rcases h with ⟨hmem, _⟩ | ⟨hmem, _⟩
  · simp only [DirEdge, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.1
  · simp only [DirEdge, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact H.symm.symm _ _ hmem.1

lemma matchingGraph_triangleFree {B : Type*} [Fintype B] (H : SimpleGraph B)
    (ord : B ≃ Fin (Fintype.card B)) (F : ℕ)
    (ω : DirEdgeIdx H ord → Equiv.Perm (Fin F)) (htf : TriangleFree H) :
    TriangleFree (matchingGraph H ord F ω) := by
  intro u v w ⟨h1, h2, h3⟩
  exact htf u.1 v.1 w.1
    ⟨matchingGraph_proj H ord F ω h1, matchingGraph_proj H ord F ω h2,
      matchingGraph_proj H ord F ω h3⟩

lemma matchingGraph_hLeaves {B : Type*} [Fintype B] (H : SimpleGraph B)
    (ord : B ≃ Fin (Fintype.card B)) (F : ℕ)
    (ω : DirEdgeIdx H ord → Equiv.Perm (Fin F)) {b w z : B × Fin F}
    (hbw : (matchingGraph H ord F ω).Adj b w)
    (hbz : (matchingGraph H ord F ω).Adj b z) (hwz : w ≠ z) : w.1 ≠ z.1 := by
  intro heq
  apply hwz
  apply Prod.ext heq
  rcases hbw with ⟨h1, hπ1⟩ | ⟨h1, hπ1⟩ <;> rcases hbz with ⟨h2, hπ2⟩ | ⟨h2, hπ2⟩
  · have hidx : (⟨(b.1, w.1), h1⟩ : DirEdgeIdx H ord) = ⟨(b.1, z.1), h2⟩ := by
      apply Subtype.ext; exact Prod.ext rfl heq
    rw [← hπ1, ← hπ2, hidx]
  · simp only [DirEdge, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [heq] at h1
    exact absurd (lt_trans h1.2 h2.2) (lt_irrefl _)
  · simp only [DirEdge, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [heq] at h1
    exact absurd (lt_trans h1.2 h2.2) (lt_irrefl _)
  · have hidx : (⟨(w.1, b.1), h1⟩ : DirEdgeIdx H ord) = ⟨(z.1, b.1), h2⟩ := by
      apply Subtype.ext; exact Prod.ext heq rfl
    rw [hidx] at hπ1
    exact (ω ⟨(z.1, b.1), h2⟩).injective (hπ1.trans hπ2.symm)

def dirEdgeOfAdj {B : Type*} [Fintype B] (H : SimpleGraph B)
    (ord : B ≃ Fin (Fintype.card B)) (u v : B) (h : H.Adj u v) : DirEdgeIdx H ord :=
  if hlt : ord u < ord v then
    ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hlt⟩⟩
  else
    ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.symm.symm _ _ h,
      lt_of_le_of_ne (not_lt.mp hlt) (fun heq => H.ne_of_adj h (ord.injective heq.symm))⟩⟩

def matchStep {B : Type*} [Fintype B] (H : SimpleGraph B)
    (ord : B ≃ Fin (Fintype.card B)) (F : ℕ)
    (ω : DirEdgeIdx H ord → Equiv.Perm (Fin F))
    (u v : B) (h : H.Adj u v) (y : Fin F) : Fin F :=
  if ord u < ord v then
    ω (dirEdgeOfAdj H ord u v h) y
  else
    (ω (dirEdgeOfAdj H ord u v h))⁻¹ y

lemma dirEdgeOfAdj_eq_iff {B : Type*} [Fintype B] (H : SimpleGraph B)
    (ord : B ≃ Fin (Fintype.card B)) {u₁ v₁ u₂ v₂ : B}
    (h1 : H.Adj u₁ v₁) (h2 : H.Adj u₂ v₂) :
    dirEdgeOfAdj H ord u₁ v₁ h1 = dirEdgeOfAdj H ord u₂ v₂ h2 ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  unfold dirEdgeOfAdj
  split_ifs with hlt1 hlt2 hlt2
  · constructor
    · intro h; left
      have hp := congrArg Subtype.val h
      exact Prod.mk.inj hp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
  · constructor
    · intro h; right
      have hp := congrArg Subtype.val h
      rcases Prod.mk.inj hp with ⟨h1', h2'⟩
      exact ⟨h1', h2'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd hlt1 hlt2
      · rfl
  · constructor
    · intro h; right
      have hp := congrArg Subtype.val h
      rcases Prod.mk.inj hp with ⟨h1', h2'⟩
      exact ⟨h2', h1'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd hlt2 hlt1
      · rfl
  · constructor
    · intro h; left
      have hp := congrArg Subtype.val h
      rcases Prod.mk.inj hp with ⟨h1', h2'⟩
      exact ⟨h2', h1'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · have hne : ord u₁ ≠ ord v₁ := fun heq => H.ne_of_adj h1 (ord.injective heq)
        have hgt1 : ord v₁ < ord u₁ := lt_of_le_of_ne (not_lt.mp hlt1) hne.symm
        exact absurd hgt1 hlt2

lemma matchStep_iff_adj {B : Type*} [Fintype B] (H : SimpleGraph B)
    (ord : B ≃ Fin (Fintype.card B)) (F : ℕ)
    (ω : DirEdgeIdx H ord → Equiv.Perm (Fin F))
    {u v : B} (h : H.Adj u v) (y y' : Fin F) :
    (matchingGraph H ord F ω).Adj (u, y) (v, y') ↔ y' = matchStep H ord F ω u v h y := by
  unfold matchStep
  split_ifs with hlt
  · have hmem0 : (u, v) ∈ DirEdge H ord := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hlt⟩
    have heq0 : dirEdgeOfAdj H ord u v h = ⟨(u, v), hmem0⟩ := by
      unfold dirEdgeOfAdj; simp only [hlt, ↓reduceDIte]
    rw [heq0]
    constructor
    · rintro (⟨_, hπ⟩ | ⟨hmem, _⟩)
      · exact hπ.symm
      · simp only [DirEdge, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact absurd (lt_trans hlt hmem.2) (lt_irrefl _)
    · intro hy'
      left
      exact ⟨hmem0, hy'.symm⟩
  · have hne : ord u ≠ ord v := fun heq => H.ne_of_adj h (ord.injective heq)
    have hgt : ord v < ord u := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hmem0 : (v, u) ∈ DirEdge H ord :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.symm.symm _ _ h, hgt⟩
    have heq0 : dirEdgeOfAdj H ord u v h = ⟨(v, u), hmem0⟩ := by
      unfold dirEdgeOfAdj; simp only [hlt, ↓reduceDIte]
    rw [heq0]
    constructor
    · rintro (⟨hmem, _⟩ | ⟨_, hπ⟩)
      · simp only [DirEdge, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact absurd hmem.2 hlt
      · have hπ' : ω ⟨(v, u), hmem0⟩ y' = y := hπ
        rw [← hπ']
        exact ((ω ⟨(v, u), hmem0⟩).symm_apply_apply y').symm
    · intro hy'
      right
      refine ⟨hmem0, ?_⟩
      rw [hy']
      exact (ω ⟨(v, u), hmem0⟩).apply_symm_apply y

lemma matchStep_update_of_ne {B : Type*} [Fintype B] (H : SimpleGraph B)
    (ord : B ≃ Fin (Fintype.card B)) (F : ℕ)
    (ω : DirEdgeIdx H ord → Equiv.Perm (Fin F))
    {u v : B} (h : H.Adj u v) (y : Fin F) (e : DirEdgeIdx H ord)
    (hne : dirEdgeOfAdj H ord u v h ≠ e) (π : Equiv.Perm (Fin F)) :
    matchStep H ord F (Function.update ω e π) u v h y = matchStep H ord F ω u v h y := by
  unfold matchStep
  rw [Function.update_of_ne hne]

lemma matching_expected_orderedC4_le {B : Type*} [Fintype B] (H : SimpleGraph B)
    (ord : B ≃ Fin (Fintype.card B)) (F : ℕ) (hF : 0 < F) :
    let μ := piWithDec (fun _ : DirEdgeIdx H ord => FiniteProb.uniform (Equiv.Perm (Fin F)))
    μ.expect (fun ω => ((orderedC4 (matchingGraph H ord F ω)).card : ℝ)) ≤
      (Fintype.card B : ℝ) ^ 4 := by
  intro μ
  have hsplit : ∀ ω, ((orderedC4 (matchingGraph H ord F ω)).card : ℝ) ≤
      ∑ b : B × B × B × B, ∑ y₀ : Fin F,
        if h : b.1 ≠ b.2.2.1 ∧ b.2.1 ≠ b.2.2.2 ∧
            H.Adj b.1 b.2.1 ∧ H.Adj b.2.1 b.2.2.1 ∧
            H.Adj b.2.2.1 b.2.2.2 ∧ H.Adj b.2.2.2 b.1 then
          let y₁ := matchStep H ord F ω b.1 b.2.1 h.2.2.1 y₀
          let y₂ := matchStep H ord F ω b.2.1 b.2.2.1 h.2.2.2.1 y₁
          let y₃ := matchStep H ord F ω b.2.2.1 b.2.2.2 h.2.2.2.2.1 y₂
          if matchStep H ord F ω b.2.2.2 b.1 h.2.2.2.2.2 y₃ = y₀ then (1 : ℝ) else 0
        else 0 := by
    intro ω
    let GoodQuad : Finset ((B × B × B × B) × Fin F) :=
      Finset.univ.filter (fun p =>
        ∃ h : p.1.1 ≠ p.1.2.2.1 ∧ p.1.2.1 ≠ p.1.2.2.2 ∧
            H.Adj p.1.1 p.1.2.1 ∧ H.Adj p.1.2.1 p.1.2.2.1 ∧
            H.Adj p.1.2.2.1 p.1.2.2.2 ∧ H.Adj p.1.2.2.2 p.1.1,
          let y₁ := matchStep H ord F ω p.1.1 p.1.2.1 h.2.2.1 p.2
          let y₂ := matchStep H ord F ω p.1.2.1 p.1.2.2.1 h.2.2.2.1 y₁
          let y₃ := matchStep H ord F ω p.1.2.2.1 p.1.2.2.2 h.2.2.2.2.1 y₂
          matchStep H ord F ω p.1.2.2.2 p.1.1 h.2.2.2.2.2 y₃ = p.2)
    have hcard_le : (orderedC4 (matchingGraph H ord F ω)).card ≤ GoodQuad.card := by
      refine Finset.card_le_card_of_injOn
        (fun t => ((t.1.1, t.2.1.1, t.2.2.1.1, t.2.2.2.1), t.1.2)) ?_ ?_
      · intro t ht
        simp only [orderedC4, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rcases ht with ⟨h13, h24, ha1, ha2, ha3, ha4⟩
        have hb13 : t.1.1 ≠ t.2.2.1.1 :=
          matchingGraph_hLeaves H ord F ω (matchingGraph H ord F ω |>.symm.symm _ _ ha1) ha2 h13
        have hb24 : t.2.1.1 ≠ t.2.2.2.1 :=
          matchingGraph_hLeaves H ord F ω (matchingGraph H ord F ω |>.symm.symm _ _ ha2) ha3 h24
        have hh1 := matchingGraph_proj H ord F ω ha1
        have hh2 := matchingGraph_proj H ord F ω ha2
        have hh3 := matchingGraph_proj H ord F ω ha3
        have hh4 := matchingGraph_proj H ord F ω ha4
        simp only [GoodQuad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨hb13, hb24, hh1, hh2, hh3, hh4⟩, ?_⟩
        have hy1 : t.2.1.2 = matchStep H ord F ω t.1.1 t.2.1.1 hh1 t.1.2 :=
          (matchStep_iff_adj H ord F ω hh1 t.1.2 t.2.1.2).mp ha1
        have hy2 : t.2.2.1.2 = matchStep H ord F ω t.2.1.1 t.2.2.1.1 hh2 t.2.1.2 :=
          (matchStep_iff_adj H ord F ω hh2 t.2.1.2 t.2.2.1.2).mp ha2
        have hy3 : t.2.2.2.2 = matchStep H ord F ω t.2.2.1.1 t.2.2.2.1 hh3 t.2.2.1.2 :=
          (matchStep_iff_adj H ord F ω hh3 t.2.2.1.2 t.2.2.2.2).mp ha3
        have hy0 : t.1.2 = matchStep H ord F ω t.2.2.2.1 t.1.1 hh4 t.2.2.2.2 :=
          (matchStep_iff_adj H ord F ω hh4 t.2.2.2.2 t.1.2).mp ha4
        rw [← hy1, ← hy2, ← hy3]
        exact hy0.symm
      · rintro ⟨⟨a0, y0⟩, ⟨a1, y1⟩, ⟨a2, y2⟩, ⟨a3, y3⟩⟩ ht₁
          ⟨⟨b0, z0⟩, ⟨b1, z1⟩, ⟨b2, z2⟩, ⟨b3, z3⟩⟩ ht₂ heq
        simp only [orderedC4, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        rcases Prod.mk.inj heq with ⟨hb, hy0⟩
        rcases Prod.mk.inj hb with ⟨rfl, hb123⟩
        rcases Prod.mk.inj hb123 with ⟨rfl, hb23⟩
        rcases Prod.mk.inj hb23 with ⟨rfl, rfl⟩
        subst hy0
        have hh1 := matchingGraph_proj H ord F ω ht₁.2.2.1
        have hy1 : y1 = z1 :=
          ((matchStep_iff_adj H ord F ω hh1 y0 y1).mp ht₁.2.2.1).trans
            ((matchStep_iff_adj H ord F ω hh1 y0 z1).mp ht₂.2.2.1).symm
        subst hy1
        have hh2 := matchingGraph_proj H ord F ω ht₁.2.2.2.1
        have hy2 : y2 = z2 :=
          ((matchStep_iff_adj H ord F ω hh2 y1 y2).mp ht₁.2.2.2.1).trans
            ((matchStep_iff_adj H ord F ω hh2 y1 z2).mp ht₂.2.2.2.1).symm
        subst hy2
        have hh3 := matchingGraph_proj H ord F ω ht₁.2.2.2.2.1
        have hy3 : y3 = z3 :=
          ((matchStep_iff_adj H ord F ω hh3 y2 y3).mp ht₁.2.2.2.2.1).trans
            ((matchStep_iff_adj H ord F ω hh3 y2 z3).mp ht₂.2.2.2.2.1).symm
        subst hy3
        rfl
    have hsum_eq : (GoodQuad.card : ℝ) =
        ∑ b : B × B × B × B, ∑ y₀ : Fin F,
          if h : b.1 ≠ b.2.2.1 ∧ b.2.1 ≠ b.2.2.2 ∧
              H.Adj b.1 b.2.1 ∧ H.Adj b.2.1 b.2.2.1 ∧
              H.Adj b.2.2.1 b.2.2.2 ∧ H.Adj b.2.2.2 b.1 then
            let y₁ := matchStep H ord F ω b.1 b.2.1 h.2.2.1 y₀
            let y₂ := matchStep H ord F ω b.2.1 b.2.2.1 h.2.2.2.1 y₁
            let y₃ := matchStep H ord F ω b.2.2.1 b.2.2.2 h.2.2.2.2.1 y₂
            if matchStep H ord F ω b.2.2.2 b.1 h.2.2.2.2.2 y₃ = y₀ then (1 : ℝ) else 0
          else 0 := by
      trans (∑ p : (B × B × B × B) × Fin F, if p ∈ GoodQuad then (1 : ℝ) else 0)
      · rw [Finset.sum_boole]
        simp
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun y₀ _ => ?_))
        by_cases hp : b.1 ≠ b.2.2.1 ∧ b.2.1 ≠ b.2.2.2 ∧
            H.Adj b.1 b.2.1 ∧ H.Adj b.2.1 b.2.2.1 ∧
            H.Adj b.2.2.1 b.2.2.2 ∧ H.Adj b.2.2.2 b.1
        · simp only [hp, GoodQuad, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases heq : matchStep H ord F ω b.2.2.2 b.1 hp.2.2.2.2.2
              (matchStep H ord F ω b.2.2.1 b.2.2.2 hp.2.2.2.2.1
                (matchStep H ord F ω b.2.1 b.2.2.1 hp.2.2.2.1
                  (matchStep H ord F ω b.1 b.2.1 hp.2.2.1 y₀))) = y₀
          · simp [heq, hp]
          · simp [heq]
        · simp only [hp, ↓reduceDIte, GoodQuad, Finset.mem_filter, Finset.mem_univ, true_and]
          simp
    rw [← hsum_eq]
    exact_mod_cast hcard_le
  refine le_trans (FiniteProb.expect_mono μ hsplit) ?_
  rw [expect_sum_finset]
  have hquad : ∀ b : B × B × B × B,
      μ.expect (fun ω => ∑ y₀ : Fin F,
        if h : b.1 ≠ b.2.2.1 ∧ b.2.1 ≠ b.2.2.2 ∧
            H.Adj b.1 b.2.1 ∧ H.Adj b.2.1 b.2.2.1 ∧
            H.Adj b.2.2.1 b.2.2.2 ∧ H.Adj b.2.2.2 b.1 then
          let y₁ := matchStep H ord F ω b.1 b.2.1 h.2.2.1 y₀
          let y₂ := matchStep H ord F ω b.2.1 b.2.2.1 h.2.2.2.1 y₁
          let y₃ := matchStep H ord F ω b.2.2.1 b.2.2.2 h.2.2.2.2.1 y₂
          if matchStep H ord F ω b.2.2.2 b.1 h.2.2.2.2.2 y₃ = y₀ then (1 : ℝ) else 0
        else 0) ≤ 1 := by
    intro b
    rw [expect_sum_finset]
    by_cases h : b.1 ≠ b.2.2.1 ∧ b.2.1 ≠ b.2.2.2 ∧
        H.Adj b.1 b.2.1 ∧ H.Adj b.2.1 b.2.2.1 ∧
        H.Adj b.2.2.1 b.2.2.2 ∧ H.Adj b.2.2.2 b.1
    · let e₄ : DirEdgeIdx H ord := dirEdgeOfAdj H ord b.2.2.2 b.1 h.2.2.2.2.2
      have hne1 : dirEdgeOfAdj H ord b.1 b.2.1 h.2.2.1 ≠ e₄ := by
        intro heq
        rw [dirEdgeOfAdj_eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact H.ne_of_adj h.2.2.2.2.2 h1.symm
        · exact h.2.1 h2
      have hne2 : dirEdgeOfAdj H ord b.2.1 b.2.2.1 h.2.2.2.1 ≠ e₄ := by
        intro heq
        rw [dirEdgeOfAdj_eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h.2.1 h1
        · exact H.ne_of_adj h.2.2.1 h1.symm
      have hne3 : dirEdgeOfAdj H ord b.2.2.1 b.2.2.2 h.2.2.2.2.1 ≠ e₄ := by
        intro heq
        rw [dirEdgeOfAdj_eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact H.ne_of_adj h.2.2.2.2.1 h1
        · exact h.1 h1.symm
      have hy0_term : ∀ y₀ : Fin F,
          μ.expect (fun ω =>
            if matchStep H ord F ω b.2.2.2 b.1 h.2.2.2.2.2
                (matchStep H ord F ω b.2.2.1 b.2.2.2 h.2.2.2.2.1
                  (matchStep H ord F ω b.2.1 b.2.2.1 h.2.2.2.1
                    (matchStep H ord F ω b.1 b.2.1 h.2.2.1 y₀))) = y₀
            then (1 : ℝ) else 0) = (F : ℝ)⁻¹ := by
        intro y₀
        rw [piWithDec_expect_update _ e₄]
        have hinner : ∀ ω : DirEdgeIdx H ord → Equiv.Perm (Fin F),
            (FiniteProb.uniform (Equiv.Perm (Fin F))).expect (fun π =>
              if matchStep H ord F (Function.update ω e₄ π) b.2.2.2 b.1 h.2.2.2.2.2
                  (matchStep H ord F (Function.update ω e₄ π) b.2.2.1 b.2.2.2 h.2.2.2.2.1
                    (matchStep H ord F (Function.update ω e₄ π) b.2.1 b.2.2.1 h.2.2.2.1
                      (matchStep H ord F (Function.update ω e₄ π) b.1 b.2.1 h.2.2.1 y₀))) = y₀
              then (1 : ℝ) else 0) = (F : ℝ)⁻¹ := by
          intro ω
          let y₃ : Fin F :=
            matchStep H ord F ω b.2.2.1 b.2.2.2 h.2.2.2.2.1
              (matchStep H ord F ω b.2.1 b.2.2.1 h.2.2.2.1
                (matchStep H ord F ω b.1 b.2.1 h.2.2.1 y₀))
          have hstep : ∀ π : Equiv.Perm (Fin F),
              matchStep H ord F (Function.update ω e₄ π) b.2.2.1 b.2.2.2 h.2.2.2.2.1
                (matchStep H ord F (Function.update ω e₄ π) b.2.1 b.2.2.1 h.2.2.2.1
                  (matchStep H ord F (Function.update ω e₄ π) b.1 b.2.1 h.2.2.1 y₀)) = y₃ := by
            intro π
            rw [matchStep_update_of_ne H ord F ω h.2.2.1 y₀ e₄ hne1 π,
              matchStep_update_of_ne H ord F ω h.2.2.2.1 _ e₄ hne2 π,
              matchStep_update_of_ne H ord F ω h.2.2.2.2.1 _ e₄ hne3 π]
          simp_rw [hstep]
          unfold matchStep
          change (FiniteProb.uniform (Equiv.Perm (Fin F))).expect (fun π =>
            if (if ord b.2.2.2 < ord b.1 then Function.update ω e₄ π e₄ y₃
                else (Function.update ω e₄ π e₄)⁻¹ y₃) = y₀ then (1 : ℝ) else 0) = (F : ℝ)⁻¹
          simp_rw [Function.update_self]
          by_cases hlt : ord b.2.2.2 < ord b.1
          · simp only [hlt, ↓reduceIte]
            rw [← perm_hit_prob hF y₃ y₀]
            unfold FiniteProb.event
            congr 1
            funext π
            exact ite_dec_eq _ _ _ _
          · simp only [hlt, ↓reduceIte]
            rw [← perm_inv_hit_prob hF y₃ y₀]
            unfold FiniteProb.event
            congr 1
            funext π
            exact ite_dec_eq _ _ _ _
        simp_rw [hinner]
        exact FiniteProb.expect_const μ (F : ℝ)⁻¹
      have hy0_term' : ∀ y₀ : Fin F,
          μ.expect (fun ω =>
            if h' : b.1 ≠ b.2.2.1 ∧ b.2.1 ≠ b.2.2.2 ∧
                H.Adj b.1 b.2.1 ∧ H.Adj b.2.1 b.2.2.1 ∧
                H.Adj b.2.2.1 b.2.2.2 ∧ H.Adj b.2.2.2 b.1 then
              let y₁ := matchStep H ord F ω b.1 b.2.1 h'.2.2.1 y₀
              let y₂ := matchStep H ord F ω b.2.1 b.2.2.1 h'.2.2.2.1 y₁
              let y₃ := matchStep H ord F ω b.2.2.1 b.2.2.2 h'.2.2.2.2.1 y₂
              if matchStep H ord F ω b.2.2.2 b.1 h'.2.2.2.2.2 y₃ = y₀ then (1 : ℝ) else 0
            else 0) = (F : ℝ)⁻¹ := by
        intro y₀
        simpa [h] using hy0_term y₀
      simp_rw [hy0_term']
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hFne : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_inv_cancel₀ hFne]
    · have h0 : ∀ y₀ : Fin F,
          μ.expect (fun ω =>
            if h' : b.1 ≠ b.2.2.1 ∧ b.2.1 ≠ b.2.2.2 ∧
                H.Adj b.1 b.2.1 ∧ H.Adj b.2.1 b.2.2.1 ∧
                H.Adj b.2.2.1 b.2.2.2 ∧ H.Adj b.2.2.2 b.1 then
              let y₁ := matchStep H ord F ω b.1 b.2.1 h'.2.2.1 y₀
              let y₂ := matchStep H ord F ω b.2.1 b.2.2.1 h'.2.2.2.1 y₁
              let y₃ := matchStep H ord F ω b.2.2.1 b.2.2.2 h'.2.2.2.2.1 y₂
              if matchStep H ord F ω b.2.2.2 b.1 h'.2.2.2.2.2 y₃ = y₀ then (1 : ℝ) else 0
            else 0) = 0 := by
        intro y₀
        simpa [h] using FiniteProb.expect_const μ 0
      simp_rw [h0]
      simp
  refine le_trans (Finset.sum_le_sum (fun b _ => hquad b)) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  push_cast
  ring_nf
  exact le_rfl

lemma matching_indep_event_le {B : Type*} [Fintype B] [Nonempty B] (H : SimpleGraph B)
    (ord : B ≃ Fin (Fintype.card B)) (F : ℕ) (hF : 0 < F)
    (r : ℝ) (hr : 0 < r) (hInd : (H.indepNum : ℝ) ≤ r * (Fintype.card B : ℝ))
    (I : Finset (B × Fin F))
    (hI : 2 * Real.sqrt r * ((Fintype.card B : ℝ) * (F : ℝ)) ≤ (I.card : ℝ)) :
    let μ := piWithDec (fun _ : DirEdgeIdx H ord => FiniteProb.uniform (Equiv.Perm (Fin F)))
    μ.event (fun ω => (matchingGraph H ord F ω).IsIndepSet (I : Set (B × Fin F))) ≤
      Real.exp (-(3 / 2 : ℝ) * ((Fintype.card B : ℝ) * (F : ℝ))) := by
  intro μ
  let fiber : B → Finset (Fin F) := fun b => (I.filter (fun x => x.1 = b)).image Prod.snd
  have hfiber_card : ∀ b : B, (fiber b).card = (I.filter (fun x => x.1 = b)).card := by
    intro b
    refine Finset.card_image_of_injOn (fun x hx y hy hxy => ?_)
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) hxy
  have hle_ev : μ.event (fun ω => (matchingGraph H ord F ω).IsIndepSet (I : Set (B × Fin F))) ≤
      μ.event (fun ω => ∀ e : DirEdgeIdx H ord, ∀ y ∈ fiber e.1.1, ω e y ∉ fiber e.1.2) := by
    refine FiniteProb.event_le_of_imp μ (fun ω hind e y hy hy2 => ?_)
    simp only [fiber, Finset.mem_image, Finset.mem_filter] at hy hy2
    rcases hy with ⟨⟨b₁, y₁⟩, ⟨h1I, hb1⟩, rfl⟩
    rcases hy2 with ⟨⟨b₂, y₂⟩, ⟨h2I, hb2⟩, hπ⟩
    dsimp only at hb1 hb2
    subst hb1
    subst hb2
    have hmem := e.2
    simp only [DirEdge, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hne : (e.1.1, y₁) ≠ (e.1.2, y₂) := fun h =>
      H.ne_of_adj hmem.1 (congrArg Prod.fst h)
    have hadj : (matchingGraph H ord F ω).Adj (e.1.1, y₁) (e.1.2, y₂) :=
      Or.inl ⟨e.2, hπ.symm⟩
    exact hind h1I h2I hne hadj
  have hprod : μ.event (fun ω => ∀ e : DirEdgeIdx H ord, ∀ y ∈ fiber e.1.1, ω e y ∉ fiber e.1.2) ≤
      Real.exp (- ∑ e : DirEdgeIdx H ord,
        ((fiber e.1.1).card : ℝ) * ((fiber e.1.2).card : ℝ) / (F : ℝ)) := by
    dsimp only [μ]
    rw [piWithDec_event_forall
      (fun _ : DirEdgeIdx H ord => FiniteProb.uniform (Equiv.Perm (Fin F)))
      (fun e π => ∀ y ∈ fiber e.1.1, π y ∉ fiber e.1.2)]
    calc ∏ e : DirEdgeIdx H ord,
          (FiniteProb.uniform (Equiv.Perm (Fin F))).event
            (fun π => ∀ y ∈ fiber e.1.1, π y ∉ fiber e.1.2)
        ≤ ∏ e : DirEdgeIdx H ord,
          Real.exp (-(((fiber e.1.1).card : ℝ) * ((fiber e.1.2).card : ℝ) / (F : ℝ))) := by
          gcongr with e
          · intro _ _
            exact FiniteProb.expect_nonneg _ (fun _ => by split_ifs <;> norm_num)
          · exact perm_avoid_prob_le hF _ _
      _ = Real.exp (∑ e : DirEdgeIdx H ord,
            -(((fiber e.1.1).card : ℝ) * ((fiber e.1.2).card : ℝ) / (F : ℝ))) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (- ∑ e : DirEdgeIdx H ord,
            ((fiber e.1.1).card : ℝ) * ((fiber e.1.2).card : ℝ) / (F : ℝ)) := by
          rw [Finset.sum_neg_distrib]
  have hFpos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr hF
  have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let w : B → ℝ := fun b => ((fiber b).card : ℝ) / (F : ℝ)
  have hw0 : ∀ b, 0 ≤ w b := fun b => by positivity
  have hw1 : ∀ b, w b ≤ 1 := by
    intro b
    dsimp only [w]
    rw [div_le_one hFpos]
    have := Finset.card_le_univ (fiber b)
    simpa [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr this
  have hsumw : ∑ b : B, w b = (I.card : ℝ) / (F : ℝ) := by
    dsimp only [w]
    rw [← Finset.sum_div]
    congr 1
    simp_rw [hfiber_card]
    have hnat : I.card = ∑ b : B, (I.filter (fun x => x.1 = b)).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := fun x : B × Fin F => x.1) (s := I) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _))
    exact_mod_cast hnat.symm
  have hsumw_ge : 2 * Real.sqrt r * (Fintype.card B : ℝ) ≤ ∑ b : B, w b := by
    rw [hsumw, le_div_iff₀ hFpos]
    linarith
  have hsq_ge : 4 * r * (Fintype.card B : ℝ) ^ 2 ≤ (∑ b : B, w b) ^ 2 := by
    have h1 : (2 * Real.sqrt r * (Fintype.card B : ℝ)) ^ 2 ≤ (∑ b : B, w b) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsumw_ge 2
    have h2 : (2 * Real.sqrt r * (Fintype.card B : ℝ)) ^ 2 =
        4 * r * (Fintype.card B : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hr)]
      ring
    linarith
  have hturan := weighted_turan H w hw0
  have hsumsq_le : ∑ b : B, (w b) ^ 2 ≤ (Fintype.card B : ℝ) := by
    calc ∑ b : B, (w b) ^ 2 ≤ ∑ _b : B, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun b _ => ?_)
          have := hw0 b
          have := hw1 b
          nlinarith
      _ = (Fintype.card B : ℝ) := by simp
  have hadj_eq : ∑ u : B, ∑ v : B, (if H.Adj u v then w u * w v else 0) =
      2 * ∑ e : DirEdgeIdx H ord, w e.1.1 * w e.1.2 := by
    have hsplit : ∑ u : B, ∑ v : B, (if H.Adj u v then w u * w v else 0) =
        ∑ p : B × B, (if H.Adj p.1 p.2 ∧ ord p.1 < ord p.2 then w p.1 * w p.2 else 0) +
        ∑ p : B × B, (if H.Adj p.1 p.2 ∧ ord p.2 < ord p.1 then w p.1 * w p.2 else 0) := by
      rw [← Fintype.sum_prod_type (f := fun p : B × B => if H.Adj p.1 p.2 then w p.1 * w p.2 else 0),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases hadj : H.Adj p.1 p.2
      · have hne : ord p.1 ≠ ord p.2 := fun h => H.ne_of_adj hadj (ord.injective h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hng : ¬ (ord p.2 < ord p.1) := not_lt.mpr (le_of_lt hlt)
          simp [hadj, hlt, hng]
        · have hnl : ¬ (ord p.1 < ord p.2) := not_lt.mpr (le_of_lt hgt)
          simp [hadj, hgt, hnl]
      · simp [hadj]
    have hswap : ∑ p : B × B, (if H.Adj p.1 p.2 ∧ ord p.2 < ord p.1 then w p.1 * w p.2 else 0) =
        ∑ p : B × B, (if H.Adj p.1 p.2 ∧ ord p.1 < ord p.2 then w p.1 * w p.2 else 0) := by
      refine Fintype.sum_equiv (Equiv.prodComm B B) _ _ (fun p => ?_)
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      by_cases h1 : H.Adj p.1 p.2
      · have h2 : H.Adj p.2 p.1 := H.symm.symm _ _ h1
        simp only [h1, h2, true_and]
        split_ifs <;> ring
      · have h2 : ¬ H.Adj p.2 p.1 := fun h => h1 (H.symm.symm _ _ h)
        simp [h1, h2]
    have hdir : ∑ p : B × B, (if H.Adj p.1 p.2 ∧ ord p.1 < ord p.2 then w p.1 * w p.2 else 0) =
        ∑ e : DirEdgeIdx H ord, w e.1.1 * w e.1.2 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_coe_sort (DirEdge H ord) (fun p => w p.1 * w p.2)).symm
    rw [hsplit, hswap, hdir]
    ring
  have hedge_ge : (3 / 2 : ℝ) * (Fintype.card B : ℝ) ≤
      ∑ e : DirEdgeIdx H ord, w e.1.1 * w e.1.2 := by
    have hq_nonneg : 0 ≤ ∑ v : B, (w v) ^ 2 +
        ∑ u : B, ∑ v : B, if H.Adj u v then w u * w v else 0 := by
      exact add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
          split_ifs <;> [exact mul_nonneg (hw0 _) (hw0 _); exact le_rfl])))
    have h1 : 4 * r * (Fintype.card B : ℝ) ^ 2 ≤
        (r * (Fintype.card B : ℝ)) *
          ((Fintype.card B : ℝ) + 2 * ∑ e : DirEdgeIdx H ord, w e.1.1 * w e.1.2) := by
      calc 4 * r * (Fintype.card B : ℝ) ^ 2
          ≤ (∑ b : B, w b) ^ 2 := hsq_ge
        _ ≤ (H.indepNum : ℝ) * (∑ v : B, (w v) ^ 2 +
              ∑ u : B, ∑ v : B, if H.Adj u v then w u * w v else 0) := hturan
        _ ≤ (r * (Fintype.card B : ℝ)) * (∑ v : B, (w v) ^ 2 +
              ∑ u : B, ∑ v : B, if H.Adj u v then w u * w v else 0) :=
            mul_le_mul_of_nonneg_right hInd hq_nonneg
        _ ≤ (r * (Fintype.card B : ℝ)) *
              ((Fintype.card B : ℝ) + 2 * ∑ e : DirEdgeIdx H ord, w e.1.1 * w e.1.2) := by
            rw [hadj_eq]
            exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (le_of_lt hr) (le_of_lt hBpos))
    have hrBpos : 0 < r * (Fintype.card B : ℝ) := mul_pos hr hBpos
    have h2 : 4 * (Fintype.card B : ℝ) ≤
        (Fintype.card B : ℝ) + 2 * ∑ e : DirEdgeIdx H ord, w e.1.1 * w e.1.2 := by
      nlinarith
    linarith
  have hexp_ge : (3 / 2 : ℝ) * ((Fintype.card B : ℝ) * (F : ℝ)) ≤
      ∑ e : DirEdgeIdx H ord, ((fiber e.1.1).card : ℝ) * ((fiber e.1.2).card : ℝ) / (F : ℝ) := by
    have hrew : ∑ e : DirEdgeIdx H ord,
        ((fiber e.1.1).card : ℝ) * ((fiber e.1.2).card : ℝ) / (F : ℝ) =
        (F : ℝ) * ∑ e : DirEdgeIdx H ord, w e.1.1 * w e.1.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      dsimp only [w]
      field_simp [ne_of_gt hFpos]
    rw [hrew]
    nlinarith
  calc μ.event (fun ω => (matchingGraph H ord F ω).IsIndepSet (I : Set (B × Fin F)))
      ≤ Real.exp (- ∑ e : DirEdgeIdx H ord,
          ((fiber e.1.1).card : ℝ) * ((fiber e.1.2).card : ℝ) / (F : ℝ)) := le_trans hle_ev hprod
    _ ≤ Real.exp (-(3 / 2 : ℝ) * ((Fintype.card B : ℝ) * (F : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)

lemma eventually_exists_good_matching {B : Type*} [Fintype B] [Nonempty B]
    (H : SimpleGraph B) (htf : TriangleFree H)
    (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε)
    (hInd : (H.indepNum : ℝ) ≤ r * (Fintype.card B : ℝ)) :
    let ord := Fintype.equivFin B
    ∃ F₀ : ℕ, ∀ F : ℕ, F₀ ≤ F →
      ∃ ω : DirEdgeIdx H ord → Equiv.Perm (Fin F),
        let G := matchingGraph H ord F ω
        ((cleanupVertices G).card : ℝ) < ε * ((Fintype.card B : ℝ) * (F : ℝ)) ∧
        ∀ I : Finset (B × Fin F), G.IsIndepSet (I : Set (B × Fin F)) →
          (I.card : ℝ) < 2 * Real.sqrt r * ((Fintype.card B : ℝ) * (F : ℝ)) := by
  intro ord
  let Bcard : ℝ := Fintype.card B
  have hBpos : 0 < Bcard := Nat.cast_pos.mpr Fintype.card_pos
  have hB1 : (1 : ℝ) ≤ Bcard := by
    dsimp only [Bcard]
    have : 1 ≤ Fintype.card B := Fintype.card_pos
    exact_mod_cast this
  let F₀ : ℕ := max 2 (Nat.ceil (4 * Bcard ^ 3 / ε) + 1)
  refine ⟨F₀, fun F hF => ?_⟩
  have hF2 : 2 ≤ F := le_trans (le_max_left _ _) hF
  have hFpos_nat : 0 < F := by omega
  have hFpos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr hFpos_nat
  let μ := piWithDec (fun _ : DirEdgeIdx H ord => FiniteProb.uniform (Equiv.Perm (Fin F)))
  let t : ℝ := Bcard * (F : ℝ)
  have htpos : 0 < t := mul_pos hBpos hFpos
  have ht2 : 2 ≤ t := by
    have hF2r : (2 : ℝ) ≤ (F : ℝ) := by exact_mod_cast hF2
    dsimp only [t]
    nlinarith
  let BadClean : (DirEdgeIdx H ord → Equiv.Perm (Fin F)) → Prop :=
    fun ω => ε * t ≤ ((cleanupVertices (matchingGraph H ord F ω)).card : ℝ)
  let LargeSets : Finset (Finset (B × Fin F)) :=
    Finset.univ.filter (fun I => 2 * Real.sqrt r * t ≤ (I.card : ℝ))
  let BadIndep : (DirEdgeIdx H ord → Equiv.Perm (Fin F)) → Prop :=
    fun ω => ∃ I ∈ LargeSets,
      (matchingGraph H ord F ω).IsIndepSet (I : Set (B × Fin F))
  have hBadClean : μ.event BadClean ≤ 1 / 4 := by
    have hmk := FiniteProb.markov μ
      (f := fun ω => ((cleanupVertices (matchingGraph H ord F ω)).card : ℝ))
      (fun _ => Nat.cast_nonneg _) (mul_pos hε htpos)
    have hexp : μ.expect (fun ω => ((cleanupVertices (matchingGraph H ord F ω)).card : ℝ)) ≤
        Bcard ^ 4 := by
      have h1 : μ.expect (fun ω => ((cleanupVertices (matchingGraph H ord F ω)).card : ℝ)) ≤
          μ.expect (fun ω => ((orderedC4 (matchingGraph H ord F ω)).card : ℝ)) := by
        refine FiniteProb.expect_mono μ (fun ω => ?_)
        exact_mod_cast cleanupVertices_card_le_of_triangleFree _
          (matchingGraph_triangleFree H ord F ω htf)
      exact le_trans h1 (matching_expected_orderedC4_le H ord F hFpos_nat)
    have hFceil : 4 * Bcard ^ 3 / ε ≤ (F : ℝ) := by
      have h1 : Nat.ceil (4 * Bcard ^ 3 / ε) + 1 ≤ F := le_trans (le_max_right _ _) hF
      have h2 : (Nat.ceil (4 * Bcard ^ 3 / ε) : ℝ) ≤ (F : ℝ) := by
        have : Nat.ceil (4 * Bcard ^ 3 / ε) ≤ F := by omega
        exact_mod_cast this
      exact le_trans (Nat.le_ceil _) h2
    have hnum : Bcard ^ 4 / (ε * t) ≤ 1 / 4 := by
      have hratio : Bcard ^ 4 / (ε * t) = Bcard ^ 3 / (ε * (F : ℝ)) := by
        dsimp only [t]
        field_simp [ne_of_gt hBpos, ne_of_gt hε, ne_of_gt hFpos]
      rw [hratio, div_le_div_iff₀ (mul_pos hε hFpos) (by norm_num : (0 : ℝ) < 4)]
      have := (div_le_iff₀ hε).mp hFceil
      linarith
    exact le_trans hmk (le_trans (div_le_div_of_nonneg_right hexp (le_of_lt (mul_pos hε htpos))) hnum)
  have hBadIndep : μ.event BadIndep < 1 / 2 := by
    have hunion := FiniteProb.event_exists_le μ LargeSets
      (fun I ω => (matchingGraph H ord F ω).IsIndepSet (I : Set (B × Fin F)))
    have hterm : ∀ I ∈ LargeSets,
        μ.event (fun ω => (matchingGraph H ord F ω).IsIndepSet (I : Set (B × Fin F))) ≤
          Real.exp (-(3 / 2 : ℝ) * t) := by
      intro I hI
      simp only [LargeSets, Finset.mem_filter, Finset.mem_univ, true_and] at hI
      exact matching_indep_event_le H ord F hFpos_nat r hr hInd I hI
    have hsum_le : μ.event BadIndep ≤ (LargeSets.card : ℝ) * Real.exp (-(3 / 2 : ℝ) * t) := by
      refine le_trans hunion ?_
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_ls : (LargeSets.card : ℝ) ≤ Real.exp t := by
      have h1 : LargeSets.card ≤ Fintype.card (Finset (B × Fin F)) := Finset.card_le_univ _
      rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin] at h1
      have h2 : (LargeSets.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card B * F) := by exact_mod_cast h1
      have h3 := two_pow_le_exp (Fintype.card B * F)
      have hcast : ((Fintype.card B * F : ℕ) : ℝ) = t := by
        dsimp only [t, Bcard]; push_cast; rfl
      rw [hcast] at h3
      exact le_trans h2 h3
    calc μ.event BadIndep
        ≤ (LargeSets.card : ℝ) * Real.exp (-(3 / 2 : ℝ) * t) := hsum_le
      _ ≤ Real.exp t * Real.exp (-(3 / 2 : ℝ) * t) :=
          mul_le_mul_of_nonneg_right hcard_ls (le_of_lt (Real.exp_pos _))
      _ = Real.exp (t + -(3 / 2 : ℝ) * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ < 1 / 2 := exp_neg_one_lt_half
  have hlt1 : μ.event (fun ω => BadClean ω ∨ BadIndep ω) < 1 := by
    have hor := FiniteProb.event_or_le μ BadClean BadIndep
    linarith
  rcases FiniteProb.exists_outside_event μ hlt1 with ⟨ω, hω⟩
  push Not at hω
  refine ⟨ω, ?_, ?_⟩
  · exact lt_of_not_ge hω.1
  · intro I hIind
    by_contra hge
    push Not at hge
    apply hω.2
    exact ⟨I, by
      simp only [LargeSets, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hge, hIind⟩

/-! ## Module 6: Octahedron Exclusion, Transport, and Final Refutation -/

abbrev OctVertex := Σ _ : Fin 3, Fin 2

def octahedronGraph : SimpleGraph OctVertex :=
  SimpleGraph.completeMultipartiteGraph (fun _ : Fin 3 => Fin 2)

def MonoTriangle (color : OctVertex → Bool) : Prop :=
  ∃ c : Bool, ∃ i₀ i₁ i₂ : Fin 2,
    color ⟨0, i₀⟩ = c ∧ color ⟨1, i₁⟩ = c ∧ color ⟨2, i₂⟩ = c

def MonoC4 (color : OctVertex → Bool) : Prop :=
  ∃ c : Bool, ∃ p q : Fin 3, p ≠ q ∧
    color ⟨p, 0⟩ = c ∧ color ⟨p, 1⟩ = c ∧ color ⟨q, 0⟩ = c ∧ color ⟨q, 1⟩ = c

def StarPartition (color : OctVertex → Bool) : Prop :=
  ∃ a u b w z : OctVertex,
    color a = true ∧ color u = true ∧
    color b = false ∧ color w = false ∧ color z = false ∧
    octahedronGraph.Adj a u ∧
    octahedronGraph.Adj b w ∧ octahedronGraph.Adj b z ∧ w ≠ z ∧
    octahedronGraph.Adj a w ∧ octahedronGraph.Adj a z ∧
    octahedronGraph.Adj u b ∧ octahedronGraph.Adj u w ∧ octahedronGraph.Adj u z

lemma color_partition (color : OctVertex → Bool) :
    MonoTriangle color ∨ MonoC4 color ∨ StarPartition color := by
  by_cases hT : ∀ p : Fin 3, ∃ i : Fin 2, color ⟨p, i⟩ = true
  · rcases hT 0 with ⟨i₀, hi₀⟩
    rcases hT 1 with ⟨i₁, hi₁⟩
    rcases hT 2 with ⟨i₂, hi₂⟩
    exact Or.inl ⟨true, i₀, i₁, i₂, hi₀, hi₁, hi₂⟩
  · by_cases hF : ∀ p : Fin 3, ∃ i : Fin 2, color ⟨p, i⟩ = false
    · rcases hF 0 with ⟨i₀, hi₀⟩
      rcases hF 1 with ⟨i₁, hi₁⟩
      rcases hF 2 with ⟨i₂, hi₂⟩
      exact Or.inl ⟨false, i₀, i₁, i₂, hi₀, hi₁, hi₂⟩
    · push Not at hT hF
      rcases hT with ⟨pF, hpF⟩
      rcases hF with ⟨pT, hpT⟩
      have hpF' : ∀ i : Fin 2, color ⟨pF, i⟩ = false := fun i => Bool.eq_false_iff.mpr (hpF i)
      have hpT' : ∀ i : Fin 2, color ⟨pT, i⟩ = true := fun i =>
        Bool.eq_true_of_not_eq_false (hpT i)
      have hFT : pF ≠ pT := by
        intro heq
        subst heq
        have h1 := hpF' 0
        have h2 := hpT' 0
        rw [h1] at h2
        exact Bool.false_ne_true h2
      have hexM : ∃ pM : Fin 3, pM ≠ pF ∧ pM ≠ pT := by
        fin_cases pF <;> fin_cases pT <;>
          first
          | exact absurd rfl hFT
          | exact ⟨0, by decide, by decide⟩
          | exact ⟨1, by decide, by decide⟩
          | exact ⟨2, by decide, by decide⟩
      rcases hexM with ⟨pM, hMF, hMT⟩
      have hne01 : (⟨pF, 0⟩ : OctVertex) ≠ ⟨pF, 1⟩ := by
        intro h
        have h2 : (0 : Fin 2) = 1 := congrArg Sigma.snd h
        exact absurd h2 (by decide)
      cases h0 : color ⟨pM, 0⟩ <;> cases h1 : color ⟨pM, 1⟩
      · exact Or.inr (Or.inl ⟨false, pF, pM, hMF.symm, hpF' 0, hpF' 1, h0, h1⟩)
      · exact Or.inr (Or.inr ⟨⟨pM, 1⟩, ⟨pT, 0⟩, ⟨pM, 0⟩, ⟨pF, 0⟩, ⟨pF, 1⟩,
          h1, hpT' 0, h0, hpF' 0, hpF' 1, hMT, hMF, hMF, hne01, hMF, hMF,
          hMT.symm, hFT.symm, hFT.symm⟩)
      · exact Or.inr (Or.inr ⟨⟨pM, 0⟩, ⟨pT, 0⟩, ⟨pM, 1⟩, ⟨pF, 0⟩, ⟨pF, 1⟩,
          h0, hpT' 0, h1, hpF' 0, hpF' 1, hMT, hMF, hMF, hne01, hMF, hMF,
          hMT.symm, hFT.symm, hFT.symm⟩)
      · exact Or.inr (Or.inl ⟨true, pT, pM, hMT.symm, hpT' 0, hpT' 1, h0, h1⟩)

def twoPartGraph {A B : Type*} (GA : SimpleGraph A) (GB : SimpleGraph B)
    (cross : A → B → Prop) : SimpleGraph (A ⊕ B) where
  Adj x y := match x, y with
    | Sum.inl a₁, Sum.inl a₂ => GA.Adj a₁ a₂
    | Sum.inr b₁, Sum.inr b₂ => GB.Adj b₁ b₂
    | Sum.inl a, Sum.inr b => cross a b
    | Sum.inr b, Sum.inl a => cross a b
  symm := ⟨fun x y h => by
    cases x <;> cases y <;>
      first | exact GA.symm.symm _ _ h | exact GB.symm.symm _ _ h | exact h⟩
  loopless := ⟨fun x h => by
    cases x <;>
      first | exact GA.loopless.irrefl _ h | exact GB.loopless.irrefl _ h⟩

lemma twoPartGraph_octahedron_free (S : StageData) {A B : Type*}
    (GA : SimpleGraph A) (GB : SimpleGraph B)
    (labA : A → StageProfile S) (labB : B → S.B)
    (hTA : TriangleFree GA) (hC4A : C4Free GA)
    (hTB : TriangleFree GB) (hC4B : C4Free GB)
    (hProjA : ∀ a₁ a₂, GA.Adj a₁ a₂ → (maskedCompatibilityGraph S).Adj (labA a₁) (labA a₂))
    (hProjB : ∀ b₁ b₂, GB.Adj b₁ b₂ → S.HB.Adj (labB b₁) (labB b₂))
    (hLeaves : ∀ b w z, GB.Adj b w → GB.Adj b z → w ≠ z → labB w ≠ labB z) :
    octahedronGraph.Free (twoPartGraph GA GB (fun a b => maskedCross S (labA a) (labB b))) := by
  rintro ⟨f⟩
  let G := twoPartGraph GA GB (fun a b => maskedCross S (labA a) (labB b))
  let color : OctVertex → Bool := fun x => (f x).isLeft
  rcases color_partition color with hTri | hC4 | hStar
  · rcases hTri with ⟨c, i₀, i₁, i₂, h0, h1, h2⟩
    have hadj01 : G.Adj (f ⟨0, i₀⟩) (f ⟨1, i₁⟩) :=
      f.toHom.map_adj (show (0 : Fin 3) ≠ 1 by decide)
    have hadj12 : G.Adj (f ⟨1, i₁⟩) (f ⟨2, i₂⟩) :=
      f.toHom.map_adj (show (1 : Fin 3) ≠ 2 by decide)
    have hadj02 : G.Adj (f ⟨0, i₀⟩) (f ⟨2, i₂⟩) :=
      f.toHom.map_adj (show (0 : Fin 3) ≠ 2 by decide)
    cases c
    · cases hf0 : f ⟨0, i₀⟩ with
      | inl a => simp [color, hf0] at h0
      | inr b₀ =>
        cases hf1 : f ⟨1, i₁⟩ with
        | inl a => simp [color, hf1] at h1
        | inr b₁ =>
          cases hf2 : f ⟨2, i₂⟩ with
          | inl a => simp [color, hf2] at h2
          | inr b₂ =>
            rw [hf0, hf1] at hadj01
            rw [hf1, hf2] at hadj12
            rw [hf0, hf2] at hadj02
            exact hTB b₀ b₁ b₂ ⟨hadj01, hadj12, hadj02⟩
    · cases hf0 : f ⟨0, i₀⟩ with
      | inr b => simp [color, hf0] at h0
      | inl a₀ =>
        cases hf1 : f ⟨1, i₁⟩ with
        | inr b => simp [color, hf1] at h1
        | inl a₁ =>
          cases hf2 : f ⟨2, i₂⟩ with
          | inr b => simp [color, hf2] at h2
          | inl a₂ =>
            rw [hf0, hf1] at hadj01
            rw [hf1, hf2] at hadj12
            rw [hf0, hf2] at hadj02
            exact hTA a₀ a₁ a₂ ⟨hadj01, hadj12, hadj02⟩
  · rcases hC4 with ⟨c, p, q, hpq, hp0, hp1, hq0, hq1⟩
    have hadj1 : G.Adj (f ⟨p, 0⟩) (f ⟨q, 0⟩) := f.toHom.map_adj hpq
    have hadj2 : G.Adj (f ⟨q, 0⟩) (f ⟨p, 1⟩) := f.toHom.map_adj hpq.symm
    have hadj3 : G.Adj (f ⟨p, 1⟩) (f ⟨q, 1⟩) := f.toHom.map_adj hpq
    have hadj4 : G.Adj (f ⟨q, 1⟩) (f ⟨p, 0⟩) := f.toHom.map_adj hpq.symm
    have hnep : f ⟨p, 0⟩ ≠ f ⟨p, 1⟩ := fun heq => by
      have := f.injective heq
      have h2 : (0 : Fin 2) = 1 := congrArg Sigma.snd this
      exact absurd h2 (by decide)
    have hneq : f ⟨q, 0⟩ ≠ f ⟨q, 1⟩ := fun heq => by
      have := f.injective heq
      have h2 : (0 : Fin 2) = 1 := congrArg Sigma.snd this
      exact absurd h2 (by decide)
    cases c
    · cases hfp0 : f ⟨p, 0⟩ with
      | inl _ => simp [color, hfp0] at hp0
      | inr bp0 =>
        cases hfq0 : f ⟨q, 0⟩ with
        | inl _ => simp [color, hfq0] at hq0
        | inr bq0 =>
          cases hfp1 : f ⟨p, 1⟩ with
          | inl _ => simp [color, hfp1] at hp1
          | inr bp1 =>
            cases hfq1 : f ⟨q, 1⟩ with
            | inl _ => simp [color, hfq1] at hq1
            | inr bq1 =>
              rw [hfp0, hfq0] at hadj1
              rw [hfq0, hfp1] at hadj2
              rw [hfp1, hfq1] at hadj3
              rw [hfq1, hfp0] at hadj4
              rw [hfp0, hfp1] at hnep
              rw [hfq0, hfq1] at hneq
              exact hC4B bp0 bq0 bp1 bq1 (fun h => hnep (congrArg Sum.inr h))
                (fun h => hneq (congrArg Sum.inr h)) ⟨hadj1, hadj2, hadj3, hadj4⟩
    · cases hfp0 : f ⟨p, 0⟩ with
      | inr _ => simp [color, hfp0] at hp0
      | inl ap0 =>
        cases hfq0 : f ⟨q, 0⟩ with
        | inr _ => simp [color, hfq0] at hq0
        | inl aq0 =>
          cases hfp1 : f ⟨p, 1⟩ with
          | inr _ => simp [color, hfp1] at hp1
          | inl ap1 =>
            cases hfq1 : f ⟨q, 1⟩ with
            | inr _ => simp [color, hfq1] at hq1
            | inl aq1 =>
              rw [hfp0, hfq0] at hadj1
              rw [hfq0, hfp1] at hadj2
              rw [hfp1, hfq1] at hadj3
              rw [hfq1, hfp0] at hadj4
              rw [hfp0, hfp1] at hnep
              rw [hfq0, hfq1] at hneq
              exact hC4A ap0 aq0 ap1 aq1 (fun h => hnep (congrArg Sum.inl h))
                (fun h => hneq (congrArg Sum.inl h)) ⟨hadj1, hadj2, hadj3, hadj4⟩
  · rcases hStar with ⟨a, u, b, w, z, ha, hu, hb, hw, hz,
      hau, hbw, hbz, hwz, haw, haz, hub, huw, huz⟩
    cases hfa : f a with
    | inr _ => simp [color, hfa] at ha
    | inl a' =>
      cases hfu : f u with
      | inr _ => simp [color, hfu] at hu
      | inl u' =>
        cases hfb : f b with
        | inl _ => simp [color, hfb] at hb
        | inr b' =>
          cases hfw : f w with
          | inl _ => simp [color, hfw] at hw
          | inr w' =>
            cases hfz : f z with
            | inl _ => simp [color, hfz] at hz
            | inr z' =>
              have hGA : GA.Adj a' u' := by
                have h : G.Adj (f a) (f u) := f.toHom.map_adj hau
                rw [hfa, hfu] at h; exact h
              have hGBw : GB.Adj b' w' := by
                have h : G.Adj (f b) (f w) := f.toHom.map_adj hbw
                rw [hfb, hfw] at h; exact h
              have hGBz : GB.Adj b' z' := by
                have h : G.Adj (f b) (f z) := f.toHom.map_adj hbz
                rw [hfb, hfz] at h; exact h
              have hne_wz : w' ≠ z' := fun h => hwz (f.injective (show f w = f z by rw [hfw, hfz, h]))
              have hcw : maskedCross S (labA a') (labB w') := by
                have h : G.Adj (f a) (f w) := f.toHom.map_adj haw
                rw [hfa, hfw] at h; exact h
              have hcz : maskedCross S (labA a') (labB z') := by
                have h : G.Adj (f a) (f z) := f.toHom.map_adj haz
                rw [hfa, hfz] at h; exact h
              have hub' : maskedCross S (labA u') (labB b') := by
                have h : G.Adj (f u) (f b) := f.toHom.map_adj hub
                rw [hfu, hfb] at h; exact h
              have huw' : maskedCross S (labA u') (labB w') := by
                have h : G.Adj (f u) (f w) := f.toHom.map_adj huw
                rw [hfu, hfw] at h; exact h
              have huz' : maskedCross S (labA u') (labB z') := by
                have h : G.Adj (f u) (f z) := f.toHom.map_adj huz
                rw [hfu, hfz] at h; exact h
              have hcomp := hProjA a' u' hGA
              have hexcl := (maskedCompatibility_excludes S hcomp).1
              exact hexcl ⟨labB b', labB w', labB z',
                hProjB b' w' hGBw, hProjB b' z' hGBz,
                hLeaves b' w' z' hGBw hGBz hne_wz,
                hcw, hcz, hub', huw', huz'⟩

lemma cross_card_le_edgeSet_card {A B : Type*} [Fintype A] [Fintype B]
    (GA : SimpleGraph A) (GB : SimpleGraph B) (cross : A → B → Prop) :
    (Finset.univ.filter (fun p : A × B => cross p.1 p.2)).card ≤
      Nat.card (twoPartGraph GA GB cross).edgeSet := by
  rw [Nat.card_eq_fintype_card]
  let f : {p : A × B // cross p.1 p.2} → (twoPartGraph GA GB cross).edgeSet :=
    fun p => ⟨s(Sum.inl p.1.1, Sum.inr p.1.2), p.2⟩
  have hfinj : Function.Injective f := by
    intro p₁ p₂ h
    have hval := congrArg Subtype.val h
    dsimp only [f] at hval
    rw [Sym2.eq_iff] at hval
    rcases hval with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
    · exact absurd h1 Sum.inl_ne_inr
  have hle := Fintype.card_le_of_injective f hfinj
  rwa [Fintype.card_subtype] at hle

lemma cleaned_cross_card_ge {VA VB : Type*} [Fintype VA] [Fintype VB]
    [DecidableEq VA] [DecidableEq VB]
    (delA : Finset VA) (delB : Finset VB) (cross : VA → VB → Prop) :
    (Finset.univ.filter (fun p : VA × VB => cross p.1 p.2)).card ≤
      (Finset.univ.filter (fun p : {v : VA // v ∉ delA} × {v : VB // v ∉ delB} =>
        cross p.1.1 p.2.1)).card +
      delA.card * Fintype.card VB + Fintype.card VA * delB.card := by
  let Good : Finset (VA × VB) :=
    Finset.univ.filter (fun p : VA × VB => cross p.1 p.2 ∧ p.1 ∉ delA ∧ p.2 ∉ delB)
  have hsub : Finset.univ.filter (fun p : VA × VB => cross p.1 p.2) ⊆
      Good ∪ ((delA ×ˢ (Finset.univ : Finset VB)) ∪ ((Finset.univ : Finset VA) ×ˢ delB)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases ha : p.1 ∈ delA
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩))
    · by_cases hb : p.2 ∈ delB
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, hb⟩))
      · exact Finset.mem_union_left _ (by simp [Good, hp, ha, hb])
  have hGood_eq : Good.card =
      (Finset.univ.filter (fun p : {v : VA // v ∉ delA} × {v : VB // v ∉ delB} =>
        cross p.1.1 p.2.1)).card := by
    symm
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [Good, hp, p.1.2, p.2.2]
    · intro p₁ _ p₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · intro q hq
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(⟨q.1, hq.2.1⟩, ⟨q.2, hq.2.2⟩), by simp [hq.1], rfl⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le Good
    ((delA ×ˢ (Finset.univ : Finset VB)) ∪ ((Finset.univ : Finset VA) ×ˢ delB))
  have h3 := Finset.card_union_le
    (delA ×ˢ (Finset.univ : Finset VB)) ((Finset.univ : Finset VA) ×ˢ delB)
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ] at h3
  rw [hGood_eq] at h2
  omega

lemma blowup_matching_cross_card (S : StageData) (L : ℕ) :
    letI := S.instFintype
    ((Finset.univ.filter (fun p : BlowupVertex (profileMult S) L ×
        (S.B × Fin (4 ^ Fintype.card S.B * L ^ 5)) =>
      maskedCross S p.1.1 p.2.1)).card : ℝ) =
      maskedCrossDensity S * ((profileTotalWeight S : ℝ) * (L : ℝ) ^ 5) ^ 2 := by
  let _ := S.instFintype
  let _ := S.instNonempty
  let F : ℕ := 4 ^ Fintype.card S.B * L ^ 5
  have hcount : ((Finset.univ.filter (fun p : BlowupVertex (profileMult S) L × (S.B × Fin F) =>
      maskedCross S p.1.1 p.2.1)).card : ℝ) =
      ∑ q : StageProfile S, ∑ b : S.B,
        if maskedCross S q b then ((profileMult S q : ℝ) * (L : ℝ) ^ 5) * (F : ℝ) else 0 := by
    have hnat : (Finset.univ.filter (fun p : BlowupVertex (profileMult S) L × (S.B × Fin F) =>
        maskedCross S p.1.1 p.2.1)).card =
        ∑ q : StageProfile S, ∑ b : S.B,
          if maskedCross S q b then (profileMult S q * L ^ 5) * F else 0 := by
      have h1 : (Finset.univ.filter (fun p : BlowupVertex (profileMult S) L × (S.B × Fin F) =>
          maskedCross S p.1.1 p.2.1)).card =
          ∑ p : BlowupVertex (profileMult S) L × (S.B × Fin F),
            if maskedCross S p.1.1 p.2.1 then (1 : ℕ) else 0 := by
        rw [Finset.sum_boole]
        simp
      rw [h1, Fintype.sum_prod_type, Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases hmc : maskedCross S q b
      · simp [hmc]
      · simp [hmc]
    have hcast : ((Finset.univ.filter (fun p : BlowupVertex (profileMult S) L × (S.B × Fin F) =>
        maskedCross S p.1.1 p.2.1)).card : ℝ) =
        ((∑ q : StageProfile S, ∑ b : S.B,
          if maskedCross S q b then (profileMult S q * L ^ 5) * F else 0 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    push_cast
    refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun b _ => ?_))
    split_ifs <;> rfl
  rw [hcount]
  have hfactor : ∑ q : StageProfile S, ∑ b : S.B,
      (if maskedCross S q b then ((profileMult S q : ℝ) * (L : ℝ) ^ 5) * (F : ℝ) else 0) =
      ((L : ℝ) ^ 5 * (F : ℝ)) *
        ∑ q : StageProfile S, ∑ b : S.B,
          if maskedCross S q b then (profileMult S q : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    split_ifs <;> ring
  rw [hfactor]
  have hdens := maskedCrossDensity_eq_sum_profileMult S
  have hden_pos : (0 : ℝ) < (profileTotalWeight S : ℝ) * (Fintype.card S.B : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (profileTotalWeight_pos S)) (Nat.cast_pos.mpr Fintype.card_pos)
  have hsum_eq : ∑ q : StageProfile S, ∑ b : S.B,
      (if maskedCross S q b then (profileMult S q : ℝ) else 0) =
      maskedCrossDensity S * ((profileTotalWeight S : ℝ) * (Fintype.card S.B : ℝ)) := by
    rw [hdens, div_mul_cancel₀ _ (ne_of_gt hden_pos)]
  rw [hsum_eq]
  have hFcast : (F : ℝ) = (4 : ℝ) ^ Fintype.card S.B * (L : ℝ) ^ 5 := by
    dsimp only [F]
    push_cast
    rfl
  have hMcast : (profileTotalWeight S : ℝ) =
      (Fintype.card S.B : ℝ) * (4 : ℝ) ^ Fintype.card S.B := by
    unfold profileTotalWeight
    push_cast
    rfl
  rw [hFcast]
  calc ((L : ℝ) ^ 5 * ((4 : ℝ) ^ Fintype.card S.B * (L : ℝ) ^ 5)) *
        (maskedCrossDensity S * ((profileTotalWeight S : ℝ) * (Fintype.card S.B : ℝ)))
      = maskedCrossDensity S *
          (((Fintype.card S.B : ℝ) * (4 : ℝ) ^ Fintype.card S.B) * (L : ℝ) ^ 5) *
          ((profileTotalWeight S : ℝ) * (L : ℝ) ^ 5) := by ring
    _ = maskedCrossDensity S * ((profileTotalWeight S : ℝ) * (L : ℝ) ^ 5) ^ 2 := by
        rw [← hMcast]; ring

lemma transport_to_fin {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ G' : SimpleGraph (Fin (Fintype.card V)),
      (octahedronGraph.Free G → octahedronGraph.Free G') ∧
      Nat.card G'.edgeSet = Nat.card G.edgeSet ∧
      ∀ I : Finset (Fin (Fintype.card V)), G'.IsIndepSet (I : Set (Fin (Fintype.card V))) →
        ∃ J : Finset V, G.IsIndepSet (J : Set V) ∧ J.card = I.card := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) :=
    { Adj := fun i j => G.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
      loopless := ⟨fun i h => G.loopless.irrefl (e.symm i) h⟩ }
  refine ⟨G', ?_, ?_, ?_⟩
  · intro hfree ⟨f⟩
    apply hfree
    refine ⟨⟨⟨fun x => e.symm (f x), fun h => f.toHom.map_adj h⟩,
      e.symm.injective.comp f.injective⟩⟩
  · have hequiv : G'.edgeSet ≃ G.edgeSet :=
      { toFun := fun ⟨s, hs⟩ => ⟨Sym2.map e.symm s, by
          induction s using Sym2.ind with
          | _ i j => simpa [G'] using hs⟩
        invFun := fun ⟨s, hs⟩ => ⟨Sym2.map e s, by
          induction s using Sym2.ind with
          | _ u v => simpa [G'] using hs⟩
        left_inv := fun ⟨s, _⟩ => by
          apply Subtype.ext
          change Sym2.map e (Sym2.map e.symm s) = s
          rw [Sym2.map_map]
          have hcomp : (⇑e ∘ ⇑e.symm) = id := funext (fun i => e.apply_symm_apply i)
          rw [hcomp, Sym2.map_id]
          rfl
        right_inv := fun ⟨s, _⟩ => by
          apply Subtype.ext
          change Sym2.map e.symm (Sym2.map e s) = s
          rw [Sym2.map_map]
          have hcomp : (⇑e.symm ∘ ⇑e) = id := funext (fun u => e.symm_apply_apply u)
          rw [hcomp, Sym2.map_id]
          rfl }
    exact Nat.card_congr hequiv
  · intro I hI
    refine ⟨I.map e.symm.toEmbedding, ?_, Finset.card_map _⟩
    intro u hu v hv huv
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hu hv
    rcases hu with ⟨i, hiI, rfl⟩
    rcases hv with ⟨j, hjI, rfl⟩
    have hij : i ≠ j := fun h => huv (by rw [h])
    exact hI hiI hjI hij

lemma indepNum_lt_of_forall {V : Type*} [Fintype V] (G : SimpleGraph V) (K : ℝ)
    (h : ∀ I : Finset V, G.IsIndepSet (I : Set V) → (I.card : ℝ) < K) :
    (G.indepNum : ℝ) < K := by
  rcases G.exists_isNIndepSet_indepNum with ⟨I, hI⟩
  have hcard : I.card = G.indepNum := hI.card_eq
  have hlt := h I hI.isIndepSet
  rwa [hcard] at hlt

theorem refute_erdos_579_from_inputs
    (hMask : MaskCorrelationProp) (hStage : ExistsStageProp) :
    ¬ (letI := Classical.propDecidable;
       open Filter SimpleGraph in
       let octahedron : SimpleGraph (Σ _ : Fin 3, Fin 2) :=
         completeMultipartiteGraph (fun _ : Fin 3 => Fin 2);
       ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
         ∀ G : SimpleGraph (Fin n), octahedron.Free G →
           δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
             c * n ≤ (G.indepNum : ℝ)) := by
  intro hConjecture
  rcases hConjecture ((3 : ℝ) / 2048) (by norm_num) with ⟨c, hc, hEv⟩
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨N, hN⟩
  let ε : ℝ := min (1 / 4) (min (c / 8) (3 / 1024))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact lt_min (by norm_num) (lt_min (by linarith) (by norm_num))
  have hε_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have hε_c : ε ≤ c / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_p : ε ≤ 3 / 1024 := le_trans (min_le_right _ _) (min_le_right _ _)
  rcases maskedCompatibility_uniform_indep_bound hMask ε hε_pos with ⟨R, d, hd, hCompat⟩
  let η₀ : ℝ := min (d / 2) (d / (8 * ((R : ℝ) ^ 2 + 1)))
  have hη₀_pos : 0 < η₀ := by
    dsimp only [η₀]
    exact lt_min (by linarith) (div_pos hd (by positivity))
  let r₀ : ℝ := (c / 4) ^ 2
  have hr₀_pos : 0 < r₀ := sq_pos_of_pos (by linarith)
  rcases hStage η₀ r₀ hη₀_pos hr₀_pos with ⟨S, hBinv, hStarBnd, hIndRatio⟩
  let _ := S.instFintype
  let _ := S.instNonempty
  have hS_cond : 1 / (Fintype.card S.B : ℝ) + 4 * (R : ℝ) ^ 2 * S.star_mass_bound ≤ d := by
    have h1 : 1 / (Fintype.card S.B : ℝ) ≤ d / 2 := le_trans hBinv (min_le_left _ _)
    have h2 : S.star_mass_bound ≤ d / (8 * ((R : ℝ) ^ 2 + 1)) :=
      le_trans hStarBnd (min_le_right _ _)
    have hRpos : (0 : ℝ) < (R : ℝ) ^ 2 + 1 := by positivity
    have h3 : 4 * (R : ℝ) ^ 2 * S.star_mass_bound ≤ d / 2 := by
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (R : ℝ) ^ 2)
      have hfrac : 4 * (R : ℝ) ^ 2 * (d / (8 * ((R : ℝ) ^ 2 + 1))) ≤ d / 2 := by
        have hden : (0 : ℝ) < 8 * ((R : ℝ) ^ 2 + 1) := by positivity
        rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      exact le_trans hmul hfrac
    linarith
  have hMsum : ∑ q : StageProfile S, profileMult S q = profileTotalWeight S := sum_profileMult S
  have hMpos : 0 < ∑ q : StageProfile S, profileMult S q := by
    rw [hMsum]
    exact profileTotalWeight_pos S
  have hIndA : ∀ F : Finset (StageProfile S),
      (∀ q₁ ∈ F, ∀ q₂ ∈ F, ¬ (maskedCompatibilityGraph S).Adj q₁ q₂) →
      (∑ q ∈ F, (profileMult S q : ℝ)) ≤ ε * (∑ q : StageProfile S, (profileMult S q : ℝ)) := by
    intro F hF
    have hmass := hCompat S hS_cond (fun q => q ∈ F) (fun q₁ q₂ h1 h2 => hF q₁ h1 q₂ h2)
    rw [maskedProfileMass_eq_sum_profileMult] at hmass
    have htotpos : (0 : ℝ) < (profileTotalWeight S : ℝ) :=
      Nat.cast_pos.mpr (profileTotalWeight_pos S)
    have hsum_eq : ∑ q : StageProfile S,
        (@ite ℝ (q ∈ F) (Classical.propDecidable (q ∈ F)) (profileMult S q : ℝ) 0) =
        ∑ q ∈ F, (profileMult S q : ℝ) := by
      trans (∑ q : StageProfile S, if q ∈ F then (profileMult S q : ℝ) else 0)
      · exact Finset.sum_congr rfl (fun q _ => ite_dec_eq _ _ _ _)
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [div_lt_iff₀ htotpos] at hmass
    have hmass' : ∑ q ∈ F, (profileMult S q : ℝ) < ε * (profileTotalWeight S : ℝ) := by
      rwa [← hsum_eq]
    have hcast : ∑ q : StageProfile S, (profileMult S q : ℝ) = (profileTotalWeight S : ℝ) := by
      exact_mod_cast hMsum
    rw [hcast]
    exact le_of_lt hmass'
  rcases eventually_exists_good_bernoulli (maskedCompatibilityGraph S) (profileMult S)
      (profileMult_pos S) hMpos ε ε ε hε_pos hε_pos hIndA with ⟨L_A, hL_A⟩
  have hIndB : (S.HB.indepNum : ℝ) ≤ r₀ * (Fintype.card S.B : ℝ) :=
    le_trans S.indep_le (mul_le_mul_of_nonneg_right hIndRatio (Nat.cast_nonneg _))
  have hTB_base : TriangleFree S.HB := S.triangleFree
  rcases eventually_exists_good_matching S.HB hTB_base r₀ ε hr₀_pos hε_pos hIndB with ⟨F_B, hF_B⟩
  let ord := Fintype.equivFin S.B
  let L : ℕ := max (max L_A 2) (max F_B N)
  have hL_ge_LA : L_A ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL_ge_2 : 2 ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL_ge_FB : F_B ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL_ge_N : N ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  let F : ℕ := 4 ^ Fintype.card S.B * L ^ 5
  have hF_ge_FB : F_B ≤ F := by
    have h1 : 1 ≤ 4 ^ Fintype.card S.B := Nat.one_le_pow _ _ (by norm_num)
    have h2 : L ≤ L ^ 5 := Nat.le_self_pow (by norm_num) L
    have h3 : L ≤ F := by
      calc L = 1 * L := (one_mul L).symm
        _ ≤ 4 ^ Fintype.card S.B * L ^ 5 := Nat.mul_le_mul h1 h2
    exact le_trans hL_ge_FB h3
  rcases hL_A L hL_ge_LA with ⟨ωA, hCleanA, hIndepA⟩
  rcases hF_B F hF_ge_FB with ⟨ωB, hCleanB, hIndepB⟩
  let GA_raw := bernoulliGraph (maskedCompatibilityGraph S) (profileMult S) L ωA
  let GB_raw := matchingGraph S.HB ord F ωB
  let GA := cleanedGraph GA_raw
  let GB := cleanedGraph GB_raw
  let A_clean := {v : BlowupVertex (profileMult S) L // v ∉ cleanupVertices GA_raw}
  let B_clean := {v : S.B × Fin F // v ∉ cleanupVertices GB_raw}
  let G_two := twoPartGraph GA GB (fun a b => maskedCross S a.1.1 b.1.1)
  have hFree_two : octahedronGraph.Free G_two := by
    refine twoPartGraph_octahedron_free S GA GB
      (fun a : A_clean => a.1.1) (fun b : B_clean => b.1.1)
      (cleanedGraph_triangleFree GA_raw) (cleanedGraph_c4Free GA_raw)
      (cleanedGraph_triangleFree GB_raw) (cleanedGraph_c4Free GB_raw)
      (fun _ _ h => h.1)
      (fun _ _ h => matchingGraph_proj S.HB ord F ωB h)
      (fun b w z hbw hbz hwz =>
        matchingGraph_hLeaves S.HB ord F ωB hbw hbz (fun h => hwz (Subtype.ext h)))
  rcases transport_to_fin G_two with ⟨G', hFree', hEdge', hInd'⟩
  let n : ℕ := Fintype.card (A_clean ⊕ B_clean)
  let t : ℝ := (profileTotalWeight S : ℝ) * (L : ℝ) ^ 5
  have ht_pos : 0 < t := by
    dsimp only [t]
    exact mul_pos (Nat.cast_pos.mpr (profileTotalWeight_pos S))
      (pow_pos (Nat.cast_pos.mpr (by omega : 0 < L)) 5)
  have ht_A : (∑ q : StageProfile S, (profileMult S q : ℝ)) * (L : ℝ) ^ 5 = t := by
    dsimp only [t]
    congr 1
    exact_mod_cast hMsum
  have ht_B : (Fintype.card S.B : ℝ) * (F : ℝ) = t := by
    dsimp only [t, F, profileTotalWeight]
    push_cast
    ring
  have hcardVA : (Fintype.card (BlowupVertex (profileMult S) L) : ℝ) = t := by
    rw [card_blowupVertex, hMsum]
    push_cast
    rfl
  have hcardVB : (Fintype.card (S.B × Fin F) : ℝ) = t := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact ht_B
  rw [ht_A] at hCleanA hIndepA
  rw [ht_B] at hCleanB hIndepB
  have hcardA_add : (Fintype.card A_clean : ℝ) + ((cleanupVertices GA_raw).card : ℝ) = t := by
    have hnat := cleanedGraph_card_add GA_raw
    have hcast : (Fintype.card A_clean : ℝ) + ((cleanupVertices GA_raw).card : ℝ) =
        (Fintype.card (BlowupVertex (profileMult S) L) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hcardB_add : (Fintype.card B_clean : ℝ) + ((cleanupVertices GB_raw).card : ℝ) = t := by
    have hnat := cleanedGraph_card_add GB_raw
    have hcast : (Fintype.card B_clean : ℝ) + ((cleanupVertices GB_raw).card : ℝ) =
        (Fintype.card (S.B × Fin F) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hn_eq : (n : ℝ) = (Fintype.card A_clean : ℝ) + (Fintype.card B_clean : ℝ) := by
    dsimp only [n]
    rw [Fintype.card_sum]
    push_cast
    rfl
  have hn_le : (n : ℝ) ≤ 2 * t := by
    have h1 : (0 : ℝ) ≤ ((cleanupVertices GA_raw).card : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((cleanupVertices GB_raw).card : ℝ) := Nat.cast_nonneg _
    linarith only [hn_eq, hcardA_add, hcardB_add, h1, h2]
  have hn_ge : (3 / 2 : ℝ) * t < (n : ℝ) := by
    have hεt : ε * t ≤ (1 / 4 : ℝ) * t :=
      mul_le_mul_of_nonneg_right hε_quarter (le_of_lt ht_pos)
    linarith only [hn_eq, hcardA_add, hcardB_add, hCleanA, hCleanB, hεt]
  have hn_ge_N : N ≤ n := by
    have hL_le_t : (L : ℝ) ≤ t := by
      have hM1 : (1 : ℝ) ≤ (profileTotalWeight S : ℝ) := by
        exact_mod_cast profileTotalWeight_pos S
      have hL5 : (L : ℝ) ≤ (L : ℝ) ^ 5 := by
        exact_mod_cast Nat.le_self_pow (by norm_num) L
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      dsimp only [t]
      nlinarith only [hM1, hL5, hL0]
    have hNr : (N : ℝ) ≤ (n : ℝ) := by
      have hNL : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge_N
      linarith only [hNL, hL_le_t, hn_ge, ht_pos]
    exact_mod_cast hNr
  have hEdge_dense : (3 : ℝ) / 2048 * (n : ℝ) ^ 2 ≤ (G'.edgeFinset.card : ℝ) := by
    have hcard_edge : (G'.edgeFinset.card : ℝ) = (Nat.card G'.edgeSet : ℝ) := by
      rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
    rw [hcard_edge, hEdge']
    have hcross_le : ((Finset.univ.filter (fun p : A_clean × B_clean =>
        maskedCross S p.1.1.1 p.2.1.1)).card : ℝ) ≤ (Nat.card G_two.edgeSet : ℝ) := by
      exact_mod_cast cross_card_le_edgeSet_card GA GB (fun a b => maskedCross S a.1.1 b.1.1)
    have hclean_ge := cleaned_cross_card_ge (cleanupVertices GA_raw) (cleanupVertices GB_raw)
      (fun (a : BlowupVertex (profileMult S) L) (b : S.B × Fin F) => maskedCross S a.1 b.1)
    have hclean_real : ((Finset.univ.filter (fun p : BlowupVertex (profileMult S) L × (S.B × Fin F) =>
        maskedCross S p.1.1 p.2.1)).card : ℝ) ≤
        ((Finset.univ.filter (fun p : A_clean × B_clean =>
          maskedCross S p.1.1.1 p.2.1.1)).card : ℝ) +
        ((cleanupVertices GA_raw).card : ℝ) * (Fintype.card (S.B × Fin F) : ℝ) +
        (Fintype.card (BlowupVertex (profileMult S) L) : ℝ) * ((cleanupVertices GB_raw).card : ℝ) := by
      exact_mod_cast hclean_ge
    rw [blowup_matching_cross_card S L, hcardVA, hcardVB] at hclean_real
    have hdens_ge : (3 : ℝ) / 128 ≤ maskedCrossDensity S := masked_cross_density_lower S
    have ht2_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
    have h1 : (3 : ℝ) / 128 * t ^ 2 ≤ maskedCrossDensity S * t ^ 2 :=
      mul_le_mul_of_nonneg_right hdens_ge ht2_nonneg
    have hdelA : ((cleanupVertices GA_raw).card : ℝ) * t ≤ ε * t ^ 2 := by
      calc ((cleanupVertices GA_raw).card : ℝ) * t
          ≤ (ε * t) * t := mul_le_mul_of_nonneg_right (le_of_lt hCleanA) (le_of_lt ht_pos)
        _ = ε * t ^ 2 := by ring
    have hdelB : t * ((cleanupVertices GB_raw).card : ℝ) ≤ ε * t ^ 2 := by
      calc t * ((cleanupVertices GB_raw).card : ℝ)
          ≤ t * (ε * t) := mul_le_mul_of_nonneg_left (le_of_lt hCleanB) (le_of_lt ht_pos)
        _ = ε * t ^ 2 := by ring
    have h2 : ((3 : ℝ) / 128 - 2 * ε) * t ^ 2 ≤ (Nat.card G_two.edgeSet : ℝ) := by
      linarith only [hcross_le, hclean_real, h1, hdelA, hdelB]
    have hn2_le : (n : ℝ) ^ 2 ≤ 4 * t ^ 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith only [hn_le, hn0]
    have hcoef : (3 : ℝ) / 512 ≤ (3 : ℝ) / 128 - 2 * ε := by linarith only [hε_p]
    have h3 : (3 : ℝ) / 2048 * (n : ℝ) ^ 2 ≤ ((3 : ℝ) / 128 - 2 * ε) * t ^ 2 := by
      calc (3 : ℝ) / 2048 * (n : ℝ) ^ 2
          ≤ (3 : ℝ) / 2048 * (4 * t ^ 2) := mul_le_mul_of_nonneg_left hn2_le (by norm_num)
        _ = (3 : ℝ) / 512 * t ^ 2 := by ring
        _ ≤ ((3 : ℝ) / 128 - 2 * ε) * t ^ 2 := mul_le_mul_of_nonneg_right hcoef ht2_nonneg
    exact le_trans h3 h2
  have hInd_small : (G'.indepNum : ℝ) < c * (n : ℝ) := by
    refine indepNum_lt_of_forall G' (c * (n : ℝ)) (fun I hI => ?_)
    rcases hInd' I hI with ⟨J, hJind, hJcard⟩
    let JA : Finset A_clean := Finset.univ.filter (fun a => Sum.inl a ∈ J)
    let JB : Finset B_clean := Finset.univ.filter (fun b => Sum.inr b ∈ J)
    have hJsplit : J.card = JA.card + JB.card := by
      have hunion : J = JA.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          JB.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x
        cases x with
        | inl a => simp [JA]
        | inr b => simp [JB]
      have hdisj : Disjoint (JA.map ⟨Sum.inl, Sum.inl_injective⟩)
          (JB.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
        rcases hx1 with ⟨a, _, rfl⟩
        rcases hx2 with ⟨b, _, h⟩
        exact Sum.inl_ne_inr h.symm
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    let JA_raw : Finset (BlowupVertex (profileMult S) L) :=
      JA.map ⟨Subtype.val, Subtype.val_injective⟩
    have hJA_ind : GA_raw.IsIndepSet (JA_raw : Set (BlowupVertex (profileMult S) L)) := by
      intro u hu v hv huv
      simp only [JA_raw, Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Function.Embedding.coeFn_mk] at hu hv
      rcases hu with ⟨a₁, ha₁, rfl⟩
      rcases hv with ⟨a₂, ha₂, rfl⟩
      simp only [JA, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      have hne : (Sum.inl a₁ : A_clean ⊕ B_clean) ≠ Sum.inl a₂ :=
        fun h => huv (congrArg Subtype.val (Sum.inl.inj h))
      exact hJind ha₁ ha₂ hne
    let JB_raw : Finset (S.B × Fin F) := JB.map ⟨Subtype.val, Subtype.val_injective⟩
    have hJB_ind : GB_raw.IsIndepSet (JB_raw : Set (S.B × Fin F)) := by
      intro u hu v hv huv
      simp only [JB_raw, Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Function.Embedding.coeFn_mk] at hu hv
      rcases hu with ⟨b₁, hb₁, rfl⟩
      rcases hv with ⟨b₂, hb₂, rfl⟩
      simp only [JB, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      have hne : (Sum.inr b₁ : A_clean ⊕ B_clean) ≠ Sum.inr b₂ :=
        fun h => huv (congrArg Subtype.val (Sum.inr.inj h))
      exact hJind hb₁ hb₂ hne
    have hJA_lt : (JA.card : ℝ) < (ε + ε) * t := by
      have h := hIndepA JA_raw hJA_ind
      simpa [JA_raw] using h
    have hJB_lt : (JB.card : ℝ) < 2 * Real.sqrt r₀ * t := by
      have h := hIndepB JB_raw hJB_ind
      simpa [JB_raw] using h
    have hsqrt : Real.sqrt r₀ = c / 4 := by
      dsimp only [r₀]
      exact Real.sqrt_sq (by linarith only [hc])
    rw [hsqrt] at hJB_lt
    have hIcard : (I.card : ℝ) = (JA.card : ℝ) + (JB.card : ℝ) := by
      have : I.card = JA.card + JB.card := hJcard.symm.trans hJsplit
      exact_mod_cast this
    have hsum_coef : (ε + ε + 2 * (c / 4)) * t ≤ (3 / 4 : ℝ) * c * t := by
      have h1 : ε + ε + 2 * (c / 4) ≤ (3 / 4 : ℝ) * c := by linarith only [hε_c]
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt ht_pos)
    have hcn : (3 / 4 : ℝ) * c * t < c * (n : ℝ) := by
      have h1 : c * ((3 / 2 : ℝ) * t) < c * (n : ℝ) := mul_lt_mul_of_pos_left hn_ge hc
      have h2 : (3 / 4 : ℝ) * c * t < c * ((3 / 2 : ℝ) * t) := by
        have hct : 0 < c * t := mul_pos hc ht_pos
        linarith only [hct]
      exact lt_trans h2 h1
    linarith only [hIcard, hJA_lt, hJB_lt, hsum_coef, hcn]
  have hFinal := hN n hn_ge_N G' (hFree' hFree_two) hEdge_dense
  linarith only [hFinal, hInd_small]

end PartB

end

end Erdos579Refute

theorem Conjectures.Cuts.Refute412208b834ccd835a3d4e80a : ¬ (
letI := Classical.propDecidable;
open Filter SimpleGraph in
let octahedron : SimpleGraph (Σ _ : Fin 3, Fin 2) :=
  completeMultipartiteGraph (fun _ : Fin 3 => Fin 2);
∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), octahedron.Free G →
        δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
          c * n ≤ (G.indepNum : ℝ)
) :=
  Erdos579Refute.PartB.refute_erdos_579_from_inputs.{0}
    Erdos579Refute.PartA.mask_correlation_proved.{0}
    Erdos579Refute.PartA.exists_stage_proved
