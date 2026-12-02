import Mathlib
import Conjectures.JoshiAbc.RedTeamCounterexampleThetaVolume

open scoped BigOperators

noncomputable section

namespace Conjectures.JoshiAbc.RedTeamJointThetaMinors_aux

/-- Ultrametric strict triangle inequality: if `‖y‖ < ‖x‖`, then `‖x + y‖ = ‖x‖`. -/
lemma ultra_add_eq_left {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x y : K} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  have hle : ‖x + y‖ ≤ ‖x‖ := by
    have h1 := IsUltrametricDist.norm_add_le_max x y
    rwa [max_eq_left h.le] at h1
  refine le_antisymm hle ?_
  by_contra! hlt
  have h2 := IsUltrametricDist.norm_add_le_max (x + y) (-y)
  rw [add_neg_cancel_right, norm_neg] at h2
  exact (not_lt_of_ge h2) (max_lt hlt h)

/-- `b ^ d - a ^ d = (b - a) * diffPoly d a b`. -/
def diffPoly {K : Type*} [CommRing K] (d : ℕ) (a b : K) : K :=
  ∑ k ∈ Finset.range d, a ^ k * b ^ (d - 1 - k)

lemma pow_sub_pow_eq {K : Type*} [CommRing K] (d : ℕ) (a b : K) :
    b ^ d - a ^ d = (b - a) * diffPoly d a b := by
  unfold diffPoly
  induction d with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hcongr : ∑ k ∈ Finset.range t, a ^ k * b ^ (t - k) =
        b * ∑ k ∈ Finset.range t, a ^ k * b ^ (t - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkt : k < t := Finset.mem_range.mp hk
      have heq : t - k = (t - 1 - k) + 1 := by omega
      rw [heq, pow_succ]
      ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [hcongr, ← mul_assoc, mul_comm (b - a) b, mul_assoc, ← ih]
    ring

lemma norm_diffPoly_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (d : ℕ) : ‖diffPoly d a b‖ ≤ 1 := by
  unfold diffPoly
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
  rw [norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg a) ha) (pow_nonneg (norm_nonneg b) _)
    (pow_le_one₀ (norm_nonneg b) hb)

/-- Second divided difference: `diffPoly d a c - diffPoly d a b = (c - b) * diffPoly2 d a b c`. -/
def diffPoly2 {K : Type*} [CommRing K] (d : ℕ) (a b c : K) : K :=
  ∑ k ∈ Finset.range d, a ^ k * diffPoly (d - 1 - k) b c

lemma diffPoly_sub_eq {K : Type*} [CommRing K] (d : ℕ) (a b c : K) :
    diffPoly d a c - diffPoly d a b = (c - b) * diffPoly2 d a b c := by
  unfold diffPoly diffPoly2
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, pow_sub_pow_eq]
  ring

lemma norm_diffPoly2_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b c : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (d : ℕ) :
    ‖diffPoly2 d a b c‖ ≤ 1 := by
  unfold diffPoly2
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg a) ha) (norm_nonneg _)
    (norm_diffPoly_le_one hb hc _)

/-- 3x3 determinant of three row functions evaluated at `(u, v, w)`. -/
def det3 {K : Type*} [CommRing K] (f1 f2 f3 : K → K) (u v w : K) : K :=
  f1 u * (f2 v * f3 w - f2 w * f3 v) -
  f1 v * (f2 u * f3 w - f2 w * f3 u) +
  f1 w * (f2 u * f3 v - f2 v * f3 u)

lemma det3_add_1 {K : Type*} [CommRing K] (f1 g1 f2 f3 : K → K) (u v w : K) :
    det3 (fun x => f1 x + g1 x) f2 f3 u v w = det3 f1 f2 f3 u v w + det3 g1 f2 f3 u v w := by
  unfold det3; ring

lemma det3_add_2 {K : Type*} [CommRing K] (f1 f2 g2 f3 : K → K) (u v w : K) :
    det3 f1 (fun x => f2 x + g2 x) f3 u v w = det3 f1 f2 f3 u v w + det3 f1 g2 f3 u v w := by
  unfold det3; ring

lemma det3_add_3 {K : Type*} [CommRing K] (f1 f2 f3 g3 : K → K) (u v w : K) :
    det3 f1 f2 (fun x => f3 x + g3 x) u v w = det3 f1 f2 f3 u v w + det3 f1 f2 g3 u v w := by
  unfold det3; ring

lemma det3_smul_1 {K : Type*} [CommRing K] (c : K) (f1 f2 f3 : K → K) (u v w : K) :
    det3 (fun x => c * f1 x) f2 f3 u v w = c * det3 f1 f2 f3 u v w := by
  unfold det3; ring

lemma det3_smul_2 {K : Type*} [CommRing K] (c : K) (f1 f2 f3 : K → K) (u v w : K) :
    det3 f1 (fun x => c * f2 x) f3 u v w = c * det3 f1 f2 f3 u v w := by
  unfold det3; ring

lemma det3_smul_3 {K : Type*} [CommRing K] (c : K) (f1 f2 f3 : K → K) (u v w : K) :
    det3 f1 f2 (fun x => c * f3 x) u v w = c * det3 f1 f2 f3 u v w := by
  unfold det3; ring

lemma det3_sum_1 {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (F : ι → K → K) (f2 f3 : K → K) (u v w : K) :
    det3 (fun x => ∑ i ∈ s, F i x) f2 f3 u v w = ∑ i ∈ s, det3 (F i) f2 f3 u v w := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold det3; simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [det3_add_1, ih]

lemma det3_sum_2 {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (f1 : K → K) (F : ι → K → K) (f3 : K → K) (u v w : K) :
    det3 f1 (fun x => ∑ i ∈ s, F i x) f3 u v w = ∑ i ∈ s, det3 f1 (F i) f3 u v w := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold det3; simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [det3_add_2, ih]

lemma det3_sum_3 {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (f1 f2 : K → K) (F : ι → K → K) (u v w : K) :
    det3 f1 f2 (fun x => ∑ i ∈ s, F i x) u v w = ∑ i ∈ s, det3 f1 f2 (F i) u v w := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold det3; simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [det3_add_3, ih]

lemma det3_monomial_factor {K : Type*} [CommRing K] (d1 d2 d3 : ℕ) (u v w : K) :
    det3 (fun x => x ^ d1) (fun x => x ^ d2) (fun x => x ^ d3) u v w =
      (v - u) * (w - u) * (w - v) *
        (u ^ d1 * (diffPoly d2 u v * diffPoly2 d3 u v w - diffPoly d3 u v * diffPoly2 d2 u v w) -
         diffPoly d1 u v * (u ^ d2 * diffPoly2 d3 u v w - u ^ d3 * diffPoly2 d2 u v w) +
         diffPoly2 d1 u v w * (u ^ d2 * diffPoly d3 u v - u ^ d3 * diffPoly d2 u v)) := by
  have hv1 : v ^ d1 = u ^ d1 + (v - u) * diffPoly d1 u v := by
    have := pow_sub_pow_eq d1 u v; linear_combination this
  have hv2 : v ^ d2 = u ^ d2 + (v - u) * diffPoly d2 u v := by
    have := pow_sub_pow_eq d2 u v; linear_combination this
  have hv3 : v ^ d3 = u ^ d3 + (v - u) * diffPoly d3 u v := by
    have := pow_sub_pow_eq d3 u v; linear_combination this
  have hw1 : w ^ d1 = u ^ d1 + (w - u) * (diffPoly d1 u v + (w - v) * diffPoly2 d1 u v w) := by
    have h1 := pow_sub_pow_eq d1 u w
    have h2 := diffPoly_sub_eq d1 u v w
    linear_combination h1 + (w - u) * h2
  have hw2 : w ^ d2 = u ^ d2 + (w - u) * (diffPoly d2 u v + (w - v) * diffPoly2 d2 u v w) := by
    have h1 := pow_sub_pow_eq d2 u w
    have h2 := diffPoly_sub_eq d2 u v w
    linear_combination h1 + (w - u) * h2
  have hw3 : w ^ d3 = u ^ d3 + (w - u) * (diffPoly d3 u v + (w - v) * diffPoly2 d3 u v w) := by
    have h1 := pow_sub_pow_eq d3 u w
    have h2 := diffPoly_sub_eq d3 u v w
    linear_combination h1 + (w - u) * h2
  unfold det3
  dsimp only
  rw [hv1, hv2, hv3, hw1, hw2, hw3]
  ring

lemma norm_det3_monomial_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {u v w : K} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (d1 d2 d3 : ℕ) :
    ‖det3 (fun x => x ^ d1) (fun x => x ^ d2) (fun x => x ^ d3) u v w‖ ≤
      ‖v - u‖ * ‖w - u‖ * ‖w - v‖ := by
  rw [det3_monomial_factor, norm_mul, norm_mul, norm_mul]
  have h1 : ∀ a b : K, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a - b‖ ≤ 1 := fun a b ha hb => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max a (-b)).trans (max_le ha (by simpa using hb))
  have h2 : ∀ a b : K, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a + b‖ ≤ 1 := fun a b ha hb =>
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  have h3 : ∀ a b : K, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a * b‖ ≤ 1 := fun a b ha hb => by
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg b) hb
  have hu1 : ‖u ^ d1‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg u) hu
  have hu2 : ‖u ^ d2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg u) hu
  have hu3 : ‖u ^ d3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg u) hu
  have hp1 : ‖diffPoly d1 u v‖ ≤ 1 := norm_diffPoly_le_one hu hv d1
  have hp2 : ‖diffPoly d2 u v‖ ≤ 1 := norm_diffPoly_le_one hu hv d2
  have hp3 : ‖diffPoly d3 u v‖ ≤ 1 := norm_diffPoly_le_one hu hv d3
  have hq1 : ‖diffPoly2 d1 u v w‖ ≤ 1 := norm_diffPoly2_le_one hu hv hw d1
  have hq2 : ‖diffPoly2 d2 u v w‖ ≤ 1 := norm_diffPoly2_le_one hu hv hw d2
  have hq3 : ‖diffPoly2 d3 u v w‖ ≤ 1 := norm_diffPoly2_le_one hu hv hw d3
  have hS : ‖u ^ d1 * (diffPoly d2 u v * diffPoly2 d3 u v w - diffPoly d3 u v * diffPoly2 d2 u v w) -
      diffPoly d1 u v * (u ^ d2 * diffPoly2 d3 u v w - u ^ d3 * diffPoly2 d2 u v w) +
      diffPoly2 d1 u v w * (u ^ d2 * diffPoly d3 u v - u ^ d3 * diffPoly d2 u v)‖ ≤ 1 :=
    h2 _ _ (h1 _ _ (h3 _ _ hu1 (h1 _ _ (h3 _ _ hp2 hq3) (h3 _ _ hp3 hq2)))
      (h3 _ _ hp1 (h1 _ _ (h3 _ _ hu2 hq3) (h3 _ _ hu3 hq2))))
      (h3 _ _ hq1 (h1 _ _ (h3 _ _ hu2 hp3) (h3 _ _ hu3 hp2)))
  exact mul_le_of_le_one_right (by positivity) hS

lemma det3_123 {K : Type*} [CommRing K] (u v w : K) :
    det3 (fun x => x ^ 1) (fun x => x ^ 2) (fun x => x ^ 3) u v w =
      (v - u) * (w - u) * (w - v) * (u * v * w) := by
  unfold det3; ring

/-- Cyclic convolution on `Fin 7 → K`. -/
def conv7 {K : Type*} [CommRing K] (a b : Fin 7 → K) : Fin 7 → K :=
  fun d => ∑ x : Fin 7, a x * b (d - x)

def unit7 {K : Type*} [CommRing K] : Fin 7 → K :=
  fun d => if d = 0 then 1 else 0

def convPow7 {K : Type*} [CommRing K] (a : Fin 7 → K) : ℕ → (Fin 7 → K)
  | 0 => unit7
  | k + 1 => conv7 (convPow7 a k) a

def eval7 {K : Type*} [CommRing K] (a : Fin 7 → K) (w : K) : K :=
  ∑ d : Fin 7, a d * w ^ d.val

lemma eval7_unit7 {K : Type*} [CommRing K] (w : K) : eval7 unit7 w = 1 := by
  unfold eval7 unit7
  rw [Finset.sum_eq_single (0 : Fin 7)]
  · simp
  · intro d _ hd; simp [hd]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pow_fin7_add {K : Type*} [CommRing K] {w : K} (hw : w ^ 7 = 1) (x y : Fin 7) :
    w ^ x.val * w ^ y.val = w ^ (x + y).val := by
  rw [← pow_add]
  have hval : (x + y).val = (x.val + y.val) % 7 := rfl
  rw [hval]
  have hdiv := (Nat.div_add_mod (x.val + y.val) 7).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, hw, one_pow, one_mul]

lemma zpow_eq_fin7_pow {K : Type*} [DivisionRing K] {w : K} (hw : w ^ 7 = 1) (m : ℤ) :
    w ^ m = w ^ (Int.toNat (m % 7)) := by
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 7 ≠ 0)] at hw; exact zero_ne_one hw
  have hmod_nn : 0 ≤ m % 7 := Int.emod_nonneg m (by decide)
  have hdiv : m = 7 * (m / 7) + ((Int.toNat (m % 7) : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hmod_nn]
    omega
  conv_lhs => rw [hdiv]
  rw [zpow_add₀ hw0, zpow_mul, zpow_ofNat, hw, one_zpow, one_mul, zpow_natCast]

lemma eval7_conv7 {K : Type*} [CommRing K] {w : K} (hw : w ^ 7 = 1) (a b : Fin 7 → K) :
    eval7 (conv7 a b) w = eval7 a w * eval7 b w := by
  unfold eval7 conv7
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_bij (fun d _ => d - x) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro d1 _ d2 _ h; exact sub_left_inj.mp h
  · intro y _; exact ⟨y + x, Finset.mem_univ _, add_sub_cancel_right y x⟩
  · intro d _
    have hdx : x + (d - x) = d := add_sub_cancel x d
    have hpow : w ^ x.val * w ^ (d - x).val = w ^ d.val := by
      rw [pow_fin7_add hw, hdx]
    calc a x * b (d - x) * w ^ d.val = a x * b (d - x) * (w ^ x.val * w ^ (d - x).val) := by rw [hpow]
      _ = a x * w ^ x.val * (b (d - x) * w ^ (d - x).val) := by ring

lemma eval7_convPow7 {K : Type*} [CommRing K] {w : K} (hw : w ^ 7 = 1) (a : Fin 7 → K) (k : ℕ) :
    eval7 (convPow7 a k) w = (eval7 a w) ^ k := by
  induction k with
  | zero => simp [convPow7, eval7_unit7]
  | succ m ih => rw [convPow7, eval7_conv7 hw, ih, pow_succ]

lemma norm_conv7_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : Fin 7 → K} {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (ha : ∀ d, ‖a d‖ ≤ M) (hb : ∀ d, ‖b d‖ ≤ N) (d : Fin 7) :
    ‖conv7 a b d‖ ≤ M * N := by
  unfold conv7
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hM hN) fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul (ha x) (hb (d - x)) (norm_nonneg _) hM

lemma norm_convPow7_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a : Fin 7 → K} {M : ℝ} (hM : 0 ≤ M) (ha : ∀ d, ‖a d‖ ≤ M) (k : ℕ) (d : Fin 7) :
    ‖convPow7 a k d‖ ≤ M ^ k := by
  induction k generalizing d with
  | zero =>
    unfold convPow7 unit7
    split_ifs <;> simp
  | succ m ih =>
    rw [convPow7, pow_succ]
    exact norm_conv7_le (pow_nonneg hM m) hM ih ha d

lemma norm_det3_eval7_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a1 a2 a3 : Fin 7 → K} {M1 M2 M3 : ℝ}
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3)
    (ha1 : ∀ d, ‖a1 d‖ ≤ M1) (ha2 : ∀ d, ‖a2 d‖ ≤ M2) (ha3 : ∀ d, ‖a3 d‖ ≤ M3)
    {u v w : K} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖det3 (eval7 a1) (eval7 a2) (eval7 a3) u v w‖ ≤
      M1 * M2 * M3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) := by
  have hB : 0 ≤ M1 * M2 * M3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) := by positivity
  unfold eval7
  rw [det3_sum_1]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun d1 _ => ?_
  rw [det3_smul_1, det3_sum_2, norm_mul]
  have hB2 : 0 ≤ M2 * M3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) := by positivity
  have hinner2 : ‖∑ d2 : Fin 7, det3 (fun x => x ^ d1.val) (fun x => a2 d2 * x ^ d2.val)
      (fun x => ∑ d3 : Fin 7, a3 d3 * x ^ d3.val) u v w‖ ≤ M2 * M3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB2 fun d2 _ => ?_
    rw [det3_smul_2, det3_sum_3, norm_mul]
    have hB3 : 0 ≤ M3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) := by positivity
    have hinner3 : ‖∑ d3 : Fin 7, det3 (fun x => x ^ d1.val) (fun x => x ^ d2.val)
        (fun x => a3 d3 * x ^ d3.val) u v w‖ ≤ M3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB3 fun d3 _ => ?_
      rw [det3_smul_3, norm_mul]
      exact mul_le_mul (ha3 d3) (norm_det3_monomial_le hu hv hw d1.val d2.val d3.val) (norm_nonneg _) hM3
    calc ‖a2 d2‖ * ‖∑ d3 : Fin 7, det3 (fun x => x ^ d1.val) (fun x => x ^ d2.val)
            (fun x => a3 d3 * x ^ d3.val) u v w‖
        ≤ M2 * (M3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖)) := mul_le_mul (ha2 d2) hinner3 (norm_nonneg _) hM2
      _ = M2 * M3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) := by ring
  calc ‖a1 d1‖ * ‖∑ d2 : Fin 7, det3 (fun x => x ^ d1.val) (fun x => a2 d2 * x ^ d2.val)
          (fun x => ∑ d3 : Fin 7, a3 d3 * x ^ d3.val) u v w‖
      ≤ M1 * (M2 * M3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖)) := mul_le_mul (ha1 d1) hinner2 (norm_nonneg _) hM1
    _ = M1 * M2 * M3 * (‖v - u‖ * ‖w - u‖ * ‖w - v‖) := by ring

lemma norm_det3_perturbed {K : Type*} [NormedField K] [IsUltrametricDist K]
    {c1 c2 c3 : Fin 7 → K} {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1)
    (hc1 : ∀ d, ‖c1 d‖ ≤ M) (hc2 : ∀ d, ‖c2 d‖ ≤ M) (hc3 : ∀ d, ‖c3 d‖ ≤ M)
    {u v w : K} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖det3 (fun x => x ^ 1 + eval7 c1 x) (fun x => x ^ 2 + eval7 c2 x)
        (fun x => x ^ 3 + eval7 c3 x) u v w‖ = ‖v - u‖ * ‖w - u‖ * ‖w - v‖ := by
  let e1 : Fin 7 → K := fun d => if d = ⟨1, by decide⟩ then 1 else 0
  let e2 : Fin 7 → K := fun d => if d = ⟨2, by decide⟩ then 1 else 0
  let e3 : Fin 7 → K := fun d => if d = ⟨3, by decide⟩ then 1 else 0
  have he1 : eval7 e1 = fun x => x ^ 1 := by
    funext x; unfold eval7 e1
    rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin 7)]
    · simp
    · intro b _ hb; simp only [hb, ite_false, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have he2 : eval7 e2 = fun x => x ^ 2 := by
    funext x; unfold eval7 e2
    rw [Finset.sum_eq_single (⟨2, by decide⟩ : Fin 7)]
    · simp
    · intro b _ hb; simp only [hb, ite_false, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have he3 : eval7 e3 = fun x => x ^ 3 := by
    funext x; unfold eval7 e3
    rw [Finset.sum_eq_single (⟨3, by decide⟩ : Fin 7)]
    · simp
    · intro b _ hb; simp only [hb, ite_false, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hne1 : ∀ d, ‖e1 d‖ ≤ 1 := fun d => by dsimp only [e1]; split_ifs <;> simp
  have hne2 : ∀ d, ‖e2 d‖ ≤ 1 := fun d => by dsimp only [e2]; split_ifs <;> simp
  have hne3 : ∀ d, ‖e3 d‖ ≤ 1 := fun d => by dsimp only [e3]; split_ifs <;> simp
  set V : ℝ := ‖v - u‖ * ‖w - u‖ * ‖w - v‖
  have hV0 : 0 ≤ V := by positivity
  have hmain_norm : ‖det3 (eval7 e1) (eval7 e2) (eval7 e3) u v w‖ = V := by
    rw [he1, he2, he3, det3_123, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hu, hv, hw]
    ring
  have hsplit :
      det3 (fun x => x ^ 1 + eval7 c1 x) (fun x => x ^ 2 + eval7 c2 x)
          (fun x => x ^ 3 + eval7 c3 x) u v w =
        det3 (eval7 e1) (eval7 e2) (eval7 e3) u v w +
        (det3 (eval7 e1) (eval7 e2) (eval7 c3) u v w +
         det3 (eval7 e1) (eval7 c2) (eval7 e3) u v w +
         det3 (eval7 e1) (eval7 c2) (eval7 c3) u v w +
         det3 (eval7 c1) (eval7 e2) (eval7 e3) u v w +
         det3 (eval7 c1) (eval7 e2) (eval7 c3) u v w +
         det3 (eval7 c1) (eval7 c2) (eval7 e3) u v w +
         det3 (eval7 c1) (eval7 c2) (eval7 c3) u v w) := by
    rw [he1, he2, he3]
    rw [det3_add_1, det3_add_2, det3_add_2, det3_add_3, det3_add_3, det3_add_3, det3_add_3]
    ring
  have hM2 : M * M ≤ M := by nlinarith
  have hM3 : M * M * M ≤ M := by nlinarith
  have hadd : ∀ a b : K, ‖a‖ ≤ M * V → ‖b‖ ≤ M * V → ‖a + b‖ ≤ M * V := fun a b ha hb =>
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  have ht1 : ‖det3 (eval7 e1) (eval7 e2) (eval7 c3) u v w‖ ≤ M * V := by
    simpa [V] using norm_det3_eval7_le zero_le_one zero_le_one hM0 hne1 hne2 hc3 hu.le hv.le hw.le
  have ht2 : ‖det3 (eval7 e1) (eval7 c2) (eval7 e3) u v w‖ ≤ M * V := by
    simpa [V] using norm_det3_eval7_le zero_le_one hM0 zero_le_one hne1 hc2 hne3 hu.le hv.le hw.le
  have ht3 : ‖det3 (eval7 e1) (eval7 c2) (eval7 c3) u v w‖ ≤ M * V := by
    have h := norm_det3_eval7_le zero_le_one hM0 hM0 hne1 hc2 hc3 hu.le hv.le hw.le
    calc _ ≤ 1 * M * M * V := h
      _ = (M * M) * V := by ring
      _ ≤ M * V := mul_le_mul_of_nonneg_right hM2 hV0
  have ht4 : ‖det3 (eval7 c1) (eval7 e2) (eval7 e3) u v w‖ ≤ M * V := by
    simpa [V] using norm_det3_eval7_le hM0 zero_le_one zero_le_one hc1 hne2 hne3 hu.le hv.le hw.le
  have ht5 : ‖det3 (eval7 c1) (eval7 e2) (eval7 c3) u v w‖ ≤ M * V := by
    have h := norm_det3_eval7_le hM0 zero_le_one hM0 hc1 hne2 hc3 hu.le hv.le hw.le
    calc _ ≤ M * 1 * M * V := h
      _ = (M * M) * V := by ring
      _ ≤ M * V := mul_le_mul_of_nonneg_right hM2 hV0
  have ht6 : ‖det3 (eval7 c1) (eval7 c2) (eval7 e3) u v w‖ ≤ M * V := by
    have h := norm_det3_eval7_le hM0 hM0 zero_le_one hc1 hc2 hne3 hu.le hv.le hw.le
    calc _ ≤ M * M * 1 * V := h
      _ = (M * M) * V := by ring
      _ ≤ M * V := mul_le_mul_of_nonneg_right hM2 hV0
  have ht7 : ‖det3 (eval7 c1) (eval7 c2) (eval7 c3) u v w‖ ≤ M * V := by
    have h := norm_det3_eval7_le hM0 hM0 hM0 hc1 hc2 hc3 hu.le hv.le hw.le
    exact h.trans (mul_le_mul_of_nonneg_right hM3 hV0)
  have herr : ‖det3 (eval7 e1) (eval7 e2) (eval7 c3) u v w +
      det3 (eval7 e1) (eval7 c2) (eval7 e3) u v w +
      det3 (eval7 e1) (eval7 c2) (eval7 c3) u v w +
      det3 (eval7 c1) (eval7 e2) (eval7 e3) u v w +
      det3 (eval7 c1) (eval7 e2) (eval7 c3) u v w +
      det3 (eval7 c1) (eval7 c2) (eval7 e3) u v w +
      det3 (eval7 c1) (eval7 c2) (eval7 c3) u v w‖ ≤ M * V :=
    hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ ht1 ht2) ht3) ht4) ht5) ht6) ht7
  rw [hsplit]
  by_cases hV : V = 0
  · rw [hV, mul_zero] at herr
    have hmain0 : det3 (eval7 e1) (eval7 e2) (eval7 e3) u v w = 0 := norm_eq_zero.mp (hmain_norm.trans hV)
    have herr0 : _ = (0 : K) := norm_le_zero_iff.mp herr
    rw [hmain0, zero_add, herr0, norm_zero, hV]
  · have hVpos : 0 < V := lt_of_le_of_ne hV0 (Ne.symm hV)
    have hlt : M * V < ‖det3 (eval7 e1) (eval7 e2) (eval7 e3) u v w‖ := by
      rw [hmain_norm]; nlinarith
    rw [ultra_add_eq_left (herr.trans_lt hlt), hmain_norm]

/-- Norm of `1 - ζ ^ k` is constant for `1 ≤ k ≤ 6`, and `‖1 - ζ‖ ^ 6 = ‖(7 : K)‖`. -/
lemma prim_root_7_diff_norm {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 7) :
    (∀ k : ℕ, 1 ≤ k → k < 7 → ‖1 - ζ ^ k‖ = ‖1 - ζ‖) ∧ ‖1 - ζ‖ ^ 6 = ‖(7 : K)‖ := by
  have hζ1 : ‖ζ‖ = 1 := (AbcTheta.unit_norms ζ hζ).1
  have hle_pow : ∀ (x : K) (m : ℕ), ‖x‖ = 1 → ‖1 - x ^ m‖ ≤ ‖1 - x‖ := by
    intro x m hx
    have h1 : 1 - x ^ m = (1 - x) * diffPoly m x 1 := by
      have h := pow_sub_pow_eq m x 1
      simpa using h
    rw [h1, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_diffPoly_le_one hx.le (by simp) m)
  have hconst : ∀ k : ℕ, 1 ≤ k → k < 7 → ‖1 - ζ ^ k‖ = ‖1 - ζ‖ := by
    intro k hk1 hk7
    refine le_antisymm (hle_pow ζ k hζ1) ?_
    have hex : ∃ m : ℕ, (k * m) % 7 = 1 := by
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨5, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨6, by decide⟩
    obtain ⟨m, hm⟩ := hex
    have hpow : (ζ ^ k) ^ m = ζ := by
      rw [← pow_mul]
      have hdiv := (Nat.div_add_mod (k * m) 7).symm
      rw [hdiv, hm, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, pow_one]
    have hζk1 : ‖ζ ^ k‖ = 1 := by rw [norm_pow, hζ1, one_pow]
    simpa [hpow] using hle_pow (ζ ^ k) m hζk1
  refine ⟨hconst, ?_⟩
  have hprod : ∏ k ∈ Finset.Icc 1 6, (1 - ζ ^ k) = (7 : K) := by
    have hIcc : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
    rw [hIcc]
    simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5, 6} : Finset ℕ)),
      Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6} : Finset ℕ)),
      Finset.prod_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6} : Finset ℕ)),
      Finset.prod_insert (by decide : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
      Finset.prod_insert (by decide : (5 : ℕ) ∉ ({6} : Finset ℕ)),
      Finset.prod_singleton]
    have hgeom := hζ.geom_sum_eq_zero (by decide : 1 < 7)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hgeom
    linear_combination ((-6 : K) + 5 * ζ + ζ ^ 3 + ζ ^ 5 - ζ ^ 6 - 4 * ζ ^ 7 + 3 * ζ ^ 8 - ζ ^ 9 +
      ζ ^ 10 + ζ ^ 12 - 2 * ζ ^ 14 + ζ ^ 15) * hgeom
  have hnorm := congrArg norm hprod
  rw [norm_prod] at hnorm
  have hcongr : ∏ k ∈ Finset.Icc 1 6, ‖1 - ζ ^ k‖ = ∏ _k ∈ Finset.Icc 1 6, ‖1 - ζ‖ :=
    Finset.prod_congr rfl fun k hk => hconst k (Finset.mem_Icc.mp hk).1 (by have := (Finset.mem_Icc.mp hk).2; omega)
  rw [hcongr, Finset.prod_const] at hnorm
  simpa using hnorm

lemma norm_theta_zeta {p : ℕ} [Fact p.Prime] {q' ζ : PadicComplex p}
    (hq0 : 0 < ‖q'‖) (hq1 : ‖q'‖ < 1) (hζ : IsPrimitiveRoot ζ 7) :
    ‖AbcTheta.theta q' ζ‖ = 1 := by
  obtain ⟨hζ1, hζsum⟩ := AbcTheta.unit_norms ζ hζ
  have hterm_norm : ∀ n : ℤ, ‖AbcTheta.term q' ζ n‖ = ‖q'‖ ^ (n * (n + 1) / 2) := by
    intro n
    unfold AbcTheta.term
    rw [norm_mul, norm_zpow, norm_zpow, hζ1, one_zpow, mul_one]
  have hsumm : Summable (AbcTheta.term q' ζ) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_norm_bounded (summable_geometric_of_lt_one hq0.le hq1) fun n => ?_
      rw [hterm_norm n, ← zpow_natCast]
      have hexp : (n : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) / 2 := by
        have h2 : 2 * (n : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · norm_num
          · have : (1 : ℤ) ≤ (n : ℤ) := by omega
            nlinarith
        omega
      exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hexp
    · refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0.le hq1).mul_right ‖q'‖⁻¹) fun n => ?_
      rw [hterm_norm (-(n : ℤ))]
      have hge : (n : ℤ) - 1 ≤ (-(n : ℤ)) * (-(n : ℤ) + 1) / 2 := by
        have h2 : 2 * ((n : ℤ) - 1) ≤ (-(n : ℤ)) * (-(n : ℤ) + 1) := by
          rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn2
          · norm_num
          · norm_num
          · have : (2 : ℤ) ≤ (n : ℤ) := by omega
            nlinarith
        omega
      have hrhs : ‖q'‖ ^ n * ‖q'‖⁻¹ = ‖q'‖ ^ ((n : ℤ) - 1) := by
        rw [← zpow_natCast, ← zpow_neg_one, ← zpow_add₀ hq0.ne', sub_eq_add_neg]
      rw [hrhs]
      exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hge
  let tail : ℤ → PadicComplex p := fun n => if n = 0 ∨ n = -1 then 0 else AbcTheta.term q' ζ n
  have htail_summ : Summable tail := by
    refine (hsumm.indicator ({0, -1} : Set ℤ)ᶜ).congr fun n => ?_
    by_cases h : n = 0 ∨ n = -1 <;> simp [tail, h]
  have hdecomp : ∀ n : ℤ, AbcTheta.term q' ζ n =
      (if n = 0 then ζ else 0) + (if n = -1 then ζ⁻¹ else 0) + tail n := by
    intro n
    by_cases h0 : n = 0
    · subst h0; simp [tail, AbcTheta.term]
    · by_cases hm1 : n = -1
      · subst hm1; simp [tail, AbcTheta.term]
      · simp [tail, h0, hm1]
  have hs0 : Summable (fun n : ℤ => if n = (0 : ℤ) then ζ else 0) := (hasSum_ite_eq (0 : ℤ) ζ).summable
  have hsm1 : Summable (fun n : ℤ => if n = (-1 : ℤ) then ζ⁻¹ else 0) := (hasSum_ite_eq (-1 : ℤ) ζ⁻¹).summable
  have hsplit : AbcTheta.theta q' ζ = (ζ + ζ⁻¹) + ∑' n : ℤ, tail n := by
    unfold AbcTheta.theta
    rw [tsum_congr hdecomp, (hs0.add hsm1).tsum_add htail_summ, hs0.tsum_add hsm1, tsum_ite_eq, tsum_ite_eq]
  have htail_le : ‖∑' n : ℤ, tail n‖ ≤ ‖q'‖ := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hq0.le fun n => ?_
    by_cases h : n = 0 ∨ n = -1
    · simp [tail, h, hq0.le]
    · simp only [tail, h, ite_false, hterm_norm]
      have h1 : n ≠ 0 := fun hn => h (Or.inl hn)
      have h2 : n ≠ -1 := fun hn => h (Or.inr hn)
      have hexp : (1 : ℤ) ≤ n * (n + 1) / 2 := by
        have hpos : (2 : ℤ) ≤ n * (n + 1) := by
          rcases lt_or_gt_of_ne h1 with hlt | hgt
          · have : n ≤ -2 := by omega
            nlinarith
          · nlinarith
        omega
      simpa using zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hexp
  rw [hsplit]
  have hlt : ‖∑' n : ℤ, tail n‖ < ‖ζ + ζ⁻¹‖ := by rw [hζsum]; exact htail_le.trans_lt hq1
  rw [ultra_add_eq_left hlt, hζsum]

lemma col_poly_repr {p : ℕ} [Fact p.Prime] {q' r ζ : PadicComplex p}
    (hr : r ^ 14 = q') (hr0 : 0 < ‖r‖) (hr1 : ‖r‖ < 1) (hζ : IsPrimitiveRoot ζ 7)
    (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    ∃ C' : Fin 7 → PadicComplex p, (∀ d, ‖C' d‖ ≤ ‖r‖ ^ 2) ∧
      ∀ w : PadicComplex p, w ^ 7 = 1 →
        AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * w) ^ j * ζ) =
          (AbcTheta.theta q' ζ * ζ) * r ^ j * (w ^ j + eval7 C' w) := by
  obtain ⟨hζ1, _⟩ := AbcTheta.unit_norms ζ hζ
  have hr_ne : r ≠ 0 := norm_pos_iff.mp hr0
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by decide)
  let c : ℤ → PadicComplex p := fun n =>
    if n = -1 then 0 else r ^ (7 * n * (n + 1) + (j : ℤ) * (2 * n + 2)) * ζ ^ (2 * n + 2)
  have hexp_ge2 : ∀ n : ℤ, n ≠ -1 → (2 : ℤ) ≤ 7 * n * (n + 1) + (j : ℤ) * (2 * n + 2) := by
    intro n hn
    have hfac : 7 * n * (n + 1) + (j : ℤ) * (2 * n + 2) = (n + 1) * (7 * n + 2 * (j : ℤ)) := by ring
    rw [hfac]
    have hj1Z : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
    have hj3Z : (j : ℤ) ≤ 3 := by exact_mod_cast hj3
    rcases (show n ≤ -2 ∨ 0 ≤ n by omega) with hle | hge
    · nlinarith
    · nlinarith
  have hc_norm : ∀ n : ℤ, ‖c n‖ ≤ ‖r‖ ^ 2 := by
    intro n
    by_cases hn : n = -1
    · simp [c, hn]
    · simp only [c, hn, ite_false, norm_mul, norm_zpow, hζ1, one_zpow, mul_one]
      have h := zpow_le_zpow_right_of_le_one₀ hr0 hr1.le (hexp_ge2 n hn)
      simpa using h
  have hc_norm_summ : Summable (fun n : ℤ => ‖c n‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (summable_geometric_of_lt_one hr0.le hr1)
      have hn : (n : ℤ) ≠ -1 := by omega
      simp only [c, hn, ite_false, norm_mul, norm_zpow, hζ1, one_zpow, mul_one, ← zpow_natCast]
      have hexp : (n : ℤ) ≤ 7 * (n : ℤ) * ((n : ℤ) + 1) + (j : ℤ) * (2 * (n : ℤ) + 2) := by nlinarith
      exact zpow_le_zpow_right_of_le_one₀ hr0 hr1.le hexp
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        ((summable_geometric_of_lt_one hr0.le hr1).mul_right (‖r‖ ^ (-2 : ℤ)))
      by_cases hn1 : n = 1
      · subst hn1; simp [c]; positivity
      · have hn : -(n : ℤ) ≠ -1 := by omega
        simp only [c, hn, ite_false, norm_mul, norm_zpow, hζ1, one_zpow, mul_one]
        have hrhs : ‖r‖ ^ n * ‖r‖ ^ (-2 : ℤ) = ‖r‖ ^ ((n : ℤ) - 2) := by
          rw [← zpow_natCast, ← zpow_add₀ hr0.ne', sub_eq_add_neg]
        rw [hrhs]
        have hj3Z : (j : ℤ) ≤ 3 := by exact_mod_cast hj3
        have hj1Z : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
        have hexp : (n : ℤ) - 2 ≤ 7 * (-(n : ℤ)) * (-(n : ℤ) + 1) + (j : ℤ) * (2 * (-(n : ℤ)) + 2) := by
          rcases (show n = 0 ∨ 2 ≤ n by omega) with rfl | hn2
          · push_cast; linarith
          · have hn2Z : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn2
            nlinarith
        exact zpow_le_zpow_right_of_le_one₀ hr0 hr1.le hexp
  have hc_summ : Summable c := Summable.of_norm hc_norm_summ
  let B : Fin 7 → PadicComplex p := fun d =>
    ∑' n : ℤ, if (j : ℤ) * (2 * n + 2) % 7 = (d.val : ℤ) then c n else 0
  have hB_summ : ∀ d : Fin 7, Summable (fun n : ℤ => if (j : ℤ) * (2 * n + 2) % 7 = (d.val : ℤ) then c n else 0) :=
    fun d => (hc_summ.indicator {n : ℤ | (j : ℤ) * (2 * n + 2) % 7 = (d.val : ℤ)}).congr fun n => by
      by_cases h : (j : ℤ) * (2 * n + 2) % 7 = (d.val : ℤ) <;> simp [h]
  have hB_norm : ∀ d : Fin 7, ‖B d‖ ≤ ‖r‖ ^ 2 := fun d => by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_
    split_ifs
    · exact hc_norm n
    · simp
  let negB : Fin 7 → PadicComplex p := fun d => -B d
  have hnegB_norm : ∀ d : Fin 7, ‖negB d‖ ≤ ‖r‖ ^ 2 := fun d => by simpa [negB] using hB_norm d
  have hr2_lt1 : ‖r‖ ^ 2 < 1 := by nlinarith
  let C : Fin 7 → PadicComplex p := fun d => ∑' k : ℕ, convPow7 negB (k + 1) d
  have hC_summ : ∀ d : Fin 7, Summable (fun k : ℕ => convPow7 negB (k + 1) d) := fun d => by
    have hgeom : Summable (fun k : ℕ => (‖r‖ ^ 2) ^ (k + 1)) :=
      ((summable_geometric_of_lt_one (by positivity) hr2_lt1).mul_left (‖r‖ ^ 2)).congr fun k =>
        (pow_succ' (‖r‖ ^ 2) k).symm
    refine Summable.of_norm_bounded hgeom fun k => norm_convPow7_le (by positivity) hnegB_norm (k + 1) d
  have hC_norm : ∀ d : Fin 7, ‖C d‖ ≤ ‖r‖ ^ 2 := fun d => by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
    exact (norm_convPow7_le (by positivity) hnegB_norm (k + 1) d).trans
      (by rw [pow_succ']; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hr2_lt1.le))
  let jFin : Fin 7 := ⟨j, by omega⟩
  let C' : Fin 7 → PadicComplex p := fun d => C (d - jFin)
  refine ⟨C', fun d => hC_norm (d - jFin), ?_⟩
  intro w hw
  have hw_ne : w ≠ 0 := by intro h0; rw [h0, zero_pow (by decide : 7 ≠ 0)] at hw; exact zero_ne_one hw
  have hw1 : ‖w‖ = 1 := by
    have h := congrArg norm hw
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) (by decide : 7 ≠ 0)).mp h
  have hrw_ne : (r * w) ^ j * ζ ≠ 0 := mul_ne_zero (pow_ne_zero j (mul_ne_zero hr_ne hw_ne)) hζ_ne
  have hterm_mul : ∀ n : ℤ, ((r * w) ^ j * ζ) * AbcTheta.term q' ((r * w) ^ j * ζ) n =
      (if n = -1 then 1 else 0) + c n * w ^ ((j : ℤ) * (2 * n + 2)) := by
    intro n
    unfold AbcTheta.term
    have heven : 2 ∣ n * (n + 1) := (Int.even_mul_succ_self n).two_dvd
    have hdiv2 : (14 : ℤ) * (n * (n + 1) / 2) = 7 * n * (n + 1) := by
      rcases heven with ⟨k, hk⟩
      rw [hk, Int.mul_ediv_cancel_left k (by decide)]; linarith
    by_cases hn : n = -1
    · subst hn
      have he1 : (-1 : ℤ) * (-1 + 1) / 2 = 0 := by norm_num
      have he2 : 2 * (-1 : ℤ) + 1 = -1 := by norm_num
      rw [he1, he2, zpow_zero, one_mul, zpow_neg_one, mul_inv_cancel₀ hrw_ne]
      simp [c]
    · simp only [hn, ite_false, zero_add, c]
      have hqpow : q' ^ (n * (n + 1) / 2) = r ^ (7 * n * (n + 1)) := by
        rw [← hr, ← zpow_natCast r 14, ← zpow_mul]
        simp only [Nat.cast_ofNat]
        rw [hdiv2]
      have hpow_rw : ((r * w) ^ j * ζ) * ((r * w) ^ j * ζ) ^ (2 * n + 1) =
          ((r * w) ^ j * ζ) ^ (2 * n + 2) := by
        conv_rhs => rw [show (2 * n + 2 : ℤ) = 1 + (2 * n + 1) by ring, zpow_add₀ hrw_ne, zpow_one]
      rw [hqpow]
      calc ((r * w) ^ j * ζ) * (r ^ (7 * n * (n + 1)) * ((r * w) ^ j * ζ) ^ (2 * n + 1))
          = r ^ (7 * n * (n + 1)) * (((r * w) ^ j * ζ) * ((r * w) ^ j * ζ) ^ (2 * n + 1)) := by ring
        _ = r ^ (7 * n * (n + 1)) * ((r * w) ^ j * ζ) ^ (2 * n + 2) := by rw [hpow_rw]
        _ = r ^ (7 * n * (n + 1)) * ((r ^ (j : ℤ) * w ^ (j : ℤ)) ^ (2 * n + 2) * ζ ^ (2 * n + 2)) := by
            rw [mul_zpow, mul_pow, ← zpow_natCast r j, ← zpow_natCast w j]
        _ = r ^ (7 * n * (n + 1)) * (r ^ ((j : ℤ) * (2 * n + 2)) * w ^ ((j : ℤ) * (2 * n + 2)) * ζ ^ (2 * n + 2)) := by
            rw [mul_zpow, ← zpow_mul, ← zpow_mul]
        _ = (r ^ (7 * n * (n + 1)) * r ^ ((j : ℤ) * (2 * n + 2))) * ζ ^ (2 * n + 2) * w ^ ((j : ℤ) * (2 * n + 2)) := by ring
        _ = r ^ (7 * n * (n + 1) + (j : ℤ) * (2 * n + 2)) * ζ ^ (2 * n + 2) * w ^ ((j : ℤ) * (2 * n + 2)) := by
            rw [← zpow_add₀ hr_ne]
  have hcw_summ : Summable (fun n : ℤ => c n * w ^ ((j : ℤ) * (2 * n + 2))) := by
    refine Summable.of_norm_bounded hc_norm_summ fun n => ?_
    rw [norm_mul, norm_zpow, hw1, one_zpow, mul_one]
  have hm1_summ : Summable (fun n : ℤ => if n = (-1 : ℤ) then (1 : PadicComplex p) else 0) :=
    (hasSum_ite_eq (-1 : ℤ) (1 : PadicComplex p)).summable
  have htheta_summ : Summable (AbcTheta.term q' ((r * w) ^ j * ζ)) := by
    have hmul_summ : Summable (fun n : ℤ => ((r * w) ^ j * ζ) * AbcTheta.term q' ((r * w) ^ j * ζ) n) :=
      (hm1_summ.add hcw_summ).congr fun n => (hterm_mul n).symm
    exact (hmul_summ.mul_left (((r * w) ^ j * ζ)⁻¹)).congr fun n => by
      rw [← mul_assoc, inv_mul_cancel₀ hrw_ne, one_mul]
  have hevalB : eval7 B w = ∑' n : ℤ, c n * w ^ ((j : ℤ) * (2 * n + 2)) := by
    unfold eval7
    have hterm_d : ∀ d : Fin 7, B d * w ^ d.val =
        ∑' n : ℤ, (if (j : ℤ) * (2 * n + 2) % 7 = (d.val : ℤ) then c n * w ^ d.val else 0) := by
      intro d
      dsimp only [B]
      rw [← (hB_summ d).tsum_mul_right]
      exact tsum_congr fun n => by split_ifs <;> simp
    simp_rw [hterm_d]
    have hsumm_d : ∀ d : Fin 7, Summable (fun n : ℤ =>
        if (j : ℤ) * (2 * n + 2) % 7 = (d.val : ℤ) then c n * w ^ d.val else 0) := fun d =>
      ((hB_summ d).mul_right (w ^ d.val)).congr fun n => by split_ifs <;> simp
    rw [← Summable.tsum_finsetSum (fun d _ => hsumm_d d)]
    refine tsum_congr fun n => ?_
    have hmod_nn : 0 ≤ (j : ℤ) * (2 * n + 2) % 7 := Int.emod_nonneg _ (by decide)
    have hmod_lt : (j : ℤ) * (2 * n + 2) % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
    let d0 : Fin 7 := ⟨Int.toNat ((j : ℤ) * (2 * n + 2) % 7), by omega⟩
    have hd0 : (j : ℤ) * (2 * n + 2) % 7 = (d0.val : ℤ) := by
      dsimp only [d0]; exact (Int.toNat_of_nonneg hmod_nn).symm
    rw [Finset.sum_eq_single d0]
    · simp only [hd0, ite_true]
      congr 1
      exact (zpow_eq_fin7_pow hw ((j : ℤ) * (2 * n + 2))).symm
    · intro d _ hne
      have hneZ : (j : ℤ) * (2 * n + 2) % 7 ≠ (d.val : ℤ) := by
        rw [hd0]; intro h; exact hne (Fin.ext (by exact_mod_cast h.symm))
      simp [hneZ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htheta_eq : ((r * w) ^ j * ζ) * AbcTheta.theta q' ((r * w) ^ j * ζ) = 1 + eval7 B w := by
    unfold AbcTheta.theta
    rw [← htheta_summ.tsum_mul_left, tsum_congr hterm_mul, hm1_summ.tsum_add hcw_summ, tsum_ite_eq, hevalB]
  have hB_val_lt1 : ‖eval7 B w‖ < 1 := by
    have hle : ‖eval7 B w‖ ≤ ‖r‖ ^ 2 := by
      unfold eval7
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d _ => ?_
      rw [norm_mul, norm_pow, hw1, one_pow, mul_one]
      exact hB_norm d
    exact hle.trans_lt hr2_lt1
  have h1B_ne : 1 + eval7 B w ≠ 0 := by
    intro h0
    have h1 : ‖(1 : PadicComplex p) + eval7 B w‖ = 1 := by
      simpa using ultra_add_eq_left (by simpa using hB_val_lt1 : ‖eval7 B w‖ < ‖(1 : PadicComplex p)‖)
    rw [h0, norm_zero] at h1; norm_num at h1
  have hevalC : 1 + eval7 C w = (1 + eval7 B w)⁻¹ := by
    have hneg_lt : ‖-(eval7 B w)‖ < 1 := by rwa [norm_neg]
    have hgeom : HasSum (fun k : ℕ => (-(eval7 B w)) ^ k) (1 - (-(eval7 B w)))⁻¹ :=
      hasSum_geometric_of_norm_lt_one hneg_lt
    have heval_negB : eval7 negB w = -(eval7 B w) := by
      unfold eval7 negB
      simp [Finset.sum_neg_distrib]
    have hC_eval : eval7 C w = ∑' k : ℕ, (-(eval7 B w)) ^ (k + 1) := by
      unfold eval7
      have hterm : ∀ d : Fin 7, C d * w ^ d.val = ∑' k : ℕ, convPow7 negB (k + 1) d * w ^ d.val :=
        fun d => (Summable.tsum_mul_right (w ^ d.val) (hC_summ d)).symm
      simp_rw [hterm]
      rw [← Summable.tsum_finsetSum (fun d _ => (hC_summ d).mul_right (w ^ d.val))]
      refine tsum_congr fun k => ?_
      change eval7 (convPow7 negB (k + 1)) w = (-(eval7 B w)) ^ (k + 1)
      rw [eval7_convPow7 hw, heval_negB]
    rw [hC_eval, show (1 + eval7 B w)⁻¹ = (1 - (-(eval7 B w)))⁻¹ by ring, ← hgeom.tsum_eq,
      hgeom.summable.tsum_eq_zero_add, pow_zero]
  have hwC : w ^ j * eval7 C w = eval7 C' w := by
    unfold eval7
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => d + jFin) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact add_right_cancel h
    · intro d _; exact ⟨d - jFin, Finset.mem_univ _, sub_add_cancel d jFin⟩
    · intro d _
      dsimp only [C']
      rw [add_sub_cancel_right]
      have hpow : w ^ j * w ^ d.val = w ^ (d + jFin).val := by
        have h1 : w ^ j = w ^ jFin.val := rfl
        rw [h1, mul_comm (w ^ jFin.val) (w ^ d.val), pow_fin7_add hw]
      calc w ^ j * (C d * w ^ d.val) = C d * (w ^ j * w ^ d.val) := by ring
        _ = C d * w ^ (d + jFin).val := by rw [hpow]
  have htheta_ne : AbcTheta.theta q' ((r * w) ^ j * ζ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at htheta_eq; exact h1B_ne htheta_eq.symm
  have hinv_theta : (AbcTheta.theta q' ((r * w) ^ j * ζ))⁻¹ = ((r * w) ^ j * ζ) * (1 + eval7 C w) := by
    rw [hevalC]
    apply mul_left_cancel₀ htheta_ne
    rw [mul_inv_cancel₀ htheta_ne]
    symm
    calc AbcTheta.theta q' ((r * w) ^ j * ζ) * (((r * w) ^ j * ζ) * (1 + eval7 B w)⁻¹)
        = (((r * w) ^ j * ζ) * AbcTheta.theta q' ((r * w) ^ j * ζ)) * (1 + eval7 B w)⁻¹ := by ring
      _ = (1 + eval7 B w) * (1 + eval7 B w)⁻¹ := by rw [htheta_eq]
      _ = 1 := mul_inv_cancel₀ h1B_ne
  rw [div_eq_mul_inv, hinv_theta, mul_pow]
  calc AbcTheta.theta q' ζ * (r ^ j * w ^ j * ζ * (1 + eval7 C w))
      = (AbcTheta.theta q' ζ * ζ) * r ^ j * (w ^ j + w ^ j * eval7 C w) := by ring
    _ = (AbcTheta.theta q' ζ * ζ) * r ^ j * (w ^ j + eval7 C' w) := by rw [hwC]

lemma local_joint_rows {p : ℕ} [Fact p.Prime] (q : Padic p) (h0 : 0 < ‖q‖) (h1 : ‖q‖ < 1) :
    let q' := algebraMap (Padic p) (PadicComplex p) q
    let v : ℝ := (2 / 14 : ℝ) * Real.log ‖q‖
    let m : ℝ := v - (if p = 7 then Real.log 7 / 6 else 0)
    (∃ r ζ : PadicComplex p, r ^ 14 = q' ∧ IsPrimitiveRoot ζ 7) ∧
    ∀ r ζ : PadicComplex p, r ^ 14 = q' → IsPrimitiveRoot ζ 7 →
      (∀ j : ℕ, j ≤ 3 → Summable (AbcTheta.term q' (r ^ j * ζ)) ∧ AbcTheta.theta q' (r ^ j * ζ) ≠ 0) ∧
      v = (∑ j ∈ Finset.Icc 1 3, Real.log ‖AbcTheta.theta q' ζ / AbcTheta.theta q' (r ^ j * ζ)‖) / 3 ∧
      let col := fun (j i : ℕ) => AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ i) ^ j * ζ)
      let det := fun (a b c : Fin 7) =>
        col 1 a * (col 2 b * col 3 c - col 2 c * col 3 b) -
        col 1 b * (col 2 a * col 3 c - col 2 c * col 3 a) +
        col 1 c * (col 2 a * col 3 b - col 2 b * col 3 a)
      ∃ a b c : Fin 7, 0 < ‖det a b c‖ ∧
        (∀ i j k : Fin 7, ‖det i j k‖ ≤ ‖det a b c‖) ∧
        m = Real.log ‖det a b c‖ / 3 ∧
        v - (if p = 7 then Real.log 7 else 0) ≤ m ∧ m ≤ v := by
  classical
  dsimp only
  set q' := algebraMap (Padic p) (PadicComplex p) q
  obtain ⟨hex_rz, hrows⟩ := AbcTheta.rows q h0 h1
  refine ⟨hex_rz, ?_⟩
  intro r ζ hr hζ
  obtain ⟨hconv, hv_eq⟩ := hrows r ζ hr hζ
  refine ⟨hconv, hv_eq, ?_⟩
  have hq'_norm : ‖q'‖ = ‖q‖ := PadicComplex.norm_extends' p q
  have hr14_norm : ‖r‖ ^ 14 = ‖q‖ := by rw [← norm_pow, hr, hq'_norm]
  have hr0 : 0 < ‖r‖ := by
    by_contra! h
    have he := le_antisymm h (norm_nonneg r)
    rw [he, zero_pow (by decide : 14 ≠ 0)] at hr14_norm
    linarith
  have hr1 : ‖r‖ < 1 := by
    by_contra! h
    have hh : 1 ≤ ‖r‖ ^ 14 := one_le_pow₀ h
    linarith
  have hth_norm : ‖AbcTheta.theta q' ζ‖ = 1 :=
    norm_theta_zeta (by rw [hq'_norm]; exact h0) (by rw [hq'_norm]; exact h1) hζ
  obtain ⟨hζ1, _⟩ := AbcTheta.unit_norms ζ hζ
  obtain ⟨C1, hC1, hcol1⟩ := col_poly_repr hr hr0 hr1 hζ 1 (by decide) (by decide)
  obtain ⟨C2, hC2, hcol2⟩ := col_poly_repr hr hr0 hr1 hζ 2 (by decide) (by decide)
  obtain ⟨C3, hC3, hcol3⟩ := col_poly_repr hr hr0 hr1 hζ 3 (by decide) (by decide)
  obtain ⟨hdiff_const, hdiff6⟩ := prim_root_7_diff_norm hζ
  have h7_norm : ‖(7 : PadicComplex p)‖ = if p = 7 then (7 : ℝ)⁻¹ else 1 := by
    have h7ext : ‖(7 : PadicComplex p)‖ = ‖(7 : Padic p)‖ := by
      rw [← map_ofNat (algebraMap (Padic p) (PadicComplex p)) 7]
      exact PadicComplex.norm_extends' p (7 : Padic p)
    rw [h7ext]
    split_ifs with hp7
    · subst hp7
      simpa using (Padic.norm_p (p := 7))
    · have hp_prime : p.Prime := Fact.out
      have hnd : ¬ p ∣ 7 := fun hd => hp7 ((Nat.prime_dvd_prime_iff_eq hp_prime (by decide : Nat.Prime 7)).mp hd)
      rw [← Nat.cast_ofNat (R := Padic p) (n := 7), AbcFrey.norm_nat (by decide : 7 ≠ 0),
        Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
  have h1ζ_pos : 0 < ‖1 - ζ‖ := by
    have hpos6 : 0 < ‖1 - ζ‖ ^ 6 := by
      rw [hdiff6, h7_norm]; split_ifs <;> norm_num
    by_contra! hle
    have h0' : ‖1 - ζ‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0', zero_pow (by decide : 6 ≠ 0)] at hpos6
    exact lt_irrefl 0 hpos6
  have hpair_norm : ∀ i j : Fin 7, ‖ζ ^ j.val - ζ ^ i.val‖ = if i = j then 0 else ‖1 - ζ‖ := by
    intro i j
    split_ifs with hij
    · subst hij; simp
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hsub : ζ ^ j.val - ζ ^ i.val = -(ζ ^ i.val) * (1 - ζ ^ (j.val - i.val)) := by
          have : i.val + (j.val - i.val) = j.val := by omega
          calc ζ ^ j.val - ζ ^ i.val = ζ ^ (i.val + (j.val - i.val)) - ζ ^ i.val := by rw [this]
            _ = ζ ^ i.val * ζ ^ (j.val - i.val) - ζ ^ i.val := by rw [pow_add]
            _ = -(ζ ^ i.val) * (1 - ζ ^ (j.val - i.val)) := by ring
        rw [hsub, norm_mul, norm_neg, norm_pow, hζ1, one_pow, one_mul]
        exact hdiff_const (j.val - i.val) (by omega) (by omega)
      · have hsub : ζ ^ j.val - ζ ^ i.val = ζ ^ j.val * (1 - ζ ^ (i.val - j.val)) := by
          have : j.val + (i.val - j.val) = i.val := by omega
          calc ζ ^ j.val - ζ ^ i.val = ζ ^ j.val - ζ ^ (j.val + (i.val - j.val)) := by rw [this]
            _ = ζ ^ j.val - ζ ^ j.val * ζ ^ (i.val - j.val) := by rw [pow_add]
            _ = ζ ^ j.val * (1 - ζ ^ (i.val - j.val)) := by ring
        rw [hsub, norm_mul, norm_pow, hζ1, one_pow, one_mul]
        exact hdiff_const (i.val - j.val) (by omega) (by omega)
  have hdet_norm : ∀ a b c : Fin 7,
      ‖(AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ a.val) ^ 1 * ζ)) *
          ((AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ b.val) ^ 2 * ζ)) *
            (AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ c.val) ^ 3 * ζ)) -
           (AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ c.val) ^ 2 * ζ)) *
            (AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ b.val) ^ 3 * ζ))) -
       (AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ b.val) ^ 1 * ζ)) *
          ((AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ a.val) ^ 2 * ζ)) *
            (AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ c.val) ^ 3 * ζ)) -
           (AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ c.val) ^ 2 * ζ)) *
            (AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ a.val) ^ 3 * ζ))) +
       (AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ c.val) ^ 1 * ζ)) *
          ((AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ a.val) ^ 2 * ζ)) *
            (AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ b.val) ^ 3 * ζ)) -
           (AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ b.val) ^ 2 * ζ)) *
            (AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * ζ ^ a.val) ^ 3 * ζ)))‖ =
        ‖r‖ ^ 6 * (‖ζ ^ b.val - ζ ^ a.val‖ * ‖ζ ^ c.val - ζ ^ a.val‖ * ‖ζ ^ c.val - ζ ^ b.val‖) := by
    intro a b c
    have hw7 : ∀ k : ℕ, (ζ ^ k) ^ 7 = 1 := fun k => by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hwn : ∀ k : ℕ, ‖ζ ^ k‖ = 1 := fun k => by rw [norm_pow, hζ1, one_pow]
    rw [hcol1 _ (hw7 a.val), hcol1 _ (hw7 b.val), hcol1 _ (hw7 c.val),
      hcol2 _ (hw7 a.val), hcol2 _ (hw7 b.val), hcol2 _ (hw7 c.val),
      hcol3 _ (hw7 a.val), hcol3 _ (hw7 b.val), hcol3 _ (hw7 c.val)]
    have hfac :
        let s := AbcTheta.theta q' ζ * ζ
        let f1 := fun x => x ^ 1 + eval7 C1 x
        let f2 := fun x => x ^ 2 + eval7 C2 x
        let f3 := fun x => x ^ 3 + eval7 C3 x
        (s * r ^ 1 * f1 (ζ ^ a.val)) * ((s * r ^ 2 * f2 (ζ ^ b.val)) * (s * r ^ 3 * f3 (ζ ^ c.val)) -
            (s * r ^ 2 * f2 (ζ ^ c.val)) * (s * r ^ 3 * f3 (ζ ^ b.val))) -
        (s * r ^ 1 * f1 (ζ ^ b.val)) * ((s * r ^ 2 * f2 (ζ ^ a.val)) * (s * r ^ 3 * f3 (ζ ^ c.val)) -
            (s * r ^ 2 * f2 (ζ ^ c.val)) * (s * r ^ 3 * f3 (ζ ^ a.val))) +
        (s * r ^ 1 * f1 (ζ ^ c.val)) * ((s * r ^ 2 * f2 (ζ ^ a.val)) * (s * r ^ 3 * f3 (ζ ^ b.val)) -
            (s * r ^ 2 * f2 (ζ ^ b.val)) * (s * r ^ 3 * f3 (ζ ^ a.val))) =
          s ^ 3 * r ^ 6 * det3 f1 f2 f3 (ζ ^ a.val) (ζ ^ b.val) (ζ ^ c.val) := by
      dsimp only [det3]; ring
    rw [hfac, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, hth_norm, hζ1, mul_one, one_pow, one_mul]
    rw [norm_det3_perturbed (by positivity) (by nlinarith : ‖r‖ ^ 2 < 1) hC1 hC2 hC3
      (hwn a.val) (hwn b.val) (hwn c.val)]
  have hdet012 : ‖r‖ ^ 6 * (‖ζ ^ (⟨1, by decide⟩ : Fin 7).val - ζ ^ (⟨0, by decide⟩ : Fin 7).val‖ *
      ‖ζ ^ (⟨2, by decide⟩ : Fin 7).val - ζ ^ (⟨0, by decide⟩ : Fin 7).val‖ *
      ‖ζ ^ (⟨2, by decide⟩ : Fin 7).val - ζ ^ (⟨1, by decide⟩ : Fin 7).val‖) =
      ‖r‖ ^ 6 * (‖1 - ζ‖ * ‖1 - ζ‖ * ‖1 - ζ‖) := by
    have hp01 : ‖ζ ^ (⟨1, by decide⟩ : Fin 7).val - ζ ^ (⟨0, by decide⟩ : Fin 7).val‖ = ‖1 - ζ‖ := by
      rw [hpair_norm ⟨0, by decide⟩ ⟨1, by decide⟩]; simp
    have hp02 : ‖ζ ^ (⟨2, by decide⟩ : Fin 7).val - ζ ^ (⟨0, by decide⟩ : Fin 7).val‖ = ‖1 - ζ‖ := by
      rw [hpair_norm ⟨0, by decide⟩ ⟨2, by decide⟩]; simp
    have hp12 : ‖ζ ^ (⟨2, by decide⟩ : Fin 7).val - ζ ^ (⟨1, by decide⟩ : Fin 7).val‖ = ‖1 - ζ‖ := by
      rw [hpair_norm ⟨1, by decide⟩ ⟨2, by decide⟩]; simp
    rw [hp01, hp02, hp12]
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdet_norm, hdet012]
    positivity
  · intro i j k
    rw [hdet_norm i j k, hdet_norm, hdet012]
    gcongr
    · rw [hpair_norm i j]; split_ifs <;> linarith [h1ζ_pos]
    · rw [hpair_norm i k]; split_ifs <;> linarith [h1ζ_pos]
    · rw [hpair_norm j k]; split_ifs <;> linarith [h1ζ_pos]
  · rw [hdet_norm, hdet012]
    have hlog_q : Real.log ‖q‖ = 14 * Real.log ‖r‖ := by
      rw [← hr14_norm, Real.log_pow]; norm_num
    have hlog_1ζ : 6 * Real.log ‖1 - ζ‖ = if p = 7 then -Real.log 7 else 0 := by
      have h := congrArg Real.log hdiff6
      rw [Real.log_pow, h7_norm] at h
      norm_num only [Nat.cast_ofNat] at h
      split_ifs at h ⊢
      · rw [one_div, Real.log_inv] at h; linarith
      · rw [Real.log_one] at h; linarith
    have hlog_det : Real.log (‖r‖ ^ 6 * (‖1 - ζ‖ * ‖1 - ζ‖ * ‖1 - ζ‖)) =
        6 * Real.log ‖r‖ + 3 * Real.log ‖1 - ζ‖ := by
      rw [show ‖1 - ζ‖ * ‖1 - ζ‖ * ‖1 - ζ‖ = ‖1 - ζ‖ ^ 3 by ring,
        Real.log_mul (pow_ne_zero 6 hr0.ne') (pow_ne_zero 3 h1ζ_pos.ne'), Real.log_pow, Real.log_pow]
      norm_num
    rw [hlog_det, hlog_q]
    split_ifs at hlog_1ζ ⊢ <;> linarith
  · have hlog7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
    split_ifs <;> linarith
  · have hlog7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
    split_ifs <;> linarith

end Conjectures.JoshiAbc.RedTeamJointThetaMinors_aux

open Conjectures.JoshiAbc.RedTeamJointThetaMinors_aux in
theorem Conjectures.JoshiAbc.RedTeamJointThetaMinors :
by
  classical
  exact
    let freyJ := fun (a b : ℕ) =>
      256 * ((a : ℚ)^2 + a*b + (b : ℚ)^2)^3 / ((a : ℚ)*b*(a+b))^2
    let depth := fun (a b p : ℕ) =>
      2 * (a*b*(a+b)).factorization p - (if p = 2 then 8 else 0)
    let poles := fun (a b : ℕ) => (a*b*(a+b)).primeFactors.filter (fun p => 0 < depth a b p)
    let Q := fun (a b : ℕ) =>
      (∑ p ∈ poles a b, (depth a b p : ℝ) * Real.log p) / 14
    let radLog := fun (a b : ℕ) => Real.log ((a*b*(a+b)).primeFactors.prod id : ℕ)
    let rows := fun (p n : ℕ) (hp : p.Prime) (J : ℚ) (v m : ℝ) => by
      letI : Fact (Nat.Prime p) := ⟨hp⟩
      exact
        let tate := fun (q : Padic p) (J : ℚ) =>
          let e := fun n : ℕ => (↑((n+1).divisors.sum (fun d => d^3)) : Padic p) * q^(n+1)
          let u := fun n : ℕ => (1 - q^(n+1))^24
          0 < ‖q‖ ∧ ‖q‖ < 1 ∧ Summable e ∧ Multipliable u ∧ (∏' n : ℕ, u n) ≠ 0 ∧
            (1 + 240 * ∑' n : ℕ, e n)^3 = (J : Padic p) * q * ∏' n : ℕ, u n
        let term := fun (q x : PadicComplex p) (n : ℤ) =>
          q^(n*(n+1)/2) * x^(2*n+1)
        let theta := fun (q x : PadicComplex p) => ∑' n : ℤ, term q x n
        ∃ q : Padic p, tate q J ∧ ‖q‖ = (p : ℝ)⁻¹ ^ n ∧
          let q' := algebraMap (Padic p) (PadicComplex p) q
          (∃ r ζ : PadicComplex p, r^14 = q' ∧ IsPrimitiveRoot ζ 7) ∧
          ∀ r ζ : PadicComplex p, r^14 = q' → IsPrimitiveRoot ζ 7 →
            (∀ j : ℕ, j ≤ 3 → Summable (term q' (r^j*ζ)) ∧ theta q' (r^j*ζ) ≠ 0) ∧
            v = (∑ j ∈ Finset.Icc 1 3, Real.log ‖theta q' ζ / theta q' (r^j*ζ)‖) / 3 ∧
            let col := fun (j i : ℕ) => theta q' ζ / theta q' ((r*ζ^i)^j*ζ)
            let det := fun (a b c : Fin 7) =>
              col 1 a * (col 2 b * col 3 c - col 2 c * col 3 b) -
              col 1 b * (col 2 a * col 3 c - col 2 c * col 3 a) +
              col 1 c * (col 2 a * col 3 b - col 2 b * col 3 a)
            ∃ a b c : Fin 7, 0 < ‖det a b c‖ ∧
              (∀ i j k : Fin 7, ‖det i j k‖ ≤ ‖det a b c‖) ∧
              m = Real.log ‖det a b c‖ / 3 ∧
              v - (if p=7 then Real.log 7 else 0) ≤ m ∧ m ≤ v
    let joint := fun (a b : ℕ) (M : ℝ) =>
      ∃ v m : ℕ → ℝ,
        (∀ p ∈ poles a b, ∃ hp : p.Prime, rows p (depth a b p) hp (freyJ a b) (v p) (m p)) ∧
        (∑ p ∈ poles a b, v p) = -2 * Q a b ∧ M = ∑ p ∈ poles a b, m p
    (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      ∃ M : ℝ, joint a b M ∧ -2*Q a b - Real.log 7 ≤ M ∧ M ≤ -2*Q a b) ∧
    (∀ ε : ℝ, 0 < ε →
      (∀ K : ℝ, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
        (1+ε)*radLog a b + K < Real.log (a+b : ℕ)) →
      let δ := ε/(2+ε)
      ∀ K : ℝ, ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ Nat.Coprime a b ∧
        let c := a+b
        let u := c^2-b^2
        let v := b^2
        (1+ε)*radLog a b + K < Real.log c ∧ Nat.Coprime u v ∧
          (1+δ)*radLog u v + K < Real.log (u+v : ℕ) ∧
          ∃ M : ℝ, joint u v M ∧ (20/21:ℝ)*(1+δ)*radLog u v + K < M + (14/3:ℝ)*Q u v) := by
  classical
  have hpart1 : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      ∃ M : ℝ,
        (∃ v m : ℕ → ℝ,
          (∀ p ∈ (a * b * (a + b)).primeFactors.filter (fun p => 0 < 2 * (a * b * (a + b)).factorization p - (if p = 2 then 8 else 0)),
            ∃ hp : p.Prime, by
              letI : Fact (Nat.Prime p) := ⟨hp⟩
              exact
                let freyJ := 256 * ((a : ℚ)^2 + a*b + (b : ℚ)^2)^3 / ((a : ℚ)*b*(a+b))^2
                let n := 2 * (a * b * (a + b)).factorization p - (if p = 2 then 8 else 0)
                let tate := fun (q : Padic p) (J : ℚ) =>
                  let e := fun n : ℕ => (↑((n+1).divisors.sum (fun d => d^3)) : Padic p) * q^(n+1)
                  let u := fun n : ℕ => (1 - q^(n+1))^24
                  0 < ‖q‖ ∧ ‖q‖ < 1 ∧ Summable e ∧ Multipliable u ∧ (∏' n : ℕ, u n) ≠ 0 ∧
                    (1 + 240 * ∑' n : ℕ, e n)^3 = (J : Padic p) * q * ∏' n : ℕ, u n
                let term := fun (q x : PadicComplex p) (n : ℤ) => q^(n*(n+1)/2) * x^(2*n+1)
                let theta := fun (q x : PadicComplex p) => ∑' n : ℤ, term q x n
                ∃ q : Padic p, tate q freyJ ∧ ‖q‖ = (p : ℝ)⁻¹ ^ n ∧
                  let q' := algebraMap (Padic p) (PadicComplex p) q
                  (∃ r ζ : PadicComplex p, r^14 = q' ∧ IsPrimitiveRoot ζ 7) ∧
                  ∀ r ζ : PadicComplex p, r^14 = q' → IsPrimitiveRoot ζ 7 →
                    (∀ j : ℕ, j ≤ 3 → Summable (term q' (r^j*ζ)) ∧ theta q' (r^j*ζ) ≠ 0) ∧
                    v p = (∑ j ∈ Finset.Icc 1 3, Real.log ‖theta q' ζ / theta q' (r^j*ζ)‖) / 3 ∧
                    let col := fun (j i : ℕ) => theta q' ζ / theta q' ((r*ζ^i)^j*ζ)
                    let det := fun (a b c : Fin 7) =>
                      col 1 a * (col 2 b * col 3 c - col 2 c * col 3 b) -
                      col 1 b * (col 2 a * col 3 c - col 2 c * col 3 a) +
                      col 1 c * (col 2 a * col 3 b - col 2 b * col 3 a)
                    ∃ a b c : Fin 7, 0 < ‖det a b c‖ ∧
                      (∀ i j k : Fin 7, ‖det i j k‖ ≤ ‖det a b c‖) ∧
                      m p = Real.log ‖det a b c‖ / 3 ∧
                      v p - (if p = 7 then Real.log 7 else 0) ≤ m p ∧ m p ≤ v p) ∧
          (∑ p ∈ (a * b * (a + b)).primeFactors.filter (fun p => 0 < 2 * (a * b * (a + b)).factorization p - (if p = 2 then 8 else 0)), v p) =
            -2 * ((∑ p ∈ (a * b * (a + b)).primeFactors.filter (fun p => 0 < 2 * (a * b * (a + b)).factorization p - (if p = 2 then 8 else 0)),
              ((2 * (a * b * (a + b)).factorization p - (if p = 2 then 8 else 0) : ℕ) : ℝ) * Real.log p) / 14) ∧
          M = ∑ p ∈ (a * b * (a + b)).primeFactors.filter (fun p => 0 < 2 * (a * b * (a + b)).factorization p - (if p = 2 then 8 else 0)), m p) ∧
        -2 * ((∑ p ∈ (a * b * (a + b)).primeFactors.filter (fun p => 0 < 2 * (a * b * (a + b)).factorization p - (if p = 2 then 8 else 0)),
          ((2 * (a * b * (a + b)).factorization p - (if p = 2 then 8 else 0) : ℕ) : ℝ) * Real.log p) / 14) - Real.log 7 ≤ M ∧
        M ≤ -2 * ((∑ p ∈ (a * b * (a + b)).primeFactors.filter (fun p => 0 < 2 * (a * b * (a + b)).factorization p - (if p = 2 then 8 else 0)),
          ((2 * (a * b * (a + b)).factorization p - (if p = 2 then 8 else 0) : ℕ) : ℝ) * Real.log p) / 14) := by
    intro a b ha hb hab
    let v : ℕ → ℝ := fun p => (2 / 14 : ℝ) * Real.log (((p : ℝ)⁻¹) ^ (AbcFrey.depth a b p))
    let m : ℕ → ℝ := fun p => v p - (if p = 7 then Real.log 7 / 6 else 0)
    have hv_sum : ∑ p ∈ AbcVolume.poles a b, v p = -2 * AbcVolume.Q a b := by
      calc ∑ p ∈ AbcVolume.poles a b, v p
          = ∑ p ∈ AbcVolume.poles a b, (-2 / 14 : ℝ) * ((AbcFrey.depth a b p : ℝ) * Real.log p) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              simp only [v, Real.log_pow, Real.log_inv]; ring
        _ = (-2 / 14 : ℝ) * ∑ p ∈ AbcVolume.poles a b, (AbcFrey.depth a b p : ℝ) * Real.log p := by
              rw [Finset.mul_sum]
        _ = -2 * AbcVolume.Q a b := by unfold AbcVolume.Q; ring
    have hlog7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
    refine ⟨∑ p ∈ AbcVolume.poles a b, m p, ⟨v, m, ?_, hv_sum, rfl⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨hp', hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp'
      let : Fact p.Prime := ⟨hprime⟩
      have hj := AbcFrey.norm_freyJ ha hb hab hdiv hd
      have hj1 : 1 < ‖(AbcFrey.freyJ a b : Padic p)‖ := by
        rw [hj]; exact one_lt_pow₀ (by exact_mod_cast hprime.one_lt) hd.ne'
      obtain ⟨q, hq, hn⟩ := AbcTate.inverse (p := p) (AbcFrey.freyJ a b) hj1
      have he : ‖q‖ = (p : ℝ)⁻¹ ^ (AbcFrey.depth a b p) := by rw [hn, hj, inv_pow]
      refine ⟨hprime, q, hq, he, ?_⟩
      dsimp only [v, m]
      rw [← he]
      exact local_joint_rows q hq.1 hq.2.1
    · have hsub : ∑ p ∈ AbcVolume.poles a b, m p =
          ∑ p ∈ AbcVolume.poles a b, v p - ∑ p ∈ AbcVolume.poles a b, (if p = 7 then Real.log 7 / 6 else 0) :=
        Finset.sum_sub_distrib _ _
      have h7le : ∑ p ∈ AbcVolume.poles a b, (if p = 7 then Real.log 7 / 6 else 0) ≤ Real.log 7 := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> linarith
      calc -2 * AbcVolume.Q a b - Real.log 7
          = ∑ p ∈ AbcVolume.poles a b, v p - Real.log 7 := by rw [hv_sum]
        _ ≤ ∑ p ∈ AbcVolume.poles a b, v p - ∑ p ∈ AbcVolume.poles a b, (if p = 7 then Real.log 7 / 6 else 0) :=
            sub_le_sub_left h7le _
        _ = ∑ p ∈ AbcVolume.poles a b, m p := hsub.symm
    · have hle : ∑ p ∈ AbcVolume.poles a b, m p ≤ ∑ p ∈ AbcVolume.poles a b, v p := by
        refine Finset.sum_le_sum fun p _ => ?_
        dsimp only [m]
        split_ifs <;> linarith
      rw [hv_sum] at hle
      exact hle
  refine ⟨hpart1, ?_⟩
  intro ε hε H
  dsimp only
  intro K
  have hlift := AbcLift.lift (fun u v R => R = -2 * AbcLift.Q u v) (fun _ _ _ _ _ => rfl) ε hε H (K + Real.log 7)
  rcases hlift with ⟨a, b, ha, hab, hco, h1, huvco, h2, R, rfl, h3⟩
  have hlog7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have hu : 0 < (a + b) ^ 2 - b ^ 2 := by
    have : b ^ 2 < (a + b) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide : 2 ≠ 0)
    omega
  have hv : 0 < b ^ 2 := pow_pos (by omega) 2
  obtain ⟨M, hMj, hMlo, _⟩ := hpart1 ((a + b) ^ 2 - b ^ 2) (b ^ 2) hu hv huvco
  have hMlo' : -2 * AbcLift.Q ((a + b) ^ 2 - b ^ 2) (b ^ 2) - Real.log 7 ≤ M := hMlo
  have h1' : (1 + ε) * AbcLift.radLog a b + K < Real.log (a + b : ℕ) :=
    lt_of_le_of_lt (by linarith) h1
  have h2' : (1 + ε / (2 + ε)) * AbcLift.radLog ((a + b) ^ 2 - b ^ 2) (b ^ 2) + K <
      Real.log (((a + b) ^ 2 - b ^ 2) + b ^ 2 : ℕ) :=
    lt_of_le_of_lt (by linarith) h2
  refine ⟨a, b, ha, hab, hco, h1', huvco, h2', M, hMj, ?_⟩
  calc (20 / 21 : ℝ) * (1 + ε / (2 + ε)) * AbcLift.radLog ((a + b) ^ 2 - b ^ 2) (b ^ 2) + K
      = (20 / 21 : ℝ) * (1 + ε / (2 + ε)) * AbcLift.radLog ((a + b) ^ 2 - b ^ 2) (b ^ 2) + (K + Real.log 7) - Real.log 7 := by ring
    _ < (-2 * AbcLift.Q ((a + b) ^ 2 - b ^ 2) (b ^ 2) + (14 / 3 : ℝ) * AbcLift.Q ((a + b) ^ 2 - b ^ 2) (b ^ 2)) - Real.log 7 :=
        sub_lt_sub_right h3 _
    _ ≤ M + (14 / 3 : ℝ) * AbcLift.Q ((a + b) ^ 2 - b ^ 2) (b ^ 2) := by linarith
