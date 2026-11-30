import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic

namespace Conjectures.JoshiAbc.DeepThetaWitnessIndex_aux

lemma norm_add_le_max {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    (x y : K) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := IsUltrametricDist.dist_triangle_max (x + y) y 0
  simpa [dist_eq_norm] using h

lemma norm_sub_le_max {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_le_max x (-y)

lemma norm_add_eq_left {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    {x y : K} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (norm_add_le_max x y).trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have h1 : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le_max (x + y) y
    exact not_lt_of_ge h1 (max_lt hlt h)

lemma norm_finset_sum_le {ι K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    (s : Finset ι) (f : ι → K) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma norm_tsum_nat_le {K : Type*} [NormedAddCommGroup K] [IsUltrametricDist K]
    {f : ℕ → K} {C : ℝ} (hC : 0 ≤ C) (hf : Summable f) (hbound : ∀ n, ‖f n‖ ≤ C) :
    ‖∑' n : ℕ, f n‖ ≤ C := by
  have hpart : ∀ N : ℕ, ‖∑ i ∈ Finset.range N, f i‖ ≤ C := fun N =>
    norm_finset_sum_le _ _ _ hC (fun i _ => hbound i)
  exact le_of_tendsto hf.tendsto_sum_tsum_nat.norm (Filter.Eventually.of_forall hpart)

lemma real_pow_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) : a ^ n ≤ 1 :=
  pow_le_one₀ ha0 ha1

lemma real_pow_anti {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {m n : ℕ} (h : m ≤ n) :
    a ^ n ≤ a ^ m :=
  pow_le_pow_of_le_one ha0 ha1 h

lemma real_pow_lt_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {n : ℕ} (hn : 0 < n) :
    a ^ n < 1 :=
  pow_lt_one₀ ha0 ha1 (Nat.ne_of_gt hn)

lemma two_mul_div_two_mul_succ (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  have h2 : 2 ∣ n * (n + 1) := by
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j * (2 * j + 1), by ring⟩
    · exact ⟨(2 * j + 1) * (j + 1), by ring⟩
  exact Nat.mul_div_cancel' h2

lemma norm_algMap_eq {p : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] (a : Padic p) :
    ‖algebraMap (Padic p) K a‖ = ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  · have hle : ∀ b : Padic p, ‖algebraMap (Padic p) K b‖ ≤ ‖b‖ := fun b => by
      rw [Algebra.algebraMap_eq_smul_one]
      have hsm := norm_smul_le b (1 : K)
      simp only [norm_one, mul_one] at hsm
      exact hsm
    have h1 := hle a
    have h2 := hle a⁻¹
    have hmul : ‖algebraMap (Padic p) K a‖ * ‖algebraMap (Padic p) K a⁻¹‖ = 1 := by
      rw [← norm_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, norm_one]
    have hmul' : ‖a‖ * ‖a⁻¹‖ = 1 := by
      rw [← norm_mul, mul_inv_cancel₀ ha, norm_one]
    have hpos : 0 < ‖a⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero ha)
    apply le_antisymm h1
    by_contra hlt
    push Not at hlt
    have hlt1 : ‖algebraMap (Padic p) K a‖ * ‖algebraMap (Padic p) K a⁻¹‖ ≤
        ‖algebraMap (Padic p) K a‖ * ‖a⁻¹‖ :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have hlt2 : ‖algebraMap (Padic p) K a‖ * ‖a⁻¹‖ < ‖a‖ * ‖a⁻¹‖ :=
      mul_lt_mul_of_pos_right hlt hpos
    linarith

noncomputable def emb {p : ℕ} [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [NormedAlgebra (Padic p) K] : PadicInt p →+* K where
  toFun a := algebraMap (Padic p) K (a : Padic p)
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp

lemma emb_apply {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [NormedAlgebra (Padic p) K] (a : PadicInt p) :
    emb K a = algebraMap (Padic p) K (a : Padic p) := rfl

lemma norm_emb_eq {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [NormedAlgebra (Padic p) K] (a : PadicInt p) :
    ‖emb K a‖ = ‖a‖ := by
  rw [emb_apply, norm_algMap_eq, PadicInt.norm_coe]

lemma norm_emb_le_one {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [NormedAlgebra (Padic p) K] (a : PadicInt p) :
    ‖emb K a‖ ≤ 1 := by
  rw [norm_emb_eq]
  exact PadicInt.norm_le_one a

lemma norm_emb_of_isUnit {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [NormedAlgebra (Padic p) K] {a : PadicInt p} (ha : IsUnit a) :
    ‖emb K a‖ = 1 := by
  rw [norm_emb_eq, PadicInt.isUnit_iff.mp ha]

lemma norm_p_K {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [NormedAlgebra (Padic p) K] :
    ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  have h : (p : K) = algebraMap (Padic p) K (p : Padic p) := by simp
  rw [h, norm_algMap_eq, Padic.norm_p]

lemma norm_natCast_K {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [NormedAlgebra (Padic p) K] {n : ℕ} (hn : n ≠ 0) :
    ‖(n : K)‖ = ((p : ℝ)⁻¹) ^ multiplicity p n := by
  have h : (n : K) = algebraMap (Padic p) K (n : Padic p) := by simp
  rw [h, norm_algMap_eq, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn),
    Padic.valuation_natCast, zpow_neg, zpow_natCast, inv_pow]

lemma add_one_le_pow_p {p : ℕ} (hp : 3 < p) (v : ℕ) : v + 1 ≤ p ^ v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ]
    have h2 : 2 ≤ p := by omega
    nlinarith

lemma multiplicity_p_le_sub_one {p : ℕ} (hp : 3 < p) (k : ℕ) :
    multiplicity p (k + 1) ≤ k := by
  have hdvd : p ^ multiplicity p (k + 1) ∣ k + 1 := pow_multiplicity_dvd p (k + 1)
  have hle : p ^ multiplicity p (k + 1) ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hdvd
  have h1 := add_one_le_pow_p hp (multiplicity p (k + 1))
  omega

lemma isUnit_natCast_padicInt {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≠ 0)
    (hndvd : ¬ p ∣ n) : IsUnit (n : PadicInt p) := by
  rw [PadicInt.isUnit_iff]
  have hcoe : ‖(n : PadicInt p)‖ = ‖(n : Padic p)‖ := by rw [← PadicInt.norm_coe]; rfl
  rw [hcoe, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn), Padic.valuation_natCast]
  have hm : multiplicity p n = 0 := by
    by_contra h0
    exact hndvd ((dvd_pow_self p h0).trans (pow_multiplicity_dvd p n))
  rw [hm]
  simp

lemma theta_approx {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {r w : K} {m : ℕ} (hr0 : 0 < ‖r‖) (hr1 : ‖r‖ < 1)
    (hm : m ≤ 2) (hw : ‖w‖ = ‖r‖ ^ m) :
    ‖(∑' n : ℤ, (r ^ 14) ^ (n * (n + 1) / 2) * w ^ (2 * n + 1)) - (w + w⁻¹)‖ ≤ ‖r‖ ^ 8 := by
  let g : ℤ → K := fun n => (r ^ 14) ^ (n * (n + 1) / 2) * w ^ (2 * n + 1)
  have hpos_bound : ∀ k : ℕ, ‖g ((k + 1 : ℕ) : ℤ)‖ ≤ ‖r‖ ^ (8 + k) := by
    intro k
    dsimp only [g]
    let a : ℕ := (k + 1) * (k + 2) / 2
    have ha : 2 * a = (k + 1) * (k + 2) := two_mul_div_two_mul_succ (k + 1)
    have hmul : ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) = 2 * (a : ℤ) := by
      have haZ : (2 : ℤ) * (a : ℤ) = (((k + 1) * (k + 2) : ℕ) : ℤ) := by exact_mod_cast ha
      have hring : ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) =
          (((k + 1) * (k + 2) : ℕ) : ℤ) := by push_cast; ring
      linarith
    have hexp1 : ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) / 2 = (a : ℤ) := by
      rw [hmul]; omega
    have hexp2 : 2 * ((k + 1 : ℕ) : ℤ) + 1 = ((2 * k + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp1, hexp2, zpow_natCast, zpow_natCast, norm_mul, norm_pow, norm_pow,
      norm_pow, hw, ← pow_mul, ← pow_mul, ← pow_add]
    exact real_pow_anti hr0.le hr1.le (by nlinarith)
  have hneg_bound : ∀ k : ℕ, ‖g (-(((k + 1 : ℕ) : ℤ) + 1))‖ ≤ ‖r‖ ^ (8 + k) := by
    intro k
    dsimp only [g]
    let b : ℕ := (k + 1) * (k + 2) / 2
    have hb : 2 * b = (k + 1) * (k + 2) := two_mul_div_two_mul_succ (k + 1)
    have hmul : (-(((k + 1 : ℕ) : ℤ) + 1)) * (-(((k + 1 : ℕ) : ℤ) + 1) + 1) = 2 * (b : ℤ) := by
      have hbZ : (2 : ℤ) * (b : ℤ) = (((k + 1) * (k + 2) : ℕ) : ℤ) := by exact_mod_cast hb
      have hring : (-(((k + 1 : ℕ) : ℤ) + 1)) * (-(((k + 1 : ℕ) : ℤ) + 1) + 1) =
          (((k + 1) * (k + 2) : ℕ) : ℤ) := by push_cast; ring
      linarith
    have hexp1 : (-(((k + 1 : ℕ) : ℤ) + 1)) * (-(((k + 1 : ℕ) : ℤ) + 1) + 1) / 2 = (b : ℤ) := by
      rw [hmul]; omega
    have hexp2 : 2 * (-(((k + 1 : ℕ) : ℤ) + 1)) + 1 = -((2 * k + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp1, hexp2, zpow_natCast, zpow_neg, zpow_natCast, norm_mul, norm_pow, norm_pow,
      norm_inv, norm_pow, hw, ← pow_mul, ← pow_mul]
    have hineq : m * (2 * k + 3) + (8 + k) ≤ 14 * b := by nlinarith
    have hsub : ‖r‖ ^ (14 * b) * (‖r‖ ^ (m * (2 * k + 3)))⁻¹ =
        ‖r‖ ^ (14 * b - m * (2 * k + 3)) := by
      have hsplit : ‖r‖ ^ (14 * b) =
          ‖r‖ ^ (14 * b - m * (2 * k + 3)) * ‖r‖ ^ (m * (2 * k + 3)) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit]
      have hne : ‖r‖ ^ (m * (2 * k + 3)) ≠ 0 := pow_ne_zero _ hr0.ne'
      field_simp [hne]
    rw [hsub]
    exact real_pow_anti hr0.le hr1.le (by omega)
  have hpos_tail_sum : Summable (fun k : ℕ => g ((k + 1 : ℕ) : ℤ)) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg r) hr1) (fun k =>
      (hpos_bound k).trans (real_pow_anti hr0.le hr1.le (by omega)))
  have hneg_tail_sum : Summable (fun k : ℕ => g (-(((k + 1 : ℕ) : ℤ) + 1))) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg r) hr1) (fun k =>
      (hneg_bound k).trans (real_pow_anti hr0.le hr1.le (by omega)))
  have hpos_sum : Summable (fun k : ℕ => g (k : ℤ)) :=
    (summable_nat_add_iff (f := fun k : ℕ => g (k : ℤ)) 1).mp hpos_tail_sum
  have hneg_sum : Summable (fun k : ℕ => g (-((k : ℤ) + 1))) :=
    (summable_nat_add_iff (f := fun k : ℕ => g (-((k : ℤ) + 1))) 1).mp hneg_tail_sum
  have hf1_zero : g ((0 : ℕ) : ℤ) = w := by
    dsimp only [g]
    have h1 : ((0 : ℕ) : ℤ) * (((0 : ℕ) : ℤ) + 1) / 2 = 0 := by norm_num
    have h2 : 2 * ((0 : ℕ) : ℤ) + 1 = 1 := by norm_num
    rw [h1, h2, zpow_zero, one_mul, zpow_one]
  have hf2_zero : g (-(((0 : ℕ) : ℤ) + 1)) = w⁻¹ := by
    dsimp only [g]
    have h1 : (-(((0 : ℕ) : ℤ) + 1)) * (-(((0 : ℕ) : ℤ) + 1) + 1) / 2 = 0 := by norm_num
    have h2 : 2 * (-(((0 : ℕ) : ℤ) + 1)) + 1 = -1 := by norm_num
    rw [h1, h2, zpow_zero, one_mul, zpow_neg_one]
  have hdecomp : (∑' n : ℤ, g n) - (w + w⁻¹) =
      (∑' k : ℕ, g ((k + 1 : ℕ) : ℤ)) + (∑' k : ℕ, g (-(((k + 1 : ℕ) : ℤ) + 1))) := by
    rw [tsum_of_nat_of_neg_add_one hpos_sum hneg_sum,
      hpos_sum.tsum_eq_zero_add, hneg_sum.tsum_eq_zero_add, hf1_zero, hf2_zero]
    ring
  have hpos_tsum : ‖∑' k : ℕ, g ((k + 1 : ℕ) : ℤ)‖ ≤ ‖r‖ ^ 8 :=
    norm_tsum_nat_le (pow_nonneg hr0.le 8) hpos_tail_sum (fun k =>
      (hpos_bound k).trans (real_pow_anti hr0.le hr1.le (by omega)))
  have hneg_tsum : ‖∑' k : ℕ, g (-(((k + 1 : ℕ) : ℤ) + 1))‖ ≤ ‖r‖ ^ 8 :=
    norm_tsum_nat_le (pow_nonneg hr0.le 8) hneg_tail_sum (fun k =>
      (hneg_bound k).trans (real_pow_anti hr0.le hr1.le (by omega)))
  change ‖(∑' n : ℤ, g n) - (w + w⁻¹)‖ ≤ ‖r‖ ^ 8
  rw [hdecomp]
  exact (norm_add_le_max _ _).trans (max_le hpos_tsum hneg_tsum)

lemma theta_jets {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {r ζ : K} (hr0 : 0 < ‖r‖) (hr1 : ‖r‖ < 1)
    (hζ1 : ‖ζ‖ = 1) (h1ζ2 : ‖1 + ζ ^ 2‖ = 1) :
    let theta := fun (q v : K) => ∑' n : ℤ, q ^ (n * (n + 1) / 2) * v ^ (2 * n + 1)
    let ξ := theta (r ^ 14) ζ / theta (r ^ 14) (r ^ 2 * ζ)
    let u := theta (r ^ 14) (r * ζ) / theta (r ^ 14) (r ^ 2 * ζ)
    ‖ξ - (1 + ζ ^ 2) * r ^ 2‖ ≤ ‖r‖ ^ 4 ∧
    ‖u - (r + ζ ^ 2 * r ^ 3)‖ ≤ ‖r‖ ^ 4 := by
  dsimp only
  have hr_ne : r ≠ 0 := norm_pos_iff.mp hr0
  have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ1]; norm_num)
  let theta := fun (q v : K) => ∑' n : ℤ, q ^ (n * (n + 1) / 2) * v ^ (2 * n + 1)
  let T0 : K := theta (r ^ 14) ζ
  let T1 : K := theta (r ^ 14) (r * ζ)
  let T2 : K := theta (r ^ 14) (r ^ 2 * ζ)
  let R0 : K := T0 - (ζ + ζ⁻¹)
  let R1 : K := T1 - (r * ζ + (r * ζ)⁻¹)
  let R2 : K := T2 - (r ^ 2 * ζ + (r ^ 2 * ζ)⁻¹)
  have hR0 : ‖R0‖ ≤ ‖r‖ ^ 8 :=
    theta_approx hr0 hr1 (m := 0) (by decide) (by rw [hζ1, pow_zero])
  have hR1 : ‖R1‖ ≤ ‖r‖ ^ 8 :=
    theta_approx hr0 hr1 (m := 1) (by decide) (by rw [norm_mul, hζ1, mul_one, pow_one])
  have hR2 : ‖R2‖ ≤ ‖r‖ ^ 8 :=
    theta_approx hr0 hr1 (m := 2) (by decide) (by rw [norm_mul, norm_pow, hζ1, mul_one])
  let δ2 : K := r ^ 4 * ζ ^ 2 + r ^ 2 * ζ * R2
  have hδ2 : ‖δ2‖ ≤ ‖r‖ ^ 4 := by
    have h1 : ‖r ^ 4 * ζ ^ 2‖ = ‖r‖ ^ 4 := by rw [norm_mul, norm_pow, norm_pow, hζ1, one_pow, mul_one]
    have h2 : ‖r ^ 2 * ζ * R2‖ ≤ ‖r‖ ^ 4 := by
      rw [norm_mul, norm_mul, norm_pow, hζ1, mul_one]
      calc ‖r‖ ^ 2 * ‖R2‖
          ≤ ‖r‖ ^ 2 * ‖r‖ ^ 8 := mul_le_mul_of_nonneg_left hR2 (pow_nonneg hr0.le 2)
        _ = ‖r‖ ^ 10 := by ring
        _ ≤ ‖r‖ ^ 4 := real_pow_anti hr0.le hr1.le (by decide)
    exact (norm_add_le_max _ _).trans (max_le h1.le h2)
  have hδ2_lt : ‖δ2‖ < ‖(1 : K)‖ := by
    rw [norm_one]
    exact hδ2.trans_lt (real_pow_lt_one hr0.le hr1 (by decide))
  have h1δ2_norm : ‖1 + δ2‖ = 1 := by
    simpa [norm_one] using norm_add_eq_left hδ2_lt
  have h1δ2_ne : 1 + δ2 ≠ 0 := norm_pos_iff.mp (by rw [h1δ2_norm]; norm_num)
  have hT2_eq : T2 = (r ^ 2 * ζ)⁻¹ * (1 + δ2) := by
    have hT2_def : T2 = r ^ 2 * ζ + (r ^ 2 * ζ)⁻¹ + R2 := by dsimp only [R2]; ring
    rw [hT2_def]
    dsimp only [δ2]
    field_simp [hr_ne, hζ_ne]
    ring
  constructor
  · have hξ_sub_eq : T0 / T2 - (1 + ζ ^ 2) * r ^ 2 =
        r ^ 2 * (ζ * R0 - (1 + ζ ^ 2) * δ2) / (1 + δ2) := by
      have hT0_def : T0 = ζ + ζ⁻¹ + R0 := by dsimp only [R0]; ring
      rw [hT0_def, hT2_eq]
      field_simp [hr_ne, hζ_ne, h1δ2_ne]
      ring
    change ‖T0 / T2 - (1 + ζ ^ 2) * r ^ 2‖ ≤ ‖r‖ ^ 4
    rw [hξ_sub_eq, norm_div, h1δ2_norm, div_one, norm_mul, norm_pow]
    have h1 : ‖ζ * R0‖ ≤ ‖r‖ ^ 4 := by
      rw [norm_mul, hζ1, one_mul]
      exact hR0.trans (real_pow_anti hr0.le hr1.le (by decide))
    have h2 : ‖(1 + ζ ^ 2) * δ2‖ ≤ ‖r‖ ^ 4 := by
      rw [norm_mul, h1ζ2, one_mul]
      exact hδ2
    have hnum : ‖ζ * R0 - (1 + ζ ^ 2) * δ2‖ ≤ ‖r‖ ^ 4 :=
      (norm_sub_le_max _ _).trans (max_le h1 h2)
    calc ‖r‖ ^ 2 * ‖ζ * R0 - (1 + ζ ^ 2) * δ2‖
        ≤ ‖r‖ ^ 2 * ‖r‖ ^ 4 := mul_le_mul_of_nonneg_left hnum (pow_nonneg hr0.le 2)
      _ = ‖r‖ ^ 6 := by ring
      _ ≤ ‖r‖ ^ 4 := real_pow_anti hr0.le hr1.le (by decide)
  · have hu_sub_eq : T1 / T2 - (r + ζ ^ 2 * r ^ 3) =
        r * (r * ζ * R1 - (1 + r ^ 2 * ζ ^ 2) * δ2) / (1 + δ2) := by
      have hT1_def : T1 = r * ζ + (r * ζ)⁻¹ + R1 := by dsimp only [R1]; ring
      rw [hT1_def, hT2_eq]
      field_simp [hr_ne, hζ_ne, h1δ2_ne]
      ring
    change ‖T1 / T2 - (r + ζ ^ 2 * r ^ 3)‖ ≤ ‖r‖ ^ 4
    rw [hu_sub_eq, norm_div, h1δ2_norm, div_one, norm_mul]
    have h1 : ‖r * ζ * R1‖ ≤ ‖r‖ ^ 4 := by
      rw [norm_mul, norm_mul, hζ1, mul_one]
      calc ‖r‖ * ‖R1‖
          ≤ ‖r‖ * ‖r‖ ^ 8 := mul_le_mul_of_nonneg_left hR1 hr0.le
        _ = ‖r‖ ^ 9 := by ring
        _ ≤ ‖r‖ ^ 4 := real_pow_anti hr0.le hr1.le (by decide)
    have h2 : ‖(1 + r ^ 2 * ζ ^ 2) * δ2‖ ≤ ‖r‖ ^ 4 := by
      have hfac : ‖1 + r ^ 2 * ζ ^ 2‖ ≤ 1 := by
        have hr2z2 : ‖r ^ 2 * ζ ^ 2‖ ≤ 1 := by
          rw [norm_mul, norm_pow, norm_pow, hζ1, one_pow, mul_one]
          exact real_pow_le_one hr0.le hr1.le 2
        exact (norm_add_le_max _ _).trans (max_le (by rw [norm_one]) hr2z2)
      rw [norm_mul]
      calc ‖1 + r ^ 2 * ζ ^ 2‖ * ‖δ2‖
          ≤ 1 * ‖r‖ ^ 4 := mul_le_mul hfac hδ2 (norm_nonneg δ2) (by norm_num)
        _ = ‖r‖ ^ 4 := one_mul _
    have hnum : ‖r * ζ * R1 - (1 + r ^ 2 * ζ ^ 2) * δ2‖ ≤ ‖r‖ ^ 4 :=
      (norm_sub_le_max _ _).trans (max_le h1 h2)
    calc ‖r‖ * ‖r * ζ * R1 - (1 + r ^ 2 * ζ ^ 2) * δ2‖
        ≤ ‖r‖ * ‖r‖ ^ 4 := mul_le_mul_of_nonneg_left hnum hr0.le
      _ = ‖r‖ ^ 5 := by ring
      _ ≤ ‖r‖ ^ 4 := real_pow_anti hr0.le hr1.le (by decide)

lemma tau_cubic_jet {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
    {r x : K} (hr0 : 0 < ‖r‖) (hr1 : ‖r‖ < 1) (hx : ‖x‖ ≤ ‖r‖) :
    ‖(∑' k : ℕ, (-1 : K) ^ k * ((p : K) * x) ^ (k + 1) / ((k + 1 : ℕ) : K)) / (p : K) -
      (x - (p : K) / 2 * x ^ 2 + (p : K) ^ 2 / 3 * x ^ 3)‖ ≤ ‖r‖ ^ 4 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  have hp_inv_le : (p : ℝ)⁻¹ ≤ 1 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    exact inv_le_one_of_one_le₀ hp1
  have hp_ne : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let f : ℕ → K := fun k => (-1 : K) ^ k * ((p : K) * x) ^ (k + 1) / ((k + 1 : ℕ) : K)
  have hfk_norm : ∀ k : ℕ,
      ‖f k‖ = ((p : ℝ)⁻¹) ^ (k + 1 - multiplicity p (k + 1)) * ‖x‖ ^ (k + 1) := by
    intro k
    dsimp only [f]
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, norm_mul, norm_p_K (p := p), mul_pow, norm_natCast_K (p := p) (Nat.succ_ne_zero k)]
    have hm : multiplicity p (k + 1) ≤ k := multiplicity_p_le_sub_one hp3 k
    have hsplit : ((p : ℝ)⁻¹) ^ (k + 1) =
        ((p : ℝ)⁻¹) ^ (k + 1 - multiplicity p (k + 1)) * ((p : ℝ)⁻¹) ^ multiplicity p (k + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsplit]
    have hne : ((p : ℝ)⁻¹) ^ multiplicity p (k + 1) ≠ 0 := pow_ne_zero _ hp_inv_pos.ne'
    field_simp [hne]
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hr0.le hr1) (fun k => ?_)
    rw [hfk_norm k]
    have h1 : ((p : ℝ)⁻¹) ^ (k + 1 - multiplicity p (k + 1)) ≤ 1 :=
      real_pow_le_one hp_inv_pos.le hp_inv_le _
    have h2 : ‖x‖ ^ (k + 1) ≤ ‖r‖ ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg x) hx _
    have h3 : ‖r‖ ^ (k + 1) ≤ ‖r‖ ^ k := real_pow_anti hr0.le hr1.le (Nat.le_succ k)
    calc ((p : ℝ)⁻¹) ^ (k + 1 - multiplicity p (k + 1)) * ‖x‖ ^ (k + 1)
        ≤ 1 * ‖r‖ ^ k := mul_le_mul h1 (h2.trans h3) (pow_nonneg (norm_nonneg x) _) zero_le_one
      _ = ‖r‖ ^ k := one_mul _
  have hf_sum1 : Summable (fun k : ℕ => f (k + 1)) := (summable_nat_add_iff 1).mpr hf_sum
  have hf_sum2 : Summable (fun k : ℕ => f (k + 2)) := (summable_nat_add_iff 2).mpr hf_sum
  have hf_sum3 : Summable (fun k : ℕ => f (k + 3)) := (summable_nat_add_iff 3).mpr hf_sum
  have hsplit : ∑' k : ℕ, f k = f 0 + f 1 + f 2 + ∑' k : ℕ, f (k + 3) := by
    have e1 := hf_sum.tsum_eq_zero_add
    have e2 := hf_sum1.tsum_eq_zero_add
    have e3 := hf_sum2.tsum_eq_zero_add
    rw [e1, e2, e3]
    ring
  have hf0 : f 0 = (p : K) * x := by simp [f]
  have hf1 : f 1 = -((p : K) * x) ^ 2 / 2 := by
    dsimp only [f]
    norm_num
  have hf2 : f 2 = ((p : K) * x) ^ 3 / 3 := by
    dsimp only [f]
    norm_num
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have h3ne : (3 : K) ≠ 0 := by norm_num
  have hmain : (∑' k : ℕ, f k) / (p : K) -
      (x - (p : K) / 2 * x ^ 2 + (p : K) ^ 2 / 3 * x ^ 3) =
      (∑' k : ℕ, f (k + 3)) / (p : K) := by
    rw [hsplit, hf0, hf1, hf2]
    field_simp [hp_ne, h2ne, h3ne]
    ring
  change ‖(∑' k : ℕ, f k) / (p : K) - (x - (p : K) / 2 * x ^ 2 + (p : K) ^ 2 / 3 * x ^ 3)‖ ≤ ‖r‖ ^ 4
  rw [hmain, norm_div, norm_p_K]
  have htail_bound : ∀ k : ℕ, ‖f (k + 3)‖ ≤ (p : ℝ)⁻¹ * ‖r‖ ^ 4 := by
    intro k
    rw [hfk_norm (k + 3)]
    have hm : multiplicity p (k + 4) ≤ k + 3 := multiplicity_p_le_sub_one hp3 (k + 3)
    have h1 : ((p : ℝ)⁻¹) ^ (k + 4 - multiplicity p (k + 4)) ≤ (p : ℝ)⁻¹ := by
      simpa only [pow_one] using real_pow_anti hp_inv_pos.le hp_inv_le (show 1 ≤ k + 4 - multiplicity p (k + 4) by omega)
    have h2 : ‖x‖ ^ (k + 4) ≤ ‖r‖ ^ (k + 4) := pow_le_pow_left₀ (norm_nonneg x) hx _
    have h3 : ‖r‖ ^ (k + 4) ≤ ‖r‖ ^ 4 := real_pow_anti hr0.le hr1.le (by omega)
    exact mul_le_mul h1 (h2.trans h3) (pow_nonneg (norm_nonneg x) _) hp_inv_pos.le
  have htsum : ‖∑' k : ℕ, f (k + 3)‖ ≤ (p : ℝ)⁻¹ * ‖r‖ ^ 4 :=
    norm_tsum_nat_le (mul_nonneg hp_inv_pos.le (pow_nonneg hr0.le 4)) hf_sum3 htail_bound
  rw [div_le_iff₀ hp_inv_pos]
  linarith

def closedBallSub {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    (ρ : ℝ) (hρ : 0 < ρ) : AddSubgroup K :=
  (IsUltrametricDist.closedBall_openAddSubgroup K hρ).toAddSubgroup

lemma mem_closedBallSub {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {ρ : ℝ} (hρ : 0 < ρ) {x : K} :
    x ∈ closedBallSub ρ hρ ↔ ‖x‖ ≤ ρ := by
  change x ∈ Metric.closedBall (0 : K) ρ ↔ ‖x‖ ≤ ρ
  simp [Metric.mem_closedBall, dist_zero_right]

lemma closedBallSub_emb_mul {p : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {ρ : ℝ} (hρ : 0 < ρ) (a : PadicInt p) {x : K} (hx : x ∈ closedBallSub ρ hρ) :
    emb K a * x ∈ closedBallSub ρ hρ := by
  rw [mem_closedBallSub] at hx ⊢
  rw [norm_mul]
  calc ‖emb K a‖ * ‖x‖ ≤ 1 * ρ := mul_le_mul (norm_emb_le_one a) hx (norm_nonneg x) zero_le_one
    _ = ρ := one_mul ρ

noncomputable def span3Sub {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [NormedAlgebra (Padic p) K] (x y w : K) : AddSubgroup K :=
  AddSubgroup.closure
    (Set.range (fun a : Fin 3 → PadicInt p => emb K (a 0) * x + emb K (a 1) * y + emb K (a 2) * w))

lemma mem_span3Sub_iff {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [NormedAlgebra (Padic p) K] {x y w v : K} :
    v ∈ span3Sub (p := p) x y w ↔
      ∃ a b c : PadicInt p, v = emb K a * x + emb K b * y + emb K c * w := by
  let S : AddSubgroup K :=
    { carrier := {v | ∃ a b c : PadicInt p, v = emb K a * x + emb K b * y + emb K c * w},
      zero_mem' := ⟨0, 0, 0, by simp⟩, add_mem' := by
        rintro _ _ ⟨a1, b1, c1, rfl⟩ ⟨a2, b2, c2, rfl⟩
        refine ⟨a1 + a2, b1 + b2, c1 + c2, ?_⟩
        simp only [map_add]
        ring
      neg_mem' := by
        rintro _ ⟨a, b, c, rfl⟩
        refine ⟨-a, -b, -c, ?_⟩
        simp only [map_neg]
        ring }
  have hEq : span3Sub (p := p) x y w = S := by
    apply le_antisymm
    · rw [span3Sub, AddSubgroup.closure_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨a 0, a 1, a 2, rfl⟩
    · rintro _ ⟨a, b, c, rfl⟩
      refine AddSubgroup.subset_closure ⟨![a, b, c], ?_⟩
      simp
  rw [hEq]
  rfl

lemma span3Sub_emb_mul {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [NormedAlgebra (Padic p) K] {x y w v : K} (d : PadicInt p)
    (hv : v ∈ span3Sub (p := p) x y w) :
    emb K d * v ∈ span3Sub (p := p) x y w := by
  rw [mem_span3Sub_iff] at hv ⊢
  rcases hv with ⟨a, b, c, rfl⟩
  refine ⟨d * a, d * b, d * c, ?_⟩
  simp only [map_mul]
  ring

lemma sup_emb_mul {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {ρ : ℝ} (hρ : 0 < ρ) {x y w v : K} (d : PadicInt p)
    (hv : v ∈ closedBallSub ρ hρ ⊔ span3Sub (p := p) x y w) :
    emb K d * v ∈ closedBallSub ρ hρ ⊔ span3Sub (p := p) x y w := by
  rw [AddSubgroup.mem_sup] at hv ⊢
  rcases hv with ⟨ℓ, hℓ, s, hs, rfl⟩
  refine ⟨emb K d * ℓ, closedBallSub_emb_mul hρ d hℓ, emb K d * s, span3Sub_emb_mul d hs, ?_⟩
  ring

lemma span3_le_sup_of_mem {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {ρ : ℝ} (hρ : 0 < ρ) {x1 y1 w1 x0 y0 w0 : K}
    (hx : x1 ∈ closedBallSub ρ hρ ⊔ span3Sub (p := p) x0 y0 w0)
    (hy : y1 ∈ closedBallSub ρ hρ ⊔ span3Sub (p := p) x0 y0 w0)
    (hw : w1 ∈ closedBallSub ρ hρ ⊔ span3Sub (p := p) x0 y0 w0) :
    closedBallSub ρ hρ ⊔ span3Sub (p := p) x1 y1 w1 ≤
      closedBallSub ρ hρ ⊔ span3Sub (p := p) x0 y0 w0 := by
  refine sup_le le_sup_left ?_
  intro v hv
  rw [mem_span3Sub_iff] at hv
  rcases hv with ⟨a, b, c, rfl⟩
  exact add_mem (add_mem (sup_emb_mul hρ a hx) (sup_emb_mul hρ b hy)) (sup_emb_mul hρ c hw)

lemma padicInt_norm_eq_pow_pi {p e : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    {π : K} (hπ_pow : ‖π‖ ^ e = (p : ℝ)⁻¹) {a : PadicInt p} (ha : a ≠ 0) :
    ‖a‖ = ‖π‖ ^ (e * a.valuation) := by
  rw [PadicInt.norm_eq_zpow_neg_valuation ha, zpow_neg, zpow_natCast, ← inv_pow,
    ← hπ_pow, ← pow_mul]

lemma strict_norm_orthogonality {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {π : K} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1) (hπ_pow : ‖π‖ ^ e = (p : ℝ)⁻¹)
    (a : Fin e → PadicInt p) (N : ℕ) :
    ‖∑ j : Fin e, emb K (a j) * π ^ j.val‖ ≤ ‖π‖ ^ N ↔
      ∀ j : Fin e, ‖a j‖ * ‖π‖ ^ j.val ≤ ‖π‖ ^ N := by
  constructor
  · intro hsum
    by_contra hnot
    push Not at hnot
    let f : Fin e → K := fun j => emb K (a j) * π ^ j.val
    have hf_norm : ∀ j : Fin e, ‖f j‖ = ‖a j‖ * ‖π‖ ^ j.val := fun j => by
      dsimp only [f]
      rw [norm_mul, norm_emb_eq, norm_pow]
    have hne_univ : (Finset.univ : Finset (Fin e)).Nonempty := by
      exact ⟨⟨0, he⟩, Finset.mem_univ _⟩
    obtain ⟨j0, _, hj0_max⟩ := Finset.exists_max_image Finset.univ (fun j => ‖f j‖) hne_univ
    rcases hnot with ⟨j1, hj1⟩
    have hj0_gt : ‖π‖ ^ N < ‖f j0‖ := lt_of_lt_of_le (by rwa [hf_norm]) (hj0_max j1 (Finset.mem_univ j1))
    have ha0 : a j0 ≠ 0 := by
      intro h0
      have hfz : ‖f j0‖ = 0 := by rw [hf_norm, h0, norm_zero, zero_mul]
      linarith [pow_pos hπ0 N]
    have hstrict : ∀ j : Fin e, j ≠ j0 → ‖f j‖ < ‖f j0‖ := by
      intro j hne
      rcases lt_or_eq_of_le (hj0_max j (Finset.mem_univ j)) with hlt | heq
      · exact hlt
      · exfalso
        have haj : a j ≠ 0 := by
          intro h0
          have hfz : ‖f j‖ = 0 := by rw [hf_norm, h0, norm_zero, zero_mul]
          linarith [pow_pos hπ0 N]
        have h1 : ‖f j‖ = ‖π‖ ^ (e * (a j).valuation + j.val) := by
          rw [hf_norm, padicInt_norm_eq_pow_pi hπ_pow haj, ← pow_add]
        have h2 : ‖f j0‖ = ‖π‖ ^ (e * (a j0).valuation + j0.val) := by
          rw [hf_norm, padicInt_norm_eq_pow_pi hπ_pow ha0, ← pow_add]
        rw [h1, h2] at heq
        have hexp_eq : e * (a j).valuation + j.val = e * (a j0).valuation + j0.val := by
          by_contra hdiff
          rcases lt_or_gt_of_ne hdiff with hlt' | hgt'
          · exact ne_of_gt (pow_lt_pow_right_of_lt_one₀ hπ0 hπ1 hlt') heq
          · exact ne_of_lt (pow_lt_pow_right_of_lt_one₀ hπ0 hπ1 hgt') heq
        have hval_eq : (a j).valuation = (a j0).valuation := by
          have hj_lt : j.val < e := j.isLt
          have hj0_lt : j0.val < e := j0.isLt
          by_contra hne_v
          rcases lt_or_gt_of_ne hne_v with hlt_v | hgt_v
          · have : (a j).valuation + 1 ≤ (a j0).valuation := hlt_v
            nlinarith
          · have : (a j0).valuation + 1 ≤ (a j).valuation := hgt_v
            nlinarith
        have hmod : j.val = j0.val := by
          rw [hval_eq] at hexp_eq
          omega
        exact hne (Fin.ext hmod)
    have hrest : ‖∑ j ∈ Finset.univ.erase j0, f j‖ < ‖f j0‖ := by
      by_cases hempty : (Finset.univ.erase j0).Nonempty
      · obtain ⟨jm, hjm_mem, hjm_max⟩ := Finset.exists_max_image _ (fun j => ‖f j‖) hempty
        have hle_jm : ‖∑ j ∈ Finset.univ.erase j0, f j‖ ≤ ‖f jm‖ :=
          norm_finset_sum_le _ _ _ (norm_nonneg _) (fun j hj => hjm_max j hj)
        exact lt_of_le_of_lt hle_jm (hstrict jm (Finset.ne_of_mem_erase hjm_mem))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty, norm_zero]
        exact lt_trans (pow_pos hπ0 N) hj0_gt
    have hsplit : ∑ j : Fin e, f j = f j0 + ∑ j ∈ Finset.univ.erase j0, f j :=
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j0)).symm
    have heq_norm : ‖∑ j : Fin e, f j‖ = ‖f j0‖ := by
      rw [hsplit]
      exact norm_add_eq_left hrest
    linarith
  · intro hall
    refine norm_finset_sum_le _ _ _ (pow_nonneg hπ0.le N) (fun j _ => ?_)
    rw [norm_mul, norm_emb_eq, norm_pow]
    exact hall j

lemma exists_approx_fin {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {π : K} {η : PadicInt p} (hπ0 : 0 < ‖π‖) (hπ_eq : π ^ e = (p : K) * emb K η)
    (hres : ∀ x : K, ‖x‖ ≤ 1 → ∃ a : PadicInt p, ‖x - emb K a‖ ≤ ‖π‖)
    (N : ℕ) :
    ∀ x : K, ‖x‖ ≤ 1 → ∃ a : Fin e → PadicInt p,
      ‖x - ∑ j : Fin e, emb K (a j) * π ^ j.val‖ ≤ ‖π‖ ^ N := by
  induction N with
  | zero =>
    intro x hx
    refine ⟨0, ?_⟩
    simpa [pow_zero] using hx
  | succ N ih =>
    intro x hx
    obtain ⟨a, ha⟩ := ih x hx
    set y : K := x - ∑ j : Fin e, emb K (a j) * π ^ j.val with hy_def
    have hπ_ne : π ≠ 0 := norm_pos_iff.mp hπ0
    have hy_div : ‖y / π ^ N‖ ≤ 1 := by
      rw [norm_div, norm_pow, div_le_one (pow_pos hπ0 N)]
      exact ha
    obtain ⟨c, hc⟩ := hres (y / π ^ N) hy_div
    have hc_mul : ‖y - emb K c * π ^ N‖ ≤ ‖π‖ ^ (N + 1) := by
      have heq : y - emb K c * π ^ N = (y / π ^ N - emb K c) * π ^ N := by
        field_simp [pow_ne_zero N hπ_ne]
      rw [heq, norm_mul, norm_pow, pow_succ']
      exact mul_le_mul_of_nonneg_right hc (pow_nonneg hπ0.le N)
    let q : ℕ := N / e
    let rem : ℕ := Nat.mod N e
    have hrem_lt : rem < e := Nat.mod_lt N he
    have hN_eq : N = e * q + rem := (Nat.div_add_mod N e).symm
    have hπN : π ^ N = emb K ((p : PadicInt p) ^ q * η ^ q) * π ^ rem := by
      rw [hN_eq, pow_add, pow_mul, hπ_eq, mul_pow]
      simp only [map_mul, map_pow, map_natCast]
    let j0 : Fin e := ⟨rem, hrem_lt⟩
    let d : PadicInt p := c * ((p : PadicInt p) ^ q * η ^ q)
    let a' : Fin e → PadicInt p := fun j => if j = j0 then a j + d else a j
    refine ⟨a', ?_⟩
    have hsum_diff : ∑ j : Fin e, emb K (a' j) * π ^ j.val =
        (∑ j : Fin e, emb K (a j) * π ^ j.val) + emb K c * π ^ N := by
      have hterm : ∀ j : Fin e, emb K (a' j) * π ^ j.val =
          emb K (a j) * π ^ j.val + if j = j0 then emb K d * π ^ j0.val else 0 := by
        intro j
        dsimp only [a']
        split_ifs with hj
        · subst hj
          rw [map_add, add_mul]
        · rw [add_zero]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, d, map_mul, j0, hπN]
      ring
    have hsub_eq : x - ∑ j : Fin e, emb K (a' j) * π ^ j.val = y - emb K c * π ^ N := by
      rw [hsum_diff, hy_def]
      ring
    rw [hsub_eq]
    exact hc_mul

def ceilExp (e N : ℕ) (j : Fin e) : ℕ := (N + e - 1 - j.val) / e

lemma ceilExp_spec {e : ℕ} (he : 0 < e) (N : ℕ) (j : Fin e) (v : ℕ) :
    N ≤ e * v + j.val ↔ ceilExp e N j ≤ v := by
  dsimp only [ceilExp]
  have hj : j.val < e := j.isLt
  constructor
  · intro h
    have hmul : e * (v + 1) = e * v + e := by ring
    have h1 : N + e - 1 - j.val < e * (v + 1) := by omega
    have h2 : (N + e - 1 - j.val) / e < v + 1 := (Nat.div_lt_iff_lt_mul he).mpr (by linarith)
    omega
  · intro h
    have hmul : e * ((N + e - 1 - j.val) / e) ≤ e * v := Nat.mul_le_mul_left e h
    have hlt : N + e - 1 - j.val < e * ((N + e - 1 - j.val) / e + 1) := by
      have := Nat.lt_mul_div_succ (N + e - 1 - j.val) he
      linarith
    have hexp : e * ((N + e - 1 - j.val) / e + 1) = e * ((N + e - 1 - j.val) / e) + e := by ring
    omega

lemma norm_padicInt_le_iff_toZModPow_eq_zero {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    {π : K} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1) (hπ_pow : ‖π‖ ^ e = (p : ℝ)⁻¹)
    (N : ℕ) (j : Fin e) (a : PadicInt p) :
    ‖a‖ * ‖π‖ ^ j.val ≤ ‖π‖ ^ N ↔ PadicInt.toZModPow (ceilExp e N j) a = 0 := by
  have h1 : PadicInt.toZModPow (ceilExp e N j) a = 0 ↔
      ‖a‖ ≤ ((p : ℝ)⁻¹) ^ (ceilExp e N j) := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      zpow_neg, zpow_natCast, inv_pow]
  rw [h1]
  by_cases ha : a = 0
  · subst ha
    simp [pow_nonneg hπ0.le]
  · rw [padicInt_norm_eq_pow_pi hπ_pow ha, ← pow_add, ← hπ_pow, ← pow_mul]
    have hiff : ∀ m n : ℕ, ‖π‖ ^ m ≤ ‖π‖ ^ n ↔ n ≤ m := fun m n => by
      constructor
      · intro hle
        by_contra hlt
        push Not at hlt
        exact not_lt_of_ge hle (pow_lt_pow_right_of_lt_one₀ hπ0 hπ1 hlt)
      · exact real_pow_anti hπ0.le hπ1.le
    rw [hiff, hiff, ceilExp_spec he N j a.valuation]
    constructor
    · intro h; exact Nat.mul_le_mul_left e h
    · intro h; exact Nat.le_of_mul_le_mul_left h he

lemma toZModPow_surj {p : ℕ} [Fact p.Prime] (k : ℕ) :
    Function.Surjective (PadicInt.toZModPow (p := p) k) := by
  intro x
  have hne : p ^ k ≠ 0 := pow_ne_zero k (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ k) := ⟨hne⟩
  refine ⟨(x.val : PadicInt p), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

lemma qmk_eq_zero_iff {G : Type*} [AddCommGroup G] (N : AddSubgroup G) (x : G) :
    (QuotientAddGroup.mk x : G ⧸ N) = 0 ↔ x ∈ N := by
  change (QuotientAddGroup.mk x : G ⧸ N) = QuotientAddGroup.mk 0 ↔ x ∈ N
  rw [QuotientAddGroup.eq, add_zero, neg_mem_iff]

noncomputable def piCoordPhi {p e : ℕ} [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {π : K} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1) (N : ℕ) :
    (Fin e → PadicInt p) →+
      (closedBallSub (1 : ℝ) zero_lt_one (K := K) ⧸
        (closedBallSub (‖π‖ ^ N) (pow_pos hπ0 N)).addSubgroupOf
          (closedBallSub (1 : ℝ) zero_lt_one (K := K))) where
  toFun a := QuotientAddGroup.mk ⟨∑ j : Fin e, emb K (a j) * π ^ j.val, by
    rw [mem_closedBallSub]
    refine norm_finset_sum_le _ _ _ zero_le_one (fun j _ => ?_)
    rw [norm_mul, norm_pow]
    calc ‖emb K (a j)‖ * ‖π‖ ^ j.val ≤ 1 * 1 :=
          mul_le_mul (norm_emb_le_one _) (real_pow_le_one hπ0.le hπ1.le _)
            (pow_nonneg hπ0.le _) zero_le_one
      _ = 1 := one_mul 1⟩
  map_zero' := by
    rw [qmk_eq_zero_iff]
    change (∑ j : Fin e, emb K (0 : PadicInt p) * π ^ j.val) ∈ closedBallSub (‖π‖ ^ N) (pow_pos hπ0 N)
    simp
  map_add' a b := by
    rw [← QuotientAddGroup.mk_add]
    congr 1
    ext
    simp only [AddSubgroup.coe_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

noncomputable def piCoordPsi {p e : ℕ} [Fact p.Prime] (N : ℕ) :
    (Fin e → PadicInt p) →+ ((j : Fin e) → ZMod (p ^ ceilExp e N j)) where
  toFun a j := PadicInt.toZModPow (ceilExp e N j) (a j)
  map_zero' := by ext j; simp
  map_add' a b := by ext j; simp

lemma piCoordPhi_surj {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {π : K} {η : PadicInt p} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hπ_eq : π ^ e = (p : K) * emb K η)
    (hres : ∀ x : K, ‖x‖ ≤ 1 → ∃ a : PadicInt p, ‖x - emb K a‖ ≤ ‖π‖)
    (N : ℕ) : Function.Surjective (piCoordPhi (p := p) (e := e) hπ0 hπ1 N) := by
  intro q
  obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hx' : ‖x‖ ≤ 1 := (mem_closedBallSub zero_lt_one).mp hx
  obtain ⟨a, ha⟩ := exists_approx_fin he hπ0 hπ_eq hres N x hx'
  refine ⟨a, ?_⟩
  dsimp only [piCoordPhi, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [QuotientAddGroup.eq]
  change -(∑ j : Fin e, emb K (a j) * π ^ j.val) + x ∈ closedBallSub (‖π‖ ^ N) (pow_pos hπ0 N)
  rw [mem_closedBallSub, neg_add_eq_sub]
  exact ha

lemma piCoordPsi_surj {p e : ℕ} [Fact p.Prime] (N : ℕ) :
    Function.Surjective (piCoordPsi (p := p) (e := e) N) := by
  intro v
  choose a ha using fun j : Fin e => toZModPow_surj (p := p) (ceilExp e N j) (v j)
  refine ⟨a, ?_⟩
  ext j
  exact ha j

lemma piCoord_ker_eq {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {π : K} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1) (hπ_pow : ‖π‖ ^ e = (p : ℝ)⁻¹)
    (N : ℕ) :
    (piCoordPhi (e := e) hπ0 hπ1 N).ker = (piCoordPsi (p := p) (e := e) N).ker := by
  ext a
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  have hL : piCoordPhi (e := e) hπ0 hπ1 N a = 0 ↔
      ‖∑ j : Fin e, emb K (a j) * π ^ j.val‖ ≤ ‖π‖ ^ N :=
    (qmk_eq_zero_iff _ _).trans (mem_closedBallSub (pow_pos hπ0 N))
  rw [hL, strict_norm_orthogonality he hπ0 hπ1 hπ_pow a N]
  constructor
  · intro h
    ext j
    exact (norm_padicInt_le_iff_toZModPow_eq_zero he hπ0 hπ1 hπ_pow N j (a j)).mp (h j)
  · intro h j
    have hj : PadicInt.toZModPow (ceilExp e N j) (a j) = 0 := congrFun h j
    exact (norm_padicInt_le_iff_toZModPow_eq_zero he hπ0 hπ1 hπ_pow N j (a j)).mpr hj

noncomputable def piCoordEquiv {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {π : K} {η : PadicInt p} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hπ_eq : π ^ e = (p : K) * emb K η) (hπ_pow : ‖π‖ ^ e = (p : ℝ)⁻¹)
    (hres : ∀ x : K, ‖x‖ ≤ 1 → ∃ a : PadicInt p, ‖x - emb K a‖ ≤ ‖π‖)
    (N : ℕ) :
    (closedBallSub (1 : ℝ) zero_lt_one (K := K) ⧸
      (closedBallSub (‖π‖ ^ N) (pow_pos hπ0 N)).addSubgroupOf
        (closedBallSub (1 : ℝ) zero_lt_one (K := K))) ≃+
      ((j : Fin e) → ZMod (p ^ ceilExp e N j)) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (piCoordPhi hπ0 hπ1 N)
    (piCoordPhi_surj he hπ0 hπ1 hπ_eq hres N)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (piCoord_ker_eq he hπ0 hπ1 hπ_pow N)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (piCoordPsi N) (piCoordPsi_surj N)))

lemma piCoordEquiv_apply_sum {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {π : K} {η : PadicInt p} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hπ_eq : π ^ e = (p : K) * emb K η) (hπ_pow : ‖π‖ ^ e = (p : ℝ)⁻¹)
    (hres : ∀ x : K, ‖x‖ ≤ 1 → ∃ a : PadicInt p, ‖x - emb K a‖ ≤ ‖π‖)
    (N : ℕ) (a : Fin e → PadicInt p)
    (hmem : (∑ j : Fin e, emb K (a j) * π ^ j.val) ∈ closedBallSub (1 : ℝ) zero_lt_one) :
    piCoordEquiv he hπ0 hπ1 hπ_eq hπ_pow hres N
      (QuotientAddGroup.mk ⟨∑ j : Fin e, emb K (a j) * π ^ j.val, hmem⟩) =
      fun j : Fin e => PadicInt.toZModPow (ceilExp e N j) (a j) := by
  dsimp only [piCoordEquiv, AddEquiv.trans_apply]
  have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective (piCoordPhi hπ0 hπ1 N)
      (piCoordPhi_surj he hπ0 hπ1 hπ_eq hres N)).symm
      (QuotientAddGroup.mk ⟨∑ j : Fin e, emb K (a j) * π ^ j.val, hmem⟩) =
      QuotientAddGroup.mk a := by
    apply (QuotientAddGroup.quotientKerEquivOfSurjective (piCoordPhi hπ0 hπ1 N)
      (piCoordPhi_surj he hπ0 hπ1 hπ_eq hres N)).injective
    rw [AddEquiv.apply_symm_apply]
    rfl
  rw [h1]
  rfl

noncomputable def quotientAddEquivOfAddEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {M : AddSubgroup G} {N : AddSubgroup H}
    (hMN : M.map e.toAddMonoidHom = N) : (G ⧸ M) ≃+ (H ⧸ N) :=
  AddEquiv.ofBijective
    (QuotientAddGroup.lift M ((QuotientAddGroup.mk' N).comp e.toAddMonoidHom) (by
      intro g hg
      rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
        QuotientAddGroup.mk'_apply, qmk_eq_zero_iff, ← hMN]
      exact ⟨g, hg, rfl⟩))
    ⟨by
      intro q1 q2 hq
      obtain ⟨g1, rfl⟩ := QuotientAddGroup.mk_surjective q1
      obtain ⟨g2, rfl⟩ := QuotientAddGroup.mk_surjective q2
      simp only [QuotientAddGroup.lift_mk, AddMonoidHom.coe_comp, Function.comp_apply,
        QuotientAddGroup.mk'_apply] at hq
      rw [QuotientAddGroup.eq] at hq ⊢
      rw [← map_neg, ← map_add, ← hMN] at hq
      rcases hq with ⟨m, hm, hm_eq⟩
      have : -g1 + g2 = m := e.injective hm_eq.symm
      rwa [this],
     by
      intro q
      obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
      refine ⟨QuotientAddGroup.mk (e.symm h), ?_⟩
      simp⟩

lemma relIndex_sup_eq_index_map {G : Type*} [AddCommGroup G]
    (W L S : AddSubgroup G) (_hLW : L ≤ W) (hSW : S ≤ W) :
    (L ⊔ S).relIndex W =
      ((S.addSubgroupOf W).map (QuotientAddGroup.mk' (L.addSubgroupOf W))).index := by
  let L' := L.addSubgroupOf W
  let S' := S.addSubgroupOf W
  let H' := (L ⊔ S).addSubgroupOf W
  have hL'H' : L' ≤ H' := AddSubgroup.addSubgroupOf_mono W le_sup_left
  have hmap : H'.map (QuotientAddGroup.mk' L') = S'.map (QuotientAddGroup.mk' L') := by
    ext q
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only [AddSubgroup.mem_map, QuotientAddGroup.mk'_apply]
    constructor
    · rintro ⟨⟨x, hxW⟩, hxH, heq⟩
      have hxLS : x ∈ L ⊔ S := hxH
      rw [AddSubgroup.mem_sup] at hxLS
      rcases hxLS with ⟨ℓ, hℓ, s, hs, rfl⟩
      refine ⟨⟨s, hSW hs⟩, hs, ?_⟩
      rw [← heq, QuotientAddGroup.eq]
      change -s + (ℓ + s) ∈ L
      have : -s + (ℓ + s) = ℓ := by abel
      rw [this]
      exact hℓ
    · rintro ⟨⟨s, hsW⟩, hsS, heq⟩
      exact ⟨⟨s, hsW⟩, AddSubgroup.mem_sup_right hsS, heq⟩
  rw [AddSubgroup.relIndex, AddSubgroup.index, AddSubgroup.index, ← hmap]
  exact Nat.card_congr (QuotientAddGroup.quotientQuotientEquivQuotient L' H' hL'H').symm.toEquiv

lemma relIndex_map_equiv {G : Type*} [AddCommGroup G] (μ : G ≃+ G) (H W : AddSubgroup G) :
    H.relIndex W = (H.map μ.toAddMonoidHom).relIndex (W.map μ.toAddMonoidHom) := by
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.index, AddSubgroup.index]
  let eW : W ≃+ W.map μ.toAddMonoidHom :=
    { toFun := fun x => ⟨μ x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨μ.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        simpa [← hxy] using hx⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_add' := fun x y => by ext; exact map_add μ x.1 y.1 }
  have hsub : (H.addSubgroupOf W).map eW.toAddMonoidHom =
      (H.map μ.toAddMonoidHom).addSubgroupOf (W.map μ.toAddMonoidHom) := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨⟨x, hxW⟩, hxH, heq⟩
      have hxy : μ x = y := congrArg Subtype.val heq
      subst hxy
      exact ⟨x, hxH, rfl⟩
    · rintro ⟨x, hxH, rfl⟩
      have hxW : x ∈ W := by
        rcases hy with ⟨x', hx'W, hxx'⟩
        have : x' = x := μ.injective hxx'
        rwa [← this]
      exact ⟨⟨x, hxW⟩, hxH, rfl⟩
  exact Nat.card_congr (quotientAddEquivOfAddEquiv eW hsub).toEquiv

lemma index_map_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (K : AddSubgroup G) :
    K.index = (K.map e.toAddMonoidHom).index := by
  rw [AddSubgroup.index, AddSubgroup.index]
  exact Nat.card_congr (quotientAddEquivOfAddEquiv e rfl).toEquiv

lemma card_pi_zmod_pow {p e : ℕ} [Fact p.Prime] (d : Fin e → ℕ) :
    Nat.card ((j : Fin e) → ZMod (p ^ d j)) = p ^ (∑ j : Fin e, d j) := by
  have hne : ∀ j : Fin e, NeZero (p ^ d j) := fun j =>
    ⟨pow_ne_zero (d j) (Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_pi]
  simp only [Nat.card_zmod]
  rw [Finset.prod_pow_eq_pow_sum]

lemma ceilExp_three_t {e t : ℕ} (he : 3 ≤ e) (j : Fin e) :
    ceilExp e (3 * e * t + 3) j = if j.val < 3 then 3 * t + 1 else 3 * t := by
  have he0 : 0 < e := by omega
  have hj : j.val < e := j.isLt
  have hmul1 : e * (3 * t + 1) = 3 * e * t + e := by ring
  have hmul0 : e * (3 * t) = 3 * e * t := by ring
  split_ifs with h
  · dsimp only [ceilExp]
    have h1 : 3 * e * t + 3 + e - 1 - j.val = e * (3 * t + 1) + (2 - j.val) := by omega
    rw [h1, Nat.mul_add_div he0, Nat.div_eq_of_lt (by omega), add_zero]
  · dsimp only [ceilExp]
    have h1 : 3 * e * t + 3 + e - 1 - j.val = e * (3 * t) + (e + 2 - j.val) := by omega
    rw [h1, Nat.mul_add_div he0, Nat.div_eq_of_lt (by omega), add_zero]

lemma ceilExp_e {e : ℕ} (he : 0 < e) (j : Fin e) : ceilExp e e j = 1 := by
  dsimp only [ceilExp]
  have hj : j.val < e := j.isLt
  have h1 : e + e - 1 - j.val = e * 1 + (e - 1 - j.val) := by omega
  rw [h1, Nat.mul_add_div he, Nat.div_eq_of_lt (by omega), add_zero]

lemma sum_ceilExp_three_t {e t : ℕ} (he : 3 ≤ e) :
    ∑ j : Fin e, ceilExp e (3 * e * t + 3) j = 3 * e * t + 3 := by
  have hfun : ∀ j : Fin e, ceilExp e (3 * e * t + 3) j =
      3 * t + if j.val < 3 then 1 else 0 := fun j => by
    rw [ceilExp_three_t he j]
    split_ifs <;> omega
  simp_rw [hfun]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h3 : (∑ j : Fin e, if j.val < 3 then (1 : ℕ) else 0) = 3 := by
    rw [Finset.sum_boole]
    have hfilt : (Finset.univ.filter (fun j : Fin e => j.val < 3)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt]
    norm_num [Fin.ext_iff]
  rw [h3]
  ring

lemma sum_ceilExp_e {e : ℕ} (he : 0 < e) : ∑ j : Fin e, ceilExp e e j = e := by
  simp_rw [ceilExp_e he]
  simp

lemma zmod_castHom_surj {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) :
    Function.Surjective (ZMod.castHom h (ZMod a)) := by
  have ha : a ≠ 0 := fun h0 => hb (by rw [h0, zero_dvd_iff] at h; exact h)
  have : NeZero a := ⟨ha⟩
  intro x
  refine ⟨(x.val : ZMod b), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

lemma zmod_castHom_ker_pow {p m n : ℕ} [Fact p.Prime] (hmn : m ≤ n) (x : ZMod (p ^ n)) :
    ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) x = 0 ↔
      ∃ y : ZMod (p ^ n), x = (p ^ m : ZMod (p ^ n)) * y := by
  have hpn : p ^ n ≠ 0 := pow_ne_zero n (Fact.out : p.Prime).ne_zero
  have hpm : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ n) := ⟨hpn⟩
  have : NeZero (p ^ m) := ⟨hpm⟩
  constructor
  · intro hx
    have hx' : (x.val : ZMod (p ^ m)) = 0 := by
      have h1 : ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) (x.val : ZMod (p ^ n)) = 0 := by
        simpa [ZMod.natCast_zmod_val] using hx
      simpa [map_natCast] using h1
    rw [ZMod.natCast_eq_zero_iff] at hx'
    rcases hx' with ⟨k, hk⟩
    refine ⟨(k : ZMod (p ^ n)), ?_⟩
    rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul, Nat.cast_pow]
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

lemma span3_image_card_le_of_ball {p : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {G : Type*} [AddCommGroup G]
    (m : ℕ)
    (q : closedBallSub (1 : ℝ) zero_lt_one (K := K) →+ G)
    (hq_kill : ∀ (a : PadicInt p) (v : K) (hv : v ∈ closedBallSub (1 : ℝ) zero_lt_one),
      PadicInt.toZModPow m a = 0 →
      q ⟨emb K a * v, closedBallSub_emb_mul zero_lt_one a hv⟩ = 0)
    (x y w : K)
    (hx : x ∈ closedBallSub (1 : ℝ) zero_lt_one)
    (hy : y ∈ closedBallSub (1 : ℝ) zero_lt_one)
    (hw : w ∈ closedBallSub (1 : ℝ) zero_lt_one) :
    Nat.card (((span3Sub (p := p) x y w).addSubgroupOf (closedBallSub (1 : ℝ) zero_lt_one)).map q) ≤
      p ^ (3 * m) := by
  have hpm : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ m) := ⟨hpm⟩
  let O := closedBallSub (1 : ℝ) zero_lt_one (K := K)
  let lift : ZMod (p ^ m) → PadicInt p := fun c => (c.val : PadicInt p)
  have hlift : ∀ c : ZMod (p ^ m), PadicInt.toZModPow m (lift c) = c := fun c => by
    dsimp only [lift]
    rw [map_natCast, ZMod.natCast_zmod_val]
  let mkElem : PadicInt p → PadicInt p → PadicInt p → O := fun a b c =>
    ⟨emb K a * x + emb K b * y + emb K c * w,
      O.add_mem (O.add_mem (closedBallSub_emb_mul zero_lt_one a hx)
        (closedBallSub_emb_mul zero_lt_one b hy))
        (closedBallSub_emb_mul zero_lt_one c hw)⟩
  let g : (Fin 3 → ZMod (p ^ m)) → (((span3Sub (p := p) x y w).addSubgroupOf O).map q) := fun c =>
    ⟨q (mkElem (lift (c 0)) (lift (c 1)) (lift (c 2))),
      ⟨mkElem (lift (c 0)) (lift (c 1)) (lift (c 2)),
        (mem_span3Sub_iff).mpr ⟨lift (c 0), lift (c 1), lift (c 2), rfl⟩, rfl⟩⟩
  have hg_surj : Function.Surjective g := by
    rintro ⟨z, ⟨⟨v, hvO⟩, hvS, rfl⟩⟩
    change v ∈ span3Sub (p := p) x y w at hvS
    rw [mem_span3Sub_iff] at hvS
    rcases hvS with ⟨a, b, c, rfl⟩
    let c0 := PadicInt.toZModPow m a
    let c1 := PadicInt.toZModPow m b
    let c2 := PadicInt.toZModPow m c
    refine ⟨![c0, c1, c2], ?_⟩
    ext
    dsimp only [g]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hdiff : ∀ (u : PadicInt p) (t0 : K) (ht0 : t0 ∈ O),
        q ⟨emb K (lift (PadicInt.toZModPow m u)) * t0, closedBallSub_emb_mul zero_lt_one _ ht0⟩ =
          q ⟨emb K u * t0, closedBallSub_emb_mul zero_lt_one _ ht0⟩ := by
      intro u t0 ht0
      have h0 : PadicInt.toZModPow m (lift (PadicInt.toZModPow m u) - u) = 0 := by
        rw [map_sub, hlift, sub_self]
      have hkill := hq_kill _ t0 ht0 h0
      have hsub : (⟨emb K (lift (PadicInt.toZModPow m u) - u) * t0,
            closedBallSub_emb_mul zero_lt_one _ ht0⟩ : O) =
          ⟨emb K (lift (PadicInt.toZModPow m u)) * t0, closedBallSub_emb_mul zero_lt_one _ ht0⟩ -
          ⟨emb K u * t0, closedBallSub_emb_mul zero_lt_one _ ht0⟩ := by
        ext
        simp only [AddSubgroup.coe_sub, map_sub, sub_mul]
      rw [hsub, map_sub, sub_eq_zero] at hkill
      exact hkill
    have hmk : ∀ a' b' c' : PadicInt p,
        q (mkElem a' b' c') =
          q ⟨emb K a' * x, closedBallSub_emb_mul zero_lt_one a' hx⟩ +
          q ⟨emb K b' * y, closedBallSub_emb_mul zero_lt_one b' hy⟩ +
          q ⟨emb K c' * w, closedBallSub_emb_mul zero_lt_one c' hw⟩ := by
      intro a' b' c'
      have heq : mkElem a' b' c' =
          ⟨emb K a' * x, closedBallSub_emb_mul zero_lt_one a' hx⟩ +
          ⟨emb K b' * y, closedBallSub_emb_mul zero_lt_one b' hy⟩ +
          ⟨emb K c' * w, closedBallSub_emb_mul zero_lt_one c' hw⟩ := by
        ext; rfl
      rw [heq, map_add, map_add]
    have hv_eq : (⟨emb K a * x + emb K b * y + emb K c * w, hvO⟩ : O) = mkElem a b c := by
      ext; rfl
    rw [hv_eq, hmk, hmk, hdiff a x hx, hdiff b y hy, hdiff c w hw]
  have hcard := Nat.card_le_card_of_surjective g hg_surj
  have hdom : Nat.card (Fin 3 → ZMod (p ^ m)) = p ^ (3 * m) := by
    rw [Nat.card_pi]
    simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    ring_nf
  rwa [hdom] at hcard

end Conjectures.JoshiAbc.DeepThetaWitnessIndex_aux

open Conjectures.JoshiAbc.DeepThetaWitnessIndex_aux

theorem Conjectures.JoshiAbc.DeepThetaWitnessIndex :
    ∀ (p e : ℕ) [Fact (Nat.Prime p)] (_ : 3 < p) (_ : 3 ≤ e),
      ∀ (K : Type) [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
        [CompleteSpace K] [IsUltrametricDist K] [CharZero K],
      let embed := fun (a : PadicInt p) => algebraMap (Padic p) K (a : Padic p)
      let theta := fun (q v : K) => ∑' n : ℤ, q ^ (n * (n + 1) / 2) * v ^ (2 * n + 1)
      let tau := fun (x : K) =>
        (∑' k : ℕ, (-1 : K) ^ k * ((p : K) * x) ^ (k + 1) / ((k + 1 : ℕ) : K)) / (p : K)
      ∀ (π : K) (η α z : PadicInt p) (t : ℕ),
        IsUnit η → IsUnit α → z ^ 7 = 1 → IsUnit (1 + z ^ 2) →
        π ^ e = (p : K) * embed η →
        (∀ x : K, ‖x‖ ≤ 1 → ∃ a : PadicInt p, ‖x - embed a‖ ≤ ‖π‖) →
        let r := (p : K) ^ t * embed α * π
        ∀ (hr : 0 < ‖r‖), ‖r‖ < 1 →
          let ζ := embed z
          let ξ := theta (r ^ 14) ζ / theta (r ^ 14) (r ^ 2 * ζ)
          let u := theta (r ^ 14) (r * ζ) / theta (r ^ 14) (r ^ 2 * ζ)
          let W := (IsUltrametricDist.closedBall_openAddSubgroup K hr).toAddSubgroup
          let L := (IsUltrametricDist.closedBall_openAddSubgroup K (pow_pos hr 4)).toAddSubgroup
          let pW := W.map (AddMonoidHom.mulLeft (p : K))
          let span3 := fun (x y w : K) => AddSubgroup.closure
            (Set.range (fun a : Fin 3 → PadicInt p => embed (a 0) * x + embed (a 1) * y + embed (a 2) * w))
          let C := L ⊔ span3 (tau r) (tau ξ) (tau u)
          C = (L ⊔ span3 r (r ^ 2) (r ^ 3)) ∧
          C ≤ W ∧
          C.relIndex W = p ^ (3 * (e - 2) * t) ∧
          ∀ x y w : K, x ∈ W → y ∈ W → w ∈ W →
            p ^ (3 * (e - 3) * t) ≤ (L ⊔ span3 x y w).relIndex W ∧
            (0 < t → p ^ (e - 3) ≤ (pW ⊔ span3 x y w).relIndex W) := by
  intro p e hp hp3 he3 K _ _ _ _ _ embed theta tau π η α z t hη hα hz7 h1z2 hπ_eq hres r hr0 hr1
    ζ ξ u W L pW span3 C
  have he0 : 0 < e := by omega
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt)
  have hη1 : ‖emb K η‖ = 1 := norm_emb_of_isUnit hη
  have hα1 : ‖emb K α‖ = 1 := norm_emb_of_isUnit hα
  have hz_unit : IsUnit z :=
    ⟨⟨z, z ^ 6, by rw [← pow_succ', hz7], by rw [← pow_succ, hz7]⟩, rfl⟩
  have hζ1 : ‖ζ‖ = 1 := norm_emb_of_isUnit (K := K) hz_unit
  have h1ζ2 : ‖1 + ζ ^ 2‖ = 1 := by
    have h : 1 + ζ ^ 2 = emb K (1 + z ^ 2) := by
      simp only [ζ, emb_apply, embed, map_add, map_one, map_pow]
    rw [h]
    exact norm_emb_of_isUnit h1z2
  have hπ_pow : ‖π‖ ^ e = (p : ℝ)⁻¹ := by
    have h := congrArg norm hπ_eq
    rw [norm_pow, norm_mul, norm_p_K] at h
    change ‖π‖ ^ e = (p : ℝ)⁻¹ * ‖emb K η‖ at h
    rw [hη1, mul_one] at h
    exact h
  have hπ0 : 0 < ‖π‖ := by
    by_contra hle
    have h0 : ‖π‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg π)
    rw [h0, zero_pow (Nat.ne_of_gt he0)] at hπ_pow
    exact hp_inv_pos.ne hπ_pow
  have hπ1 : ‖π‖ < 1 := by
    by_contra hge
    have h1 : 1 ≤ ‖π‖ ^ e := one_le_pow₀ (not_lt.mp hge)
    linarith [hπ_pow, hp_inv_lt]
  have hr_norm : ‖r‖ = ‖π‖ ^ (e * t + 1) := by
    dsimp only [r]
    rw [norm_mul, norm_mul, norm_pow, norm_p_K]
    change ((p : ℝ)⁻¹) ^ t * ‖emb K α‖ * ‖π‖ = ‖π‖ ^ (e * t + 1)
    rw [hα1, mul_one, ← hπ_pow, ← pow_mul, ← pow_succ]
  have hθ := theta_jets (r := r) (ζ := ζ) hr0 hr1 hζ1 h1ζ2
  have hξ_jet : ‖ξ - (1 + ζ ^ 2) * r ^ 2‖ ≤ ‖r‖ ^ 4 := hθ.1
  have hu_jet : ‖u - (r + ζ ^ 2 * r ^ 3)‖ ≤ ‖r‖ ^ 4 := hθ.2
  have h2_unit : IsUnit (2 : PadicInt p) := by
    simpa using isUnit_natCast_padicInt (p := p) (n := 2) (by norm_num) (by
      intro hdvd
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega)
  have h3_unit : IsUnit (3 : PadicInt p) := by
    simpa using isUnit_natCast_padicInt (p := p) (n := 3) (by norm_num) (by
      intro hdvd
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega)
  obtain ⟨u2, hu2⟩ := h2_unit
  obtain ⟨u3, hu3⟩ := h3_unit
  obtain ⟨u1z2, hu1z2⟩ := h1z2
  let c1 : PadicInt p := (p : PadicInt p) * u2.inv
  let c2 : PadicInt p := (p : PadicInt p) ^ 2 * u3.inv
  have hc1_emb : emb K c1 = (p : K) / 2 := by
    have h2ne : (2 : K) ≠ 0 := by norm_num
    rw [eq_div_iff h2ne]
    have h1 : emb K c1 * emb K (2 : PadicInt p) = (p : K) := by
      rw [← map_mul]
      have : c1 * (2 : PadicInt p) = (p : PadicInt p) := by
        dsimp only [c1]
        rw [← hu2, mul_assoc, u2.inv_val, mul_one]
      rw [this, map_natCast]
    simpa [map_ofNat] using h1
  have hc2_emb : emb K c2 = (p : K) ^ 2 / 3 := by
    have h3ne : (3 : K) ≠ 0 := by norm_num
    rw [eq_div_iff h3ne]
    have h1 : emb K c2 * emb K (3 : PadicInt p) = (p : K) ^ 2 := by
      rw [← map_mul]
      have : c2 * (3 : PadicInt p) = (p : PadicInt p) ^ 2 := by
        dsimp only [c2]
        rw [← hu3, mul_assoc, u3.inv_val, mul_one]
      rw [this, map_pow, map_natCast]
    simpa [map_ofNat] using h1
  have hτr_jet : ‖tau r - (r - emb K c1 * r ^ 2 + emb K c2 * r ^ 3)‖ ≤ ‖r‖ ^ 4 := by
    rw [hc1_emb, hc2_emb]
    exact tau_cubic_jet hp3 hr0 hr1 le_rfl
  have hξ_r2 : ‖ξ‖ ≤ ‖r‖ ^ 2 := by
    have hsplit : ξ = (1 + ζ ^ 2) * r ^ 2 + (ξ - (1 + ζ ^ 2) * r ^ 2) := by ring
    rw [hsplit]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, h1ζ2, one_mul, norm_pow]
    · exact hξ_jet.trans (real_pow_anti hr0.le hr1.le (by decide))
  have hξ_r : ‖ξ‖ ≤ ‖r‖ := hξ_r2.trans (by simpa using real_pow_anti hr0.le hr1.le (show 1 ≤ 2 by decide))
  have hτξ_jet : ‖tau ξ - emb K (1 + z ^ 2) * r ^ 2‖ ≤ ‖r‖ ^ 4 := by
    have h1 : ‖tau ξ - (ξ - emb K c1 * ξ ^ 2 + emb K c2 * ξ ^ 3)‖ ≤ ‖r‖ ^ 4 := by
      rw [hc1_emb, hc2_emb]
      exact tau_cubic_jet hp3 hr0 hr1 hξ_r
    have h2 : ‖emb K c1 * ξ ^ 2‖ ≤ ‖r‖ ^ 4 := by
      rw [norm_mul, norm_pow]
      calc ‖emb K c1‖ * ‖ξ‖ ^ 2
          ≤ 1 * (‖r‖ ^ 2) ^ 2 := mul_le_mul (norm_emb_le_one c1)
            (pow_le_pow_left₀ (norm_nonneg ξ) hξ_r2 2) (pow_nonneg (norm_nonneg ξ) 2) zero_le_one
        _ = ‖r‖ ^ 4 := by ring
    have h3 : ‖emb K c2 * ξ ^ 3‖ ≤ ‖r‖ ^ 4 := by
      rw [norm_mul, norm_pow]
      calc ‖emb K c2‖ * ‖ξ‖ ^ 3
          ≤ 1 * (‖r‖ ^ 2) ^ 3 := mul_le_mul (norm_emb_le_one c2)
            (pow_le_pow_left₀ (norm_nonneg ξ) hξ_r2 3) (pow_nonneg (norm_nonneg ξ) 3) zero_le_one
        _ = ‖r‖ ^ 6 := by ring
        _ ≤ ‖r‖ ^ 4 := real_pow_anti hr0.le hr1.le (by decide)
    have h4 : ‖ξ - emb K (1 + z ^ 2) * r ^ 2‖ ≤ ‖r‖ ^ 4 := by
      have : emb K (1 + z ^ 2) = 1 + ζ ^ 2 := by simp [ζ, emb_apply, embed]
      rw [this]
      exact hξ_jet
    have hdecomp : tau ξ - emb K (1 + z ^ 2) * r ^ 2 =
        (tau ξ - (ξ - emb K c1 * ξ ^ 2 + emb K c2 * ξ ^ 3)) +
        ((ξ - emb K (1 + z ^ 2) * r ^ 2) + (-emb K c1 * ξ ^ 2 + emb K c2 * ξ ^ 3)) := by ring
    rw [hdecomp]
    refine (norm_add_le_max _ _).trans (max_le h1 ?_)
    refine (norm_add_le_max _ _).trans (max_le h4 ?_)
    refine (norm_add_le_max _ _).trans (max_le ?_ h3)
    simpa [neg_mul, norm_neg] using h2
  have hu_sub_r : ‖u - r‖ ≤ ‖r‖ ^ 3 := by
    have hsplit : u - r = ζ ^ 2 * r ^ 3 + (u - (r + ζ ^ 2 * r ^ 3)) := by ring
    rw [hsplit]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow, norm_pow, hζ1, one_pow, one_mul]
    · exact hu_jet.trans (real_pow_anti hr0.le hr1.le (by decide))
  have hu_r : ‖u‖ ≤ ‖r‖ := by
    have hsplit : u = r + (u - r) := by ring
    rw [hsplit]
    exact (norm_add_le_max _ _).trans (max_le le_rfl (hu_sub_r.trans (by simpa using real_pow_anti hr0.le hr1.le (show 1 ≤ 3 by decide))))
  have hτu_sub_τr : ‖(tau u - tau r) - emb K (z ^ 2) * r ^ 3‖ ≤ ‖r‖ ^ 4 := by
    have hτu_jet : ‖tau u - (u - emb K c1 * u ^ 2 + emb K c2 * u ^ 3)‖ ≤ ‖r‖ ^ 4 := by
      rw [hc1_emb, hc2_emb]
      exact tau_cubic_jet hp3 hr0 hr1 hu_r
    have hu2_r2 : ‖u ^ 2 - r ^ 2‖ ≤ ‖r‖ ^ 4 := by
      have hfac : u ^ 2 - r ^ 2 = (u - r) * (u + r) := by ring
      rw [hfac, norm_mul]
      have hsum : ‖u + r‖ ≤ ‖r‖ := (norm_add_le_max _ _).trans (max_le hu_r le_rfl)
      calc ‖u - r‖ * ‖u + r‖ ≤ ‖r‖ ^ 3 * ‖r‖ := mul_le_mul hu_sub_r hsum (norm_nonneg _) (pow_nonneg hr0.le 3)
        _ = ‖r‖ ^ 4 := by ring
    have hu3_r3 : ‖u ^ 3 - r ^ 3‖ ≤ ‖r‖ ^ 4 := by
      have hfac : u ^ 3 - r ^ 3 = (u - r) * (u ^ 2 + u * r + r ^ 2) := by ring
      rw [hfac, norm_mul]
      have hquad : ‖u ^ 2 + u * r + r ^ 2‖ ≤ ‖r‖ ^ 2 := by
        refine (norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_pow]))
        refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg u) hu_r 2
        · rw [norm_mul, sq]; exact mul_le_mul_of_nonneg_right hu_r hr0.le
      calc ‖u - r‖ * ‖u ^ 2 + u * r + r ^ 2‖
          ≤ ‖r‖ ^ 3 * ‖r‖ ^ 2 := mul_le_mul hu_sub_r hquad (norm_nonneg _) (pow_nonneg hr0.le 3)
        _ = ‖r‖ ^ 5 := by ring
        _ ≤ ‖r‖ ^ 4 := real_pow_anti hr0.le hr1.le (by decide)
    have h4 : ‖(u - r) - emb K (z ^ 2) * r ^ 3‖ ≤ ‖r‖ ^ 4 := by
      have : (u - r) - emb K (z ^ 2) * r ^ 3 = u - (r + ζ ^ 2 * r ^ 3) := by
        simp only [ζ, emb_apply, embed, map_pow]; ring
      rw [this]
      exact hu_jet
    have hdecomp : (tau u - tau r) - emb K (z ^ 2) * r ^ 3 =
        (tau u - (u - emb K c1 * u ^ 2 + emb K c2 * u ^ 3)) -
        (tau r - (r - emb K c1 * r ^ 2 + emb K c2 * r ^ 3)) +
        (((u - r) - emb K (z ^ 2) * r ^ 3) +
          (-emb K c1 * (u ^ 2 - r ^ 2) + emb K c2 * (u ^ 3 - r ^ 3))) := by ring
    rw [hdecomp]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (norm_sub_le_max _ _).trans (max_le hτu_jet hτr_jet)
    · refine (norm_add_le_max _ _).trans (max_le h4 ?_)
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [neg_mul, norm_neg, norm_mul]
        exact (mul_le_mul (norm_emb_le_one c1) hu2_r2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      · rw [norm_mul]
        exact (mul_le_mul (norm_emb_le_one c2) hu3_r3 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hL_eq : L = closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) := rfl
  have hW_eq : W = closedBallSub ‖r‖ hr0 := rfl
  have hspan_eq : ∀ x y w : K, span3 x y w = span3Sub (p := p) x y w := fun _ _ _ => rfl
  have hC_eq : C = L ⊔ span3 r (r ^ 2) (r ^ 3) := by
    change closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) ⊔ span3Sub (p := p) (tau r) (tau ξ) (tau u) =
      closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) ⊔ span3Sub (p := p) r (r ^ 2) (r ^ 3)
    apply le_antisymm
    · refine span3_le_sup_of_mem (pow_pos hr0 4) ?_ ?_ ?_
      · rw [AddSubgroup.mem_sup]
        refine ⟨tau r - (r - emb K c1 * r ^ 2 + emb K c2 * r ^ 3),
          (mem_closedBallSub _).mpr hτr_jet,
          r - emb K c1 * r ^ 2 + emb K c2 * r ^ 3,
          (mem_span3Sub_iff).mpr ⟨1, -c1, c2, by simp only [map_one, map_neg]; ring⟩, by ring⟩
      · rw [AddSubgroup.mem_sup]
        refine ⟨tau ξ - emb K (1 + z ^ 2) * r ^ 2,
          (mem_closedBallSub _).mpr hτξ_jet,
          emb K (1 + z ^ 2) * r ^ 2,
          (mem_span3Sub_iff).mpr ⟨0, 1 + z ^ 2, 0, by simp⟩, by ring⟩
      · have hτu_mem : tau u = (tau u - tau r) + tau r := by ring
        rw [hτu_mem]
        refine add_mem ?_ ?_
        · rw [AddSubgroup.mem_sup]
          refine ⟨(tau u - tau r) - emb K (z ^ 2) * r ^ 3,
            (mem_closedBallSub _).mpr hτu_sub_τr,
            emb K (z ^ 2) * r ^ 3,
            (mem_span3Sub_iff).mpr ⟨0, 0, z ^ 2, by simp⟩, by ring⟩
        · rw [AddSubgroup.mem_sup]
          refine ⟨tau r - (r - emb K c1 * r ^ 2 + emb K c2 * r ^ 3),
            (mem_closedBallSub _).mpr hτr_jet,
            r - emb K c1 * r ^ 2 + emb K c2 * r ^ 3,
            (mem_span3Sub_iff).mpr ⟨1, -c1, c2, by simp only [map_one, map_neg]; ring⟩, by ring⟩
    · have hτr_in : tau r ∈ closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) ⊔
          span3Sub (p := p) (tau r) (tau ξ) (tau u) :=
        AddSubgroup.mem_sup_right ((mem_span3Sub_iff).mpr ⟨1, 0, 0, by simp⟩)
      have hτξ_in : tau ξ ∈ closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) ⊔
          span3Sub (p := p) (tau r) (tau ξ) (tau u) :=
        AddSubgroup.mem_sup_right ((mem_span3Sub_iff).mpr ⟨0, 1, 0, by simp⟩)
      have hτu_in : tau u ∈ closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) ⊔
          span3Sub (p := p) (tau r) (tau ξ) (tau u) :=
        AddSubgroup.mem_sup_right ((mem_span3Sub_iff).mpr ⟨0, 0, 1, by simp⟩)
      have hr3_in : r ^ 3 ∈ closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) ⊔
          span3Sub (p := p) (tau r) (tau ξ) (tau u) := by
        have h1 : emb K (z ^ 5) * (tau u - tau r) ∈ closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) ⊔
            span3Sub (p := p) (tau r) (tau ξ) (tau u) :=
          sup_emb_mul (pow_pos hr0 4) (z ^ 5) (sub_mem hτu_in hτr_in)
        have h2 : r ^ 3 - emb K (z ^ 5) * (tau u - tau r) ∈
            closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) := by
          rw [mem_closedBallSub]
          have heq : r ^ 3 - emb K (z ^ 5) * (tau u - tau r) =
              -(emb K (z ^ 5) * ((tau u - tau r) - emb K (z ^ 2) * r ^ 3)) := by
            have hz52 : emb K (z ^ 5) * emb K (z ^ 2) = 1 := by
              rw [← map_mul, show z ^ 5 * z ^ 2 = z ^ 7 by ring, hz7, map_one]
            calc r ^ 3 - emb K (z ^ 5) * (tau u - tau r)
                = 1 * r ^ 3 - emb K (z ^ 5) * (tau u - tau r) := by ring
              _ = (emb K (z ^ 5) * emb K (z ^ 2)) * r ^ 3 - emb K (z ^ 5) * (tau u - tau r) := by rw [hz52]
              _ = -(emb K (z ^ 5) * ((tau u - tau r) - emb K (z ^ 2) * r ^ 3)) := by ring
          rw [heq, norm_neg, norm_mul]
          exact (mul_le_mul (norm_emb_le_one _) hτu_sub_τr (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
        have hsum : r ^ 3 = (r ^ 3 - emb K (z ^ 5) * (tau u - tau r)) +
            emb K (z ^ 5) * (tau u - tau r) := by ring
        rw [hsum]
        exact add_mem (AddSubgroup.mem_sup_left h2) h1
      have hr2_in : r ^ 2 ∈ closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) ⊔
          span3Sub (p := p) (tau r) (tau ξ) (tau u) := by
        have h1 : emb K u1z2.inv * tau ξ ∈ closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) ⊔
            span3Sub (p := p) (tau r) (tau ξ) (tau u) :=
          sup_emb_mul (pow_pos hr0 4) u1z2.inv hτξ_in
        have h2 : r ^ 2 - emb K u1z2.inv * tau ξ ∈
            closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) := by
          rw [mem_closedBallSub]
          have hinv : emb K u1z2.inv * emb K (1 + z ^ 2) = 1 := by
            rw [← map_mul, ← hu1z2, u1z2.inv_val, map_one]
          have heq : r ^ 2 - emb K u1z2.inv * tau ξ =
              -(emb K u1z2.inv * (tau ξ - emb K (1 + z ^ 2) * r ^ 2)) := by
            calc r ^ 2 - emb K u1z2.inv * tau ξ
                = 1 * r ^ 2 - emb K u1z2.inv * tau ξ := by ring
              _ = (emb K u1z2.inv * emb K (1 + z ^ 2)) * r ^ 2 -
                    emb K u1z2.inv * tau ξ := by rw [hinv]
              _ = -(emb K u1z2.inv * (tau ξ - emb K (1 + z ^ 2) * r ^ 2)) := by ring
          rw [heq, norm_neg, norm_mul]
          exact (mul_le_mul (norm_emb_le_one _) hτξ_jet (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
        have hsum : r ^ 2 = (r ^ 2 - emb K u1z2.inv * tau ξ) +
            emb K u1z2.inv * tau ξ := by ring
        rw [hsum]
        exact add_mem (AddSubgroup.mem_sup_left h2) h1
      have hr_in : r ∈ closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) ⊔
          span3Sub (p := p) (tau r) (tau ξ) (tau u) := by
        have h2 : (r - emb K c1 * r ^ 2 + emb K c2 * r ^ 3) - tau r ∈
            closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) := by
          rw [mem_closedBallSub, norm_sub_rev]
          exact hτr_jet
        have hsum : ((r - emb K c1 * r ^ 2 + emb K c2 * r ^ 3) - tau r) +
            tau r + emb K c1 * r ^ 2 - emb K c2 * r ^ 3 = r := by ring
        have hmem : ((r - emb K c1 * r ^ 2 + emb K c2 * r ^ 3) - tau r) +
            tau r + emb K c1 * r ^ 2 - emb K c2 * r ^ 3 ∈
            closedBallSub (‖r‖ ^ 4) (pow_pos hr0 4) ⊔
              span3Sub (p := p) (tau r) (tau ξ) (tau u) :=
          sub_mem (add_mem (add_mem (AddSubgroup.mem_sup_left h2) hτr_in)
            (sup_emb_mul (pow_pos hr0 4) c1 hr2_in)) (sup_emb_mul (pow_pos hr0 4) c2 hr3_in)
        rwa [hsum] at hmem
      exact span3_le_sup_of_mem (pow_pos hr0 4) hr_in hr2_in hr3_in
  have hLW : L ≤ W := by
    intro v hv
    rw [hL_eq, mem_closedBallSub] at hv
    rw [hW_eq, mem_closedBallSub]
    exact hv.trans (by simpa using real_pow_anti hr0.le hr1.le (show 1 ≤ 4 by decide))
  have hCW : C ≤ W := by
    rw [hC_eq]
    refine sup_le hLW ?_
    intro v hv
    rw [hspan_eq, mem_span3Sub_iff] at hv
    rcases hv with ⟨a, b, c, rfl⟩
    rw [hW_eq, mem_closedBallSub]
    have h1 : ‖emb K a * r‖ ≤ ‖r‖ := by
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (norm_emb_le_one a) hr0.le).trans (by rw [one_mul])
    have h2 : ‖emb K b * r ^ 2‖ ≤ ‖r‖ := by
      rw [norm_mul, norm_pow]
      have : ‖r‖ ^ 2 ≤ ‖r‖ := by simpa using real_pow_anti hr0.le hr1.le (show 1 ≤ 2 by decide)
      exact (mul_le_mul (norm_emb_le_one b) this (pow_nonneg hr0.le 2) zero_le_one).trans (by rw [one_mul])
    have h3 : ‖emb K c * r ^ 3‖ ≤ ‖r‖ := by
      rw [norm_mul, norm_pow]
      have : ‖r‖ ^ 3 ≤ ‖r‖ := by simpa using real_pow_anti hr0.le hr1.le (show 1 ≤ 3 by decide)
      exact (mul_le_mul (norm_emb_le_one c) this (pow_nonneg hr0.le 3) zero_le_one).trans (by rw [one_mul])
    exact (norm_add_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le h1 h2)) h3)
  have hr_ne : r ≠ 0 := norm_pos_iff.mp hr0
  let μ : K ≃+ K :=
    { toFun := fun v => r⁻¹ * v
      invFun := fun v => r * v
      left_inv := fun v => by field_simp [hr_ne]
      right_inv := fun v => by field_simp [hr_ne]
      map_add' := fun a b => mul_add _ _ _ }
  have hμ_app : ∀ v : K, μ v = r⁻¹ * v := fun _ => rfl
  have hμ_hom : ∀ v : K, μ.toAddMonoidHom v = r⁻¹ * v := fun _ => rfl
  let O : AddSubgroup K := closedBallSub (1 : ℝ) zero_lt_one
  let N1 : ℕ := 3 * e * t + 3
  let B1 : AddSubgroup K := closedBallSub (‖π‖ ^ N1) (pow_pos hπ0 N1)
  let Be : AddSubgroup K := closedBallSub (‖π‖ ^ e) (pow_pos hπ0 e)
  have hW_map : W.map μ.toAddMonoidHom = O := by
    ext v
    simp only [AddSubgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hW_eq, mem_closedBallSub] at hx
      rw [mem_closedBallSub, hμ_hom, norm_mul, norm_inv, inv_mul_le_iff₀ hr0, mul_one]
      exact hx
    · intro hv
      rw [mem_closedBallSub] at hv
      refine ⟨r * v, ?_, by rw [hμ_hom]; field_simp [hr_ne]⟩
      rw [hW_eq, mem_closedBallSub, norm_mul]
      exact (mul_le_mul_of_nonneg_left hv hr0.le).trans (by rw [mul_one])
  have hL_map : L.map μ.toAddMonoidHom = B1 := by
    ext v
    simp only [AddSubgroup.mem_map]
    have hpow : ‖r‖ ^ 4 = ‖r‖ * ‖π‖ ^ N1 := by
      have : ‖r‖ ^ 4 = ‖r‖ * ‖r‖ ^ 3 := by ring
      rw [this, hr_norm, ← pow_mul]
      congr 2
      dsimp only [N1]
      ring
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hL_eq, mem_closedBallSub] at hx
      rw [mem_closedBallSub, hμ_hom, norm_mul, norm_inv, inv_mul_le_iff₀ hr0, ← hpow]
      exact hx
    · intro hv
      rw [mem_closedBallSub] at hv
      refine ⟨r * v, ?_, by rw [hμ_hom]; field_simp [hr_ne]⟩
      rw [hL_eq, mem_closedBallSub, norm_mul, hpow]
      exact mul_le_mul_of_nonneg_left hv hr0.le
  have hpW_map : pW.map μ.toAddMonoidHom = Be := by
    ext v
    simp only [AddSubgroup.mem_map, pW, AddMonoidHom.coe_mulLeft]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [hW_eq, mem_closedBallSub] at hw
      have hpw : ‖(p : K) * w‖ = ‖π‖ ^ e * ‖w‖ := by
        rw [norm_mul, norm_p_K (p := p), ← hπ_pow]
      rw [mem_closedBallSub, hμ_hom, norm_mul, norm_inv, hpw, inv_mul_le_iff₀ hr0]
      calc ‖π‖ ^ e * ‖w‖ ≤ ‖π‖ ^ e * ‖r‖ := mul_le_mul_of_nonneg_left hw (pow_nonneg hπ0.le e)
        _ = ‖r‖ * ‖π‖ ^ e := mul_comm _ _
    · intro hv
      rw [mem_closedBallSub] at hv
      have hp_ne : (p : K) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
      refine ⟨r * v, ⟨(p : K)⁻¹ * (r * v), ?_, by field_simp [hp_ne]⟩,
        by rw [hμ_hom]; field_simp [hr_ne]⟩
      rw [hW_eq, mem_closedBallSub, norm_mul, norm_inv, norm_p_K, ← hπ_pow, norm_mul]
      rw [inv_mul_le_iff₀ (pow_pos hπ0 e)]
      calc ‖r‖ * ‖v‖ ≤ ‖r‖ * ‖π‖ ^ e := mul_le_mul_of_nonneg_left hv hr0.le
        _ = ‖π‖ ^ e * ‖r‖ := mul_comm _ _
  have hspan_map : ∀ x y w : K,
      (span3 x y w).map μ.toAddMonoidHom = span3Sub (p := p) (μ x) (μ y) (μ w) := by
    intro x y w
    ext v
    simp only [AddSubgroup.mem_map, hspan_eq, mem_span3Sub_iff]
    constructor
    · rintro ⟨_, ⟨a, b, c, rfl⟩, rfl⟩
      refine ⟨a, b, c, ?_⟩
      simp only [hμ_hom, hμ_app]
      ring
    · rintro ⟨a, b, c, rfl⟩
      refine ⟨emb K a * x + emb K b * y + emb K c * w, ⟨a, b, c, rfl⟩, ?_⟩
      simp only [hμ_hom, hμ_app]
      ring
  have hB1O : B1 ≤ O := by
    intro v hv
    rw [mem_closedBallSub] at hv ⊢
    exact hv.trans (real_pow_le_one hπ0.le hπ1.le N1)
  have hBeO : Be ≤ O := by
    intro v hv
    rw [mem_closedBallSub] at hv ⊢
    exact hv.trans (real_pow_le_one hπ0.le hπ1.le e)
  let Φ1 := piCoordEquiv he0 hπ0 hπ1 hπ_eq hπ_pow hres N1
  let Φe := piCoordEquiv he0 hπ0 hπ1 hπ_eq hπ_pow hres e
  let G1 := (j : Fin e) → ZMod (p ^ ceilExp e N1 j)
  let Ge := (j : Fin e) → ZMod (p ^ ceilExp e e j)
  have hC_relIndex : C.relIndex W = p ^ (3 * (e - 2) * t) := by
    rw [hC_eq, relIndex_map_equiv μ (L ⊔ span3 r (r ^ 2) (r ^ 3)) W, AddSubgroup.map_sup,
      hW_map, hL_map, hspan_map]
    have hμr : μ r = 1 := by rw [hμ_app]; field_simp [hr_ne]
    have hμr2 : μ (r ^ 2) = r := by rw [hμ_app]; field_simp [hr_ne]
    have hμr3 : μ (r ^ 3) = r ^ 2 := by rw [hμ_app]; field_simp [hr_ne]
    rw [hμr, hμr2, hμr3]
    have hSO : span3Sub (p := p) (1 : K) r (r ^ 2) ≤ O := by
      intro v hv
      rw [mem_span3Sub_iff] at hv
      rcases hv with ⟨a, b, c, rfl⟩
      rw [mem_closedBallSub]
      have h1 : ‖emb K a * 1‖ ≤ 1 := by simpa using norm_emb_le_one a
      have h2 : ‖emb K b * r‖ ≤ 1 := by
        rw [norm_mul]; exact (mul_le_mul (norm_emb_le_one b) hr1.le hr0.le zero_le_one).trans (by norm_num)
      have h3 : ‖emb K c * r ^ 2‖ ≤ 1 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_mul (norm_emb_le_one c) (real_pow_le_one hr0.le hr1.le 2)
          (pow_nonneg hr0.le 2) zero_le_one).trans (by norm_num)
      exact (norm_add_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le h1 h2)) h3)
    rw [relIndex_sup_eq_index_map O B1 _ hB1O hSO]
    let H1 : AddSubgroup G1 :=
      (((span3Sub (p := p) (1 : K) r (r ^ 2)).addSubgroupOf O).map
        (QuotientAddGroup.mk' (B1.addSubgroupOf O))).map Φ1.toAddMonoidHom
    rw [index_map_addEquiv Φ1]
    change H1.index = p ^ (3 * (e - 2) * t)
    let j0 : Fin e := ⟨0, by omega⟩
    let j1 : Fin e := ⟨1, by omega⟩
    let j2 : Fin e := ⟨2, by omega⟩
    have hd0 : ceilExp e N1 j0 = 3 * t + 1 := by
      dsimp only [N1, j0]; rw [ceilExp_three_t he3]; simp
    have hd1 : ceilExp e N1 j1 = 3 * t + 1 := by
      dsimp only [N1, j1]; rw [ceilExp_three_t he3]; simp
    have hd2 : ceilExp e N1 j2 = 3 * t + 1 := by
      dsimp only [N1, j2]; rw [ceilExp_three_t he3]; simp
    have hdge : ∀ j : {j : Fin e // 3 ≤ j.val}, ceilExp e N1 j.1 = 3 * t := fun j => by
      dsimp only [N1]
      rw [ceilExp_three_t he3]
      split_ifs with h
      · exact absurd h (not_lt_of_ge j.2)
      · rfl
    let Target := ZMod (p ^ t) × ZMod (p ^ (2 * t)) ×
      ((j : {j : Fin e // 3 ≤ j.val}) → ZMod (p ^ ceilExp e N1 j.1))
    let cast1 : ZMod (p ^ ceilExp e N1 j1) →+* ZMod (p ^ t) :=
      ZMod.castHom (pow_dvd_pow p (by rw [hd1]; omega)) (ZMod (p ^ t))
    let cast2 : ZMod (p ^ ceilExp e N1 j2) →+* ZMod (p ^ (2 * t)) :=
      ZMod.castHom (pow_dvd_pow p (by rw [hd2]; omega)) (ZMod (p ^ (2 * t)))
    let ψ : G1 →+ Target :=
      { toFun := fun v => (cast1 (v j1), cast2 (v j2), fun j => v j.1)
        map_zero' := Prod.ext (map_zero cast1) (Prod.ext (map_zero cast2) rfl)
        map_add' := fun v w => Prod.ext (map_add cast1 _ _) (Prod.ext (map_add cast2 _ _) rfl) }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨y1, y2, yrest⟩
      obtain ⟨x1, hx1⟩ := zmod_castHom_surj (pow_dvd_pow p (show t ≤ ceilExp e N1 j1 by rw [hd1]; omega))
        (pow_ne_zero _ hp_prime.ne_zero) y1
      obtain ⟨x2, hx2⟩ := zmod_castHom_surj (pow_dvd_pow p (show 2 * t ≤ ceilExp e N1 j2 by rw [hd2]; omega))
        (pow_ne_zero _ hp_prime.ne_zero) y2
      let v : G1 := fun j =>
        if h1 : j = j1 then h1 ▸ x1
        else if h2 : j = j2 then h2 ▸ x2
        else if h3 : 3 ≤ j.val then yrest ⟨j, h3⟩
        else 0
      refine ⟨v, ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, v, ↓reduceDIte]
        exact hx1
      · have h21 : j2 ≠ j1 := by simp [j1, j2, Fin.ext_iff]
        simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, v, h21, ↓reduceDIte]
        exact hx2
      · ext j
        have hj1 : j.1 ≠ j1 := by intro h; have := j.2; rw [h] at this; simp [j1] at this
        have hj2 : j.1 ≠ j2 := by intro h; have := j.2; rw [h] at this; simp [j2] at this
        simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, v, hj1, hj2, j.2, ↓reduceDIte]
    have hH1_ker : H1 = ψ.ker := by
      obtain ⟨uα, huα⟩ := hα
      ext v
      rw [AddMonoidHom.mem_ker]
      have hmemH1 : v ∈ H1 ↔ ∃ a b c : PadicInt p,
          v = fun j : Fin e =>
            if j = j0 then PadicInt.toZModPow (ceilExp e N1 j) a
            else if j = j1 then PadicInt.toZModPow (ceilExp e N1 j) (b * (p : PadicInt p) ^ t * α)
            else if j = j2 then PadicInt.toZModPow (ceilExp e N1 j) (c * (p : PadicInt p) ^ (2 * t) * α ^ 2)
            else 0 := by
        constructor
        · rintro ⟨_, ⟨⟨x, hxO⟩, hxS, rfl⟩, rfl⟩
          change x ∈ span3Sub (p := p) (1 : K) r (r ^ 2) at hxS
          rw [mem_span3Sub_iff] at hxS
          rcases hxS with ⟨a, b, c, rfl⟩
          refine ⟨a, b, c, ?_⟩
          let coeff : Fin e → PadicInt p := fun j =>
            if j = j0 then a
            else if j = j1 then b * (p : PadicInt p) ^ t * α
            else if j = j2 then c * (p : PadicInt p) ^ (2 * t) * α ^ 2
            else 0
          have hsum_eq : ∑ j : Fin e, emb K (coeff j) * π ^ j.val =
              emb K a * 1 + emb K b * r + emb K c * r ^ 2 := by
            have h01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
            have h02 : j0 ≠ j2 := by simp [j0, j2, Fin.ext_iff]
            have h12 : j1 ≠ j2 := by simp [j1, j2, Fin.ext_iff]
            have hsupp : ∀ j : Fin e, j ∉ ({j0, j1, j2} : Finset (Fin e)) →
                emb K (coeff j) * π ^ j.val = 0 := by
              intro j hj
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              simp [coeff, hj.1, hj.2.1, hj.2.2]
            rw [← Finset.sum_subset (Finset.subset_univ {j0, j1, j2}) (fun j _ hj => hsupp j hj)]
            rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
              Finset.sum_singleton]
            simp only [coeff, ↓reduceIte, h01.symm, h02.symm, h12.symm, j0, j1, j2,
              pow_zero, pow_one, map_mul, map_pow, map_natCast, r, emb_apply, embed]
            ring
          have hmem_sum : (∑ j : Fin e, emb K (coeff j) * π ^ j.val) ∈ O := by
            rwa [hsum_eq]
          have hqeq : (⟨emb K a * 1 + emb K b * r + emb K c * r ^ 2, hxO⟩ : O) =
              ⟨∑ j : Fin e, emb K (coeff j) * π ^ j.val, hmem_sum⟩ := by
            ext; exact hsum_eq.symm
          change Φ1 (QuotientAddGroup.mk ⟨emb K a * 1 + emb K b * r + emb K c * r ^ 2, hxO⟩) = _
          rw [hqeq, piCoordEquiv_apply_sum he0 hπ0 hπ1 hπ_eq hπ_pow hres N1 coeff hmem_sum]
          ext j
          dsimp only [coeff]
          split_ifs <;> simp
        · rintro ⟨a, b, c, rfl⟩
          let coeff : Fin e → PadicInt p := fun j =>
            if j = j0 then a
            else if j = j1 then b * (p : PadicInt p) ^ t * α
            else if j = j2 then c * (p : PadicInt p) ^ (2 * t) * α ^ 2
            else 0
          have hsum_eq : ∑ j : Fin e, emb K (coeff j) * π ^ j.val =
              emb K a * 1 + emb K b * r + emb K c * r ^ 2 := by
            have h01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
            have h02 : j0 ≠ j2 := by simp [j0, j2, Fin.ext_iff]
            have h12 : j1 ≠ j2 := by simp [j1, j2, Fin.ext_iff]
            have hsupp : ∀ j : Fin e, j ∉ ({j0, j1, j2} : Finset (Fin e)) →
                emb K (coeff j) * π ^ j.val = 0 := by
              intro j hj
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              simp [coeff, hj.1, hj.2.1, hj.2.2]
            rw [← Finset.sum_subset (Finset.subset_univ {j0, j1, j2}) (fun j _ hj => hsupp j hj)]
            rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
              Finset.sum_singleton]
            simp only [coeff, ↓reduceIte, h01.symm, h02.symm, h12.symm, j0, j1, j2,
              pow_zero, pow_one, map_mul, map_pow, map_natCast, r, emb_apply, embed]
            ring
          have hxS : emb K a * 1 + emb K b * r + emb K c * r ^ 2 ∈
              span3Sub (p := p) (1 : K) r (r ^ 2) :=
            (mem_span3Sub_iff).mpr ⟨a, b, c, rfl⟩
          have hxO : emb K a * 1 + emb K b * r + emb K c * r ^ 2 ∈ O := hSO hxS
          refine ⟨QuotientAddGroup.mk ⟨emb K a * 1 + emb K b * r + emb K c * r ^ 2, hxO⟩,
            ⟨⟨_, hxO⟩, hxS, rfl⟩, ?_⟩
          have hmem_sum : (∑ j : Fin e, emb K (coeff j) * π ^ j.val) ∈ O := by rwa [hsum_eq]
          have hqeq : (⟨emb K a * 1 + emb K b * r + emb K c * r ^ 2, hxO⟩ : O) =
              ⟨∑ j : Fin e, emb K (coeff j) * π ^ j.val, hmem_sum⟩ := by
            ext; exact hsum_eq.symm
          change Φ1 (QuotientAddGroup.mk ⟨emb K a * 1 + emb K b * r + emb K c * r ^ 2, hxO⟩) = _
          rw [hqeq, piCoordEquiv_apply_sum he0 hπ0 hπ1 hπ_eq hπ_pow hres N1 coeff hmem_sum]
          ext j
          dsimp only [coeff]
          split_ifs <;> simp
      rw [hmemH1]
      constructor
      · rintro ⟨a, b, c, rfl⟩
        have h10 : j1 ≠ j0 := by simp [j0, j1, Fin.ext_iff]
        have h20 : j2 ≠ j0 := by simp [j0, j2, Fin.ext_iff]
        have h21 : j2 ≠ j1 := by simp [j1, j2, Fin.ext_iff]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change cast1 (if j1 = j0 then _ else if j1 = j1 then _ else _) = 0
          simp only [h10, ↓reduceIte, map_mul, map_pow, map_natCast]
          rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, zero_mul]
        · change cast2 (if j2 = j0 then _ else if j2 = j1 then _ else if j2 = j2 then _ else _) = 0
          simp only [h20, h21, ↓reduceIte, map_mul, map_pow, map_natCast]
          rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, zero_mul]
        · ext j
          have hj0 : j.1 ≠ j0 := by intro h; have := j.2; rw [h] at this; simp [j0] at this
          have hj1 : j.1 ≠ j1 := by intro h; have := j.2; rw [h] at this; simp [j1] at this
          have hj2 : j.1 ≠ j2 := by intro h; have := j.2; rw [h] at this; simp [j2] at this
          simp [ψ, hj0, hj1, hj2]
      · intro hker
        have hc1 : cast1 (v j1) = 0 := congrArg Prod.fst hker
        have hc2 : cast2 (v j2) = 0 := congrArg (fun x => x.2.1) hker
        have hcrest : ∀ j : {j : Fin e // 3 ≤ j.val}, v j.1 = 0 := fun j =>
          congrFun (congrArg (fun x => x.2.2) hker) j
        rw [zmod_castHom_ker_pow (by rw [hd1]; omega)] at hc1
        rw [zmod_castHom_ker_pow (by rw [hd2]; omega)] at hc2
        obtain ⟨y1, hy1⟩ := hc1
        obtain ⟨y2, hy2⟩ := hc2
        obtain ⟨a, ha⟩ := toZModPow_surj (p := p) (ceilExp e N1 j0) (v j0)
        obtain ⟨b0, hb0⟩ := toZModPow_surj (p := p) (ceilExp e N1 j1) y1
        obtain ⟨c0, hc0⟩ := toZModPow_surj (p := p) (ceilExp e N1 j2) y2
        refine ⟨a, b0 * uα.inv, c0 * uα.inv ^ 2, ?_⟩
        ext j
        split_ifs with hj0 hj1 hj2
        · subst hj0; exact ha.symm
        · subst hj1
          rw [hy1, ← hb0]
          have hmul : b0 * uα.inv * (p : PadicInt p) ^ t * α =
              (p : PadicInt p) ^ t * b0 := by
            rw [← huα]
            calc b0 * uα.inv * (p : PadicInt p) ^ t * (uα : PadicInt p)
                = (p : PadicInt p) ^ t * b0 * (uα.inv * (uα : PadicInt p)) := by ring
              _ = (p : PadicInt p) ^ t * b0 * 1 := by rw [uα.inv_val]
              _ = (p : PadicInt p) ^ t * b0 := mul_one _
          rw [hmul, map_mul, map_pow, map_natCast]
        · subst hj2
          rw [hy2, ← hc0]
          have hmul : c0 * uα.inv ^ 2 * (p : PadicInt p) ^ (2 * t) * α ^ 2 =
              (p : PadicInt p) ^ (2 * t) * c0 := by
            rw [← huα]
            calc c0 * uα.inv ^ 2 * (p : PadicInt p) ^ (2 * t) * (uα : PadicInt p) ^ 2
                = (p : PadicInt p) ^ (2 * t) * c0 * ((uα.inv * (uα : PadicInt p)) ^ 2) := by ring
              _ = (p : PadicInt p) ^ (2 * t) * c0 * 1 ^ 2 := by rw [uα.inv_val]
              _ = (p : PadicInt p) ^ (2 * t) * c0 := by ring
          rw [hmul, map_mul, map_pow, map_natCast]
        · have hj3 : 3 ≤ j.val := by
            have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            have : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
            have : j.val ≠ 2 := fun h => hj2 (Fin.ext h)
            omega
          exact hcrest ⟨j, hj3⟩
    rw [hH1_ker, AddSubgroup.index]
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv]
    dsimp only [Target]
    have : NeZero (p ^ t) := ⟨pow_ne_zero t hp_prime.ne_zero⟩
    have : NeZero (p ^ (2 * t)) := ⟨pow_ne_zero (2 * t) hp_prime.ne_zero⟩
    have : ∀ j : {j : Fin e // 3 ≤ j.val}, NeZero (p ^ ceilExp e N1 j.1) := fun j =>
      ⟨pow_ne_zero _ hp_prime.ne_zero⟩
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_pi]
    simp only [Nat.card_zmod]
    have hprod_rest : ∏ j : {j : Fin e // 3 ≤ j.val}, p ^ ceilExp e N1 j.1 = p ^ (3 * (e - 3) * t) := by
      have hconst : ∀ j : {j : Fin e // 3 ≤ j.val}, p ^ ceilExp e N1 j.1 = p ^ (3 * t) := fun j => by
        rw [hdge j]
      simp_rw [hconst]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype]
      have hcard_sub : (Finset.univ.filter (fun j : Fin e => 3 ≤ j.val)).card = e - 3 := by
        let s1 := Finset.univ.filter (fun j : Fin e => j.val < 3)
        let s2 := Finset.univ.filter (fun j : Fin e => 3 ≤ j.val)
        have hdisj : Disjoint s1 s2 := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          omega
        have hunion : s1 ∪ s2 = Finset.univ := by
          ext j
          simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        have hcomp : s1.card + s2.card = e := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        have hlt3 : s1.card = 3 := by
          have hfilt : s1 = {j0, j1, j2} := by
            ext j
            simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, j0, j1, j2, Fin.ext_iff]
            omega
          rw [hfilt]
          norm_num [j0, j1, j2, Fin.ext_iff]
        change s2.card = e - 3
        omega
      rw [hcard_sub, ← pow_mul]
      congr 1
      ring
    rw [hprod_rest, ← pow_add, ← pow_add]
    congr 1
    have h1 : t + (2 * t + 3 * (e - 3) * t) = 3 * (e - 3 + 1) * t := by ring
    rw [h1, show e - 3 + 1 = e - 2 by omega]
  refine ⟨hC_eq, hCW, hC_relIndex, ?_⟩
  intro x y w hxW hyW hwW
  have hS_W : span3 x y w ≤ W := by
    intro v hv
    rw [hspan_eq, mem_span3Sub_iff] at hv
    rcases hv with ⟨a, b, c, rfl⟩
    exact add_mem (add_mem (closedBallSub_emb_mul hr0 a hxW) (closedBallSub_emb_mul hr0 b hyW))
      (closedBallSub_emb_mul hr0 c hwW)
  have hS_O : span3Sub (p := p) (μ x) (μ y) (μ w) ≤ O := by
    rw [← hspan_map, ← hW_map]
    exact AddSubgroup.map_mono hS_W
  have hμxO : μ x ∈ O := by rw [← hW_map]; exact ⟨x, hxW, rfl⟩
  have hμyO : μ y ∈ O := by rw [← hW_map]; exact ⟨y, hyW, rfl⟩
  have hμwO : μ w ∈ O := by rw [← hW_map]; exact ⟨w, hwW, rfl⟩
  constructor
  · rw [relIndex_map_equiv μ (L ⊔ span3 x y w) W, AddSubgroup.map_sup, hW_map, hL_map, hspan_map,
      relIndex_sup_eq_index_map O B1 _ hB1O hS_O, index_map_addEquiv Φ1]
    let q1 : O →+ G1 := Φ1.toAddMonoidHom.comp (QuotientAddGroup.mk' (B1.addSubgroupOf O))
    let H : AddSubgroup G1 := ((span3Sub (p := p) (μ x) (μ y) (μ w)).addSubgroupOf O).map q1
    have hHeq : (((span3Sub (p := p) (μ x) (μ y) (μ w)).addSubgroupOf O).map
        (QuotientAddGroup.mk' (B1.addSubgroupOf O))).map Φ1.toAddMonoidHom = H := by
      rw [AddSubgroup.map_map]
    rw [hHeq]
    change p ^ (3 * (e - 3) * t) ≤ H.index
    have hcardG : Nat.card G1 = p ^ (3 * e * t + 3) := by
      dsimp only [G1]
      rw [card_pi_zmod_pow, sum_ceilExp_three_t he3]
    have hmul : H.index * Nat.card H = p ^ (3 * e * t + 3) := by
      rw [← hcardG]
      exact AddSubgroup.index_mul_card H
    have hH_le : Nat.card H ≤ p ^ (3 * (3 * t + 1)) := by
      refine span3_image_card_le_of_ball (3 * t + 1) q1 ?_ (μ x) (μ y) (μ w) hμxO hμyO hμwO
      intro a v hv ha0
      have ha_norm : ‖a‖ ≤ ((p : ℝ)⁻¹) ^ (3 * t + 1) := by
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
          zpow_neg, zpow_natCast, ← inv_pow] at ha0
        exact ha0
      have hmemB1 : emb K a * v ∈ B1 := by
        rw [mem_closedBallSub] at hv ⊢
        rw [norm_mul, norm_emb_eq]
        calc ‖a‖ * ‖v‖ ≤ ((p : ℝ)⁻¹) ^ (3 * t + 1) * 1 :=
              mul_le_mul ha_norm hv (norm_nonneg v) (pow_nonneg hp_inv_pos.le _)
          _ = ‖π‖ ^ (e * (3 * t + 1)) := by rw [mul_one, ← hπ_pow, ← pow_mul]
          _ ≤ ‖π‖ ^ N1 := real_pow_anti hπ0.le hπ1.le (by
              have : e * (3 * t + 1) = 3 * e * t + e := by ring
              dsimp only [N1]; omega)
      dsimp only [q1]
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, QuotientAddGroup.mk'_apply]
      have hq0 : (QuotientAddGroup.mk ⟨emb K a * v, closedBallSub_emb_mul zero_lt_one a hv⟩ :
          O ⧸ B1.addSubgroupOf O) = 0 :=
        (qmk_eq_zero_iff (B1.addSubgroupOf O) _).mpr hmemB1
      rw [hq0, map_zero]
    have hpow_eq : p ^ (3 * e * t + 3) = p ^ (3 * (e - 3) * t) * p ^ (3 * (3 * t + 1)) := by
      rw [← pow_add]
      congr 1
      have h1 : 3 * (e - 3) * t + 3 * (3 * t + 1) = 3 * (e - 3 + 3) * t + 3 := by ring
      rw [h1, Nat.sub_add_cancel he3]
    have hpos : 0 < p ^ (3 * (3 * t + 1)) := pow_pos hp_prime.pos _
    have hineq : p ^ (3 * (e - 3) * t) * p ^ (3 * (3 * t + 1)) ≤ H.index * p ^ (3 * (3 * t + 1)) := by
      calc p ^ (3 * (e - 3) * t) * p ^ (3 * (3 * t + 1))
          = p ^ (3 * e * t + 3) := hpow_eq.symm
        _ = H.index * Nat.card H := hmul.symm
        _ ≤ H.index * p ^ (3 * (3 * t + 1)) := Nat.mul_le_mul_left H.index hH_le
    exact Nat.le_of_mul_le_mul_right hineq hpos
  · intro _ht
    rw [relIndex_map_equiv μ (pW ⊔ span3 x y w) W, AddSubgroup.map_sup, hW_map, hpW_map, hspan_map,
      relIndex_sup_eq_index_map O Be _ hBeO hS_O, index_map_addEquiv Φe]
    let qe : O →+ Ge := Φe.toAddMonoidHom.comp (QuotientAddGroup.mk' (Be.addSubgroupOf O))
    let He : AddSubgroup Ge := ((span3Sub (p := p) (μ x) (μ y) (μ w)).addSubgroupOf O).map qe
    have hHeeq : (((span3Sub (p := p) (μ x) (μ y) (μ w)).addSubgroupOf O).map
        (QuotientAddGroup.mk' (Be.addSubgroupOf O))).map Φe.toAddMonoidHom = He := by
      rw [AddSubgroup.map_map]
    rw [hHeeq]
    change p ^ (e - 3) ≤ He.index
    have hcardG : Nat.card Ge = p ^ e := by
      dsimp only [Ge]
      rw [card_pi_zmod_pow, sum_ceilExp_e he0]
    have hmul : He.index * Nat.card He = p ^ e := by
      rw [← hcardG]
      exact AddSubgroup.index_mul_card He
    have hHe_le : Nat.card He ≤ p ^ (3 * 1) := by
      refine span3_image_card_le_of_ball 1 qe ?_ (μ x) (μ y) (μ w) hμxO hμyO hμwO
      intro a v hv ha0
      have ha_norm : ‖a‖ ≤ ((p : ℝ)⁻¹) ^ 1 := by
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
          zpow_neg, zpow_natCast, ← inv_pow] at ha0
        exact ha0
      have hmemBe : emb K a * v ∈ Be := by
        rw [mem_closedBallSub] at hv ⊢
        rw [norm_mul, norm_emb_eq]
        calc ‖a‖ * ‖v‖ ≤ ((p : ℝ)⁻¹) ^ 1 * 1 :=
              mul_le_mul ha_norm hv (norm_nonneg v) (pow_nonneg hp_inv_pos.le _)
          _ = ‖π‖ ^ e := by rw [pow_one, mul_one, ← hπ_pow]
      dsimp only [qe]
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, QuotientAddGroup.mk'_apply]
      have hq0 : (QuotientAddGroup.mk ⟨emb K a * v, closedBallSub_emb_mul zero_lt_one a hv⟩ :
          O ⧸ Be.addSubgroupOf O) = 0 :=
        (qmk_eq_zero_iff (Be.addSubgroupOf O) _).mpr hmemBe
      rw [hq0, map_zero]
    have hpow_eq : p ^ e = p ^ (e - 3) * p ^ (3 * 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hpos : 0 < p ^ (3 * 1) := pow_pos hp_prime.pos _
    have hineq : p ^ (e - 3) * p ^ (3 * 1) ≤ He.index * p ^ (3 * 1) := by
      calc p ^ (e - 3) * p ^ (3 * 1)
          = p ^ e := hpow_eq.symm
        _ = He.index * Nat.card He := hmul.symm
        _ ≤ He.index * p ^ (3 * 1) := Nat.mul_le_mul_left He.index hHe_le
    exact Nat.le_of_mul_le_mul_right hineq hpos
