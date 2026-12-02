import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic

namespace Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit_aux

/-! ### 1. Ultrametric norm and p-adic embedding helpers -/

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

lemma continuous_algMap_padic {p : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] :
    Continuous (algebraMap (Padic p) K) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε, hε, fun b hb => ?_⟩
  rw [dist_eq_norm, ← map_sub, norm_algMap_eq, ← dist_eq_norm]
  exact hb

noncomputable def embHom {p : ℕ} [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [NormedAlgebra (Padic p) K] : PadicInt p →+* K where
  toFun a := algebraMap (Padic p) K (a : Padic p)
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp

lemma norm_embHom {p : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] (a : PadicInt p) :
    ‖embHom K a‖ = ‖a‖ := by
  change ‖algebraMap (Padic p) K (a : Padic p)‖ = ‖a‖
  rw [norm_algMap_eq, PadicInt.norm_coe]

lemma continuous_embHom {p : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] :
    Continuous (embHom (p := p) K) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε, hε, fun b hb => ?_⟩
  rw [dist_eq_norm, ← map_sub, norm_embHom, ← dist_eq_norm]
  exact hb

lemma embHom_tsum {p : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] [CompleteSpace K]
    {f : ℕ → PadicInt p} {g : ℕ → ℝ} (hg : Summable g) (hfg : ∀ n, ‖f n‖ ≤ g n) :
    embHom K (∑' n : ℕ, f n) = ∑' n : ℕ, embHom K (f n) := by
  have hf : Summable f := Summable.of_norm_bounded hg hfg
  have hfe : Summable (fun n => embHom K (f n)) :=
    Summable.of_norm_bounded hg (fun n => by rw [norm_embHom]; exact hfg n)
  have ht1 := ((continuous_embHom (p := p) (K := K)).tendsto (∑' n, f n)).comp hf.tendsto_sum_tsum_nat
  have ht1' : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, embHom K (f n))
      Filter.atTop (nhds (embHom K (∑' n, f n))) :=
    ht1.congr (fun N => by simp [map_sum])
  exact tendsto_nhds_unique ht1' hfe.tendsto_sum_tsum_nat

lemma norm_p_K {p : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] :
    ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  have h : (p : K) = algebraMap (Padic p) K (p : Padic p) := by simp
  rw [h, norm_algMap_eq, Padic.norm_p]

lemma norm_natCast_padic {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    ‖(n : Padic p)‖ = ((p : ℝ)⁻¹) ^ multiplicity p n := by
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn),
    Padic.valuation_natCast, zpow_neg, zpow_natCast, inv_pow]

lemma norm_natCast_K {p : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] {n : ℕ} (hn : n ≠ 0) :
    ‖(n : K)‖ = ((p : ℝ)⁻¹) ^ multiplicity p n := by
  have h : (n : K) = algebraMap (Padic p) K (n : Padic p) := by simp
  rw [h, norm_algMap_eq, norm_natCast_padic hn]

lemma isUnit_natCast_padicInt {p : ℕ} [Fact p.Prime] {n : ℕ} (hn0 : 0 < n) (hnp : n < p) :
    IsUnit (n : PadicInt p) := by
  rw [PadicInt.isUnit_iff]
  have hcoe : ‖(n : PadicInt p)‖ = ‖(n : Padic p)‖ := by rw [← PadicInt.norm_coe]; rfl
  rw [hcoe, norm_natCast_padic hn0.ne']
  have hndvd : ¬ p ∣ n := Nat.not_dvd_of_pos_of_lt hn0 hnp
  have hm : multiplicity p n = 0 := by
    by_contra h0
    exact hndvd ((dvd_pow_self p h0).trans (pow_multiplicity_dvd p n))
  rw [hm, pow_zero]

lemma isUnit_of_norm_sub_lt_one {p : ℕ} [Fact p.Prime] {a b : PadicInt p}
    (ha : IsUnit a) (hsub : ‖b - a‖ < 1) : IsUnit b := by
  rw [PadicInt.isUnit_iff] at ha ⊢
  have hba : b = a + (b - a) := by ring
  rw [hba]
  have hlt : ‖b - a‖ < ‖a‖ := by rw [ha]; exact hsub
  rw [norm_add_eq_left hlt, ha]

lemma isUnit_z_sq_add_one {p : ℕ} [Fact p.Prime] (hp7 : 7 < p)
    {z : PadicInt p} (hz : IsPrimitiveRoot z 7) :
    IsUnit (z ^ 2 + 1) := by
  by_contra hnu
  have hlt : ‖z ^ 2 + 1‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _)
    (fun h => hnu (PadicInt.isUnit_iff.mpr h))
  have hle : ‖z ^ 2 + 1‖ ≤ ((p : ℝ)⁻¹) ^ 1 := by
    by_cases h0 : z ^ 2 + 1 = 0
    · simp [h0]
    · rw [PadicInt.norm_eq_zpow_neg_valuation h0, zpow_neg, zpow_natCast, ← inv_pow, pow_one]
      have hv : 1 ≤ (z ^ 2 + 1).valuation := by
        by_contra hv0
        have hvz : (z ^ 2 + 1).valuation = 0 := by omega
        rw [PadicInt.norm_eq_zpow_neg_valuation h0, hvz, Nat.cast_zero, neg_zero, zpow_zero] at hlt
        exact lt_irrefl 1 hlt
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      have hinv1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
      simpa using pow_le_pow_of_le_one (inv_nonneg.mpr hp_pos.le) hinv1 hv
  have hmem : z ^ 2 + 1 ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast, ← inv_pow]
    exact hle
  have h0 : PadicInt.toZModPow (p := p) 1 (z ^ 2 + 1) = 0 := hmem
  let ζ : ZMod (p ^ 1) := PadicInt.toZModPow (p := p) 1 z
  have hζ2 : ζ ^ 2 = -1 := by
    have h1 : ζ ^ 2 + 1 = 0 := by simpa [ζ, map_add, map_pow, map_one] using h0
    exact eq_neg_of_add_eq_zero_left h1
  have hζ4 : ζ ^ 4 = 1 := by
    calc ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hζ2]
      _ = 1 := by ring
  have hζ7 : ζ ^ 7 = 1 := by
    have : PadicInt.toZModPow (p := p) 1 (z ^ 7) = 1 := by rw [hz.pow_eq_one, map_one]
    simpa [ζ, map_pow] using this
  have hζ1 : ζ = 1 := by
    calc ζ = ζ ^ 7 * ζ := by rw [hζ7, one_mul]
      _ = (ζ ^ 4) ^ 2 := by ring
      _ = 1 := by rw [hζ4, one_pow]
  have h2zero : (2 : ZMod (p ^ 1)) = 0 := by
    have h1 : ζ ^ 2 + 1 = 0 := by simpa [ζ, map_add, map_pow, map_one] using h0
    rw [hζ1] at h1
    norm_num at h1
    exact h1
  have hdvd : p ^ 1 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ 1)).mp (by simpa using h2zero)
  rw [pow_one] at hdvd
  have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

lemma tendsto_finset_sum_aux {ι K : Type*} [NormedAddCommGroup K]
    (s : Finset ι) {f : ι → ℕ → K} {l : ι → K}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ### 2. Valuation bounds for log series -/

lemma multiplicity_le_pred {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (hn : 0 < n) :
    multiplicity p n ≤ n - 1 := by
  have hdvd : p ^ multiplicity p n ∣ n := pow_multiplicity_dvd p n
  have hle : p ^ multiplicity p n ≤ n := Nat.le_of_dvd hn hdvd
  have hpow : ∀ v : ℕ, v + 1 ≤ p ^ v := by
    intro v
    induction v with
    | zero => simp
    | succ v ih =>
      rw [pow_succ]
      nlinarith
  have h1 := hpow (multiplicity p n)
  omega

lemma multiplicity_lt_of_ge_three {p : ℕ} (hp : 3 ≤ p) (k : ℕ) (hk : 1 ≤ k) :
    multiplicity p (k + 1) + 1 ≤ k := by
  have hdvd : p ^ multiplicity p (k + 1) ∣ k + 1 := pow_multiplicity_dvd p (k + 1)
  have hle : p ^ multiplicity p (k + 1) ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hdvd
  have hpow : ∀ v : ℕ, 1 ≤ v → v + 2 ≤ p ^ v := by
    intro v hv
    induction v with
    | zero => omega
    | succ v ih =>
      rcases eq_or_ne v 0 with rfl | hv0
      · simp; omega
      · have ihv := ih (Nat.pos_of_ne_zero hv0)
        rw [pow_succ]
        nlinarith
  by_cases h0 : multiplicity p (k + 1) = 0
  · omega
  · have h1 := hpow (multiplicity p (k + 1)) (Nat.pos_of_ne_zero h0)
    omega

lemma tail_val_bound7 {p t m q : ℕ} (hp : 7 < p) (hm : m < 7) (hq : 1 ≤ q) :
    multiplicity p (m + q * 7 + 1) + 2 ≤ q * (7 + t * 7 + 1) := by
  have hp3 : 3 ≤ p := by omega
  have hn_pos : 0 < m + q * 7 + 1 := by omega
  have hle_top : m + q * 7 + 1 < (q + 1) * p := by
    have h2 : m + q * 7 + 1 ≤ (q + 1) * 7 := by nlinarith
    have h3 : (q + 1) * 7 < (q + 1) * p := Nat.mul_lt_mul_of_pos_left hp (by omega)
    omega
  have hpow_gt : ∀ k : ℕ, 1 ≤ k → (k + 1) * p ≤ p ^ (3 * k - 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · have : 3 * 1 - 1 = 2 := rfl
        rw [this, sq]
        nlinarith
      · have ihk := ih (Nat.pos_of_ne_zero hk0)
        have hexp : 3 * (k + 1) - 1 = (3 * k - 1) + 3 := by omega
        rw [hexp, pow_add]
        have hp3_ge : 27 ≤ p ^ 3 := by
          calc 27 = 3 ^ 3 := by norm_num
            _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
        calc (k + 1 + 1) * p ≤ (k + 1) * p * 27 := by nlinarith
          _ ≤ p ^ (3 * k - 1) * p ^ 3 := Nat.mul_le_mul ihk hp3_ge
  have hlt_pow : m + q * 7 + 1 < p ^ (3 * q - 1) := lt_of_lt_of_le hle_top (hpow_gt q hq)
  have hdvd : p ^ multiplicity p (m + q * 7 + 1) ∣ m + q * 7 + 1 :=
    pow_multiplicity_dvd p (m + q * 7 + 1)
  have hle_n : p ^ multiplicity p (m + q * 7 + 1) ≤ m + q * 7 + 1 := Nat.le_of_dvd hn_pos hdvd
  have hv_lt : multiplicity p (m + q * 7 + 1) < 3 * q - 1 :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).mp (lt_of_le_of_lt hle_n hlt_pow)
  have h3q : 3 * q ≤ q * (7 + t * 7 + 1) := by
    calc 3 * q = q * 3 := by ring
      _ ≤ q * (7 + t * 7 + 1) := Nat.mul_le_mul_left q (by omega)
  omega

lemma tail_val_growth7 {p t m q : ℕ} (hp : 7 < p) (hm : m < 7) (hq : 1 ≤ q) :
    multiplicity p (m + q * 7 + 1) + q ≤ q * (7 + t * 7 + 1) := by
  have hp3 : 3 ≤ p := by omega
  have hn_pos : 0 < m + q * 7 + 1 := by omega
  have hle_top : m + q * 7 + 1 < (q + 1) * p := by
    have h2 : m + q * 7 + 1 ≤ (q + 1) * 7 := by nlinarith
    have h3 : (q + 1) * 7 < (q + 1) * p := Nat.mul_lt_mul_of_pos_left hp (by omega)
    omega
  have hpow_gt : ∀ k : ℕ, 1 ≤ k → (k + 1) * p ≤ p ^ (2 * k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [zero_add, mul_one, sq]
        nlinarith
      · have ihk := ih (Nat.pos_of_ne_zero hk0)
        have hexp : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [hexp, pow_add]
        have hp2_ge : 9 ≤ p ^ 2 := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
        calc (k + 1 + 1) * p ≤ (k + 1) * p * 9 := by nlinarith
          _ ≤ p ^ (2 * k) * p ^ 2 := Nat.mul_le_mul ihk hp2_ge
  have hlt_pow : m + q * 7 + 1 < p ^ (2 * q) := lt_of_lt_of_le hle_top (hpow_gt q hq)
  have hdvd : p ^ multiplicity p (m + q * 7 + 1) ∣ m + q * 7 + 1 :=
    pow_multiplicity_dvd p (m + q * 7 + 1)
  have hle_n : p ^ multiplicity p (m + q * 7 + 1) ≤ m + q * 7 + 1 := Nat.le_of_dvd hn_pos hdvd
  have hv_lt : multiplicity p (m + q * 7 + 1) < 2 * q :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).mp (lt_of_le_of_lt hle_n hlt_pow)
  have h3q : 3 * q ≤ q * (7 + t * 7 + 1) := by
    calc 3 * q = q * 3 := by ring
      _ ≤ q * (7 + t * 7 + 1) := Nat.mul_le_mul_left q (by omega)
  omega

/-! ### 3. Integral basis `O_K ≃+ (Fin 7 → PadicInt p)` and index helpers -/

def closedBallSub {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    (ρ : ℝ) (hρ : 0 < ρ) : AddSubgroup K :=
  (IsUltrametricDist.closedBall_openAddSubgroup K hρ).toAddSubgroup

lemma mem_closedBallSub {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {ρ : ℝ} (hρ : 0 < ρ) {x : K} : x ∈ closedBallSub ρ hρ ↔ ‖x‖ ≤ ρ := by
  change x ∈ Metric.closedBall (0 : K) ρ ↔ ‖x‖ ≤ ρ
  simp [Metric.mem_closedBall, dist_zero_right]

lemma padicInt_norm_eq_pow_pi {p e : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    {π : K} (hπ_pow : ‖π‖ ^ e = (p : ℝ)⁻¹) {a : PadicInt p} (ha : a ≠ 0) :
    ‖a‖ = ‖π‖ ^ (e * a.valuation) := by
  rw [PadicInt.norm_eq_zpow_neg_valuation ha, zpow_neg, zpow_natCast, ← inv_pow,
    ← hπ_pow, ← pow_mul]

lemma strict_norm_orthogonality {p e : ℕ} [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {π : K} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1) (hπ_pow : ‖π‖ ^ e = (p : ℝ)⁻¹)
    (a : Fin e → PadicInt p) :
    ∀ j : Fin e, ‖a j‖ * ‖π‖ ^ j.val ≤ ‖∑ i : Fin e, embHom K (a i) * π ^ i.val‖ := by
  classical
  have hterm : ∀ i : Fin e, ‖embHom K (a i) * π ^ i.val‖ = ‖a i‖ * ‖π‖ ^ i.val := fun i => by
    rw [norm_mul, norm_embHom, norm_pow]
  by_cases hall : ∀ i : Fin e, a i = 0
  · intro j
    simp [hall j, norm_nonneg]
  · push Not at hall
    let S : Finset (Fin e) := Finset.univ.filter (fun i => a i ≠ 0)
    have hSne : S.Nonempty := by
      rcases hall with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨j₀, hj₀S, hj₀_max⟩ :=
      Finset.exists_max_image S (fun i => ‖a i‖ * ‖π‖ ^ i.val) hSne
    have hj₀_ne : a j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
    have hj₀_pos : 0 < ‖a j₀‖ * ‖π‖ ^ j₀.val :=
      mul_pos (norm_pos_iff.mpr hj₀_ne) (pow_pos hπ0 _)
    have hstrict : ∀ i : Fin e, i ≠ j₀ →
        ‖embHom K (a i) * π ^ i.val‖ < ‖embHom K (a j₀) * π ^ j₀.val‖ := by
      intro i hi
      rw [hterm i, hterm j₀]
      by_cases hai : a i = 0
      · simp [hai, hj₀_pos]
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
        have hle := hj₀_max i hiS
        apply lt_of_le_of_ne hle
        intro heq
        rw [padicInt_norm_eq_pow_pi hπ_pow hai, padicInt_norm_eq_pow_pi hπ_pow hj₀_ne,
          ← pow_add, ← pow_add] at heq
        have hexp : e * (a i).valuation + i.val = e * (a j₀).valuation + j₀.val := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (pow_lt_pow_right_of_lt_one₀ hπ0 hπ1 hlt).ne' heq
          · exact (pow_lt_pow_right_of_lt_one₀ hπ0 hπ1 hgt).ne heq
        have hmod : i.val % e = j₀.val % e := by
          have h1 := congrArg (· % e) hexp
          simp at h1
          exact h1
        rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j₀.isLt] at hmod
        exact hi (Fin.ext hmod)
    have hrest : ‖∑ i ∈ Finset.univ.erase j₀, embHom K (a i) * π ^ i.val‖ <
        ‖embHom K (a j₀) * π ^ j₀.val‖ := by
      let T := Finset.univ.erase j₀
      by_cases hT : T.Nonempty
      · obtain ⟨k, hkT, hkmax⟩ :=
          Finset.exists_max_image T (fun i => ‖embHom K (a i) * π ^ i.val‖) hT
        have hsum_le : ‖∑ i ∈ T, embHom K (a i) * π ^ i.val‖ ≤
            ‖embHom K (a k) * π ^ k.val‖ :=
          norm_finset_sum_le T _ _ (norm_nonneg _) (fun i hi => hkmax i hi)
        exact lt_of_le_of_lt hsum_le (hstrict k (Finset.ne_of_mem_erase hkT))
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        change ‖∑ i ∈ T, embHom K (a i) * π ^ i.val‖ < _
        rw [hT, Finset.sum_empty, norm_zero, hterm j₀]
        exact hj₀_pos
    have hsplit : ∑ i : Fin e, embHom K (a i) * π ^ i.val =
        (embHom K (a j₀) * π ^ j₀.val) +
          ∑ i ∈ Finset.univ.erase j₀, embHom K (a i) * π ^ i.val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hsum_eq : ‖∑ i : Fin e, embHom K (a i) * π ^ i.val‖ = ‖a j₀‖ * ‖π‖ ^ j₀.val := by
      rw [hsplit, norm_add_eq_left hrest, hterm j₀]
    intro j
    rw [hsum_eq]
    by_cases haj : a j = 0
    · simp [haj, hj₀_pos.le]
    · exact hj₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj⟩)

lemma exists_approx_fin {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {π : K} {η : PadicInt p} (hπ_eq : π ^ e = (p : K) * embHom K η)
    (hπ0 : 0 < ‖π‖)
    (hres : ∀ x : K, ‖x‖ ≤ 1 → ∃ a : PadicInt p, ‖x - embHom K a‖ ≤ ‖π‖) :
    ∀ N : ℕ, ∀ x : K, ‖x‖ ≤ 1 →
      ∃ a : Fin e → PadicInt p, ‖x - ∑ j : Fin e, embHom K (a j) * π ^ j.val‖ ≤ ‖π‖ ^ N := by
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp hπ0.ne'
  intro N
  induction N with
  | zero =>
    intro x hx
    refine ⟨0, ?_⟩
    simpa using hx
  | succ N ih =>
    intro x hx
    obtain ⟨a, ha⟩ := ih x hx
    let y : K := (x - ∑ j : Fin e, embHom K (a j) * π ^ j.val) / π ^ N
    have hy : ‖y‖ ≤ 1 := by
      dsimp only [y]
      rw [norm_div, norm_pow]
      exact (div_le_one (pow_pos hπ0 N)).mpr ha
    obtain ⟨c, hc⟩ := hres y hy
    let q : ℕ := N / e
    let r : ℕ := N % e
    have hr : r < e := Nat.mod_lt N he
    have hN : N = e * q + r := (Nat.div_add_mod N e).symm
    let rfin : Fin e := ⟨r, hr⟩
    let d : PadicInt p := c * ((p : PadicInt p) * η) ^ q
    let a' : Fin e → PadicInt p := Function.update a rfin (a rfin + d)
    have hpi_q : (π ^ e) ^ q = embHom K (((p : PadicInt p) * η) ^ q) := by
      rw [hπ_eq, map_pow, map_mul]
      simp [embHom]
    have hdiff_sum :
        (∑ j : Fin e, embHom K (a' j) * π ^ j.val) -
          (∑ j : Fin e, embHom K (a j) * π ^ j.val) = embHom K c * π ^ N := by
      rw [← Finset.sum_sub_distrib]
      have hsingle : ∀ j : Fin e,
          embHom K (a' j) * π ^ j.val - embHom K (a j) * π ^ j.val =
            if j = rfin then embHom K c * π ^ N else 0 := by
        intro j
        by_cases hj : j = rfin
        · subst hj
          simp only [a', Function.update_self, ↓reduceIte, map_add, add_mul, add_sub_cancel_left]
          rw [hN, pow_add, pow_mul, hpi_q]
          dsimp only [d, rfin]
          rw [map_mul]
          ring
        · simp [a', hj]
      simp [hsingle]
    refine ⟨a', ?_⟩
    have hrew : x - ∑ j : Fin e, embHom K (a' j) * π ^ j.val =
        (y - embHom K c) * π ^ N := by
      have h1 : x - ∑ j : Fin e, embHom K (a j) * π ^ j.val = y * π ^ N := by
        dsimp only [y]
        exact (div_mul_cancel₀ _ (pow_ne_zero N hπ_ne)).symm
      calc x - ∑ j : Fin e, embHom K (a' j) * π ^ j.val
          = (x - ∑ j : Fin e, embHom K (a j) * π ^ j.val) -
              ((∑ j : Fin e, embHom K (a' j) * π ^ j.val) -
                ∑ j : Fin e, embHom K (a j) * π ^ j.val) := by ring
        _ = y * π ^ N - embHom K c * π ^ N := by rw [h1, hdiff_sum]
        _ = (y - embHom K c) * π ^ N := by ring
    rw [hrew, norm_mul, norm_pow, pow_succ']
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg hπ0.le N)

noncomputable def piCoordAddHom {p e : ℕ} [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {π : K} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1) :
    (Fin e → PadicInt p) →+ closedBallSub (1 : ℝ) zero_lt_one (K := K) where
  toFun a := ⟨∑ j : Fin e, embHom K (a j) * π ^ j.val, by
    rw [mem_closedBallSub]
    refine norm_finset_sum_le _ _ _ zero_le_one (fun j _ => ?_)
    rw [norm_mul, norm_embHom, norm_pow]
    calc ‖a j‖ * ‖π‖ ^ j.val ≤ 1 * 1 :=
          mul_le_mul (PadicInt.norm_le_one _) (pow_le_one₀ hπ0.le hπ1.le) (pow_nonneg hπ0.le _) zero_le_one
      _ = 1 := one_mul 1⟩
  map_zero' := by ext; simp
  map_add' a b := by
    ext
    simp [map_add, add_mul, Finset.sum_add_distrib]

lemma piCoordAddHom_bijective {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    [CompleteSpace K] [IsUltrametricDist K]
    {π : K} {η : PadicInt p} (hη : IsUnit η) (hπ_eq : π ^ e = (p : K) * embHom K η)
    (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hres : ∀ x : K, ‖x‖ ≤ 1 → ∃ a : PadicInt p, ‖x - embHom K a‖ ≤ ‖π‖) :
    Function.Bijective (piCoordAddHom (p := p) (e := e) hπ0 hπ1) := by
  have hπ_pow : ‖π‖ ^ e = (p : ℝ)⁻¹ := by
    rw [← norm_pow, hπ_eq, norm_mul, norm_p_K, norm_embHom, PadicInt.isUnit_iff.mp hη, mul_one]
  constructor
  · intro a b hab
    have hdiff : ∑ j : Fin e, embHom K (a j - b j) * π ^ j.val = 0 := by
      have hval : (∑ j : Fin e, embHom K (a j) * π ^ j.val) =
          (∑ j : Fin e, embHom K (b j) * π ^ j.val) := congrArg Subtype.val hab
      calc ∑ j : Fin e, embHom K (a j - b j) * π ^ j.val
          = (∑ j : Fin e, embHom K (a j) * π ^ j.val) -
              (∑ j : Fin e, embHom K (b j) * π ^ j.val) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [map_sub, sub_mul]
        _ = 0 := sub_eq_zero.mpr hval
    ext j
    have horth := strict_norm_orthogonality hπ0 hπ1 hπ_pow (fun i => a i - b i) j
    rw [hdiff, norm_zero] at horth
    have hnorm0 : ‖a j - b j‖ = 0 := by
      have hle : ‖a j - b j‖ ≤ 0 := nonpos_of_mul_nonpos_left horth (pow_pos hπ0 j.val)
      exact le_antisymm hle (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro ⟨x, hx⟩
    rw [mem_closedBallSub] at hx
    have happrox := exists_approx_fin he hπ_eq hπ0 hres
    choose seq hseq using fun n : ℕ => happrox n x hx
    have hcauchy_coord : ∀ j : Fin e, CauchySeq (fun n => seq n j) := by
      intro j
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have htend : Filter.Tendsto (fun n : ℕ => ‖π‖ ^ n / ‖π‖ ^ j.val) Filter.atTop (nhds 0) := by
        simpa [zero_div] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hπ0.le hπ1).div_const (‖π‖ ^ j.val)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdist_le : ‖seq m j - seq n j‖ * ‖π‖ ^ j.val ≤ ‖π‖ ^ N := by
        have hsum_diff : ∑ i : Fin e, embHom K (seq m i - seq n i) * π ^ i.val =
            (x - ∑ i : Fin e, embHom K (seq n i) * π ^ i.val) -
              (x - ∑ i : Fin e, embHom K (seq m i) * π ^ i.val) := by
          have : ∑ i : Fin e, embHom K (seq m i - seq n i) * π ^ i.val =
              (∑ i : Fin e, embHom K (seq m i) * π ^ i.val) -
                (∑ i : Fin e, embHom K (seq n i) * π ^ i.val) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [map_sub, sub_mul]
          rw [this]; ring
        have horth := strict_norm_orthogonality hπ0 hπ1 hπ_pow (fun i => seq m i - seq n i) j
        rw [hsum_diff] at horth
        refine horth.trans ((norm_sub_le_max _ _).trans (max_le ?_ ?_))
        · exact (hseq n).trans (pow_le_pow_of_le_one hπ0.le hπ1.le hn)
        · exact (hseq m).trans (pow_le_pow_of_le_one hπ0.le hπ1.le hm)
      rw [dist_eq_norm]
      have hdiv : ‖seq m j - seq n j‖ ≤ ‖π‖ ^ N / ‖π‖ ^ j.val :=
        (le_div_iff₀ (pow_pos hπ0 j.val)).mpr hdist_le
      have hNε := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (pow_nonneg hπ0.le N) (pow_nonneg hπ0.le _))] at hNε
      exact lt_of_le_of_lt hdiv hNε
    choose a ha using fun j : Fin e => cauchySeq_tendsto_of_complete (hcauchy_coord j)
    refine ⟨a, ?_⟩
    ext
    change ∑ j : Fin e, embHom K (a j) * π ^ j.val = x
    have htend1 : Filter.Tendsto (fun n => ∑ j : Fin e, embHom K (seq n j) * π ^ j.val)
        Filter.atTop (nhds (∑ j : Fin e, embHom K (a j) * π ^ j.val)) := by
      refine tendsto_finset_sum_aux Finset.univ (fun j _ => ?_)
      exact ((continuous_embHom.tendsto (a j)).comp (ha j)).mul_const (π ^ j.val)
    have htend2 : Filter.Tendsto (fun n => ∑ j : Fin e, embHom K (seq n j) * π ^ j.val)
        Filter.atTop (nhds x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hπ0.le hπ1)) ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_comm, dist_eq_norm]
      have h1 := (hseq n).trans (pow_le_pow_of_le_one hπ0.le hπ1.le hn)
      have h2 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hπ0.le N)] at h2
      exact lt_of_le_of_lt h1 h2
    exact tendsto_nhds_unique htend1 htend2

lemma span_eq_range {p e : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] (f : Fin e → K) :
    AddSubgroup.closure (Set.range (fun a : Fin e → PadicInt p => ∑ j, embHom K (a j) * f j)) =
      { carrier := Set.range (fun a : Fin e → PadicInt p => ∑ j, embHom K (a j) * f j)
        zero_mem' := ⟨0, by simp⟩, add_mem' := by
          rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
          exact ⟨a + b, by simp [map_add, add_mul, Finset.sum_add_distrib]⟩
        neg_mem' := by
          rintro _ ⟨a, rfl⟩
          exact ⟨-a, by simp [map_neg, neg_mul, Finset.sum_neg_distrib]⟩ } := by
  let H : AddSubgroup K :=
    { carrier := Set.range (fun a : Fin e → PadicInt p => ∑ j, embHom K (a j) * f j)
      zero_mem' := ⟨0, by simp⟩, add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, by simp [map_add, add_mul, Finset.sum_add_distrib]⟩
      neg_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨-a, by simp [map_neg, neg_mul, Finset.sum_neg_distrib]⟩ }
  exact AddSubgroup.closure_eq H

lemma mem_span_iff {p e : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] (f : Fin e → K) (x : K) :
    x ∈ AddSubgroup.closure (Set.range (fun a : Fin e → PadicInt p => ∑ j, embHom K (a j) * f j)) ↔
      ∃ a : Fin e → PadicInt p, ∑ j, embHom K (a j) * f j = x := by
  rw [span_eq_range f]
  rfl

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
  let qEquiv : (W ⧸ H.addSubgroupOf W) ≃+ ((W.map μ.toAddMonoidHom) ⧸
      (H.map μ.toAddMonoidHom).addSubgroupOf (W.map μ.toAddMonoidHom)) :=
    QuotientAddGroup.congr (H.addSubgroupOf W) ((H.map μ.toAddMonoidHom).addSubgroupOf (W.map μ.toAddMonoidHom)) eW hsub
  exact Nat.card_congr qEquiv.toEquiv

lemma toZModPow_surj {p : ℕ} [Fact p.Prime] (k : ℕ) :
    Function.Surjective (PadicInt.toZModPow (p := p) k) := by
  intro x
  have hne : p ^ k ≠ 0 := pow_ne_zero k (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ k) := ⟨hne⟩
  refine ⟨(x.val : PadicInt p), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

lemma card_pi_zmod_pow {p e : ℕ} [Fact p.Prime] (d : Fin e → ℕ) :
    Nat.card ((j : Fin e) → ZMod (p ^ d j)) = p ^ (∑ j : Fin e, d j) := by
  have hne : ∀ j : Fin e, NeZero (p ^ d j) := fun j =>
    ⟨pow_ne_zero (d j) (Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_pi]
  simp only [Nat.card_zmod]
  rw [Finset.prod_pow_eq_pow_sum]

lemma diag_lattice_relIndex {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    [CompleteSpace K] [IsUltrametricDist K]
    {π r : K} {η : PadicInt p} (hη : IsUnit η) (hπ_eq : π ^ e = (p : K) * embHom K η)
    (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1) (hr0 : 0 < ‖r‖)
    (hres : ∀ x : K, ‖x‖ ≤ 1 → ∃ a : PadicInt p, ‖x - embHom K a‖ ≤ ‖π‖)
    (d : Fin e → ℕ) :
    let W := closedBallSub ‖r‖ hr0
    let D := AddSubgroup.closure (Set.range (fun a : Fin e → PadicInt p =>
      ∑ m : Fin e, embHom K (a m) * (embHom K ((p : PadicInt p) ^ d m) * (r * π ^ m.val))))
    D ≤ W ∧ D.relIndex W = p ^ (∑ m : Fin e, d m) := by
  intro W D
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp hr0.ne'
  let μ : K ≃+ K :=
    { toFun := fun x => r⁻¹ * x
      invFun := fun x => r * x
      left_inv := fun x => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
      right_inv := fun x => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
      map_add' := fun x y => mul_add r⁻¹ x y }
  have hW_map : W.map μ.toAddMonoidHom = closedBallSub (1 : ℝ) zero_lt_one (K := K) := by
    ext y
    simp only [AddSubgroup.mem_map, mem_closedBallSub]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : ‖x‖ ≤ ‖r‖ := (mem_closedBallSub hr0).mp hx
      change ‖r⁻¹ * x‖ ≤ 1
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ hr0, mul_one]
      exact hx'
    · intro hy
      refine ⟨r * y, ?_, ?_⟩
      · change r * y ∈ closedBallSub ‖r‖ hr0
        rw [mem_closedBallSub, norm_mul]
        calc ‖r‖ * ‖y‖ ≤ ‖r‖ * 1 := mul_le_mul_of_nonneg_left hy hr0.le
          _ = ‖r‖ := mul_one _
      · change r⁻¹ * (r * y) = y
        rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
  let h : Fin e → K := fun m => embHom K ((p : PadicInt p) ^ d m) * π ^ m.val
  have hD_map : D.map μ.toAddMonoidHom =
      AddSubgroup.closure (Set.range (fun a : Fin e → PadicInt p => ∑ m, embHom K (a m) * h m)) := by
    ext y
    simp only [AddSubgroup.mem_map]
    rw [mem_span_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (mem_span_iff _ x).mp hx with ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      change ∑ m : Fin e, embHom K (a m) * (embHom K ((p : PadicInt p) ^ d m) * π ^ m.val) =
        r⁻¹ * ∑ m : Fin e, embHom K (a m) * (embHom K ((p : PadicInt p) ^ d m) * (r * π ^ m.val))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have h1 : r⁻¹ * (embHom K (a m) * (embHom K ((p : PadicInt p) ^ d m) * (r * π ^ m.val))) =
          (r⁻¹ * r) * (embHom K (a m) * (embHom K ((p : PadicInt p) ^ d m) * π ^ m.val)) := by ring
      rw [h1, inv_mul_cancel₀ hr_ne, one_mul]
    · rintro ⟨a, rfl⟩
      refine ⟨∑ m : Fin e, embHom K (a m) * (embHom K ((p : PadicInt p) ^ d m) * (r * π ^ m.val)),
        (mem_span_iff _ _).mpr ⟨a, rfl⟩, ?_⟩
      change r⁻¹ * ∑ m : Fin e, embHom K (a m) * (embHom K ((p : PadicInt p) ^ d m) * (r * π ^ m.val)) =
        ∑ m : Fin e, embHom K (a m) * (embHom K ((p : PadicInt p) ^ d m) * π ^ m.val)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have h1 : r⁻¹ * (embHom K (a m) * (embHom K ((p : PadicInt p) ^ d m) * (r * π ^ m.val))) =
          (r⁻¹ * r) * (embHom K (a m) * (embHom K ((p : PadicInt p) ^ d m) * π ^ m.val)) := by ring
      rw [h1, inv_mul_cancel₀ hr_ne, one_mul]
  have hD_map_le : D.map μ.toAddMonoidHom ≤ closedBallSub (1 : ℝ) zero_lt_one (K := K) := by
    rw [hD_map]
    intro y hy
    rcases (mem_span_iff h y).mp hy with ⟨a, rfl⟩
    rw [mem_closedBallSub]
    refine norm_finset_sum_le _ _ _ zero_le_one (fun m _ => ?_)
    dsimp only [h]
    rw [norm_mul, norm_mul, norm_embHom, norm_embHom, norm_pow (a := π)]
    calc ‖a m‖ * (‖(p : PadicInt p) ^ d m‖ * ‖π‖ ^ m.val)
        ≤ 1 * (1 * 1) := mul_le_mul (PadicInt.norm_le_one _)
            (mul_le_mul (PadicInt.norm_le_one _) (pow_le_one₀ hπ0.le hπ1.le) (pow_nonneg hπ0.le _) zero_le_one)
            (mul_nonneg (norm_nonneg _) (pow_nonneg hπ0.le _)) zero_le_one
      _ = 1 := by norm_num
  have hDW : D ≤ W := by
    intro x hx
    have h1 : μ x ∈ W.map μ.toAddMonoidHom := by
      rw [hW_map]
      exact hD_map_le ⟨x, hx, rfl⟩
    rcases h1 with ⟨x', hx', hxx'⟩
    rwa [← μ.injective hxx']
  let coordEquiv : (Fin e → PadicInt p) ≃+ closedBallSub (1 : ℝ) zero_lt_one (K := K) :=
    AddEquiv.ofBijective (piCoordAddHom hπ0 hπ1) (piCoordAddHom_bijective he hη hπ_eq hπ0 hπ1 hres)
  let ψ : (Fin e → PadicInt p) →+ ((m : Fin e) → ZMod (p ^ d m)) :=
    { toFun := fun a m => PadicInt.toZModPow (d m) (a m)
      map_zero' := by ext m; simp
      map_add' := fun a b => by ext m; simp }
  have hψ_surj : Function.Surjective ψ := fun y => by
    choose a ha using fun m => toZModPow_surj (p := p) (d m) (y m)
    exact ⟨a, funext ha⟩
  have hker_map : ψ.ker.map coordEquiv.toAddMonoidHom =
      (D.map μ.toAddMonoidHom).addSubgroupOf (closedBallSub (1 : ℝ) zero_lt_one (K := K)) := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨a, ha, heq⟩
      have hy_eq : ∑ m : Fin e, embHom K (a m) * π ^ m.val = y := congrArg Subtype.val heq
      change y ∈ D.map μ.toAddMonoidHom
      rw [hD_map, mem_span_iff]
      have hdvd : ∀ m : Fin e, (p : PadicInt p) ^ d m ∣ a m := by
        intro m
        have hm0 : PadicInt.toZModPow (d m) (a m) = 0 := congrFun ha m
        have hmem : a m ∈ Ideal.span {(p : PadicInt p) ^ d m} := by
          rw [← PadicInt.ker_toZModPow]
          exact hm0
        exact Ideal.mem_span_singleton.mp hmem
      choose b hb using hdvd
      refine ⟨b, ?_⟩
      rw [← hy_eq]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      dsimp only [h]
      rw [hb m, map_mul]
      ring
    · intro hyD
      change y ∈ D.map μ.toAddMonoidHom at hyD
      rw [hD_map, mem_span_iff] at hyD
      rcases hyD with ⟨b, hb⟩
      let a : Fin e → PadicInt p := fun m => (p : PadicInt p) ^ d m * b m
      refine ⟨a, ?_, ?_⟩
      · ext m
        change PadicInt.toZModPow (d m) ((p : PadicInt p) ^ d m * b m) = 0
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
      · ext
        change ∑ m : Fin e, embHom K ((p : PadicInt p) ^ d m * b m) * π ^ m.val = y
        rw [← hb]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        dsimp only [h]
        rw [map_mul]
        ring
  have hrel : D.relIndex W = p ^ (∑ m : Fin e, d m) := by
    rw [relIndex_map_equiv μ D W, hW_map, AddSubgroup.relIndex, AddSubgroup.index]
    have hq1 : ((Fin e → PadicInt p) ⧸ ψ.ker) ≃+
        (closedBallSub (1 : ℝ) zero_lt_one (K := K) ⧸
          (D.map μ.toAddMonoidHom).addSubgroupOf (closedBallSub (1 : ℝ) zero_lt_one (K := K))) :=
      QuotientAddGroup.congr ψ.ker _ coordEquiv hker_map
    have hq2 : ((Fin e → PadicInt p) ⧸ ψ.ker) ≃+ ((m : Fin e) → ZMod (p ^ d m)) :=
      QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj
    rw [← Nat.card_congr hq1.toEquiv, Nat.card_congr hq2.toEquiv, card_pi_zmod_pow d]
  exact ⟨hDW, hrel⟩

/-! ### 4. Orbit algebra `M = r * Z_p[r]` and cyclic DFT projection -/

lemma prim_root_sum_eq {p e : ℕ} [Fact p.Prime]
    {z : PadicInt p} (hz : IsPrimitiveRoot z e) (k : ℕ) :
    (∑ j : Fin e, (z ^ k) ^ j.val) = if e ∣ k then (e : PadicInt p) else 0 := by
  split_ifs with hdiv
  · rcases hdiv with ⟨q, rfl⟩
    have hzk : z ^ (e * q) = 1 := by rw [pow_mul, hz.pow_eq_one, one_pow]
    rw [hzk]
    simp
  · have hzk_ne : z ^ k ≠ 1 := by
      intro h1
      exact hdiv (hz.dvd_of_pow_eq_one k h1)
    have hmul : (z ^ k - 1) * ∑ j : Fin e, (z ^ k) ^ j.val = 0 := by
      rw [mul_comm, Fin.sum_univ_eq_sum_range (fun j => (z ^ k) ^ j), geom_sum_mul]
      have hpow : (z ^ k) ^ e = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      rw [hpow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hzk_ne)

lemma orbit_dft_proj {p : ℕ} [Fact p.Prime] (hp7 : 7 < p)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    {r : K} {z : PadicInt p} (hz : IsPrimitiveRoot z 7)
    (G : Fin 7 → K) (c : Fin 7 → PadicInt p)
    (hG : ∀ j : Fin 7, G j = ∑ s : Fin 7, embHom K (c s) * ((embHom K z) ^ j.val * r) ^ (s.val + 1))
    (m : Fin 7) (hcm : IsUnit (c m)) :
    r ^ (m.val + 1) ∈ AddSubgroup.closure
      (Set.range (fun a : Fin 7 → PadicInt p => ∑ j : Fin 7, embHom K (a j) * G j)) := by
  let zInv : PadicInt p := z ^ 6
  have hzz : z * zInv = 1 := by
    dsimp only [zInv]
    rw [← pow_succ', hz.pow_eq_one]
  have h7_unit : IsUnit (7 : PadicInt p) := isUnit_natCast_padicInt (by norm_num) hp7
  have hunit : IsUnit ((7 : PadicInt p) * c m) := h7_unit.mul hcm
  obtain ⟨uInv, huInv⟩ := hunit.exists_left_inv
  rw [mem_span_iff]
  refine ⟨fun j => uInv * zInv ^ ((m.val + 1) * j.val), ?_⟩
  have hsum_dft : ∑ j : Fin 7, embHom K (zInv ^ ((m.val + 1) * j.val)) * G j =
      embHom K ((7 : PadicInt p) * c m) * r ^ (m.val + 1) := by
    have h1 : ∀ j : Fin 7, embHom K (zInv ^ ((m.val + 1) * j.val)) * G j =
        ∑ s : Fin 7, embHom K (zInv ^ ((m.val + 1) * j.val) * z ^ ((s.val + 1) * j.val)) *
          (embHom K (c s) * r ^ (s.val + 1)) := by
      intro j
      rw [hG j, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [mul_pow, ← pow_mul (embHom K z), mul_comm j.val (s.val + 1), ← map_pow, map_mul]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ s : Fin 7,
        (∑ j : Fin 7, embHom K (zInv ^ ((m.val + 1) * j.val) * z ^ ((s.val + 1) * j.val)) *
          (embHom K (c s) * r ^ (s.val + 1))) =
        if s = m then embHom K ((7 : PadicInt p) * c m) * r ^ (m.val + 1) else 0 := by
      intro s
      rw [← Finset.sum_mul, ← map_sum]
      have hmlt := m.isLt
      have hslt := s.isLt
      have hle : m.val ≤ s.val + 7 * (m.val + 1) := by omega
      have hsub : (m.val + 1) + (s.val + 7 * (m.val + 1) - m.val) = (s.val + 1) + 7 * (m.val + 1) := by omega
      have hpow_eq : zInv ^ (m.val + 1) * z ^ (s.val + 1) = z ^ (s.val + 7 * (m.val + 1) - m.val) := by
        calc zInv ^ (m.val + 1) * z ^ (s.val + 1)
            = zInv ^ (m.val + 1) * (z ^ (s.val + 1) * (z ^ 7) ^ (m.val + 1)) := by
                rw [hz.pow_eq_one, one_pow, mul_one]
          _ = zInv ^ (m.val + 1) * z ^ ((s.val + 1) + 7 * (m.val + 1)) := by
                rw [← pow_mul z 7 (m.val + 1), ← pow_add]
          _ = zInv ^ (m.val + 1) * (z ^ (m.val + 1) * z ^ (s.val + 7 * (m.val + 1) - m.val)) := by
                rw [← pow_add, hsub]
          _ = (zInv * z) ^ (m.val + 1) * z ^ (s.val + 7 * (m.val + 1) - m.val) := by
                rw [mul_pow]; ring
          _ = z ^ (s.val + 7 * (m.val + 1) - m.val) := by
                rw [mul_comm zInv z, hzz, one_pow, one_mul]
      have hcoeff : (∑ j : Fin 7, zInv ^ ((m.val + 1) * j.val) * z ^ ((s.val + 1) * j.val)) =
          ∑ j : Fin 7, (z ^ (s.val + 7 * (m.val + 1) - m.val)) ^ j.val := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have h1' : zInv ^ ((m.val + 1) * j.val) = (zInv ^ (m.val + 1)) ^ j.val := pow_mul _ _ _
        have h2' : z ^ ((s.val + 1) * j.val) = (z ^ (s.val + 1)) ^ j.val := pow_mul _ _ _
        rw [h1', h2', ← mul_pow, hpow_eq]
      rw [hcoeff, prim_root_sum_eq hz]
      have hdiv_iff : 7 ∣ (s.val + 7 * (m.val + 1) - m.val) ↔ s = m := by
        constructor
        · intro hd
          rcases hd with ⟨q, hq⟩
          have hq1 : s.val + 7 * (m.val + 1) = 7 * q + m.val := by omega
          have hmod : s.val % 7 = m.val % 7 := by
            have := congrArg (· % 7) hq1
            simp at this
            exact this
          rw [Nat.mod_eq_of_lt hslt, Nat.mod_eq_of_lt hmlt] at hmod
          exact Fin.ext hmod
        · rintro rfl
          have heq : s.val + 7 * (s.val + 1) - s.val = 7 * (s.val + 1) := by omega
          rw [heq]
          exact dvd_mul_right 7 _
      by_cases hsm : s = m
      · subst hsm
        have hd := hdiv_iff.mpr rfl
        simp only [hd, ↓reduceIte, map_mul, mul_assoc, Nat.cast_ofNat]
      · have hnd : ¬ 7 ∣ (s.val + 7 * (m.val + 1) - m.val) := fun hd => hsm (hdiv_iff.mp hd)
        simp [hsm, hnd]
    simp_rw [hinner]
    simp
  calc ∑ j : Fin 7, embHom K (uInv * zInv ^ ((m.val + 1) * j.val)) * G j
      = embHom K uInv * ∑ j : Fin 7, embHom K (zInv ^ ((m.val + 1) * j.val)) * G j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by rw [map_mul, mul_assoc])
    _ = embHom K uInv * (embHom K ((7 : PadicInt p) * c m) * r ^ (m.val + 1)) := by rw [hsum_dft]
    _ = embHom K (uInv * ((7 : PadicInt p) * c m)) * r ^ (m.val + 1) := by rw [← mul_assoc, ← map_mul]
    _ = r ^ (m.val + 1) := by rw [huInv, map_one, one_mul]

/-- Multiplication of two `M`-orbit coordinate vectors modulo `y^7 = emb ρ`. -/
noncomputable def mulCoordM {p : ℕ} [Fact p.Prime] (ρ : PadicInt p) (a b : Fin 7 → PadicInt p) :
    Fin 7 → PadicInt p := fun k =>
  ∑ i : Fin 7, ∑ j : Fin 7,
    if i.val + j.val + 1 = k.val then a i * b j
    else if i.val + j.val + 1 = k.val + 7 then ρ * (a i * b j)
    else 0

lemma mulCoordM_eval {p : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    {y : K} {ρ : PadicInt p} (hy7 : y ^ 7 = embHom K ρ)
    (a b : Fin 7 → PadicInt p) :
    (∑ i : Fin 7, embHom K (a i) * y ^ (i.val + 1)) *
      (∑ j : Fin 7, embHom K (b j) * y ^ (j.val + 1)) =
    ∑ k : Fin 7, embHom K (mulCoordM ρ a b k) * y ^ (k.val + 1) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hrhs : ∑ k : Fin 7, embHom K (mulCoordM ρ a b k) * y ^ (k.val + 1) =
      ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7,
        (if i.val + j.val + 1 = k.val then embHom K (a i * b j) * y ^ (k.val + 1)
         else if i.val + j.val + 1 = k.val + 7 then embHom K (ρ * (a i * b j)) * y ^ (k.val + 1)
         else 0) := by
    simp_rw [mulCoordM, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs <;> simp
  rw [hrhs]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hilt := i.isLt
  have hjlt := j.isLt
  by_cases hlt : i.val + j.val + 1 < 7
  · let k₀ : Fin 7 := ⟨i.val + j.val + 1, hlt⟩
    rw [Finset.sum_eq_single k₀]
    · have h1 : i.val + j.val + 1 = k₀.val := rfl
      simp only [h1, ↓reduceIte, map_mul]
      have hexp : (i.val + 1) + (j.val + 1) = k₀.val + 1 := by dsimp only [k₀]; omega
      calc embHom K (a i) * y ^ (i.val + 1) * (embHom K (b j) * y ^ (j.val + 1))
          = embHom K (a i) * embHom K (b j) * (y ^ (i.val + 1) * y ^ (j.val + 1)) := by ring
        _ = embHom K (a i) * embHom K (b j) * y ^ (k₀.val + 1) := by rw [← pow_add, hexp]
    · intro k _ hk
      have hk1 : i.val + j.val + 1 ≠ k.val := fun h => hk (Fin.ext h.symm)
      have hk2 : i.val + j.val + 1 ≠ k.val + 7 := by omega
      simp only [hk1, hk2, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · let k₀ : Fin 7 := ⟨i.val + j.val + 1 - 7, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · have h1 : i.val + j.val + 1 ≠ k₀.val := by dsimp only [k₀]; omega
      have h2 : i.val + j.val + 1 = k₀.val + 7 := by dsimp only [k₀]; omega
      simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte, map_mul]
      have hexp : (i.val + 1) + (j.val + 1) = 7 + (k₀.val + 1) := by dsimp only [k₀]; omega
      calc embHom K (a i) * y ^ (i.val + 1) * (embHom K (b j) * y ^ (j.val + 1))
          = embHom K (a i) * embHom K (b j) * (y ^ (i.val + 1) * y ^ (j.val + 1)) := by ring
        _ = embHom K (a i) * embHom K (b j) * (y ^ 7 * y ^ (k₀.val + 1)) := by
            rw [← pow_add, hexp, pow_add]
        _ = embHom K ρ * (embHom K (a i) * embHom K (b j)) * y ^ (k₀.val + 1) := by rw [hy7]; ring
    · intro k _ hk
      have hk1 : i.val + j.val + 1 ≠ k.val := by have := k.isLt; omega
      have hk2 : i.val + j.val + 1 ≠ k.val + 7 := fun h => hk (Fin.ext (by dsimp only [k₀]; omega))
      simp only [hk1, hk2, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ k₀) h

lemma norm_mulCoordM_le {p : ℕ} [Fact p.Prime] {ρ : PadicInt p}
    {a b : Fin 7 → PadicInt p} {Ca Cb : ℝ} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (ha : ∀ i, ‖a i‖ ≤ Ca) (hb : ∀ j, ‖b j‖ ≤ Cb) (k : Fin 7) :
    ‖mulCoordM ρ a b k‖ ≤ Ca * Cb := by
  dsimp only [mulCoordM]
  refine norm_finset_sum_le Finset.univ _ _ (mul_nonneg hCa hCb) (fun i _ => ?_)
  refine norm_finset_sum_le Finset.univ _ _ (mul_nonneg hCa hCb) (fun j _ => ?_)
  split_ifs
  · rw [norm_mul]
    exact mul_le_mul (ha i) (hb j) (norm_nonneg _) hCa
  · rw [norm_mul, norm_mul]
    calc ‖ρ‖ * (‖a i‖ * ‖b j‖) ≤ 1 * (Ca * Cb) :=
          mul_le_mul (PadicInt.norm_le_one ρ) (mul_le_mul (ha i) (hb j) (norm_nonneg _) hCa)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = Ca * Cb := one_mul _
  · rw [norm_zero]; exact mul_nonneg hCa hCb

/-- Convert `y ^ (n + 1)` into an `M`-orbit coordinate vector. -/
noncomputable def powCoordM {p : ℕ} [Fact p.Prime] (ρ : PadicInt p) (n : ℕ) : Fin 7 → PadicInt p :=
  fun k => if k.val = n % 7 then ρ ^ (n / 7) else 0

lemma powCoordM_eval {p : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    {y : K} {ρ : PadicInt p} (hy7 : y ^ 7 = embHom K ρ) (n : ℕ) :
    ∑ k : Fin 7, embHom K (powCoordM ρ n k) * y ^ (k.val + 1) = y ^ (n + 1) := by
  let k₀ : Fin 7 := ⟨n % 7, Nat.mod_lt n (by norm_num)⟩
  rw [Finset.sum_eq_single k₀]
  · simp only [powCoordM, k₀, ↓reduceIte, map_pow, ← hy7, ← pow_mul, ← pow_add]
    congr 1
    have := Nat.div_add_mod n 7
    omega
  · intro k _ hk
    have hne : k.val ≠ n % 7 := fun h => hk (Fin.ext h)
    simp [powCoordM, hne]
  · intro h; exact absurd (Finset.mem_univ k₀) h

lemma norm_powCoordM_le {p : ℕ} [Fact p.Prime] {ρ : PadicInt p} (n : ℕ) (k : Fin 7) :
    ‖powCoordM ρ n k‖ ≤ ‖ρ‖ ^ (n / 7) := by
  dsimp only [powCoordM]
  split_ifs
  · rw [norm_pow]
  · rw [norm_zero]; exact pow_nonneg (norm_nonneg ρ) _

/-- Iterate multiplication in `M` for `n + 1`-th power of a coordinate vector. -/
noncomputable def iterMulCoordM {p : ℕ} [Fact p.Prime] (ρ : PadicInt p) (a : Fin 7 → PadicInt p) :
    ℕ → Fin 7 → PadicInt p
  | 0 => a
  | n + 1 => mulCoordM ρ (iterMulCoordM ρ a n) a

lemma iterMulCoordM_eval {p : ℕ} [Fact p.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    {y : K} {ρ : PadicInt p} (hy7 : y ^ 7 = embHom K ρ) (a : Fin 7 → PadicInt p) (n : ℕ) :
    ∑ k : Fin 7, embHom K (iterMulCoordM ρ a n k) * y ^ (k.val + 1) =
      (∑ i : Fin 7, embHom K (a i) * y ^ (i.val + 1)) ^ (n + 1) := by
  induction n with
  | zero => simp [iterMulCoordM]
  | succ n ih =>
    simp only [iterMulCoordM]
    rw [← mulCoordM_eval hy7, ih, ← pow_succ]

lemma iterMulCoordM_norm_bound {p : ℕ} [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K] [IsUltrametricDist K]
    {π r : K} {η α : PadicInt p} (hη : IsUnit η) (hα : IsUnit α)
    (hπ_eq : π ^ 7 = (p : K) * embHom K η) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    {t : ℕ} (hr_def : r = (p : K) ^ t * embHom K α * π) (hr0 : 0 < ‖r‖)
    (a : Fin 7 → PadicInt p) (n : ℕ) (k : Fin 7) :
    let ρ : PadicInt p := (p : PadicInt p) ^ (7 * t + 1) * α ^ 7 * η
    ‖iterMulCoordM ρ a n k‖ ≤ ‖r‖ ^ (n + 1) / ‖r‖ ^ (k.val + 1) := by
  intro ρ
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hπ_pow : ‖π‖ ^ 7 = (p : ℝ)⁻¹ := by
    rw [← norm_pow, hπ_eq, norm_mul, norm_p_K, norm_embHom, PadicInt.isUnit_iff.mp hη, mul_one]
  have hr7 : r ^ 7 = embHom K ρ := by
    rw [hr_def, mul_pow, mul_pow, hπ_eq, ← pow_mul]
    dsimp only [ρ]
    simp only [map_mul, map_pow, embHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_natCast]
    rw [mul_comm t 7, pow_succ]
    ring
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp hr0.ne'
  let b : Fin 7 → PadicInt p := fun i => iterMulCoordM ρ a n i * ((p : PadicInt p) ^ t * α) ^ i.val
  have hsum_pi : ∑ i : Fin 7, embHom K (b i) * π ^ i.val =
      r⁻¹ * (∑ i : Fin 7, embHom K (a i) * r ^ (i.val + 1)) ^ (n + 1) := by
    rw [← iterMulCoordM_eval hr7 a n, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [b]
    have hri : r ^ (i.val + 1) = r * (embHom K (((p : PadicInt p) ^ t * α) ^ i.val) * π ^ i.val) := by
      rw [pow_succ', hr_def]
      simp only [mul_pow, map_mul, map_pow, embHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_natCast]
    rw [hri, map_mul]
    have h1 : r⁻¹ * (embHom K (iterMulCoordM ρ a n i) * (r * (embHom K (((p : PadicInt p) ^ t * α) ^ i.val) * π ^ i.val))) =
        (r⁻¹ * r) * (embHom K (iterMulCoordM ρ a n i) * embHom K (((p : PadicInt p) ^ t * α) ^ i.val) * π ^ i.val) := by ring
    rw [h1, inv_mul_cancel₀ hr_ne, one_mul]
  have horth := strict_norm_orthogonality hπ0 hπ1 hπ_pow b k
  rw [hsum_pi, norm_mul r⁻¹, norm_inv, norm_pow] at horth
  have hr1 : ‖r‖ ≤ 1 := by
    rw [hr_def, norm_mul, norm_mul, norm_pow, norm_p_K, norm_embHom, PadicInt.isUnit_iff.mp hα, mul_one]
    have hinv1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
    calc ((p : ℝ)⁻¹) ^ t * ‖π‖ ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (inv_nonneg.mpr hp_pos.le) hinv1) hπ1.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hbase_le : ‖∑ i : Fin 7, embHom K (a i) * r ^ (i.val + 1)‖ ≤ ‖r‖ := by
    refine norm_finset_sum_le Finset.univ _ _ hr0.le (fun i _ => ?_)
    rw [norm_mul, norm_embHom, norm_pow, pow_succ']
    calc ‖a i‖ * (‖r‖ * ‖r‖ ^ i.val) ≤ 1 * (‖r‖ * 1) :=
          mul_le_mul (PadicInt.norm_le_one _)
            (mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hr1) hr0.le)
            (mul_nonneg hr0.le (pow_nonneg hr0.le _)) zero_le_one
      _ = ‖r‖ := by ring
  have hnorm_bk_pi : ‖b k‖ * ‖π‖ ^ k.val = ‖iterMulCoordM ρ a n k‖ * ‖r‖ ^ k.val := by
    dsimp only [b]
    rw [norm_mul, norm_pow, norm_mul, norm_pow, PadicInt.isUnit_iff.mp hα, mul_one, mul_assoc]
    congr 1
    have hnorm_p_int : ‖(p : PadicInt p)‖ = (p : ℝ)⁻¹ := by
      rw [← PadicInt.norm_coe, PadicInt.coe_natCast, Padic.norm_p]
    rw [hnorm_p_int, hr_def, norm_mul, norm_mul, norm_pow, norm_p_K, norm_embHom,
      PadicInt.isUnit_iff.mp hα, mul_one, mul_pow, ← pow_mul]
  rw [hnorm_bk_pi] at horth
  have hpow_le : ‖∑ i : Fin 7, embHom K (a i) * r ^ (i.val + 1)‖ ^ (n + 1) ≤ ‖r‖ ^ (n + 1) :=
    pow_le_pow_left₀ (norm_nonneg _) hbase_le (n + 1)
  have h1 : ‖iterMulCoordM ρ a n k‖ * ‖r‖ ^ k.val ≤ ‖r‖⁻¹ * ‖r‖ ^ (n + 1) :=
    horth.trans (mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hr0.le))
  rw [le_div_iff₀ (pow_pos hr0 (k.val + 1)), pow_succ']
  have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
  have hcancel : ‖r‖ * (‖r‖⁻¹ * ‖r‖ ^ (n + 1)) = ‖r‖ ^ (n + 1) := by
    rw [← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
  rw [hcancel] at h2
  linarith

/-! ### 5. Applying `tau` to any `M`-orbit preserves `M` and preserves coords mod `p` -/

lemma tau_orbit_mod_p {p t : ℕ} [Fact p.Prime] (hp7 : 7 < p)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
    {π r : K} {η α z : PadicInt p} (hη : IsUnit η) (hα : IsUnit α) (hz : IsPrimitiveRoot z 7)
    (hπ_eq : π ^ 7 = (p : K) * embHom K η) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hr_def : r = (p : K) ^ t * embHom K α * π) (hr0 : 0 < ‖r‖) (hr1 : ‖r‖ < 1)
    (a : Fin 7 → PadicInt p) :
    let y : Fin 7 → K := fun j => (embHom K z) ^ j.val * r
    let tau : K → K := fun x =>
      (∑' k : ℕ, (-1 : K) ^ k * ((p : K) * x) ^ (k + 1) / ((k + 1 : ℕ) : K)) / (p : K)
    ∃ c : Fin 7 → PadicInt p,
      (∀ k : Fin 7, ‖c k - a k‖ ≤ (p : ℝ)⁻¹) ∧
      (∀ j : Fin 7, tau (∑ i : Fin 7, embHom K (a i) * (y j) ^ (i.val + 1)) =
        ∑ k : Fin 7, embHom K (c k) * (y j) ^ (k.val + 1)) := by
  intro y tau
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp3 : 3 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_ne_K : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hinv_le1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp_prime.one_le)
  let ρ : PadicInt p := (p : PadicInt p) ^ (7 * t + 1) * α ^ 7 * η
  have hr7 : r ^ 7 = embHom K ρ := by
    rw [hr_def, mul_pow, mul_pow, hπ_eq, ← pow_mul]
    dsimp only [ρ]
    simp only [map_mul, map_pow, embHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_natCast]
    rw [mul_comm t 7, pow_succ]
    ring
  have hy7 : ∀ j : Fin 7, (y j) ^ 7 = embHom K ρ := fun j => by
    dsimp only [y]
    rw [mul_pow, ← pow_mul, mul_comm j.val 7, pow_mul, ← map_pow, hz.pow_eq_one, map_one, one_pow, one_mul, hr7]
  -- Define λ_n = (-1)^n * p^n / (n + 1) in PadicInt p
  have hlam_norm : ∀ n : ℕ, ‖(-1 : Padic p) ^ n * (p : Padic p) ^ n / ((n + 1 : ℕ) : Padic p)‖ ≤
      if n = 0 then 1 else (p : ℝ)⁻¹ := by
    intro n
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, Padic.norm_p, norm_natCast_padic (Nat.succ_ne_zero n)]
    split_ifs with hn0
    · subst hn0
      have hm0 : multiplicity p 1 = 0 := by
        by_contra h
        have hd : p ∣ 1 := (dvd_pow_self p h).trans (pow_multiplicity_dvd p 1)
        exact hp_prime.not_dvd_one hd
      simp [hm0]
    · have hmv := multiplicity_lt_of_ge_three hp3 n (Nat.pos_of_ne_zero hn0)
      rw [div_le_iff₀ (pow_pos (inv_pos.mpr hp_pos) _), ← pow_succ']
      exact pow_le_pow_of_le_one (inv_nonneg.mpr hp_pos.le) hinv_le1 hmv
  let lam : ℕ → PadicInt p := fun n =>
    ⟨(-1 : Padic p) ^ n * (p : Padic p) ^ n / ((n + 1 : ℕ) : Padic p), by
      have h := hlam_norm n
      split_ifs at h
      · exact h
      · exact h.trans hinv_le1⟩
  have hlam0 : lam 0 = 1 := by
    ext
    change (-1 : Padic p) ^ 0 * (p : Padic p) ^ 0 / ((0 + 1 : ℕ) : Padic p) = 1
    simp
  have hlam_tail : ∀ n : ℕ, ‖lam (n + 1)‖ ≤ (p : ℝ)⁻¹ := fun n => by
    change ‖(-1 : Padic p) ^ (n + 1) * (p : Padic p) ^ (n + 1) / ((n + 1 + 1 : ℕ) : Padic p)‖ ≤ (p : ℝ)⁻¹
    simpa using hlam_norm (n + 1)
  have hlam_emb : ∀ n : ℕ, embHom K (lam n) = (-1 : K) ^ n * (p : K) ^ n / ((n + 1 : ℕ) : K) := fun n => by
    change algebraMap (Padic p) K ((-1 : Padic p) ^ n * (p : Padic p) ^ n / ((n + 1 : ℕ) : Padic p)) = _
    simp [map_div₀, map_mul, map_pow, map_neg, map_one, map_natCast]
  -- Define c k = ∑' n, lam n * iterMulCoordM ρ a n k
  have hterm_bd : ∀ (k : Fin 7) (n : ℕ),
      ‖lam n * iterMulCoordM ρ a n k‖ ≤ ‖r‖ ^ (n + 1) / ‖r‖ ^ (k.val + 1) := by
    intro k n
    rw [norm_mul]
    have h1 := iterMulCoordM_norm_bound hη hα hπ_eq hπ0 hπ1 hr_def hr0 a n k
    calc ‖lam n‖ * ‖iterMulCoordM ρ a n k‖
        ≤ 1 * (‖r‖ ^ (n + 1) / ‖r‖ ^ (k.val + 1)) :=
          mul_le_mul (PadicInt.norm_le_one _) h1 (norm_nonneg _) zero_le_one
      _ = ‖r‖ ^ (n + 1) / ‖r‖ ^ (k.val + 1) := one_mul _
  have hgeom_k : ∀ k : Fin 7, Summable (fun n : ℕ => ‖r‖ ^ (n + 1) / ‖r‖ ^ (k.val + 1)) := fun k =>
    (((summable_geometric_of_lt_one (norm_nonneg r) hr1).mul_left ‖r‖).div_const (‖r‖ ^ (k.val + 1))).congr
      (fun n => by rw [← pow_succ'])
  have hc_summable : ∀ k : Fin 7, Summable (fun n : ℕ => lam n * iterMulCoordM ρ a n k) := fun k =>
    Summable.of_norm_bounded (hgeom_k k) (hterm_bd k)
  let c : Fin 7 → PadicInt p := fun k => ∑' n : ℕ, lam n * iterMulCoordM ρ a n k
  refine ⟨c, ?_, ?_⟩
  · intro k
    have hsplit : c k = a k + ∑' n : ℕ, lam (n + 1) * iterMulCoordM ρ a (n + 1) k := by
      dsimp only [c]
      rw [(hc_summable k).tsum_eq_zero_add, hlam0, one_mul, iterMulCoordM]
    rw [hsplit, add_sub_cancel_left]
    refine norm_tsum_nat_le (inv_nonneg.mpr hp_pos.le) ((hc_summable k).comp_injective Nat.succ_injective) (fun n => ?_)
    rw [norm_mul]
    calc ‖lam (n + 1)‖ * ‖iterMulCoordM ρ a (n + 1) k‖
        ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul (hlam_tail n) (PadicInt.norm_le_one _) (norm_nonneg _) (inv_nonneg.mpr hp_pos.le)
      _ = (p : ℝ)⁻¹ := mul_one _
  · intro j
    let x : K := ∑ i : Fin 7, embHom K (a i) * (y j) ^ (i.val + 1)
    have hnorm_y : ‖y j‖ = ‖r‖ := by
      have hz_unit : IsUnit z := ⟨⟨z, z ^ 6, by rw [← pow_succ', hz.pow_eq_one],
        by rw [← pow_succ, hz.pow_eq_one]⟩, rfl⟩
      dsimp only [y]
      rw [norm_mul, norm_pow, norm_embHom, PadicInt.isUnit_iff.mp hz_unit, one_pow, one_mul]
    have hx_le : ‖x‖ ≤ ‖r‖ := by
      refine norm_finset_sum_le Finset.univ _ _ hr0.le (fun i _ => ?_)
      rw [norm_mul, norm_embHom, norm_pow, hnorm_y, pow_succ']
      calc ‖a i‖ * (‖r‖ * ‖r‖ ^ i.val) ≤ 1 * (‖r‖ * 1) :=
            mul_le_mul (PadicInt.norm_le_one _)
              (mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hr1.le) hr0.le)
              (mul_nonneg hr0.le (pow_nonneg hr0.le _)) zero_le_one
        _ = ‖r‖ := by ring
    have htau_simp : tau x = ∑' n : ℕ, embHom K (lam n) * x ^ (n + 1) := by
      dsimp only [tau]
      rw [← tsum_div_const]
      refine tsum_congr (fun n => ?_)
      rw [hlam_emb n, mul_pow, pow_succ' (p : K) n]
      field_simp [hp_ne_K]
    rw [htau_simp]
    have hsum_k_summable : ∀ k : Fin 7,
        Summable (fun n : ℕ => embHom K (lam n * iterMulCoordM ρ a n k) * (y j) ^ (k.val + 1)) := by
      intro k
      refine Summable.of_norm_bounded (g := fun n : ℕ => (‖r‖ ^ (n + 1) / ‖r‖ ^ (k.val + 1)) * ‖r‖ ^ (k.val + 1))
        ((hgeom_k k).mul_right _) (fun n => ?_)
      rw [norm_mul, norm_embHom, norm_pow, hnorm_y]
      exact mul_le_mul_of_nonneg_right (hterm_bd k n) (pow_nonneg hr0.le _)
    have hrhs_eq : ∑ k : Fin 7, embHom K (c k) * (y j) ^ (k.val + 1) =
        ∑' n : ℕ, ∑ k : Fin 7, embHom K (lam n * iterMulCoordM ρ a n k) * (y j) ^ (k.val + 1) := by
      have h1 : ∀ k : Fin 7, embHom K (c k) * (y j) ^ (k.val + 1) =
          ∑' n : ℕ, embHom K (lam n * iterMulCoordM ρ a n k) * (y j) ^ (k.val + 1) := by
        intro k
        dsimp only [c]
        rw [embHom_tsum (hgeom_k k) (hterm_bd k), ← tsum_mul_right]
      simp_rw [h1]
      exact (Summable.tsum_finsetSum (fun k _ => hsum_k_summable k)).symm
    rw [hrhs_eq]
    refine tsum_congr (fun n => ?_)
    rw [← iterMulCoordM_eval (hy7 j) a n, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, mul_assoc]

/-! ### 6. Splitting `theta` over `ℤ` and extracting `xi2` and `u2` orbits -/

def intSplitEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl k => (k : ℤ)
    | Sum.inr k => -(k + 1 : ℤ)
  invFun
    | Int.ofNat k => Sum.inl k
    | Int.negSucc k => Sum.inr k
  left_inv x := by
    cases x with
    | inl k => rfl
    | inr k => rfl
  right_inv z := by
    cases z with
    | ofNat k => rfl
    | negSucc k => rfl

lemma tsum_int_split {K : Type*} [NormedAddCommGroup K] [CompleteSpace K]
    {f : ℤ → K} (hpos : Summable (fun k : ℕ => f (k : ℤ)))
    (hneg : Summable (fun k : ℕ => f (-(k + 1 : ℤ)))) :
    (∑' n : ℤ, f n) = (f 0 + f (-1)) +
      (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) + (∑' k : ℕ, f (-((k + 2 : ℕ) : ℤ))) := by
  rw [← Equiv.tsum_eq intSplitEquiv]
  rw [Summable.tsum_sum hpos hneg]
  change (∑' k : ℕ, f (k : ℤ)) + (∑' k : ℕ, f (-(k + 1 : ℤ))) = _
  rw [hpos.tsum_eq_zero_add, hneg.tsum_eq_zero_add]
  have h1 : (fun k : ℕ => f (-(↑(k + 1) + 1 : ℤ))) = (fun k : ℕ => f (-((k + 2 : ℕ) : ℤ))) := by
    ext k; congr 1
  have h2 : f (-(↑(0 : ℕ) + 1 : ℤ)) = f (-1) := by congr 1
  have h3 : f ((0 : ℕ) : ℤ) = f 0 := rfl
  rw [h1, h2, h3]
  abel

lemma int_tri_div_two_pos (k : ℕ) : ((k : ℤ) * ((k : ℤ) + 1) / 2) = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
  exact_mod_cast rfl

lemma int_tri_div_two_neg (k : ℕ) :
    (-(k + 1 : ℤ) * (-(k + 1 : ℤ) + 1) / 2) = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
  have h : -(k + 1 : ℤ) * (-(k + 1 : ℤ) + 1) = (k : ℤ) * ((k : ℤ) + 1) := by ring
  rw [h]
  exact int_tri_div_two_pos k

lemma two_mul_tri_div_two (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  exact Nat.mul_div_cancel' heven

lemma theta_series_orbit_data {p t : ℕ} [Fact p.Prime] (hp7 : 7 < p)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
    {π r : K} {η α z : PadicInt p} (hη : IsUnit η) (hα : IsUnit α) (hz : IsPrimitiveRoot z 7)
    (hπ_eq : π ^ 7 = (p : K) * embHom K η) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hr_def : r = (p : K) ^ t * embHom K α * π) (hr0 : 0 < ‖r‖) (hr1 : ‖r‖ < 1) :
    let q : K := r ^ 14
    let theta : K → K → K := fun q v => ∑' n : ℤ, q ^ (n * (n + 1) / 2) * v ^ (2 * n + 1)
    let y : Fin 7 → K := fun j => (embHom K z) ^ j.val * r
    (∀ j : Fin 7, theta q ((y j) ^ 2 * embHom K z) ≠ 0) ∧
    (∃ a_xi : Fin 7 → PadicInt p, IsUnit (a_xi ⟨1, by omega⟩) ∧ IsUnit (a_xi ⟨5, by omega⟩) ∧
      ∀ j : Fin 7, theta q (embHom K z) / theta q ((y j) ^ 2 * embHom K z) =
        ∑ s : Fin 7, embHom K (a_xi s) * (y j) ^ (s.val + 1)) ∧
    (∃ a_u : Fin 7 → PadicInt p,
      IsUnit (a_u ⟨0, by omega⟩) ∧ IsUnit (a_u ⟨2, by omega⟩) ∧
      IsUnit (a_u ⟨4, by omega⟩) ∧ IsUnit (a_u ⟨6, by omega⟩) ∧
      ∀ j : Fin 7, theta q (y j * embHom K z) / theta q ((y j) ^ 2 * embHom K z) =
        ∑ s : Fin 7, embHom K (a_u s) * (y j) ^ (s.val + 1)) := by
  intro q theta y
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt)
  have hinv_le1 : (p : ℝ)⁻¹ ≤ 1 := hinv_lt1.le
  let zInv : PadicInt p := z ^ 6
  have hzz : z * zInv = 1 := by dsimp only [zInv]; rw [← pow_succ', hz.pow_eq_one]
  have hz_unit : IsUnit z := ⟨⟨z, zInv, hzz, by rw [mul_comm]; exact hzz⟩, rfl⟩
  have hzInv_unit : IsUnit zInv := ⟨⟨zInv, z, by rw [mul_comm]; exact hzz, hzz⟩, rfl⟩
  have hemb_z_inv : (embHom K z)⁻¹ = embHom K zInv := by
    have hmul : embHom K z * embHom K zInv = 1 := by rw [← map_mul, hzz, map_one]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hemb_z_ne : embHom K z ≠ 0 := by
    intro h0
    have := congrArg (· * embHom K zInv) h0
    rw [zero_mul, ← map_mul, hzz, map_one] at this
    exact one_ne_zero this
  have hnorm_z : ‖embHom K z‖ = 1 := by rw [norm_embHom, PadicInt.isUnit_iff.mp hz_unit]
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp hr0.ne'
  have hy_ne : ∀ j : Fin 7, y j ≠ 0 := fun j => mul_ne_zero (pow_ne_zero _ hemb_z_ne) hr_ne
  have hnorm_y : ∀ j : Fin 7, ‖y j‖ = ‖r‖ := fun j => by
    dsimp only [y]; rw [norm_mul, norm_pow, hnorm_z, one_pow, one_mul]
  let ρ : PadicInt p := (p : PadicInt p) ^ (7 * t + 1) * α ^ 7 * η
  have hnorm_ρ : ‖ρ‖ ≤ (p : ℝ)⁻¹ := by
    dsimp only [ρ]
    have hnorm_p_int : ‖(p : PadicInt p)‖ = (p : ℝ)⁻¹ := by
      rw [← PadicInt.norm_coe, PadicInt.coe_natCast, Padic.norm_p]
    rw [norm_mul, norm_mul, norm_pow, hnorm_p_int, norm_pow, PadicInt.isUnit_iff.mp hα, one_pow, mul_one,
      PadicInt.isUnit_iff.mp hη, mul_one]
    simpa using pow_le_pow_of_le_one hinv_pos.le hinv_le1 (by omega : 1 ≤ 7 * t + 1)
  have hr7 : r ^ 7 = embHom K ρ := by
    rw [hr_def, mul_pow, mul_pow, hπ_eq, ← pow_mul]
    dsimp only [ρ]
    simp only [map_mul, map_pow, embHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_natCast]
    rw [mul_comm t 7, pow_succ]
    ring
  have hy7 : ∀ j : Fin 7, (y j) ^ 7 = embHom K ρ := fun j => by
    dsimp only [y]
    rw [mul_pow, ← pow_mul, mul_comm j.val 7, pow_mul, ← map_pow, hz.pow_eq_one, map_one, one_pow, one_mul, hr7]
  have hq_eq_y14 : ∀ j : Fin 7, q = (y j) ^ 14 := fun j => by
    dsimp only [q]
    calc r ^ 14 = (r ^ 7) ^ 2 := by ring
      _ = ((y j) ^ 7) ^ 2 := by rw [hr7, hy7 j]
      _ = (y j) ^ 14 := by ring
  have hq_eq_ρ2 : q = embHom K (ρ ^ 2) := by
    dsimp only [q]
    calc r ^ 14 = (r ^ 7) ^ 2 := by ring
      _ = (embHom K ρ) ^ 2 := by rw [hr7]
      _ = embHom K (ρ ^ 2) := by rw [map_pow]
  -- Part A: theta q (emb z) = emb P0 with IsUnit (z * P0)
  have hP0_ex : ∃ P0 : PadicInt p, IsUnit (z * P0) ∧ theta q (embHom K z) = embHom K P0 := by
    let g1 : ℕ → PadicInt p := fun k => ρ ^ ((k + 1) * (k + 2)) * z ^ (2 * k + 3)
    let g2 : ℕ → PadicInt p := fun k => ρ ^ ((k + 1) * (k + 2)) * zInv ^ (2 * k + 3)
    have hg_bd : ∀ (g : ℕ → PadicInt p) (u : PadicInt p), IsUnit u →
        (∀ k, g k = ρ ^ ((k + 1) * (k + 2)) * u ^ (2 * k + 3)) →
        ∀ k, ‖g k‖ ≤ ((p : ℝ)⁻¹) ^ (k + 2) := by
      intro g u hu hg k
      rw [hg k, norm_mul, norm_pow, norm_pow, PadicInt.isUnit_iff.mp hu, one_pow, mul_one]
      have h1 : ‖ρ‖ ^ ((k + 1) * (k + 2)) ≤ ((p : ℝ)⁻¹) ^ ((k + 1) * (k + 2)) :=
        pow_le_pow_left₀ (norm_nonneg ρ) hnorm_ρ _
      have h2 : k + 2 ≤ (k + 1) * (k + 2) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
      exact h1.trans (pow_le_pow_of_le_one hinv_pos.le hinv_le1 h2)
    have hgeom2 : Summable (fun k : ℕ => ((p : ℝ)⁻¹) ^ (k + 2)) :=
      ((summable_geometric_of_lt_one hinv_pos.le hinv_lt1).mul_left (((p : ℝ)⁻¹) ^ 2)).congr
        (fun k => by rw [pow_add]; ring)
    have hg1_bd := hg_bd g1 z hz_unit (fun _ => rfl)
    have hg2_bd := hg_bd g2 zInv hzInv_unit (fun _ => rfl)
    let P0 : PadicInt p := z + zInv + (∑' k : ℕ, g1 k) + (∑' k : ℕ, g2 k)
    have hP0_sub : ‖z * P0 - (z ^ 2 + 1)‖ ≤ (p : ℝ)⁻¹ := by
      have hrew : z * P0 - (z ^ 2 + 1) = z * ((∑' k : ℕ, g1 k) + (∑' k : ℕ, g2 k)) := by
        dsimp only [P0]
        have hsq : z * (z + zInv) = z ^ 2 + 1 := by rw [mul_add, hzz, sq]
        calc z * (z + zInv + (∑' k, g1 k) + (∑' k, g2 k)) - (z ^ 2 + 1)
            = z * (z + zInv) + z * ((∑' k, g1 k) + (∑' k, g2 k)) - (z ^ 2 + 1) := by ring
          _ = z * ((∑' k, g1 k) + (∑' k, g2 k)) := by rw [hsq]; ring
      rw [hrew, norm_mul, PadicInt.isUnit_iff.mp hz_unit, one_mul]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine norm_tsum_nat_le hinv_pos.le (Summable.of_norm_bounded hgeom2 hg1_bd) (fun k => ?_)
        exact (hg1_bd k).trans (by simpa using pow_le_pow_of_le_one hinv_pos.le hinv_le1 (by omega : 1 ≤ k + 2))
      · refine norm_tsum_nat_le hinv_pos.le (Summable.of_norm_bounded hgeom2 hg2_bd) (fun k => ?_)
        exact (hg2_bd k).trans (by simpa using pow_le_pow_of_le_one hinv_pos.le hinv_le1 (by omega : 1 ≤ k + 2))
    have hP0_unit : IsUnit (z * P0) :=
      isUnit_of_norm_sub_lt_one (isUnit_z_sq_add_one hp7 hz) (lt_of_le_of_lt hP0_sub hinv_lt1)
    have hpos_eq : ∀ k : ℕ,
        q ^ (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) / 2) * (embHom K z) ^ (2 * ((k + 1 : ℕ) : ℤ) + 1) =
          embHom K (g1 k) := by
      intro k
      rw [int_tri_div_two_pos (k + 1), zpow_natCast]
      have hexp2 : (2 * ((k + 1 : ℕ) : ℤ) + 1) = ((2 * k + 3 : ℕ) : ℤ) := by push_cast; ring
      rw [hexp2, zpow_natCast, hq_eq_ρ2, ← map_pow, ← pow_mul, two_mul_tri_div_two (k + 1),
        ← map_pow, ← map_mul]
    have hneg_eq : ∀ k : ℕ,
        q ^ ((-((k + 2 : ℕ) : ℤ)) * ((-((k + 2 : ℕ) : ℤ)) + 1) / 2) * (embHom K z) ^ (2 * (-((k + 2 : ℕ) : ℤ)) + 1) =
          embHom K (g2 k) := by
      intro k
      have hcast : -((k + 2 : ℕ) : ℤ) = -((k + 1 : ℕ) + 1 : ℤ) := by push_cast; ring
      rw [hcast, int_tri_div_two_neg (k + 1), zpow_natCast]
      have hexp2 : 2 * (-((k + 1 : ℕ) + 1 : ℤ)) + 1 = -((2 * k + 3 : ℕ) : ℤ) := by push_cast; ring
      rw [hexp2, zpow_neg, zpow_natCast, ← inv_pow, hemb_z_inv, hq_eq_ρ2, ← map_pow, ← pow_mul,
        two_mul_tri_div_two (k + 1), ← map_pow, ← map_mul]
    have hpos_sum : Summable (fun k : ℕ =>
        q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2) * (embHom K z) ^ (2 * (k : ℤ) + 1)) := by
      rw [← summable_nat_add_iff 1]
      refine (Summable.of_norm_bounded hgeom2 (fun k => by rw [norm_embHom (p := p)]; exact hg1_bd k)).congr
        (fun k => (hpos_eq k).symm)
    have hneg_sum : Summable (fun k : ℕ =>
        q ^ ((-(k + 1 : ℤ)) * (-(k + 1 : ℤ) + 1) / 2) * (embHom K z) ^ (2 * (-(k + 1 : ℤ)) + 1)) := by
      rw [← summable_nat_add_iff 1]
      refine (Summable.of_norm_bounded hgeom2 (fun k => by rw [norm_embHom (p := p)]; exact hg2_bd k)).congr (fun k => ?_)
      have hcast : -(((k + 1 : ℕ) : ℤ) + 1) = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast]
      exact (hneg_eq k).symm
    refine ⟨P0, hP0_unit, ?_⟩
    dsimp only [theta]
    rw [tsum_int_split (f := fun n : ℤ => q ^ (n * (n + 1) / 2) * (embHom K z) ^ (2 * n + 1)) hpos_sum hneg_sum]
    have h0 : q ^ ((0 : ℤ) * (0 + 1) / 2) * (embHom K z) ^ (2 * (0 : ℤ) + 1) = embHom K z := by
      simp only [zero_mul, Int.zero_ediv, zpow_zero, one_mul, mul_zero, zero_add, zpow_one]
    have hm1 : q ^ ((-1 : ℤ) * (-1 + 1) / 2) * (embHom K z) ^ (2 * (-1 : ℤ) + 1) = embHom K zInv := by
      have he1 : (-1 : ℤ) * (-1 + 1) / 2 = 0 := by norm_num
      have he2 : 2 * (-1 : ℤ) + 1 = -1 := by norm_num
      rw [he1, he2, zpow_zero, one_mul, zpow_neg_one, hemb_z_inv]
    rw [h0, hm1, tsum_congr hpos_eq, tsum_congr hneg_eq]
    dsimp only [P0]
    simp only [map_add, embHom_tsum hgeom2 hg1_bd, embHom_tsum hgeom2 hg2_bd]
  obtain ⟨P0, hP0_unit, htheta_z⟩ := hP0_ex
  -- Part B: General helper for B_d(j) = (y_j^d * emb z) * theta q (y_j^d * emb z) for d ∈ {1, 2}
  have hB_orbit : ∀ (d : ℕ) (hd : d = 1 ∨ d = 2),
      ∃ w : Fin 7 → PadicInt p,
        (∀ s : Fin 7, ‖w s - (if s.val = 2 * d - 1 then z ^ 2 else 0)‖ ≤ (p : ℝ)⁻¹) ∧
        ∀ j : Fin 7, (y j) ^ d * embHom K z * theta q ((y j) ^ d * embHom K z) =
          1 + ∑ s : Fin 7, embHom K (w s) * (y j) ^ (s.val + 1) := by
    intro d hd
    let ePos : ℕ → ℕ := fun k => 7 * (k + 1) * (k + 2) + d * (2 * k + 4) - 1
    let eNeg : ℕ → ℕ := fun k => 7 * (k + 1) * (k + 2) - d * (2 * k + 2) - 1
    have hePos_ge : ∀ k : ℕ, 7 * (k + 1) ≤ ePos k := fun k => by
      dsimp only [ePos]
      have h1 : 7 * (k + 1) + 1 ≤ 7 * (k + 1) * (k + 2) + d * (2 * k + 4) := by nlinarith
      omega
    have heNeg_ge : ∀ k : ℕ, 7 * (k + 1) ≤ eNeg k := fun k => by
      dsimp only [eNeg]
      rcases hd with rfl | rfl
      · have h1 : 7 * (k + 1) + 1 * (2 * k + 2) + 1 ≤ 7 * (k + 1) * (k + 2) := by nlinarith
        omega
      · have h1 : 7 * (k + 1) + 2 * (2 * k + 2) + 1 ≤ 7 * (k + 1) * (k + 2) := by nlinarith
        omega
    have hgeom1 : Summable (fun k : ℕ => ((p : ℝ)⁻¹) ^ (k + 1)) :=
      ((summable_geometric_of_lt_one hinv_pos.le hinv_lt1).mul_left (p : ℝ)⁻¹).congr
        (fun k => by rw [pow_succ'])
    let fPos : ℕ → Fin 7 → PadicInt p := fun k s => z ^ (2 * k + 4) * powCoordM ρ (ePos k) s
    let fNeg : ℕ → Fin 7 → PadicInt p := fun k s => zInv ^ (2 * k + 2) * powCoordM ρ (eNeg k) s
    have hfPos_bd : ∀ s k, ‖fPos k s‖ ≤ ((p : ℝ)⁻¹) ^ (k + 1) := by
      intro s k
      dsimp only [fPos]
      rw [norm_mul, norm_pow, PadicInt.isUnit_iff.mp hz_unit, one_pow, one_mul]
      have h1 : ‖powCoordM ρ (ePos k) s‖ ≤ ‖ρ‖ ^ (ePos k / 7) := norm_powCoordM_le _ _
      have h2 : k + 1 ≤ ePos k / 7 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith [hePos_ge k])
      exact h1.trans ((pow_le_pow_left₀ (norm_nonneg ρ) hnorm_ρ _).trans (pow_le_pow_of_le_one hinv_pos.le hinv_le1 h2))
    have hfNeg_bd : ∀ s k, ‖fNeg k s‖ ≤ ((p : ℝ)⁻¹) ^ (k + 1) := by
      intro s k
      dsimp only [fNeg]
      rw [norm_mul, norm_pow, PadicInt.isUnit_iff.mp hzInv_unit, one_pow, one_mul]
      have h1 : ‖powCoordM ρ (eNeg k) s‖ ≤ ‖ρ‖ ^ (eNeg k / 7) := norm_powCoordM_le _ _
      have h2 : k + 1 ≤ eNeg k / 7 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith [heNeg_ge k])
      exact h1.trans ((pow_le_pow_left₀ (norm_nonneg ρ) hnorm_ρ _).trans (pow_le_pow_of_le_one hinv_pos.le hinv_le1 h2))
    let w : Fin 7 → PadicInt p := fun s =>
      (if s.val = 2 * d - 1 then z ^ 2 else 0) + (∑' k : ℕ, fPos k s) + (∑' k : ℕ, fNeg k s)
    refine ⟨w, ?_, ?_⟩
    · intro s
      have hrew : w s - (if s.val = 2 * d - 1 then z ^ 2 else 0) =
          (∑' k : ℕ, fPos k s) + (∑' k : ℕ, fNeg k s) := by dsimp only [w]; ring
      rw [hrew]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine norm_tsum_nat_le hinv_pos.le (Summable.of_norm_bounded hgeom1 (hfPos_bd s)) (fun k => ?_)
        exact (hfPos_bd s k).trans (by simpa using pow_le_pow_of_le_one hinv_pos.le hinv_le1 (by omega : 1 ≤ k + 1))
      · refine norm_tsum_nat_le hinv_pos.le (Summable.of_norm_bounded hgeom1 (hfNeg_bd s)) (fun k => ?_)
        exact (hfNeg_bd s k).trans (by simpa using pow_le_pow_of_le_one hinv_pos.le hinv_le1 (by omega : 1 ≤ k + 1))
    · intro j
      let v : K := (y j) ^ d * embHom K z
      have hv_ne : v ≠ 0 := mul_ne_zero (pow_ne_zero d (hy_ne j)) hemb_z_ne
      have hpos_term : ∀ k : ℕ,
          v * (q ^ (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) / 2) * v ^ (2 * ((k + 1 : ℕ) : ℤ) + 1)) =
            ∑ s : Fin 7, embHom K (fPos k s) * (y j) ^ (s.val + 1) := by
        intro k
        have heq1 : v * (q ^ (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) / 2) * v ^ (2 * ((k + 1 : ℕ) : ℤ) + 1)) =
            embHom K (z ^ (2 * k + 4)) * (y j) ^ (ePos k + 1) := by
          rw [int_tri_div_two_pos (k + 1), zpow_natCast]
          have hexp2 : (2 * ((k + 1 : ℕ) : ℤ) + 1) = ((2 * k + 3 : ℕ) : ℤ) := by push_cast; ring
          rw [hexp2, zpow_natCast]
          have hvpow : v * (q ^ ((k + 1) * (k + 2) / 2) * v ^ (2 * k + 3)) =
              q ^ ((k + 1) * (k + 2) / 2) * v ^ (2 * k + 4) := by rw [pow_succ']; ring
          rw [hvpow, hq_eq_y14 j]
          dsimp only [v]
          rw [← pow_mul (y j) 14, mul_pow ((y j) ^ d), ← pow_mul (y j) d, map_pow]
          have h14 : 14 * ((k + 1) * (k + 2) / 2) = 7 * (k + 1) * (k + 2) := by
            have h2 := two_mul_tri_div_two (k + 1)
            change 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) at h2
            linarith
          have hsum_exp : 7 * (k + 1) * (k + 2) + d * (2 * k + 4) = ePos k + 1 := by
            have hge := hePos_ge k
            dsimp only [ePos] at hge ⊢
            omega
          calc (y j) ^ (14 * ((k + 1) * (k + 2) / 2)) * ((y j) ^ (d * (2 * k + 4)) * embHom K z ^ (2 * k + 4))
              = embHom K z ^ (2 * k + 4) * ((y j) ^ (7 * (k + 1) * (k + 2)) * (y j) ^ (d * (2 * k + 4))) := by
                  rw [h14]; ring
            _ = embHom K z ^ (2 * k + 4) * (y j) ^ (ePos k + 1) := by rw [← pow_add, hsum_exp]
        rw [heq1, ← powCoordM_eval (hy7 j) (ePos k), Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => by dsimp only [fPos]; rw [map_mul, mul_assoc])
      have hneg_term : ∀ k : ℕ,
          v * (q ^ ((-((k + 2 : ℕ) : ℤ)) * ((-((k + 2 : ℕ) : ℤ)) + 1) / 2) * v ^ (2 * (-((k + 2 : ℕ) : ℤ)) + 1)) =
            ∑ s : Fin 7, embHom K (fNeg k s) * (y j) ^ (s.val + 1) := by
        intro k
        have heq1 : v * (q ^ ((-((k + 2 : ℕ) : ℤ)) * ((-((k + 2 : ℕ) : ℤ)) + 1) / 2) * v ^ (2 * (-((k + 2 : ℕ) : ℤ)) + 1)) =
            embHom K (zInv ^ (2 * k + 2)) * (y j) ^ (eNeg k + 1) := by
          have hcast : -((k + 2 : ℕ) : ℤ) = -((k + 1 : ℕ) + 1 : ℤ) := by push_cast; ring
          rw [hcast, int_tri_div_two_neg (k + 1), zpow_natCast]
          have hexp2 : 2 * (-((k + 1 : ℕ) + 1 : ℤ)) + 1 = -((2 * k + 3 : ℕ) : ℤ) := by push_cast; ring
          rw [hexp2, zpow_neg, zpow_natCast]
          have hv_cancel : v * (q ^ ((k + 1) * (k + 2) / 2) * (v ^ (2 * k + 3))⁻¹) =
              q ^ ((k + 1) * (k + 2) / 2) * (v ^ (2 * k + 2))⁻¹ := by
            rw [pow_succ' v (2 * k + 2)]
            field_simp [hv_ne]
          rw [hv_cancel, hq_eq_y14 j]
          dsimp only [v]
          rw [← pow_mul (y j) 14, mul_pow ((y j) ^ d), mul_inv, ← pow_mul (y j) d, ← inv_pow (embHom K z), hemb_z_inv, ← map_pow]
          have h14 : 14 * ((k + 1) * (k + 2) / 2) = 7 * (k + 1) * (k + 2) := by
            have h2 := two_mul_tri_div_two (k + 1)
            change 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) at h2
            linarith
          have hsub_exp : d * (2 * k + 2) + (eNeg k + 1) = 7 * (k + 1) * (k + 2) := by
            have hge := heNeg_ge k
            dsimp only [eNeg] at hge ⊢
            omega
          have hynz : (y j) ^ (d * (2 * k + 2)) ≠ 0 := pow_ne_zero _ (hy_ne j)
          calc (y j) ^ (14 * ((k + 1) * (k + 2) / 2)) * (((y j) ^ (d * (2 * k + 2)))⁻¹ * embHom K (zInv ^ (2 * k + 2)))
              = embHom K (zInv ^ (2 * k + 2)) *
                  (((y j) ^ (d * (2 * k + 2)) * (y j) ^ (eNeg k + 1)) * ((y j) ^ (d * (2 * k + 2)))⁻¹) := by
                  rw [h14, ← hsub_exp, pow_add]; ring
            _ = embHom K (zInv ^ (2 * k + 2)) * (y j) ^ (eNeg k + 1) := by
                  rw [mul_comm ((y j) ^ (d * (2 * k + 2))), mul_assoc, mul_inv_cancel₀ hynz, mul_one]
        rw [heq1, ← powCoordM_eval (hy7 j) (eNeg k), Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => by dsimp only [fNeg]; rw [map_mul, mul_assoc])
      have hpos_summable : Summable (fun k : ℕ =>
          v * (q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2) * v ^ (2 * (k : ℤ) + 1))) := by
        rw [← summable_nat_add_iff 1]
        have h1 : ∀ s : Fin 7, Summable (fun k : ℕ => embHom K (fPos k s) * (y j) ^ (s.val + 1)) := fun s =>
          Summable.of_norm_bounded (hgeom1.mul_right (‖r‖ ^ (s.val + 1))) (fun k => by
            rw [norm_mul, norm_embHom, norm_pow, hnorm_y]
            exact mul_le_mul_of_nonneg_right (hfPos_bd s k) (pow_nonneg hr0.le _))
        exact (summable_sum (fun s _ => h1 s)).congr (fun k => (hpos_term k).symm)
      have hneg_summable : Summable (fun k : ℕ =>
          v * (q ^ ((-(k + 1 : ℤ)) * (-(k + 1 : ℤ) + 1) / 2) * v ^ (2 * (-(k + 1 : ℤ)) + 1))) := by
        rw [← summable_nat_add_iff 1]
        have h1 : ∀ s : Fin 7, Summable (fun k : ℕ => embHom K (fNeg k s) * (y j) ^ (s.val + 1)) := fun s =>
          Summable.of_norm_bounded (hgeom1.mul_right (‖r‖ ^ (s.val + 1))) (fun k => by
            rw [norm_mul, norm_embHom, norm_pow, hnorm_y]
            exact mul_le_mul_of_nonneg_right (hfNeg_bd s k) (pow_nonneg hr0.le _))
        refine (summable_sum (s := Finset.univ) (fun s _ => h1 s)).congr (fun k => ?_)
        have hcast : -(((k + 1 : ℕ) : ℤ) + 1) = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [hcast]
        exact (hneg_term k).symm
      dsimp only [theta]
      rw [← tsum_mul_left,
        tsum_int_split (f := fun n : ℤ => v * (q ^ (n * (n + 1) / 2) * v ^ (2 * n + 1))) hpos_summable hneg_summable]
      have h0 : v * (q ^ ((0 : ℤ) * (0 + 1) / 2) * v ^ (2 * (0 : ℤ) + 1)) =
          embHom K (z ^ 2) * (y j) ^ (2 * d) := by
        have he1 : (0 : ℤ) * (0 + 1) / 2 = 0 := rfl
        have he2 : 2 * (0 : ℤ) + 1 = 1 := rfl
        rw [he1, he2, zpow_zero, one_mul, zpow_one]
        dsimp only [v]
        rw [map_pow, sq, two_mul, pow_add]
        ring
      have hm1 : v * (q ^ ((-1 : ℤ) * (-1 + 1) / 2) * v ^ (2 * (-1 : ℤ) + 1)) = 1 := by
        simp [mul_inv_cancel₀ hv_ne]
      rw [h0, hm1, tsum_congr hpos_term, tsum_congr hneg_term]
      have hsum_pos : (∑' k : ℕ, ∑ s : Fin 7, embHom K (fPos k s) * (y j) ^ (s.val + 1)) =
          ∑ s : Fin 7, embHom K (∑' k : ℕ, fPos k s) * (y j) ^ (s.val + 1) := by
        have h1 : ∀ s : Fin 7, Summable (fun k : ℕ => embHom K (fPos k s) * (y j) ^ (s.val + 1)) := fun s =>
          Summable.of_norm_bounded (hgeom1.mul_right (‖r‖ ^ (s.val + 1))) (fun k => by
            rw [norm_mul, norm_embHom, norm_pow, hnorm_y]
            exact mul_le_mul_of_nonneg_right (hfPos_bd s k) (pow_nonneg hr0.le _))
        rw [Summable.tsum_finsetSum (fun s _ => h1 s)]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [embHom_tsum hgeom1 (hfPos_bd s), ← tsum_mul_right]
      have hsum_neg : (∑' k : ℕ, ∑ s : Fin 7, embHom K (fNeg k s) * (y j) ^ (s.val + 1)) =
          ∑ s : Fin 7, embHom K (∑' k : ℕ, fNeg k s) * (y j) ^ (s.val + 1) := by
        have h1 : ∀ s : Fin 7, Summable (fun k : ℕ => embHom K (fNeg k s) * (y j) ^ (s.val + 1)) := fun s =>
          Summable.of_norm_bounded (hgeom1.mul_right (‖r‖ ^ (s.val + 1))) (fun k => by
            rw [norm_mul, norm_embHom, norm_pow, hnorm_y]
            exact mul_le_mul_of_nonneg_right (hfNeg_bd s k) (pow_nonneg hr0.le _))
        rw [Summable.tsum_finsetSum (fun s _ => h1 s)]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [embHom_tsum hgeom1 (hfNeg_bd s), ← tsum_mul_right]
      rw [hsum_pos, hsum_neg]
      have hlead_sum : embHom K (z ^ 2) * (y j) ^ (2 * d) =
          ∑ s : Fin 7, embHom K (if s.val = 2 * d - 1 then z ^ 2 else 0) * (y j) ^ (s.val + 1) := by
        let s₀ : Fin 7 := ⟨2 * d - 1, by rcases hd with rfl | rfl <;> omega⟩
        rw [Finset.sum_eq_single s₀]
        · simp only [s₀, ↓reduceIte]
          congr 2
          rcases hd with rfl | rfl <;> omega
        · intro s _ hs
          have hne : s.val ≠ 2 * d - 1 := fun h => hs (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ s₀) h
      have hrew_rhs : ∑ s : Fin 7, embHom K (w s) * (y j) ^ (s.val + 1) =
          (∑ s : Fin 7, embHom K (if s.val = 2 * d - 1 then z ^ 2 else 0) * (y j) ^ (s.val + 1)) +
          (∑ s : Fin 7, embHom K (∑' k : ℕ, fPos k s) * (y j) ^ (s.val + 1)) +
          (∑ s : Fin 7, embHom K (∑' k : ℕ, fNeg k s) * (y j) ^ (s.val + 1)) := by
        simp only [w, map_add, add_mul, Finset.sum_add_distrib]
      rw [hrew_rhs, ← hlead_sum]
      ring
  obtain ⟨w1, hw1_mod, hB1⟩ := hB_orbit 1 (Or.inl rfl)
  obtain ⟨w2, hw2_mod, hB2⟩ := hB_orbit 2 (Or.inr rfl)
  -- Nonvanishing of theta q (y_j^2 * emb z) and inverse of B2(j) = 1 + W2(j)
  have hW2_norm : ∀ j : Fin 7, ‖∑ s : Fin 7, embHom K (w2 s) * (y j) ^ (s.val + 1)‖ < 1 := by
    intro j
    have hle : ‖∑ s : Fin 7, embHom K (w2 s) * (y j) ^ (s.val + 1)‖ ≤ ‖r‖ := by
      refine norm_finset_sum_le Finset.univ _ _ hr0.le (fun s _ => ?_)
      rw [norm_mul, norm_embHom, norm_pow, hnorm_y j, pow_succ']
      calc ‖w2 s‖ * (‖r‖ * ‖r‖ ^ s.val) ≤ 1 * (‖r‖ * 1) :=
            mul_le_mul (PadicInt.norm_le_one _)
              (mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hr1.le) hr0.le)
              (mul_nonneg hr0.le (pow_nonneg hr0.le _)) zero_le_one
        _ = ‖r‖ := by ring
    exact lt_of_le_of_lt hle hr1
  have hden_ne : ∀ j : Fin 7, theta q ((y j) ^ 2 * embHom K z) ≠ 0 := by
    intro j h0
    have h1 := hB2 j
    rw [h0, mul_zero] at h1
    have hnorm1 : ‖(1 : K) + ∑ s : Fin 7, embHom K (w2 s) * (y j) ^ (s.val + 1)‖ = 1 := by
      rw [norm_add_eq_left (by rw [norm_one]; exact hW2_norm j), norm_one]
    rw [← h1, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  -- Compute inv2 : Fin 7 → PadicInt p such that B2(j)⁻¹ = 1 + ∑ s, emb (inv2 s) * y_j^(s+1)
  -- and ‖inv2 s - (if s.val = 3 then -z^2 else 0)‖ ≤ p⁻¹
  have hw2_sq_mod : ∀ s : Fin 7, ‖mulCoordM ρ w2 w2 s‖ ≤ (p : ℝ)⁻¹ := by
    intro s
    dsimp only [mulCoordM]
    refine norm_finset_sum_le Finset.univ _ _ hinv_pos.le (fun i _ => ?_)
    refine norm_finset_sum_le Finset.univ _ _ hinv_pos.le (fun l _ => ?_)
    split_ifs with h1 h2
    · -- i + l + 1 = s < 7, so i ≠ 3 or l ≠ 3
      have hnotboth : i.val ≠ 3 ∨ l.val ≠ 3 := by have := s.isLt; omega
      rw [norm_mul]
      rcases hnotboth with hi3 | hl3
      · have hi_le : ‖w2 i‖ ≤ (p : ℝ)⁻¹ := by simpa [hi3] using hw2_mod i
        calc ‖w2 i‖ * ‖w2 l‖ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul hi_le (PadicInt.norm_le_one _) (norm_nonneg _) hinv_pos.le
          _ = (p : ℝ)⁻¹ := mul_one _
      · have hl_le : ‖w2 l‖ ≤ (p : ℝ)⁻¹ := by simpa [hl3] using hw2_mod l
        calc ‖w2 i‖ * ‖w2 l‖ ≤ 1 * (p : ℝ)⁻¹ := mul_le_mul (PadicInt.norm_le_one _) hl_le (norm_nonneg _) zero_le_one
          _ = (p : ℝ)⁻¹ := one_mul _
    · calc ‖ρ * (w2 i * w2 l)‖ = ‖ρ‖ * (‖w2 i‖ * ‖w2 l‖) := by rw [norm_mul ρ, norm_mul (w2 i)]
        _ ≤ (p : ℝ)⁻¹ * (1 * 1) :=
            mul_le_mul hnorm_ρ (mul_le_mul (PadicInt.norm_le_one _) (PadicInt.norm_le_one _) (norm_nonneg _) zero_le_one)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hinv_pos.le
        _ = (p : ℝ)⁻¹ := by ring
    · rw [norm_zero]; exact hinv_pos.le
  have hw2_iter_mod : ∀ n : ℕ, 1 ≤ n → ∀ s : Fin 7, ‖iterMulCoordM ρ w2 n s‖ ≤ (p : ℝ)⁻¹ := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · exact hw2_sq_mod
      · intro s
        rw [iterMulCoordM]
        have h := norm_mulCoordM_le (ρ := ρ) hinv_pos.le zero_le_one (ih (Nat.pos_of_ne_zero hn0))
          (fun i => PadicInt.norm_le_one (w2 i)) s
        rwa [mul_one] at h
  have hgeom_s : ∀ s : Fin 7, Summable (fun n : ℕ => ‖r‖ ^ (n + 1) / ‖r‖ ^ (s.val + 1)) := fun s =>
    (((summable_geometric_of_lt_one (norm_nonneg r) hr1).mul_left ‖r‖).div_const (‖r‖ ^ (s.val + 1))).congr
      (fun n => by rw [← pow_succ'])
  have hinv2_term_bd : ∀ s n, ‖(-1 : PadicInt p) ^ (n + 1) * iterMulCoordM ρ w2 n s‖ ≤
      ‖r‖ ^ (n + 1) / ‖r‖ ^ (s.val + 1) := fun s n => by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact iterMulCoordM_norm_bound hη hα hπ_eq hπ0 hπ1 hr_def hr0 w2 n s
  let inv2 : Fin 7 → PadicInt p := fun s => ∑' n : ℕ, (-1 : PadicInt p) ^ (n + 1) * iterMulCoordM ρ w2 n s
  have hinv2_mod : ∀ s : Fin 7, ‖inv2 s - (if s.val = 3 then -(z ^ 2) else 0)‖ ≤ (p : ℝ)⁻¹ := by
    intro s
    have hsm : Summable (fun n : ℕ => (-1 : PadicInt p) ^ (n + 1) * iterMulCoordM ρ w2 n s) :=
      Summable.of_norm_bounded (hgeom_s s) (hinv2_term_bd s)
    have hsplit : inv2 s = -(w2 s) + ∑' n : ℕ, (-1 : PadicInt p) ^ (n + 2) * iterMulCoordM ρ w2 (n + 1) s := by
      dsimp only [inv2]
      rw [hsm.tsum_eq_zero_add]
      simp [iterMulCoordM]
    have hrew : inv2 s - (if s.val = 3 then -(z ^ 2) else 0) =
        (-(w2 s - (if s.val = 3 then z ^ 2 else 0))) +
          ∑' n : ℕ, (-1 : PadicInt p) ^ (n + 2) * iterMulCoordM ρ w2 (n + 1) s := by
      rw [hsplit]
      split_ifs <;> ring
    rw [hrew]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_neg]; simpa using hw2_mod s
    · refine norm_tsum_nat_le hinv_pos.le (hsm.comp_injective Nat.succ_injective) (fun n => ?_)
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hw2_iter_mod (n + 1) (by omega) s
  have hB2_inv : ∀ j : Fin 7,
      ((y j) ^ 2 * embHom K z * theta q ((y j) ^ 2 * embHom K z))⁻¹ =
        1 + ∑ s : Fin 7, embHom K (inv2 s) * (y j) ^ (s.val + 1) := by
    intro j
    rw [hB2 j]
    let W := ∑ s : Fin 7, embHom K (w2 s) * (y j) ^ (s.val + 1)
    change (1 + W)⁻¹ = _
    have hW_lt : ‖-W‖ < 1 := by rw [norm_neg]; exact hW2_norm j
    have hgeomW : (1 - (-W))⁻¹ = ∑' n : ℕ, (-W) ^ n := (tsum_geometric_of_norm_lt_one hW_lt).symm
    have hsumW : Summable (fun n : ℕ => (-W) ^ n) := summable_geometric_of_norm_lt_one hW_lt
    have h1 : (1 + W)⁻¹ = 1 + ∑' n : ℕ, (-1 : K) ^ (n + 1) * W ^ (n + 1) := by
      have hsub : 1 + W = 1 - (-W) := by ring
      rw [hsub, hgeomW, hsumW.tsum_eq_zero_add, pow_zero]
      congr 1
      refine tsum_congr (fun n => by rw [← mul_pow]; ring_nf)
    rw [h1]
    congr 1
    have hsm_k : ∀ s : Fin 7,
        Summable (fun n : ℕ => embHom K ((-1 : PadicInt p) ^ (n + 1) * iterMulCoordM ρ w2 n s) * (y j) ^ (s.val + 1)) := by
      intro s
      refine Summable.of_norm_bounded ((hgeom_s s).mul_right (‖r‖ ^ (s.val + 1))) (fun n => ?_)
      rw [norm_mul, norm_embHom, norm_pow, hnorm_y j]
      exact mul_le_mul_of_nonneg_right (hinv2_term_bd s n) (pow_nonneg hr0.le _)
    have hrhs : ∑ s : Fin 7, embHom K (inv2 s) * (y j) ^ (s.val + 1) =
        ∑' n : ℕ, ∑ s : Fin 7, embHom K ((-1 : PadicInt p) ^ (n + 1) * iterMulCoordM ρ w2 n s) * (y j) ^ (s.val + 1) := by
      have h2 : ∀ s : Fin 7, embHom K (inv2 s) * (y j) ^ (s.val + 1) =
          ∑' n : ℕ, embHom K ((-1 : PadicInt p) ^ (n + 1) * iterMulCoordM ρ w2 n s) * (y j) ^ (s.val + 1) := by
        intro s
        dsimp only [inv2]
        rw [embHom_tsum (hgeom_s s) (hinv2_term_bd s), ← tsum_mul_right]
      simp_rw [h2]
      exact (Summable.tsum_finsetSum (fun s _ => hsm_k s)).symm
    rw [hrhs]
    refine tsum_congr (fun n => ?_)
    rw [← iterMulCoordM_eval (hy7 j) w2 n, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [map_mul, map_pow, map_neg, map_one, mul_assoc]
  -- Part C: Construct a_xi for xi2(j) = theta q (emb z) / theta q (y_j^2 * emb z)
  let e1 : Fin 7 → PadicInt p := fun s => if s.val = 1 then z * P0 else 0
  let a_xi : Fin 7 → PadicInt p := fun s => e1 s + mulCoordM ρ e1 inv2 s
  have hxi_eval : ∀ j : Fin 7, theta q (embHom K z) / theta q ((y j) ^ 2 * embHom K z) =
      ∑ s : Fin 7, embHom K (a_xi s) * (y j) ^ (s.val + 1) := by
    intro j
    have he1_eval : ∑ s : Fin 7, embHom K (e1 s) * (y j) ^ (s.val + 1) =
        embHom K (z * P0) * (y j) ^ 2 := by
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin 7)]
      · simp [e1]
      · intro s _ hs
        have hne : s.val ≠ 1 := fun h => hs (Fin.ext h)
        simp [e1, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmul_eq : theta q (embHom K z) / theta q ((y j) ^ 2 * embHom K z) =
        (embHom K (z * P0) * (y j) ^ 2) * ((y j) ^ 2 * embHom K z * theta q ((y j) ^ 2 * embHom K z))⁻¹ := by
      rw [htheta_z, map_mul]
      have hden := hden_ne j
      have hyj := hy_ne j
      field_simp [hden, hyj, hemb_z_ne]
    rw [hmul_eq, hB2_inv j, mul_add, mul_one, ← he1_eval, mulCoordM_eval (hy7 j) e1 inv2]
    simp only [a_xi, map_add, add_mul, Finset.sum_add_distrib]
  have ha_xi_1 : IsUnit (a_xi ⟨1, by omega⟩) := by
    refine isUnit_of_norm_sub_lt_one hP0_unit ?_
    have hsub : a_xi ⟨1, by omega⟩ - z * P0 = mulCoordM ρ e1 inv2 ⟨1, by omega⟩ := by
      simp [a_xi, e1]
    rw [hsub]
    dsimp only [mulCoordM]
    have hle : ‖∑ i : Fin 7, ∑ l : Fin 7,
        if i.val + l.val + 1 = 1 then e1 i * inv2 l
        else if i.val + l.val + 1 = 1 + 7 then ρ * (e1 i * inv2 l) else 0‖ ≤ (p : ℝ)⁻¹ := by
      refine norm_finset_sum_le Finset.univ _ _ hinv_pos.le (fun i _ => ?_)
      refine norm_finset_sum_le Finset.univ _ _ hinv_pos.le (fun l _ => ?_)
      split_ifs with h1 h2
      · have hi : i.val ≠ 1 := by omega
        simp [e1, hi, hinv_pos.le]
      · calc ‖ρ * (e1 i * inv2 l)‖ = ‖ρ‖ * (‖e1 i‖ * ‖inv2 l‖) := by rw [norm_mul ρ, norm_mul (e1 i)]
          _ ≤ (p : ℝ)⁻¹ * (1 * 1) :=
              mul_le_mul hnorm_ρ (mul_le_mul (PadicInt.norm_le_one _) (PadicInt.norm_le_one _) (norm_nonneg _) zero_le_one)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hinv_pos.le
          _ = (p : ℝ)⁻¹ := by ring
      · rw [norm_zero]; exact hinv_pos.le
    exact lt_of_le_of_lt hle hinv_lt1
  have ha_xi_5 : IsUnit (a_xi ⟨5, by omega⟩) := by
    have htarget : IsUnit (-(z * P0 * z ^ 2)) := (hP0_unit.mul (hz_unit.pow 2)).neg
    refine isUnit_of_norm_sub_lt_one htarget ?_
    have hle : ‖a_xi ⟨5, by omega⟩ - (-(z * P0 * z ^ 2))‖ ≤ (p : ℝ)⁻¹ := by
      have he15 : e1 ⟨5, by omega⟩ = 0 := by simp [e1]
      have hmul5 : mulCoordM ρ e1 inv2 ⟨5, by omega⟩ = z * P0 * inv2 ⟨3, by omega⟩ := by
        dsimp only [mulCoordM]
        rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin 7)]
        · rw [Finset.sum_eq_single (⟨3, by omega⟩ : Fin 7)]
          · simp [e1]
          · intro l _ hl
            have hl3 : l.val ≠ 3 := fun h => hl (Fin.ext h)
            have h1 : 1 + l.val + 1 ≠ 5 := by omega
            have h2 : 1 + l.val + 1 ≠ 5 + 7 := by have := l.isLt; omega
            simp only [h1, h2, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          have hi1 : i.val ≠ 1 := fun h => hi (Fin.ext h)
          refine Finset.sum_eq_zero (fun l _ => ?_)
          simp only [e1, hi1, ↓reduceIte, zero_mul, mul_zero, ite_self]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrew : a_xi ⟨5, by omega⟩ - (-(z * P0 * z ^ 2)) =
          z * P0 * (inv2 ⟨3, by omega⟩ - -(z ^ 2)) := by
        dsimp only [a_xi]; rw [he15, zero_add, hmul5]; ring
      rw [hrew, norm_mul, PadicInt.isUnit_iff.mp hP0_unit, one_mul]
      simpa using hinv2_mod ⟨3, by omega⟩
    exact lt_of_le_of_lt hle hinv_lt1
  -- Part D: Construct a_u for u2(j) = theta q (y_j * emb z) / theta q (y_j^2 * emb z)
  let e0 : Fin 7 → PadicInt p := fun s => if s.val = 0 then 1 else 0
  let s12 : Fin 7 → PadicInt p := fun s => w1 s + inv2 s + mulCoordM ρ w1 inv2 s
  let a_u : Fin 7 → PadicInt p := fun s => e0 s + mulCoordM ρ e0 s12 s
  have hu_eval : ∀ j : Fin 7, theta q (y j * embHom K z) / theta q ((y j) ^ 2 * embHom K z) =
      ∑ s : Fin 7, embHom K (a_u s) * (y j) ^ (s.val + 1) := by
    intro j
    have he0_eval : ∑ s : Fin 7, embHom K (e0 s) * (y j) ^ (s.val + 1) = y j := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 7)]
      · simp [e0]
      · intro s _ hs
        have hne : s.val ≠ 0 := fun h => hs (Fin.ext h)
        simp only [e0, hne, ↓reduceIte, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmul_eq : theta q (y j * embHom K z) / theta q ((y j) ^ 2 * embHom K z) =
        y j * (((y j) ^ 1 * embHom K z * theta q ((y j) ^ 1 * embHom K z)) *
          ((y j) ^ 2 * embHom K z * theta q ((y j) ^ 2 * embHom K z))⁻¹) := by
      rw [pow_one]
      have hden := hden_ne j
      have hyj := hy_ne j
      field_simp [hden, hyj, hemb_z_ne]
    rw [hmul_eq, hB1 j, hB2_inv j]
    have hexpand : (1 + ∑ s : Fin 7, embHom K (w1 s) * (y j) ^ (s.val + 1)) *
        (1 + ∑ s : Fin 7, embHom K (inv2 s) * (y j) ^ (s.val + 1)) =
        1 + ∑ s : Fin 7, embHom K (s12 s) * (y j) ^ (s.val + 1) := by
      have hprod := mulCoordM_eval (hy7 j) w1 inv2
      simp only [s12, map_add, add_mul, Finset.sum_add_distrib, ← hprod]
      ring
    rw [hexpand, mul_add, mul_one]
    have hmul_e0 : y j * ∑ s : Fin 7, embHom K (s12 s) * (y j) ^ (s.val + 1) =
        ∑ s : Fin 7, embHom K (mulCoordM ρ e0 s12 s) * (y j) ^ (s.val + 1) := by
      rw [← mulCoordM_eval (hy7 j) e0 s12, he0_eval]
    rw [hmul_e0]
    have hsum_add : y j + ∑ s : Fin 7, embHom K (mulCoordM ρ e0 s12 s) * (y j) ^ (s.val + 1) =
        (∑ s : Fin 7, embHom K (e0 s) * (y j) ^ (s.val + 1)) +
          ∑ s : Fin 7, embHom K (mulCoordM ρ e0 s12 s) * (y j) ^ (s.val + 1) := by
      rw [he0_eval]
    rw [hsum_add]
    simp only [a_u, map_add, add_mul, Finset.sum_add_distrib]
  -- Mod-p values of s12 and a_u at indices 0, 2, 4, 6
  have hs12_mod : ∀ l : Fin 7,
      ‖s12 l - (if l.val = 1 then z ^ 2 else if l.val = 3 then -(z ^ 2) else if l.val = 5 then -(z ^ 4) else 0)‖ ≤ (p : ℝ)⁻¹ := by
    intro l
    have hw1_inv2_mod : ‖mulCoordM ρ w1 inv2 l - (if l.val = 5 then -(z ^ 4) else 0)‖ ≤ (p : ℝ)⁻¹ := by
      have hrew : mulCoordM ρ w1 inv2 l - (if l.val = 5 then -(z ^ 4) else 0) =
          ∑ i : Fin 7, ∑ k : Fin 7,
            if i.val + k.val + 1 = l.val then
              (if i.val = 1 ∧ k.val = 3 then w1 i * inv2 k - -(z ^ 4) else w1 i * inv2 k)
            else if i.val + k.val + 1 = l.val + 7 then ρ * (w1 i * inv2 k) else 0 := by
        by_cases hl5 : l.val = 5
        · simp only [hl5, ↓reduceIte]
          dsimp only [mulCoordM]
          have hsub_term : (∑ i : Fin 7, ∑ k : Fin 7,
              if i.val + k.val + 1 = 5 then
                (if i.val = 1 ∧ k.val = 3 then -(z ^ 4) else 0)
              else 0) = -(z ^ 4) := by
            rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin 7)]
            · rw [Finset.sum_eq_single (⟨3, by omega⟩ : Fin 7)]
              · simp
              · intro k _ hk; have hk3 : k.val ≠ 3 := fun h => hk (Fin.ext h); simp [hk3]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro i _ hi
              have hi1 : i.val ≠ 1 := fun h => hi (Fin.ext h)
              refine Finset.sum_eq_zero (fun k _ => by simp [hi1])
            · intro h; exact absurd (Finset.mem_univ _) h
          simp only [hl5]
          conv_lhs => rw [← hsub_term]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          split_ifs <;> ring
        · simp only [hl5, ↓reduceIte, sub_zero]
          dsimp only [mulCoordM]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
          split_ifs with h1 h2
          · exfalso; omega
          · rfl
          · rfl
          · rfl
      rw [hrew]
      refine norm_finset_sum_le Finset.univ _ _ hinv_pos.le (fun i _ => ?_)
      refine norm_finset_sum_le Finset.univ _ _ hinv_pos.le (fun k _ => ?_)
      split_ifs with h1 h2 h3
      · rcases h2 with ⟨hi1, hk3⟩
        have hw1i : ‖w1 i - z ^ 2‖ ≤ (p : ℝ)⁻¹ := by simpa [hi1] using hw1_mod i
        have hinvk : ‖inv2 k - -(z ^ 2)‖ ≤ (p : ℝ)⁻¹ := by simpa [hk3] using hinv2_mod k
        have hdecomp : w1 i * inv2 k - -(z ^ 4) =
            (w1 i - z ^ 2) * inv2 k + z ^ 2 * (inv2 k - -(z ^ 2)) := by ring
        rw [hdecomp]
        refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul]
          calc ‖w1 i - z ^ 2‖ * ‖inv2 k‖ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul hw1i (PadicInt.norm_le_one _) (norm_nonneg _) hinv_pos.le
            _ = (p : ℝ)⁻¹ := mul_one _
        · rw [norm_mul, norm_pow, PadicInt.isUnit_iff.mp hz_unit, one_pow, one_mul]
          exact hinvk
      · have hnotboth : i.val ≠ 1 ∨ k.val ≠ 3 := by tauto
        rw [norm_mul]
        rcases hnotboth with hi1 | hk3
        · have hi_le : ‖w1 i‖ ≤ (p : ℝ)⁻¹ := by simpa [hi1] using hw1_mod i
          calc ‖w1 i‖ * ‖inv2 k‖ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul hi_le (PadicInt.norm_le_one _) (norm_nonneg _) hinv_pos.le
            _ = (p : ℝ)⁻¹ := mul_one _
        · have hk_le : ‖inv2 k‖ ≤ (p : ℝ)⁻¹ := by simpa [hk3] using hinv2_mod k
          calc ‖w1 i‖ * ‖inv2 k‖ ≤ 1 * (p : ℝ)⁻¹ := mul_le_mul (PadicInt.norm_le_one _) hk_le (norm_nonneg _) zero_le_one
            _ = (p : ℝ)⁻¹ := one_mul _
      · calc ‖ρ * (w1 i * inv2 k)‖ = ‖ρ‖ * (‖w1 i‖ * ‖inv2 k‖) := by rw [norm_mul ρ, norm_mul (w1 i)]
          _ ≤ (p : ℝ)⁻¹ * (1 * 1) :=
              mul_le_mul hnorm_ρ (mul_le_mul (PadicInt.norm_le_one _) (PadicInt.norm_le_one _) (norm_nonneg _) zero_le_one)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hinv_pos.le
          _ = (p : ℝ)⁻¹ := by ring
      · rw [norm_zero]; exact hinv_pos.le
    have hsplit : s12 l - (if l.val = 1 then z ^ 2 else if l.val = 3 then -(z ^ 2) else if l.val = 5 then -(z ^ 4) else 0) =
        (w1 l - (if l.val = 1 then z ^ 2 else 0)) +
        (inv2 l - (if l.val = 3 then -(z ^ 2) else 0)) +
        (mulCoordM ρ w1 inv2 l - (if l.val = 5 then -(z ^ 4) else 0)) := by
      dsimp only [s12]
      by_cases h1 : l.val = 1
      · simp [h1]; ring
      · by_cases h3 : l.val = 3
        · simp [h3]; ring
        · by_cases h5 : l.val = 5
          · simp [h5]; ring
          · simp [h1, h3, h5]
    rw [hsplit]
    refine (norm_add_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
    · simpa using hw1_mod l
    · exact hinv2_mod l
    · exact hw1_inv2_mod
  have ha_u_shift : ∀ s : Fin 7,
      a_u s = (if s.val = 0 then 1 + ρ * s12 ⟨6, by omega⟩ else s12 ⟨s.val - 1, by omega⟩) := by
    intro s
    dsimp only [a_u, mulCoordM]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 7)]
    · by_cases hs0 : s.val = 0
      · simp only [e0, hs0, ↓reduceIte, zero_add, one_mul]
        congr 1
        rw [Finset.sum_eq_single (⟨6, by omega⟩ : Fin 7)]
        · simp
        · intro l _ hl
          have hl6 : l.val ≠ 6 := fun h => hl (Fin.ext h)
          have h1 : l.val + 1 ≠ 0 := by omega
          have h2 : l.val + 1 ≠ 7 := by omega
          simp only [h1, h2, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [e0, hs0, ↓reduceIte, zero_add, one_mul]
        let l₀ : Fin 7 := ⟨s.val - 1, by omega⟩
        rw [Finset.sum_eq_single l₀]
        · have h1 : l₀.val + 1 = s.val := by dsimp only [l₀]; omega
          simp only [h1, ↓reduceIte]
          rfl
        · intro l _ hl
          have h1 : l.val + 1 ≠ s.val := fun h => hl (Fin.ext (by dsimp only [l₀]; omega))
          have h2 : l.val + 1 ≠ s.val + 7 := by have := l.isLt; omega
          simp only [h1, h2, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      refine Finset.sum_eq_zero (fun l _ => by simp only [e0, hi0, ↓reduceIte, zero_mul, mul_zero, ite_self])
    · intro h; exact absurd (Finset.mem_univ _) h
  have ha_u_0 : IsUnit (a_u ⟨0, by omega⟩) := by
    refine isUnit_of_norm_sub_lt_one isUnit_one ?_
    rw [ha_u_shift ⟨0, by omega⟩]
    simp only [↓reduceIte, add_sub_cancel_left, norm_mul]
    have hle : ‖ρ‖ * ‖s12 ⟨6, by omega⟩‖ ≤ (p : ℝ)⁻¹ := by
      calc ‖ρ‖ * ‖s12 ⟨6, by omega⟩‖ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul hnorm_ρ (PadicInt.norm_le_one _) (norm_nonneg _) hinv_pos.le
        _ = (p : ℝ)⁻¹ := mul_one _
    exact lt_of_le_of_lt hle hinv_lt1
  have ha_u_2 : IsUnit (a_u ⟨2, by omega⟩) := by
    refine isUnit_of_norm_sub_lt_one (hz_unit.pow 2) ?_
    rw [ha_u_shift ⟨2, by omega⟩]
    exact lt_of_le_of_lt (by simpa using hs12_mod ⟨1, by omega⟩) hinv_lt1
  have ha_u_4 : IsUnit (a_u ⟨4, by omega⟩) := by
    refine isUnit_of_norm_sub_lt_one (hz_unit.pow 2).neg ?_
    rw [ha_u_shift ⟨4, by omega⟩]
    exact lt_of_le_of_lt (by simpa using hs12_mod ⟨3, by omega⟩) hinv_lt1
  have ha_u_6 : IsUnit (a_u ⟨6, by omega⟩) := by
    refine isUnit_of_norm_sub_lt_one (hz_unit.pow 4).neg ?_
    rw [ha_u_shift ⟨6, by omega⟩]
    exact lt_of_le_of_lt (by simpa using hs12_mod ⟨5, by omega⟩) hinv_lt1
  exact ⟨hden_ne, ⟨a_xi, ha_xi_1, ha_xi_5, hxi_eval⟩, ⟨a_u, ha_u_0, ha_u_2, ha_u_4, ha_u_6, hu_eval⟩⟩

/-! ### 7. Frequency 4 witness from `R` (via cyclic DFT on `tau (y j)`) -/

lemma tsum_filter_mod7 {K : Type*} [NormedAddCommGroup K]
    {m : ℕ} {F : ℕ → K} (hzero : ∀ k : ℕ, k % 7 ≠ m → F k = 0) :
    (∑' k : ℕ, F k) = ∑' q : ℕ, F (m + q * 7) := by
  have hinj : Function.Injective (fun q : ℕ => m + q * 7) := fun q₁ q₂ h => by
    have h1 : q₁ * 7 = q₂ * 7 := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) h1
  refine tsum_eq_tsum_of_ne_zero_bij (fun q => m + q.1 * 7) ?_ ?_ ?_
  · intro q₁ q₂ h
    exact Subtype.ext (hinj h)
  · intro k hk
    rw [Function.mem_support] at hk
    have hmod : k % 7 = m := by
      by_contra hne
      exact hk (hzero k hne)
    have hk_eq : m + (k / 7) * 7 = k := by
      have hdm := Nat.div_add_mod k 7
      rw [hmod] at hdm
      linarith
    refine ⟨⟨k / 7, ?_⟩, hk_eq⟩
    show F (m + (k / 7) * 7) ≠ 0
    rwa [hk_eq]
  · intro q
    rfl

lemma root_orbit_freq4_mem {p t : ℕ} [Fact p.Prime] (hp7 : 7 < p)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
    {π r : K} {η α z : PadicInt p} (hη : IsUnit η) (hα : IsUnit α) (hz : IsPrimitiveRoot z 7)
    (hπ_eq : π ^ 7 = (p : K) * embHom K η)
    (hr_def : r = (p : K) ^ t * embHom K α * π) (hr0 : 0 < ‖r‖) (hr1 : ‖r‖ < 1) :
    let tau : K → K := fun x =>
      (∑' k : ℕ, (-1 : K) ^ k * ((p : K) * x) ^ (k + 1) / ((k + 1 : ℕ) : K)) / (p : K)
    let R := AddSubgroup.closure
      (Set.range (fun a : Fin 7 → PadicInt p => ∑ j : Fin 7, embHom K (a j) * tau ((embHom K z) ^ j.val * r)))
    embHom K ((p : PadicInt p) ^ (3 * t + 3)) * (r * π ^ 3) ∈ R := by
  intro tau R
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_ne_K : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp hr0.ne'
  let zInv : PadicInt p := z ^ 6
  have hzz : z * zInv = 1 := by dsimp only [zInv]; rw [← pow_succ', hz.pow_eq_one]
  have hz_unit : IsUnit z := ⟨⟨z, zInv, hzz, by rw [mul_comm]; exact hzz⟩, rfl⟩
  have hnorm_z : ‖embHom K z‖ = 1 := by rw [norm_embHom, PadicInt.isUnit_iff.mp hz_unit]
  have hterm_summable : ∀ j : Fin 7,
      Summable (fun k : ℕ => (-1 : K) ^ k * ((p : K) * (embHom K z ^ j.val * r)) ^ (k + 1) / ((k + 1 : ℕ) : K)) := by
    intro j
    refine Summable.of_norm_bounded (g := fun k : ℕ => ‖r‖ ^ (k + 1)) ?_ (fun k => ?_)
    · exact ((summable_geometric_of_lt_one (norm_nonneg r) hr1).mul_left ‖r‖).congr (fun k => by rw [pow_succ'])
    · rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow, norm_mul, norm_p_K, norm_mul, norm_pow, hnorm_z, one_pow, one_mul,
        norm_natCast_K (p := p) (Nat.succ_ne_zero k), mul_pow]
      have hmv : multiplicity p (k + 1) ≤ k := by
        have := multiplicity_le_pred hp2 (k + 1) (Nat.succ_pos k)
        omega
      have hinv_le1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp_prime.one_le)
      have hdiv_le : ((p : ℝ)⁻¹) ^ (k + 1) / ((p : ℝ)⁻¹) ^ multiplicity p (k + 1) ≤ 1 := by
        rw [div_le_one (pow_pos (inv_pos.mpr hp_pos) _)]
        exact pow_le_pow_of_le_one (inv_nonneg.mpr hp_pos.le) hinv_le1 (by omega)
      calc ((p : ℝ)⁻¹) ^ (k + 1) * ‖r‖ ^ (k + 1) / ((p : ℝ)⁻¹) ^ multiplicity p (k + 1)
          = (((p : ℝ)⁻¹) ^ (k + 1) / ((p : ℝ)⁻¹) ^ multiplicity p (k + 1)) * ‖r‖ ^ (k + 1) := by ring
        _ ≤ 1 * ‖r‖ ^ (k + 1) := mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg (norm_nonneg r) _)
        _ = ‖r‖ ^ (k + 1) := one_mul _
  have hterm_eq_single : ∀ (j : Fin 7) (k : ℕ),
      embHom K (zInv ^ (4 * j.val)) *
        (((-1 : K) ^ k * ((p : K) * (embHom K z ^ j.val * r)) ^ (k + 1) / ((k + 1 : ℕ) : K)) / (p : K)) =
      embHom K (zInv ^ (4 * j.val) * z ^ ((k + 1) * j.val)) *
        ((-1 : K) ^ k * (p : K) ^ k * r ^ (k + 1) / ((k + 1 : ℕ) : K)) := by
    intro j k
    have hpow_z : (embHom K z ^ j.val * r) ^ (k + 1) =
        embHom K (z ^ ((k + 1) * j.val)) * r ^ (k + 1) := by
      rw [mul_pow, ← pow_mul, mul_comm j.val (k + 1), map_pow]
    rw [mul_pow, hpow_z, pow_succ' (p : K) k, map_mul]
    field_simp [hp_ne_K]
  have hsum_j_summable : ∀ j : Fin 7,
      Summable (fun k : ℕ => embHom K (zInv ^ (4 * j.val) * z ^ ((k + 1) * j.val)) *
        ((-1 : K) ^ k * (p : K) ^ k * r ^ (k + 1) / ((k + 1 : ℕ) : K))) := by
    intro j
    exact (((hterm_summable j).div_const (p : K)).mul_left (embHom K (zInv ^ (4 * j.val)))).congr
      (fun k => hterm_eq_single j k)
  have hswap : (∑ j : Fin 7, embHom K (zInv ^ (4 * j.val)) * tau ((embHom K z) ^ j.val * r)) =
      ∑' k : ℕ, (∑ j : Fin 7, embHom K (zInv ^ (4 * j.val) * z ^ ((k + 1) * j.val))) *
        ((-1 : K) ^ k * (p : K) ^ k * r ^ (k + 1) / ((k + 1 : ℕ) : K)) := by
    have h1 : ∀ j : Fin 7, embHom K (zInv ^ (4 * j.val)) * tau ((embHom K z) ^ j.val * r) =
        ∑' k : ℕ, embHom K (zInv ^ (4 * j.val) * z ^ ((k + 1) * j.val)) *
          ((-1 : K) ^ k * (p : K) ^ k * r ^ (k + 1) / ((k + 1 : ℕ) : K)) := by
      intro j
      dsimp only [tau]
      rw [← tsum_div_const, ← tsum_mul_left]
      exact tsum_congr (fun k => hterm_eq_single j k)
    simp_rw [h1]
    rw [(Summable.tsum_finsetSum (fun j _ => hsum_j_summable j)).symm]
    exact tsum_congr (fun k => by rw [Finset.sum_mul])
  have hinner_eval : ∀ k : ℕ,
      (∑ j : Fin 7, embHom K (zInv ^ (4 * j.val) * z ^ ((k + 1) * j.val))) =
        if k % 7 = 3 then embHom K (7 : PadicInt p) else 0 := by
    intro k
    rw [← map_sum]
    have hcoeff : (∑ j : Fin 7, zInv ^ (4 * j.val) * z ^ ((k + 1) * j.val)) =
        ∑ j : Fin 7, (z ^ (k + 25)) ^ j.val := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hpow_eq : zInv ^ 4 * z ^ (k + 1) = z ^ (k + 25) := by
        calc zInv ^ 4 * z ^ (k + 1)
            = zInv ^ 4 * (z ^ (k + 1) * (z ^ 7) ^ 4) := by rw [hz.pow_eq_one, one_pow, mul_one]
          _ = zInv ^ 4 * (z ^ 4 * z ^ (k + 25)) := by rw [← pow_mul z 7 4, ← pow_add, ← pow_add]; congr 2; ring
          _ = (zInv * z) ^ 4 * z ^ (k + 25) := by rw [mul_pow]; ring
          _ = z ^ (k + 25) := by rw [mul_comm zInv z, hzz, one_pow, one_mul]
      have h1 : zInv ^ (4 * j.val) = (zInv ^ 4) ^ j.val := pow_mul _ _ _
      have h2 : z ^ ((k + 1) * j.val) = (z ^ (k + 1)) ^ j.val := pow_mul _ _ _
      rw [h1, h2, ← mul_pow, hpow_eq]
    rw [hcoeff, prim_root_sum_eq hz]
    have hdiv_iff : 7 ∣ (k + 25) ↔ k % 7 = 3 := by omega
    by_cases hmod : k % 7 = 3
    · have hd := hdiv_iff.mpr hmod; simp [hd, hmod]
    · have hnd : ¬ 7 ∣ (k + 25) := fun hd => hmod (hdiv_iff.mp hd); simp [hnd, hmod]
  let c : ℕ → Padic p := fun q =>
    (-1 : Padic p) ^ (3 + q * 7) * (7 : Padic p) * ((α : Padic p) ^ 3) *
      (((p : Padic p) ^ (7 + t * 7 + 1) * (α : Padic p) ^ 7 * (η : Padic p)) ^ q) /
      ((3 + q * 7 + 1 : ℕ) : Padic p)
  have hnorm_alpha_p : ‖(α : Padic p)‖ = 1 := by rw [PadicInt.norm_coe, PadicInt.isUnit_iff.mp hα]
  have hnorm_eta_p : ‖(η : Padic p)‖ = 1 := by rw [PadicInt.norm_coe, PadicInt.isUnit_iff.mp hη]
  have hnorm_7_p : ‖(7 : Padic p)‖ = 1 := by
    have h7u := isUnit_natCast_padicInt (p := p) (by norm_num : 0 < 7) hp7
    change ‖(((7 : ℕ) : PadicInt p) : Padic p)‖ = 1
    rw [PadicInt.norm_coe, PadicInt.isUnit_iff.mp h7u]
  have hnorm_c0 : ‖c 0‖ = 1 := by
    dsimp only [c]
    have h4u := isUnit_natCast_padicInt (p := p) (by norm_num : 0 < 4) (by omega : 4 < p)
    have h4n : ‖((4 : ℕ) : Padic p)‖ = 1 := by
      change ‖(((4 : ℕ) : PadicInt p) : Padic p)‖ = 1
      rw [PadicInt.norm_coe, PadicInt.isUnit_iff.mp h4u]
    simp only [zero_mul, add_zero, pow_zero, mul_one, norm_div, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, hnorm_7_p, hnorm_alpha_p]
    have h31 : (3 + 1 : ℕ) = 4 := rfl
    rw [h31, h4n]
    norm_num
  have hnorm_c_q : ∀ q : ℕ, 1 ≤ q → ‖c q‖ ≤ ((p : ℝ)⁻¹) ^ max 2 q := by
    intro q hq
    dsimp only [c]
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      hnorm_7_p, one_mul, norm_pow, hnorm_alpha_p, one_pow, one_mul,
      norm_pow, norm_mul, norm_mul, norm_pow, Padic.norm_p, norm_pow, hnorm_alpha_p, one_pow, mul_one,
      hnorm_eta_p, mul_one, ← pow_mul, mul_comm (7 + t * 7 + 1) q,
      norm_natCast_padic (by omega : 3 + q * 7 + 1 ≠ 0)]
    have hb1 := tail_val_bound7 (t := t) hp7 (by norm_num : 3 < 7) hq
    have hb2 := tail_val_growth7 (t := t) hp7 (by norm_num : 3 < 7) hq
    have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
    have hinv_le1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp_prime.one_le)
    rw [div_le_iff₀ (pow_pos hinv_pos _), ← pow_add]
    exact pow_le_pow_of_le_one hinv_pos.le hinv_le1 (by omega)
  have hc_summable : Summable c := by
    refine Summable.of_norm_bounded (g := fun q : ℕ => ((p : ℝ)⁻¹) ^ q)
      (summable_geometric_of_lt_one (inv_nonneg.mpr hp_pos.le)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt))) (fun q => ?_)
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [hnorm_c0, pow_zero]
    · exact (hnorm_c_q q (Nat.pos_of_ne_zero hq0)).trans (pow_le_pow_of_le_one (inv_nonneg.mpr hp_pos.le)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hp_prime.one_le)) (le_max_right 2 q))
  let U : Padic p := ∑' q : ℕ, c q
  have hnorm_U : ‖U‖ = 1 := by
    have hts : Summable (fun q : ℕ => c (q + 1)) := hc_summable.comp_injective Nat.succ_injective
    have htail : ‖∑' q : ℕ, c (q + 1)‖ < 1 := by
      have hle : ‖∑' q : ℕ, c (q + 1)‖ ≤ ((p : ℝ)⁻¹) ^ 2 :=
        norm_tsum_nat_le (pow_nonneg (inv_nonneg.mpr hp_pos.le) 2) hts (fun q =>
          (hnorm_c_q (q + 1) (by omega)).trans (pow_le_pow_of_le_one (inv_nonneg.mpr hp_pos.le)
            (inv_le_one_of_one_le₀ (by exact_mod_cast hp_prime.one_le)) (le_max_left 2 (q + 1))))
      exact lt_of_le_of_lt hle (pow_lt_one₀ (inv_nonneg.mpr hp_pos.le)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt)) (by norm_num))
    dsimp only [U]
    rw [hc_summable.tsum_eq_zero_add, norm_add_eq_left (by rw [hnorm_c0]; exact htail), hnorm_c0]
  let u : PadicInt p := ⟨U, hnorm_U.le⟩
  have hu_unit : IsUnit u := by rw [PadicInt.isUnit_iff]; change ‖U‖ = 1; exact hnorm_U
  have hr_pow_7 : r ^ 7 = embHom K ((p : PadicInt p) ^ (t * 7 + 1) * α ^ 7 * η) := by
    rw [hr_def, mul_pow, mul_pow, hπ_eq, ← pow_mul]
    simp only [map_mul, map_pow, embHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_natCast]
    rw [pow_succ]; ring
  have hterm_eq : ∀ q : ℕ,
      (∑ j : Fin 7, embHom K (zInv ^ (4 * j.val) * z ^ ((3 + q * 7 + 1) * j.val))) *
        ((-1 : K) ^ (3 + q * 7) * (p : K) ^ (3 + q * 7) * r ^ (3 + q * 7 + 1) /
          ((3 + q * 7 + 1 : ℕ) : K)) =
        algebraMap (Padic p) K (c q) * (embHom K ((p : PadicInt p) ^ (3 * t + 3)) * (r * π ^ 3)) := by
    intro q
    have hmod : (3 + q * 7) % 7 = 3 := by omega
    rw [hinner_eval (3 + q * 7)]
    simp only [hmod, ↓reduceIte]
    have hr3 : r ^ 3 = embHom K ((p : PadicInt p) ^ (t * 3) * α ^ 3) * π ^ 3 := by
      rw [hr_def, mul_pow, mul_pow, ← pow_mul]
      simp only [map_mul, map_pow, embHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_natCast]
    have hrqe : r ^ (3 + q * 7 + 1) =
        r * (embHom K ((p : PadicInt p) ^ (t * 3) * α ^ 3) *
          embHom K (((p : PadicInt p) ^ (t * 7 + 1) * α ^ 7 * η) ^ q) * π ^ 3) := by
      have hexp : 3 + q * 7 + 1 = 1 + 3 + 7 * q := by ring
      rw [hexp, pow_add, pow_add, pow_one, pow_mul, hr3, hr_pow_7, map_pow]
      ring
    rw [hrqe]
    dsimp only [c, embHom]
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, div_eq_mul_inv, map_mul, map_inv₀, map_pow,
      map_neg, map_one, map_natCast, map_ofNat]
    have hpow_p1 : (p : K) ^ (3 + q * 7) * ((p : K) ^ (t * 3) * ((p : K) ^ (t * 7 + 1)) ^ q) =
        ((p : K) ^ (7 + t * 7 + 1)) ^ q * (p : K) ^ (3 * t + 3) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1; ring
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
    calc (7 : K) * ((-1 : K) ^ (3 + q * 7) * (p : K) ^ (3 + q * 7) *
            (r * ((p : K) ^ (t * 3) * algebraMap (Padic p) K (α : Padic p) ^ 3 *
              (((p : K) ^ (t * 7 + 1)) ^ q * (algebraMap (Padic p) K (α : Padic p) ^ 7) ^ q *
                algebraMap (Padic p) K (η : Padic p) ^ q) * π ^ 3)) *
            ((3 + q * 7 + 1 : ℕ) : K)⁻¹)
        = (-1 : K) ^ (3 + q * 7) * (7 : K) * algebraMap (Padic p) K (α : Padic p) ^ 3 *
            ((p : K) ^ (3 + q * 7) * ((p : K) ^ (t * 3) * ((p : K) ^ (t * 7 + 1)) ^ q)) *
            (algebraMap (Padic p) K (α : Padic p) ^ 7) ^ q * algebraMap (Padic p) K (η : Padic p) ^ q *
            (r * π ^ 3) * ((3 + q * 7 + 1 : ℕ) : K)⁻¹ := by ring
      _ = (-1 : K) ^ (3 + q * 7) * (7 : K) * algebraMap (Padic p) K (α : Padic p) ^ 3 *
            (((p : K) ^ (7 + t * 7 + 1)) ^ q * (p : K) ^ (3 * t + 3)) *
            (algebraMap (Padic p) K (α : Padic p) ^ 7) ^ q * algebraMap (Padic p) K (η : Padic p) ^ q *
            (r * π ^ 3) * ((3 + q * 7 + 1 : ℕ) : K)⁻¹ := by rw [hpow_p1]
      _ = _ := by ring
  have halg_tsum : (∑' q : ℕ, algebraMap (Padic p) K (c q)) = algebraMap (Padic p) K U := by
    have hsm : Summable (fun q : ℕ => algebraMap (Padic p) K (c q)) := by
      refine Summable.of_norm_bounded (g := fun q : ℕ => ((p : ℝ)⁻¹) ^ q)
        (summable_geometric_of_lt_one (inv_nonneg.mpr hp_pos.le)
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt))) (fun q => ?_)
      rw [norm_algMap_eq]
      rcases eq_or_ne q 0 with rfl | hq0
      · rw [hnorm_c0, pow_zero]
      · exact (hnorm_c_q q (Nat.pos_of_ne_zero hq0)).trans (pow_le_pow_of_le_one (inv_nonneg.mpr hp_pos.le)
          (inv_le_one_of_one_le₀ (by exact_mod_cast hp_prime.one_le)) (le_max_right 2 q))
    have ht1 : Filter.Tendsto (fun N => ∑ q ∈ Finset.range N, algebraMap (Padic p) K (c q))
        Filter.atTop (nhds (∑' q : ℕ, algebraMap (Padic p) K (c q))) := hsm.tendsto_sum_tsum_nat
    have ht2 : Filter.Tendsto (fun N => ∑ q ∈ Finset.range N, algebraMap (Padic p) K (c q))
        Filter.atTop (nhds (algebraMap (Padic p) K U)) := by
      have hcomp := ((continuous_algMap_padic (p := p) (K := K)).tendsto U).comp hc_summable.tendsto_sum_tsum_nat
      exact hcomp.congr (fun N => by simp [map_sum])
    exact tendsto_nhds_unique ht1 ht2
  have hdft_eq : (∑ j : Fin 7, embHom K (zInv ^ (4 * j.val)) * tau ((embHom K z) ^ j.val * r)) =
      embHom K u * (embHom K ((p : PadicInt p) ^ (3 * t + 3)) * (r * π ^ 3)) := by
    rw [hswap, tsum_filter_mod7 (m := 3) (fun k hk => by rw [hinner_eval k]; simp [hk])]
    calc ∑' q : ℕ, (∑ j : Fin 7, embHom K (zInv ^ (4 * j.val) * z ^ ((3 + q * 7 + 1) * j.val))) *
            ((-1 : K) ^ (3 + q * 7) * (p : K) ^ (3 + q * 7) * r ^ (3 + q * 7 + 1) /
              ((3 + q * 7 + 1 : ℕ) : K))
        = ∑' q : ℕ, algebraMap (Padic p) K (c q) * (embHom K ((p : PadicInt p) ^ (3 * t + 3)) * (r * π ^ 3)) :=
          tsum_congr hterm_eq
      _ = (∑' q : ℕ, algebraMap (Padic p) K (c q)) * (embHom K ((p : PadicInt p) ^ (3 * t + 3)) * (r * π ^ 3)) :=
          tsum_mul_right
      _ = embHom K u * (embHom K ((p : PadicInt p) ^ (3 * t + 3)) * (r * π ^ 3)) := by rw [halg_tsum]; rfl
  obtain ⟨uInv, huInv⟩ := hu_unit.exists_left_inv
  rw [mem_span_iff]
  refine ⟨fun j => uInv * zInv ^ (4 * j.val), ?_⟩
  calc ∑ j : Fin 7, embHom K (uInv * zInv ^ (4 * j.val)) * tau ((embHom K z) ^ j.val * r)
      = embHom K uInv * ∑ j : Fin 7, embHom K (zInv ^ (4 * j.val)) * tau ((embHom K z) ^ j.val * r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by rw [map_mul, mul_assoc])
    _ = embHom K uInv * (embHom K u * (embHom K ((p : PadicInt p) ^ (3 * t + 3)) * (r * π ^ 3))) := by rw [hdft_eq]
    _ = embHom K (uInv * u) * (embHom K ((p : PadicInt p) ^ (3 * t + 3)) * (r * π ^ 3)) := by rw [← mul_assoc, ← map_mul]
    _ = embHom K ((p : PadicInt p) ^ (3 * t + 3)) * (r * π ^ 3) := by rw [huInv, map_one, one_mul]

end Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit_aux

open Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit_aux in
theorem Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit :
    by
      classical
      exact
        ∀ (p : ℕ) [Fact (Nat.Prime p)],
          ∀ (K : Type) [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
            [CompleteSpace K] [IsUltrametricDist K] [CharZero K],
          let emb := fun (a : PadicInt p) => algebraMap (Padic p) K (a : Padic p)
          let tau := fun (x : K) =>
            (∑' k : ℕ, (-1 : K)^k * ((p : K)*x)^(k+1) / ((k+1 : ℕ) : K)) / (p : K)
          let span := fun (e : ℕ) (f : Fin e → K) => AddSubgroup.closure
            (Set.range (fun a : Fin e → PadicInt p => ∑ j, emb (a j) * f j))
        let theta := fun (q v : K) => ∑' n : ℤ, q^(n*(n+1)/2) * v^(2*n+1)
        ∀ (pi : K) (eta alpha z : PadicInt p) (t : ℕ),
          7 < p → IsUnit eta → IsUnit alpha → IsPrimitiveRoot z 7 →
          pi^7 = (p : K)*emb eta → 0 < ‖pi‖ → ‖pi‖ < 1 →
          (∀ x : K, ‖x‖ ≤ 1 → ∃ a : PadicInt p, ‖x - emb a‖ ≤ ‖pi‖) →
          let r := (p : K)^t * emb alpha * pi
          ∀ (hr : 0 < ‖r‖), ‖r‖ < 1 →
          let q := r^14
          let W := (IsUltrametricDist.closedBall_openAddSubgroup K hr).toAddSubgroup
          let y : Fin 7 → K := fun j => (emb z)^j.val * r
          let R := span 7 (fun j => tau (y j))
          let T := span 7 (fun j => tau (theta q (emb z) / theta q ((y j)^2 * emb z)))
          let U := span 7 (fun j => tau (theta q (y j * emb z) / theta q ((y j)^2 * emb z)))
          let C := R ⊔ T ⊔ U
          (∀ j : Fin 7, theta q ((y j)^2 * emb z) ≠ 0) ∧
            C ≤ W ∧ p^(21*t) ≤ C.relIndex W ∧ C.relIndex W ≤ p^(21*t+3) := by
  classical
  intro p _ K _ _ _ _ _ emb tau span theta pi eta alpha z t hp7 hη hα hz hπ_eq hπ0 hπ1 hres r hr hr1 q W y R T U C
  have hp_prime : p.Prime := Fact.out
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt)
  -- 1. Extract nonvanishing and M-orbit representations of xi2 and u2
  have hdata := theta_series_orbit_data hp7 hη hα hz hπ_eq hπ0 hπ1 (rfl : r = _) hr hr1
  rcases hdata with ⟨hden_ne, ⟨a_xi, hxi1, hxi5, hxi_eval⟩, ⟨a_u, hu0, hu2, hu4, hu6, hu_eval⟩⟩
  -- 2. Apply tau_orbit_mod_p to R (e0 = 1), T (a_xi), U (a_u)
  let a_R : Fin 7 → PadicInt p := fun i => if i.val = 0 then 1 else 0
  have hy_eq_aR : ∀ j : Fin 7, y j = ∑ i : Fin 7, embHom K (a_R i) * (y j) ^ (i.val + 1) := by
    intro j
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 7)]
    · simp [a_R]
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp only [a_R, hi0, ↓reduceIte, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨c_R, _, hcR_eval⟩ := tau_orbit_mod_p hp7 hη hα hz hπ_eq hπ0 hπ1 (rfl : r = _) hr hr1 a_R
  obtain ⟨c_T, hcT_mod, hcT_eval⟩ := tau_orbit_mod_p hp7 hη hα hz hπ_eq hπ0 hπ1 (rfl : r = _) hr hr1 a_xi
  obtain ⟨c_U, hcU_mod, hcU_eval⟩ := tau_orbit_mod_p hp7 hη hα hz hπ_eq hπ0 hπ1 (rfl : r = _) hr hr1 a_u
  have hcT_eq : ∀ j : Fin 7, tau (theta q (emb z) / theta q ((y j) ^ 2 * emb z)) =
      ∑ s : Fin 7, embHom K (c_T s) * (y j) ^ (s.val + 1) := fun j => by
    have h1 : theta q (emb z) / theta q ((y j) ^ 2 * emb z) =
        ∑ s : Fin 7, embHom K (a_xi s) * (y j) ^ (s.val + 1) := hxi_eval j
    rw [h1]
    exact hcT_eval j
  have hcU_eq : ∀ j : Fin 7, tau (theta q (y j * emb z) / theta q ((y j) ^ 2 * emb z)) =
      ∑ s : Fin 7, embHom K (c_U s) * (y j) ^ (s.val + 1) := fun j => by
    have h1 : theta q (y j * emb z) / theta q ((y j) ^ 2 * emb z) =
        ∑ s : Fin 7, embHom K (a_u s) * (y j) ^ (s.val + 1) := hu_eval j
    rw [h1]
    exact hcU_eval j
  have hcR_eq : ∀ j : Fin 7, tau (y j) =
      ∑ s : Fin 7, embHom K (c_R s) * (y j) ^ (s.val + 1) := fun j => by
    conv_lhs => rw [hy_eq_aR j]
    exact hcR_eval j
  -- 3. Define upper diagonal lattice M (index p^(21*t)) and lower diagonal lattice D (index p^(21*t+3))
  let dM : Fin 7 → ℕ := fun m => m.val * t
  let dD : Fin 7 → ℕ := fun m => if m.val = 3 then 3 * t + 3 else m.val * t
  let M : AddSubgroup K := AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt p =>
    ∑ m : Fin 7, embHom K (a m) * (embHom K ((p : PadicInt p) ^ dM m) * (r * pi ^ m.val))))
  let D : AddSubgroup K := AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt p =>
    ∑ m : Fin 7, embHom K (a m) * (embHom K ((p : PadicInt p) ^ dD m) * (r * pi ^ m.val))))
  obtain ⟨hMW, hM_idx⟩ := diag_lattice_relIndex (by norm_num : 0 < 7) hη hπ_eq hπ0 hπ1 hr hres dM
  obtain ⟨hDW, hD_idx⟩ := diag_lattice_relIndex (by norm_num : 0 < 7) hη hπ_eq hπ0 hπ1 hr hres dD
  have hMW' : M ≤ W := hMW
  have hM_idx' : M.relIndex W = p ^ (∑ m : Fin 7, dM m) := hM_idx
  have hD_idx' : D.relIndex W = p ^ (∑ m : Fin 7, dD m) := hD_idx
  -- Helper: r^(m+1) = emb (α^m) * (emb (p^(m*t)) * (r * pi^m))
  have hr_pow_basis : ∀ m : Fin 7,
      r ^ (m.val + 1) = embHom K (alpha ^ m.val) * (embHom K ((p : PadicInt p) ^ (m.val * t)) * (r * pi ^ m.val)) := by
    intro m
    have hrm : r ^ m.val = embHom K ((p : PadicInt p) ^ (m.val * t) * alpha ^ m.val) * pi ^ m.val := by
      dsimp only [r]
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm t m.val]
      simp only [map_mul, map_pow, embHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_natCast]
      rfl
    rw [pow_succ', hrm, map_mul]
    ring
  -- Helper: any M-orbit lies inside M
  have horbit_le_M : ∀ (G : Fin 7 → K) (c : Fin 7 → PadicInt p),
      (∀ j : Fin 7, G j = ∑ s : Fin 7, embHom K (c s) * (y j) ^ (s.val + 1)) →
      span 7 G ≤ M := by
    intro G c hG x hx
    rcases (mem_span_iff G x).mp hx with ⟨a, rfl⟩
    rw [mem_span_iff]
    refine ⟨fun s => (∑ j : Fin 7, a j * c s * z ^ ((s.val + 1) * j.val)) * alpha ^ s.val, ?_⟩
    have hstep : ∀ j : Fin 7, embHom K (a j) * G j =
        ∑ s : Fin 7, embHom K (a j * c s * z ^ ((s.val + 1) * j.val) * alpha ^ s.val) *
          (embHom K ((p : PadicInt p) ^ dM s) * (r * pi ^ s.val)) := by
      intro j
      rw [hG j, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      dsimp only [y, dM]
      have hzpow : ((emb z) ^ j.val) ^ (s.val + 1) = embHom K (z ^ ((s.val + 1) * j.val)) := by
        change ((embHom K z) ^ j.val) ^ (s.val + 1) = _
        rw [← pow_mul, mul_comm j.val (s.val + 1), map_pow]
      rw [mul_pow, hzpow, hr_pow_basis s]
      simp only [map_mul]
      ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [map_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => by simp only [map_mul])
  have hCM : C ≤ M := sup_le (sup_le (horbit_le_M _ c_R hcR_eq) (horbit_le_M _ c_T hcT_eq)) (horbit_le_M _ c_U hcU_eq)
  have hCW : C ≤ W := hCM.trans hMW'
  -- Helper: C is closed under embHom K u * ·
  have hscaleC : ∀ (u : PadicInt p) (x : K), x ∈ C → embHom K u * x ∈ C := by
    have hscale_span : ∀ (F : Fin 7 → K) (u : PadicInt p) (x : K),
        x ∈ span 7 F → embHom K u * x ∈ span 7 F := by
      intro F u x hx
      rcases (mem_span_iff F x).mp hx with ⟨a, rfl⟩
      change embHom K u * ∑ j, embHom K (a j) * F j ∈
        AddSubgroup.closure (Set.range (fun a : Fin 7 → PadicInt p => ∑ j, embHom K (a j) * F j))
      rw [mem_span_iff]
      refine ⟨fun j => u * a j, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by rw [map_mul, mul_assoc])
    intro u x hx
    rw [AddSubgroup.mem_sup] at hx
    rcases hx with ⟨x1, hx1, x2, hx2, rfl⟩
    rw [mul_add]
    refine AddSubgroup.add_mem _ ?_ (AddSubgroup.mem_sup_right (hscale_span _ u x2 hx2))
    rw [AddSubgroup.mem_sup] at hx1
    rcases hx1 with ⟨x11, hx11, x12, hx12, rfl⟩
    rw [mul_add]
    exact AddSubgroup.mem_sup_left (AddSubgroup.add_mem _
      (AddSubgroup.mem_sup_left (hscale_span _ u x11 hx11))
      (AddSubgroup.mem_sup_right (hscale_span _ u x12 hx12)))
  -- 4. Prove D ≤ C by showing each of the 7 basis generators of D lies in C
  have hgen_mem_C : ∀ m : Fin 7,
      embHom K ((p : PadicInt p) ^ dD m) * (r * pi ^ m.val) ∈ C := by
    have hfrom_rpow : ∀ (m : Fin 7), m.val ≠ 3 → r ^ (m.val + 1) ∈ C →
        embHom K ((p : PadicInt p) ^ dD m) * (r * pi ^ m.val) ∈ C := by
      intro m hm3 hmem
      obtain ⟨αInv, hαInv⟩ := (hα.pow m.val).exists_left_inv
      have heq : embHom K ((p : PadicInt p) ^ dD m) * (r * pi ^ m.val) = embHom K αInv * r ^ (m.val + 1) := by
        simp only [dD, hm3, ↓reduceIte]
        rw [hr_pow_basis m]
        calc embHom K ((p : PadicInt p) ^ (m.val * t)) * (r * pi ^ m.val)
            = embHom K (αInv * alpha ^ m.val) * (embHom K ((p : PadicInt p) ^ (m.val * t)) * (r * pi ^ m.val)) := by
                rw [hαInv, map_one, one_mul]
          _ = embHom K αInv * (embHom K (alpha ^ m.val) * (embHom K ((p : PadicInt p) ^ (m.val * t)) * (r * pi ^ m.val))) := by
                rw [map_mul, mul_assoc]
      rw [heq]
      exact hscaleC αInv _ hmem
    intro m
    fin_cases m
    · refine hfrom_rpow ⟨0, by omega⟩ (by norm_num) (AddSubgroup.mem_sup_right ?_)
      exact orbit_dft_proj hp7 hz _ c_U hcU_eq ⟨0, by omega⟩
        (isUnit_of_norm_sub_lt_one hu0 (lt_of_le_of_lt (hcU_mod _) hinv_lt1))
    · refine hfrom_rpow ⟨1, by omega⟩ (by norm_num) (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ?_))
      exact orbit_dft_proj hp7 hz _ c_T hcT_eq ⟨1, by omega⟩
        (isUnit_of_norm_sub_lt_one hxi1 (lt_of_le_of_lt (hcT_mod _) hinv_lt1))
    · refine hfrom_rpow ⟨2, by omega⟩ (by norm_num) (AddSubgroup.mem_sup_right ?_)
      exact orbit_dft_proj hp7 hz _ c_U hcU_eq ⟨2, by omega⟩
        (isUnit_of_norm_sub_lt_one hu2 (lt_of_le_of_lt (hcU_mod _) hinv_lt1))
    · have hR3 := root_orbit_freq4_mem hp7 hη hα hz hπ_eq (rfl : r = _) hr hr1
      exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left hR3)
    · refine hfrom_rpow ⟨4, by omega⟩ (by norm_num) (AddSubgroup.mem_sup_right ?_)
      exact orbit_dft_proj hp7 hz _ c_U hcU_eq ⟨4, by omega⟩
        (isUnit_of_norm_sub_lt_one hu4 (lt_of_le_of_lt (hcU_mod _) hinv_lt1))
    · refine hfrom_rpow ⟨5, by omega⟩ (by norm_num) (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ?_))
      exact orbit_dft_proj hp7 hz _ c_T hcT_eq ⟨5, by omega⟩
        (isUnit_of_norm_sub_lt_one hxi5 (lt_of_le_of_lt (hcT_mod _) hinv_lt1))
    · refine hfrom_rpow ⟨6, by omega⟩ (by norm_num) (AddSubgroup.mem_sup_right ?_)
      exact orbit_dft_proj hp7 hz _ c_U hcU_eq ⟨6, by omega⟩
        (isUnit_of_norm_sub_lt_one hu6 (lt_of_le_of_lt (hcU_mod _) hinv_lt1))
  have hDC : D ≤ C := by
    intro x hx
    rcases (mem_span_iff _ x).mp hx with ⟨a, rfl⟩
    refine AddSubgroup.sum_mem C (fun m _ => hscaleC (a m) _ (hgen_mem_C m))
  -- 5. Sandwich C.relIndex W between M.relIndex W = p^(21*t) and D.relIndex W = p^(21*t+3)
  have hsum_dM : ∑ m : Fin 7, dM m = 21 * t := by
    simp only [dM, Fin.sum_univ_seven]
    change 0 * t + 1 * t + 2 * t + 3 * t + 4 * t + 5 * t + 6 * t = 21 * t
    ring
  have hsum_dD : ∑ m : Fin 7, dD m = 21 * t + 3 := by
    simp only [dD, Fin.sum_univ_seven]
    change 0 * t + 1 * t + 2 * t + (3 * t + 3) + 4 * t + 5 * t + 6 * t = 21 * t + 3
    ring
  rw [hsum_dM] at hM_idx'
  rw [hsum_dD] at hD_idx'
  have hdvd_upper : C.relIndex W ∣ D.relIndex W :=
    AddSubgroup.index_dvd_of_le (AddSubgroup.addSubgroupOf_mono W hDC)
  have hdvd_lower : M.relIndex W ∣ C.relIndex W :=
    AddSubgroup.index_dvd_of_le (AddSubgroup.addSubgroupOf_mono W hCM)
  have hD_pos : 0 < D.relIndex W := by
    rw [hD_idx']
    exact pow_pos hp_prime.pos _
  have hC_pos : 0 < C.relIndex W := Nat.pos_of_dvd_of_pos hdvd_upper hD_pos
  have hupper : C.relIndex W ≤ p ^ (21 * t + 3) := by
    rw [← hD_idx']
    exact Nat.le_of_dvd hD_pos hdvd_upper
  have hlower : p ^ (21 * t) ≤ C.relIndex W := by
    rw [← hM_idx']
    exact Nat.le_of_dvd hC_pos hdvd_lower
  exact ⟨hden_ne, hCW, hlower, hupper⟩

