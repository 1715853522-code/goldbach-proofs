import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic

namespace Conjectures.JoshiAbc.RedTeamTameRootOrbitIndex_aux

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

lemma tail_val_bound {p e t m q : ℕ} (he : 2 ≤ e) (hep : e < p) (hm : m < e) (hq : 1 ≤ q) :
    multiplicity p (m + q * e + 1) + 2 ≤ q * (e + t * e + 1) := by
  have hp3 : 3 ≤ p := by omega
  have hn_pos : 0 < m + q * e + 1 := by omega
  have hle_top : m + q * e + 1 < (q + 1) * p := by
    have h1 : m + 1 ≤ e := by omega
    have h2 : m + q * e + 1 ≤ (q + 1) * e := by nlinarith
    have h3 : (q + 1) * e < (q + 1) * p := Nat.mul_lt_mul_of_pos_left hep (by omega)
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
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have ihk := ih hk1
        have hexp : 3 * (k + 1) - 1 = (3 * k - 1) + 3 := by omega
        rw [hexp, pow_add]
        have hp3_ge : 27 ≤ p ^ 3 := by
          calc 27 = 3 ^ 3 := by norm_num
            _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
        calc (k + 1 + 1) * p ≤ (k + 1) * p * 27 := by nlinarith
          _ ≤ p ^ (3 * k - 1) * p ^ 3 := Nat.mul_le_mul ihk hp3_ge
  have hlt_pow : m + q * e + 1 < p ^ (3 * q - 1) := lt_of_lt_of_le hle_top (hpow_gt q hq)
  have hdvd : p ^ multiplicity p (m + q * e + 1) ∣ m + q * e + 1 :=
    pow_multiplicity_dvd p (m + q * e + 1)
  have hle_n : p ^ multiplicity p (m + q * e + 1) ≤ m + q * e + 1 := Nat.le_of_dvd hn_pos hdvd
  have hlt_p : p ^ multiplicity p (m + q * e + 1) < p ^ (3 * q - 1) := lt_of_le_of_lt hle_n hlt_pow
  have hv_lt : multiplicity p (m + q * e + 1) < 3 * q - 1 :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).mp hlt_p
  have h3q : 3 * q ≤ q * (e + t * e + 1) := by
    calc 3 * q = q * 3 := by ring
      _ ≤ q * (e + t * e + 1) := Nat.mul_le_mul_left q (by omega)
  omega

lemma tail_val_growth {p e t m q : ℕ} (he : 2 ≤ e) (hep : e < p) (hm : m < e) (hq : 1 ≤ q) :
    multiplicity p (m + q * e + 1) + q ≤ q * (e + t * e + 1) := by
  have hp3 : 3 ≤ p := by omega
  have hn_pos : 0 < m + q * e + 1 := by omega
  have hle_top : m + q * e + 1 < (q + 1) * p := by
    have h1 : m + 1 ≤ e := by omega
    have h2 : m + q * e + 1 ≤ (q + 1) * e := by nlinarith
    have h3 : (q + 1) * e < (q + 1) * p := Nat.mul_lt_mul_of_pos_left hep (by omega)
    omega
  have hpow_gt : ∀ k : ℕ, 1 ≤ k → (k + 1) * p ≤ p ^ (2 * k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [zero_add, mul_one, sq]
        nlinarith
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have ihk := ih hk1
        have hexp : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [hexp, pow_add]
        have hp2_ge : 9 ≤ p ^ 2 := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
        calc (k + 1 + 1) * p ≤ (k + 1) * p * 9 := by nlinarith
          _ ≤ p ^ (2 * k) * p ^ 2 := Nat.mul_le_mul ihk hp2_ge
  have hlt_pow : m + q * e + 1 < p ^ (2 * q) := lt_of_lt_of_le hle_top (hpow_gt q hq)
  have hdvd : p ^ multiplicity p (m + q * e + 1) ∣ m + q * e + 1 :=
    pow_multiplicity_dvd p (m + q * e + 1)
  have hle_n : p ^ multiplicity p (m + q * e + 1) ≤ m + q * e + 1 := Nat.le_of_dvd hn_pos hdvd
  have hv_lt : multiplicity p (m + q * e + 1) < 2 * q :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).mp (lt_of_le_of_lt hle_n hlt_pow)
  have h3q : 3 * q ≤ q * (e + t * e + 1) := by
    calc 3 * q = q * 3 := by ring
      _ ≤ q * (e + t * e + 1) := Nat.mul_le_mul_left q (by omega)
  omega

/-! ### 3. Integral basis `O_K ≃+ (Fin e → PadicInt p)` -/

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

/-! ### 4. Cyclic DFT over `PadicInt p` -/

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

lemma span_dft_eq {p e : ℕ} [Fact p.Prime] (he : 2 ≤ e) (hep : e < p)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    {z : PadicInt p} (hz : IsPrimitiveRoot z e) (f : Fin e → K) :
    let zInv : PadicInt p := z ^ (e - 1)
    let g : Fin e → K := fun m =>
      ∑ j : Fin e, embHom K (zInv ^ ((m.val + 1) * j.val)) * f j
    AddSubgroup.closure (Set.range (fun a : Fin e → PadicInt p => ∑ j, embHom K (a j) * f j)) =
      AddSubgroup.closure (Set.range (fun a : Fin e → PadicInt p => ∑ j, embHom K (a j) * g j)) := by
  intro zInv g
  have he0 : 0 < e := by omega
  have hzz : z * zInv = 1 := by
    dsimp only [zInv]
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e), hz.pow_eq_one]
  have hzz_pow : ∀ n : ℕ, z ^ n * zInv ^ n = 1 := fun n => by
    rw [← mul_pow, hzz, one_pow]
  have hzInv_pow_e : zInv ^ e = 1 := by
    dsimp only [zInv]
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have he_unit : IsUnit (e : PadicInt p) := isUnit_natCast_padicInt he0 hep
  obtain ⟨eInv, heInv⟩ := he_unit.exists_left_inv
  ext x
  rw [mem_span_iff, mem_span_iff]
  constructor
  · rintro ⟨a, rfl⟩
    have hinv_f : ∀ j : Fin e,
        f j = ∑ m : Fin e, embHom K (eInv * z ^ ((m.val + 1) * j.val)) * g m := by
      intro j
      have hsum : ∑ m : Fin e, embHom K (z ^ ((m.val + 1) * j.val)) * g m =
          embHom K (e : PadicInt p) * f j := by
        simp only [g, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ k : Fin e,
            (∑ m : Fin e, embHom K (z ^ ((m.val + 1) * j.val)) *
              (embHom K (zInv ^ ((m.val + 1) * k.val)) * f k)) =
              if k = j then embHom K (e : PadicInt p) * f j else 0 := by
          intro k
          have hrew : (∑ m : Fin e, embHom K (z ^ ((m.val + 1) * j.val)) *
              (embHom K (zInv ^ ((m.val + 1) * k.val)) * f k)) =
              embHom K (∑ m : Fin e, (z ^ j.val * zInv ^ k.val) ^ (m.val + 1)) * f k := by
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            have hpow1 : z ^ ((m.val + 1) * j.val) = (z ^ j.val) ^ (m.val + 1) := by
              rw [← pow_mul, mul_comm]
            have hpow2 : zInv ^ ((m.val + 1) * k.val) = (zInv ^ k.val) ^ (m.val + 1) := by
              rw [mul_comm (m.val + 1) k.val, pow_mul]
            rw [← mul_assoc, ← map_mul, mul_pow, hpow1, hpow2]
          rw [hrew]
          by_cases hkj : k = j
          · subst hkj
            simp [hzz_pow k.val]
          · simp only [hkj, ↓reduceIte]
            let w : PadicInt p := z ^ j.val * zInv ^ k.val
            have hw_ne : w ≠ 1 := by
              intro hw1
              have hmul : z ^ j.val = z ^ k.val := by
                calc z ^ j.val = z ^ j.val * (zInv ^ k.val * z ^ k.val) := by
                      rw [mul_comm (zInv ^ k.val), hzz_pow k.val, mul_one]
                  _ = w * z ^ k.val := by dsimp only [w]; ring
                  _ = z ^ k.val := by rw [hw1, one_mul]
              have hjlt := j.isLt
              have hklt := k.isLt
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt
              · have h1 : z ^ (j.val - k.val) = 1 := by
                  have hadd : k.val + (j.val - k.val) = j.val := by omega
                  have : z ^ k.val * z ^ (j.val - k.val) = z ^ k.val * 1 := by
                    rw [← pow_add, hadd, hmul, mul_one]
                  have hzk_ne : z ^ k.val ≠ 0 := by
                    intro h0
                    have := hzz_pow k.val
                    rw [h0, zero_mul] at this
                    exact zero_ne_one this
                  exact mul_left_cancel₀ hzk_ne this
                have hdvd := hz.dvd_of_pow_eq_one (j.val - k.val) h1
                have hpos : 0 < j.val - k.val := by omega
                have hlt_e : j.val - k.val < e := by omega
                exact Nat.not_dvd_of_pos_of_lt hpos hlt_e hdvd
              · have h1 : z ^ (k.val - j.val) = 1 := by
                  have hadd : j.val + (k.val - j.val) = k.val := by omega
                  have : z ^ j.val * z ^ (k.val - j.val) = z ^ j.val * 1 := by
                    rw [← pow_add, hadd, ← hmul, mul_one]
                  have hzj_ne : z ^ j.val ≠ 0 := by
                    intro h0
                    have := hzz_pow j.val
                    rw [h0, zero_mul] at this
                    exact zero_ne_one this
                  exact mul_left_cancel₀ hzj_ne this
                have hdvd := hz.dvd_of_pow_eq_one (k.val - j.val) h1
                have hpos : 0 < k.val - j.val := by omega
                have hlt_e : k.val - j.val < e := by omega
                exact Nat.not_dvd_of_pos_of_lt hpos hlt_e hdvd
            have hw_pow : w ^ e = 1 := by
              dsimp only [w]
              rw [mul_pow, ← pow_mul, mul_comm j.val, pow_mul, hz.pow_eq_one, one_pow, one_mul,
                ← pow_mul, mul_comm k.val, pow_mul, hzInv_pow_e, one_pow]
            have hsum_w : (∑ m : Fin e, w ^ (m.val + 1)) = 0 := by
              have hmul : (w - 1) * ∑ m : Fin e, w ^ (m.val + 1) = 0 := by
                have hpull : ∑ m : Fin e, w ^ (m.val + 1) = w * ∑ m : Fin e, w ^ m.val := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun m _ => by rw [pow_succ'])
                rw [hpull, ← mul_assoc, mul_comm (w - 1) w, mul_assoc,
                  Fin.sum_univ_eq_sum_range (fun m => w ^ m), mul_comm (w - 1), geom_sum_mul, hw_pow]
                ring
              exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hw_ne)
            rw [hsum_w, map_zero, zero_mul]
        simp_rw [hinner]
        simp
      calc f j = embHom K (1 : PadicInt p) * f j := by rw [map_one, one_mul]
        _ = embHom K (eInv * (e : PadicInt p)) * f j := by rw [heInv]
        _ = embHom K eInv * (embHom K (e : PadicInt p) * f j) := by rw [map_mul, mul_assoc]
        _ = embHom K eInv * ∑ m : Fin e, embHom K (z ^ ((m.val + 1) * j.val)) * g m := by rw [hsum]
        _ = ∑ m : Fin e, embHom K (eInv * z ^ ((m.val + 1) * j.val)) * g m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun m _ => by rw [map_mul, mul_assoc])
    refine ⟨fun m => ∑ j : Fin e, a j * (eInv * z ^ ((m.val + 1) * j.val)), ?_⟩
    calc ∑ m : Fin e, embHom K (∑ j : Fin e, a j * (eInv * z ^ ((m.val + 1) * j.val))) * g m
        = ∑ m : Fin e, ∑ j : Fin e, embHom K (a j) *
            (embHom K (eInv * z ^ ((m.val + 1) * j.val)) * g m) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => by rw [map_mul, mul_assoc])
      _ = ∑ j : Fin e, embHom K (a j) *
            (∑ m : Fin e, embHom K (eInv * z ^ ((m.val + 1) * j.val)) * g m) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])
      _ = ∑ j : Fin e, embHom K (a j) * f j := by
          refine Finset.sum_congr rfl (fun j _ => by rw [hinv_f j])
  · rintro ⟨b, rfl⟩
    refine ⟨fun j => ∑ m : Fin e, b m * zInv ^ ((m.val + 1) * j.val), ?_⟩
    calc ∑ j : Fin e, embHom K (∑ m : Fin e, b m * zInv ^ ((m.val + 1) * j.val)) * f j
        = ∑ j : Fin e, ∑ m : Fin e, embHom K (b m) *
            (embHom K (zInv ^ ((m.val + 1) * j.val)) * f j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun m _ => by rw [map_mul, mul_assoc])
      _ = ∑ m : Fin e, embHom K (b m) * g m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun m _ => by simp only [g, Finset.mul_sum])

/-! ### 5. Diagonalizing the `tau` orbit via cyclic DFT -/

lemma tsum_filter_mod {K : Type*} [NormedAddCommGroup K]
    {e m : ℕ} (he : 0 < e) {F : ℕ → K}
    (hzero : ∀ k : ℕ, k % e ≠ m → F k = 0) :
    (∑' k : ℕ, F k) = ∑' q : ℕ, F (m + q * e) := by
  have hinj : Function.Injective (fun q : ℕ => m + q * e) := fun q₁ q₂ h => by
    have h1 : q₁ * e = q₂ * e := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_right he h1
  refine tsum_eq_tsum_of_ne_zero_bij (fun q => m + q.1 * e) ?_ ?_ ?_
  · intro q₁ q₂ h
    exact Subtype.ext (hinj h)
  · intro k hk
    rw [Function.mem_support] at hk
    have hmod : k % e = m := by
      by_contra hne
      exact hk (hzero k hne)
    have hk_eq : m + (k / e) * e = k := by
      have hdm := Nat.div_add_mod k e
      rw [hmod] at hdm
      linarith
    refine ⟨⟨k / e, ?_⟩, hk_eq⟩
    show F (m + (k / e) * e) ≠ 0
    rwa [hk_eq]
  · intro q
    rfl

lemma dft_tau_diagonal {p e t : ℕ} [Fact p.Prime] (he : 2 ≤ e) (hep : e < p)
    {K : Type*} [NontriviallyNormedField K] [NormedAlgebra (Padic p) K]
    [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
    {π : K} {η α z : PadicInt p} (hη : IsUnit η) (hα : IsUnit α) (hz : IsPrimitiveRoot z e)
    (hπ_eq : π ^ e = (p : K) * embHom K η)
    (hr0 : 0 < ‖(p : K) ^ t * embHom K α * π‖) (hr1 : ‖(p : K) ^ t * embHom K α * π‖ < 1) :
    let r : K := (p : K) ^ t * embHom K α * π
    let tau : K → K := fun x =>
      (∑' k : ℕ, (-1 : K) ^ k * ((p : K) * x) ^ (k + 1) / ((k + 1 : ℕ) : K)) / (p : K)
    let zInv : PadicInt p := z ^ (e - 1)
    ∀ m : Fin e, ∃ u : PadicInt p, IsUnit u ∧
      (∑ j : Fin e, embHom K (zInv ^ ((m.val + 1) * j.val)) * (r⁻¹ * tau (embHom K z ^ j.val * r))) =
        embHom K (u * (p : PadicInt p) ^ (m.val * (t + 1))) * π ^ m.val := by
  intro r tau zInv m
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_ne_K : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp hr0.ne'
  have hzz : z * zInv = 1 := by
    dsimp only [zInv]
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e), hz.pow_eq_one]
  have hz_unit : IsUnit z := ⟨⟨z, zInv, hzz, by rw [mul_comm]; exact hzz⟩, rfl⟩
  have hnorm_z : ‖embHom K z‖ = 1 := by rw [norm_embHom, PadicInt.isUnit_iff.mp hz_unit]
  have hterm_summable : ∀ j : Fin e,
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
  have hterm_eq_single : ∀ (j : Fin e) (k : ℕ),
      embHom K (zInv ^ ((m.val + 1) * j.val)) *
        (r⁻¹ * (((-1 : K) ^ k * ((p : K) * (embHom K z ^ j.val * r)) ^ (k + 1) / ((k + 1 : ℕ) : K)) / (p : K))) =
      embHom K (zInv ^ ((m.val + 1) * j.val) * z ^ ((k + 1) * j.val)) *
        ((-1 : K) ^ k * (p : K) ^ k * r ^ k / ((k + 1 : ℕ) : K)) := by
    intro j k
    have hpow_z : (embHom K z ^ j.val * r) ^ (k + 1) =
        embHom K (z ^ ((k + 1) * j.val)) * (r * r ^ k) := by
      rw [mul_pow, ← pow_mul, mul_comm j.val (k + 1), map_pow, pow_succ']
    rw [mul_pow, hpow_z, pow_succ' (p : K) k, map_mul]
    field_simp [hp_ne_K, hr_ne]
  have hterm_simp : ∀ j : Fin e,
      embHom K (zInv ^ ((m.val + 1) * j.val)) * (r⁻¹ * tau (embHom K z ^ j.val * r)) =
        ∑' k : ℕ, embHom K (zInv ^ ((m.val + 1) * j.val) * z ^ ((k + 1) * j.val)) *
          ((-1 : K) ^ k * (p : K) ^ k * r ^ k / ((k + 1 : ℕ) : K)) := by
    intro j
    dsimp only [tau]
    rw [← tsum_div_const, ← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr (fun k => hterm_eq_single j k)
  have hsum_j_summable : ∀ j : Fin e,
      Summable (fun k : ℕ => embHom K (zInv ^ ((m.val + 1) * j.val) * z ^ ((k + 1) * j.val)) *
        ((-1 : K) ^ k * (p : K) ^ k * r ^ k / ((k + 1 : ℕ) : K))) := by
    intro j
    have h1 := (((hterm_summable j).div_const (p : K)).mul_left r⁻¹).mul_left (embHom K (zInv ^ ((m.val + 1) * j.val)))
    exact h1.congr (fun k => hterm_eq_single j k)
  have hswap : (∑ j : Fin e, embHom K (zInv ^ ((m.val + 1) * j.val)) * (r⁻¹ * tau (embHom K z ^ j.val * r))) =
      ∑' k : ℕ, (∑ j : Fin e, embHom K (zInv ^ ((m.val + 1) * j.val) * z ^ ((k + 1) * j.val))) *
        ((-1 : K) ^ k * (p : K) ^ k * r ^ k / ((k + 1 : ℕ) : K)) := by
    calc (∑ j : Fin e, embHom K (zInv ^ ((m.val + 1) * j.val)) * (r⁻¹ * tau (embHom K z ^ j.val * r)))
        = ∑ j : Fin e, ∑' k : ℕ, embHom K (zInv ^ ((m.val + 1) * j.val) * z ^ ((k + 1) * j.val)) *
            ((-1 : K) ^ k * (p : K) ^ k * r ^ k / ((k + 1 : ℕ) : K)) :=
          Finset.sum_congr rfl (fun j _ => hterm_simp j)
      _ = ∑' k : ℕ, ∑ j : Fin e, embHom K (zInv ^ ((m.val + 1) * j.val) * z ^ ((k + 1) * j.val)) *
            ((-1 : K) ^ k * (p : K) ^ k * r ^ k / ((k + 1 : ℕ) : K)) :=
          (Summable.tsum_finsetSum (fun j _ => hsum_j_summable j)).symm
      _ = _ := tsum_congr (fun k => by rw [Finset.sum_mul])
  have hinner_eval : ∀ k : ℕ,
      (∑ j : Fin e, embHom K (zInv ^ ((m.val + 1) * j.val) * z ^ ((k + 1) * j.val))) =
        if k % e = m.val then embHom K (e : PadicInt p) else 0 := by
    intro k
    rw [← map_sum]
    have hmlt := m.isLt
    have hle_e : m.val ≤ k + e * (m.val + 1) := by nlinarith
    have hcoeff : (∑ j : Fin e, zInv ^ ((m.val + 1) * j.val) * z ^ ((k + 1) * j.val)) =
        ∑ j : Fin e, (z ^ (k + e * (m.val + 1) - m.val)) ^ j.val := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hsub : (m.val + 1) + (k + e * (m.val + 1) - m.val) = (k + 1) + e * (m.val + 1) := by
        have : m.val + (k + e * (m.val + 1) - m.val) = k + e * (m.val + 1) :=
          Nat.add_sub_cancel' hle_e
        linarith
      have hpow_eq : zInv ^ (m.val + 1) * z ^ (k + 1) = z ^ (k + e * (m.val + 1) - m.val) := by
        calc zInv ^ (m.val + 1) * z ^ (k + 1)
            = zInv ^ (m.val + 1) * (z ^ (k + 1) * (z ^ e) ^ (m.val + 1)) := by
                rw [hz.pow_eq_one, one_pow, mul_one]
          _ = zInv ^ (m.val + 1) * z ^ ((k + 1) + e * (m.val + 1)) := by
                rw [← pow_mul z e (m.val + 1), ← pow_add]
          _ = zInv ^ (m.val + 1) * (z ^ (m.val + 1) * z ^ (k + e * (m.val + 1) - m.val)) := by
                rw [← pow_add, hsub]
          _ = (zInv * z) ^ (m.val + 1) * z ^ (k + e * (m.val + 1) - m.val) := by
                rw [mul_pow]; ring
          _ = z ^ (k + e * (m.val + 1) - m.val) := by
                rw [mul_comm zInv z, hzz, one_pow, one_mul]
      calc zInv ^ ((m.val + 1) * j.val) * z ^ ((k + 1) * j.val)
          = (zInv ^ (m.val + 1) * z ^ (k + 1)) ^ j.val := by
              have h1 : zInv ^ ((m.val + 1) * j.val) = (zInv ^ (m.val + 1)) ^ j.val := pow_mul _ _ _
              have h2 : z ^ ((k + 1) * j.val) = (z ^ (k + 1)) ^ j.val := pow_mul _ _ _
              rw [h1, h2, ← mul_pow]
        _ = (z ^ (k + e * (m.val + 1) - m.val)) ^ j.val := by rw [hpow_eq]
    rw [hcoeff, prim_root_sum_eq hz]
    have hdiv_iff : e ∣ (k + e * (m.val + 1) - m.val) ↔ k % e = m.val := by
      constructor
      · intro hd
        have h1 : (k + e * (m.val + 1) - m.val) % e = 0 := Nat.mod_eq_zero_of_dvd hd
        have h2 : (k + e * (m.val + 1)) % e = k % e := by simp [Nat.add_mul_mod_self_left]
        have h3 : (k + e * (m.val + 1) - m.val + m.val) % e = k % e := by
          rwa [Nat.sub_add_cancel hle_e]
        rw [Nat.add_mod, h1, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hmlt] at h3
        exact h3.symm
      · intro hmod
        rw [Nat.dvd_iff_mod_eq_zero]
        have hkd : k = e * (k / e) + m.val := by
          have := Nat.div_add_mod k e
          rw [hmod] at this
          linarith
        have heq : k + e * (m.val + 1) - m.val = e * (k / e + m.val + 1) := by
          have htmp : k + e * (m.val + 1) = e * (k / e + m.val + 1) + m.val := by
            conv_lhs => rw [hkd]
            ring
          rw [htmp]
          exact Nat.add_sub_cancel _ _
        rw [heq, Nat.mul_mod_right]
    by_cases hmod : k % e = m.val
    · have hd := hdiv_iff.mpr hmod
      simp [hd, hmod]
    · simp only [hmod, ↓reduceIte]
      have hnd : ¬ e ∣ (k + e * (m.val + 1) - m.val) := fun hd => hmod (hdiv_iff.mp hd)
      simp [hnd]
  rw [hswap, tsum_filter_mod (m := m.val) (by omega : 0 < e) (fun k hk => by
    rw [hinner_eval k]; simp [hk])]
  let c : ℕ → Padic p := fun q =>
    (-1 : Padic p) ^ (m.val + q * e) * (e : Padic p) * ((α : Padic p) ^ m.val) *
      (((p : Padic p) ^ (e + t * e + 1) * (α : Padic p) ^ e * (η : Padic p)) ^ q) /
      ((m.val + q * e + 1 : ℕ) : Padic p)
  have hnorm_alpha_p : ‖(α : Padic p)‖ = 1 := by
    rw [PadicInt.norm_coe, PadicInt.isUnit_iff.mp hα]
  have hnorm_eta_p : ‖(η : Padic p)‖ = 1 := by
    rw [PadicInt.norm_coe, PadicInt.isUnit_iff.mp hη]
  have hnorm_e_p : ‖(e : Padic p)‖ = 1 := by
    have := isUnit_natCast_padicInt (p := p) (by omega : 0 < e) hep
    rw [PadicInt.isUnit_iff] at this
    simpa [PadicInt.norm_coe] using this
  have hnorm_c0 : ‖c 0‖ = 1 := by
    dsimp only [c]
    have hden_unit := isUnit_natCast_padicInt (p := p) (by omega : 0 < m.val + 1) (by omega : m.val + 1 < p)
    have hden_norm : ‖((m.val + 1 : ℕ) : Padic p)‖ = 1 := by
      change ‖(((m.val + 1 : ℕ) : PadicInt p) : Padic p)‖ = 1
      rw [PadicInt.norm_coe, PadicInt.isUnit_iff.mp hden_unit]
    simp only [zero_mul, add_zero, pow_zero, mul_one, norm_div, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, hnorm_e_p, hnorm_alpha_p, hden_norm, div_one]
  have hnorm_c_q : ∀ q : ℕ, 1 ≤ q → ‖c q‖ ≤ ((p : ℝ)⁻¹) ^ max 2 q := by
    intro q hq
    dsimp only [c]
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      hnorm_e_p, one_mul, norm_pow, hnorm_alpha_p, one_pow, one_mul,
      norm_pow, norm_mul, norm_mul, norm_pow, Padic.norm_p, norm_pow, hnorm_alpha_p, one_pow, mul_one,
      hnorm_eta_p, mul_one, ← pow_mul, mul_comm (e + t * e + 1) q,
      norm_natCast_padic (by omega : m.val + q * e + 1 ≠ 0)]
    have hb1 := tail_val_bound (t := t) he hep m.isLt hq
    have hb2 := tail_val_growth (t := t) he hep m.isLt hq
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
  have htail_norm : ‖∑' q : ℕ, c (q + 1)‖ < 1 := by
    have hts : Summable (fun q : ℕ => c (q + 1)) := hc_summable.comp_injective Nat.succ_injective
    have hle : ‖∑' q : ℕ, c (q + 1)‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
      refine norm_tsum_nat_le (pow_nonneg (inv_nonneg.mpr hp_pos.le) 2) hts (fun q => ?_)
      exact (hnorm_c_q (q + 1) (by omega)).trans (pow_le_pow_of_le_one (inv_nonneg.mpr hp_pos.le)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hp_prime.one_le)) (le_max_left 2 (q + 1)))
    have hlt1 : ((p : ℝ)⁻¹) ^ 2 < 1 :=
      pow_lt_one₀ (inv_nonneg.mpr hp_pos.le) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt)) (by norm_num)
    exact lt_of_le_of_lt hle hlt1
  have hnorm_U : ‖U‖ = 1 := by
    dsimp only [U]
    rw [hc_summable.tsum_eq_zero_add]
    rw [norm_add_eq_left (by rw [hnorm_c0]; exact htail_norm), hnorm_c0]
  let u : PadicInt p := ⟨U, hnorm_U.le⟩
  have hu_unit : IsUnit u := by
    rw [PadicInt.isUnit_iff]
    change ‖U‖ = 1
    exact hnorm_U
  have hr_pow_e : r ^ e = embHom K ((p : PadicInt p) ^ (t * e + 1) * α ^ e * η) := by
    dsimp only [r]
    rw [mul_pow, mul_pow, hπ_eq, ← pow_mul]
    simp only [map_mul, map_pow, embHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_natCast]
    rw [pow_succ]
    ring
  have hterm_eq : ∀ q : ℕ,
      (∑ j : Fin e, embHom K (zInv ^ ((m.val + 1) * j.val) * z ^ ((m.val + q * e + 1) * j.val))) *
        ((-1 : K) ^ (m.val + q * e) * (p : K) ^ (m.val + q * e) * r ^ (m.val + q * e) /
          ((m.val + q * e + 1 : ℕ) : K)) =
        algebraMap (Padic p) K (c q) * (embHom K ((p : PadicInt p) ^ (m.val * (t + 1))) * π ^ m.val) := by
    intro q
    have hmod : (m.val + q * e) % e = m.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.isLt]
    rw [hinner_eval (m.val + q * e)]
    simp only [hmod, ↓reduceIte]
    have hrm : r ^ m.val = embHom K ((p : PadicInt p) ^ (t * m.val) * α ^ m.val) * π ^ m.val := by
      dsimp only [r]
      rw [mul_pow, mul_pow, ← pow_mul]
      simp only [map_mul, map_pow, embHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_natCast]
    have hrqe : r ^ (m.val + q * e) =
        embHom K ((p : PadicInt p) ^ (t * m.val) * α ^ m.val) *
          embHom K (((p : PadicInt p) ^ (t * e + 1) * α ^ e * η) ^ q) * π ^ m.val := by
      rw [pow_add, mul_comm q e, pow_mul, hrm, hr_pow_e, map_pow]
      ring
    rw [hrqe]
    dsimp only [c, embHom]
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_div₀, map_mul, map_pow,
      map_neg, map_one, map_natCast]
    have hpow_p1 : (p : K) ^ (m.val + q * e) * ((p : K) ^ (t * m.val) * ((p : K) ^ (t * e + 1)) ^ q) =
        ((p : K) ^ (e + t * e + 1)) ^ q * (p : K) ^ (m.val * (t + 1)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      ring
    simp only [div_eq_mul_inv]
    have hα_eq : algebraMap (Padic p) K (α : Padic p) = embHom K α := rfl
    have hη_eq : algebraMap (Padic p) K (η : Padic p) = embHom K η := rfl
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
    calc (e : K) * ((-1 : K) ^ (m.val + q * e) * (p : K) ^ (m.val + q * e) *
            ((p : K) ^ (t * m.val) * algebraMap (Padic p) K (α : Padic p) ^ m.val *
              (((p : K) ^ (t * e + 1)) ^ q * (algebraMap (Padic p) K (α : Padic p) ^ e) ^ q *
                algebraMap (Padic p) K (η : Padic p) ^ q) * π ^ m.val) *
            ((m.val + q * e + 1 : ℕ) : K)⁻¹)
        = (-1 : K) ^ (m.val + q * e) * (e : K) * algebraMap (Padic p) K (α : Padic p) ^ m.val *
            ((p : K) ^ (m.val + q * e) * ((p : K) ^ (t * m.val) * ((p : K) ^ (t * e + 1)) ^ q)) *
            (algebraMap (Padic p) K (α : Padic p) ^ e) ^ q * algebraMap (Padic p) K (η : Padic p) ^ q *
            π ^ m.val * ((m.val + q * e + 1 : ℕ) : K)⁻¹ := by ring
      _ = (-1 : K) ^ (m.val + q * e) * (e : K) * algebraMap (Padic p) K (α : Padic p) ^ m.val *
            (((p : K) ^ (e + t * e + 1)) ^ q * (p : K) ^ (m.val * (t + 1))) *
            (algebraMap (Padic p) K (α : Padic p) ^ e) ^ q * algebraMap (Padic p) K (η : Padic p) ^ q *
            π ^ m.val * ((m.val + q * e + 1 : ℕ) : K)⁻¹ := by rw [hpow_p1]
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
  refine ⟨u, hu_unit, ?_⟩
  calc ∑' q : ℕ, (∑ j : Fin e, embHom K (zInv ^ ((m.val + 1) * j.val) * z ^ ((m.val + q * e + 1) * j.val))) *
          ((-1 : K) ^ (m.val + q * e) * (p : K) ^ (m.val + q * e) * r ^ (m.val + q * e) /
            ((m.val + q * e + 1 : ℕ) : K))
      = ∑' q : ℕ, algebraMap (Padic p) K (c q) * (embHom K ((p : PadicInt p) ^ (m.val * (t + 1))) * π ^ m.val) :=
        tsum_congr hterm_eq
    _ = (∑' q : ℕ, algebraMap (Padic p) K (c q)) * (embHom K ((p : PadicInt p) ^ (m.val * (t + 1))) * π ^ m.val) :=
        tsum_mul_right
    _ = algebraMap (Padic p) K U * (embHom K ((p : PadicInt p) ^ (m.val * (t + 1))) * π ^ m.val) := by
        rw [halg_tsum]
    _ = embHom K (u * (p : PadicInt p) ^ (m.val * (t + 1))) * π ^ m.val := by
        rw [map_mul, mul_assoc]
        rfl

/-! ### 6. Subgroup index computation -/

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

end Conjectures.JoshiAbc.RedTeamTameRootOrbitIndex_aux

open Conjectures.JoshiAbc.RedTeamTameRootOrbitIndex_aux in
theorem Conjectures.JoshiAbc.RedTeamTameRootOrbitIndex :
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
        ∀ (e : ℕ) (pi : K) (eta alpha z : PadicInt p) (t : ℕ),
          2 ≤ e → e < p → IsUnit eta → IsUnit alpha → IsPrimitiveRoot z e →
          pi^e = (p : K)*emb eta → 0 < ‖pi‖ → ‖pi‖ < 1 →
          (∀ x : K, ‖x‖ ≤ 1 → ∃ a : PadicInt p, ‖x - emb a‖ ≤ ‖pi‖) →
          let r := (p : K)^t * emb alpha * pi
          ∀ (hr : 0 < ‖r‖), ‖r‖ < 1 →
          let W := (IsUltrametricDist.closedBall_openAddSubgroup K hr).toAddSubgroup
          let C := span e (fun j => tau ((emb z)^j.val * r))
          C ≤ W ∧ C.relIndex W = p^(e*(e-1)/2*(t+1)) := by
  classical
  intro p _ K _ _ _ _ _ emb tau span e pi eta alpha z t he hep hη hα hz hπ_eq hπ0 hπ1 hres r hr hr1 W C
  have he0 : 0 < e := by omega
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp hr.ne'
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
      have hx' : ‖x‖ ≤ ‖r‖ := (mem_closedBallSub hr).mp hx
      change ‖r⁻¹ * x‖ ≤ 1
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ hr, mul_one]
      exact hx'
    · intro hy
      refine ⟨r * y, ?_, ?_⟩
      · change r * y ∈ closedBallSub (‖r‖) hr
        rw [mem_closedBallSub, norm_mul]
        calc ‖r‖ * ‖y‖ ≤ ‖r‖ * 1 := mul_le_mul_of_nonneg_left hy hr.le
          _ = ‖r‖ := mul_one _
      · change r⁻¹ * (r * y) = y
        rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
  let f : Fin e → K := fun j => r⁻¹ * tau ((emb z) ^ j.val * r)
  have hC_map : C.map μ.toAddMonoidHom =
      AddSubgroup.closure (Set.range (fun a : Fin e → PadicInt p => ∑ j, embHom K (a j) * f j)) := by
    ext y
    simp only [AddSubgroup.mem_map]
    rw [mem_span_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : ∃ a : Fin e → PadicInt p, ∑ j, embHom K (a j) * tau ((emb z) ^ j.val * r) = x :=
        (mem_span_iff (fun j => tau ((emb z) ^ j.val * r)) x).mp hx
      rcases hx' with ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      change ∑ j : Fin e, embHom K (a j) * (r⁻¹ * tau ((emb z) ^ j.val * r)) =
        r⁻¹ * ∑ j : Fin e, embHom K (a j) * tau ((emb z) ^ j.val * r)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    · rintro ⟨a, rfl⟩
      refine ⟨∑ j : Fin e, embHom K (a j) * tau ((emb z) ^ j.val * r), ?_, ?_⟩
      · exact (mem_span_iff (fun j => tau ((emb z) ^ j.val * r)) _).mpr ⟨a, rfl⟩
      · change r⁻¹ * ∑ j : Fin e, embHom K (a j) * tau ((emb z) ^ j.val * r) =
          ∑ j : Fin e, embHom K (a j) * (r⁻¹ * tau ((emb z) ^ j.val * r))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
  let zInv : PadicInt p := z ^ (e - 1)
  let g : Fin e → K := fun m => ∑ j : Fin e, embHom K (zInv ^ ((m.val + 1) * j.val)) * f j
  have hdft := span_dft_eq he hep hz f
  have hdiag := dft_tau_diagonal he hep hη hα hz hπ_eq hr hr1
  choose u hu_unit hg_eq using hdiag
  let d : Fin e → ℕ := fun m => m.val * (t + 1)
  let h : Fin e → K := fun m => embHom K ((p : PadicInt p) ^ d m) * pi ^ m.val
  have hC_diag : C.map μ.toAddMonoidHom =
      AddSubgroup.closure (Set.range (fun a : Fin e → PadicInt p => ∑ m, embHom K (a m) * h m)) := by
    rw [hC_map, hdft]
    ext y
    rw [mem_span_iff, mem_span_iff]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨fun m => a m * u m, ?_⟩
      refine Finset.sum_congr rfl (fun m _ => ?_)
      change embHom K (a m * u m) * h m = embHom K (a m) * g m
      have hgm : g m = embHom K (u m * (p : PadicInt p) ^ d m) * pi ^ m.val := hg_eq m
      rw [hgm]
      dsimp only [h]
      rw [map_mul, map_mul]
      ring
    · rintro ⟨a, rfl⟩
      choose uInv huInv using fun m => (hu_unit m).exists_right_inv
      refine ⟨fun m => a m * uInv m, ?_⟩
      refine Finset.sum_congr rfl (fun m _ => ?_)
      change embHom K (a m * uInv m) * g m = embHom K (a m) * h m
      have hgm : g m = embHom K (u m * (p : PadicInt p) ^ d m) * pi ^ m.val := hg_eq m
      rw [hgm]
      dsimp only [h]
      calc embHom K (a m * uInv m) * (embHom K (u m * (p : PadicInt p) ^ d m) * pi ^ m.val)
          = embHom K (a m * (u m * uInv m)) * (embHom K ((p : PadicInt p) ^ d m) * pi ^ m.val) := by
              simp only [map_mul]; ring
        _ = embHom K (a m) * (embHom K ((p : PadicInt p) ^ d m) * pi ^ m.val) := by
              rw [huInv m, mul_one]
  have hC_map_le : C.map μ.toAddMonoidHom ≤ closedBallSub (1 : ℝ) zero_lt_one (K := K) := by
    rw [hC_diag]
    intro y hy
    rcases (mem_span_iff h y).mp hy with ⟨a, rfl⟩
    rw [mem_closedBallSub]
    refine norm_finset_sum_le _ _ _ zero_le_one (fun m _ => ?_)
    dsimp only [h]
    rw [norm_mul, norm_mul, norm_embHom, norm_embHom, norm_pow (a := pi)]
    have h1 : ‖a m‖ ≤ 1 := PadicInt.norm_le_one _
    have h2 : ‖(p : PadicInt p) ^ d m‖ ≤ 1 := PadicInt.norm_le_one _
    have h3 : ‖pi‖ ^ m.val ≤ 1 := pow_le_one₀ hπ0.le hπ1.le
    calc ‖a m‖ * (‖(p : PadicInt p) ^ d m‖ * ‖pi‖ ^ m.val)
        ≤ 1 * (1 * 1) := mul_le_mul h1 (mul_le_mul h2 h3 (pow_nonneg hπ0.le _) zero_le_one)
            (mul_nonneg (norm_nonneg _) (pow_nonneg hπ0.le _)) zero_le_one
      _ = 1 := by norm_num
  have hCW : C ≤ W := by
    intro x hx
    have h1 : μ x ∈ W.map μ.toAddMonoidHom := by
      rw [hW_map]
      exact hC_map_le ⟨x, hx, rfl⟩
    rcases h1 with ⟨x', hx', hxx'⟩
    rwa [← μ.injective hxx']
  let coordEquiv : (Fin e → PadicInt p) ≃+ closedBallSub (1 : ℝ) zero_lt_one (K := K) :=
    AddEquiv.ofBijective (piCoordAddHom hπ0 hπ1) (piCoordAddHom_bijective he0 hη hπ_eq hπ0 hπ1 hres)
  let ψ : (Fin e → PadicInt p) →+ ((m : Fin e) → ZMod (p ^ d m)) :=
    { toFun := fun a m => PadicInt.toZModPow (d m) (a m)
      map_zero' := by ext m; simp
      map_add' := fun a b => by ext m; simp }
  have hψ_surj : Function.Surjective ψ := fun y => by
    choose a ha using fun m => toZModPow_surj (p := p) (d m) (y m)
    exact ⟨a, funext ha⟩
  have hker_map : ψ.ker.map coordEquiv.toAddMonoidHom =
      (C.map μ.toAddMonoidHom).addSubgroupOf (closedBallSub (1 : ℝ) zero_lt_one (K := K)) := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨a, ha, heq⟩
      have hy_eq : ∑ m : Fin e, embHom K (a m) * pi ^ m.val = y := congrArg Subtype.val heq
      change y ∈ C.map μ.toAddMonoidHom
      rw [hC_diag, mem_span_iff]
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
    · intro hyC
      change y ∈ C.map μ.toAddMonoidHom at hyC
      rw [hC_diag, mem_span_iff] at hyC
      rcases hyC with ⟨b, hb⟩
      let a : Fin e → PadicInt p := fun m => (p : PadicInt p) ^ d m * b m
      refine ⟨a, ?_, ?_⟩
      · ext m
        change PadicInt.toZModPow (d m) ((p : PadicInt p) ^ d m * b m) = 0
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
      · ext
        change ∑ m : Fin e, embHom K ((p : PadicInt p) ^ d m * b m) * pi ^ m.val = y
        rw [← hb]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        dsimp only [h]
        rw [map_mul]
        ring
  have hrel : C.relIndex W = p ^ (e * (e - 1) / 2 * (t + 1)) := by
    rw [relIndex_map_equiv μ C W, hW_map, AddSubgroup.relIndex, AddSubgroup.index]
    have hq1 : ((Fin e → PadicInt p) ⧸ ψ.ker) ≃+
        (closedBallSub (1 : ℝ) zero_lt_one (K := K) ⧸
          (C.map μ.toAddMonoidHom).addSubgroupOf (closedBallSub (1 : ℝ) zero_lt_one (K := K))) :=
      QuotientAddGroup.congr ψ.ker _ coordEquiv hker_map
    have hq2 : ((Fin e → PadicInt p) ⧸ ψ.ker) ≃+ ((m : Fin e) → ZMod (p ^ d m)) :=
      QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj
    rw [← Nat.card_congr hq1.toEquiv, Nat.card_congr hq2.toEquiv, card_pi_zmod_pow d]
    congr 1
    dsimp only [d]
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
  exact ⟨hCW, hrel⟩
