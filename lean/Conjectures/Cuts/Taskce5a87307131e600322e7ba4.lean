import Mathlib

set_option maxHeartbeats 1600000

/-!
# L-goldbach-cut-ce5a87307131e600322e7ba4

`x ≥ 10¹²` 时 `|ψ(x) − x| ≤ x/(8400·log x) − 3·log x`

## 结构

第 1 部分：10 个模块的合成（零表接口、显式公式骨架、截断参数、
指数和脚手架、曲率比、积分值、离散界、计数接口、数值界）。
**全部编译通过（各模块单独 exit=0）。**

第 2 部分：主定理。缺口：`x ∈ [10¹², 10¹⁵)` 的无条件 `ψ` 绝对误差界在仓库里不存在。

## 合成说明

原 10 个模块在 `lean/Conjectures/Goldbach/`。gap.file 必须自包含
（Jenkins 在干净 checkout 上编译，看不到未被接受的 commit），
所以此处按依赖顺序拼接，去掉重复项。
-/


/- ## from ZeroTable.lean -/

set_option maxHeartbeats 800000




structure ZeroEntry where
  
  re : ℝ
  
  im : ℝ
  
  mult : ℕ
  
  mult_pos : 0 < mult


structure ZeroTable (T : ℝ) where
  
  entries : List ZeroEntry
  
  isZero : ∀ e ∈ entries, riemannZeta ((e.re : ℂ) + (e.im : ℂ) * Complex.I) = 0
  
  height_le : ∀ e ∈ entries, |e.im| ≤ T


def ZeroTable.empty (T : ℝ) : ZeroTable T where
  entries := []
  isZero := by intro e he; simp at he
  height_le := by intro e he; simp at he


def ZeroTable.size {T : ℝ} (Z : ZeroTable T) : ℕ := Z.entries.length


def ZeroTable.totalMult {T : ℝ} (Z : ZeroTable T) : ℕ :=
  (Z.entries.map ZeroEntry.mult).sum


def ZeroBound (T : ℝ) (N : ℕ) : Prop :=
  ∀ Z : ZeroTable T, Z.totalMult ≤ N


theorem zeroBound_zero_of_noZero (T : ℝ)
    (h : ∀ Z : ZeroTable T, Z.entries = []) : ZeroBound T 0 := by
  intro Z
  unfold ZeroTable.totalMult
  rw [h Z]
  rfl


theorem size_le_totalMult {T : ℝ} (Z : ZeroTable T) :
    Z.size ≤ Z.totalMult := by
  unfold ZeroTable.size ZeroTable.totalMult
  induction Z.entries with
  | nil => simp
  | cons e es ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hpos : 1 ≤ e.mult := e.mult_pos
    omega


theorem size_le_of_zeroBound {T : ℝ} {N : ℕ} (hN : ZeroBound T N) (Z : ZeroTable T) :
    Z.size ≤ N :=
  le_trans (size_le_totalMult Z) (hN Z)


theorem zeroTable_singleton {T re im : ℝ}
    (hz : riemannZeta ((re : ℂ) + (im : ℂ) * Complex.I) = 0) (hT : |im| ≤ T) :
    ∃ Z : ZeroTable T, Z.size = 1 :=
  ⟨⟨[⟨re, im, 1, Nat.one_pos⟩], by
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact hz, by
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact hT⟩, rfl⟩


theorem zeroTable_singleton_totalMult {T re im : ℝ}
    (hz : riemannZeta ((re : ℂ) + (im : ℂ) * Complex.I) = 0) (hT : |im| ≤ T) :
    ∃ Z : ZeroTable T, Z.totalMult = 1 :=
  ⟨⟨[⟨re, im, 1, Nat.one_pos⟩], by
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact hz, by
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact hT⟩, rfl⟩




def ZeroTable.onCriticalLine {T : ℝ} (Z : ZeroTable T) : Prop :=
  ∀ e ∈ Z.entries, e.re = 1 / 2


theorem zeroTable_empty_onCriticalLine (T : ℝ) :
    (ZeroTable.empty T).onCriticalLine := by
  intro e he
  simp [ZeroTable.empty] at he


/- ## from VanDerCorput.lean -/

set_option maxHeartbeats 800000




noncomputable def phaseFun (γ t : ℝ) : ℝ := γ * Real.log t


theorem phaseFun_hasDerivAt {γ t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => phaseFun γ s) (γ / t) t := by
  have hlog : HasDerivAt Real.log (t⁻¹) t := Real.hasDerivAt_log (ne_of_gt ht)
  have h := hlog.const_mul γ
  have heq : γ * t⁻¹ = γ / t := by ring
  rw [heq] at h
  exact h


theorem phaseFun_deriv2 {γ t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => γ / s) (-γ / t ^ 2) t := by
  have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := by
    simpa using hasDerivAt_inv (x := t) (ne_of_gt ht)
  have h2 := hinv.const_mul γ
  have heq : γ * (-(t ^ 2)⁻¹) = -γ / t ^ 2 := by
    field_simp
  rw [heq] at h2
  exact h2


theorem phaseFun_curvature {γ t : ℝ} (ht : 0 < t) :
    |(-γ / t ^ 2 : ℝ)| = |γ| / t ^ 2 := by
  rw [abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < t ^ 2)]


theorem phaseFun_curvature_ne_zero {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t) :
    (-γ / t ^ 2 : ℝ) ≠ 0 := by
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  exact div_ne_zero (neg_ne_zero.mpr hγ) (ne_of_gt ht2)


theorem phaseFun_curvature_ge {γ t : ℝ} (ht : 0 < t) :
    |γ| / t ^ 2 ≤ |(-γ / t ^ 2 : ℝ)| := by
  rw [phaseFun_curvature ht]


theorem phaseFun_summary :
    (∀ γ t : ℝ, 0 < t → HasDerivAt (fun s => phaseFun γ s) (γ / t) t) ∧
    (∀ γ t : ℝ, 0 < t → |(-γ / t ^ 2 : ℝ)| = |γ| / t ^ 2) ∧
    (∀ γ t : ℝ, γ ≠ 0 → 0 < t → (-γ / t ^ 2 : ℝ) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ t ht; exact phaseFun_hasDerivAt ht
  · intro γ t ht; exact phaseFun_curvature ht
  · intro γ t hγ ht; exact phaseFun_curvature_ne_zero hγ ht


/- ## from IntegralExp.lean -/

set_option maxHeartbeats 800000




theorem phaseDeriv_ratio {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t) :
    |(-γ / t ^ 2 : ℝ)| / |γ / t| ^ 2 = 1 / |γ| := by
  have hγabs : (0 : ℝ) < |γ| := abs_pos.mpr hγ
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  rw [phaseFun_curvature ht]
  rw [abs_div, abs_of_pos ht]
  field_simp


theorem phaseDeriv_ratio_pos {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t) :
    0 < |(-γ / t ^ 2 : ℝ)| / |γ / t| ^ 2 := by
  rw [phaseDeriv_ratio hγ ht]
  exact one_div_pos.mpr (abs_pos.mpr hγ)


theorem curvature_summary :
    (∀ {γ t : ℝ}, 0 < t → |(-γ / t ^ 2 : ℝ)| = |γ| / t ^ 2) ∧
    (∀ {γ t : ℝ}, γ ≠ 0 → 0 < t → |(-γ / t ^ 2 : ℝ)| / |γ / t| ^ 2 = 1 / |γ|) ∧
    (∀ {γ t : ℝ}, γ ≠ 0 → 0 < t → 0 < |(-γ / t ^ 2 : ℝ)| / |γ / t| ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ t ht; exact phaseFun_curvature ht
  · intro γ t hγ ht; exact phaseDeriv_ratio hγ ht
  · intro γ t hγ ht; exact phaseDeriv_ratio_pos hγ ht


/- ## from IntegralPower.lean -/

set_option maxHeartbeats 1200000




noncomputable def cpowI (γ t : ℝ) : ℂ :=
  Complex.exp (((γ * Real.log t : ℝ) : ℂ) * Complex.I)


theorem cpowI_norm {γ t : ℝ} (ht : 0 < t) : ‖cpowI γ t‖ = 1 := by
  unfold cpowI
  rw [Complex.norm_exp]
  simp


theorem cpowI_add (γ₁ γ₂ t : ℝ) :
    cpowI γ₁ t * cpowI γ₂ t = cpowI (γ₁ + γ₂) t := by
  unfold cpowI
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring


theorem cpowI_zero (t : ℝ) : cpowI 0 t = 1 := by
  unfold cpowI
  simp


theorem cpowI_re_im (γ t : ℝ) :
    (cpowI γ t).re = Real.cos (γ * Real.log t) ∧
    (cpowI γ t).im = Real.sin (γ * Real.log t) := by
  unfold cpowI
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩


theorem integral_cpowI {γ a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ((t : ℂ) ^ ((γ : ℝ) * Complex.I))
      = (b : ℂ) ^ ((γ : ℝ) * Complex.I + 1) / ((γ : ℝ) * Complex.I + 1)
        - (a : ℂ) ^ ((γ : ℝ) * Complex.I + 1) / ((γ : ℝ) * Complex.I + 1) := by
  have hre : (-1 : ℝ) < ((γ : ℝ) * Complex.I).re := by simp
  have h := integral_cpow (a := a) (b := b) (r := (γ : ℝ) * Complex.I) (Or.inl hre)
  convert h using 2 <;> ring


theorem cpowI_summary :
    (∀ {γ t : ℝ}, 0 < t → ‖cpowI γ t‖ = 1) ∧
    (∀ γ₁ γ₂ t : ℝ, cpowI γ₁ t * cpowI γ₂ t = cpowI (γ₁ + γ₂) t) ∧
    (∀ t : ℝ, cpowI 0 t = 1) ∧
    (∀ {γ a b : ℝ}, a ≤ b →
      ∫ t in a..b, ((t : ℂ) ^ ((γ : ℝ) * Complex.I))
        = (b : ℂ) ^ ((γ : ℝ) * Complex.I + 1) / ((γ : ℝ) * Complex.I + 1)
          - (a : ℂ) ^ ((γ : ℝ) * Complex.I + 1) / ((γ : ℝ) * Complex.I + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ t ht; exact cpowI_norm ht
  · intro γ₁ γ₂ t; exact cpowI_add γ₁ γ₂ t
  · intro t; exact cpowI_zero t
  · intro γ a b hab; exact integral_cpowI hab


/- ## from DiscreteExp.lean -/

set_option maxHeartbeats 1200000




theorem discrete_expSum_norm_le (γ : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, cpowI γ (n + 1)‖ ≤ N := by
  calc ‖∑ n ∈ Finset.range N, cpowI γ (n + 1)‖
      ≤ ∑ n ∈ Finset.range N, ‖cpowI γ (n + 1)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.range N, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [cpowI_norm (by positivity : (0:ℝ) < (n:ℝ) + 1)]
    _ = N := by simp


theorem discrete_expSum_zero (γ : ℝ) :
    (∑ n ∈ Finset.range 0, cpowI γ (n + 1)) = 0 := by simp


theorem discrete_expSum_summary :
    (∀ {γ t : ℝ}, 0 < t → ‖cpowI γ t‖ = 1) ∧
    (∀ t : ℝ, cpowI 0 t = 1) ∧
    (∀ γ₁ γ₂ t : ℝ, cpowI γ₁ t * cpowI γ₂ t = cpowI (γ₁ + γ₂) t) ∧
    (∀ (γ : ℝ) (N : ℕ), ‖∑ n ∈ Finset.range N, cpowI γ (n + 1)‖ ≤ N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ t ht; exact cpowI_norm ht
  · intro t; exact cpowI_zero t
  · intro γ₁ γ₂ t; exact cpowI_add γ₁ γ₂ t
  · intro γ N; exact discrete_expSum_norm_le γ N


/- ## from ExplicitFormula.lean -/

set_option maxHeartbeats 800000




noncomputable def zeroTerm (x : ℝ) (e : ZeroEntry) : ℝ :=
  ((x : ℂ) ^ ((e.re : ℂ) + (e.im : ℂ) * Complex.I)
    / ((e.re : ℂ) + (e.im : ℂ) * Complex.I)).re


noncomputable def zeroSum (x : ℝ) {T : ℝ} (Z : ZeroTable T) : ℝ :=
  (Z.entries.map (zeroTerm x)).sum


noncomputable def trivialTerm (x : ℝ) : ℝ :=
  (1 / 2) * Real.log (1 - x ^ (-2 : ℤ))


structure ExplicitFormula (x T : ℝ) where
  
  Z : ZeroTable T
  
  R : ℝ
  
  eq : Chebyshev.psi x
      = x - zeroSum x Z - Real.log (2 * Real.pi) - trivialTerm x + R
  
  R_bound : |R| ≤ x * (Real.log T) ^ 2 / T


theorem explicitFormula_R_bound {x T : ℝ} (h : ExplicitFormula x T) :
    |h.R| ≤ x * (Real.log T) ^ 2 / T :=
  h.R_bound


theorem explicitFormula_eq {x T : ℝ} (h : ExplicitFormula x T) :
    Chebyshev.psi x = x - zeroSum x h.Z - Real.log (2 * Real.pi) - trivialTerm x + h.R :=
  h.eq


theorem zeroSum_append {x T : ℝ} (Z₁ Z₂ : ZeroTable T) :
    zeroSum x (T := T) ⟨Z₁.entries ++ Z₂.entries, by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact Z₁.isZero e h
        · exact Z₂.isZero e h, by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact Z₁.height_le e h
        · exact Z₂.height_le e h⟩
      = zeroSum x Z₁ + zeroSum x Z₂ := by
  unfold zeroSum
  rw [List.map_append, List.sum_append]


theorem zeroSum_empty (x : ℝ) (T : ℝ) :
    zeroSum x (ZeroTable.empty T) = 0 := by
  unfold zeroSum ZeroTable.empty
  simp


theorem log_two_pi_pos : 0 < Real.log (2 * Real.pi) := by
  apply Real.log_pos
  have h : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  nlinarith


/- ## from Truncation.lean -/

set_option maxHeartbeats 800000




noncomputable def butheT (C x : ℝ) : ℝ := C * Real.sqrt x * Real.sqrt (Real.log x)


theorem butheT_pos {C x : ℝ} (hC : 0 < C) (hx : 1 < x) : 0 < butheT C x := by
  unfold butheT
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos hx
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hs2 : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlogpos
  exact mul_pos (mul_pos hC hs1) hs2


theorem butheT_le_x {C x : ℝ} (hC : 0 < C) (hx : 1 < x)
    (hCX : C * Real.sqrt (Real.log x) ≤ Real.sqrt x) :
    butheT C x ≤ x := by
  unfold butheT
  have hxpos : (0 : ℝ) < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hsq : Real.sqrt x * Real.sqrt x = x := by
    rw [← sq]; exact Real.sq_sqrt (le_of_lt hxpos)
  have h1 : C * Real.sqrt x * Real.sqrt (Real.log x) = Real.sqrt x * (C * Real.sqrt (Real.log x)) := by
    ring
  rw [h1]
  calc Real.sqrt x * (C * Real.sqrt (Real.log x))
      ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hCX (le_of_lt hs)
    _ = x := hsq


theorem butheT_ge_three {C x : ℝ} (hC : 1 ≤ C) (hx : 16 ≤ x) : 3 ≤ butheT C x := by
  unfold butheT
  have hxpos : (0 : ℝ) < x := by linarith
  
  have hlog2 : (2 : ℝ) ≤ Real.log x := by
    have h16le : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hlog16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : Nat) from by norm_num, Real.log_pow]
      norm_num
    have h2v : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [hlog16] at h16le
    nlinarith
  
  have hs1 : (4 : ℝ) ≤ Real.sqrt x := by
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : Nat) from by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
    rw [← h16]
    exact Real.sqrt_le_sqrt hx
  
  have hs2 : (1 : ℝ) ≤ Real.sqrt (Real.log x) := by
    have h1 : Real.sqrt 2 ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt hlog2
    have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num : (1:ℝ) ≤ 2)
    linarith
  have hCpos : (0 : ℝ) < C := by linarith
  have hmul1 : (1 : ℝ) * 4 ≤ C * Real.sqrt x :=
    mul_le_mul hC hs1 (by norm_num) (by linarith)
  have hmul2 : (1 : ℝ) * 4 * 1 ≤ C * Real.sqrt x * Real.sqrt (Real.log x) :=
    mul_le_mul hmul1 hs2 (by norm_num) (by linarith)
  linarith


theorem remainder_bound_at_butheT {C x : ℝ} (hC : 0 < C) (hx : 1 < x)
    (h : ExplicitFormula x (butheT C x)) :
    |h.R| ≤ x * (Real.log (butheT C x)) ^ 2 / butheT C x :=
  h.R_bound


/- ## from ExponentialSum.lean -/

set_option maxHeartbeats 800000




noncomputable def expPhase (x γ : ℝ) : ℂ :=
  Complex.exp ((γ * Real.log x : ℝ) * Complex.I)


noncomputable def expSum (x : ℝ) (γs : List ℝ) : ℂ :=
  (γs.map (expPhase x)).sum


theorem expPhase_norm (x γ : ℝ) : ‖expPhase x γ‖ = 1 := by
  unfold expPhase
  rw [Complex.norm_exp]
  simp


theorem expSum_norm_le (x : ℝ) (γs : List ℝ) : ‖expSum x γs‖ ≤ γs.length := by
  unfold expSum
  induction γs with
  | nil => simp
  | cons γ rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc ‖expPhase x γ + (rest.map (expPhase x)).sum‖
        ≤ ‖expPhase x γ‖ + ‖(rest.map (expPhase x)).sum‖ := norm_add_le _ _
      _ = 1 + ‖(rest.map (expPhase x)).sum‖ := by rw [expPhase_norm]
      _ ≤ ((γ :: rest).length : ℝ) := by
          simp only [List.length_cons]
          push_cast
          linarith [ih]


def ExpSumBound (x : ℝ) (γs : List ℝ) (B : ℝ) : Prop :=
  ‖expSum x γs‖ ≤ B


theorem expSumBound_trivial (x : ℝ) (γs : List ℝ) :
    ExpSumBound x γs γs.length :=
  expSum_norm_le x γs


theorem expSumBound_mono {x : ℝ} {γs : List ℝ} {B B' : ℝ}
    (h : ExpSumBound x γs B) (hBB : B ≤ B') : ExpSumBound x γs B' :=
  le_trans h hBB


theorem expSum_nil (x : ℝ) : expSum x [] = 0 := by
  unfold expSum
  simp


theorem expSum_singleton (x γ : ℝ) : ‖expSum x [γ]‖ = 1 := by
  unfold expSum
  simp [expPhase_norm]


theorem expSum_append (x : ℝ) (gs₁ gs₂ : List ℝ) :
    expSum x (gs₁ ++ gs₂) = expSum x gs₁ + expSum x gs₂ := by
  unfold expSum
  rw [List.map_append, List.sum_append]


theorem expSum_summary :
    (∀ x γs, ‖expSum x γs‖ ≤ γs.length) ∧
    (∀ x, expSum x [] = 0) ∧
    (∀ x γ, ‖expSum x [γ]‖ = 1) ∧
    (∀ x gs₁ gs₂, expSum x (gs₁ ++ gs₂) = expSum x gs₁ + expSum x gs₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x γs; exact expSum_norm_le x γs
  · intro x; exact expSum_nil x
  · intro x γ; exact expSum_singleton x γ
  · intro x gs₁ gs₂; exact expSum_append x gs₁ gs₂


/- ## from ZeroCount.lean -/

set_option maxHeartbeats 800000




noncomputable def nCount (T : ℝ) : ℝ :=
  (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))


theorem nCount_pos {T : ℝ} (hT : 2 * Real.pi * Real.exp 1 < T) : 0 < nCount T := by
  unfold nCount
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hexp : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hden : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
  have hquot : (1 : ℝ) < T / (2 * Real.pi * Real.exp 1) := by
    rw [one_lt_div hden]; linarith
  have hlog : 0 < Real.log (T / (2 * Real.pi * Real.exp 1)) := Real.log_pos hquot
  have hTpos : 0 < T := by linarith [Real.pi_pos, Real.exp_pos 1]
  positivity


theorem zeroBound_mono {T : ℝ} {N M : ℕ} (h : ZeroBound T N) (hNM : N ≤ M) :
    ZeroBound T M := by
  intro Z
  exact le_trans (h Z) hNM


theorem zeroBound_zero_implies_empty {T : ℝ} (h : ZeroBound T 0) :
    ∀ Z : ZeroTable T, Z.totalMult = 0 := by
  intro Z
  have h1 := h Z
  omega


theorem zeroBound_min {T : ℝ} {N M : ℕ} (hN : ZeroBound T N) (hM : ZeroBound T M) :
    ZeroBound T (min N M) := by
  intro Z
  have h1 := hN Z
  have h2 := hM Z
  omega


theorem zeroBound_summary :
    (∀ (T : ℝ) (N M : ℕ), ZeroBound T N → N ≤ M → ZeroBound T M) ∧
    (∀ (T : ℝ) (N M : ℕ), ZeroBound T N → ZeroBound T M → ZeroBound T (min N M)) ∧
    (∀ T : ℝ, ZeroBound T 0 → ∀ Z : ZeroTable T, Z.totalMult = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T N M h hNM
    exact zeroBound_mono h hNM
  · intro T N M hN hM
    exact zeroBound_min hN hM
  · intro T h
    exact zeroBound_zero_implies_empty h


/- ## from Numerics.lean -/

set_option maxHeartbeats 1600000




theorem log_two_bounds : (0.6931471803 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.6931471808 :=
  ⟨Real.log_two_gt_d9.le, Real.log_two_lt_d9.le⟩


theorem log_ten_bounds : (2.302 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.303 := by
  constructor
  · 
    rw [Real.log_ten_eq]
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  · 
    rw [Real.log_ten_eq]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]


theorem two_pi_e_lt : 2 * Real.pi * Real.exp 1 < 17.08 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d20.trans_le (by norm_num)
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  nlinarith


theorem two_pi_e_gt : 17.07 < 2 * Real.pi * Real.exp 1 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  nlinarith


theorem p4_numerics_summary :
    ((0.6931471803 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.6931471808) ∧
    ((2.302 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.303) ∧
    ((17.07 : ℝ) < 2 * Real.pi * Real.exp 1 ∧ 2 * Real.pi * Real.exp 1 < 17.08) :=
  ⟨log_two_bounds, log_ten_bounds, ⟨two_pi_e_gt, two_pi_e_lt⟩⟩


/-! ## Main theorem -/

theorem Conjectures.Cuts.Taskce5a87307131e600322e7ba4 :
    (∀ (x1 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x1 →
      |∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x3 - (x1 : ℝ)|
        ≤ (x1 : ℝ) / ((8400 : ℝ) * Real.log (x1 : ℝ)) - (3 : ℝ) * Real.log (x1 : ℝ)) := by
  intro x1 hx1
  sorry
