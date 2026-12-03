import Mathlib
import Conjectures.Goldbach.ZeroTable
import Conjectures.Goldbach.ExplicitFormula

set_option maxHeartbeats 800000

/-!
# P3-补 · 指数和脚手架

P3 的分析核心是 `zeroSum` 的**相位抵消**：

```
Re(x^ρ/ρ) = √x · [cos(γ log x)/2 + γ sin(γ log x)] / (1/4 + γ²)
```

其中 `Σ_γ cos(γ log x)/γ` 型**指数和**是 Büthe `0.94√x` 的来源。

## 本文件提供（可证的基础）

1. `expPhase x γ`：`e^{iγ log x}`
2. `expSum x γs`：`Σ_j e^{iγ_j log x}`
3. `expPhase_norm`：`‖e^{iγ log x}‖ = 1`
4. `expSum_norm_le`：`‖Σ‖ ≤ γs.length`（三角不等式）
5. `expSum_norm_bound_of`：给定界 `B`，`‖Σ‖ ≤ B` 的接口

## 缺什么（诚实记录）

**真正的抵消估计**需要：

```
‖Σ_{γ≤T} e^{iγ log x}‖ ≤ C · T^{1/2+ε}     （Weyl / van der Corput）
```

**需要相位函数的二阶曲率 + van der Corput 引理**，Mathlib 里没有。

**所以本文件只做脚手架，不做抵消估计。**
-/

/-- 指数和的相位：`e^{iγ log x}`。 -/
noncomputable def expPhase (x γ : ℝ) : ℂ :=
  Complex.exp ((γ * Real.log x : ℝ) * Complex.I)

/-- 指数和：`Σ_j e^{iγ_j log x}`。 -/
noncomputable def expSum (x : ℝ) (γs : List ℝ) : ℂ :=
  (γs.map (expPhase x)).sum

/-- `‖e^{iγ log x}‖ = 1`。 -/
theorem expPhase_norm (x γ : ℝ) : ‖expPhase x γ‖ = 1 := by
  unfold expPhase
  rw [Complex.norm_exp]
  simp

/-- **三角不等式**：`‖Σ e^{iγ_j log x}‖ ≤ γs.length`。 -/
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

/-- **指数和的界接口**：若存在 `B` 使得 `‖Σ‖ ≤ B`，则可直接用。

这是 P4 里 `ZeroBound` 的类比：`expSum` 的「待填的界」。 -/
def ExpSumBound (x : ℝ) (γs : List ℝ) (B : ℝ) : Prop :=
  ‖expSum x γs‖ ≤ B

/-- `ExpSumBound` 的平凡实例：`B = length`。 -/
theorem expSumBound_trivial (x : ℝ) (γs : List ℝ) :
    ExpSumBound x γs γs.length :=
  expSum_norm_le x γs

/-- **`ExpSumBound` 关于 `B` 单调**。 -/
theorem expSumBound_mono {x : ℝ} {γs : List ℝ} {B B' : ℝ}
    (h : ExpSumBound x γs B) (hBB : B ≤ B') : ExpSumBound x γs B' :=
  le_trans h hBB

/-- **空指数和为 0**。 -/
theorem expSum_nil (x : ℝ) : expSum x [] = 0 := by
  unfold expSum
  simp

/-- **单点指数和的模长为 1**。 -/
theorem expSum_singleton (x γ : ℝ) : ‖expSum x [γ]‖ = 1 := by
  unfold expSum
  simp [expPhase_norm]

/-- **两个指数和的合并**。 -/
theorem expSum_append (x : ℝ) (gs₁ gs₂ : List ℝ) :
    expSum x (gs₁ ++ gs₂) = expSum x gs₁ + expSum x gs₂ := by
  unfold expSum
  rw [List.map_append, List.sum_append]

/-- **P3 的最终记录**：指数和的可证性质。

**真正的抵消（`‖Σ‖ ≤ C·T^{1/2+ε}`）需要 van der Corput 引理**，
Mathlib 里没有，本文件不证。 -/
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
