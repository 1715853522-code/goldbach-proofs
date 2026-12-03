import Mathlib

set_option maxHeartbeats 1200000

/-!
# P3-6 · 指数和的离散界（平凡版）

## 目标

Büthe 的零点项是 `Σ_{γ≤T} e^{iγ log x}·(√x/ρ)`，需要指数和 `Σ e^{iγ log n}` 的界。

## 本文件提供（可证）

1. **`cpowI`**：`t^{iγ} = exp(iγ log t)`
2. **`cpowI_norm`**：`‖t^{iγ}‖ = 1`（`t > 0`）
3. **`discrete_expSum_norm_le`**：`‖Σ_{n<N} n^{iγ}‖ ≤ N`（**平凡界，三角不等式**）

## 完整界需要什么（诚实记录）

**真正的界**是 `‖Σ_{n≤N} n^{iγ}‖ ≤ (N+2)/|γ| + |γ|(1+log N)`，需要：

1. `‖n^{iγ} - t^{iγ}‖ ≤ |γ|·|log(t/n)|`（`|e^z - 1| ≤ |z|` + 链式法则）
2. 常函数积分与 `∫_n^{n+1}` 的配对（`intervalIntegral` 的 `sum` 版）
3. `Σ_{n≤N} 1/n ≤ 1 + log N`（调和级数界）

**三条都需要 1–2 轮 Lean 调试，本文件只做平凡界。**

## 为什么平凡界也有价值

**它是 van der Corput 的「起点」**：任何非平凡界都必须先有 `‖Σ‖ ≤ N`，
然后通过「积分比较」或「分段」把它压到 `N/|γ|`。

**本文件把起点固定下来。**
-/

/-- `t^{iγ} = exp(iγ log t)`。 -/
noncomputable def cpowI (γ t : ℝ) : ℂ :=
  Complex.exp (((γ * Real.log t : ℝ) : ℂ) * Complex.I)

/-- **模长为 1**：`‖t^{iγ}‖ = 1`（`t > 0`）。 -/
theorem cpowI_norm {γ t : ℝ} (ht : 0 < t) : ‖cpowI γ t‖ = 1 := by
  unfold cpowI
  rw [Complex.norm_exp]
  simp

/-- **`t^0 = 1`**。 -/
theorem cpowI_zero (t : ℝ) : cpowI 0 t = 1 := by
  unfold cpowI
  simp

/-- **加法性**。 -/
theorem cpowI_add (γ₁ γ₂ t : ℝ) :
    cpowI γ₁ t * cpowI γ₂ t = cpowI (γ₁ + γ₂) t := by
  unfold cpowI
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **平凡离散界**：`‖Σ_{n<N} n^{iγ}‖ ≤ N`（三角不等式 + 每项模长 1）。 -/
theorem discrete_expSum_norm_le (γ : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, cpowI γ (n + 1)‖ ≤ N := by
  calc ‖∑ n ∈ Finset.range N, cpowI γ (n + 1)‖
      ≤ ∑ n ∈ Finset.range N, ‖cpowI γ (n + 1)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.range N, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [cpowI_norm (by positivity : (0:ℝ) < (n:ℝ) + 1)]
    _ = N := by simp

/-- **空和为 0**。 -/
theorem discrete_expSum_zero (γ : ℝ) :
    (∑ n ∈ Finset.range 0, cpowI γ (n + 1)) = 0 := by simp

/-- **P3-6 的最终记录**：`cpowI` 的 4 个性质 + 平凡离散界。 -/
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
