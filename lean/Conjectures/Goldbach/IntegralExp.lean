import Mathlib

set_option maxHeartbeats 800000

/-!
# P3-4 · 曲率比恒等式（van der Corput 的 `λ^{-1/2}` 来源）

## 核心恒等式

取 `f(t) = γ log t`（指数和的相位）：

```
f'(t)  = γ/t
f''(t) = -γ/t²
```

**关键比值**：

```
|f''(t)| / |f'(t)|² = (|γ|/t²) / (|γ|/t)² = 1/|γ|
```

**这是常数！不依赖 `t`。**

## 为什么这是 van der Corput 的核心

van der Corput 的分部积分给出：

```
‖∫_a^b e^{if(t)} dt‖ ≤ 2/λ + ∫_a^b |f''|/|f'|²    （λ = min |f'|）
```

对 `f = γ log t`：
* `λ = |γ|/b`（`f'` 递减，最小值在 `b`）
* `∫|f''|/|f'|² = (b-a)/|γ|`

**所以**：

```
‖∫_a^b e^{iγ log t} dt‖ ≤ 2b/|γ| + (b-a)/|γ| ≤ 3b/|γ|
```

**这就是 `λ^{-1/2}` 型界的来源**（取 `γ ≈ √T` 时）。

## 本文件提供

1. `phaseFun_curvature`：`|f''| = |γ|/t²`
2. **`phaseDeriv_ratio`**：`|f''|/|f'|² = 1/|γ|`（关键！）
3. `phaseDeriv_ratio_pos`：`γ ≠ 0` 时该比值正

**不做**：完整的分部积分估计（需要 `intervalIntegral.integration_by_parts` 的复杂应用）。
-/

/-- **曲率公式**：`|f''(t)| = |γ|/t²`。 -/
theorem phaseFun_curvature {γ t : ℝ} (ht : 0 < t) :
    |(-γ / t ^ 2 : ℝ)| = |γ| / t ^ 2 := by
  rw [abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < t ^ 2)]

/-- **关键恒等式**：`|f''(t)| / |f'(t)|² = 1/|γ|`（`γ ≠ 0`，`t > 0`）。

`f(t) = γ log t`，`f'(t) = γ/t`，`f''(t) = -γ/t²`。

**这是 van der Corput 定理里 `λ^{-1/2}` 的来源**：
第二项 `∫|f''|/|f'|² = (b-a)/|γ|`，**与 `t` 无关**。 -/
theorem phaseDeriv_ratio {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t) :
    |(-γ / t ^ 2 : ℝ)| / |γ / t| ^ 2 = 1 / |γ| := by
  have hγabs : (0 : ℝ) < |γ| := abs_pos.mpr hγ
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  rw [phaseFun_curvature ht]
  rw [abs_div, abs_of_pos ht]
  field_simp

/-- **比值的正性**：`γ ≠ 0` 时 `|f''|/|f'|² > 0`。 -/
theorem phaseDeriv_ratio_pos {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t) :
    0 < |(-γ / t ^ 2 : ℝ)| / |γ / t| ^ 2 := by
  rw [phaseDeriv_ratio hγ ht]
  exact one_div_pos.mpr (abs_pos.mpr hγ)

/-- **P3-4 的最终记录**：曲率比恒等式及其性质。 -/
theorem curvature_summary :
    (∀ {γ t : ℝ}, 0 < t → |(-γ / t ^ 2 : ℝ)| = |γ| / t ^ 2) ∧
    (∀ {γ t : ℝ}, γ ≠ 0 → 0 < t → |(-γ / t ^ 2 : ℝ)| / |γ / t| ^ 2 = 1 / |γ|) ∧
    (∀ {γ t : ℝ}, γ ≠ 0 → 0 < t → 0 < |(-γ / t ^ 2 : ℝ)| / |γ / t| ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ t ht; exact phaseFun_curvature ht
  · intro γ t hγ ht; exact phaseDeriv_ratio hγ ht
  · intro γ t hγ ht; exact phaseDeriv_ratio_pos hγ ht
