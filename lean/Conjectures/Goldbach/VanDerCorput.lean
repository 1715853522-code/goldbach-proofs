import Mathlib

set_option maxHeartbeats 800000

/-!
# P3-补2 · van der Corput 的曲率脚手架

P3 的真实相位抵消需要 van der Corput 引理：

```
若 |f''(t)| ≥ λ > 0 于 [a,b]，则 |Σ_{a≤n≤b} e^{i f(n)}| ≤ C·(b-a)·λ^{-1/2} + ...
```

**本文件提供 van der Corput 的「前提」部分**：

1. `phaseFun γ x = γ · log x`（指数和的相位）
2. `phaseFun_hasDerivAt`：`d/dx (γ log x) = γ/x`
3. `phaseFun_deriv2`：`d²/dx² (γ log x) = -γ/x²`
4. **`phaseFun_curvature`**：`|phaseFun''| = |γ|/x²`（曲率下界）

## 缺什么

**van der Corput 引理本身**（`Σ e^{if(n)}` 的界）需要：
* 相位函数的单调性
* 二阶导数的积分估计
* Euler–Maclaurin 或 Poisson 求和

**Mathlib 里没有这些**，所以本文件只做「曲率计算」这一前置部分。

## 为什么这一步有意义

Büthe 的 `0.94√x` 依赖 `Σ cos(γ log x)/γ` 的抵消。
**抵消的强度由相位函数的曲率决定**：

```
f(t) = γ log t   ⟹   f''(t) = -γ/t²
```

**在 `t ≈ x` 处 `|f''| = |γ|/x²`**。**曲率越小，抵消越弱。**

**本文件把这个曲率公式形式化** —— 那是任何 van der Corput 论证的第一步。
-/

/-- 指数和的相位函数：`f(t) = γ · log t`。 -/
noncomputable def phaseFun (γ t : ℝ) : ℝ := γ * Real.log t

/-- **一阶导数**：`f'(t) = γ/t`（`t > 0`）。 -/
theorem phaseFun_hasDerivAt {γ t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => phaseFun γ s) (γ / t) t := by
  have hlog : HasDerivAt Real.log (t⁻¹) t := Real.hasDerivAt_log (ne_of_gt ht)
  have h := hlog.const_mul γ
  have heq : γ * t⁻¹ = γ / t := by ring
  rw [heq] at h
  exact h

/-- **二阶导数的形式**：`f''(t) = -γ/t²`（`t > 0`）。 -/
theorem phaseFun_deriv2 {γ t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => γ / s) (-γ / t ^ 2) t := by
  have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := by
    simpa using hasDerivAt_inv (x := t) (ne_of_gt ht)
  have h2 := hinv.const_mul γ
  have heq : γ * (-(t ^ 2)⁻¹) = -γ / t ^ 2 := by
    field_simp
  rw [heq] at h2
  exact h2

/-- **曲率的下界**：`|f''(t)| = |γ|/t²`（`t > 0`）。 -/
theorem phaseFun_curvature {γ t : ℝ} (ht : 0 < t) :
    |(-γ / t ^ 2 : ℝ)| = |γ| / t ^ 2 := by
  rw [abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < t ^ 2)]

/-- **曲率的正性**：`γ ≠ 0` 时 `f''(t) ≠ 0`。 -/
theorem phaseFun_curvature_ne_zero {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t) :
    (-γ / t ^ 2 : ℝ) ≠ 0 := by
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  exact div_ne_zero (neg_ne_zero.mpr hγ) (ne_of_gt ht2)

/-- **曲率与 γ 的关系**：`|f''(t)| ≥ |γ| / t²`（等号成立）。 -/
theorem phaseFun_curvature_ge {γ t : ℝ} (ht : 0 < t) :
    |γ| / t ^ 2 ≤ |(-γ / t ^ 2 : ℝ)| := by
  rw [phaseFun_curvature ht]

/-- **P3-补2 的最终记录**：相位函数的导数与曲率。

**van der Corput 的完整引理需要 `∫|f''|` 的估计与 Euler–Maclaurin**，
Mathlib 无，本文件只到「曲率公式」这一步。 -/
theorem phaseFun_summary :
    (∀ γ t : ℝ, 0 < t → HasDerivAt (fun s => phaseFun γ s) (γ / t) t) ∧
    (∀ γ t : ℝ, 0 < t → |(-γ / t ^ 2 : ℝ)| = |γ| / t ^ 2) ∧
    (∀ γ t : ℝ, γ ≠ 0 → 0 < t → (-γ / t ^ 2 : ℝ) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ t ht; exact phaseFun_hasDerivAt ht
  · intro γ t ht; exact phaseFun_curvature ht
  · intro γ t hγ ht; exact phaseFun_curvature_ne_zero hγ ht
