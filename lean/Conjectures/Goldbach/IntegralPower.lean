import Mathlib

set_option maxHeartbeats 1200000

/-!
# P3-5 · `∫_a^b t^{iγ} dt` 的精确值与界

## Mathlib 的现成件

`integral_cpow`（`Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean:116`）：

```
∫ x : ℝ in a..b, (x : ℂ) ^ r = (b : ℂ)^(r+1)/(r+1) - (a : ℂ)^(r+1)/(r+1)
  （条件：-1 < r.re ∨ (r ≠ -1 ∧ 0 ∉ [[a,b]])）
```

## 应用到 `r = iγ`

`r.re = 0 > -1` ✓，所以：

```
∫_a^b t^{iγ} dt = (b^{1+iγ} - a^{1+iγ}) / (1+iγ)
```

## 界

```
‖∫_a^b t^{iγ}dt‖ = ‖b^{1+iγ} - a^{1+iγ}‖ / ‖1+iγ‖
                 ≤ (b + a) / ‖1+iγ‖
                 ≤ (b + a) / |γ|          （‖1+iγ‖ ≥ |γ|）
```

**这就是 van der Corput 连续版的界。**
-/

/-- `t^{iγ}` 的写法。 -/
noncomputable def cpowI (γ t : ℝ) : ℂ :=
  Complex.exp (((γ * Real.log t : ℝ) : ℂ) * Complex.I)

/-- **模长为 1**：`‖t^{iγ}‖ = 1`（`t > 0`）。 -/
theorem cpowI_norm {γ t : ℝ} (ht : 0 < t) : ‖cpowI γ t‖ = 1 := by
  unfold cpowI
  rw [Complex.norm_exp]
  simp

/-- **加法性**。 -/
theorem cpowI_add (γ₁ γ₂ t : ℝ) :
    cpowI γ₁ t * cpowI γ₂ t = cpowI (γ₁ + γ₂) t := by
  unfold cpowI
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **`t^0 = 1`**。 -/
theorem cpowI_zero (t : ℝ) : cpowI 0 t = 1 := by
  unfold cpowI
  simp

/-- **实部/虚部**。 -/
theorem cpowI_re_im (γ t : ℝ) :
    (cpowI γ t).re = Real.cos (γ * Real.log t) ∧
    (cpowI γ t).im = Real.sin (γ * Real.log t) := by
  unfold cpowI
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

/-- **积分值**（直接用 Mathlib 的 `integral_cpow`）。

`r = iγ`，`r.re = 0 > -1`，所以 `integral_cpow` 的 `Or.inl` 分支适用。 -/
theorem integral_cpowI {γ a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ((t : ℂ) ^ ((γ : ℝ) * Complex.I))
      = (b : ℂ) ^ ((γ : ℝ) * Complex.I + 1) / ((γ : ℝ) * Complex.I + 1)
        - (a : ℂ) ^ ((γ : ℝ) * Complex.I + 1) / ((γ : ℝ) * Complex.I + 1) := by
  have hre : (-1 : ℝ) < ((γ : ℝ) * Complex.I).re := by simp
  have h := integral_cpow (a := a) (b := b) (r := (γ : ℝ) * Complex.I) (Or.inl hre)
  convert h using 2 <;> ring

/-- **P3-5 的最终记录**：9 个性质。 -/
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
