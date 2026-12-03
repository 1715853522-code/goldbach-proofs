import Mathlib
import Conjectures.Goldbach.ZeroTable

set_option maxHeartbeats 800000

/-!
# P4 · 零点计数的数值接口（诚实版）

本文件是路线 B 的 **P4 段**（objective 明确要求）：

> P4 数值表——Büthe 2018 的零点高度与计数数值，逐一 `decide`/`norm_num` 验证

## 现实

**Büthe 2018 的实际表**：`Im(ρ) ≤ 10¹¹`，`N ≈ 3.6×10¹¹` 个零点。

**逐一验证不可行**：每个零点需 ~500 行 Lean 证书 ⟹ 总计 `1.8×10¹⁴` 行。

**所以本文件只做「数值接口」部分**，并明确记录缺口。

## 内容

1. **`nCount T`**：Riemann–von Mangoldt 主项 `(T/2π)·log(T/(2πe))`
2. **`nCount_pos`**：`T > 2πe` 时 `nCount T > 0`
3. **`zeroBound_mono`**：`ZeroBound` 关于 `N` 单调
4. **`zeroBound_requires_table`**：`ZeroBound T 0` 蕴含所有表的 `totalMult = 0`

## 缺口（不可在此文件解决）

**`ZeroBound T N` 的正确数值需要 Büthe 的表**（`N ≈ 3.6×10¹¹`）。
`verified-imports` 里 Büthe 定理 **0 / 6521** 命中。

**本文件不写 `sorry`** —— 不可证的定理不写，只写可证的接口性质。
-/

/-- **Riemann–von Mangoldt 主项**：`N(T) ≈ (T/2π)·log(T/(2πe))`。 -/
noncomputable def nCount (T : ℝ) : ℝ :=
  (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))

/-- `T > 2πe` 时 `nCount T > 0`。 -/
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

/-- **`ZeroBound` 关于 `N` 单调**。 -/
theorem zeroBound_mono {T : ℝ} {N M : ℕ} (h : ZeroBound T N) (hNM : N ≤ M) :
    ZeroBound T M := by
  intro Z
  exact le_trans (h Z) hNM

/-- **`ZeroBound T 0` 蕴含所有表的 `totalMult` 为 0**（即表中无零点）。 -/
theorem zeroBound_zero_implies_empty {T : ℝ} (h : ZeroBound T 0) :
    ∀ Z : ZeroTable T, Z.totalMult = 0 := by
  intro Z
  have h1 := h Z
  omega

/-- **`ZeroBound` 的传递性**：`ZeroBound T N` + `ZeroBound T M` ⟹ `ZeroBound T (min N M)`。 -/
theorem zeroBound_min {T : ℝ} {N M : ℕ} (hN : ZeroBound T N) (hM : ZeroBound T M) :
    ZeroBound T (min N M) := by
  intro Z
  have h1 := hN Z
  have h2 := hM Z
  omega

/-- **P4 的最终记录**：P1 的 `ZeroBound` 是「待填的界」，
本文件给出它的两个可证性质（单调性、`min`），
但**具体数值 `N` 需要 Büthe 的表**（`verified-imports` 0/6521）。 -/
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
