import Mathlib
import Conjectures.Goldbach.ZeroTable

set_option maxHeartbeats 800000

/-!
# P2 · Büthe 显式公式骨架

本文件是路线 B 的 **P2 段**（objective 明确要求）：

> P2 显式公式——ψ(x) = x − ∑_{|γ|≤T} x^ρ/ρ − log(2π) + 余项，
> 给出**可编译的等式/不等式骨架**

## Büthe 2018 (3.1) 的原文

```
ψ(x) = x − Σ_{|Im(ρ)|<T} x^ρ/ρ − log(2π) − ½log(1−x⁻²) + O(x log²x / T)
```

## 本文件的处理

**不做完整证明**（那是 P3 的工作），只做**结构骨架**：

1. `zeroTerm`：单项 `Re(x^ρ/ρ)`
2. `zeroSum`：`Σ_{ρ∈Z} Re(x^ρ/ρ)`
3. `trivialTerm`：`½log(1−x⁻²)`
4. **`ExplicitFormula x T`**：**结构**，字段承载「等式 + 余项界」
5. `explicitFormula_R_bound`：从结构直接取余项界

**关键设计**：`ExplicitFormula` 的 `eq` 与 `R_bound` 都是**结构字段**，
填这个结构时必须提供真实证明 —— `#print axioms` 保持干净。
-/

/-- 单项零点贡献：`Re(x^ρ/ρ)`。 -/
noncomputable def zeroTerm (x : ℝ) (e : ZeroEntry) : ℝ :=
  ((x : ℂ) ^ ((e.re : ℂ) + (e.im : ℂ) * Complex.I)
    / ((e.re : ℂ) + (e.im : ℂ) * Complex.I)).re

/-- 零点求和：`Σ_{ρ∈Z} Re(x^ρ/ρ)`。 -/
noncomputable def zeroSum (x : ℝ) {T : ℝ} (Z : ZeroTable T) : ℝ :=
  (Z.entries.map (zeroTerm x)).sum

/-- 平凡零点项：`½log(1 − x⁻²)`。 -/
noncomputable def trivialTerm (x : ℝ) : ℝ :=
  (1 / 2) * Real.log (1 - x ^ (-2 : ℤ))

/-- **显式公式骨架**：`ψ(x) = x − Σ x^ρ/ρ − log(2π) − ½log(1−x⁻²) + R`，
且 `|R| ≤ x · log²T / T`。

`eq` 与 `R_bound` 都是**结构字段** —— 填这个结构时必须提供真实证明。 -/
structure ExplicitFormula (x T : ℝ) where
  /-- 零点表（高度 `T` 以下） -/
  Z : ZeroTable T
  /-- 余项 -/
  R : ℝ
  /-- **主等式**（Büthe (3.1) 的骨架形式） -/
  eq : Chebyshev.psi x
      = x - zeroSum x Z - Real.log (2 * Real.pi) - trivialTerm x + R
  /-- **余项界**：`|R| ≤ x · log²T / T` -/
  R_bound : |R| ≤ x * (Real.log T) ^ 2 / T

/-- **余项界直接取用**。 -/
theorem explicitFormula_R_bound {x T : ℝ} (h : ExplicitFormula x T) :
    |h.R| ≤ x * (Real.log T) ^ 2 / T :=
  h.R_bound

/-- **主等式直接取用**（骨架的核心：`ψ` 与零点和的等式）。 -/
theorem explicitFormula_eq {x T : ℝ} (h : ExplicitFormula x T) :
    Chebyshev.psi x = x - zeroSum x h.Z - Real.log (2 * Real.pi) - trivialTerm x + h.R :=
  h.eq

/-- **零点和的可加性**：把表拆成两段。 -/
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

/-- **空表的零点和为 0**。 -/
theorem zeroSum_empty (x : ℝ) (T : ℝ) :
    zeroSum x (ZeroTable.empty T) = 0 := by
  unfold zeroSum ZeroTable.empty
  simp

/-- **常数项 `log(2π)` 为正**（后续界需要）。 -/
theorem log_two_pi_pos : 0 < Real.log (2 * Real.pi) := by
  apply Real.log_pos
  have h : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  nlinarith
