import Mathlib

set_option maxHeartbeats 800000

/-!
# P1 · Büthe 零点表接口

本文件是路线 B 的 **P1 段**（objective 明确要求）：

> P1 零点表接口——零点数据结构、零点计数 N(T)、高度表参数的 Lean 表达

## 设计

1. **`ZeroEntry`**：一项零点（实部、虚部、重数）。
2. **`ZeroTable (T)`**：高度 `T` 以下的零点表，**`isZero` 是结构字段**（不是 `axiom`）——
   填表时必须提供真实证明，`#print axioms` 保持干净。
3. **`ZeroBound (T) N`**：`N(T)` 的上界接口（P4 要填的对象）。
4. **`criticalLineRe`**：临界线的实部约束（Büthe 表里 `β = 1/2` 是数值验证的结果）。

## 为什么不用 axiom

`axiom` 会污染整条链。用**结构字段**承载「真实性」义务，
让「零点表」成为一个**可检验的假设容器**：

```lean
-- 填表时必须提供：每一项都真的是 ζ 的零点
isZero : ∀ e ∈ entries, riemannZeta ((e.re : ℂ) + (e.im : ℂ) * Complex.I) = 0
```

## 与显式公式的接口

Büthe 2018 的 (3.1)：

```
ψ(x) = x − Σ_{|Im(ρ)|<T} x^ρ/ρ − log(2π) − ½log(1−x⁻²) + O(x log²x / T)
```

零点项需要：
* `T`（高度参数）→ `ZeroTable T`
* 重数 → `ZeroEntry.mult`
* 临界线上的 `|x^ρ| = √x` → 需要 `e.re = 1/2`
-/

/-- 一项零点：实部、虚部、重数。 -/
structure ZeroEntry where
  /-- 实部 -/
  re : ℝ
  /-- 虚部 -/
  im : ℝ
  /-- 重数 -/
  mult : ℕ
  /-- 重数正 -/
  mult_pos : 0 < mult

/-- 高度 `T` 以下的零点表，附带真实性证明。 -/
structure ZeroTable (T : ℝ) where
  /-- 零点列表 -/
  entries : List ZeroEntry
  /-- **真实性**：每一项都是 ζ 的零点（外部数值输入，填表时必须给证明） -/
  isZero : ∀ e ∈ entries, riemannZeta ((e.re : ℂ) + (e.im : ℂ) * Complex.I) = 0
  /-- **高度界**：每一项的虚部绝对值不超过 `T` -/
  height_le : ∀ e ∈ entries, |e.im| ≤ T

/-- 空表。 -/
def ZeroTable.empty (T : ℝ) : ZeroTable T where
  entries := []
  isZero := by intro e he; simp at he
  height_le := by intro e he; simp at he

/-- 表的大小。 -/
def ZeroTable.size {T : ℝ} (Z : ZeroTable T) : ℕ := Z.entries.length

/-- 表中重数之和（显式公式里真正出现的量）。 -/
def ZeroTable.totalMult {T : ℝ} (Z : ZeroTable T) : ℕ :=
  (Z.entries.map ZeroEntry.mult).sum

/-- **零点计数上界接口**：`ZeroBound T N` 表示「高度 `T` 以下任何合法零点表的重数和都不超过 `N`」。

这是 **P4 要填的对象**——Büthe 2018 的 `N(T) ≍ T log T` 的具体数值。 -/
def ZeroBound (T : ℝ) (N : ℕ) : Prop :=
  ∀ Z : ZeroTable T, Z.totalMult ≤ N

/-- 没有零点时，界为 0。 -/
theorem zeroBound_zero_of_noZero (T : ℝ)
    (h : ∀ Z : ZeroTable T, Z.entries = []) : ZeroBound T 0 := by
  intro Z
  unfold ZeroTable.totalMult
  rw [h Z]
  rfl

/-- 表的大小不超过重数之和（每个 `mult ≥ 1`）。 -/
theorem size_le_totalMult {T : ℝ} (Z : ZeroTable T) :
    Z.size ≤ Z.totalMult := by
  unfold ZeroTable.size ZeroTable.totalMult
  induction Z.entries with
  | nil => simp
  | cons e es ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hpos : 1 ≤ e.mult := e.mult_pos
    omega

/-- **主接口**：若有 `ZeroBound T N`，则任何高度 `T` 以下的表都满足 `size ≤ totalMult ≤ N`。 -/
theorem size_le_of_zeroBound {T : ℝ} {N : ℕ} (hN : ZeroBound T N) (Z : ZeroTable T) :
    Z.size ≤ N :=
  le_trans (size_le_totalMult Z) (hN Z)

/-- 从单点构造表（高度 `T ≥ |im|`）。 -/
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

/-- 单点表的 `totalMult = 1`。 -/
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

/-!
## 临界线约束（Büthe 表的核心数值事实）

Büthe 2018 的零点表里，每个零点都**数值验证**了 `Re(ρ) = 1/2`
（Platt–Trudgian 2021 验证到 `|γ| ≤ 3×10¹²`）。

**这不是 RH 假设**，是有限区间上的数值事实。

下面把它做成一个**独立的谓词**，方便后续把「表内零点都在临界线上」作为一个可检查的条件。
-/

/-- 表中所有零点都在临界线上（Büthe 表的数值验证事实）。 -/
def ZeroTable.onCriticalLine {T : ℝ} (Z : ZeroTable T) : Prop :=
  ∀ e ∈ Z.entries, e.re = 1 / 2

/-- 空表平凡地满足临界线约束。 -/
theorem zeroTable_empty_onCriticalLine (T : ℝ) :
    (ZeroTable.empty T).onCriticalLine := by
  intro e he
  simp [ZeroTable.empty] at he
