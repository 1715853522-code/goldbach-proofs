import Mathlib
import Conjectures.Goldbach.ZeroTable
import Conjectures.Goldbach.ExplicitFormula

set_option maxHeartbeats 800000

/-!
# P3 · 截断参数 `T` 的选取

本文件是路线 B 的 **P3 段**（objective 明确要求）：

> P3 截断与分部求和——**T 的选取**、余项 `O(x log²x / T)` 的形式化

## 内容

**① `T` 的选取**（Büthe 2018 Theorem 1，`θ = 1/2`）：

```
T = C · √x · √(log x)
```

**② 三个基本性质**：
* `butheT_pos`：`T > 0`
* `butheT_le_x`：`T ≤ x`（Büthe 的 `T ≪ x`）
* `butheT_ge_three`：`3 ≤ T`（显式公式的适用条件）

**③ 与 P2 的连接**：

P2 的 `ExplicitFormula.R_bound` 已形式化 `|R| ≤ x log²T/T`。
本文件的 `butheT` 是那个 `T` 的具体选择。

## 未完成的部分（诚实记录）

**Büthe 论证的核心是 `|zeroSum x Z|` 的估计（相位抵消）**，
需要 `Σ_{γ≤T} cos(γ log x)/γ` 的二次平均 —— **仓库里没有，且不在本文件范围内**。

本文件只覆盖「`T` 的选择 + 余项的代数形式」，即 Büthe 论证中**纯代数的那一半**。
-/

/-- **Büthe 的截断参数**：`T = C · √x · √(log x)`（`θ = 1/2`）。 -/
noncomputable def butheT (C x : ℝ) : ℝ := C * Real.sqrt x * Real.sqrt (Real.log x)

/-- **`T > 0`**（`x > 1`，`C > 0`）。 -/
theorem butheT_pos {C x : ℝ} (hC : 0 < C) (hx : 1 < x) : 0 < butheT C x := by
  unfold butheT
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos hx
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hs2 : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlogpos
  exact mul_pos (mul_pos hC hs1) hs2

/-- **`T ≤ x`**（Büthe 的 `T ≪ x`）：当 `C · √(log x) ≤ √x` 时。 -/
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

/-- **`3 ≤ T`**（`x ≥ 16`，`C ≥ 1`）：显式公式的适用条件。 -/
theorem butheT_ge_three {C x : ℝ} (hC : 1 ≤ C) (hx : 16 ≤ x) : 3 ≤ butheT C x := by
  unfold butheT
  have hxpos : (0 : ℝ) < x := by linarith
  -- log x ≥ 2
  have hlog2 : (2 : ℝ) ≤ Real.log x := by
    have h16le : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hlog16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : Nat) from by norm_num, Real.log_pow]
      norm_num
    have h2v : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [hlog16] at h16le
    nlinarith
  -- √x ≥ 4（因 x ≥ 16）
  have hs1 : (4 : ℝ) ≤ Real.sqrt x := by
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : Nat) from by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
    rw [← h16]
    exact Real.sqrt_le_sqrt hx
  -- √(log x) ≥ 1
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

/-- **P3 与 P2 的连接**：`butheT` 就是 `ExplicitFormula.R_bound` 里的 `T`。 -/
theorem remainder_bound_at_butheT {C x : ℝ} (hC : 0 < C) (hx : 1 < x)
    (h : ExplicitFormula x (butheT C x)) :
    |h.R| ≤ x * (Real.log (butheT C x)) ^ 2 / butheT C x :=
  h.R_bound
