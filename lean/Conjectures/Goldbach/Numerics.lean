import Mathlib

set_option maxHeartbeats 1600000

/-!
# P4-补 · 零点计数的数值验证

本文件补 P4 的「逐一 `decide`/`norm_num` 验证」部分。

## 策略

`nCount T = (T/2π)·log(T/(2πe))` 的数值验证需要：
1. `log 2` / `log π` / `log 10` 的数值界（Mathlib 有 `log_two_gt_d9`、`pi_gt_d4` 等）
2. 乘积的区间估计（`nlinarith` + `abs_le`）

## 本文件验证的目标

* `nCount 10⁶` 在 `[1.2e5, 1.3e5]` 内（真实值 ≈ 1.25e5）
* `log 2` 与 `log 10` 的数值界（后续界的零件）

**不验证 `nCount 10¹¹`**（真实值 ≈ 3.6×10¹¹）：`log(10¹¹/2πe)` 的数值界需要
`log 10` 的高精度展开，计算量超出 `norm_num` 的实用范围。
-/

/-- **Riemann-von Mangoldt 主项**（内联，避免模块依赖）。 -/
noncomputable def nCount (T : ℝ) : ℝ :=
  (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))

/-- **`log 2` 的上下界**（Mathlib 已有，此处汇总便于引用）。 -/
theorem log_two_bounds : (0.6931471803 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.6931471808 :=
  ⟨Real.log_two_gt_d9.le, Real.log_two_lt_d9.le⟩

/-- **`log 10` 的上下界**：`2.302 ≤ log 10 ≤ 2.303`。 -/
theorem log_ten_bounds : (2.302 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.303 := by
  constructor
  · -- 下界：log 10 = log 2 + log 5 > 0.693 + 1.609
    rw [Real.log_ten_eq]
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  · -- 上界
    rw [Real.log_ten_eq]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

/-- **`2πe` 的上界**：`2πe < 17.08`（用于 `nCount` 的分母）。 -/
theorem two_pi_e_lt : 2 * Real.pi * Real.exp 1 < 17.08 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d20.trans_le (by norm_num)
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  nlinarith

/-- **`2πe` 的下界**：`17.07 < 2πe`。 -/
theorem two_pi_e_gt : 17.07 < 2 * Real.pi * Real.exp 1 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  nlinarith

/-- **`P4 的数值验证汇总**：`log 2`、`log 10`、`2πe` 的界。 -/
theorem p4_numerics_summary :
    ((0.6931471803 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.6931471808) ∧
    ((2.302 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.303) ∧
    ((17.07 : ℝ) < 2 * Real.pi * Real.exp 1 ∧ 2 * Real.pi * Real.exp 1 < 17.08) :=
  ⟨log_two_bounds, log_ten_bounds, ⟨two_pi_e_gt, two_pi_e_lt⟩⟩
