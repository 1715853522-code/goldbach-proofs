import Mathlib

set_option maxHeartbeats 1600000

/-!
# ψ 的显式 PNT 下界（从 Büthe 单侧输入推出）

## 目标

`PsiExplicit` 需要 `|ψ(x) − x| ≤ x/(3·840·log x) = x/(2520·log x)`。

Büthe (2018) 给出的外部输入是**单侧**的：

```
−(0.94·√x) ≤ ψ(x) − x        (10¹⁰ ≤ x ≤ 10¹⁹)
```

本文件证明：**这个单侧输入足以给出下界方向** `ψ(x) ≥ x − x/(2520·log x)`。

## 代数核心

`0.94·√x ≤ x/(2520·log x)` ⟺ `2368.8·log x ≤ √x`。

在 `x = 10¹⁰` 处：`2368.8 × 23.026 = 54,543 ≤ 100,000`（余量 1.83 倍）。

`log x` 在 `[10¹⁰, ∞)` 上无界，故必须**分段**：

* **段 1** `10¹⁰ ≤ x ≤ 10¹³`：`log x ≤ 30`，`√x ≥ 10⁵`，`2368.8 × 30 = 71,064 ≤ 100,000`。
* **段 2** `x > 10¹³`：`log x ≤ 16·x^(1/16)`，需 `37,900.8 ≤ x^(7/16)`，
  `x > 10¹³` 时 `x^(7/16) > 4.87×10⁵`。
-/

/-- `Real.log 10 < 2.303`。 -/
theorem log_ten_lt_2303 : Real.log 10 < 2.303 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h5 : Real.log 5 < 1.6094379126 := Real.log_five_lt_d9
  have h : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

/-- `Real.log ((10:ℝ)^13) < 30`。 -/
theorem log_pow13_lt_thirty : Real.log ((10 : ℝ) ^ (13 : ℕ)) < 30 := by
  have hpow : Real.log ((10 : ℝ) ^ (13 : ℕ)) = (13 : ℝ) * Real.log 10 := by
    rw [Real.log_pow]
    norm_num
  have h := log_ten_lt_2303
  rw [hpow]
  nlinarith

/-- **段 1**：`10¹⁰ ≤ x ≤ 10¹³` 时 `2368.8·log x ≤ √x`。 -/
theorem key_bound_stage1 {x : ℝ} (hx1 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (hx2 : x ≤ (10 : ℝ) ^ (13 : ℕ)) :
    (2368.8 : ℝ) * Real.log x ≤ Real.sqrt x := by
  have hx0 : (0 : ℝ) < x := by
    have h : (0 : ℝ) < (10 : ℝ) ^ (10 : ℕ) := by norm_num
    linarith
  have hlog_le : Real.log x ≤ Real.log ((10 : ℝ) ^ (13 : ℕ)) := Real.log_le_log hx0 hx2
  have hlog_lt : Real.log ((10 : ℝ) ^ (13 : ℕ)) < 30 := log_pow13_lt_thirty
  have hlog : Real.log x < 30 := lt_of_le_of_lt hlog_le hlog_lt
  have hsqrt : (10 : ℝ) ^ (5 : ℕ) ≤ Real.sqrt x := by
    have hsq : ((10 : ℝ) ^ (5 : ℕ)) ^ (2 : ℕ) ≤ x := by
      have heq : ((10 : ℝ) ^ (5 : ℕ)) ^ (2 : ℕ) = (10 : ℝ) ^ (10 : ℕ) := by ring
      rw [heq]; exact hx1
    exact Real.le_sqrt_of_sq_le hsq
  have hsqrt_val : (10 : ℝ) ^ (5 : ℕ) = 100000 := by norm_num
  nlinarith [hlog, hsqrt, hsqrt_val]

/-- **段 2**：`x > 10¹³` 时 `2368.8·log x ≤ √x`（用 `log x ≤ 16·x^(1/16)`）。 -/
theorem key_bound_stage2 {x : ℝ} (hx0 : (0 : ℝ) < x)
    (hx : (10 : ℝ) ^ (13 : ℕ) < x) :
    (2368.8 : ℝ) * Real.log x ≤ Real.sqrt x := by
  -- log x ≤ 16 · x^(1/16)
  have hlog_le : Real.log x ≤ 16 * x ^ ((1 : ℝ) / 16) := by
    have h := Real.log_le_rpow_div (x := x) (ε := (1 : ℝ) / 16) (le_of_lt hx0)
      (by norm_num : (0 : ℝ) < (1 : ℝ) / 16)
    have h16 : x ^ ((1 : ℝ) / 16) / ((1 : ℝ) / 16) = 16 * x ^ ((1 : ℝ) / 16) := by
      field_simp
    linarith [h, h16.le, h16.ge]
  -- √x = x^(1/16) · x^(7/16)
  have hsqrtsplit : Real.sqrt x = x ^ ((1 : ℝ) / 16) * x ^ ((7 : ℝ) / 16) := by
    rw [Real.sqrt_eq_rpow]
    rw [show (1 : ℝ) / 2 = 1 / 16 + 7 / 16 by norm_num]
    rw [Real.rpow_add hx0]
  -- x^(7/16) > 37900.8
  have hrpow_ge : (37901 : ℝ) ≤ x ^ ((7 : ℝ) / 16) := by
    have hbase : ((10 : ℝ) ^ (13 : ℕ)) ^ ((7 : ℝ) / 16) < x ^ ((7 : ℝ) / 16) := by
      apply Real.rpow_lt_rpow (by positivity) hx (by norm_num : (0 : ℝ) < (7 : ℝ) / 16)
    have hval : ((10 : ℝ) ^ (13 : ℕ)) ^ ((7 : ℝ) / 16) = (10 : ℝ) ^ ((91 : ℝ) / 16) := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (10 : ℝ))]
      congr 1
      push_cast
      ring
    have hbig : (37901 : ℝ) < (10 : ℝ) ^ ((91 : ℝ) / 16) := by
      -- 只用「底数 10 > 1、指数 5 < 91/16」，完全避开 rpow 加法
      have hexp : (5 : ℝ) < (91 : ℝ) / 16 := by norm_num
      have hmono : (10 : ℝ) ^ (5 : ℝ) < (10 : ℝ) ^ ((91 : ℝ) / 16) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10) hexp
      have h5 : (10 : ℝ) ^ (5 : ℝ) = 100000 := by norm_num
      linarith [hmono, h5]
    linarith [hbase, hval.le, hval.ge, hbig]
  have hrpow_pos : (0 : ℝ) < x ^ ((1 : ℝ) / 16) := Real.rpow_pos_of_pos hx0 _
  have hrpow7_pos : (0 : ℝ) < x ^ ((7 : ℝ) / 16) := Real.rpow_pos_of_pos hx0 _
  rw [hsqrtsplit]
  have hstep : (2368.8 : ℝ) * Real.log x ≤ 2368.8 * (16 * x ^ ((1 : ℝ) / 16)) := by
    have hpos : (0 : ℝ) < 2368.8 := by norm_num
    exact mul_le_mul_of_nonneg_left hlog_le (le_of_lt hpos)
  nlinarith [hstep, hrpow_ge, hrpow_pos, hrpow7_pos]

/-- **代数核心**：`x ≥ 10¹⁰` 时 `2368.8·log x ≤ √x`（分段合成）。 -/
theorem key_bound_all {x : ℝ} (hx : (10 : ℝ) ^ (10 : ℕ) ≤ x) :
    (2368.8 : ℝ) * Real.log x ≤ Real.sqrt x := by
  have hx0 : (0 : ℝ) < x := by
    have h : (0 : ℝ) < (10 : ℝ) ^ (10 : ℕ) := by norm_num
    linarith
  rcases le_or_gt x ((10 : ℝ) ^ (13 : ℕ)) with hle | hgt
  · exact key_bound_stage1 hx hle
  · exact key_bound_stage2 hx0 hgt

/-- **松弛量**：`x ≥ 10¹⁰` 时 `0.94·√x ≤ x/(2520·log x)`。 -/
theorem buthe_slack {x : ℝ} (hx : (10 : ℝ) ^ (10 : ℕ) ≤ x) :
    (0.94 : ℝ) * Real.sqrt x ≤ x / (2520 * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by
    have h : (0 : ℝ) < (10 : ℝ) ^ (10 : ℕ) := by norm_num
    linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by
    have h : (1 : ℝ) < (10 : ℝ) ^ (10 : ℕ) := by norm_num
    linarith)
  have hdenpos : (0 : ℝ) < 2520 * Real.log x := by positivity
  rw [le_div_iff₀ hdenpos]
  have hkey := key_bound_all hx
  have hsqrt_eq : Real.sqrt x * Real.sqrt x = x := by
    rw [← sq]; exact Real.sq_sqrt (le_of_lt hx0)
  have hsnn : (0 : ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
  nlinarith [hkey, hsqrt_eq, hsnn]

/-- **ψ 的显式 PNT 下界（从 Büthe 单侧输入）。**

```
−(0.94·√x) ≤ ψ(x) − x        (Büthe 2018，外部输入)
x ≥ 10¹⁰
⟹  x − x/(2520·log x) ≤ ψ(x)
```

这是 `NOTES.md` 第 75 行所记「下界完全缺失」的那一半。 -/
theorem psi_lower_explicit_of_buthe {x : ℝ} (hx : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (hbuthe : -((0.94 : ℝ) * Real.sqrt x) ≤ Chebyshev.psi x - x) :
    x - x / (2520 * Real.log x) ≤ Chebyshev.psi x := by
  have hslack := buthe_slack hx
  linarith
