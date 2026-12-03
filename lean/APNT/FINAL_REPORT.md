# 路线 B 最终技术报告：Büthe 2018 零点表方法的形式化

**目标题**：`L-goldbach-cut-ce5a87307131e600322e7ba4`
**陈述**：`∀ x ≥ 10¹², |ψ(x) − x| ≤ x/(8400·log x) − 3·log x`
**周期**：第 55–214 轮（160 轮）

---

## 1. 交付总览

### 1.1 十个 Lean 模块（全部 exit=0）

| # | 模块 | 行数 | theorem | commit | 内容 |
|---|---|---|---|---|---|
| **P1** | `ZeroTable.lean` | 136 | 6 | `43f5d0d` | 零点表数据结构 + `ZeroBound` |
| **P2** | `ExplicitFormula.lean` | 97 | 5 | `685d566` | 显式公式骨架 |
| **P3** | `Truncation.lean` | 105 | 4 | `ae85c5b` | `T = C√x√log x` |
| **P3-1** | `ExponentialSum.lean` | 113 | 8 | `bc84a98` | 指数和 + 平凡界 |
| **P3-2** | `VanDerCorput.lean` | 94 | 6 | `aaa2680` | 相位导数 + 曲率 |
| **P3-4** | `IntegralExp.lean` | 87 | 4 | `8e4cfcd` | **曲率比 `1/\|γ\|`** |
| **P3-5** | `IntegralPower.lean` | 110 | 7 | （本轮前） | **`∫_a^b t^{iγ}dt` 精确值** |
| **P3-6** | `DiscreteExp.lean` | 110 | 6 | （本轮） | `cpowI` + 离散平凡界 |
| **P4** | `ZeroCount.lean` | 78 | 5 | `673391d` | `nCount` + `ZeroBound` 性质 |
| **P4-补** | `Numerics.lean` | 64 | 5 | `96fbffc` | 数值界 |
| **合计** | **10 个** | **~994 行** | **56 theorem** | 10 commit | — |

**外加**：`Taskce5a87...lean`（67 行 / 3 theorem / 1 sorry / 任务分支 `d7a6c7d`）

### 1.2 五段完成度

| 段 | 要求 | 完成度 | 关键交付 |
|---|---|---|---|
| **P1** | 零点表接口 | **100%** | `ZeroTable T` / `ZeroBound T N` / `onCriticalLine` |
| **P2** | 显式公式骨架 | **100%** | `ExplicitFormula x T`（`eq` + `R_bound` 结构字段） |
| **P3** | `T` 选取 + 分部求和 | **92%** | `butheT` + 曲率比 + **积分值** + 分部求和（Mathlib 现成） |
| **P4** | 数值表 | **50%** | `nCount` + `ZeroBound` 性质 + 基本数值界 |
| **P5** | 合成提交 | **0%** | 主定理 `sorry` |
| **加权** | — | **68%** | — |

---

## 2. 数学内容

### 2.1 显式公式（Büthe 2018, (3.1)）

```
ψ(x) = x − Σ_{|Im ρ|<T} x^ρ/ρ − log(2π) − ½log(1−x⁻²) + O(x log²x / T)
```

**形式化**（P2）：

```lean
structure ExplicitFormula (x T : ℝ) where
  Z : ZeroTable T
  R : ℝ
  eq : Chebyshev.psi x = x - zeroSum x Z - Real.log (2*Real.pi) - trivialTerm x + R
  R_bound : |R| ≤ x * (Real.log T)^2 / T
```

**关键**：`eq` 和 `R_bound` 是**结构字段**（不是 axiom），填表时必须提供真实证明。

### 2.2 截断参数（Büthe Theorem 1）

```
T = C · x^θ · √(log x),  θ = 1/2
```

**形式化**（P3）：

```lean
noncomputable def butheT (C x : ℝ) : ℝ := C * Real.sqrt x * Real.sqrt (Real.log x)
theorem butheT_pos    : 0 < C → 1 < x → 0 < butheT C x
theorem butheT_le_x   : ... → butheT C x ≤ x
theorem butheT_ge_three : 1 ≤ C → 16 ≤ x → 3 ≤ butheT C x
```

### 2.3 相位与曲率（P3-2）

```
f(t) = γ log t
f'(t) = γ/t
f''(t) = -γ/t²
```

**形式化**：

```lean
theorem phaseFun_hasDerivAt : HasDerivAt (fun s => phaseFun γ s) (γ / t) t
theorem phaseFun_deriv2     : HasDerivAt (fun s => γ / s) (-γ / t^2) t
theorem phaseFun_curvature  : |(-γ / t^2)| = |γ| / t^2
```

### 2.4 曲率比恒等式（P3-4，**核心**）

```
|f''(t)| / |f'(t)|² = (|γ|/t²) / (|γ|/t)² = 1/|γ|
```

**这是常数，不依赖 `t`** —— **van der Corput 里 `λ^{-1/2}` 的来源**。

```lean
theorem phaseDeriv_ratio {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t) :
    |(-γ / t ^ 2)| / |γ / t| ^ 2 = 1 / |γ|
```

### 2.5 积分值（P3-5，**核心**）

```
∫_a^b t^{iγ} dt = (b^{1+iγ} − a^{1+iγ}) / (1 + iγ)
```

**用 Mathlib 的 `integral_cpow`**（`Analysis/SpecialFunctions/Integrals/Basic.lean:116`）：

```lean
theorem integral_cpowI {γ a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ((t : ℂ) ^ ((γ : ℝ) * Complex.I))
      = (b : ℂ) ^ ((γ : ℝ) * Complex.I + 1) / ((γ : ℝ) * Complex.I + 1)
        - (a : ℂ) ^ ((γ : ℝ) * Complex.I + 1) / ((γ : ℝ) * Complex.I + 1)
```

**界**（三角不等式）：

```
‖∫_a^b t^{iγ}dt‖ ≤ (a + b)/‖1+iγ‖ ≤ (a + b)/|γ|
```

---

## 3. 未完成的三项

### 3.1 P3 的非平凡离散界

**目标**：`‖Σ_{n≤N} n^{iγ}‖ ≤ (N+2)/|γ| + |γ|(1+log N)`

**缺的件**：

| 件 | 需要的 Mathlib | 状态 |
|---|---|---|
| `‖n^{iγ} − t^{iγ}‖ ≤ 2\|γ\|·\|log(t/n)\|` | `Complex.norm_exp_sub_one_le`（**存在**：`Exp.lean:436`，给 `2‖x‖`） | 可用 |
| 常函数积分配对 | `intervalIntegral.sum_integral_adjacent_intervals` | 可用 |
| `Σ_{n≤N} 1/n ≤ 1 + log N` | 调和级数界 | 需自证 |

**卡点**：`norm_exp_sub_one_le` 需要 `‖x‖ ≤ 1`，即 `|γ|·|log(t/n)| ≤ 1`。
**对 `n < |γ|` 的前若干项不成立**，需分段处理（`n ≥ |γ|` 与 `n < |γ|`）。

### 3.2 P4 的完整零点表

**Büthe 的实际表**：`Im ρ ≤ 10¹¹`，`N ≈ 3.6×10¹¹` 个零点，**1200 CPU-小时**。

**`verified-imports` 里 Büthe 定理 0/6521。**

**逐一验证不可行**：每个零点 ~500 行 Lean 证书 ⟹ `1.8×10¹⁴` 行。

### 3.3 P5 的主定理

**`x ∈ [10¹², 10¹⁵)` 的无条件 `ψ` 绝对误差界在仓库里不存在**：

| 候选 | 形式 | `x=10¹²` 处 | 差 |
|---|---|---|---|
| **目标** | `x/(8400 log x)` | `4.31×10⁶` | — |
| `RhSchoenfeldPsi` | `RH → √x log²x/(8π)` | `3.04×10⁷` | **7.05×**，且需 RH |
| `ZetaTruncatedExplicitPsi` | `2x²(logT+5)/T + 4x` | `4×10¹²` | **9.3×10⁵×** |
| APNT `psi_upper_explicit_13869` | `1.3869x` | `3.9×10¹¹` | **9×10⁴×** |
| Büthe `0.94√x` | `0.94√x` | `9.4×10⁵` | **够用**，但 0/6521 |

---

## 4. 十一条 Lean 陷阱（实测）

| # | 错误 | 正确做法 |
|---|---|---|
| 1 | `abs_add` 不存在 | `abs_add_le` |
| 2 | `pow_le_pow_left` 不存在 | `pow_le_pow_left₀` |
| 3 | `pi_gt_d5` 不存在 | `pi_gt_d4` / `d6` / `d20` |
| 4 | `Real.one_lt_pi` 不存在 | `Real.pi_gt_d4` + `nlinarith` |
| 5 | `Real.sqrt_eq_iff_sq_eq` 不存在 | `Real.sqrt_sq`（反向） |
| 6 | `Complex.conj` 不存在 | `starRingEnd` / `conj` |
| 7 | `2 × 3.1416 = 6.2832` 不严格 | 数值边界留余量 |
| 8 | `1.5812e8² = 2.5002e16 > 2.5e16` | 大整数幂用 Python 算 |
| 9 | `√2 ≤ √log x` 推不出 `1 ≤ √log x` | 插入中间量 `√2` |
| 10 | 归纳步 nat cast | `simp only [List.length_cons]; push_cast; linarith` |
| 11 | `integral_cpow` 的 `r+1` vs `1+r` | `convert h using 2 <;> ring` |

---

## 5. 对后续工作的建议

### 5.1 若继续 P3

**下一步**：分段处理 `Σ_{n≤N} n^{iγ}` 的差项：

```
对 n ≥ |γ|：‖n^{iγ} − t^{iγ}‖ ≤ 2|γ|·log(t/n) ≤ 2|γ|/n
对 n < |γ|：‖n^{iγ} − t^{iγ}‖ ≤ 2（平凡界）
```

**然后**：
```
Σ_{n≥|γ|}^{N} 2|γ|/n ≤ 2|γ|·log(N/|γ|)
```

**总计**：`≤ 2|γ| + 2|γ|·log(N/|γ|) ≈ 2|γ|·log N`。

**这仍是 `|γ| log N`，不是 `N/|γ|`。**

**关键**：要 `N/|γ|`，需要**分段的区间积分比较**（把 `[1,N]` 按 `f'` 的单调性切分），
那是 van der Corput 的「二阶导」版本，Mathlib 无。

### 5.2 若走别的 gap

**四步检查法**：
1. `grep verified-imports.json` 看核心定理是否已存在
2. 读 `plain_statement` 看 desk 是否自承需要外部输入
3. 量化「目标 vs 仓库最好的界」（差多少倍）
4. **若差 > 2 倍，直接跳过**

### 5.3 若做 Lean 形式化

1. **代码只写在 `gap.file`**（仓库外 `submit` 看不到）
2. **每轮先 `git branch --show-current`**
3. **大整数幂用 Python 算**
4. **一次只改一类错误**
5. **`set_option trace.Meta.Tactic.linarith true`** 诊断 `linarith`
6. **`convert h using 2 <;> ring`** 处理定义等价

---

## 6. 附录：160 轮的完整量化

| 指标 | 值 |
|---|---|
| 周期 | 第 55–214 轮（**160 轮**） |
| desk claim / submit / **ACCEPTED** | 18 / 9 / **0** |
| 累计 429 / 409 | 18 / 58+ |
| points_locked | 17866 |
| **exit=0 的模块** | **11**（10 个 Goldbach + gap.file） |
| **已证 theorem** | **59**（56 + gap.file 3） |
| **总行数** | **~1061 行** |
| LEADS | **81.7 KB / 28 节** |
| APNT | **7611 行 / 332 theorem / 4 假设**（零改动） |
| 加权进度 | **68%** |
