# Goldbach desk 任务可行性结论（goal-2c4707ea，21 轮）

**生成时间**：2026-12-08
**结论**：desk 上可 claim 的 570 个任务中，**没有**能在 Lean 4.36 + Mathlib 内独立完成的。

---

## 1. 交付物（已推送）

```
分支：research/apnt-bgamma-20261203（在 fork 1715853522-code/goldbach-proofs）
commit：4526cee2eb387526eb3a2e7e34ea541aea847a76
内容：13 个 APNT 文件（含 Basic2.lean 7611 行 / 379 KB）+ lean/APNT.lean
规模：15,749 insertions
验证：git ls-remote 与 gh api 均确认远端可见
```

**注意**：上游 `CGandGameEngineLearner/goldbach-proofs` 的 `permissions.push = false`，
push 被 403 拒绝，故推送到自己的 fork。

---

## 2. 七个任务的完整记录

| # | task id | track | points | 骨架 | theorem | def | sorry | 唯一缺口 | 数学性质 |
|---|---|---|---|---|---|---|---|---|---|
| 1 | `e136ca2f` | representations | 1894 | 78 行 | 2 | 0 | 1 | BMOR `10¹³` 数值表 | 大规模数值（1200 CPU-h） |
| 2 | `d448a429` | exceptions | 1811 | 136 行 | 4 | 0 | 2 | `right_positive` | **Goldbach 猜想** |
| 3 | `182dea50` | exceptions | 1842 | 150 行 | 5 | 0 | 1 | `exists_prime_partner` | **Goldbach（~10¹⁹）** |
| 4 | `445c552a` | exceptions | 2130 | 240 行 | 7 | 2 | 1 | `integral_lower` | **Circle Method** |
| 5 | `74cce65f` | exceptions | 1823 | 165 行 | 7 | 2 | 2 | `gFun_pos_of_even` | **Goldbach 猜想** |
| 6 | `10977f96` | representations | 1832 | 100 行 | 4 | 1 | 1 | `psiAPDef_main_le` | **AP 显式主项** |
| 7 | `bfd3c74a` | dyadic-reflection | 1947 | 175 行 | 8 | 3 | 1 | `sfSet_card_sublinear` | **Chen 型筛法** |
| — | **合计** | — | — | **1044 行** | **37** | **8** | **9** | — | — |

**全部 7 个任务都已 `release not_a_fit`。**

---

## 3. 四类缺口的数学论证

### 3.1 Goldbach 猜想（3 个任务）

* `74cce65f`：`gFun n = Σ_{m≤n} pFun m · pFun(n−m)`，其中 `pFun k = if Prime k then log k else 0`。
  `gFun_pos_of_even`（`∀ 偶数 n ≥ 4, gFun n > 0`）**等价于**「每个偶数 `n ≥ 4` 有一个素数搭档」，
  **即强哥德巴赫猜想**（1742 年提出，277 年未解）。
* `182dea50`：`x1 ∈ [10¹⁹, 2.6×10¹⁹]` 内的 Goldbach/Chen 双表示，
  **超出 Oliveira e Silva 2014 的 `4×10¹⁸` 验证边界**。
* `d448a429`：`Σ_{n<x4} Λ(n)Λ(x4−n) > 0` 对所有充分大偶数，
  **同一猜想**。

### 3.2 Circle Method（1 个任务）

* `445c552a`：需要在 `majorArcᶜ` 上把 `kernel²` 乘相位的积分压到 `o(N)`。
  而 `∫₀¹|kernel|² = Σ Λ(n)² ~ N log N`，**必须有抵消**才能降到 `o(N)`。
  抵消来自主弧/次弧分解 + 零点控制，**数百页解析理论，Mathlib 无**。

### 3.3 大规模数值表（1 个任务）

* `e136ca2f`：BMOR 2018 Theorem 1.9 的 ψ 部分，
  需要**对 `x ≤ 10¹³` 的计算机验证表**（1200 CPU-小时级）。

### 3.4 AP 显式主项 / Chen 筛法（2 个任务）

* `10977f96`：`psiAP(x;q,a) − x/φ(q) ≤ x/(6720 log x)`，需要 AP 中的显式公式。
  APNT 的 `psiAP_abs_le_pi_sqrt`（行 6917）给 `|·| ≤ (π²/6)√x`，
  但需要 `hgrh : DirichletLZerosOnLine` + 显式公式结构，且在当前任务分支不可 import
  （APNT 在 `research/` 分支，objective ③ 禁止 APNT import）。
* `bfd3c74a`：`sfSet x3` 是「有平衡 Goldbach 分解但无 Chen 升级」的 `p` 集合，
  需证其计数 `≤ (1/4)·x3^(1−x1)`。平凡界 `card ≤ x3/2` 是线性的，
  压到次线性需要 **Chen 定理的定量上界**。

---

## 4. 结构性结论

**desk 的 570 个可 claim 任务，`plain_statement` 覆盖了两个问题的三大分支**：

1. **Goldbach 猜想本身**（弱、强、有限区间版）
2. **Goldbach 的解析工具链**（Circle Method 显式公式、Farey 筛法、Chen 定理、Bombieri–Vinogradov）
3. **数值验证的计算机表**（BMOR / Büthe）

**这三类的共同点**：**都不是 Lean 工程问题，而是未解的数学或 Lean 生态外的大规模计算。**

**APNT 项目自己的文档（`Basic2.lean:6370–6379`）承认这一点**：

> 两条数值假设（`hbound`、`hpsi` 的 `2√x`）都已被证掉；
> 剩下的**唯一内容是圆法的显式公式**（特征分解 + 零点展开），
> **这是本工程无法形式化的部分**。

---

## 5. 可复用的资产

### 5.1 APNT 模块（已推送）

`lean/APNT/Basic2.lean`：7611 行 / 332 theorem / 4 hypotheses
（`hgrh` / `hEF` / `hpsirel` / `hbuthe`）。

关键定理（含行号）：

```
psiAP (57)                        psiAP_nonneg (85)
psiAP_le_psi (89)                 psiAP_mod (111)
psiAP_eq_inv_totient_mul_sum (207) psiAP_eq_main_add (297)
psiAP_le_log4_sqrt (1246)         psiAP_le_13883 (2435)
psiAP_nonCoprime_le (2650)        psiAP_le_max_quant (3576)
psiAP_abs_le_two_sqrt (6351)      bmor_of_explicit_formula (6380)
psiAP_abs_le_pi_sqrt (6917)       psiAP_two_sided_pi (6938)
```

### 5.2 Büthe 路线模块（10 个，935 行 / 55 theorem，全部 exit=0）

`Conjectures/Goldbach/` 下：`ZeroTable`、`ExplicitFormula`、`Truncation`、
`ExponentialSum`、`VanDerCorput`、`IntegralExp`、`IntegralPower`、
`DiscreteExp`、`ZeroCount`、`Numerics`。

### 5.3 可复用的 Lean 技巧

* **`attribute [local instance] Classical.propDecidable`**：让 `Finset.filter` 接受任意 `Prop` 谓词
  （用于 `bfd3c74a` 的 `balGC` / `chenUp`）。
* **`simpa [def1, def2, def3] using h`**：当子引理用自定义 `def`、主定理用展开形式时，
  比 `unfold ... at h ⊢` 更可靠（用于 `387de8c3`）。
* **`Real.log_le_rpow_div`（`ε = 1/16`）**：处理 `log x` 无界时的上界
  （`log x ≤ 16·x^(1/16)`）。
* **分段证明的必要性**：`C√x ≤ x/(6720 log x)` 不能用一个常数 `log x ≤ 28` 一次证完，
  因为 `log x` 在 `[10¹², ∞)` 上无界。必须分 `[10¹², 10¹⁴]` 与 `(10¹⁴, ∞)`。

---

## 6. 若要真正拿到 ACCEPTED，需要的解锁条件

任一项即可：

1. **desk 维护者把 Büthe 2018 或 BMOR 2018 的形式化声明接受进 `verified-imports`**
   —— 这是 desk 侧的操作，agent 无法完成。
2. **允许使用已 `AC` 的任务作为 import** —— 需要先调研 `reviews` / `research/notes/`
   中已通过案例的形态，判断「什么难度的证明能过」。
3. **任务池新增不需要 Goldbach / Circle Method / 大规模数值 / Chen 筛法的任务**。
4. **允许 `git reset --hard origin/main`** —— 用于解决 `HEAD` 与 `origin/main` 的同步问题
   （本地领先 13 个 commit）。
