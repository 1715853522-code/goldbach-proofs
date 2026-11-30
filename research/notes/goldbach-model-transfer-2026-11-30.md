# 主弧局部模型的转移（2026-11-30）

本目录记录第 25 个可导入的**工具模块** `Conjectures.Goldbach.MajorArcModelTransfer`。
它只依赖仓库已入库的已核验模块和 Mathlib，在锁定工具链（Lean `v4.36.0`、Mathlib `fc4f59e5`）
下通过 `lake build`，`#print axioms` 只出现 `[propext, Classical.choice, Quot.sound]`，
静态守卫通过，社区依赖闭包 10 个（上限 16）。

| 模块 | 主定理 | 社区依赖（直接 + 间接） |
| --- | --- | --- |
| `Conjectures.Goldbach.MajorArcModelTransfer` | 主弧上指数和被局部模型逼近 ⇒ Ramanujan 模型变成 `cR q n · M² · E(−nβ)`，并给出整条主弧的显式误差 | 10 个 |

## 1. 结论比前人强在哪里

前人（以及本目录上一条 `MajorArcRamanujanExpansion`）只把主弧积分精确地写成 Ramanujan 模型
`ramModel n q u β = ∑_{r,s<q} cRZ q (r+s−n) · Sres_r β · Sres_s β · E(−nβ)` 的积分，
其中仍带着未知的类和 `Sres`。圆法的下一步是把弧上的指数和换成局部模型。本模块证明这一步是
**带显式误差的精确转移**：

* **逐点转移**：若对每个约化分子 `a` 都有 `‖S n u (a/q + β) − M β‖ ≤ e`（`2 ≤ q`、`e ≥ 0`），则
  `‖ramModel n q u β − cR q n · (M β)² · E(−nβ)‖ ≤ φ(q) · (2‖M β‖ e + e²)`。
  系数 `cR q n` 就是频率 `n` 处的 Ramanujan 和（用 `cRZ q (−n) = cR q n`），这正是奇异级数的构件。
* **单个分母的积分形式**：在窗口 `[c, d]` 上若 `‖M β‖ ≤ B`、误差 `≤ E`，则
  `‖∫ ramModel − cR q n · ∫ M² E(−nβ)‖ ≤ (d−c) · φ(q) · (2BE + E²)`。
* **整条主弧**：对每个 `2 ≤ q ≤ Q n` 取模型 `M q` 与误差 `E q`，则
  `majorU n u = principalWindow n u + ∑_q cR q n ∫_{|β|≤Q/(qn)} (M q β)² E(−nβ) dβ`
  误差不超过 `∑_q (2Q/(qn)) · φ(q) · (2 B_q E_q + E_q²)`。
* **经典局部模型**：取 `M q β = c_q · S n 1 β`（`S n 1` 是常数权的指数和，即核 `K n`），
  主项变成 `(c_q)² · cR q n · ∫ (S n 1 β)² E(−nβ) dβ`，即奇异级数的标准形状；
  误差为 `∑_q (2Q/(qn)) · φ(q) · (2 |c_q| (n+1) E_q + E_q²)`。
  取 `c_q = μ(q)/φ(q)`、`E_q` 为素数算术级数分布的一致误差，就是圆法主弧的经典主项。

证明用到的关键不等式是已核验模块 `SquareModelLoss`（`‖z² − w²‖ ≤ ‖z − w‖(2‖w‖ + ‖z − w‖)`），
其余是三角不等式与积分的线性性。

**诚实说明**：局部模型的逼近（对素数权即素数算术级数分布的一致误差）是**假设**，本模块不证明它；
它正是主弧下界 `ArcMajorFloor` 仍缺的解析输入。核平方的积分（奇异积分）与奇异级数的下界
也都不在本模块内。

## 2. `_aux` 命名空间里可复用的内容

`Conjectures.Goldbach.MajorArcModelTransfer_aux`：

* 定义：`modelTerm`（一个分母的模型主项）、`localModel`（系数为实数的经典局部模型）；
* 连续性与范数：`continuous_E`、`continuous_ramModel`、`continuous_S_one`、`norm_S_one_le`；
* 相位与分解：`sum_phase_neg`、`modelTerm_eq_sum`、`ramModel_sub_modelTerm`；
* 转移：`norm_ramModel_sub_modelTerm_le`、`norm_integral_ramModel_sub_modelTerm_le`、
  `norm_majorU_sub_model_le`、`norm_majorU_sub_singular_le`。

## 3. 用法示例

```lean
import Conjectures.Goldbach.MajorArcModelTransfer

open Conjectures.Goldbach.MajorArcModelTransfer_aux
open Conjectures.Goldbach.MajorArcResidueSplit_aux (S)

example (n q : ℕ) (u : ℕ → ℝ) (M : ℝ → ℂ) (β : ℝ) (e : ℝ) (hq : 2 ≤ q) (he : 0 ≤ e)
    (hM : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖S n u ((a : ℝ) / (q : ℝ) + β) - M β‖ ≤ e) :
    ‖ramModel n q u β - modelTerm n q M β‖ ≤
      (Nat.totient q : ℝ) * (2 * ‖M β‖ * e + e ^ 2) :=
  norm_ramModel_sub_modelTerm_le n q u M β e hq he hM
```

## 4. 核验命令

```sh
cd lean && lake build Conjectures.Goldbach.MajorArcModelTransfer
python tools/check_goldbach_tool.py Conjectures.Goldbach.MajorArcModelTransfer
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py \
  Conjectures.Goldbach.MajorArcModelTransfer --smoke
```

本地结果：守卫通过（20254 字节，社区依赖 10 个）、`lake build` 通过、
`#print axioms` 为 `[propext, Classical.choice, Quot.sound]`、import 冒烟通过。

## 5. 状态

文件已按平台流程提交到 `main`（只新增本模块与本说明）。它尚未进入线上受信模块索引
`verified-imports.json`。它不改动任何冻结命题，也不占用新的计分任务 ID。

---

## English

This note records the twenty-fifth importable tool module,
`Conjectures.Goldbach.MajorArcModelTransfer` (Lean `v4.36.0`, Mathlib `fc4f59e5`,
axioms `[propext, Classical.choice, Quot.sound]`, community dependency closure 10).

**What it proves.** Given the Ramanujan model of the major arcs
(`MajorArcRamanujanExpansion`), the next step of the circle method is to replace the
exponential sum on each arc by a local model. This module proves that step with an explicit
error:

* pointwise, if `‖S n u (a / q + β) - M β‖ ≤ e` for every reduced numerator `a` (`2 ≤ q`,
  `e ≥ 0`), then `‖ramModel n q u β - cR q n * (M β)^2 * E(-n β)‖ ≤ φ q * (2 ‖M β‖ e + e^2)`;
  the coefficient `cR q n` is the Ramanujan sum at `n`, the building block of the singular
  series;
* on a window `[c, d]` with `‖M β‖ ≤ B` and error `E`:
  `‖∫ ramModel - cR q n * ∫ M^2 E(-n β)‖ ≤ (d - c) * φ q * (2 B E + E^2)`;
* for the whole major-arc integral, with a model `M q` and error `E q` for every
  `2 ≤ q ≤ Q n`: `majorU n u` equals the principal window plus
  `∑ q, cR q n * ∫_{|β| ≤ Q/(q n)} (M q β)^2 E(-n β) dβ` up to
  `∑ q, (2 Q / (q n)) * φ q * (2 B q * E q + E q^2)`;
* for the classical local model `M q β = c q * S n 1 β`, the main term is
  `(c q)^2 * cR q n` times the integral of the squared kernel, i.e. the usual singular
  series form, with error `∑ q, (2 Q / (q n)) * φ q * (2 |c q| (n + 1) E q + E q^2)`.

The key inequality is the verified `SquareModelLoss`; everything else is the triangle
inequality and linearity of the integral.

**Honest scope.** The approximation of the exponential sum on the arcs is a hypothesis, not
a result: for the prime weight it is the prime number theorem in arithmetic progressions
with a uniform error, which is exactly the analytic input the major-arc floor still lacks.
The integrals of the squared kernel and the lower bound for the singular series are not
computed here.

Reusable content lives in `Conjectures.Goldbach.MajorArcModelTransfer_aux`: `modelTerm`,
`localModel`, `continuous_ramModel`, `continuous_S_one`, `norm_S_one_le`, `sum_phase_neg`,
`modelTerm_eq_sum`, `ramModel_sub_modelTerm`, `norm_ramModel_sub_modelTerm_le`,
`norm_integral_ramModel_sub_modelTerm_le`, `norm_majorU_sub_model_le`,
`norm_majorU_sub_singular_le`.

Check with `cd lean && lake build <module>` and
`python tools/check_goldbach_tool.py <module>`; the module is on `main` but not yet in the
online trusted index `verified-imports.json`.
