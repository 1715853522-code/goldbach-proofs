# 主弧的 Ramanujan 展开（2026-11-30）

本目录记录第 24 个可导入的**工具模块** `Conjectures.Goldbach.MajorArcRamanujanExpansion`。
它只依赖仓库已入库的已核验模块和 Mathlib，在锁定工具链（Lean `v4.36.0`、Mathlib `fc4f59e5`）
下通过 `lake build`，`#print axioms` 只出现 `[propext, Classical.choice, Quot.sound]`，
静态守卫通过，社区依赖闭包 8 个（上限 16）。

| 模块 | 主定理 | 社区依赖（直接 + 间接） |
| --- | --- | --- |
| `Conjectures.Goldbach.MajorArcRamanujanExpansion` | 主弧积分 = 主弧窗口 + 各 `2 ≤ q ≤ Q n` 的 Ramanujan 模型积分 | 8 个 |

## 1. 结论比前人强在哪里

前人的 `MajorArcTotalExpansion` 把主弧积分写成对每个分母 `q`、每个约化分子 `a` 的剩余类
展开之和；`ResidueASumRamanujan` 证明了单独一个 `q` 上对 `a` 求和后相位变成 Ramanujan 和，
但没有把它接回主弧积分。本模块把这两步合起来，得到圆法主弧的经典形状：

* **对 `a` 求和已完成**：`majorU n u = principalWindow n u + ∑_{2 ≤ q ≤ Q n} ∫_{|β| ≤ Q n/(q n)} ramModel n q u β dβ`，
  其中 `ramModel n q u β = ∑_{r,s<q} cRZ q (r+s−n) · Sres_r β · Sres_s β · E(−nβ)`。
  换句话说，前人展开式里的 `a`-和被显式算成了 Ramanujan 和 `c_q(r+s−n)`。
* **每个 `q ≥ 2` 只剩一个对称窗口**：在 `2·Q(n)² < n` 下，`q ≥ 2` 的弧完全落在 `[0,1]` 内
  （`arcLo1_eq_arcLo`、`arcHi1_eq_arcHi`），局部区间恰为 `[−Q n/(q n), Q n/(q n)]`，与 `a` 无关，
  所以对 `a` 的求和可以提到积分号里面再换成 Ramanujan 和。这一步是前人没有做、也无法从
  前人结论直接读出的。
* **`q = 1` 的主弧是对称窗口**：两条被裁剪的弧 `[0, Q n/n]` 与 `[1 − Q n/n, 1]` 由被积函数的
  周期 1（`fU_add_one`）拼成 `∫_{−Q n/n}^{Q n/n} fU n u`。
* **更细的界**：除前人风格的 `φ(q)` 界外，还给出带 `gcd` 权的界
  `‖ramModel‖ ≤ ∑_{r,s} gcd(q, |r+s−n|) · ‖Sres_r‖ · ‖Sres_s‖`（用 `RamanujanSumBounds` 的
  `‖c_q(k)‖ ≤ gcd(q,k)`，对负频率用 Ramanujan 和的偶性 `cRZ_neg`），以及整条主弧的界
  `‖majorU‖ ≤ (2Q/n)·L² + ∑_{2≤q≤Q} (2Q/(qn))·φ(q)·L²`，`L = ∑_{k≤n}|u k|`。

主定理 `Conjectures.Goldbach.MajorArcRamanujanExpansion` 是这些事实的合取：
展开式、模型的 Ramanujan 形式、`∑_a resIntegrand = ramModel`、`ramModel` 作为约化分子上
平方指数和的桥接、`φ(q)` 界与整条主弧的界。

**诚实说明**：本模块只做精确代数，不含任何新估计。Ramanujan 和 `cRZ q (r+s−n)` 没有被进一步
求值，类和 `Sres` 没有被局部密度模型近似，所以奇异级数并未出现；对角/非对角界
（`ramModel_diag`、`norm_ramModel_le*`）只是三角不等式，**没有**证明抵消。要得到主弧下界
（`ArcMajorFloor`）仍需素数算术级数分布、奇异积分与奇异级数下界这些解析输入。

## 2. `_aux` 命名空间里可复用的内容

`Conjectures.Goldbach.MajorArcRamanujanExpansion_aux`：

* 定义：`cRZ`（整数频率的 Ramanujan 和）、`ramModel`（一个分母的模型）、`principalWindow`（主弧窗口）；
* Ramanujan 和：`cRZ_ofNat`、`cRZ_neg`（偶性）、`cRZ_neg_nat`（`cRZ q (−n) = cR q n`）、
  `norm_cRZ_le`、`norm_cRZ_le_gcd`、`mem_redRange_sub`；
* 相位与周期：`phase_three`（三个相位合并成 `r+s−n`）、`E_nat_one`、`E_add_int`、`fU_add_one`；
* 弧端点：`arcLo1_eq_arcLo`、`arcHi1_eq_arcHi`（`2 ≤ q` 时不裁剪）、`arcHi1_one_zero`、`arcLo1_one_one`；
* 连续性：`continuous_E`、`continuous_Sres`、`continuous_resIntegrand`；
* 模型：`sum_resIntegrand_eq_ramModel`、`ramModel_eq_sum_S_sq`、`ramModel_diag`、
  `norm_ramModel_le`、`norm_ramModel_le_gcd`、`norm_ramModel_le_mass`；
* 主弧：`majorU_eq_ramanujan`、`norm_majorU_le_ramanujan`、`main`。

## 3. 用法示例

```lean
import Conjectures.Goldbach.MajorArcRamanujanExpansion

open Conjectures.Goldbach.MajorArcRamanujanExpansion_aux

example (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 2 ≤ q) :
    ‖ramModel n q u β‖ ≤
      (Nat.totient q : ℝ) * (∑ r ∈ Finset.range q, ‖Sres n q r u β‖) ^ 2 :=
  norm_ramModel_le n q u β hq
```

## 4. 核验命令

```sh
cd lean && lake build Conjectures.Goldbach.MajorArcRamanujanExpansion
python tools/check_goldbach_tool.py Conjectures.Goldbach.MajorArcRamanujanExpansion
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py \
  Conjectures.Goldbach.MajorArcRamanujanExpansion --smoke
```

本地结果：守卫通过（33093 字节，社区依赖 8 个）、`lake build` 通过、
`#print axioms` 为 `[propext, Classical.choice, Quot.sound]`、import 冒烟通过。

## 5. 状态

文件已按平台流程提交到 `main`（只新增本模块与本说明）。它尚未进入线上受信模块索引
`verified-imports.json`（该索引目前只登记 `Conjectures.Cuts.*`），要让其他用户在线上
`import`，仍需平台把模块纳入受信快照。它不改动任何冻结命题，也不占用新的计分任务 ID。

---

## English

This note records the twenty-fourth importable tool module,
`Conjectures.Goldbach.MajorArcRamanujanExpansion` (Lean `v4.36.0`, Mathlib `fc4f59e5`,
axioms `[propext, Classical.choice, Quot.sound]`, community dependency closure 8).

**What it proves.** After `MajorArcTotalExpansion` (the major-arc integral as a sum of
per-arc residue models) and `ResidueASumRamanujan` (the a-sum of one denominator as
Ramanujan sums), this module performs the a-sum inside the major-arc integral:

* `majorU n u = principalWindow n u + ∑_{2 ≤ q ≤ Q n} ∫_{|β| ≤ Q n/(q n)} ramModel n q u β dβ`
  with `ramModel n q u β = ∑_{r,s<q} cRZ q (r + s − n) Sres_r β Sres_s β E(−nβ)`;
* for `2 ≤ q` every arc lies inside `[0,1]` when `2 Q(n)^2 < n`, so the local window is the
  symmetric interval `[−Q n/(q n), Q n/(q n)]` independent of `a`; this is what lets the
  a-sum collapse into one integral per denominator;
* the two clipped arcs with `q = 1` glue, by the period-one property of the integrand, into
  the principal window `∫_{−Q n/n}^{Q n/n} fU n u`;
* bounds: `‖ramModel‖ ≤ φ(q) (∑_r ‖Sres_r‖)²`, the sharper gcd-weighted bound
  `‖ramModel‖ ≤ ∑_{r,s} gcd(q, |r+s−n|) ‖Sres_r‖ ‖Sres_s‖`, and
  `‖majorU‖ ≤ (2Q/n) L² + ∑_{2≤q≤Q} (2Q/(qn)) φ(q) L²` with `L = ∑_{k≤n} |u k|`.

**Honest scope.** Exact algebra only: the Ramanujan sums are not evaluated, the class sums
are not approximated by a local density, so no singular series appears, and the diagonal /
off-diagonal bounds are triangle inequalities that prove no cancellation. The analytic
inputs still needed for the major-arc floor are unchanged.

Reusable content lives in `Conjectures.Goldbach.MajorArcRamanujanExpansion_aux`: `cRZ`,
`ramModel`, `principalWindow`, `cRZ_ofNat`, `cRZ_neg`, `cRZ_neg_nat`, `norm_cRZ_le`,
`norm_cRZ_le_gcd`, `phase_three`, `fU_add_one`, `arcLo1_eq_arcLo`, `arcHi1_eq_arcHi`,
`continuous_resIntegrand`, `sum_resIntegrand_eq_ramModel`, `ramModel_eq_sum_S_sq`,
`ramModel_diag`, `norm_ramModel_le`, `norm_ramModel_le_gcd`, `norm_ramModel_le_mass`,
`majorU_eq_ramanujan`, `norm_majorU_le_ramanujan`.

Check with `cd lean && lake build <module>` and
`python tools/check_goldbach_tool.py <module>`; the module is on `main` but not yet in the
online trusted index `verified-imports.json`.
