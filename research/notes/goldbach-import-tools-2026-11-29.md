# 可导入的 Lean 工具模块（2026-11-29）

本目录记录六个新的**工具模块**。它们只依赖仓库已入库的已核验模块和 Mathlib，在锁定工具链
Lean `v4.36.0`、Mathlib `fc4f59e5` 下通过 `lake build`，`#print axioms` 只出现
`[propext, Classical.choice, Quot.sound]`。模块名符合平台对社区模块的格式要求
（`Conjectures.<课题>.<引理>`），其他用户在自己的证明文件顶部单独写一行 `import <模块名>` 即可使用。

| 模块 | 主定理 | 社区依赖（直接 + 间接） |
| --- | --- | --- |
| `Conjectures.Goldbach.MinorBilinearSupport` | 参数化截断 `K` 的低低项、低高项上界与双线性分解 | `ContinuousParseval`（1 个） |
| `Conjectures.Goldbach.MinorMarginToGoldbach` | 单点证书：主弧下界 + 高高项超过显式预算 ⇒ 该 `n` 是两素数之和 | `MinorBilinearSupport`, `ArcCoefficientSum`, `LogCorrelationIff`（3 个） |
| `Conjectures.Goldbach.MajorUpperToGoldbach` | 主弧上界 ⇒ 充分大偶数都是两素数之和 | `ArcMajorFloor`, `LogCorrelationIff`（2 个） |
| `Conjectures.Goldbach.FullGoldbachFromMinor` | 有限核验 + 主弧下界 + 带符号次弧下界 ⇒ 全体偶数 | `ArcMajorFloor`, `EffectiveArcEndpointBridge`, `LogCorrelationIff`（3 个） |
| `Conjectures.Goldbach.WeightArcSplit` | 任意权的主次弧分解与逐点等价 | `CircleCoefficient`（1 个） |
| `Conjectures.Goldbach.RepresentationWeightBridge` | 表示个数与对数权卷积的显式夹逼 | 无（仅 Mathlib） |

六个模块的社区依赖闭包都远小于平台上限 16。

## 1. `MinorBilinearSupport`：任意截断的次弧双线性工具

已核验的 `SmallSmallSaving`、`SmallBulkSaving` 只处理冻结的 `k^3 ≤ n` 截断。本模块把同一套估计
写成**带参数**的定理，截断 `K` 可以任意取。

主定理 `Conjectures.Goldbach.MinorBilinearSupport`：对 `1 ≤ n`、`K ≤ n`，记 `cut K` 为把素数对数权
限制在 `k ≤ K` 的权，`rest K` 为其余部分，则

* `‖I n (cut K) (cut K)‖ ≤ ((K+1)·log n)^2`；
* `‖I n (cut K) (rest K)‖ ≤ √((K+1)·(log n)^2) · √((n+1)·(log n)^2)`；
* `I n w w = I n (cut K) (cut K) + 2·I n (cut K) (rest K) + I n (rest K) (rest K)`。

其中 `I` 就是冻结命题里的次弧双线性型（`(arcs n)ᶜ` 上的 `S n a · S n b · E(-n·t)` 积分）。

可复用的内容都在命名空间 `Conjectures.Goldbach.MinorBilinearSupport_aux`：

* 定义：`E`、`S`、`Q`、`arcs`、`bilin`（即 `I`）、`w`、`cut`、`rest`；
* 估计：`norm_bilin_le_l1`（ℓ¹×ℓ¹ 上界）、`norm_bilin_le_l2`（ℓ²×ℓ² 上界，由 Parseval 与
  Hölder 得到）、`norm_S_le`、`parseval`、`norm_E`；
* 显式下界：`re_bilin_self_ge`——对任意 `K`，
  `Re I n w w ≥ Re I n (rest K) (rest K) − ((K+1)·log n)² − 2·√((K+1)(log n)²)·√((n+1)(log n)²)`，
  即把带符号次弧下界化成“高高项 − 显式低段预算”；
* 结构：`bilin_add_left`、`bilin_add_right`、`bilin_comm`、`bilin_split`（任意 `lo + hi = w` 的分解）、
  `S_add`；
* 截断权：`cut_add_rest`、`abs_w_le_log`、`abs_cut_le_log`、`sum_abs_cut_le`、`sum_sq_cut_le`、
  `sum_sq_rest_le`、`sum_sq_w_le`；
* 可测性与可积性：`measurable_arcs`、`continuous_S`、`continuous_integrand`、`intervalIntegrable_bilin`、
  `memLp_S`。

用法示例（把低低项的节省换成任意截断）：

```lean
import Conjectures.Goldbach.MinorBilinearSupport

open Conjectures.Goldbach.MinorBilinearSupport_aux

example (n K : ℕ) (hn : 1 ≤ n) (hK : K ≤ n) :
    ‖bilin n (cut K) (cut K)‖ ≤ ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 :=
  norm_bilin_cut_cut n K hn hK
```

取 `K = ⌊n^(1/3)⌋` 即回到冻结命题的截断；取更小的 `K` 可以得到更强的低段控制。

## 2. `MinorMarginToGoldbach`：单点证书

对单个目标 `n` 与截断 `K`，若

* 主弧实部 `≥ c·n`（`c > 0`），且
* 高高项 `Re I n (rest K) (rest K)` 不小于上面的显式低段预算，

则 `n` 是两个素数之和。证明把 `re_bilin_self_ge`（次弧实部 `≥ 0`）、已核验的
`ArcCoefficientSum`（主弧 + 次弧 = 卷积）和 `LogCorrelationIff`（正卷积 ⇒ 素数对）接在一起。
它给有限范围和逐点验证提供了一条可计算的判据：只需在每个 `n` 上验证主弧下界和高高项余量。

## 3. `MajorUpperToGoldbach`：主弧上界形式的接口

已核验的 `MinorSavingIffMajorUpper` 说明“次弧带符号下界”等价于“主弧实部不超过卷积加 `e·n`”。
本模块把这条等价直接接到已核验的 `ArcMajorFloor`（主弧实部 `≥ c·n`）上：

主定理 `Conjectures.Goldbach.MajorUpperToGoldbach`：若对每个 `e > 0` 存在 `N`，使所有 `n ≥ N` 的偶数满足
`Re major n ≤ conv w w n + e·n`，则存在 `N`，使所有 `n ≥ N` 的偶数都是两个素数之和。

也就是说，在主弧语言下，**主猜想（充分大范围）恰好等价于主弧实部的上界**。证明只需 `ArcMajorFloor`
给出的 `c`，取 `e = c/2`，再由 `LogCorrelationIff` 从正的卷积取出素数对。

## 4. `FullGoldbachFromMinor`：最后一公里

主定理 `Conjectures.Goldbach.FullGoldbachFromMinor`（显式阈值版）：给定 `B ≥ 4`、`c > 0`，

* 有限核验：`4 ≤ n ≤ B` 的偶数都有 `0 < conv w w n`；
* 主弧下界：`n > B` 的偶数满足 `c·n ≤ Re major n`；
* 带符号次弧下界：`n > B` 的偶数满足 `-(c/2)·n ≤ Re minor n`；

则**每个** `n ≥ 4` 的偶数都是两个素数之和。证明把 `EffectiveArcEndpointBridge` 的结论经
`LogCorrelationIff` 转成素数对。

命名空间 `Conjectures.Goldbach.FullGoldbachFromMinor_aux` 中的 `eventual_form` 是 eventual 版：
已核验的 `ArcMajorFloor` 自动提供主弧前提，于是“每个界限 `B` 都有有限核验”加上开放的
`ArcMinorSaving`（次弧带符号节省）即可推出全体偶数的哥德巴赫。注意其中的有限前提
`∀ B, …` 在逻辑上等价于结论的有限部分，因此它的作用是把两条研究线（有限核验、次弧估计）
接到同一个接口上，而不是独立地减弱结论。

## 5. `WeightArcSplit`：任意权的主次弧分解

已核验的 `MinorSavingIffMajorUpper` 只对素数对数权 `w` 陈述。本模块对**任意权** `u : ℕ → ℝ` 给出：

* `majorU n u + minorU n u = conv u u n`（复数等式）；
* 实部版本 `(majorU n u).re + (minorU n u).re = conv u u n`；
* 逐点等价 `-(e·n) ≤ (minorU n u).re ↔ (majorU n u).re ≤ conv u u n + e·n`。

用途：把截断权（例如 `MinorBilinearSupport_aux.rest K`）或 von Mangoldt 权的带符号次弧下界
直接改写成主弧上界，这是 `BulkSignedFloor` 一类任务的可复用中间步骤。
`_aux` 命名空间：`E`、`S`、`Q`、`arcs`、`fU`、`majorU`、`minorU`、`conv`、`measurable_arcs`、
`continuous_fU`、`indicator_integral_split`、`coefficient`、`major_add_minor`、`re_major_add_minor`、`per_n`。

## 6. `RepresentationWeightBridge`：表示个数与对数权的显式夹逼

对偶数 `n ≥ 6`，记 `reps n` 为有序素数对 `(p, n−p)`（`p ≤ n`）的个数，则

* `(log 3)² · (reps n).card ≤ conv w w n`；
* `conv w w n ≤ (log n)² · (reps n).card`；
* `0 < conv w w n ↔ 0 < (reps n).card`。

用途：有限核验或筛法得到的**表示个数**下界可以直接转成圆法使用的对数权卷积下界（反之亦然）。
`_aux` 命名空间：`w`、`conv`、`reps`、`w_nonneg`、`conv_eq_sum_reps`、`reps_mem_bounds`、
`log_three_sq_mul_card_le`、`conv_le_log_sq_mul_card`、`card_pos_iff`。本模块只依赖 Mathlib。

## 7. 如何核验与使用

```sh
cd lean && lake build Conjectures.Goldbach.MinorBilinearSupport
python tools/check_goldbach_tool.py Conjectures.Goldbach.MinorBilinearSupport
```

`tools/check_goldbach_tool.py` 用与 `tools/goldbach.py` 相同的静态守卫检查文件（禁用记号、import 头、
定理数量、2 MiB 上限），并打印社区依赖闭包及其大小。

## 8. 状态

六个文件都在本地锁定工具链下编译通过，并已通过静态守卫。它们尚未进入线上受信模块索引
（`verified-imports.json`）：要让其他用户在线上 `import`，需要按平台流程把模块合并到 `main`
并登记为已核验模块。它们不改动任何冻结命题，也不占用新的计分任务 ID。

---

## English

Six importable tool modules derived from verified modules only (Lean `v4.36.0`, Mathlib
`fc4f59e5`, axioms `[propext, Classical.choice, Quot.sound]`).

1. **`MinorBilinearSupport`** — parametric cutoff `K` for the minor-arc bilinear form: explicit
   low-low and low-high bounds and the bilinear split, with a reusable `_aux` namespace
   (`bilin`, `S`, `arcs`, `cut`, `rest`, `norm_bilin_le_l1`, `norm_bilin_le_l2`, `bilin_split`, ...).
2. **`MinorMarginToGoldbach`** — pointwise certificate: at a single `n`, a major-arc floor `c * n`
   plus a high-high minor term that beats the explicit low-part budget of the cutoff `K` gives a
   prime pair for `n` (uses `re_bilin_self_ge`, `ArcCoefficientSum`, `LogCorrelationIff`).
3. **`MajorUpperToGoldbach`** — a major-arc upper bound `Re major n ≤ conv n + e n` (eventually, for
   every `e > 0`) implies that every sufficiently large even number is a sum of two primes; combined
   with the verified major-arc floor this is exactly the remaining analytic gap in major-arc language.
4. **`FullGoldbachFromMinor`** — last-mile assembly: a finite check up to `B`, the major-arc floor
   above `B` and a signed minor-arc floor above `B` give a prime pair for every even `n ≥ 4`;
   `eventual_form` in the `_aux` namespace combines the verified floor with the open minor-arc saving.
5. **`WeightArcSplit`** — major/minor decomposition for an arbitrary weight `u`: `major + minor = conv`
   (complex and real-part forms) and the pointwise equivalence between a signed minor lower bound and
   a major-arc upper bound; the general-weight version of `MinorSavingIffMajorUpper`.
6. **`RepresentationWeightBridge`** — for even `n ≥ 6`, `(log 3)^2 * #reps n ≤ conv w w n ≤
   (log n)^2 * #reps n` and `0 < conv w w n ↔ 0 < #reps n`, where `#reps n` counts ordered prime
   pairs; converts counting results into lower bounds for the logarithmically weighted convolution.
   Depends on Mathlib only.

Check with `cd lean && lake build <module>` and
`python tools/check_goldbach_tool.py <module>` (static guard plus community dependency closure).
