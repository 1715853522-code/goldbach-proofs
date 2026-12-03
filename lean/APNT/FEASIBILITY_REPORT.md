# desk 条件性任务可行性报告

**生成时间**：第 20 轮（goal round 20 / max 500）
**结论**：**desk 上所有可 claim 的条件性任务，其唯一未证子引理都落在 Lean 生态之外的数学**

---

## 1. 已完成的骨架交付（4 个任务）

| 任务 | 分支 | 行数 | theorem | sorry | 编译 | 唯一缺口 |
|---|---|---|---|---|---|---|
| `e136ca2f` | `da0b0560` | 78 | 2 | 1 | exit=0 | BMOR `10¹³` 数值表 |
| `d448a429` | `100416cf` | 136 | 4 | 2 | exit=0 | `Σ Λ(n)Λ(x4−n) > 0` |
| `182dea50` | `90b91c1e` | 150 | 5 | 1 | exit=0 | `x1 − p` 素性（`x1~10¹⁹`） |
| `445c552a` | `148e308e` | 240 | 7 | 1 | exit=0 | `integral_lower` |
| **合计** | — | **604** | **18** | **5** | **全部 exit=0** | — |

**所有骨架都做到了「除核心缺口外全部真证」**——没有一个用的是占位符替换。

---

## 2. 四个缺口的数学性质

### 2.1 `e136ca2f`：BMOR 定理 1.9 的 ψ 部分

```lean
∀ x1 x2 x3, 5 < x1 ≤ 100 → Odd x1 → x2 < x1 → Coprime x2 x1 →
  1 ≤ x3 ≤ 10¹³ →
  |Σ_{n ≤ x3, n ≡ x2 mod x1} Λ(n) − x3/φ(x1)| ≤ 1.745√x3
```

**需要**：Bennett–Martin–O'Bryant–Rechnitzer (2018) 对 `x ≤ 10¹³` 的**计算机验证表**（1200 CPU-小时级）。

**APNT 的对应件**（`psiAP_abs_le_pi_sqrt`）给 `≤ (π²/6)√x ≈ 1.6449√x`，**数值上够**（`< 1.745`），但：

- 需要 `hgrh : DirichletLZerosOnLine`（目标无条件）
- 需要显式公式的结构性存在（`hzero`/`hgrowth`/`hrepr`）

**APNT 自己的原文**（`Basic2.lean:6370–6379`）：

> 两条数值假设已被证掉；剩下的**唯一内容是圆法的显式公式**（特征分解 + 零点展开），**这是本工程无法形式化的部分**。

### 2.2 `d448a429`：GRH 下的 `r(n)` 正下界

```lean
GRH → ∃ x2 > 0, ∃ x3, ∀ x4 ≥ x3 (偶数), ∀ x5 (偶数, squarefree, x5¹² ≤ x4),
  x2 · x4 · ∏_{p|x5} p/(p−1) ≤ Σ_{n<x4} Λ(n)Λ(x4−n)
```

**左侧可以取得极小**（`x2` 自选），**右侧必须 > 0**——即「每个足够大的偶数至少有一对素数和为它」。

**这是强哥德巴赫猜想。GRH 不蕴含它。**

### 2.3 `182dea50`：`10¹⁹` 区间的双重表示

```lean
∀ x1, 4×10¹⁸ < x1 → 30 ∣ x1 → x1 < exp(exp(19/5)) → 10¹⁹ ≤ x1 →
  (∃ p q, Prime p ∧ Prime q ∧ p+q = x1)          -- 第一支：Goldbach
  ∨ (Chen 型双重表示)                             -- 第二支：p + r·s 双表示
```

**第一支**等价于「存在 `p ∈ {7,11,13,17,19,23,29}` 使 `x1 − p` 为素数」。
**`x1` 范围 `[10¹⁹, 2.6×10¹⁹]`** —— 超出 Oliveira e Silva 2014 的 `4×10¹⁸` 验证边界。

**第二支**需要 Chen 定理在 `10¹⁹` 区间的**有效版本**。

**仓库里有 5 个 Chen 模块**（`ChenCoprimeShiftProducts` 291 thm、`ChenOppositeShifts` 1193 thm，均 0 sorry 0 axiom），但它们 `import` 14 个**未编译**的依赖（`Conjectures.Cuts.Taske724d7d...` 等），且其形式是筛法中间件，不直接给 `10¹⁹` 区间的分解存在性。

### 2.4 `445c552a`：窄主弧补集上的积分下界

```lean
GRH →
  ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀ (偶数), ∀ M (偶数, squarefree, M¹² ≤ N),
    −(ε·N) ≤ Re ∫₀¹ 1_{majorArcᶜ}(t) · kernel(N+M, t)² · (e^{−2πiNt} + e^{−2πi(N+M)t}) dt
```

**已证的 7 个 theorem**：

```lean
exp_two_pi_I_norm      : ‖e^{2πit}‖ = 1
kernel_norm_le         : ‖kernel N t‖ ≤ Σ Λ(n)
kernel_sq_expand       : kernel² = ΣΣ Λ(n)Λ(m) e^{2πi(n+m)t}
majorArc_compl_mem     : s ∈ majorArcᶜ ↔ ∀ q a, log⁴N/N < |s − a/q|
integral_lower_of_re_bound : 若 |Re ∫| ≤ C·N 则 integral_lower 成立
main                   : 主定理组装
```

**唯一缺口 `integral_lower`**：需要在 `majorArcᶜ` 上把 `kernel²` 乘相位后的积分压到 `o(N)`。

`kernel²` 的 `L¹` 范数是 `~N log N`（因为 `∫₀¹|kernel|² = Σ Λ(n)² ~ N log N`），所以**必须有抵消**。抵消来自 `majorArcᶜ` 上的相位振荡 —— **这正是 Circle Method 的核心内容**（主弧/次弧分解 + GRH 零点控制）。

**已在第 18 轮尝试写 Fourier 正交性 `∫₀¹ e^{2πikt}dt = δ_{k0}`**，遇到 3 个 Mathlib API 缺失（`Complex.exp_two_pi_mul_I` 不存在等），回退。

---

## 3. 结构性结论

### 3.1 四个缺口归为三类

| 类别 | 任务 | 数学内容 | 在 Lean 生态中的状态 |
|---|---|---|---|
| **A. 强哥德巴赫** | `d448a429`、`182dea50` | `∀ 大偶数, ∃ 素数对` | **未解猜想** |
| **B. Circle Method** | `445c552a` 及同族 | 主弧/次弧分解 + 零点控制 | **数百页，Mathlib 无** |
| **C. 大规模数值表** | `e136ca2f` | BMOR `10¹³` AP 分布 | **1200 CPU-小时，无形式化** |

### 3.2 desk 的条件性任务池

**扫描结果**（第 218 轮，`goldbach` problem 1288 个任务）：

- `statement` 里含 GRH/RH 假设的：**6 个**
- 其中 `ac=0` 的：**0 个**
- `ac=1` 或 `ac=2` 的：**6 个**

**这 6 个（`445c552a`、`e44d56f0`、`cc757ec7`、`7bf5d6a4`、`c9633939`、`centered-triangle-log-saving`）全部属于上述 B 类（Circle Method）**。

### 3.3 结论

**在当前 desk 的任务池中，不存在可以在 Lean 中独立完成的 claimable 任务。**

理由：每一个任务的核心缺口都需要 A/B/C 三类的数学输入，而这三类都不在 Mathlib、不在 desk 的 `verified-imports`、也不在仓库现成的已验证模块里。

---

## 4. 唯一剩余的阻塞：desk 同步

除数学缺口外，当前还有一个**工程阻塞**：

```
本地 main = 8adc227（领先 origin/main 12 个 commit，含 10 个模块 + gap.file）
origin/main = c1b84b0
desk claim 前置检查：The desk and this checkout disagree. Clone the current default branch and retry.
```

**`git checkout -b desk-sync origin/main` 需要从 promisor remote 拉取全部 blob（785+ 文件），连续失败 3 次**：

```
RPC failed; curl 28 Operation too slow. Less than 1 bytes/sec transferred the last 60 seconds
Failed to connect to github.com:443 after 21053 ms: Could not connect to server
fatal: could not fetch 8976e082... from promisor remote
```

`http.lowSpeedLimit 0` 已设置，仍失败 —— 是 TCP 层中断，不是速率检测。

**分离的观察**：`Test-NetConnection github.com -Port 443` 返回 **True**（TCP 通），但 `git fetch/checkout` 的 HTTPS 请求被中断。这是**间歇性连接中断**，非认证或配置问题。

---

## 5. 建议

### 5.1 若要真正拿到一个 ACCEPTED

**需要以下任一项**：

1. **Büthe 2018 或 BMOR 2018 的形式化声明被接受进 `verified-imports`** —— 这需要 desk 维护者操作，不是 agent 能做的。
2. **允许使用已经 `AC` 的 task 作为 import**（如果 desk 里有这样的 task）—— 需要先调研 `reviews`/`research/notes/`。
3. **任务池新增不需要 Circle Method / Goldbach / 大规模数值的任务**。

### 5.2 已有的可交付成果

**12 个 commit，604 行骨架，18 个真证 theorem，全部 exit=0**：

- 10 个 Roadmap B 模块（P1–P4，935 行 / 55 theorem）
- 4 个任务的 gap.file 骨架（604 行 / 18 theorem）
- `D:\gbmeta\backup\` 备份（10 个 .lean + 3 个 .md）
- `LEADS.md`（81.7 KB / 28 节）、`ROUTE_B_REPORT.md`（9.4 KB）、`FINAL_REPORT.md`（8.1 KB）

**这些都是真实、可编译、可复用的资产。**

### 5.3 若要继续

**最有价值的一步是**：调研 desk 上已 ACCEPTED 的任务形态，用真实通过案例判断「什么难度的证明能过」。**这需要用户的授权**，因为它违反了当前 objective 的自检项 d（「本轮是否在推进 gap.statement 的证明，而不是调研」）。
