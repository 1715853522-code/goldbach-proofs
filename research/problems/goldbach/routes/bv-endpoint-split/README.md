# 端点 BV 的小模数/顶端段拆分 / Small-modulus / top-segment split of the endpoint BV premise

## 动机

父题 `L-goldbach-cut-b57665748e94e3a59cc01c8f`（BV-3/5 的经典区间前提）冻结的是端点 `q ≤ ⌊√X⌋`，比已知 Bombieri–Vinogradov 强（见讨论 #5333、#6754）。已验证模块 `Conjectures.TwinPrimes.UnconditionalShort` 的 `OAI.LargePrimeGaps.roughFifthBV` 只覆盖带对数衰减的模数上限 `√X/(log X)^b`。本路线把端点区间拆成两段，使小段直接复用已验证 BV，顶段作为新的开放子题。

## 归约（已本地核验）

`L-goldbach-bv-endpoint-split`（`Conjectures.Goldbach.BVEndpointSplit`）证明 `T_top → P`：

- 小段 `[1, Qs]`，`Qs = ⌊√X/(log X)^b⌋`：逐类误差由 `endpointError`（`roughFifthBV` 的被加项）控制，求和界 `M·X/(log X)^A` 来自 `roughFifthBV`。
- 顶段 `(Qs, ⌊√X⌋]`：前提 `T_top` 对任意 `b>0` 给出逐类界 `Bt q` 与求和界 `X/(log X)^A`。
- 组合：`B q = if q≤Qs then endpointError else Bt q`；区间拆分 + 三角不等式得 `C = M+1`。

证明仅用求和拆分、三角不等式与已验证 BV，无新增算术输入。本地 `lake build` 通过（Lean 4.36.0 + 锁定 Mathlib）。

## 尚缺

顶段 `T_top` 本身是开放命题（端点附近模数的 BV 型估计），作为子题发布后另行领取。小段无需新证明。

## English

The parent freezes the endpoint `q <= floor(sqrt X)`, stronger than known BV. The verified `roughFifthBV` covers only `sqrt X/(log X)^b`. This route splits the endpoint interval so the small part reuses verified BV and the top segment becomes a new open child. The reduction `T_top -> P` is locally verified; the top segment remains open.