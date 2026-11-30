# OC-0105 的有限偶数层归约（人工复核稿）

本稿证明一个条件定理。对每个充分大的 $k$，同一反射窗口上的三个明确估计合起来推出官方的 $-2^k/64$ 下界。其中有限偶数层的联合估计仍是开放问题。Lean 源码给出了原题的完整结论、每个假设和证明。[Lean 文件](./OC105FiniteEvenBudget.lean) · [官方题面](../problems/goldbach/routes/odd-character-interference/tasks/L-goldbach-dyadic-cell-reflected-cancellation.json)

## 从反射差分到因子层

令 $n=2^k$，沿用题面的 $H=2^{k-\lfloor k/4\rfloor}$、$B=2^{\lfloor k/4\rfloor-3}$。当 $k\ge12$ 时，$8BH=n$。每个前向下标 $p=n/2+jH+t$ 都配同一个 $q=n-p$。因此 $n/2\le p<5n/8$ 且 $3n/8<q\le n/2$。令素数权 $w(p)=\log p$，在其余整数上取零。令 $P(k)=\sum_p w(p)w(q)$，其中求和遍历这些块的所有下标。

记 $D(k)$ 为题面中分母为 $2H$ 的双重差分和。已验证的社区协方差恒等式给出 $D(k)=P(k)-b(k)$。这里 $b(k)$ 是每块前向、反射素数权之和的乘积除以 $H$，再对各块求和。我们沿用社区短区间估计的证明，将相对误差参数任取为正数，推出 $b(k)/n\to1/8$。这一极限在本文件内得到证明。[协方差恒等式](../../lean/Conjectures/Cuts/Taskefe3e130aa35ff5e27bf2ad1.lean) · [所用短区间模块](../../lean/Conjectures/Cuts/Task18e52fc2df7589fa986d789e.lean)

取平方根截断的 Möbius 除数权

$$
W(q)=\sum_{d\mid q}\mu(d)\max\{\tfrac12\log q-\log d,0\}.
$$

记 $M(k)$ 为对所有无平方因子的 $q=n-p$ 求和得到的 $\sum_p w(p)W(q)$。在素数上 $W(q)=w(q)/2$。对无平方因子、有奇数个素因子的合数，配对 $d$ 与 $q/d$ 得 $W(q)=0$。余下各层记为 $E_r(k)$，其中 $r=2,4,6,\ldots$ 是 $q$ 的素因子个数，保留 $W(q)$ 的符号。

恒等式为 $M(k)=P(k)/2+\sum_{r\ge2,\,2\mid r}E_r(k)$，对每个固定的 $k$ 只有有限层有贡献。令 $L(k)=E_2(k)+E_4(k)+\cdots+E_{198}(k)$。对无平方因子、至少有 200 个素因子且素因子数为偶数的 $q$，把 $w(p)\max(W(q),0)$ 相加得到 $T^+(k)$。对每个 $k\ge12$ 有

$$
M(k)\le P(k)/2+L(k)+T^+(k).
$$

## 三个解析前提

下表中的不等式各自要求对所有充分大的整数 $k$ 成立，$n=2^k$。小数在 Lean 中均为精确有理数。

| Lean 声明 | 所需不等式 |
| --- | --- |
| `CentreMomentFloor` | $M(k)\ge 0.1650396\,n$ |
| `LowEvenBudget` | $L(k)\le 0.110272\,n$ |
| `PositiveTailBudget` | $T^+(k)\le 0.000079978\,n$ |

特别地，$\limsup_{k\to\infty} L(k)/2^k<0.110272$ 足以给出第二行。第一行对应一阶中心矩，第三行需要高阶正部总量的统一上界。这三个不等式在本次提交中都作为假设。

代入可得 $P(k)\ge0.109375244\,n$。由已证极限，最终 $b(k)<0.1250001\,n$。两者相减给出 $D(k)>-0.015624856\,n$，比 $-n/64$ 高出 $0.000000144\,n$。已有拆法还包括直接要求 $P(k)\ge(8951/80000)n$ 的子题。本归约提出的子题分别估计截断除数矩、有限因子层和正尾。[已有素数对下界子题](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-756d10db76cd43da7f0162e7)

`differences_of_budgets` 允许替换各层常数。例如，一阶中心矩下界保持 $0.1650396\,n$ 时，有限层上界 $0.1102938\,n$ 配合正尾上界 $0.000058214\,n$ 也足够。`relaxed_low_budget` 形式化了这组常数的条件推论，两项新的上界仍作为假设。反过来，`pair_floor_of_oc105` 证明，一旦原题成立，对任意 $\varepsilon>0$，每个充分大的 $k$ 都满足 $P(k)/2^k\ge7/64-\varepsilon$。这说明需要在题面指定的窗口里找到具有正的归一化总权重的真实素数对。

## 复核

在仓库锁定的 Lean 工具链中运行

```sh
cd lean
lake build Conjectures.Cuts.Task18e52fc2df7589fa986d789e Conjectures.Cuts.Taskefe3e130aa35ff5e27bf2ad1
lake env lean ../research/notes/OC105FiniteEvenBudget.lean
```

末尾的 `#print axioms` 列出条件定理及中间结论的依赖。此次提交请求中心组复核归约和子题本身的价值。
