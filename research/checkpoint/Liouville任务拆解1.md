# Liouville 任务拆解 #1 / Liouville tasks #1

## 蓝组的可测条件 / What blue measures

令 $\Omega(m)$ 按重数计素因子。对正整数，$F_z(m)=z^{\Omega(m)}$ 完全积性，$F_{-1}=\lambda$。蓝组测试 $F_{-t}(m)$ 和它的平方自由部分 $\mu(m)t^{\Omega(m)}$，其中 $0\le t\le1$。在区间 $(l,u]\subseteq(0,X]$ 中取指标 $n\equiv r\bmod q$，并要求 $d^2\mid v(n)$。两种函数都作用于 $m=v(n)/d^2$。正整数 $q,d\le\log(X+2)$，同一误差须覆盖所有区间、余类、平方层和实参数。

| 研究台 / Desk | 指标与原值 / Index and value | 蓝组容差 / Blue budget |
| --- | --- | --- |
| Goldbach | $X=N$ 偶，素数 $p<N$，$v(p)=N-p$ | 每个充分大的偶数，$E_N=\pi_{<}(N)/\log\log(N+16)$ |
| Twin primes | 素数 $p\le X$，$v(p)=p+2$ | $o(\pi(X)/\log\log(X+16))$ |
| Quadratic primes | 全体 $1\le n\le X$，$v(n)=n^2+1$ | $o(X/\log\log(X+16))$ |

Here $\pi_{<}(N)$ counts primes below $N$. The quadratic sample includes both parities. The little-o bounds use one threshold for all four test parameters and all intervals. At $t=1$ the channels give the ordinary Liouville and Möbius functions. Only $d=1$ tests the primality of the original value directly.

## 一个单侧观测何时足够 / A sufficient one-sided test

在同一个有限样本上取非负权 $w_i$、整数值 $m_i$ 和一个 $0<t<1$。记总质量为 $M$，二因子层质量为 $C_2$，所有 $\Omega\ge3$ 的奇数层总质量为 $T$。令 $S(t)=\sum_i w_i(-t)^{\Omega(m_i)}$。若所有正权样本都是非素数，则

$$ S(t)\ \ge\ t^2C_2-t^3T\ \ge\ -t^3M. $$

二因子项恰好贡献 $t^2$，其余偶数层非负，奇合数的单项损失至多为 $t^3$。因此以下任一情形足以在该样本中提取真素数。

1. 有一次单侧观测 $S(t)<-t^3M$。全部质量落在 $\Omega=3$ 时恰好取等，单凭 $M,t$ 不能把严格不等号改成等号。
2. 有一次上界 $S(t)\le E$，并有独立计数 $t^2C_2-t^3T>E$。可用的最大误差随二因子质量与奇合数尾的实测大小而变。蓝组的双侧平均给出这里需要的一侧，两个计数必须来自完全相同的样本。

若所有正权原值都大于一，且容许看完一个有限样本后任取极小的 $t$，则 $S(t)=-P_1t+O(Mt^2)$，其中 $P_1$ 为素数质量。此时能找到越过第一条阈值的 $t$ 与 $P_1>0$ 等价。可独立攻击的解析步骤是事先控制某个参数或参数范围的带符号误差，再用同一支撑上的因子质量兑现第二条阈值。

One damping parameter and one signed upper bound suffice in the second test. Choose the same support and weights for the unsigned factor counts. The first test has a sharp universal threshold for a bound that uses only total mass. The calculation gives a sufficient condition for each target. The optimal arithmetic error on each of the three sequences remains open. [Lean proof](LiouvillePrimeExtraction.lean)

对 Goldbach，须对每个待覆盖的偶数找到这样的 $d=1$ 窗口。若只处理 $N\ge N_0$，须另给 $4\le N<N_0$ 的偶数证书。孪生素数与平方加一只需对每个 $B$ 找到左端点 $l\ge B$ 的一个成功窗口。对平方加一，所得素数 $p=n^2+1$ 自动满足 $p\mid n^2+1$ 且 $n^2<p$，正好给出研究台终点。改变粗筛、权重、平方层或样本后，需要重新建立该样本的估计。

For Goldbach, supply a window at each even integer and verify the finite prefix if the bound starts at a threshold. For either infinitude problem, one successful window beyond each bound suffices. On the quadratic desk the accepted prime-endpoint equivalence also recovers the frozen largest-prime-factor endpoint.

## 红队的三个问题 / The three red-team questions

**Red 1 · 孪生素数。** 冻结的排除命题为“若真实孪生素数有限，则蓝组 Möbius 通道的统一小 $o$ 失败”。失败要求一个固定 $\varepsilon>0$ 和无界多个尺度。证明这个条件命题，再证明蓝组 Möbius 估计，才得到孪生素数无穷。模型层面已有一个简单对照。把所有 $p+2$ 为素数的输入权重改成零。Brun 上界给出至多 $O(X/\log^2X)$ 个删点。每个探针绝对值至多一，故同一权重在全部窗口、平方层、余类和阻尼上的改变量一致地是 $o(\pi(X)/\log\log(X+16))$。如果原样本通过，这个没有孪生素数质量的加权样本也通过。真实素数的反推仍需算术输入。[筛上界](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

Red 1 asks whether finite twins force a recurring failure in the actual prime sequence. The deletion model preserves every coarse test if the original sequence passes. The published task asks for the implication on the unweighted sequence.

**Red 2 · Goldbach。** 对每个偶数 $N\ge4$，若它没有任何双素数表示，是否在这个 $N$ 就能找到一个探针，其绝对值严格大于 $E_N$？此命题的否定恰是一个真实漏点同时通过全部测试。已验收的五次粗筛桥在漏点上强制 $L=M-2T_3$。研究切口是把这个粗筛集合上的带符号偏差转移到允许的窗口与容差上。单个漏点即可检验题目。[五次粗筛桥](../../lean/Conjectures/Goldbach/RoughFifthBridge.lean)

Red 2 asks for a violation at the missing integer itself. An asymptotic bound on other targets cannot decide the tests at that integer. The error budget and both channels are identical to blue’s.

**Red 3 · 平方加一。** 在真实自然数指标上构造一个全局权重 $0\le w(n)\le2$，让充分大的素数值 $n^2+1$ 全部取零权。模型在第 $j$ 层的质量是 $\sum_{n\le X,\ \Omega(n^2+1)=j}w(n)$。要求 $w-1$ 在全部蓝组测试中满足原统一小 $o$，另要求

$$\sum_{e\le\lfloor X^{1/4}\rfloor}\left|\sum_{\substack{n\le X\\e\mid n^2+1}}(w(n)-1)\right|
 \le {X\over\log^2(X+2)}.$$

$e=1$ 强制总质量为 $X+O(X/\log^2 X)$。其余项保留真实多项式的局部整除统计，包括实际平方因子与模根的约束。若原蓝组估计成立，对原样本和扰动各用 $\varepsilon/2$ 即可得模型的同一估计。正权支撑内只有有限多个素数值。证明自然数上的素数值本身有限仍是另一项数论结论。

Red 3 keeps the actual factorizations of $n^2+1$. The weight moves mass between indices. It must preserve every blue correlation and match the original counts for small divisors at a finer scale. This prevents a zero-mass model and tests whether parity information can detect the prime layer.

## 文献与复用 / Benchmarks and existing tasks

核对日期为 2026-12-03。下列文献确定了基准情形及各题尚缺的结果。

| 任务 | 可复核的基准与待证进展 |
| --- | --- |
| Goldbach 蓝 | 全段 $q=d=t=1$ 的平方自由通道恢复仓库的反射 Möbius 小 $o(\pi(N))$，新题另给速率与局部化。对普通 Möbius 通道，Davenport 的指数和界配合 Parseval 控制对 $N$ 的均方；把积分中 Möbius 和取上确界，并对素数和用 Parseval，即得几乎处处消去。取每个偶数仍缺逐点输入。[Davenport (1937)](https://doi.org/10.1093/qmath/os-8.1.8) |
| 孪生蓝 | Lü–Wang–Wu v2 定理 1 给整段 $\sum_{p\le X}\mu(p+2)=o(\pi(X))$；取 $q=d=t=1$ 可由新题恢复。注 1、2 讨论 Liouville 推广与速度。新题同时改变平方层、余类和阻尼。[原文](https://arxiv.org/html/2610.20242v2) |
| 平方蓝 | Srinivasan 对 $D=1$ 给出 $\lambda(n^2+1)$ 无穷变号。整段 $q=d=t=1$ 的新目标给出两种符号各密度 $1/2$。Iwaniec 的二殆素数定理提供另一条计数基准，素数层和半素数层的相对质量仍须估计。[Srinivasan](https://arxiv.org/abs/2104.15004v2) · [Iwaniec, pp. 171–188](https://doi.org/10.1007/BF01578070) |
| Red 1 | 在整段基准上增加有限孪生素数假设所迫使的定量失效。负 Möbius 质量可由三个或更多素因子的平方自由数贡献。显式陈氏尾界使用冻结的 Dirichlet GRH 前提，并仅控制至多两个素因子的候选总数。[Lü–Wang–Wu, Theorem 1](https://arxiv.org/html/2610.20242v2) · [陈氏题面](../problems/twin-primes/routes/10-explicit-chen-grh/tasks/L-twin-primes-chen-tail-grh.json) |
| Red 2 | 已验收粗筛恒等式只固定一个筛层上的线性组合。新题要求一个真实漏点给出大于明确预算的可观测偏差。[已验收桥](../../lean/Conjectures/Goldbach/RoughFifthBridge.lean) |
| Red 3 | Ford 的 §1 整数奇偶例与定理 2 说明普通整数筛输入的辨别限制。新题在二次值上保留真实模根计数与两族阻尼相关性。已有普通整数局部奇偶模型也使用了不同的样本。[Ford, pp. 1663–1666](https://ford126.web.illinois.edu/wwwpapers/asymsieve.pdf) · [普通整数模型](../problems/goldbach/routes/rough-fifth-parity/tasks/L-goldbach-wheel-local-parity-countermodel.json) |

The blue tasks ask for new arithmetic estimates. Red 1 and Red 2 ask for falsifiable implications about the actual primes. Red 3 asks for a single weighted distribution. The conditional extraction lemmas and the transfer of a change of weight are available in the Lean checkpoint.
