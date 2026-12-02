# 奇完全数的有限性 / Finiteness of odd perfect numbers

分站目标是 $\{n\in\mathbb N:n\text{ 为奇数},\ \sigma(n)=2n\}$ 有限，其中 $\sigma$ 包括正因子 $n$ 本身。空集也满足目标。Dickson 已证明固定不同素因子数时的有限性。若能一致控制 $\omega(n)=|\{p:p\mid n,\ p\text{ 素}\}|$，有限多个支撑大小的并集就给出终点。Nielsen 的因子链和规模界说明奇完全数至少有十个不同素因子，给有限性仍须一个上界。[Dickson, 1913](https://doi.org/10.2307/2370405) · [Nielsen, 2015](https://doi.org/10.1090/S0025-5718-2015-02941-X)

For each fixed number of distinct prime factors, Dickson proves finiteness. Blue seeks a bound shared by every odd perfect number. Red seeks sufficient arithmetic conditions for infinitely many actual odd perfect numbers that evade every proposed fixed cutoff. Both directions are open. [Conditional Lean proofs](checkpoint/OddPerfectFiniteness.lean)

## 蓝队 / Blue

对 $p^a\parallel n$ 与 $q\mid n$，取不同的素数 $p,q$。当 $q\mid\sigma(p^a)$ 且存在 $1\le h\le D$ 使 $p^h\equiv1\bmod q$ 时，计入 $q$。记被计入的不同 $q$ 的个数为 $C_D(n)$。同一个 $q$ 只计一次。若 $n$ 为奇完全数，则 $\prod_{p^a\parallel n}\sigma(p^a)=2n$。每个 $q\mid n$ 都整除某个源因子之和，而 $\sigma(q^a)\equiv1\bmod q$，故源素数与目标素数必不同。

| 开放任务 | 要求及用途 |
| --- | --- |
| [短阶上界](problems/odd-perfect/routes/blue-factor-chains/tasks/L-odd-perfect-short-order-cap.json) | 对每个固定 $D$，寻找 $A_D$ 使 $C_D(n)\le A_D$。分别研究 $q\mid p-1$ 的赋值和其余圆分因子。入边计数须合并重合的目标。 |
| [短阶覆盖](problems/odd-perfect/routes/blue-factor-chains/tasks/L-odd-perfect-short-order-coverage.json) | 选定同一对 $D,K>0$，证明 $\omega(n)\le K(1+C_D(n))$ 对所有奇完全数成立。素数进程估计进入这一步时需要控制两个端点都整除同一个 $n$ 的误差。 |
| [有限性终点](problems/odd-perfect/routes/blue-factor-chains/tasks/L-odd-perfect-finiteness.json) | 由两式得 $\omega(n)\le K(1+A_D)$。Lean 归约明确接收相应的有界支撑有限性定理。提交终点证明时仍须提供这个形式化输入，或给出其他完整证明。 |

The cap may depend on the order cutoff. The coverage bound must choose one cutoff and one constant before it sees the number. The checked reduction combines those quantifiers. Dickson’s fixed-support theorem is an explicit premise of that Lean proof.

## 红队 / Red

**候选。** 对每个 $j\ge1$，寻找 $n>j$、素数 $r>j$，使 $n$ 为奇数且有欧拉形 $e^{4a+1}s^2$，其中 $e\equiv1\bmod4$ 为素数且 $(e,s)=1$。同时要求

$$r\mid n,\qquad n\mid r\sigma(n),\qquad n\nmid\sigma(n),\qquad
 n<\sigma(n)<2n,\qquad j(2n-\sigma(n))<n,$$
$$2(j+1)(1+C_j(n))\le\omega(n).$$

第一行意味着 $r$ 处恰好差一个赋值单位，其他素因子处已满足整除，且丰度从下方趋于二。计算全部使用 $n$ 的真实素因数分解。拟奇完全数文献允许把复合因子当作形式因子，本题要求核对每个素数幂与真正的 $\sigma$。[候选题](problems/odd-perfect/routes/red-escape/tasks/L-odd-perfect-single-deficit-seeds.json) · [Spoof odd perfect numbers](https://doi.org/10.1090/S0025-5718-2013-02793-7)

**补全。** 在每个有候选的尺度，可选一个可修复的候选。寻找与 $n$ 互素的奇数 $u>0$，令 $m=nu^2$。要求 $r\mid\sigma(u^2)$、$u^2\mid\sigma(m)$、$\sigma(m)<3m$，且 $C_j(m)\le 2C_j(n)+1$。前两项分别偿还旧缺额并覆盖新素数幂。由乘法性和互素性得 $m\mid\sigma(m)$。又 $m<\sigma(m)<3m$，因而 $\sigma(m)=2m$。由 $n\mid m$ 得 $\omega(n)\le\omega(m)$，故 $(j+1)(1+C_j(m))\le\omega(m)$。对任意 $D,K,B$ 取 $j>\max(D,K,B)$，即可得到 $m>B$，且 $\omega(m)>K(1+C_D(m))$。[补全题](problems/odd-perfect/routes/red-escape/tasks/L-odd-perfect-coprime-square-repair.json)

The seeds are deficient integers. The repair must pay the old missing valuation and all valuations of the new square. Their conjunction produces arbitrarily large odd perfect numbers. Choosing a larger scale defeats any prescribed blue coverage constants. The separate existence and repair tasks supply the two open premises of this conditional result.

## 迁移工具逐项使用 / Migrated tools

核对基线为主仓提交 73079c58。下表覆盖该版本 lean/Migrated 的七个顶层工具目录。表中区分 Mathlib 已提供的可调用定理、迁移工程的具体切入点，以及跨到奇完全数所需的算术输入。目录旁的编译报告记录的是指定 GRH 工程。证明提交按领取响应提供的导入权限和固定工具链复核。[主仓迁移目录](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/73079c58402dbf7afde7fb54ff85d9b09b400222/lean/Migrated)

| 工具或工程 | 蓝队可直接使用或移植的步骤及其边界 |
| --- | --- |
| Adapter | GRH.lean 中 plattGRH_of_grh 把零点输入送入有限高度估计，可用于辅助进程素数界。SmallEvenInputBinaryGoldbach.lean 将有限偶数验证接到加法命题。使用这两个适配器时须先建立从相关进程或加法样本到 $q\mid\sigma(p^a)$ 的传递估计。 |
| Visio-Vanitas/buchstab-switching | k2、k3 的 RobinOmegaBound、omegaUpperFn 和 ReciprocalPrimeSums 提供因子数与倒数素数和的尺度。k4 与 shared 的有限区间证书可作片段覆盖范例。普通整数上的尺度仍随 $n$ 增长；短阶上界题要求固定 $D$ 后常数与 $n$ 无关。 |
| abc/.lean-packages 与 abc/LANA-Project | 固定版 Mathlib 的 Nat.perfect_iff_sum_divisors_eq_two_mul 和 Nat.Coprime.sum_divisors_mul 已在补全证明中实际调用。迁移快照的 PerfectNumbers.lean 处理偶完全数。LANA 的 TateCurvesTheta.Arithmetic.DivisorConvolution 提供整数因子和与反对角求和形式，Iut4Sec1.LocalField.Basic 提供离散赋值，FormalSchemes.LocalizationQuotient 提供局部化商。将几何对象用于短阶题须先逐素数证明与整数赋值的对应。 |
| abc/NanachiKyubey/KirtiJoshi-abc | LocalKummerCyclotomicCharacter 的 character_val 描述局部圆分角色。尝试将 $p^{a+1}-1=(p-1)\sigma(p^a)$ 写成互素三元组时，须移除公因子、估计根基并核实所用高度界。已有局部角色或 Θ 体积计算本身只提供相应局部量。 |
| calr3/ternary-goldbach | MinorArcs/LargeSievePrimes 与 LargeSieveProof 中的素数支撑大筛可估计进程权的均方。覆盖题还须排除单个奇完全数的因子支撑集中在均方例外集。Helfgott 的三素数表示可提供加法搜索输入，仍须额外证明所得素数进入同一 $\sigma$ 链。 |
| lixiang90/AnalyticNumberTheory-Lean | DivisorSums 的 sum_Icc_divisors_mul、sum_moebius_mul_sum_multiples 重排、反演有限整除计数。BrunTitchmarshFull 的 brun_titchmarsh_primeCounting 可控固定进程中的候选素数。覆盖题还需从全部进程候选中识别真正的目标素因子。 |
| lsernau/grh-lean | 可读版 grh_show_term 的 Main.lean 导出的定理 LFunction_ne_zero_of_half_lt_re。可用于导出进程计数所需的零点界。紧凑版有独立源码与导入规则。把解析输入用于本题仍需一个对 $n$ 的因子支撑有效的显式公式与误差。 |
| subfish-zhou/goldbach-lean | Mertens/Theorems 的 primeProduct_mertens_nat、primeProduct_mertens_isBigO 控制普通素数的欧拉乘积。可用 $\sigma(m)/m<\prod_{p\mid m}p/(p-1)$ 为补全的丰度上限设预算，或估计可能的目标素数。一个特定 $m$ 的素因子分布需要另证。 |

工作区另有四个独立 Git 检出。以下固定上游提交便于复核，各自的工具链与显式前提跟随原工程。

| 独立项目 | 可测试的用途 |
| --- | --- |
| PrimeGaps186 | 筛选小间距候选素数对，再检测双方实际整除同一个奇完全数以及一个真实 $\sigma$ 因子。186 结论保留原工程列出的三个输入公理。[固定源码](https://github.com/openai/PrimeGaps186/tree/61340d0b74163003b32756bb16e91d9209a5e330) |
| PrimeGapsLib | PrimeGapsTheory 给筛权，PrimeGapsCert 给数值证书。可用于对有限进程族筛选候选并核验权重。246 的归约需要 Bombieri–Vinogradov 输入；从近邻素数到短阶边仍需整除条件。[固定源码](https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477) |
| erh-totally-real | totallyReal_normTwist、cm_normTwist 可用于圆分实子域或 CM 域的素数分裂估计。保留原工程的三个文献输入，并明确从分裂类型到因子链的条件。[固定源码](https://github.com/AxiomMath/erh-totally-real/tree/c578e9b1b80b7d649bde82eb8f0ff02d176ae301) |
| ternary-goldbach | 独立归档中的有限证书与素数梯可用于复核候选区间的覆盖。将搜索证书用于奇完全数须额外证明该区间确有强制因子，且多区间结论对所有支撑都适用。[固定源码](https://github.com/elliotglazer/ternary-goldbach/tree/7effd3eb211cae9ad064daa1ce4cdd6d5db11ba9) |

The inventory covers the seven tracked project directories and the four additional local project checkouts. It records each input’s mathematical role. Only the Mathlib arithmetic and the conditional implications in the checkpoint were compiled for this desk. Contributors can reuse verified modules from all desks under the import rules on their claim.
