# 李–刘谱假设 S 的独立核查与谱假设 C 可行性勘查

2026-12-02 · 哥德巴赫主站 · 路线 `li-liu-spectral`

**在全局 Dirichlet GRH 下，取预定函数 $h_0(N)=\sqrt N/(\log N)^2$，论文真实 Hardy 算子的谱乘积在任意大的偶数模数上都有零点进入 S 指定的开半空间。** 这个推论合用李–刘式 (2.28) 和 Yilin Liu 预印本定理 1.1(2)。它使用光滑检验向量和收敛的谱乘积。发题文件要求的「对每个合格 $h$ 都成立」因而有条件反例。李–刘定理 1.1 则允许用一个预先选定、能单独证成 $S(h)$ 的慢速函数推出哥德巴赫渐近式。$h(N)=\log\log N$ 就是目前这条下界仍容许的一个选择。[李–刘，假设 S 与定理 1.1](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=3) · [Yilin Liu，定理 1.1](https://hexagonmath.org/pdf/2611.00788v1#page=1)

**原始 Lean 定义上也已有反例。** Leiming Fu 的联合工程以四元数谱函数和 Hardy 残差算子陈述 `Unconditional.prescribed`，对每个 $j$ 同时给出 $h^{(j)}$ 合格与 $\neg S(h^{(j)})$。原工程已接入本原 Dirichlet 特征的 GRH 定理。第三节列出可直接应用的声明、作者核验记录及本机独立回放的范围。[Fu，固定提交的闭合定理](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/WithGRH435/UnconditionalAudit.lean#L18) · [李–刘形式化的冻结依赖](https://github.com/subfish-zhou/conditional-goldbach-lean/blob/c55db645f3b4aed00374fe4aa1fcee2428c88c4b/formalization/ConditionalGoldbach/Definitions/Hypotheses.lean#L32)

**本次提交原算子上的 S 反例与待证候选 C。** 首轮勘查的两处文字冲突仍值得记录。命题 5.3 给出全边界算子是 $T_N\oplus0$，故同一 $N,h$ 的两个范数相等。引理 7.2 给出两个具体的加权积分值。旧题的冻结声明已有平台核验的反证记录。[命题 5.3 的证明](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=30)

## 一　实际连接的平台与冻结记录

本机工作分支是贡献者分支，取样分别使用了生产目录修订 `6fecd4af08116a19c7be3318979d2f81f1745161` 和上游主分支 `1ccf154db1869e69e4ea0790628af084ff720bf6`。12 月 2 日 11:30 至 11:31（北京时间），从生产的 `/api/catalogue-status` 和单题详情取样。在生产修订运行该版本的 `frontier.py`，比对通过，共 1,225 道静态题，其中 87 道的 `proved` 为假。旧题就属于这 87 道，须再读详情的反证裁决才能判断它已经结案。[生产目录](https://www.goldbach.tech/api/catalogue-status) · [上游路线](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/1ccf154db1869e69e4ea0790628af084ff720bf6/research/problems/goldbach/routes/li-liu-spectral)

| 题目（省略共同前缀 L-goldbach-li-liu-） | 生产记录 | 可以复用的结论 |
| --- | --- | --- |
| spectral-norm-region | resolved=true，proved=false，refutation.status=verified，作者 rachovsky | 冻结声明的否定，核验提交 96a5ffa5ca。[任务详情](https://www.goldbach.tech/api/task?lemma=L-goldbach-li-liu-spectral-norm-region) |
| spectral-zero-free-factor | 已证 | 对一个非零特征值的四元数二次因子，无零点当且仅当 $4\mu^2\eta(1-\eta)\le\delta^2$。[任务详情](https://www.goldbach.tech/api/task?lemma=L-goldbach-li-liu-spectral-zero-free-factor) |
| odd-character-projection | 已证 | 精确的奇特征加权投影，给出算术核的来源。[任务详情](https://www.goldbach.tech/api/task?lemma=L-goldbach-li-liu-odd-character-projection) |
| prime-power-removal | 已证 | 将明确的加权相关正下界转成中心区间内的素数对计数。[任务详情](https://www.goldbach.tech/api/task?lemma=L-goldbach-li-liu-prime-power-removal) |

这三个正向模块和旧题的反证模块都在经核验的导入表中。拟用 ID `L-goldbach-li-liu-hypothesis-s` 的单题接口返回 404。用该完整 ID 搜索上游开放 PR，命中 0 条。本地 63 页 PDF 与从山东大学 2026-11-13 发布页下载的 PDF 具有相同的 SHA-256，值为 `998f35a787a2f568113fac12caf5a9a799f537e83a5e649be25f3a76ac81bc58`。[核验模块表](https://jenkins-hook.goldbach.tech/verified-imports.json) · [预印本发布页](https://mrc.sdu.edu.cn/english/info/1018/1514.htm)

## 二　必须在发题前解决的两处文字冲突

**范数能否严格变大。** 写 $E=L^2(\Gamma_N,|ds|)$，$H\subset E$ 为同一个全纯 Hardy 函数的两条边界迹构成的闭子空间，$A=\widetilde T_N$ 为论文真实加权残差在 $E$ 上的边界算子。原文在 GRH$(N)$ 下证明 $A=A^*$、$\operatorname{ran} A\subset H$。取 $y\in H^\perp$，对每个 $x\in E$ 有 $\langle Ay,x\rangle=\langle y,Ax\rangle=0$，故 $Ay=0$。于是 $A=T_N\oplus0$。对 $x=h+y$，有 $\|Ax\|=\|T_Nh\|\le\|T_N\|\,\|x\|$，而限制到 $H$ 给出反向不等式。这正是论文第 30 页的分解，同时给出**算子范数**相等。旧题冻结声明外层为 $\exists h$，其宽度上界与范数测试同在充分大偶数及局部 GRH 的前提之后。原发题要求对每个事先固定的合格 $h$ 陈述 S。即便修齐核和测试向量，也不能把某个 $h$ 的结论直接用于每个 $h$。[命题 5.3 及证明](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=29)

**引理 7.2 中究竟是什么相消。** 对论文专门选择的 Mellin 权，引理的两式分别给出 $I_D=D(N)$ 和 $I_{\mathcal K}=-c_\phi\mathfrak S(N)$。所以残差的加权值为

$$
I_{\mathcal P}-I_D-I_{\mathcal K}
=\mathcal P(N)-D(N)+c_\phi\mathfrak S(N)
=c_\phi\mathfrak S(N)-G(N).
$$

其中 $\mathcal P(N)$ 表示论文的奇特征加权矩。模型内部的两个差族与负和族在移线时抵消密度级数的极点，给出上述模型值。引理没有给出 $I_D+I_{\mathcal K}=0$，也没有给出任意 Hardy 测试向量上的两项抵消。后续若用检验函数攻击 S，必须在所选向量上计算真实模型的贡献。[式 (2.35)–(2.40)](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=14) · [引理 7.2，式 (7.5)–(7.6)](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=45)

旧题的反证依然有效。冻结文本对一般函数计算 Bochner 积分作为单位球测试，反证取平方不可积的输入，使该积分按库约定取零。冻结文本还把密度级数写成裸的无穷和，反证在不收敛的直线上把它化为零。这两步连同 $N=2^k$、有限列正交及 $3^j$ 的对角贡献，共同反驳了该文本。对真正的 Hardy 向量，缩放同时改变输出与输入范数。文献中的反例通过两个具体向量控制齐次比值，并实际计算所选向量上的模型核贡献。[原反证，第 203 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/96a5ffa5cadcd194033bf049796a597b79c1efeb/lean/Conjectures/Cuts/Refute3b538edaab3251e40f95b467.lean#L203) · [输入积分，第 701 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/96a5ffa5cadcd194033bf049796a597b79c1efeb/lean/Conjectures/Cuts/Refute3b538edaab3251e40f95b467.lean#L701) · [Yilin Liu，引理 2.1](https://hexagonmath.org/pdf/2611.00788v1#page=2)

指定 $h$ 的任务采用以下量词说明。

- 旧题的已核验反证针对其冻结的积分与级数表述。命题 5.3 给出真实边界算子与 Hardy 算子范数相等。请写明所取的 $h$。在全局 Dirichlet GRH 下，Yilin Liu 的范数下界排除了某些合格的增长率。
- The verified refutation applies to the integrals and series in the frozen task. Proposition 5.3 gives equal norms for the paper’s boundary operator and its Hardy restriction. Specify the function $h$. Under global Dirichlet GRH, Yilin Liu’s norm lower bound rules out some admissible rates of growth.

## 三　真实 Hardy 算子上的反例与仍可用于哥德巴赫的假设

按式 (1.7) 固定 $h:\mathbb N\to\mathbb R$，处处为正，趋于无穷，$\eta_N=h(N)^2(\log N)^3/[N\mathfrak S(N)]$ 在充分大偶数上至多 $1/4$。记 $S(h)$ 为存在 $N_1(h)$，使每个 $N\ge N_1(h)$ 的偶数在 $\mathrm{LocalGRH}(N)$ 下满足

$$
\forall q\in\mathbb H,\qquad
\operatorname{Re}q>1-\eta_N\ \Longrightarrow\ X_N(q)\ne0.
$$

这里 $\delta_N^2=\mathfrak S(N)(\log N)^3/N$，$X_N$ 用紧自伴的 **Hardy 算子** $T_N$ 的全部非零实特征值按重数作积。依命题 5.3，$\sum_j\mu_j^2<\infty$。各因子在 $q$ 所在的同一个复切片内可交换。在紧集上，因子偏离 1 的绝对值之和收敛，且没有零因子时乘积极限非零。空积为 1。由逐因子字典取谱上确界，得到式 (2.28)

$$
\|T_N\|\le B_N(h)=\frac{\delta_N}{2\sqrt{\eta_N(1-\eta_N)}}=
\frac{\mathfrak S(N)}{2h(N)\sqrt{1-\eta_N}}.
$$

开半空间允许范数取等号。若只检查实 $q$，须保留整个 $(1-\eta_N,1)$。写 $q=x+v$，其中 $v$ 为纯虚四元数。因子为零时 $q(1-q)$ 为正实数，虚部 $(1-2x)v=0$，故非实零点的实部是 $1/2$。对实 $q\notin(0,1)$，每个因子至少为 1。以上是原文意义下的等价说明。[§2.4.1–2.4.4](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=10)

### 3.1　一个与奇异级数无关、宽度趋零的反例

记 $L=\log N$、$\sigma=\mathfrak S(N)$。预先取 $h_0(N)=\sqrt N/L^2$（$N=0,1$ 取 1）。它处处为正，且 $L^2=o(\sqrt N)$，所以 $h_0\to\infty$。第五节证明充分大的偶数上 $1\le\sigma\le3L$。于是

$$
\eta_N=\frac{1}{\sigma L},\qquad 0<\eta_N\le\frac1L\longrightarrow0.
$$

若 $S(h_0)$ 成立，式 (2.28) 对每个充分大且满足局部 GRH 的偶数给出

$$
\sqrt N\,\|T_N\|
\le\frac{\sigma L^2}{2\sqrt{1-\eta_N}}
\le\frac{\sigma L^2}{\sqrt3}
\le\sqrt3 L^3<L^4 .
$$

Yilin Liu 在 2026-11-21 预印本定理 1.1(2) 证明，对任意**固定**的 $D>0$ 和 $0<\varepsilon<1$，每个充分大的 $[X,2X]$ 内至少有 $X\exp(-(\log X)^\varepsilon)$ 个偶数 $N$，其中每个满足局部 $\mathrm{GRH}(N)$ 的 $N$ 都满足 $\sqrt N\|T_N\|>(\log N)^D$。取 $D=4,\ \varepsilon=1/2$。在全局 Dirichlet GRH 下，给定 $S(h_0)$ 声称的任意阈值 $N_1$，可取 $X\ge N_1$ 足够大，再在区间中选一个见证 $N$。此时同一范数同时小于与大于 $L^4$。全局 GRH 在这里的用途，是保证下界给出的无界模数组满足局部零点条件。若能独立证明该组中满足局部 GRH 的模数无界，这个较弱前提也够用。[Yilin Liu，定理 1.1(2)](https://hexagonmath.org/pdf/2611.00788v1#page=1) · [李–刘，式 (2.28)](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=12)

**下界的数学见证。** Liu 取光滑紧支撑权 $b$，以 $f(u)=b(Nu)$ 和在 1 两侧一小段上恒为 1 的光滑权 $g$ 生成两个 Hardy 向量。它们的范数由引理 2.1 的式 (2) 给出。对这个特定的混合矩阵元，支撑排除了算术对角项，模型在两次平移的积分中给出相同的值。式 (3) 因而读作

$$
\langle T_Nv_g,v_f\rangle=-\frac1N
\sum_{\substack{1\le m<N\\(m,N)=1}}\Lambda(m)b(m)
      \bigl(\Lambda(N-m)-\Lambda(N+m)\bigr).
$$

右端是有限和。论文在等差数列上对两个平移分别求平均，用 Buchstab 函数在 $u,u+1$ 的密度差找到无界多个模数，再用 Cauchy–Schwarz 取得范数下界。这里模型的相消经过 Mellin 延拓、移线和支撑计算。单位球中的向量均有有限的真实范数。已查阅原稿的定理、矩阵元恒等式和下界推导，算术估计按该预印本引用。其 v1 PDF 的 SHA-256 为 `511d7eb46b2e512ffb574b5341b4247d1c95bbe3e4001325e1a03f29a57715ee`。[矩阵元与范数](https://hexagonmath.org/pdf/2611.00788v1#page=2) · [等差数列与下界](https://hexagonmath.org/pdf/2611.00788v1#page=3)

### 3.2　从严格越界的范数交出一个谱零点

在选出的 $N$ 上，$T_N$ 紧且自伴，$\|T_N\|>B_N(h)>0$，故存在真实非零特征值 $\mu$，其绝对值为 $\|T_N\|$。由 $0<\eta_N\le1/4$ 及 $\delta_N>0$，

$$
\frac{\delta_N^2}{\mu^2}<4\eta_N(1-\eta_N),\qquad
q_+=\frac{1+\sqrt{1-\delta_N^2/\mu^2}}2\in(1-\eta_N,1).
$$

第一个严格不等式给出 $1-\delta_N^2/\mu^2>(1-2\eta_N)^2$，故根号为实数且落点严格进入开半空间。直接代入得 $1-(4\mu^2/\delta_N^2)q_+(1-q_+)=0$。以实数嵌入四元数，收敛谱积含这个零因子，因而 $X_N(q_+)=0$。这样对每个阈值都能交出偶数、局部 GRH 和实际的零点。一个固定模数上的数值反例不足以给出这个量词。[李–刘，谱积与单因子字典](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=10) · [命题 5.3](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=29)

若希望直接看见零点越过 $3/4$，本地 NumberTheory 分析已给出另一选择 $h_*(N)=\sqrt{N\sigma}/(2L^{3/2})$（在小 $N$ 上正值延拓）。它使 $\eta_N=1/4$，故 $B_N(h_*)=2\delta_N/\sqrt3$。取 Liu 定理中的 $D=2$，沿见证模数有 $\|T_N\|/\delta_N>\sqrt{L/\sigma}\to\infty$，此处用论文所引 $\sigma\ll\log\log N$。于是任意大阈值之后都存在上式中的 $q_+>3/4$。前一种 $h_0$ 只用初等上界，且 $\eta_N$ 趋于零。[Yilin Liu，第 1 页](https://hexagonmath.org/pdf/2611.00788v1#page=1)

### 3.3　形式化时应分别命名的命题

| 命题 | 数学结论 |
| --- | --- |
| `SAt h` | 对这个固定的 $h$，存在阈值，此后所有满足局部 GRH 的偶数都满足零点断言。其否定须对每个阈值交出一个严格越界的见证。 |
| `ForallAdmissibleS` | 对每个合格 $h$ 有 `SAt h`。在全局 Dirichlet GRH 和上述文献下界下，$h_0$ 反驳此式。 |
| `ExistsAdmissibleS` | 存在一个合格 $h$ 满足 `SAt h`。例如，若能证明预定的 $h(N)=\log\log N$（小 $N$ 正值延拓）满足 S，便可在定理 1.1 的 GRH 条件下得到哥德巴赫渐近式。 |

对这个慢 $h$，$B_N(h)\ge 1/(2\log\log N)$，而每个固定 $D$ 都有 $(\log N)^D/\sqrt N=o(1/\log\log N)$。Liu 给出的下界与这个上界相容。若要用一种范数下界排除**所有**慢速选择，一个足够的目标是找到固定 $c>0$，使任意阈值之后都有合格模数满足 $\|T_N\|\ge c\mathfrak S(N)$。因为 S 会给出 $\|T_N\|/\mathfrak S(N)\le1/(\sqrt3 h(N))\to0$。李–刘定理 1.1 的逻辑形式为固定 $h$ 后的条件蕴含 $S(h)\land{\rm GRH}\Rightarrow$ 加权渐近式。这里给出的反例否定相应的前件和它们所在的全称断言。[李–刘，定理 1.1 与式 (2.28)](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=4) · [Yilin Liu，定理 1.1 的量词](https://hexagonmath.org/pdf/2611.00788v1#page=1)

可比的公开基准是定理 6.2 的算子范数界 $\|T_N\|\le\|T_N\|_{\rm HS}\ll(\log N)^2$ 与宽度 $\eta_N^{\rm GRH}\asymp\mathfrak S(N)/(N\log N)$。若给定的 $S(h)$ 成立，式 (2.29) 给出 $\eta_N/\eta_N^{\rm GRH}\asymp h(N)^2(\log N)^4/\mathfrak S(N)^2\to\infty$。新半空间最终包含旧半空间，在同一算子上严格扩大已知排零宽度。对慢 $h$，主要缺口仍是此尺度上奇特征核、对角项与模型项的带符号残差估计。[定理 6.2](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=36) · [式 (2.29)](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=12)

下游可以逐个偶数接回。式 (2.39) 给 $c_\phi\mathfrak S(N)-G(N)=\langle T_Nv_N,v_N\rangle$ 且 $\|v_N\|^2\ll_\phi1$。代入 $B_N(h)$，在定理 1.1 的 GRH 范围内，最终 $G(N)\ge(c_\phi/2)\mathfrak S(N)$，其中 $c_\phi>0$。这正是已证题 `L-goldbach-li-liu-prime-power-removal` 可以消费的下界，得到中心区间的有序素数对。该推导是按论文核对的数学依赖，平台三个已证环节没有独立提供 $T_N$ 的构造或未知范数界。[§2.5.2–2.5.3](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=14)

### 3.4　现成的 Lean 反证可以怎样调用

Fu 的提交 `56090686f4dcc16147ea74548d52184b2cfa89cb` 在 Lean 4.35.0 中锁定 `conditional-goldbach-lean` 的 `c55db645f3b4aed00374fe4aa1fcee2428c88c4b`。后者把 `HardySpace a b` 定义为 Fourier–Laplace 权测度上的 `Lp ℂ 2`，对直接条带定义 `IsRawHardy` 同时要求两个平方模之和可积。命题 5.3 在大偶数与局部 GRH 下给出实际核的 `MemLp`、算子的紧性、自伴性、谱数据和非零算子的最大绝对特征值。`proposition_5_3_kernel_integrability` 给出每个 Hardy 向量和每个带内点上，两条边界积分各自可积。命题 4.4 证明 Beta 模型等于延拓模型。原始 `SpectralZeroFree` 量化全部四元数，作用在 `spectralQuaternion N (residualOperator ha N)` 上。这些声明给出了区分数学零与库默认值的可复查位置。[依赖锁](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/Analytic435/lake-manifest.json) · [Hardy 定义](https://github.com/subfish-zhou/conditional-goldbach-lean/blob/c55db645f3b4aed00374fe4aa1fcee2428c88c4b/formalization/ConditionalGoldbach/Definitions/Hardy.lean#L18) · [核与谱定理](https://github.com/subfish-zhou/conditional-goldbach-lean/blob/c55db645f3b4aed00374fe4aa1fcee2428c88c4b/formalization/ConditionalGoldbach/Proofs/HardyArithmeticTheorems.lean#L35) · [解析延拓](https://github.com/subfish-zhou/conditional-goldbach-lean/blob/c55db645f3b4aed00374fe4aa1fcee2428c88c4b/formalization/ConditionalGoldbach/Proofs/ModelContinuation.lean#L92) · [谱假设定义](https://github.com/subfish-zhou/conditional-goldbach-lean/blob/c55db645f3b4aed00374fe4aa1fcee2428c88c4b/formalization/ConditionalGoldbach/Definitions/Hypotheses.lean#L32)

取 $h^{(j)}(N)=\sqrt{N\sigma/(4L^{j+3})}$（$N\le1$ 取 1）。对任意 $j\in\mathbb N$，该工程的 `GoldbachSpectral435.Unconditional.prescribed j` 给出 `IsAdmissible (prescribedH j) ∧ ¬HypothesisS (prescribedH j)`。宽度为 $1/(4L^j)$，$j=0$ 就是第三节的 $h_*$。工程内用 `LFunction_eq_zero_re_of_isPrimitive` 兑现局部 GRH，故这个最终声明没有 GRH 形参。Fu 采用有限容斥和反向平移和构造范数下界。上述按 Liu 预印本进行的推导使用另一项可独立核对的算术输入。作者的审计记录报告联合导出通过 Lean 内核、con-leche 与 nanoda，`prescribed` 仅依赖三个标准公理。本次核读了固定提交、源定义与该记录。[闭合的 prescribed 定理](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/WithGRH435/UnconditionalAudit.lean#L19) · [原算子上的无界模数与真实零点](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/Analytic435/OriginalStatements.lean#L23) · [作者核验日志](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/verification/unconditional-audit.log)

有两个零值分支值得逐一核对。外部 `kernelOperator` 在找不到表示核的算子时返回 0，而命题 5.3 的第二项明确证明本题的 `residualOperator` 表示该核，故合格模数上存在这个表示。外部 `spectralQuaternion` 在找不到部分积的极限时也返回 0。`spectralPartialQuaternion_tendsto` 从实际谱数据证明部分积收敛，`spectralQuaternion_eq_zero_iff` 在 $\delta_N\ne0$ 时把零点等价为一个**非零特征值**的二次方程。算术残差的定义调用 `continuedModel`。这三处直接核对了反例所在参数上实际选中的分支。[算子定义](https://github.com/subfish-zhou/conditional-goldbach-lean/blob/c55db645f3b4aed00374fe4aa1fcee2428c88c4b/formalization/ConditionalGoldbach/Definitions/Operators.lean#L27) · [模型在残差中的调用](https://github.com/subfish-zhou/conditional-goldbach-lean/blob/c55db645f3b4aed00374fe4aa1fcee2428c88c4b/formalization/ConditionalGoldbach/Definitions/Model.lean#L40) · [谱乘积的定义](https://github.com/subfish-zhou/conditional-goldbach-lean/blob/c55db645f3b4aed00374fe4aa1fcee2428c88c4b/formalization/ConditionalGoldbach/Definitions/Spectral.lean#L32) · [收敛证明](https://github.com/subfish-zhou/conditional-goldbach-lean/blob/c55db645f3b4aed00374fe4aa1fcee2428c88c4b/formalization/ConditionalGoldbach/Proofs/SpectralProducts.lean#L108) · [零因子字典](https://github.com/subfish-zhou/conditional-goldbach-lean/blob/c55db645f3b4aed00374fe4aa1fcee2428c88c4b/formalization/ConditionalGoldbach/Proofs/SpectralProducts.lean#L171)

在 Fu 联合工程的导入环境中，题单全称量词对应以下直接推论。这里把 `False` 放在全称假设的作用域内。

~~~lean
import UnconditionalAudit

open ConditionalGoldbach

example : ¬ (∀ h : ℕ → ℝ, IsAdmissible h → HypothesisS h) := by
  intro allRates
  obtain ⟨admissible, fails⟩ := GoldbachSpectral435.Unconditional.prescribed 0
  exact fails (allRates _ admissible)
~~~

外部 `IsAdmissible` 的正性与增长只沿充分大偶数要求。题单所取的两个显式函数在全体大自然数上也趋于无穷。若需将只在偶数上指定的函数用于题单量词，可在奇数上改取 $N+1$，在小自然数上取 1。合格偶数上的宽度和谱结论均只读 $h(N)$。这段调用按源声明给出。首轮勘查独立回放了附录的 4.36 归约。第八节记录本次原算子证明的接口和核验。

同一工程还给出了存在式的**双向**判据 `some_actual_S_iff`。存在一个成功的 $h$ 当且仅当 $\|T_N\|/\mathfrak S(N)\to0$ 沿合格偶数成立。反向在 $\|T_N\|>0$ 时取 $h(N)=\min\{\log N,\mathfrak S(N)/(2\|T_N\|)\}$，算子为零时取 $\log N$，小指标另作正值延拓。趋零保证这个 $h$ 发散，上限 $\log N$ 保证其宽度合格。这里对零算子单独取值，见证模数的算子由严格正下界保证非零。因此要否定存在式，确切目标是在无界模数上找到一个固定的正比例，第四节给出等价的有限矩阵证书形式。[存在式与原始范数](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/Analytic435/ActualLimits.lean#L27)

## 四　Hardy 空间的三种实现及较短的精确表述

令 $\alpha=1/\log N,\ \beta=1/8,\ \Delta=\beta-\alpha$，取论文范围 $N>e^{10}$。两条边界各用正弧长 $dt$，平方范数为两条边界积分之**和**。论文的复内积在第一变量线性，Lean 的版本在第二变量线性，翻译矩阵元时要交换内积参数。

| 实现 | 如何与论文的 $H^2(S_N)$ 对齐 | 主要工作 |
| --- | --- | --- |
| Fourier–Laplace 模型 | 取 $L^2(\mathbb R,(e^{2\alpha\tau}+e^{2\beta\tau})\,d\tau)$。同一密度 $\psi$ 给出 $(2\pi)^{-1/2}\int\psi(\tau)e^{s\tau}\,d\tau$，两端迹分别是 $e^{\alpha\tau}\psi$ 与 $e^{\beta\tau}\psi$ 的逆 Fourier 变换 | 引理 5.2 给出等距满射。形式化时核对角频率与 Mathlib 的 $2\pi$ 约定、Plancherel、边界 $L^2$ 极限及满射性。适合构造实际空间。 |
| 闭包模型 | 在两份 $L^2$ 的 Hilbert 直和中，对紧频率支撑密度产生的**配对迹**取闭线性包 | 加权截断的稠密性与同密度等距性给出引理 5.2 的像。两端独立选择稠密子集取积会得到错误的全边界空间。 |
| 直接边界迹 | 依式 (5.1) 取带内全纯且成对竖线平方均值有界的函数，要求两端分别以 $L^2$ 收敛到所给迹 | 最接近原定义。需要存在性、唯一性、完备性、范数恒等式 (5.3) 和闭像。用 Lp 的几乎处处等价类表达边界，用全纯函数表达内部点值。 |

固定版 Mathlib 已有 $L^2$ Fourier 线性等距同构、正交投影、紧算子和再生核 Hilbert 空间。尤其 `RKHS.kerFun_dense` 已证明再生核向量的线性张成稠密。它们提供了一条可以审查的较短路线。[引理 5.2 与式 (5.1)–(5.3)](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=27) · [Mathlib 的 Fourier 同构](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/LpSpace.lean) · [Mathlib 的 RKHS 稠密性](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Reproducing.lean#L267)

**用所有有限组内点精确检测范数。** 命题 5.4 给出

$$
k_z(s)=\frac{1}{4\Delta}\csc\!\frac{\pi(s+\bar z-2\alpha)}{2\Delta},\qquad
W(s,z)=\langle T_Nk_z,k_s\rangle
=\frac{\mathcal E_N(s,\bar z)}{(1+s)(1+\bar z)} .
$$

任取两组带内点 $z_i,w_j$、任意复系数 $c_i,d_j$，按论文内积约定写
$G(z,c)=\operatorname{Re}\sum_{i,k}c_i\overline{c_k}\,k_{z_i}(z_k)$。它等于 $\|\sum_i c_i k_{z_i}\|^2$。一个与 S 在每个合格 $(N,h)$ 上等价的条件是

$$
\left|\sum_{i,j} c_i\overline{d_j}\,W(w_j,z_i)\right|^2
\le B_N(h)^2\,G(z,c)\,G(w,d)
\quad\text{对两组任意有限长度和全部内点、系数成立。}
$$

正向由算子范数与 Cauchy–Schwarz 得到。反向用两组再生核向量的有限线性组合逼近任意 $u,v\in H$。正交于所有 $k_z$ 意味着函数每个内点的值都为零。由半双线性型的连续性得 $|\langle T_Nu,v\rangle|\le B_N(h)\|u\|\|v\|$，取 $v=T_Nu$ 即得范数界（$T_Nu=0$ 直接成立）。配合 §2.4.2 就回到完整四元数半空间。这一推导只测试真实 Hardy 向量，保留了交叉矩阵元。取固定数量的采样点或只估对角元都会丢掉反向推导。该等价式在此作为勘查结果，未登记为新题。[命题 5.4 与再生公式](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=31)

还可以固定可数采样序列 $z_j=1/9+i/(j+1)$。对 $N>e^{10}$，其聚点 $1/9$ 在开条带内，与每个 $k_{z_j}$ 正交的 Hardy 函数在整条带上由全纯恒等定理为零。取任意两组有限支撑系数 $c,d:\mathbb N\to_0\mathbb C$，用上式的 $W$ 和 Gram 矩阵便可检验范数。每个见证只需有限项，每个阈值仍需一个越界模数。Fu 已有具体定理 `sampleBound_iff_norm`、`prescribed_S_iff_samples` 和 `no_S_iff_finite_obstructions`。最后一条的量词是存在**同一个** $\varepsilon>0$，对每个阈值都有合格 $N,c,d$ 严格违反 $B=\varepsilon\mathfrak S(N)$ 的界。这直接给出了平台可移植的存在式反证接口。对单个 $h$ 则把 $B$ 换成 $B_N(h)$。[固定采样与等价定理](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/Analytic435/FiniteSamples.lean#L91) · [存在式的有限见证](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/Analytic435/FiniteSamples.lean#L154)

## 五　定义根、退化检查与工作量

所查基线已有 `LiLiu.LocalGRH`、`singularSeries`、`zeroFreeWidth`（在 `ResearchSupport.Defs` 命名空间下）。该版本的根文件只有模块注释，检查器确实从 Mathlib 和根导入声明环境。未来用到现有或新增子模块时，须从根建立实际导入链。证明文件单独导入子模块不能改变冻结声明的解释环境。[定义根](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1ccf154db1869e69e4ea0790628af084ff720bf6/lean/ResearchSupport/Defs.lean) · [LiLiu 定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1ccf154db1869e69e4ea0790628af084ff720bf6/lean/ResearchSupport/Defs/LiLiu.lean) · [检查器](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1ccf154db1869e69e4ea0790628af084ff720bf6/lean/CheckLemma.lean#L906)

| 项目 | 定义模块应兑现的条件 |
| --- | --- |
| 除法、根号与自然数 | 把 $N>e^{10}$ 吸收到可依赖 $h$ 的阈值中。给出 $\mathfrak S(N)>0$、$\log N>0$、$\Delta>0$、$0<\eta_N\le1/4$。奇异级数的无穷积须有收敛至正值的依据。$p-2$ 取实数或复数减法且 $p>2$。四元数因子中的 $\delta_N$ 严格为正。 |
| 算术核 | 取 $w=s+\bar z$。奇特征的 $L'/L$ 取自相同模数的 Dirichlet $L$ 函数，处理非本原特征的有限 Euler 因子。在条带内用局部 GRH 排除分母零点。对角级数从 $n=1$ 起，$\Re w>0$，可用 $\sum(\log n)^2n^{-1-\Re w}$ 控制绝对收敛。 |
| 模型的延拓 | 用式 (2.12) 的 $\mathfrak S(N)(\pi/N)^w P_N(w)\zeta(1-w)X_1(s)X_1(\bar z)$。其中 $P_N(w)=\prod_{p>2,\;p\nmid N}(1+p^{-w}/(p-2))$，$X_1(s)=\Gamma((3/2-s)/2)/\Gamma((3/2+s)/2)$。用绝对收敛的 Euler 积和亚纯延拓后的 $\zeta$。边界有 $2\alpha\le\Re w\le1/4$，避开 $\zeta(1-w)$ 的极点，Gamma 商的参数实部为正。 |
| 积分和谱积 | 边界向量以真正的 $L^2$ 对象或带 MemLp 的等价表示给出。算术核需验证式 (5.5) 所给的四个边界乘积上的平方可积性及对应算子确实映入 Hardy 迹空间。需要无穷和、积之处使用 HasSum、HasProd 或独立的收敛证明。真实核的存在与收敛需独立于待证范数界，以免全称命题因前提为空而成立。谱积还需无零因子时极限非零。 |

奇异级数的正性可用一个独立的初等界。无限积的偏移量绝对可和，因为 $\sum_{p>2}(p-1)^{-2}\le\sum_{m\ge2}m^{-2}$。所有因子都在 $(0,1)$ 中，只保留素数对应的因子，乘积至少为 $\prod_{m=2}^\infty(1-m^{-2})=1/2$。再乘以 2 和偶数 $N$ 的各个局部修正因子，便有 $\mathfrak S(N)\ge1$。这样可以先证明分母非零，再定义和使用宽度。

反例需要的粗上界也可直接证明。把 $N$ 的不同奇素因子按大小列为 $p_1,\ldots,p_k$，则 $p_j\ge 2j+1$，故 $1+1/(p_j-2)\le1+1/j$。望远镜乘积给 $\prod_{j=1}^k (p_j-1)/(p_j-2)\le k+1$。由于 $3^k\le N$ 且 $C_2\le1$，得到 $\mathfrak S(N)\le2(k+1)\le 2(1+\log N/\log3)\le3\log N$ 对充分大的 $N$ 成立。两个界均适用于把式 (1.2) 按同一乘积公式延拓到奇数的约定。

下表是从头用固定版 Mathlib 实现各模块的**有效人日粗估**。已有的 4.35 实现给出了另一条路。可沿 `HardySpace`、`proposition_5_3`、`proposition_5_4_kernel_pairing`、`prescribed_S_iff_samples` 的实际依赖移植到 4.36，并分别核验。具体移植工时取决于两版 Mathlib 的差异，本次未进行兼容性构建。表中工时只计定义与等价性，不含慢速 $S(h)$ 的算术研究。[原实现的核与谱](https://github.com/subfish-zhou/conditional-goldbach-lean/blob/c55db645f3b4aed00374fe4aa1fcee2428c88c4b/formalization/ConditionalGoldbach/Proofs/HardyArithmeticTheorems.lean#L35)

| 建议放在 ResearchSupport.Defs 下的模块 | 可独立验收的工作 | 粗估 |
| --- | --- | ---: |
| LiLiuArithmeticKernel | 实现 (2.12)–(2.13)，收敛域、非零分母、Hermitian 约定，接入现有三项定义 | 3–7 |
| LiLiuHardyStrip | 选 Fourier–Laplace 或等价闭包模型，实现同密度的两端迹和等距性，并对照 (5.1)–(5.3) | 5–12 |
| LiLiuHardyOperator | 以明确的核构造有界算子，核验紧性、自伴、值域与 Hardy 限制，以及直接谱积所需的特征值平方可和 | 6–15 |
| LiLiuSpectralFunction | 对实际特征值计重数、构造收敛积，给出零点到范数的接口，接入已证单因子字典 | 4–10 |

如果选第四节的有限矩阵等价式冻结题面，算术核仍需完成。再生核显式公式和有限和定义可放入一个 `LiLiuHardyGram` 子模块，初估额外 2–5 人日。该估计以使用命题 5.3、5.4 的书面等价说明为前提。若要求把这两条命题从算术核开始完整内核化，仍需上表相应工作。如果采用谱积原文，则须保留全部非零谱及其收敛性。两种工作都不会自动提供 S 的范数估计。

## 六　初次勘查的核验边界

平台状态、冻结声明哈希、同路线三项已证模块、论文指定章节及抽象范数比较已经核对。生产和上游所取两次修订中，旧题 JSON 的文件 SHA-256 均为 `e4776ea76484589823b7e6e1cee847670fb185006f3c147048d74f76324ebf1e`，冻结声明 SHA-256 均为 `4bb09490470929f300ab336aa52ccec761a82c5cc8aa209d08bc9d5ce76d9e15`，与线上详情及目录哈希一致。两份 `gaps.json` 中该 ID 的整个对象相同。初次勘查只保存了研究材料。交付前再次读取旧题详情，冻结声明、反证提交与裁决字段和首次取样一致。

初次勘查交付报告和可回放的条件归约。旧题状态取自正式平台记录。归约通过本地 MCP-CI，当时对外部闭合证明的调查依据固定源码及作者的核验记录。[本轮 Lean 源码](LiLiuHypothesisSReduction.lean) · [发题审核规则](../../.agents/skills/goldbach-research-tasks/SKILL.md) · [上游旧题文件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1ccf154db1869e69e4ea0790628af084ff720bf6/research/problems/goldbach/routes/li-liu-spectral/tasks/L-goldbach-li-liu-spectral-norm-region.json)

## 七　从中央素数对倒推二维谱假设

要证明充分大偶数有素数对，可以让每个模数选择一个有利的中央检验方向。下面固定两个权，只控制它们在**真实算子** $T_N$ 的大正特征空间上的投影。候选假设记为 $(\mathrm C)$。它有一个可以直接用算术数据排查的必要条件，也有一个可以用源代码中已有的算子逼近来尝试证明的充分条件。核心的逐模数估计仍然开放。

### 7.1　预先固定中央权与谱截断阈值

令 $y=8(u-1/2)$，在 $|y|<1$ 上取 $b(u)=\exp[-1/(1-y^2)]$，在其余点取 0。定义 $m=\int y^2 b(u)^2\,du/\int b(u)^2\,du$，并把 $b$、$(y^2-m)b$ 分别按 $L^2(du)$ 范数归一化，得到 $F_0,F_1$。它们是实、对称、光滑、正交归一的中央权，支撑都在 $[3/8,5/8]$。开区间上 $b>0$ 且 $y^2$ 非常数，两个归一化分母均为正。用 $F_0,F_1$ 固定形状，再允许系数随 $N$ 改变。

对 $a=(a_0,a_1)\in\mathbb R^2$，设 $f_a=a_0F_0+a_1F_1$，$J_Na=v_{f_a,N}$ 为李–刘 Mellin 泛函的 Riesz 向量。以下所有模数均取偶数 $N>e^{10}$ 且满足 $\mathrm{GRH}(N)$。记 $\sigma_N=\mathfrak S(N)\ge1$，$D f(u)=f(u)/2-u f'(u)$。式 (2.37) 在实权上极化给出
$$
\operatorname{Re}\langle v_{f,N},v_{g,N}\rangle
 =\frac1{2\pi}\int_0^\infty
 \frac{(Nu)^{2/\log N}}{1+(Nu)^{-2(1/8-1/\log N)}}\, D f(u)D g(u)\,du .
$$
取 $u=e^{-\tau}/N$，记 $w_N(\tau)=e^{2\alpha_N\tau}+e^{2\beta\tau}$。Riesz 代表在权测度 $w_N(\tau)d\tau$ 下的密度是 $\sqrt u\,D f(u)/(\sqrt{2\pi}\,w_N(\tau))$。因 $|d\tau|=du/u$，两个 $\sqrt u$ 相乘恰好抵消雅可比 $1/u$，给出上式。取 $Q_N=J_N^*J_N$，在实系数上取实部。对中央支撑，分子至多 $e^2$，分母至少为 1，因此
$$
0<Q_N\le U I_2,\qquad
U=\frac{e^2}{2\pi}\sum_{i=0}^1\int_0^\infty |D F_i(u)|^2\,du,\qquad
t_N=\frac{\sigma_N}{4U}.
$$
$D f=0$ 的紧支撑光滑解只有零函数，故 $Q_N$ 正定。这是系数空间中的算子不等式。$I_2$ 对应 $\int f_a^2\,du=|a|^2$，Hardy 范数的 Gram 矩阵是 $Q_N$。后续门槛采用前一种归一化。[李–刘，式 (2.37)–(2.39)](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=14) · [命题 7.4 的证明](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=49)

### 7.2　谱假设与哥德巴赫结论

设 $P_{N,\mu}$ 为紧自伴 $T_N$ 对应非零实特征值 $\mu$ 的正交谱投影。定义实对称半正定矩阵
$$
H_N=\operatorname{Re}\!\left[J_N^*(T_N-t_N I)_+J_N\right],\qquad
(H_N)_{ij}
 =\sum_{\mu>t_N}(\mu-t_N)
    \operatorname{Re}\langle P_{N,\mu}v_{F_i,N},P_{N,\mu}v_{F_j,N}\rangle .
$$
这里 $x_+=\max(x,0)$。$t_N>0$，紧性保证每个 $N$ 的右侧只有有限多个不同特征值，每个投影已计入整个重数空间。该定义先对完整 $T_N$ 取正部，再限制检验向量。对一个截断矩阵先求正部会得到另一个对象。

> **候选假设 $(\mathrm C)$。** 存在 $N_0$，对每个 $N\ge N_0$、$N>e^{10}$ 且满足 $\mathrm{GRH}(N)$ 的偶数，都有 $\lambda_{\min}(H_N)\le\sigma_N/4$。

等价地，对每个这样的 $N$ 存在一个**实单位**系数向量 $a_N$ 满足 $a_N^{\mathsf T}H_Na_N\le\sigma_N/4$。在 $(\mathrm C)$ 里，权函数族、归一化方式、$U$、阈值规则和常数 $1/4$ 全部预先给定。每个 $N$ 可以选不同的 $a_N$。

**条件推论。** 对 $f=f_{a_N}$，李–刘恒等式给
$$
G_N(f)=\sigma_N\int f^2-\operatorname{Re}\langle T_Nv_{f,N},v_{f,N}\rangle .
$$
这里 $G_N(f)$ 沿用论文的 $1/N$ 归一化、$\Lambda(m)\Lambda(N-m)$ 和 $(m(N-m),N)=1$ 限制。$f$ 可能变号。可以先将任意实对称中央光滑权写成两个非负对称光滑权之差，用覆盖其支撑的固定非负光滑截断作上界，再对这两项和它们的和使用论文恒等式和实极化。两端都是二次型，故恒等式延伸到整个实平面。又因 $f(1-u)=f(u)$，每项的权为 $f(m/N)^2\ge0$。[李–刘，式 (2.31)–(2.39)](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=13)

标量不等式 $x\le t+(x-t)_+$ 经谱定理给出
$$
\operatorname{Re}\langle T_NJ_Na_N,J_Na_N\rangle
  \le t_N a_N^{\mathsf T}Q_Na_N+a_N^{\mathsf T}H_Na_N
  \le \sigma_N/4+\sigma_N/4.
$$
于是 $G_N(f_{a_N})\ge\sigma_N/2$。两份固定权保证 $K=\sup_u(F_0(u)^2+F_1(u)^2)<\infty$，对每个所选方向都有 $|f_{a_N}|^2\le K$。支撑内只要一个加数是高次素数幂，它的选择数至多 $\sqrt N+(\log_2 N)N^{1/3}$，指定该项后另一项就确定。两种顺序、每项至多 $(\log N)^2 K/N$，故这些项的总贡献为 $O_F((\log N)^2/\sqrt N)$，一致于 $a_N$。最终它至多为 $\sigma_N/4$。所余的有序素数对至少有
$$
\frac{\sigma_N N}{4K(\log N)^2}
$$
个，两个素数都在 $[3N/8,5N/8]$。也可先固定 $\psi\in C_c^\infty((1/3,2/3))$，对称、$0\le\psi\le1$，在 $[3/8,5/8]$ 上恒为 1。逐项有 $G_N(f_{a_N})\le K G_N(\psi)$，取 $c=1/(2K)$ 即可应用平台已证的固定权剔除定理。这个步骤避免把依赖 $N$ 的权直接送入一个阈值依赖于权的引理。[平台已证的高次素数幂剔除](https://www.goldbach.tech/api/task?lemma=L-goldbach-li-liu-prime-power-removal)

若用全局本原 Dirichlet GRH 兑现每个模数的局部条件，这条推导覆盖全部充分大偶数。要覆盖每个偶数 $N\ge4$，还须覆盖推导的实际阈值以下的偶数。Oliveira e Silva、Herzog 和 Pardi 的计算已到 $4\cdot10^{18}$。接回这个范围需要有效阈值及到达该阈值的区间证明。候选 C 要求中央窗口内的定量下界，强哥德巴赫本身只给无位置限制的存在性。这里建立的是 C 到充分大偶数哥德巴赫的方向。[计算验证范围](https://doi.org/10.1090/S0025-5718-2013-02787-1)

### 7.3　逐条对照已知反证

- **旧平台题。** 两个输入都是具体的 Hardy $L^2$ 向量，模型取式 (2.12) 的延拓，$H_N$ 的和只涉及有限个谱投影。旧反证使用的平方不可积输入进不了这个平面。谱假设在资格模数上要求明确存在的两个 Riesz 向量和真实算子的谱分解。[原始核的可积性](https://github.com/subfish-zhou/conditional-goldbach-lean/blob/c55db645f3b4aed00374fe4aa1fcee2428c88c4b/formalization/ConditionalGoldbach/Proofs/HardyArithmeticTheorems.lean#L64)
- **Yilin Liu 的混合矩阵元。** 反例的 $f(u)=b_1(Nu)$ 支撑在 $(0,1/10)$，$g$ 支撑在 $(4/5,6/5)$。二者及其导数和 $F_i$ 的支撑分离。代入 7.1 的配对公式知 $v_f,v_g$ 都正交于 $\operatorname{ran}J_N$。故原文给出的巨大 $|\langle T_Nv_g,v_f\rangle|$ 单独不能估出 $H_N$ 的最小特征值。$T_N$ 仍可能混合这两个正交空间，实际大正特征空间和中央权的投影正是 $(\mathrm C)$ 留给算术分析的量。[Yilin Liu，引理 2.1 的支撑与矩阵元](https://hexagonmath.org/pdf/2611.00788v1#page=2)
- **Fu 的实零点序列和 Meng 的有限模数证书。** 谱积的因子读入 $\mu^2$。范数和谱零点给出 $|\mu|$ 的信息。$(\mathrm C)$ 只累计正的 $\mu>t_N$，且每一项还要乘中央投影。Fu 的无界零点定理及 Meng 在四个 $2^k$ 上的 Rayleigh 商下界均未给出实际 $H_N$ 在**所有**实单位方向上的越界估计。严格否定 $(\mathrm C)$ 要对任意 $K_0$ 找到合格偶数 $N\ge K_0$，使 $H_N-(\sigma_N/4)I_2$ **正定**。[Fu 的真实零点序列](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/Analytic435/OriginalStatements.lean#L75) · [Meng，四个具体模数](https://hexagonmath.org/pdf/2611.00966v1#page=1)

若原 S 对某个合格 $h$ 成立，第三章的等价判据给出 $\|T_N\|/\sigma_N\to0$，故最终 $\|T_N\|\le t_N$ 且 $H_N=0$。反过来看，令 $T=0_2\oplus\begin{pmatrix}0&M\\M&0\end{pmatrix}$，把 $J$ 取作前两坐标的等距嵌入。后两坐标的混合矩阵元可达任意大的 $M$，而对每个 $t>0$ 均有 $J^*(T-tI)_+J=0$。这解释了 $(\mathrm C)$ 为什么容许原反证所测出的现象。

另取 $T=\begin{pmatrix}0&MI_2\\MI_2&0\end{pmatrix}$ 和同一个 $J$。此时 $J^*TJ=0$，代入计数恒等式的二维二次型会给出完整主项。可是正特征空间上的投影在前两坐标各占一半，所以 $J^*(T-tI)_+J=(M-t)I_2/2$（$M>t>0$）。取 $M$ 足够大就会违反 $(\mathrm C)$。这说明候选要求额外的正谱信息，单凭重写计数恒等式无法证明它。两个例子都是检验逻辑蕴含的有限维算子，真实算子上的中央投影仍需算术估计。

### 7.4　用算术下界筛查反例，用算子逼近尝试证明

**可反驳的必要条件。** 定义实际有限和矩阵
$$
(B_N)_{ij}=\frac1N\sum_{\substack{1\le n<N\\(n(N-n),N)=1}}
\Lambda(n)\Lambda(N-n)F_i(n/N)F_j(n/N).
$$
由对称性及 7.2 的极化恒等式，有 $\operatorname{Re}(J_N^*T_NJ_N)=\sigma_N I_2-B_N$。由 $(x-t)_+\ge x-t$，
$$
H_N\succeq L_N,\qquad L_N=\sigma_N I_2-B_N-t_NQ_N .
$$
此处 $\succeq$ 表示二次型之差半正定。若能在无界多个合格模数上严格证得 $\lambda_{\min}(L_N)>\sigma_N/4$，就反驳了 $(\mathrm C)$。只检查 $\lambda_{\max}$、某一个方向或有限多个模数都不满足该否定量词。

按 7.1 的固定权，浮点筛查了 $22028\le N\le80000$ 的全部 28,987 个偶数。$\Lambda$ 由素数幂筛生成，$B_N$ 直接作有序有限和，$Q_N$ 用 $y\in[-1,1]$ 的 192 点 Gauss–Legendre 求积，$C_2$ 的 Euler 积取到 $10^6$。得到 $m\simeq0.1149272458,\ U\simeq600.24939$，下面两行是这次筛查对应的两个极值。

| 偶数 $N$ | $\lambda_{\min}(L_N)/\sigma_N$ | $\lambda_{\max}(L_N)/\sigma_N$ |
| ---: | ---: | ---: |
| 22,922 | −0.00568 | 0.51757 |
| 26,482 | 0.19103 | 0.20851 |

区间内有 169 个偶数的**最大**特征值超过 $1/4$，最小特征值的最大观测值约为 0.19103。首行展示了要求所有方向同时小时会遇到的有限模数障碍。对表中两个模数，另用逐项整数分解和自适应积分复算，得到了相同的五位小数。上述数值使用双精度与截断 Euler 积，只测了 $H_N$ 的下界 $L_N$。判断某个 $N$ 满足 $(\mathrm C)$ 需要 $H_N$ 某方向的**上界**。

**一条可计算的充分条件。** 令 $\widetilde T_N$ 为 Fu 的 `primeResidual`，其算术两项由截断素数幂 Gram 算子和对角算子给出，连续模型照原式保留。已公开的 `residual_error` 在合格模数上给出 $\|T_N-\widetilde T_N\|\le C/(\log N)^{16}$。定义
$$
(D_N)_{ij}=\operatorname{Re}\langle\widetilde T_N v_{F_i,N},
                                      \widetilde T_N v_{F_j,N}\rangle .
$$
以下**充分估计**只涉及这个二阶 Gram 矩阵。要求对每个充分大的合格偶数有
$$
\lambda_{\min}(D_N)\le\frac{\sigma_N^2}{16U}.                 \tag{7.1}
$$
取它的实单位最小特征向量 $a$，即得 $\|\widetilde T_N J_Na\|\le\sigma_N/(4\sqrt U)$。截断误差作用于 $J_Na$ 至多为 $C\sqrt U/(\log N)^{16}$，因 $\sigma_N\ge1$，最终可用同一预算 $\sigma_N/(4\sqrt U)$ 支付。现在 $\|T_NJ_Na\|\le\sigma_N/(2\sqrt U)$。对任意实 $x$ 和 $t>0$，$(x-t)_+\le x^2/(4t)$，在 $x\ge t$ 的情形即 $(x-2t)^2\ge0$。应用谱定理，
$$
a^{\mathsf T}H_N a\le\frac{\|T_NJ_Na\|^2}{4t_N}\le\frac{\sigma_N}{4}.
$$
要算的是两个已指定向量的像及其三个实 Gram 元。式 (7.1) 也会惩罚大负谱在测试向量上的投影，因此它可能先于 $(\mathrm C)$ 失效。独立的研究缺口是：利用奇特征的符号和模型相消，对**逐个**大偶数证成 (7.1)，或直接对正谱超出阈值的加权和证成 $(\mathrm C)$。Fu 的误差界只支付替换算子的误差。[Fu，截断算子定义与误差定理](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/Analytic435/PrimeResidual.lean#L18)

本地 NumberTheory 分析《彻底证明Goldbach的分析》已提出单个中央向量上的大正谱投影。这里给出的增量是两个预先指定的权、逐模数选方向、按 $\mu-t_N$ 计价的有限谱和，以及一对方向相反的矩阵检验。固定常数 $1/4$ 用来给低谱和超额正谱各分配四分之一主项。对真实算子统一获得这份裕量仍是候选假设的内容。

### 7.5　已核验的归约

在带有合格模数和局部 GRH 证明的定义域上构造 $T_N$，并对 $v=J_Na$ 取标量谱测度 $\nu_v(B)=\|{\bf1}_B(T_N)v\|^2$。其总质量为 $\|v\|^2$，支撑包含于 $[-\|T_N\|,\|T_N\|]$，故恒等函数和 $x\mapsto(x-t_N)_+$ 都可积。这给 Lean 中的积分提供非退化的输入。MCP-CI 作业 `ci-046915-df79fb0f` 用已有 Mathlib 缓存和 Lean 4.36.0 核验了从该有限测度的质量、阈值和尾积分得到主项一半的归约，以及式 (7.1) 所用的标量上界。两项声明仅依赖 `propext`、`Classical.choice`、`Quot.sound`。真实算子上的谱质量估计 $(\mathrm C)$ 和 (7.1) 均属于待证输入。

<details>
<summary>本章通过核验的 Lean 源码</summary>

~~~lean
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory

namespace CentralSpectralTest

theorem mass_gap (ν : Measure ℝ) [IsFiniteMeasure ν] {t U σ : ℝ} (ht : 0 ≤ t)
    (mass : ν.real Set.univ ≤ U) (cut : t * U = σ / 4)
    (mean_int : Integrable (fun x : ℝ => x) ν)
    (tail_int : Integrable (fun x : ℝ => max (x - t) 0) ν)
    (tail : (∫ x, max (x - t) 0 ∂ν) ≤ σ / 4) :
    σ / 2 ≤ σ - ∫ x : ℝ, x ∂ν := by
  have const_int : Integrable (fun _ : ℝ => t) ν := integrable_const t
  have upper : (∫ x : ℝ, x ∂ν) ≤ ∫ x, t + max (x - t) 0 ∂ν :=
    integral_mono mean_int (const_int.add tail_int)
      (fun x => by linarith only [le_max_left (x - t) 0])
  rw [integral_add const_int tail_int, integral_const, smul_eq_mul] at upper
  have mass_bound := mul_le_mul_of_nonneg_right mass ht
  linarith only [upper, mass_bound, cut, tail]

theorem excess_le_square (x : ℝ) {t : ℝ} (ht : 0 < t) :
    max (x - t) 0 ≤ x ^ 2 / (4 * t) := by
  apply (le_div_iff₀ (by positivity : 0 < 4 * t)).2
  rcases le_total x t with h | h
  · rw [max_eq_right (by linarith : x - t ≤ 0)]
    nlinarith only [sq_nonneg x]
  · rw [max_eq_left (by linarith : 0 ≤ x - t)]
    nlinarith only [sq_nonneg (x - 2 * t)]

#print axioms mass_gap
#print axioms excess_le_square

end CentralSpectralTest
~~~

</details>

## 八　提交的两道冻结题

### 8.1　指定宽度的真实谱零点

题目 `L-goldbach-li-liu-hypothesis-s-refutation` 用 $h^{(1)}$。其 Lean 声明先交付 $h^{(1)}$ 的正性、趋于无穷、最终的宽度公式和上界。随后对任意阈值交付一个更大的合格偶数、一个满足再生核刻画的紧自伴算子、一套完整 Hilbert 特征基、平方可和的谱、禁区内的实点、非零特征值的零因子，以及四元数部分积收敛到零的证据。再生核刻画要求两个点均在条带内部，并逐项给出对角级数、Euler 积、奇特征分母和 Fourier–Laplace 积分的定义域证据。命题 5.4 用同一核给出该刻画。所有再生向量张成的子空间稠密，因此这些矩阵元确定 $T_N$。[冻结题面](../problems/goldbach/routes/li-liu-spectral/tasks/L-goldbach-li-liu-hypothesis-s-refutation.json)

`LiLiuHypothesisSRefutation` 把 Fu 的无界零点定理用于 $j=1$，用命题 5.3、5.4 交出实际算子及谱数据，再从零点字典提取非零特征值的二次方程。代入真零因子后，`spectralPartialQuaternion_tendsto` 给出题面要求的极限。合格模数上的局部 GRH 使用联合工程已经证明的 `Unconditional.local_GRH`。本机用 Lean 4.35.0 和现有缓存重放外部谱论依赖后，用作业 `ci-046965-b9216def` 核验了接受局部 GRH 输入的完整冻结结论。退出码为 0，仅依赖 `propext`、`Classical.choice`、`Quot.sound`。完整联合工程的本机作业超时。GRH 闭合步使用固定提交的公开联合内核记录，平台上的正式证明裁决另行登记。[完整 Lean 证明源码](LiLiuHypothesisSRefutation.lean) · [上游联合工程验证说明](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/tree/56090686f4dcc16147ea74548d52184b2cfa89cb/verification)

### 8.2　候选 C 的正谱量

题目 `L-goldbach-li-liu-hypothesis-c` 使用同一核以及第七节固定的两权。题面把 Riesz 向量写为加权 $L^2$ 中具有明确密度的元素。取完整的正交特征基 $(e_j)_j$ 和实特征值 $(\mu_j)_j$，先令 $v=a_0v_{F_0,N}+a_1v_{F_1,N}$，其中 $a_0^2+a_1^2=1$，再用 `HasSum` 陈述
$$
\sum_j(\mu_j-t_N)_+\,|\langle e_j,v
angle|^2\le\sigma_N/4.
$$
$U>0$，所以合格模数的 $t_N>0$。平方可和意味只有有限多个非零项。把同一个特征值的项合并，就得到第七节按正交谱投影写出的矩阵二次型。每个模数可以选择自己的系数。待证明的核心是正谱超过阈值的质量上界。[冻结题面](../problems/goldbach/routes/li-liu-spectral/tasks/L-goldbach-li-liu-hypothesis-c.json)

## 九　红队 I　什么结果能封住弱谱假设

先固定李–刘式 (2.12) 的真实核。第 9.1 节研究经过两个 Hardy 权读取的混合矩阵元。后两节要求同一个模数交出紧自伴实现、完整特征基和收敛谱矩，使用条件与第八章相同。父题仍为 `L-goldbach-binary-pointwise-positivity`。三题均按完整 ID 领取。文献与在审任务查重取样于 2026-12-02。[李–刘原文，定理 6.2、式 (2.35)–(2.39)](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf) · [在审固定模数阈值 #7170](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7170)

### 9.1　宏观混合矩阵元排除全部趋零范数版本

`L-goldbach-li-liu-macroscopic-mixed-obstruction` 固定 $b(u)=\rho(64u-1)$，其中 $\rho(t)=e^{-1/[t(1-t)]}$ 在 $(0,1)$ 内定义，其余为 0。令 $\theta(p)=\log p$（$p$ 为素数），其余为 0。待证估计为
$$
\frac1N\left|\sum_{\substack{1\le m<N\\(m,N)=1}} b(m/N)\theta(m)
   \bigl(\theta(N-m)-\theta(N+m)\bigr)\right|\ge c\sigma_N
$$
对无界多个合格偶数成立，$c>0$ 固定。第一个权支撑在 $[1/64,1/32]$，第二个权取在 $1\pm\operatorname{supp}b$ 上恒为 1 的光滑函数。Yilin Liu 的引理 2.1 证明连续模型在这个矩阵元上精确相消。两向量的范数有固定上界，高次素数幂只耗 $O((\log N)^2/\sqrt N)$。由此恢复同一算子上 $\sqrt N\|T_N\|>(\log N)^D$ 的无界序列结论，并加强为 $\|T_N\|\ge c'\sigma_N$。原 S 的任何合格增长函数都要求 $\|T_N\|/\sigma_N\to0$，所以都会在这个序列上失败。切入口是给两条加法直线使用同一主弧，剥离相等的局部因子后估计带符号余项。两项的 Hardy–Littlewood 预测若都成立，将给出相消，这正是本题检验的强反方向。[Yilin Liu，引理 2.1、定理 1.1(2) v1](https://hexagonmath.org/pdf/2611.00788v1#page=2) · [Fu，无界模数的范数下界](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/Analytic435/OriginalStatements.lean#L13)

### 9.2　中央全正部排除 C 及导数有界的正谱预算

`L-goldbach-li-liu-central-positive-obstruction` 对每个固定 $R>0$ 找无界多个合格偶数。在每个这样的 $N$，对所有支撑在 $[1/3,2/3]$、实对称且 $\int f^2=1$、$\int(|f'|^2+|f''|^2)\le R$ 的光滑权要求
$$
\langle (T_N)_+ v_{f,N},v_{f,N}\rangle\ge\sigma_N.
$$
对任一 $t\ge0$，$t\|v\|^2+\langle(T_N-tI)_+v,v\rangle$ 下界仍为 $\sigma_N$。取大到容纳 C 的两个固定权的预算，在 C 的阈值上单是超额正谱也有 $3\sigma_N/4$，超过 C 的 $\sigma_N/4$。对标 Liu 的全范数下界和 Meng 的有限模数 Rayleigh 商，这里同时读正号、完整特征空间的投影、无界模数和整类权。固定任一非零中央权即可从新结论恢复同一尺度上的全范数无界序列结论。可先用 $(x^2+Mx)/(2M)\le x_+$（$|x|\le M$）在有限个 Hardy 向量上做二阶矩下界。把 $H^2$ 有界权类覆盖到 $H^1$ 时，需要在同一模数上支付网格误差和 $\|T_N\|$ 的代价。仍需第 9.3 节检验负谱抵消。[Meng v1，定理 1.1](https://hexagonmath.org/pdf/2611.00966v1#page=1) · [Yilin Liu v1，定理 1.1(2)](https://hexagonmath.org/pdf/2611.00788v1#page=1)

### 9.3　带符号预算封住原窗口及任一固定内部窗口

`L-goldbach-li-liu-window-signed-obstruction` 对每个固定 $j\ge3$ 取光滑对称平台权 $f_j$，在 $[1/j,1-1/j]$ 恒为 1，支撑于 $[1/(j+1),1-1/(j+1)]$。在无界多个 $4\mid N$ 上，要求同时核查下面两条谱不等式。记 $M=\sigma_N\int f_j^2$，$Q^\pm$ 为两侧完整谱质量，$P$ 为至少包含一个高次素数幂的实际计数贡献，$g=(\log 2)^2/(2N)$。取 $U=e^2\int|Df_j|^2/(2\pi)>0$ 和 $t=\sigma_N/(8U)$。
$$
\langle(-T_N-tI)_+v,v\rangle\ge M/4,qquad
Q^+-Q^-\ge M-P-g.
$$
Fu 的第一物理尺度把李–刘恒等式扩到任意固定的内部紧支撑。于是加权真素数相关质量 $M-Q^++Q^--P\le g$。对大模数且 $4\mid N$，表示素数必互异，且两者都与 $N$ 互素。窗口内任何一项至少重 $(\log 2)^2/N>g$，故整个窗口没有真素数对。$j=3$ 封住原窗口。任意一组固定在 $(0,1)$ 内部紧支撑的权，只要都落在同一固定窗口，也无法依靠这份恒等式得到所有充分大模数的正性。权若随 $N$ 逼近端点，需要新的尺度分析。

已知恒等式和 GRH 上界仍容许 $Q^+-Q^-$ 在 $O_{f_j}((\log N)^2)$ 尺度变化。本题要求在真实算子上核查两侧，另要求定量的大负谱尾。可尝试把真素数幂修正并入同一个有符号截断，保留两侧的共同误差，再用适配谱间隙的包络核查。单独的 $O((\log N)^{-16})$ 替换误差大于一对素数的尺度。两条不等式是待证的新估计。若证成，它们否决的是同一 Hardy 恒等式、同一固定支撑范围内的所有充分大 $N$ 正性方案。[Fu，第一物理尺度的恒等式](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/paper/S/hypothesis-S.tex#L211)

## 十　红队 II　从实际漏点倒推谱形状

此处的漏点是偶数 $N$ 没有任何双素数表示。为保留可独立检验的前提，第 10.1 节还纳入中央真素数质量很小的偶数。各题均对实际 Hardy 残差写出新估计。[已核验的高次素数幂剔除](https://www.goldbach.tech/api/task?lemma=L-goldbach-li-liu-prime-power-removal) · [Fu，`residual_error`](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/Analytic435/PrimeResidual.lean#L21)

### 10.1　漏点迫出按复重数计的正特征值

令 $k=\max(1,\lfloor(\log N)^2\rfloor)$，$A=\int\rho^2$，$D_0=\int(\rho')^2$。在 $[3/8,1/2]$ 放 $2k$ 个宽 $w=1/(16k)$ 的不相交内区间，并在 $[1/2,5/8]$ 镜像。每个实对称组合权用 $(2wA)^{1/2}$ 归一化。对任何实单位系数向量 $a$，其权 $f_a$ 有 $\int f_a^2=1$、$\int (f'_a)^2=256k^2D_0/A$、$\sup f_a^2\le 8k/A$。由式 (2.37)，$\|v_{f_a,N}\|^2\le U_k=e^2(1+256k^2D_0/A)/(2\pi)$。

若中央真素数质量 $\le A\sigma_N/(32k)$，每个这样的权至多承受 $\sigma_N/4$ 的真素数质量。高次素数幂一致耗 $O(k(\log N)^2/\sqrt N)$，最终也至多为 $\sigma_N/4$。所以每个单位方向的带符号残差至少为 $\sigma_N/2$。假设超过 $t=\sigma_N/(4U_k)$ 的复特征基向量少于 $k$ 个。每个复模式正交条件只用两个实维度，因此存在实单位系数向量与所有这些模式正交。其残差最多为 $tU_k=\sigma_N/4$，矛盾。这给出一个低阈值重数基准，实际漏点满足起始的小质量条件。

`L-goldbach-li-liu-miss-positive-rank` 要求同样前提下至少有 $k$ 个特征值超过 $\sigma_N/(4\sqrt{U_k})$，比低阈值基准从 $k^{-2}$ 提到 $k^{-1}$，且比同一算子上的单特征值字典多了增长的重数。可从 $\widetilde T_N$ 的辅助试验空间入手。若 $T_N-sI$ 在辅助空间压缩到负定块 $D$，中央块为 $A_0$，两块之间的配对为 $B$，在试验向量的图上可用 $A_0+B(-D)^{-1}B^*$ 检验正性。需估计真实非对角配对以克服导数代价。这一提高后的阈值正是第 10.3 节缩小适用范围的条件。[李–刘，定理 6.1、6.2](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=34)

### 10.2　在低阈值高重数分支寻找带符号候选

`L-goldbach-li-liu-miss-signed-tail` 只处理已经出现低阈值重数的模数。仍用同一族权，寻求一个单位方向满足
$$
\langle(T_N-tI)_+v,v\rangle-\langle(-T_N)_+v,v\rangle\le\sigma_N/8.
$$
因为 $x\le t+(x-t)_+-(-x)_+$，该方向的带符号残差至多 $3\sigma_N/8$，与漏点基准的下界冲突。低重数的模数已由第 10.1 节的低阈值推导覆盖。与 C 的固定二维空间及只读正部相比，这里维数随 $N$ 增长，并保留负谱的贡献。对标定理 6.2 的全局 $O((\log N)^2)$ 上界和 Fu 的算子逼近。先写标量函数为 $x-\min(x_+,t)$。线性项的替换误差是 $O(U_k(\log N)^{-16})=O((\log N)^{-12})$。有界部分需要另证对算子逼近有效的包络，再将两项预算同时代入。[李–刘，定理 6.2](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf#page=36)

### 10.3　在高阈值高重数分支测试全实 ERH

`L-goldbach-li-liu-miss-erh-split-pair` 在第 10.1 节的高阈值分支，要求固定中央权下的真素数对质量至少为 $\sigma_N/12$，且第一个素数在全实三次域 $\mathbb Q[\alpha]$ 完全分裂，$\alpha^3-4\alpha+1=0$。该多项式在 $\mathbb Q$ 上无有理根，判别式为素数 229，三根均为实。模未分歧素数 $p$ 的根数记为 $r(p)$，分裂指示为 $(1+2(r(p)-1)+\chi_{229}(p))/6$。对 $a,N-a\ne0\pmod{229}$ 的允许余类取平均，主项因子在 $229\mid N$ 时为 $1/6$，否则为 $(1-\chi_{229}(N)/227)/6$。因此 $\sigma_N/12$ 留出了定量余量。Kane 的分裂类渐近涵盖至少三个素数变量。单点 Chebotarev 估计及李–刘的 GRH 范数上界都缺少这里的两点下界。[Kane 2013](https://doi.org/10.1142/S1793042113500139) · [Grenié–Molteni，有效 Chebotarev](https://doi.org/10.5802/aif.3274)

在生产可导入 `lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean` 的 `Main`，用 `LFunction_eq_zero_re_of_isPrimitive` 对每个模数兑现局部条件，用 `LFunction_ne_zero_of_half_lt_re` 确保奇字符移线和二次符号扭曲的无零半平面。全实 ERH 使用本地 `lean/Migrated/erh-totally-real/main.lean` 的 `LiteratureERH.totallyReal_normTwist`，并用 `New.LSeriesHasSum_mul_vonMangoldtK`、`New.vonMangoldtK_prime_pow` 按有理范数展开素理想系数。三次域与任何圆分域的交为 $\mathbb Q$，故主项可与有理 Dirichlet 扭曲相减。还要补对 $q\le(\log X)^8$ 一致的有效误差，再剔除高次幂与 229，得到题面明确写出的 $r(p)-1$ 扭曲素数和。ERH 工程依赖 `averagedColmez`、`dasguptaKakde`、`dkswDyadicUnits` 三个具名文献公理，因此题面保留该单点误差为显式前提。前提得到兑现后，仍须在正谱高重数分支证明两点下界。它与第 10.1 节的高阈值结论联用即可排除充分大漏点。[生产 GRH 定理](../../lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean)

## 附录　本机 Lean 4.36 核验

追加红队题后的全目录检查为作业 `ci-046966-61e7c240`，2,541 条声明全部通过。20 项目录与发布测试通过。包括 S、C 在内的八个新增任务按 ID 隔离领取均返回 HTTP 201。旧任务的完整目录条目与主分支基线一致。

本附录的作业使用 Lean 4.36.0 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 的已有缓存。目录的 2,523 个冻结命题通过类型检查（`ci-046944-787d2ec6`）。两个新题均在隔离 SQLite 中按 ID 领取成功（HTTP 201）。第三项源码可直接回放，SHA-256 为 `99ea2acc2980fd629a39fc4f8f65eb06fd31eeb09f595fdb0931b58ab46c725b`。见证的类型包含偶性和资格谓词，实际调用时资格取 $N>e^{10}$ 及 $\mathrm{LocalGRH}(N)$。算子是各合格模数上的有界线性映射。代码独立证明 $h_0$ 合格，假定已给出奇异级数上下界和无界多个模数上的 $D=4$ 算子下界，在同一 $T_N$ 上否定 $S(h_0)$ 的范数形式及其全称闭包。末条定理构造严格越界特征值的实零点。[条件反证完整源码](LiLiuHypothesisSReduction.lean)

| 声明 | MCP-CI 作业 | 内核结果 |
| --- | --- | --- |
| LiLiuAudit.norm_eq_restriction | ci-046882-d1923a06 | exit 0，公理为 propext、Classical.choice、Quot.sound |
| LiLiuAudit.norm_le_iff_dense_matrix_elements | ci-046884-0e28756e | exit 0，公理同上 |
| LiLiuReduction.chosenRate_admissible、not_chosenRate_of_liu、not_forall_admissible_of_liu、real_factor_root | ci-046903-333e2123 | exit 0，无警告。四项均仅依赖上述三个标准公理 |

<details>
<summary>展开两个可分别回放的 Lean 文件</summary>

~~~lean
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric

namespace LiLiuAudit

theorem norm_eq_restriction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : Submodule ℂ E) [H.HasOrthogonalProjection] (A : E →L[ℂ] E)
    (sym : A.toLinearMap.IsSymmetric) (ran : ∀ x, A x ∈ H) :
    ‖A‖ = ‖A.restrict (p := H) (q := H) (fun x _ => ran x)‖ := by
  let T : H →L[ℂ] H := A.restrict (fun x _ => ran x)
  change ‖A‖ = ‖T‖
  have kill (z : E) (hz : z ∈ Hᗮ) : A z = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    exact (sym z (A z)).trans (Submodule.inner_left_of_mem_orthogonal (ran (A z)) hz)
  apply le_antisymm
  · refine A.opNorm_le_bound (norm_nonneg T) (fun x => ?_)
    have he := kill _ (Submodule.sub_starProjection_mem_orthogonal (K := H) x)
    rw [map_sub, sub_eq_zero] at he
    calc
      ‖A x‖ = ‖T (H.orthogonalProjectionOnto x)‖ := congrArg norm he
      _ ≤ ‖T‖ * ‖H.orthogonalProjectionOnto x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_left (H.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg T)
  · exact T.opNorm_le_bound (norm_nonneg A) (fun x => A.le_opNorm (x : E))

#print axioms norm_eq_restriction
end LiLiuAudit
~~~

~~~lean
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.DenseEmbedding

namespace LiLiuAudit

theorem norm_le_iff_dense_matrix_elements {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A : E →L[ℂ] E) (test : I → E) (dense : DenseRange test)
    {B : ℝ} (hB : 0 ≤ B) :
    ‖A‖ ≤ B ↔ ∀ i j, ‖inner ℂ (A (test i)) (test j)‖ ≤ B * ‖test i‖ * ‖test j‖ := by
  constructor
  · intro h i j
    exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul_of_nonneg_right ((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _))
  · intro h
    have closed : IsClosed {p : E × E |
        ‖inner ℂ (A p.1) p.2‖ ≤ B * ‖p.1‖ * ‖p.2‖} :=
      isClosed_le (((A.continuous.comp continuous_fst).inner continuous_snd).norm)
        ((continuous_const.mul continuous_fst.norm).mul continuous_snd.norm)
    apply ContinuousLinearMap.opNorm_le_of_re_inner_le hB
    intro x y hx hy
    have hxy := dense.induction_on₂ (p := fun x y =>
      ‖inner ℂ (A x) y‖ ≤ B * ‖x‖ * ‖y‖) closed h x y
    exact (Complex.re_le_norm _).trans (by simpa [hx, hy] using hxy)

#print axioms norm_le_iff_dense_matrix_elements
end LiLiuAudit
~~~

</details>
