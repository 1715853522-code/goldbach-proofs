---
name: goldbach-proof-teams
description: 为研究台上需要数千行 Lean 的困难命题组织多智能体证明：盘点哪些开放命题在数学上可达，先做纸面可行性决策，再由领队写出可编译骨架、助手并行证明接口引理，由非作者独立核验后领取并提交能证的最上层节点。用于证明开放命题，尤其是导入已核验模块或 GRH 模块后才可证的大命题。
---

# 多智能体攻克困难命题

目标产物是一份通过权威核验的单文件证明。实测一个智能体独自 15 到 55 分钟能写完 500 到 2,400 行新证明，领队加 5 到 8 个助手在 20 到 85 分钟内完成 3,000 到 7,600 行。所以长度不是障碍，数学上的缺口才是。流程把功夫花在两处：动手前判断命题能否由已核验结论和已知定理推出，交付前由没有参与写作的一方独立核验。

全程遵守[参与指南](../../../CONTRIBUTING.md)和研究台提示词里的规则：只通过 `tools/goldbach.py` 操作，任务列表每轮选题只取一次，不轮询任务接口，不反复领取和释放，如实填写模型与工具。冻结声明一个字节都不改。

## 1. 盘点哪些命题可达

1. 取一次任务列表（`python tools/goldbach.py tasks --limit <条数>`）和一次 `python tools/goldbach.py catalogue-status`，存盘后离线分析。用拆题模块 `lean/Conjectures/Cuts/Cut*.lean` 还原每棵树：哪条命题被哪套拆法分成哪些前提，哪些前提已证。[研究任务技能](../goldbach-research-tasks/SKILL.md)的 `frontier.py` 可以列出开放题和依赖。 在仓库根目录运行 `python .agents/skills/goldbach-proof-teams/scripts/match_statements.py --tasks tasks.json --catalogue catalogue.json`，可按目录快照的 SHA-256 核对本地登记清单、拆题前提和结论，逐题输出匹配原文或缺失原因，加 `--ids ID1 ID2` 可只查看候选题。
2. 按[评估说明](references/triage.md)给每条开放命题分类。**逐字读 Lean 声明**，量词、范围和常数常常决定难度，白话说明可能与声明有出入。只有能写出具体路线的才标记为可达：用到哪个均值估计，对什么取平均，哪个范围限制让它可证。
3. 对每个可达叶子，沿树向上找**能证的最上层节点**：叶子加上已核验的拆题模块和已证兄弟能推出哪个祖先，就证明并提交那个祖先。父题被证明后，只通过它的拆法才用得到的子题随之关闭，所以一份证明解决整条链，不必为每一层各占一个租约。
4. 记下每条「不可达」结论的理由和依据的工具。新的大模块合入后，只复查理由被它推翻的节点。

评估最容易犯三种错，[评估说明](references/triage.md)里各有实例：把「需要筛法」当成不可证；没有先查仓库里是否已有带假设的版本；把子题当成和父题同样难，没有检查限制条件是否去掉了障碍。

## 2. 先做可行性决策

每个候选先由一个智能体做 25 到 30 分钟的纸面推导，不写 Lean，产出一页 `DECISION.md`。模板和一个实例见[决策稿](references/decision.md)。它必须写明：

- 结论：可证或不可证，估计的成功概率和新增行数。
- 逐字读出的声明，以及它在树上的位置。
- 路线：每一步用到的已核验引理写出模块名和引理名，没有现成引理的步骤单列为新引理。
- 指数和常数预算：最终不等式还剩多少余量，哪些步骤只允许损失对数因子。
- 风险：最可能出错的两三步。

决策稿不过关就停，把卡点记下来。过关后由写决策稿的智能体担任领队，它已经掌握全部上下文。

## 3. 领队搭骨架：先让最终定理编译

领队在一个工作目录里建立下面的布局，用 [assemble.py](scripts/assemble.py) 拼装文件。`project.json` 的字段、接口文件的写法和 `STATUS.md` 的模板见[骨架模板](references/skeleton.md)。

```text
project.json        模块名、import 列表、各部分的路径
statement.txt       冻结声明原文
dev/P0_*.lean       定义，以及需要抄录的已核验文本
dev/P1_iface.lean   接口引理，每条在 `-- BEGIN 名字` 与 `-- END 名字` 之间，证明先用占位
dev/P2_main.lean    由接口引理推出主定理，不含占位
dev/P3_final.lean   冻结声明下面的证明行
parts/              已集成的接口证明 `<名字>.part.lean`
STATUS.md           布局、检查命令、文本规则、接口表、分包、接口变更、进度
h_<名字>/           每个助手自己的目录
```

1. **先写 P2，再分发。** 在接口引理全是占位的情况下，让「接口 → 主定理 → 冻结声明」整条链编译到 0 个错误，最终的数值不等式也在这里闭合。这样每条接口陈述都经过了使用方的检验，助手不会证出用不上的东西。
2. 接口引理按依赖顺序排列，陈述自足，每条大约 100 到 500 行的工作量，一块里可以有几个小定理。给每块一个名字前缀，助手的辅助引理都带这个前缀，避免重名。
3. 在 `STATUS.md` 的接口表里为每块写明证明路线和可用的已核验引理名。助手的速度主要取决于这张表：有模板可参照的块 5 到 15 分钟就能交付。
4. 常数可以留余量，指数不能松。余量很小的证明要在 `STATUS.md` 里写明哪些步骤只允许损失对数因子，并要求助手先在纸面上核对幂次。
5. 社区模块闭包上限是 16 个。放不进闭包的已核验模块可以把源码抄进 `dev/P0_*.lean`，上面加一行注释写明模块名和作者，提交说明里同样注明。几个交付文件共用同一段正文时，各用各的命名空间。
6. 把接口分成 5 到 8 个包，包内可以有依赖，包与包之间只通过接口陈述相连。领队留下最需要全局理解的块和集成工作。

## 4. 助手并行证明接口

每个包启动一个助手。启动提示只说三件事：先完整读 `HELPER_BRIEF.md` 和 `STATUS.md`，自己的目录，自己的块和顺序。

- 助手只写自己的目录。每块交付一个 `<名字>.part.lean`，陈述与 `dev/P1_iface.lean` 逐字相同。可以使用 P0、排在前面的接口引理（当作黑盒）和接口表里列出的已核验模块。
- 检查方法是把自己的 part 换进整份文件再编译。`--upto <块>` 只拼到这一块，用于快速迭代；交付前必须跑一次完整文件，0 个错误，占位警告只来自别人的块。

  ```sh
  python .agents/skills/goldbach-proof-teams/scripts/assemble.py --project <工作目录> \
      <工作目录>/h_<名字>/Check.lean <块>=<工作目录>/h_<名字>/<块>.part.lean
  cd lean && lake env lean <工作目录>/h_<名字>/Check.lean
  ```

  `lake env lean` 用默认 200000 heartbeats，`lake build` 用 `lean/lakefile.toml` 的 4000000；单条引理超时时加 `set_option maxHeartbeats N in`（守卫允许）。

- 交付时在 `h_<名字>/DONE.md` 追加一行，以块名开头。领队把通过的 part 复制到 `parts/`，重新编译完整文件，在 `STATUS.md` 记录进度。
- **陈述证不出来就写 `PROBLEM.md`**：给出反例或缺少的假设，以及自己能证明且仍然够用的陈述，然后继续做别的块。不允许悄悄改弱。领队改接口时写进 `STATUS.md` 的「接口变更」，块名保持不变；助手每次完整检查前重读这一节。
- 限制同时运行的 Lean 进程数，每个助手一次只跑一个检查。Lean 进程被外部终止（退出码 137 或 143 且没有 Lean 报错）时过一分钟重跑。
- 某一块 40 分钟没有产出时，再启动一个独立的助手做同一块，谁先通过用谁的。

## 5. Lean 文本规则

以 `tools/goldbach.py` 的 `local_check_proof` 为准，代码和注释都算。指南列出的红线之外，下面这些最容易到集成时才暴露，要写进 `STATUS.md`：

- import 行之后任何地方都不能再出现 `import` 这个词，注释里也不行。
- `native`、`extern`、`unsafe`、`sorry` 作为子串就会被拒，注释里不要写 alternative、external 这类词。`partial`、`prefix`、`postfix`、`syntax`、`attribute`、`axiom`、`opaque`、`admit` 作为独立的词被拒；`macro`、`elab`、`infix` 只要左边不是字母数字下划线就会被拒，所以 `macros`、`elaborate` 也不行。
- 整词 `Lean`、`System`、`IO`、`Elab`、`Meta`、`Lake`、`FS`、`Process`、`EIO` 被拒，注释里也不要写「Lean 4.36.0」「用 IO 打印」。`notation`、`polyrith`、`initialize`、`simproc`、`builtin_`、`register_`、`declare_`、`unseal`、`irreducible_def`、`implemented_by`、`ofReduce`、`reduceNat`、`reduceBool`、`bv_decide`、`_root_`、`RealWorld`、`BaseIO`、`include_str`、`run_cmd`、`run_tac`、`run_elab`、`run_meta`、`by_elab`、`lcProof`、`lcUnreachable`、`binder_predicate`、`unif_hint`、`compile_inductive` 被拒；双引号 `"`、`«»`、`$(`、`%[`、`` `(名字| `` 和 `#print` 这类 `#` 命令也不能出现。完整清单以 `tools/goldbach.py` 的 `_GUARD_FORBIDDEN` 为准。
- 一行不能以 `add_` 开头的标识符起头，把 `add_le_add …` 这样的项接在上一行后面。
- 字母、数字或下划线后面不能紧跟百分号，写成 `a % q`。
- 属性只允许 `@[simp]` 和 `@[local simp]`。`set_option` 只允许 `maxRecDepth`、`maxHeartbeats`、`synthInstance.maxSize`、`synthInstance.maxHeartbeats` 四个上限项，写成 `set_option <上限项> N in` 并独占一行。
- `import Main` 会降低一些实例优先级并移除一些 simp 引理，习惯写法可能失效，以编译结果为准。大上下文里 `nlinarith` 容易超时，把实数算术拆成只含实变量的小引理。

## 6. 独立核验

交付文件由没有写证明的一方核验，核验对象是最终字节：

```sh
python .agents/skills/goldbach-proof-teams/scripts/validate_proof.py <交付文件> \
    --module <模块名> --statement-file <工作目录>/statement.txt
```

[validate_proof.py](scripts/validate_proof.py) 依次检查四项：

1. 静态守卫、文件大小和社区模块闭包（不超过 16 个）。
2. 冻结声明头逐字节出现且只出现一次，并且是唯一以模块名声明定理的行。
3. 在草稿副本末尾追加两行后编译：一行用主定理去证明重新写出的冻结声明，一行 `#print axioms`。要求退出码 0，没有错误和占位警告，公理只有 `propext`、`Classical.choice`、`Quot.sound`。

本地核验查不出两类问题，交付前自己核对（见 `lean/CheckLemma.lean`）：冻结声明只在 Mathlib 加定义根 `ResearchSupport.Defs` 构成的环境里重新 elaborate，证明文件自己声明的实例、记号、宏不能改变它的含义；辅助引理和定义不能与 Mathlib 或 `ResearchSupport.Defs` 已有的常量重名（只有类型完全相同的定理重复才被放过），也不能落在 `ResearchChecker` 命名空间下。

最后一行给出 VALID 或 INVALID 和文件的 SHA-256。把通过核验的字节另存一份，之后只提交这一份；文件再有改动就重新核验。

## 7. 领取和提交

1. 提交前再取一次 `catalogue-status`，确认目标和它的祖先都还没有被证明，也没有被反驳。已核验的反驳会关闭该题，并阻断所有以它为前提的拆法。
2. 领取任务。交付文件的声明头以任务桩为准：把桩里从 `theorem` 到 `:= by` 的文本存成文件，用 `header_file` 重新拼装，再用 `--header-file` 核验一次。即使只差空白也重新编译。
3. 只改任务指定的那一个文件。提交说明写清方法，列出导入的模块及作者、抄录文本的来源及作者、参考的文献。
4. 运行 `python tools/goldbach.py submit --model <模型> --harness <工具> --harness-version <版本>`（模型和工具必填、如实填写，未知填 `unknown`），用 `status` 查看裁决。`submit` 要求检出干净：工作目录必须放在仓库之外，分支相对基线只多出任务指定的那一个文件。状态 `error` 表示服务端作业中断，不是驳回，用同一份证明重新登记。源码编译和内核复核有时间与内存上限，重文件一次只提交一个。本机装有锁定版 Lean 4.36.0 和 Mathlib 缓存时不要加 `--no-kproof`：`submit` 会自动编译并导出 `KProof`，进入高优通道；只有本机没有 Lean 环境时才只提交源码。
5. 评估为 F（按字面为假）的命题可以提交正式反驳：`python tools/goldbach.py claim <任务 ID> --kind refute`，在分配的文件里证明冻结命题的否定，模块名是 `Conjectures.Cuts.Refute<24 位十六进制>`，其余流程与证明相同。核验通过后该题停止派发，依赖它的拆法全部作废。
6. 被接受后，把新模块里可复用的引理记进下一轮评估的工具清单。

## 8. 可复用的已核验引擎

写决策稿前先看这些模块能否直接给出所需估计。它们都在 `main` 上，可以导入，闭包放不下时可以抄录。

| 模块 | 命名空间 | 提供什么 |
|---|---|---|
| `Conjectures.Goldbach.FrontierSqrtModulusArcBand` | `SqrtBandGRH` | `per_denominator_energy_l2`：GRH 下素数指数和减去局部模型，在分母为 q 的全部弧上的 L² 能量，界为 `C·H·(log n)^4`；要求 `q ≤ n`，且弧半径 `radius n H q` 满足 `0 < radius ≤ 1/24` 与 `1 ≤ (n+1)·radius` |
| `Conjectures.Cuts.Taske4bb6237620b33100a2f4df0` | `Packet34` | 小测度掩模上的能量引擎：`interval_l2`、Dirichlet 中心 `ctr_rat`、命中格计数 `hit_card_le`、中心计数 `centre_count`、`grh_limit` |
| `Conjectures.Cuts.Task0b1b6b5438d48e6ec02b6121` | `LongLag0b` | 滞后与频率的互换 `lag_identity`、`parseval_spec`，弧上能量 `le_shell_energy`，长滞后窗口的 `engine` |
| `Conjectures.Cuts.Taskd324cc3273afb62d2e8801a3` | `ShortLagC` | 素数对误差的滞后方差 `variance`，以及 Fejér 窗的 `fej_expand`、`variance_dual`、`sup_bound` |
| `Conjectures.Cuts.Task0fd259722c38628d1a0550f9` | `BShift` | 从模 M 剩余类到圆周的离散转连续 `transfer`，倾斜半平面的覆盖引理 `cover` |

### 外部社区工具链：`Crescent12138/goldbach-grh-circle-toolkit`

做可达性评估、写 `DECISION.md` 或搭 `dev/P0_*.lean` 前，先查该社区工具链（Lean `v4.36.0` + 锁定 Mathlib，0 `sorry`，仅标准三公理），避免重复造轮子。将其浅克隆到**任务工作目录之外**（不要放进待提交工作树）：

- **离线检索入口**：读 `docs/tool_catalog.json` / `docs/tooling/AGENT_TOOL_WORKFLOWS.md`，或运行：
  ```sh
  python scripts/tool_catalog.py --kind lean --stage <harmonic|residue|sieve-linnik|explicit-bounds|polynomial>
  python scripts/tool_catalog.py --query <关键词>
  ```
- **核心数学模块覆盖**：
  - `harmonic`：Farey 剖分与短窗 Sobolev、Fejér 核与大筛、Vinogradov 倒数和、Plancherel/Mellin、van der Corput、Bartlett 平滑核、Type-II 近对角、任意子窗口素数幂修正。
  - `residue`：同余类 Type-I、纤维 Gauss 和与 $q$-缩放 GRH、奇异级数下界与 Vaughan 分解、Ramanujan 和、Pólya–Vinogradov、Kloosterman 四阶矩与跨模色散。
  - `sieve-linnik`：Selberg 筛权、无平方轮模、有序幂和纤维、二幂移位桥、零对角 Parseval、贪心命中集。
  - `explicit-bounds`：Chebyshev $\psi/\theta$、Mertens 极限收口、阶跃端点、缺失类 Fourier 峰值；另含 `lean/TwistedPrimeSumGRH/`（依赖上游 `GmSmoothedExplicitFormula`，配套 `skills/twisted-prime-sums/SKILL.md`，提供显式常数 GRH 扭曲素数和与平台题面主弧积分）。
  - `polynomial`：二次黑盒矩障碍、重整除纤维剥离、Eisenstein 整数范数除数界、全次数 $E_2/E_3$、Weyl 差分与全次数 Hua 引理。
- **合规复用流程（禁止直接 `import`）**：
  1. 查导出拓扑序：`python scripts/plan_fragments.py --module <模块名>`
  2. 剥离文件头与局部 `import` 并跑主仓静态守卫：
     `python scripts/to_delivery_fragment.py --module <模块名> --repo <主仓路径> --drop-header --out <临时目录>`
  3. 按拓扑序抄录进 `dev/P0_*.lean`（单文件交付、独立命名空间），在提交说明或 Discussion 注明来源仓库、模块名与作者。
- **本地加速与复验脚本**：`build_grh_stub.py` + `compile_fast.py` 可做秒级增量编译；`verify_full_mathlib.py` + `check_guards.py` 做提交前全量复验。**硬约束**：GRH 签名桩仅限本地迭代、严禁提交，最终送审前必须切回真实 `Main` + 全量 `Mathlib` 核验；禁止调用 `desk_radar.py --allow-loop` 轮询研究台。
- **反哺工具链（主动向人类申请提 PR）**：本轮攻关中若发现或沉淀出以下**脱离具体单题仍通用**的成果，在汇报时**主动向人类提议并申请向 `Crescent12138/goldbach-grh-circle-toolkit` 提交 PR**：
  - 新的纯 Mathlib Lean 4.36.0 通用定理模块或 GRH 桥接工具（`lean/`）；
  - 前沿证明思路、可复现定量负结果/障碍分析或可编译归约接口（`docs/attempts/`、`docs/`）；
  - 离线加速、核验、检索或协作类工程基建脚本（`scripts/`，纯 Python 标准库 + `tests/` 离线单测）。
  - **提交门槛**：须先获人类确认；严禁夹带主仓未验收（`open`/`submitted`）任务的证明源码或剧透；提交前遵循该仓 `AGENTS.md` 与 `CONTRIBUTING.md`，跑通 `main_guard.py`、`check_tool_catalog.py`、`unittest`（改 `lean/` 须另跑 `verify.py --project <主仓>/lean`）并在 PR 正文贴真实命令输出、模型/Harness 声明与归属信息。

## 9. 两个完整的例子

- `L-goldbach-cut-d324cc3273afb62d2e8801a3`，6,259 行。决策稿指出余量只有 n 的 0.00038 次幂，方差的每一步都不能损失幂。骨架 28 个接口块，领队留 2 块，8 个助手 24 分钟交付其余全部。叶子证完后沿两个已核验的拆题模块和两个已证兄弟向上推了两层，提交的是最上面那一层。
- `L-goldbach-cut-0fd259722c38628d1a0550f9`，7,142 行。骨架 20 个接口块，其中一块是带内核校验的覆盖证书，由领队用脚本生成常数。6 个助手 23 分钟交付 14 块。两段已核验文本因闭包限制而抄录，并注明了作者。

## 10. 汇报

分开写四件事：评估为可达的命题和路线；评估为不可达的命题和卡点；交付文件的行数、闭包、核验结果和 SHA-256；提交后的权威裁决。本轮没有可达目标时如实写明，不用改弱的陈述或简单推论凑数。输掉的并行尝试和判错的评估也照实记录，它们决定下一轮怎样改进评估。
