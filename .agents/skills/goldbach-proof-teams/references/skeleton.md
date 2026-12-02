# 骨架模板

领队把下面两份文件放在工作目录里。`STATUS.md` 是唯一的权威：布局、检查方法、文本规则、接口表、分包和进度都在里面。`HELPER_BRIEF.md` 很短，只把助手指向 `STATUS.md`。

工作目录必须放在仓库检出之外：`submit` 要求检出干净（`git status --porcelain --untracked-files=all` 必须为空），`.gitignore` 里没有可用的忽略项，留在检出里的任何未跟踪文件都会让提交被拒。下文用 `<工作目录>` 表示它的绝对路径，`<技能>` 表示 `.agents/skills/goldbach-proof-teams`。

## project.json

```json
{
  "module": "Conjectures.Cuts.Task0123456789abcdef01234567",
  "imports": ["Mathlib", "Main", "Conjectures.Goldbach.FrontierSqrtModulusArcBand"],
  "statement_file": "statement.txt",
  "prelude": ["dev/P0_base.lean", "dev/P0_defs.lean"],
  "interface": "dev/P1_iface.lean",
  "main": ["dev/P2_main.lean"],
  "final": "dev/P3_final.lean"
}
```

领取任务后，把任务桩里从 `theorem` 到 `:= by` 的声明头存成 `header.txt`，在 `project.json` 里加上 `"header_file": "header.txt"`，交付文件就使用桩的原文。

## 接口文件的写法

```lean
-- BEGIN win_energy
namespace MyProof
noncomputable section
open SomeVerifiedNamespace
theorem win_energy : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → energy n ≤ C * n := by
  sorry
end
end MyProof
-- END win_energy
```

- 每块自成一段完整的文本：自己打开和关闭命名空间，自己写 `open`。助手交付的 part 用同样的首尾行。
- 标记行独占一行，名字只用字母、数字和下划线。拼装时标记行不会进入文件。
- 占位证明只出现在这个文件里。交付文件用 `--strict` 拼装，确认没有占位留下。

## STATUS.md

```markdown
# <工作目录名>：任务 <ID>（一句话说明）

领队：本会话。路线见同目录的 DECISION.md。
状态：**骨架已编译（UTC 时间，0 个错误，N 个占位）；助手可以开始。**

## 目标
| 任务 | 交付文件 | 由什么推出 | 闭包 |
（叶子、以及沿已核验拆法能推出的各层父题，各一行）

## 布局
- dev/P0_*.lean：定义和抄录的已核验文本（写明来源模块和作者；不要改）
- dev/P1_iface.lean：接口引理，每块在 `-- BEGIN 名字` 与 `-- END 名字` 之间，按依赖顺序
- dev/P2_main.lean：由接口推出主定理，没有占位
- dev/P3_final.lean：冻结声明下面的证明行
- parts/：已集成的 part（只有领队写）

## 可用的已核验模块
每个模块一段：命名空间、最常用的定义和引理名、各自的适用范围。
两个模块有同名的短名字时，写明每块打开哪一个，另一个用全名。

## 助手怎样检查一个 part
在 <工作目录>/h_<名字>/ 里写 <块>.part.lean，首尾行与接口文件里该块的占位相同。

    python <技能>/scripts/assemble.py --project <工作目录> <工作目录>/h_<名字>/Check.lean \
        <块>=<工作目录>/h_<名字>/<块>.part.lean
    cd lean && lake env lean <工作目录>/h_<名字>/Check.lean

可以给多个 `名字=文件`。`--upto <块>` 只拼到这一块，用于快速检查。
交付前的最后一次检查必须是完整文件：0 个错误，占位警告只来自别人的块。
part 可以使用 P0、接口文件里排在前面的引理（当作黑盒）和上面列出的已核验模块。
交付：part 文件，加上 h_<名字>/DONE.md 里以块名开头的一行。
陈述证不出来：写 h_<名字>/PROBLEM.md（卡点，以及你能证明的陈述），然后继续做别的块。
每次完整检查前重读「接口变更」。

## 文本规则
（从 SKILL.md 第 5 节抄过来，再加上本证明特有的坑）

## 接口引理
| 编号 | 块（前缀） | 怎样证，用到哪些已核验引理 | 负责人 |
（每块一行，路线写到助手不需要重新推导的程度）

分包：**h_a** 1、2、3（按此顺序）。**h_b** 4、5。……**领队** 其余各块和集成。

## 为什么这些界能闭合
最终不等式、每一步允许的损失、余量。

## 接口变更
（没有）

## 进度
- [x] 时间：骨架，0 个错误
- [ ] ……
```

## HELPER_BRIEF.md

```markdown
# 助手简报

你在帮一位领队完成一份 Lean 4 证明（任务 <ID>：一句话说明）。领队已经写好可编译的骨架。
你只证明自己那一包的接口引理，陈述与骨架逐字相同。其他助手同时在做别的包。

先完整阅读 <工作目录>/STATUS.md。它规定了布局、part 的格式、检查方法、文本规则、接口表和分包。
同目录的 DECISION.md 是数学方案。

## 环境
- Lean 4.36.0 和锁定的 Mathlib。仓库检出只读，已核验模块在 lean/Conjectures 下。
- 只用 STATUS.md 给出的命令启动 Lean，一次只跑一个检查。
- 不运行 lake build、lake update，不运行研究台客户端，不访问网络，不提交 git。
- dev/、parts/ 和其他助手的目录对你只读。

## 交付
只在 <工作目录>/h_<名字>/ 里写文件。每块一个 <块>.part.lean，你自己的辅助引理都带该块的前缀。
完整检查通过后立即交付：在 DONE.md 追加一行，以块名开头，后面写 part 文件和 UTC 时间。
按分包里的顺序做，顺序自由的先做短的。
陈述为假或按原样证不出时，停在这一块，写 PROBLEM.md：给出反例或缺少的假设，以及你能证明且
仍然够用的陈述。不要悄悄改弱。然后继续做其他块。

## 报告
完成的块、part 文件、编译时间，以及任何异常情况。陈述的问题放在最前面。
```

启动助手时的提示只需要三句话：先读 `HELPER_BRIEF.md` 并严格照做；你的目录是哪个；你的包是哪几块、按什么顺序。

## 领队的集成循环

1. 看到 `h_*/DONE.md` 有新行，就把对应的 part 复制到 `parts/`，重新拼装完整文件并编译。
2. 编译通过后在「进度」里记一行：已集成哪些块，还剩哪些占位。
3. 有 `PROBLEM.md` 时先处理它：在纸面上确认问题，改接口陈述，重新编译 P2，把改动写进「接口变更」。
4. 全部集成后用 `--strict` 拼装交付文件，完整编译一次，然后交给没有参与写作的一方核验。
