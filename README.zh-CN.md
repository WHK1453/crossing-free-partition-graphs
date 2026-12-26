# 无交分划图与径向分划图的连通性阈值

[English](README.md) · [中文论文](paper/Partition-Graphs-ZH.pdf) · [英文论文](paper/Partition-Graphs-EN.pdf) · [Lean 工程](Lean/) · [中文复现说明](REPRODUCE.zh-CN.md)

把有限点集划成 k 个非空部分，且各部分的凸包两两不交。若每步只移动一个点，能否在任意两种合法分划之间转换？下表给出当 n > k ≥ 2 时，对所有点集保证连通的最大部数。固定一般中心须避开所有由样本点对确定的直线。

| 维数 | 普通图 | 固定一般中心径向图 | 变中心径向图 |
|---|---:|---:|---:|
| 2 | 全部 | 全部 | 全部 |
| 3 | 4 | 全部 | 全部 |
| 4 | 3 | 4 | 4 |
| ≥ 5 | 3 | 3 | 3 |

三维普通四分划图的直径至多为 13(n − 4)。对给定点数，论文还证明了有限算术判据。尚未算出的各组小点集阈值仍属开放问题。

## 形式化与验证记录

论文所述结果的 Lean 4 形式化已完成。本次 Windows 验证使用 Lean 与 Mathlib 4.37.1，**272 个目标均编译成功，并分别在单独的进程中由 Lean 自身的内核重放**。调度器记录耗时 5,590.0 秒。项目审计覆盖 5,656 个定理条目，包括自动生成的声明，传递公理依赖限于 `propext`、`Classical.choice` 和 `Quot.sound`。

| 文件 | 用途 |
|---|---|
| [Lean-Source.zip](Lean-Source.zip) | 与 [Lean/](Lean/) 目录一致的源码、依赖锁定文件和调度程序 |
| [Lean-Evidence.zip](Lean-Evidence.zip) | 脱敏输入清单、544 份日志、544 个完成标记、计时、资源采样和 PASS |
| [verify.py](verify.py) | 离线核对归档内文件和验证记录 |
| [Partition-Graphs-Verification.zip](Partition-Graphs-Verification.zip) | 原有 Python 和 C++17 独立计算程序，内容未改动 |
| [中文 TeX](paper/Partition-Graphs-ZH.tex) · [英文 TeX](paper/Partition-Graphs-EN.tex) | 两版论文均在第 29 页说明形式化范围和审计结果 |

在仓库根目录运行 `python verify.py` 可快速核对文件。重新编译和重放请按[完整步骤](REPRODUCE.zh-CN.md)执行。归档记录本身不能证明程序确实执行过。内核检查形式化命题，命题与论文表述之间的对应关系仍需数学审阅。论文保留了人工核查状态和生成式人工智能使用说明。

## 如何阅读证明

从 [Main.lean](Lean/PartitionGraphs/Main.lean) 的定义和 [Whole.lean](Lean/PartitionGraphs/Whole.lean) 的主定理开始。[Check.lean](Lean/Check.lean) 与 [GeneralCheck.lean](Lean/GeneralCheck.lean) 提供声明索引。下列名称均省略前缀 `PG.`。

| 内容 | Lean 声明 |
|---|---|
| 普通图与径向图分类 | `h1`、`h2`、`h3`、`h4`、`h5Full` |
| 直径和孤立分划构造 | `w12`、`w13`、`w26'`、`w72` |
| 第 4 节与非定量证明 | `w41`、`independent42`、`qualitativeConnected` |
| 十三点算例 | `p73`、`Sv.nodes`、`Sv.edgeCount`、`Sv.Seven.extremes` |
| 径向连通性与共同孤立顶点 | `p82Full`、`w85Full`、`Ra.lemma87`、`w88`、`w89`、`w810Full`、`w811` |
| 小点集与算术判据 | `w94`、`Arith.formula10_iff`、`Arith.threshold_eq`、`Arith.paper101`、`Arith.paperBand` |
| 两个附录 | `a1`、`a1n`、`Oct.paperIso`、`Oct.appendixA`、`Sections.appendixB` |

引用时请保留 Git 提交号与[文件摘要](SHA256SUMS)。[首次归档提交](https://github.com/WHK1453/crossing-free-partition-graphs/tree/2a2e274c71816ee900431ae2a2cc064cd8ce28e2)保留原始独立程序。
