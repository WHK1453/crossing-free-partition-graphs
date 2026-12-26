# 复现形式化证明与独立计算

[English](REPRODUCE.md) · [定理索引](README.zh-CN.md)

## 1. 准备独立目录

在 64 位 Windows 或 Linux 上使用较短的可写路径。安装 Git、Python 3.11 或以上版本、curl 与 [elan](https://github.com/leanprover/elan)。使用新终端，WSL 用户建议在 Linux 文件系统内操作。首次安装、获取依赖与下载 Mathlib 缓存需要联网。记录下面打印的提交号，若复现指定版本，先检出相应提交。

```
git clone https://github.com/WHK1453/crossing-free-partition-graphs.git
cd crossing-free-partition-graphs
git rev-parse HEAD
```

仓库已含 Lean/，也可将 Lean-Source.zip 单独解压到空的 Lean 目录。验证记录单独保存。离线检查时将两个 Lean 压缩包与 verify.py 放在同一目录。如果存在 SHA256SUMS，还须备齐其列出的全部文件。程序核对文件摘要、输入哈希、任务名称、成对标记、重放消息及公理审计，并扫描源码关键词。归档不分发编译产物或 Mathlib 二进制文件。摘要只能相对于可信副本验证一致性。

## 2. 编译和内核重放

从仓库根目录选择一组命令逐条执行，遇到非零退出码应停止。离线检查完成后切换至 Lean/。

### Windows PowerShell

```
python verify.py
cd Lean
lean --version
lake --version
python PGFastRepair.py --check
python PGFastRepair.py --prepare
python PGFastRepair.py --smoke -j 2
python PGFastRepair.py -j 2
```

### Linux 或 WSL2

```
python3 verify.py
cd Lean
lean --version
lake --version
python3 PGFastRepair.py --check
python3 PGFastRepair.py --prepare
python3 PGFastRepair.py --smoke -j 2
python3 PGFastRepair.py -j 2
```

工具链文件指定 Lean 4.37.1。依赖清单锁定 Mathlib v4.37.1 的提交 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf 及其依赖。保留原清单。准备阶段请求项目直接使用的 Mathlib 模块及其传递依赖。若下载中断，恢复网络后重试准备步骤，不要把依赖更新到其他版本。

小规模测试使用单独目录。完整运行从空的项目输出目录开始。调度器把该目录放在 LEAN_PATH 首位，排除 Lake 的普通项目构建目录，并为每个进程设置 LEAN_NUM_THREADS=1。每个目标由 lean -o 编译，成功后另启进程重放。通常使用 leanchecker -v，缺少该程序时生成 LeanChecker 驱动。根模块通过 RootReplay.lean 调用 replayFromImports。重放范围为本项目，仍依赖导入的 Mathlib 产物。

存档运行使用 24 个逻辑处理器、63.4 GiB 可用总内存的 Windows 设备。复现时建议先并发两个进程。部分 Deg 模块单次编译超过五分钟。内存紧张可改用 -j 1。中断后保持目录、脚本、源码与依赖不变，在 Lean/ 下执行 `python PGFastRepair.py --resume -j 1`，Linux 下将 python 换成 python3。程序校验已完成任务的产物哈希，未完成的任务从头运行。重新全量验证时省略 --resume。不要将归档标记放入 .pgfast。

## 3. 查看结果

在 Lean/ 下使用 PowerShell。

```
$d = Join-Path .pgfast (Get-Content .pgfast/full.auto.last)
Get-Content "$d/PASS","$d/logs/Audit.log"
(Get-Content "$d/times.tsv").Count
(Get-ChildItem "$d/logs" -Filter *.ok).Count
```

在 Lean/ 下使用 Linux 终端。

```
d=".pgfast/$(cat .pgfast/full.auto.last)"
cat "$d/PASS" "$d/logs/Audit.log"
wc -l "$d/times.tsv"
find "$d/logs" -name '*.ok' | wc -l
```

完整运行应产生 544 行计时和 544 个完成标记。成功行以 `PASS full: 272 compiled and replayed.` 开头，耗时因机器而异。272 个目标包括 265 个数学模块、PartitionGraphs 根模块，以及 Audit、Check、DependencyAudit、Examples101、GeneralCheck、RouteAudit 六个检查模块。文件名前缀 @ 表示重放。根模块重放成功时日志可以为空。若任务失败，先检查错误信息指定的日志。

Audit.log 记录 5,656 个定理条目和公理集合 {propext, Classical.choice, Quot.sound}。GeneralCheck 只导入部分模块，计数较小。Check 与 GeneralCheck 列出公理依赖，RouteAudit 检查非定量证明路线，DependencyAudit 检查指定定义的依赖，Examples101 核对算例。本次使用 PGFastRepair.py。较早的 verification/cold-modules.tsv 仅用于调度权重。Lean-Evidence.zip 已移除随机输出目录层级，将调度脚本路径改为相对路径，统一输入清单的路径分隔符，并重新生成 SHA256SUMS。全新运行无需原机器的编译产物。

## 4. 独立数值核验

回到仓库根目录，在 Linux 下使用 Python、支持 C++17 的 GCC 和最后一步所需的 SymPy 1.14.0，解压至干净目录。

```
python3 -m zipfile -e Partition-Graphs-Verification.zip .
cd verification
sha256sum -c SHA256SUMS
python3 -IS run.py
python3 -ESB independent/rerun.py
python3 -IS full.py
python3 -IS run.py --with-algebra
```

两套枚举应同得 3,217,259 个顶点、63,136,575 条边、大小为 3 和 3,217,256 的两个分支，且无孤立点。命题 A.1 的四维算例应有 16 个孤立限制。详见原包的 verification/README.md。包内两份较早的 TeX 快照用于坐标提取。算术判据已证明，这些测试没有穷尽所有未决情形。

## 5. 编译论文

从仓库根目录开始，使用包含 latexmk、pdfLaTeX、XeLaTeX、Latin Modern 及思源宋体和黑体对应的 Noto CJK SC 字体或 Fandol 的完整 TeX Live。

```
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error Partition-Graphs-EN.tex
latexmk -xelatex -interaction=nonstopmode -halt-on-error Partition-Graphs-ZH.tex
```

应对照数学陈述和交叉引用。TeX 版本差异可能改变 PDF 元数据、断行和二进制哈希。
