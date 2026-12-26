# Reproducing the formalization

[中文](REPRODUCE.zh-CN.md) · [Declaration map](README.md)

## 1. Get a clean copy

Use a short writable path on 64-bit Windows or Linux. Install Git, Python 3.11 or later, curl, and [elan](https://github.com/leanprover/elan). Run in a fresh shell. For WSL use the Linux filesystem. Network access is needed for installation, dependencies and the Mathlib cache. Record the commit printed below. To repeat a particular revision, check out that commit before continuing.

```
git clone https://github.com/WHK1453/crossing-free-partition-graphs.git
cd crossing-free-partition-graphs
git rev-parse HEAD
```

A repository download already includes Lean/. Alternatively, extract Lean-Source.zip into an empty Lean directory. Keep the evidence in a separate directory. For the offline check keep both ZIPs beside verify.py. With SHA256SUMS present, all listed release files must be available. The check compares file digests, input hashes, task names, paired markers, replay messages and the audit summary. It also scans source tokens. No compiled objects or Mathlib binaries are distributed. A digest establishes consistency relative to a trusted copy.

## 2. Compile and replay

Use one of the following blocks from the repository root. Stop at any nonzero exit. After the offline check the commands run inside Lean/.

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

### Linux or WSL2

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

The toolchain file selects Lean 4.37.1. The manifest pins Mathlib v4.37.1 at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf and its dependencies. Keep the manifest intact. Preparation requests the imported Mathlib modules and their dependencies. If packages are missing, retry preparation after restoring network access. Do not update the manifest to newer revisions.

The smoke test uses its own directory. A full run starts with an empty project output directory. The runner inserts it first on LEAN_PATH, excludes the ordinary Lake project build directory and sets LEAN_NUM_THREADS=1 per worker. It compiles with lean -o, then replays each target in a fresh process. It invokes leanchecker -v for individual modules when available and otherwise generates a LeanChecker driver. RootReplay.lean uses replayFromImports on PartitionGraphs. Only project targets are replayed. Imported Mathlib artifacts remain dependencies.

The recorded Windows machine had 24 logical processors and 63.4 GiB of usable RAM. Two workers are a conservative starting point. Some Deg modules took over five minutes each. Reduce to -j 1 if memory is tight. After interruption run `python PGFastRepair.py --resume -j 1` on Windows or `python3 PGFastRepair.py --resume -j 1` on Linux in the same unmoved checkout with unchanged inputs. This rechecks object hashes for completed tasks. An unfinished task restarts. For a fresh build omit --resume. Never put the archived markers into .pgfast.

## 3. Read the result

PowerShell, from Lean/

```
$d = Join-Path .pgfast (Get-Content .pgfast/full.auto.last)
Get-Content "$d/PASS","$d/logs/Audit.log"
(Get-Content "$d/times.tsv").Count
(Get-ChildItem "$d/logs" -Filter *.ok).Count
```

Linux, from Lean/

```
d=".pgfast/$(cat .pgfast/full.auto.last)"
cat "$d/PASS" "$d/logs/Audit.log"
wc -l "$d/times.tsv"
find "$d/logs" -name '*.ok' | wc -l
```

Expect 544 timing rows and 544 markers. The PASS line starts with `PASS full: 272 compiled and replayed.` Times vary. The 272 targets comprise 265 mathematical modules, PartitionGraphs, Audit, Check, DependencyAudit, Examples101, GeneralCheck and RouteAudit. A leading @ designates replay. The root replay may have an empty log on success. For a failure inspect the named log before retrying.

Audit.log records 5,656 project theorem entries and the set {propext, Classical.choice, Quot.sound}. GeneralCheck imports only a subset, so its count is smaller. Check and GeneralCheck print axiom dependencies. RouteAudit checks the qualitative proof route. DependencyAudit inspects selected definitions. Examples101 checks arithmetic examples. The archived run used PGFastRepair.py. The older verification/cold-modules.tsv only supplies scheduling weights. In Lean-Evidence.zip the random output directory was removed, the runner path made relative and input path separators normalized. The archive has a new SHA256SUMS. No original object files are required for a fresh run.

## 4. Independent numerical checks

From the repository root on Linux with Python, GCC supporting C++17 and SymPy 1.14.0 for the last command, extract into a clean location.

```
python3 -m zipfile -e Partition-Graphs-Verification.zip .
cd verification
sha256sum -c SHA256SUMS
python3 -IS run.py
python3 -ESB independent/rerun.py
python3 -IS full.py
python3 -IS run.py --with-algebra
```

Both graph enumerators should give 3,217,259 vertices, 63,136,575 edges, component sizes 3 and 3,217,256 and no isolated vertices. Proposition A.1 has 16 isolated restrictions in the four-dimensional example. See verification/README.md inside the original archive. Its TeX files are earlier coordinate fixtures. The general arithmetic criterion has been proved, but these tests do not enumerate all remaining cases.

## 5. Build the manuscripts

Start at the repository root. Use a full TeX Live installation with latexmk, pdfLaTeX, XeLaTeX, Latin Modern and Noto Serif/Sans CJK SC or Fandol.

```
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error Partition-Graphs-EN.tex
latexmk -xelatex -interaction=nonstopmode -halt-on-error Partition-Graphs-ZH.tex
```

Compare the statements and references. PDF metadata, line breaks and binary hashes can vary between TeX installations.
