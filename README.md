# Connectivity thresholds for ordinary and radial crossing-free partition graphs

[中文说明](README.zh-CN.md) · [English paper](paper/Partition-Graphs-EN.pdf) · [中文论文](paper/Partition-Graphs-ZH.pdf) · [Lean project](Lean/) · [Reproduction guide](REPRODUCE.md)

For every finite set of more than *k* points, when can one pass between any two crossing-free *k*-partitions by moving one point at a time? The table gives the largest *k* for which connectivity is guaranteed, starting at *k* = 2. For a fixed radial center, the center must lie off every line determined by two sample points.

| Dimension | Ordinary | Fixed generic center | Variable center |
|---|---:|---:|---:|
| 2 | all | all | all |
| 3 | 4 | all | all |
| 4 | 3 | 4 | 4 |
| ≥ 5 | 3 | 3 | 3 |

The three-dimensional ordinary four-partition graph has diameter at most 13(*n* − 4). A separate finite arithmetic criterion handles specified cardinalities. Computing all outstanding small-set thresholds remains open.

## What has been checked

The Lean 4 formalization is complete for the results reported in the manuscript. The archived Windows run with Lean and Mathlib 4.37.1 compiled **272 targets** and replayed each in a separate process using Lean's own kernel. The scheduler recorded 5,590.0 seconds. The project audit counted 5,656 theorem entries including generated declarations, with transitive axiom dependencies confined to `propext`, `Classical.choice` and `Quot.sound`.

| Resource | Purpose |
|---|---|
| [Lean-Source.zip](Lean-Source.zip) | Same project files as [Lean/](Lean/), with pinned dependencies and the runner |
| [Lean-Evidence.zip](Lean-Evidence.zip) | Sanitized input list, 544 task logs, 544 completion markers, timings, resource samples and PASS |
| [verify.py](verify.py) | Offline consistency check of the archived inputs and records |
| [Partition-Graphs-Verification.zip](Partition-Graphs-Verification.zip) | Original Python and C++17 numerical checks, preserved unchanged |
| [English TeX](paper/Partition-Graphs-EN.tex) · [Chinese TeX](paper/Partition-Graphs-ZH.tex) | Manuscript revision documenting the formalization on page 29 |

Run `python3 verify.py` from the repository root for a quick check. For a proof replay, follow the [full instructions](REPRODUCE.md). The records alone cannot certify a run. Lean checks the encoded propositions. Their correspondence with the prose requires mathematical review. No human review is claimed. The manuscript describes AI assistance.

## Where to read the proofs

[Main.lean](Lean/PartitionGraphs/Main.lean) defines the classification predicates. [Whole.lean](Lean/PartitionGraphs/Whole.lean) assembles the main results. See [Check.lean](Lean/Check.lean) and [GeneralCheck.lean](Lean/GeneralCheck.lean) for declaration lists. All names below are relative to `PG`.

| Result | Declarations |
|---|---|
| Ordinary and radial classifications | `h1`, `h2`, `h3`, `h4`, `h5Full` |
| Diameter and constructions | `w12`, `w13`, `w26'`, `w72` |
| Section 4 and the qualitative argument | `w41`, `independent42`, `qualitativeConnected` |
| Thirteen-point example | `p73`, `Sv.nodes`, `Sv.edgeCount`, `Sv.Seven.extremes` |
| Radial connectivity and common isolated vertices | `p82Full`, `w85Full`, `Ra.lemma87`, `w88`, `w89`, `w810Full`, `w811` |
| Small sets and arithmetic criterion | `w94`, `Arith.formula10_iff`, `Arith.threshold_eq`, `Arith.paper101`, `Arith.paperBand` |
| Appendices | `a1`, `a1n`, `Oct.paperIso`, `Oct.appendixA`, `Sections.appendixB` |

For a stable citation, record the Git commit and the [archive digests](SHA256SUMS). The [original verification commit](https://github.com/WHK1453/crossing-free-partition-graphs/tree/2a2e274c71816ee900431ae2a2cc064cd8ce28e2) preserves the numerical supplement.
