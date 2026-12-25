# Connectivity thresholds for ordinary and radial crossing-free partition graphs

Download [Partition-Graphs-Verification.zip](Partition-Graphs-Verification.zip) and extract it. This archive contains Python and C++17 sources, exact coordinates, integer witnesses, independent checkers, expected outputs and SHA-256 checksums. The two TeX snapshots are input fixtures for independent coordinate extraction. They predate the addition of the archive link to the submission.

Archive SHA-256 is 8e9e571d41306c873c67e6bc90c7b1495bcea2700d0cd28d4a4a5d4bec46cc13.

## Reproduce

Use Python 3.10 or later and a C++17 compiler with GCC-compatible builtins. The final command also needs SymPy (tested with 1.14.0).

    unzip Partition-Graphs-Verification.zip
    cd verification
    sha256sum -c SHA256SUMS
    python3 -IS run.py
    python3 -ESB independent/rerun.py
    python3 -IS full.py
    python3 -IS run.py --with-algebra

Both graph enumerators for Proposition 7.3 give 3,217,259 vertices and 63,136,575 edges, two components of orders 3 and 3,217,256, and zero isolated vertices. The restriction check for Proposition A.1 finds 16 isolated restrictions of the four-dimensional certificate. The general geometric theorems rely on mathematical proofs. Section 10 is illustrated only on small arithmetic tests. See verification/README.md for details.

## 中文说明

下载压缩包并解压。按上述命令核验数据、独立复算并运行命题 7.3 的两套全图枚举。有限核算不能代替一般性数学证明。
