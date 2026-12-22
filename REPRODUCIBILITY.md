# Reproducibility Guide

This document lists the software requirements, data dependencies, execution commands, resource usage, and verification criteria for reproducing the results in this repository.

## 1. Software requirements

All computations run offline once the toolchain is installed.

- **Operating system:** Linux, macOS, or Windows (64-bit).
- **Python:** Python 3.10 or newer (standard library only; no third-party packages).
- **C++ compiler:** Any C++20-compliant compiler:
  - GCC (`g++` 10 or newer)
  - Clang (`clang++` 12 or newer)
  - MSVC (Visual Studio 2022 `cl` 19.3x or newer; on Windows, set `VCVARS64` if `vcvars64.bat` is not at the default Community Edition path)
- **Lean 4 (for Theorem 1.4 only):** Lean 4.37.1 (`lean/lean-toolchain`), no Mathlib or external Lean dependencies.
- **LaTeX (optional, to compile manuscripts):** `pdflatex` or `xelatex` for `paper/paper_en.tex`; `xelatex` with `ctex` for `paper/paper_zh.tex`.

## 2. Mapping from claims to programs

| Mathematical claim | Programs / artifacts |
|---|---|
| $f(4) \le 45$, $\Delta(H_{45}) = 4$, exact $Z_{G_{45}}(x)$ | `lean/ZF4/{Basic,Core11,Witness45}.lean` (`lake build`), `search/witness.py`, `audit/check45.py` |
| Small components ($2 \le k \le 12$, $748{,}584$ profiles) | `components/catalog.cpp`, `proof/small.py`, `components/local.py`, `audit/enumerate.cpp`, `audit/check_layers.py` |
| Large components ($k \ge 14$) cycle-rank DP (Route 1, extremal threshold $\mu_{45} = 5$) | `proof/branches.cpp` (`--through-51`) |
| Order-$14$ analytic exclusion & $n \le 45, \mu = 0$ degree certificate | `audit/degree_audit.cpp` (`--through 45 --json`), [build/degree_audit_45.json](build/degree_audit_45.json), Lemma 5.2 |
| Order $k = 13$ exclusion ($13 \le n \le 51$ and $n \le 45, \mu = 0$) | `components/catalog.cpp -DZF_SCAN` (`scan 13 51`), Route 2 ($n \le 44$), and `audit/k13_connected.cpp` ($n \le 45, \mu = 0$) |
| Narrow window at $k \in \{14, 15\}$ ($46 \le n \le 51$ and cross-check for $n = 45$) | `components/focus.cpp` (Route 1), cross-checked by `audit/bipartite.cpp`, `audit/bip_check.cpp`, `audit/bip_samples.py`, and `search/extension.cpp` |
| Independent minimality $f(4) \ge 45$ (Route 2, no $k = 13$ scan) | `proof/bounds/degree.cpp`, `proof/shadow.cpp`, `proof/inspect.py`, `proof/bounds/extra.py`; cross-checked by `audit/degrees.cpp`, `audit/realize.cpp`, `audit/check_P.cpp` |
| Classification of all $112$ minimal counterexamples at $n = 45$ | `search/minimal.cpp`, `search/eleven.cpp`, `search/classify.py`, `search/make_table.py`, and independent `audit/classification45.py` |
| Multi-component dominance DP ($k \le 12$, $8 \le n \le 52$) | `components/frontier.py` |
| Local verification of prior published constructions | `audit/check_prior.py` |
| Independent regression and failure-path tests | `tests/test_*.py` |

See [VERIFICATION.md](VERIFICATION.md) for the complete mathematical-dependency and pruning audit of each step.

## 3. Data generation order

When running `python reproduce.py --cross` from scratch, artifacts are generated in `build/` in the following order:

1. **Witness checks:** `search/witness.py` and `audit/check45.py` verify $H_{45}$ and $H^{(m)}$ ($n = 11..51$).
2. **Small-component catalog:** `catalog 2 12` writes `build/profiles2.txt` through `build/profiles12.txt`; each file's LF-normalized SHA-256 digest is checked against `components/expected.sha256`. `proof/small.py` then validates all $748{,}584$ profiles.
3. **Route 2 (pair-graph minimality proof):** `degree` generates `build/large.txt` (checked against `proof/bounds/large.txt`), `shadow` realizes all $39{,}088$ candidate pair graphs into `build/fastP.txt` (checked against `proof/fastP.txt`), and both `proof/inspect.py` and `proof/bounds/extra.py` eliminate all $39{,}088$ graphs.
4. **Route 1 (cycle-rank DP and classification):** `branches --through-51` eliminates $k \ge 14$ for $n \le 45$ and narrows $46 \le n \le 51$ to $k \in \{14, 15\}$; `minimal` narrows $n = 45$ with threshold $0$ to $(14, 25, 25)$; `eleven` extracts all $36$ core records into `build/cores11.txt`; `search/classify.py` proves isomorphism of all $36$ cores to $D$ and generates `build/minimal45.json` with all $112$ classes.
5. **Sharded large-component scans:** `scan 13 51` (8 shards) scans all $828{,}694{,}757$ records at $k = 13$; `focus 14` and `focus 15` (8 shards each) rule out the narrow window at $k \in \{14, 15\}$.
6. **Cross-checks for $46 \le n \le 51$:** `bip` (`audit/bipartite.cpp`) checks bipartite $14$- and $15$-vertex components and writes an empty `build/bipartite_candidates.txt`; `extension` (`search/extension.cpp`) checks connected non-bipartite pair graphs and writes an empty `build/remaining.txt`.

## 4. Verification commands and resource usage

Measured on an 8-core Windows machine (Python 3.14.10, MSVC 19.44.35222, Lean 4.37.1). Memory usage stays below 1 GB RAM; temporary tables generated in `build/` during a full run require approximately 100 MB of disk space.

### Formal proof (Lean 4)

```bash
cd lean
lake clean
lake build
```

- **Time:** ~7 seconds from scratch.
- **Success criteria:** Exit code `0`, `Build completed successfully (11 jobs).`, and `#print axioms` output listing only `[propext, Classical.choice, Quot.sound]` for `ZF4.H45_matches_witness45Edges`, `ZF4.witness45_exact_poly`, and `ZF4.exists_non_unimodal_maxDeg4_45`.

### Fast regression and failure-path test suite

```bash
python -m unittest discover -s tests -v
python -O -m unittest discover -s tests -v
```

- **Time:** ~9 seconds per run.
- **Success criteria:** Exit code `0`, `Ran 37 tests ... OK` in both normal and `-O` modes.

### Degree-sequence certificate, connected $k = 13$, and independent $112$-class audit

```bash
python reproduce.py --degree-audit
```

- **Time:** ~6 seconds from scratch.
- **Success criteria:** Exit code `0`, generating `build/degree_audit_45.json`, verifying `k=13` connected pair graphs (`survivors=0`), and confirming `expected=112 duplicates=0 missing=0 extra=0` via `audit/classification45.py`. When `audit/classes2..12.txt` and `build/profiles2..12.txt` are present, run `python audit/classification45.py --main-dir build --alt-dir audit` to also cross-check all $748{,}584$ profiles.

### Direct Python checks of the witness and prior constructions

```bash
python search/witness.py
python audit/check45.py
python audit/check_prior.py
python components/tree.py
```

- **Time:** ~15 seconds total.
- **Success criteria:** Exit code `0`; `audit/check45.py` prints `counts [1, 45, 979, 974, 989, 314]`.

### Route 2 minimality recomputation ($f(4) = 45$ from scratch)

```bash
python reproduce.py --minimum
```

- **Time:** ~2.5 minutes (dominated by `catalog 2 12`, ~126 s).
- **Success criteria:** Exit code `0`, ending with `Verified f(4)=45.`.

### Full recomputation (Routes 1 & 2, $M(n)$ for $8 \le n \le 51$, and all $112$ classes)

```bash
python reproduce.py --cross --jobs 8
```

- **Time:** ~5 minutes on 8 cores (`logs/full.log`: `296.04` s). Use `--jobs N` to adjust concurrency.
- **Success criteria:** Exit code `0`, ending with `Verified f(4)=45, all 112 minimal examples and the maxima at orders 8..51.`. Any failed digest, shard mismatch, unexpected surviving graph, or compiler error raises an exception and exits with a non-zero status code.

## 5. Precomputed tables and GitHub Releases

To avoid storing multi-megabyte regenerable tables in Git, the following files are excluded by `.gitignore` and archived in the GitHub Release asset `zf4-precomputed-tables-v1.0.0.zip` (with `SHA256SUMS`):

- `components/profiles10.txt`, `components/profiles11.txt`, `components/profiles12.txt`
- `audit/classes10.txt`, `audit/classes11.txt`, `audit/classes12.txt`
- `audit/audit10.txt`, `audit/independent_P.txt`

`python reproduce.py --cross` does not require downloading this archive; it regenerates all needed tables in `build/` and checks SHA-256 digests normalized to LF line endings against `components/expected.sha256`.

## 6. Known platform notes

- **Windows MSVC:** If `g++` and `clang++` are absent, `reproduce.py` invokes MSVC via `cl` or `VCVARS64` (default `C:/Program Files/Microsoft Visual Studio/2022/Community/VC/Auxiliary/Build/vcvars64.bat`).
- **Line endings:** Digest checks in `reproduce.py` and `components/run.py` normalize CRLF to LF before hashing so checks agree across Windows and Unix checkouts.
- **`audit/run.py`:** The historical baseline comparison against `original/zf4` requires the archived `original/` directory, which is excluded from the main branch; standalone audit programs (`audit/check45.py`, `audit/check_prior.py`, `audit/bip_samples.py`, `audit/bipartite.cpp`, `audit/bip_check.cpp`, `audit/degrees.cpp`, `audit/realize.cpp`, `audit/check_P.cpp`) run without `original/`.
