# Minimum Order of a Non-Unimodal Zero Forcing Polynomial with Maximum Complement Degree 4

**English** | **[简体中文](README_zh.md)**

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.37.1%20kernel--verified%20f(4)%20%E2%89%A4%2045-brightgreen)](lean/ZF4/Witness45.lean)
[![Reproducible](https://img.shields.io/badge/C%2B%2B20%20%2F%20Python-Reproducible%20f(4)%20%3D%2045-blue)](reproduce.py)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

> **Paper (English):** [LaTeX (`paper/paper_en.tex`)](paper/paper_en.tex) · [Markdown (`paper/paper_en.md`)](paper/paper_en.md)  
> **论文（中文）：** [LaTeX (`paper/paper_zh.tex`)](paper/paper_zh.tex) · [Markdown (`paper/paper_zh.md`)](paper/paper_zh.md) · [详细计算报告 (`REPORT.md`)](REPORT.md)

---

## Main Results

Let $G$ be a finite simple graph of order $n$ with complement $H = \overline{G}$, and let $Z_G(x) = \sum_{j=0}^{n} c_j(G) x^{n-j}$ be its standard zero forcing polynomial (where $c_j$ counts successful $j$-element initial white sets). Kishore (2026) proved that $Z_G(x)$ is unimodal whenever $\Delta(H) \le 3$. [Earlier constructions](audit/literature.md) give counterexamples with $\Delta(H) = 4$, so the threshold is exactly 4.

Define $f(4)$ to be the minimum order of a graph $G$ with $\Delta(\overline{G}) = 4$ and non-unimodal $Z_G(x)$, and define the valley-depth maximum $M(n) = \max_{\Delta(H) = 4} \min\{c_2 - c_3,\, c_4 - c_3\}$. We establish:

$$
f(4) = 45, \qquad
M(n) =
\begin{cases}
0, & 8 \le n \le 44,\\
5, & n = 45,\\
n - 30, & 46 \le n \le 51.
\end{cases}
$$

- **Complete classification at $n = 45$:** There are exactly **112** non-isomorphic counterexamples of order $45$ (valley depths $1, 2, 3, 4, 5$ have counts $61, 32, 13, 5, 1$, respectively; see [search/CLASSES.md](search/CLASSES.md) and [build/minimal45.json](build/minimal45.json)).
- **Unique core & unique depth-5 extremizer:** Every minimal counterexample contains the same $11$-vertex bipartite non-incidence core $D$ constructed from the unique $6$-vertex tree with arm lengths $(1,1,3)$ ([components/TREE.md](components/TREE.md)). The unique extremizer attaining valley depth $5$ is $H_{45} = D \sqcup 11 P_3 \sqcup K_1$, whose complement $G_{45} = \overline{H_{45}}$ satisfies:

$$
Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}.
$$

---

## Verification Methods

| Claim | Method | Entry Point |
|---|---|---|
| **$f(4) \le 45$ and exact $Z_{G_{45}}(x)$** | **Lean 4.37.1 kernel-verified** (zero external libs, zero `sorry`, no `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) + hand proof + direct Python enumeration | [`lean/ZF4/Witness45.lean`](lean/ZF4/Witness45.lean) |
| **Structural reductions** ($c_5 \le c_4$, valley criterion, packing cost, pair-graph & cycle-rank bounds) | Complete hand proofs | [`paper/paper_en.md`](paper/paper_en.md) |
| **$f(4) \ge 45$ (hence $f(4) = 45$)** | **Two independent reproducible C++20/Python routes** (Route 1: cycle-rank DP + $k \le 13$ scan; Route 2: pair-graph realization without $k=13$ scan) | `python reproduce.py --minimum` / `python reproduce.py --cross` |
| **$M(n)$ for $8 \le n \le 51$ and all 112 classes at $n=45$** | Reproducible C++20/Python enumeration + bipartite/non-bipartite cross-checks + multi-component DP | `python reproduce.py --cross` |

> **Research transparency**
>
> Yuuki (`ksoliton`) carried out this research with help from AI tools to derive formulas, write code, and cross-check results.
>
> The Lean 4 kernel has checked the formal proof of the upper bound $f(4) \le 45$. The proof of the lower bound $f(4) \ge 45$ and the classification of all 112 minimal counterexamples up to isomorphism rely on reproducible computations in C++20 and Python. Neither has been fully formalized. This work has not yet undergone peer review. The [literature review](audit/literature.md) documents prior work, the sources of the methods used here, and the literature search.

---

## Quick Verification

### 1. Lean 4 Kernel Proof of $f(4) \le 45$ (~8 seconds, no Mathlib required)

Requires [Lean 4.37.1](https://lean-lang.org/) (no Mathlib required):

```bash
cd lean
lake build
```

This compiles [`ZF4.Basic`](lean/ZF4/Basic.lean), [`ZF4.Core11`](lean/ZF4/Core11.lean), and [`ZF4.Witness45`](lean/ZF4/Witness45.lean), verifying edge-for-edge agreement with [`search/witness45.json`](search/witness45.json) (`H45_matches_witness45Edges`), the exact polynomial (`witness45_exact_poly`), and `exists_non_unimodal_maxDeg4_45`, and prints the exact axiom footprints via [`ZF4.lean`](lean/ZF4.lean).

### 2. Direct Python Verification of the 45-Vertex Witness (standard library only)

```bash
python search/witness.py      # Backward generation of all successful white sets
python audit/check45.py       # Literal forward zero forcing over all C(45, j) sets (j <= 5)
```

### 3. Full C++20 / Python Recomputation of $f(4) = 45$, $M(n)$, and All 112 Classes

Requires Python 3.10+ (standard library only) and a C++20 compiler (`g++`, `clang++`, or MSVC):

```bash
python reproduce.py --cross     # Full proof (Routes 1 & 2) + bipartite/non-bipartite checks (~5 min on 8 cores)
python reproduce.py --minimum   # Minimality f(4) = 45 only via Route 2 (pair-graph route)
python reproduce.py             # Main proof (Route 1), valley depths, and 112-class classification
```

> **Precomputed Large Tables:** To keep the Git repository lightweight, large regenerable tables (`components/profiles10..12.txt`, `audit/classes10..12.txt`, `audit/audit10.txt`, `audit/independent_P.txt`) are omitted from the main branch and provided as a downloadable archive (`zf4-precomputed-tables-v1.0.0.zip`, with `SHA256SUMS`) under [GitHub Releases](https://github.com/ksoliton/zf4-zero-forcing/releases). Note that `python reproduce.py --cross` runs completely from scratch without downloading the Release archive.

---

## Repository Structure

```text
.
├── paper/              # Rigorous mathematical paper in English & Chinese (LaTeX + Markdown)
│   ├── paper_en.tex    #   English LaTeX manuscript
│   ├── paper_en.md     #   English GitHub-rendered Markdown manuscript
│   ├── paper_zh.tex    #   Chinese LaTeX manuscript (XeLaTeX / ctexart)
│   └── paper_zh.md     #   Chinese GitHub-rendered Markdown manuscript
├── lean/               # Standalone Lean 4.37.1 formal proof of f(4) <= 45 (zero Mathlib)
│   └── ZF4/            #   Basic.lean, Core11.lean, Witness45.lean
├── proof/              # Cycle-rank DP (branches.cpp) and Route 2 pair-graph proof (bounds/)
├── components/         # Small-component enumeration (catalog.cpp), focus14/15, frontier DP, TREE.md
├── search/             # Witness checker, 112-class classifier (classify.py), CLASSES.md, witness45.json
├── audit/              # Independent enumerator, bipartite/pair-graph audits, literature review
├── build/              # Compact certificates (minimal45.json, cores11.txt) and stage logs
├── logs/               # Full local verification transcript (logs/full.log)
├── reproduce.py        # One-command full C++20/Python recomputation driver
└── REPORT.md           # Original detailed Chinese technical report
```

---

## Citation

If you reference this code, dataset, or Lean 4 formalization, you may cite:

```bibtex
@misc{yuuki2026zf4,
  author       = {Yuuki (ksoliton)},
  title        = {The Minimum Order of a Non-Unimodal Zero Forcing Polynomial with Maximum Complement Degree Four},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/ksoliton/zf4-zero-forcing}},
  note         = {Computer-assisted proof with standalone Lean 4 kernel verification of $f(4) \le 45$}
}
```

## License

This project is released under the [MIT License](LICENSE).
