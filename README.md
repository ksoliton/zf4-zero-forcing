# The Minimum Order of a Graph with a Non-Unimodal Zero Forcing Polynomial and Complement of Maximum Degree Four

English | [简体中文](README_zh.md)

Manuscript: [English LaTeX](paper/paper_en.tex) · [English Markdown](paper/paper_en.md) · [Chinese LaTeX](paper/paper_zh.tex) · [Chinese Markdown](paper/paper_zh.md) · [Technical report (ZH)](REPORT.md)

## Overview

Let $G$ be a finite simple graph whose complement $H = \overline{G}$ has maximum degree four. We determine the minimum order of $G$ for which the zero forcing polynomial $Z_G(x) = \sum_{j=0}^{n} c_j(G) x^{n-j}$ (where $c_j$ counts successful $j$-element initial white sets) is non-unimodal. The minimum is $45$, and there are exactly $112$ such graphs of order $45$ up to isomorphism.

The upper bound $f(4) \le 45$ is proved by an explicit $45$-vertex construction verified in Lean 4 without external libraries. The lower bound $f(4) \ge 45$ and the classification at order $45$ follow from structural reductions combined with finite C++20/Python computations, checked along two independent routes. We also determine the maximum valley depth $M(n) = \max_{\Delta(H)=4} \min\{c_2 - c_3,\, c_4 - c_3\}$ for orders $8 \le n \le 51$ (and note $M(n) = 0$ for $5 \le n \le 7$).

## Main results

- **Minimum order and maximum valley depth (Theorem 1.2):** Writing $f(4)$ for the minimum order of a graph $G$ with $\Delta(\overline{G}) = 4$ and non-unimodal $Z_G(x)$,

$$
f(4) = 45, \qquad
M(n) =
\begin{cases}
0, & 8 \le n \le 44,\\
5, & n = 45,\\
n - 30, & 46 \le n \le 51.
\end{cases}
$$

  Non-unimodal examples exist for every $n \ge 45$, while every graph of order $n \le 44$ with $\Delta(\overline{G}) = 4$ has a unimodal zero forcing polynomial (with $M(n) = 0$ for $5 \le n \le 7$ as well).
- **Complete classification at order $45$ (Theorem 1.3):** There are exactly $112$ non-isomorphic counterexamples of order $45$, with counts $61, 32, 13, 5, 1$ for valley depths $1, 2, 3, 4, 5$, respectively ([search/CLASSES.md](search/CLASSES.md), [build/minimal45.json](build/minimal45.json)).
- **Shared $11$-vertex core and unique depth-$5$ extremizer (Theorems 1.3 and 3.1):** Every minimal counterexample contains the same $11$-vertex bipartite non-incidence core $D$ built from the unique $6$-vertex tree with arm lengths $(1,1,3)$ ([components/TREE.md](components/TREE.md)). The unique graph attaining valley depth $5$ at order $45$ is $H_{45} = D \sqcup 11 P_3 \sqcup K_1$, whose complement $G_{45} = \overline{H_{45}}$ satisfies

$$
Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}.
$$

- **Formal verification of $f(4) \le 45$ (Theorem 1.4):** The graph $H_{45}$, edge-for-edge agreement with [search/witness45.json](search/witness45.json), its exact polynomial $Z_{G_{45}}(x)$, and its non-unimodality are proved in Lean 4.37.1 ([lean/ZF4/Witness45.lean](lean/ZF4/Witness45.lean)).

## Background and related work

Boyer et al. (2018, 2019) introduced $Z_G(x)$ and asked whether it is always unimodal. Counterexamples without a degree-four bound were given by Newton and Brimkov (orders $82$ and $81$, $\Delta(\overline{G}) = 23$), Graham (order $73$, $\Delta(\overline{G}) = 33$), SCOPE (order $18$, $\Delta(\overline{G}) = 7$), FlareZ123 (order $17$, $\Delta(\overline{G}) = 7$), and Kishore (orders $25$ and $17$, $\Delta(\overline{G}) = 10$ and $8$).

Kishore (2026, Theorem 1) proved that $Z_G(x)$ is unimodal whenever $\Delta(\overline{G}) \le 3$. Destopirow et al. (December 2026) constructed non-unimodal examples with $\Delta(\overline{G}) = 4$ for all $n \ge 75$ using punctured and full Fano non-incidence graphs, showing together with Kishore's theorem that $\Delta(\overline{G}) = 4$ is the critical complement maximum degree while leaving the minimum order $f(4)$ open. Several techniques used here also appear in prior public work: white-set counting, neighborhood shadows, and twin classes in Kishore; $P_3$-packing, component reduction, and two-branch pair-graph incidence bounds in trureturing's study of subcubic log-concavity failure; and component-wise dominance DP in FlareZ123. Full bibliographic details and verification scripts for prior constructions are in [audit/literature.md](audit/literature.md) and [audit/check_prior.py](audit/check_prior.py).

## Proof outline

1. **Complement formulation and valley criterion (Section 2):** In $H = \overline{G}$ with $\Delta(H) \le 4$, a forcing step requires all white vertices other than the target to lie in one open neighborhood $N_H(u)$, so $c_j = 0$ for $j \ge 6$. A center-multiplicity bound shows every successful $4$-element open neighborhood has a unique center, which implies $c_5 \le c_4$. Twin-class counting gives $c_0 \le c_1 \le c_2$ whenever $c_3 > 0$, reducing non-unimodality to the single valley condition $c_2 > c_3 < c_4$ (and ruling out $n \le 7$).
2. **Component decomposition and exterior cost (Section 4):** For $8 \le n \le 51$, $c_3, c_4, c_5$ decompose additively over connected components of $H$. Even-walk reachability bounds the twin-plus-triple cost of $H \setminus C$ below by $\lfloor (n - |V(C)| + 1)/3 \rfloor$, attained by $P_3$-packings $R_{n-k}$. Every positive-contribution component ($B_C > A_C$) must satisfy $A_C + \lfloor (n - k + 1)/3 \rfloor < \binom{n}{2} - \mu_n$.
3. **Pair-graph and cycle-rank reductions (Sections 4–5):** Letting $P$ be the graph of successful neighborhood pairs and $Q$ the family of successful neighborhood triples, we prove $3A_C \ge \alpha(n)p$, $A_C \ge (n-4)p - W_P + t + q$, $B_C \le (n-3)q - \frac{1}{2}\sum_e \binom{q_e}{2}$, and $3q \le 4p$, together with a triangle bound $T(\nu)$ in terms of cycle rank $\nu$. Integer DP over branch degree sequences (`proof/branches.cpp`) eliminates all $k \ge 14$ for $n \le 45$ and narrows $46 \le n \le 51$ to $k \in \{14, 15\}$, $25 \le p \le 28$, $\max(25, p-1) \le q \le 30$.
4. **Finite enumeration and two independent routes (Sections 6–7):** Connected components of order $2 \le k \le 12$ ($748{,}584$ profiles) are enumerated by two independent generators (`components/catalog.cpp` and `audit/enumerate.cpp`). Route 1 completes $f(4) \ge 45$ and $M(n)$ for $n \le 51$ via a sharded $k = 13$ scan and focused $k \in \{14, 15\}$ scans (`components/focus.cpp`). Route 2 (`reproduce.py --minimum`) proves $f(4) \ge 45$ independently without the cycle-rank DP or the $k = 13$ scan by realizing all $39{,}088$ candidate pair graphs $P$ for $13 \le k \le 15$ (`proof/bounds/degree.cpp`, `proof/shadow.cpp`, `proof/inspect.py`, `proof/bounds/extra.py`).
5. **Classification at $n = 45$ (Section 8):** Setting $\mu_{45} = 0$ leaves a single surviving profile at $k \le 12$, whose $36$ generated records are all isomorphic to $D$. The remaining $34$ vertices have total loss budget at most $15$, forcing every other nontrivial component to have $p_F = 0$ (the $13$ cliques $K_2, \dots, K_5$ and complete bipartite graphs $K_{a,b}$ with $\Delta \le 4$). Counting multisets yields $112$ classes.

## Reproducing the results

All computations run offline with no third-party Python packages and no Mathlib dependency. See [REPRODUCIBILITY.md](REPRODUCIBILITY.md) for platform notes, data generation order, memory/disk requirements, and detailed expected outputs.

- **Environment:** Linux, macOS, or Windows; Python 3.10+ (standard library only); a C++20 compiler (`g++`, `clang++`, or MSVC 2022); Lean 4.37.1 (`lake`) for the formal proof.
- **Measured local timings (8-core Windows, Python 3.14.10, MSVC 19.44, Lean 4.37.1):**

| Command | Scope verified | Approximate runtime | Expected terminal line |
|---|---|---:|---|
| `cd lean && lake build` | Lean 4 proof of $f(4) \le 45$, exact $Z_{G_{45}}(x)$, and axiom printout | ~7 s | `Build completed successfully (11 jobs).` |
| `python -m unittest discover -s tests` | Independent witness, small-graph ($n \le 7$), $112$-class, link, and failure-path tests | ~3 s | `OK` (`Ran 19 tests`) |
| `python search/witness.py` | Backward zero forcing on $H^{(m)}$ ($n = 11..51$) and $C_8^2$ witness ($n = 48..52$) | ~2 s | `51 [1, 51, 1262, 1118, 1139, 362] 21` |
| `python audit/check45.py` | Literal forward forcing over all $\binom{45}{j}$ white sets ($j \le 5$) | ~12 s | `counts [1, 45, 979, 974, 989, 314]` |
| `python reproduce.py --minimum` | Route 2 proof of $f(4) = 45$ from scratch ($k \le 12$ + pair-graph route) | ~2.5 min | `Verified f(4)=45.` |
| `python reproduce.py --cross` | Full recomputation: Routes 1 & 2, $M(n)$ ($8 \le n \le 51$), $112$ classes, bipartite/connected-$P$ checks | ~5 min (8 cores) | `Verified f(4)=45, all 112 minimal examples and the maxima at orders 8..51.` |

Large regenerable tables (`components/profiles10..12.txt`, `audit/classes10..12.txt`, `audit/audit10.txt`, `audit/independent_P.txt`) are omitted from Git to keep the repository small and are archived in [GitHub Releases](https://github.com/ksoliton/zf4-zero-forcing/releases) (`zf4-precomputed-tables-v1.0.0.zip` with `SHA256SUMS`). Running `python reproduce.py --cross` regenerates everything from source without downloading the archive.

## Formal verification

Only the upper bound $f(4) \le 45$ and the exact zero forcing polynomial of $G_{45}$ are formally verified in Lean 4; the lower bound $f(4) \ge 45$, the classification of all $112$ minimal counterexamples, and the values of $M(n)$ for $n \le 51$ rely on hand proofs and C++20/Python computations.

| Claim | Verification status | Primary artifact |
|---|---|---|
| $45$-vertex witness $G_{45}$ exists, $\Delta(\overline{G_{45}}) = 4$ | Lean 4.37.1 (`exists_non_unimodal_maxDeg4_45`) | [lean/ZF4/Witness45.lean](lean/ZF4/Witness45.lean) |
| Exact polynomial $Z_{G_{45}}(x)$ and $f(4) \le 45$ | Lean 4.37.1 (`witness45_exact_poly`) + hand proof + Python | [lean/ZF4/Witness45.lean](lean/ZF4/Witness45.lean) |
| Structural reductions ($c_5 \le c_4$, valley criterion, pair-graph & cycle-rank bounds) | Hand proofs | [paper/paper_en.tex](paper/paper_en.tex) |
| Lower bound $f(4) \ge 45$ (hence $f(4) = 45$) | Hand proofs + two independent C++20/Python routes | [reproduce.py](reproduce.py) |
| Classification of all $112$ minimal counterexamples | Hand proof + C++20/Python enumeration | [search/classify.py](search/classify.py) |
| Maximum valley depth $M(n)$ for $8 \le n \le 51$ | Hand proofs + C++20/Python enumeration and cross-checks | [reproduce.py](reproduce.py) |

Checking `lean/ZF4.lean` prints the axiom dependencies of `H45_matches_witness45Edges`, `witness45_exact_poly`, and `exists_non_unimodal_maxDeg4_45`; all three depend only on `[propext, Classical.choice, Quot.sound]`, with no `sorry`, `axiom`, or `native_decide`.

## Repository structure

```text
.
├── README.md, README_zh.md      # Bilingual project overview
├── REPRODUCIBILITY.md           # Environment, build order, and verification guide
├── CITATION.cff                 # Machine-readable citation metadata
├── LICENSE                      # MIT License
├── REPORT.md                    # Original Chinese technical computation report
├── reproduce.py                 # Full C++20/Python recomputation driver
├── paper/                       # English and Chinese manuscripts (LaTeX + Markdown)
├── lean/                        # Standalone Lean 4.37.1 proof of f(4) <= 45
├── proof/                       # Cycle-rank DP (branches.cpp) and Route 2 pair-graph proof
├── components/                  # Connected-component enumerator (catalog.cpp), focus, frontier DP, TREE.md
├── search/                      # Witness verifier, 112-class classifier, CLASSES.md, witness45.json
├── audit/                       # Independent enumerators, bipartite checks, literature review
├── tests/                       # Independent Python unittest suite
├── build/                       # Compact certificates (minimal45.json, cores11.txt) and stage logs
└── logs/                        # Full local verification transcript (logs/full.log)
```

## Research transparency

Yuuki (`ksoliton`) used AI tools to assist with mathematical derivations, programming, and verification.

The Lean 4 kernel has checked the formal proof of the upper bound $f(4) \le 45$. The lower bound $f(4) \ge 45$, the values of $M(n)$, and the classification of minimal counterexamples rely on reproducible computer-assisted proofs that have not yet been formalized in a proof assistant. This work has not yet undergone peer review. Related work and methodological sources are documented in the [literature review](audit/literature.md).

## Citation

Machine-readable citation metadata is provided in [CITATION.cff](CITATION.cff). To cite the repository and manuscript:

```bibtex
@misc{yuuki2026zf4,
  author       = {Yuuki},
  title        = {The Minimum Order of a Graph with a Non-Unimodal Zero Forcing Polynomial and Complement of Maximum Degree Four},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/ksoliton/zf4-zero-forcing}},
  note         = {Unpublished manuscript, computer-assisted proof, and Lean 4 formalization of $f(4) \le 45$}
}
```

## License

Released under the [MIT License](LICENSE).
