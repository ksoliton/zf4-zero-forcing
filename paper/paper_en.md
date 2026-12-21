# The Minimum Order of a Non-Unimodal Zero Forcing Polynomial with Maximum Complement Degree Four

**Author:** Yuuki (`ksoliton`)  
**Date:** December 22, 2026  
**Repository:** <https://github.com/ksoliton/zf4-zero-forcing>

> **Verification Status & Disclosure.** The $45$-vertex witness construction, its exact zero forcing polynomial, and the upper bound $f(4) \le 45$ are **formally verified inside the Lean 4.37.1 kernel** ([lean/ZF4/](../lean/ZF4/), zero external dependencies, zero `sorry`, no `native_decide`). The lower bound $f(4) \ge 45$ (hence $f(4)=45$), the valley-depth maxima $M(n)$ for $8 \le n \le 51$, and the complete classification of all $112$ minimal counterexamples are established by human-readable mathematical reductions combined with two independent, reproducible C++20/Python finite enumerations. This research was carried out with AI-assisted derivation and cross-auditing, has not yet undergone peer review, and makes no priority claim beyond the documented literature check ([audit/literature.md](../audit/literature.md)).

---

## Abstract

For a finite simple graph $G$ of order $n$ with complement $H = \overline{G}$, let $c_j(G)$ denote the number of $j$-element initial white vertex sets whose complement is a standard zero forcing set of $G$. The zero forcing polynomial of $G$ is $Z_G(x) = \sum_{j=0}^{n} c_j(G) x^{n-j}$. Kishore (2026) proved that $Z_G(x)$ is always unimodal whenever $\Delta(H) \le 3$, whereas non-unimodal examples exist at $\Delta(H) = 4$. Let $f(4)$ be the minimum order of a graph $G$ with $\Delta(\overline{G}) = 4$ and non-unimodal $Z_G(x)$, and define the valley depth $M(n) = \max_{\Delta(H)=4} \min\{c_2 - c_3,\, c_4 - c_3\}$.

We present a computer-assisted proof that
$$
f(4) = 45, \qquad
M(n) =
\begin{cases}
0, & 8 \le n \le 44,\\
5, & n = 45,\\
n - 30, & 46 \le n \le 51.
\end{cases}
$$
Moreover, we completely classify all minimal counterexamples at order $n = 45$: there are exactly **$112$ non-isomorphic counterexamples**, all sharing the same $11$-vertex bipartite non-incidence core $D$ built from the unique $6$-vertex tree with arm lengths $(1,1,3)$, packed with cliques, complete bipartite graphs, and isolated vertices of total twin-pair loss at most $15$. Exactly one isomorphism class achieves the maximum valley depth $5$, namely $H_{45} = D \sqcup 11 P_3 \sqcup K_1$, whose complement $G_{45} = \overline{H_{45}}$ satisfies
$$
Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}.
$$

---

## 1. Introduction and Main Results

All graphs are finite and simple. Given $G = (V, E)$ of order $n$, write $H = \overline{G}$ for its complement. Under the standard **zero forcing** color-change rule on $G$, vertices are initially blue or white; at each step, a blue vertex $u$ having a *unique* white neighbor $v$ in $G$ forces $v$ to turn blue. An initial white set $W \subseteq V$ *succeeds* in $G$ if repeated forcing turns all vertices blue (equivalently, $B = V \setminus W$ is a zero forcing set of $G$).

**Definition 1.1 (Zero forcing polynomial and unimodality).** For $0 \le j \le n$, let $c_j = c_j(G)$ count the successful $j$-element initial white sets of $G$, and let $z_k = z_k(G) = c_{n-k}(G)$ count the $k$-element blue zero forcing sets of $G$. The *zero forcing polynomial* is
$$
Z_G(x) = \sum_{k=0}^{n} z_k x^k = \sum_{j=0}^{n} c_j x^{n-j}.
$$
A finite sequence $(a_0, \dots, a_n)$ of nonnegative integers is *unimodal* (allowing flat peaks) if there exists $m$ with $a_0 \le \dots \le a_m \ge \dots \ge a_n$, or equivalently if no triple $i < j < k$ satisfies $a_i > a_j < a_k$. Reversing the sequence preserves unimodality.

Boyer et al. [1, 2] introduced the zero forcing polynomial and asked whether $Z_G(x)$ is always unimodal. Counterexamples were subsequently found at orders $82$ and $81$ with $\Delta(\overline{G}) = 23$ [3], order $73$ with $\Delta(\overline{G}) = 33$ [4], and orders $25$ and $17$ with $\Delta(\overline{G}) = 10$ and $8$ [5]. On the other hand, Kishore [5, Theorem 1] proved that $Z_G(x)$ is always unimodal when $\Delta(\overline{G}) \le 3$ (whereas log-concavity can already fail at order $35$ for $\Delta(\overline{G}) \le 3$ [6]). Thus $\Delta(\overline{G}) = 4$ is the exact threshold complement maximum degree at which non-unimodality emerges. Define
$$
f(4) := \min\bigl\{ |V(G)| : \Delta(\overline{G}) = 4 \text{ and } Z_G(x) \text{ is not unimodal} \bigr\},
$$
and for each $n$ with $\Delta(H) = 4$, $G = \overline{H}$,
$$
M(n) := \max_{\Delta(H) = 4} \min\{c_2(G) - c_3(G),\, c_4(G) - c_3(G)\}.
$$

**Theorem 1.2 (Minimum order and exact valley-depth maxima).**
*We have $f(4) = 45$, and for $8 \le n \le 51$,*
$$
M(n) =
\begin{cases}
0, & 8 \le n \le 44,\\
5, & n = 45,\\
n - 30, & 46 \le n \le 51.
\end{cases}
$$
*In particular, $Z_G(x)$ is unimodal for every graph $G$ of order $n \le 44$ with $\Delta(\overline{G}) = 4$, and counterexamples exist at every order $n \ge 45$.*

**Theorem 1.3 (Complete classification at $n = 45$).**
*At order $n = 45$, there are exactly $112$ non-isomorphic graphs $G$ with $\Delta(\overline{G}) = 4$ and non-unimodal $Z_G(x)$. A $45$-vertex complement $H$ with $\Delta(H) = 4$ produces a counterexample if and only if*
$$
H \cong D \sqcup r K_1 \sqcup \bigsqcup_{i \in \mathcal{I}} m_i F_i,
$$
*where $D$ is the unique $11$-vertex bipartite core of Section 3, $\mathcal{I}$ consists of the $13$ nontrivial components $K_s$ ($2 \le s \le 5$) and $K_{a,b}$ ($1 \le a \le b \le 4$, $(a,b) \neq (1,1)$), the packing order is $r + \sum_i m_i |V(F_i)| = 34$, and the total twin-pair loss $L = \binom{r}{2} + \sum_i m_i \ell(F_i)$ satisfies $L \le 15$ (equivalently $11 \le L \le 15$), where $\ell(K_s) = \binom{s}{2}$ and $\ell(K_{a,b}) = \binom{a}{2} + \binom{b}{2}$. Every such graph has coefficient vector $(1, 45, 990 - L, 974, 989, 314)$ and valley depth $16 - L$. The isomorphism-class counts for valley depths $1, 2, 3, 4, 5$ are $61, 32, 13, 5, 1$, with unique depth-$5$ extremizer $H_{45} = D \sqcup 11 P_3 \sqcup K_1$.*

**Theorem 1.4 (Lean 4 kernel verification of $f(4) \le 45$).**
*The construction of $H_{45}$, its edge-for-edge equivalence with [search/witness45.json](../search/witness45.json), $\Delta(H_{45}) = 4$, the exact zero forcing polynomial $Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}$, and $\neg\,\mathrm{Unimodal}(Z_{G_{45}})$ are formally verified in Lean 4.37.1 ([lean/ZF4/](../lean/ZF4/)) using only `[propext, Classical.choice, Quot.sound]`.*

| Component | Verification Level | Primary Artifact |
|---|---|---|
| $f(4) \le 45$ and exact $Z_{G_{45}}(x)$ | Lean 4.37.1 kernel + hand proof + Python | [lean/ZF4/Witness45.lean](../lean/ZF4/Witness45.lean) |
| Structural reductions (Sections 2, 4, 5.1) | Complete hand proofs | This paper |
| $f(4) \ge 45$, Route 1 (cycle rank + $k \le 13$ scan) | Reproducible C++20/Python enumeration | [reproduce.py](../reproduce.py) |
| $f(4) \ge 45$, Route 2 (pair graphs, no $k=13$ scan) | Independent C++20/Python enumeration | `python reproduce.py --minimum` |
| $M(n)$ for $46 \le n \le 51$ and $112$ classes | C++20/Python + bipartite/non-bipartite cross-check | `python reproduce.py --cross` |

---

## 2. Structural Reductions for $\Delta(H) = 4$

A blue vertex $u \notin W$ forces $v \in W$ in $G = \overline{H}$ if and only if $uv \notin E(H)$ and $W \setminus \{v\} \subseteq N_H(u)$.

**Lemma 2.1 (Basic monotonicity).**
*(i) If $W$ succeeds in $G$ and $W' \subseteq W$, then $W'$ succeeds in $G$. (ii) If $\Delta(H) \le 4$, then $c_j = 0$ for all $j \ge 6$. (iii) For every $0 \le j < n$, $(j+1)c_{j+1} \le (n-j)c_j$.*

*Proof.* (i) Pre-color $W \setminus W'$ blue and replay a valid sequence for $W$, skipping steps whose targets are already blue. (ii) In the first step $u \to v$, $|W| - 1 = |W \setminus \{v\}| \le \deg_H(u) \le 4$. (iii) Double counting inclusion pairs between successful $j$-sets and $(j+1)$-sets gives $(j+1)c_{j+1} \le (n-j)c_j$. $\square$

### 2.1 Center multiplicity and $c_5 \le c_4$

Call $u \in \bigcap_{w \in W} N_H(w)$ a *center* of $W$ in $H$.

**Lemma 2.2 (Center multiplicity bound).** *If $W$ succeeds in $G = \overline{H}$ and $|W| = j \ge 2$, then*
$$
\left|\bigcap_{w \in W} N_H(w)\right| \le \Delta(H) - j + 1.
$$
*In particular, for $\Delta(H) = 4$, every successful $4$-element open neighborhood has a unique center in $H$.*

*Proof.* Fix a forcing sequence for $W$ whose first $j - 2$ steps $u_1 \to w_1, \dots, u_{j-2} \to w_{j-2}$ leave a final white pair $e = \{w_{j-1}, w_j\}$. After forcing, a forcer has no remaining white neighbors and cannot force again, so $u_1, \dots, u_{j-2}$ are distinct. Each $u_i$ lies in $N_H(w_{j-1}) \cap N_H(w_j)$, yet $u_i w_i \in E(G)$ implies $u_i \notin N_H(w_i)$, so $u_i \notin \bigcap_{w \in W} N_H(w)$. Since $e$ succeeds, $|N_H(w_{j-1}) \cap N_H(w_j)| \le \Delta(H) - 1$ (equality would force $N_H(w_{j-1}) = N_H(w_j)$ and $w_{j-1}w_j \notin E(H)$, making $e$ unforceable). Because $\bigcap_{w \in W} N_H(w)$ and $\{u_1, \dots, u_{j-2}\}$ are disjoint subsets of $N_H(w_{j-1}) \cap N_H(w_j)$, the bound follows. $\square$

**Proposition 2.3 (Tail monotonicity).** *If $\Delta(H) \le 4$, then $c_5 \le c_4$.*

*Proof.* For $n \le 9$, Lemma 2.1(iii) gives $5c_5 \le (n-4)c_4 \le 5c_4$. Assume $n \ge 8$. Let $\mathcal{T}$ be the set of distinct successful $4$-element open neighborhoods in $H$, $t_4 = |\mathcal{T}|$. By Lemma 2.2, each $T \in \mathcal{T}$ has a unique center $u_T$. Every successful $5$-set has a first step leaving some $T \in \mathcal{T}$ with added vertex outside $T \cup \{u_T\}$, so $c_5 \le (n - 5)t_4$.

Let $\mathcal{S}$ be the set of all $3$-element subsets of members of $\mathcal{T}$. Fixing $T \supset S$ with center $u_T$, adjoining any $x \notin T \cup \{u_T\}$ yields $n - 5$ successful $4$-sets, plus $T$ itself, giving $\ge n - 4$ successful $4$-sets per $S \in \mathcal{S}$. For each successful $4$-set $W$ containing $a_W \in \{0,1,2,3,4\}$ members of $\mathcal{S}$, $1 \ge a_W/2 - \binom{a_W}{2}/6$. Letting $d_e, r_e$ count the members of $\mathcal{S}, \mathcal{T}$ containing an unordered pair $e$, summing $12 \ge 6 a_W - 2\binom{a_W}{2}$ over $W$ gives
$$
12 c_4 \ge \sum_e \bigl(2(n - 4) d_e - d_e(d_e - 1)\bigr),
$$
since any two distinct $S_1, S_2 \in \mathcal{S}$ inside a $4$-set intersect in a unique pair $e$ and determine the $4$-set. For $r_e \ge 1$, $e$ has at most $3$ common neighbors in $H$, so $r_e \le 3$. Deleting $e$ from the $r_e$ sets in $\mathcal{T}$ produces $r_e$ distinct edges with $d_e$ non-isolated endpoints, leaving the seven feasible pairs $(r_e, d_e) \in \{(1,2),(2,3),(2,4),(3,3),(3,4),(3,5),(3,6)\}$. At $n = 8$, $2(n-4)d_e - d_e(d_e-1) - 2(n-5)r_e$ equals $8, 6, 8, 0, 2, 2, 0$ respectively, and is non-decreasing in $n$ since $d_e \ge r_e$. Summing with $\sum_e r_e = 6 t_4$ yields $c_4 \ge (n - 5)t_4 \ge c_5$. $\square$

### 2.2 Twin classes and non-unimodality criterion

Call $x, y \in V(H)$ *twins* if $N_H(x) \setminus \{y\} = N_H(y) \setminus \{x\}$ (including $x = y$).

**Proposition 2.4 (Valley characterization).** *Let $\Delta(H) \le 4$ and $G = \overline{H}$. (i) Twinship is an equivalence relation; $\{v\}$ succeeds iff $v$ is non-isolated in $G$, and $\{x,y\}$ succeeds iff $x, y$ are non-isolated in $G$ and not twins. (ii) $Z_G(x)$ is non-unimodal if and only if $c_2 > c_3 < c_4$. (iii) If $n \le 7$, then $Z_G(x)$ is unimodal.*

*Proof.* (i) For distinct $x, y, z$, if $x \sim y$ and $y \sim z$, external adjacencies agree pairwise and internal edges satisfy $xy \in E \iff xz \in E \iff yz \in E$, establishing transitivity. A non-isolated pair $\{x,y\}$ admits a first step iff some $u \notin \{x,y\}$ distinguishes $x$ and $y$. (ii) If $c_3 = 0$, then $c_4 = c_5 = 0$, giving unimodality whether $c_1 = 0$ (then $c_2 = 0$) or $c_1 \ge 1$. If $c_3 > 0$, the $a = c_1$ non-isolated vertices of $G$ form at least $3$ twin classes; minimizing cross-class pairs yields $c_2 \ge 2a - 3 \ge a = c_1 \ge 1 = c_0$. Combined with $c_4 \ge c_5 \ge 0$, non-unimodality holds iff $c_2 > c_3 < c_4$. (iii) For $n \le 7$, $4c_4 \le (n-3)c_3 \le 4c_3$ rules out $c_4 > c_3$. $\square$

**Lemma 2.5 (Baseline pair-graph bound).** *Let $P$ be the graph of successful pairs contained in at least one open neighborhood of $H$, and $p = |E(P)|$. Then $\Delta(P) \le 12$ and*
$$
c_3 \ge (n - 5)p - \sum_{v \in V(H)} \binom{\deg_P(v)}{2} \ge (n - 16)p.
$$

*Proof.* Each vertex has $\le 4$ neighbors in $H$, each with $\le 3$ other neighbors, so $\Delta(P) \le 12$. Fixing a center $u_e$ per $e \in E(P)$ generates $\ge n - 5$ successful $3$-sets $e \cup \{x\}$ ($x \notin N_H[u_e]$). Overlapping $3$-sets arise from pairs of incident $P$-edges; Bonferroni inclusion--exclusion gives the bound. $\square$

---

## 3. The $45$-Vertex Witness Family and Lean 4 Verification

Let $X = \{0, 5, 6, 7, 8, 9\}$ carry the $6$-vertex tree $T$ with edges $\{8,9\}, \{6,7\}, \{5,9\}, \{7,8\}, \{0,9\}$ (arms of lengths $1, 1, 3$ attached to vertex $9$). Index these edges by $Y = \{1, 2, 3, 4, 10\}$ and define the $11$-vertex bipartite non-incidence core $D$ by $xy \in E(D) \iff x \notin e_y$. Each $y \in Y$ has degree $4$ and each $x \in X$ has degree $5 - \deg_T(x) \le 4$. For $m \ge 0$, let $R_m$ consist of $\lfloor m/3 \rfloor$ disjoint copies of $P_3$ together with $K_1$ if $m \equiv 1 \pmod 3$ or $K_2$ if $m \equiv 2 \pmod 3$, and set $H^{(m)} = D \sqcup R_m$, $n = 11 + m$, $G^{(m)} = \overline{H^{(m)}}$.

**Theorem 3.1.** *For every $m \ge 0$ and $n = 11 + m$,*
$$
(c_0, c_1, c_2, c_3, c_4, c_5) = \left(1,\, n,\, \binom{n}{2} - \left\lfloor \frac{m+1}{3} \right\rfloor,\, 158 + 24m,\, 139 + 25m,\, 42 + 8m\right),
$$
*and $c_j = 0$ for $j \ge 6$.*

*Proof.* Any $W \subseteq X$ ($2 \le |W| \le 5$) is cut by a tree edge $y \in Y$, which forces its endpoint in $W$; any $W \subseteq Y$ ($2 \le |W| \le 5$) forms a forest with a leaf $x \in X$ incident to a unique $y \in W$, so $x$ forces $y$; any cross-side pair $\{x,y\}$ is distinguished by some $x' \in N_D(y) \setminus \{x\}$. Thus all $55$ pairs in $D$ succeed. For same-side sets, the center count $z(W)$ equals the number of tree edges induced on $X \setminus W$ (for $W \subseteq X$) or vertices of $X$ uncovered by $W$ (for $W \subseteq Y$):

| Side | $\|W\|$ | $z=0$ | $z=1$ | $z=2$ | $z=3$ |
|---|---:|---:|---:|---:|---:|
| $X$ | 2 | 1 | 2 | 8 | 4 |
| $X$ | 3 | 5 | 10 | 5 | 0 |
| $X$ | 4 | 10 | 5 | 0 | 0 |
| $Y$ | 2 | 0 | 0 | 5 | 5 |
| $Y$ | 3 | 0 | 6 | 4 | 0 |
| $Y$ | 4 | 2 | 3 | 0 | 0 |

Cross-side sets of size $j \ge 3$ succeed iff they consist of a $(j-1)$-set on one side plus an opposite-side vertex $w$ such that the $(j-1)$-set has a center distinct from $w$. Summing yields $a_3 = 30 + (14 \cdot 5 - 2) + 10 \cdot 6 = 158$, $a_4 = 20 + (15 \cdot 5 - 10) + (10 \cdot 6 - 6) = 139$, $a_5 = 7 + (5 \cdot 5 - 5) + (3 \cdot 6 - 3) = 42$, and neighborhood-contained counts $b_2 = 24$, $b_3 = 25$, $b_4 = 8$.

In $H^{(m)} = D \sqcup R_m$, the twin pairs are precisely the $\lfloor (m+1)/3 \rfloor$ leaf pairs of $P_3$ and the $K_2$ pair (if present), giving $c_2$. No vertex of $R_m$ can initiate a valid sequence from size $j \ge 3$ because every degree-$2$ vertex of $R_m$ has a twin leaf pair as its open neighborhood. Hence every successful $j$-set ($3 \le j \le 5$) has either $0$ exterior vertices (counted by $a_j$) or $1$ exterior vertex plus a $(j-1)$-set counted by $b_{j-1}$ (giving $m b_{j-1}$ sets). $\square$

At $m = 34$ ($n = 45$), $H_{45} = D \sqcup 11 P_3 \sqcup K_1$ gives $Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}$ with valley depth $5$, proving $f(4) \le 45$; for $46 \le n \le 51$, $c_4 - c_3 = n - 30 < c_2 - c_3$, giving $M(n) \ge n - 30$; for $8 \le n \le 44$, $K_5 \sqcup (n-5)K_1$ gives $M(n) \ge 0$. Complete analysis of all $6$-vertex trees is recorded in [components/TREE.md](../components/TREE.md).

### 3.1 Standalone Lean 4 kernel verification

The proof of Theorem 1.4 in [lean/ZF4/](../lean/ZF4/) is completely self-contained (zero Mathlib, zero `sorry`, no `native_decide`, ~8 s compile time on Lean 4.37.1):
- [Basic.lean](../lean/ZF4/Basic.lean): defines `SimpleGraph`, `compl`, `maxDeg`, `ForceStep`, `CanForce`, `HasCard`, `zfPolyCoeff`, `Unimodal`, downward closure, $|W| > \Delta(H)+1 \implies \neg\text{CanForce}$, and the twin pair criterion.
- [Core11.lean](../lean/ZF4/Core11.lean): constructs $D$, proves the exact bipartition characterization of `CoreReducible` and `CoreInNbhd`, and verifies $(a_3,a_4,a_5) = (158,139,42)$ and $(b_2,b_3,b_4) = (24,25,8)$ in the Lean kernel on `Fin 64` and `Fin 32`.
- [Witness45.lean](../lean/ZF4/Witness45.lean): constructs $H_{45}$, proves edge-for-edge equality with all $42$ edges of [search/witness45.json](../search/witness45.json) (`H45_matches_witness45Edges`), proves the exterior-splitting theorem for `CanForce G45`, and derives `witness45_exact_poly` and `exists_non_unimodal_maxDeg4_45`.

---

## 4. Component Decomposition and Pair-Graph Inequalities

Assume $8 \le n \le 51$ and $\Delta(H) \le 4$, so $G = \overline{H}$ has no isolated vertices. For each nontrivial connected component $D$ of $H$ of order $k$, define $a_j(D)$, $b_j(D)$, $\tau_D = \binom{k}{2} - a_2(D)$, $p_D = b_2(D)$, $q_D = b_3(D)$, $A_D = a_3(D) + (n-k)p_D$, and $B_D = a_4(D) + (n-k)q_D$.

**Proposition 4.1 (Component decomposition & optimal packing).**
*If $H$ has $r_0$ isolated vertices, then*
$$
c_2 = \binom{n}{2} - \binom{r_0}{2} - \sum_D \tau_D,\qquad
c_3 = \sum_D A_D,\qquad
c_4 = \sum_D B_D,\qquad
c_5 = \sum_D \bigl(a_5(D) + (n - k_D)b_4(D)\bigr).
$$
*Moreover, for every nontrivial component $D$ of order $k$,*
$$
c_2 - c_3 \le \binom{n}{2} - \tau_D - A_D - \left\lfloor \frac{n - k + 1}{3} \right\rfloor, \tag{1}
$$
*with equality attained by $H \setminus D = R_{n-k}$. If the valley depth exceeds $m_n \ge 0$, every positive-contribution component ($B_D > A_D$) satisfies*
$$
B_D > A_D \qquad\text{and}\qquad A_D + \left\lfloor \frac{n - k + 1}{3} \right\rfloor < \binom{n}{2} - m_n. \tag{2}
$$

*Proof.* The decomposition follows because for $j \ge 3$ the component of the first forcer contains at least $j - 1 \ge 2$ white vertices and is therefore unique. In any other nontrivial component $F$ of order $s$, the common-neighbor graph has at most $2$ components (even-walk reachability) and thus at least $s - 2$ edges, each either a twin pair or in $P_F$; hence $\tau_F + A_F \ge \tau_F + p_F \ge s - 2 \ge s/3$ for $s \ge 3$, while $\tau_F = 1$ for $s = 2$ and $\binom{r_0}{2} \ge (r_0 - 1)/3$. Summing and taking the ceiling yields (1) and (2). $\square$

**Lemma 4.2 (Structure of $P$).** *If $p_D > 0$, then $P_D$ has no isolated vertices and has either $1$ or $2$ connected components, with $2$ components iff $D$ is bipartite. In particular, $k \le p + 2$.*

*Proof.* An isolated vertex $v$ of $P_D$ forces all neighbors of its $D$-neighbors to lie in its twin class $T$, implying $D$ is either a clique or a complete bipartite graph, contradicting $p_D > 0$. Deleting twin edges from the common-neighbor graph preserves connectivity since twins share identical non-empty $P$-neighborhoods; thus $P_D$ inherits the $1$ or $2$ even-walk components of $D$. $\square$

Fix a component $D$ with $p > 0$, and write $d_v = \deg_P(v)$, $W = \sum_v \binom{d_v}{2}$, $t = \#\{\text{triangles in } P\}$, and $q_e = |\{U \in Q : e \subset U\}|$.

**Proposition 4.3 (Stronger pair-graph inequalities).**
$$
3A \ge \alpha(n) p, \qquad \alpha(n) := \max\{n - 5,\, 2n - 21,\, 3n - 48\}, \tag{3}
$$
$$
A \ge (n - 4)p - W + t + q \ge (n - 4)p - W + 2q, \tag{4}
$$
$$
B \le (n - 3)q - \frac{1}{2} \sum_{e \in E(P)} \binom{q_e}{2}, \tag{5}
$$
$$
3q \le 4p. \tag{6}
$$

*Proof.* (3) follows from the three Bonferroni weights $a/3$, $(2a - \binom{a}{2})/3$, $a - \binom{a}{2} \le 1$ ($0 \le a \le 3$) and $W \le 11p$. For (4), $A = (n - 2)p - W + t - F$ where $F$ counts failing $3$-sets containing a $P$-edge. For $e \in E(P)$ with $\lambda_e \in \{1,2,3\}$ centers and $b_e \le 3$ failing extensions ($r \le \min(\lambda_e, b_e)$ of which are centers), slot counting in the $\lambda_e$ open neighborhoods yields $q_e \le 2\lambda_e - \lambda_e b_e + r$, i.e., $q_e \le 6, 4, 2, 0$ (and $2, 2, 1, 0$ when $\lambda_e = 1$) for $b_e = 0, 1, 2, 3$. Failing $3$-sets inside an open neighborhood contain $\ge 2$ edges of $P$ (by transitivity of twinship); those in no open neighborhood occur at most once per $\lambda_e = 1$ edge (namely $e$ plus its unique center). Thus $F \le \sum_e (b_e + \mathbf{1}_{\lambda_e = 1})/2 \le \sum_e (2 - q_e/3) = 2p - q$, giving (4). For (5), $\mathbf{1}_{a > 0} \le a - \frac{1}{2}\binom{a}{2}$ ($0 \le a \le 4$) over all $4$-sets yields the bound. For (6), each vertex lies in $h_v \le \min\{\binom{d_v}{2}, 12\} \le 2 d_v$ members of $Q$, so $3q = \sum_v h_v \le 4p$ (sharp on the complement of the Fano plane incidence graph, $p = 42, q = 56$). $\square$

When a branch of $P$ has $u$ triples from $Q$ and at most $m$ edges capable of supporting $q_e > 0$, convexity yields $\sum \binom{q_e}{2} \ge L(3u, m) := m \binom{\lfloor 3u/m \rfloor}{2} + (3u \bmod m)\lfloor 3u/m \rfloor$ ($L(0, m) = 0$).

---

## 5. Exclusion of Large Components ($k \ge 14$) via Cycle Rank

For a graph with cycle rank $r = e - s + c = \binom{z}{2} + b$ ($z \ge 1$, $0 \le b < z$), define $K(r) = \binom{z}{3} + \binom{b}{2}$ and $T(r) = r + K(r)$.

**Lemma 5.1.** *Every simple graph of cycle rank $r$ has at most $T(r)$ triangles.*

*Proof.* Induct on non-isolated vertices. Deleting a minimum-degree vertex $v$ of degree $d \ge 1$ that splits its component into $h$ pieces lowers $r$ by $a = d - h$ and destroys at most $\binom{a+1}{2}$ triangles. For $d \ge 2$, the component of $v$ has cycle rank $\ge \binom{d}{2}$, so $a \le d - 1 \le z - 1$. Expanding gives $K(r) - K(r-a) - \binom{a}{2} = a(b - a)$ if $a \le b$ and $(a - b)(z - 1 - a)$ if $a > b$, both nonnegative; hence $T(r) - T(r - a) \ge \binom{a+1}{2}$. $\square$

For each branch $(s, e)$ of $P$, [proof/branches.cpp](../proof/branches.cpp) enumerates all non-increasing partitions of $2e$ with $1 \le d_i \le \min(12, s - 1)$ passing the Erd\H{o}s--Gallai prefix checks. With $\ell$ degree-$1$ vertices, vertex $i$ ($d_i \ge 2$) has at least $l_i = \max(0, d_i + 1 - s + \ell)$ leaf neighbors, forcing $h_i \le U_i := \min(\binom{d_i}{2}, 12 - 3\lceil l_i/3\rceil)$ and $0 \le u \le \min(T(e - s + 1), \lfloor \sum_i U_i / 3 \rfloor)$. Recording the branch maxima $W_s = \sum_i \binom{d_i}{2}$ and $J_s = 2 W_s - L(3u, e - \ell)$, combining $1$- and $2$-branch decompositions (requiring $4x \ge k - 1$, $0 \le f \le 4y$, $0 \le q - f \le 4x$ for bipartite $D$), and testing
$$
A_* = \max\left\{\left\lceil \frac{\alpha(n) p}{3} \right\rceil,\; (n - 4)p + 2q - \widehat{W}\right\},\qquad
2(B - A) \le 2\bigl((n - 5)q - (n - 4)p\bigr) + \widehat{J}
$$
over all $6{,}032{,}641$ partitions and $173{,}914$ combined states yields ([build/branches.log](../build/branches.log)):

| Total order $n$ | 14–45 | 46 | 47 | 48 | 49 | 50 | 51 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Surviving $(k, p, q)$ states | **0** | 1 | 3 | 6 | 9 | 15 | 22 |

Every surviving state at $46 \le n \le 51$ satisfies
$$
k \in \{14, 15\},\quad 25 \le p \le 28,\quad \max(25, p - 1) \le q \le 30,\quad A_* \ge 1000. \tag{7}
$$

---

## 6. Finite Component Enumeration and Proof of Theorem 1.2

Using BFS discovery-order canonical root signatures and sibling-prefix symmetry breaking ([components/catalog.cpp](../components/catalog.cpp)), we enumerate connected graphs $D$ with $\Delta(D) \le 4$:

1. **$2 \le k \le 12$:** Unpruned enumeration yields $748{,}584$ distinct profiles, matching the independent canonical-labeling generator [audit/enumerate.cpp](../audit/enumerate.cpp) on every order:

| $k$ | Generated records | Unlabeled connected graphs | Profiles | $\min_{8\le n\le 44,\, B>A} (A - \binom{n}{2})$ |
|---:|---:|---:|---:|---:|
| 2–7 | 895 | 461 | 417 | no $B > A$ |
| 8 | 5,508 | 1,929 | 1,604 | 67 |
| 9 | 47,127 | 12,207 | 8,520 | 45 |
| 10 | 467,082 | 89,402 | 42,596 | 59 |
| 11 | 5,164,310 | 739,335 | 167,958 | 4 |
| 12 | 62,824,516 | 6,800,637 | 527,489 | 115 |

Evaluating [proof/small.py](../proof/small.py) over all $748{,}584$ profiles shows $A_D > \binom{n}{2}$ for all $8 \le n \le 44$, and for $45 \le n \le 51$:

| $n$ | 45 | 46 | 47 | 48 | 49 | 50 | 51 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\min_{B_D > A_D} A_D$ | 974 | 998 | 1,022 | 1,046 | 1,070 | 1,094 | 1,118 |
| $\max_{B_D > A_D} U_D(n)$ | 5 | 16 | 17 | 18 | 19 | 20 | 21 |

2. **$k = 13$:** Concavity of $A_D(n) - \binom{n}{2}$ and (3) force $p \le 31$. An $8$-shard scan ([build/scan13.log](../build/scan13.log)) inspects all $828{,}694{,}757$ records ($32{,}958{,}042$ with $p \le 31$, $12{,}472{,}280$ surviving endpoint checks) and finds **$0$** qualifying graphs for $13 \le n \le 51$.
3. **$k \in \{14, 15\}$ narrow window (7):** [components/focus.cpp](../components/focus.cpp) prunes via $\sum \binom{d'_v}{3} < 25$ and a certified lower bound on $p$ exceeding $28$ (validated identically at $k = 12$: $1{,}248$ hits, $50$ profiles). Across $4{,}669{,}955$ ($k=14$) and $35{,}093{,}942$ ($k=15$) terminal graphs, **$0$** graphs qualify.

*Proof of Theorem 1.2.* Any graph exceeding $m_n$ has at least one positive-contribution component satisfying (2). Sections 5 and 6 rule out all $k \ge 13$. For $k \le 12$, $n \le 44$ gives $A_D > \binom{n}{2}$, contradiction. For $45 \le n \le 51$, every positive-contribution component has $A_D \ge 974$, and $2 \cdot 974 > \binom{51}{2}$, so the positive-contribution component $D$ is unique; hence valley depth $\le U_D(n) \le m_n$, contradiction. $\square$

---

## 7. Independent Minimality Proof and Cross-Verification

**Route 2 for $f(4) = 45$ (`python reproduce.py --minimum`, no cycle-rank DP and no $k = 13$ scan).**
Detailed in [proof/bounds/README.md](../proof/bounds/README.md):
1. [proof/bounds/degree.cpp](../proof/bounds/degree.cpp) filters degree sequences of $P$ for $13 \le k \le n \le 44$, leaving $1{,}923$ sequences ($1{,}429$ at $k=13$, $468$ at $k=14$, $26$ at $k=15$, $0$ for $k \ge 16$), independently confirmed.
2. [proof/shadow.cpp](../proof/shadow.cpp) realizes all pair graphs $P$ matching those sequences, producing $39{,}088$ records ([proof/fastP.txt](../proof/fastP.txt)), independently confirmed by [audit/check_P.cpp](../audit/check_P.cpp) to canonicalize to the exact same $7{,}215$ ($k=13$) and $112$ ($k=14$) isomorphism classes ($0$ at $k=15$).
3. [proof/inspect.py](../proof/inspect.py) and [proof/bounds/extra.py](../proof/bounds/extra.py) eliminate all $39{,}088$ graphs using triangle-support bounds $B \le Y + (n - |S|)q$ and bipartite opposite-side $K_4$-capacity bounds, proving $A_D \ge \min(\binom{n}{2}, B_D)$ for all $8 \le n \le 44$.

Additionally, (7) at $46 \le n \le 51$ is independently ruled out by bipartite biadjacency enumeration ([audit/bipartite.cpp](../audit/bipartite.cpp), [audit/bipartite.md](../audit/bipartite.md)) and connected non-bipartite pair-graph realization ([search/extension.cpp](../search/extension.cpp)), while [components/frontier.py](../components/frontier.py) verifies the multi-component dominance DP over all components of order $\le 12$.

---

## 8. Complete Classification of All $112$ Minimal Counterexamples

Setting $m_{45} = 0$ in (2), [search/minimal.cpp](../search/minimal.cpp) leaves only $(k, p, q) = (14, 25, 25)$ for $k \ge 14$ (already ruled out by `focus14`), and $k = 13$ is already ruled out. Among $2 \le k \le 12$, only profile $(11, 4, 0, 158, 139, 24, 25)$ satisfies $B_D > A_D$ and $\tau_D + A_D + \lfloor(46 - k)/3\rfloor < 990$. Replaying $k = 11$ ([search/eleven.cpp](../search/eleven.cpp)) extracts all $36$ records ([build/cores11.txt](../build/cores11.txt)), and [search/classify.py](../search/classify.py) exhibits an explicit isomorphism from each to $D$ (matching count $1$ in `audit/classes11.txt`).

Since $D$ contributes $A_D = 974$, the remaining $34$ vertices have total budget $L \le 990 - 974 - 1 = 15$. Any other component with $p_F > 0$ would contribute $A_F \ge (45 - 16)p_F = 29 > 15$ by Lemma 2.5. Thus every nontrivial packing component has $p_F = 0$, i.e., belongs to the $13$-element family $\mathcal{I} = \{K_s : 2 \le s \le 5\} \cup \{K_{a,b} : 1 \le a \le b \le 4,\, (a,b) \neq (1,1)\}$, contributing $0$ to $c_3, c_4, c_5$ and twin-pair loss $\ell(K_s) = \binom{s}{2}$ or $\ell(K_{a,b}) = \binom{a}{2} + \binom{b}{2}$. Hence the isomorphism-class count at loss $L$ ($11 \le L \le 15$, valley depth $16 - L$) is
$$
[x^{34} y^L] \left(\sum_{r=0}^{34} x^r y^{\binom{r}{2}}\right) \prod_{i \in \mathcal{I}} \bigl(1 - x^{|V(F_i)|} y^{\ell(F_i)}\bigr)^{-1},
$$
yielding $(61, 32, 13, 5, 1)$ classes across valley depths $1, 2, 3, 4, 5$, totaling **$112$** classes (all edge lists and backward zero forcing verifications are stored in [build/minimal45.json](../build/minimal45.json) and indexed in [search/CLASSES.md](../search/CLASSES.md)). The unique depth-$5$ extremizer is $H_{45} = D \sqcup 11 P_3 \sqcup K_1$. $\square$

---

## 9. Open Problems

1. **Global minimum order without degree restriction:** Determine the exact minimum order of a non-unimodal zero forcing polynomial over all finite simple graphs (currently bounded above by $17$ with $\Delta(\overline{G}) = 8$ [5]).
2. **Higher complement degrees $f(d)$ ($d \ge 5$):** Determine $f(d)$ for $d \ge 5$ and characterize how extremal core--packing structures evolve with $d$.
3. **Full Lean 4 formalization of $f(4) \ge 45$:** Extend the pair-graph elimination of Section 7 down to $k = 11, 12$ so the remaining finite check can be certified directly inside Lean 4.

---

## References

1. K. Boyer, B. Brimkov, S. English, D. Ferrero, A. Keller, R. Kirsch, M. Phillips, and C. Reinhart, *The zero forcing polynomial of a graph*, [arXiv:1801.08910v1](https://arxiv.org/abs/1801.08910) (2018).
2. K. Boyer et al., *The zero forcing polynomial of a graph*, Discrete Applied Mathematics **256** (2019), 23–34, [doi:10.1016/j.dam.2018.11.033](https://doi.org/10.1016/j.dam.2018.11.033).
3. C. Newton and B. Brimkov, *Counterexamples to the unimodality of zero forcing polynomials*, [arXiv:2611.11352v1](https://arxiv.org/abs/2611.11352) (2026).
4. Graham, *A 73-vertex non-unimodal zero forcing polynomial*, [hexagonmath.org/pdf/2611.00868v1](https://hexagonmath.org/pdf/2611.00868v1) (2026).
5. Kishore, *Zero forcing polynomials of graphs with subcubic complements and small non-unimodal examples*, [arXiv:2612.21558v1](https://arxiv.org/abs/2612.21558) (2026); repository [Invictine/zero-forcing-g25](https://github.com/Invictine/zero-forcing-g25).
6. The Omega Institute (trureturing), *First log-concavity failure for a subcubic complement*, [trureturing.org/research/kishore-2026-subcubic-zero-forcing-minimum/](https://www.trureturing.org/research/kishore-2026-subcubic-zero-forcing-minimum/) (2026).
