# The Minimum Order of a Graph with a Non-Unimodal Zero Forcing Polynomial and Complement of Maximum Degree Four

**Author:** Yuuki (`ksoliton`)  
**Date:** December 22, 2026  
**Repository:** <https://github.com/ksoliton/zf4-zero-forcing>  
**LaTeX master:** [paper/paper_en.tex](paper_en.tex)

## Abstract

Let $G$ be a finite simple graph of order $n$ with complement $H = \overline{G}$, and let $c_j(G)$ denote the number of $j$-element initial white vertex sets whose complement is a zero forcing set of $G$. The zero forcing polynomial of $G$ is $Z_G(x) = \sum_{j=0}^{n} c_j(G) x^{n-j}$. Kishore (2026) showed that $Z_G(x)$ is unimodal whenever $\Delta(H) \le 3$, whereas Destopirow et al. (2026) constructed non-unimodal examples with $\Delta(H) = 4$ for all $n \ge 75$, leaving the minimum order open. Let $f(4)$ be the minimum order of a graph $G$ with $\Delta(\overline{G}) = 4$ whose zero forcing polynomial is non-unimodal, and let $M(n) = \max_{\Delta(H)=4} \min\{c_2 - c_3,\, c_4 - c_3\}$.

We prove that
$$
f(4) = 45, \qquad
M(n) =
\begin{cases}
0, & 8 \le n \le 44,\\
5, & n = 45,\\
n - 30, & 46 \le n \le 51,
\end{cases}
$$
with $M(n) = 0$ also holding for $5 \le n \le 7$. At order $n = 45$, there are exactly $112$ non-isomorphic counterexamples. Every minimal counterexample has a complement containing the same $11$-vertex bipartite non-incidence core $D$ built from the unique $6$-vertex tree with arm lengths $(1,1,3)$, together with a packing of cliques, complete bipartite graphs, and isolated vertices whose twin-pair loss is at most $15$. Exactly one isomorphism class achieves valley depth $5$, namely $H_{45} = D \sqcup 11 P_3 \sqcup K_1$, whose complement $G_{45} = \overline{H_{45}}$ satisfies
$$
Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}.
$$

The construction of $G_{45}$, its exact zero forcing polynomial, and the upper bound $f(4) \le 45$ are formally verified in Lean 4.37.1 ([lean/ZF4/](../lean/ZF4/)) without external libraries. The lower bound $f(4) \ge 45$, the values of $M(n)$ for $8 \le n \le 51$, and the $112$-class classification follow from structural reductions and two independent C++20/Python computations.

## 1. Introduction

All graphs in this paper are finite and simple. For a graph $G = (V, E)$ of order $n = |V|$, write $H = \overline{G}$ for its complement. In the standard zero forcing process on $G$, vertices are initially colored blue or white; at each step, a blue vertex $u$ that has a unique white neighbor $v$ in $G$ forces $v$ to turn blue. An initial blue set $B \subseteq V$ is a *zero forcing set* if repeated forcing turns all vertices blue. Equivalently, calling $W = V \setminus B$ the initial *white set*, we say that $W$ *succeeds* in $G$ if $V \setminus W$ is a zero forcing set.

**Definition 1.1 (Zero forcing polynomial and unimodality).** For $0 \le j \le n$, let $c_j = c_j(G)$ be the number of successful $j$-element initial white sets of $G$, and let $z_k = z_k(G) = c_{n-k}(G)$ be the number of $k$-element zero forcing sets of $G$. The *zero forcing polynomial* of $G$ is
$$
Z_G(x) = \sum_{k=0}^{n} z_k x^k = \sum_{j=0}^{n} c_j x^{n-j}.
$$
A finite sequence $(a_0, a_1, \dots, a_n)$ of nonnegative integers is *unimodal* (allowing flat peaks) if there exists an index $r \in \{0, \dots, n\}$ such that $a_0 \le \dots \le a_r \ge \dots \ge a_n$, or equivalently if no triple $i < j < k$ satisfies $a_i > a_j < a_k$. Reversing a sequence preserves unimodality.

Boyer et al. [1, 2] introduced $Z_G(x)$ and asked whether it is unimodal for every graph $G$. Counterexamples were found by Newton and Brimkov [3] (orders $82$ and $81$, $\Delta(\overline{G}) = 23$), Graham [4] (order $73$, $\Delta(\overline{G}) = 33$), SCOPE [5] (order $18$, $\Delta(\overline{G}) = 7$), FlareZ123 [6] (order $17$, $\Delta(\overline{G}) = 7$), and Kishore [7] (orders $25$ and $17$, $\Delta(\overline{G}) = 10$ and $8$).

On the positive side, Kishore [7, Theorem 1] proved that $Z_G(x)$ is unimodal whenever $\Delta(\overline{G}) \le 3$ (while log-concavity can already fail at order $35$ for $\Delta(\overline{G}) \le 3$ [9]). Combining Kishore's theorem with the construction of Destopirow et al. [8], which gives non-unimodal examples with $\Delta(\overline{G}) = 4$ for every $n \ge 75$ using punctured and full Fano non-incidence graphs, shows that $\Delta(\overline{G}) = 4$ is the threshold complement maximum degree at which non-unimodality appears. Destopirow et al. left the minimum order open. This leads to
$$
f(4) := \min\bigl\{ |V(G)| : \Delta(\overline{G}) = 4 \text{ and } Z_G(x) \text{ is not unimodal} \bigr\},
$$
and, for each integer $n \ge 5$ (with $G = \overline{H}$),
$$
M(n) := \max_{\substack{|V(H)| = n \\ \Delta(H) = 4}} \min\{c_2(G) - c_3(G),\, c_4(G) - c_3(G)\}.
$$
By Proposition 2.4 below, when $\Delta(H) = 4$, $Z_G(x)$ is non-unimodal if and only if $c_2 > c_3 < c_4$, so $M(n) > 0$ characterizes the existence of a counterexample of order $n$.

### 1.1 Main results

**Theorem 1.2 (Minimum order and maximum valley depth).**
*We have $f(4) = 45$, and for $8 \le n \le 51$,*
$$
M(n) =
\begin{cases}
0, & 8 \le n \le 44,\\
5, & n = 45,\\
n - 30, & 46 \le n \le 51.
\end{cases}
$$
*Moreover, $M(n) = 0$ for $5 \le n \le 7$. Thus $Z_G(x)$ is unimodal for every graph $G$ of order $n \le 44$ with $\Delta(\overline{G}) = 4$, and non-unimodal examples exist at every order $n \ge 45$.*

**Theorem 1.3 (Classification of minimal counterexamples).**
*At order $n = 45$, there are exactly $112$ isomorphism classes of graphs $G$ with $\Delta(\overline{G}) = 4$ and non-unimodal $Z_G(x)$. A $45$-vertex graph $H = \overline{G}$ with $\Delta(H) = 4$ yields a counterexample if and only if*
$$
H \cong D \sqcup r K_1 \sqcup \bigsqcup_{i \in \mathcal{I}} m_i F_i,
$$
*where $D$ is the $11$-vertex bipartite core of Section 3, $\mathcal{I}$ consists of the $13$ connected graphs $K_s$ ($2 \le s \le 5$) and $K_{a,b}$ ($1 \le a \le b \le 4$, $(a,b) \neq (1,1)$), the packing order satisfies $r + \sum_{i \in \mathcal{I}} m_i |V(F_i)| = 34$, and the twin-pair loss $L = \binom{r}{2} + \sum_{i \in \mathcal{I}} m_i \ell(F_i)$ satisfies $L \le 15$ (in fact $11 \le L \le 15$), where $\ell(K_s) = \binom{s}{2}$ and $\ell(K_{a,b}) = \binom{a}{2} + \binom{b}{2}$. Every such graph has coefficient vector $(1, 45, 990 - L, 974, 989, 314)$ and valley depth $16 - L$. For valley depths $1, 2, 3, 4, 5$, the numbers of isomorphism classes are $61, 32, 13, 5, 1$, respectively. The unique graph attaining valley depth $5$ is $H_{45} = D \sqcup 11 P_3 \sqcup K_1$.*

**Theorem 1.4 (Formal verification of the upper bound).**
*The construction of $H_{45} = D \sqcup 11 P_3 \sqcup K_1$, its edge-for-edge agreement with the $42$-edge list [search/witness45.json](../search/witness45.json), the identity $\Delta(H_{45}) = 4$, the polynomial $Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}$, and the non-unimodality of $Z_{G_{45}}(x)$ (hence $f(4) \le 45$) are verified in Lean 4.37.1 ([lean/ZF4/](../lean/ZF4/)) without external libraries, using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.*

### 1.2 Verification scope and methodological attribution

Sections 2–5 contain self-contained hand proofs; the finite case checks use two independent computational routes for $f(4) \ge 45$ and separate checks for $k \le 12$ and $46 \le n \le 51$. Several underlying ideas build on prior public work: white-set counting, neighborhood shadows, and twin classes appear in [7]; $P_3$-packing, component reduction, and two-branch pair-graph incidence bounds appear in [9]; and component-wise dominance dynamic programming appears in [6]. AI tools assisted with mathematical derivations, programming, and verification. This work has not undergone peer review; related literature and search boundaries are documented in [audit/literature.md](../audit/literature.md).

| Result | Verification method | Entry point |
|---|---|---|
| $f(4) \le 45$ and $Z_{G_{45}}(x)$ | Lean 4.37.1 formal proof, hand proof, and Python enumeration | [lean/ZF4/Witness45.lean](../lean/ZF4/Witness45.lean) |
| Structural reductions | Hand proofs | Sections 2–5 |
| $f(4) \ge 45$ (Route 1) | Cycle-rank DP and $k \le 13$ enumeration in C++20/Python | [reproduce.py](../reproduce.py) |
| $f(4) \ge 45$ (Route 2) | Pair-graph realization without $k=13$ scan | `python reproduce.py --minimum` |
| $M(n)$ ($46 \le n \le 51$) and $112$ classes | C++20/Python enumeration, bipartite and connected-$P$ cross-checks | `python reproduce.py --cross` |

## 2. Structural Reductions for $\Delta(H) \le 4$

Throughout this section, let $G$ be a graph of order $n$ and $H = \overline{G}$ with $\Delta(H) \le 4$. A blue vertex $u \notin W$ forces $v \in W$ in $G$ if and only if $uv \notin E(H)$ and $W \setminus \{v\} \subseteq N_H(u)$.

**Lemma 2.1 (Monotonicity and layer inequality).**
*(i) If $W$ succeeds in $G$ and $W' \subseteq W$, then $W'$ succeeds in $G$. (ii) If $\Delta(H) \le 4$, then $c_j(G) = 0$ for all $j \ge 6$. (iii) For every $0 \le j < n$, $(j+1)c_{j+1} \le (n-j)c_j$.*

*Proof.* (i) Pre-color $W \setminus W'$ blue and replay a forcing sequence for $W$, skipping steps whose targets are already blue. (ii) In the first step $u \to v$, $|W| - 1 = |W \setminus \{v\}| \le \deg_H(u) \le 4$. (iii) Double counting inclusion pairs between successful $j$-sets and $(j+1)$-sets gives $(j+1)c_{j+1} \le (n-j)c_j$. $\square$

### 2.1 Center multiplicity and $c_5 \le c_4$

For $W \subseteq V(H)$, a vertex $u \in \bigcap_{w \in W} N_H(w)$ is a *center* of $W$ in $H$.

**Lemma 2.2 (Center multiplicity bound).** *If $W \subseteq V(H)$ succeeds in $G = \overline{H}$ and $|W| = j \ge 2$, then*
$$
\left|\bigcap_{w \in W} N_H(w)\right| \le \Delta(H) - j + 1.
$$
*In particular, when $\Delta(H) \le 4$, every successful $4$-element open neighborhood has a unique center in $H$.*

*Proof.* Fix a forcing sequence for $W$ whose first $j - 2$ steps $u_1 \to w_1, \dots, u_{j-2} \to w_{j-2}$ leave a white pair $e = \{w_{j-1}, w_j\}$. After forcing $w_i$, $u_i$ has no remaining white neighbors and cannot force again, so $u_1, \dots, u_{j-2}$ are distinct. Each $u_i$ lies in $N_H(w_{j-1}) \cap N_H(w_j)$, yet $u_i w_i \in E(G)$ implies $u_i \notin N_H(w_i)$, so $u_i \notin \bigcap_{w \in W} N_H(w)$. Since $e$ succeeds, $|N_H(w_{j-1}) \cap N_H(w_j)| \le \Delta(H) - 1$ (if equality held with $\Delta(H)$, then $N_H(w_{j-1}) = N_H(w_j)$ and $w_{j-1}w_j \notin E(H)$, making $e$ unforceable). Because $\bigcap_{w \in W} N_H(w)$ and $\{u_1, \dots, u_{j-2}\}$ are disjoint subsets of $N_H(w_{j-1}) \cap N_H(w_j)$, the bound follows. $\square$

**Proposition 2.3 (Tail monotonicity).** *If $\Delta(H) \le 4$, then $c_5(G) \le c_4(G)$.*

*Proof.* For $n \le 9$, Lemma 2.1(iii) gives $5c_5 \le (n-4)c_4 \le 5c_4$. Assume $n \ge 8$. Let $\mathcal{T}$ be the family of distinct successful $4$-element open neighborhoods in $H$, $t_4 = |\mathcal{T}|$. By Lemma 2.2, each $T \in \mathcal{T}$ has a unique center $u_T$. Every successful $5$-set has a first step leaving some $T \in \mathcal{T}$ with target outside $T \cup \{u_T\}$, so $c_5 \le (n - 5)t_4$.

Let $\mathcal{S}$ be the set of all $3$-element subsets of members of $\mathcal{T}$. Fixing $T \supset S$ with center $u_T$, adjoining any $x \notin T \cup \{u_T\}$ yields $n - 5$ successful $4$-sets, plus $T$ itself, giving at least $n - 4$ successful $4$-sets per $S \in \mathcal{S}$. For each successful $4$-set $W$ containing $a_W \in \{0,1,2,3,4\}$ members of $\mathcal{S}$, $1 \ge a_W/2 - \binom{a_W}{2}/6$. Letting $d_e, r_e$ count the members of $\mathcal{S}, \mathcal{T}$ containing an unordered pair $e$, summing $12 \ge 6 a_W - 2\binom{a_W}{2}$ over $W$ gives
$$
12 c_4 \ge \sum_e \bigl(2(n - 4) d_e - d_e(d_e - 1)\bigr).
$$
Here $d_e > 0$ implies $r_e \ge 1$; then $e$ succeeds, so $1 \le r_e \le 3$. Deleting $e$ from the $r_e$ sets in $\mathcal{T}$ produces $r_e$ distinct edges with $d_e$ non-isolated vertices, leaving $(r_e, d_e) \in \{(1,2),(2,3),(2,4),(3,3),(3,4),(3,5),(3,6)\}$. At $n = 8$, $2(n-4)d_e - d_e(d_e-1) - 2(n-5)r_e$ evaluates to $8, 6, 8, 0, 2, 2, 0$ respectively, and is non-decreasing in $n$ since $d_e \ge r_e$. Summing with $\sum_e r_e = 6 t_4$ yields $c_4 \ge (n - 5)t_4 \ge c_5$. $\square$

### 2.2 Twin classes and the valley criterion

Call $x, y \in V(H)$ *twins* if $N_H(x) \setminus \{y\} = N_H(y) \setminus \{x\}$ (including $x = y$).

**Proposition 2.4 (Valley criterion).** *Let $\Delta(H) \le 4$ and $G = \overline{H}$. (i) Twinship is an equivalence relation; $\{v\}$ succeeds iff $v$ is non-isolated in $G$, and $\{x,y\}$ succeeds iff $x, y$ are non-isolated in $G$ and not twins. (ii) $Z_G(x)$ is non-unimodal if and only if $c_2 > c_3 < c_4$. (iii) If $n \le 7$, then $Z_G(x)$ is unimodal; in particular, $M(n) = 0$ for $5 \le n \le 7$.*

*Proof.* (i) If $x, y, z$ are distinct with $x \sim y$ and $y \sim z$, external adjacencies agree pairwise and $xy \in E(H) \iff xz \in E(H) \iff yz \in E(H)$, giving transitivity. A non-isolated pair $\{x,y\}$ admits a first step iff some $u \notin \{x,y\}$ distinguishes $x$ and $y$. (ii) If $c_3 = 0$, then $c_4 = c_5 = 0$, giving unimodality whether $c_1 = 0$ or $c_1 \ge 1$. If $c_3 > 0$, the $a = c_1$ non-isolated vertices of $G$ form at least $3$ twin classes, so $c_2 \ge 2a - 3 \ge a = c_1 \ge 1 = c_0$. Combined with $c_4 \ge c_5 \ge 0$, non-unimodality holds iff $c_2 > c_3 < c_4$. (iii) For $n \le 7$, $4c_4 \le (n-3)c_3 \le 4c_3$ gives $c_4 \le c_3$ and $M(n) \le 0$; for $5 \le n \le 7$, $K_5 \sqcup (n-5)K_1$ attains $0$. $\square$

**Lemma 2.5 (Baseline pair-graph lower bound).** *Let $P$ be the simple graph on $V(H)$ whose edges are the successful pairs contained in at least one open neighborhood of $H$, and $p = |E(P)|$. Then $\Delta(P) \le 12$ and*
$$
c_3 \ge (n - 5)p - \sum_{v \in V(H)} \binom{\deg_P(v)}{2} \ge (n - 16)p.
$$

*Proof.* Each vertex has at most $4$ neighbors in $H$, each with at most $3$ other neighbors, so $\Delta(P) \le 12$. Fixing a center $u_e$ per $e \in E(P)$ generates at least $n - 5$ successful $3$-sets $e \cup \{x\}$ ($x \notin N_H[u_e]$). Overlapping $3$-sets arise from pairs of incident $P$-edges; summing $\mathbf{1}_{a>0} \ge a - \binom{a}{2}$ over all $3$-sets gives the bound. $\square$

## 3. A Construction on $45$ Vertices and Lean 4 Verification

Let $X = \{0, 5, 6, 7, 8, 9\}$ carry the $6$-vertex tree $T$ with edges $\{8,9\}, \{6,7\}, \{5,9\}, \{7,8\}, \{0,9\}$ (arms of lengths $1, 1, 3$ attached to vertex $9$). Index these edges by $Y = \{1, 2, 3, 4, 10\}$ and define the $11$-vertex bipartite non-incidence core $D$ by $xy \in E(D) \iff x \notin e_y$. Each $y \in Y$ has degree $4$ and each $x \in X$ has degree $5 - \deg_T(x) \le 4$. For $m \ge 0$, let $R_m$ consist of $\lfloor m/3 \rfloor$ disjoint copies of $P_3$ together with $K_1$ if $m \equiv 1 \pmod 3$ or $K_2$ if $m \equiv 2 \pmod 3$, and set $H^{(m)} = D \sqcup R_m$, $n = 11 + m$, $G^{(m)} = \overline{H^{(m)}}$.

**Theorem 3.1.** *For every $m \ge 0$ and $n = 11 + m$,*
$$
(c_0, c_1, c_2, c_3, c_4, c_5) = \left(1,\, n,\, \binom{n}{2} - \left\lfloor \frac{m+1}{3} \right\rfloor,\, 158 + 24m,\, 139 + 25m,\, 42 + 8m\right),
$$
*and $c_j = 0$ for $j \ge 6$.*

*Proof.* Any $W \subseteq X$ ($2 \le |W| \le 5$) is cut by a tree edge $y \in Y$, which forces its endpoint in $W$; any $W \subseteq Y$ ($2 \le |W| \le 5$) forms a forest with a leaf $x \in X$ incident to a unique $y \in W$, so $x$ forces $y$; any cross-side pair $\{x,y\}$ is distinguished by some $x' \in N_D(y) \setminus \{x\}$. Thus all $55$ pairs in $D$ reduce to a singleton. For same-side sets, the center count $z(W)$ equals the number of tree edges induced on $X \setminus W$ (for $W \subseteq X$) or vertices of $X$ uncovered by $W$ (for $W \subseteq Y$):

| Side | $\|W\|$ | $z=0$ | $z=1$ | $z=2$ | $z=3$ |
|---|---:|---:|---:|---:|---:|
| $X$ | 2 | 1 | 2 | 8 | 4 |
| $X$ | 3 | 5 | 10 | 5 | 0 |
| $X$ | 4 | 10 | 5 | 0 | 0 |
| $Y$ | 2 | 0 | 0 | 5 | 5 |
| $Y$ | 3 | 0 | 6 | 4 | 0 |
| $Y$ | 4 | 2 | 3 | 0 | 0 |

Cross-side sets of size $j \ge 3$ succeed iff they consist of a $(j-1)$-set on one side plus an opposite-side vertex $w$ such that the $(j-1)$-set has a center distinct from $w$. Summing yields $a_3 = 158$, $a_4 = 139$, $a_5 = 42$, and neighborhood-contained counts $b_2 = 24$, $b_3 = 25$, $b_4 = 8$.

In $H^{(m)} = D \sqcup R_m$, the twin pairs are the $\lfloor (m+1)/3 \rfloor$ leaf pairs of $P_3$ and the $K_2$ pair (if present), giving $c_2$. No vertex of $R_m$ can initiate a valid sequence from size $j \ge 3$ because every degree-$2$ vertex of $R_m$ has an unforceable twin leaf pair as its open neighborhood. Hence every successful $j$-set ($3 \le j \le 5$) has either $0$ exterior vertices (counted by $a_j$) or $1$ exterior vertex plus a $(j-1)$-set counted by $b_{j-1}$ (giving $m b_{j-1}$ sets). $\square$

**Corollary 3.3.** At $m = 34$ ($n = 45$), $H_{45} = D \sqcup 11 P_3 \sqcup K_1$ gives $Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}$ with valley depth $5$, proving $f(4) \le 45$. For every $m \ge 34$, $c_4 - c_3 = m - 19 \ge 15 > 0$, while $c_2 - c_3$ starts at $5$ ($m = 34$) with step increment at least $m - 14 \ge 20$, so counterexamples exist for all $n \ge 45$. For $46 \le n \le 51$, $c_2 - c_3 \ge 17 > n - 30 = c_4 - c_3$, giving $M(n) \ge n - 30$; for $8 \le n \le 44$, $K_5 \sqcup (n-5)K_1$ gives $M(n) \ge 0$. Complete formulas for all $6$-vertex trees are recorded in [components/TREE.md](../components/TREE.md).

### 3.1 Lean 4 verification

Theorem 1.4 is formalized in [lean/ZF4/](../lean/ZF4/) without external packages (~8 s compile time on Lean 4.37.1):
- [Basic.lean](../lean/ZF4/Basic.lean): defines `SimpleGraph`, `compl`, `maxDeg`, `ForceStep`, `CanForce`, `HasCard`, `zfPolyCoeff`, `Unimodal`, downward closure, $|W| > \Delta(H)+1 \implies \neg\mathrm{CanForce}$, and the twin pair criterion.
- [Core11.lean](../lean/ZF4/Core11.lean): constructs $D$, characterizes `CoreReducible` and `CoreInNbhd`, and computes $(a_3,a_4,a_5) = (158,139,42)$ and $(b_2,b_3,b_4) = (24,25,8)$ on `Fin 64` and `Fin 32`.
- [Witness45.lean](../lean/ZF4/Witness45.lean): constructs $H_{45}$, proves edge-for-edge agreement with the $42$ edges of [search/witness45.json](../search/witness45.json) (`H45_matches_witness45Edges`), proves the exterior-splitting characterization of `CanForce G45`, and establishes `witness45_exact_poly` and `exists_non_unimodal_maxDeg4_45`.

## 4. Component Decomposition and Pair-Graph Bounds

Assume $8 \le n \le 51$ and $\Delta(H) \le 4$, so $G = \overline{H}$ has no isolated vertices. For a nontrivial connected component $C$ of $H$ of order $k$, define $a_j(C)$, $b_j(C)$, $\tau_C = \binom{k}{2} - a_2(C)$, $p_C = b_2(C)$, $q_C = b_3(C)$, $A_C = a_3(C) + (n-k)p_C$, and $B_C = a_4(C) + (n-k)q_C$.

**Proposition 4.1 (Component decomposition) and Proposition 4.2 (Optimal exterior packing).**
*If $H$ has $r$ isolated vertices and nontrivial components $C_1, \dots, C_t$, then*
$$
c_2 = \binom{n}{2} - \binom{r}{2} - \sum_i \tau_{C_i},\qquad
c_3 = \sum_i A_{C_i},\qquad
c_4 = \sum_i B_{C_i},\qquad
c_5 = \sum_i \bigl(a_5(C_i) + (n - |V(C_i)|)b_4(C_i)\bigr).
$$
*For every nontrivial component $C$ of order $k$,*
$$
c_2 - c_3 \le \binom{n}{2} - \tau_C - A_C - \left\lfloor \frac{n - k + 1}{3} \right\rfloor, \tag{1}
$$
*with equality when $H \setminus C \cong R_{n-k}$. If the valley depth exceeds $\mu_n \ge 0$, every positive-contribution component ($B_C > A_C$) satisfies*
$$
B_C > A_C \qquad\text{and}\qquad A_C + \left\lfloor \frac{n - k + 1}{3} \right\rfloor < \binom{n}{2} - \mu_n. \tag{2}
$$

*Proof.* For $j \ge 3$, the component of the first forcer contains at least $j - 1 \ge 2$ white vertices and is unique. In any other nontrivial component $F$ of order $s$, the even-walk reachability graph has at most $2$ components and thus at least $s - 2$ edges, each either a twin pair or in $P_F$; hence $\tau_F + A_F \ge \tau_F + p_F \ge s - 2 \ge s/3$ for $s \ge 3$, $\tau_F = 1$ for $s = 2$, and $\binom{r}{2} \ge (r - 1)/3$. Summing and taking the ceiling yields (1) and (2). $\square$

**Lemma 4.3 (Components of $P$).** *If $p_C > 0$, then $P_C$ has no isolated vertices and has either $1$ or $2$ connected components, with $2$ components iff $C$ is bipartite. In particular, $k \le p_C + 2$.*

*Proof.* An isolated vertex $v$ of $P_C$ forces all neighbors of its $C$-neighbors to lie in its twin class $T$, implying $C$ is a clique or complete bipartite graph, contradicting $p_C > 0$. Deleting twin edges from the common-neighbor graph preserves connectivity since twins share identical nonempty $P_C$-neighborhoods; thus $P_C$ inherits the $1$ or $2$ even-walk components of $C$. $\square$

Fix a component $C$ with $p = |E(P_C)| > 0$, and write $P = P_C$, $Q = Q_C$, $d_v = \deg_P(v)$, $W_P = \sum_v \binom{d_v}{2}$, $t = \#\{\text{triangles in } P\}$, and $q_e = |\{U \in Q : e \subset U\}|$.

**Proposition 4.4 (Pair-graph inequalities).**
$$
3A_C \ge \alpha(n) p, \qquad \alpha(n) := \max\{n - 5,\, 2n - 21,\, 3n - 48\}, \tag{3}
$$
$$
A_C \ge (n - 4)p - W_P + t + q \ge (n - 4)p - W_P + 2q, \tag{4}
$$
$$
B_C \le (n - 3)q - \frac{1}{2} \sum_{e \in E(P)} \binom{q_e}{2}, \tag{5}
$$
$$
3q \le 4p. \tag{6}
$$

*Proof.* (3) follows from the weights $a/3$, $(2a - \binom{a}{2})/3$, $a - \binom{a}{2} \le 1$ ($0 \le a \le 3$) and $W_P \le 11p$. For (4), $A_C = (n - 2)p - W_P + t - F$ where $F$ counts failing $3$-sets containing a $P$-edge. For $e \in E(P)$ with $\lambda_e \in \{1,2,3\}$ centers and $b_e \le 3$ failing extensions ($s_e \le \min(\lambda_e, b_e)$ of which are centers), counting open-neighborhood positions gives $q_e \le 2\lambda_e - \lambda_e b_e + s_e$, so $q_e \le 6, 4, 2, 0$ (and $2, 2, 1, 0$ for $\lambda_e = 1$) at $b_e = 0, 1, 2, 3$. Splitting $F = F_1 + F_2$ into sets inside an open neighborhood (at least $2$ edges of $P$, by transitivity of twinship) and those in no open neighborhood (at most once per $\lambda_e = 1$ edge, with third vertex equal to the unique center) gives $2F_1 + 2F_2 \le \sum_e (b_e + \mathbf{1}_{\lambda_e = 1})$, hence $F \le \sum_e (2 - q_e/3) = 2p - q$, yielding (4). For (5), summing $\mathbf{1}_{a_W > 0} \le a_W - \frac{1}{2}\binom{a_W}{2}$ over all $4$-subsets $W \subseteq V(H)$ gives $\sum_W a_W = (n-3)q$ and $\sum_W \binom{a_W}{2} = \sum_e \binom{q_e}{2}$. For (6), each vertex lies in $h_v \le \min\{\binom{d_v}{2}, 12\} \le 2 d_v$ members of $Q$, so $3q = \sum_v h_v \le 4p$ (sharp on the Fano non-incidence graph [8], $p = 42, q = 56$). $\square$

When a branch of $P$ has $u$ triples from $Q$ and at most $m'$ edges capable of supporting $q_e > 0$, convexity gives $\sum \binom{q_e}{2} \ge L(3u, m') := m' \binom{\lfloor 3u/m' \rfloor}{2} + (3u \bmod m')\lfloor 3u/m' \rfloor$ ($L(0, m') = 0$).

## 5. Exclusion of Large Components ($k \ge 14$) via Cycle Rank

For a graph with cycle rank $\nu = e - s + c = \binom{z}{2} + b$ ($z \ge 1$, $0 \le b < z$), define $K(\nu) = \binom{z}{3} + \binom{b}{2}$ and $T(\nu) = \nu + K(\nu)$.

**Lemma 5.1.** *Every simple graph of cycle rank $\nu$ has at most $T(\nu)$ triangles.*

*Proof.* Induct on non-isolated vertices. Deleting a minimum-degree vertex $v$ of degree $d \ge 1$ that splits its component into $h$ pieces lowers $\nu$ by $a = d - h$ and destroys at most $\binom{a+1}{2}$ triangles. For $d \ge 2$, the component of $v$ has cycle rank at least $\binom{d}{2}$, so $a \le d - 1 \le z - 1$. Expanding gives $K(\nu) - K(\nu-a) - \binom{a}{2} = a(b - a)$ if $a \le b$ and $(a - b)(z - 1 - a)$ if $a > b$, both nonnegative; hence $T(\nu) - T(\nu - a) \ge \binom{a+1}{2}$. $\square$

For each branch $(s, e)$ of $P$, [proof/branches.cpp](../proof/branches.cpp) enumerates all non-increasing partitions of $2e$ with $1 \le d_i \le \min(12, s - 1)$ passing the Erdős–Gallai prefix checks. With $\ell$ leaves, vertex $i$ ($d_i \ge 2$) has at least $l_i = \max(0, d_i + 1 - s + \ell)$ leaf neighbors, forcing $h_i \le U_i := \min(\binom{d_i}{2}, 12 - 3\lceil l_i/3\rceil)$ and $0 \le u \le \min(T(e - s + 1), \lfloor \sum_i U_i / 3 \rfloor)$. Recording the branch maxima $W_s = \sum_i \binom{d_i}{2}$ and $J_s = 2 W_s - L(3u, e - \ell)$, combining $1$- and $2$-branch decompositions $(x, e, q_1), (y, p-e, q-q_1)$ ($4x \ge k - 1$, $0 \le q_1 \le 4y$, $0 \le q - q_1 \le 4x$), and testing
$$
A_* = \max\left\{\left\lceil \frac{\alpha(n) p}{3} \right\rceil,\; (n - 4)p + 2q - \widehat{W}_P\right\},\qquad
2(B_C - A_C) \le 2\bigl((n - 5)q - (n - 4)p\bigr) + \widehat{J}
$$
over all $6{,}032{,}641$ partitions and $173{,}914$ combined states yields ([build/branches.log](../build/branches.log)):

| Total order $n$ | 14–45 | 46 | 47 | 48 | 49 | 50 | 51 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Surviving $(k, p, q)$ states | 0 | 1 | 3 | 6 | 9 | 15 | 22 |

Every surviving state at $46 \le n \le 51$ satisfies
$$
k \in \{14, 15\},\quad 25 \le p \le 28,\quad \max(25, p - 1) \le q \le 30,\quad A_* \ge 1000. \tag{7}
$$

## 6. Finite Component Enumeration and Proof of the Main Theorem

Using BFS discovery-order labeling, maximal root degree signatures, and sibling-prefix symmetry breaking ([components/catalog.cpp](../components/catalog.cpp)), we enumerate connected graphs $C$ with $\Delta(C) \le 4$:

1. **$2 \le k \le 12$:** Enumeration yields $748{,}584$ distinct profiles, matching the independent canonical-labeling generator [audit/enumerate.cpp](../audit/enumerate.cpp) on every order:

| $k$ | Generated records | Unlabeled connected graphs | Profiles | $\min_{8\le n\le 44,\, B_C>A_C} (A_C - \binom{n}{2})$ |
|---:|---:|---:|---:|---:|
| 2–7 | 895 | 461 | 417 | no $B_C > A_C$ |
| 8 | 5,508 | 1,929 | 1,604 | 67 |
| 9 | 47,127 | 12,207 | 8,520 | 45 |
| 10 | 467,082 | 89,402 | 42,596 | 59 |
| 11 | 5,164,310 | 739,335 | 167,958 | 4 |
| 12 | 62,824,516 | 6,800,637 | 527,489 | 115 |

Evaluating [proof/small.py](../proof/small.py) over all $748{,}584$ profiles shows $A_C > \binom{n}{2}$ for all $8 \le n \le 44$, and for $45 \le n \le 51$:

| $n$ | 45 | 46 | 47 | 48 | 49 | 50 | 51 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\min_{B_C > A_C} A_C$ | 974 | 998 | 1,022 | 1,046 | 1,070 | 1,094 | 1,118 |
| $\max_{B_C > A_C} U_C(n)$ | 5 | 16 | 17 | 18 | 19 | 20 | 21 |

2. **$k = 13$:** Concavity of $A_C(n) - \binom{n}{2}$, $3a_3(C) \ge 8p_C$ from (3) at $n = 13$, and $3A_C(51) = 3a_3(C) + 3 \cdot 38 p_C \ge 122 p_C$ force $p_C \le 31$. An $8$-shard scan ([build/scan13.log](../build/scan13.log)) inspects all $828{,}694{,}757$ records ($32{,}958{,}042$ with $p_C \le 31$, $12{,}472{,}280$ passing endpoint checks) and finds $0$ qualifying graphs for $13 \le n \le 51$.
3. **$k \in \{14, 15\}$ narrow window (7):** [components/focus.cpp](../components/focus.cpp) prunes via $\sum \binom{d'_v}{3} < 25$ and a certified lower bound on $p_C$ exceeding $28$ (validated at $k = 12$: $1{,}248$ hits, $50$ profiles matching the unpruned catalog). Across $4{,}669{,}955$ ($k=14$) and $35{,}093{,}942$ ($k=15$) terminal graphs, $0$ graphs qualify.

*Proof of Theorem 1.2.* Any graph exceeding $\mu_n$ has at least one positive-contribution component satisfying (2). Sections 5 and 6 rule out all $k \ge 13$. For $k \le 12$, $n \le 44$ gives $A_C > \binom{n}{2}$, contradiction. For $45 \le n \le 51$, every positive-contribution component has $A_C \ge 974$, and $2 \cdot 974 > \binom{51}{2}$, so the positive-contribution component $C$ is unique; hence valley depth $\le U_C(n) \le \mu_n$, contradiction. $\square$

## 7. Independent Minimality Route and Cross-Checks

**Route 2 for $f(4) = 45$ (`python reproduce.py --minimum`, no cycle-rank DP and no $k = 13$ scan; see [proof/bounds/README.md](../proof/bounds/README.md)).**
1. [proof/bounds/degree.cpp](../proof/bounds/degree.cpp) filters degree sequences of $P$ for $13 \le k \le n \le 44$, leaving $1{,}923$ sequences ($1{,}429$ at $k=13$, $468$ at $k=14$, $26$ at $k=15$, $0$ for $k \ge 16$), matching [audit/degrees.cpp](../audit/degrees.cpp).
2. [proof/shadow.cpp](../proof/shadow.cpp) realizes all pair graphs $P$ matching those sequences, producing $39{,}088$ records ([proof/fastP.txt](../proof/fastP.txt)), confirmed by [audit/realize.cpp](../audit/realize.cpp) and [audit/check_P.cpp](../audit/check_P.cpp) to canonicalize to the same $7{,}215$ ($k=13$) and $112$ ($k=14$) isomorphism classes ($0$ at $k=15$).
3. [proof/inspect.py](../proof/inspect.py) and [proof/bounds/extra.py](../proof/bounds/extra.py) eliminate all $39{,}088$ records using triangle-support bounds $B_C \le Y + (n - |S|)q$, bipartite opposite-side $K_4$-capacity bounds, and single-center deductions, proving $A_C \ge \min(\binom{n}{2}, B_C)$ for all $8 \le n \le 44$.

Window (7) at $46 \le n \le 51$ is also checked by bipartite biadjacency enumeration ([audit/bipartite.cpp](../audit/bipartite.cpp), [audit/bipartite.md](../audit/bipartite.md)) and connected non-bipartite pair-graph realization ([search/extension.cpp](../search/extension.cpp)), while [components/frontier.py](../components/frontier.py) verifies the multi-component dominance DP over all components of order at most $12$.

## 8. Classification of Minimal Counterexamples at $n = 45$

Setting $\mu_{45} = 0$ in (2), [search/minimal.cpp](../search/minimal.cpp) leaves only $(k, p, q) = (14, 25, 25)$ for $k \ge 14$ (ruled out by `focus14`), and $k = 13$ is already ruled out. Among $2 \le k \le 12$, only profile $(11, 4, 0, 158, 139, 24, 25)$ satisfies $B_C > A_C$ and $\tau_C + A_C + \lfloor(46 - k)/3\rfloor < 990$. Replaying $k = 11$ ([search/eleven.cpp](../search/eleven.cpp)) extracts all $36$ records ([build/cores11.txt](../build/cores11.txt)), and [search/classify.py](../search/classify.py) exhibits an explicit isomorphism from each to $D$ (matching count $1$ in `audit/classes11.txt`).

Since $D$ contributes $A_D = 974$, the remaining $34$ vertices have total budget $L \le 990 - 974 - 1 = 15$. Any other component with $p_F > 0$ would contribute $A_F \ge (45 - 16)p_F = 29 > 15$ by Lemma 2.5. Thus every nontrivial packing component has $p_F = 0$, i.e., belongs to the $13$-element family $\mathcal{I} = \{K_s : 2 \le s \le 5\} \cup \{K_{a,b} : 1 \le a \le b \le 4,\, (a,b) \neq (1,1)\}$, contributing $0$ to $c_3, c_4, c_5$ and twin-pair loss $\ell(K_s) = \binom{s}{2}$ or $\ell(K_{a,b}) = \binom{a}{2} + \binom{b}{2}$. Hence the isomorphism-class count at loss $L$ ($11 \le L \le 15$, valley depth $16 - L$) is
$$
[x^{34} y^L] \left(\sum_{r=0}^{34} x^r y^{\binom{r}{2}}\right) \prod_{i \in \mathcal{I}} \bigl(1 - x^{|V(F_i)|} y^{\ell(F_i)}\bigr)^{-1},
$$
yielding $(61, 32, 13, 5, 1)$ classes across valley depths $1, 2, 3, 4, 5$, totaling $112$ classes (edge lists and checks in [build/minimal45.json](../build/minimal45.json), indexed in [search/CLASSES.md](../search/CLASSES.md)), with unique depth-$5$ extremizer $H_{45} = D \sqcup 11 P_3 \sqcup K_1$. $\square$

## 9. Open Problems

1. **Unconstrained minimum order:** Non-unimodal zero forcing polynomials of order $17$ are known with $\Delta(\overline{G}) = 7$ [6] and $\Delta(\overline{G}) = 8$ [7], but the global minimum order without a complement-degree bound remains open.
2. **Higher complement degrees $f(d)$ ($d \ge 5$):** Determine $f(d)$ for $d \ge 5$ and the asymptotic behavior of $M(n)$ for $n \ge 52$.
3. **Full formalization of $f(4) \ge 45$:** Extend the pair-graph elimination of Section 7 down to $k = 11, 12$ so the remaining finite check can be certified in Lean 4.

## References

1. K. Boyer, B. Brimkov, S. English, D. Ferrero, A. Keller, R. Kirsch, M. Phillips, and C. Reinhart, *The zero forcing polynomial of a graph*, [arXiv:1801.08910v1](https://arxiv.org/abs/1801.08910) (2018).
2. K. Boyer, B. Brimkov, S. English, D. Ferrero, A. Keller, R. Kirsch, M. Phillips, and C. Reinhart, *The zero forcing polynomial of a graph*, Discrete Applied Mathematics **258** (2019), 35–48, [doi:10.1016/j.dam.2018.11.033](https://doi.org/10.1016/j.dam.2018.11.033).
3. T. Newton and B. Brimkov, *Zero forcing is not unimodal*, [arXiv:2611.11352v1](https://arxiv.org/abs/2611.11352) (2026).
4. P. Graham, *A graph whose zero-forcing polynomial is not unimodal*, [hexagon:2611.00868v1](https://hexagonmath.org/pdf/2611.00868v1) (2026).
5. SCOPE, *An eighteen-vertex zero-forcing non-unimodality witness*, GitHub repository `SCOPE-Science/SCOPE2026` ([November 22, 2026](https://github.com/SCOPE-Science/SCOPE2026/blob/main/2026/11/22/an-eighteen-vertex-zero-forcing-nonunimodality-witness-and-a-per--8c1a5515407e/RESULT.md)).
6. FlareZ123, *Zero-forcing non-unimodal minimum experiments*, GitHub repository `FlareZ123/sniper`, commit [`f2d61f6b90baf011c5a8b243ce0df8a73f6ecd31`](https://github.com/FlareZ123/sniper/commit/f2d61f6b90baf011c5a8b243ce0df8a73f6ecd31) (December 1, 2026).
7. A. Kishore, *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*, [arXiv:2612.21558v1](https://arxiv.org/abs/2612.21558) (2026); repository [Invictine/zero-forcing-g25](https://github.com/Invictine/zero-forcing-g25).
8. Destopirow et al., *Non-unimodal zero forcing polynomials with complement maximum degree four*, GitHub repository `Destopirow/open-math-notes`, commit [`8679ca23947045220d2eb2d853343385f20fcd60`](https://github.com/Destopirow/open-math-notes/commit/8679ca23947045220d2eb2d853343385f20fcd60) (December 16, 2026).
9. The Omega Institute (trureturing), *First log-concavity failure for a subcubic complement*, [trureturing.org](https://www.trureturing.org/research/kishore-2026-subcubic-zero-forcing-minimum/) (updated December 16, 2026).
