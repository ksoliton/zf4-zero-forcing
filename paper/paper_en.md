# The Minimum Order of a Graph with a Non-Unimodal Zero Forcing Polynomial and Complement of Maximum Degree Four

**Author:** Yuuki (`ksoliton`)  
**Date:** December 22, 2026  
**Repository:** <https://github.com/ksoliton/zf4-zero-forcing>  
**LaTeX master:** [paper/paper_en.tex](paper_en.tex)

## Abstract

Let $G$ be a finite simple graph of order $n$ with complement $H = \overline{G}$, and let $c_j(G)$ denote the number of $j$-element initial white vertex sets whose complement is a zero forcing set of $G$. The zero forcing polynomial of $G$ is $Z_G(x) = \sum_{j=0}^{n} c_j(G) x^{n-j}$. Kishore (2026) showed that $Z_G(x)$ is unimodal whenever $\Delta(H) \le 3$, whereas Destopirow et al. (2026) constructed non-unimodal examples with $\Delta(H) = 4$ for all $n \ge 75$, leaving the minimum order open. Let $f(4)$ be the minimum order of a graph $G$ with $\Delta(\overline{G}) = 4$ whose zero forcing polynomial is non-unimodal, define the valley depth $d(G) = \min\{c_2(G) - c_3(G),\, c_4(G) - c_3(G)\}$, and let $M(n) = \max_{\Delta(H)=4} d(\overline{H})$.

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
with $M(n) = 0$ also holding for $5 \le n \le 7$. At order $n = 45$, there are exactly $112$ non-isomorphic counterexamples. Every minimal counterexample has a complement containing the same $11$-vertex bipartite non-incidence core $D$ built from the unique $6$-vertex tree with arm lengths $(1,1,3)$, together with a packing of cliques, complete bipartite graphs, and isolated vertices whose twin-pair loss is at most $15$. Rewriting the packing constraint in terms of the excess loss $\delta(F) = 3\ell(F) - |V(F)|$ reduces the count of all $112$ classes to a one-variable generating function evaluated by hand. Exactly one isomorphism class achieves valley depth $5$, namely $H_{45} = D \sqcup 11 P_3 \sqcup K_1$, whose complement $G_{45} = \overline{H_{45}}$ satisfies
$$
Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}.
$$

The construction of $G_{45}$, its exact zero forcing polynomial, and the upper bound $f(4) \le 45$ are formally verified in Lean 4.37.1 ([lean/ZF4/](../lean/ZF4/)) without external libraries. The lower bound $f(4) \ge 45$ is verified by two C++20/Python computational approaches sharing the structural reductions, and the order-$45$ classification and extremal values $M(n)$ ($8 \le n \le 51$) combine structural reductions, an opposite-side clique bound for bipartite components, and finite enumeration with separate canonical-labeling, degree-sequence, and graph-isomorphism checks.

## 1. Introduction

All graphs in this paper are finite and simple. For a graph $G = (V, E)$ of order $n = |V|$, write $H = \overline{G}$ for its complement. In the standard zero forcing process on $G$, vertices are initially colored blue or white; at each step, a blue vertex $u$ that has a unique white neighbor $v$ in $G$ forces $v$ to turn blue. An initial blue set $B \subseteq V$ is a *zero forcing set* if repeated forcing turns all vertices blue. Equivalently, calling $W = V \setminus B$ the initial *white set*, we say that $W$ *succeeds* in $G$ if $V \setminus W$ is a zero forcing set.

**Definition 1.1 (Zero forcing polynomial and unimodality).** For $0 \le j \le n$, let $c_j = c_j(G)$ be the number of successful $j$-element initial white sets of $G$, and let $z_k = z_k(G) = c_{n-k}(G)$ be the number of $k$-element zero forcing sets of $G$. The *zero forcing polynomial* of $G$ is
$$
Z_G(x) = \sum_{k=0}^{n} z_k x^k = \sum_{j=0}^{n} c_j x^{n-j}.
$$
A finite sequence $(a_0, a_1, \dots, a_n)$ of nonnegative integers is *unimodal* (allowing flat peaks) if there exists an index $r \in \{0, \dots, n\}$ such that $a_0 \le \dots \le a_r \ge \dots \ge a_n$, or equivalently if no triple $i < j < k$ satisfies $a_i > a_j < a_k$. Reversing a sequence preserves unimodality.

Boyer et al. [1, 2] introduced $Z_G(x)$ and asked whether it is unimodal for every graph $G$. Counterexamples were found by Newton and Brimkov [3] (orders $82$ and $81$, $\Delta(\overline{G}) = 23$), Graham [4] (order $73$, $\Delta(\overline{G}) = 33$), SCOPE [5] (order $18$, $\Delta(\overline{G}) = 7$), FlareZ123 [6] (order $17$, $\Delta(\overline{G}) = 7$), and Kishore [7] (orders $25$ and $17$, $\Delta(\overline{G}) = 10$ and $8$).

On the positive side, Kishore [7, Theorem 1] proved that $Z_G(x)$ is unimodal whenever $\Delta(\overline{G}) \le 3$ (while log-concavity can already fail at order $35$ for $\Delta(\overline{G}) \le 3$ [9]). Combining Kishore's theorem with the construction of Destopirow et al. [8], which gives non-unimodal examples with $\Delta(\overline{G}) = 4$ for every $n \ge 75$ using punctured and full Fano non-incidence graphs, shows that $\Delta(\overline{G}) = 4$ is the threshold complement maximum degree at which non-unimodality appears. Destopirow et al. left the minimum order open. Define the *valley depth* of $G$ by
$$
d(G) := \min\{c_2(G) - c_3(G),\, c_4(G) - c_3(G)\},
$$
and set
$$
f(4) := \min\bigl\{ |V(G)| : \Delta(\overline{G}) = 4 \text{ and } Z_G(x) \text{ is not unimodal} \bigr\}, \qquad
M(n) := \max_{\substack{|V(H)| = n \\ \Delta(H) = 4}} d(\overline{H}) \quad (n \ge 5).
$$
By Proposition 2.4 below, when $\Delta(H) = 4$, $Z_G(x)$ is non-unimodal if and only if $c_2 > c_3 < c_4$ (i.e., $d(G) > 0$), so $M(n) > 0$ characterizes the existence of a counterexample of order $n$. For a given integer threshold $\mu \ge 0$, we study graphs satisfying $d(G) > \mu$.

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

Sections 2–5 and the excess-loss enumeration in Section 8 are hand proofs. The computational routes share the reductions of Sections 2 and 4 and the $k \le 12$ profile set (verified by two separate generators). White-set counting, neighborhood shadows, and twin classes appear in [7]; $P_3$-packing, component reduction, and two-branch pair-graph incidence bounds appear in [9]; component-wise dominance DP appears in [6]. AI tools assisted with mathematical derivations, programming, and verification. This work has not undergone peer review; related literature is in [audit/literature.md](../audit/literature.md) and the full evidence chain in [VERIFICATION.md](../VERIFICATION.md).

| Claim | Primary proof | Supplementary check |
|---|---|---|
| $f(4) \le 45$ and $Z_{G_{45}}(x)$ | Explicit construction, hand proof, and Lean 4.37.1 ([Witness45.lean](../lean/ZF4/Witness45.lean)) | Forward forcing ([audit/check45.py](../audit/check45.py)) and backward forcing ([search/witness.py](../search/witness.py)) |
| $f(4) \ge 45$ | Component reduction, cycle-rank DP, and $k \le 13$ enumeration (Route 1) | Pair-graph realization without $k=13$ scan (Route 2, `reproduce.py --minimum`) |
| Uniqueness of core $D$ | $k \le 12$ profile enumeration and $36$ records ([search/eleven.cpp](../search/eleven.cpp)) | Canonical labeling ([audit/enumerate.cpp](../audit/enumerate.cpp), count 1) and explicit isomorphisms |
| Order-$14$ exclusion ($n = 45, \mu = 0$) | Frequency-based degree sieve ([audit/degree_audit.cpp](../audit/degree_audit.cpp)) and Lemma 5.2 | Sharded focused scan ([components/focus.cpp](../components/focus.cpp)) |
| $112$-class classification | Component structure, bijection proof, and $1$-variable excess generating function | Independent state expansion, component isomorphism, and direct forcing ([audit/classification45.py](../audit/classification45.py)) |
| $M(n)$ ($46 \le n \le 51$) | Cycle-rank DP and $k \in \{13, 14, 15\}$ sharded scans | Bipartite scan ([audit/bipartite.cpp](../audit/bipartite.cpp)), connected-$P$ search ([search/extension.cpp](../search/extension.cpp)), dominance DP |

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

*Proof.* Fix a forcing sequence for $W$ whose first $j - 2$ steps $u_1 \to w_1, \dots, u_{j-2} \to w_{j-2}$ leave a white pair $e = \{w_{j-1}, w_j\}$. After forcing $w_i$, $u_i$ has no remaining white neighbors and cannot force again, so $u_1, \dots, u_{j-2}$ are distinct. Each $u_i$ lies in $N_H(w_{j-1}) \cap N_H(w_j)$, yet $u_i w_i \in E(G)$ implies $u_i \notin N_H(w_i)$, so $u_i \notin \bigcap_{w \in W} N_H(w)$. Since $e$ succeeds, $|N_H(w_{j-1}) \cap N_H(w_j)| \le \Delta(H) - 1$. Because $\bigcap_{w \in W} N_H(w)$ and $\{u_1, \dots, u_{j-2}\}$ are disjoint subsets of $N_H(w_{j-1}) \cap N_H(w_j)$, the bound follows. $\square$

**Proposition 2.3 (Tail monotonicity).** *If $\Delta(H) \le 4$, then $c_5(G) \le c_4(G)$.*

*Proof.* For $n \le 9$, Lemma 2.1(iii) gives $5c_5 \le (n-4)c_4 \le 5c_4$. Assume $n \ge 8$. Let $\mathcal{T}$ be the family of distinct successful $4$-element open neighborhoods in $H$, $t_4 = |\mathcal{T}|$. By Lemma 2.2, each $T \in \mathcal{T}$ has a unique center $u_T$, so $c_5 \le (n - 5)t_4$. Let $\mathcal{S}$ be the set of all $3$-element subsets of members of $\mathcal{T}$. Each $S \in \mathcal{S}$ lies in at least $n - 4$ successful $4$-sets. Summing $12 \ge 6 a_W - 2\binom{a_W}{2}$ over successful $4$-sets $W$ yields
$$
12 c_4 \ge \sum_e \bigl(2(n - 4) d_e - d_e(d_e - 1)\bigr).
$$
Here $1 \le r_e \le 3$ and $(r_e, d_e) \in \{(1,2),(2,3),(2,4),(3,3),(3,4),(3,5),(3,6)\}$. At $n = 8$, $2(n-4)d_e - d_e(d_e-1) - 2(n-5)r_e$ evaluates to $8, 6, 8, 0, 2, 2, 0$, respectively, and is non-decreasing in $n$. Summing with $\sum_e r_e = 6 t_4$ yields $c_4 \ge (n - 5)t_4 \ge c_5$. $\square$

### 2.2 Twin classes and the valley criterion

Call $x, y \in V(H)$ *twins* if $N_H(x) \setminus \{y\} = N_H(y) \setminus \{x\}$ (including $x = y$).

**Proposition 2.4 (Valley criterion).** *Let $\Delta(H) \le 4$ and $G = \overline{H}$. (i) Twinship is an equivalence relation; $\{v\}$ succeeds iff $v$ is non-isolated in $G$, and $\{x,y\}$ succeeds iff $x, y$ are non-isolated in $G$ and not twins. (ii) $Z_G(x)$ is non-unimodal if and only if $c_2 > c_3 < c_4$ (i.e., $d(G) > 0$). (iii) If $n \le 7$, then $Z_G(x)$ is unimodal; in particular, $M(n) = 0$ for $5 \le n \le 7$.*

*Proof.* (i) Transitivity follows from identical external adjacencies and $xy \in E(H) \iff xz \in E(H) \iff yz \in E(H)$; a non-isolated pair admits a first step iff not twins. (ii) If $c_3 = 0$, $c_4 = c_5 = 0$ gives unimodality; if $c_3 > 0$, the $a = c_1$ non-isolated vertices form at least $3$ twin classes, giving $c_2 \ge 2a - 3 \ge a = c_1 \ge 1 = c_0$. Combined with $c_4 \ge c_5 \ge 0$, non-unimodality holds iff $c_2 > c_3 < c_4$. (iii) For $n \le 7$, $4c_4 \le (n-3)c_3 \le 4c_3$ gives $M(n) \le 0$; for $5 \le n \le 7$, $K_5 \sqcup (n-5)K_1$ attains $0$. $\square$

**Lemma 2.5 (Baseline pair-graph lower bound).** *Let $P$ be the simple graph on $V(H)$ whose edges are the successful pairs contained in at least one open neighborhood of $H$, and $p = |E(P)|$. Then $\Delta(P) \le 12$ and*
$$
c_3 \ge (n - 5)p - \sum_{v \in V(H)} \binom{\deg_P(v)}{2} \ge (n - 16)p.
$$

*Proof.* Each vertex has at most $4$ neighbors in $H$, each with at most $3$ other neighbors, so $\Delta(P) \le 12$. Fixing a center $u_e$ per $e \in E(P)$ generates at least $n - 5$ successful $3$-sets; summing $\mathbf{1}_{a>0} \ge a - \binom{a}{2}$ over all $3$-sets yields the bound. $\square$

## 3. A Construction on $45$ Vertices and Lean 4 Verification

Let $X = \{0, 5, 6, 7, 8, 9\}$ carry the $6$-vertex tree $T$ with edges $\{8,9\}, \{6,7\}, \{5,9\}, \{7,8\}, \{0,9\}$ (arms of lengths $1, 1, 3$ attached to vertex $9$). Index these edges by $Y = \{1, 2, 3, 4, 10\}$ and define the $11$-vertex bipartite non-incidence core $D$ by $xy \in E(D) \iff x \notin e_y$. Each $y \in Y$ has degree $4$ and each $x \in X$ has degree $5 - \deg_T(x) \le 4$. For $m \ge 0$, let $R_m$ consist of $\lfloor m/3 \rfloor$ disjoint copies of $P_3$ together with $K_1$ if $m \equiv 1 \pmod 3$ or $K_2$ if $m \equiv 2 \pmod 3$, and set $H^{(m)} = D \sqcup R_m$, $n = 11 + m$, $G^{(m)} = \overline{H^{(m)}}$.

**Theorem 3.1.** *For every $m \ge 0$ and $n = 11 + m$,*
$$
(c_0, c_1, c_2, c_3, c_4, c_5) = \left(1,\, n,\, \binom{n}{2} - \left\lfloor \frac{m+1}{3} \right\rfloor,\, 158 + 24m,\, 139 + 25m,\, 42 + 8m\right),
$$
*and $c_j = 0$ for $j \ge 6$.*

*Proof.* Any $W \subseteq X$ ($2 \le |W| \le 5$) is cut by a tree edge $y \in Y$; any $W \subseteq Y$ ($2 \le |W| \le 5$) forms a forest with a leaf $x \in X$; any cross-side pair $\{x,y\}$ is distinguished by some $x' \in N_D(y) \setminus \{x\}$. Thus all $55$ pairs in $D$ succeed. Center-multiplicity counts $z(W)$ on same-side subsets:

| Side | $\|W\|$ | $z=0$ | $z=1$ | $z=2$ | $z=3$ |
|---|---:|---:|---:|---:|---:|
| $X$ | 2 | 1 | 2 | 8 | 4 |
| $X$ | 3 | 5 | 10 | 5 | 0 |
| $X$ | 4 | 10 | 5 | 0 | 0 |
| $Y$ | 2 | 0 | 0 | 5 | 5 |
| $Y$ | 3 | 0 | 6 | 4 | 0 |
| $Y$ | 4 | 2 | 3 | 0 | 0 |

Summing gives $a_3 = 158$, $a_4 = 139$, $a_5 = 42$, and $b_2 = 24$, $b_3 = 25$, $b_4 = 8$. In $H^{(m)} = D \sqcup R_m$, there are $\lfloor (m+1)/3 \rfloor$ twin pairs and no vertex of $R_m$ can initiate a valid sequence from size $j \ge 3$, yielding $c_j = a_j + m b_{j-1}$. $\square$

**Remark 3.2 (Uniqueness among $6$-vertex trees).** Complete closed-form formulas for all six unlabeled $6$-vertex trees (and all $2{,}991$ covering $5$-edge multisets on $X$) are recorded in [components/TREE.md](../components/TREE.md); only the $(1,1,3)$ tree satisfies $b_3 > b_2$.

**Corollary 3.3.** At $m = 34$ ($n = 45$), $H_{45} = D \sqcup 11 P_3 \sqcup K_1$ gives $Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}$ with valley depth $5$, proving $f(4) \le 45$. For every $m \ge 34$, $c_4 - c_3 = m - 19 \ge 15 > 0$, while $c_2 - c_3$ starts at $5$ ($m = 34$) with step increment at least $m - 14 \ge 20$, so counterexamples exist for all $n \ge 45$. For $46 \le n \le 51$, $M(n) \ge n - 30$; for $8 \le n \le 44$, $K_5 \sqcup (n-5)K_1$ gives $M(n) \ge 0$.

### 3.1 Lean 4 verification

Theorem 1.4 is formalized in [lean/ZF4/](../lean/ZF4/) without external packages (~8 s compile time on Lean 4.37.1):
- [Basic.lean](../lean/ZF4/Basic.lean): defines `SimpleGraph`, `compl`, `maxDeg`, `ForceStep`, `CanForce`, `HasCard`, `zfPolyCoeff`, `Unimodal`, downward closure, $|W| > \Delta(H)+1 \implies \neg\mathrm{CanForce}$, and the twin criterion.
- [Core11.lean](../lean/ZF4/Core11.lean): constructs $D$ and computes $(a_3,a_4,a_5) = (158,139,42)$ and $(b_2,b_3,b_4) = (24,25,8)$ on `Fin 64` and `Fin 32`.
- [Witness45.lean](../lean/ZF4/Witness45.lean): constructs $H_{45}$, proves edge-for-edge agreement with [search/witness45.json](../search/witness45.json) (`H45_matches_witness45Edges`), and establishes `witness45_exact_poly` and `exists_non_unimodal_maxDeg4_45`.

## 4. Component Decomposition and Pair-Graph Bounds

Assume $8 \le n \le 51$ and $\Delta(H) \le 4$, so $G = \overline{H}$ has no isolated vertices. For a nontrivial connected component $C$ of $H$ of order $k \ge 2$, define $a_j(C)$, $b_j(C)$, pair graph $P_C$, triple family $Q_C$, $\tau_C = \binom{k}{2} - a_2(C)$, $p_C = |E(P_C)| = b_2(C)$, $q_C = |Q_C| = b_3(C)$, $A_C = a_3(C) + (n-k)p_C$, and $B_C = a_4(C) + (n-k)q_C$.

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
*with equality when $H \setminus C \cong R_{n-k}$. If $d(G) > \mu$ for a nonnegative integer threshold $\mu$, every positive-contribution component ($B_C > A_C$) satisfies*
$$
B_C > A_C \qquad\text{and}\qquad A_C + \left\lfloor \frac{n - k + 1}{3} \right\rfloor < \binom{n}{2} - \mu. \tag{2}
$$

*Proof.* For $j \ge 3$, the component of the first forcer contains at least $j - 1 \ge 2$ white vertices and is unique. In any other nontrivial component $F$ of order $s$, the even-walk reachability graph has at most $2$ components and thus at least $s - 2$ edges, giving $\tau_F + A_F \ge \tau_F + p_F \ge s - 2 \ge s/3$ for $s \ge 3$, $\tau_F = 1$ for $s = 2$, and $\binom{r}{2} \ge (r - 1)/3$. Summing and taking the ceiling yields (1) and (2). $\square$

**Lemma 4.3 (Characterization of $p_F = 0$).** *A nontrivial connected graph $F$ satisfies $p_F = 0$ if and only if $F$ is a complete graph or a complete bipartite graph.*

*Proof.* Sufficiency is immediate ($K_s$ is a single twin class; in $K_{a,b}$ each side is a twin class, with $K_{1,1} \cong K_2$). Conversely, if $p_F = 0$, pick $v \in V(F)$ with twin class $T$. Every $u \in N_F(v)$ satisfies $N_F(u) \subseteq T$. If $T$ contains an edge, then $T$ is a clique with no edges leaving $T$, so $F = T$ is complete (including $K_2$). If $T$ is independent (including $|T| = 1$), then with $S = N_F(v) \neq \emptyset$, twinship gives $N_F(t) = S$ for all $t \in T$ and $N_F(u) = T$ for all $u \in S$, so connectivity forces $F$ to be the complete bipartite graph between $T$ and $S$. $\square$

**Lemma 4.4 (Components of $P$).** *If $p_C > 0$, then $P_C$ has no isolated vertices and has either $1$ or $2$ connected components, with $2$ components iff $C$ is bipartite. In particular, $k \le p_C + 2$.*

*Proof.* An isolated vertex in $P_C$ forces $C$ to be complete or complete bipartite by the proof of Lemma 4.3, contradicting $p_C > 0$. Deleting twin edges preserves connectivity since twins share identical nonempty $P_C$-neighborhoods, so $P_C$ inherits the $1$ or $2$ even-walk components of $C$. $\square$

### 4.1 Stronger pair-graph inequalities

Fix a component $C$ with $p = |E(P_C)| > 0$, and write $P = P_C$, $Q = Q_C$, $p = |E(P)|$, $q = |Q|$. For $v \in V(C)$, set $d_v = \deg_P(v)$ and $h_v = |\{U \in Q : v \in U\}|$; let $W_P = \sum_v \binom{d_v}{2}$ and $t = \#\{\text{triangles in } P\}$. For each edge $e \in E(P)$, set $q_e = |\{U \in Q : e \subset U\}|$, $\lambda_e = |\bigcap_{v \in e} N_C(v)| \in \{1, 2, 3\}$, $b_e = |\{x \in V(H) \setminus e : e \cup \{x\} \text{ fails}\}|$, and $r_e = |\{x \in \bigcap_{v \in e} N_C(v) : e \cup \{x\} \text{ fails}\}|$ ($0 \le r_e \le \min(\lambda_e, b_e)$). Let $F = F_1 + F_2$ count failing $3$-subsets of $V(H)$ containing at least one edge of $P$, split into those inside some open neighborhood of $C$ ($F_1$) and those in none ($F_2$). Then $t \ge q$ and $\sum_e q_e = 3q$.

**Proposition 4.5 (Pair-graph inequalities).**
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

*Proof.*
- **(3):** Summing $3 \ge a$, $3 \ge 2a - \binom{a}{2}$, and $1 \ge a - \binom{a}{2}$ ($a \in \{0,1,2,3\}$) over the fixed-center expansion of Lemma 2.5 with $W_P \le 11p$ gives (3).
- **(4):** Three-term inclusion–exclusion over $P$-edges gives $A_C = (n - 2)p - W_P + t - F$. For $e \in E(P)$ with centers $u_1, \dots, u_{\lambda_e}$, every failing extension $x$ lies in every $N_C[u_i]$, so $b_e \le 3$. Counting positions in $\bigsqcup_{i=1}^{\lambda_e}(N_C(u_i) \setminus e)$ (size at most $2\lambda_e$), non-center failing extensions take $\lambda_e(b_e - r_e)$ positions and center failing extensions take $(\lambda_e - 1)r_e$ positions, leaving
$$
q_e \le 2\lambda_e - \lambda_e b_e + r_e, \qquad 0 \le r_e \le \min(\lambda_e, b_e).
$$

| $b_e$ | Upper bound on $q_e$ ($\lambda_e \le 3$) | $b_e / 2$ | Lower bound on $2 - q_e/3$ | Upper bound on $q_e$ ($\lambda_e = 1$) | $(b_e + 1) / 2$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 6 | 0 | 0 | 2 | $1/2 \le 4/3$ |
| 1 | 4 | $1/2$ | $2/3$ | 2 | $1 \le 4/3$ |
| 2 | 2 | 1 | $4/3$ | 1 | $3/2 \le 5/3$ |
| 3 | 0 | $3/2$ | 2 | 0 | $2 \le 2$ |

Splitting $b_e = b_e^{(1)} + b_e^{(2)}$, every set in $F_1$ contains at least two $P$-edges by transitivity of twinship ($2F_1 \le \sum_e b_e^{(1)}$), while every set $e \cup \{x\}$ in $F_2$ forces $\lambda_e = 1$ with $x$ equal to the unique center ($b_e^{(2)} \le \mathbf{1}_{\lambda_e = 1}$ and $F_2 \le \sum_e b_e^{(2)}$, so $2F_2 \le \sum_e (b_e^{(2)} + \mathbf{1}_{\lambda_e = 1})$). Adding both gives $F \le \sum_e \frac{b_e + \mathbf{1}_{\lambda_e = 1}}{2} \le \sum_e (2 - q_e/3) = 2p - q$, yielding (4).
- **(5):** For any $4$-subset $W \subseteq V(H)$ containing $a_W \in \{0,1,2,3,4\}$ members of $Q$, $\mathbf{1}_{a>0} \le a - \frac{1}{2}\binom{a}{2}$:

| $a$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| $\mathbf{1}_{a>0}$ | 0 | 1 | 1 | 1 | 1 |
| $a - \frac{1}{2}\binom{a}{2}$ | 0 | 1 | $3/2$ | $3/2$ | 1 |

Summing over all $4$-subsets gives $\sum_W a_W = (n - 3)q$ and $\sum_W \binom{a_W}{2} = \sum_e \binom{q_e}{2}$ (two distinct $Q$-triples share a $4$-set iff their intersection is a $P$-edge $e$ and their union is unique), proving (5).
- **(6):** $h_v \le \min\{\binom{d_v}{2}, 12\} \le 2d_v$ gives $3q = \sum_v h_v \le 4p$ (sharp on the Fano non-incidence graph [8], $p = 42, q = 56$). $\square$

When a branch of $P$ has $u$ triples from $Q$ and at most $m'$ edges capable of supporting $q_e > 0$, convexity gives $\sum \binom{q_e}{2} \ge L(3u, m') := m' \binom{\lfloor 3u/m' \rfloor}{2} + (3u \bmod m')\lfloor 3u/m' \rfloor$ ($L(0, m') = 0$).

## 5. Large Components ($k \ge 14$): Cycle-Rank Bounds, Refined Screening, and Analytic Exclusion

### 5.1 Triangle bound from cycle rank

For a graph $\Gamma$ with cycle rank $\nu = e - s + c = \binom{z}{2} + b$ ($z \ge 1$, $0 \le b < z$), define $K(\nu) = \binom{z}{3} + \binom{b}{2}$ and $T(\nu) = \nu + K(\nu)$.

**Lemma 5.1.** *Every simple graph $\Gamma$ (connected or disconnected) of cycle rank $\nu$ has at most $T(\nu)$ triangles.*

*Proof.* Induct on the number of non-isolated vertices. Deleting isolated vertices leaves $\nu$ and the triangle count unchanged; if none remain, $\nu = 0$ and $T(0) = 0$. Otherwise delete a minimum-degree vertex $v$ of degree $d \ge 1$, splitting its component $C_v$ into $h \ge 1$ pieces with $d_1, \dots, d_h \ge 1$ neighbors ($\sum d_j = d$). Then $\nu$ drops by $a := d - h \ge 0$, and with $x_j = d_j - 1 \ge 0$ ($\sum x_j = a$) at most $\sum \binom{d_j}{2} = \frac{1}{2}(\sum x_j^2 + a) \le \binom{a + 1}{2}$ triangles are destroyed. If $d = 1$, then $a = 0$ and $v$ lies in no triangle, so induction applies immediately. If $d \ge 2$, then $C_v$ has at least $d + 1$ vertices of degree at least $d$, so $\nu \ge \nu(C_v) \ge \frac{(d-2)(d+1)}{2} + 1 = \binom{d}{2}$; hence $d \le z$ ($z \ge 2$) and $a \le d - 1 \le z - 1$.
- If $a \le b$, $\nu - a = \binom{z}{2} + (b - a)$ is canonical and $K(\nu) - K(\nu - a) - \binom{a}{2} = \binom{b}{2} - \binom{b-a}{2} - \binom{a}{2} = a(b - a) \ge 0$.
- If $a > b$, setting $m = z - 1$ and $u = a - b > 0$ makes $\nu - a = \binom{m}{2} + (m - u)$ canonical, and $\binom{z}{3} - \binom{m}{3} = \binom{m}{2}$ gives $K(\nu) - K(\nu - a) - \binom{a}{2} = \binom{m}{2} - \binom{m-u}{2} + \binom{b}{2} - \binom{b+u}{2} = u(m - b - u) = (a - b)(z - 1 - a) \ge 0$.

Thus $T(\nu) - T(\nu - a) \ge a + \binom{a}{2} = \binom{a + 1}{2}$, completing the induction. $\square$

### 5.2 Threshold conventions, edge-support bounds, and branch DP

In this section, the threshold $\mu$ is chosen to exclude graphs whose valley depth exceeds the proposed maximum $M(n)$. In particular, we take $\mu = 5$ when $n = 45$. For the classification of all minimal counterexamples, Section 8 repeats the analysis at $n = 45$ with $\mu = 0$.

| Objective | Orders | Threshold $\mu$ | Program(s) |
|---|---|---:|---|
| Exclude counterexamples ($f(4) \ge 45$) | $14 \le n \le 44$ | 0 | [proof/branches.cpp](../proof/branches.cpp) |
| Prove extremal bound $M(45) \le 5$ | $n = 45$ | 5 | [proof/branches.cpp](../proof/branches.cpp) |
| Classify all minimal counterexamples | $n = 45$ | 0 | [search/minimal.cpp](../search/minimal.cpp), [audit/degree_audit.cpp](../audit/degree_audit.cpp) |
| Prove extremal bounds $M(n) \le n - 30$ | $46 \le n \le 51$ | $n - 30$ | `proof/branches.cpp --through-51` |

On each connected branch $B$ of $P$ ($s$ vertices, $m$ edges, $u$ triples from $Q$), every edge $xy \in E(B)$ satisfies $q_{xy} \le \min\{6, d_x - 1, d_y - 1\}$. Setting $S_j = \{v \in V(B) : d_v \ge j\}$ ($j = 2, \dots, 7$), $v_j = |S_j|$, and $h_j = \sum_{v \in S_j} d_v$, layer-cake summation yields $3u \le \sum_{j=2}^{7} |E(B[S_j])|$. Whenever $S_j \neq \emptyset$, contracting $S_j$ to a single vertex and deleting edges inside $S_j$ leaves a connected multigraph on $s - v_j + 1$ vertices with at least $s - v_j$ edges, giving $|E(B[S_j])| \le \min\{\binom{v_j}{2}, \lfloor h_j/2 \rfloor, m - s + v_j\}$ (see also [proof/bounds/README.md](../proof/bounds/README.md) and [search/extension.cpp](../search/extension.cpp)).

Running [proof/branches.cpp](../proof/branches.cpp) (`--through-51`, extremal threshold $\mu_{45} = 5$) over $6{,}032{,}641$ partitions and $173{,}914$ states yields ([build/branches.log](../build/branches.log)):

| Total order $n$ | 14–45 | 46 | 47 | 48 | 49 | 50 | 51 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Threshold $\mu$ | 0 ($n \le 44$) / 5 ($n = 45$) | 16 | 17 | 18 | 19 | 20 | 21 |
| Surviving $(k, p, q)$ states | 0 | 1 | 3 | 6 | 9 | 15 | 22 |

Every surviving state at $46 \le n \le 51$ satisfies
$$
k \in \{14, 15\},\quad 25 \le p \le 28,\quad \max(25, p - 1) \le q \le 30,\quad A_* \ge 1000. \tag{7}
$$

### 5.3 Opposite-side clique bound and analytic exclusion of the order-$14$ candidate

The independent frequency-based sieve [audit/degree_audit.cpp](../audit/degree_audit.cpp) (`--through 45`, $\mu = 0$, $7{,}296$ branch states, certificate [build/degree_audit_45.json](../build/degree_audit_45.json)) leaves $31$ deduplicated combinations across $13 \le k \le n \le 45$: exactly one with $k \ge 14$, namely $n = 45, k = 14, p = q = 25$ bipartite with $|X| = |Y| = 7$, $(p_X, q_X) = (19, 25)$, $(p_Y, q_Y) = (6, 0)$; the other $30$ have $k = 13$ ($17$ bipartite, $13$ single-branch connected $P$).

**Lemma 5.2 (Opposite-side clique bound).** *Let $C$ be a bipartite graph with $\Delta(C) \le 4$ and bipartition $X \cup Y$. Let $t$ be the number of distinct $4$-element open neighborhoods $N_C(y) \subseteq X$ among vertices $y \in Y$ of degree $4$. Then:*
*(i) $q_X \le 3t + |Y|$, whence $t \ge t_0 := \max\{0,\, \lceil (q_X - |Y|)/3 \rceil\}$;*
*(ii) if $|X| \le 7$, then $P_Y$ contains $K_t$, so $p_Y \ge \binom{t}{2} \ge \binom{t_0}{2}$;*
*(iii) if $|X| = 8$, then $p_Y \ge \binom{t}{2} - \lfloor t/2 \rfloor \ge \binom{t_0}{2} - \lfloor t_0/2 \rfloor$.*

*Proof.* (i) The $t$ distinct $4$-element neighborhoods contribute at most $4t$ triples (duplicates add none), and the at most $|Y| - t$ vertices of degree $\le 3$ in $Y$ contribute at most $1$ each, so $q_X \le 4t + (|Y| - t) = 3t + |Y|$. (ii) Choosing one representative in $Y$ per distinct $4$-element neighborhood yields $R \subseteq Y$ of size $t$; distinct $u, v \in R$ are nonadjacent non-twins in $C$, and $|X| \le 7$ forces $|N_C(u) \cap N_C(v)| \ge 4 + 4 - |X| \ge 1$, so $R$ induces $K_t$ in $P_Y$ and $p_Y \ge \binom{t}{2} \ge \binom{t_0}{2}$. (iii) When $|X| = 8$, disjoint $4$-subsets are complements in $X$, forming a matching of size at most $\lfloor t/2 \rfloor$, and $t \mapsto \binom{t}{2} - \lfloor t/2 \rfloor$ is non-decreasing. $\square$

**Corollary 5.3 (Analytic exclusion of the order-$14$ candidate).** *When $|X| = |Y| = 7$ and $\Delta(C) \le 4$, the values $(p_X, q_X) = (19, 25)$ and $(p_Y, q_Y) = (6, 0)$ cannot occur simultaneously. Hence at $n = 45$ ($\mu = 0$), no component of order $k \ge 14$ satisfies (2).*

*Proof.* Lemma 5.2(i)–(ii) gives $t_0 = \lceil (25 - 7)/3 \rceil = 6$ and $p_Y \ge \binom{6}{2} = 15 > 6$, a contradiction. $\square$

## 6. Finite Component Enumeration and Proof of the Main Theorem

Using BFS discovery-order labeling, maximal root degree signatures, and sibling-prefix symmetry breaking ([components/catalog.cpp](../components/catalog.cpp)), we enumerate connected graphs $C$ with $\Delta(C) \le 4$:

1. **$2 \le k \le 12$:** Enumeration yields $748{,}584$ distinct profiles, matching the independent canonical-labeling generator [audit/enumerate.cpp](../audit/enumerate.cpp) ($7{,}643{,}971$ unlabeled connected graphs) on every order:

| $k$ | Generated records | Unlabeled connected graphs | Profiles | $\min_{8\le n\le 44,\, B_C>A_C} (A_C - \binom{n}{2})$ |
|---:|---:|---:|---:|---:|
| 2–7 | 895 | 461 | 417 | no $B_C > A_C$ |
| 8 | 5,508 | 1,929 | 1,604 | 67 |
| 9 | 47,127 | 12,207 | 8,520 | 45 |
| 10 | 467,082 | 89,402 | 42,596 | 59 |
| 11 | 5,164,310 | 739,335 | 167,958 | 4 |
| 12 | 62,824,516 | 6,800,637 | 527,489 | 115 |

Evaluating [proof/small.py](../proof/small.py) over all $748{,}584$ profiles shows $A_C \ge \binom{n}{2} + 4$ for all $8 \le n \le 44$. Defining
$$
U_C(n) := \min\left\{\binom{n}{2} - \tau_C - A_C - \left\lfloor \frac{n - k + 1}{3} \right\rfloor,\; B_C - A_C\right\},
$$
the extrema for $45 \le n \le 51$ are:

| $n$ | 45 | 46 | 47 | 48 | 49 | 50 | 51 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\min_{B_C > A_C} A_C$ | 974 | 998 | 1,022 | 1,046 | 1,070 | 1,094 | 1,118 |
| $\max_{B_C > A_C} U_C(n)$ | 5 | 16 | 17 | 18 | 19 | 20 | 21 |

2. **$k = 13$:** Concavity of $A_C(n) - \binom{n}{2}$ and $3a_3(C) \ge 8p_C$ force $p_C \le 31$. An $8$-shard scan ([build/scan13.log](../build/scan13.log)) inspects all $828{,}694{,}757$ records ($32{,}958{,}042$ with $p_C \le 31$, $12{,}472{,}280$ passing endpoint checks) and finds $0$ qualifying graphs for $13 \le n \le 51$. Shard invariance across $1, 2, 3, 4, 5, 7, 8$ shards was verified directly at $k = 11$ and $k = 12$.
3. **$k \in \{14, 15\}$ narrow window (7):** [components/focus.cpp](../components/focus.cpp) visits $4{,}669{,}955$ ($k=14$) and $35{,}093{,}942$ ($k=15$) terminal graphs with $0$ qualifying graphs (serving as a computational cross-check of Corollary 5.3 for $n = 45$ classification, while remaining part of the $46 \le n \le 51$ proof).

*Proof of Theorem 1.2.* Any graph exceeding the extremal threshold $\mu_n$ has at least one positive-contribution component satisfying (2). Sections 5 and 6 rule out all $k \ge 13$. For $k \le 12$, $n \le 44$ gives $A_C > \binom{n}{2}$, contradiction. For $45 \le n \le 51$, every positive-contribution component has $A_C \ge 974$ and $2 \cdot 974 > \binom{51}{2}$, so the positive-contribution component $C$ is unique; hence valley depth $\le U_C(n) \le \mu_n$, contradiction. $\square$

## 7. Independent Minimality Route and Cross-Checks

- **Route 2 for $f(4) = 45$ (`python reproduce.py --minimum`, no cycle-rank DP and no $k = 13$ scan; see [proof/bounds/README.md](../proof/bounds/README.md)):** [proof/bounds/degree.cpp](../proof/bounds/degree.cpp) leaves $1{,}923$ candidate sequences for $13 \le k \le n \le 44$ (matching [audit/degrees.cpp](../audit/degrees.cpp)); [proof/shadow.cpp](../proof/shadow.cpp) produces $39{,}088$ pair-graph records (canonicalized by [audit/realize.cpp](../audit/realize.cpp) and [audit/check_P.cpp](../audit/check_P.cpp) to $7{,}215$ classes at $k=13$ and $112$ at $k=14$); [proof/inspect.py](../proof/inspect.py) and [proof/bounds/extra.py](../proof/bounds/extra.py) eliminate all records.
- **Pair-graph check at $n \le 45, \mu = 0$ (`python reproduce.py --degree-audit`):** Among the $31$ deduplicated survivors of [audit/degree_audit.cpp](../audit/degree_audit.cpp), Lemma 5.2 excludes the sole $k = 14$ candidate and all $17$ bipartite $k = 13$ candidates analytically; for the remaining $13$ single-branch $k = 13$ combinations, [audit/k13_connected.cpp](../audit/k13_connected.cpp) checks $234{,}467$ degree sequences, realizes all $645$ feasible sequences into $57{,}059$ connected pair graphs ($129$ passing vertex-capacity checks), and rules out every graph via $B_C \le Y + (n - |S|)q$.
- **Cross-checks at $46 \le n \le 51$ and small-component DP:** [audit/bipartite.cpp](../audit/bipartite.cpp) ([audit/bipartite.md](../audit/bipartite.md)), [search/extension.cpp](../search/extension.cpp), and [components/frontier.py](../components/frontier.py).

## 8. Classification of Minimal Counterexamples at $n = 45$

*Proof of Theorem 1.3.*
1. **Unique core $D$:** At $n = 45, \mu = 0$, Corollary 5.3 (and `focus14`) rules out $k \ge 14$, and Sections 6–7 rule out $k = 13$. Among $2 \le k \le 12$, only profile $(11, 4, 0, 158, 139, 24, 25)$ survives. A unique profile does not by itself imply a unique isomorphism class: [search/eleven.cpp](../search/eleven.cpp) extracts all $36$ generated records ([build/cores11.txt](../build/cores11.txt)), [search/classify.py](../search/classify.py) and [audit/classification45.py](../audit/classification45.py) verify explicit bijections from every record to $D$, and the canonical-labeling table `audit/classes11.txt` records count $1$. Thus every $45$-vertex counterexample contains $D$ ($A_D = 974$, $B_D = 989$, $\tau_D = 0$).
2. **Exterior components:** The remaining $34$ vertices have total budget at most $990 - 974 - 1 = 15$. Suppose that another nontrivial component $F$ satisfies $p_F > 0$. By (3),
$$
A_F \ge (45 - 16)p_F = 29p_F \ge 29 > 15,
$$
contradicting the remaining budget of at most $15$. Hence every other nontrivial component satisfies $p_F = 0$. By Lemma 4.3 and $\Delta(F) \le 4$, these are precisely the $13$ components $\mathcal{I}$ below ($K_{1,1} \cong K_2$ counted once; $r$ isolated vertices collectively incur loss $\binom{r}{2}$):

| Component $F$ | Vertices | Edges | $\Delta(F)$ | Loss $\ell(F)$ | Excess $\delta(F) = 3\ell(F) - \lvert V(F) \rvert$ | $c_3, c_4, c_5$ contrib. |
|---|---:|---:|---:|---:|---:|---:|
| $K_{1,2} \cong P_3$ | 3 | 2 | 2 | 1 | 0 | 0 |
| $K_2$ | 2 | 1 | 1 | 1 | 1 | 0 |
| $K_{2,2} \cong C_4$ | 4 | 4 | 2 | 2 | 2 | 0 |
| $K_{1,3}$ | 4 | 3 | 3 | 3 | 5 | 0 |
| $K_3$ | 3 | 3 | 2 | 3 | 6 | 0 |
| $K_{2,3}$ | 5 | 6 | 3 | 4 | 7 | 0 |
| $K_{3,3}$ | 6 | 9 | 3 | 6 | 12 | 0 |
| $K_{1,4}$ | 5 | 4 | 4 | 6 | 13 | 0 |
| $K_4$ | 4 | 6 | 3 | 6 | 14 | 0 |
| $K_{2,4}$ | 6 | 8 | 4 | 7 | 15 | 0 |
| $K_{3,4}$ | 7 | 12 | 4 | 9 | 20 | 0 |
| $K_5$ | 5 | 10 | 4 | 10 | 25 | 0 |
| $K_{4,4}$ | 8 | 16 | 4 | 12 | 28 | 0 |

3. **Bijection and bivariate generating function:** Since $D$, $K_1$, and the $13$ graphs in $\mathcal{I}$ are pairwise non-isomorphic, a finite graph is uniquely determined up to isomorphism by its multiset of connected components, and complementation preserves isomorphism, valid tuples $((m_i)_{i \in \mathcal{I}}, r)$ with $\sum |V(F_i)| m_i + r = 34$ and $L \le 15$ are in bijection with isomorphism classes of $45$-vertex counterexamples (each having coefficients $(1, 45, 990 - L, 974, 989, 314)$ and valley depth $16 - L$), counted by
$$
[x^{34} y^L] \left(\sum_{r=0}^{34} x^r y^{\binom{r}{2}}\right) \prod_{i \in \mathcal{I}} \bigl(1 - x^{|V(F_i)|} y^{\ell(F_i)}\bigr)^{-1}.
$$
4. **Hand count via excess loss:** Putting $E = 3L - 34 = \delta(rK_1) + \sum m_F \delta(F) \le 11$ with $E \equiv 2 \pmod 3$ and $\delta(rK_1) = 3\binom{r}{2} - r$ gives $\delta(rK_1) = 0, -1, 1, 6$ for $r = 0, 1, 2, 3$ and $\delta(rK_1) \ge 14 > 11$ for $r \ge 4$. Hence $E \ge -1$ ($L \ge 11$), with equality iff $r = 1$ and all nontrivial exterior components are $P_3$, directly proving uniqueness of $H_{45} = D \sqcup 11 P_3 \sqcup K_1$. The last six types ($\delta \ge 13$) cannot occur; for the remaining six positive-excess types (excesses $1, 2, 5, 6, 7, 12$), $|V(F)| \le 2\delta(F)$ and $r - 2\delta(rK_1) \le 3$ force $V_{\mathrm{non}\text{-}P_3} \le 2E + 3 \le 25 < 34$ with $3 \mid (34 - V_{\mathrm{non}\text{-}P_3})$, uniquely fixing $m_{P_3} \ge 3$. Thus for $E \in \{-1, 2, 5, 8, 11\}$,
$$
N(E) = [t^E]\, \frac{t^{-1} + 1 + t + t^6}{(1-t)(1-t^2)(1-t^5)(1-t^6)(1-t^7)(1-t^{12})} = b_{E+1} + b_E + b_{E-1} + b_{E-6},
$$
where $(b_0, \dots, b_{12}) = (1, 1, 2, 2, 3, 4, 6, 8, 10, 12, 15, 18, 24)$. Evaluating gives $N(-1) = 1$, $N(2) = 5$, $N(5) = 13$, $N(8) = 32$, $N(11) = 61$, totaling $112$ classes (certificates in [build/minimal45.json](../build/minimal45.json), indexed in [search/CLASSES.md](../search/CLASSES.md), and independently checked by [audit/classification45.py](../audit/classification45.py)). $\square$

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
