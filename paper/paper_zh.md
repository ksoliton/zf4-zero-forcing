# 补图最大度为 4 的非单峰零强制多项式的最小阶

**作者：** Yuuki（`ksoliton`）  
**日期：** 2026 年 12 月 22 日  
**代码与形式化证明仓库：** <https://github.com/ksoliton/zf4-zero-forcing>

> **验证边界与声明：** 本文中的 $45$ 阶见证构造、精确零强制多项式及上界 $f(4) \le 45$ 已在 **Lean 4.37.1 内核**中完成独立形式化证明（见 [lean/ZF4/](../lean/ZF4/)，零第三方库、零 `sorry`、禁用 `native_decide`）。下界 $f(4) \ge 45$（从而 $f(4)=45$）、$8 \le n \le 51$ 的逐阶最大谷深 $M(n)$ 及 $112$ 个最小反例的完整分类，由手工组合归约与两条独立、可一键复现的 C++20/Python 有限穷举路线共同给出。本研究在 AI 辅助推导与交叉审计下完成，尚未经同行评议，不作超出 [audit/literature.md](../audit/literature.md) 查新范围的学术优先权声明。

---

## 摘要

设 $G$ 为 $n$ 阶有限简单图，$H = \overline{G}$ 为其补图，记 $c_j(G)$ 为使得补集构成 $G$ 的标准零强制集的 $j$ 元初始白点集个数。$G$ 的零强制多项式为 $Z_G(x) = \sum_{j=0}^{n} c_j(G) x^{n-j}$。Kishore（2026）证明了当 $\Delta(H) \le 3$ 时 $Z_G(x)$ 必然单峰，而 $\Delta(H) = 4$ 时开始出现非单峰图。记 $f(4)$ 为满足 $\Delta(\overline{G}) = 4$ 且 $Z_G(x)$ 不单峰的最小顶点数，定义最大谷深 $M(n) = \max_{\Delta(H)=4} \min\{c_2 - c_3,\, c_4 - c_3\}$。

本文给出计算机辅助证明：
$$
f(4) = 45, \qquad
M(n) =
\begin{cases}
0, & 8 \le n \le 44,\\
5, & n = 45,\\
n - 30, & 46 \le n \le 51.
\end{cases}
$$
此外，本文完整分类了 $n = 45$ 处的全部最小反例：$45$ 阶反例恰有 **$112$ 个非同构图类**，其补图全部包含同一个 $11$ 阶二部非入射核心 $D$（由臂长为 $(1,1,3)$ 的唯一 $6$ 阶树构造），其余 $34$ 个顶点由若干团、完全二部图和孤立点填充且总孪生点对损失不超过 $15$。有且仅有一个同构类达到最大谷深 $5$，即 $H_{45} = D \sqcup 11 P_3 \sqcup K_1$，其补图 $G_{45} = \overline{H_{45}}$ 满足
$$
Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}.
$$

---

## 1. 引言与主要定理

本文所讨论的图均为有限简单图。对 $n$ 阶图 $G = (V, E)$，记补图 $H = \overline{G}$。在 $G$ 上的标准**零强制（zero forcing）**过程中，顶点初始染为蓝色或白色；每步中，若蓝点 $u$ 在 $G$ 中恰有*唯一*一个白邻点 $v$，则将 $v$ 染为蓝色。若重复施力可使全图变蓝，则称初始蓝点集 $B \subseteq V$ 为零强制集，等价地称初始白点集 $W = V \setminus B$ **成功**。

**定义 1.1（零强制多项式与单峰性）。** 对 $0 \le j \le n$，记 $c_j = c_j(G)$ 为成功的 $j$ 元初始白点集个数，记 $z_k = z_k(G) = c_{n-k}(G)$ 为 $k$ 元初始蓝点零强制集个数。零强制多项式为
$$
Z_G(x) = \sum_{k=0}^{n} z_k x^k = \sum_{j=0}^{n} c_j x^{n-j}.
$$
非负整数序列 $(a_0, \dots, a_n)$ 称为**单峰**的（允许平峰），若存在 $m$ 使 $a_0 \le \dots \le a_m \ge \dots \ge a_n$；等价地，不存在 $i < j < k$ 满足 $a_i > a_j < a_k$。逆序不改变单峰性。

Boyer 等 [1, 2] 系统研究了 $Z_G(x)$ 并提出单峰性问题。此后多项构造反证了该猜想：Newton 与 Brimkov [3]（$82$ 点与 $81$ 点，$\Delta(\overline{G})=23$）、Graham [4]（$73$ 点，$\Delta(\overline{G})=33$）、Kishore [5]（$25$ 点与 $17$ 点，$\Delta(\overline{G})=10$ 与 $8$）。同时，Kishore [5, 定理 1] 证明了 $\Delta(\overline{G}) \le 3$ 时 $Z_G(x)$ 必单峰（而该类图上的对数凹性最小反例阶数为 $35$ [6]）。因此 $\Delta(\overline{G}) = 4$ 是单峰性失效的精确临界补图最大度。定义
$$
f(4) := \min\bigl\{ |V(G)| : \Delta(\overline{G}) = 4 \text{ 且 } Z_G(x) \text{ 不单峰} \bigr\},\qquad
M(n) := \max_{\Delta(H)=4} \min\{c_2(G) - c_3(G),\, c_4(G) - c_3(G)\}.
$$

**定理 1.2（最小阶与逐阶最大谷深）。**
*$f(4) = 45$，且对 $8 \le n \le 51$ 有*
$$
M(n) =
\begin{cases}
0, & 8 \le n \le 44,\\
5, & n = 45,\\
n - 30, & 46 \le n \le 51.
\end{cases}
$$
*因而 $n \le 44$ 时所有满足 $\Delta(\overline{G}) = 4$ 的图均单峰，$n \ge 45$ 每一阶皆存在反例。*

**定理 1.3（$45$ 阶最小反例完整分类）。**
*$n = 45$ 处恰有 $112$ 个非同构反例。$45$ 阶补图 $H$（$\Delta(H)=4$）产生反例当且仅当*
$$
H \cong D \sqcup r K_1 \sqcup \bigsqcup_{i \in \mathcal{I}} m_i F_i,
$$
*其中 $D$ 为第 3 节的唯一 $11$ 阶二部核心，$\mathcal{I}$ 包含 $13$ 种非平凡分量 $K_s$（$2 \le s \le 5$）和 $K_{a,b}$（$1 \le a \le b \le 4, (a,b) \neq (1,1)$），满足总点数 $r + \sum_i m_i |V(F_i)| = 34$ 且总孪生点对损失 $L = \binom{r}{2} + \sum_i m_i \ell(F_i) \le 15$（实际 $11 \le L \le 15$），其中 $\ell(K_s) = \binom{s}{2}$、$\ell(K_{a,b}) = \binom{a}{2} + \binom{b}{2}$。每张图的系数均为 $(1, 45, 990 - L, 974, 989, 314)$、谷深 $16 - L$。谷深 $1, 2, 3, 4, 5$ 的类数依次为 $61, 32, 13, 5, 1$，唯一谷深 $5$ 构造为 $H_{45} = D \sqcup 11 P_3 \sqcup K_1$。*

**定理 1.4（上界 $f(4) \le 45$ 的 Lean 4 内核验证）。**
*$H_{45}$ 的构造、与 [search/witness45.json](../search/witness45.json) 的 $42$ 条边逐边一致、$\Delta(H_{45}) = 4$、精确多项式 $Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}$ 及其非单峰性均已在 Lean 4.37.1（[lean/ZF4/](../lean/ZF4/)）内核中严格证明，仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`。*

| 结论 / 模块 | 验证层级 | 核心文件 |
|---|---|---|
| $f(4) \le 45$ 与精确 $Z_{G_{45}}(x)$ | Lean 4.37.1 内核证明 + 手算 + Python | [lean/ZF4/Witness45.lean](../lean/ZF4/Witness45.lean) |
| 结构归约与不等式（第 2, 4, 5.1 节） | 完整手算证明 | 本文 |
| $f(4) \ge 45$ 路线一（圈秩界 + $k \le 13$ 扫描） | 可复现 C++20/Python 穷举 | [reproduce.py](../reproduce.py) |
| $f(4) \ge 45$ 路线二（点对图路线，免 $k=13$ 扫描） | 独立 C++20/Python 穷举 | `python reproduce.py --minimum` |
| $46 \le n \le 51$ 极值与 $112$ 类分类 | C++20/Python + 二分/非二分交叉核验 | `python reproduce.py --cross` |

---

## 2. 补图最大度为 4 时的结构归约

蓝点 $u \notin W$ 在 $G = \overline{H}$ 中能强制白点 $v \in W$，当且仅当 $uv \notin E(H)$ 且 $W \setminus \{v\} \subseteq N_H(u)$。

**引理 2.1（基本单调性）。** *(i) 成功集对取子集封闭；(ii) $\Delta(H) \le 4$ 时对所有 $j \ge 6$ 有 $c_j = 0$；(iii) 对所有 $0 \le j < n$ 有 $(j+1)c_{j+1} \le (n-j)c_j$。*

*证明。* (i) 将 $W \setminus W'$ 预染蓝，沿原序列跳过已蓝目标即可。(ii) 首步要求 $|W|-1 \le \deg_H(u) \le 4$。(iii) 对相邻两层成功集的包含关系双计数即得。 $\square$

### 2.1 中心重数上界与 $c_5 \le c_4$

称 $u \in \bigcap_{w \in W} N_H(w)$ 为 $W$ 在 $H$ 中的**中心**。

**引理 2.2（中心重数上界）。** *若 $|W| = j \ge 2$ 成功，则*
$$
\left|\bigcap_{w \in W} N_H(w)\right| \le \Delta(H) - j + 1.
$$
*特别地，$\Delta(H) = 4$ 时每个成功的四元开邻域恰有一个中心。*

*证明。* 固定一条成功序列，取前 $j - 2$ 步 $u_1 \to w_1, \dots, u_{j-2} \to w_{j-2}$，剩余白点对 $e = \{w_{j-1}, w_j\}$。每次施力后施力点已无白邻点，故 $u_1, \dots, u_{j-2}$ 互异。各 $u_i$ 均属 $N_H(w_{j-1}) \cap N_H(w_j)$ 但不邻接目标 $w_i$，故皆不是 $W$ 的中心。由 $e$ 成功知 $|N_H(w_{j-1}) \cap N_H(w_j)| \le \Delta(H) - 1$（否则开邻域相同无法区分），故中心数加 $j - 2$ 至多为 $\Delta(H) - 1$。 $\square$

**命题 2.3（尾段单调性）。** *若 $\Delta(H) \le 4$，则 $c_5 \le c_4$。*

*证明。* $n \le 9$ 时由 $5c_5 \le (n-4)c_4 \le 5c_4$ 直接成立。以下设 $n \ge 8$。记 $\mathcal{T}$ 为所有成功的四元开邻域（去重），$t_4 = |\mathcal{T}|$。由引理 2.2 每个 $T \in \mathcal{T}$ 有唯一中心 $u_T$，故 $c_5 \le (n - 5)t_4$。令 $\mathcal{S}$ 为 $\mathcal{T}$ 的全部三元子集（去重），每个 $S \in \mathcal{S}$ 固定一个含它的 $T$ 与中心 $u_T$，可扩张为 $n - 5$ 个新成功四元集再加 $T$ 本身，至少 $n - 4$ 个。利用 $1 \ge a/2 - \binom{a}{2}/6$（$0 \le a \le 4$）并对成功四元集求和，记 $d_e, r_e$ 为含点对 $e$ 的 $\mathcal{S}, \mathcal{T}$ 成员数，得
$$
12 c_4 \ge \sum_e \bigl(2(n - 4)d_e - d_e(d_e - 1)\bigr).
$$
对 $r_e \ge 1$ 有 $r_e \le 3$，$(r_e, d_e) \in \{(1,2),(2,3),(2,4),(3,3),(3,4),(3,5),(3,6)\}$。$2(n-4)d_e - d_e(d_e-1) - 2(n-5)r_e$ 关于 $n$ 非减且在 $n = 8$ 依次为 $8, 6, 8, 0, 2, 2, 0 \ge 0$。结合 $\sum_e r_e = 6 t_4$ 即得 $c_4 \ge (n - 5)t_4 \ge c_5$。 $\square$

### 2.2 孪生类与谷底充要条件

**命题 2.4（谷底充要性）。** *设 $\Delta(H) \le 4$。(i) 孪生关系 $N_H(x)\setminus\{y\} = N_H(y)\setminus\{x\}$ 是等价关系；单点成功当且仅当在 $G$ 中非孤立，点对成功当且仅当均非孤立且不孪生。(ii) $Z_G(x)$ 不单峰当且仅当 $c_2 > c_3 < c_4$。(iii) $n \le 7$ 时 $Z_G(x)$ 必单峰。*

*证明。* (i) 传递性来自外部逐点一致与内部三边全同；非孤立点对可区分当且仅当不孪生。(ii) 若 $c_3 = 0$ 则之后全零必单峰；若 $c_3 > 0$，则 $a = c_1$ 个非孤立点至少分三类，最小跨类对数在类大小 $a - 2, 1, 1$ 时取到 $c_2 \ge 2a - 3 \ge a = c_1 \ge 1 = c_0$。结合 $c_4 \ge c_5 \ge 0$ 即得。(iii) $n \le 7$ 时 $4c_4 \le (n - 3)c_3 \le 4c_3$。 $\square$

**引理 2.5（点对图基本下界）。** *记 $P$ 为所有成功且包含于某 $H$ 开邻域中的点对构成的图，$p = |E(P)|$。则 $\Delta(P) \le 12$ 且*
$$
c_3 \ge (n - 5)p - \sum_{v \in V(H)} \binom{\deg_P(v)}{2} \ge (n - 16)p.
$$

*证明。* 每点在 $H$ 中至多 $4$ 邻点、各贡献至多 $3$ 点，故 $\Delta(P) \le 12$。每边固定中心得至少 $n - 5$ 个成功三元集，两项容斥扣除公共端点处的重复即得。 $\square$

---

## 3. 45 阶见证族与 Lean 4 内核验证

令 $X = \{0, 5, 6, 7, 8, 9\}$，取树 $T$ 的五条边 $\{8,9\}, \{6,7\}, \{5,9\}, \{7,8\}, \{0,9\}$（以点 $9$ 为中心、臂长 $1, 1, 3$），以 $Y = \{1, 2, 3, 4, 10\}$ 依次标号，定义 $11$ 阶二部核心 $D$ 满足 $xy \in E(D) \iff x \notin e_y$。取外部填充 $R_m$ 为 $\lfloor m/3 \rfloor P_3$（余 $1$ 补 $K_1$，余 $2$ 补 $K_2$），令 $H^{(m)} = D \sqcup R_m$（$n = 11 + m$），$G^{(m)} = \overline{H^{(m)}}$。

**定理 3.1。** *对所有 $m \ge 0$ 与 $n = 11 + m$，*
$$
(c_0, c_1, c_2, c_3, c_4, c_5) = \left(1,\, n,\, \binom{n}{2} - \left\lfloor \frac{m+1}{3} \right\rfloor,\, 158 + 24m,\, 139 + 25m,\, 42 + 8m\right),
$$
*且 $j \ge 6$ 时 $c_j = 0$。*

*证明。* 核心中同侧 $2 \le |W| \le 5$ 时，在 $X$ 侧取跨越白集的树边施力、在 $Y$ 侧取所选森林的叶子施力；跨侧点对因 $\deg_D(y)=4$ 总可区分，故全部 $55$ 对成功。同侧子集中心重数分布见下表：

| 侧别 | $\|W\|$ | $z=0$ | $z=1$ | $z=2$ | $z=3$ |
|---|---:|---:|---:|---:|---:|
| $X$ | 2 | 1 | 2 | 8 | 4 |
| $X$ | 3 | 5 | 10 | 5 | 0 |
| $X$ | 4 | 10 | 5 | 0 | 0 |
| $Y$ | 2 | 0 | 0 | 5 | 5 |
| $Y$ | 3 | 0 | 6 | 4 | 0 |
| $Y$ | 4 | 2 | 3 | 0 | 0 |

跨侧 $j \ge 3$ 成功当且仅当为同侧 $j - 1$ 点加对侧一点且前者有异于该点的中心，算得 $a_3 = 158, a_4 = 139, a_5 = 42$ 以及 $b_2 = 24, b_3 = 25, b_4 = 8$。在全图 $H^{(m)}$ 中，孪生对恰为 $\lfloor(m+1)/3\rfloor$ 对（外部 $P_3$ 叶子对与 $K_2$），且任何外部点无法对 $j \ge 3$ 发起有效首步（$P_3$ 中心的开邻域为孪生对），故外部至多 $1$ 白点，得 $c_j = a_j + m b_{j-1}$。 $\square$

取 $m = 34$（$n = 45$）即得 $H_{45} = D \sqcup 11 P_3 \sqcup K_1$，多项式为 $x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}$，谷深 $5$，证得 $f(4) \le 45$；对 $46 \le n \le 51$ 得 $M(n) \ge n - 30$；对 $8 \le n \le 44$ 取 $K_5 \sqcup (n-5)K_1$ 得 $M(n) \ge 0$。全部六点树的通式见 [components/TREE.md](../components/TREE.md)。

### 3.1 独立 Lean 4 内核形式化证明

[lean/ZF4/](../lean/ZF4/) 在不引入 Mathlib 的条件下于 Lean 4.37.1 中完整证明了定理 1.4（零 `sorry`、禁用 `native_decide`、全量编译约 8 秒）：
- [Basic.lean](../lean/ZF4/Basic.lean)：定义有限简单图、补图、最大度、零强制规则 `ForceStep`/`CanForce`、双射基数 `HasCard`、单峰性及通用引理；
- [Core11.lean](../lean/ZF4/Core11.lean)：构造核心 $D$，证明两侧解析刻画，在内核中验证 $(a_3,a_4,a_5) = (158,139,42)$ 与 $(b_2,b_3,b_4) = (24,25,8)$；
- [Witness45.lean](../lean/ZF4/Witness45.lean)：构造 $H_{45}$，逐边证明与 [search/witness45.json](../search/witness45.json) 的 42 条边完全一致（`H45_matches_witness45Edges`），推出 `witness45_exact_poly` 与 `exists_non_unimodal_maxDeg4_45`。

---

## 4. 分量分解与点对图不等式

设 $8 \le n \le 51$ 且 $\Delta(H) \le 4$，于是 $G$ 无孤立点。对各非平凡连通分量 $D$（阶 $k$），记 $\tau_D = \binom{k}{2} - a_2(D)$，$p_D = b_2(D)$，$q_D = b_3(D)$，$A_D = a_3(D) + (n - k)p_D$，$B_D = a_4(D) + (n - k)q_D$。

**命题 4.1（分量分解与外部最优成本）。** *设 $H$ 有 $r_0$ 个孤立点，则*
$$
c_2 = \binom{n}{2} - \binom{r_0}{2} - \sum_D \tau_D,\qquad
c_3 = \sum_D A_D,\qquad
c_4 = \sum_D B_D,\qquad
c_5 = \sum_D \bigl(a_5(D) + (n - k_D)b_4(D)\bigr).
$$
*对每个非平凡分量 $D$，*
$$
c_2 - c_3 \le \binom{n}{2} - \tau_D - A_D - \left\lfloor \frac{n - k + 1}{3} \right\rfloor, \tag{1}
$$
*外部取 $R_{n-k}$ 达到等号。若谷深超过 $m_n \ge 0$，则每个正贡献分量（$B_D > A_D$）必满足*
$$
B_D > A_D \qquad\text{且}\qquad A_D + \left\lfloor \frac{n - k + 1}{3} \right\rfloor < \binom{n}{2} - m_n. \tag{2}
$$

*证明。* $j \ge 3$ 时首步施力者所在分量含严格多数白点故唯一。外部任一 $s$ 阶非平凡分量的公共邻点图至多两支，故至少 $s - 2$ 条边，每条边归入 $\tau$ 或 $p$，从而 $\tau + A \ge \tau + p \ge s - 2 \ge s/3$（$s \ge 3$），$s=2$ 时 $\tau=1$，孤立点满足 $\binom{r_0}{2} \ge (r_0 - 1)/3$，累加取上整得 (1) 与 (2)。 $\square$

**引理 4.2（点对图支数）。** *若 $p_D > 0$，则 $P_D$ 无孤立点且有 $1$ 支或 $2$ 支，恰有 $2$ 支当且仅当 $D$ 二分；特别地 $k \le p_D + 2$。*

*证明。* $P_D$ 存在孤立点会迫使 $D$ 为团或完全二部图（$p_D = 0$，矛盾）；删去孪生边不改变可达性，故 $P_D$ 与偶长游走图同支。 $\square$

**命题 4.3（强化点对图界）。** *对固定分量 $D$（$p > 0$），记 $d_v = \deg_P(v)$、$W = \sum_v \binom{d_v}{2}$、$t$ 为 $P$ 中三角形数、$q_e = |\{U \in Q : e \subset U\}|$，则*
$$
3A \ge \alpha(n)p,\qquad \alpha(n) := \max\{n - 5,\, 2n - 21,\, 3n - 48\}, \tag{3}
$$
$$
A \ge (n - 4)p - W + t + q \ge (n - 4)p - W + 2q, \tag{4}
$$
$$
B \le (n - 3)q - \frac{1}{2}\sum_{e \in E(P)} \binom{q_e}{2}, \tag{5}
$$
$$
3q \le 4p. \tag{6}
$$

*证明。* (3) 由三类容斥权重及 $W \le 11p$ 得出；(4) 由精确容斥 $A = (n - 2)p - W + t - F$ 及位置计数 $q_e \le 2\lambda_e - \lambda_e b_e + r$ 导出 $F \le \sum_e (b_e + \mathbf{1}_{\lambda_e=1})/2 \le 2p - q$；(5) 对所有四元集用 $\mathbf{1}_{a>0} \le a - \frac{1}{2}\binom{a}{2}$ 求和；(6) 由 $h_v \le \min\{\binom{d_v}{2}, 12\} \le 2d_v$ 求和得出（在 Fano 平面补二部图上 $p = 42, q = 56$ 取等）。 $\square$

若一支有 $u$ 个 $Q$ 成员且至多 $m$ 条边可有 $q_e > 0$，则 $\sum \binom{q_e}{2} \ge L(3u, m) := m\binom{\lfloor 3u/m \rfloor}{2} + (3u \bmod m)\lfloor 3u/m \rfloor$（$u=0$ 取 $0$）。

---

## 5. 大分量（$k \ge 14$）的圈秩界与整数动态规划

对圈秩 $r = e - s + c = \binom{z}{2} + b$（$z \ge 1, 0 \le b < z$），定义 $K(r) = \binom{z}{3} + \binom{b}{2}$，$T(r) = r + K(r)$。

**引理 5.1。** *任意圈秩为 $r$ 的简单图至多有 $T(r)$ 个三角形。*

*证明。* 对非孤立点数归纳：删去最小度点 $v$（度 $d \ge 1$，裂为 $h$ 块），圈秩降 $a = d - h$，至多失 $\binom{a+1}{2}$ 个三角形；$d \ge 2$ 时原分量圈秩 $\ge \binom{d}{2}$ 故 $a \le z - 1$；直接展开 $K(r) - K(r - a) - \binom{a}{2} \ge 0$ 得 $T(r) - T(r - a) \ge \binom{a+1}{2}$。 $\square$

[proof/branches.cpp](../proof/branches.cpp) 按支枚举满足 Erd\H{o}s--Gallai 前缀条件的度分拆，利用叶邻点容量界 $U_i = \min(\binom{d_i}{2}, 12 - 3\lceil l_i/3\rceil)$ 与 $u \le \min(T(e-s+1), \lfloor \sum U_i/3\rfloor)$ 计算各支最大 $W_s, J_s$，再合并单支与二部双支（要求 $4x \ge k - 1, 0 \le f \le 4y, 0 \le q-f \le 4x$）。检验全部 $6{,}032{,}641$ 个分拆与 $173{,}914$ 个状态（[build/branches.log](../build/branches.log)）：

| 总阶 $n$ | 14–45 | 46 | 47 | 48 | 49 | 50 | 51 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 未排除状态数 | **0** | 1 | 3 | 6 | 9 | 15 | 22 |

所有 $46 \le n \le 51$ 的剩余状态皆满足
$$
k \in \{14, 15\},\quad 25 \le p \le 28,\quad \max(25, p - 1) \le q \le 30,\quad A_* \ge 1000. \tag{7}
$$

---

## 6. 有限分量穷举与定理 1.2 的证明

[components/catalog.cpp](../components/catalog.cpp) 用 BFS 发现顺序、字典序最大根签名与等价后续点前缀破对称覆盖全部 $\Delta(D) \le 4$ 连通图：

1. **$2 \le k \le 12$ 全枚举：** 得到 $748{,}584$ 个统计型，与独立规范标号实现 [audit/enumerate.cpp](../audit/enumerate.cpp) 逐项一致：

| $k$ | 生成记录 | 无标号连通图 | 统计型 | $\min_{8\le n\le 44,\, B>A}(A - \binom{n}{2})$ |
|---:|---:|---:|---:|---:|
| 2–7 | 895 | 461 | 417 | 无正贡献 |
| 8 | 5,508 | 1,929 | 1,604 | 67 |
| 9 | 47,127 | 12,207 | 8,520 | 45 |
| 10 | 467,082 | 89,402 | 42,596 | 59 |
| 11 | 5,164,310 | 739,335 | 167,958 | 4 |
| 12 | 62,824,516 | 6,800,637 | 527,489 | 115 |

[proof/small.py](../proof/small.py) 检验确认 $8 \le n \le 44$ 全有 $A_D > \binom{n}{2}$；在 $45 \le n \le 51$ 上：

| $n$ | 45 | 46 | 47 | 48 | 49 | 50 | 51 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\min_{B_D > A_D} A_D$ | 974 | 998 | 1,022 | 1,046 | 1,070 | 1,094 | 1,118 |
| $\max_{B_D > A_D} U_D(n)$ | 5 | 16 | 17 | 18 | 19 | 20 | 21 |

2. **$k = 13$ 分片扫描：** 由凹性与 (3) 得 $p \le 31$。八分片汇总（[build/scan13.log](../build/scan13.log)）共 $828{,}694{,}757$ 条记录（$32{,}958{,}042$ 条满足 $p \le 31$，$12{,}472{,}280$ 条通过端点检验），满足 $B_D > A_D$ 且 $A_D < \binom{n}{2}$ 者为 **$0$**。
3. **$k \in \{14, 15\}$ 窄范围扫描（7）：** [components/focus.cpp](../components/focus.cpp) 剪枝后在 $k = 14$ 与 $k = 15$ 分别到达 $4{,}669{,}955$ 与 $35{,}093{,}942$ 个终态，命中皆为 **$0$**（在 $k = 12$ 验证得 $1{,}248$ 条命中、$50$ 个统计型，与全表逐项一致）。

*定理 1.2 证明。* 任一谷深超过 $m_n$ 的图必含满足 (2) 的正贡献分量。第 5、6 节排除全部 $k \ge 13$。对 $k \le 12$：$n \le 44$ 有 $A_D > \binom{n}{2}$ 矛盾；$45 \le n \le 51$ 时每个正贡献分量皆有 $A_D \ge 974$，由 $2 \cdot 974 > \binom{51}{2}$ 知正贡献分量唯一，谷深至多 $U_D(n) \le m_n$，矛盾。 $\square$

---

## 7. 独立最小性证明与交叉核验

**路线二（`python reproduce.py --minimum`，免圈秩界与 $k=13$ 直接扫描，详见 [proof/bounds/README.md](../proof/bounds/README.md)）：**
1. [proof/bounds/degree.cpp](../proof/bounds/degree.cpp) 在 $13 \le k \le n \le 44$ 筛出 $1{,}923$ 条候选度序列（$13,14,15$ 点依次 $1{,}429, 468, 26$ 条，更大阶为零）；
2. [proof/shadow.cpp](../proof/shadow.cpp) 实现点对图得 $39{,}088$ 条记录（[proof/fastP.txt](../proof/fastP.txt)），经 [audit/check_P.cpp](../audit/check_P.cpp) 独立实现确认规范化为完全相同的 $7{,}215$ 个 $13$ 点类与 $112$ 个 $14$ 点类（无 $15$ 点类）；
3. [proof/inspect.py](../proof/inspect.py) 与 [proof/bounds/extra.py](../proof/bounds/extra.py) 以三角形支撑集界 $B \le Y + (n-|S|)q$ 与二部对侧 $K_4$ 容量界排除全部记录，证得对所有 $8 \le n \le 44$ 有 $A_D \ge \min\{\binom{n}{2}, B_D\}$。

对 $46 \le n \le 51$ 的窄范围 (7)，[audit/bipartite.cpp](../audit/bipartite.cpp)（[audit/bipartite.md](../audit/bipartite.md)）与 [search/extension.cpp](../search/extension.cpp) 分别从二分与非二分两条路线独立排除；[components/frontier.py](../components/frontier.py) 另用多分量支配 DP 独立验证了各分量阶 $\le 12$ 的图类。

---

## 8. 45 阶全部 112 个最小反例的完整分类

取 $n = 45, m_{45} = 0$，[search/minimal.cpp](../search/minimal.cpp) 在 $k \ge 14$ 仅余 $(14, 25, 25)$（已由 `focus14` 排除），$k = 13$ 亦已排除。$k \le 12$ 仅余统计型 $(11, 4, 0, 158, 139, 24, 25)$。[search/eleven.cpp](../search/eleven.cpp) 导出全部 $36$ 条记录（[build/cores11.txt](../build/cores11.txt)），[search/classify.py](../search/classify.py) 逐一验证均同构于 $D$（与 `audit/classes11.txt` 计数 $1$ 一致）。

$D$ 贡献 $A_D = 974$，余下 $34$ 点预算上限 $L \le 15$。若另有分量 $p_F > 0$ 则 $A_F \ge (45 - 16)p_F = 29 > 15$ 矛盾，故其余非平凡分量必有 $p_F = 0$，恰为 $13$ 种完全图与完全二部图 $\mathcal{I}$，对 $c_3, c_4, c_5$ 贡献为零。由此损失为 $L$（$11 \le L \le 15$，谷深 $16 - L$）的无标号反例类数为
$$
[x^{34} y^L] \left(\sum_{r=0}^{34} x^r y^{\binom{r}{2}}\right) \prod_{i \in \mathcal{I}} \bigl(1 - x^{|V(F_i)|} y^{\ell(F_i)}\bigr)^{-1},
$$
与递归枚举及逐图逆向染色检验一致，给出谷深 $1, 2, 3, 4, 5$ 的类数依次为 $61, 32, 13, 5, 1$，共 **$112$** 个同构类（证书见 [build/minimal45.json](../build/minimal45.json)，索引见 [search/CLASSES.md](../search/CLASSES.md)），谷深 $5$ 唯一由 $D \sqcup 11 P_3 \sqcup K_1$ 达到。 $\square$

---

## 9. 开放问题

1. **不限补图最大度时的全局最小阶**：目前已知 $17$ 阶反例（$\Delta(\overline{G})=8$ [5]），一般有限简单图的全局最小非单峰阶数尚未确定。
2. **更高补图最大度 $f(d)$（$d \ge 5$）**：确定 $d \ge 5$ 的精确最小阶 $f(d)$ 及极值构造的演化规律。
3. **下界 $f(4) \ge 45$ 的全量 Lean 4 形式化**：将第 7 节的点对图剪枝下探至 $k = 11, 12$，把数百万级小图压降为紧凑证书树后在 Lean 4 内核完成全量证明。

---

## 参考文献

1. K. Boyer, B. Brimkov, S. English, D. Ferrero, A. Keller, R. Kirsch, M. Phillips, C. Reinhart, *The zero forcing polynomial of a graph*, [arXiv:1801.08910v1](https://arxiv.org/abs/1801.08910) (2018).
2. K. Boyer 等, *The zero forcing polynomial of a graph*, Discrete Applied Mathematics **256** (2019), 23–34, [doi:10.1016/j.dam.2018.11.033](https://doi.org/10.1016/j.dam.2018.11.033).
3. C. Newton, B. Brimkov, *Counterexamples to the unimodality of zero forcing polynomials*, [arXiv:2611.11352v1](https://arxiv.org/abs/2611.11352) (2026).
4. Graham, *A 73-vertex non-unimodal zero forcing polynomial*, [hexagonmath.org/pdf/2611.00868v1](https://hexagonmath.org/pdf/2611.00868v1) (2026).
5. Kishore, *Zero forcing polynomials of graphs with subcubic complements and small non-unimodal examples*, [arXiv:2612.21558v1](https://arxiv.org/abs/2612.21558) (2026); 仓库 [Invictine/zero-forcing-g25](https://github.com/Invictine/zero-forcing-g25).
6. The Omega Institute (trureturing), *First log-concavity failure for a subcubic complement*, [trureturing.org/research/kishore-2026-subcubic-zero-forcing-minimum/](https://www.trureturing.org/research/kishore-2026-subcubic-zero-forcing-minimum/) (2026).
