# 补图最大度为 4 时具有非单峰零强制多项式的图的最小阶

**作者：** Yuuki（`ksoliton`）  
**日期：** 2026 年 12 月 22 日  
**代码与形式化证明仓库：** <https://github.com/ksoliton/zf4-zero-forcing>  
**LaTeX 主版本：** [paper/paper_zh.tex](paper_zh.tex)

## 摘要

设 $G$ 为 $n$ 阶有限简单图， $H = \overline{G}$ 为其补图，记 $c_j(G)$ 为补集构成 $G$ 的标准零强制集的 $j$ 元初始白点集个数。 $G$ 的零强制多项式定义为 $Z_G(x) = \sum_{j=0}^{n} c_j(G) x^{n-j}$。Kishore（2026）证明了 $\Delta(H) \le 3$ 时 $Z_G(x)$ 必单峰；Destopirow 等（2026）构造了所有 $n \ge 75$ 且 $\Delta(H) = 4$ 的非单峰反例，但未确定最小阶。记 $f(4)$ 为满足 $\Delta(\overline{G}) = 4$ 且 $Z_G(x)$ 非单峰的图的最小阶数，定义最大谷深 $M(n) = \max_{\Delta(H)=4} \min\{c_2 - c_3,\, c_4 - c_3\}$。

本文证明
$$
f(4) = 45, \qquad
M(n) =
\begin{cases}
0, & 8 \le n \le 44,\\
5, & n = 45,\\
n - 30, & 46 \le n \le 51,
\end{cases}
$$
且对 $5 \le n \le 7$ 亦有 $M(n) = 0$。在 $n = 45$ 处，非单峰反例恰有 $112$ 个非同构图类。每个最小反例的补图都含同一个 $11$ 阶二部非入射核心 $D$（由臂长为 $(1,1,3)$ 的唯一 $6$ 阶树构造），其余 $34$ 个顶点由若干完全图、完全二部图与孤立点构成，总孪生点对损失不超过 $15$。达到最大谷深 $5$ 的同构类唯一，为 $H_{45} = D \sqcup 11 P_3 \sqcup K_1$，其补图 $G_{45} = \overline{H_{45}}$ 满足
$$
Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}.
$$

$G_{45}$ 的构造、精确多项式与上界 $f(4) \le 45$ 已在 Lean 4.37.1（[lean/ZF4/](../lean/ZF4/)）中无外部依赖地形式化验证。下界 $f(4) \ge 45$、 $8 \le n \le 51$ 的最大谷深及 $112$ 类分类由结构归约与两条独立的 C++20/Python 有限计算给出。

## 1. 引言

本文所论图均为有限简单图。对 $n$ 阶图 $G = (V, E)$，记补图 $H = \overline{G}$。在 $G$ 上的标准零强制（zero forcing）过程中，顶点初始染为蓝色或白色；每步中，若蓝点 $u$ 在 $G$ 中恰有唯一白邻点 $v$，则 $u$ 将 $v$ 染为蓝色。若重复施力可使全图变蓝，则称初始蓝点集 $B \subseteq V$ 为零强制集，等价地称初始白点集 $W = V \setminus B$ *成功*。

**定义 1.1（零强制多项式与单峰性）。** 对 $0 \le j \le n$，记 $c_j = c_j(G)$ 为成功的 $j$ 元初始白点集个数，记 $z_k = z_k(G) = c_{n-k}(G)$ 为 $k$ 元零强制集个数。零强制多项式定义为
$$
Z_G(x) = \sum_{k=0}^{n} z_k x^k = \sum_{j=0}^{n} c_j x^{n-j}.
$$
非负整数序列 $(a_0, \dots, a_n)$ 称为*单峰*的（允许平峰），若存在 $r \in \{0, \dots, n\}$ 使 $a_0 \le \dots \le a_r \ge \dots \ge a_n$；等价地，不存在 $i < j < k$ 满足 $a_i > a_j < a_k$。逆序不改变单峰性。

Boyer 等 [1, 2] 引入 $Z_G(x)$ 并提出所有图的零强制多项式是否皆单峰的问题。此后多篇工作给出反例：Newton 与 Brimkov [3]（ $82$ 阶与 $81$ 阶， $\Delta(\overline{G})=23$）、Graham [4]（ $73$ 阶， $\Delta(\overline{G})=33$）、SCOPE [5]（ $18$ 阶， $\Delta(\overline{G})=7$）、FlareZ123 [6]（ $17$ 阶， $\Delta(\overline{G})=7$）以及 Kishore [7]（ $25$ 阶与 $17$ 阶， $\Delta(\overline{G})=10$ 与 $8$）。

另一方面，Kishore [7, 定理 1] 证明了 $\Delta(\overline{G}) \le 3$ 时 $Z_G(x)$ 必单峰（而该图类的对数凹性在 $35$ 阶已可失效 [9]）。结合 Destopirow 等 [8] 基于打孔及完整 Fano 非关联图给出的对所有 $n \ge 75$ 有效的 $\Delta(\overline{G}) = 4$ 非单峰构造，可知 $\Delta(\overline{G}) = 4$ 是单峰性失效的临界补图最大度。Destopirow 等未确定该条件下的最小阶。由此定义
$$
f(4) := \min\bigl\{ |V(G)| : \Delta(\overline{G}) = 4 \text{ 且 } Z_G(x) \text{ 非单峰} \bigr\},\qquad
M(n) := \max_{\substack{|V(H)| = n \\ \Delta(H) = 4}} \min\{c_2(G) - c_3(G),\, c_4(G) - c_3(G)\}.
$$
由命题 2.4，当 $\Delta(H) = 4$ 时， $Z_G(x)$ 非单峰当且仅当 $c_2 > c_3 < c_4$，因此 $M(n) > 0$ 等价于 $n$ 阶存在反例。

### 1.1 主要结果

**定理 1.2（最小阶与最大谷深）。**
*有 $f(4) = 45$，且对 $8 \le n \le 51$ 有*
$$
M(n) =
\begin{cases}
0, & 8 \le n \le 44,\\
5, & n = 45,\\
n - 30, & 46 \le n \le 51.
\end{cases}
$$
*此外，对 $5 \le n \le 7$ 亦有 $M(n) = 0$。从而对任意 $n \le 44$ 且 $\Delta(\overline{G}) = 4$ 的图 $G$， $Z_G(x)$ 均单峰；对任意 $n \ge 45$ 皆存在反例。*

**定理 1.3（ $45$ 阶最小反例的完整分类）。**
*在 $n = 45$ 处，满足 $\Delta(\overline{G}) = 4$ 且 $Z_G(x)$ 非单峰的图恰有 $112$ 个同构类。 $45$ 阶图 $H = \overline{G}$（ $\Delta(H)=4$ ）给出反例当且仅当*
$$
H \cong D \sqcup r K_1 \sqcup \bigsqcup_{i \in \mathcal{I}} m_i F_i,
$$
*其中 $D$ 为第 3 节的 $11$ 阶二部核心， $\mathcal{I}$ 包含 $13$ 种连通图 $K_s$（ $2 \le s \le 5$ ）和 $K_{a,b}$（ $1 \le a \le b \le 4, (a,b) \neq (1,1)$ ），总顶点数满足 $r + \sum_i m_i |V(F_i)| = 34$ 且孪生点对总损失 $L = \binom{r}{2} + \sum_i m_i \ell(F_i) \le 15$（实际 $11 \le L \le 15$），其中 $\ell(K_s) = \binom{s}{2}$、 $\ell(K_{a,b}) = \binom{a}{2} + \binom{b}{2}$。每张此类图的系数为 $(1, 45, 990 - L, 974, 989, 314)$、谷深为 $16 - L$。谷深 $1, 2, 3, 4, 5$ 的类数依次为 $61, 32, 13, 5, 1$，唯一谷深 $5$ 构造为 $H_{45} = D \sqcup 11 P_3 \sqcup K_1$。*

**定理 1.4（上界的形式化验证）。**
*$H_{45}$ 的构造、与 [search/witness45.json](../search/witness45.json) 的 $42$ 条边逐边一致、 $\Delta(H_{45}) = 4$、精确多项式 $Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}$ 及其非单峰性已在 Lean 4.37.1（[lean/ZF4/](../lean/ZF4/)）中无外部依赖地形式化验证，仅依赖标准公理 `propext`、`Classical.choice` 与 `Quot.sound`。*

### 1.2 验证范围与方法归属

第 2–5 节为自足的手算证明；下界 $f(4) \ge 45$ 由两条独立的 C++20/Python 计算路线给出，并对 $k \le 12$ 与 $46 \le n \le 51$ 分别核对。白点集计数、邻域下影与孪生类归约见 [7]； $P_3$ 外部填充、补图分量分解与点对图双支关联界见 [9]；按分量合并系数差的支配动态规划见 [6]。本研究使用 AI 工具辅助数学推导、编程与验证，尚未经同行评议，文献查新与方法来源见 [audit/literature.md](../audit/literature.md)。

| 结论 | 验证方式 | 入口文件 |
|---|---|---|
| $f(4) \le 45$ 与 $Z_{G_{45}}(x)$ | Lean 4.37.1 形式化证明、手算证明与 Python 枚举 | [lean/ZF4/Witness45.lean](../lean/ZF4/Witness45.lean) |
| 结构归约与组合界 | 手算证明 | 第 2–5 节 |
| $f(4) \ge 45$（路线一） | 圈秩 DP 与 $k \le 13$ 枚举（C++20/Python） | [reproduce.py](../reproduce.py) |
| $f(4) \ge 45$（路线二） | 点对图实现（免 $k=13$ 扫描） | `python reproduce.py --minimum` |
| $M(n)$（ $46 \le n \le 51$ ）与 $112$ 类 | C++20/Python 枚举与二分/连通 $P$ 复核 | `python reproduce.py --cross` |

## 2. $\Delta(H) \le 4$ 时的结构归约

蓝点 $u \notin W$ 在 $G = \overline{H}$ 中能强制白点 $v \in W$，当且仅当 $uv \notin E(H)$ 且 $W \setminus \{v\} \subseteq N_H(u)$。

**引理 2.1（单调性与层间不等式）。** *(i) 成功集对取子集封闭；(ii) $\Delta(H) \le 4$ 时对所有 $j \ge 6$ 有 $c_j = 0$；(iii) 对所有 $0 \le j < n$ 有 $(j+1)c_{j+1} \le (n-j)c_j$。*

*证明。* (i) 将 $W \setminus W'$ 预染蓝，沿原序列跳过已蓝目标即可。(ii) 首步要求 $|W|-1 \le \deg_H(u) \le 4$。(iii) 对相邻两层成功集的包含关系双计数即得。 $\square$

### 2.1 中心重数界与 $c_5 \le c_4$

称 $u \in \bigcap_{w \in W} N_H(w)$ 为 $W$ 在 $H$ 中的*中心*。

**引理 2.2（中心重数上界）。** *若 $|W| = j \ge 2$ 成功，则*
$$
\left|\bigcap_{w \in W} N_H(w)\right| \le \Delta(H) - j + 1.
$$
*特别地， $\Delta(H) \le 4$ 时每个成功的四元开邻域恰有一个中心。*

*证明。* 固定一条施力序列，取前 $j - 2$ 步 $u_1 \to w_1, \dots, u_{j-2} \to w_{j-2}$，剩余白点对 $e = \{w_{j-1}, w_j\}$。每次施力后施力点已无白邻点，故 $u_1, \dots, u_{j-2}$ 互异。各 $u_i$ 属 $N_H(w_{j-1}) \cap N_H(w_j)$ 但不邻接目标 $w_i$，故皆不是 $W$ 的中心。由 $e$ 成功知 $|N_H(w_{j-1}) \cap N_H(w_j)| \le \Delta(H) - 1$，相加即得。 $\square$

**命题 2.3（尾段单调性）。** *若 $\Delta(H) \le 4$，则 $c_5 \le c_4$。*

*证明。* $n \le 9$ 时由 $5c_5 \le (n-4)c_4 \le 5c_4$ 成立。设 $n \ge 8$，记 $\mathcal{T}$ 为互异的成功四元开邻域， $t_4 = |\mathcal{T}|$。由引理 2.2 每个 $T \in \mathcal{T}$ 有唯一中心 $u_T$，故 $c_5 \le (n - 5)t_4$。令 $\mathcal{S}$ 为 $\mathcal{T}$ 成员的全部三元子集，每个 $S \in \mathcal{S}$ 固定含它的 $T$ 与 $u_T$，可扩张为至少 $n - 4$ 个成功四元集。对成功四元集用 $1 \ge a/2 - \binom{a}{2}/6$ 求和，记 $d_e, r_e$ 为含点对 $e$ 的 $\mathcal{S}, \mathcal{T}$ 成员数，得
$$
12 c_4 \ge \sum_e \bigl(2(n - 4)d_e - d_e(d_e - 1)\bigr).
$$
对 $r_e \ge 1$ 有 $1 \le r_e \le 3$， $(r_e, d_e) \in \{(1,2),(2,3),(2,4),(3,3),(3,4),(3,5),(3,6)\}$。 $2(n-4)d_e - d_e(d_e-1) - 2(n-5)r_e$ 关于 $n$ 非减且在 $n = 8$ 依次为 $8, 6, 8, 0, 2, 2, 0$。结合 $\sum_e r_e = 6 t_4$ 得 $c_4 \ge (n - 5)t_4 \ge c_5$。 $\square$

### 2.2 孪生类与谷底判别条件

**命题 2.4（谷底充要条件）。** *设 $\Delta(H) \le 4$。(i) 孪生关系 $N_H(x)\setminus\{y\} = N_H(y)\setminus\{x\}$ 是等价关系；单点成功当且仅当在 $G$ 中非孤立，点对成功当且仅当均非孤立且不孪生。(ii) $Z_G(x)$ 非单峰当且仅当 $c_2 > c_3 < c_4$。(iii) $n \le 7$ 时 $Z_G(x)$ 必单峰；特别地，对 $5 \le n \le 7$ 有 $M(n) = 0$。*

*证明。* (i) 传递性来自外部邻接一致与内部三边全同；非孤立点对可区分当且仅当不孪生。(ii) 若 $c_3 = 0$ 则之后全零必单峰；若 $c_3 > 0$，则 $a = c_1$ 个非孤立点至少分三类，得 $c_2 \ge 2a - 3 \ge a = c_1 \ge 1 = c_0$。结合 $c_4 \ge c_5 \ge 0$ 即得。(iii) $n \le 7$ 时 $4c_4 \le (n - 3)c_3 \le 4c_3$ 得 $M(n) \le 0$， $5 \le n \le 7$ 取 $K_5 \sqcup (n - 5)K_1$ 达到 $0$。 $\square$

**引理 2.5（点对图基本下界）。** *记 $P$ 为所有成功且包含于某 $H$ 开邻域的点对构成的图， $p = |E(P)|$。则 $\Delta(P) \le 12$ 且*
$$
c_3 \ge (n - 5)p - \sum_{v \in V(H)} \binom{\deg_P(v)}{2} \ge (n - 16)p.
$$

*证明。* 每点在 $H$ 中至多 $4$ 邻点、各贡献至多 $3$ 点，故 $\Delta(P) \le 12$。每边固定中心得至少 $n - 5$ 个成功三元集，两项容斥扣除公共端点处的重复即得。 $\square$

## 3. $45$ 阶构造与 Lean 4 验证

令 $X = \{0, 5, 6, 7, 8, 9\}$，取树 $T$ 的五条边 $\{8,9\}, \{6,7\}, \{5,9\}, \{7,8\}, \{0,9\}$（以点 $9$ 为中心、臂长 $1, 1, 3$），以 $Y = \{1, 2, 3, 4, 10\}$ 依次标号，定义 $11$ 阶二部核心 $D$ 满足 $xy \in E(D) \iff x \notin e_y$。取外部填充 $R_m$ 为 $\lfloor m/3 \rfloor P_3$（余 $1$ 补 $K_1$，余 $2$ 补 $K_2$），令 $H^{(m)} = D \sqcup R_m$（ $n = 11 + m$ ）， $G^{(m)} = \overline{H^{(m)}}$。

**定理 3.1。** *对所有 $m \ge 0$ 与 $n = 11 + m$，*
$$
(c_0, c_1, c_2, c_3, c_4, c_5) = \left(1,\, n,\, \binom{n}{2} - \left\lfloor \frac{m+1}{3} \right\rfloor,\, 158 + 24m,\, 139 + 25m,\, 42 + 8m\right),
$$
*且 $j \ge 6$ 时 $c_j = 0$。*

*证明。* 核心中同侧 $2 \le |W| \le 5$ 时，在 $X$ 侧取跨越白集的树边施力、在 $Y$ 侧取所选森林的叶子施力；跨侧点对因 $\deg_D(y)=4$ 总可区分，故全部 $55$ 对成功。同侧子集中心重数分布如下：

| 侧别 | $\|W\|$ | $z=0$ | $z=1$ | $z=2$ | $z=3$ |
|---|---:|---:|---:|---:|---:|
| $X$ | 2 | 1 | 2 | 8 | 4 |
| $X$ | 3 | 5 | 10 | 5 | 0 |
| $X$ | 4 | 10 | 5 | 0 | 0 |
| $Y$ | 2 | 0 | 0 | 5 | 5 |
| $Y$ | 3 | 0 | 6 | 4 | 0 |
| $Y$ | 4 | 2 | 3 | 0 | 0 |

跨侧 $j \ge 3$ 成功当且仅当为同侧 $j - 1$ 点加对侧一点且前者有异于该点的中心，算得 $a_3 = 158, a_4 = 139, a_5 = 42$ 以及 $b_2 = 24, b_3 = 25, b_4 = 8$。在 $H^{(m)}$ 中，孪生对恰为 $\lfloor(m+1)/3\rfloor$ 对，且外部点无法对 $j \ge 3$ 发起有效首步，故外部至多 $1$ 白点，得 $c_j = a_j + m b_{j-1}$。 $\square$

**推论 3.3。** 取 $m = 34$（ $n = 45$ ）得 $H_{45} = D \sqcup 11 P_3 \sqcup K_1$，多项式为 $x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}$，谷深 $5$，证得 $f(4) \le 45$。对任意 $m \ge 34$， $c_4 - c_3 = m - 19 \ge 15 > 0$，且 $c_2 - c_3$ 自 $m = 34$ 处的 $5$ 起每步增量至少 $m - 14 \ge 20$，故所有 $n \ge 45$ 皆存在反例。对 $46 \le n \le 51$ 得 $M(n) \ge n - 30$；对 $8 \le n \le 44$ 取 $K_5 \sqcup (n-5)K_1$ 得 $M(n) \ge 0$。全部六点树的通式见 [components/TREE.md](../components/TREE.md)。

### 3.1 Lean 4 形式化验证

[lean/ZF4/](../lean/ZF4/) 在不引入外部库的条件下于 Lean 4.37.1 中证明了定理 1.4（全量编译约 8 秒）：
- [Basic.lean](../lean/ZF4/Basic.lean)：定义简单图、补图、最大度、`ForceStep`/`CanForce`、`HasCard`、单峰性及通用引理；
- [Core11.lean](../lean/ZF4/Core11.lean)：构造核心 $D$，证明两侧刻画并在 `Fin 64` 与 `Fin 32` 上验证 $(a_3,a_4,a_5) = (158,139,42)$ 与 $(b_2,b_3,b_4) = (24,25,8)$；
- [Witness45.lean](../lean/ZF4/Witness45.lean)：构造 $H_{45}$，逐边证明与 [search/witness45.json](../search/witness45.json) 的 42 条边一致（`H45_matches_witness45Edges`），推出 `witness45_exact_poly` 与 `exists_non_unimodal_maxDeg4_45`。

## 4. 分量分解与点对图不等式

设 $8 \le n \le 51$ 且 $\Delta(H) \le 4$，于是 $G$ 无孤立点。对非平凡连通分量 $C$（阶 $k$），记 $\tau_C = \binom{k}{2} - a_2(C)$， $p_C = b_2(C)$， $q_C = b_3(C)$， $A_C = a_3(C) + (n - k)p_C$， $B_C = a_4(C) + (n - k)q_C$。

**命题 4.1（连通分量分解）与命题 4.2（外部最优填充界）。** *设 $H$ 有 $r$ 个孤立点及非平凡分量 $C_1, \dots, C_t$，则*
$$
c_2 = \binom{n}{2} - \binom{r}{2} - \sum_i \tau_{C_i},\qquad
c_3 = \sum_i A_{C_i},\qquad
c_4 = \sum_i B_{C_i},\qquad
c_5 = \sum_i \bigl(a_5(C_i) + (n - |V(C_i)|)b_4(C_i)\bigr).
$$
*对每个非平凡分量 $C$（阶 $k$），*
$$
c_2 - c_3 \le \binom{n}{2} - \tau_C - A_C - \left\lfloor \frac{n - k + 1}{3} \right\rfloor, \tag{1}
$$
*外部取 $R_{n-k}$ 取等。若谷深超过 $\mu_n \ge 0$，每个正贡献分量（ $B_C > A_C$ ）必满足*
$$
B_C > A_C \qquad\text{且}\qquad A_C + \left\lfloor \frac{n - k + 1}{3} \right\rfloor < \binom{n}{2} - \mu_n. \tag{2}
$$

*证明。* $j \ge 3$ 时首步施力者所在分量含严格多数白点故唯一。其余任一 $s$ 阶非平凡分量的偶长游走可达图至多两支、至少 $s - 2$ 条边，从而 $\tau_F + A_F \ge \tau_F + p_F \ge s - 2 \ge s/3$（ $s \ge 3$ ）， $s=2$ 时 $\tau_F=1$，孤立点满足 $\binom{r}{2} \ge (r - 1)/3$，累加取上整得 (1) 与 (2)。 $\square$

**引理 4.3（点对图支数）。** *若 $p_C > 0$，则 $P_C$ 无孤立点且有 $1$ 支或 $2$ 支，恰有 $2$ 支当且仅当 $C$ 二分；特别地 $k \le p_C + 2$。*

*证明。* $P_C$ 存在孤立点会迫使 $C$ 为完全图或完全二部图（ $p_C = 0$，矛盾）；删去孪生边不改变连通性，故 $P_C$ 与偶长游走图同支。 $\square$

**命题 4.4（点对图不等式）。** *对固定分量 $C$（ $p = |E(P_C)| > 0$ ），记 $P = P_C$、 $Q = Q_C$、 $d_v = \deg_P(v)$、 $W_P = \sum_v \binom{d_v}{2}$、 $t$ 为 $P$ 中三角形数、 $q_e = |\{U \in Q : e \subset U\}|$，则*
$$
3A_C \ge \alpha(n)p,\qquad \alpha(n) := \max\{n - 5,\, 2n - 21,\, 3n - 48\}, \tag{3}
$$
$$
A_C \ge (n - 4)p - W_P + t + q \ge (n - 4)p - W_P + 2q, \tag{4}
$$
$$
B_C \le (n - 3)q - \frac{1}{2}\sum_{e \in E(P)} \binom{q_e}{2}, \tag{5}
$$
$$
3q \le 4p. \tag{6}
$$

*证明。* (3) 由三种容斥权重及 $W_P \le 11p$ 得出；(4) 由 $A_C = (n - 2)p - W_P + t - F$、位置计数 $q_e \le 2\lambda_e - \lambda_e b_e + s_e$ 及拆写 $F = F_1 + F_2$ 导出 $2F_1 + 2F_2 \le \sum_e (b_e + \mathbf{1}_{\lambda_e=1}) \implies F \le 2p - q$；(5) 对全体四元子集用 $\mathbf{1}_{a_W>0} \le a_W - \frac{1}{2}\binom{a_W}{2}$ 求和；(6) 由 $h_v \le \min\{\binom{d_v}{2}, 12\} \le 2d_v$ 求和得出（在 Fano 平面非关联二部图 [8] 上 $p = 42, q = 56$ 取等）。 $\square$

若一支有 $u$ 个 $Q$ 成员且至多 $m'$ 条边可有 $q_e > 0$，凸性给出 $\sum \binom{q_e}{2} \ge L(3u, m') := m'\binom{\lfloor 3u/m' \rfloor}{2} + (3u \bmod m')\lfloor 3u/m' \rfloor$（ $u=0$ 取 $0$）。

## 5. 大分量（ $k \ge 14$ ）的圈秩界与整数动态规划

对圈秩 $\nu = e - s + c = \binom{z}{2} + b$（ $z \ge 1, 0 \le b < z$ ），定义 $K(\nu) = \binom{z}{3} + \binom{b}{2}$， $T(\nu) = \nu + K(\nu)$。

**引理 5.1。** *任意圈秩为 $\nu$ 的简单图至多有 $T(\nu)$ 个三角形。*

*证明。* 对非孤立点数归纳：删去最小度点 $v$（度 $d \ge 1$，裂为 $h$ 块），圈秩降 $a = d - h$，至多失 $\binom{a+1}{2}$ 个三角形； $d \ge 2$ 时原分量圈秩至少 $\binom{d}{2}$ 故 $a \le z - 1$；直接展开 $K(\nu) - K(\nu - a) - \binom{a}{2} \ge 0$ 得 $T(\nu) - T(\nu - a) \ge \binom{a+1}{2}$。 $\square$

[proof/branches.cpp](../proof/branches.cpp) 按支枚举满足 Erdős–Gallai 前缀条件的度分拆，利用叶邻点容量界 $U_i = \min(\binom{d_i}{2}, 12 - 3\lceil l_i/3\rceil)$ 与 $u \le \min(T(e-s+1), \lfloor \sum U_i/3\rfloor)$ 计算各支最大 $W_s, J_s$，再合并单支与二部双支 $(x, e, q_1), (y, p-e, q-q_1)$（要求 $4x \ge k - 1, 0 \le q_1 \le 4y, 0 \le q-q_1 \le 4x$）。检验全部 $6{,}032{,}641$ 个分拆与 $173{,}914$ 个状态（[build/branches.log](../build/branches.log)）：

| 总阶 $n$ | 14–45 | 46 | 47 | 48 | 49 | 50 | 51 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 未排除状态数 | 0 | 1 | 3 | 6 | 9 | 15 | 22 |

所有 $46 \le n \le 51$ 的剩余状态皆满足
$$
k \in \{14, 15\},\quad 25 \le p \le 28,\quad \max(25, p - 1) \le q \le 30,\quad A_* \ge 1000. \tag{7}
$$

## 6. 有限分量穷举与主定理证明

[components/catalog.cpp](../components/catalog.cpp) 用 BFS 发现顺序、最大度字典序极大根签名与等价后续点前缀破对称覆盖全部 $\Delta(C) \le 4$ 连通图：

1. **$2 \le k \le 12$ 枚举：** 得到 $748{,}584$ 个统计型，与独立规范标号实现 [audit/enumerate.cpp](../audit/enumerate.cpp) 逐项一致：

| $k$ | 生成记录 | 无标号连通图 | 统计型 | $\min_{8\le n\le 44,\, B_C>A_C}(A_C - \binom{n}{2})$ |
|---:|---:|---:|---:|---:|
| 2–7 | 895 | 461 | 417 | 无正贡献 |
| 8 | 5,508 | 1,929 | 1,604 | 67 |
| 9 | 47,127 | 12,207 | 8,520 | 45 |
| 10 | 467,082 | 89,402 | 42,596 | 59 |
| 11 | 5,164,310 | 739,335 | 167,958 | 4 |
| 12 | 62,824,516 | 6,800,637 | 527,489 | 115 |

[proof/small.py](../proof/small.py) 检验 $8 \le n \le 44$ 全有 $A_C > \binom{n}{2}$；在 $45 \le n \le 51$ 上：

| $n$ | 45 | 46 | 47 | 48 | 49 | 50 | 51 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\min_{B_C > A_C} A_C$ | 974 | 998 | 1,022 | 1,046 | 1,070 | 1,094 | 1,118 |
| $\max_{B_C > A_C} U_C(n)$ | 5 | 16 | 17 | 18 | 19 | 20 | 21 |

2. **$k = 13$ 分片扫描：** 由凹性及 $3a_3(C) \ge 8p_C$（(3) 在 $n = 13$）、 $3A_C(51) = 3a_3(C) + 3 \cdot 38 p_C \ge 122 p_C$ 得 $p_C \le 31$。八分片汇总（[build/scan13.log](../build/scan13.log)）共 $828{,}694{,}757$ 条记录（ $32{,}958{,}042$ 条满足 $p_C \le 31$， $12{,}472{,}280$ 条通过端点筛查），满足 $B_C > A_C$ 且 $A_C < \binom{n}{2}$ 者为 $0$。
3. **$k \in \{14, 15\}$ 窄范围扫描（7）：** [components/focus.cpp](../components/focus.cpp) 剪枝后在 $k = 14$ 与 $k = 15$ 分别到达 $4{,}669{,}955$ 与 $35{,}093{,}942$ 个终态，命中皆为 $0$（ $k = 12$ 对照测试命中 $1{,}248$ 条、 $50$ 个统计型及重数与全表一致）。

*定理 1.2 证明。* 任一谷深超过 $\mu_n$ 的图必含满足 (2) 的正贡献分量。第 5、6 节排除全部 $k \ge 13$。对 $k \le 12$： $n \le 44$ 有 $A_C > \binom{n}{2}$ 矛盾； $45 \le n \le 51$ 时每个正贡献分量皆有 $A_C \ge 974$，由 $2 \cdot 974 > \binom{51}{2}$ 知正贡献分量唯一，谷深至多 $U_C(n) \le \mu_n$，矛盾。 $\square$

## 7. 独立最小性路线与交叉核验

**路线二（`python reproduce.py --minimum`，免圈秩 DP 与 $k=13$ 扫描，见 [proof/bounds/README.md](../proof/bounds/README.md)）：**
1. [proof/bounds/degree.cpp](../proof/bounds/degree.cpp) 在 $13 \le k \le n \le 44$ 筛出 $1{,}923$ 条候选度序列（ $13,14,15$ 点依次 $1{,}429, 468, 26$ 条，更大阶为零），与 [audit/degrees.cpp](../audit/degrees.cpp) 一致；
2. [proof/shadow.cpp](../proof/shadow.cpp) 实现点对图得 $39{,}088$ 条记录（[proof/fastP.txt](../proof/fastP.txt)），经 [audit/realize.cpp](../audit/realize.cpp) 与 [audit/check_P.cpp](../audit/check_P.cpp) 确认规范化为相同的 $7{,}215$ 个 $13$ 点类与 $112$ 个 $14$ 点类（无 $15$ 点类）；
3. [proof/inspect.py](../proof/inspect.py) 与 [proof/bounds/extra.py](../proof/bounds/extra.py) 以三角形支撑集界 $B_C \le Y + (n-|S|)q$、二部对侧 $K_4$ 容量界与单中心失败四元集扣减排除全部记录，证得对所有 $8 \le n \le 44$ 有 $A_C \ge \min\{\binom{n}{2}, B_C\}$。

对 $46 \le n \le 51$ 的窄范围 (7)，[audit/bipartite.cpp](../audit/bipartite.cpp)（[audit/bipartite.md](../audit/bipartite.md)）与 [search/extension.cpp](../search/extension.cpp) 分别从二分与非二分两条路线独立排除；[components/frontier.py](../components/frontier.py) 另用多分量支配 DP 核验分量阶不超过 $12$ 的图类。

## 8. $45$ 阶全部 $112$ 个最小反例的分类

取 $n = 45, \mu_{45} = 0$，[search/minimal.cpp](../search/minimal.cpp) 在 $k \ge 14$ 仅余 $(14, 25, 25)$（已由 `focus14` 排除）， $k = 13$ 亦已排除。 $k \le 12$ 仅余统计型 $(11, 4, 0, 158, 139, 24, 25)$。[search/eleven.cpp](../search/eleven.cpp) 导出全部 $36$ 条记录（[build/cores11.txt](../build/cores11.txt)），[search/classify.py](../search/classify.py) 逐一验证均同构于 $D$（与 `audit/classes11.txt` 计数 $1$ 一致）。

$D$ 贡献 $A_D = 974$，余下 $34$ 点预算上限 $L \le 15$。若另有分量 $p_F > 0$ 则 $A_F \ge (45 - 16)p_F = 29 > 15$ 矛盾，故其余非平凡分量必有 $p_F = 0$，恰为 $13$ 种完全图与完全二部图 $\mathcal{I}$，对 $c_3, c_4, c_5$ 贡献为零。由此损失为 $L$（ $11 \le L \le 15$，谷深 $16 - L$）的无标号反例类数为
$$
[x^{34} y^L] \left(\sum_{r=0}^{34} x^r y^{\binom{r}{2}}\right) \prod_{i \in \mathcal{I}} \bigl(1 - x^{|V(F_i)|} y^{\ell(F_i)}\bigr)^{-1},
$$
与递归枚举及逐图逆向染色检验一致，给出谷深 $1, 2, 3, 4, 5$ 的类数依次为 $61, 32, 13, 5, 1$，共 $112$ 个同构类（证书见 [build/minimal45.json](../build/minimal45.json)，索引见 [search/CLASSES.md](../search/CLASSES.md)），谷深 $5$ 唯一由 $D \sqcup 11 P_3 \sqcup K_1$ 达到。 $\square$

## 9. 开放问题

1. **不限补图最大度时的全局最小阶**：已知 $17$ 阶非单峰反例，补图最大度为 $7$ [6] 与 $8$ [7]，不限补图最大度时的全局最小阶仍开放。
2. **更高补图最大度 $f(d)$（ $d \ge 5$ ）**：确定 $d \ge 5$ 的最小阶 $f(d)$ 及 $n \ge 52$ 时 $M(n)$ 的渐近行为。
3. **下界 $f(4) \ge 45$ 的 Lean 4 形式化**：将第 7 节的点对图剪枝下探至 $k = 11, 12$，从而在 Lean 4 中完成 $f(4) = 45$ 的完整形式化证明。

## 参考文献

1. K. Boyer, B. Brimkov, S. English, D. Ferrero, A. Keller, R. Kirsch, M. Phillips, and C. Reinhart, *The zero forcing polynomial of a graph*, [arXiv:1801.08910v1](https://arxiv.org/abs/1801.08910) (2018).
2. K. Boyer, B. Brimkov, S. English, D. Ferrero, A. Keller, R. Kirsch, M. Phillips, and C. Reinhart, *The zero forcing polynomial of a graph*, Discrete Applied Mathematics **258** (2019), 35–48, [doi:10.1016/j.dam.2018.11.033](https://doi.org/10.1016/j.dam.2018.11.033).
3. T. Newton and B. Brimkov, *Zero forcing is not unimodal*, [arXiv:2611.11352v1](https://arxiv.org/abs/2611.11352) (2026).
4. P. Graham, *A graph whose zero-forcing polynomial is not unimodal*, [hexagon:2611.00868v1](https://hexagonmath.org/pdf/2611.00868v1) (2026).
5. SCOPE, *An eighteen-vertex zero-forcing non-unimodality witness*, GitHub 仓库 `SCOPE-Science/SCOPE2026`（[2026 年 11 月 22 日](https://github.com/SCOPE-Science/SCOPE2026/blob/main/2026/11/22/an-eighteen-vertex-zero-forcing-nonunimodality-witness-and-a-per--8c1a5515407e/RESULT.md)）。
6. FlareZ123, *Zero-forcing non-unimodal minimum experiments*, GitHub 仓库 `FlareZ123/sniper`，提交 [`f2d61f6b90baf011c5a8b243ce0df8a73f6ecd31`](https://github.com/FlareZ123/sniper/commit/f2d61f6b90baf011c5a8b243ce0df8a73f6ecd31)（2026 年 12 月 1 日）。
7. A. Kishore, *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*, [arXiv:2612.21558v1](https://arxiv.org/abs/2612.21558) (2026)；仓库 [Invictine/zero-forcing-g25](https://github.com/Invictine/zero-forcing-g25)。
8. Destopirow 等, *Non-unimodal zero forcing polynomials with complement maximum degree four*, GitHub 仓库 `Destopirow/open-math-notes`，提交 [`8679ca23947045220d2eb2d853343385f20fcd60`](https://github.com/Destopirow/open-math-notes/commit/8679ca23947045220d2eb2d853343385f20fcd60)（2026 年 12 月 16 日）。
9. The Omega Institute (trureturing), *First log-concavity failure for a subcubic complement*, [trureturing.org](https://www.trureturing.org/research/kishore-2026-subcubic-zero-forcing-minimum/)（2026 年 12 月 16 日更新）。
