# 补图最大度为 4 时具有非单峰零强制多项式的图的最小阶

**作者：** Yuuki（`ksoliton`）  
**日期：** 2026 年 12 月 22 日  
**代码与形式化证明仓库：** <https://github.com/ksoliton/zf4-zero-forcing>  
**LaTeX 主版本：** [paper/paper_zh.tex](paper_zh.tex)

## 摘要

设 $G$ 为 $n$ 阶有限简单图， $H = \overline{G}$ 为其补图，记 $c_j(G)$ 为补集构成 $G$ 的标准零强制集的 $j$ 元初始白点集个数。 $G$ 的零强制多项式定义为 $Z_G(x) = \sum_{j=0}^{n} c_j(G) x^{n-j}$。Kishore（2026）证明了 $\Delta(H) \le 3$ 时 $Z_G(x)$ 必单峰；Destopirow 等（2026）构造了所有 $n \ge 75$ 且 $\Delta(H) = 4$ 的非单峰反例，但未确定最小阶。记 $f(4)$ 为满足 $\Delta(\overline{G}) = 4$ 且 $Z_G(x)$ 非单峰的图的最小阶数，定义谷深 $d(G) = \min\{c_2(G) - c_3(G),\, c_4(G) - c_3(G)\}$ 及最大谷深 $M(n) = \max_{\Delta(H)=4} d(\overline{H})$。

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
且对 $5 \le n \le 7$ 亦有 $M(n) = 0$。在 $n = 45$ 处，非单峰反例恰有 $112$ 个非同构图类。每个最小反例的补图都含同一个 $11$ 阶二部非入射核心 $D$（由臂长为 $(1,1,3)$ 的唯一 $6$ 阶树构造），其余 $34$ 个顶点由若干完全图、完全二部图与孤立点构成，总孪生点对损失不超过 $15$。利用超额损失 $\delta(F) = 3\ell(F) - |V(F)|$ 可将外围计数化为一维生成函数并手算得到全部 $112$ 类。达到最大谷深 $5$ 的同构类唯一，为 $H_{45} = D \sqcup 11 P_3 \sqcup K_1$，其补图 $G_{45} = \overline{H_{45}}$ 满足
$$
Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}.
$$

$G_{45}$ 的构造、精确多项式与上界 $f(4) \le 45$ 已在 Lean 4.37.1（[lean/ZF4/](../lean/ZF4/)）中无外部依赖地形式化验证。下界 $f(4) \ge 45$ 由结构归约结合两种 C++20/Python 计算方法验证； $45$ 阶分类与 $8 \le n \le 51$ 的最大谷深结合分量结构、二部图对侧团引理与有限枚举并经规范标号、独立度序列筛选及逐图同构检验核实。

## 1. 引言

本文所论图均为有限简单图。对 $n$ 阶图 $G = (V, E)$，记补图 $H = \overline{G}$。在 $G$ 上的标准零强制（zero forcing）过程中，顶点初始染为蓝色或白色；每步中，若蓝点 $u$ 在 $G$ 中恰有唯一白邻点 $v$，则 $u$ 将 $v$ 染为蓝色。若重复施力可使全图变蓝，则称初始蓝点集 $B \subseteq V$ 为零强制集，等价地称初始白点集 $W = V \setminus B$ *成功*。

**定义 1.1（零强制多项式与单峰性）。** 对 $0 \le j \le n$，记 $c_j = c_j(G)$ 为成功的 $j$ 元初始白点集个数，记 $z_k = z_k(G) = c_{n-k}(G)$ 为 $k$ 元零强制集个数。零强制多项式定义为
$$
Z_G(x) = \sum_{k=0}^{n} z_k x^k = \sum_{j=0}^{n} c_j x^{n-j}.
$$
非负整数序列 $(a_0, \dots, a_n)$ 称为*单峰*的（允许平峰），若存在 $r \in \{0, \dots, n\}$ 使 $a_0 \le \dots \le a_r \ge \dots \ge a_n$；等价地，不存在 $i < j < k$ 满足 $a_i > a_j < a_k$。逆序不改变单峰性。

Boyer 等 [1, 2] 引入 $Z_G(x)$ 并提出所有图的零强制多项式是否皆单峰的问题。此后多篇工作给出反例：Newton 与 Brimkov [3]（ $82$ 阶与 $81$ 阶， $\Delta(\overline{G})=23$）、Graham [4]（ $73$ 阶， $\Delta(\overline{G})=33$）、SCOPE [5]（ $18$ 阶， $\Delta(\overline{G})=7$）、FlareZ123 [6]（ $17$ 阶， $\Delta(\overline{G})=7$）以及 Kishore [7]（ $25$ 阶与 $17$ 阶， $\Delta(\overline{G})=10$ 与 $8$）。

另一方面，Kishore [7, 定理 1] 证明了 $\Delta(\overline{G}) \le 3$ 时 $Z_G(x)$ 必单峰（而该图类的对数凹性在 $35$ 阶已可失效 [9]）。结合 Destopirow 等 [8] 基于打孔及完整 Fano 非关联图给出的对所有 $n \ge 75$ 有效的 $\Delta(\overline{G}) = 4$ 非单峰构造，可知 $\Delta(\overline{G}) = 4$ 是单峰性失效的临界补图最大度。Destopirow 等未确定该条件下的最小阶。记图 $G$ 的*谷深*为
$$
d(G) := \min\{c_2(G) - c_3(G),\, c_4(G) - c_3(G)\},
$$
并定义
$$
f(4) := \min\bigl\{ |V(G)| : \Delta(\overline{G}) = 4 \text{ 且 } Z_G(x) \text{ 非单峰} \bigr\},\qquad
M(n) := \max_{\substack{|V(H)| = n \\ \Delta(H) = 4}} d(\overline{H}) \quad (n \ge 5).
$$
由命题 2.4，当 $\Delta(H) = 4$ 时， $Z_G(x)$ 非单峰当且仅当 $c_2 > c_3 < c_4$（即 $d(G) > 0$ ），因此 $M(n) > 0$ 等价于 $n$ 阶存在反例。对给定非负整数阈值 $\mu$，下文统一考察满足 $d(G) > \mu$ 的图类。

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

第 2–5 节的归约与组合引理以及第 8 节的 $112$ 类手算计数不依赖计算；各计算路线共用第 2、4 节的数学归约及 $k \le 12$ 统计型集合（后者由两套生成器逐项核对一致）。白点集计数、邻域下影与孪生类归约见 [7]； $P_3$ 外部填充、补图分量分解与点对图双支关联界见 [9]；按分量合并系数差的支配动态规划见 [6]。本研究使用 AI 工具辅助数学推导、编程与验证，尚未经同行评议，文献查新见 [audit/literature.md](../audit/literature.md)，完整证据链见 [VERIFICATION.md](../VERIFICATION.md)。

| 结论 | 主要证明 | 补充核验 |
|---|---|---|
| $f(4) \le 45$ 与 $Z_{G_{45}}(x)$ | 显式构造、手算证明与 Lean 4.37.1（[Witness45.lean](../lean/ZF4/Witness45.lean)） | 正向染色（[audit/check45.py](../audit/check45.py)）与逆向生成（[search/witness.py](../search/witness.py)） |
| $f(4) \ge 45$ | 分量归约、圈秩 DP 与 $k \le 13$ 枚举（路线一） | 点对图实现路线（路线二，`reproduce.py --minimum`，免 $k=13$ 扫描） |
| $11$ 阶核心唯一性 | $k \le 12$ 统计型枚举与 $36$ 条记录导出（[search/eleven.cpp](../search/eleven.cpp)） | 独立规范标号（[audit/enumerate.cpp](../audit/enumerate.cpp)，计数 1）与显式同构 |
| $14$ 阶候选排除（ $n=45, \mu=0$ ） | 精细度序列筛选（[audit/degree_audit.cpp](../audit/degree_audit.cpp)）与引理 5.2 | 原始 $k = 14$ 窄范围分片扫描（[components/focus.cpp](../components/focus.cpp)） |
| $112$ 类完整分类 | 分量结构、双射证明与超额损失手算生成函数 | 独立状态扩展、逐分量图同构与直接零强制（[audit/classification45.py](../audit/classification45.py)） |
| $M(n)$（ $46 \le n \le 51$ ） | 圈秩 DP 与 $k \in \{13, 14, 15\}$ 分片扫描 | 二分矩阵枚举（[audit/bipartite.cpp](../audit/bipartite.cpp)）、连通 $P$ 实现（[search/extension.cpp](../search/extension.cpp)）与支配 DP |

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

**命题 2.4（谷底充要条件）。** *设 $\Delta(H) \le 4$。(i) 孪生关系 $N_H(x)\setminus\{y\} = N_H(y)\setminus\{x\}$ 是等价关系；单点成功当且仅当在 $G$ 中非孤立，点对成功当且仅当均非孤立且不孪生。(ii) $Z_G(x)$ 非单峰当且仅当 $c_2 > c_3 < c_4$（即 $d(G) > 0$ ）。(iii) $n \le 7$ 时 $Z_G(x)$ 必单峰；特别地，对 $5 \le n \le 7$ 有 $M(n) = 0$。*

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

**注 3.2（ $6$ 阶树族中的唯一性）。** [components/TREE.md](../components/TREE.md) 给出了全部 $6$ 阶树及允许重边的 $2{,}991$ 个覆盖五边多重集的闭式计数，只有臂长为 $(1,1,3)$ 的树满足 $b_3 > b_2$。

**推论 3.3。** 取 $m = 34$（ $n = 45$ ）得 $H_{45} = D \sqcup 11 P_3 \sqcup K_1$，多项式为 $x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}$，谷深 $5$，证得 $f(4) \le 45$。对任意 $m \ge 34$， $c_4 - c_3 = m - 19 \ge 15 > 0$，且 $c_2 - c_3$ 自 $m = 34$ 处的 $5$ 起每步增量至少 $m - 14 \ge 20$，故所有 $n \ge 45$ 皆存在反例。对 $46 \le n \le 51$ 得 $M(n) \ge n - 30$；对 $8 \le n \le 44$ 取 $K_5 \sqcup (n-5)K_1$ 得 $M(n) \ge 0$。

### 3.1 Lean 4 形式化验证

[lean/ZF4/](../lean/ZF4/) 在不引入外部库的条件下于 Lean 4.37.1 中证明了定理 1.4（全量编译约 8 秒）：
- [Basic.lean](../lean/ZF4/Basic.lean)：定义简单图、补图、最大度、`ForceStep`/`CanForce`、`HasCard`、单峰性及通用引理；
- [Core11.lean](../lean/ZF4/Core11.lean)：构造核心 $D$，证明两侧刻画并在 `Fin 64` 与 `Fin 32` 上验证 $(a_3,a_4,a_5) = (158,139,42)$ 与 $(b_2,b_3,b_4) = (24,25,8)$；
- [Witness45.lean](../lean/ZF4/Witness45.lean)：构造 $H_{45}$，逐边证明与 [search/witness45.json](../search/witness45.json) 的 42 条边一致（`H45_matches_witness45Edges`），推出 `witness45_exact_poly` 与 `exists_non_unimodal_maxDeg4_45`。

## 4. 分量分解与点对图不等式

设 $8 \le n \le 51$ 且 $\Delta(H) \le 4$，于是 $G$ 无孤立点。对非平凡连通分量 $C$（阶 $k \ge 2$ ），记 $a_j(C)$ 为在 $\overline{C}$ 内可缩至至多一白点的 $j$ 元集数， $b_j(C)$ 为其中包含于某开邻域 $N_C(u)$ 者。记 $P_C$ 为 $C$ 的点对图（边为包含于某 $N_C(u)$ 的非孪生点对）， $Q_C$ 为包含于某 $N_C(u)$ 的可缩三元集族，并设 $\tau_C = \binom{k}{2} - a_2(C)$、 $p_C = |E(P_C)| = b_2(C)$、 $q_C = |Q_C| = b_3(C)$、 $A_C = a_3(C) + (n - k)p_C$、 $B_C = a_4(C) + (n - k)q_C$。

**命题 4.1（连通分量分解）与命题 4.2（外部最优填充界）。** *设 $H$ 有 $r$ 个孤立点及非平凡分量 $C_1, \dots, C_t$，则*
$$
c_2 = \binom{n}{2} - \binom{r}{2} - \sum_i \tau_{C_i},\qquad
c_3 = \sum_i A_{C_i},\qquad
c_4 = \sum_i B_{C_i},\qquad
c_5 = \sum_i \bigl(a_5(C_i) + (n - |V(C_i)|)b_4(C_i)\bigr).
$$
*对每个非平凡分量 $C$（阶 $k$ ），*
$$
c_2 - c_3 \le \binom{n}{2} - \tau_C - A_C - \left\lfloor \frac{n - k + 1}{3} \right\rfloor, \tag{1}
$$
*外部取 $R_{n-k}$ 取等。若 $d(G) > \mu$（ $\mu \ge 0$ 为给定整数阈值），每个正贡献分量（ $B_C > A_C$ ）必满足*
$$
B_C > A_C \qquad\text{且}\qquad A_C + \left\lfloor \frac{n - k + 1}{3} \right\rfloor < \binom{n}{2} - \mu. \tag{2}
$$

*证明。* $j \ge 3$ 时首步施力者所在分量含严格多数白点故唯一。其余任一 $s$ 阶非平凡分量的偶长游走可达图至多两支、至少 $s - 2$ 条边，从而 $\tau_F + A_F \ge \tau_F + p_F \ge s - 2 \ge s/3$（ $s \ge 3$ ）， $s=2$ 时 $\tau_F=1$，孤立点满足 $\binom{r}{2} \ge (r - 1)/3$，累加取上整得 (1) 与 (2)。 $\square$

**引理 4.3（ $p_F = 0$ 的外围分量刻画）。** *非平凡连通图 $F$ 满足 $p_F = 0$ 当且仅当 $F$ 为完全图或完全二部图。*

*证明。* 充分性显然（完全图全体构成单一孪生类；完全二部图两侧各自为孪生类，且 $K_{1,1} \cong K_2$ 重合）。反之设 $p_F = 0$，取 $v \in V(F)$ 及其孪生类 $T$。对任意 $u \in N_F(v)$ 及 $w \in N_F(u) \setminus \{v\}$，因 $v, w$ 共有邻点 $u$ 而 $p_F = 0$，必有 $w \in T$，故 $N_F(u) \subseteq T$。若 $T$ 含边，则 $T$ 为团且无边连向外部，由连通性 $F = T$ 为完全图（含 $K_2$ ）。若 $T$ 独立（含 $|T| = 1$ ），记 $S = N_F(v) \neq \emptyset$；由孪生性每个 $t \in T$ 满足 $N_F(t) = S$，且每个 $u \in S$ 邻接 $v$ 进而邻接整个 $T$，结合 $N_F(u) \subseteq T$ 得 $N_F(u) = T$，由连通性 $F$ 为 $T$ 与 $S$ 间的完全二部图。 $\square$

**引理 4.4（点对图支数）。** *若 $p_C > 0$，则 $P_C$ 无孤立点且有 $1$ 支或 $2$ 支，恰有 $2$ 支当且仅当 $C$ 二分；特别地 $k \le p_C + 2$。*

*证明。* 若 $v$ 在 $P_C$ 中孤立，引理 4.3 的同一论证给出 $C$ 为完全图或完全二部图（ $p_C = 0$，矛盾）；删去孪生边不改变连通性，故 $P_C$ 与偶长游走图同支。 $\square$

### 4.1 强化的点对图不等式

固定分量 $C$（ $p = |E(P_C)| > 0$ ），简记 $P = P_C$、 $Q = Q_C$、 $p = |E(P)|$、 $q = |Q|$。对 $v \in V(C)$，记 $d_v = \deg_P(v)$、 $h_v = |\{U \in Q : v \in U\}|$；记 $W_P = \sum_v \binom{d_v}{2}$、 $t$ 为 $P$ 中三角形数。对每条边 $e \in E(P)$，记 $q_e = |\{U \in Q : e \subset U\}|$， $\lambda_e = |\bigcap_{v \in e} N_C(v)| \in \{1, 2, 3\}$ 为中心数， $b_e$ 为使 $e \cup \{x\}$ 在 $G$ 中失败的扩张点 $x \in V(H) \setminus e$ 的个数， $r_e$ 为其中自身即为中心者（ $0 \le r_e \le \min(\lambda_e, b_e)$ ）。记 $F$ 为 $V(H)$ 中含至少一条 $P$ 边却失败的三元集数，拆分为落于某 $C$ 开邻域内的 $F_1$ 与不落于任何 $C$ 开邻域的 $F_2$。显然 $t \ge q$ 且 $\sum_e q_e = 3q$。

**命题 4.5（点对图不等式）。**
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

*证明。*
- **式 (3)：** 对每边固定中心 $u_e$ 扩张至少 $n - 5$ 个三元集，记三元集被命中 $a \in \{0,1,2,3\}$ 次。利用 $3 \ge a$、 $3 \ge 2a - \binom{a}{2}$、 $1 \ge a - \binom{a}{2}$ 与 $W_P \le 11p$ 即得。
- **式 (4)：** 含至少一条 $P$ 边的三元集由三项容斥计得 $(n - 2)p - W_P + t$，扣除失败集得 $A_C = (n - 2)p - W_P + t - F$。对 $e \in E(P)$ 及其中心 $u_1, \dots, u_{\lambda_e}$，每个失败扩张点 $x$ 必落于全部 $N_C[u_i]$ 中，故 $b_e \le 3$。在不交并 $\bigsqcup_{i=1}^{\lambda_e}(N_C(u_i) \setminus e)$（至多 $2\lambda_e$ 个位置）中，非中心失败点占 $\lambda_e(b_e - r_e)$ 位，中心失败点占 $(\lambda_e - 1)r_e$ 位，故
$$
q_e \le 2\lambda_e - \lambda_e b_e + r_e,\qquad 0 \le r_e \le \min(\lambda_e, b_e).
$$
逐项核对下表：

| $b_e$ | $q_e$ 上界（一般 $\lambda_e \le 3$ ） | $b_e / 2$ | $2 - q_e / 3$ 下界 | $q_e$ 上界（ $\lambda_e = 1$ ） | $(b_e + 1) / 2$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 6 | 0 | 0 | 2 | $1/2 \le 4/3$ |
| 1 | 4 | $1/2$ | $2/3$ | 2 | $1 \le 4/3$ |
| 2 | 2 | 1 | $4/3$ | 1 | $3/2 \le 5/3$ |
| 3 | 0 | $3/2$ | 2 | 0 | $2 \le 2$ |

按 $F = F_1 + F_2$ 拆写 $b_e = b_e^{(1)} + b_e^{(2)}$。落于开邻域的失败三元集因孪生传递性至少含两条 $P$ 边，故 $2F_1 \le \sum_e b_e^{(1)}$；不落于任何开邻域的失败三元集 $e \cup \{x\}$ 必满足 $x$ 为 $e$ 的唯一中心（从而 $\lambda_e = 1$ ），故 $b_e^{(2)} \le \mathbf{1}_{\lambda_e = 1}$ 且 $F_2 \le \sum_e b_e^{(2)}$，从而 $2F_2 \le \sum_e (b_e^{(2)} + \mathbf{1}_{\lambda_e = 1})$。相加得
$$
F \le \sum_e \frac{b_e + \mathbf{1}_{\lambda_e = 1}}{2} \le \sum_e \left(2 - \frac{q_e}{3}\right) = 2p - q,
$$
代入并由 $t \ge q$ 得 (4)。
- **式 (5)：** 对任意四元集 $W \subseteq V(H)$ 记 $a_W = |\{U \in Q : U \subset W\}| \in \{0,1,2,3,4\}$，由下表 $\mathbf{1}_{a>0} \le a - \frac{1}{2}\binom{a}{2}$ 恒成立：

| $a$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| $\mathbf{1}_{a>0}$ | 0 | 1 | 1 | 1 | 1 |
| $a - \frac{1}{2}\binom{a}{2}$ | 0 | 1 | $3/2$ | $3/2$ | 1 |

求和得 $\sum_W a_W = (n - 3)q$；两不同 $Q$ 成员同在某四元集内当且仅当交于唯一 $P$ 边 $e$ 且并集唯一，故 $\sum_W \binom{a_W}{2} = \sum_e \binom{q_e}{2}$，得 (5)。
- **式 (6)：** $h_v \le \min\{\binom{d_v}{2}, 12\} \le 2d_v$，求和得 $3q \le 4p$（在 Fano 平面非关联图 [8] 上 $p = 42, q = 56$ 取等）。 $\square$

若一支有 $u$ 个 $Q$ 成员且至多 $m'$ 条边可有 $q_e > 0$，凸性给出 $\sum \binom{q_e}{2} \ge L(3u, m') := m'\binom{\lfloor 3u/m' \rfloor}{2} + (3u \bmod m')\lfloor 3u/m' \rfloor$（ $u=0$ 取 $0$ ）。

## 5. 大分量（ $k \ge 14$ ）的圈秩界、精细筛选与解析排除

### 5.1 圈秩三角形上界

对圈秩 $\nu = e - s + c = \binom{z}{2} + b$（ $z \ge 1, 0 \le b < z$ ），定义 $K(\nu) = \binom{z}{3} + \binom{b}{2}$， $T(\nu) = \nu + K(\nu)$。

**引理 5.1。** *任意圈秩为 $\nu$ 的简单图 $\Gamma$（连通或不连通）至多有 $T(\nu)$ 个三角形。*

*证明。* 对非孤立点数归纳。删去孤立点不改变 $\nu$ 与三角形数；若无非孤立点， $\nu = 0, T(0) = 0$。否则取最小度点 $v$（度 $d \ge 1$ ），删去 $v$ 使所在分量 $C_v$ 裂成 $h \ge 1$ 块，邻点数 $d_1, \dots, d_h \ge 1$（ $\sum d_j = d$ ）。圈秩降为 $\nu' = \nu - a$（ $a = d - h \ge 0$ ）。令 $x_j = d_j - 1 \ge 0$，则 $\sum x_j = a$，丢失三角形至多 $\sum \binom{d_j}{2} = \frac{1}{2}(\sum x_j^2 + a) \le \binom{a + 1}{2}$。 $d = 1$ 时 $a = 0$ 且 $v$ 不在任何三角形中，由归纳假设即得。若 $d \ge 2$， $C_v$ 至少 $d + 1$ 点、每点度至少 $d$，故 $\nu \ge \nu(C_v) \ge \frac{(d-2)(d+1)}{2} + 1 = \binom{d}{2}$，从而 $d \le z$（ $z \ge 2$ ）且 $a \le d - 1 \le z - 1$。
- 若 $a \le b$，则 $\nu - a = \binom{z}{2} + (b - a)$ 为规范表示， $K(\nu) - K(\nu - a) - \binom{a}{2} = \binom{b}{2} - \binom{b-a}{2} - \binom{a}{2} = a(b - a) \ge 0$。
- 若 $a > b$，令 $m = z - 1$、 $u = a - b > 0$，则 $b' = m - u \in [0, m - 1]$ 且 $\nu - a = \binom{m}{2} + b'$ 为规范表示，利用 $\binom{z}{3} - \binom{m}{3} = \binom{m}{2}$ 得 $K(\nu) - K(\nu - a) - \binom{a}{2} = \binom{m}{2} - \binom{m-u}{2} + \binom{b}{2} - \binom{b+u}{2} = u(m - b - u) = (a - b)(z - 1 - a) \ge 0$。

故 $T(\nu) - T(\nu - a) \ge a + \binom{a}{2} = \binom{a + 1}{2}$，归纳完成。 $\square$

### 5.2 阈值约定、边支撑层界与分支 DP

本节以排除谷深超过已知目标值的图为目的。因此，在 $n = 45$ 时取阈值 $\mu = 5$。为分类全部非单峰反例，第 8 节将重新采用阈值 $\mu = 0$。

| 研究目标 | 阶数 | 阈值 $\mu$ | 对应程序 |
|---|---|---:|---|
| 排除最小反例（ $f(4) \ge 45$ ） | $14 \le n \le 44$ | 0 | [proof/branches.cpp](../proof/branches.cpp) |
| 证明 $45$ 阶最大谷深（ $M(45) \le 5$ ） | $n = 45$ | 5 | [proof/branches.cpp](../proof/branches.cpp) |
| 完整分类最小反例 | $n = 45$ | 0 | [search/minimal.cpp](../search/minimal.cpp)、[audit/degree_audit.cpp](../audit/degree_audit.cpp) |
| 证明 $46\text{--}51$ 阶最大谷深 | $46 \le n \le 51$ | $n - 30$ | `proof/branches.cpp --through-51` |

对 $P$ 的单支 $B$（ $s$ 点、 $m$ 边、 $u$ 个 $Q$ 成员），每条边 $xy \in E(B)$ 满足 $q_{xy} \le \min\{6, d_x - 1, d_y - 1\}$。记 $S_j = \{v \in V(B) : d_v \ge j\}$（ $j = 2, \dots, 7$ ）、 $v_j = |S_j|$、 $h_j = \sum_{v \in S_j} d_v$，分层求和得 $3u \le \sum_{j=2}^{7} |E(B[S_j])|$；当 $S_j \neq \emptyset$ 时，将 $S_j$ 收缩为单点并删去内部边后在 $s - v_j + 1$ 个点上仍连通，故至少保留 $s - v_j$ 条边，得 $|E(B[S_j])| \le \min\{\binom{v_j}{2}, \lfloor h_j/2 \rfloor, m - s + v_j\}$（同类收缩界亦见 [proof/bounds/README.md](../proof/bounds/README.md) 与 [search/extension.cpp](../search/extension.cpp)）。

[proof/branches.cpp](../proof/branches.cpp) 按极值阈值（ $\mu_{45} = 5$ ）检验全部 $6{,}032{,}641$ 个分拆与 $173{,}914$ 个状态（[build/branches.log](../build/branches.log)）：

| 总阶 $n$ | 14–45 | 46 | 47 | 48 | 49 | 50 | 51 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 阈值 $\mu$ | 0（ $n \le 44$ ）/ 5（ $n = 45$ ） | 16 | 17 | 18 | 19 | 20 | 21 |
| 未排除状态数 | 0 | 1 | 3 | 6 | 9 | 15 | 22 |

所有 $46 \le n \le 51$ 的剩余状态皆满足
$$
k \in \{14, 15\},\quad 25 \le p \le 28,\quad \max(25, p - 1) \le q \le 30,\quad A_* \ge 1000. \tag{7}
$$

### 5.3 二部图对侧团下界与 $14$ 阶候选的解析排除

独立度频数筛选程序 [audit/degree_audit.cpp](../audit/degree_audit.cpp)（`--through 45`， $\mu = 0$， $7{,}296$ 个单支状态，证书见 [build/degree_audit_45.json](../build/degree_audit_45.json)）在 $13 \le k \le n \le 45$ 共保留 $31$ 组去重组合：其中 $k \ge 14$ 仅余唯一一组，即 $n = 45, k = 14, p = q = 25$ 的二部图拆分 $|X| = |Y| = 7$、 $(p_X, q_X) = (19, 25)$、 $(p_Y, q_Y) = (6, 0)$；另 $30$ 组在 $k = 13$（ $17$ 组二部、 $13$ 组单支连通 $P$ ）。

**引理 5.2（小侧二部图的对侧团下界）。** *设 $C$ 为最大度不超过 $4$ 的二部图，二部划分为 $X \cup Y$。令 $t$ 为 $Y$ 中度为 $4$ 的顶点在 $X$ 中生成的互异开邻域个数。则：*
*(i) $q_X \le 3t + |Y|$，从而 $t \ge t_0 := \max\{0,\, \lceil (q_X - |Y|)/3 \rceil\}$；*
*(ii) 若 $|X| \le 7$，则 $P_Y$ 含 $K_t$，故 $p_Y \ge \binom{t}{2} \ge \binom{t_0}{2}$；*
*(iii) 若 $|X| = 8$，则 $p_Y \ge \binom{t}{2} - \lfloor t/2 \rfloor \ge \binom{t_0}{2} - \lfloor t_0/2 \rfloor$。*

*证明。* (i) $t$ 个互异四元开邻域至多提供 $4t$ 个三元集（重复开邻域不增加新三元集），其余至少 $|Y| - |Y_4| \le |Y| - t$ 个度不超过 $3$ 的点各至多提供 $1$ 个，故 $q_X \le 4t + (|Y| - t) = 3t + |Y|$。(ii) 对这 $t$ 个互异四元开邻域各取一代表顶点构成 $R \subseteq Y$。 $R$ 中任意两点 $u, v$ 互不相邻且开邻域不同，故非孪生且可区分；当 $|X| \le 7$ 时 $|N_C(u) \cap N_C(v)| \ge 4 + 4 - |X| \ge 1$，故 $uv \in E(P_Y)$，得 $P_Y \supseteq K_t$ 与 $p_Y \ge \binom{t}{2} \ge \binom{t_0}{2}$。(iii) 当 $|X| = 8$ 时，两四元子集不交当且仅当互为补集，故不交对构成至多 $\lfloor t/2 \rfloor$ 条边的匹配，且 $t \mapsto \binom{t}{2} - \lfloor t/2 \rfloor$ 单调不减。 $\square$

**推论 5.3（ $14$ 阶剩余候选的解析排除）。** *$|X| = |Y| = 7$ 且 $\Delta(C) \le 4$ 时不可能同时有 $(p_X, q_X) = (19, 25)$ 与 $(p_Y, q_Y) = (6, 0)$。因而对 $n = 45, \mu = 0$，不存在满足 (2) 的 $k \ge 14$ 分量。*

*证明。* 引理 5.2(i)–(ii) 给出 $t_0 = \lceil (25 - 7)/3 \rceil = 6$，从而 $p_Y \ge \binom{6}{2} = 15 > 6$，矛盾。 $\square$

## 6. 有限分量穷举与主定理证明

[components/catalog.cpp](../components/catalog.cpp) 用 BFS 发现顺序、最大度字典序极大根签名与等价后续点前缀破对称覆盖全部 $\Delta(C) \le 4$ 连通图：

1. **$2 \le k \le 12$ 枚举：** 得到 $748{,}584$ 个统计型，与独立规范标号实现 [audit/enumerate.cpp](../audit/enumerate.cpp)（共 $7{,}643{,}971$ 个无标号连通图）逐项一致：

| $k$ | 生成记录 | 无标号连通图 | 统计型 | $\min_{8\le n\le 44,\, B_C>A_C}(A_C - \binom{n}{2})$ |
|---:|---:|---:|---:|---:|
| 2–7 | 895 | 461 | 417 | 无正贡献 |
| 8 | 5,508 | 1,929 | 1,604 | 67 |
| 9 | 47,127 | 12,207 | 8,520 | 45 |
| 10 | 467,082 | 89,402 | 42,596 | 59 |
| 11 | 5,164,310 | 739,335 | 167,958 | 4 |
| 12 | 62,824,516 | 6,800,637 | 527,489 | 115 |

[proof/small.py](../proof/small.py) 检验 $8 \le n \le 44$ 全有 $A_C \ge \binom{n}{2} + 4$。定义
$$
U_C(n) := \min\left\{\binom{n}{2} - \tau_C - A_C - \left\lfloor \frac{n - k + 1}{3} \right\rfloor,\; B_C - A_C\right\},
$$
则在 $45 \le n \le 51$ 上：

| $n$ | 45 | 46 | 47 | 48 | 49 | 50 | 51 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\min_{B_C > A_C} A_C$ | 974 | 998 | 1,022 | 1,046 | 1,070 | 1,094 | 1,118 |
| $\max_{B_C > A_C} U_C(n)$ | 5 | 16 | 17 | 18 | 19 | 20 | 21 |

2. **$k = 13$ 分片扫描：** 由凹性及 $3a_3(C) \ge 8p_C$、 $3A_C(51) \ge 122 p_C$ 得 $p_C \le 31$。八分片汇总（[build/scan13.log](../build/scan13.log)）共 $828{,}694{,}757$ 条记录（ $32{,}958{,}042$ 条满足 $p_C \le 31$， $12{,}472{,}280$ 条通过端点筛查），满足 $B_C > A_C$ 且 $A_C < \binom{n}{2}$ 者为 $0$。在 $k = 11, 12$ 上另对分片数 $1, 2, 3, 4, 5, 7, 8$ 核验了完全不变性。
3. **$k \in \{14, 15\}$ 窄范围扫描（7）：** [components/focus.cpp](../components/focus.cpp) 在 $k = 14$ 与 $k = 15$ 分别到达 $4{,}669{,}955$ 与 $35{,}093{,}942$ 个终态，命中皆为 $0$（在 $n = 45$ 分类中现作为推论 5.3 的独立计算复核； $46 \le n \le 51$ 极值证明仍使用该扫描）。

*定理 1.2 证明。* 任一谷深超过表 5.2 中目标阈值 $\mu_n$ 的图必含满足 (2) 的正贡献分量。第 5、6 节排除全部 $k \ge 13$。对 $k \le 12$： $n \le 44$ 有 $A_C > \binom{n}{2}$ 矛盾； $45 \le n \le 51$ 时每个正贡献分量皆有 $A_C \ge 974$，由 $2 \cdot 974 > \binom{51}{2}$ 知正贡献分量唯一，谷深至多 $U_C(n) \le \mu_n$，矛盾。 $\square$

## 7. 独立最小性路线与交叉核验

- **路线二（`python reproduce.py --minimum`，免圈秩 DP 与 $k=13$ 扫描，见 [proof/bounds/README.md](../proof/bounds/README.md)）：** [proof/bounds/degree.cpp](../proof/bounds/degree.cpp) 在 $13 \le k \le n \le 44$ 筛出 $1{,}923$ 条候选度序列（与 [audit/degrees.cpp](../audit/degrees.cpp) 一致）；[proof/shadow.cpp](../proof/shadow.cpp) 实现得 $39{,}088$ 条记录（经 [audit/realize.cpp](../audit/realize.cpp) 与 [audit/check_P.cpp](../audit/check_P.cpp) 确认规范化为相同的 $7{,}215$ 个 $13$ 点类与 $112$ 个 $14$ 点类）；[proof/inspect.py](../proof/inspect.py) 与 [proof/bounds/extra.py](../proof/bounds/extra.py) 排除全部记录。
- **$n \le 45$（ $\mu = 0$ ）的补充点对图路线（`python reproduce.py --degree-audit`）：** [audit/degree_audit.cpp](../audit/degree_audit.cpp) 的 $31$ 组去重留存中，唯一的 $k = 14$ 组合与全部 $17$ 组 $k = 13$ 二部组合均由引理 5.2 解析排除；对其余 $13$ 组 $k = 13$ 单支组合，[audit/k13_connected.cpp](../audit/k13_connected.cpp) 检验 $234{,}467$ 条度序列、实现全部 $645$ 条可行序列得 $57{,}059$ 张连通点对图（ $129$ 张通过容量初筛），经三角形支撑集界检验留存为 $0$。
- **$46 \le n \le 51$ 与小分量 DP：** [audit/bipartite.cpp](../audit/bipartite.cpp)（[audit/bipartite.md](../audit/bipartite.md)）、[search/extension.cpp](../search/extension.cpp) 与 [components/frontier.py](../components/frontier.py) 分别完成二分、非二分与多分量支配 DP 复核。

## 8. $45$ 阶全部 $112$ 个最小反例的分类

*定理 1.3 证明。*
1. **唯一核心 $D$：** 取 $n = 45, \mu = 0$，推论 5.3（并经 `focus14` 复核）排除 $k \ge 14$，第 6、7 节排除 $k = 13$。 $k \le 12$ 仅余统计型 $(11, 4, 0, 158, 139, 24, 25)$。唯一统计型本身不足以推出唯一同构类：[search/eleven.cpp](../search/eleven.cpp) 导出全部 $36$ 条记录（[build/cores11.txt](../build/cores11.txt)），[search/classify.py](../search/classify.py) 与 [audit/classification45.py](../audit/classification45.py) 逐一验证均同构于 $D$，且独立规范标号表 `audit/classes11.txt` 中该型同构类数恰为 $1$。故每个最小反例均含 $D$（ $A_D = 974, B_D = 989, \tau_D = 0$ ）。
2. **外围分量：** 余下 $34$ 点预算上限 $L \le 15$。若存在另一个满足 $p_F > 0$ 的非平凡分量 $F$，则由式 (3) 可得
$$
A_F \ge (45 - 16)p_F = 29p_F \ge 29 > 15,
$$
与剩余损失预算不超过 $15$ 矛盾。因此其余所有非平凡分量均满足 $p_F = 0$，由引理 4.3 恰为下表 $13$ 种分量 $\mathcal{I}$（ $K_{1,1} \cong K_2$ 仅计一次； $r$ 个孤立点整体损失 $\binom{r}{2}$ ）：

| 分量 $F$ | 顶点数 | 边数 | $\Delta(F)$ | 损失 $\ell(F)$ | 超额 $\delta(F) = 3\ell(F) - \lvert V(F) \rvert$ | 对 $c_3, c_4, c_5$ 贡献 |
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

3. **同构类双射与二元生成函数：** 上述 $13$ 种分量、 $K_1$ 与 $D$ 两两不同构，有限图由连通分量同构类多重集唯一确定且补图变换保持同构，故满足 $\sum |V(F_i)| m_i + r = 34$ 与 $L \le 15$ 的非负整数元组与 $45$ 阶反例同构类一一对应（系数 $(1, 45, 990 - L, 974, 989, 314)$，谷深 $16 - L$ ），类数为
$$
[x^{34} y^L] \left(\sum_{r=0}^{34} x^r y^{\binom{r}{2}}\right) \prod_{i \in \mathcal{I}} \bigl(1 - x^{|V(F_i)|} y^{\ell(F_i)}\bigr)^{-1}.
$$
4. **超额损失手算计数：** 令 $E = 3L - 34 = \delta(rK_1) + \sum m_F \delta(F) \le 11$，其中 $E \equiv 2 \pmod 3$、 $\delta(rK_1) = 3\binom{r}{2} - r$。对 $r = 0, 1, 2, 3$ 有 $\delta(rK_1) = 0, -1, 1, 6$， $r \ge 4$ 时 $\delta(rK_1) \ge 14 > 11$。因此 $E \ge -1$（即 $L \ge 11$ ），且 $L = 11$ 当且仅当 $r = 1$ 且全为 $P_3$，直接证明 $H_{45} = D \sqcup 11 P_3 \sqcup K_1$ 唯一。进一步，表末六种（ $\delta \ge 13$ ）均被排除；对任意合法的 $r \in \{0,1,2,3\}$ 与其余六种正超额分量（超额 $1, 2, 5, 6, 7, 12$ ）多重集，均满足 $|V(F)| \le 2\delta(F)$ 及 $r - 2\delta(rK_1) \le 3$，从而 $V_{\mathrm{non}\text{-}P_3} \le 2E + 3 \le 25 < 34$ 且 $3 \mid (34 - V_{\mathrm{non}\text{-}P_3})$，唯一确定 $m_{P_3} \ge 3$。于是对 $E \in \{-1, 2, 5, 8, 11\}$，
$$
N(E) = [t^E]\, \frac{t^{-1} + 1 + t + t^6}{(1-t)(1-t^2)(1-t^5)(1-t^6)(1-t^7)(1-t^{12})} = b_{E+1} + b_E + b_{E-1} + b_{E-6},
$$
其中 $(b_0, \dots, b_{12}) = (1, 1, 2, 2, 3, 4, 6, 8, 10, 12, 15, 18, 24)$。代入得 $N(-1) = 1$、 $N(2) = 5$、 $N(5) = 13$、 $N(8) = 32$、 $N(11) = 61$，合计 $112$ 类（证书见 [build/minimal45.json](../build/minimal45.json)，索引见 [search/CLASSES.md](../search/CLASSES.md)，并经 [audit/classification45.py](../audit/classification45.py) 逐图同构与直接零强制复核）。 $\square$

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
