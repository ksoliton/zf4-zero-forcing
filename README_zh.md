# 补图最大度为 4 时具有非单峰零强制多项式的图的最小阶

[English](README.md) | 简体中文

论文与报告：[中文 LaTeX](paper/paper_zh.tex) · [中文 Markdown](paper/paper_zh.md) · [英文 LaTeX](paper/paper_en.tex) · [英文 Markdown](paper/paper_en.md) · [原始中文技术报告](REPORT.md) · [计算证据链](VERIFICATION.md)

## 概述

设 $G$ 为有限简单图，其补图 $H = \overline{G}$ 的最大度为 $4$。本文确定了零强制多项式 $Z_G(x) = \sum_{j=0}^{n} c_j(G) x^{n-j}$（ $c_j$ 计数成功的 $j$ 元初始白点集）非单峰时 $G$ 的最小阶数为 $45$，并给出了全部 $112$ 个非同构的 $45$ 阶最小反例。

上界 $f(4) \le 45$ 由一个在 Lean 4 中无外部依赖完成形式化验证的显式构造给出。最小阶下界 $f(4) \ge 45$ 通过两种计算方法验证（共用结构归约）：第一种方法结合连通分量枚举与圈秩界，第二种方法使用点对图的实现条件，并避免直接扫描全部 $13$ 阶分量。最小反例的分类由分量结构、对侧团引理（解析排除 $14$ 阶剩余候选）与超额损失生成函数给出，另以规范标号、独立度序列与连通点对图检验、独立枚举及逐图同构检查核验。本文同时确定了 $8 \le n \le 51$ 阶图在 $\Delta(H) = 4$ 条件下的最大谷深 $M(n) = \max_{\Delta(H)=4} \min\{c_2 - c_3,\, c_4 - c_3\}$（并对 $5 \le n \le 7$ 说明 $M(n) = 0$）。

## 主要结果

- **最小阶与最大谷深（定理 1.2）：** 记 $f(4)$ 为满足 $\Delta(\overline{G}) = 4$ 且 $Z_G(x)$ 非单峰的图的最小阶数，

$$
f(4) = 45, \qquad
M(n) =
\begin{cases}
0, & 8 \le n \le 44,\\
5, & n = 45,\\
n - 30, & 46 \le n \le 51.
\end{cases}
$$

  对所有 $n \le 44$ 且 $\Delta(\overline{G}) = 4$ 的图， $Z_G(x)$ 均单峰（对 $5 \le n \le 7$ 亦有 $M(n) = 0$）；对所有 $n \ge 45$ 皆存在非单峰反例。
- **$45$ 阶最小反例的完整分类（定理 1.3）：** $45$ 阶反例恰有 $112$ 个非同构图类，按谷深 $1, 2, 3, 4, 5$ 依次为 $61, 32, 13, 5, 1$ 类（[search/CLASSES.md](search/CLASSES.md)、[build/minimal45.json](build/minimal45.json)）。
- **共有 $11$ 阶核心与唯一谷深 $5$ 极值图（定理 1.3、定理 3.1）：** 所有最小反例的补图都含同一个 $11$ 阶二部非入射核心 $D$（由臂长为 $(1,1,3)$ 的唯一 $6$ 阶树构造，见 [components/TREE.md](components/TREE.md)）。 $45$ 阶唯一达到谷深 $5$ 的构造是 $H_{45} = D \sqcup 11 P_3 \sqcup K_1$，其补图 $G_{45} = \overline{H_{45}}$ 满足

$$
Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}.
$$

- **上界的 Lean 4 形式化验证（定理 1.4）：** $H_{45}$ 的构造、与 [search/witness45.json](search/witness45.json) 逐边一致、精确多项式 $Z_{G_{45}}(x)$ 及非单峰性均已在 Lean 4.37.1 中形式化验证（[lean/ZF4/Witness45.lean](lean/ZF4/Witness45.lean)）。

## 研究背景与相关工作

Boyer 等（2018、2019）引入零强制多项式 $Z_G(x)$ 并提出其是否恒单峰的问题。不限补图最大度为 4 的反例先后由 Newton 与 Brimkov（82 阶与 81 阶， $\Delta(\overline{G}) = 23$）、Graham（73 阶， $\Delta(\overline{G}) = 33$）、SCOPE（18 阶， $\Delta(\overline{G}) = 7$）、FlareZ123（17 阶， $\Delta(\overline{G}) = 7$）和 Kishore（25 阶与 17 阶， $\Delta(\overline{G}) = 10$ 与 $8$）给出。

Kishore（2026，定理 1）证明了 $\Delta(\overline{G}) \le 3$ 时 $Z_G(x)$ 必单峰。Destopirow 等（2026 年 12 月）利用打孔与完整 Fano 非关联图构造了所有 $n \ge 75$ 且 $\Delta(\overline{G}) = 4$ 的非单峰反例，结合 Kishore 的定理确定了补图最大度临界阈值为 4，同时未确定最小阶 $f(4)$。本文用到的多项基础方法有公开先例：白点集计数、邻域下影与孪生类归约见于 Kishore； $P_3$ 外部填充、补图分量分解与点对图双支关联界见于 trureturing 关于亚三次补图对数凹性失败的研究；按补图分量合并系数差的支配动态规划见于 FlareZ123。详细文献梳理与前人构造的本地复算见 [audit/literature.md](audit/literature.md) 与 [audit/check_prior.py](audit/check_prior.py)。

## 证明思路

1. **补图刻画与谷底条件（第 2 节）：** 在补图 $H = \overline{G}$（ $\Delta(H) \le 4$ ）中，单步施力要求除目标外的白点落于同一开邻域 $N_H(u)$，故 $j \ge 6$ 时 $c_j = 0$。中心重数上界保证每个成功四元开邻域有唯一中心，从而推出 $c_5 \le c_4$。结合孪生类计数得 $c_3 > 0$ 时 $c_0 \le c_1 \le c_2$，将非单峰性归约为 $c_2 > c_3 < c_4$，并直接排除 $n \le 7$。
2. **分量分解与外部最优成本（第 4 节）：** 对 $8 \le n \le 51$， $c_3, c_4, c_5$ 按 $H$ 的连通分量可加分解。由偶长游走可达性，分量 $C$ 之外的孪生与三元集总成本至少为 $\lfloor (n - |V(C)| + 1)/3 \rfloor$，由 $P_3$ 填充 $R_{n-k}$ 达到。任何正贡献分量（ $B_C > A_C$ ）必须满足 $A_C + \lfloor (n - k + 1)/3 \rfloor < \binom{n}{2} - \mu_n$。
3. **点对图与圈秩界（第 4–5 节）：** 记 $P$ 为成功邻域点对图、 $Q$ 为成功邻域三元集族，证明 $3A_C \ge \alpha(n)p$、 $A_C \ge (n-4)p - W_P + t + q$、 $B_C \le (n-3)q - \frac{1}{2}\sum_e \binom{q_e}{2}$ 与 $3q \le 4p$，并建立圈秩 $\nu$ 对应的三角形上界 $T(\nu)$。对分支度序列运行整数动态规划（`proof/branches.cpp`），在 $n = 45$ 采用极值阈值 $\mu_{45} = 5$（排除 $n \le 45$ 的全部 $k \ge 14$ 情形，并将 $46 \le n \le 51$ 压缩至 $k \in \{14, 15\}$、 $25 \le p \le 28$、 $\max(25, p-1) \le q \le 30$）。在 $n = 45$ 的分类阈值 $\mu = 0$ 下，独立筛选程序 `audit/degree_audit.cpp` 在 $k \ge 14$ 仅余单一二部 $(7,7)$ 拆分 $(19,25)/(6,0)$，可由对侧团引理（引理 5.2）直接解析排除。
4. **有限枚举与核验路线（第 6–7 节）：** $2 \le k \le 12$ 的连通分量（ $748{,}584$ 个统计型）由两套不同生成器（`components/catalog.cpp` 与 `audit/enumerate.cpp`）核对一致。路线一通过 $k = 13$ 分片扫描与 $k \in \{14, 15\}$ 窄范围扫描（`components/focus.cpp`）完成 $f(4) \ge 45$ 及 $n \le 51$ 的全部极值证明；路线二（`reproduce.py --minimum`）不依赖圈秩 DP 与 $k = 13$ 直接扫描，通过实现全部 $39{,}088$ 个候选点对图 $P$ 验证 $f(4) \ge 45$；此外，`reproduce.py --degree-audit` 结合 `audit/degree_audit.cpp`、引理 5.2 与 `audit/k13_connected.cpp` 复核 $n \le 45, \mu = 0$ 的 $k \ge 13$ 排除。
5. **$45$ 阶完整分类（第 8 节）：** 取分类阈值 $\mu = 0$ 后， $k \le 12$ 仅余单一统计型，其 $36$ 条生成记录全部显式同构于 $D$（与 `audit/classes11.txt` 计数 $1$ 一致）。其余 $34$ 个顶点的总损失上限为 $15$，由 $p_F > 0 \implies A_F \ge 29p_F \ge 29 > 15$ 迫使每个非平凡填充分量满足 $p_F = 0$（即最大度不超过 $4$ 的 $13$ 种完全图或完全二部图）。引入超额损失 $\delta(F) = 3\ell(F) - |V(F)|$ 可将计数化为一维生成函数手算得到 $112$ 类，另由 `audit/classification45.py` 逐图同构检验复核。

## 复现计算结果

全部计算均可离线运行，Python 仅依赖标准库，Lean 4 证明不依赖 Mathlib。详细环境说明、数据依赖顺序、资源占用及预期输出见 [REPRODUCIBILITY.md](REPRODUCIBILITY.md)。

- **环境要求：** Linux、macOS 或 Windows；Python 3.10+；支持 C++20 的编译器（`g++`、`clang++` 或 MSVC 2022）；形式化验证需 Lean 4.37.1（`lake`）。
- **本地实测耗时（8 核 Windows，Python 3.14.10，MSVC 19.44，Lean 4.37.1）：**

| 命令 | 验证范围 | 实测耗时 | 正常结束输出 |
|---|---|---:|---|
| `cd lean && lake build` | Lean 4 验证 $f(4) \le 45$、精确 $Z_{G_{45}}(x)$ 及公理依赖 | 约 7 秒 | `Build completed successfully (11 jobs).` |
| `python -m unittest discover -s tests` | 见证构造、小阶（ $n \le 7$ ）、112 类分类、链接与失败路径测试（含 `-O` ） | 约 9 秒 | `OK`（`Ran 37 tests`） |
| `python reproduce.py --degree-audit` | 独立度序列证书（ $n \le 45, \mu = 0$ ）、13 阶连通点对图验证与 112 类逐图同构检验 | 约 6 秒 | `Verified degree-sequence certificate (n<=45, mu=0), connected k=13 pair graphs, and 112 minimal classes.` |
| `python search/witness.py` | 对 $H^{(m)}$（ $n = 11..51$ ）与 $C_8^2$ 构造（ $n = 48..52$ ）逆向生成验证 | 约 2 秒 | `51 [1, 51, 1262, 1118, 1139, 362] 21` |
| `python audit/check45.py` | 对 $45$ 阶见证的全部 $\binom{45}{j}$（ $j \le 5$ ）白集逐个正向染色 | 约 12 秒 | `counts [1, 45, 979, 974, 989, 314]` |
| `python reproduce.py --minimum` | 从头按路线二验证 $f(4) = 45$（ $k \le 12$ + 点对图路线） | 约 2.5 分钟 | `Verified f(4)=45.` |
| `python reproduce.py --cross` | 全量复算路线一与路线二、度序列证书、 $M(n)$（ $8 \le n \le 51$ ）、112 类与二分/连通 $P$ 复核 | 约 5 分钟（8 核） | `Verified f(4)=45, all 112 minimal examples and the maxima at orders 8..51.` |

较大的可重算预计算表（`components/profiles10..12.txt`、`audit/classes10..12.txt`、`audit/audit10.txt`、`audit/independent_P.txt`）未放入 Git 主分支，另连同 `SHA256SUMS` 归档于 [GitHub Releases](https://github.com/ksoliton/zf4-zero-forcing/releases)（`zf4-precomputed-tables-v1.0.0.zip`）。运行 `python reproduce.py --cross` 直接从源码重算，不依赖下载压缩包。

## 形式化验证与核验范围

Lean 4 仅形式化验证了上界 $f(4) \le 45$ 与 $G_{45}$ 的精确零强制多项式；下界 $f(4) \ge 45$、112 个最小反例的分类以及 $8 \le n \le 51$ 的最大谷深由手算证明与可复现的 C++20/Python 计算给出。各计算路线共用第 2、4 节的数学归约，完整依赖与证书索引见 [VERIFICATION.md](VERIFICATION.md)。

| 结论 | 主要证明 | 补充核验 |
|---|---|---|
| $f(4) \le 45$ 与 $Z_{G_{45}}(x)$ | 显式构造、手算证明与 Lean 4.37.1（[Witness45.lean](lean/ZF4/Witness45.lean)） | 正向染色（[audit/check45.py](audit/check45.py)）与逆向生成（[search/witness.py](search/witness.py)） |
| $f(4) \ge 45$ | 分量归约、圈秩 DP 与 $k \le 13$ 枚举（路线一） | 点对图实现路线（路线二，`reproduce.py --minimum`，免 $k=13$ 扫描） |
| $11$ 阶核心唯一性 | $k \le 12$ 统计型枚举与 $36$ 条记录（[search/eleven.cpp](search/eleven.cpp)） | 规范标号（[audit/enumerate.cpp](audit/enumerate.cpp)，计数 $1$ ）与显式同构 |
| $14$ 阶候选排除（ $n = 45, \mu = 0$ ） | 精细度序列筛选（[audit/degree_audit.cpp](audit/degree_audit.cpp)）与引理 5.2 | 原始分片扫描（[components/focus.cpp](components/focus.cpp)） |
| $112$ 类完整分类 | 分量结构、双射证明与超额损失手算生成函数 | 独立状态扩展与逐图同构检验（[audit/classification45.py](audit/classification45.py)） |
| $8 \le n \le 51$ 的最大谷深 $M(n)$ | 结构界与有限枚举（`reproduce.py --cross`） | 二分矩阵枚举、连通 $P$ 实现与支配 DP |

编译 `lean/ZF4.lean` 会打印 `H45_matches_witness45Edges`、`witness45_exact_poly` 与 `exists_non_unimodal_maxDeg4_45` 的公理依赖；三者均仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，不含 `sorry`、`axiom` 或 `native_decide`。

## 仓库结构

```text
.
├── README.md, README_zh.md      # 中英文项目说明
├── REPRODUCIBILITY.md           # 环境要求、生成顺序与复现指南
├── VERIFICATION.md              # 完整计算证据链与依赖说明
├── CITATION.cff                 # 标准引用元数据
├── LICENSE                      # MIT 许可证
├── REPORT.md                    # 原始中文计算技术报告
├── reproduce.py                 # C++20/Python 全量复算脚本
├── paper/                       # 中英文论文（LaTeX 与 Markdown）
├── lean/                        # 独立 Lean 4.37.1 形式化证明（f(4) <= 45）
├── proof/                       # 圈秩 DP（branches.cpp）与路线二点对图证明
├── components/                  # 连通分量枚举（catalog.cpp）、focus、支配 DP、TREE.md
├── search/                      # 见证验证、112 类分类、CLASSES.md、witness45.json
├── audit/                       # 独立增点枚举、degree_audit、k13_connected、classification45
├── tests/                       # 独立 Python 回归与失败路径测试集
├── build/                       # 紧凑证书（minimal45.json、degree_audit_45.json、cores11.txt）与日志
└── logs/                        # 完整本地运行日志（logs/full.log）
```

## 研究透明度声明

Yuuki（`ksoliton`）在完成本研究时，使用 AI 工具辅助数学推导、程序实现与交叉验证。

Lean 4 内核已验证上界 $f(4) \le 45$ 的形式化证明。下界 $f(4) \ge 45$、最大谷深 $M(n)$ 与最小反例的分类结果由可复现的计算机辅助证明给出，目前尚未完全形式化。本研究尚未经同行评议。相关文献、方法来源及查新记录见[文献审计报告](audit/literature.md)。

## 引用

仓库提供标准引用文件 [CITATION.cff](CITATION.cff)。如需以 BibTeX 引用本仓库与手稿：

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

## 许可

本项目采用 [MIT 许可证](LICENSE)。
