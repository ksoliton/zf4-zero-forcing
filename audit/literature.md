# 文献查新与研究归属记录（ZF4）

本文档记录与本项目（补图最大度为 4 时具有非单峰零强制多项式的图的最小阶）直接相关的已有文献、预印本与公开研究笔记，并明确区分前人已确定的结论、已公开的方法和本仓库给出的结果。历史查新记录均予保留。

## 1. 查新范围

- **2026 年 12 月 21 日初查**：检索公开网页、arXiv 摘要与全文、论文关联的公开代码仓库及可检索到的后续讨论。关键词包括 `zero forcing polynomial`、`zero-forcing polynomial`、`non-unimodal`、`subquartic complement`、`maximum degree four complement`、`square of an 8-cycle`、`unimodality`、`Kishore`、`2612.21558`、`zero forcing polynomial 45 52` 等组合。
- **2026 年 12 月 22 日补查与书目核对**：将检索扩展至 GitHub 公开提交、仓库说明与研究记录，复核 arXiv、正文检索与 MathWorld，关键词覆盖普通零强制多项式、零迫多项式、四度补图、单峰性、极小阶、Fano 平面及词形变体；同时对照原始文献核对了作者全名、题名、期刊卷期页码与 DOI。

## 2. 正式发表文献

1. **K. Boyer, B. Brimkov, S. English, D. Ferrero, A. Keller, R. Kirsch, M. Phillips, and C. Reinhart**, *The zero forcing polynomial of a graph*, Discrete Applied Mathematics **258** (2019), 35–48, DOI: [10.1016/j.dam.2018.11.033](https://doi.org/10.1016/j.dam.2018.11.033)（[ScienceDirect 页面](https://www.sciencedirect.com/science/article/pii/S0166218X18306474)）；对应预印本为 [arXiv:1801.08910v1](https://arxiv.org/abs/1801.08910)（2018-01-26 提交）。
   - 预印本第 2 页 Definition 1 按初始蓝点数定义零强制多项式，第 20 页 Conjecture 1 提出单峰性猜想（Question 1 讨论递推与分拆；引用编号须注明版本），期刊版将单峰性表述为开放问题。

## 3. 预印本与公开研究笔记

以下条目区分 arXiv / 开放平台预印本与 GitHub 公开研究笔记；所有条目均未假定已通过正式期刊同行评议。

### 3.1 预印本

1. **T. Newton and B. Brimkov**, *Zero forcing is not unimodal*, [arXiv:2611.11352v1](https://arxiv.org/abs/2611.11352)（2026-11-08 提交；核对 [HTML 正文](https://arxiv.org/html/2611.11352v1) §2 Definition 2、Theorem 1、Corollary 1 及 §3 Question 2）。
   - 构造无穷族 $G_t$（在固定 10 点块外联结两组大小为 $t$ 的独立集与一个大小为 $t$ 的团）， $t \ge 24$ 给出非单峰反例。其补图含两个独立 $K_t$ 分量，最大度为 $t - 1$；82 点与 §3 的 81 点反例补图最大度均为 23。文中同时讨论不限补图最大度时的最小阶问题。
2. **P. Graham**, *A graph whose zero-forcing polynomial is not unimodal*, [hexagon:2611.00868v1](https://hexagonmath.org/pdf/2611.00868v1)（2026 年 11 月）。
   - 给出 73 点构造 $(K_{32} \sqcup K_{33}) \vee 4K_2$，补图含 $K_{32,33}$，补图最大度为 33。该稿标注了 AI 辅助且未经同行评议。[MathWorld 综述](https://mathworld.wolfram.com/ZeroForcingPolynomial.html)亦收录了上述早期构造。
3. **A. Kishore**, *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*, [arXiv:2612.21558v1](https://arxiv.org/abs/2612.21558)（2026-12-14 提交；核对 [HTML 正文](https://arxiv.org/html/2612.21558v1) 及代码仓库 [Invictine/zero-forcing-g25](https://github.com/Invictine/zero-forcing-g25)）。
   - Theorem 1 证明 $\Delta(\overline{G}) \le 3$ 时 $c_4 \le c_3$ 且 $Z_G(x)$ 必然单峰。§2 Lemmas 3、4 已使用成功开邻域、点对下影、中心重数与扩展重叠计数；Theorem 1 结尾已用孪生类排除较早谷底。§3 Proposition 5 讨论亚三次补图的对数凹性；§4 Lemma 6 给出不交并与完全联结的四项状态递推。
   - §5 给出 17 点非单峰反例 $(P_7 \sqcup K_1) \vee (K_1 \sqcup K_{2,2,2,2})$，其补图最大度为 8；Theorem 2 的极小性结论 17 适用于按终端块阶数限定的递归图类。仓库主页另载有旧 25 点反例（ $\Delta(\overline{G}) = 10$ ）。
   - 2026-12-21 读取该仓库四个文件（`README.md`、`structural-bounds/README.md`、`structural-bounds/results.txt`、`structural-bounds/research/verify_zf_subcubic_proof.py`）时的 Git blob SHA 依次为：

   ```text
   10e44b4d059b4d040715b60cb62b8a1a65fc1245
   ffc9dbaadffcf001bdb4a4f809c44ba626854b07
   66cb9b9e0387d0f7a29a4a351f82b9e6f1102b6b
   d75e21d8d44918c40a54d914663afed28ada28a9
   ```

   - 其 `results.txt` 给出的 1 至 10 阶无标号亚三次图数（ $1,2,4,11,23,62,150,424,1165,3547$ ）与本仓库独立增点枚举中 $\Delta \le 4$ 与 $\Delta = 4$ 计数之差逐阶一致。本仓库下界证明不依赖该仓库数据。

### 3.2 GitHub 公开研究笔记与讨论记录

1. **Destopirow 团队（德谬蕾团队）**，[open-math-notes 提交 `8679ca2`](https://github.com/Destopirow/open-math-notes/commit/8679ca23947045220d2eb2d853343385f20fcd60)（2026-12-16；相关文件：`zero-forcing-complement-degree/PROOF.md` 与 `zero-forcing-complement-degree/README.md`）。
   - 利用 14 阶打孔 Fano 非关联图（配 30 条匹配边及孤立点）构造了每个 $n \ge 75$ 的 $\Delta(\overline{G}) = 4$ 非单峰反例，并用完整 Fano 非关联图（参数 $a_3 = 364, a_4 = 392, p = 42, q = 56$）给出 $n \ge 81$ 的反例。结合 Kishore Theorem 1，补图最大度临界阈值 $\Delta(\overline{G}) = 4$ 由此已获确立。其仓库说明明确指出尚未确定该条件下的最小阶 $f(4)$。
2. **FlareZ123 团队**，[sniper 提交 `f2d61f6`](https://github.com/FlareZ123/sniper/commit/f2d61f6b90baf011c5a8b243ce0df8a73f6ecd31)（2026-12-01；目录 `problems/zero-forcing-nonunimodal-minimum/im-results/`）。
   - 给出 17 点非单峰反例，补图最大度为 7，系数 $(c_0,\dots,c_7) = (1,17,133,590,573,598,269,38)$，与 Kishore 的 17 点例（ $\Delta(\overline{G}) = 8$ ）不同构；文中使用一般分量计数公式，并实现了按补图分量对系数差做支配筛选的动态规划（针对每个补图分量至多 10 点的图类，不对应最大度限制 $\Delta \le 4$）。
3. **SCOPE**，[SCOPE2026 记录（2026-11-22）](https://github.com/SCOPE-Science/SCOPE2026/blob/main/2026/11/22/an-eighteen-vertex-zero-forcing-nonunimodality-witness-and-a-per--8c1a5515407e/RESULT.md)。
   - 给出 18 点非单峰反例，补图最大度为 7，系数 $(c_0,\dots,c_7) = (1,18,146,680,678,690,345,58)$，谷底 $680 > 678 < 690$。
4. **The Omega Institute（trureturing）**，[First log-concavity failure for a subcubic complement](https://www.trureturing.org/research/kishore-2026-subcubic-zero-forcing-minimum/)（2026-12-16 更新，合并记录 `9c126df`；[项目文档页](https://the-omega-institute.github.io/trureturing-mdbook/Problems/kishore-2026-subcubic-zero-forcing-minimum.html)）。
   - 针对 $\Delta(\overline{G}) \le 3$ 时的对数凹性失败最小阶问题，用 $9P_3 \sqcup K_2$ 填充得到 35 点反例并给出最小性说明。其文档中的分量计数、合格点对图（至多两支）、关联计数下界及以 $P_3$ 提升 $c_2$ 的思路，与本项目方法有实质重叠。
5. **AFTD**，[20 点非单峰例（2026-11-11）](https://rainwangphy.github.io/aftd-platform/blog/2026-11-11-op-1400/)。
   - 补图含 55 条边，15 号点度为 9，故 $\Delta(\overline{G}) = 9$，不属于 $\Delta(\overline{G}) = 4$ 类。

## 4. 相关构造对照与本地复算

脚本 [`audit/check_prior.py`](check_prior.py) 根据上述公开描述独立重建了相关图，对两个 14 点 Fano 核心、FlareZ123 的 17 点图与 SCOPE 的 18 点图进行了全子集正向染色与逆向生成双重核对，对 75 点与 81 点图进行了逆向生成与分量公式核对，结果均与原公开系数一致（见 [`audit/check_prior.log`](check_prior.log)）。

| 来源 | 类型 | 阶数 $n$ | $\Delta(\overline{G})$ | 目标性质 | 复算状态 |
|---|---|---:|---:|---|---|
| Newton–Brimkov (2026) | arXiv 预印本 | 81, 82 | 23 | 非单峰 | 论文核对 |
| Graham (2026) | 预印本 | 73 | 33 | 非单峰 | 论文核对 |
| AFTD (2026) | 公开博文 | 20 | 9 | 非单峰 | 论文核对 |
| SCOPE (2026) | GitHub 笔记 | 18 | 7 | 非单峰 | `check_prior.py` 一致 |
| Kishore (2026) | arXiv 预印本 | 17, 25 | 8, 10 | 非单峰 | 论文核对 |
| FlareZ123 (2026) | GitHub 笔记 | 17 | 7 | 非单峰 | `check_prior.py` 一致 |
| Destopirow (2026) | GitHub 笔记 | $\ge 75$（及 $\ge 81$） | 4 | 非单峰 | `check_prior.py` 一致 |
| trureturing (2026) | 公开项目 | 35 | $\le 3$ | 非对数凹 | 文档核对 |
| 本项目（2026） | 本仓库 | 45（最小），全分类 112 类 | 4 | 非单峰 | Lean 4 上界 + C++20/Python 下界 |

## 5. 与本项目的关系

- **已有公开结果**： $\Delta(\overline{G}) \le 3$ 时的单峰性由 Kishore 证明； $\Delta(\overline{G}) = 4$ 存在非单峰反例（ $n \ge 75$ ）及补图最大度临界阈值 4 已由 Destopirow 结合 Kishore 确定；完整 Fano 非关联图及其参数 $(364, 392, 42, 56)$ 在 Destopirow 的构造中已出现。
- **已有公开方法**：白点集计数、成功开邻域下影与孪生类归约见于 Kishore； $P_3$ 外部填充、补图分量分解与点对图至多两支的结构分析见于 trureturing；按补图分量对系数差做支配动态规划见于 FlareZ123。
- **本轮未检出的结论**：在上述检索范围内，未找到与本项目相同的 45 阶四度构造（基于 $(1,1,3)$ 六点树的 11 阶二部核心 $D$）、排除全部 $n \le 44$ 且 $\Delta(\overline{G}) = 4$ 图的下界证明（ $f(4) = 45$ ）、 $n = 45$ 处全部 112 个最小反例的完整分类、 $8 \le n \le 51$ 的逐阶最大谷深 $M(n)$，以及对 45 阶反例的 Lean 4 形式化证明。

## 6. 检索方法与局限

本查新仅覆盖 2026 年 12 月 21–22 日可公开检索的 arXiv、网页与 GitHub 仓库记录，不覆盖未公开手稿、私有仓库、付费数据库或未被搜索引擎索引的资料。未检出相同结论不构成学术优先权证明。对 GitHub 仓库，凡查新时已记录精确提交哈希者（Destopirow `8679ca23947045220d2eb2d853343385f20fcd60`、FlareZ123 `f2d61f6b90baf011c5a8b243ce0df8a73f6ecd31`）与文件 blob 哈希者（Invictine 仓库四文件），均以永久标识留存；仅以分支路径记录者（SCOPE）标注原检索日期。

## 7. 参考文献

1. K. Boyer, B. Brimkov, S. English, D. Ferrero, A. Keller, R. Kirsch, M. Phillips, and C. Reinhart, *The zero forcing polynomial of a graph*, Discrete Applied Mathematics **258** (2019), 35–48, DOI: `10.1016/j.dam.2018.11.033`; preprint [arXiv:1801.08910v1](https://arxiv.org/abs/1801.08910) (2018).
2. T. Newton and B. Brimkov, *Zero forcing is not unimodal*, [arXiv:2611.11352v1](https://arxiv.org/abs/2611.11352) (2026).
3. P. Graham, *A graph whose zero-forcing polynomial is not unimodal*, [hexagon:2611.00868v1](https://hexagonmath.org/pdf/2611.00868v1) (2026).
4. A. Kishore, *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*, [arXiv:2612.21558v1](https://arxiv.org/abs/2612.21558) (2026); code repository [Invictine/zero-forcing-g25](https://github.com/Invictine/zero-forcing-g25).
5. Destopirow et al., *Non-unimodal zero forcing polynomials with complement maximum degree four* (public research note), GitHub repository `Destopirow/open-math-notes`, commit [`8679ca23947045220d2eb2d853343385f20fcd60`](https://github.com/Destopirow/open-math-notes/commit/8679ca23947045220d2eb2d853343385f20fcd60) (2026-12-16).
6. FlareZ123, *Zero-forcing non-unimodal minimum experiments* (public research notes), GitHub repository `FlareZ123/sniper`, commit [`f2d61f6b90baf011c5a8b243ce0df8a73f6ecd31`](https://github.com/FlareZ123/sniper/commit/f2d61f6b90baf011c5a8b243ce0df8a73f6ecd31) (2026-12-01).
7. SCOPE, *An eighteen-vertex zero-forcing non-unimodality witness*, GitHub repository `SCOPE-Science/SCOPE2026` ([2026-11-22 record](https://github.com/SCOPE-Science/SCOPE2026/blob/main/2026/11/22/an-eighteen-vertex-zero-forcing-nonunimodality-witness-and-a-per--8c1a5515407e/RESULT.md)).
8. The Omega Institute (trureturing), *First log-concavity failure for a subcubic complement*, [trureturing.org](https://www.trureturing.org/research/kishore-2026-subcubic-zero-forcing-minimum/) (updated 2026-12-16, merge `9c126df`).
9. AFTD, *OP-1400: A 20-vertex non-unimodal zero forcing polynomial*, [blog post](https://rainwangphy.github.io/aftd-platform/blog/2026-11-11-op-1400/) (2026-11-11).
