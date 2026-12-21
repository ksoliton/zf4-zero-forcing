# ZF4 查新与归属核对

## 2026 年 12 月 22 日补正　公开仓库中的直接先例

本次补查扩展到 GitHub 的公开提交、代码、仓库说明和问题记录，同时复核 arXiv、正文检索和 MathWorld。关键词覆盖普通零强制多项式、零迫多项式、四度补图、单峰性、极小阶、Fano 平面以及词形变体。此前的查新漏掉了下述直接相关工作。这里按结论和方法分别列出，不主张首创。

| 已有公开结果 | 与本项目的关系 |
|---|---|
| [德谬蕾团队 12 月 16 日的原始提交](https://github.com/Destopirow/open-math-notes/commit/8679ca23947045220d2eb2d853343385f20fcd60)及[四度构造证明](https://github.com/Destopirow/open-math-notes/blob/main/zero-forcing-complement-degree/PROOF.md) | 给出每个 $n\ge75$ 的四度补图反例，结合 Kishore 定理 1，度数阈值 4 已有公开先例。其[说明](https://github.com/Destopirow/open-math-notes/blob/main/zero-forcing-complement-degree/README.md)明确未确定最小阶。完整 Fano 非关联图及参数 $(364,392,42,56)$ 与本项目极值比示例和最大谷深渐近下界中用的基础块相同。 |
| [FlareZ123 团队 12 月 1 日的十七点构造](https://github.com/FlareZ123/sniper/blob/main/problems/zero-forcing-nonunimodal-minimum/im-results/seventeen-vertex-join-agent3.md)及[原始提交](https://github.com/FlareZ123/sniper/commit/f2d61f6b90baf011c5a8b243ce0df8a73f6ecd31) | 按补图边表复算，最大度恰为 7，给出 $f(7)\le17$。其 $(c_2,c_3)=(133,590)$，与本项目的 $(135,616)$ 不同。两图不同构，上界相同。文中已有一般分量计数公式。 |
| [FlareZ123 团队分量枚举与支配动态规划](https://github.com/FlareZ123/sniper/blob/main/problems/zero-forcing-nonunimodal-minimum/im-results/exact-join-class-and-order11-exclusion-agent3.md) | 已按补图分量对两个系数差的贡献做支配筛选及动态规划，报告每个补图分量至多十点的图类首次在 17 点不单峰。该限制与最大度至多四不同。这里未重跑对方的整套枚举。 |
| [SCOPE 11 月 22 日的十八点见证](https://github.com/SCOPE-Science/SCOPE2026/blob/main/2026/11/22/an-eighteen-vertex-zero-forcing-nonunimodality-witness-and-a-per--8c1a5515407e/RESULT.md) | 按分块邻接重建后，补图最大度恰为 7，三项系数为 $680>678<690$。 |

[本地复算脚本](check_prior.py)由公开的构造描述重建图。它对两个 14 点核心、17 点图及 18 点图穷尽所有初始着色，并用逆向生成独立核对。75 点和 81 点图用逆向生成与分量公式核对。脚本无第三方依赖，执行 python audit/check_prior.py 即可得到[复算日志](check_prior.log)。公开研究笔记中的构造可逐图检验，其全面性主张仍各有范围。

**本轮仍未检出的结论。** 在核查来源中，没有找到同一 45 点四度构造、排除 44 点及以下全部四度图的证明、112 个最小同构类的分类，或按补图最大度恰为 $d$ 的完整精确值表。对不限度数的最小阶，[Kishore 定理 2](https://arxiv.org/html/2612.21558v1)和[该作者代码说明](https://github.com/Invictine/zero-forcing-g25/blob/main/structural-bounds/README.md)中的 17 是特定递归图类内的结论。查新范围不覆盖未公开手稿、私有仓库及未索引资料，不能据此确定优先权。

## 先前检索记录

检索日期为 2026 年 12 月 21 日。核对范围为公开网页、arXiv 摘要与正文、论文所指的公开仓库和可检索到的后续工作。检索词包括 “zero forcing polynomial”, “zero-forcing polynomial”, “non-unimodal”, “subquartic complement”, “maximum degree four complement”, “square of an 8-cycle”, “unimodality”, “Kishore”, “2612.21558”, “zero forcing polynomial 45 52”，以及作者、文献题名和 GitHub 范围组合。没有验证所有未公开材料、非索引仓库、付费全文或完整的引用数据库。

## 原稿列举的文献

1. Boyer 等的 [arXiv 版本](https://arxiv.org/abs/1801.08910) 标明 2018-01-26 提交，列 v1，另有 [2019 年期刊版本](https://doi.org/10.1016/j.dam.2018.11.033)。[预印本全文](https://arxiv.org/pdf/1801.08910) 第 2 页 Definition 1 以初始蓝点数计数，第 20 页 Conjecture 1 提出单峰性。该预印本的 Question 1 涉及递推和分拆，引用编号时应注明版本。[期刊页面](https://www.sciencedirect.com/science/article/pii/S0166218X18306474) 把单峰性写成提问。未找到能直接核实为本题使用的作者代码仓库。
2. Newton 与 Brimkov 的 [arXiv 摘要](https://arxiv.org/abs/2611.11352) 只列 2026-11-08 的 v1。本次核对 [正文](https://arxiv.org/html/2611.11352v1) §2 Definition 2、Theorem 1、Corollary 1 和 §3 Question 2。其 $G_t$ 在固定十点块外，联结两组大小 $t$ 的独立集和一个大小 $t$ 的团，$t\ge24$ 给反例。因此补图含两个独立的 $K_t$ 分量，最大度为 $t-1$。82 点例与 §3 的 81 点例均有补图最大度 23。该文讨论了不限补图最大度的最小阶。未确认作者另附可复算仓库，未用第三方期刊预告作为定理来源。
3. Kishore 的 [arXiv 摘要](https://arxiv.org/abs/2612.21558) 只列 2026-12-14 的 v1。[正文](https://arxiv.org/html/2612.21558v1) 定理 1 处理 $\Delta(\bar G)\le3$，给出 $c_4\le c_3$ 和单峰性。§2 引理 3、4 已用成功开邻域、点对下影、中心重数与扩展重叠计数，定理 1 结尾已用孪生类排除较早谷底。四度时成功四元邻域的中心唯一性可由本项目的施力序列论证得到，见[总报告第 2 节](../REPORT.md)。§3 命题 5 的六点核心加匹配针对对数凹性。§4 引理 6 已给不交并及完全联结的四项多项式状态递推。§5 的 17 点见证为
   $$
   (P_7\sqcup K_1)\vee(K_1\sqcup K_{2,2,2,2}).
   $$
   补图中九点侧对应的单点与其余八点全邻，另一侧至多七度，所以 $\Delta(\bar G)=8$。定理 2 给出的 17 是按终端块阶数限定的递归类内极小值。

通过 GitHub 连接直接读取 Kishore 的 [仓库主页](https://github.com/Invictine/zero-forcing-g25/blob/main/README.md)、[复算说明](https://github.com/Invictine/zero-forcing-g25/blob/main/structural-bounds/README.md)、[输出](https://github.com/Invictine/zero-forcing-g25/blob/main/structural-bounds/results.txt)、[亚三次核验程序](https://github.com/Invictine/zero-forcing-g25/blob/main/structural-bounds/research/verify_zf_subcubic_proof.py)。四个文件当次返回的 Git blob 标识依次为

~~~text
10e44b4d059b4d040715b60cb62b8a1a65fc1245
ffc9dbaadffcf001bdb4a4f809c44ba626854b07
66cb9b9e0387d0f7a29a4a351f82b9e6f1102b6b
d75e21d8d44918c40a54d914663afed28ada28a9
~~~

仓库主页的旧 25 点例有十四点侧 $K_4\sqcup K_4\sqcup K_6$ 和十一点侧 $4K_2\sqcup K_3$，补图最大度为 10。其输出中 1 至 10 阶无标号亚三次图数依次为 $1,2,4,11,23,62,150,424,1165,3547$，逐阶等于本次独立增点枚举的最大度至多 4 图数减去最大度恰为 4 图数。未运行该作者全部 13 至 16 阶递归类穷举。作者说明原 12 阶全图统计缺少原始分片日志，本项目的下界完全不用该统计。

## 另检出的先例

* Graham 的 [73 点构造，Theorem 1](https://hexagonmath.org/pdf/2611.00868v1) 为 $(K_{32}\sqcup K_{33})\vee4K_2$。补图含完全二部图 $K_{32,33}$，最大度 33。该稿有 AI 辅助与未经同行审查的说明。[MathWorld 综述](https://mathworld.wolfram.com/ZeroForcingPolynomial.html) 也列出上述多种构造。
* 重要的相邻工作是 The Omega Institute 的 trureturing 项目 [First log-concavity failure for a subcubic complement](https://the-omega-institute.github.io/trureturing-mdbook/Problems/kishore-2026-subcubic-zero-forcing-minimum.html)，页面记录 2026-12-16 的更新和合并记录 9c126df。检索到的项目页面明确用九个 $P_3$ 加一个 $K_2$ 作填充，把亚三次补图的对数凹失败构造做到 35 点，并给出最小性说明。其 [分量计数](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts.html)、[合格点对图](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph.html)、[关联计数下界](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicIncidenceBounds.html) 与本项目有实质方法重叠。特别是使用含公共邻点的非孪生点对、将总问题归约到局部分量、点对图至多两支以及用 $P_3$ 提高 $c_2$ 均有公开先例。部分项目页面经网页检索可见而直接打开受限，未下载或重新运行其 Lean 证明。

## 可主张范围

本次检索未在上述来源定位到补图最大度恰为 4 时的 45 点见证、其十一点核心参数、$f(4)=45$ 的最小性证明，或工作稿中 $C_8^2$ 加匹配的全部精确公式。上述状态只能记录为本轮未检出相同结论，不能当作优先权证明。此前文献已有多项关键基础方法。若形成论文，宜把四度下的多中心处理、失败扩展计数、大分量排除和具体 45 点见证分别陈述，逐项标注手稿来源、计算覆盖、AI 辅助和独立验证范围。

## 2026 年 12 月 22 日补查

再次检索四度补图、45 点和 52 点相关关键词，未检出与这里相同的定理。[trureturing 的项目页面](https://www.trureturing.org/research/kishore-2026-subcubic-zero-forcing-minimum/)也直接列出了九条三点路径和一条边的 35 点构造，以及通过补图连通分量进行比较的思路。[AFTD 的 20 点例，第三节](https://rainwangphy.github.io/aftd-platform/blog/2026-11-11-op-1400/)给出 55 条补图边，其 15 号点在补图中与 10、11、12、13、14、16、17、18、19 相邻，补图最大度为 9，不能用作本题的更小见证。这些先例应和固定补图最大度为 4 的最小性问题分开引用。
