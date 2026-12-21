# 补图最大度为 4 的非单峰零强制多项式的最小阶

**[English](README.md)** | **简体中文**

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.37.1%20内核证明%20f(4)%20%E2%89%A4%2045-brightgreen)](lean/ZF4/Witness45.lean)
[![Reproducible](https://img.shields.io/badge/C%2B%2B20%20%2F%20Python-一键复现%20f(4)%20%3D%2045-blue)](reproduce.py)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

> **正式数学论文（中文）：** [LaTeX (`paper/paper_zh.tex`)](paper/paper_zh.tex) · [Markdown (`paper/paper_zh.md`)](paper/paper_zh.md) · [详细技术报告 (`REPORT.md`)](REPORT.md)  
> **Formal Paper (English):** [LaTeX (`paper/paper_en.tex`)](paper/paper_en.tex) · [Markdown (`paper/paper_en.md`)](paper/paper_en.md)

---

## 主要结论

设 $G$ 为 $n$ 阶有限简单图，$H = \overline{G}$ 为其补图，$Z_G(x) = \sum_{j=0}^{n} c_j(G) x^{n-j}$ 为 $G$ 的标准零强制多项式（$c_j$ 按成功的 $j$ 元初始白点集计数）。Kishore（2026）证明，当 $\Delta(H) \le 3$ 时，$Z_G(x)$ 必为单峰多项式。[已有构造](audit/literature.md)给出了 $\Delta(H) = 4$ 时的非单峰反例。因此，补图最大度至少为 4 时，才可能出现反例。

记 $f(4)$ 为满足 $\Delta(\overline{G}) = 4$ 且 $Z_G(x)$ 不单峰的最小顶点数，定义最大谷深 $M(n) = \max_{\Delta(H) = 4} \min\{c_2 - c_3,\, c_4 - c_3\}$。本项目得到：

$$
f(4) = 45, \qquad
M(n) =
\begin{cases}
0, & 8 \le n \le 44,\\
5, & n = 45,\\
n - 30, & 46 \le n \le 51.
\end{cases}
$$

- **$n = 45$ 处完整分类：** $45$ 阶反例恰有 **112** 个非同构图类（按谷深 $1, 2, 3, 4, 5$ 依次为 $61, 32, 13, 5, 1$ 类；详见 [search/CLASSES.md](search/CLASSES.md) 与 [build/minimal45.json](build/minimal45.json)）。
- **唯一核心与唯一谷深 5 极值图：** 所有最小反例的补图都含同一个 $11$ 阶二部非入射核心 $D$（由臂长为 $(1,1,3)$ 的唯一 $6$ 阶树构造，见 [components/TREE.md](components/TREE.md)）。唯一达到最大谷深 $5$ 的构造是 $H_{45} = D \sqcup 11 P_3 \sqcup K_1$，其补图 $G_{45} = \overline{H_{45}}$ 满足：

$$
Z_{G_{45}}(x) = x^{45} + 45x^{44} + 979x^{43} + 974x^{42} + 989x^{41} + 314x^{40}.
$$

---

## 验证方法

| 结论 | 验证方式 | 入口文件 |
|---|---|---|
| **$f(4) \le 45$ 与精确多项式 $Z_{G_{45}}(x)$** | **Lean 4.37.1 内核形式化证明**（零第三方库、零 `sorry`、禁用 `native_decide`，仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`）+ 手算证明 + Python 逐集正向染色 | [`lean/ZF4/Witness45.lean`](lean/ZF4/Witness45.lean) |
| **结构归约与组合不等式**（$c_5 \le c_4$、谷底充要条件、最优填充界、点对图界、圈秩三角形界） | 完整人工可读证明 | [`paper/paper_zh.md`](paper/paper_zh.md) |
| **$f(4) \ge 45$（从而 $f(4) = 45$）** | **两条独立可复现 C++20/Python 路线**（路线一：圈秩 DP + $k \le 13$ 扫描；路线二：点对图实现，完全免去 $k=13$ 扫描） | `python reproduce.py --minimum` / `python reproduce.py --cross` |
| **$8 \le n \le 51$ 逐阶极值与 112 类分类** | C++20/Python 穷举 + 二分/非二分交叉验证 + 多分量支配 DP | `python reproduce.py --cross` |

> **研究透明度声明**
>
> Yuuki（`ksoliton`）在完成本研究时，使用 AI 工具辅助数学推导、程序实现与交叉验证。
>
> Lean 4 内核已验证上界 $f(4) \le 45$ 的形式化证明。下界 $f(4) \ge 45$ 和最小反例的分类结果均由可复现的计算机辅助证明给出（C++20 和 Python），尚未完全形式化。本研究尚未经同行评议。相关文献、方法来源及查新记录见[文献审计报告](audit/literature.md)。

---

## 快速复现与核验

### 1. Lean 4 内核核验上界 $f(4) \le 45$（约 8 秒，无需 Mathlib）

只需安装 [Lean 4.37.1](https://lean-lang.org/)：

```bash
cd lean
lake build
```

该命令编译 [`ZF4.Basic`](lean/ZF4/Basic.lean)、[`ZF4.Core11`](lean/ZF4/Core11.lean) 与 [`ZF4.Witness45`](lean/ZF4/Witness45.lean)，逐边验证与 [`search/witness45.json`](search/witness45.json) 全部 42 条边一致（`H45_matches_witness45Edges`），证明精确多项式（`witness45_exact_poly`）与 `exists_non_unimodal_maxDeg4_45`，并由 [`ZF4.lean`](lean/ZF4.lean) 输出公理依赖审计。

### 2. Python 独立核验 45 点反例（仅需标准库）

```bash
python search/witness.py      # 从空白集逆向生成全部成功白集
python audit/check45.py       # 对全部 C(45, j)（j <= 5）白集逐个正向染色
```

### 3. 重算 $f(4) = 45$、逐阶极值与全部 112 个最小反例

需要 Python 3.10+（仅用标准库）及支持 C++20 的编译器（`g++`、`clang++` 或 MSVC）：

```bash
python reproduce.py --cross     # 全量双路线证明 + 二分/非二分复核（8 核约 5 分钟）
python reproduce.py --minimum   # 仅通过路线二（点对图路线）证明最小阶 f(4) = 45
python reproduce.py             # 主证明（路线一）、逐阶谷深与 112 类分类
```

> **关于预计算大表：** 为保持 Git 主分支轻量，体积较大的可重算预计算表（`components/profiles10..12.txt`、`audit/classes10..12.txt`、`audit/audit10.txt`、`audit/independent_P.txt`）未放入主分支，而是连同 `SHA256SUMS` 打包发布在 [GitHub Releases](https://github.com/ksoliton/zf4-zero-forcing/releases)（`zf4-precomputed-tables-v1.0.0.zip`）。运行 `python reproduce.py --cross` 可直接从头重算，不依赖下载 Release 压缩包。

---

## 目录结构

```text
.
├── paper/              # 严格数学论文（中英文 LaTeX + Markdown）
│   ├── paper_zh.tex    #   中文论文 LaTeX 源码（XeLaTeX / ctexart）
│   ├── paper_zh.md     #   中文论文 Markdown 版（GitHub 原生公式渲染）
│   ├── paper_en.tex    #   英文论文 LaTeX 源码
│   └── paper_en.md     #   英文论文 Markdown 版
├── lean/               # 独立 Lean 4.37.1 形式化证明（f(4) <= 45，零 Mathlib）
│   └── ZF4/            #   Basic.lean, Core11.lean, Witness45.lean
├── proof/              # 圈秩 DP（branches.cpp）与路线二点对图证明（bounds/）
├── components/         # 小分量枚举（catalog.cpp）、focus14/15、支配 DP、TREE.md
├── search/             # 见证核验、112 类分类（classify.py）、CLASSES.md、witness45.json
├── audit/              # 独立增点枚举、二分/点对图审计与文献查新（literature.md）
├── build/              # 紧凑证书（minimal45.json、cores11.txt）与分阶段日志
├── logs/               # 本地完整运行日志（logs/full.log）
├── reproduce.py        # 一键全量重算入口
└── REPORT.md           # 原始中文研究技术总报告
```

---

## 引用格式

```bibtex
@misc{yuuki2026zf4,
  author       = {Yuuki (ksoliton)},
  title        = {The Minimum Order of a Non-Unimodal Zero Forcing Polynomial with Maximum Complement Degree Four},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/ksoliton/zf4-zero-forcing}},
  note         = {Computer-assisted proof with standalone Lean 4 kernel verification of $f(4) \le 45$}
}
```

## 开源许可

本项目采用 [MIT License](LICENSE) 开源许可。
