# 45 点反例的全部 112 个同构类

每行以同一个 [十一点补图核心](../components/TREE.md) 为起点。将表中各分量与它不交并，再取补图即可得到原图。序号从 1 开始，与 [边表证书](../build/minimal45.json) 的 classes 数组顺序一致。

各图的 $c_0,c_1,c_3,c_4,c_5$ 固定为 $1,45,974,989,314$，白点数至少为 6 时计数为零。完整性证明见[总报告第 9 节](../REPORT.md)。

| 序号 | 谷深 | $c_2$ | 补图的其余 34 点 |
|---:|---:|---:|---|
| 1 | 5 | 979 | $11P_3 \sqcup K_{1}$ |
| 2 | 4 | 978 | $10P_3 \sqcup K_{2,2}$ |
| 3 | 4 | 978 | $10P_3 \sqcup 2K_{2}$ |
| 4 | 4 | 978 | $9P_3 \sqcup K_{1} \sqcup K_{2} \sqcup K_{2,2}$ |
| 5 | 4 | 978 | $9P_3 \sqcup K_{1} \sqcup 3K_{2}$ |
| 6 | 4 | 978 | $10P_3 \sqcup 2K_{1} \sqcup K_{2}$ |
| 7 | 3 | 977 | $10P_3 \sqcup K_{1,3}$ |
| 8 | 3 | 977 | $8P_3 \sqcup K_{2} \sqcup 2K_{2,2}$ |
| 9 | 3 | 977 | $8P_3 \sqcup 3K_{2} \sqcup K_{2,2}$ |
| 10 | 3 | 977 | $8P_3 \sqcup 5K_{2}$ |
| 11 | 3 | 977 | $7P_3 \sqcup K_{1} \sqcup 3K_{2,2}$ |
| 12 | 3 | 977 | $10P_3 \sqcup K_{1} \sqcup K_{3}$ |
| 13 | 3 | 977 | $9P_3 \sqcup K_{1} \sqcup K_{1,3} \sqcup K_{2}$ |
| 14 | 3 | 977 | $7P_3 \sqcup K_{1} \sqcup 2K_{2} \sqcup 2K_{2,2}$ |
| 15 | 3 | 977 | $7P_3 \sqcup K_{1} \sqcup 4K_{2} \sqcup K_{2,2}$ |
| 16 | 3 | 977 | $7P_3 \sqcup K_{1} \sqcup 6K_{2}$ |
| 17 | 3 | 977 | $8P_3 \sqcup 2K_{1} \sqcup 2K_{2,2}$ |
| 18 | 3 | 977 | $8P_3 \sqcup 2K_{1} \sqcup 2K_{2} \sqcup K_{2,2}$ |
| 19 | 3 | 977 | $8P_3 \sqcup 2K_{1} \sqcup 4K_{2}$ |
| 20 | 2 | 976 | $6P_3 \sqcup 4K_{2,2}$ |
| 21 | 2 | 976 | $9P_3 \sqcup K_{2,2} \sqcup K_{3}$ |
| 22 | 2 | 976 | $8P_3 \sqcup K_{1,3} \sqcup K_{2} \sqcup K_{2,2}$ |
| 23 | 2 | 976 | $9P_3 \sqcup K_{2} \sqcup K_{2,3}$ |
| 24 | 2 | 976 | $6P_3 \sqcup 2K_{2} \sqcup 3K_{2,2}$ |
| 25 | 2 | 976 | $9P_3 \sqcup 2K_{2} \sqcup K_{3}$ |
| 26 | 2 | 976 | $8P_3 \sqcup K_{1,3} \sqcup 3K_{2}$ |
| 27 | 2 | 976 | $6P_3 \sqcup 4K_{2} \sqcup 2K_{2,2}$ |
| 28 | 2 | 976 | $6P_3 \sqcup 6K_{2} \sqcup K_{2,2}$ |
| 29 | 2 | 976 | $6P_3 \sqcup 8K_{2}$ |
| 30 | 2 | 976 | $7P_3 \sqcup K_{1} \sqcup K_{1,3} \sqcup 2K_{2,2}$ |
| 31 | 2 | 976 | $8P_3 \sqcup K_{1} \sqcup K_{2,2} \sqcup K_{2,3}$ |
| 32 | 2 | 976 | $5P_3 \sqcup K_{1} \sqcup K_{2} \sqcup 4K_{2,2}$ |
| 33 | 2 | 976 | $8P_3 \sqcup K_{1} \sqcup K_{2} \sqcup K_{2,2} \sqcup K_{3}$ |
| 34 | 2 | 976 | $7P_3 \sqcup K_{1} \sqcup K_{1,3} \sqcup 2K_{2} \sqcup K_{2,2}$ |
| 35 | 2 | 976 | $8P_3 \sqcup K_{1} \sqcup 2K_{2} \sqcup K_{2,3}$ |
| 36 | 2 | 976 | $5P_3 \sqcup K_{1} \sqcup 3K_{2} \sqcup 3K_{2,2}$ |
| 37 | 2 | 976 | $8P_3 \sqcup K_{1} \sqcup 3K_{2} \sqcup K_{3}$ |
| 38 | 2 | 976 | $7P_3 \sqcup K_{1} \sqcup K_{1,3} \sqcup 4K_{2}$ |
| 39 | 2 | 976 | $5P_3 \sqcup K_{1} \sqcup 5K_{2} \sqcup 2K_{2,2}$ |
| 40 | 2 | 976 | $5P_3 \sqcup K_{1} \sqcup 7K_{2} \sqcup K_{2,2}$ |
| 41 | 2 | 976 | $5P_3 \sqcup K_{1} \sqcup 9K_{2}$ |
| 42 | 2 | 976 | $8P_3 \sqcup 2K_{1} \sqcup K_{1,3} \sqcup K_{2,2}$ |
| 43 | 2 | 976 | $9P_3 \sqcup 2K_{1} \sqcup K_{2,3}$ |
| 44 | 2 | 976 | $6P_3 \sqcup 2K_{1} \sqcup K_{2} \sqcup 3K_{2,2}$ |
| 45 | 2 | 976 | $9P_3 \sqcup 2K_{1} \sqcup K_{2} \sqcup K_{3}$ |
| 46 | 2 | 976 | $8P_3 \sqcup 2K_{1} \sqcup K_{1,3} \sqcup 2K_{2}$ |
| 47 | 2 | 976 | $6P_3 \sqcup 2K_{1} \sqcup 3K_{2} \sqcup 2K_{2,2}$ |
| 48 | 2 | 976 | $6P_3 \sqcup 2K_{1} \sqcup 5K_{2} \sqcup K_{2,2}$ |
| 49 | 2 | 976 | $6P_3 \sqcup 2K_{1} \sqcup 7K_{2}$ |
| 50 | 2 | 976 | $9P_3 \sqcup 3K_{1} \sqcup K_{2,2}$ |
| 51 | 2 | 976 | $9P_3 \sqcup 3K_{1} \sqcup 2K_{2}$ |
| 52 | 1 | 975 | $6P_3 \sqcup K_{1,3} \sqcup 3K_{2,2}$ |
| 53 | 1 | 975 | $7P_3 \sqcup 2K_{2,2} \sqcup K_{2,3}$ |
| 54 | 1 | 975 | $9P_3 \sqcup K_{1,3} \sqcup K_{3}$ |
| 55 | 1 | 975 | $4P_3 \sqcup K_{2} \sqcup 5K_{2,2}$ |
| 56 | 1 | 975 | $8P_3 \sqcup 2K_{1,3} \sqcup K_{2}$ |
| 57 | 1 | 975 | $7P_3 \sqcup K_{2} \sqcup 2K_{2,2} \sqcup K_{3}$ |
| 58 | 1 | 975 | $6P_3 \sqcup K_{1,3} \sqcup 2K_{2} \sqcup 2K_{2,2}$ |
| 59 | 1 | 975 | $7P_3 \sqcup 2K_{2} \sqcup K_{2,2} \sqcup K_{2,3}$ |
| 60 | 1 | 975 | $4P_3 \sqcup 3K_{2} \sqcup 4K_{2,2}$ |
| 61 | 1 | 975 | $7P_3 \sqcup 3K_{2} \sqcup K_{2,2} \sqcup K_{3}$ |
| 62 | 1 | 975 | $6P_3 \sqcup K_{1,3} \sqcup 4K_{2} \sqcup K_{2,2}$ |
| 63 | 1 | 975 | $7P_3 \sqcup 4K_{2} \sqcup K_{2,3}$ |
| 64 | 1 | 975 | $4P_3 \sqcup 5K_{2} \sqcup 3K_{2,2}$ |
| 65 | 1 | 975 | $7P_3 \sqcup 5K_{2} \sqcup K_{3}$ |
| 66 | 1 | 975 | $6P_3 \sqcup K_{1,3} \sqcup 6K_{2}$ |
| 67 | 1 | 975 | $4P_3 \sqcup 7K_{2} \sqcup 2K_{2,2}$ |
| 68 | 1 | 975 | $4P_3 \sqcup 9K_{2} \sqcup K_{2,2}$ |
| 69 | 1 | 975 | $4P_3 \sqcup 11K_{2}$ |
| 70 | 1 | 975 | $3P_3 \sqcup K_{1} \sqcup 6K_{2,2}$ |
| 71 | 1 | 975 | $7P_3 \sqcup K_{1} \sqcup 2K_{1,3} \sqcup K_{2,2}$ |
| 72 | 1 | 975 | $8P_3 \sqcup K_{1} \sqcup K_{1,3} \sqcup K_{2,3}$ |
| 73 | 1 | 975 | $9P_3 \sqcup K_{1} \sqcup K_{3,3}$ |
| 74 | 1 | 975 | $6P_3 \sqcup K_{1} \sqcup 3K_{2,2} \sqcup K_{3}$ |
| 75 | 1 | 975 | $9P_3 \sqcup K_{1} \sqcup 2K_{3}$ |
| 76 | 1 | 975 | $5P_3 \sqcup K_{1} \sqcup K_{1,3} \sqcup K_{2} \sqcup 3K_{2,2}$ |
| 77 | 1 | 975 | $6P_3 \sqcup K_{1} \sqcup K_{2} \sqcup 2K_{2,2} \sqcup K_{2,3}$ |
| 78 | 1 | 975 | $8P_3 \sqcup K_{1} \sqcup K_{1,3} \sqcup K_{2} \sqcup K_{3}$ |
| 79 | 1 | 975 | $3P_3 \sqcup K_{1} \sqcup 2K_{2} \sqcup 5K_{2,2}$ |
| 80 | 1 | 975 | $7P_3 \sqcup K_{1} \sqcup 2K_{1,3} \sqcup 2K_{2}$ |
| 81 | 1 | 975 | $6P_3 \sqcup K_{1} \sqcup 2K_{2} \sqcup 2K_{2,2} \sqcup K_{3}$ |
| 82 | 1 | 975 | $5P_3 \sqcup K_{1} \sqcup K_{1,3} \sqcup 3K_{2} \sqcup 2K_{2,2}$ |
| 83 | 1 | 975 | $6P_3 \sqcup K_{1} \sqcup 3K_{2} \sqcup K_{2,2} \sqcup K_{2,3}$ |
| 84 | 1 | 975 | $3P_3 \sqcup K_{1} \sqcup 4K_{2} \sqcup 4K_{2,2}$ |
| 85 | 1 | 975 | $6P_3 \sqcup K_{1} \sqcup 4K_{2} \sqcup K_{2,2} \sqcup K_{3}$ |
| 86 | 1 | 975 | $5P_3 \sqcup K_{1} \sqcup K_{1,3} \sqcup 5K_{2} \sqcup K_{2,2}$ |
| 87 | 1 | 975 | $6P_3 \sqcup K_{1} \sqcup 5K_{2} \sqcup K_{2,3}$ |
| 88 | 1 | 975 | $3P_3 \sqcup K_{1} \sqcup 6K_{2} \sqcup 3K_{2,2}$ |
| 89 | 1 | 975 | $6P_3 \sqcup K_{1} \sqcup 6K_{2} \sqcup K_{3}$ |
| 90 | 1 | 975 | $5P_3 \sqcup K_{1} \sqcup K_{1,3} \sqcup 7K_{2}$ |
| 91 | 1 | 975 | $3P_3 \sqcup K_{1} \sqcup 8K_{2} \sqcup 2K_{2,2}$ |
| 92 | 1 | 975 | $3P_3 \sqcup K_{1} \sqcup 10K_{2} \sqcup K_{2,2}$ |
| 93 | 1 | 975 | $3P_3 \sqcup K_{1} \sqcup 12K_{2}$ |
| 94 | 1 | 975 | $4P_3 \sqcup 2K_{1} \sqcup 5K_{2,2}$ |
| 95 | 1 | 975 | $8P_3 \sqcup 2K_{1} \sqcup 2K_{1,3}$ |
| 96 | 1 | 975 | $7P_3 \sqcup 2K_{1} \sqcup 2K_{2,2} \sqcup K_{3}$ |
| 97 | 1 | 975 | $6P_3 \sqcup 2K_{1} \sqcup K_{1,3} \sqcup K_{2} \sqcup 2K_{2,2}$ |
| 98 | 1 | 975 | $7P_3 \sqcup 2K_{1} \sqcup K_{2} \sqcup K_{2,2} \sqcup K_{2,3}$ |
| 99 | 1 | 975 | $4P_3 \sqcup 2K_{1} \sqcup 2K_{2} \sqcup 4K_{2,2}$ |
| 100 | 1 | 975 | $7P_3 \sqcup 2K_{1} \sqcup 2K_{2} \sqcup K_{2,2} \sqcup K_{3}$ |
| 101 | 1 | 975 | $6P_3 \sqcup 2K_{1} \sqcup K_{1,3} \sqcup 3K_{2} \sqcup K_{2,2}$ |
| 102 | 1 | 975 | $7P_3 \sqcup 2K_{1} \sqcup 3K_{2} \sqcup K_{2,3}$ |
| 103 | 1 | 975 | $4P_3 \sqcup 2K_{1} \sqcup 4K_{2} \sqcup 3K_{2,2}$ |
| 104 | 1 | 975 | $7P_3 \sqcup 2K_{1} \sqcup 4K_{2} \sqcup K_{3}$ |
| 105 | 1 | 975 | $6P_3 \sqcup 2K_{1} \sqcup K_{1,3} \sqcup 5K_{2}$ |
| 106 | 1 | 975 | $4P_3 \sqcup 2K_{1} \sqcup 6K_{2} \sqcup 2K_{2,2}$ |
| 107 | 1 | 975 | $4P_3 \sqcup 2K_{1} \sqcup 8K_{2} \sqcup K_{2,2}$ |
| 108 | 1 | 975 | $4P_3 \sqcup 2K_{1} \sqcup 10K_{2}$ |
| 109 | 1 | 975 | $9P_3 \sqcup 3K_{1} \sqcup K_{1,3}$ |
| 110 | 1 | 975 | $7P_3 \sqcup 3K_{1} \sqcup K_{2} \sqcup 2K_{2,2}$ |
| 111 | 1 | 975 | $7P_3 \sqcup 3K_{1} \sqcup 3K_{2} \sqcup K_{2,2}$ |
| 112 | 1 | 975 | $7P_3 \sqcup 3K_{1} \sqcup 5K_{2}$ |
