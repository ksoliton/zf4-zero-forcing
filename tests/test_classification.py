"""Independent verification of the 112 minimal counterexamples at n = 45."""
from collections import Counter
from itertools import combinations
import json
from math import comb
from pathlib import Path
import re
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "search"))
import witness as witness_mod


def bits_to_adj(bits, k=11):
    adj = [set() for _ in range(k)]
    for (u, v), b in zip(combinations(range(k), 2), bits):
        if b == "1":
            adj[u].add(v)
            adj[v].add(u)
    return adj


def classify_component(nodes, adj):
    """Classify a connected component on `nodes` as K_s, K_{a,b}, or 'core11'."""
    order = len(nodes)
    if order == 1:
        return "K1"
    if all(len(adj[v]) == order - 1 for v in nodes):
        return f"K{order}"
    # Check if complete bipartite
    first = next(iter(nodes))
    side_b = adj[first]
    side_a = nodes - side_b
    if all(adj[v] == side_b for v in side_a) and all(adj[v] == side_a for v in side_b):
        a, b = sorted((len(side_a), len(side_b)))
        return f"K{a},{b}"
    return f"other({order},{sum(len(adj[v]) for v in nodes) // 2})"


class TestClassification45(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((ROOT / "build" / "minimal45.json").read_text(encoding="ascii"))

    def test_36_core_isomorphisms(self):
        cores = (ROOT / "build" / "cores11.txt").read_text(encoding="ascii").splitlines()
        self.assertEqual(len(cores), 36)
        self.assertEqual(len(self.data["core_maps"]), 36)
        target = bits_to_adj(self.data["core11"])
        self.assertEqual(self.data["core11"], witness_mod.CORE11)

        for idx, (bits, entry) in enumerate(zip(cores, self.data["core_maps"])):
            self.assertEqual(bits, entry["bits"], f"Mismatch at core {idx}")
            perm = entry["to_core11"]
            self.assertEqual(sorted(perm), list(range(11)))
            src = bits_to_adj(bits)
            for u in range(11):
                for v in range(u + 1, 11):
                    self.assertEqual(
                        (v in src[u]),
                        (perm[v] in target[perm[u]]),
                        f"Invalid isomorphism at core {idx}",
                    )

    def test_generating_function_112_classes(self):
        # Independent generating-function calculation for the 13 packing components + r*K_1.
        packing_items = []
        for s in range(2, 6):
            packing_items.append((f"K{s}", s, comb(s, 2)))
        for a in range(1, 5):
            for b in range(a, 5):
                if (a, b) == (1, 1):
                    continue
                packing_items.append((f"K{a},{b}", a + b, comb(a, 2) + comb(b, 2)))
        self.assertEqual(len(packing_items), 13)

        dp = [[0] * 16 for _ in range(35)]
        for r in range(35):
            loss_r = comb(r, 2)
            if loss_r <= 15:
                dp[r][loss_r] = 1
        for _, size, loss in packing_items:
            for v in range(size, 35):
                for l in range(loss, 16):
                    dp[v][l] += dp[v - size][l - loss]

        self.assertEqual(dp[34], [0] * 11 + [1, 5, 13, 32, 61])
        self.assertEqual(sum(dp[34]), 112)

    def test_all_112_classes_distinct_valid_and_verified(self):
        classes = self.data["classes"]
        self.assertEqual(len(classes), 112)
        seen_multisets = set()
        margin_counts = Counter()

        for idx, rec in enumerate(classes):
            edges = [tuple(e) for e in rec["H_edges"]]
            self.assertEqual(len(edges), len(set(edges)))
            adj = [set() for _ in range(45)]
            for u, v in edges:
                self.assertTrue(0 <= u < v < 45)
                adj[u].add(v)
                adj[v].add(u)
            self.assertEqual(max(len(x) for x in adj), 4)

            # Decompose into connected components
            visited = set()
            comp_types = Counter()
            for v in range(45):
                if v in visited:
                    continue
                comp = {v}
                stack = [v]
                visited.add(v)
                while stack:
                    cur = stack.pop()
                    for nxt in adj[cur]:
                        if nxt not in visited:
                            visited.add(nxt)
                            comp.add(nxt)
                            stack.append(nxt)
                comp_types[classify_component(comp, adj)] += 1

            # Exactly one 11-vertex core (20 edges) plus valid filling
            self.assertEqual(comp_types.pop("other(11,20)", 0), 1, f"Missing core in class {idx}")
            self.assertEqual(dict(comp_types), rec["filling"])

            # Distinct multisets of non-isomorphic connected components => pairwise non-isomorphic
            sig = tuple(sorted(comp_types.items()))
            self.assertNotIn(sig, seen_multisets, f"Duplicate isomorphism class at {idx}")
            seen_multisets.add(sig)

            loss = rec["loss"]
            margin = rec["margin"]
            self.assertEqual(margin, 16 - loss)
            self.assertEqual(rec["c0_to_5"], [1, 45, 990 - loss, 974, 989, 314])
            margin_counts[margin] += 1

            # Verify exact zero forcing coefficients on the 45-vertex graph
            self.assertEqual(witness_mod.verify(45, edges), rec["c0_to_5"])

        self.assertEqual(dict(sorted(margin_counts.items())), {1: 61, 2: 32, 3: 13, 4: 5, 5: 1})
        depth5 = [r for r in classes if r["margin"] == 5]
        self.assertEqual(len(depth5), 1)
        self.assertEqual(depth5[0]["filling"], {"K1": 1, "K1,2": 11})

    def test_classes_md_matches_minimal45_json(self):
        md_lines = (ROOT / "search" / "CLASSES.md").read_text(encoding="utf-8").splitlines()
        rows = [line for line in md_lines if re.match(r"^\|\s*\d+\s*\|", line)]
        self.assertEqual(len(rows), 112)
        for idx, (row, rec) in enumerate(zip(rows, self.data["classes"]), start=1):
            cols = [c.strip() for c in row.strip("|").split("|")]
            self.assertEqual(int(cols[0]), idx)
            self.assertEqual(int(cols[1]), rec["margin"])
            self.assertEqual(int(cols[2]), rec["c0_to_5"][2])


if __name__ == "__main__":
    unittest.main()
