"""Independent verification of the 11-vertex core D, the 45-vertex witness, and Theorem 3.1."""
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


def build_core11_from_tree():
    """Construct the 11-vertex bipartite non-incidence core D directly from the (1,1,3) tree."""
    x_verts = [0, 5, 6, 7, 8, 9]
    tree_edges = [(8, 9), (6, 7), (5, 9), (7, 8), (0, 9)]
    y_verts = [1, 2, 3, 4, 10]
    edges = []
    for y, te in zip(y_verts, tree_edges):
        for x in x_verts:
            if x not in te:
                a, b = (x, y) if x < y else (y, x)
                edges.append((a, b))
    edges.sort()
    return edges


def core_forward_parameters(edges):
    """Compute (a_0..a_5) and (b_0..b_5) on D via brute-force forward forcing over all 2^11 sets."""
    n = 11
    full = (1 << n) - 1
    h = [0] * n
    for u, v in edges:
        h[u] |= 1 << v
        h[v] |= 1 << u
    g = [full ^ h[i] ^ (1 << i) for i in range(n)]

    a = [0] * 6
    b = [0] * 6
    for start in range(1 << n):
        j = start.bit_count()
        if j > 5:
            continue
        w = start
        while w:
            progressed = False
            blue = full ^ w
            while blue:
                low = blue & -blue
                u = low.bit_length() - 1
                blue ^= low
                wn = g[u] & w
                if wn and (wn & (wn - 1)) == 0:
                    w ^= wn
                    progressed = True
                    break
            if not progressed:
                break
        if w == 0:
            a[j] += 1
            if any((start & nbrs) == start for nbrs in h):
                b[j] += 1
    return h, a, b


class TestWitness45(unittest.TestCase):
    def test_core11_matches_tree_json_and_lean(self):
        tree_core_edges = build_core11_from_tree()
        self.assertEqual(len(tree_core_edges), 20)

        # Match CORE11 bitstring in search/witness.py
        bits = "".join(
            "1" if e in set(tree_core_edges) else "0"
            for e in combinations(range(11), 2)
        )
        self.assertEqual(bits, witness_mod.CORE11)

        # Match search/witness45.json
        w45 = json.loads((ROOT / "search" / "witness45.json").read_text(encoding="utf-8"))
        self.assertEqual(w45["n"], 45)
        self.assertEqual(w45["core"], bits)
        self.assertEqual(len(w45["H_edges"]), 42)
        self.assertEqual([tuple(e) for e in w45["H_edges"][:20]], tree_core_edges)
        self.assertEqual(w45["c0_to_5"], [1, 45, 979, 974, 989, 314])

        # Match Lean 4 witness45Edges literal
        lean_src = (ROOT / "lean" / "ZF4" / "Witness45.lean").read_text(encoding="utf-8")
        match = re.search(r"def witness45Edges : List \(Nat × Nat\) :=\s*\[(.*?)\]", lean_src, re.S)
        self.assertIsNotNone(match)
        lean_edges = [list(map(int, p)) for p in re.findall(r"\((\d+),(\d+)\)", match.group(1))]
        self.assertEqual(lean_edges, w45["H_edges"])

    def test_core11_exact_parameters_by_brute_force(self):
        edges = build_core11_from_tree()
        h, a, b = core_forward_parameters(edges)
        self.assertEqual(max(x.bit_count() for x in h), 4)
        self.assertEqual(
            [h[v].bit_count() for v in [0, 5, 6, 7, 8, 9]],
            [4, 4, 4, 3, 3, 2],
        )
        self.assertEqual([h[v].bit_count() for v in [1, 2, 3, 4, 10]], [4, 4, 4, 4, 4])
        self.assertEqual(a, [1, 11, 55, 158, 139, 42])
        self.assertEqual(b[2:5], [24, 25, 8])

    def test_witness45_polynomial_and_family_formula(self):
        # Verify Theorem 3.1 for m = 0..40 (n = 11..51)
        for n in range(11, 52):
            m = n - 11
            edges = witness_mod.eleven(n)
            counts = witness_mod.verify(n, edges)
            expected = [
                1,
                n,
                comb(n, 2) - (m + 1) // 3,
                158 + 24 * m,
                139 + 25 * m,
                42 + 8 * m,
            ]
            self.assertEqual(counts, expected)
            if n == 45:
                self.assertEqual(counts, [1, 45, 979, 974, 989, 314])
                self.assertEqual(min(counts[2] - counts[3], counts[4] - counts[3]), 5)
            elif 46 <= n <= 51:
                self.assertEqual(min(counts[2] - counts[3], counts[4] - counts[3]), n - 30)

    def test_witness51_json_consistency(self):
        w51_s = json.loads((ROOT / "search" / "witness51.json").read_text(encoding="utf-8"))
        w51_c = json.loads((ROOT / "components" / "witness51.json").read_text(encoding="utf-8"))
        self.assertEqual(w51_s["n"], 51)
        self.assertEqual(w51_c["n"], 51)
        self.assertEqual(w51_s["c0_to_5"], [1, 51, 1261, 1260, 1428, 0])
        self.assertEqual(w51_c["c_by_whites"][:6], [1, 51, 1261, 1260, 1428, 0])
        self.assertTrue(all(x == 0 for x in w51_c["c_by_whites"][6:]))
        self.assertEqual(witness_mod.verify(51, [tuple(e) for e in w51_s["H_edges"]]), w51_s["c0_to_5"])


if __name__ == "__main__":
    unittest.main()
