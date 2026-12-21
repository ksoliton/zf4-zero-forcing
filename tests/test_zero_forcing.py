"""Independent verification of zero forcing definitions, reductions, and small graphs."""
from itertools import combinations
from math import comb
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "search"))
import witness as witness_mod


def adj_from_edges(n, edges):
    h = [0] * n
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError(f"invalid edge {(u, v)}")
        if (h[u] >> v) & 1:
            raise ValueError(f"duplicate edge {(u, v)}")
        h[u] |= 1 << v
        h[v] |= 1 << u
    return h


def forward_zf_counts(n, h_adj):
    """Brute-force forward zero forcing over all 2^n initial white sets of G = comp(H)."""
    full = (1 << n) - 1
    g_adj = [full ^ h_adj[i] ^ (1 << i) for i in range(n)]
    counts = [0] * (n + 1)
    for start in range(1 << n):
        w = start
        while w:
            progressed = False
            blue = full ^ w
            while blue:
                low = blue & -blue
                u = low.bit_length() - 1
                blue ^= low
                white_nbrs = g_adj[u] & w
                if white_nbrs and (white_nbrs & (white_nbrs - 1)) == 0:
                    w ^= white_nbrs
                    progressed = True
                    break
            if not progressed:
                break
        if w == 0:
            counts[start.bit_count()] += 1
    return counts


def is_unimodal(seq):
    seen_drop = False
    for a, b in zip(seq, seq[1:]):
        if b < a:
            seen_drop = True
        elif b > a and seen_drop:
            return False
    return True


def count_pq_direct(n, h_adj):
    """Count p = b_2 and q = b_3 directly by forward forcing inside G = comp(H) (n >= 6)."""
    full = (1 << n) - 1
    g_adj = [full ^ h_adj[i] ^ (1 << i) for i in range(n)]

    def succeeds(mask):
        w = mask
        while w:
            progressed = False
            blue = full ^ w
            while blue:
                low = blue & -blue
                u = low.bit_length() - 1
                blue ^= low
                wn = g_adj[u] & w
                if wn and (wn & (wn - 1)) == 0:
                    w ^= wn
                    progressed = True
                    break
            if not progressed:
                return False
        return True

    pairs = set()
    triples = set()
    for u in range(n):
        nbrs = [v for v in range(n) if (h_adj[u] >> v) & 1]
        for a, b in combinations(nbrs, 2):
            pairs.add((1 << a) | (1 << b))
        for a, b, c in combinations(nbrs, 3):
            triples.add((1 << a) | (1 << b) | (1 << c))
    p = sum(1 for m in pairs if succeeds(m))
    q = sum(1 for m in triples if succeeds(m))
    return p, q


class TestZeroForcing(unittest.TestCase):
    def test_known_small_graphs(self):
        # Complete graph G = K_5 (H = 5 K_1): only empty and singleton white sets succeed.
        c = forward_zf_counts(5, [0] * 5)
        self.assertEqual(c, [1, 5, 0, 0, 0, 0])
        self.assertTrue(is_unimodal(c))

        # Empty graph G = 5 K_1 (H = K_5): only empty white set succeeds.
        h_k5 = adj_from_edges(5, list(combinations(range(5), 2)))
        c_empty = forward_zf_counts(5, h_k5)
        self.assertEqual(c_empty, [1, 0, 0, 0, 0, 0])

        # Path P_5 as G: zero forcing number is 1 (endpoints), so c_4 = 2.
        g_p5_edges = [(0, 1), (1, 2), (2, 3), (3, 4)]
        h_p5_edges = [e for e in combinations(range(5), 2) if e not in g_p5_edges]
        c_p5 = forward_zf_counts(5, adj_from_edges(5, h_p5_edges))
        self.assertEqual(c_p5[0], 1)
        self.assertEqual(c_p5[4], 2)
        self.assertEqual(c_p5[5], 0)

    def test_forward_matches_backward_on_audit_samples(self):
        # Cross-check independent forward forcing against search/witness.py backward engine
        # on all unlabeled Delta(H)=4 graphs of order 6 (60 graphs).
        lines = (ROOT / "audit" / "audit6.txt").read_text(encoding="ascii").splitlines()
        self.assertEqual(len(lines), 60)
        for line in lines:
            bits = line.split()[0]
            edges = [e for e, b in zip(combinations(range(6), 2), bits) if b == "1"]
            h = adj_from_edges(6, edges)
            fwd = forward_zf_counts(6, h)
            bwd = witness_mod.verify(6, edges)
            self.assertEqual(fwd[:6], bwd)
            self.assertEqual(fwd[6], 0)

    def test_small_orders_n5_to_n7_unimodal_and_M_zero(self):
        # Exhaustively verify Lemma 2.1, Prop 2.3 (c_5 <= c_4), Prop 2.4 (unimodal),
        # and M(n) = 0 over all unlabeled Delta(H)=4 graphs for n = 5, 6, 7.
        expected_counts = {5: 11, 6: 60, 7: 360}
        for n, count in expected_counts.items():
            lines = (ROOT / "audit" / f"audit{n}.txt").read_text(encoding="ascii").splitlines()
            self.assertEqual(len(lines), count)
            best = -10**9
            for line in lines:
                bits = line.split()[0]
                edges = [e for e, b in zip(combinations(range(n), 2), bits) if b == "1"]
                h = adj_from_edges(n, edges)
                self.assertEqual(max(x.bit_count() for x in h), 4)
                c = forward_zf_counts(n, h)
                # Lemma 2.1(ii) & (iii)
                for j in range(6, n + 1):
                    self.assertEqual(c[j], 0)
                for j in range(n):
                    self.assertLessEqual((j + 1) * c[j + 1], (n - j) * c[j])
                # Proposition 2.3 & Proposition 2.4(iii)
                self.assertLessEqual(c[5], c[4])
                self.assertLessEqual(c[4], c[3])
                self.assertTrue(is_unimodal(c))
                best = max(best, min(c[2] - c[3], c[4] - c[3]))
            self.assertEqual(best, 0)

    def test_center_multiplicity_bound_lemma_2_2(self):
        # Check |cap_{w in W} N_H(w)| <= Delta(H) - |W| + 1 on all order-6 Delta(H)=4 graphs.
        lines = (ROOT / "audit" / "audit6.txt").read_text(encoding="ascii").splitlines()
        for line in lines:
            bits = line.split()[0]
            edges = [e for e, b in zip(combinations(range(6), 2), bits) if b == "1"]
            h = adj_from_edges(6, edges)
            full = (1 << 6) - 1
            g = [full ^ h[i] ^ (1 << i) for i in range(6)]
            for mask in range(1, 1 << 6):
                j = mask.bit_count()
                if j < 2:
                    continue
                common = full
                m = mask
                while m:
                    low = m & -m
                    common &= h[low.bit_length() - 1]
                    m ^= low
                if common.bit_count() <= 5 - j:
                    continue
                # Must fail to force
                w = mask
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
                self.assertNotEqual(w, 0)

    def test_fano_non_incidence_ratio_sharpness(self):
        # Complement of Fano plane incidence graph: 14 vertices, 4-regular bipartite, p=42, q=56.
        edges = [
            (i, 7 + j)
            for i in range(7)
            for j in range(7)
            if (j - i) % 7 not in (0, 1, 3)
        ]
        h = adj_from_edges(14, edges)
        self.assertTrue(all(x.bit_count() == 4 for x in h))
        p, q = count_pq_direct(14, h)
        self.assertEqual((p, q), (42, 56))
        self.assertEqual(3 * q, 4 * p)


if __name__ == "__main__":
    unittest.main()
