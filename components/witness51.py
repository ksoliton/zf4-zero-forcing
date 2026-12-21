"""Independent certificate for H=C8^2 + 14 P3 + K1. Run from any directory."""
from itertools import combinations
from math import comb
from pathlib import Path
from time import perf_counter
import json


def construct():
    n = 51
    edges = sorted(
        [(i, j) for i, j in combinations(range(8), 2) if min(j-i, 8-j+i) <= 2]
        + [(i+a, i+a+1) for i in range(8, 50, 3) for a in range(2)])
    return n, edges


def check(n, edges):
    # Build G and repeatedly delete *all* currently forced whites as a batch.
    assert edges == sorted(set(edges))
    graph = [((1 << n) - 1) ^ (1 << i) for i in range(n)]
    for i, j in edges:
        assert 0 <= i < j < n
        graph[i] ^= 1 << j
        graph[j] ^= 1 << i
    delta = max(n-1-g.bit_count() for g in graph)
    assert delta == 4
    nodes = [1 << i for i in range(n)]
    sources = list(zip(nodes, graph))
    counts = [1]
    for j in range(1, delta+2):
        hits = 0
        for white in combinations(nodes, j):
            w = sum(white)
            while w:
                hit = 0
                for b, g in sources:
                    if not (b & w):
                        t = w & g
                        if not (t & (t-1)):
                            hit |= t
                if hit == 0:
                    break
                w ^= hit
            hits += (w == 0)
        counts.append(hits)
        print(f'n={n}, j={j}, tested={comb(n,j)}, success={hits}', flush=True)
    return counts + [0]*(n-1-delta)


if __name__ == '__main__':
    start = perf_counter()
    n, edges = construct()
    c = check(n, edges)
    assert c[:6] == [1,51,1261,1260,1428,0] and len(c) == n+1
    assert c[2] > c[3] < c[4]
    path = Path(__file__).with_name('witness51.json')
    path.write_text(json.dumps(dict(n=n, delta_H=4, H_edges=edges, c_by_whites=c)) + '\n',
                    encoding='utf-8')
    print(f'Passed in {perf_counter()-start:.3f} s.')
