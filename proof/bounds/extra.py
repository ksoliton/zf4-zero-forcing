"""Check candidate P graphs independently with a bipartite unique-center bound.

Default input is ../fastP.txt. Example: python extra.py
This checks the output of shadow.cpp, not its graph generation stage.
"""
from itertools import combinations
from math import comb
from collections import Counter
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def relax(line):
    k, p, low, t, bits = line.split()
    k, p, low, t = map(int, (k, p, low, t))
    require(len(bits) == comb(k, 2) and set(bits) <= {'0', '1'}, "graph encoding")
    graph = [set() for _ in range(k)]
    for (i, j), b in zip(combinations(range(k), 2), bits):
        if b == '1':
            graph[i].add(j)
            graph[j].add(i)
    require(sum(map(len, graph)) == 2*p, "edge count")
    triangles = [(i, j, v) for i in range(k) for j in graph[i] if j > i
                 for v in graph[i] & graph[j] if v > j]
    require(len(triangles) == t, "triangle count")
    w = sum(comb(len(v), 2) for v in graph)
    unseen = set(range(k))
    sides = []
    while unseen:
        root = unseen.pop()
        side = {root}
        todo = [root]
        while todo:
            fresh = graph[todo.pop()] & unseen
            unseen.difference_update(fresh)
            todo.extend(fresh)
            side.update(fresh)
        sides.append(side)
    require(len(sides) <= 2, "more than two components")
    if len(sides) == 2:
        x, y = map(len, sides)
        tx = sum(a in sides[0] for a, b, c in triangles)
        ty = t - tx
        if min(tx, 4*y) + min(ty, 4*x) < low:
            return "side capacity"
    total = 0
    for i in range(k):
        loose = sum(not (graph[i] & graph[j]) for j in graph[i])
        total += min(12 - 3*((loose+2)//3), sum(i in a for a in triangles))
    if low > total // 3:
        return "vertex capacity"
    support = {i for a in triangles for i in a}
    quads = len({tuple(sorted((*a, v))) for a in triangles for v in support if v not in a})
    used = False
    for q in range(low, min(t, total//3)+1):
        lost = 0
        if len(sides) == 2:
            lost = max(0, 2*(q-ty) - 4*y) + max(0, 2*(q-tx) - 4*x)
        for n in range(max(k, 13), 45):
            lower = (n-2)*p - w + t - (2*p-q)
            upper = quads + (n-len(support))*q
            if lower < min(comb(n, 2), upper):
                used = True
                require(lower >= upper - lost, (line.strip(), n, q, lower, upper, lost))
    return "unique centers" if used else "coefficients"


if __name__ == '__main__':
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]/'fastP.txt'
    with source.open('r', encoding='ascii') as stream:
        counts = Counter(relax(line) for line in stream)
    if len(sys.argv) == 1:
        require(sum(counts.values()) == 39088, "unexpected number of candidate graphs")
    print(source.name, sum(counts.values()), "records checked")
    for key in sorted(counts):
        print(key, counts[key])
    print("No candidate remains.")

