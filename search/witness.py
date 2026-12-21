"""Plain set zero forcing on the complement, using only a list of missing edges."""
from itertools import combinations
from math import comb
from pathlib import Path
import json

def example(n):
    # Each block of size 3 induces a two-edge path.
    edges = [(i,j) for i,j in combinations(range(8),2) if j-i in (1,2,6,7)]
    for i in range(8,n,3):
        for j in range(i+1,min(i+3,n)):
            edges.append((i,j))
    return edges

CORE11 = '1111000000000111000001001100011100110010000010001001010'

def require(condition, details):
    if not condition:
        raise ValueError(details)


def eleven(n):
    require(len(CORE11)==comb(11,2), "invalid CORE11 length")
    core = [e for e,b in zip(combinations(range(11),2), CORE11) if b=='1']
    return core + [(i,j) for i in range(11,n,3) for j in range(i+1,min(n,i+3))]

def verify(n,edges):
    v = set(range(n))
    graph = [v-{i} for i in range(n)]
    for x,y in edges:
        graph[x].remove(y)
        graph[y].remove(x)
    require(max(n-1-len(h) for h in graph) == 4, "complement max degree != 4")
    # Generate backwards, allowing any preceding force. Ordinary Python sets.
    layer = {frozenset()}
    counts = []
    while layer:
        counts.append(len(layer))
        nxt = set()
        for s in layer:
            for u in v-s:
                if not graph[u].isdisjoint(s):
                    continue
                for x in graph[u]:
                    nxt.add(s|{x})
        layer = nxt
    counts += [0]*(6-len(counts))
    return counts

if __name__ == '__main__':
    for n in range(48,53):
        edges = example(n)
        counts = verify(n,edges)
        print(n,counts, min(counts[2],counts[4])-counts[3])
        require(counts == [1,n,comb(n,2)-(n-7)//3,56+28*(n-8),52+32*(n-8),0], (n, counts))
        if n==51:
            Path(__file__).with_name('witness51.json').write_text(
                json.dumps(dict(n=n,H_edges=edges,c0_to_5=counts),indent=2)+'\n')
    for n in range(11,52):
        e = eleven(n)
        counts = verify(n,e)
        m = n-11
        require(counts == [1,n,comb(n,2)-(m+1)//3,158+24*m,139+25*m,42+8*m], (n, counts))
        if n>=41:
            print(n,counts, min(counts[2],counts[4])-counts[3])
        if n==45:
            Path(__file__).with_name('witness45.json').write_text(
                json.dumps(dict(n=n,H_edges=e,c0_to_5=counts,core=CORE11),indent=2)+'\n')
