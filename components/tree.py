"""Classify non-incidence graphs with parts of size 6 and 5.

Every vertex on the side of size 5 has degree 4. Its two nonneighbours
define one of five (possibly repeated) edges on the side of size 6.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb


def profile(edges):
    h = [0]*11
    for j, e in enumerate(edges,6):
        for i in range(6):
            if i not in e:
                h[j] |= 1<<i
                h[i] |= 1<<j
    # Literal recurrence in the complement. A singleton can always be forced.
    g = [2047 ^ (1<<i) ^ x for i,x in enumerate(h)]
    good = {0}
    a = [0]*6
    b = [0]*6
    for size in range(1,6):
        for subset in combinations([1<<i for i in range(11)],size):
            w = sum(subset)
            for v, neighbours in enumerate(g):
                if w & (1<<v):
                    continue
                t = neighbours & w
                if t and t.bit_count()==1 and w^t in good:
                    good.add(w)
                    a[size] += 1
                    b[size] += any(w & x == w for x in h)
                    break
    return a[2],a[3],a[4],a[5],b[2],b[3],b[4]


def centers(edges):
    counts = []
    for side in (0,1):
        for j in (2,3,4):
            c = Counter()
            if side==0:
                for W in combinations(range(6),j):
                    c[sum(not set(e).intersection(W) for e in edges)] += 1
            else:
                for W in combinations(edges,j):
                    c[6-len(set().union(*W))] += 1
            counts.append(tuple(c[i] for i in range(4)))
            if sum(counts[-1])!=comb(6-side,j):
                raise ArithmeticError(c)
    return counts


def tree_type(edges,degrees):
    reached = {0}
    for _ in range(5):
        for x,y in edges:
            if x in reached or y in reached:
                reached.update((x,y))
    if len(reached)!=6:
        return None
    key=''.join(map(str,sorted(degrees.values(),reverse=True)))
    if key=='322111':
        arms=sum({degrees[i],degrees[j]}=={3,2} for i,j in edges)
        key+='-'+str(arms)
    return key


if __name__=='__main__':
    types=Counter()
    rows={}
    ngraphs=npositive=nwinning=0
    target=[(1,2,8,4),(5,10,5,0),(10,5,0,0),
            (0,0,5,5),(0,6,4,0),(2,3,0,0)]
    for edges in combinations_with_replacement(combinations(range(6),2),5):
        degrees=Counter(i for e in edges for i in e)
        if len(degrees)!=6:
            continue
        ngraphs+=1
        kind=tree_type(edges,degrees)
        row=profile(edges)
        a2,a3,a4,a5,p,q,r=row
        if kind is not None:
            types[kind]+=1
            if rows.setdefault(kind,row)!=row:
                raise ArithmeticError((kind,edges,row))
        if a4>a3 or q>p:
            npositive+=1
            if kind!='322111-1' or row!=(55,158,139,42,24,25,8):
                raise ArithmeticError((kind,edges,row))
            if centers(edges)!=target:
                raise ArithmeticError(edges)
        for m in range(35):
            c2=comb(11+m,2)-(55-a2)-(m+1)//3-int(m%3==1 and 5 in degrees.values())
            if c2>a3+m*p<a4+m*q:
                if m<34:
                    raise ArithmeticError((kind,edges,row,m))
                nwinning+=1
    print("Y rows before the X degree filter",comb(15+5-1,5))
    print("valid 6+5 multigraphs",ngraphs)
    print("tree_type multiplicity a2 a3 a4 a5 p q r")
    for t in sorted(types):
        print(t,types[t],*rows[t])
    print("trees",sum(types.values()))
    print("satisfying a4>a3 or q>p",npositive)
    print("winning at 45",nwinning)
    if sum(types.values())!=6**4 or npositive!=nwinning or not nwinning:
        raise ArithmeticError(types)
