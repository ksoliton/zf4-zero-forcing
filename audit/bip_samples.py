"""Replay the extremal 14/15-vertex records by literal complement propagation."""
from itertools import combinations
from pathlib import Path

def check(line):
    n,x,y,p,q,s=line.split()
    n,x,y,p,q=map(int,(n,x,y,p,q))
    if x+y!=n or len(s)!=x*y or set(s)-set("01"):
        raise ValueError(line)
    V=set(range(n))
    h=[set() for _ in range(n)]
    for i in range(x):
        for j in range(y):
            if s[i*y+j]=="1":
                h[i].add(x+j)
                h[x+j].add(i)
    reach={0}
    for _ in V:
        reach|=set.union(*(h[i] for i in reach))
    if reach!=V or max(map(len,h))>4:
        raise ValueError(line)
    g=[V-h[i]-{i} for i in V]
    def works(w):
        while w:
            for i in V-w:
                hit=w&g[i]
                if len(hit)==1:
                    w-=hit
                    break
            else:
                return False
        return True
    actual=[]
    for size in (2,3):
        actual.append(sum(works(set(t)) for t in combinations(range(n),size)
                          if any(set(t)<=N for N in h)))
    if actual!=[p,q]:
        raise ValueError((line,actual))
    return n,p,q

if __name__=="__main__":
    expected={14:(20,23,23,26),15:(17,20,23,23)}
    best={}
    here=Path(__file__).resolve().parent
    for i,line in enumerate((here/"bip_extrema.txt").read_text().splitlines(),1):
        n,p,q=check(line)
        best[n,p]=max(best.get((n,p),-1),q)
    print("Samples checked",i)
    for n in expected:
        values=tuple(best[n,p] for p in range(25,29))
        print(n,values)
        if values!=expected[n]:
            raise ArithmeticError(expected)
