"""A labelled degree-count certificate and a streaming profile cross-check."""
from functools import lru_cache
from itertools import product, zip_longest
from math import comb, factorial, prod
from pathlib import Path
from sys import argv

here=Path(__file__).resolve().parent

@lru_cache(None)
def labelled(d):
    # d[r] counts vertices of required degree r for a fixed labelled assignment.
    top=max((i for i,x in enumerate(d) if x), default=0)
    if not top:
        return 1
    if top>=sum(d) or (d[1]+d[3])%2:
        return 0
    others=list(d)
    others[top]-=1
    ways=0
    for t in product(*(range(min(top,x)+1) for x in others[1:])):
        if sum(t)!=top:
            continue
        coeff=prod(comb(x,y) for x,y in zip(others[1:],t))
        rest=list(others)
        for i,y in enumerate(t):
            rest[i]+=y
            rest[i+1]-=y
        ways+=coeff*labelled(tuple(rest))
    return ways

def histograms(n,k=5):
    if k==1:
        yield (n,)
    else:
        for v in range(n+1):
            yield from ((v,)+x for x in histograms(n-v,k-1))

def verify(n,other):
    data={}
    classes=0
    with (here/f"hist{n}.txt").open() as f:
        for row in f:
            *d,c,lab=map(int,row.split())
            classes+=c
            if tuple(d) in data or sum(d)!=n or len(d)!=5 or lab<1:
                raise RuntimeError(row)
            data[tuple(d)]=lab
    for d in histograms(n):
        expected=labelled(d)*(factorial(n)//prod(map(factorial,d)))
        if expected!=data.get(d,0):
            raise ArithmeticError((n,d,expected,data.get(d)))
    print(f"n={n} histograms={len(data)} unlabelled={classes} labelled={sum(data.values())}", end="")
    if n>=2 and other:
        external=other/f"profiles{n}.txt"
        count=unique=0
        with (here/f"classes{n}.txt").open() as a, external.open() as b:
            for x,y in zip_longest(a,b):
                if x is None or y is None or x.split()[:7]!=y.split()[:7]:
                    raise ArithmeticError((n,x,y))
                count+=1
                unique+=int(x.split()[7])
        print(f" connected={unique} profile_matches={count}",end="")
    print(flush=True)

if __name__=="__main__":
    maximum=int(argv[1]) if len(argv)>=2 else 12
    other=Path(argv[2]) if len(argv)>=3 else None
    for n in range(1,maximum+1):
        verify(n,other)
