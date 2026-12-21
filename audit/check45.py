"""Literal direct check, without decomposition or helper formulas."""
from itertools import combinations
from math import comb

def require(condition, details):
    if not condition:
        raise ValueError(details)


def check(k,code,n,c_expected):
    require(len(code)==comb(k,2) and len(set(code)-set("01"))==0, "invalid code")
    edges=[e for e,flag in zip(combinations(range(k),2),code) if flag=="1"]
    edges.extend((j,j+r) for j in range(k,n-2,3) for r in (1,2))
    V=set(range(n))
    adj=[V-{i} for i in range(n)]
    for a,b in edges:
        adj[a].remove(b)
        adj[b].remove(a)
    print("H",n,edges,flush=True)
    require(max(n-1-len(a) for a in adj)==4, "complement max degree != 4")
    def propagate(w):
        while w:
            for x in V-w:
                c=w.intersection(adj[x])
                if len(c)==1:
                    w.difference_update(c)
                    break
            else:
                return 0
        return 1
    c=[]
    for j in range(6):
        c.append(sum(propagate(set(s)) for s in combinations(range(n),j)))
        print(j,comb(n,j),c[-1],flush=True)
    print("counts",c,flush=True)
    require(c==c_expected, f"expected {c_expected}, got {c}")

if __name__=="__main__":
    check(11,"1111000000000111000001001100011100110010000010001001010",
          45,[1,45,979,974,989,314])
