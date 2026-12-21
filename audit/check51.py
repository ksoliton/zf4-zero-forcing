"""From-scratch direct closure on every white set with size at most five."""
from itertools import combinations
from math import comb

def require(condition, details):
    if not condition:
        raise ValueError(details)


def run():
    core = [(i,j) for i,j in combinations(range(8), 2) if j-i in {1,2,6,7}]
    h = core + [(j,j+d) for j in range(8,50,3) for d in (1,2)]
    V = set(range(51))
    blue_adj = [V - {x} for x in range(51)]
    for x, y in h:
        blue_adj[x].remove(y)
        blue_adj[y].remove(x)
    print("H n=51",h)
    require(min(map(len,blue_adj)) == 46, "complement max degree != 4")
    # Any valid first move may be taken. Test ranks 0..4 directly.
    def works(w):
        while w:
            for x in V-w:
                t = w & blue_adj[x]
                if len(t) == 1:
                    w -= t
                    break
            else:
                return 0
        return 1
    c=[]
    for j in range(5):
        c.append(sum(works(set(s)) for s in combinations(range(51),j)))
        print(j, comb(51,j), c[-1])
    # A first force at rank 5 must leave precisely one of those complements.
    for x, a in enumerate(blue_adj):
        if len(a) == 46:
            require(not works(V-{x}-a), f"unexpected successful 4-set at {x}")
    c.append(0)
    print("counts",c)
    require(c == [1,51,1261,1260,1428,0], f"unexpected counts {c}")

if __name__=="__main__":
    run()
