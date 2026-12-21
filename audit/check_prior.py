"""Rebuild four published examples. See literature.md for the original sources."""
from itertools import combinations

def require(condition, details):
    if not condition:
        raise ValueError(details)


def rows(n,es):
    h=[0]*n
    for i,j in es:
        require(0<=i<n and 0<=j<n and i!=j and not (h[i]>>j&1), f"invalid edge {(i, j)}")
        h[i]|=1<<j
        h[j]|=1<<i
    return tuple(h)

def complement(h):
    return tuple(((1<<len(h))-1)^x^(1<<i) for i,x in enumerate(h))

def deg(h):
    return max(v.bit_count() for v in h)

def reverse(h):
    # A blue vertex that sees no white vertex can undo one of its own forces.
    n=len(h)
    counts=[0]*(n+1)
    covered=[0]*(n+1)
    layer={0}
    for j in range(n+1):
        if not layer:break
        counts[j]=len(layer)
        new=set()
        for w in layer:
            can_add=0
            for u,r in enumerate(h):
                if w&r==w:
                    can_add|=((1<<n)-1)^r^(1<<u)
            covered[j]+=bool(can_add)
            while can_add:
                new.add(w|(can_add&-can_add))
                can_add&=can_add-1
        layer=new
    return counts,covered

def forward(h):
    g=complement(h)
    counts=[0]*(len(h)+1)
    for start in range(1<<len(h)):
        w=start
        while w:
            next_w=w
            for i,r in enumerate(g):
                if w>>i&1:continue
                target=r&w
                if target.bit_count()==1:next_w &=~target
            if next_w==w:break
            w=next_w
        if not w:counts[start.bit_count()]+=1
    return counts

def check(name,h,expected=None,full=True):
    c=reverse(h)[0]
    if full:
        require(forward(h)==c, f"{name}: forward/reverse mismatch")
    if expected is not None:
        require(c[:len(expected)]==expected, f"{name}: expected {expected}, got {c[:len(expected)]}")
    print(name,'n',len(h),'Delta(H)',deg(h),'c',c[:1+max(j for j,v in enumerate(c) if v)],'forward + reverse' if full else 'reverse')
    return c

def fano(punctured):
    # The 7 vertices numbered 0..6 represent lines.
    odds=[(i,7+j) for i in range(7) for j in range(7) if (j-i)%7 not in (0,1,3)]
    if punctured:
        odds=[e for e in odds if e[0]!=0 or e[1]==9]
    return rows(14,odds)

def flare():
    def block(k,links):
        return rows(k,[(int(e[0]),int(e[1])) for e in links.split()])
    a=block(9,'02 03 04 05 07 12 16 23 38 45 46 47 56 57 67 68')
    b=block(8,'01 02 04 05 06 12 13 14 16 23 24 26 27 34 35 37 45 46 47 56 57 67')
    h=a+tuple(x<<9 for x in b)
    print('FlareZ123 component degrees',[[x.bit_count() for x in v] for v in [a,b]])
    require(deg(h)==7, "FlareZ123 Delta(H) != 7")
    check('FlareZ123',h,[1,17,133,590,573,598,269,38,0])

def scope():
    sizes=[1,1,1,2,1,1,1,1,2,3,2,2]
    masks=[3721,3628,3646,511,3708,3550,3768,3817,3624,2007,3063,3575]
    idx=[i for i,s in enumerate(sizes) for _ in range(s)]
    pair=list(combinations(range(18),2))
    require(all((masks[idx[i]]>>idx[j]&1)==(masks[idx[j]]>>idx[i]&1) for i,j in pair), "asymmetric SCOPE masks")
    g=rows(18,[(i,j) for i,j in pair if masks[idx[i]]>>idx[j]&1])
    h=complement(g)
    require(sum(x.bit_count() for x in g)==210, "unexpected SCOPE degree sum")
    print('SCOPE complement degrees',[v.bit_count() for v in h])
    check('SCOPE',h,[1,18,146,680,678,690,345,58,0])

if __name__=='__main__':
    flare()
    scope()
    for punctured,n,values in [(True,75,[2745,2713,2939]),(False,81,[3189,3178,4144])]:
        f=fano(punctured)
        name='Destopirow '+('punctured' if punctured else 'full')
        check(name+' core',f)
        a,b=reverse(f)
        print('a2,a3,a4,p,q =',a[2:5]+b[2:4])
        h=f+tuple(1<<(i^1) for i in range(14,74))+(0,)*(n-74)
        require(deg(h)==4, f"{name}: Delta(H) != 4")
        c=check(name,h,[1,n]+values,False)
        require(c[2]==n*(n-1)//2-30-(n-74)*(n-75)//2, f"{name}: c2 mismatch")
        require(all(c[j]==a[j]+(n-14)*b[j-1] for j in (3,4,5)), f"{name}: component formula mismatch")
    print('All evaluated examples agree with their published coefficients.')
