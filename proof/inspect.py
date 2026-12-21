from itertools import combinations
from collections import Counter
from math import comb
from pathlib import Path
import sys
cnt=Counter()
def check(line):
    k,p,q,t,s=line.split()
    k,p,q,t=map(int,(k,p,q,t))
    if len(s)!=comb(k,2) or set(s)-set("01") or s.count("1")!=p:
        raise ValueError("invalid graph row")
    adj=[0]*k
    for (i,j),b in zip(combinations(range(k),2),s):
        if b=='1':adj[i] |= 1<<j; adj[j]|=1<<i
    w=sum(comb(a.bit_count(),2) for a in adj)
    vs=(1<<k)-1
    tri=[]
    for i in range(k):
        for j in range(i):
            if adj[i]>>j&1:
                z=adj[i]&adj[j]&((1<<j)-1)
                while z:
                    tri.append((1<<i)|(1<<j)|(z&-z));z&=z-1
    if len(tri)!=t:raise ValueError("triangle count mismatch")
    a=1
    for _ in range(k):
        z=a
        while z:a|=adj[(z&-z).bit_length()-1];z&=z-1
    side=min(a.bit_count(),k-a.bit_count())
    cnt[k,side,'P']+=1
    if side:
        b=vs^a
        ta=sum(1 for y in tri if y&a)
        if min(ta,4*b.bit_count())+min(t-ta,4*a.bit_count())<q:return
        def k4(C):
            v=0
            for y in tri:
                if not y&C:continue
                z=y
                u=C
                while z:
                    u&=adj[(z&-z).bit_length()-1]
                    z&=z-1
                if u:v |= y|u
            return v.bit_count()
        oa,ob=k4(a),k4(b)
    cnt[k,side,'side']+=1
    lim=0;need_a=need_b=0
    for i in range(k):
        links=sum(1 for x in tri if x>>i&1)
        loose=sum(1 for j in range(k) if adj[i]>>j&1 and not adj[i]&adj[j])
        z=min(links,12-3*((loose+2)//3))
        lim+=z
        if z>=10:
            if a>>i&1:need_b+=1
            else:need_a+=1
    if side:
        lim-=max(0,need_a-oa)+max(0,need_b-ob)
    if lim<3*q:return
    cnt[k,side,'link']+=1
    S=0
    for x in tri:S|=x
    quads=len({x|1<<i for x in tri for i in range(k) if not x>>i&1 and S>>i&1})
    for n in range(max(13,k),45):
        for r in range(q,min(t,lim//3)+1):
            c3=(n-2)*p-w+t-(2*p-r)
            c4=quads+(n-S.bit_count())*r
            if c3<min(comb(n,2),c4):
                cnt[k,side,'left']+=1
                print(line.strip(),n,r,c3,c4)
                return
source=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('fastP.txt')
with source.open(encoding="ascii") as stream:
    for line in stream:check(line)
summary={tag:sum(v for (k,side,key),v in cnt.items() if key==tag)
         for tag in ('P','side','link','left')}
print(sorted(cnt.items()))
print(summary)
if summary['P']!=39088 or summary['left']!=0:
    raise ArithmeticError("wrong number of P records or a surviving graph")
