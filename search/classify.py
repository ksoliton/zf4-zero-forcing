"""Classify all 45-point counterexamples up to isomorphism, with explicit edge lists."""
from collections import Counter
from itertools import combinations
import json
from math import comb
from pathlib import Path
import sys
from witness import CORE11, eleven, verify

ROOT=Path(__file__).resolve().parents[1]
def ensure(ok,why):
    if not ok:raise ValueError(why)

def graph(bits):
    ensure(len(bits)==55 and set(bits)<={'0','1'},bits)
    N=[set() for _ in range(11)]
    for (i,j),b in zip(combinations(range(11),2),bits):
        if b=='1':N[i].add(j);N[j].add(i)
    return N

def isomorphism(bits):
    A,B=graph(bits),graph(CORE11)
    def signature(H,i):
        return (len(H[i]),sorted(len(H[j]) for j in H[i]))
    choices=[[j for j in range(11) if signature(A,i)==signature(B,j)]
             for i in range(11)]
    order=sorted(range(11),key=lambda i:len(choices[i]))
    f={}
    def match(i):
        if i==11:return True
        v=order[i]
        for w in choices[v]:
            if w in f.values():continue
            if all((u in A[v])==(z in B[w]) for u,z in f.items()):
                f[v]=w
                if match(i+1):return True
                f.pop(v)
        return False
    ensure(match(0),bits)
    return [f[i] for i in range(11)]

def read_tables(folder):
    good=[]
    for k in range(2,13):
        with (folder/f'profiles{k}.txt').open(encoding='ascii') as stream:
            for line in stream:
                i,D,t,a,b,p,q,r=map(int,line.split()[:8])
                ensure(i==k,line)
                A=a+(45-k)*p
                if b+(45-k)*q>A and t+A+(46-k)//3<990:
                    good.append((i,D,t,a,b,p,q,r))
    ensure(good==[(11,4,0,158,139,24,25,36)],good)

# Each component item has its canonical name, order, number of lost pairs and edges.
def items():
    for a in range(2,6):
        yield f'K{a}',a,comb(a,2),list(combinations(range(a),2))
    for a in range(1,5):
        for b in range(a,5):
            if a==b==1:continue # already K2
            yield f'K{a},{b}',a+b,comb(a,2)+comb(b,2),[(x,a+y) for x in range(a) for y in range(b)]

def fillings():
    types=list(items())
    def generate(pos,remain,cost,listing,edges):
        if remain==0:
            yield cost,dict(listing),edges
            return
        if pos==len(types):return
        name,k,t,es=types[pos]
        for z in range(min(remain//k,(15-cost)//t)+1):
            off=45-remain
            more=[(x+off+i*k,y+off+i*k) for i in range(z) for x,y in es]
            yield from generate(pos+1,remain-z*k,cost+z*t,
                                listing+([(name,z)] if z else []),edges+more)
    for r in range(35):
        if comb(r,2)>15:break
        yield from generate(0,34-r,comb(r,2),[('K1',r)] if r else [],eleven(11))

def main(folder):
    read_tables(ROOT/'components' if len(sys.argv)==1 and not (folder/'profiles2.txt').exists() else folder)
    bits=(folder/'cores11.txt').read_text(encoding='ascii').splitlines()
    ensure(len(bits)==36,len(bits))
    maps=[dict(bits=s,to_core11=isomorphism(s)) for s in bits]
    print('All 36 generated 11-vertex records are isomorphic to the tree construction.')
    results=[]
    for cost,parts,edges in fillings():
        c=verify(45,edges)
        ensure(c==[1,45,990-cost,974,989,314],(parts,c))
        results.append(dict(loss=cost,margin=16-cost,filling=parts,c0_to_5=c,H_edges=edges))
    ensure(len({tuple(sorted(r['filling'].items())) for r in results})==len(results),'duplicate')
    results.sort(key=lambda x:x['loss'])
    # Separate ordinary generating function, grouped only by size and cost.
    dp=[[0]*16 for _ in range(35)]
    for r in range(7):
        dp[r][comb(r,2)]=1
    for size,loss in [(2,1),(3,3),(4,6),(5,10),(3,1),(4,3),(5,6),
                      (4,2),(5,4),(6,7),(6,6),(7,9),(8,12)]:
        for i in range(size,35):
            for j in range(loss,16):
                dp[i][j]+=dp[i-size][j-loss]
    counts=Counter(r['loss'] for r in results)
    ensure(dp[34]==[counts[j] for j in range(16)]==[0]*11+[1,5,13,32,61],dp[34])
    print('Isomorphism classes at order 45:',len(results))
    print('Classes by margin:',dict(sorted(Counter(r['margin'] for r in results).items())))
    print('Independent generating function agrees.')
    for r in results:
        if r['margin']==5:print('Optimum:',r['filling'])
    target=folder/'minimal45.json'
    target.write_text(json.dumps(dict(core11=CORE11,core_maps=maps,classes=results),
                                 separators=(',',':'))+'\n',encoding='ascii')

if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'build')
