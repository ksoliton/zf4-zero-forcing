"""Check every small-component type against the per-order objective."""
from pathlib import Path
from math import comb
import sys

def target(n):
    return 0 if n<=44 else 5 if n==45 else n-30

def check(root):
    minimum = [10**9]*52
    best = [-10**9]*52
    seen=0
    for k in range(2,13):
        num=0
        with (root/f'profiles{k}.txt').open(encoding='ascii') as stream:
            for line in stream:
                order,d,t,a,b,p,q,m,s=line.split()
                if int(order)!=k or len(s)!=comb(k,2) or int(m)<1:
                    raise ValueError(line)
                num+=1
                t,a,b,p,q=map(int,(t,a,b,p,q))
                if b<=a and q<=p:continue
                for n in range(max(k,8),52):
                    A,B=a+(n-k)*p,b+(n-k)*q
                    if B<=A:continue
                    minimum[n]=min(minimum[n],A)
                    margin=min(comb(n,2)-t-A-(n-k+1)//3,B-A)
                    best[n]=max(best[n],margin)
                    if (n<=44 and A<comb(n,2)) or (n>=45 and A<974) or margin>target(n):
                        raise ArithmeticError((n,A,B,margin,line))
        if not num:raise ArithmeticError(k)
        seen+=num
    if seen!=748584:raise ArithmeticError(seen)
    print('k=2..12 profiles',seen)
    print('n min_positive_A max_single_margin')
    for n in range(8,52):
        print(n,minimum[n] if minimum[n]<10**9 else '-',best[n] if best[n]>-10**9 else '-')
        if n>=45 and best[n]!=target(n):raise ArithmeticError(n)
    print('Passed.')
if __name__=='__main__':
    check(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'components')
