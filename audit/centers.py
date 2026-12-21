"""Check the center bound on neighborhood subsets of audit5..10."""
from itertools import combinations
from pathlib import Path

def verify(n):
    max_count=[0]*5
    classes=0
    example=None
    for line in (Path(__file__).parent/f"audit{n}.txt").open():
        s,*data=line.split()
        classes+=1
        h=[0]*n
        for mark,(x,y) in zip(s,combinations(range(n),2)):
            if mark=="1":
                h[x]|=1<<y
                h[y]|=1<<x
        full=(1<<n)-1
        def success(w):
            while w:
                for i in range(n):
                    if (w>>i)&1:
                        continue
                    t=w&~h[i]
                    if t and t&(t-1)==0:
                        w^=t
                        break
                else:
                    return False
            return True
        mult={}
        for a in h:
            w=a
            while w:
                if w&(w-1):
                    mult[w]=mult.get(w,0)+1
                w=(w-1)&a
        for w,m in mult.items():
            j=bin(w).count("1")
            if m<=max_count[j] or not success(w):
                continue
            if m>5-j:
                raise ArithmeticError((n,s,w,m))
            max_count[j]=m
            if j==3 and m==2 and not example:
                example=(s,[i for i in range(n) if w>>i&1])
    print(n,classes,"maximum multiplicities for j=2,3,4",*max_count[2:],"two-center triple",example,flush=True)

if __name__=="__main__":
    for n in range(5,11):
        verify(n)
