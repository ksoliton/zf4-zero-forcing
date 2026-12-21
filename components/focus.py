"""Run all shards of the additional narrow search. Python 3.10+, C++20."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
from math import comb
import subprocess
import sys
from time import perf_counter

root=Path(__file__).resolve().parent
executable=root/('focus.exe' if os.name=='nt' else 'focus')


def require(condition, details):
    if not condition:
        raise ValueError(details)


def run(k, jobs):
    start=perf_counter()
    def call(job):
        return subprocess.check_output([str(executable),str(k),str(job),str(jobs)],
                                       text=True).splitlines()
    print(f'k={k} jobs={jobs} 25<=p<=28 q>=max(25,p-1)',flush=True)
    counts=Counter()
    reps={}
    splits=set()
    considered=0
    roots=0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for job,rows in enumerate(pool.map(call,range(jobs))):
            require(rows, f"empty output for shard {job}")
            summary=rows[-1].split()
            print(rows[-1],flush=True)
            require(len(summary)>=5 and summary[0]=='summary', rows[-1])
            jid,s,v,c=map(int,summary[1:5])
            require(jid==job and c==len(rows)-1, summary)
            levels=[tuple(map(int,z.split('/'))) for z in summary[5:]]
            require(len(levels)==k-4 and all(0<=kept<=tried for tried,kept in levels), levels)
            require(levels[0]==((s+jobs-1-job)//jobs,)*2, levels[0])
            roots+=levels[0][0]
            considered+=v
            splits.add(s)
            for line in rows[:-1]:
                parts=line.split()
                require(parts[0]=='candidate' and len(parts)==9, line)
                order,d,t,a,b,p,q=key=tuple(map(int,parts[1:8]))
                require(order==k and d==4 and 25<=p<=28 and q>=max(25,p-1), line)
                require(len(parts[8])==comb(k,2), line)
                counts[key]+=1
                reps.setdefault(key,parts[8])
    require(len(splits)==1 and roots==next(iter(splits)) and considered>0, "shard accounting mismatch")
    print('kept_graphs',considered,'narrow_records',sum(counts.values()),'types',len(counts))
    with (root/f'focus{k}.txt').open('w',encoding='ascii') as f:
        for key in sorted(counts):
            print(*key,counts[key],reps[key],file=f)
    if k<=12:
        expected=Counter()
        for line in (root/f'profiles{k}.txt').open(encoding='ascii'):
            parts=line.split()
            order,d,t,a,b,p,q=key=tuple(map(int,parts[:7]))
            if 25<=p<=28 and q>=max(25,p-1):
                expected[key]=int(parts[7])
        if counts!=expected:
            raise ArithmeticError((counts-expected,expected-counts))
        print('Every type and multiplicity matches full catalogue.')
    if k in (12,14,15):
        reference={12:(417796,748856,1248),14:(532728,4669955,0),15:(532728,35093942,0)}
        if (roots,considered,sum(counts.values()))!=reference[k]:
            raise ArithmeticError('Unexpected number of roots, terminal graphs or matches.')
        print('All shards accounted for. Counts match the reference run.')
    for n in range(46,52):
        possible=[(key, reps[key]) for key in counts for _,_,t,a,b,p,q in [key]
                  if min(comb(n,2)-(n-k+1)//3-a-(n-k)*p,
                         b-a+(n-k)*(q-p))>n-30]
        print('n',n,'exceeding_types',len(possible))
        for item in possible:
            print('exception',item)
    print(f'elapsed_s={perf_counter()-start:.3f}',flush=True)


if __name__=='__main__':
    run(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 8)
