"""Run and validate every shard of the larger-order component calculation."""
from concurrent.futures import ThreadPoolExecutor
from math import comb
from pathlib import Path
import argparse
import os
import subprocess
from time import perf_counter


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('k',type=int,choices=range(8,17))
    parser.add_argument('--jobs',type=int,default=6)
    parser.add_argument('--n-limit',type=int,default=44)
    args=parser.parse_args()
    start=perf_counter()
    root=Path(__file__).resolve().parent
    exe=root/('scan.exe' if os.name=='nt' else 'scan')
    k, n, jobs = args.k,args.n_limit,args.jobs
    assert k<=n<=52 and jobs>0
    limit=max((3*comb(k,2)-1)//(k-5),(3*comb(n,2)-1)//(3*n-2*k-5))
    print(f'k={k} n_limit={n} p_limit={limit} jobs={jobs}',flush=True)
    def call(job):
        r=subprocess.run([str(exe),str(k),str(n),str(job),str(jobs)],
                         check=True,capture_output=True,text=True)
        return r.stdout.splitlines()
    splits=set()
    visited=small=cheap=exceptions=0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for job, rows in enumerate(pool.map(call,range(jobs))):
            for line in rows:
                print(line,flush=True)
            assert all(line.startswith('exception ') for line in rows[:-1])
            exceptions+=len(rows)-1
            summary=rows[-1].split()
            assert summary[0]=='summary'
            j,p,s,v,m,c=map(int,summary[1:])
            assert j==job and p==limit and 0<=c<=m<=v
            visited+=v
            small+=m
            cheap+=c
            splits.add(s)
    assert len(splits)==1 and visited>0
    print(f'total_records={visited} small_p={small} cheap={cheap} exceptions={exceptions}')
    if k<=12:
        expected=[0,0,0,0]
        with (root/f'profiles{k}.txt').open(encoding='ascii') as f:
            for line in f:
                _,D,t,a,b,p,q,r=map(int,line.split()[:8])
                expected[0]+=r
                if p>limit:
                    continue
                expected[1]+=r
                if a>=comb(k,2) and a+(n-k)*p>=comb(n,2):
                    continue
                expected[2]+=r
                if any(a+(s-k)*p<comb(s,2) and b-a+(s-k)*(q-p)>0 for s in range(k,n+1)):
                    expected[3]+=r
        assert [visited,small,cheap,exceptions]==expected
        print('Profile cross-check passed.')
    print(f'elapsed_s={perf_counter()-start:.3f}')


if __name__=='__main__':
    main()
