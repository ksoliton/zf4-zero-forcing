"""Check all component profiles for A < min(B, C(n,2)) without twin correction."""
from math import comb
from pathlib import Path

root = Path(__file__).resolve().parent
print("k profiles records cases_with_B>A min_A-C(n,2) n_at_min")
for k in range(2,13):
    count = records = cases = 0
    best = None
    with (root / f'profiles{k}.txt').open(encoding='ascii') as f:
        for row in f:
            order, delta, twin, a, b, p, q, mult, bits = row.split()
            if int(order) != k or int(mult) < 1 or len(bits) != comb(k,2):
                raise ValueError(row)
            count += 1
            records += int(mult)
            a,b,p,q = map(int,(a,b,p,q))
            if b<=a and q<=p:
                continue
            for n in range(max(k,8),45):
                A,B = a+(n-k)*p, b+(n-k)*q
                if B>A:
                    cases += 1
                    item = A-comb(n,2), n
                    if item[0]<0:
                        raise ArithmeticError((n,row))
                    if best is None or item<best:
                        best = item
    if not records:
        raise ValueError(f'no profiles for k={k}')
    print(k,count,records,cases,*(best or ('-','-')))
print("No exception for k <= 12 and 8 <= n <= 44.")
