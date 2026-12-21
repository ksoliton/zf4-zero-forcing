"""Pareto DP and a separate one-positive-component bound. Python 3.10+."""
import argparse
from collections import Counter
import json
from math import comb
from pathlib import Path
from time import perf_counter

ROOT = Path(__file__).resolve().parent


def require(condition, details):
    if not condition:
        raise ValueError(details)


def load(kmax):
    profiles = []
    for k in range(2, kmax+1):
        with (ROOT/f'profiles{k}.txt').open(encoding='ascii') as f:
            prev = None
            for line in f:
                data = line.split()
                state = tuple(map(int, data[:7]))
                require(len(data) == 9 and state[0] == k and state[1] in (1,2,3,4), line)
                require(prev is None or prev < state, line)
                require(int(data[7]) > 0 and len(data[8]) == comb(k,2), line)
                profiles.append((*state, data[8]))
                prev = state
    return profiles


def offer(candidates, cost, diff, trace):
    # For equal cost, keep the largest diff.
    old = candidates.get(cost)
    if old is None or diff > old[0]:
        candidates[cost] = (diff, trace)


def pareto(candidates):
    best = None
    for cost, (diff, trace) in sorted(candidates.items()):
        if best is None or diff > best:
            yield cost, diff, trace
            best = diff


def describe(n, state, profiles):
    (margin, diff, x), (ids, r) = state
    component_types = []
    c2, c3, c4 = comb(n,2)-comb(r,2), 0, 0
    order = r
    used4 = False
    for index, multiplicity in sorted(Counter(ids).items()):
        k, D, t, a, b, p, q, bits = profiles[index]
        component_types.append(dict(k=k, delta=D, twin=t, a3=a, a4=b, p=p, q=q,
                                    bits=bits, mult=multiplicity))
        order += k*multiplicity
        c2 -= t*multiplicity
        c3 += (a+(n-k)*p)*multiplicity
        c4 += (b+(n-k)*q)*multiplicity
        used4 |= D==4
    require(order == n and used4, (order, n, used4))
    require((x, diff) == (c2-c3, c4-c3) and min(x,diff) == margin, (x, diff, margin))
    return dict(margin=margin, c2=c2, c3=c3, c4=c4, r=r, components=component_types)


def solve(n, kmax, profiles):
    groups = {(k,flag):{} for k in range(2,min(n,kmax)+1) for flag in (0,1)}
    # The separate single-component test also includes components with D<4.
    positive_count = 0
    cheapest = None
    by_order = {}
    for index, (k, D, t, a, b, p, q, bits) in enumerate(profiles):
        if k>n:
            break
        cost = t+a+(n-k)*p
        diff = b-a+(n-k)*(q-p)
        offer(groups[k, int(D==4)], cost, diff, index)
        if diff > 0:
            positive_count += 1
            item = cost, p, index
            if cheapest is None or item < cheapest:
                cheapest = item
            if k not in by_order or item < by_order[k]:
                by_order[k] = item
    options = [(k,h,list(pareto(group))) for (k,h),group in groups.items() if group]

    # f[s,h] describes all unions of nontrivial components, order s. The two
    # objectives are minimizing total cost and maximizing c4-c3. Isolated
    # vertices are filled in at termination only.
    f = [[{},{}] for _ in range(n+1)]
    f[0][0][0] = (0, ())
    best = positive_best = None
    nstates = 0
    for s in range(n+1):
        for has4 in (0,1):
            for cost, diff, ids in pareto(f[s][has4]):
                nstates += 1
                if has4:
                    r = n-s
                    x = comb(n,2) - comb(r,2) - cost
                    score = (min(x,diff),diff,x)
                    if best is None or score > best[0]:
                        best = score, (ids, r)
                    if diff>0 and (positive_best is None or score > positive_best[0]):
                        positive_best = score, (ids, r)
                for k, flag, items in options:
                    if s+k>n:
                        break
                    group = f[s+k][has4 | flag]
                    for dc, dd, index in items:
                        offer(group, cost+dc, diff+dd, ids+(index,))

    result = dict(n=n, dp_states=nstates, n_positive_types=positive_count,
                  best=describe(n,best,profiles),
                  positive_best=describe(n,positive_best,profiles) if positive_best else None,
                  min_cost_surplus=cheapest[0]-comb(n,2) if cheapest else None,
                  min_cost_surplus_by_order={k:t[0]-comb(n,2) for k,t in by_order.items()},
                  cheapest_positive=profiles[cheapest[2]] if cheapest else None)
    if cheapest is None or cheapest[0] >= comb(n,2):
        require(result['best']['margin'] <= 0, result['best'])
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--kmax',type=int,default=12,choices=range(5,17))
    parser.add_argument('--nmax',type=int,default=52,choices=range(8,65))
    args = parser.parse_args()
    start = perf_counter()
    profiles = load(args.kmax)
    print(f'kmax={args.kmax} nmax={args.nmax} types={len(profiles)}')
    print('n  best  best_with_c4>c3  min_cost-C(n,2)_positive_component  dp_states')
    answers = []
    for n in range(8,args.nmax+1):
        res = solve(n,args.kmax,profiles)
        answers.append(res)
        positive = res["positive_best"]
        print(n, res['best']['margin'], positive['margin'] if positive else '-',
              res['min_cost_surplus'], res['dp_states'], flush=True)
    path = ROOT/f'frontier_k{args.kmax}_n{args.nmax}.json'
    path.write_text(json.dumps(answers,indent=2)+'\n',encoding='ascii')
    witnesses = [e['n'] for e in answers if e['best']['margin']>0]
    print(f'orders with witnesses = {witnesses}')
    print(f'elapsed_s = {perf_counter()-start:.3f}')


if __name__ == '__main__':
    main()
