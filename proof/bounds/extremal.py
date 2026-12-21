"""Independent test for p, q and the equality condition (README section 7)."""
from collections import Counter
from itertools import combinations
from pathlib import Path


def verify(h):
    n = len(h)
    vertices = set(range(n))
    def successful(w):
        w = set(w)
        while len(w) >= 2:
            for v in vertices - w:
                if len(w - h[v]) == 1:
                    w.intersection_update(h[v])
                    break
            else:
                return False
        return True
    p, q = (sum(successful(c) for c in {t for b in h for t in combinations(sorted(b), r)})
            for r in (2, 3))
    condition = all(len(v) == 4 for v in h) and all(
        len(x & y) in {0, 2} for x, y in combinations(h, 2)) and not any(
        all(j in h[i] for i, j in combinations(quad, 2))
        for quad in combinations(range(n), 4))
    if 3*q > 4*p or (p and ((3*q == 4*p) != condition)):
        raise ArithmeticError((h, p, q, condition))
    return p, q


def fano():
    h = [set() for _ in range(14)]
    for i in range(7):
        for j in range(7):
            if (j-i) % 7 not in (0, 1, 3):
                h[i].add(j+7)
                h[j+7].add(i)
    answer = verify(h)
    if answer != (42, 56):
        raise ArithmeticError(answer)
    print("Fano nonincidence graph", answer)


if __name__ == '__main__':
    fano()
    profiles = Path(__file__).resolve().parents[2]/'components'
    for n in range(2, 13):
        counts = Counter()
        with (profiles/f'profiles{n}.txt').open('r',encoding='ascii') as data:
            for line in data:
                k,d,t,a,b,p,q,m,bits = line.split()
                if 3 * int(q) > 4 * int(p):
                    raise ArithmeticError(line)
                counts['all'] += 1
                if int(p) and (3*int(q) == 4*int(p) or int(d) == 4 and int(t) == 0):
                    h = [set() for _ in range(n)]
                    for (i, j), edge in zip(combinations(range(n), 2), bits):
                        if edge == '1':
                            h[i].add(j)
                            h[j].add(i)
                    if all(len(v) == 4 for v in h) or 3*int(q) == 4*int(p):
                        if verify(h) != (int(p), int(q)):
                            raise ArithmeticError(line)
                        counts['verified'] += 1
                        counts['sharp'] += int(3*int(q) == 4*int(p))
        print(f"n={n}, profiles={counts['all']}, equality or eligible representatives "
              f"checked={counts['verified']}, sharp={counts['sharp']}")

