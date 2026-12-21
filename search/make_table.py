"""Create a human-readable index of minimal counterexamples from the edge lists."""
from pathlib import Path
from collections import Counter
import json
from math import comb

base=Path(__file__).resolve().parents[1]
records=json.loads((base/'build/minimal45.json').read_text(encoding='ascii'))['classes']
def census(edges):
    adj=[set() for _ in range(45)]
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    rest=set(range(11,45))
    items=Counter()
    while rest:
        part={rest.pop()}
        while True:
            more=set.union(*(adj[a] for a in part))-part
            if not more:break
            part.update(more)
            rest.difference_update(more)
        n=len(part)
        if all(len(adj[x])==n-1 for x in part):
            key='K'+str(n)
        else:
            A=adj[next(iter(part))]
            B=part-A
            if not all(adj[x]==B for x in A) or not all(adj[x]==A for x in B):
                raise ArithmeticError(part)
            key='K'+','.join(map(str,sorted([len(A),len(B)])))
        items[key]+=1
    return dict(items)

def show(s,count):
    tag='P_3' if s=='K1,2' else 'K_{'+s[1:]+'}'
    return (str(count) if count>1 else '')+tag

lines=['# 45 点反例的全部 112 个同构类','',
       '每行以同一个 [十一点补图核心](../components/TREE.md) 为起点。将表中各分量与它不交并，再取补图即可得到原图。序号从 1 开始，与 [边表证书](../build/minimal45.json) 的 classes 数组顺序一致。',
       '',
       '各图的 $c_0,c_1,c_3,c_4,c_5$ 固定为 $1,45,974,989,314$，白点数至少为 6 时计数为零。完整性证明见[总报告第 9 节](../REPORT.md)。',
       '', '| 序号 | 谷深 | $c_2$ | 补图的其余 34 点 |','|---:|---:|---:|---|']
seen=set()
for i,g in enumerate(records,1):
    a=census(g['H_edges'])
    if a!=g['filling']:raise ArithmeticError(i)
    seen.add(tuple(sorted(a.items())))
    desc=' '+chr(92)+'sqcup '
    s=desc.join(show(t,m) for t,m in sorted(a.items(),key=lambda it:(it[0]!='K1,2',it[0])))
    lines.append(f"| {i} | {g['margin']} | {g['c0_to_5'][2]} | ${s}$ |")
if len(seen)!=112 or len(records)!=112:raise ArithmeticError('duplicate or missing filling')
(base/'search/CLASSES.md').write_text('\n'.join(lines)+'\n',encoding='utf-8')
print('Reconstructed and distinguished all 112 fillings from their edge lists.')
