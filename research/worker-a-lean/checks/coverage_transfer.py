"""Fifty-slot coverage bounds. Keep direct histories inside every mask class.

The first three classes are exact mask counts. The fourth contains every
count from three up. This bounds actual coverage, not Lean's renewal price.
"""
from pathlib import Path
import subprocess
import tempfile
from fractions import Fraction as F
from functools import cache
from math import comb
import json
import sys

from leaf_bridge import charges
from mean_pinned import encode
from water_slot_ages import schedules
from mean_all30 import BASE, caps
from mean_rank import build, denomin, eligible

AUDIT = BASE/'audit'
LIMIT = 14


def kernels():
    return {t:[build(t,LIMIT,marks=m) for m in range(eligible(t)+1)] for t in (4,5)}


@cache
def unrestricted(t,n,j):
    # Above LIMIT give rank one, retaining every outgoing on count.
    # An off activation joins and stays with probability averaged over
    # the t possible slots and three equiprobable actions per slot.
    if t==4:
        return [1],1
    a,b = 2**t-1,3*t*2**(t-1)
    v = [comb(n,i)*(2**t-1)**(n-i) for i in range(n+1)]
    for _ in range(j):
        v = [x*a+y*(b-a) for x,y in zip([0]+v,v+[0])]
    den = 2**(n*t)*b**j
    assert sum(v)==den
    return v,den


def coefficients(laws,t,n,j,u):
    # Above the rank limit grant the word but retain the entire
    # outgoing distribution. A pinned label joins at u and has
    # to stay for each remaining bit.
    if n+j<=LIMIT:
        return [law[n,j,u] for law in laws[t]],denomin(t,n,j,u)
    if u<0 or t==4:
        row,d = unrestricted(t,n,j)
    else:
        row,d = unrestricted(t,n,j-1)
        b = 3 << (t-1-u)
        row = [x+(b-1)*y for x,y in zip([0]+row,row+[0])]
        d *= b
    assert sum(row)==d
    return [[x*comb(eligible(t),m) for x in row] for m in range(eligible(t)+1)],d


def write_laws(f,laws,limit):
    print(limit,file=f)
    for t in (5,4):
        for age,radius in ((2,1),(2,2),(3,2)):
            for row in schedules(age,radius,t):
                print(*row,file=f)
        for n in range(limit+1):
            for j in range(limit+1-n):
                pin = j==1 or 2<=j<=4 and n+j<=8
                for u in range(-1,t if pin else 0):
                    rows,d = coefficients(laws,t,n,j,u)
                    if t==5 and u<0 and n+j<=LIMIT:
                        v,den = unrestricted(t,n,j)
                        assert [x*d for x in v]==[den*x for x in rows[-1]]
                    entries = (encode(x,d) for v in zip(*rows,strict=True) for x in v)
                    print(n,j,u,*entries,file=f)
        print(-1,file=f)


def solve(laws,loads,weights=charges):
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile(mode='w+') as f:
        exe = Path(tmp)/'transfer'
        subprocess.run(['g++','-std=c++17','-O3',str(Path(__file__).with_suffix('.cpp')),
                        '-o',exe],check=True)
        write_laws(f,laws,max(loads))
        for q in loads:
            w = weights(q)
            assert len(w)==10 and all(0<=x<=1 for x in w)
            print(q,*(encode(x.numerator,x.denominator) for x in w),file=f)
        f.seek(0)
        with subprocess.Popen([exe],stdin=f,stdout=subprocess.PIPE,text=True) as proc:
            for q,line in zip(loads,proc.stdout,strict=True):
                i,*v = map(int,line.split())
                assert i==q and len(v)==8
                yield q,[x*F(2)**e for x,e in zip(v[::2],v[1::2],strict=True)]
            assert proc.wait()==0


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    limits = caps()
    pins = {x['q']:F(x['direct_mean_upper']) for x in
            json.loads((AUDIT/'mean_pinned.json').read_text())}
    prior = {x['q']:list(map(F,x['classes'])) for x in
             json.loads((AUDIT/'coverage_prior.json').read_text())}
    laws = kernels()
    loads = [4,11] if '--screen' in sys.argv else sorted(set(limits)|set(range(2,33)))
    rows = []
    for q,leaf in solve(laws,loads):
        if q in pins and q<=LIMIT:
            assert leaf[0]==pins[q]
        v = list(map(min,leaf,prior[q]))
        assert len(v)==4 and all(x>=0 for x in v)
        cap = limits.get(q,F(1))
        print(q,'leaf',*(float(x/cap) for x in leaf),'best',float(sum(v)/cap),flush=True)
        rows.append(dict(q=q,classes=list(map(str,v)),coverage=str(sum(v)),
                         leaf_classes=list(map(str,leaf)),block_weights=list(map(str,charges(q)))))
    if '--write' in sys.argv:
        assert '--screen' not in sys.argv
        (AUDIT/'coverage_transfer.json').write_text(json.dumps(rows,indent=2)+'\n')


if __name__=='__main__':
    main()
