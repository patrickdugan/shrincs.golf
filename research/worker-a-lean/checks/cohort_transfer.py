"""Full load sweep with donor exclusions and simultaneous witness prices."""
from fractions import Fraction as F
from functools import cache
import json
from math import perm
from pathlib import Path
import subprocess
import sys
import tempfile

from activation_bridge import segment
from coverage_transfer import AUDIT, caps, encode, kernels, write_laws
from leaf_witness import shapes
from partner_support import widths
from virtual_height import height

LOADS = sorted(set(caps())|set(range(2,33)))


@cache
def recurrence(w,width):
    # At relative levels 0..3 current on labels and current off
    # activations are unavailable. Restore those labels at level four.
    # A truncated branch still gets the entire surviving frontier.
    @cache
    def go(n,k,m,runs,held):
        if held and k>=4:
            return go(n,k,m,runs,0)
        if not n:
            return F(1)
        span = 1<<(10-k)
        if span*n<=width:
            return F(1)
        if k==10 or (n-m)*span>width or (not width and n>=m):
            return F()
        if w[k]>=1:
            return F(1)
        free = m-held if k<4 else m
        assert free>=0
        costs = [perm(free,j)*w[k]**j for j in range(min(free,2*n)+1)]
        best = F()
        for r in range(1,min(n,runs)+1):
            total = F()
            for j,left,mult in shapes(n,r,len(costs)-1):
                if not costs[j]:
                    continue
                total += costs[j]*mult*go(left,k+1,m-j,min(left,r+2*n-left-j),held)
                if total>=1:
                    return F(1)
            best = max(best,total)
        return best

    return go


def price(q,held,w,width):
    go = recurrence(w,width)
    later = go(1,1,q,1,held)
    direct = (q-held)*w[0]
    cut = direct*max(0,q-held-1)*w[0]
    inner = direct*min(1,(q-held-1)*w[1]+go(1,2,q-1,1,held)) if direct else F()
    on = min(F(1),direct+later)
    off = min(on,later+cut+inner)
    assert 0<=off<=on<=1
    return off,on


@cache
def columns(q,i,busy):
    k = widths(q)
    depth = height(q)
    if i<10 and (1<<(10-i))>k[10]:
        return (F(),)*10,0
    def coeff(d):
        if not 10<=i+d<=48 or (depth is not None and d>=depth):
            return F()
        # Radius two requires an earlier shared read. A departure
        # after that read is at layer >=11, with >=9 fresh bits
        # required for radii <=127. Keep larger radii unrestricted.
        radius = 1 if i+d<20 and d<=6 else 2
        return max(segment(r,b)[i+d,d] for r in range(1,radius+1)
                   for b in range(1+busy))
    return tuple(map(coeff,range(10))),k[i+10] if depth is None and i<39 else 0


@cache
def pack(off,on):
    return ' '.join(encode(x.numerator,x.denominator) for x in (off,on-off))


def emit(f,q):
    print(q,file=f)
    for b in range(10):
        for d in range(q+1):
            for busy in (False,True):
                for i in range(5*b+1,min(5*b+6,49)):
                    print(pack(*price(q,d,*columns(q,i,busy))),file=f)


def solve(loads,write):
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile(mode='w+') as f:
        exe = Path(tmp)/'transfer'
        subprocess.run(['g++','-std=c++17','-O3',str(Path(__file__).with_suffix('.cpp')),
                        '-o',exe],check=True)
        write(f,max(loads))
        for q in loads:
            emit(f,q)
            recurrence.cache_clear()
            print("prepared",q,flush=True)
        f.seek(0)
        with subprocess.Popen([exe],stdin=f,stdout=subprocess.PIPE,text=True) as proc:
            for q in loads:
                load,*v = map(int,proc.stdout.readline().split())
                assert load==q and len(v)==14
                yield q,[x*F(2)**e for x,e in zip(v[::2],v[1::2],strict=True)]
            assert not proc.stdout.read() and proc.wait()==0


def totals(v,base):
    control,d,x,m,e,y,z = v
    assert 0<=d<=x and 0<=e<=y and min(z,m)>=0
    assert control==F(base['direct'])
    # Maxima and outward rounding now occur separately in the two branches.
    assert control*F(9999,10000)<=d+e
    a = min(F(base['coverage']),x+y,F(base['direct'])+m+z)
    return a,min(a,F(base['marked']),m+z)


def main(write):
    if not __debug__:
        raise RuntimeError('Assertions required')
    rows = []
    base = {r['q']:r for r in json.loads((AUDIT/'coverage_transfer.json').read_text())}
    for q,v in solve(LOADS,write):
        a,m = totals(v,base[q])
        rows.append(dict(q=q,parts=list(map(str,v)),coverage=str(a),marked=str(m)))
        print(q,float(a),float(m),flush=True)
    if '--write' in sys.argv:
        (AUDIT/'cohort_transfer.json').write_text(json.dumps(rows,indent=2)+'\n')


if __name__=='__main__':
    main(lambda f,q:write_laws(f,kernels(q),q))
