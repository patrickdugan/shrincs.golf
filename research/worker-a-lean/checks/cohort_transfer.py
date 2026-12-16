"""Full load sweep with donor exclusions and simultaneous witness prices."""
from fractions import Fraction as F
from functools import cache
import json
from math import lcm, perm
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
def recurrence(w,width,restore=4):
    # With m unused labels every product has denominator dividing D^m.
    # A j-hit transition consumes exactly j powers, even across restoration.
    D = lcm(*(x.denominator for x in w))
    rate = tuple(int(x*D) for x in w)

    end = max((k+1 for k,x in enumerate(rate) if x),default=0)

    @cache
    def costs(free,k):
        return tuple(perm(free,j)*rate[k]**j for j in range(free+1))

    @cache
    def go(n,k,m,runs,held):
        if held and k>=restore:
            return go(n,k,m,runs,0)
        one = D**m
        span = 1<<(10-k)
        if span*n<=width:
            return one
        if k==10 or (n-m)*span>width or (not width and (k>=end or n>=m)):
            return 0
        if rate[k]>=D:
            return one
        if not width and k+1==end:
            # Closing in a single level requires every interior and
            # both boundaries of every run. Multiplicity is one.
            free = m-held
            return min(one,max((costs(free,k)[n+r]*D**(m-n-r)
                                for r in range(1,min(runs,free-n)+1)),default=0))
        # The no-hit continuation occurs once at each run count. If it
        # alone saturates, no injection coefficients need be computed.
        empty = go(2*n,k+1,m,runs,held)
        if empty==one or not rate[k]:
            return empty
        free = m-held
        assert free>=0
        rates = costs(free,k)
        best = empty
        for r in range(1,min(n,runs)+1):
            total = empty if r==runs else go(2*n,k+1,m,r,held)
            for j,left,mult in shapes(n,r,min(2*n,free)):
                if not j:
                    continue
                child = go(left,k+1,m-j,min(left,r+2*n-left-j),held)
                total += rates[j]*mult*child
                if total>=one:
                    return one
            best = max(best,total)
        return best

    return lambda n,k,m,runs,held: F(go(n,k,m,runs,held),D**m)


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


def solve(loads,write,*,source=Path(__file__).with_suffix(".cpp"),prepare=emit):
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile(mode='w+') as f:
        exe = Path(tmp)/'transfer'
        subprocess.run(['g++','-std=c++17','-O3',str(source),
                        '-o',exe],check=True)
        write(f,max(loads))
        for q in loads:
            prepare(f,q)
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
