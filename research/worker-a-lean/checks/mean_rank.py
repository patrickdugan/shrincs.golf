"""Exact one-word integrals for the direct positive-contact expansion."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import tempfile
from functools import cache
from math import comb

from mean_all30 import failure_corners, R
from water_bin_kernel import primitives


def eligible(t):
    # A virtual sibling can occur at slots 0..47 only.
    assert t in (4,5)
    return 5 if t==5 else 3


def corners(t, marks=0, *, subset=None):
    x,coeff = failure_corners()
    assert 0<=marks<=eligible(t)
    if subset is not None:
        assert marks==0 and 0<=subset<1<<eligible(t)
        # Keep just this subset of grants, before inclusion-exclusion.
        ix = [i for i in range(eligible(t)) if subset>>i&1]
        coeff = [int(c)*int(all(row[i]==7 for i in ix))
                 for row,c in zip(x,coeff,strict=True)]
    elif marks:
        # A required failure is incompatible with granting a mask at
        # that slot. Sum over subsets of the other eligible coordinates.
        coeff = [int(c)*comb(int((row[:eligible(t)]==7).sum()),marks)
                 for row,c in zip(x,coeff,strict=True)]
    def law(rates):
        a,d,s,_ = primitives(rates,0)
        b = a[tuple(x.T)].copy()
        b[:,2] -= s
        assert b.min()>=0 and d==R<<t
        return b
    v = law((1,)*t)
    pins = [law(tuple(int(i==j) for j in range(t))) for i in range(t)]
    assert (sum(p[:,2:4] for p in pins)==v[:,2:4]).all()
    return [' '.join(map(str,[c,*v[i,:4],*(k for p in pins for k in p[i,2:4])]))+'\n'
            for i,c in enumerate(coeff) if c]


def denomin(t,n,j,slot):
    scale = R<<t
    return R*scale**n*(3*scale//2)**j*t**(j-int(slot>=0))


def build(t,limit,workers=3,*,marks=0,subset=None):
    data = corners(t,marks,subset=subset)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'rank'
        subprocess.run(['g++','-std=c++17','-O3',str(Path(__file__).with_suffix('.cpp')),
                        '-o',exe,'-lgmpxx','-lgmp'],check=True)
        def part(i):
            s = f'{t} {limit}\n'+''.join(data[i::workers])
            return subprocess.check_output([exe],input=s,text=True).splitlines()
        result = {}
        with ThreadPoolExecutor(workers) as pool:
            for rows in zip(*pool.map(part,range(workers)),strict=True):
                terms = [list(map(int,row.split())) for row in rows]
                n,j,slot = terms[0][:3]
                assert all(x[:3]==[n,j,slot] for x in terms)
                v = list(map(sum,zip(*(x[3:] for x in terms),strict=True)))
                den = denomin(t,n,j,slot)
                assert min(v)>=0 and sum(v)<=den*comb(eligible(t),marks)
                result[n,j,slot] = v
    for (n,j,u),row in result.items():
        if u==0:
            assert list(map(sum,zip(*(result[n,j,i] for i in range(t)))))==result[n,j,-1]
    assert sum(u==-1 for n,j,u in result)==comb(limit+2,2)
    return result


def failure_laws(t,limit):
    """Disjoint word masses indexed by the exact set of failed tests.

    A word failing an ineligible test contributes to no subset. For
    grants S the rank counts exactly the failures F contained in S.
    Invert on integers, before any dyadic encoding or age maxima.
    """
    size = 1<<eligible(t)
    rows = [build(t,limit,subset=s) for s in range(size)]
    for key in rows[0]:
        full = rows[-1][key].copy()
        for i in range(eligible(t)):
            for s in range(size):
                if s>>i&1:
                    a,b = rows[s][key],rows[s^(1<<i)][key]
                    rows[s][key] = [x-y for x,y in zip(a,b,strict=True)]
        for x,values in zip(full,zip(*(row[key] for row in rows),strict=True),strict=True):
            assert min(values)>=0 and sum(values)==x
    return rows


def check_failures(t):
    rows = failure_laws(t,3)
    for m in range(eligible(t)+1):
        # Each exact failure set of size f is covered by C(t-f,m-f)
        # of the old size-m mask subsets, independently of its slots.
        law = build(t,3,marks=m)
        for key,v in law.items():
            out = [0]*len(v)
            for s,row in enumerate(rows):
                f = s.bit_count()
                if f<=m:
                    mult = comb(eligible(t)-f,m-f)
                    out = [x+mult*y for x,y in zip(out,row[key],strict=True)]
            assert out==v
    print(t,'slots, exact failed sets recover every mask count and pin')


def check(t,result):
    from water_bin_kernel import distribution,pinned,S
    # Each nonempty rank in bin h lies in (1190*2^(-(h+1)/32),1190*2^(-h/32)].
    ends = [next(r for r in range(1190,-1,-1) if (r**32<<h)<=1190**32)
            for h in range(328)]
    for n,j,u in [(0,0,-1),(1,0,-1),(2,1,0),(1,2,t-1),(3,2,-1),(1,3,1)]:
        law = (distribution(n,j,(1,)*t,0,range(n+j+1) if t==5 else (0,),selected=True)
               if u<0 else pinned(n,j,t,u))
        den = denomin(t,n,j,u)
        for k,v in law.items():
            a = sum(max(0,x-2)*(ends[h+1]+1) for h,x in enumerate(v))
            b = sum(x*ends[h] for h,x in enumerate(v))
            assert a*den<=result[n,j,u][k]*R*S<=b*den
    if t==5:
        assert result[1,0,-1][-1]==R
    print(t,'slots verified through',max(n+j for n,j,_ in result),'active donors',flush=True)


def check_marks(t):
    from water_bin_kernel import distribution,S
    # Recombine the exact mask coefficients and compare against the
    # independent histogram kernel with optional weight 1/8.
    laws = [build(t,3,marks=m) for m in range(eligible(t)+1)]
    assert laws[-1][0,0,-1] == [R if t==5 else 0]
    ends = [next(r for r in range(R,-1,-1) if (r**32<<h)<=R**32)
            for h in range(328)]
    for n,j in [(0,0),(1,0),(0,2),(2,1),(1,2)]:
        hist = distribution(n,j,(1,)*t,8,range(n+j+1) if t==5 else (0,),selected=True)
        for k,row in hist.items():
            value = sum(law[n,j,-1][k]*8**(eligible(t)-m) for m,law in enumerate(laws))
            den = denomin(t,n,j,-1)*8**eligible(t)
            lo = sum(max(0,x-2)*(ends[h+1]+1) for h,x in enumerate(row))
            hi = sum(x*ends[h] for h,x in enumerate(row))
            assert lo*den<=value*R*S<=hi*den
    print(t,'slots, all virtual mask coefficients checked')


if __name__=='__main__':
    for t in (4,5):
        check(t,build(t,6))
        check_marks(t)
        check_failures(t)
