"""Ten pinned blocks with a separate simultaneous witness price per slot.

The rank polynomial is indexed by exact failed sets. A history needing
m virtual masks pays the product of all m prices, including across blocks.
No unconditional single-site probability is multiplied by a direct mean.
"""
from pathlib import Path
import subprocess
import tempfile
from fractions import Fraction as F
from functools import cache
from math import comb, perm
import json
import sys

from leaf_bridge import profiles
from gate_bridge import gates
from gate_rank import gated, check as check_gated
from mean_pinned import encode
from water_slot_ages import schedules
from mean_all30 import BASE, caps
from mean_rank import failure_laws, denomin

AUDIT = BASE/'audit'


def kernels(limit):
    return {t:failure_laws(t,limit) for t in (4,5)}


@cache
def unrestricted(t,n,j):
    # Cross-check the all-granted outgoing law at every active count.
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
    return [law[n,j,u] for law in laws[t]],denomin(t,n,j,u)


def write_laws(f,laws,limit):
    print(limit,file=f)
    for t in (5,4):
        joint=gated(t,min(8,limit))
        check_gated(t,min(8,limit),joint,laws[t])
        for age,radius in ((2,1),(2,2),(3,2)):
            for row in schedules(age,radius,t):
                print(*row,file=f)
        # An unpinned j-label word chooses j slots independently. Any
        # r prescribed distinct slots require an injection into labels.
        for j in range(limit+1):
            for r in range(t+1):
                print(encode(min(perm(j,r),t**r),t**r),file=f)
        for n in range(limit+1):
            for j in range(limit+1-n):
                pin = j==1 or 2<=j<=4 and n+j<=8
                for u in (range(t) if pin else (-1,)):
                    rows,d = coefficients(laws,t,n,j,u)
                    if t==5 and u<0:
                        v,den = unrestricted(t,n,j)
                        assert [x*d for x in v]==[den*sum(col) for col in zip(*rows,strict=True)]
                    entries = (encode(x,d) for v in zip(*rows,strict=True) for x in v)
                    extra=joint.get((n,j,u),{})
                    mask=0 if not j else 1<<u if j==1 else -1
                    assert extra or mask>=0 or (u==-1 and n+j>8)
                    print(n,j,u,len(extra),mask,*entries,file=f)
                    for g,values in extra.items():
                        print(g,*(encode(x,d) for x in values),file=f)
        print(-1,file=f)


def slot_weights(q):
    return [(x.off,x.on) for x in gates(q)]


def solve(laws,loads,weights=slot_weights):
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile(mode='w+') as f:
        exe = Path(tmp)/'transfer'
        subprocess.run(['g++','-std=c++17','-O3',str(Path(__file__).with_suffix('.cpp')),
                        '-o',exe],check=True)
        write_laws(f,laws,max(loads))
        for q in loads:
            w = weights(q)
            assert len(w)==48 and all(0<=x<=y<=1 for x,y in w)
            print(q,*(encode(v.numerator,v.denominator) for x,y in w for v in (x,y-x)),file=f)
        f.seek(0)
        with subprocess.Popen([exe],stdin=f,stdout=subprocess.PIPE,text=True) as proc:
            for q,line in zip(loads,proc.stdout,strict=True):
                i,*v = map(int,line.split())
                assert i==q and len(v)==6
                yield q,[x*F(2)**e for x,e in zip(v[::2],v[1::2],strict=True)]
            assert proc.wait()==0


def check(laws):
    from mean_pinned_check import reference
    from leaf_return import check as check_return
    check_return()
    q = 4
    # Recombine optional grants directly with a rational B^-m inside
    # every block. This checks products spanning block boundaries,
    # without using the native outward rounding or the old prior.
    for w in (F(0),F(1,8)):
        def row(t,key):
            return [sum(x*w**s.bit_count() for s,x in enumerate(col))
                    for col in zip(*(r[key] for r in laws[t]),strict=True)]
        kernels = {t:{k:row(t,k) for k in laws[t][0] if k[0]+k[1]<=q} for t in (4,5)}
        exact = reference(q,kernels)
        [(_, (direct,total,marked))] = solve(laws,[q],lambda _: [(w,w)]*48)
        assert exact<=total<=exact*F(100001,100000)
        if not w:
            assert marked==0 and direct==total
        print('uniform mask weight',w,'exact',exact,'native upper',total)



def check_carry(laws):
    # Independent Fraction recursion. The end of a block asks for
    # the action flag on the next block, even on a word boundary.
    from itertools import product
    q=4
    joint={t:gated(t,q) for t in (4,5)}
    def exact(weights):
        @cache
        def go(b,n,a,d,c,required):
            if b==10:
                return F(not required)
            t=4 if b==9 else 5
            cold=q-n-a-d-c
            rate=64 if b>=4 else 32
            @cache
            def part(j,u):
                rows,den=coefficients(laws,t,n,j,u)
                if j<2:
                    by={0 if not j else 1<<u:[v for col in zip(*rows,strict=True) for v in col]}
                else:
                    by=joint[t][n,j,u]
                size=len(rows)
                total=F()
                for g,nums in by.items():
                    if required and not g&1:
                        continue
                    for s in range(size):
                        cost=F(1)
                        for i in range(t-1):
                            if s>>i&1:
                                cost*=weights[5*b+i][g>>(i+1)&1]
                        if not cost:
                            continue
                        for k,x in enumerate(nums[s::size]):
                            if not x:
                                continue
                            args=b+1,k,n+j-k,a,min(d,q-n-a-j)
                            z=go(*args,False)
                            if s&16:
                                off,on=weights[5*b+4]
                                z=off*z+(on-off)*go(*args,True)
                            total+=cost*x*z
                return total/den
            v=F()
            for i,l,m in product(range(d+1),range(c+1),range(cold+1)):
                j=i+l+m
                if b<2 and j:
                    continue
                z=comb(d,i)*comb(c,l)*comb(cold,m)*F((3*t)**j*rate**i*32**l*15**m,65536**j)
                if j:
                    if i:
                        h=schedules(2,2 if b>=4 else 1,t)
                        scale=rate
                    elif l:
                        h=(*schedules(3,2,t),(15,)*t)
                        scale=32
                    else:
                        h=[(15,)*t]
                        scale=15
                    z*=max(sum(x*part(j,u) for u,x in enumerate(r)) for r in h)/(t*scale)
                else:
                    z*=part(0,-1)
                v+=z
            return v
        return sum(F(comb(q,n),2**q)*go(0,n,q-n,0,0,False) for n in range(q+1))
    weights=slot_weights(q)
    ref=exact(weights)
    # Repeat an identical load to catch stale entries in reusable tables.
    for _,(_,total,_) in solve(laws,[q,q]):
        assert ref<=total<=ref*F(100001,100000)
    print('q=4 gated ratio',float(ref/caps()[4]),'native upper',float(total/caps()[4]))


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    limits = caps()
    pins = {x['q']:F(x['direct_mean_upper']) for x in
            json.loads((AUDIT/'mean_pinned.json').read_text())}
    loads = [4,11] if '--screen' in sys.argv else sorted(set(limits)|set(range(2,33)))
    laws = kernels(max(loads))
    if '--check' in sys.argv:
        check(laws)
        check_carry(laws)
    rows = []
    for q,(direct,total,marked) in solve(laws,loads):
        if q in pins:
            assert direct==pins[q]
        assert 0<=direct<=total and marked>=0
        # Split histories at the first virtual mask for a second bound.
        coverage = min(F(1),total,direct+marked)
        marked = min(marked,coverage)
        cap = limits.get(q,F(1))
        print(q,'coverage/cap',float(coverage/cap),'marked/cap',float(marked/cap),flush=True)
        rows.append(dict(q=q,direct=str(direct),coverage=str(coverage),marked=str(marked),
                         transfer=str(total),slot_weights=[str(x.on) for x in gates(q)],
                         gates=[{k:str(v) for k,v in x._asdict().items()} for x in gates(q)],
                         witnesses=[dict(complete=list(map(str,x.complete)),
                                         unfinished=str(x.unfinished),joint=str(x.joint))
                                    for x in profiles(q)]))
    if '--write' in sys.argv:
        assert '--screen' not in sys.argv
        (AUDIT/'coverage_transfer.json').write_text(json.dumps(rows,indent=2)+'\n')


if __name__=='__main__':
    main()
