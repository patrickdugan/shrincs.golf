"""Adjacent-block transfer. Exact count windows at eight and grouped windows above eight."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import json
import subprocess
import sys
import tempfile

from activation_sites import Q, window_price
import cohort_transfer as cohort
from interval_support import interval, M
from leaf_bridge import radius
from virtual_height import height, disjoint

from cohort_transfer import pack
from coverage_transfer import AUDIT, caps, kernels, write_laws


LOADS = range(9,33)


def solve(laws):
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile(mode='w+') as f:
        exe = Path(tmp)/'transfer'
        subprocess.run(['g++','-std=c++17','-O3',str(Path(__file__).with_suffix('.cpp')),
                        '-o',exe],check=True)
        write_laws(f,laws,Q)
        for l in range(10):
            for d in range(Q+1):
                for r in range(Q-d+1):
                    for s in range(Q-r+1):
                        for c in range(s+1):
                            for sleep in range(min(2,Q-r-d)+1):
                                for i in range(5*l+1,min(5*l+6,49)):
                                    print(pack(*window_price(i,d,Q-r,s,c,sleep)),file=f)
            print('prepared block',l,flush=True)
        f.seek(0)
        data = subprocess.check_output([exe],text=True,stdin=f).splitlines()
    assert len(data)==2*Q+1
    parts = []
    for j,line in enumerate(data):
        a,*v = map(int,line.split())
        assert a==j and len(v)==6
        d,x,m = (z*F(2)**e for z,e in zip(v[::2],v[1::2],strict=True))
        parts.append(dict(direct=str(d),transfer=str(x),marked=str(m)))
    return parts


def totals(parts,baseline):
    assert len(parts)==len(baseline['parts'])==2*Q+1 and baseline['q']==Q
    for x,y in zip(parts,baseline['parts'],strict=True):
        assert 0<=F(x['direct'])<=F(x['transfer']) and F(x['marked'])>=0
        # The extra maxima can raise the direct endpoint slightly.
        assert F(y['direct'])*F(9999,10000)<=F(x['direct'])<=F(y['direct'])*F(101,100)
    total = sum(F(p['transfer']) for p in parts)
    marked = sum(F(p['marked']) for p in parts)
    assert 0<total<caps()[Q]<F(baseline['coverage'])
    return total,min(marked,total,F(baseline['marked']))


def restore_depth(i):
    # Offset of the sibling in its block. Even a fresh departure of
    # radius two cannot reach an alternate site in this many bits.
    offset = (i-1)%5+1
    k = 4
    while k<10 and 3*2**(offset+k)-1 < M//2-radius(k):
        k += 1
    return k


def check_exclusions():
    assert disjoint(10) and not disjoint(11)
    for offset in range(1,6):
        for k in range(restore_depth(offset)):
            t = offset+k
            r = radius(k)
            assert 3*2**t-1 < M//2-r
            # Action slots in the current and following blocks. Equal
            # dates use disjoint sites (the cut needs a silent slot).
            for a in range(10):
                if t<a:
                    assert (2*r+3)*2**(a-t)-2 < 2*(M//2)
                if t>a:
                    assert 3*2**(t-a-1)-1 < M//2-r


@cache
def grouped_price(q,i,d,bucket):
    # With a next action, at least one additional label is unavailable.
    # It cannot be among the current on/acting labels (sleeping cohort).
    # If there are no later actions, every eligible early witness is
    # silent until the end, except possibly OTHER next-block labels.
    # Those too are unavailable until the restoration date.
    near,far = bucket&1,bucket>>1
    held = min(q,d+near)
    restore = restore_depth(i)
    quiet,limit = cohort.columns(q,i,False)
    active,_ = cohort.columns(q,i,True)
    w = active if far else quiet[:restore]+active[restore:] if near else quiet
    # The outer half and the inner child's outer half are each a
    # single subtree. Their surviving leaves occupy intervals of
    # lengths 512 and 256, with no wrap multiplicity.
    def frontier(start,used):
        width = min(limit,interval(q,i+10,10-start)) if limit else 0
        go = cohort.recurrence(w,width,restore) if width else terminal(w,restore)
        return go(1,start,q-used,1,held)
    later = frontier(1,0)
    immediate = (q-held)*w[0]
    on = min(F(1),later+immediate)
    off = on
    if immediate and later<1:
        cut = immediate*(q-held-1)*w[0]
        inner = immediate*min(1,(q-held-1)*w[1]+frontier(2,1))
        off = min(on,later+cut+inner)
    assert 0<=off<=on<=1
    return off,on


# Terminal windows have zero residual width and identical weights at
# every high load. Retain these recurrences across the load sweep.
terminal = cache(lambda w,restore: cohort.recurrence(w,0,restore))


def emit_grouped(f,q):
    print(q,file=f)
    for block in range(10):
        for d in range(q+1):
            for bucket in range(4):
                for i in range(5*block+1,min(5*block+6,49)):
                    print(cohort.pack(*grouped_price(q,i,d,bucket)),file=f)


def grouped(laws):
    check_exclusions()
    base = {r['q']:r for r in json.loads((AUDIT/'cohort_transfer.json').read_text())}
    source = Path(__file__).with_name('window_buckets.cpp')
    results = []
    for q,v in cohort.solve(LOADS,lambda f,q:write_laws(f,laws,q),
                            source=source,prepare=emit_grouped):
        # Intersect only after adding all disjoint buckets.
        ref = base[q]
        assert v[0]==F(ref['parts'][0])
        m,z = grouped_totals(v,ref)
        saturated = sum(grouped_price(q,i,0,0)[0]==1 for i in range(1,49))
        results.append(dict(q=q,parts=list(map(str,v)),coverage=str(m),marked=str(z),
                            height=height(q),saturated=saturated))
        print('load',q,'coverage / cohort',float(m/F(ref['coverage'])),
              'quiet saturated',saturated,flush=True)
    return results


def grouped_totals(v,ref):
    control,d,x,m,e,y,z = v
    assert control==F(ref['parts'][0]) and control*F(9999,10000)<=d+e
    assert 0<=d<=x and 0<=e<=y and min(m,z)>=0
    total = min(x+y,control+m+z,F(ref['coverage']))
    return total,min(total,m+z,F(ref['marked']))


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    laws = kernels(max(LOADS))
    rows = grouped(laws)
    base = next(x for x in json.loads((AUDIT/'activation_transfer.json').read_text()) if x['q']==Q)
    parts = solve(laws)
    total,marked = totals(parts,base)
    report = dict(q=Q,parts=parts,grouped=rows,coverage=str(total),marked=str(marked),ratio=str(total/caps()[Q]))
    print('load',Q,'coverage',report['ratio'],float(total/caps()[Q]))
    if '--write' in sys.argv:
        (AUDIT/'window_transfer.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':
    main()
