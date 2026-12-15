"""Conditional ten-word laws for fixed target and donor paths."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import prod

from water_contact import block,delta,unit,bin32
from water_fixed import M,R,points


def sibling(x,i):
    return (2*x[i]+1-((x[i+1]-2*x[i])%M))%M


def geometry(paths):
    occ = [set(row) for row in zip(*paths,strict=True)]
    known = [set(a) for a in occ]
    for i in reversed(range(49)):
        usable = known[i+1] | {sibling(x,i) for x in paths}
        for y in usable:
            if (y+1)%M in usable:
                p = y*pow(2,-1,M)%M
                if p<min(M,1<<(i+1)):
                    known[i].add(p)
    return occ,known


def profile(target,donors,direct=False):
    x = points(target)
    paths = list(map(points,donors))
    occ,known = geometry(paths)
    out = []
    for i in range(49):
        y = sibling(x,i)
        mask = y in (occ if direct else known)[i+1]
        readers = tuple(j for j,v in enumerate(paths) if sibling(v,i)==y)
        out.append((mask,readers))
    out.append((False,tuple(j for j,v in enumerate(paths) if v[49]==x[49])))
    return tuple(out)


def signature(cols):
    mask = tuple(2 if m else 0 for m,_ in cols)
    donors = set().union(*(set(ds) for m,ds in cols if not m))
    reads = sorted(tuple(int(not m and j in ds) for m,ds in cols) for j in donors)
    return mask,tuple(reads)


@cache
def ranks(mask,reads):
    # Every donor uses the same word on all of its reading coordinates.
    # This also treats an empty reader set at an unmasked slot as failure.
    c = block(mask).astype(object)
    for pattern in reads:
        c *= block(pattern).astype(object)
    pm = delta(c)
    assert pm.min()>=0
    h = Counter()
    for r,p in zip(unit.ravel(),pm.ravel()):
        if p:
            h[int(r)] += int(p)
    d = R**(1+len(reads))
    assert sum(h.values())==d
    return {r:F(z,d) for r,z in h.items()}


def laws(cols):
    assert len(cols)==50
    return [ranks(*signature(cols[i:i+5])) for i in range(0,50,5)]


def mean(cols):
    return prod(sum(r*z/R for r,z in h.items()) for h in laws(cols))


def bins(cols):
    v = {0:F(1)}
    for h in laws(cols):
        out = Counter()
        for r,p in h.items():
            if r:
                u = bin32(r)
                for k,x in v.items():
                    out[k+u] += x*p
        v = out
    return v


def pair_bound(x,y):
    # Cauchy-Schwarz per block also applies after the split.
    # The returned quantity bounds the square of the pair expectation.
    def square(h):
        return sum(r*r*z/R**2 for r,z in h.items())
    return prod(square(g)*square(h) for g,h in zip(laws(x),laws(y),strict=True))


def reader_test():
    # Keep all ordinary masks and reads of the nine other donors.
    # Supply both witnesses as readers throughout both touched blocks.
    # This deliberately tests the proposed single-mask replacement.
    others = [0]+[1<<(48-i) for i in range(5,15) if i not in (9,10)]
    donors = others+[1102<<39,(1103<<39)+(1<<38)]
    occ,known = geometry(list(map(points,donors)))
    assert len(donors)==11 and 1 in known[10]-occ[10]
    actual = profile(0,donors)
    proxy = list(profile(0,others))
    for i in range(5,15):
        m,r = proxy[i]
        proxy[i] = m or i==9,r+(9,10)
    assert all(m for m,r in actual[5:15])
    assert [i for i in range(5,15) if not proxy[i][0]]==[10]
    # Adding reader labels even on a masked slot is harmless.
    exact = mean(actual)
    replacement = mean(proxy)
    assert 0<replacement<exact
    print('Load eleven exact ten-block mean',exact)
    print('Single-mask replacement',replacement)
    print('Replacement divided by actual',float(replacement/exact))


def check():
    target = 0
    donors = [0,1102<<39,(1103<<39)+(1<<38)]
    paths = list(map(points,donors))
    occ,known = geometry(paths)
    assert 1 in known[10]-occ[10]
    assert sibling(paths[1],10)==2 and sibling(paths[2],10)==3
    assert 1 in occ[11]
    x = profile(target,donors)
    assert x[9][0] and x[10][0]
    # A single mask plus extra readers cannot replace the second
    # mask pointwise. Target depth six and all-zero donor digits
    # there are feasible. Other digits can sum to twelve.
    print('Virtual node at 10, directly occupied sibling at 11')
    print('Witness indices at 10',paths[1][10],paths[2][10])
    print('Witness indices at 11',paths[1][11],paths[2][11])
    print('Masks',tuple(i for i,(m,r) in enumerate(x) if m))
    for m in range(6):
        for n in (1,2):
            cols = ((True,()),)*m+((False,tuple(range(n))),)*(5-m)
            h = ranks(*signature(cols))
            assert sum(h.values())==1
            if n==1 and not m:
                assert h=={1:F(1)}
            if m==5:
                assert h=={R:F(1)}
            if n==2:
                print('Two readers, masks',m,'mean',sum(k*v/R for k,v in h.items()))
    assert mean(profile(0,[0]))==F(1,R**10)
    y = profile(donors[1],donors)
    assert mean(x)>=mean(profile(0,donors,True))>0
    assert sum(bins(x).values())==sum(bins(y).values())==1
    assert 0<pair_bound(x,y)<=1
    print('Ten blocks on both targets verified')
    print('First target exact mean',mean(x))
    print('Second target exact mean',mean(y))
    print('Squared joint mean upper',pair_bound(x,y))
    reader_test()


if __name__=='__main__':
    check()
