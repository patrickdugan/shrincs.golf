"""Positive suffix support, retaining the reachable interval at a checkpoint."""
from functools import cache
from itertools import combinations_with_replacement, product

import numpy as np

from partner_support import M, partner_counts, support, widths
from virtual_height import height


@cache
def rewards(m,d,n):
    """Maximize the sum of supplied child weights on one path.

    Translate by the all-zero extension of the common prefix. At
    depth t, positions in [0, 2^(d+t)) have their full multiplicity
    mod m. An occupied x supplies one child to each alternate parent
    x +/- 1/2. Its own two children are never charged to this sum.
    """
    assert m%2 and d>=1 and n>=0 and d+n<=50
    x = np.arange(m,dtype=np.int64)
    a = np.zeros(m,dtype=np.int64)
    z,y = 2*x%m,(2*x+1)%m
    left,right = (x+m//2)%m,(x+m//2+1)%m
    for t in reversed(range(n)):
        base,r = divmod(1<<(d+t),m)
        hits = 2*base+(left<r)+(right<r)
        a = np.maximum(a[z],a[y])+(hits<<(n-1-t))
    # A suffix has one of two possible multiplicities at its start.
    base,r = divmod(1<<d,m)
    assert 0<r<m and 0<=a.min()<=a.max()<=n*(1<<(d+n))
    return int(a.max()),int(a[:r].max()),base


def count(m,q,d,n,limit):
    # For a virtual start, at most limit leaf units are left unsupplied.
    # Each occupied start can instead be counted directly with this fee.
    fee = (1<<n)-limit
    assert fee>0
    any_pos,extra,base = rewards(m,d,n)
    return q*base+q*max(any_pos,extra+fee)//fee


@cache
def interval(q,j,d):
    k = widths(q)
    bound = k[j]*(((1<<d)+M-1)//M)
    if j<10:
        return bound
    depth = height(q)
    for n in range(1,min(49-j,depth or 39)+1):
        # Unpaid leaves are necessarily unoccupied. At least one
        # occupied residue lies in the known set. If the tree closes
        # or reaches the last layer, there are no unpaid leaves.
        scale = 1<<n
        limit = 0 if j+n==49 or n==depth else (k[j+n]-1)*((scale+M-1)//M)
        if limit<scale:
            bound = min(bound,count(M,q,d,n,limit))
    return bound


@cache
def tails(q):
    t = {49:1}
    for i in reversed(range(-1,49)):
        t[i] = min(1<<(49-i),min(interval(q,j,j-i)*t[j] for j in range(i+1,50)))
        assert t[i]<=support(q)[i]
    return t


def split_caps(q):
    t = tails(q)
    return t[-1],[min(2*a,2*t[h],t[h-1]) for h,a in enumerate(partner_counts(q))]


def check():
    # Independent small-ring calculation. Enumerate actual paths and
    # propagate known sets backward. Include wrap and repeated donors.
    cases = 0
    for m,n in ((5,3),(7,2),(9,2)):
        paths = []
        for start in range(m):
            for bits in product(range(2),repeat=n):
                seq = [start]
                for b in bits:
                    seq.append((2*seq[-1]+b)%m)
                paths.append(seq)
        for q in (1,2,3):
            caps = [count(m,q,d,n,0) for d in range(1,7)]
            for family in combinations_with_replacement(paths,q):
                known = {p[-1] for p in family}
                for t in reversed(range(n)):
                    children = known | {(2*p[t]+b)%m for b in range(2) for p in family}
                    known = {x for x in range(m) if 2*x%m in children and (2*x+1)%m in children}
                for d,cap in enumerate(caps,1):
                    assert sum(i%m in known for i in range(1<<d))<=cap
                cases += 1
    print('Checked',cases,'families at six prefix lengths')
    for q in range(2,33):
        whole,sides = split_caps(q)
        assert len(sides)==46 and whole>0
        print(q,support(q)[-1],whole)
    assert tails(4)[-1]<=4096 and tails(8)[-1]<=937024


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
