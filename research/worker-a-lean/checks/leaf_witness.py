"""Alternate-parent charges for completed and truncated virtual subtrees.

The default depth profile uses unconditioned labelled paths. A caller
using a word transfer has to supply its own simultaneous site bounds.
"""
from fractions import Fraction as F
from functools import cache
from math import comb, perm

from water_virtual import M, geometry
from water_windows import sites


@cache
def shapes(n, runs, count):
    # An interior alternate parent supplies two children, not one.
    # A boundary parent supplies just one child of the required set.
    assert 1 <= runs <= n
    rows = []
    for a in range(min(n-runs,count)+1):
        for b in range(min(2*runs,count-a)+1):
            j = a+b
            remaining = 2*n-2*a-b
            # Telescope from one required node to zero. At each
            # nonempty level pay at least 1 + n - remaining sites.
            assert j >= 1+n-remaining
            rows.append((j,remaining,comb(n-runs,a)*comb(2*runs,b)))
    return rows


def price(q, weights, limit, *, start=0, complete=None, unfinished=False):
    """Positive union certificate per root, without rounding.

    For completion at d pay at least d-start+1 distinct site hits.
    Otherwise stop at the indicated frontier width after ten steps.
    With unfinished=True count only nonempty frontiers at depth ten.
    With start=1 the initial state is just the outer child.
    """
    assert len(weights)==10 and 0<=start<10 and limit>=0
    assert all(isinstance(w,(int,F)) and w>=0 for w in weights)
    assert complete is None or start<complete<=10
    assert not (unfinished and complete is not None)
    stop = complete or 10

    @cache
    def go(n,k,m,max_runs):
        if not n:
            if unfinished or (complete is not None and k!=stop):
                return F()
            assert q-m >= k-start+1
            return F(1)
        width = 1 << (stop-k)
        if complete is None and n*width<=limit:
            return F(1)
        if k==stop:
            return F()
        # Even granting two removals per unused label cannot fit.
        if (n-m)*width > (limit if complete is None else 0):
            return F()
        if complete is not None and n+(stop-k)>m:
            return F()
        # It is always valid to discard all tests below this state.
        if weights[k]>=1 and complete is None:
            return F(1)
        costs = [perm(m,j)*weights[k]**j for j in range(min(2*n,m)+1)]
        best = F()
        for runs in range(1,min(n,max_runs)+1):
            total = F()
            for j,left,mult in shapes(n,runs,min(2*n,m)):
                if not costs[j]:
                    continue
                # Doubling preserves the run count. Removing a pair of
                # adjacent children can split at most one run. In
                # particular a level without hits cannot fragment it.
                interiors = 2*n-left-j
                total += mult*costs[j]*go(left,k+1,m-j,min(left,runs+interiors))
                if total>=1:
                    return F(1)
            best = max(best,total)
        return best

    result = go(1,start,q,1)
    go.cache_clear()
    return result


def outer_geometry():
    # In target-relative coordinates use integer boundary i for the
    # alternate parent i - 1/2. Grant the inner child and expand only
    # the outer half. Its endpoints include the middle boundary but
    # never the inner boundary of the whole sibling interval.
    for x in range(1024):
        taken = {0,1}
        for k in range(10):
            w = 1<<k
            near = w-1-x%w if x & w else x%w
            lo = w-near
            edges = range(lo+max(1,w//2),lo+w+1)
            if x & w:
                edges = [1-i for i in edges]
            edges = {i % M for i in edges}
            assert taken.isdisjoint(edges)
            taken.update(edges)


def check():
    geometry()
    outer_geometry()
    a = F(1,2048)
    for q in (4,11):
        p = [price(q,(a,)*10,0,complete=d) for d in range(1,11)]
        assert p[0]==perm(q,2)*a**2
        # Exactly one early hit, or neither early hit and all three
        # positions around the two adjacent children at depth one.
        assert p[1]==3*perm(q,3)*a**3
        assert all(not v for v in p[q-1:])
        print('q',q,'unconditional completion bounds')
        for d,v in enumerate(p,1):
            print(d,v)
        width = max(sites(q).values())
        tail = price(q,(a,)*10,width,unfinished=True)
        assert price(q,(a,)*10,width) <= sum(p)+tail
        assert price(q,(a,)*10,0,unfinished=True)==0
        assert price(q,(0,)*10,1024,unfinished=True)==1
        print('with truncated frontier',price(q,(a,)*10,width))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
