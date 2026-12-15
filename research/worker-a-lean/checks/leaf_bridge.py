"""Joint charges for the outer child with direct word histories retained.

A factor for a new site is certified on each segment between direct
actions. Products over distinct mandatory sites are therefore safe even
on overlapping dates or when a donor recurs in a different subtree.
"""
from fractions import Fraction as F
from functools import cache
from math import perm

from leaf_witness import M, price, sites, outer_geometry

BASE = F(15,32768)


def atom(g):
    n = 1<<g
    return F((n+M-1)//M,n)


def radius(k):
    # Distance from the target is at least 1101-radius(k). After
    # doubling, the small displacement has magnitude <= 2*radius+2.
    return (2<<k)-1 if k>=0 else 0


@cache
def step(i,k):
    return max(atom(g) for g in range(1,50)
               if (2*radius(i)+3)*(1<<g)-2 >= 2*(M//2-radius(k)))


@cache
def bridges():
    # At the end of a segment the potential is either discarded (no
    # next action), or pays for the next direct position at rate BASE.
    p = tuple(min(1,BASE/step(k,-1)) for k in range(10))
    w = []
    for k in range(10):
        initial = max(atom(g) for g in range(49)
                      if 3*(1<<g)-1 >= M//2-radius(k))
        w.append(max(initial,*(p[i]*step(i,k) for i in range(10)))/p[k])
        assert p[k]<=1 and p[k]*step(k,-1)<=BASE
    for k in range(10):
        for g in range(49):
            n = 1<<g
            if 3*n-1 >= M//2-radius(k):
                assert atom(g)<=p[k]*w[k]
            if not g:
                continue
            for i in range(10):
                if (2*radius(i)+3)*n-2 >= 2*(M//2-radius(k)):
                    assert p[i]*atom(g)<=p[k]*w[k]
    return tuple(w)


@cache
def outer(q,first,end,limit):
    # No alternate parents before the seam or at the terminal.
    w = tuple(a if first<=k<end else 0 for k,a in enumerate(bridges()))
    # The far child is supplied immediately or is itself virtual.
    if first>=end:
        return F(0) if limit<512 else F(1)
    if limit>=512:
        return F(1)
    # If the frontier can remain nonempty up to a level where
    # every site costs one, we can simply drop these tests.
    if end==10 and (1<<7)-q <= limit//4:
        return F(1)
    # With no earlier hits there is a single run of 2^(k-1)
    # positions. Filling all its boundaries can already cost one.
    for k in range(1,end):
        need = (1<<(k-1))+1
        if perm(q,need)*w[k]**need>=1:
            return F(1)
    return min(F(1),q*w[0]+price(q,w,limit,start=1))


def charges(q):
    width = max(sites(q).values())
    # Within a block use the longest available horizon and allow
    # alternate parents as soon as any slot in the block can use them.
    # At and after layer 39 the final width must be zero.
    def block(b):
        lo,hi = 5*b+1,5*b+5
        if hi<10 and (1<<(10-hi))>width:
            return F()
        return outer(q,max(0,10-hi),min(10,49-lo),0 if lo>=39 else width)
    return [block(b) for b in range(10)]


def check():
    outer_geometry()
    assert bridges()[0]==F(1,120)
    assert all(atom(g)<=F(15,32768) for g in range(15,50))
    for q in (4,11,17,32,80):
        c = charges(q)
        assert len(c)==10 and all(0<=x<=1 for x in c)
        print(q,*map(float,c),flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
