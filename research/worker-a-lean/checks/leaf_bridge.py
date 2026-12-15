"""Joint charges for the outer child with direct word histories retained.

A factor for a new site is certified on each segment between direct
actions. Products over distinct mandatory sites are therefore safe even
on overlapping dates or when a donor recurs in a different subtree.
"""
from fractions import Fraction as F
from functools import cache
from math import perm
from typing import NamedTuple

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
def timed_bridges():
    # At layer 48 no further direct action is possible. Work backwards,
    # allowing a larger potential whenever every remaining continuation
    # (another selected witness, a direct action, or silence) permits it.
    # Never use a different potential for different sibling subtrees.
    old = bridges()
    p = {}
    for j in reversed(range(10,49)):
        for i in range(10):
            bound = F(1)
            for g in range(1,49-j):
                reach = (2*radius(i)+3)*(1<<g)-2
                if reach>=2*(M//2):
                    bound = min(bound,BASE/atom(g))
                for k in range(10):
                    if reach>=2*(M//2-radius(k)):
                        bound = min(bound,p[j+g,k]*old[k]/atom(g))
            assert min(1,BASE/step(i,-1))<=bound<=1
            p[j,i] = bound
    out = {}
    for j in range(10,49):
        for k in range(10):
            need = max(atom(g) for g in range(j+1)
                       if 3*(1<<g)-1>=M//2-radius(k))
            for g in range(1,j-9):
                for i in range(10):
                    reach = (2*radius(i)+3)*(1<<g)-2
                    if reach>=2*(M//2-radius(k)):
                        need = max(need,p[j-g,i]*atom(g))
            out[j,k] = need/p[j,k]
            assert out[j,k]<=old[k]
    return out


@cache
def outer(q,first,end,limit,w):
    # No alternate parents before the seam or at the terminal.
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


class Profile(NamedTuple):
    complete: tuple
    unfinished: F
    joint: F

    @property
    def weight(self):
        return min(self.joint, sum(self.complete) + self.unfinished)


@cache
def profile(q, first, end, limit, w):
    """Completion of the disjoint outer obligation, including the seam.

    The inner parent can already be a direct contact. Charging a second
    independent label there would lose the history in leaf_return.
    """
    def depth(d):
        if d>end or d<=first or d>q:
            return F()
        if d==1:
            return min(F(1), q*w[0])
        # A single unbroken run, no hits until the last step. When
        # even this summand reaches one we can discard this test.
        need = (1<<(d-2))+1
        if need<=q and perm(q,need)*w[d-1]**need>=1:
            return F(1)
        return price(q,w,0,start=1,complete=d)

    completed = tuple(depth(d) for d in range(1,11))
    tail = price(q,w,limit,start=1,unfinished=True) if limit else F()
    # Dropping the depth distinction at an intermediate state can
    # improve the union estimate. Both bounds use the same witnesses.
    return Profile(completed, tail, outer(q,first,end,limit,w))


@cache
def profiles(q):
    bounds = sites(q)
    def slot(i):
        assert 1<=i<=48
        if i<10 and (1<<(10-i))>bounds[10]:
            return Profile((F(),)*10,F(),F())
        width = bounds[i+10] if i<39 else 0
        w = tuple(timed_bridges().get((i+k,k),F()) for k in range(10))
        return profile(q,max(0,10-i),min(10,49-i),width,w)
    return tuple(slot(i) for i in range(1,49))


def charges(q):
    rows = profiles(q)
    return [max(x.weight for x in rows[i:i+5]) for i in range(0,48,5)]


def check():
    outer_geometry()
    assert bridges()[0]==F(1,120)
    assert all(atom(g)<=F(15,32768) for g in range(15,50))
    for q in (4,11,17,32,80):
        rows = profiles(q)
        assert len(rows)==48
        for i,x in enumerate(rows,1):
            assert all(v==0 for d,v in enumerate(x.complete,1)
                       if i+d<=10 or d>q or i+d>49)
            if i>=39:
                assert x.unfinished==0
        assert rows[-1].weight==q*F(1,512)
        assert rows[9].complete[0]==q*bridges()[0]
        assert rows[9].complete[1]==min(1,perm(q,2)*bridges()[1]**2)
        c = charges(q)
        assert len(c)==10 and all(0<=x<=1 for x in c)
        print(q,*map(float,c),flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
