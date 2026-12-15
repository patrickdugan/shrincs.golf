"""Separate action-gated immediate completions from the other certificates."""
from fractions import Fraction as F
from functools import cache
from typing import NamedTuple

from leaf_bridge import M, price, profiles, sites, timed_bridges


class Gate(NamedTuple):
    direct: F       # outer hit, conditional on an off action in next slot
    cut: F          # two specified parents, no direct action
    inner: F        # outer parent and a virtual inner child
    later: F        # no immediate outer hit, includes truncated frontiers
    off: F          # total when no next action
    on: F           # total with a next action


@cache
def other(q,w,limit):
    # The outer parent has already used one label. With no near
    # parent, its missing child must be virtual. Follow the outer
    # half of this child, away from the boundary shared with the
    # target. Its first candidate is at relative level one, then
    # two witnesses at level two, and so on.
    return min(F(1),(q-1)*w[1]+price(q-1,w,limit,start=2))


@cache
def gates(q):
    result=[]
    for i,p in enumerate(profiles(q),1):
        w=tuple(timed_bridges().get((i+k,k),F()) for k in range(10))
        limit=sites(q)[i+10] if i<39 else 0
        a=p.complete[0]
        if a:
            assert a==q*w[0]
            # No positive off action at i. A near donor must then
            # cut the target itself. Drop its bit test, keep BOTH
            # occupied parent sites and all later direct contacts.
            cut=a*(q-1)*w[0]
            inner=a*other(q,w,limit) if i<48 else F()
            later=min(sum(p.complete[1:])+p.unfinished,price(q,w,limit,start=1))
        else:
            cut=inner=F()
            later=p.weight
        off=min(p.weight,later+cut+inner)
        on=min(p.weight,later+a)
        assert 0<=off<=on<=p.weight<=1
        result.append(Gate(a,cut,inner,later,off,on))
    return tuple(result)


def check_edges():
    # At a given calendar layer, include all boundaries of each
    # target sibling interval except its inner edge. This covers
    # the extra tests inside the virtual inner child too. Edges 0
    # and 1 are reserved for near contacts at the current date.
    for x in range(1024):
        used={0,1}
        for k in range(10):
            width=1<<k
            lo=width-x%width
            if x&width:
                # Use signed remainder for the right endpoint.
                edges={i%M for i in range(-width-(x%width),-(x%width))}
            else:
                edges={i%M for i in range(lo+1,lo+width+1)}
            assert len(edges)==width and used.isdisjoint(edges)
            used.update(edges)


def check():
    check_edges()
    from water_virtual import geometry
    geometry()
    for q in (2,4,8,11,32,80):
        v=gates(q)
        assert len(v)==48 and all(not x.direct for x in v[:9])
        assert v[-1].off==v[-1].cut==q*(q-1)*F(1,512)**2
        assert v[-1].on==q*F(1,512)
        assert v[9].direct==F(q,120)
        assert all(g.on-g.off<=g.direct for g in v)
        print(q,'seam absent/present',v[9].off,v[9].on,
              'last absent/present',v[-1].off,v[-1].on,flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
