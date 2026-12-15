"""Simultaneous witness weights for histories of fixed activation count."""
from fractions import Fraction as F
from functools import cache
from itertools import permutations, product
from math import perm, prod

from virtual_height import height
from gate_bridge import Gate, other
from leaf_bridge import BASE, M, atom, price, radius, sites, timed_bridges


@cache
def segment(departure, returns, radii=tuple(radius(k) for k in range(10))):
    """Off segment from the last departure through its next action or silence.

    A terminal segment owes no action factor. The scale 1/512 in that
    case is just a choice of potential. Every check below uses integers
    or fractions, including every possible next witness and action date.
    """
    indices = range(len(radii))

    @cache
    def move(i,r):
        return max(atom(g) for g in range(1,50)
                   if (2*radii[i]+3)*(1<<g)-2 >= 2*(M//2-r))

    scale = BASE if returns else F(1,512)
    p = [min(F(1),scale/move(i,0)) for i in indices]
    initial = [max(atom(g) for g in range(49)
                   if (departure+1)*(1<<g)-1 >= M//2-radii[k]) for k in indices]
    goal = [max(initial[k],*(p[i]*move(i,radii[k]) for i in indices))/p[k] for k in indices]
    potential = {}
    for j in reversed(range(10,49)):
        for i in indices:
            bound = F(1)
            for g in range(1,49-j):
                reach = (2*radii[i]+3)*(1<<g)-2
                if returns and reach>=2*(M//2):
                    bound = min(bound,BASE/atom(g))
                for k in indices:
                    if reach>=2*(M//2-radii[k]):
                        bound = min(bound,potential[j+g,k]*goal[k]/atom(g))
            assert p[i]<=bound<=1
            potential[j,i] = bound

    weight = {}
    for j in range(10,49):
        for k in indices:
            need = max(atom(g) for g in range(j+1)
                       if (departure+1)*(1<<g)-1>=M//2-radii[k])
            for g in range(1,j-9):
                for i in indices:
                    if (2*radii[i]+3)*(1<<g)-2>=2*(M//2-radii[k]):
                        need = max(need,potential[j-g,i]*atom(g))
            weight[j,k] = need/potential[j,k]
            assert weight[j,k]<=goal[k]
    return weight


@cache
def classes(j,k,radii=tuple(radius(k) for k in range(10))):
    # A shared read is the only departure of radius two. A label with
    # one activation can never have both a previous and a next action.
    silent = segment(1,False,radii)[j,k]
    single = max(silent,segment(2,False,radii)[j,k],segment(1,True,radii)[j,k])
    repeated = max(single,segment(2,True,radii)[j,k])
    return silent,single,repeated


@cache
def average(q,count,j,k):
    if not 10<=j<=48:
        return F()
    a,b,c = classes(j,k)
    # For r repeaters, at most count-2r additional labels act.
    # Each edge uses the same ordering of labels, so sampling without
    # replacement within a root is dominated by independent draws.
    return max((q*a + r*(c-a) + min(count-2*r,q-r)*(b-a))/q
               for r in range(min(q,count//2)+1))


@cache
def slot(q,w,limit,can_expand):
    direct = q*w[0]
    later = price(q,w,limit,start=1)
    cut = direct*(q-1)*w[0]
    inner = direct*other(q,w,limit) if direct and can_expand else F()
    # The prices apply to the entire union of labelled witnesses at
    # this root. In particular the near and far sites cannot reuse a label.
    off = min(F(1),later+direct,later+cut+inner)
    on = min(F(1),later+direct)
    assert 0<=off<=on<=1 and on-off<=direct
    return Gate(direct,cut,inner,later,off,on)


@cache
def gates(q,count):
    bounds = sites(q)
    depth = height(q)
    result = []
    for i in range(1,49):
        if i<10 and (1<<(10-i))>bounds[10]:
            result.append(Gate(*(F(),)*6))
            continue
        # A longest branch of height d uses witness levels 0..d-1.
        w = tuple(average(q,count,i+k,k) if depth is None or k<depth else F()
                  for k in range(10))
        limit = bounds[i+10] if i<39 and depth is None else 0
        result.append(slot(q,w,limit,i<48))
    return tuple(result)


def check():
    assert segment(2,True)==timed_bridges()
    for j in range(10,49):
        for k in range(10):
            a,b,c = classes(j,k)
            assert 0<a<=b<=c
    # Exhaust all assignments to four labels for mixed witness depths.
    q = 4
    for levels in ((0,0),(0,1),(1,1,2),(1,2,2,3),(0,2,4,5)):
        columns = [classes(10+k,k) for k in levels]
        for kinds in product(range(3),repeat=q):
            mass = sum(prod(c[kinds[i]] for c,i in zip(columns,ix,strict=True))
                       for ix in permutations(range(q),len(columns)))
            assert mass<=perm(q,len(columns))*prod(average(q,sum(kinds),10+k,k) for k in levels)
    for count in range(2*q+1):
        g = gates(q,count)
        assert len(g)==48
        if count:
            assert all(x.off<=y.off and x.on<=y.on
                       for x,y in zip(gates(q,count-1),g,strict=True))
        print(q,count,'seam',g[9].off,g[9].on)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
