"""Load eight. Track the remaining labels of each activation class.

At the first four depths an on label or an off label acting in this
block cannot occupy a selected site. From depth four restore these
labels, keeping all previous witness selections removed.
"""
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import comb, factorial, perm, prod

from activation_bridge import M, classes, height, radius, segment
from leaf_witness import shapes

Q = 8
DEPTH = height(Q)
NEAR, MIDDLE = DEPTH, DEPTH+1
RADII = tuple(map(radius,range(DEPTH)))+(0,2)
DATES = tuple(range(DEPTH))+(0,1)
EMPTY = (0,0,0)


@cache
def choices(m,j):
    """Remaining counts, injections into j distinct sites, used counts."""
    a,b,c = m
    return [((a-r,b-s,c-t),comb(a,r)*comb(b,s)*comb(c,t)*factorial(j),(r,s,t))
            for r in range(min(a,j)+1) for s in range(min(b,j-r)+1)
            for t in [j-r-s] if t<=c]


@cache
def prices(w,offset=None):
    restore = 4 if offset is None else 10-offset
    @cache
    def hits(m,j,k):
        return [(rem,coeff*prod(x**p for x,p in zip(w[k],used,strict=True)))
                for rem,coeff,used in choices(m,j)]

    @cache
    def frontier(n,k,m,runs,held):
        if not n:
            return F(1)
        # At least n+1 further distinct hits are required to finish.
        if k>=DEPTH or n>=sum(m)+sum(held):
            return F()
        if k>=restore and any(held):
            return frontier(n,k,tuple(map(int.__add__,m,held)),runs,EMPTY)
        best = F()
        for r in range(1,min(n,runs)+1):
            z = F()
            for j,left,mult in shapes(n,r,sum(m)):
                if j and not any(w[k]):
                    continue
                interiors = 2*n-left-j
                for rem,coeff in hits(m,j,k):
                    z += coeff*mult*frontier(left,k+1,rem,min(left,r+interiors),held)
                    if z>=1:
                        return F(1)
            best = max(best,z)
        return best

    @cache
    def solve(m,held,slow=EMPTY):
        # A withheld sleeping label returns at depth one for
        # offset four and at depth two for earlier offsets.
        def restored(rem):
            return tuple(map(int.__add__,rem,slow))
        def middle(rem):
            return restored(rem) if offset==4 else rem
        # Both children depend on the same labels. Distinguish
        # neither boundary, middle only, both, and far only.
        later = frontier(2,2,restored(m),1,held)
        for rem,v in hits(middle(m),1,MIDDLE):
            full = rem if offset==4 else restored(rem)
            later += v*(frontier(1,2,full,1,held)+sum(x for _,x in hits(rem,1,1)))
        for rem,v in hits(middle(m),1,1):
            full = rem if offset==4 else restored(rem)
            later += v*frontier(1,2,full,1,held)
        immediate = cut = inner = F()
        for rem,v in hits(m,1,0):
            immediate += v
            cut += v*sum(x for _,x in hits(rem,1,NEAR))
            inner += v*min(1,sum(x for _,x in hits(middle(rem),1,MIDDLE))+
                           frontier(1,2,restored(rem),1,held))
        on = min(F(1),immediate+later)
        return min(on,later+cut+inner),on

    @cache
    def window(d,q,s,c,sleep):
        # q excludes next-block off actions. At most s remaining
        # labels can act later, and at most c of them acted earlier.
        assert 0<=c<=s<=q<=Q and 0<=sleep<=q-d
        off = on = F()
        for m,_,held in choices((q-s,s-c,c),d):
            for left,_,slow in choices(m,sleep):
                x,y = solve(left,held,slow)
                off,on = max(off,x),max(on,y)
        assert 0<=off<=on<=1
        return off,on

    if offset is not None:
        return window

    @cache
    def best(n,j,count):
        off = on = F()
        for c in range(min(Q,count//2)+1):
            # Promoting an unused label to a singleton only increases
            # its prices. The count bucket bounds singleton + 2*repeat.
            b = min(count-2*c,Q-c)
            if b+c<j:
                continue
            for m,_,held in choices((Q-b-c,b,c),n+j):
                if held[1]+held[2]>=j:
                    x,y = solve(m,held)
                    off,on = max(off,x),max(on,y)
        assert 0<=off<=on<=1
        return off,on
    return best


@cache
def at(i):
    assert 1<=i<=48
    return prices(tuple(classes(i+t,k,RADII) if 10<=i+t<=48 else EMPTY
                        for k,t in enumerate(DATES)))


@cache
def window_classes(j,k):
    # A shared read can depart at layer 11 at the earliest. A first
    # witness following that departure cannot occur before layer 20.
    # At relative depths five and six an activation in this very
    # block might already be a previous action, so use radius two.
    radii = (1,) if j<20 else (1,2)
    quiet = max(segment(r,False,RADII)[j,k] for r in radii)
    single = max(quiet,segment(1,True,RADII)[j,k])
    repeat = max(single,segment(radii[-1],True,RADII)[j,k])
    return quiet,repeat if k in (5,6) else single,repeat


@cache
def window_at(i):
    assert 1<=i<=48
    return prices(tuple(window_classes(i+t,k) if 10<=i+t<=48 else EMPTY
                        for k,t in enumerate(DATES)),(i-1)%5+1)


def window_price(i,d,q,s,c,sleep):
    return window_at(i)(d,q,s,c,0 if i%5==0 else sleep)


def check_windows():
    # Activation slot a uses the near parent at layer a. A new
    # departure after this action starts at a+1 at distance <= 2.
    for offset in range(1,6):
        for k,r in enumerate(RADII):
            t = offset+DATES[k]
            assert 3*2**8-1 < M//2-r
            if DATES[k]<10-offset:
                assert 3*2**(t-1)-1 < M//2-r
            if offset<=4 and DATES[k]<(1 if offset==4 else 2):
                assert 3*2**(t+4)-1 < M//2-r
            for a in range(5,10):
                # Equal dates use disjoint sites, except that the
                # near test is made only in the absence of an action.
                if a>t:
                    assert (2*r+3)*2**(a-t)-2 < 2*(M//2)
                if a<t:
                    assert 3*2**(t-a-1)-1 < M//2-r
    for i in range(1,49):
        for d in range(Q+1):
            assert window_price(i,d,Q,Q,Q,0)==window_at(i)(d,Q,Q,Q,0)
            assert window_price(i,d,Q,0,0,0)[1]<=window_price(i,d,Q,Q,Q,0)[1]
    print('Verified reach inequalities for current, sleeping and next-block labels.')


def check():
    assert DEPTH==7
    # Initial on distance zero, maximum departure distance two.
    # At most eight bits from block start to any depth <= 3 site.
    assert 3*2**8-1 < M//2-radius(3)
    # A later activation in this block needs a near parent. There
    # are at most four bits to reach it from any such site.
    assert (2*radius(3)+3)*2**4-2 < 2*(M//2)
    for sign in (-1,1):
        for bit in (0,1):
            middle = 2*sign-bit+1
            outer = middle+sign
            assert middle not in (0,1) and outer not in (0,1)
            assert -2<=middle<=3 and -3<=outer<=4
    # Check the ordered assignment counts against actual permutations.
    kinds = (0,0,0,1,1,1,2,2)
    for j in range(Q+1):
        cnt = {}
        for seq in permutations(kinds,j):
            key = tuple(seq.count(i) for i in range(3))
            cnt[key] = cnt.get(key,0)+1
        assert cnt=={used:v for _,v,used in choices((3,3,2),j)}
        assert sum(cnt.values())==perm(Q,j)
    for i in range(1,49):
        z = at(i)
        assert z(0,1,0)==(0,0)
        assert z(5,3,16)==(0,0)
        for n,j in ((0,0),(2,1),(3,2)):
            old = (0,0)
            for total in range(17):
                new = z(n,j,total)
                assert all(x<=y for x,y in zip(old,new,strict=True))
                old = new
    print('Checked 48 dates, depth and block exclusions, ordered injections and price monotonicity.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
    check_windows()
