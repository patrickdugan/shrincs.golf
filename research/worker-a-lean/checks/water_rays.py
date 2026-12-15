"""Two-ray certificates, priced on fresh bits after a common exposure."""
from fractions import Fraction as F
from functools import cache
from water_fixed import virtual_rays, after, M, ray_price
from water_virtual import price

if not __debug__:
    raise RuntimeError("Enable assertions")


@cache
def point(gap):
    assert gap >= 0
    n = 1 << gap
    return F((n+M-1)//M,n)


@cache
def meetings(root):
    """Offsets relative to the virtual node. Translation cancels in after."""
    assert 1 <= root < 49
    left,right = virtual_rays(root,0)
    for_outer = {}
    for j,a in left:
        for k,b in right:
            if j <= k:
                u = after(j,a,k,b)
            else:
                u = after(k,b,j,a)
            if max(j,k)-max(root,10)<10:
                assert not u
            key = min(j,k),max(j,k)
            n,v = for_outer.get(key,(0,F()))
            for_outer[key] = n+1,v+u
    return tuple((j,k,n,v) for (j,k),(n,v) in for_outer.items())


@cache
def terms(root,exposed):
    """Unordered dates with ordered ray labels. Keep the last exposure."""
    assert -1 <= exposed < max(10,root)
    values = {}
    for j,k,n,v in meetings(root):
        a,b = values.get(k,(F(),F()))
        u = point(j-exposed)
        values[k] = a+u*v, b+n*u*point(k-exposed)
    return tuple((k,a,b) for k,(a,b) in sorted(values.items()))


def charge(q,root,exposed,remaining):
    """An upper bound on the product of a virtual indicator and a suffix
    cost. remaining[l] must dominate the conditional expected suffix after
    any history through l. Every skipped payoff must be at most one.
    """
    pair = sum((q*(a+(q-1)*b)*remaining[k]
                for k,a,b in terms(root,exposed)),F())
    # An alternative shorter measurable test. Finishing either ray
    # late can otherwise make the suffix bound uninformative.
    i = max(10,root)
    end = min(49,i+11)
    short = price(q,i,point(i-exposed),11)*remaining[end]
    return min(pair,short)


def check():
    for i in range(1,49):
        assert len(meetings(i)) == (49-max(10,i))*(50-max(10,i))//2
        for j,k,n,v in meetings(i):
            assert 0<=v<=n
        for v in (0,1,17,113,2202):
            a,b = ray_price(i,v)
            s = terms(i,-1)
            assert a<=sum(x for _,x,_ in s) and b<=sum(y for _,_,y in s)
        # Exhaust all endpoint pairs at a nonzero root on both rays.
        x,y = virtual_rays(i,731)
        h = {(j,k):v for j,k,n,v in meetings(i)}
        pairs = {}
        for j,a in x:
            for k,b in y:
                r = min(j,k),max(j,k)
                pairs[r] = pairs.get(r,F()) + (after(j,a,k,b) if j<=k else after(k,b,j,a))
        assert h==pairs
    assert ray_price(10,0)[0] > 0
    assert not ray_price(39,0)[0]
    print("48 roots and both ray directions verified")
    print("Shared-label mass at node (10,0)",ray_price(10,0)[0])
    print("Distinct-label mass at node (10,0)",ray_price(10,0)[1])


if __name__=="__main__":
    check()
