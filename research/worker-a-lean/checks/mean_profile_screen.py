"""Depth-word envelopes for all ten blocks, including a terminal reader."""
from functools import cache
from fractions import Fraction as F
import json
import sys

from mean_all30 import BASE, M, R, caps, failure_corners, sites, screens
from water_contact import block
from word_profiles import ranks, signature


@cache
def corner_terms(m,terminal):
    # Place the m masks first by exchangeability of the five digits.
    # For the last block require a designated donor to cover the last
    # coordinate. All other donors may read every unmasked earlier digit.
    assert 0<=m<=5-int(terminal)
    x,c = failure_corners()
    xsel = x[(x[:,:m]==7).all(axis=1)]
    coeff = c[(x[:,:m]==7).all(axis=1)]
    all_read = block((1,)*5)[tuple(xsel.T)]
    rest = block((1,1,1,1,int(not terminal)))[tuple(xsel.T)]
    a = {}
    for n,k,r in zip(coeff,all_read,rest):
        a[int(r)] = a.get(int(r),0)+int(n)*int(k)
    return a


@cache
def pay(q,m,terminal):
    # One reader can be distinguished whether or not this is terminal.
    p = sum(v*k**(q-1) for k,v in corner_terms(m,terminal).items())
    assert 0<=p<=R**(q+1)
    return F(p,R**(q+1))


@cache
def envelopes(q):
    # Maximize the conditional rank product at each exact mask count.
    # No exceptional treatment for blocks intersecting a witness.
    v = [F(1)]
    for b in range(10):
        t = b==9
        w = [F()]*(len(v)+5-t)
        for m in range(6-t):
            a = pay(q,m,t)
            for i,p in enumerate(v):
                w[i+m] = max(w[i+m],p*a)
        v = w
    assert len(v)==50 and all(x<=y for x,y in zip(v,v[1:]))
    assert v[-1]==pay(1,4,True)
    return tuple(v)


def counts(q,*,suffix=False):
    # Upper sum of terminal multiplicity over target paths. Terminal
    # occupants are counted with repetitions and never clipped to one.
    k = sites(q)
    def atom(d):
        return F(((1<<d)+M-1)//M,1<<d)
    tail = {}
    for i in reversed(range(-1,49)):
        tail[i] = min([q*atom(49-i)]+
                      [min(1,k[j]*atom(j-i))*tail[j] for j in range(i+1,49)])
    if suffix:
        return tail
    h = {-1:F(1)}
    local = {}
    for j in range(48):
        one = min(v*atom(j-i) for i,v in h.items())
        h[j] = min(v*min(1,k[j]*atom(j-i)) for i,v in h.items())
        if j:
            local[j-1] = min(1,min(M,2**(j+1))*one)*tail[j]
    return tail[-1],local


def weighted(q):
    # Unrestricted profile. Keep the original probability bound as
    # well for very short suffixes with many possible occupants.
    a,b = counts(q)
    u,v = screens(sites(q))
    z = envelopes(q)[-1]
    return min(u,a*z),{i:min(v[i],x*z) for i,x in b.items()}


def main():
    for n in (1,2,3):
        for terminal in (False,True):
            for m in range(6-terminal):
                cols = [(i<m,(0,) if terminal and i==4 else tuple(range(n))) for i in range(5)]
                h = ranks(*signature(cols))
                assert pay(n,m,terminal)==sum(r*x/R for r,x in h.items())
    print("All 33 small masked CDFs agree with direct finite differences")
    print("q   deep screen ratio    ten unmasked   max ten masks    max 49 masks")
    rows = []
    for q in caps():
        a,b = weighted(q)
        u,v = screens(sites(q))
        assert a<=u and all(b[i]<=v[i] for i in b)
        z = envelopes(q)
        print(q,*(float(x) for x in (a/u,z[0],z[10],z[49])))
        rows.append(dict(q=q,deep_screen=str(a),local_screen={i:str(x) for i,x in b.items()},
                         by_mask_count=list(map(str,z))))
    if "--write" in sys.argv:
        (BASE/'audit/mean_profile_screen.json').write_text(json.dumps(rows,indent=2)+'\n')


if __name__=='__main__':
    main()
