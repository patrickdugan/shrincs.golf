"""Lower bounds on the proposed upper estimates, never on the game.

Select only immediate disjoint outer witnesses and no off activations.
All omitted summands are nonnegative. Also check the independent late
pair envelope with the pinned direct means and no virtual surcharge.
"""
from fractions import Fraction as F
from math import comb, prod
import json

from coverage_transfer import AUDIT, caps, coefficients
from leaf_bridge import profiles
from mean_rank import failure_laws
from water_cohorts import N, R, S_ROOM, cut, weight


def immediate(q, laws):
    rows = profiles(q)
    # Even the joint estimate includes the immediate outer hit.
    assert all(x.complete[0]<=x.weight for x in rows)
    v = [F(comb(q,n),2**q) for n in range(q+1)]
    for b in range(10):
        t = 4 if b==9 else 5
        w = [x.complete[0] for x in rows[5*b:5*b+5]]
        prices = [prod(x for i,x in enumerate(w) if s>>i&1) for s in range(1<<len(w))]
        out = [F()]*(1 if t==4 else q+1)
        for n,p in enumerate(v):
            # j=0 has multiplier one at every age. The outgoing counts
            # still distinguish staying on the target from departing.
            vals,d = coefficients(laws,t,n,0,-1)
            for row,c in zip(vals,prices,strict=True):
                for k,x in enumerate(row):
                    out[k] += p*c*x/d
        v = out
    return v[0]/caps()[q]


def direct_late(q):
    # Diagnostic only. Set every single-target coverage upper to the
    # pinned direct estimate, allow zero diagonal and zero early cost.
    pinned = {x['q']:F(x['direct_mean_upper']) for x in
              json.loads((AUDIT/'mean_pinned.json').read_text())}
    extra = next(x for x in json.loads((AUDIT/'water_caps.json').read_text()) if x['q']==q)
    c = F(cut,R**10)
    m = min(v for k,v in pinned.items() if k>=q)
    u = weight(q)*min(m,F(extra['mean']),c*F(extra['support']))
    return min(15,q-1)*F(21,20)*c*u/(S_ROOM*N)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    laws = {t:failure_laws(t,11) for t in (4,5)}
    for q in (4,8,11):
        v = immediate(q,laws)
        assert v>1
        print(q,'immediate outer subset / cap',v,float(v))
    v = direct_late(16)
    assert v>1
    print(16,'direct-only late envelope / pair room',v,float(v))


if __name__=='__main__':
    main()
