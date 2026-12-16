"""Lower bounds on the proposed upper estimates, never on the game.

Restrict to histories with no off activations and vary the mask charge.
All omitted summands are nonnegative. Also check the independent late
pair envelope with the pinned direct means and no virtual surcharge.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb, prod
import json

from coverage_transfer import AUDIT, caps, coefficients
from gate_bridge import gates
from activation_bridge import gates as active_gates
import activation_sites
from window_transfer import grouped_price
from mean_rank import failure_laws
from water_cohorts import N, R, S_ROOM, cut, weight


def quiet(q, laws, weights):
    assert weights is None or len(weights)==48
    v = [F(comb(q,n),2**q) for n in range(q+1)]
    for b in range(10):
        t = 4 if b==9 else 5
        out = [F()]*(1 if t==4 else q+1)
        for n,p in enumerate(v):
            # j=0 has multiplier one at every age. The outgoing counts
            # still distinguish staying on the target from departing.
            if weights is None:
                assert q==activation_sites.Q
                w = [activation_sites.at(i)(n,0,0)[0] for i in range(5*b+1,min(5*b+6,49))]
            else:
                w = weights[5*b:5*b+5]
            prices = [prod(x for i,x in enumerate(w) if s>>i&1) for s in range(1<<len(w))]
            vals,d = coefficients(laws,t,n,0,-1)
            for row,c in zip(vals,prices,strict=True):
                for k,x in enumerate(row):
                    out[k] += p*c*x/d
        v = out
    return v[0]/caps()[q]


def window_quiet(laws,q):
    """Independent rational check of the native zero-activation bucket."""
    v = {(n,q-n):F(comb(q,n),2**q) for n in range(q+1)}
    for b in range(10):
        out = defaultdict(F)
        for (n,a),p in v.items():
            w = [activation_sites.window_price(i,n,q,0,0,min(2,a))[0]
                 if q==activation_sites.Q else grouped_price(q,i,n,0)[0]
                 for i in range(5*b+1,min(5*b+6,49))]
            vals,d = coefficients(laws,4 if b==9 else 5,n,0,-1)
            for s,row in enumerate(vals):
                u = p*prod(x for k,x in enumerate(w) if s>>k&1)/d
                for k,x in enumerate(row):
                    if x:
                        out[k,n-k] += u*x
        v = out
    return sum(v.values())/caps()[q]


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
    rows = {r['q']:r for r in json.loads((AUDIT/'activation_transfer.json').read_text())}
    for q in (4,8,11):
        g = gates(q)
        # No action in any slot, including across a block boundary.
        # Only the two-site exception can grant an immediate completion.
        old = quiet(q,laws,[x.direct for x in g])
        base = quiet(q,laws,[F()]*48)
        cut_only = quiet(q,laws,[min(x.cut,x.off) for x in g])
        full = quiet(q,laws,[x.off for x in g])
        refined = quiet(q,laws,None if q==activation_sites.Q else
                        [x.off for x in active_gates(q,0)])
        native = F(rows[q]['parts'][0]['transfer'])/caps()[q]
        assert refined<=native<=refined*F(100001,100000)
        assert old>1 and 0<=base<=cut_only<=full and base<=refined<=full
        for label,v in (('historical ungated',old),('single outer gated',base),
                        ('including target cuts',cut_only),('all silent branches',full),
                        ('zero-activation prices',refined)):
            print(q,label,'/ cap',v,float(v),flush=True)
        if q in (activation_sites.Q,11):
            data = json.loads((AUDIT/'window_transfer.json').read_text())
            exact = window_quiet(laws,q)
            if q==activation_sites.Q:
                native = F(data['parts'][0]['transfer'])/caps()[q]
            else:
                grouped = next(r for r in data['grouped'] if r['q']==q)
                native = F(grouped['parts'][2])/caps()[q]
            assert base<=exact<=native<=exact*F(100001,100000)
            print(q,'window quiet / cap',exact,float(exact),flush=True)
    v = direct_late(16)
    assert v>1
    print(16,'direct-only late envelope / pair room',v,float(v))
    row = next(r for r in json.loads((AUDIT/'late_contacts.json').read_text()) if r['q']==16)
    assert F(row['joint_ratio']) < F(row['direct_ratio']) < 1
    print(16,'terminal contacts and joint last word / pair room',
          float(F(row['direct_ratio'])),float(F(row['joint_ratio'])))


if __name__=='__main__':
    main()
