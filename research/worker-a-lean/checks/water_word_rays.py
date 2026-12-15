"""First two-ray charge with word-weighted continuation for both split targets."""
from fractions import Fraction as F
from functools import cache
from math import comb,isqrt
import json
import sys

from mean_all30 import BASE,first_live,sites,up
from mean_rank import build,denomin
from mean_profile_screen import counts,envelopes
from mask_counts import both,integral
from water_rays import charge,point
from water_cohorts import weight,cut,R,S,P_ROOM,S_ROOM,N

AUDIT = BASE/'audit'
C = F(cut,R**10)
A = F(5,4)
assert A**32>2**10


def sqrt_hi(x):
    y = up(x.numerator*S*S,x.denominator)
    return F(isqrt(y-1)+1,S) if y else F()


def prefixes(q,kernel):
    # Through layer d, including the final bit read by slot d-1.
    v = [comb(q,n)*(S>>q) for n in range(q+1)]
    out = {-1:F(1)}
    for b in range(9):
        w = [0]*(q+1)
        for n,p in enumerate(v):
            if not p:
                continue
            for j in range(q-n+1 if b>=2 else 1):
                # Radius two can recur from the fifth block.
                atom = 64 if b>=4 else 32
                num = comb(q-n,j)*(15*atom)**j
                den = 65536**j*denomin(5,n,j,-1)
                for k,c in enumerate(kernel[n,j,-1]):
                    w[k] += up(p*num*c,den)
        v = w
        out[5*b+5] = min(F(1),F(sum(v),S))
    return out


def row(q,direct,kernel,*,single=integral,shared=both):
    if q==1:
        return F(),F(),[F()]*46
    k = sites(q)
    tails = counts(q,suffix=True)
    z = envelopes(q)[-1]
    def one(l):
        return min(F(1),z*tails[l])
    def half(l):
        # sqrt(number of terminal occupants) <= number of occupants.
        return min(F(1),sqrt_hi(z)*tails[l])

    def paired(t,i,j):
        # After dropping the prefix and witness event the x marginal
        # pays its own mask tail. For each fixed donor family and split
        # prefix the y suffix costs at most tails[j], and conversely.
        # Intersect both bounds with the original common mass cap.
        return min(t*half(i)*half(j),
                   shared(q,t*tails[i]*tails[j],i,j,tails[j],tails[i]))

    @cache
    def reach(l,h):
        # Conditional known-index checkpoints from l+1 up to h.
        if l==h:
            return F(1)
        return min(reach(l,i)*min(F(1),k[h]*point(h-i)) for i in range(l,h))

    prefix = prefixes(q,kernel)
    # Both ray positions depend on target bits through root only.
    # Once those target bits and the full donor paths are fixed, charge
    # all later target branches using the terminal-reader sum.
    constant = {i:F(1) for i in range(50)}
    splits = [F() for _ in range(46)]
    virtual = F()
    for r in range(first_live(q)+1,49):
        trials = [(d,x,charge(q,r,d,constant)) for d,x in prefix.items() if d<r]
        common = min(x*w for d,x,w in trials)
        # Grant r masks for the r earlier coordinates (including
        # the first virtual one), retaining every later mask count.
        virtual += min(common*one(r),single(q,common*tails[r],r))
        for h in range(46):
            if h>r:
                # Both targets see the same first virtual sibling.
                # Follow the common segment, then two independent tails
                # with opposite bits at h. The word draws stay shared.
                charge_h = paired(common*reach(r,h),h,h)
            else:
                # Either side can have a first virtual sibling. A prefix
                # ending before the split pays its mean on both sides.
                # Beyond the split apply Cauchy to the first side only.
                cost = min((x if d<h else sqrt_hi(x))*w for d,x,w in trials)
                charge_h = 2*paired(cost,r,h)
            splits[h] += charge_h
    p = F(direct['path_ratio'])+weight(q)*(A-C)*virtual/P_ROOM
    d = F(direct['diagonal_ratio'])
    # For pairs with only direct masks, the common initial words still
    # use one donor sample. Keep the positive suffix on both sides.
    factor = weight(q)*A*C/(N*S_ROOM)
    for h in range(46):
        left = min(x*reach(l,h) for l,x in prefix.items() if l<h)
        splits[h] = (splits[h]+paired(left,h,h))*factor*(1<<(49-h))
    # For each of the fifteen late partners, 2*21/20 times the capped
    # diagonal suffices after averaging the two orientations.
    pair = F(65,2)*(d+factor*virtual)+sum(splits)
    reach.cache_clear()
    return p,pair,splits


def main():
    data = json.loads((AUDIT/'water_phase.json').read_text())
    assert [x['q'] for x in data]==list(range(1,33))
    kernel = build(5,32)
    rows = []
    path = pair = F()
    for x in data:
        q = x['q']
        p,s,h = row(q,x,kernel)
        assert len(h)==46 and s>=sum(h)>=0 and p>=0
        rows.append(dict(q=q,path_ratio=str(p),pair_ratio=str(s),
                         early_split_ratios=list(map(str,h))))
        print(q,float(p),float(s),flush=True)
        path += p
        pair += s
    print("Word profile sums",float(path),float(pair))
    if '--write' in sys.argv:
        (AUDIT/'water_word_rays.json').write_text(json.dumps(rows,indent=2)+'\n')
    return int(max(path,pair)>=1)


if __name__=='__main__':
    sys.exit(main())
