"""Check near contacts in the actual ring and at the binary seam.

A cut of the target child is a fourth outcome. It has no direct emission
in the three-action kernel. The silent branch charges both occupied
parent sites and retains the donor suffix.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product

from word_profiles import M, geometry, mean, points, profile, sibling

HALF = pow(2,-1,M)


def action(parent,child,bit):
    # Parent given relative to target, child is the donor bit.
    x = (2*parent+child)%M
    y = (2*parent+1-child)%M
    if x==bit:
        return 'join'
    if x==1-bit:
        return 'mask'
    if y==1-bit:
        return 'read'
    assert y==bit and (x-bit)%M in (1,M-1)
    return 'target_cut'


def check():
    assert HALF==1102
    # The previous target bit fixes the sign of its sibling. The next
    # target bit and donor bit are both independent choices.
    for sign in (1,-1):
        near,far = (sign*(1-HALF))%M,(sign*(1+HALF))%M
        assert near==(1102 if sign==1 else 1101)
        children = lambda p: {(2*p+k)%M for k in range(2)}
        assert children(near)==({1,2} if sign==1 else {M-1,0})
        assert children(sign) <= children(near)|children(far)
        cases = {(b,d):action(near,d,b) for b,d in product(range(2),repeat=2)}
        outcomes = ('mask','read','join','target_cut')
        assert tuple(cases.values())==outcomes[::sign]
        print('sibling',sign,'relative parent',near,'actions',cases)
        # At slot 9 the absolute layer-10 prefix must be below 2048.
        # An immediate completion requires BOTH parents to be feasible.
        feasible = Counter()
        for x in range(int(sign<0),2048,2):
            n,f = (x+near)%M,(x+far)%M
            feasible[n<2048,f<2048]+=1
            if n>=2048 or f>=2048:
                continue
            for b,d in product(range(2),repeat=2):
                u = points(((2*x+b)<<38))
                v = points(((2*n+d)<<38))
                assert sibling(u,9)==x+sign
                test = (v[11]==u[11],v[11]==sibling(u,10),sibling(v,10)==sibling(u,10))
                assert test==tuple(cases[b,d]==a for a in ('join','mask','read'))
        assert feasible=={(True,True):946,(False,False):77,(False,True):1}
        print('seam (near, outer) feasible',dict(feasible))

    # Positive conditional mean even though NO off donor masks, reads
    # or joins in slot 10. Removing the virtual grant really loses mass.
    t = 1<<38
    donors = [t,t+(1<<40),(1102<<39)+(1<<38),1103<<39]
    paths = list(map(points,donors))
    occ,known = geometry(paths)
    x = points(t)
    assert sibling(x,9)==1 and 1 in known[10]-occ[10]
    assert {1102,1103}<=occ[10]
    assert all(p[11] not in (x[11],sibling(x,10)) and sibling(p,10)!=sibling(x,10)
               for p in paths if p[10]!=x[10])
    real,direct = profile(t,donors),profile(t,donors,True)
    assert [i for i,(a,b) in enumerate(zip(real,direct,strict=True)) if a!=b]==[9]
    assert real[10]==(False,(0,))
    ratio = mean(real)/mean(direct)
    assert ratio==F(551012801,228911843)
    from gate_bridge import gates
    seam = gates(len(donors))[9]
    assert seam.cut==F(4*3,120**2) and 0<seam.cut<=seam.off<seam.on
    print("silent seam charge",seam.cut)
    print('target',t,'donors',donors,'actual / direct',ratio)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
