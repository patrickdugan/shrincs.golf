"""A lower bound on the saturated slot-count estimate, not on coverage."""
from fractions import Fraction as F
from math import comb

from mean_all30 import M, caps
from reader_words import envelope
from word_profiles import geometry, points, sibling

SEAM = 2048


def seam_cases():
    # Two matched paths and one donor at each alternate parent of
    # the missing sibling's children. The remaining donors avoid all
    # four prefixes. No condition on the final 39 bits of either helper.
    half = pow(2,-1,M)
    total = 0
    for prefix in range(SEAM):
        t = points(prefix<<39)
        v = sibling(t,9)
        a,b = (v-half)%M,(v+half)%M
        if max(a,b)>=SEAM:
            continue
        assert len({prefix,v,a,b})==4
        assert (2*a+1)%M==2*v%M and 2*b%M==(2*v+1)%M
        if prefix in (0,1,SEAM-1):
            for x in range(2):
                for y in range(2):
                    donors = [t,t,points((2*a+x)<<38),points((2*b+y)<<38)]
                    occ,known = geometry(donors)
                    assert v in known[10]-occ[10]
        total += 1
    return total


def check():
    z = envelope()
    # Both matching donors read every unmasked coordinate. Saturating
    # each block at one extra visit per unmasked nonterminal coordinate
    # reaches this edge even if other donors create additional masks.
    assert all(z[m,49-m]==z[49,0] for m in range(50))
    valid = seam_cases()
    print('Feasible target prefixes',valid,'of',SEAM)
    for q,cap in caps().items():
        mass = (F(valid,SEAM)*F(comb(q,2),2**100)*F((q-2)*(q-3),SEAM**2)
                *F(SEAM-4,SEAM)**(q-4))
        ratio = mass*z[49,0]/cap
        print(q,ratio,float(ratio))
        if q<=17:
            assert ratio>1


if __name__=='__main__':
    check()
