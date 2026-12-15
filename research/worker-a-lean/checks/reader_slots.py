"""Keep up to four extra reads per eligible coordinate."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from math import prod

from mean_all30 import LOW, R, WORDS, np
from reader_words import disjoint, pay

LIMIT = 4


@cache
def demand():
    # Conditional on the target and all OTHER words, one extra label
    # must meet simultaneous lower thresholds on some of its digits.
    # Zero is a vacuous threshold. Check the product upper bound for
    # every threshold tuple, so splitting this label is sound even
    # when different labels read overlapping subsets.
    w = np.array(WORDS,dtype=np.int64)
    upper = np.zeros((7,)*5,dtype=np.int64)
    upper[tuple(w.T)] = 1
    for i in range(5):
        upper = np.flip(np.flip(upper,i).cumsum(axis=i),i)
    assert all(int(upper[x])*R**4<=prod(R-LOW[d] for d in x)
               for x in np.ndindex(upper.shape))
    # Keep the primary word joint. Encode only the digits it misses.
    code = np.zeros((R,R),dtype=np.int64)
    for col in w.T:
        code = 7*code+col[:,None]*(col[:,None]>col)
    law = np.bincount(code.ravel(),minlength=7**5).reshape((7,)*5)
    assert law.sum()==R**2
    return law.astype(object)


def factor(m,counts,t):
    assert m+len(counts)+t==5
    law = demand()
    # The designated terminal occupant must pass without assistance.
    if t:
        law = law[...,0]
    for _ in range(m):
        law = law.sum(axis=0)
    den = R**2
    for n in counts:
        # At saturation grant a mask on THIS coordinate only.
        if n==LIMIT:
            law = law.sum(axis=0)
        else:
            law = np.dot(law,np.array([R**n-(d**n if i else 0)
                                       for i,d in enumerate(LOW)],dtype=object))
            den *= R**n
    return F(int(law),den)


@cache
def block(m,t):
    k = 5-m-t
    best = [F()]*(LIMIT*k+1)
    for counts in combinations_with_replacement(range(LIMIT+1),k):
        j = sum(counts)
        best[j] = max(best[j],factor(m,counts,t))
    assert best[0]==pay(1,m,t) and best[-1]==pay(1,5-t,t)
    assert all(x<=y for x,y in zip(best,best[1:]))
    return best


@cache
def envelope():
    # Common integer denominators avoid repeated fraction reduction.
    scale = R**(2+5*(LIMIT-1))
    v = {(0,0):1}
    for b in range(10):
        last = int(b==9)
        out = {}
        for m in range(6-last):
            for r,z in enumerate(block(m,last)):
                assert scale%z.denominator==0
                c = int(z*scale)
                for (i,j),x in v.items():
                    key = i+m,j+r
                    out[key] = max(out.get(key,0),x*c)
        v = out
    for i in range(50):
        for j in range(LIMIT*49+1):
            v[i,j] = max(v[i,min(j,LIMIT*(49-i))],v.get((i-1,j),0),v.get((i,j-1),0))
    return {k:F(x,scale**10) for k,x in v.items()}


def check():
    from reader_words import envelope as old
    from word_profiles import ranks,signature
    for m in range(6):
        k = 5-m
        assert factor(m,(1,)*k,0)==disjoint(m,(1,)*k)
        if k>=2:
            # Two overlapping extra words retained jointly in the
            # independent finite-difference reference calculation.
            cols = [(True,())]*m+[(False,(0,1,2)),(False,(0,1))]+[(False,(0,))]*(k-2)
            h = ranks(*signature(cols))
            assert sum(p*i/R for i,p in h.items())<=factor(m,(2,1)+(0,)*(k-2),0)
    v = envelope()
    assert v[0,0]==F(1,R**10) and v[0,1]==old()[0,1]
    assert all(v[k]<=x for k,x in old().items())
    print('All 16807 threshold tuples checked. Envelope entries',len(v))
    print('Two full readers, old and new',float(old()[0,49]),float(v[0,49]))


if __name__=='__main__':
    check()
