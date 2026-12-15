"""Fixed-family checkpoint caps, with a finite height test on each root."""
from functools import cache
from itertools import combinations

from mean_all30 import sites, M
from virtual_height import height
from water_marked import partner_counts


def parents(q,children):
    # S consists of known child vertices plus at most q donor cuts.
    # If S misses any residue, at least one vertex has no successor.
    return M if children+q>=M else children+q-1


@cache
def widths(q):
    k = sites(q).copy()
    depth = height(q)
    for i in reversed(range(10,49)):
        # For finite depth h, iterate from the occupied-only set.
        # A known child of a height-h vertex is either supplied by
        # an occupied alternate parent or has height at most h-1.
        k[i] = min(k[i],parents(q,k[i+1]))
        if depth is not None:
            k[i] = min(k[i],q+depth*(q-1))
        for n in range(1,min(11,49-i)+1):
            for j in range(n+1):
                den = (1<<n)-k[i+n]-((1<<j)-1)*q
                if den>0:
                    k[i] = min(k[i],(1<<n)*(n-j)*q//den)
    for i in reversed(range(10)):
        k[i] = min(k[i],(k[i+1]+q)//2)
    return k


@cache
def support(q):
    # A positive word needs a terminal reader. Induct backwards
    # through known siblings or reads to see that every checkpoint
    # on the path is known. Count possible suffixes in whole units.
    k = widths(q)
    tail = {49:1}
    for i in reversed(range(-1,49)):
        tail[i] = min(1<<(49-i),min(k[j]*tail[j]*(((1<<(j-i))+M-1)//M)
                                    for j in range(i+1,50)))
    return tail


def split_caps(q):
    t = support(q)
    # The two child prefix classes together fit in the parent.
    # For positive sizes L,R, 2 sqrt(LR) <= L+R. Keep twice the
    # coefficient in integer units, including odd parent caps.
    return t[-1],[min(2*a,2*t[h],t[h-1]) for h,a in enumerate(partner_counts(q))]


def check():
    from mean_profile_screen import counts
    # Independently enumerate cyclic sets on small odd rings.
    for m in (5,7,9,11):
        for n in range(1,m):
            for seq in combinations(range(m),n):
                parents_seen = {i for i in range(m) if
                                2*i%m in seq and (2*i+1)%m in seq}
                assert len(parents_seen)<=n-1
    for q in range(2,33):
        old = counts(q,suffix=True)
        whole,sides = split_caps(q)
        assert whole<=old[-1]*(1<<50)
        assert len(sides)==46 and all(s<=2*old[i]*(1<<(49-i)) for i,s in enumerate(sides))
        print(q,widths(q)[10],int(old[-1]*(1<<50)),whole)
    assert split_caps(4)[0]==35152
    assert parents(80,M-80)==M


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
