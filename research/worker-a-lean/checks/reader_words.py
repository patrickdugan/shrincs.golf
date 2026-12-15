"""Joint mask and extra donor-slot envelopes, with one terminal label fixed."""
from fractions import Fraction as F
from functools import cache

from mean_profile_screen import pay
from word_profiles import ranks, signature, R


def partitions(n, limit=5):
    if not n:
        yield ()
    for i in range(1, min(n, limit)+1):
        for p in partitions(n-i, i):
            yield (i,)+p


@cache
def disjoint(m, parts):
    # Enlarge ONE primary reader to all unmasked coordinates. Other
    # labels read only their own slots, jointly from their own word.
    cols = [(True, ())]*m
    for j, size in enumerate(parts, 1):
        cols += [(False, (0, j))]*size
    cols += [(False, (0,))]*(5-len(cols))
    return sum(k*p/R for k,p in ranks(*signature(cols)).items())


@cache
def word(m, r, terminal):
    """At most r extra reads, saturated at the number of eligible slots.

    Union-bound terminal success over designated occupants first. In
    each summand use that occupant as primary. Extra terminal reads
    then contribute nothing. For an ordinary block any primary works.
    """
    assert 0 <= m <= 5-terminal and r >= 0
    if not r:
        return pay(1,m,terminal)
    if r >= 5-terminal-m:
        return pay(1,5-terminal,terminal)
    # If fewer than r distinct coordinates occur, mask just those.
    # Otherwise their disjoint subsets are classified by a partition.
    return max(pay(1,m+r-1,terminal), *(disjoint(m,p) for p in partitions(r)))


@cache
def envelope(blocks=10):
    """Maximum product at exact m masks and at most r extra reads."""
    assert 1 <= blocks <= 10
    v = {(0,0):F(1)}
    for b in range(blocks):
        last = int(b==blocks-1)
        w = {}
        for m in range(6-last):
            for r in range(6-last-m):
                z = word(m,r,last)
                for (i,j), x in v.items():
                    key = (i+m,j+r)
                    w[key] = max(w.get(key,0),x*z)
        v = w
    # Monotone closure permits overcounts and clipping at saturation.
    n = 5*blocks-1
    for i in range(n+1):
        for j in range(n+1):
            v[i,j] = max(v[i,min(j,n-i)],v.get((i-1,j),0),v.get((i,j-1),0))
    return v


def check():
    for t in (0,1):
        for m in range(6-t):
            assert disjoint(m,())==word(m,0,t)
            for r in range(6-t-m):
                assert word(m,r,t)<=pay(1,m+r,t)
                if r:
                    assert word(m,r-1,t)<=word(m,r,t)
    z = envelope()
    assert z[0,0]==F(1,R**10)
    assert z[0,1]==disjoint(0,(1,))/R**9 < z[1,0]
    assert z[49,0]==pay(1,4,True)
    assert all(x<=z[49,0] for x in z.values())
    # A reader changing part way through a block counts even when
    # no individual slot is read twice.
    for k in range(1,5):
        split = [(False,(int(i<k),)) for i in range(5)]
        h = ranks(*signature(split))
        actual = sum(i*p/R for i,p in h.items())
        assert actual<=word(0,k,1)
    print("m r   exact ten-word bound    decimal")
    for m,r in [(0,0),(0,1),(1,0),(0,2),(2,1),(49,0)]:
        print(m,r,z[m,r],float(z[m,r]))


if __name__=='__main__':
    check()
