"""Uniform bounds on the number of virtual sibling masks of a fixed target.

Run with Python 3.10+ and NumPy. Every inequality uses integers or Fractions.
See WATER_BIN.md for the coverage argument. This is a probability bound on
an address event, independent of the chosen distribution of word ranks.
"""
from fractions import Fraction as F
from functools import cache
from itertools import accumulate
from water_windows import M, sites

if not __debug__:
    raise RuntimeError("Enable assertions")

DEPTH = 10
WIDTH = 1 << DEPTH
SCALE = 1 << 140
HALF = pow(2, -1, M)


def ceil(x, y):
    return (x+y-1)//y


def part(u):
    """Charge a single covered child in units of 1/1024."""
    r = min(u % M, (-u) % M)
    return WIDTH >> r.bit_length() if r else 0


def score(x):
    return part(x-HALF) + part(x+HALF)


def geometry():
    # At a fixed layer each sibling interval belongs to a disjoint
    # part of the last 10 bits, classified by the first differing bit.
    for target in range(WIDTH):
        for other in range(WIDTH):
            if target == other:
                continue
            age = (other ^ target).bit_length()-1
            assert part(other-target) >= WIDTH >> (age+1)
    for v in range(M):
        # Only the *other* parent can be occupied when the required
        # parent is virtual. These are its two possible beneficiaries.
        assert (2*(v-HALF)+1) % M == 2*v % M
        assert 2*(v+HALF) % M == (2*v+1) % M
    assert max(map(score, range(M))) == 768


@cache
def upper_power(x):
    """Ceiling of SCALE times 2^(x/1024)."""
    a, b = divmod(x, WIDTH)
    if not b:
        return SCALE << a
    # Round on a coarser grid, then certify the upper endpoint directly.
    lo, hi = 1 << 24, 2 << 24
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**WIDTH >= 1 << (24*WIDTH+b):
            hi = mid
        else:
            lo = mid
    assert (hi-1)**WIDTH < 1 << (24*WIDTH+b) <= hi**WIDTH
    return hi*(SCALE >> 24) << a


def atom(d):
    return F(ceil(1 << d, M), 1 << d)


def move(v, d):
    """Sum of submasses rounded up at each destination residue.

    With d fresh bits a transition from u to t requires t-2^d u to
    be a donor suffix minus a target suffix. For small d retain the
    entire possible interval. At d >= 11 use the cyclic atom bound.
    """
    n = 1 << d
    if d >= 11:
        return [ceil(sum(v)*ceil(n, M), n)]*M
    src = [0]*M
    for u, mass in enumerate(v):
        src[n*u % M] = mass
    w = list(accumulate(src[-(n-1):]+src+src[:n-1], initial=0))
    return [ceil(w[i+2*n-1]-w[i], n) for i in range(M)]


@cache
def moment(r):
    """E[2^(r sum_j score(D_j)/1024)] for one donor, upper bound."""
    gain = [upper_power(r*score(x))-SCALE for x in range(M)]
    last = []
    total = SCALE
    for j in range(10, 49):
        n = 1 << (j+1)
        w = [ceil(SCALE*ceil(n, M), n)]*M
        for d, v in enumerate(reversed(last), 1):
            if d >= 11:
                inc = ceil(sum(v)*ceil(1 << d, M), 1 << d)
                w = [x+inc for x in w]
            else:
                w = [x+y for x, y in zip(w, move(v, d))]
        nxt = [ceil(x*y, SCALE) for x, y in zip(w, gain)]
        last.append(nxt)
        total += sum(nxt)
    return F(total, SCALE)


@cache
def tail(q, k):
    """Probability that at least k of the 49 siblings are virtual."""
    if k == 0:
        return F(1)
    if k > 48 or q == 1:
        return F(0)
    debt = WIDTH-max(sites(q).values())
    assert debt > 0
    # Only 48 slots can have virtual masks. The layer 49 sibling
    # must be directly occupied. Round the exponent down in the debit.
    return min([F(1)]+[moment(r)**q / (1 << (r*debt*k//WIDTH))
                       for r in (1, 2, 4, 6, 8, 10, 12)])


def main():
    geometry()
    assert moment(0) == 1
    for d in range(1, 12):
        for u in (0, 1, HALF, M-1):
            v = [0]*M
            v[u] = 1 << d
            w = move(v, d)
            for t in range(M):
                n = 1 << d
                y = (t-n*u) % M
                if d <= 10:
                    assert w[t] == int(min(y, M-y) < n)
                else:
                    assert w[t] == ceil(n, M)
    for q in range(1, 33):
        z = [tail(q, k) for k in range(50)]
        assert z[0] == 1 and z[-1] == 0
        assert all(a >= b for a, b in zip(z, z[1:]))
        print(q, "V >= 16, 24, 32, 40, 48", *(float(z[k]) for k in range(16, 49, 8)))


if __name__ == "__main__":
    main()
