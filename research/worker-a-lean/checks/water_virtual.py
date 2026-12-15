"""Uniform necessary tests for virtual siblings, q=1..32.

See WATER_VIRTUAL.md for the proof, the conditioning required by price,
and the distinction between a mask probability and a room charge.
"""
from fractions import Fraction as F
from functools import cache
from math import comb, perm

from water_windows import M, sites

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

HALF = pow(2, -1, M)
SCALE = 2**160


def ceil_ratio(a, b):
    return (a+b-1)//b


def frontier(required, hits):
    """Exact offset update. hits maps occupied half-offsets to witness labels.

    Coordinates are relative to the all-zero continuation of the node.
    This function returns the next required set and positive labelled
    position constraints. It drops all negative conditions.
    """
    candidates = {(x+s*HALF) % M for x in required for s in (-1, 1)}
    assert hits.keys() <= candidates and len(set(hits.values())) == len(hits)
    def children(nodes):
        return {(2*x+b) % M for x in nodes for b in (0, 1)}
    return children(required)-children(hits), tuple((a, x) for x, a in hits.items())


@cache
def event_weights(m, recycled, atom):
    # For j prescribed positions choose the r positions that reuse
    # previously selected labels, then inject into the two label sets.
    # Each entry bounds the probability times SCALE, rounded upwards.
    p, b = atom.numerator, atom.denominator
    def term(j, r):
        return (comb(j, r)*perm(recycled, r)*perm(m, j-r) *
                (256*p)**(j-r)*b**r)
    return tuple(ceil_ratio(SCALE*sum(term(j, r) for r in range(max(0, j-m),
                                                               min(j, recycled)+1)),
                            (256*b)**j) for j in range(m+recycled+1))


@cache
def transfer(q, depth, binary, atom, limit):
    # At level k, require at least n virtual positions among the 2^k
    # descendants. m is the number of labels not yet prescribed.
    @cache
    def go(n, k, m):
        left = depth-k
        if n << left <= limit:
            return SCALE
        if left == 0:
            return 0
        if k < binary:
            return go(2*n, k+1, m)
        # One witness removes at most two children. Only the last
        # step of an eleven-level test can use a recycled label.
        again = depth == 11
        if k < 10 and (n-m) << left > limit + (2*q if again else 0):
            return 0
        if k == 10 and 2*n > limit+2*q:
            return 0
        recycled = min(q-m, 10) if k == 10 else 0
        prices = event_weights(m, recycled, atom)
        count = len(prices)-1

        def pay(j, remaining):
            # No later step uses m when k=10.
            return prices[j]*go(remaining, k+1, max(0, m-j))

        best = 0
        if n > 10:
            # Discard spatial information for wide sets. At most 2n
            # potential positions and at least 2n-2j forced children.
            for j in range(min(2*n, count)+1):
                best += comb(2*n, j)*pay(j, max(0, 2*n-2*j))
                if best >= SCALE**2:
                    return SCALE
        else:
            for runs in range(1, n+1):
                z = 0
                for a in range(min(n-runs, count)+1):
                    for b in range(min(2*runs, count-a)+1):
                        z += comb(n-runs, a)*comb(2*runs, b)*pay(a+b, 2*n-2*a-b)
                best = max(best, z)
                if best >= SCALE**2:
                    return SCALE
        return ceil_ratio(best, SCALE)

    result = go(1, 0, q)
    go.cache_clear()
    return F(result, SCALE)


def price(q, i, atom, fresh):
    """Bound a virtual node at layer i (mask slot i-1).

    At i the q donor positions must be independent, each atom at most
    'atom'. Their following 'fresh' bits must be independent uniform
    bits. Uses at most min(11, fresh, 49-i) of them. The bound is on
    a prefix-measurable necessary event, even when i+fresh < 49.
    """
    assert 1 <= q <= 32 and 0 <= i <= 49 and fresh >= 0
    assert isinstance(atom, (F, int)) and F(1, M) <= atom <= 1
    depth = min(11, fresh, 49-i)
    if i+depth < 10:
        return F(1)
    # A uniform limit lets distinct nonterminal slots use the same
    # cached transfer. At the terminal there are no virtual positions.
    limit = 0 if i+depth == 49 else max(sites(q).values())
    return transfer(q, depth, max(0, 10-i), F(atom), limit)


def geometry():
    # At each k, witness positions lie in [-1/2, 2^k-1/2].
    # Enumerate all positions reachable from each earlier witness.
    for k in range(1, 11):
        now = {(x-HALF) % M for x in range(2**k+1)}
        for j in range(k):
            prior = {(x-HALF) % M for x in range(2**j+1)}
            reachable = {(x*2**(k-j)+u) % M for x in prior for u in range(2**(k-j))}
            if now & reachable:
                assert k == 10 and j <= 2 and 256 <= 2**(k-j) < M
    assert sum(2**j+1 for j in range(3)) == 10
    # Every small shape and occupied witness set. A witness between
    # consecutive required positions eliminates two children.
    for mask in range(1, 2**6):
        s = {j for j in range(6) if mask >> j & 1}
        runs = sum(j-1 not in s for j in s)
        positions = list({(x+h) % M for x in s for h in (-HALF, HALF)})
        for subset in range(2**len(positions)):
            hits = {x: j for j, x in enumerate(positions) if subset >> j & 1}
            remaining, labels = frontier(s, hits)
            double = sum((x-HALF) % M in s and (x+HALF) % M in s for x in hits)
            assert len(positions) == len(s)+runs
            assert len(remaining) == 2*len(s)-len(labels)-double


def main():
    geometry()
    print("q  virtual upper per site (ppm)  ratio to two direct witnesses")
    for q in range(1, 33):
        # This input works for EVERY slot in the ring for fresh
        # unfiltered paths from layer zero, including the seam.
        atom = F(1, 2048)
        assert all(F(ceil_ratio(2**(i+1), M), 2**(i+1)) <= atom for i in range(10, 50))
        p = price(q, 10, atom, 11)
        assert price(q, 49, atom, 0) == 0
        assert price(q, 48, atom, 1) <= q*(q-1)*atom**2 + F(1, SCALE)
        leading = q*(q-1)*atom**2
        assert p <= 10*leading
        print(q, float(10**6*p), float(p/leading) if leading else '-')


if __name__ == "__main__":
    main()
