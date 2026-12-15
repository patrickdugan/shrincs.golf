"""Exact second-moment transfer for the entire load-two water row.

Coordinates are binary prefixes modulo M, translated by donor A.
Bits of both donors are drawn from layer zero. Each arc of the target
tree is summed, not sampled. See WaterTotals.single, late and early.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product

from water_age import C, M, P_ROOM, S_ROOM, weight
from water_contact import block, delta, unit
from water_fixed import R

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

INV = pow(2, -1, M)
N = 2**50
BITS = tuple(product(range(2), repeat=2))


def closure(d):
    """Possible known indices when the donors occupy 0,d."""
    s = {0, d}
    if d in (1, M-1):
        s.add(d*INV % M)
    return s


def check_geometry():
    # Backwards induction, starting with just the two terminal donors.
    # Known children plus depth-zero cuts contain both children of each
    # donor. The possible extra midpoint is too far to be a donor child.
    # Any adjacent pair in this union can reconstruct its unique parent.
    for d in range(M):
        children = {0, 1, 2*d % M, (2*d+1) % M}
        for a, b in BITS:
            e = (2*d+b-a) % M
            extra = {(a+x) % M for x in closure(e) - {0, e}}
            assert children.isdisjoint(extra)
            supplied = children | extra
            assert {x*INV % M for x in supplied if (x+1) % M in supplied} == closure(d)
    # Before the seam the tree is binary. A virtual parent would need
    # two virtual children, but there is at most one. A positive target
    # therefore starts on a donor and can never enter a virtual child.
    assert max(len(closure(d) - {0, d}) for d in range(M)) == 1


@cache
def steps(d, t):
    # t is the target relative to A. Even before layer ten the same
    # modular comparison works: all actual children are then < M.
    out = []
    for a, b in BITS:
        nxt = (2*d+b) % M
        choices = {2*t % M, (2*t+1) % M} & {a, nxt}
        assert choices
        for u in choices:
            sibling = (4*t+1-u) % M
            if sibling in (a, nxt):
                mode = 4  # masked
            else:
                mode = int(sibling == 1-a) + 2*int(sibling == (2*d+1-b) % M)
                assert mode
            out.append(((nxt-a) % M, (u-a) % M, mode, len(choices)))
    return out


@cache
def moment(modes):
    # Symmetry of the five coordinates permits sorting before caching.
    # Take the five differences of the joint CDF of the two donor
    # words before squaring the number of compatible target words.
    a = tuple(2 if m == 4 else m & 1 for m in modes)
    b = tuple(int(m in (2, 3)) for m in modes)
    pm = delta(block(a) * block(b))
    assert pm.min() >= 0 and pm.sum() == R**2
    value = int((pm * unit**2).sum())
    assert 1 <= value <= R**4 < 2**63
    return value


def second():
    # For fixed donor paths, give equal probability to each available
    # target branch at a fork, including at the root. If L(x) is the
    # product of the branch counts, sum 1/L(x) = 1. Hence
    # (sum size(x))^2 <= sum L(x)*size(x)^2 by Cauchy-Schwarz.
    # Keep integer numerators, paying 4 per donor bit pair and R^4 per
    # block at the end. The moment is over the SAME donor words.
    v = defaultdict(int)
    for a, b in BITS:
        for t in {a, b}:
            v[(b-a) % M, (t-a) % M, ()] += len({a, b})
    for i in range(50):
        w = defaultdict(int)
        for (d, t, modes), n in v.items():
            if i == 49:
                arcs = [(d, t, int(t == 0)+2*int(t == d), 1)]
            else:
                arcs = steps(d, t)
            for e, u, m, forks in arcs:
                ms = tuple(sorted(modes+(m,)))
                z = n*forks
                if len(ms) == 5:
                    z *= moment(ms)
                    ms = ()
                w[e, u, ms] += z
        v = w
    return F(sum(v.values()), N**2 * R**40)


def rooms():
    check_geometry()
    assert moment((1,)*5) == R**2
    assert moment((4,)*5) == R**4
    z = second()
    # Path edge <= 5/4 times raw size. For p >= 0,
    # (p-C)_+ <= p^2/(4*C). Diagonal uses the squared path edge.
    # A late pair shares nine words, and pairFast rounds the final
    # product up by at most 2^(1/16). Early uses clipped raw sizes.
    assert 2**10 * 4**32 <= 5**32 and 2 * 16**16 <= 25**16
    p = weight(2)*F(25, 16)*z/(4*C*N*P_ROOM)
    s = weight(2)*F(25, 16)*z/(N**2*S_ROOM)
    assert p < F(2, 10**9) and s < F(17, 10**10)
    return p, s


if __name__ == "__main__":
    p, s = rooms()
    print("q=2 path room fraction <=", p, float(p))
    print("q=2 pair room fraction <=", s, float(s))
