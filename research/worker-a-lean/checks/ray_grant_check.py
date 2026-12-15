"""Lower bounds on a two-ray relaxation with three whole blocks granted.

The relaxation requires a left hit at 35 and a right hit at 40 for
the sibling at slot 34. It tests direct coverage in every other block.
This is a necessary-condition charge, NOT an event implying virtuality.
"""
from fractions import Fraction as F
from math import comb
from mean_all30 import caps, failure_corners, M, R
from mean_rank import build, denomin
from water_fixed import allowed, virtual_rays, after


def prefix_kernel(limit):
    """Retire each donor on its first mismatch, keeping the exit mask."""
    # At a corner, all tested coordinates must fail. An exiting donor
    # is unrestricted after exit but must not mask a tested coordinate.
    # A surviving donor reads all five coordinates with one shared word.
    weights = [[0]*(n+1) for n in range(limit+1)]
    for bounds, sign in zip(*failure_corners(), strict=True):
        if not sign:
            continue
        b = tuple(map(int, bounds))
        stay = allowed(b)
        leave = sum((16 >> i)*allowed(b[:i]+(7,)*(5-i))
                    for i in range(5) if b[i] == 7)
        for n, row in enumerate(weights):
            for k in range(n+1):
                row[k] += sign*comb(n,k)*stay**k*leave**(n-k)
    return [[F(x,R*(32*R)**n) for x in row] for n,row in enumerate(weights)]


def prefix(n, kernel):
    # Slots 0..29 consume the root bit and thirty more bits.
    v = [F(comb(n,k),2**n) for k in range(n+1)]
    for _ in range(6):
        v = [sum(v[j]*kernel[j][k] for j in range(k,n+1)) for k in range(n+1)]
    return sum(v)


def atom(bits):
    # A lower bound valid for every start and every specified residue.
    return F((1 << bits)//M,1 << bits)


def charge(q, kernel):
    # Two fixed labels are used only for the rays. Nothing is assumed
    # about their other direct contributions. Six direct prefix blocks
    # use q-2 independent paths. Grant blocks 6,7,8. From layer 30 any
    # one of those q-2 paths has at least floor(2^15/M) ways to meet
    # the target at 45. Four stays then cover the last block, terminal
    # included, if its fresh donor word equals the fresh target word.
    n = q-2
    base = prefix(n,kernel)*atom(36)*atom(41)
    one = base*atom(15)/(16*R)
    # Even require the root to be unvisited and the right ray to
    # have no earlier hit. For each of the n paths discard at most
    # one 15-bit suffix per forbidden position (at most 10 bits left).
    # Use disjoint cases indexed by the unique matching path at 45.
    avoid = 1 - F(1,32) - sum(F(1,2**d) for d in range(5,10))
    meet = atom(15) - F(6,2**15)
    miss = avoid - F((2**15+M-1)//M,2**15)
    assert 0 < meet < miss < 1
    first = base*n*meet*miss**(n-1)/(16*R)
    return one, first


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    # Translation by the sibling cancels in each of these comparisons.
    left,right = virtual_rays(35,0)
    a,b = left[0],right[5]
    assert a[0]==35 and b[0]==40 and {34//5,a[0]//5,b[0]//5}=={6,7,8}
    assert not after(35,0,*b) and a[1]!=0
    for r in right[:5]:
        assert not after(*a,*r) and not after(*r,*b)
    kernel = prefix_kernel(9)
    # Cross-check every numerator with the native pinned transfer.
    native = build(5,9)
    for n,row in enumerate(kernel):
        assert row == [F(v,denomin(5,n,0,-1)) for v in native[n,0,-1]]
        assert all(x>=0 for x in row) and sum(row)<=1
    assert kernel[1][1]==F(1,32*R)
    for q in (4,11):
        one,first = (x/caps()[q] for x in charge(q,kernel))
        assert one>1 and first>1
        print(q, "one terminal label", one, float(one))
        print(q, "unvisited root and first hits", first, float(first))


if __name__ == "__main__":
    check()
