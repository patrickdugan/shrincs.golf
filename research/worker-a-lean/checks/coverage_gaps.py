"""Weighted off-path rates for the full word transfer (see WATER_BIN.md)."""
from collections import deque
from fractions import Fraction as F
from functools import cache
from itertools import accumulate

from water_virtual_tail import M, HALF, SCALE, score, ceil, upper_power


def move(v, d):
    """Maximize over one common target suffix for the entire incoming sum."""
    n = 1 << d
    assert 1 <= d <= 10 and len(v) == M
    src = [0]*M
    for i,x in enumerate(v):
        src[i*n % M] = x
    # For destination x, donor bits in [0,n) and fixed target bits z,
    # n * offset belongs to [x-(n-1)+z,x+z] modulo M.
    w = [0,*accumulate(src[1-n:]+src+src[:n-1])]
    row = []
    queue = deque()
    for i,u in enumerate(w[n:]):
        t = u-w[i]
        while queue and queue[0][0] <= i-n:
            queue.popleft()
        while queue and queue[-1][1] <= t:
            queue.pop()
        queue.append((i,t))
        if i >= n-1:
            row.append(ceil(queue[0][1],n))
    assert len(row)==M
    return row


def intervals(power,radius):
    # As in water_marked.intervals, expand by last selected increment.
    # A negative initial displacement is handled by reflecting all bits.
    inc = [upper_power(power*score(i))-SCALE for i in range(M)]
    assert inc[0]==0
    total = SCALE
    history = []
    for d in range(49):
        n = 1 << d
        if d<=10:
            w = [0]*M
            for j in range(1-n,n):
                w[(radius*n+j)%M] = SCALE//n
        else:
            w = [ceil(SCALE*ceil(n,M),n)]*M
        extra = 0
        for gap,prev in enumerate(reversed(history),1):
            if gap<=10:
                w = [x+y for x,y in zip(w,move(prev,gap),strict=True)]
            else:
                extra += ceil(sum(prev)*ceil(1<<gap,M),1<<gap)
        w = [x+extra for x in w]
        delta = [ceil(x*y,SCALE) for x,y in zip(w,inc,strict=True)]
        history.append(delta)
        total += sum(delta)
        mass = max(w[i]+delta[i] for i in (HALF,M-HALF))
        yield F(total,SCALE),F(mass,SCALE)


@cache
def rates(power):
    # Exact per-slot growth certificate. The silent and contact segments
    # are disjoint within a label, even when the same label is reused.
    base = {0:F(1),3:F(1021,1000),4:F(103,100),5:F(104,100),6:F(1052,1000)}[power]
    def schedule(radius):
        for d,(total,mass) in enumerate(intervals(power,radius)):
            assert total<=base**(d+1)
            x = 32768*mass/base**(d+1)
            yield ceil(x.numerator,x.denominator)
    a,b = (tuple(schedule(r)) for r in (1,2))
    assert not any(a[:10]) and not any(b[:9])
    old = max(a[15:]+b[15:])
    warm = max(a[10:]+b[10:])
    return base,(old,warm,max(warm,b[9]))


def check():
    if not __debug__:
        raise RuntimeError("Assertions required")
    from water_virtual_tail import move as envelope
    v = [(i*i*23+97*i+5)%1031 for i in range(M)]
    for g in range(1,11):
        row = move(v,g)
        assert all(x<=y for x,y in zip(row,envelope(v,g),strict=True))
        n = 1<<g
        inv = pow(n,-1,M)
        for t in (0,1,HALF,M-1):
            # Independently slide by removing and adding one preimage.
            y = sum(v[(inv*(t-i))%M] for i in range(n))
            best = y
            for j in range(1,n):
                y += v[(inv*(t+j))%M]-v[(inv*(t+j-n))%M]
                best = max(best,y)
            assert row[t]==ceil(best,n)
    assert rates(0)==(F(1),(15,32,64))
    for power in (3,4,5,6):
        print(power,*rates(power),flush=True)


if __name__ == "__main__":
    check()
