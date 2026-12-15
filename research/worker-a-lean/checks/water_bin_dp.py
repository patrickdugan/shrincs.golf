"""Uniform upper checks for both water rooms over the full 10-block distribution.

See WATER_BIN.md. Requires Python 3.10+, NumPy, g++ and GMP development
headers. A nonzero gate exit means these upper bounds do not suffice.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path
import sys

from water_bin_kernel import distribution, multiply, packed, unroll, S, R
from water_virtual_tail import tail
from water_virtual import price
from water_windows import screen, M, N
from water_age import P_ROOM, S_ROOM, weight
from water import path, cut

if not __debug__:
    raise RuntimeError("Enable assertions")

# One upper load for each group. Adding donors cannot decrease a rank.
GROUPS = (4, 8, 11, 16, 21, 26, 32)
MASK = 64


@cache
def atom(d, radius):
    # d fair bits AFTER the departure. A displacement of 2 is
    # possible after a shared cut in the ring.
    n = 1 << d
    if (radius+1)*n-1 < M//2:
        return 0
    return (((n+M-1)//M)*32768+n-1)//n


@cache
def rates(b, flags):
    # flags record possible resets in the last three blocks. A flag
    # of 1 allows on-path departures, 2 also allows shared cuts.
    def one(i):
        if i < 10:
            return 0
        choices = [atom(i,1)]  # opposite at the root
        if b >= 4:
            choices.append(15)  # all older departures have >=15 fresh bits
        for ago, radius in enumerate(reversed(flags),1):
            if radius:
                for slot in range(5*(b-ago),5*(b-ago)+5):
                    choices.append(atom(i-slot-1,radius))
        return max(choices)
    return tuple(one(i) for i in range(5*b,min(5*b+5,49)))


def grades(q, exact_counts=False):
    if exact_counts:
        return tuple(range(q+1))
    return tuple(x for x in (0,1,2,3,4,6,9,13,19,26) if x<q)+(q,)


@cache
def quiet(n, states, t, z):
    return distribution(n,0,(0,)*t,z,states)


@cache
def branches(n,q,h,z,exact_counts=False):
    states = (0,) if len(h)==4 else grades(q,exact_counts)
    base = quiet(n,states,len(h),z)
    out = {}
    for j, v in base.items():
        if any(v):
            flag = int(n!=j) if exact_counts else int(n>0 and not (n<=4 and n==j))
            out[j,flag] = packed(v)
    if any(h):
        # Empty and nonempty sets of off activations have distinct
        # continuations. Ceil(A)-ceil(B)+1 is an upper bound on A-B.
        full = distribution(n,q-n if exact_counts else q,h,z,states)
        for j, v in full.items():
            w = [a-b+int(a>0 and b>0) for a,b in zip(v,base[j])]
            assert min(w) >= 0
            if any(w):
                out[j,2] = packed(w)
    return out


def transfer(q,z,exact_counts=False):
    """Keep one row per count if exact_counts, using exactly q-n off donors.
    Three blocks of age flags are retained in both modes.
    """
    states = grades(q,exact_counts)
    law = {}
    lo = 0
    for hi in states:
        p = sum(comb(q,k) for k in range(lo,hi+1))*(S >> q)
        law[hi,()] = packed([p])
        lo = hi+1
    for b in range(10):
        # Group columns that see the same rate vector and continuation.
        columns = defaultdict(int)
        for (n,flags), data in law.items():
            history = flags[-2:] if b<9 else ()
            columns[n,rates(b,flags),history] += int.from_bytes(data,'little')
        acc = defaultdict(int)
        width = b*326+1
        for (n,h,history), mass in columns.items():
            v = mass.to_bytes(width*60,'little')
            for (j,flag), kernel in branches(n,q,h,z,exact_counts).items():
                # The oldest bit only distinguishes an empty block.
                key = (j,history+(flag,)) if b<9 else (0,())
                acc[key] += multiply(v,kernel)
        width += 326
        # Every input is <2^230 and each sum has <= 327*33*27*3
        # products. Check the tighter bound used by digit packing.
        # Validate aggregate coefficients also before the next block.
        law = {}
        for key,v in acc.items():
            un = unroll(v,width)
            if any(un):
                assert sum(un) < 1 << 220
                law[key] = packed(un)
        assert sum(int.from_bytes(p[i:i+60],'little') for p in law.values()
                   for i in range(0,len(p),60)) < 1 << 220
    return unroll(int.from_bytes(law[0,()],'little')*S,3261)


def sparse_price(q):
    # Unconditional union for any virtual sibling at a fixed target.
    # In the prefix require a specific virtual seam descendant.
    return 10*price(q,10,F(1,2048),11)+sum(
        price(q,j,F(((1 << (j+1))+M-1)//M,1 << (j+1)),11) for j in range(11,49))


def charges(q, bins, z):
    # T is the weighted path-bin measure. An actual history with v
    # virtual siblings appears with coefficient at least z^(-v).
    union = sparse_price(q)
    prob = screen(q)
    bounds = [min(prob,union,tail(q,k+1)) for k in range(49)]
    # Integrate the cumulative upper probabilities against the actual
    # jumps of the two payoff functions. All comparisons are rational.
    a = c = total = 0
    for j,r in enumerate(bins):
        total += r
        u, v = path[j], path[j+1] if j+1<len(bins) else 0
        x = max(0,u-cut)-max(0,v-cut)
        y = min(u,cut)**2-min(v,cut)**2
        if not x+y:
            continue
        bound = min(prob, min(F(total*z**k,S)+p for k,p in enumerate(bounds)))
        a += x*bound
        c += y*bound
    # Cauchy for different prefixes. The diagonal has one partner.
    # The last-word bin costs <= 21/20 times the exact product and
    # each start has 15 other suffixes.
    assert 2*20**16 <= 21**16
    return (weight(q)*a/(P_ROOM*R**10),
            weight(q)*c*(prob+F(1+15*2*21,20*N)+F(19,20*N))/(S_ROOM*R**20))


def archived_tail_check():
    assert [atom(d,1) for d in range(16)]==[0]*10+[32]+[16]*4+[15]
    assert [atom(d,2) for d in range(16)]==[0]*9+[64,32]+[16]*4+[15]
    assert all(atom(d,2)<=15 for d in range(15,50))
    print('Load 1 has zero excess and its pair charge is already deducted.',flush=True)
    p = s = F(0)
    lo = 2
    for hi in GROUPS:
        bins = transfer(hi,MASK)
        assert len(bins) == 3261
        print('upper load',hi,'tilted excess',float(F(sum(
            n*max(path[i]-cut,0) for i,n in enumerate(bins)),S*R**10)),flush=True)
        for q in range(lo,hi+1):
            x,y = charges(q,bins,MASK)
            print('q',q,'path and pair room fractions',float(x),float(y),flush=True)
            p += x
            s += y
        branches.cache_clear()
        lo = hi+1
    assert lo == 33
    print('All loads upper / room',float(p),float(s))
    ok = p < 1 and s < 1
    print('Uniform bin gate','PASS' if ok else 'OPEN')
    return 0 if ok else 1


def check_gate(row):
    """Replay the per-slot certificates behind the joint transfer."""
    from gate_bridge import gates, profiles
    q = row['q']
    cert = profiles(q)
    g = gates(q)
    assert len(g)==len(cert)==48
    assert list(map(F,row['slot_weights']))==[x.on for x in g]
    for saved,x in zip(row['gates'],g,strict=True):
        assert {k:F(v) for k,v in saved.items()}==x._asdict()
        assert 0<=x.on-x.off<=x.direct and x.off<=x.later+x.cut+x.inner
    for saved,x in zip(row['witnesses'],cert,strict=True):
        assert tuple(map(F,saved['complete']))==x.complete
        assert F(saved['unfinished'])==x.unfinished and F(saved['joint'])==x.joint


def witness_bounds(row, direct, coverage, marked):
    """Load the pinned simultaneous certificate used by both water rooms.

    Split at the first virtual sibling. With none, the direct phase
    bounds apply. With one or more, keep the entire marked mean and
    use the path and clipped-diagonal envelopes on that same history.
    """
    q = direct['q']
    if q==1:
        # Already deducted from the rooms.
        assert row is coverage is marked is None and F(direct['path_ratio'])==F(direct['diagonal_ratio'])==0
        return F(),F()
    assert 2<=q<=32 and row['q']==q
    check_gate(row)
    m,v = coverage,marked
    assert 0<=v<=m<=F(row['coverage'])<=F(row['transfer'])
    assert v<=F(row['marked'])
    # At most 2^(10/32) bin inflation. For 0<=r<=1 the excess
    # costs <=(A-c)r and the clipped square costs <=A*c*r.
    A,c = F(5,4),F(cut,R**10)
    assert A**32 >= 2**10 and 0<c<1
    return (min(weight(q)*m*(A-c)/P_ROOM,
                F(direct['path_ratio'])+weight(q)*v*(A-c)/P_ROOM),
            min(weight(q)*m*A*c/(S_ROOM*N),
                F(direct['diagonal_ratio'])+weight(q)*v*A*c/(S_ROOM*N)))


def main():
    # Import after defining the point-mass helpers used by water_cohorts.
    # The old mask-tail check remains available for historical comparisons.
    if "--direct-only" in sys.argv:
        from water_phase import main as direct
        return direct()
    from joint_rooms import main as joint
    return joint()


if __name__=='__main__':
    sys.exit(main())
