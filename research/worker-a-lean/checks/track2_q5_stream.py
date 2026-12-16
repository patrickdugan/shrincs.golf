"""A delayed position-support flag for a same-donor clipped-moment transfer.

The streaming recurrence is exact when the supplied lookahead captures every
recursive known-site witness. Small-ring averaging below uses full lookahead.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import product


def cuts(a, b, modulus):
    return {(2*x+1-((y-2*x) % modulus)) % modulus
            for x,y in zip(a,b,strict=True)}


def known_window(rows, modulus, start, native_range, unknown_end=False):
    # Top down in time, start from occupied sites at the latest known layer.
    end = start+len(rows)-1
    limit = min(modulus,1<<(end+1)) if native_range else modulus
    known = set(range(limit)) if unknown_end else set(rows[-1])
    for j in reversed(range(len(rows)-1)):
        usable = known | cuts(rows[j],rows[j+1],modulus)
        limit = min(modulus,1<<(start+j+1)) if native_range else modulus
        # A possible parent has its left child in usable. Invert doubling
        # on the odd ring, then require its right child as well.
        inv2 = (modulus+1)//2
        if len(usable) == modulus:
            known = set(range(limit)) | set(rows[j])
        else:
            known = {(a*inv2)%modulus for a in usable if (a+1)%modulus in usable
                     and (a*inv2)%modulus < limit} | set(rows[j])
    return known


def stream(rows, modulus, lookahead, cap=None, native_range=False, upper=False):
    """At each update wait for lookahead layers beyond the child.
    Store a multiplicity per residue; merge weights, never paths themselves.
    """
    counts = {0:1,1:1}
    queue = deque()
    step = 0
    peak = 0

    def advance(unknown_end=False):
        nonlocal counts, step
        a,b,*rest = queue
        child_known = known_window([b]+rest,modulus,step+1,native_range,unknown_end)
        sibling_ok = child_known | cuts(a,b,modulus)
        out = defaultdict(int)
        for p,freq in counts.items():
            left,right = 2*p%modulus,(2*p+1)%modulus
            for child,sibling in ((left,right),(right,left)):
                if child in child_known and sibling in sibling_ok:
                    out[child] += freq
                    if cap is not None:
                        out[child] = min(out[child], cap)
        counts = out
        queue.popleft()
        step += 1

    for row in rows:
        queue.append(row)
        peak = max(peak,len(queue))
        if len(queue) == lookahead+2:
            advance(unknown_end=upper)
    while len(queue)>1:
        advance()
    assert peak <= lookahead+2
    total = sum(counts.values())
    return (total if cap is None else min(total,cap)), peak


def table_family(paths, modulus):
    rows = list(zip(*paths,strict=True))
    known = [known_window(rows[j:],modulus,j,False) for j in range(len(rows))]
    return rows, known


def toy():
    # Three sibling slots and one terminal slot; each donor draws one
    # of two words per two-slot block. No independence between endpoints
    # is imposed when a word was drawn for the same donor.
    modulus = 5
    words = [(0,1),(1,0)]
    cap = 1
    states = []
    for bitseq in product((0,1),repeat=4):
        x = [bitseq[0]]
        for b in bitseq[1:]:
            x.append((2*x[-1]+b)%modulus)
        states.append(tuple(x))
    mass = Counter()
    marginal_g = Counter()
    seen = 0
    for paths in product(states,repeat=2):
        rows, known = table_family(paths,modulus)
        per_target = []
        for target in states:
            if target[-1] not in set(rows[-1]):
                continue
            cols = []
            for i in range(3):
                x,y = target[i:i+2]
                sibling = (2*x+1-((y-2*x)%modulus))%modulus
                readers = tuple(j for j,p in enumerate(paths)
                                if sibling in cuts([p[i]],[p[i+1]],modulus))
                masked = sibling in known[i+1]
                if not readers and not masked:
                    break
                cols.append((masked,readers))
            else:
                cols.append((False,tuple(j for j,p in enumerate(paths)
                                         if p[-1]==target[-1])))
                per_target.append(cols)
        g, peak = stream(rows,modulus,3)
        assert g == len(per_target) and peak <= 5
        for h in range(3):
            assert stream(rows,modulus,h)[0] <= g <= stream(rows,modulus,h,upper=True)[0]
        for threshold in range(17):
            assert stream(rows,modulus,3,cap=threshold+1)[0] == min(g,threshold+1)
        marginal_g[g] += 1
        for draw in product(words,repeat=4):
            q = 0
            for cols in per_target:
                rank = 1
                for block in range(2):
                    depth = [
                        1 if masked else max(draw[2*j+block][i] for j in readers)
                        for i,(masked,readers) in enumerate(cols[2*block:2*block+2])
                    ]
                    rank *= sum(all(a<=b for a,b in zip(test,depth,strict=True))
                                for test in words)
                q += min(rank,cap)**2
            mass[g] += q
            seen += 1
    joint = F(sum(g*q for g,q in mass.items()),seen)
    blind = (F(sum(g*c for g,c in marginal_g.items()),256)
             * F(sum(mass.values()),seen))
    tails = [F(sum(v for g,v in mass.items() if g>t),seen) for t in range(16)]
    assert sum(tails) == joint and joint != blind
    print("toy joint histories",seen,"distinct support bins",len(mass),
          "joint",joint,"product of marginals",blind)


def native_fixtures():
    from random import Random
    from track2_q5_support import path_dp
    from water_fixed import M, points
    from word_profiles import geometry
    rng = Random(20261216)
    samples = [tuple(rng.randrange(1<<50) for _ in range(5)) for _ in range(256)]
    samples += [(a,)*5 for a in (rng.randrange(1<<50) for _ in range(32))]
    samples.append(tuple((j*M<<36)|(j*M<<22)|(j*M<<8)|j for j in range(5)))
    peak = high = upper_high = 0
    for idx, family in enumerate(samples):
        paths = tuple(map(points,family))
        occ, known = geometry(paths)
        g, width = stream(zip(*paths,strict=True),M,4,native_range=True)
        assert g==path_dp(paths,M,occ,known)
        assert stream(zip(*paths,strict=True),M,4,cap=11,native_range=True)[0]==min(g,11)
        if idx < 8 or idx == len(samples)-1:
            optimistic = stream(zip(*paths,strict=True),M,4,native_range=True,upper=True)[0]
            assert optimistic >= g
            upper_high = max(upper_high,optimistic)
        peak = max(peak,width)
        high = max(high,g)
    assert peak == 6 and high >= 625
    print("native-size geometry fixtures",len(samples),"max rows buffered",peak,
          "largest relaxed support",high,"largest no-height upper (9 fixtures)",upper_high)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    toy()
    native_fixtures()
