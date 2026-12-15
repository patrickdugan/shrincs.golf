"""Exact-arithmetic screen for MeanJoint.rowPrice_le_quotaBound.

This prices an upper envelope, not the exact underlying row. OPEN means
the envelope is inconclusive. See MEAN_ALL30.md for the relaxations.
Run with Python 3.10+ and NumPy. No floating point enters a decision.
"""
import ast
from collections import Counter
from functools import cache
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from itertools import product
import json
from math import comb, perm, prod
import os
from pathlib import Path
import re
import sys

os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from quota_profiles import LOADS, build, first_live, price

if not __debug__:
    raise RuntimeError("Assertions are required")

BASE = Path(__file__).resolve().parents[1]
ROOT = Path(os.environ.get("SHRINCS_ROOT", BASE.parents[1]))
T = ROOT / "submission/ShrincsGolfCandidate/Match/Tapered"
M = 2203
S = 1 << 200
WORDS = [w for w in product(range(7), repeat=5) if sum(w) == 12]
R = len(WORDS)
assert R == 1190
LOW = [sum(w[0] < d for w in WORDS) for d in range(7)]
SOLO = F(sum(prod(R-LOW[d] for d in w) for w in WORDS), R**6) - F(1, R)
assert SOLO > 0


def caps():
    renewal = (T / "RenewalTransfer.lean").read_text()
    data = ast.literal_eval(re.search(r"def K_uni_ub : List Nat := (\[.*?\])", renewal)[1])
    assert len(data) == 80
    assert "(K_uni_ub.set 8 (K_uni_ub.getD 10 0)).set 9 (K_uni_ub.getD 10 0)" in (
        T / "CodeWQ10.lean").read_text()
    assert "[4,8] ++ List.range' 11 22 ++ [34,36,40,48,64,80]" in (
        T / "CodeWCovFrontier.lean").read_text()
    assert LOADS == [4, 8, *range(11, 33), 34, 36, 40, 48, 64, 80]
    data[8] = data[9] = data[10]
    assert data[10] == 73377005
    return {q: F(data[q-1], 10**42) for q in LOADS}


def up(x, den):
    return (x + (den-1)) // den


def zeros(*shape):
    return np.zeros(shape, dtype=object)


def transitions(q, r):
    """Raw next-count and target-digit success kernels at denominator (1024 R)^q.
    Count k on-stays and j off-joins. In the failure kernel every on stays,
    no off cuts, and all emitted digits are below the target digit.
    """
    total = zeros(q+1, q+1)
    success = zeros(7, q+1, q+1)
    den = (1024*R)**q
    for n in range(q+1):
        for j in range(q-n+1):
            weight = comb(q-n, j)*r**j*(1024-r)**(q-n-j)*512**n*R**q
            for k in range(n+1):
                total[n, j+k] += comb(n, k)*weight
            for d, low in enumerate(LOW):
                success[d, n, n+j] -= (
                    comb(q-n, j)*(512*low)**n*(r*R)**j*((1024-3*r)*R+r*low)**(q-n-j))
    success += total
    assert all(x == den for x in total.sum(axis=1))
    assert (success >= 0).all() and (success <= total).all()
    return up(total*S, den), up(success*S, den)


def terminal(q):
    return np.array([[up(S*(R**n-l**n), R**n) for n in range(q+1)]
                     for l in LOW], dtype=object)


def promote(x):
    """Set one more donor on if possible."""
    y = np.zeros_like(x)
    y[..., 1:] = x[..., :-1]
    y[..., -1] += x[..., -1]
    return y


# Replace Fna by the exact correlated word count on a disjoint family
# of unmarked histories. A donor is silent iff it starts off and draws
# only blank off steps. Count joins even when they make no emission.
ACTIVE = 5


@cache
def failure_corners():
    # A 7 means the coordinate isn't required to fail. The coefficient
    # includes both the subset sign and all matching target words.
    corners = Counter()
    for w in WORDS:
        for s in range(32):
            x = tuple(d if s >> i & 1 else 7 for i, d in enumerate(w))
            corners[x] += (-1)**s.bit_count()
    assert sum(corners.values()) == 0
    return np.array(list(corners)), np.array(list(corners.values()), dtype=object)


@cache
def word_tables():
    # Strict upper bounds, indexed from 0 to 7. Use R^5 as the common
    # denominator for one shared word and five independent digits.
    raw = np.zeros((8,)*5, dtype=np.int64)
    raw[tuple(np.array(WORDS).T+1)] = 1
    exact = raw
    for i in range(5):
        exact = exact.cumsum(axis=i)
    marginal = np.array(LOW + [R], dtype=np.int64)
    independent = np.ones_like(raw)
    for x in np.ogrid[(slice(8),)*5]:
        independent *= marginal[x]
    assert exact.max() == R and independent.max() == R**5 < 2**63
    return exact * R**4, independent


def histories(start, r, last):
    # (ending on, cut mask, reader mask) in units of 1024^-steps.
    h = Counter({(start, 0, 0): 1})
    for i in range(4 if last else 5):
        out = Counter()
        bit = 1 << i
        for (on, cut, read), w in h.items():
            if on:
                out[1, cut, read | bit] += w*512
                out[0, cut | bit, read] += w*512
            else:
                out[0, cut, read] += w*(1024-3*r)
                if r:
                    out[1, cut, read] += w*r
                    out[0, cut | bit, read] += w*r
                    out[0, cut, read | bit] += w*r
        h = out
    assert sum(h.values()) == 1024**(4 if last else 5)
    if not start:
        assert h.pop((0, 0, 0)) == (1024-3*r)**(4 if last else 5)
    return [(end, cut, read | (end << 4 if last else 0), w)
            for (end, cut, read), w in h.items()]


def correlated(r, last, table):
    # At each failure corner form one linear polynomial per initial
    # state. The variable tracks final on count. Multiply the polynomials
    # BEFORE taking differences so the donors see the same target word.
    x, coeff = failure_corners()
    subsets = ((x != 7) * (1 << np.arange(5))).sum(axis=1)
    powers = []
    for start in (1, 0):
        a = zeros(2, len(x))
        for end, cut, read, w in histories(start, r, last):
            key = tuple(x[:, i] if read >> i & 1 else 7 for i in range(5))
            # With no readers table[key] is scalar. Cast the mask too,
            # so the multiplication by the history weight cannot wrap.
            a[end] += ((subsets & cut) == 0).astype(object) * table[key].astype(object) * w
        steps = 4 if last else 5
        silent = 0 if start else (1024-3*r)**steps
        assert sum(a[:, subsets == 0].ravel()) == (1024**steps-silent)*R**5
        powers.append([[np.ones(len(x), dtype=object)]])
        for n in range(1, ACTIVE+1):
            powers[-1].append([comb(n, k)*a[0]**(n-k)*a[1]**k for k in range(n+1)])
    result = {}
    for n in range(ACTIVE+1):
        for j in range(ACTIVE+1-n):
            row = [0]*(n+j+1)
            for k, u in enumerate(powers[0][n]):
                for l, v in enumerate(powers[1][j]):
                    row[k+l] += sum(coeff*u*v)
            assert min(row) >= 0
            result[n, j] = row
    return result


@cache
def rebates(r, last):
    steps = 4 if last else 5
    exact, independent = (correlated(r, last, t) for t in word_tables())
    diff = {}
    for (n, j), row in independent.items():
        den = R*(1024**steps * R**5)**(n+j)
        diff[n, j] = [F(a-b, den) for a, b in zip(row, exact[n, j])]
        assert min(diff[n, j]) >= 0
    assert diff[1, 0][1] >= SOLO/2**steps
    if r == 0:
        assert diff[1, 0][1] == SOLO/2**steps
    return diff


def refund(v, r, last):
    q = len(v)-1
    silent = F(1024-3*r, 1024)**(4 if last else 5)
    credit = [F() for _ in v]
    for (n, j), row in rebates(r, last).items():
        if n+j > q:
            continue
        w = v[n]*comb(q-n, j)*silent**(q-n-j)
        for k, x in enumerate(row):
            credit[k] += w*x
    return np.array([int(x) for x in credit], dtype=object)


def block(v, r, last, kernels, final):
    """One block, summing over 1190 target words and all allowed mark modes."""
    q = len(v)-1
    total, success = kernels
    a = zeros(2, 13, q+1)  # number of marks (0 or 1), digit sum, on count
    a[0, 0] = v
    b = zeros(3, q+1)      # two-mark mode is paid without a word test
    b[0] = v
    for u in range(5):
        free = r and (not last or u < 3)
        if last and u == 4:
            y = a[None, :, :, :] * final[:, None, None, :]
        else:
            y = (a.reshape(26, q+1) @ success).reshape(7, 2, 13, q+1)
            b = up(b @ total, S)
            if free:
                b[1:] += promote(b[:-1])
                y[:, 1] += promote(a[0] @ total)
        new = zeros(2, 13, q+1)
        for d in range(7):
            new[:, d:] += y[d, :, :13-d]
        a = up(new, S)
    out = up(a[0, 12], R) - refund(v, r, last)
    assert (out >= 0).all()
    return (out + up(a[1, 12]*perm(q, 2), R*512**2)
            + up(b[2]*perm(q, 4), 512**4))


def uniform_direct(q):
    prefix, ring = (transitions(q, r) for r in (0, 1))
    final = terminal(q)
    v = np.array([comb(q, n)*(S >> q) for n in range(q+1)], dtype=object)
    prefix_bill = {0: F(1)}
    for i in range(10):
        v = block(v, int(i >= 2), i == 9, prefix if i < 2 else ring, final)
        prefix_bill[5*(i+1)] = F(sum(v), S)
    return prefix_bill


# Correlated depth words with a two-tier hazard envelope for the ring.
# At most LIMIT initial on donors and LIMIT activating off donors are
# evaluated by signed inclusion-exclusion. Higher terms keep their final
# on count, but the whole word is granted. All positive rounding is upward.
LIMIT = 5
DEN = 2*10**9
PMAX = 1953125
WARM = 980393
FAR = 468289
H2 = 492611
# The ordinary first activation follows the upper schedule in stepPMF.
# Mark weights still use the maximum over the allowed mark positions.
W2 = (WARM, H2, H2, H2, H2)
W1A = (0, WARM, H2, H2, H2)
W1B = (0, 0, WARM, WARM, WARM)
SEAM = (W2, W1A, W1B, W1B, W1B, (0,)*5)


@cache
def prefix_terms():
    x, c = failure_corners()
    masks = ((x != 7) * (1 << np.arange(5))).sum(axis=1)
    joint = word_tables()[0] // R**4
    survive = joint[tuple(x.T)]
    leave = np.zeros(len(x), dtype=np.int64)
    for i in range(5):
        key = tuple(x[:, j] if j < i else 7 for j in range(5))
        leave += (((masks >> i) & 1) == 0)*joint[key]*(1 << (4-i))
    terms = Counter()
    for a, b, v in zip(survive.tolist(), leave.tolist(), c):
        terms[a,b] += v
    return [(a, b, v) for (a,b),v in terms.items() if v]


@cache
def prefix_row(n, initial):
    # An initially absent donor contributes a constant 32R in the
    # exit column and cannot appear in the second prefix block.
    scale = 32*R
    row = [0]*(n+1)
    for a, b, weight in prefix_terms():
        if initial:
            b += scale
        t = weight
        for k in range(n+1):
            row[k] += t*b**(n-k)
            t *= a
    out = [v*comb(n,k) for k,v in enumerate(row)]
    den = R*(scale*(2 if initial else 1))**n
    assert 0 <= min(out) and sum(out) <= den
    return out, den


def seam(q):
    # Keep the first block survivors to retain their full second-block
    # correlation with the age-zero cohort entering the ring.
    x, t = prefix_row(q, True)
    for n, a in enumerate(x):
        if a:
            y, u = prefix_row(n, False)
            for o, b in enumerate(y):
                if b:
                    yield o, q-n, up(a*b*S, t*u)


@cache
def exits(q):
    """Joint prefix word payment times the number of exits of each age.

    In a signed corner let a denote an on survivor and b the sum of all
    six exit terms. Mark one of the q-n non-survivors before taking the
    power. These counts include the initial opposite-root outcome.
    """
    x, c = failure_corners()
    joint = word_tables()[0] // R**4
    masks = ((x != 7) * (1 << np.arange(5))).sum(axis=1)
    a = joint[tuple(x.T)]
    parts = [np.full(len(x),32*R,dtype=np.int64)]
    for i in range(5):
        key = tuple(x[:,j] if j < i else 7 for j in range(5))
        parts.append((((masks >> i)&1)==0)*joint[key]*(1 << (4-i)))
    # Group by (a,b) before powering. The derivative is linear in each
    # marked exit weight, including at corners whose signed count is zero.
    groups = {}
    for t,z in enumerate(c):
        pair = int(a[t]),sum(int(v[t]) for v in parts)
        row = groups.setdefault(pair,[0]*6)
        for i in range(6):
            row[i] += z*int(parts[i][t])
    totals = [[0]*6 for _ in range(q+1)]
    for (a,b),v in groups.items():
        if not any(v):
            continue
        w = 1
        for n in range(q):
            mass = w*b**(q-n-1)
            for i in range(6):
                totals[n][i] += v[i]*mass
            w *= a
    row, den = prefix_row(q,True)
    for n in range(q+1):
        totals[n] = [t*comb(q,n)*(q-n) for t in totals[n]]
        assert min(totals[n]) >= 0 and sum(totals[n]) == row[n]*(q-n)
    return totals, den


@cache
def activated_seam(q):
    # For a singleton activation sum over its actual departure class.
    # Ignore blank exclusions around it, without conditioning on misses.
    first,den = exits(q)
    out = Counter()
    for n,row in enumerate(first):
        for i,schedule in enumerate(SEAM):
            if not sum(schedule) or not row[i]:
                continue
            for a,b in enumerate(prefix_row(n,False)[0]):
                out[a,q-n,schedule] += row[i]*b*4*sum(schedule)
    return {(a,f,r):up(x*S,DEN*den*prefix_row(q-f,False)[1])
            for (a,f,r),x in out.items() if x}


@cache
def scheduled(n, schedule):
    # First-interaction upper mass for j specified active labels, with
    # all restrictions on other labels dropped.
    return [up(S*comb(n,j)*(4*sum(schedule))**j,DEN**j) for j in range(n+1)]


@cache
def cohort(last, cooled=False, schedule=()):
    # A uniform first interaction chooses a step and one of four events.
    # Later transitions use the hot kernel. The first interaction's
    # probability and the preceding blanks are priced outside this table.
    k = 4 if last else 5
    x, c = failure_corners()
    masks = ((x != 7) * (1 << np.arange(5))).sum(axis=1)
    joint = word_tables()[0] // R**4

    @cache
    def after(start, on, cut, read):
        if start == k:
            read |= 16 if last and on else 0
            key = tuple(x[:, j] if read >> j & 1 else 7 for j in range(5))
            arr = zeros(2,len(x))
            arr[on] = ((masks & cut) == 0)*joint[key]
            return arr
        bit = 1 << start
        if on:
            return 512*(after(start+1,1,cut,read|bit)+after(start+1,0,cut|bit,read))
        if cooled:
            return 1024*after(start+1,0,cut,read)
        return (1020*after(start+1,0,cut,read) + hit(start,cut,read))

    def hit(j,cut,read):
        return (after(j+1,1,cut,read)+(0 if cooled else after(j+1,0,cut,read))+
                after(j+1,0,cut|(1<<j),read)+after(j+1,0,cut,read|(1<<j)))

    a = after(0,1,0,0)
    rates = schedule or (1,)*k
    assert len(rates)==k and not (schedule and cooled)
    b = sum(rates[j]*1024**(j+1)*hit(j,0,0) for j in range(k))
    mark = sum(((masks & (1<<j)) == 0) * after(j+1,1,0,0)*1024**(j+1)
               for j in range(3 if last else 5))
    base = 1024**k * R
    empty, = np.flatnonzero(masks==0)
    actions = 3 if cooled else 4
    assert sum(a[:,empty]) == base and sum(b[:,empty]) == base*actions*sum(rates)
    assert sum(mark[:,empty]) == base*(3 if last else 5)
    after.cache_clear()

    def powers(d):
        return [[comb(n,i)*d[0]**(n-i)*d[1]**i for i in range(n+1)]
                for n in range(LIMIT+1)]
    pa, pb = powers(a), powers(b)
    table = {}
    for i, row in enumerate(pa):
        for j, col in enumerate(pb):
            norm = R*base**(i+j)*(actions*sum(rates))**j
            direct = [0]*(i+j+1)
            single = [0]*(i+j+2)
            for r, ar in enumerate(row):
                for s, bs in enumerate(col):
                    vec = c*ar*bs
                    direct[r+s] += sum(vec)
                    for on in range(2):
                        single[r+s+on] += sum(vec*mark[on])
            assert 0 <= min(direct) and sum(direct) <= norm
            assert 0 <= min(single) and sum(single) <= (3 if last else 5)*norm*base
            table[i,j] = ([up(x*S,norm) for x in direct],
                          [up(x*S,norm*base) for x in single])
    return table, tuple(a[:,empty]), tuple(b[:,empty]), base


@cache
def endpoints(last, i, j, cooled=False, schedule=()):
    # Unrestricted final on counts for the two-mark and overflow terms.
    _, a, b, scale = cohort(last,cooled,schedule)
    den = scale**(i+j)*((3 if cooled else 4)*(sum(schedule) if schedule else (4 if last else 5)))**j
    x = [comb(i,k)*a[0]**(i-k)*a[1]**k for k in range(i+1)]
    y = [comb(j,k)*b[0]**(j-k)*b[1]**k for k in range(j+1)]
    res = np.convolve(np.array(x,dtype=object),np.array(y,dtype=object)).tolist()
    assert sum(res) == den
    return [up(t*S,den) for t in res]


@cache
def choices(n, p, last):
    k = 4 if last else 5
    blank = (DEN-4*p)**k
    activated = 4*k*p*DEN**(k-1)
    # The coefficient ignores the pre-activation blanks, so total mass
    # can exceed one. Keep the no-activation probability exact.
    den = DEN**(k*n)
    return [up(S*comb(n,i)*activated**i*blank**(n-i),den) for i in range(n+1)]


@cache
def mark_price(hot, cold, hazard, n):
    return up(S*sum(comb(n,j)*perm(hot,j)*perm(cold,n-j)*PMAX**j*hazard**(n-j)
                    for j in range(n+1)),(DEN//2)**n)


@cache
def two_suffixes(last):
    """Sum the two promoted endpoint laws over allowed mark positions.

    Following a near mark at u the added donor starts on at u+1.
    In a nonterminal block a boundary mark has no remaining step.
    An off donor subsequently joins with probability 1/1024.
    """
    steps = 4 if last else 5
    slots = 3 if last else 5
    laws = []
    for u in range(slots):
        on = F(1)
        for _ in range(steps-u-1):
            on = on/2 + (1-on)/1024
        laws.append((1-on,on))
    poly = [F(0)]*3
    for u in range(slots):
        for v in range(u+1,slots):
            for i,x in enumerate(laws[u]):
                for j,y in enumerate(laws[v]):
                    poly[i+j] += x*y
    assert sum(poly) == comb(slots,2)
    assert all((c*S).denominator == 1 for c in poly)
    return tuple(int(c*S) for c in poly)


@cache
def two_endpoints(last, a, b, schedule=()):
    raw = endpoints(last,a,b,False,schedule)
    row = [0]*(len(raw)+2)
    for i,x in enumerate(raw):
        for j,y in enumerate(two_suffixes(last)):
            row[i+j] += x*y
    return [up(v,S) for v in row]


@cache
def word_rows(last,a,b,rates):
    if rates==(-1,):
        assert not last and b==1
        schedules = (W2,W1A,W1B)
        rows = [word_rows(last,a,b,r) for r in schedules]
        return tuple([max(up(x*sum(r),5*WARM) for x,r in zip(col,schedules))
                      for col in zip(*parts)] for parts in zip(*rows))
    table = cohort(last,False,rates)[0]
    if (a,b) in table:
        ordinary,single = table[a,b]
    else:
        ordinary = endpoints(last,a,b,False,rates)
        single = [0]+[(3 if last else 5)*x for x in ordinary]
    return ordinary,single,two_endpoints(last,a,b,rates)


def ring_price(q, cap, ages=True, tiers=True):
    first, den = prefix_row(q, True)
    bill = {0: F(1), 5: F(sum(first), den)}
    # Each full block, including all possible marks, has total
    # pre-payoff mass bounded by this constant. Use it on any small
    # cohort that we charge in full without further subdivision.
    assert 1 + 5*F(perm(q,2),512**2) + 10*F(perm(q,4),512**4) <= F(5,4)
    v = Counter()
    omitted = 0
    threshold = max(1, int(cap*S/10**12))
    for a, fresh, cost in seam(q):
        v[a,-1,fresh] += cost
    bill[10] = F(sum(v.values()), S)
    for block_no in range(2,10):
        last = block_no == 9
        slots = 3 if last else 5
        hazard = WARM if block_no < 5 else FAR
        # Group simultaneous first interactions by starting on count,
        # total new interactions, hot count and still-eligible cold count.
        grouped = Counter()
        if ages and block_no==2:
            for (a,f,rates), w in activated_seam(q).items():
                grouped[a,1,-1,f-1,rates] += w*S*S
        for (a,h,f), weight in v.items():
            if weight <= threshold:
                omitted += weight
                continue
            # h = -1 retains the original ON_0 cohort. No off
            # donor has activated or taken a mark in this state.
            if ages and block_no==2:
                assert h == -1
                for j,t in enumerate(scheduled(f,(WARM,)*5)):
                    if j != 1:
                        grouped[a,j,-1,f-j,()] += weight*S*t
                continue
            # On the second ring block the non-promoted donors can
            # have W1a, W1b or a schedule bounded by W2. Sum an
            # entire one-activation word before taking the maximum.
            # On the third block all three successors are <= W2.
            hot = [S] if h==-1 else choices(h-a,PMAX,last)
            for i,u in enumerate(hot):
                cold = choices(f,hazard,last)
                use_w2 = tiers and ages and block_no==4 and i==0
                if tiers and ages and block_no in (3,4):
                    cold = scheduled(f,(WARM,)*5)
                if use_w2:
                    cold = scheduled(f,W2)
                for j,t in enumerate(cold):
                    rates = ()
                    if tiers and ages and block_no==3 and j==1 and i==0:
                        rates = (-1,)
                    elif use_w2 and j:
                        rates = W2
                    grouped[a,i+j,-1 if h==-1 else h+j,f-j,rates] += weight*u*t
        out = Counter()
        for (a,b,h,f,rates), weight in grouped.items():
            weight = up(weight,S*S)
            if weight <= threshold:
                omitted += weight
                continue
            clean = h == -1
            # ON_0, its departure states and the sleeping exits from
            # the previous block all have zero hit hazard. Even a
            # boundary mark sees zero at W1_a/W1_b in slot zero.
            eligible = b if clean else h
            one = mark_price(eligible,f,hazard,2)
            two = mark_price(eligible,f,hazard,4)
            waking = q-a-b-f if clean and block_no > 2 else 0
            assert waking >= 0
            if clean:
                h = a+b+waking
            ordinary,single,double = word_rows(last,a,b,rates)
            if clean and b == 0 and not last:
                # The on donors stay or leave with no possible
                # reactivation. Price their whole word jointly.
                exact, den = prefix_row(a,False)
                ordinary = [up(t*S,den) for t in exact]
                if not waking:
                    for o,t in enumerate(ordinary):
                        out[o,-1,q-a] += weight*S*t
                    ordinary = []
            for d,row,fee in [(0,ordinary,S),(2,single,one),(4,double,two)]:
                if not fee:
                    continue
                g = min(q,h+d)
                w = weight*fee
                for o,p in enumerate(row):
                    out[min(q,o),g,q-g] += w*p
        omitted = up(omitted*5,4)
        v = Counter({k:up(vv,S*S) for k,vv in out.items() if vv})
        bill[5*(block_no+1)] = F(omitted+sum(v.values()), S)
    return bill


def sites(q):
    """RingWindows.spread_wide with all admissible suffix widths."""
    k = {49: q}
    for i in reversed(range(10, 49)):
        best = min(M, k[i+1]+q)
        for n in range(1, min(11, 49-i)+1):
            for j in range(n+1):
                den = 2**n - k[i+n] - (2**j-1)*q
                if den > 0:
                    best = min(best, 2**n*(n-j)*q // den)
        k[i] = best
    # Dense prefix: every known vertex needs both children known or cut.
    # Different parents have disjoint child pairs.
    for i in reversed(range(10)):
        k[i] = min(2**(i+1), (k[i+1]+q)//2)
    # The blocked_zero contradiction uses only the existence of the
    # extra index, so levels 1..firstLive have no extra sites.
    for i in range(1, first_live(q)+1):
        k[i] = min(k[i], q)
    return k


def screens(k):
    """Optimize over known-index checkpoints on both sides of a fixed sibling."""
    def fresh(width, d):
        return min(F(1), F(width*((2**d+M-1)//M), 2**d))

    # head[j] pays a list ending at j, tail[j] uses only bits after j.
    head, singleton, tail = {-1: F(1)}, {}, {49: F(1)}
    for j in range(50):
        singleton[j] = min(c*fresh(1, j-i) for i,c in head.items())
        head[j] = min(c*fresh(k[j], j-i) for i,c in head.items())
    for j in reversed(range(-1,49)):
        tail[j] = min(fresh(k[i], i-j)*c for i,c in tail.items())
    assert head[49] == tail[-1]
    # For each fixed sibling v at level t, the local conditioning event
    # is independent of the target. A last-bit flip preserves the fresh
    # suffix bound. Sum over v, or simply charge 1 for the whole prefix.
    local = {i: tail[i+1]*min(F(1), min(M, 2**(i+2))*singleton[i+1])
             for i in range(47)}
    return head[49], local


@cache
def restarted_corners(gap, last):
    """One donor, given its index exactly gap steps before this block.
    The first possible interaction is priced before conditioning on silence.
    Every nonempty trace has a common integer denominator 2^16.
    """
    assert 1 <= gap <= 11
    unit = 1 << 16
    steps = 4 if last else 5
    traces = Counter()

    def follow(j, read, mass):
        if j == steps:
            traces[0, read | (16 if last else 0)] += mass
            return
        assert mass % 2 == 0
        traces[1 << j, read] += mass//2
        follow(j+1, read | (1 << j), mass//2)

    follow(0, 0, unit >> gap)
    for j in range(steps):
        mass = unit >> (min(11, gap+j)+1)
        traces[0, 1 << j] += mass
        traces[1 << j, 0] += mass
        if j+1 < 5:
            follow(j+1, 0, mass)
    silent = unit - sum(traces.values())
    if silent < 0:
        return None
    traces[0, 0] += silent
    x, coeff = failure_corners()
    subsets = ((x != 7) * (1 << np.arange(5))).sum(axis=1)
    counts = word_tables()[0] // R**4
    a = np.zeros(len(x), dtype=np.int64)
    for (cut, read), mass in traces.items():
        key = tuple(x[:, i] if read >> i & 1 else 7 for i in range(5))
        a += ((subsets & cut) == 0) * counts[key] * mass
    assert 0 <= a.min() and a.max() == unit*R
    hist = Counter()
    for value, signed in zip(a.tolist(), coeff):
        hist[value] += signed
    return tuple((v, c) for v, c in hist.items() if c)


@cache
def restarted_direct(q, gap, last):
    corners = restarted_corners(gap, last)
    if corners is None:
        return F(1)
    value = F(sum(c*v**q for v, c in corners), R*((1 << 16)*R)**q)
    assert 0 <= value <= 1
    return value


@cache
def direct_transition(q, gap, last):
    """Endpoint kernel for a contiguous segment after an arbitrary exposure.
    A silent off donor has weight one. Each first positive action has
    weight 2^(-gap-1), without any conditioning on silent earlier slots.
    """
    k = 4 if last else 5
    table = cohort(last, True)[0]
    mat = zeros(q+1, q+1)
    for i in range(q+1):
        for j in range(q-i+1):
            mass = up(S*comb(q-i,j)*(3*k)**j, 1 << ((gap+1)*j))
            row = table[i,j][0] if (i,j) in table else endpoints(last,i,j,True)
            for o, v in enumerate(row):
                mat[i,o] += mass*v
    return up(mat, S)


@cache
def segment(q, gap, blocks, last):
    """Return the entire vector by on count, rounded upward on the grid."""
    assert 1 <= gap <= 11
    if blocks == 0:
        return np.array([up(S*comb(q,a),1 << (a*gap)) for a in range(q+1)], dtype=object)
    prev = segment(q, gap, blocks-1, False)
    # A reset in this segment can reach a new off interaction after
    # at least nine fresh bits. Until then use the initial exposure.
    d = min(11 if blocks <= 2 else 9, gap + 5*(blocks-1))
    return up(prev @ direct_transition(q, d, last), S)


def restart(q, profiles):
    """Upper bound the expected product of all full blocks strictly after
    layer l, uniformly in the target and in donor histories through l.
    A new certificate consumes at least one fresh layer before recursion.
    """
    shapes = profiles["shape_counts"]
    # Each row contains certificates using the very last layer.
    counts = {1: {2: 1}}
    old = {}
    for k in range(2, 10):
        new = shapes[f"ordinary{k}"]
        counts[k] = {n: v-old.get(n, 0) for n, v in new.items()}
        assert all(v >= 0 for v in counts[k].values())
        old = new
    counts[10] = shapes["deep"]

    @cache
    def charge(gap, k):
        return sum((F(v*perm(q, n), 1 << (gap*n))
                    for n, v in counts[k].items() if n <= q), F())

    h = {}
    for l in reversed(range(10, 50)):
        best = F(1)
        for s in range(5*(l//5+1), 50, 5):
            gap = min(11, s-l)
            # A deep descendant can start later than the first extra.
            # Pay the entire deep union before using any prefix tests.
            cost = sum((M*charge(min(11,t-l),10)*h[t+9]
                        for t in range(s+1,40)), F())
            prefixes = [(l,F(1))]
            for u in range(s, 50, 5):
                if cost >= best:
                    break
                e = min(49,u+5)
                for t in range(u+1, min(u+6,49)):
                    for k in range(1, min(9,49-t)+1):
                        # The first extra before e is at t. A direct
                        # prefix ends at d < t, leaving t-d fresh bits.
                        cost += min(p*charge(min(11,t-d),k)
                                    for d,p in prefixes)*h[t+k-1]
                if cost >= best:
                    break
                direct = F(sum(segment(q,gap,(u-s)//5+1,u==45)), S)
                if s == u:
                    direct = min(direct, restarted_direct(q,gap,u==45))
                best = min(best, cost + direct*h[e])
                prefixes.append((e,direct))
        h[l] = F(up(S*best.numerator, best.denominator), S)
    segment.cache_clear()
    direct_transition.cache_clear()
    return h, counts


def gains(q, profiles, prefix_bill):
    from mean_profile_screen import weighted, counts as profile_counts, envelopes
    from mask_counts import integral
    deep_screen, local_screens = weighted(q)
    deep_mass, local_mass = profile_counts(q)
    # Each assignment is charged separately, including multiplicity.
    # On a fixed injection, total terminal mass is bounded by the
    # old checkpoint screen times the assignment price. At each mask
    # threshold we can instead drop the assignment and use the joint
    # terminal/contact tail. No conditional independence is required.
    @cache
    def masked(name,screen):
        return sum((v*perm(q,n)*integral(q,screen/2048**n)
                    for n,v in profiles['shape_counts'][name].items() if n<=q),F())
    # Once the sibling is specified, target suffix bits are still fair
    # conditional on all donor paths. Apply the word-weighted endpoint
    # estimate to the same direct prefix used in the assignment charge.
    last_factor = envelopes(q)[-1]
    post = {i:min(F(1),x*last_factor) for i,x in profile_counts(q,suffix=True).items()}
    if q == 11:
        assert deep_screen <= F(11, 64)*F(11*79*83**2, 2048**4)
    prices = {name: price(c, q) for name, c in profiles["shape_counts"].items()}
    terms = {i: prices["quad"] + 4*prices["late"] for i in range(first_live(q), 8)}
    terms[8] = prices["pair"]
    terms[9] = prices["layer10"]
    for i in range(10, 47):
        terms[i] = prices[f"ordinary{min(48-i, 9)}"]
    deep = 30*M*prices["deep"]
    check = profiles["assignment_mass_ceiling"][q]
    assert sum(terms.values()) == F(check["local"]) and deep == F(check["deep"])
    h, counts = restart(q, profiles)
    # Local gains retain direct and both-direct masks on every earlier
    # slot. A complete block ending just before s exposes indices through s.
    local = F()
    for i, mass in terms.items():
        if i < 9:
            candidate = mass*min(h[18],post[i+1])
        else:
            # A terminal shape of height k last charges a donor at i+k.
            # Each of the n assigned donors pays at or after i+1.
            candidate, raw = F(), F()
            for k in range(1 if i == 9 else 2, min(9, 48-i)+1):
                for n, v in counts[k].items():
                    if n > q or not v:
                        continue
                    base = F(v*perm(q, n), 2048**n)
                    discount = min(c * (1 << (n*max(0, 10+s-i)))
                                   for s, c in prefix_bill.items() if s <= i)
                    candidate += base*discount*min(h[i+k],post[i+1])
                    raw += base
            assert raw == mass
        b = local_mass[i]
        if i<8:
            words = masked('quad',b)+4*masked('late',b)
        else:
            name = 'pair' if i==8 else 'layer10' if i==9 else f'ordinary{min(48-i,9)}'
            words = masked(name,b)
        local += min(mass*local_screens[i], candidate, words)
    deep_cost = M*prices["deep"]*sum(min(h[l+9], deep_screen) for l in range(10, 40))
    deep_cost = min(deep_cost,30*M*masked('deep',deep_mass))
    assert deep_cost <= deep*deep_screen
    return local, deep_cost


def main():
    with redirect_stdout(StringIO()):
        profiles = build()
    from mean_word_rows import windows
    pinned = json.loads((BASE/'audit/mean_pinned.json').read_text())
    assert [v['q'] for v in pinned]==list(caps())
    pinned = {v['q']:F(v['direct_mean_upper']) for v in pinned}
    rows = []
    print(" q    pinned/cap   Lean direct/cap    local/cap     deep/cap   total/cap   status")
    for q, cap in caps().items():
        old, new = (ring_price(q, cap, mode) for mode in (False, True))
        seam_only = ring_price(q,cap,True,False)
        prefix_bill = {k:min(old[k],new[k],seam_only[k]) for k in old}
        # The pinned estimate bounds the underlying direct experiment.
        # The Lean row charges two renewal expressions and their comparison
        # to that estimate would require a separate proof.
        p = pinned[q]
        d = prefix_bill[50]
        l, h = gains(q, profiles, prefix_bill)
        by_words = windows(q,profiles)
        assert l<=by_words[0][0] and h<=by_words[0][1]
        if q==11:
            assert by_words[4][1]<F(36,10**39)
        # For each restriction also keep the unconditional upper.
        # No one-word factor is applied to its complement.
        restricted = [dict(min_words=k,local_upper=str(min(x,l)),deep_upper=str(min(y,h)))
                      for k,(x,y) in enumerate(by_words)]
        pinned_total = p+l+h
        total = d+l+h
        status = "PASS" if total < cap else "OPEN"
        print(f"{q:2}", *(f"{float(x/cap):12.6g}" for x in [p, d, l, h, total]), status, flush=True)
        rows.append(dict(q=q, cap=str(cap), direct_upper=str(d),
                         pinned_total_ratio=str(pinned_total/cap),
                         pinned_upper=str(p), pinned_ratio=str(p/cap), local_upper=str(l),
                         deep_upper=str(h), total_upper=str(total), status=status,
                         direct_ratio=str(d/cap), local_ratio=str(l/cap),
                         deep_ratio=str(h/cap), total_ratio=str(total/cap),
                         seam_age_upper=str(new[50]),seam_only_upper=str(seam_only[50]),
                         restricted=restricted))
    if "--write" in sys.argv:
        (BASE / "audit" / "mean_all30.json").write_text(json.dumps(rows, indent=2)+"\n")
    return 0 if all(r["status"] == "PASS" for r in rows) else 1


if __name__ == "__main__":
    sys.exit(main())

