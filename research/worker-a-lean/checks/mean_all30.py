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


def direct(q):
    prefix, ring = (transitions(q, r) for r in (0, 1))
    final = terminal(q)
    v = np.array([comb(q, n)*(S >> q) for n in range(q+1)], dtype=object)
    prefix_bill = {0: F(1)}
    for i in range(10):
        v = block(v, int(i >= 2), i == 9, prefix if i < 2 else ring, final)
        prefix_bill[5*(i+1)] = F(sum(v), S)
    return prefix_bill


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
            # With no extra sibling, use only direct cuts and readers.
            best_direct = restarted_direct(q, min(11, s-l), s == 45)
            cost = best_direct*h[min(49, s+5)]
            # Otherwise use deep_or_short. A deep witness anywhere in
            # the remaining ring is charged once for this block.
            for t in range(s+1, min(s+6, 49)):
                for k in range(1, min(9, 49-t)+1):
                    cost += charge(min(11, t-l), k)*h[t+k-1]
            for t in range(s+1, 40):
                cost += M*charge(min(11, t-l), 10)*h[t+9]
            best = min(best, cost)
        h[l] = F(up(S*best.numerator, best.denominator), S)
    return h, counts


def gains(q, profiles, prefix_bill):
    k = sites(q)
    deep_screen, local_screens = screens(k)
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
            candidate = mass*h[18]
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
                    candidate += base*discount*h[i+k]
                    raw += base
            assert raw == mass
        local += min(mass*local_screens[i], candidate)
    deep_cost = M*prices["deep"]*sum(min(h[l+9], deep_screen) for l in range(10, 40))
    assert deep_cost <= deep*deep_screen
    return local, deep_cost


def main():
    with redirect_stdout(StringIO()):
        profiles = build()
    rows = []
    print(" q    direct/cap    local/cap     deep/cap   total/cap   status")
    for q, cap in caps().items():
        prefix_bill = direct(q)
        d = prefix_bill[50]
        l, h = gains(q, profiles, prefix_bill)
        total = d+l+h
        status = "PASS" if total <= cap else "OPEN"
        print(f"{q:2}", *(f"{float(x/cap):12.6g}" for x in [d, l, h, total]), status, flush=True)
        rows.append(dict(q=q, cap=str(cap), direct_upper=str(d), local_upper=str(l),
                         deep_upper=str(h), total_upper=str(total), status=status))
    if "--write" in sys.argv:
        (BASE / "audit" / "mean_all30.json").write_text(json.dumps(rows, indent=2)+"\n")
    return 0 if all(r["status"] == "PASS" for r in rows) else 1


if __name__ == "__main__":
    sys.exit(main())

