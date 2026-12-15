"""Exact-arithmetic screen for MeanJoint.rowPrice_le_profileBound.

This prices an upper envelope, not the exact underlying row. OPEN means
the envelope is inconclusive. See MEAN_ALL30.md for the relaxations.
Run with Python 3.10+ and NumPy. No floating point enters a decision.
"""
import ast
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
    # Remove the exact one-reader Fna overcharge on an isolated subevent.
    # The unchanged reader is the only emitter for the entire block.
    refund = SOLO * F((1024-3*r)**(q-1), 2*1024**(q-1))**(4 if last else 5)
    out = up(a[0, 12], R)
    out[1] -= int(v[1]*refund)
    assert (out >= 0).all()
    return (out + up(a[1, 12]*perm(q, 2), R*512**2)
            + up(b[2]*perm(q, 4), 512**4))


def direct(q):
    prefix, ring = (transitions(q, r) for r in (0, 1))
    final = terminal(q)
    v = np.array([comb(q, n)*(S >> q) for n in range(q+1)], dtype=object)
    for i in range(10):
        v = block(v, int(i >= 2), i == 9, prefix if i < 2 else ring, final)
    return F(sum(v), S)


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


def gains(q, profiles):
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
    local = sum(mass*local_screens[i] for i, mass in terms.items())
    return local, deep*deep_screen


def main():
    with redirect_stdout(StringIO()):
        profiles = build()
    rows = []
    print(" q    direct/cap    local/cap     deep/cap   total/cap   status")
    for q, cap in caps().items():
        d = direct(q)
        l, h = gains(q, profiles)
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

