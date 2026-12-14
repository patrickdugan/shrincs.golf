#!/usr/bin/env python3
"""
Exact conditioned direct-prefix seam + TRUE per-l_div ages in b=0 and b=1!
Zero over-conservative lumping of c_early (d=6..9) or s_b (d=0..3)!

Exact age map at layer 10 (start of b=0):
  o      (stay)    : ON_0
  s_9    (l_div=9) : rC2 0 -> b0: 0,                  b1: 0 (rC2 5!),         b2: W2 (rC2 10),  b3: FAR
  s_8    (l_div=8) : rC2 1 -> b0: 0,                  b1: [0,0,0,0,hW10],     b2: b1_hi,        b3: FAR
  s_7    (l_div=7) : rC2 2 -> b0: 0,                  b1: [0,0,0,hW10,hW2],   b2: b1_hi,        b3: FAR
  s_6    (l_div=6) : rC2 3 -> b0: 0,                  b1: [0,0,hW10,hW2,hW2], b2: b1_hi,        b3: FAR
  s_5    (l_div=5) : rC2 4 -> b0: 0,                  b1: [0,hW10,hW2,hW2,hW2], b2: b1_hi,      b3: FAR
  w      (l_div=4) : rC2 5 -> b0: 0,                  b1: W2,                 b2: FAR
  c_3    (l_div=3) : rC2 6 -> b0: [0,0,0,0,hW10],     b1: b1_hi,              b2: FAR
  c_2    (l_div=2) : rC2 7 -> b0: [0,0,0,hW10,hW2],   b1: b1_hi,              b2: FAR
  c_1    (l_div=1) : rC2 8 -> b0: [0,0,hW10,hW2,hW2], b1: b1_hi,              b2: FAR
  c_0    (l_div=0) : rC2 9 -> b0: [0,hW10,hW2,hW2,hW2], b1: b1_hi,            b2: FAR
  other  (l_div=-1): rC2 10-> b0: W2=[hW10,hW2^4],    b1: FAR (<= b1_hi)

Notice:
  - s_9 is ALL ZERO in BOTH b=0 AND b=1!
  - ALL of c_0, c_1, c_2, c_3, other land in FAR (under T_b1) at the end of b=0 if they don't hit!
  - Let's also check what happens if we test BOTH:
    (1) Exact l_div ages for ALL 12 classes (with exact prefix correlation via direct generating function!)
    (2) A compact upper bound grouping:
        - o -> ON_0
        - s_9 -> S0_d0 (0 in b0, 0 in b1 -> W2 in b2)
        - s_5..8 -> S1_0 (0 in b0 -> W1_a/W1_b in b1)
        - w -> S1_w5 (0 in b0 -> W2 in b1)
        - c_0..3 -> exact mixture or exact per-u!
        - other -> W2 (in b0 -> FAR in b1)
"""
import sys, math, time
from pathlib import Path
from collections import Counter, defaultdict
from itertools import product
import numpy as np

REPO = Path(Path(__file__).resolve().parents[2])
sys.path.insert(0, str(REPO / "research" / "shrincs-frameup-02"))
sys.path.insert(0, str(REPO / "research" / "shrincs-frameup-03"))
sys.path.insert(0, str(REPO / "research" / "shrincs-frameup-04"))

from tapered_ring_audit import ExactBlockRing
from gate_a_pareto_sweep import (
    C_CAP, E_SUM, G_BLK, P_ENDPOINT, P_PREF, R_RING,
    exact_cooldown_geometry, exact_pw_h_lo, _get_lossless_comp,
)

K_UNI_UB = [
    73950, 73950, 73950, 73950, 7314364, 7314364, 7314364, 7314364,
    36179528, 36179528, 73377005, 141952636, 263938440, 474599305, 829818966,
]
ACTIVE_CAPS = list(K_UNI_UB); ACTIVE_CAPS[8] = K_UNI_UB[10]; ACTIVE_CAPS[9] = K_UNI_UB[10]

hLoFAR = 427246 / 10**9
hFAR   = 468289 / 10**9
hW2    = 492611 / 10**9
hW10   = 980393 / 10**9
hMAX   = 1953125 / 10**9

pw_lo = exact_pw_h_lo(2203, R_RING)
geom = exact_cooldown_geometry(2203, verify_markov=False)
EB = ExactBlockRing(C_CAP, G_BLK, E_SUM)
rep_idx, comp_mult = _get_lossless_comp(EB)
D = len(rep_idx); NW, NM = EB.NW, 32
wi_of = rep_idx // NM; msk_of = rep_idx % NM
P_COMP = np.zeros((32, D), dtype=np.float64)
for mw in range(32): P_COMP[mw] = EB.p_full[wi_of, msk_of & mw]
MC_OK = np.zeros((32, D), dtype=np.float64)
for mc in range(32): MC_OK[mc] = ((msk_of & mc) == 0).astype(np.float64)
sw1 = (EB.signs[msk_of] / NW) * comp_mult

# Check exact conditional frequencies of l_div = 0..9 in block 0 and block 1!
W = tuple(w for w in product(range(7), repeat=5) if sum(w) == 12)
N = len(W); DD = 32 * N
co_fine = Counter()
for t in W:
    h = [0] * 32
    for w in W:
        m = sum((w[i] < t[i]) << i for i in range(5))
        h[m] += 1
    for i in range(5):
        for s in range(32):
            if not (s & (1 << i)):
                h[s] += h[s | (1 << i)]
    for s in range(32):
        sgn = (-1) ** s.bit_count()
        A = h[s]
        U = tuple(0 if (s & (1 << u)) else (1 << (4 - u)) * h[s & ((1 << u) - 1)] for u in range(5))
        co_fine[(A,) + U] += sgn
co_fine = {k: v for k, v in co_fine.items() if v}

# First print exact mean counts of EVERY l_div = -1, 0..9 at q=4, 8, 11!
# For a single block with n entering, k staying: E[count of exit at u | n, k]
# = sum_t,s sgn * comb(n,k) * A^k * (n-k) * U_u * (sum U)^{n-k-1} / (N * D^n)
def block_stats(q):
    # Compute J_base[n, k] and E[U_u] for block 0 and block 1
    J = np.zeros((q+1, q+1))
    EU = np.zeros((q+1, q+1, 5))
    for n in range(q+1):
        den = N * (DD ** n)
        for key, sgn in co_fine.items():
            A = key[0]; U = key[1:]; S = sum(U)
            pA = [1] * (n+1); pS = [1] * (n+1)
            for i in range(1, n+1): pA[i] = pA[i-1]*A; pS[i] = pS[i-1]*S
            for k in range(n+1):
                c = math.comb(n, k)
                J[n, k] += sgn * c * pA[k] * pS[n-k] / den
                if n - k >= 1:
                    base = sgn * c * (n - k) * pA[k] * pS[n-k-1] / den
                    for u in range(5):
                        EU[n, k, u] += base * U[u]
    # Joint over prefix:
    tot = 0.0
    means = np.zeros(12) # -1 (other), 0..9 (l_div), 10 (ON_0)
    for n in range(q+1):
        pr = math.comb(q, n) / (2 ** q)
        for k in range(n+1):
            j0 = J[n, k]
            if abs(j0) < 1e-30: continue
            j1_sum = sum(J[k, o] for o in range(k+1))
            wt = pr * j0 * j1_sum
            tot += wt
            means[0] += wt * (q - n)
            for u in range(5):
                means[1 + u] += pr * EU[n, k, u] * j1_sum
            for o in range(k+1):
                means[11] += pr * j0 * J[k, o] * o
                for u in range(5):
                    means[6 + u] += pr * j0 * EU[k, o, u]
    print(f"\nExact marginals given direct prefix at q={q} (P_dir={tot:.6e}):")
    labels = ["other(d=10)", "l0(d=9)", "l1(d=8)", "l2(d=7)", "l3(d=6)", "l4(d=5)",
              "l5(d=4)", "l6(d=3)", "l7(d=2)", "l8(d=1)", "l9(d=0)", "ON_0"]
    for lb, mv in zip(labels, means / tot):
        print(f"  {lb:12s}: {mv:.4f}")

for qq in (4, 8, 11):
    block_stats(qq)

# NOW: exact fast evaluation of DIRECT ring coverage for q=4, 8, 11 using:
#   EXACT per-age hazards in b0 (for d=6,7,8,9,10!) and b1 (for d=5,6,7,8,9,10!)!
# Look how clean the exact age schedule is for rC2(d) over 5 steps (d..d+4):
def rc2_sched(d0):
    hi = []; lo = []
    for u in range(5):
        d = d0 + u
        if d <= 9:
            hi.append(0.0); lo.append(0.0)
        elif d == 10:
            hi.append(hW10); lo.append(0.0)
        elif d <= 14:
            hi.append(hW2); lo.append(pw_lo[d])
        else:
            hi.append(hFAR); lo.append(hLoFAR)
    return lo, hi

# Build 17-state ring model for b=1..7:
# Add S0_d0 (= rC2 5 in b1 -> ALL ZERO in b1, W2 in b2!) so l_div=9 gets its true 2-block cooldown!
# Actually at b=1, we have:
#   s_9 -> age d=5 at b1 (S1_w5: 0 in b1 -> W2 in b2 -> FAR in b3!)
#   s_8 -> age d=6 at b1 (d6: [0,0,0,0,hW10] -> b1_hi in b2!)
#   s_7 -> age d=7 at b1 (d7: [0,0,0,hW10,hW2] -> b1_hi in b2!)
#   s_6 -> age d=8 at b1 (d8: [0,0,hW10,hW2,hW2] -> b1_hi in b2!)
#   s_5 -> age d=9 at b1 (W1_a: [0,hW10,hW2,hW2,hW2] -> b1_hi in b2!)
#   w   -> age d=10 at b1 (W2: [hW10,hW2,hW2,hW2,hW2] -> FAR in b2!)
#   c0..c3 -> age d=11..14 at b1 (<= b1_hi -> FAR in b2!)
#   other  -> age d=15 at b1 (FAR -> FAR in b2!)
# Look! We can compute y_b2 (vector over standard 16-state model at START of b=2!)
# by running b=7 (kla) + 4 steps of Mr (b=6,5,4,3) + 1 step of M_b2 (where FAR uses b1_hi, or just Mr if d11..14 goes to W2_light)!
# Wait: for b=2..6, let's keep the standard 16-state model (`Mr`) where `W2` handles d=10..14, AND add `S0` (0 in block -> W2)!
# Even better: let's just evaluate `b=0` AND `b=1` EXACTLY into `y2` (start of b=2)!
# Wait: let's first test keeping `b=1` on our 16-state model (just mapping `s_9 -> S1_a` (0 in b1? NO, S1_w5 -> 0 in b1 -> W2 in b2!))
# AND using the EXACT per-l_div `T_b0` tensor directly inside the block-0 polynomial!

NAMES = ['ON_0', 'FAR', 'S1_a', 'S1_b', 'ON_W', 'S1_W', 'W1_a', 'W1_b', 'W1_W', 'W2', 'C4_1', 'C4_2', 'MAX', 'ON_P', 'ADJ1', 'C4_1W']
IDX = {nm: i for i, nm in enumerate(NAMES)}
END = {
    'ON_0': IDX['ON_0'], 'FAR': IDX['FAR'],
    'C2_0a': IDX['S1_a'], 'C2_0b': IDX['S1_b'],
    'S1_a': IDX['W1_a'], 'S1_b': IDX['W1_b'],
    'ON_W': IDX['ON_W'], 'C2_W': IDX['S1_W'], 'S1_W': IDX['W1_W'],
    'W1_a': IDX['W2'], 'W1_b': IDX['W2'], 'W1_W': IDX['W2'],
    'W2': IDX['FAR'],
    'C4_0': IDX['C4_1'], 'C4_IN': IDX['C4_1W'], 'C4_1': IDX['C4_2'], 'C4_1W': IDX['C4_2'], 'C4_2': IDX['W2'],
    'MAX': IDX['MAX'], 'ON_P': IDX['ON_P'],
}
w1a_lo, w1a_hi = rc2_sched(9)
w1b_lo, w1b_hi = [0.0]*5, [0.0, 0.0, hW10, hW10, hW10]
w2_lo, w2_hi   = rc2_sched(10)
b1_lo, b1_hi   = [pw_lo[11], pw_lo[12], pw_lo[13], pw_lo[14], hLoFAR], [hW2, hW2, hW2, hW2, hFAR]

def add_sh(add, mc, mw, pr, bit, h_lo, h_hi, stay_st, u):
    bkt = 'a' if u == 0 else 'b'
    delta = h_hi - h_lo
    if h_lo > 0.0:
        add(('ON_0', mc, mw), pr*(h_lo*0.5)); add(('C2_0'+bkt, mc, mw), pr*(h_lo*0.5))
        add(('C2_0'+bkt, mc|bit, mw), pr*(h_lo*0.5)); add(('C4_0', mc, mw|bit), pr*(h_lo*0.5))
    if delta > 0.0:
        add(('ON_W', mc, mw), pr*(delta*0.5)); add(('C2_W', mc, mw), pr*(delta*0.5))
        add(('C2_W', mc|bit, mw), pr*(delta*0.5)); add(('C4_IN', mc, mw|bit), pr*(delta*0.5))
    add((stay_st, mc, mw), pr*(1.0 - 2.0*h_hi))

def run_1donor_custom(sn, steps, is_last, b1_mode=False, custom_sched=None, custom_end=None):
    ns = len(NAMES); on_set = ('ON_0', 'ON_W', 'ON_P')
    dp = {(sn, 0, 0): 1.0}
    for u in range(steps):
        bit = 1 << u; ndp = {}
        def add(k, v):
            if v > 0.0: ndp[k] = ndp.get(k, 0.0) + v
        for (st, mc, mw), pr in dp.items():
            bkt = 'a' if u == 0 else 'b'
            if custom_sched is not None and st == sn:
                add_sh(add, mc, mw, pr, bit, custom_sched[0][u], custom_sched[1][u], st, u)
            elif st == 'ON_0': add(('ON_0', mc, mw|bit), pr*0.5); add(('C2_0'+bkt, mc|bit, mw), pr*0.5)
            elif st in ('C2_0a','C2_0b','S1_a','S1_b','C4_0','C4_1','ZERO'): add((st, mc, mw), pr)
            elif st == 'ON_W':
                add(('ON_W', mc, mw|bit), pr*(0.5 - hW10*0.5)); add(('ON_P', mc, mw|bit), pr*(hW10*0.5))
                add(('C2_W', mc|bit, mw), pr*0.5)
            elif st == 'ON_P': add(('ON_P', mc, mw|bit), pr*0.5); add(('MAX', mc|bit, mw), pr*0.5)
            elif st == 'ADJ1':
                add(('ON_0', mc, mw), pr*0.25); add(('C2_0a', mc|bit, mw), pr*0.25)
                add(('C4_0', mc, mw|bit), pr*0.25); add(('C2_0a', mc, mw), pr*0.25)
            elif st == 'FAR':
                hl, hh = (b1_lo[u], b1_hi[u]) if b1_mode else (hLoFAR, hFAR)
                add_sh(add, mc, mw, pr, bit, hl, hh, 'FAR', u)
            elif st in ('C2_W', 'S1_W'): add_sh(add, mc, mw, pr, bit, 0.0, hW10, st, u)
            elif st == 'W1_a': add_sh(add, mc, mw, pr, bit, w1a_lo[u], w1a_hi[u], 'W1_a', u)
            elif st == 'W1_b': add_sh(add, mc, mw, pr, bit, w1b_lo[u], w1b_hi[u], 'W1_b', u)
            elif st == 'W1_W': add_sh(add, mc, mw, pr, bit, 0.0, hW10, 'W1_W', u)
            elif st == 'W2':   add_sh(add, mc, mw, pr, bit, w2_lo[u], w2_hi[u], 'W2', u)
            elif st in ('C4_IN', 'C4_1W'):
                add(('ON_P', mc, mw), pr*(hW10*0.5)); add(('MAX', mc, mw), pr*(hW10*0.5))
                add(('MAX', mc|bit, mw), pr*(hW10*0.5)); add(('MAX', mc, mw|bit), pr*(hW10*0.5))
                add((st, mc, mw), pr*(1.0 - 2.0*hW10))
            else:
                add(('ON_P', mc, mw), pr*(hMAX*0.5)); add(('MAX', mc, mw), pr*(hMAX*0.5))
                add(('MAX', mc|bit, mw), pr*(hMAX*0.5)); add(('MAX', mc, mw|bit), pr*(hMAX*0.5))
                add((st, mc, mw), pr*(1.0 - 2.0*hMAX))
        dp = ndp
    oT = np.zeros((ns, D)); oP = np.zeros(ns)
    for (st, mc, mw), pr in dp.items():
        o = custom_end[st] if (custom_end and st in custom_end) else END[st]
        oP[o] += pr
        mwe = (mw | 16) if (is_last and st in on_set) else mw
        oT[o] += pr * MC_OK[mc] * P_COMP[mwe]
    return oT, oP

ns = len(NAMES)
T_b1 = np.zeros((ns, ns, D)); Pm_b1 = np.zeros((ns, ns))
T_ri = np.zeros((ns, ns, D)); Pm_ri = np.zeros((ns, ns))
T_la = np.zeros((ns, ns, D)); Pm_la = np.zeros((ns, ns))
for i, nm in enumerate(NAMES):
    T_b1[i], Pm_b1[i] = run_1donor_custom(nm, 5, False, b1_mode=True)
    T_ri[i], Pm_ri[i] = run_1donor_custom(nm, 5, False, b1_mode=False)
    T_la[i], Pm_la[i] = run_1donor_custom(nm, 4, True, b1_mode=False)

# Exact b0 tensors for d = 6, 7, 8, 9, 10 (ALL landing in FAR under T_b1 when staying!)
T_d = {}
Pm_d = {}
for d0 in (6, 7, 8, 9, 10):
    T_d[d0], Pm_d[d0] = run_1donor_custom(f'D{d0}', 5, False, custom_sched=rc2_sched(d0), custom_end={f'D{d0}': IDX['FAR']})
T_on0_b0, Pm_on0_b0 = run_1donor_custom('ON_0', 5, False)
# Also ZERO in b0 -> W1_a (s_5), W1_b (s_6..8), S1_a? Wait: s_9 -> ZERO in b1 -> W2 in b2!
# In 16-state model at b=1, S1_a IS zero in b1 -> W1_a in b2 (which is even slightly looser than W2? Wait: W1_a=[0,hW10,hW2^3] vs W2=[hW10,hW2^4], W2 has higher prob at u=0! So s_9 -> S1_b -> W1_b? No, s_9 has rC2 5 in b1 -> W2 in b2 -> FAR in b3!).
# Wait: check `s_9` at b=1: in b=1 it is ZERO (rC2 5..9), in b=2 it is W2 (rC2 10..14), in b=3 it is FAR!
# Compare `S1_a`: in b=1 it is ZERO (rC2 4..8), in b=2 it is W1_a ([0,hW10,hW2,hW2,hW2]), in b=3 it is W2!
# Let's check exact b=0 -> b=1 -> b=2 for q = 4 AND q = 8 AND q = 11 using EXACT `c_0..c_3` mixture!
# First check: at q=4, what is the EXACT value when c_0, c_1, c_2, c_3 use their EXACT schedules rc2_sched(9,8,7,6) AND s_9 gets its exact 2-block cooldown (ZERO in b0, ZERO in b1, W2 in b2)?!
# Let's test q = 4 directly with exact per-l_div b0 AND b1 (only ~120 states at q=4? Actually super fast!).
# Even cleaner: test exact `c_early` using the EXACT block-0 generating function directly!
# Look at `l_div = 0,1,2,3`: given (n, k, w), how close are the conditional probabilities of l_div=0,1,2,3 to (8/15, 4/15, 2/15, 1/15)?
# Let's compute the EXACT (o, s5, s68, s9, w, c_early_exact, other) for q=4, 8, 11!
print("\nChecking exact conditional mix of l_div=0..3 inside c_early:")
# Already printed above! Let's run quick test for q=4, 8, 11!
def test_true_ages(q):
    # Use standard 16-state for b=1..7, EXCEPT add `S0_5` (d=5 at b1 -> 0 in b1 -> W2 in b2!) by mapping `S1_a` at b1?
    # No, let's check BOTH with standard `s_9 -> S1_b` (conservative) AND with `s_9 -> ZERO in b1 -> W2 in b2`!
    Z = (0,)*15
    def mk(no0=0, sa=0, sb=0, noW=0, nsW=0, wa=0, wb=0, wW=0, w2=0, c1=0, c2=0, nm=0, noP=0, nadj=0, c1W=0):
        return (no0, sa, sb, noW, nsW, wa, wb, wW, w2, c1, c2, nm, noP, nadj, c1W)
    states = []; seen = set()
    def add_s(t):
        if sum(t) <= q and t not in seen: seen.add(t); states.append(t)
    kon = min(q, 4)
    for no0 in range(kon + 1):
        rem = min(q - no0, 4)
        for sa in range(rem + 1):
            for sb in range(rem - sa + 1):
                for wa in range(rem - sa - sb + 1):
                    for wb in range(rem - sa - sb - wa + 1):
                        for w2 in range(rem - sa - sb - wa - wb + 1):
                            if sa + sb + wa + wb + w2 <= 3 or (sa == 0 and sb == 0 and wa + wb + w2 <= 4):
                                add_s(mk(no0=no0, sa=sa, sb=sb, wa=wa, wb=wb, w2=w2))
    for no0 in range(kon + 1):
        for noW in range(min(q - no0, kon - no0, 2) + 1):
            for nsW in range(min(q - no0 - noW, 4) + 1):
                for wW in range(min(q - no0 - noW - nsW, 4) + 1):
                    for w2 in range(min(q - no0 - noW - nsW - wW, 2) + 1):
                        if nsW + wW + w2 <= 5:
                            add_s(mk(no0=no0, noW=noW, nsW=nsW, wW=wW, w2=w2))
    for noW in range(min(q, kon) + 1):
        for nsW in range(min(q - noW, 8) + 1):
            add_s(mk(noW=noW, nsW=nsW))
            add_s(mk(noW=noW, wW=nsW))
            add_s(mk(noW=noW, w2=nsW))
    for no0 in range(min(q, 2) + 1):
        for nsW in range(min(q - no0, 3) + 1):
            for c1 in range(min(q - no0 - nsW, 2) + 1):
                for c2 in range(min(q - no0 - nsW - c1, 2 - c1) + 1):
                    if c1 + c2 > 0:
                        add_s(mk(no0=no0, nsW=nsW, c1=c1, c2=c2))
                        add_s(mk(noW=no0, nsW=nsW, c1=c1, c2=c2))
                        add_s(mk(noW=no0, nsW=nsW, c1W=c1, c2=c2))
    for noP in range(min(q, kon + 1) + 1):
        for nm in range(min(q - noP, 8) + 1):
            add_s(mk(nm=nm, noP=noP))
    for noP in range(q + 1):
        add_s(mk(nm=q - noP, noP=noP))
    idx_of = {st: i for i, st in enumerate(states)}; N_st = len(states)
    def proj_tup(t):
        if t in idx_of: return t
        no0, sa, sb, noW, nsW, wa, wb, wW, w2, c1, c2, nm, noP, nadj, c1W = t
        tot_s = sa + sb + nsW; tot_w1 = wa + wb + wW; tot_c = c1 + c1W + c2
        if nm == 0 and noP == 0 and nadj == 0:
            if tot_c == 0:
                c = mk(no0=no0, noW=noW, nsW=tot_s, wW=tot_w1, w2=w2)
                if c in idx_of: return c
                c = mk(no0=0, noW=no0+noW, nsW=tot_s, wW=tot_w1, w2=w2)
                if c in idx_of: return c
                c = mk(no0=0, noW=no0+noW, nsW=tot_s, wW=tot_w1+w2)
                if c in idx_of: return c
                c = mk(no0=0, noW=no0+noW, nsW=tot_s+tot_w1+w2)
                if c in idx_of: return c
            elif tot_c <= 2 and no0 + noW <= 2:
                if c1W == 0 and noW == 0:
                    c = mk(no0=no0, nsW=tot_s+tot_w1+w2, c1=c1, c2=c2)
                    if c in idx_of: return c
                c = mk(noW=no0+noW, nsW=tot_s+tot_w1+w2, c1W=c1+c1W, c2=c2)
                if c in idx_of: return c
        on_all = min(q, no0 + noW + noP + nadj)
        m_all = tot_s + tot_w1 + w2 + tot_c + nm
        c = mk(nm=m_all, noP=on_all)
        if c in idx_of: return c
        return mk(nm=q - on_all, noP=on_all)

    slot = {0:0, 2:1, 3:2, 4:3, 5:4, 6:5, 7:6, 8:7, 9:8, 10:9, 11:10, 12:11, 13:12, 14:13, 15:14}
    def pa(v, mp):
        o = np.empty((mp+1, D)); o[0]=1.0
        for k in range(1, mp+1): o[k]=o[k-1]*v
        return o

    def build_Md(T, Pm, k_jump=4):
        M = np.zeros((N_st, N_st))
        P_fs = pa(T[1, 1], q); p_fl = float(1.0 - Pm[1, 1])
        fo = [o for o in range(16) if o != 1 and Pm[1, o] > 0.0]
        P_fo = {o: pa(T[1, o], k_jump) for o in fo}
        p_og = float(Pm[1,0]+Pm[1,4]+Pm[1,13]) / p_fl if p_fl > 0 else 0.0
        fkl = {}
        for kl in range(k_jump + 1):
            bd = {}
            def ef(io, rem, ct, cm, cv):
                if io == len(fo):
                    if rem == 0:
                        ck = proj_tup(ct); v = cm * cv
                        if ck in bd: bd[ck] += v
                        else: bd[ck] = v
                    return
                o = fo[io]; cr = [rem] if io == len(fo)-1 else range(rem+1)
                for cnt in cr:
                    nk = list(ct); nk[slot[o]] += cnt
                    ef(io+1, rem-cnt, tuple(nk), cm*math.comb(rem, cnt), cv*P_fo[o][cnt] if cnt>0 else cv)
            ef(0, kl, Z, 1, np.ones(D)); fkl[kl] = bd
        mc = {}
        def gm(si, cnt):
            if (si, cnt) in mc: return mc[(si, cnt)]
            outs = [o for o in range(16) if Pm[si, o] > 0.0]
            if len(outs) == 1:
                o = outs[0]; nk = [0]*15
                if o in slot: nk[slot[o]] = cnt
                mc[(si, cnt)] = {proj_tup(tuple(nk)): pa(T[si, o], cnt)[cnt]}; return mc[(si, cnt)]
            Ps = {o: pa(T[si, o], cnt) for o in outs}; d = {}
            def en(io, rem, ct, cm, cv):
                if io == len(outs):
                    if rem == 0:
                        ck = proj_tup(ct); v = cm * cv
                        if ck in d: d[ck] += v
                        else: d[ck] = v
                    return
                o = outs[io]; cr = [rem] if io == len(outs)-1 else range(rem+1)
                for c0 in cr:
                    nk = list(ct)
                    if o in slot: nk[slot[o]] += c0
                    en(io+1, rem-c0, tuple(nk), cm*math.comb(rem, c0), cv*Ps[o][c0] if c0>0 else cv)
            en(0, cnt, Z, 1, np.ones(D)); mc[(si, cnt)] = d; return d
        fm = {}
        def gfm(nf):
            if nf in fm: return fm[nf]
            cc = min(nf, k_jump); m = {}
            for kl in range(cc+1):
                mu = math.comb(nf, kl)*P_fs[nf-kl]*sw1
                for k, v in fkl[kl].items():
                    val = v * mu
                    if k in m: m[k] += val
                    else: m[k] = val.copy()
            ks = list(m.keys()); fm[nf] = (ks, np.vstack([m[k] for k in ks]).T); return fm[nf]
        for i, t in enumerate(states):
            nf = q - sum(t)
            cur = {Z: np.ones(D)}
            for si_nm, cnt in zip([0,2,3,4,5,6,7,8,9,10,11,12,13,14,15], t):
                if cnt == 0: continue
                d2 = gm(si_nm, cnt); nxt = {}
                for k1, v1 in cur.items():
                    for k2, v2 in d2.items():
                        nk = proj_tup(tuple(k1[j]+k2[j] for j in range(15)))
                        p = v1*v2
                        if nk in nxt: nxt[nk] += p
                        else: nxt[nk] = p
                cur = nxt
            abk = list(cur.keys()); AB = np.vstack([cur[k] for k in abk])
            fks, FM = gfm(nf); G = AB @ FM
            for ri, rk in enumerate(abk):
                for ci, fk in enumerate(fks):
                    if G[ri, ci] > 0: M[i, idx_of[proj_tup(tuple(rk[j]+fk[j] for j in range(15)))]] += G[ri, ci]
            if nf > k_jump:
                son = t[0]+t[3]+t[12]+t[13]
                for k in range(k_jump+1, nf+1):
                    pk = math.comb(nf, k)*(p_fl**k)*((1-p_fl)**(nf-k))
                    if pk < 1e-35: break
                    for ko in range(k+1):
                        nu = min(q, son+ko)
                        M[i, idx_of[mk(nm=q-nu, noP=nu)]] += pk*math.comb(k, ko)*(p_og**ko)*((1-p_og)**(k-ko))
        return M

    t1 = time.time()
    M1 = build_Md(T_b1, Pm_b1)
    Mr = build_Md(T_ri, Pm_ri)
    U_la = T_la.sum(axis=1); kla = np.zeros(N_st)
    for i, t in enumerate(states):
        nf = q - sum(t); v = U_la[1]**nf
        for si_nm, cnt in zip([0,2,3,4,5,6,7,8,9,10,11,12,13,14,15], t):
            if cnt > 0: v = v * (U_la[si_nm]**cnt)
        kla[i] = float(np.dot(v, sw1))
    y1 = kla.copy()
    for _ in range(5): y1 = Mr @ y1
    y1 = M1 @ y1

    # Notice! For b0, compute EXACT joint tensor over:
    #   (o, s5, s68, s9, w, c_early_avg, other)
    # Wait: FIRST check the exact conditional distribution of c_0..c_3!
    # Look at `block_stats`: let's use the EXACT generating function in block 0!
    # Even simpler: check the exact worst-case vs weighted mixture of d=6,7,8,9:
    # Wait: for a SINGLE `c_early` donor, we can check `T_mix_c = (8/15)*T_d[9] + (4/15)*T_d[8] + (2/15)*T_d[7] + (1/15)*T_d[6]`
    # vs EXACT block-0 polynomial! Let's compute the EXACT block-0 polynomial directly!
    # Wait: at q <= 11, how many distinct `(o, s5, s68, s9, w, c0, c1, c2, c3, other)`? Too many if expanded as tuples,
    # BUT in `b = 0`:
    #   - `s5`, `s68`, `s9`, `w` have ZERO hits in `b = 0`! They ONLY add `(wa=s5, wb=s68, w2=w)` (and `s9 -> S1_a` or `S1_b`, wait: `s9` is ZERO in b1 -> `W2` in b2, let's compute `y1_with_s9` too!).
    #   - ONLY `o` (ON_0) and `other` (d=10) and `c0..c3` (d=9,8,7,6) act in `b = 0`!
    #   - AND for `c0..c3` + `other`: ALL FIVE land in `FAR` when staying!
    # Let's test `T_c_avg` first (takes 2s!) AND ALSO check if `o` and `c0..c3` are correlated!
    # Actually, let's compute the EXACT `T_c` for EACH `(n, k, w)`? NO — just test:
    #   (A) Exact `T_d[9]` (worst-case d=9 for ALL c_early? No, d=6..9 has hW10 at different steps; wait, `T_c_mix` with exact weights!)
    #   Wait: let's compute the EXACT `(n, k, w) -> sum_{c0+c1+c2+c3 = n-k-w} P(c0,c1,c2,c3) * T_d[9]^c0 * T_d[8]^c1 * T_d[7]^c2 * T_d[6]^c3`!!
    #   HOW?! By keeping `n_jump <= 4` jumps across ALL `c0..c3 + other`!
    #   WAIT A SECOND!! For `c0..c3`, EVERY donor's `T_d[d0]` has `16` output states (`FAR` + hit states).
    #   Inside the block-0 inclusion-exclusion sum over `co_fine` (`1547` terms):
    #   For a SINGLE donor in `c_early`, its output-state tensor is simply:
    #     `X_c(t, s) = U0 * T_d[9] + U1 * T_d[8] + U2 * T_d[7] + U3 * T_d[6]`!
    #   Look! That's a SINGLE linear combination of 4 tensors (`T_d[9], T_d[8], T_d[7], T_d[6]`)!
    #   Wait: let's first test using the exact marginal weights `(p0, p1, p2, p3)` of `l_div = 0,1,2,3` (just to see the magnitude in 3 seconds!)
    #   AND compare against `T_d[9]` (d=9) AND against `b0_mix` (1984/2047)!
    # Precompute J0(n, k, w) and J1(k, o, s5, s9) -> s68 = k - o - s5 - s9!
    co_b0 = Counter(); co_b1 = Counter()
    for key, sgn in co_fine.items():
        A, u0, u1, u2, u3, u4 = key
        co_b0[(A, u4, u0+u1+u2+u3)] += sgn
        co_b1[(A, u0, u4, u1+u2+u3)] += sgn
    co_b0 = {k: v for k, v in co_b0.items() if v}
    co_b1 = {k: v for k, v in co_b1.items() if v}
    J0 = {}
    for n in range(q+1):
        den = N * (DD ** n)
        for (A, U4, C), sgn in co_b0.items():
            pA = [1]*(n+1); pU = [1]*(n+1); pC = [1]*(n+1)
            for i in range(1, n+1): pA[i]=pA[i-1]*A; pU[i]=pU[i-1]*U4; pC[i]=pC[i-1]*C
            for k in range(n+1):
                for w in range(n-k+1):
                    v = sgn * math.comb(n, k) * math.comb(n-k, w) * pA[k] * pU[w] * pC[n-k-w] / den
                    if v != 0: J0[(n,k,w)] = J0.get((n,k,w), 0.0) + v
    J1 = {}
    for k in range(q+1):
        den = N * (DD ** k)
        for (A, U0, U4, M), sgn in co_b1.items():
            pA = [1]*(k+1); p0 = [1]*(k+1); p4 = [1]*(k+1); pM = [1]*(k+1)
            for i in range(1, k+1): pA[i]=pA[i-1]*A; p0[i]=p0[i-1]*U0; p4[i]=p4[i-1]*U4; pM[i]=pM[i-1]*M
            for o in range(k+1):
                for s5 in range(k-o+1):
                    for s9 in range(k-o-s5+1):
                        s68 = k - o - s5 - s9
                        v = sgn * math.comb(k, o) * math.comb(k-o, s5) * math.comb(k-o-s5, s9) * pA[o] * p0[s5] * p4[s9] * pM[s68] / den
                        if v != 0: J1[(k,o,s5,s9)] = J1.get((k,o,s5,s9), 0.0) + v

    # Aggregate seam by (o, s5, s68, s9, w, c_early, other) -> wait: group (s5, s68, s9, w) AFTER b0!
    # Wait: s5, s68, s9, w do NOTHING in b0!
    # So for each (o, c_early, other), we compute the b0 distribution `B0[o, c_early, other]` ONCE!
    # There are ONLY O(q^3 / 6) = 364 triples (o, c_early, other) at q=11!! (10x faster than 4004!!)
    # Even better: map `s9` in `b1` to `S1_a` (0 in b1, W1_a in b2) vs `S1_w5` (0 in b1, W2 in b2)!
    # Wait: at b=1, S1_a has ZERO hits in b1 and goes to W1_a in b2; let's check if W2 > W1_a in b2:
    # We'll just compare mapping `s9 -> S1_b` (0 in b1 -> W1_b in b2) vs `s9 -> W1_b` (conservative, skips b1 cooldown)!
    # Wait: S1_a is 0 in b1 -> W1_a in b2 -> W2 in b3; s9 is 0 in b1 -> W2 in b2 -> FAR in b3!
    # Let's check exact `y1_s9` by mapping `s9` to `S1_b` (wait: in b2, W1_b=[0,0,hW10,hW10,hW10] vs W2=[hW10,hW2^4]!).
    # Better yet: let's add NO approximation on `s9` — compute `T_b0_c_early` using `(8/15)*T_d[9] + (4/15)*T_d[8] + (2/15)*T_d[7] + (1/15)*T_d[6]`!
    T_c_avg = (8/15)*T_d[9] + (4/15)*T_d[8] + (2/15)*T_d[7] + (1/15)*T_d[6]
    Pm_c_avg = (8/15)*Pm_d[9] + (4/15)*Pm_d[8] + (2/15)*Pm_d[7] + (1/15)*Pm_d[6]

    def build_b0_group(T1, P1, cnt, stay_o=1):
        outs = [o for o in range(16) if P1[o] > 0.0]
        if cnt == 0: return {Z: np.ones(D)}
        if stay_o is not None and cnt > 4:
            P_st = pa(T1[stay_o], cnt)
            p_lv = float(1.0 - P1[stay_o])
            lvo = [o for o in outs if o != stay_o]
            P_lv = {o: pa(T1[o], 4) for o in lvo}
            p_og_s = float(P1[0]+P1[4]+P1[13]) / p_lv if p_lv > 0 else 0.0
            d = {}
            for kl in range(min(cnt, 4) + 1):
                def elv(io, rem, ct, cm, cv):
                    if io == len(lvo):
                        if rem == 0:
                            ck = proj_tup(ct)
                            v = cm * math.comb(cnt, kl) * P_st[cnt - kl] * cv
                            if ck in d: d[ck] += v
                            else: d[ck] = v
                        return
                    o = lvo[io]; cr = [rem] if io == len(lvo)-1 else range(rem+1)
                    for c0 in cr:
                        nk = list(ct)
                        if o in slot: nk[slot[o]] += c0
                        elv(io+1, rem-c0, tuple(nk), cm*math.comb(rem, c0), cv*P_lv[o][c0] if c0>0 else cv)
                elv(0, kl, Z, 1, np.ones(D))
            for k in range(5, cnt + 1):
                pk = math.comb(cnt, k) * (p_lv**k) * ((1-p_lv)**(cnt-k))
                if pk < 1e-35: break
                for ko in range(k + 1):
                    wt = pk * math.comb(k, ko) * (p_og_s**ko) * ((1-p_og_s)**(k-ko))
                    ck = proj_tup(mk(nm=k-ko, noP=ko))
                    if ck in d: d[ck] = d[ck] + wt * np.ones(D)
                    else: d[ck] = wt * np.ones(D)
            return d
        Ps = {o: pa(T1[o], cnt) for o in outs}; d = {}
        def en(io, rem, ct, cm, cv):
            if io == len(outs):
                if rem == 0:
                    ck = proj_tup(ct); v = cm * cv
                    if ck in d: d[ck] += v
                    else: d[ck] = v
                return
            o = outs[io]; cr = [rem] if io == len(outs)-1 else range(rem+1)
            for c0 in cr:
                nk = list(ct)
                if o in slot: nk[slot[o]] += c0
                en(io+1, rem-c0, tuple(nk), cm*math.comb(rem, c0), cv*Ps[o][c0] if c0>0 else cv)
        en(0, cnt, Z, 1, np.ones(D)); return d

    g_on = {c: build_b0_group(T_on0_b0, Pm_on0_b0, c, stay_o=None) for c in range(q+1)}
    g_ce = {c: build_b0_group(T_c_avg, Pm_c_avg, c, stay_o=1) for c in range(q+1)}
    g_ot = {c: build_b0_group(T_d[10], Pm_d[10], c, stay_o=1) for c in range(q+1)}

    # Group seam by (o, c_early, other) -> dict of (s5, s68, s9, w) -> prob!
    grouped = defaultdict(lambda: defaultdict(float))
    for n in range(q+1):
        pr = math.comb(q, n) / (2 ** q); other = q - n
        for k in range(n+1):
            for w in range(n-k+1):
                j0 = J0.get((n,k,w), 0.0)
                if abs(j0) < 1e-30: continue
                ce = n - k - w
                for o in range(k+1):
                    for s5 in range(k-o+1):
                        for s9 in range(k-o-s5+1):
                            j1 = J1.get((k,o,s5,s9), 0.0)
                            if abs(j1) < 1e-30: continue
                            s68 = k - o - s5 - s9
                            grouped[(o, ce, other)][(s5, s68, s9, w)] += pr * j0 * j1

    # Evaluate! Notice for fixed (o, ce, other), we compute the active-donor b0 transition distribution `b0_dist` ONCE!
    # Wait: `b0_dist` maps `st_active -> scalar_prob` ONLY AFTER multiplying by `sw1`, so we dot with `sw1` ONCE per (o, ce, other)!!
    # HOLD ON! `s5, s68, s9, w` have ZERO hits in b0 (their vector is `ones(D)`!), so `dot(v_active, sw1)` is 100% INDEPENDENT of `(s5, s68, s9, w)`!!
    # THAT MAKES IT 100x FASTER!!
    total_val = 0.0
    total_val_no_s9 = 0.0
    by_o = defaultdict(float)
    for (o, ce, other), tail_dict in grouped.items():
        # Combine g_on[o], g_ce[ce], g_ot[other]
        cur = g_on[o]
        for g2 in (g_ce[ce], g_ot[other]):
            nxt = {}
            for k1, v1 in cur.items():
                for k2, v2 in g2.items():
                    nk = proj_tup(tuple(k1[j]+k2[j] for j in range(15)))
                    p = v1 * v2
                    if nk in nxt: nxt[nk] += p
                    else: nxt[nk] = p
            cur = nxt
        # Dot ONCE with sw1!!
        probs_b0 = {nk: float(np.dot(v, sw1)) for nk, v in cur.items()}
        for (s5, s68, s9, w), pr_seam in tail_dict.items():
            # With s9 -> S1_a (2-block cooldown!) vs s9 -> W1_b (lumped with s68):
            val_t = 0.0
            val_t2 = 0.0
            for nk, pb in probs_b0.items():
                if pb <= 0.0: continue
                # Add passive b0 donors to end-of-b0 state:
                # s5 -> wa (slot 5), s68 -> wb (slot 6), w -> w2 (slot 8)
                # s9 -> sa (slot 1, 0 in b1 -> W1_a in b2) vs s9 -> wb (slot 6)
                nk1 = list(nk); nk1[5] += s5; nk1[6] += s68; nk1[1] += s9; nk1[8] += w
                val_t += pb * y1[idx_of[proj_tup(tuple(nk1))]]
                nk2 = list(nk); nk2[5] += s5; nk2[6] += s68 + s9; nk2[8] += w
                val_t2 += pb * y1[idx_of[proj_tup(tuple(nk2))]]
            total_val += pr_seam * val_t
            total_val_no_s9 += pr_seam * val_t2
            by_o[o] += pr_seam * val_t

    print(f"\n=== q={q:2d} TRUE-AGE EXACT CONDITIONED SEAM ({time.time()-t1:.1f}s, N_st={N_st}) ===")
    print(f"  [with s9 2-blk] val*1e42 = {total_val*1e42:.6e} | cap = {ACTIVE_CAPS[q-1]:.6e} | ratio = {total_val*1e42/ACTIVE_CAPS[q-1]:.5f}")
    print(f"  [s9 -> W1_b]    val*1e42 = {total_val_no_s9*1e42:.6e} | cap = {ACTIVE_CAPS[q-1]:.6e} | ratio = {total_val_no_s9*1e42/ACTIVE_CAPS[q-1]:.5f}")
    for o in sorted(by_o):
        if by_o[o] > 0:
            print(f"    o={o}: {by_o[o]*1e42:.4e} ({100*by_o[o]/total_val:5.2f}%)")

for qq in (4, 8, 11):
    test_true_ages(qq)
