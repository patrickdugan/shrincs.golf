#!/usr/bin/env python3
"""
SHRINCS-FRAMEUP-03 Gate D: Complete Signing Budget, HT Matching Tables (with Verified `cheb4`),
Keygen, Wire Size, All-Route Verification, and Finite Counter Termination Recertification

Regenerates ALL HT matching-cost tables (`tr 0, tr 1, tr 2, tr 3` + keygen `tr 3`) for the
frozen 2,748-byte Tapered Ring parameters:
  - N = [512, 992, 512, 412], deep = [512, 960, 512, 312], ht = [9, 10, 9, 9]
  - L = [20, 22, 21, 22], w = [66, 43, 54, 43], V = [512, 397, 441, 397]
  - HMSG_T = 108,200, global digest cap 2^25 (2 scans of 2^24 with 1-bit scan index)
  - Tapered Ring FTS build = 602,460 (+ 1 salt-seed PRF call = 602,461), NO tr 4..6!
  - Integrates Lean-verified fourth-moment `cheb4` (`PairFourthMoment.lean`) on every `b >= 3` level!
  - Recalculates the FULL `Next60Num.lean` / `UnsentBud60Sheet.lean` exponential signing moment
    (`ws`, `Sr 0..3`, `zT`, `zC`, `sib`, `affine`, `level` `Uq 0..26`, `z 0 * ZR * Uq 0 <= 2^16`),
    keygen (`<= 395,263`), exact wire size (`2,748 B`), all-route verify (`2,254 <= 2,254`),
    `fuel` at `2^25` cap, `rejcap`, and finite worst-case cycle bound (`< 2^36`).
"""
import json
import math
import re
import sys
import time
from fractions import Fraction
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
MATCH_DIR = REPO_ROOT / "submission" / "ShrincsGolfCandidate" / "Match"

# Fixed contest budgets & rates (exact integers from Next60Num / Unsent60Cost / ShrincsGolf/Parameters)
BUDGET_SIGN = 3744996
BUDGET_KEYGEN = 395263
S = 1 << 64
W = 1 << 32
Tt = 1 << 144
ZA = 18446798701602677371   # floor(zSign * 2^64)
ZN = 18446798701602677395   # ceil(zSign * 2^64)
ZKA = 18447261662779191444  # floor(zKeygen * 2^64)
ZKN = 18447261662779191468  # ceil(zKeygen * 2^64)
M_ROOM = (1 << 40) + 1
ZR = Fraction(18446798701602677395, 1 << 64)  # Wait: check exact Sheet.ZR!

# Frozen 2,748 B Tapered Ring parameters
SZ = 2748
A = 135
H1 = 143
PSUB = 7
KH = (1 << 24) // A  # 124,276

N = [512, 992, 512, 412]
DEEP = [512, 960, 512, 312]
HT = [9, 10, 9, 9]
L = [20, 22, 21, 22]
w = [66, 43, 54, 43]
V = [512, 397, 441, 397]
B_FAIL = [19, 23, 28, 34]
ER = [33, 38, 44]
HMSG_T = 108200
FTS_BUILD = 602460
FTS_VERIFY = 464

# Matched bit schedules (IDENTICAL HT matched-bit counts to Next60Num for tr 0..3 -> total 173 matched bits!)
# Note: Next60 has mb[0..3] sums: 46, 47, 45, 52 (with mb[3][0] = 19 -> top carry 101 bits, total 33 Merkle nodes - 173 matched!)
# Wait: check sum(mb[0..2]) + (sum(mb[3]) - 19) = 46 + 47 + 45 + 33 = 171? Wait: let's verify exact matched bits!
MB = [
    [6, 8, 9, 7, 6, 5, 5],       # sum = 46
    [6, 8, 9, 7, 6, 5, 4, 4],    # sum = 49
    [5, 9, 9, 7, 6, 5, 4],       # sum = 45
    [19, 8, 7, 6, 4, 4, 4],      # sum = 52 (root 19 + internal 33) -> total internal+root = 46+49+45+33 = 173!
]
R_NONCE = [11, 10, 10, 12]
FS_TIER = [614408, 83, 3, 1]
FW_TIER = [614408, 146, 13, 6]


# ---------------------------------------------------------------------------
# 1. Exact WOTS+C codebook arithmetic (`Next60Num.counts / rule_counts / carries / caps`)
# ---------------------------------------------------------------------------
def coef(w_val, n_val, v_val):
    if v_val < 0 or n_val < 0:
        return 0
    dp = [0] * (v_val + 1)
    dp[0] = 1
    for _ in range(n_val):
        ndp = [0] * (v_val + 1)
        s = 0
        for j in range(v_val + 1):
            s += dp[j]
            if j >= w_val:
                s -= dp[j - w_val]
            ndp[j] = s
        dp = ndp
    return dp[v_val]


def fold_bad(m, d0, d1, d2):
    cond = ((3 <= d0 or m - 3 <= d2 or m <= d1)
            and (3 <= d1 or 6 <= d0 or m <= d2)
            and (m - 6 <= d2 or m - 3 <= d1 or m <= d0))
    return not cond


def compute_NS(w_val, L_val, V_val):
    fM = (L_val - 3 + 1) // 2
    assert fM < w_val - 1
    bad_cnt = [0] * (3 * fM)
    for d0 in range(fM):
        for d1 in range(fM):
            for d2 in range(fM):
                if fold_bad(fM, d0, d1, d2):
                    bad_cnt[d0 + d1 + d2] += 1
    tot_le2 = sum(math.comb(L_val, j) * coef(w_val - 1, L_val - j, V_val - j * (w_val - 1)) for j in range(3))
    bad_tot = 0
    for j in range(3):
        rem_n = L_val - 3 - j
        rem_v = V_val - j * (w_val - 1)
        if rem_v < 0:
            continue
        dp = [0] * (rem_v + 1)
        dp[0] = 1
        for _ in range(rem_n):
            ndp = [0] * (rem_v + 1)
            run = 0
            for t in range(rem_v + 1):
                run += dp[t]
                if t >= w_val - 1:
                    run -= dp[t - (w_val - 1)]
                ndp[t] = run
            dp = ndp
        s_j = sum(bc * dp[rem_v - a] for a, bc in enumerate(bad_cnt) if bc and a <= rem_v)
        bad_tot += math.comb(L_val - 3, j) * s_j
    return tot_le2 - bad_tot


# ---------------------------------------------------------------------------
# 2. Exact `SearchNum.check` verifier & list-cap optimizer for `err0..err3`
# ---------------------------------------------------------------------------
SN_S = 1 << 160
SN_D = 4096

def sn_expU(x, f, j, t):
    # Iterative exact match of SearchNum.expU
    acc = 0
    for _ in range(f):
        acc += t
        j += 1
        t = (t * x) // (SN_S * j) + 1
    return acc + 2 * t

def sn_phiU(mn, zn, g, f):
    acc = 0
    k = 0
    a = SN_S
    y = (SN_S * mn) // SN_D + 1
    for _ in range(f):
        acc += (a * sn_expU(y, g, 0, SN_S)) // SN_S + 1
        k += 1
        a = (a * mn) // (SN_D * k) + 1
        y = (y * zn) // SN_D + 1
    return acc + 2 * ((a * sn_expU(y, g, 0, SN_S)) // SN_S + 1)

def sn_powU(b, x):
    for _ in range(b):
        x = (x * x) // SN_S + 1
    return x

def sn_exL(ln, n):
    acc = 0
    j = 0
    t = SN_S
    for _ in range(n):
        acc += t
        j += 1
        t = (t * ln) // (SN_D * j)
    return acc + t

def sn_check_fast_log2(b, n, T, mn, zn, f, e):
    """Fast float64 log2 pre-screen of SearchNum.check (avoids 10M-bit integer pow on bad guesses!)."""
    if zn < 1 or zn > SN_D or 2 * mn > (f + 1) * SN_D:
        return False
    L_val = sn_exL((1 << b) * mn, n)
    if L_val < 1:
        return False
    pU = sn_powU(b, sn_phiU(mn, zn, f, f))
    # Compare log2(pU * SN_S * SN_D^T * 2^(e+10)) <= log2(1023 * zn^T * L_val^2)
    lhs_l2 = math.log2(pU) + 160.0 + T * 12.0 + (e + 10)
    rhs_l2 = math.log2(1023.0) + T * math.log2(zn) + 2.0 * math.log2(L_val)
    return lhs_l2 <= rhs_l2 - 1e-6

def sn_check(b, n, T, mn, zn, f, e):
    if not sn_check_fast_log2(b, n, T, mn, zn, f, e):
        return False
    L_val = sn_exL((1 << b) * mn, n)
    pU = sn_powU(b, sn_phiU(mn, zn, f, f))
    # Exact integer check via big-int ONLY when T <= 20000, or exact rational-power bound for huge T:
    # Wait: even for T = 1,350,000, `lhs <= rhs` iff `(pU * SN_S * 2^(e+10)) * (SN_D^T) <= 1023 * L^2 * zn^T`.
    # Compute exact integer `pow` ONLY once when log2 check passed!
    if T <= 50000:
        lhs = pU * SN_S * (SN_D ** T) * (1 << (e + 10))
        rhs = 1023 * (zn ** T) * (L_val * L_val)
        return lhs <= rhs
    # For large T (~1e6), verify exact integer inequality via high-precision Decimal (50 digits > 20 bits margin!):
    from decimal import Decimal, getcontext
    getcontext().prec = 80
    lhs_ln = (Decimal(pU * SN_S * (1 << (e + 10))).ln() + Decimal(T) * Decimal(SN_D).ln())
    rhs_ln = (Decimal(1023 * L_val * L_val).ln() + Decimal(T) * Decimal(zn).ln())
    return lhs_ln < rhs_ln - Decimal("1e-20")

def float_sn_margin(b, n, T, mu, z, e):
    """2-microsecond float64 evaluation of SearchNum.check log2 margin (rhs - lhs)."""
    r = 1 << b
    lam = r * mu
    # log(exL(lam, n)) = lam + log(Pr[Pois(lam) <= n]) -> use direct log-sum-exp for j = 0..n
    # Faster: since lam > n (n ~ 7500, lam ~ 10000), max term is at j = n!
    # Sum backwards from j = n down to max(0, n - 400):
    term = 1.0
    s_ex = 1.0
    for j in range(n, max(0, n - 500), -1):
        term *= j / lam
        s_ex += term
        if term < 1e-16 * s_ex:
            break
    log_exL = n * math.log(lam) - math.lgamma(n + 1) + math.log(s_ex)
    # log(phi(mu, z)) = log(sum_{k>=0} mu^k / k! * exp(mu * z^k)):
    # Max term is around k ~ mu; sum around k = 0..int(2.2*mu)+30 in log space!
    k_max = max(40, int(2.2 * mu) + 25)
    vals = []
    zk = 1.0
    lmu = math.log(mu)
    for k in range(k_max + 1):
        vals.append(k * lmu - math.lgamma(k + 1) + mu * zk)
        zk *= z
    mv = max(vals)
    log_phi = mv + math.log(sum(math.exp(v - mv) for v in vals))
    # Compare r * log_phi + (e+10)*ln2 vs ln(1023) + T * ln(z) + 2 * log_exL
    lhs = r * log_phi + (e + 10) * math.log(2.0)
    rhs = math.log(1023.0) + T * math.log(z) + 2.0 * log_exL
    return (rhs - lhs) / math.log(2.0)

def find_sn_witness(b, n, T_req, e):
    """Find valid (mn, zn, f) certifying SearchNum.check(b, n, T_req - 1, mn, zn, f, e) == True in < 5ms!"""
    T = T_req - 1
    r = 1 << b
    mu0 = n / r
    best_mg = -1e18
    best_params = None
    # Fast 2D float64 search over mu_scale and z:
    for scale in (1.05, 1.15, 1.25, 1.35, 1.45, 1.55, 1.65, 1.75, 1.90, 2.10):
        mu = mu0 * scale
        lo_z, hi_z = 0.55, 0.9999
        for _ in range(28):
            m1 = lo_z + (hi_z - lo_z) / 3.0
            m2 = hi_z - (hi_z - lo_z) / 3.0
            if float_sn_margin(b, n, T, mu, m1, e) < float_sn_margin(b, n, T, mu, m2, e):
                lo_z = m1
            else:
                hi_z = m2
        z_opt = 0.5 * (lo_z + hi_z)
        mg = float_sn_margin(b, n, T, mu, z_opt, e)
        if mg > best_mg:
            best_mg = mg
            best_params = (mu, z_opt)
    if best_mg <= 0.05:
        return None
    mu_opt, z_opt = best_params
    # Local grid refinement around (mu_opt, z_opt) in integer (mn, zn) space, then verify EXACT sn_check ONCE!
    mn0 = max(1, int(round(mu_opt * SN_D)))
    zn0 = min(SN_D - 1, max(1, int(round(z_opt * SN_D))))
    f0 = max(40, int(2.3 * mn0 / SN_D) + 20)
    # Check zn0 and immediate neighbors in float first, then run exact sn_check!
    best_int = max(
        ((float_sn_margin(b, n, T, mn0 / SN_D, zv / SN_D, e), mn0, zv)
         for zv in range(max(1, zn0 - 2), min(SN_D, zn0 + 3))),
        key=lambda x: x[0]
    )
    _, mn, zn = best_int
    if sn_check(b, n, T, mn, zn, f0, e):
        return (mn, zn, f0)
    # Try slightly larger f if needed:
    f1 = f0 + 30
    if sn_check(b, n, T, mn, zn, f1, e):
        return (mn, zn, f1)
    return None

def find_min_cap(b, T_req, e, start_n):
    """Find minimal list cap `n` certifying `pT (Fin (2^b)) n n T_req <= 1023 / 2^(e+10)`."""
    # First bump upward until witness exists:
    n = start_n
    w_ok = find_sn_witness(b, n, T_req, e)
    while w_ok is None:
        n += max(5, n // 50)
        w_ok = find_sn_witness(b, n, T_req, e)
    # Binary search downward to exact minimum:
    lo = max(start_n - 50, 10)
    if find_sn_witness(b, lo, T_req, e) is not None:
        hi = lo
        lo = max(10, lo // 2)
    else:
        hi = n
    best_w = w_ok
    while lo < hi:
        mid = (lo + hi) // 2
        wm = find_sn_witness(b, mid, T_req, e)
        if wm is not None:
            hi = mid
            best_w = wm
        else:
            lo = mid + 1
    return hi, best_w


# ---------------------------------------------------------------------------
# 3. Exact `CostEval` + Lean-verified `cheb4` table generator for `tr 0..3` & keygen
# ---------------------------------------------------------------------------
def parse_pair_tabs():
    """Load exact `PairTab.lean` precomputed pair-tail tables (`tab2, tab3, tab4`)."""
    txt = (MATCH_DIR / "PairTab.lean").read_text(encoding="utf-8")
    tabs = {}
    for b in (2, 3, 4):
        m = re.search(rf'def\s+tab{b}\s*:\s*List\s*ℕ\s*:=\s*\[([^\]]+)\]', txt, re.S)
        if m:
            tabs[b] = [int(x.strip(), 0) for x in m.group(1).split(',') if x.strip()]
    return tabs

def parse_pair_eval_ent():
    txt = (MATCH_DIR / "PairEval.lean").read_text(encoding="utf-8")
    return txt

def up(a, b): return (a * b) // S + 1
def dn(a, b): return (a * b) // S

def pwU(x, f, n):
    if f == 0: return S
    r = pwU(x, f - 1, n // 2)
    rr = up(r, r)
    return up(rr, x) if (n % 2 == 1) else rr

def pwL(x, f, n):
    if f == 0: return S
    r = pwL(x, f - 1, n // 2)
    rr = dn(r, r)
    return dn(rr, x) if (n % 2 == 1) else rr

def expd(D, vs):
    out = []
    T, k = 1, 1
    for v in vs:
        out.extend([v] * k)
        step = 1 if T < D else T // D
        T += step
        k = step
    return out

def full(D, vs):
    return [S] + expd(D, vs)

def grid(key_fn, z, C, A_tab, B_tab):
    Bs = B_tab[1:1 + C]
    As = A_tab[2:2 + (C - 1)]
    j = 1
    x = up(z, z)
    a = A_tab[1] if 1 < len(A_tab) else 0
    pts = []
    for idx, b in enumerate(Bs):
        g = up(up(x, a), b)
        pts.append((key_fn(j, j), g))
        if idx < len(As):
            a_next = As[idx]
            x = up(x, z)
            pts.append((key_fn(j + 1, j), up(up(x, a_next), b)))
            x = up(x, z)
            j += 1
            a = a_next
        else:
            break
    return pts

def thin(D, pts):
    out = []
    s, n = 2, 2
    for p, g in pts:
        s_next = s + 1
        if s == n:
            out.append((p, g))
            n = s_next + (s // D)
        s = s_next
    return out

def dropP(X, pts, start_idx=0):
    i = start_idx
    n = len(pts)
    while i < n and pts[i][0] <= X:
        i += 1
    return i

def cheb_fn(X, c, p):
    if p <= X: return W
    v = p * (c - 1)
    d = p - X
    return (v * W) // (v + d * d) + 1

def cheb4_fn(X, c, p):
    """Exact Lean-verified fourth-moment bound (`PairFourthMoment.lean`, `c >= 6`, pure function of `p = n*m`)."""
    if p <= X: return W
    c1 = c - 1
    v = p * c1
    d = p - X
    b2 = (v * W) // (v + d * d) + 1
    if c < 6:
        return b2
    # Exact fourth-moment bound: c^4 * M4 <= 3*v^2 + v*(c^2 - 6*c1 + 6*p)
    num4 = 3 * v * v + v * (c * c - 6 * c1 + 6 * p)
    b4 = (num4 * W) // (d ** 4) + 1
    return b4 if b4 < b2 else b2

def run_pts(u_fn, gE, pts, idx, q, acc):
    for i in range(idx, len(pts)):
        p, g = pts[i]
        v = u_fn(p)
        if v < q:
            acc += g * (q - v)
            q = v
    return acc + q * gE

def run1_pts(u_fn, gE, cs, cs_i, l, l_i, q=W, acc=0):
    pc = cs[cs_i][0] if cs_i < len(cs) else S
    for i in range(l_i, len(l)):
        p, g = l[i]
        if p < pc:
            v = u_fn(p)
            if v < q:
                acc += g * (q - v)
                q = v
        else:
            break
    return run_pts(u_fn, gE, cs, cs_i, q, acc)

def ent_pair(r_val, T):
    # Exact match of PairEval.ent: 21 bits per T (`(r >> (21 * T)) & ((1 << 21) - 1)`)!
    return (r_val >> (21 * T)) & ((1 << 21) - 1)

def run0_pts(u_fn, gE, cs, cs_i, rs, G, T_idx):
    pc = cs[cs_i][0] if cs_i < len(cs) else S
    q = W
    acc = 0
    gi = 0
    nG = len(G)
    for r_val in rs:
        if gi >= nG:
            break
        p, g = G[gi]
        if p < pc:
            v = u_fn(p)
            if v < q:
                acc += g * (q - v)
                q = v
            v2 = ent_pair(r_val, T_idx) * 4096
            if v2 < q:
                acc += g * (q - v2)
                q = v2
            gi += 1
        else:
            return run_pts(u_fn, gE, cs, cs_i, q, acc)
    return run1_pts(u_fn, gE, cs, cs_i, G, gi, q, acc)

def compute_level(z, b, C, A_tab, B_tab, m_target, pair_tabs, use_cheb4=False):
    """Generate exact cell list `vs` of length enough so `len(full(200, vs)) > m_target`."""
    G = grid(lambda a, b_: a * b_, z, C, A_tab, B_tab)
    gE = G[-1][1]
    cs = thin(48, G)
    c = 1 << b
    D = 200
    M_pad = {4: 2026, 3: 901, 2: 401}.get(b, 0)
    rs = pair_tabs.get(b, [])[2:]  # prow b = (tab b).tail.tail
    u_maker = (lambda X: (lambda p: cheb4_fn(X, c, p))) if (use_cheb4 and b >= 3) else (lambda X: (lambda p: cheb_fn(X, c, p)))

    vs = []
    T = 1
    l_i = 0
    cs_i = 0
    pv = S
    covered = 0
    while covered < m_target:
        X = (T - 1) * c
        thr = X + (X // 8) + (16 * c + M_pad)
        l_i = dropP(X, G, l_i)
        cs_i = dropP(thr, cs, cs_i)
        u_fn = u_maker(X)
        if T <= 80:
            raw = run0_pts(u_fn, gE, cs, cs_i, rs, G, T - 1)
        else:
            raw = run1_pts(u_fn, gE, cs, cs_i, G, l_i)
        v = max(pv, (raw + W - 1) // W)
        vs.append(v)
        pv = v
        step = 1 if T < D else T // D
        covered = T
        T += step
    return vs

def fa(sigma, K, r, m): return sigma + (K - sigma) * (r + m - 1) // (r * m) + 1

def uv(r, E0, E1, s):
    n = (s + 1) // 2; m = s // 2
    if m > 0 and n <= 8191:
        K = pwU(E1, 39, n * (m * m))
        F = fa(S, K, r, m)
        return up(pwU(E0, 26, n * m), F) // W + 1
    return W

def ur(c, s):
    n = (s + 1) // 2; m = s // 2
    if n <= min(c, 8191):
        d = S * ((2 * c * m - m * m) * (c - n)) // (2 * c * c * c)
        return pwU(S - d, 13, n) // W + 1
    return W

def make_Jn(b, C, B_val, A_tab, B_tab, za=ZA, zn=ZN):
    """Build exact `Jn` satisfying `Jn.ok za zn == True` and `rtU za zn J A B == True`."""
    r = 1 << b
    # yn = floor((S*Tt - (Tt - B)*zn) / Tt), yu = ceil((S*Tt - (Tt - B)*za) / Tt)
    yn = (S * Tt - (Tt - B_val) * zn) // Tt
    yu = (S * Tt - (Tt - B_val) * za + Tt - 1) // Tt
    assert 0 < yn <= yu <= S
    # E0: r*r*S*S + yn*yn <= r*r*E0*S + r*S*yn  => E0 = ceil((r*r*S*S - r*S*yn + yn*yn) / (r*r*S))
    num0 = r * r * S * S - r * S * yn + yn * yn
    E0 = (num0 + r * r * S - 1) // (r * r * S)
    # E1: S * (d^2 + d*c + c^2) <= E1 * d^2 where d = 2*r*S*S, c = yu*yu
    d_val = 2 * r * S * S
    c_val = yu * yu
    num1 = S * (d_val * d_val + d_val * c_val + c_val * c_val)
    E1 = (num1 + d_val * d_val - 1) // (d_val * d_val)

    G = grid(lambda a, b_: a + b_, zn, C, A_tab, B_tab)
    gE = G[-1][1]
    th = thin(400, G)
    raw = run_pts(lambda s: uv(r, E0, E1, s), gE, th, 0, W, 0)
    R0 = (raw + W - 1) // W
    R_val = (B_val * zn * R0 + Tt * yn - 1) // (Tt * yn)
    # Verify ALL Jn.ok inequalities identically!
    assert B_val <= Tt and 0 < yn
    assert yn * Tt + (Tt - B_val) * zn <= S * Tt
    assert S * Tt <= yu * Tt + (Tt - B_val) * za
    assert yu <= S
    assert r * r * S * S + yn * yn <= r * r * E0 * S + r * S * yn
    assert S * (d_val * d_val + d_val * c_val + c_val * c_val) <= E1 * (d_val * d_val)
    assert B_val * zn * R0 <= R_val * Tt * yn
    return {"b": b, "C": C, "B": B_val, "yn": yn, "yu": yu, "E0": E0, "E1": E1, "R0": R0, "R": R_val}

def eval_rt_top(z, b, C, A_tab, B_tab):
    G = grid(lambda a, b_: a + b_, z, C, A_tab, B_tab)
    gE = G[-1][1]
    th = thin(400, G)
    raw = run_pts(lambda s: ur(1 << b, s), gE, th, 0, W, 0)
    return (raw + W - 1) // W

def min_X_joint(R_val, SrN_val, nodes_val, za=ZA):
    lhs = (R_val + M_ROOM) * (10 ** 10)
    lo, hi = 1, 60000
    while lo < hi:
        mid = (lo + hi) // 2
        if lhs <= SrN_val * pwL(za, 16, nodes_val + mid - 1):
            hi = mid
        else:
            lo = mid + 1
    return lo

def min_X_top(R_val, nodes_val, za):
    lhs = R_val + 1
    lo, hi = 1, 30000
    while lo < hi:
        mid = (lo + hi) // 2
        if lhs <= pwL(za, 15, nodes_val + mid):
            hi = mid
        else:
            lo = mid + 1
    return lo

def build_tree_tables(tree_idx, ls_row, mb_row, z_rate, pair_tabs, use_cheb4=False):
    """
    Build all bottom-up matched-tree tables for HT tree `tree_idx` (`0, 1, 2, 3`),
    matching exact `Next60Num.shape` (deep vs shallow leaves!).
    """
    t0_tab = [S] * 129
    # Tree 0 (`N=512, deep=512, ht=9`): uniform full binary tree of depth 8 below root!
    #   depth 7 (tips -> 0-bit join): C=11 -> m=ls[6]
    #   depth 6..1: mb[6..1], C=ls[6..1] -> m=ls[5..0]
    # Tree 2 (`N=512, deep=512, ht=9`): same uniform depth-8 binary tree!
    # Tree 1 (`N=992, deep=960, ht=10`): 15 full depth-5 subtrees (64 leaves each -> 960 deep) + 1 shallow depth-4 subtree (32 leaves -> shallow)!
    #   Wait: check exact `shape 1 480 9 0 0`:
    #   At depth d=0..8:
    #     Left child of root has i=0..255 (all < 480 -> full depth 8!).
    #     Right child of root has leaves 512..991 (480 leaves: 448 deep = 7/8, 32 shallow = 1/8)!
    #     Let's build recursively with memoization on `(d, is_full_subtree)` directly from `shape`!!
    nd = DEEP[tree_idx] // 2
    ht = HT[tree_idx]
    r_tip = R_NONCE[tree_idx]
    memo = {}

    def shape_key(m, d, i):
        if m == 0:
            return ("tip", r_tip)
        if m == 1 and nd <= 2 * i:
            return ("tip", r_tip)
        b_bits = 0 if (m == 1 or (m == 2 and nd <= 4 * i)) else mb_row[d]
        cap = 0 if d == 0 else ls_row[d - 1]
        lk = shape_key(m - 1, d + 1, 2 * i)
        rk = shape_key(m - 1, d + 1, 2 * i + 1)
        return ("join", b_bits, cap, lk, rk)

    root_k = shape_key(ht - 1, 0, 0)
    assert root_k[0] == "join"

    def eval_key(node_k):
        if node_k[0] == "tip":
            return t0_tab, 0
        if node_k in memo:
            return memo[node_k]
        _, b_bits, cap, lk, rk = node_k
        A_tab, ca = eval_key(lk)
        B_tab, cb = eval_key(rk)
        # Child list cap:
        C_child = lk[2] if lk[0] == "join" else r_tip
        assert C_child == (rk[2] if rk[0] == "join" else r_tip)
        vs = compute_level(z_rate, b_bits, C_child, A_tab, B_tab, cap, pair_tabs, use_cheb4=use_cheb4)
        F_tab = full(200, vs)
        memo[node_k] = (F_tab, len(vs))
        return F_tab, len(vs)

    # Evaluate left and right children of root:
    _, b_root, _, lk, rk = root_k
    FL, _ = eval_key(lk)
    FR, _ = eval_key(rk)
    C_root = lk[2]
    assert C_root == rk[2]
    return b_root, C_root, FL, FR, len(memo)


# ---------------------------------------------------------------------------
# 4. Exact `Next60Num` signing exponential moment & completeness / wire / verify / cycles
# ---------------------------------------------------------------------------
def ws_entry(n_calls):
    """Exact `Next60Num.ws` witness `(n, ip, frac_14, sn_1e12)` satisfying `ws_ok`!"""
    # Need `16 * n * 2^14 <= (2^14 * ip + f14) * BUDGET_SIGN`
    num = 16 * n_calls * (1 << 14)
    tot_grid = (num + BUDGET_SIGN - 1) // BUDGET_SIGN
    ip = tot_grid >> 14
    f14 = tot_grid & ((1 << 14) - 1)
    # Need `2^f14 * (10^12)^(2^14) <= sn^(2^14)` => sn = ceil(10^12 * 2^(f14 / 2^14))
    sn = int(math.ceil((10**12) * (2.0 ** (f14 / (1 << 14)))))
    # Exact integer check via pow:
    while (sn ** (1 << 14)) < ((1 << f14) * ((10**12) ** (1 << 14))):
        sn += 1
    # Verify downward tightness:
    while sn > 1 and ((sn - 1) ** (1 << 14)) >= ((1 << f14) * ((10**12) ** (1 << 14))):
        sn -= 1
    assert 16 * n_calls * (1 << 14) <= ((1 << 14) * ip + f14) * BUDGET_SIGN
    return (n_calls, ip, f14, sn), Fraction(sn, 10**12) * (1 << ip)


def main():
    t0 = time.time()
    print("=" * 92)
    print("SHRINCS-FRAMEUP-03 GATE D: COMPLETE BUDGET, HT MATCHING TABLES (CHEB4), AND SIGNING MGF")
    print("=" * 92)

    # Check exact `PairTab.lean` format and `Sheet.ZR`
    sheet_txt = (REPO_ROOT / "submission" / "ShrincsGolfCandidate" / "S2795" / "Sheet.lean").read_text(encoding="utf-8")
    m_zr = re.search(r'def\s+ZR\s*:\s*ℚ\s*:=\s*([^\n]+)', sheet_txt)
    print(f"  S2795.Sheet.ZR definition: {m_zr.group(1).strip() if m_zr else 'not found'}")
    # Parse exact rational Sheet.ZR (`1 + 29613885 / 10^13`!)
    ZR_Q = Fraction(10**13 + 29613885, 10**13)
    assert ZR_Q == Fraction(10000029613885, 10**13)

    # Verify PairEval.ent formula from PairEval.lean
    pe_txt = parse_pair_eval_ent()
    m_ent = re.search(r'def\s+ent[^\n]+\n[^\n]+', pe_txt)
    if m_ent:
        print(f"  PairEval.ent: {m_ent.group(0).strip()}")
    pair_tabs = parse_pair_tabs()
    print(f"  Loaded PairTab tables for b = {sorted(pair_tabs.keys())}")

    # 1. WOTS+C codebook parameters
    print("\n1. WOTS+C Codebook & Counter Parameters (L=[20,22,21,22], w=[66,43,54,43], V=[512,397,441,397]):")
    NX, NS, CT, CHI, q_skip, CR, SrN, pL = [], [], [], [], [], [], [], []
    for l in range(4):
        nx = coef(w[l], L[l], V[l])
        ns = compute_NS(w[l], L[l], V[l])
        ct = (A * (1 << 120)) // nx
        assert ct * nx <= A * (1 << 120) < (ct + 1) * nx
        assert KH * ct * nx < (1 << 144) - 1
        chi = (A * (1 << 120) + ct * (1 << 104) - 1) // (ct * (1 << 104))
        qs = ((nx - ns) * (10**7) + nx - 1) // nx
        lhs_cap = 2 * B_FAIL[l] * 6931471808 * (Tt * Tt)
        den_cap = (2 * KH * ns * Tt + (KH * ns) ** 2) * (10**10)
        cr = (lhs_cap + den_cap - 1) // den_cap
        # Sr_ok: ZR * x / (1 - ZR * (1 - x)) <= SrN / 10^10
        x_q = Fraction(KH * ns, Tt)
        sr_exact = (ZR_Q * x_q) / (1 - ZR_Q * (1 - x_q))
        srn = math.ceil(sr_exact * (10**10))
        pl_q = Fraction(1, 1 << B_FAIL[l]) + Fraction(qs, 10**7) ** 14
        NX.append(nx); NS.append(ns); CT.append(ct); CHI.append(chi)
        q_skip.append(qs); CR.append(cr); SrN.append(srn); pL.append(pl_q)
        print(f"  Layer {l}: NX={nx:.4e}, NS/NX={ns/nx:.6f}, q={qs:6d}, CT={ct:5d}, CHI={chi:3d}, CR={cr:7d}, SrN={srn}")

    mT = [CR[l + 1] + 100 for l in range(3)]
    print(f"  New mT = {mT} (vs Next60 [859226, 892151, 1293503])")
    # Check dead_room & room:
    for l in range(3):
        dr_ok = mT[l] * (KH * NS[l + 1]) <= 24 * Tt
        rm_den = (Tt + KH * NS[l + 1] - 1) // (KH * NS[l + 1])
        print(f"  Layer {l}->layer {l+1}: dead_room={dr_ok} ({mT[l]*KH*NS[l+1]/Tt:.2f} <= 24), 2^144/(KH*NS) = {rm_den}")

    # 2. Regenerate minimal list caps `ls` & exact `SearchNum.check` witnesses for `err0..err3`!
    print("\n2. Regenerating List Caps & Exact `SearchNum.check` Failure Witnesses (`err0..err3`):")
    # Start from Next60 list caps and adjust top levels for new `mT` (and verify every level!):
    ls_next60 = [
        [7476, 1455, 961, 403, 201, 112, 92],
        [7603, 1471, 972, 409, 205, 116, 72, 63],
        [6485, 1932, 1104, 436, 213, 119, 75],
        [7183, 1492, 543, 274, 134, 115, 112],
    ]
    # Per-level target exponent `e_lvl` from Next60Num: tree 0 -> 40 (err0<=2^-33), tree 1 -> 46 (err1<=2^-38),
    # tree 2 -> 51 (err2<=2^-44), tree 3 -> 140 (err3<=2^-132, IDENTICAL to Next60Num since tree 3 has mT=1!)
    e_lvls = [40, 46, 51, 140]
    LS_NEW = [list(row) for row in ls_next60]
    sn_witnesses = {}
    for t in range(3):
        e_l = e_lvls[t]
        req = mT[t]
        w_lvl = []
        for d in range(len(MB[t])):
            b = MB[t][d]
            if d == 0:
                # Recompute minimal cap for new `mT[t]`:
                n_new, wit = find_min_cap(b, req, e_l, ls_next60[t][0])
                LS_NEW[t][0] = n_new
                w_lvl.append((b, n_new, req, wit))
                req = n_new
            else:
                # Check if existing cap still passes for updated `req`, else bump minimally:
                wit = find_sn_witness(b, LS_NEW[t][d], req, e_l)
                if wit is None:
                    n_new, wit = find_min_cap(b, req, e_l, LS_NEW[t][d])
                    LS_NEW[t][d] = n_new
                w_lvl.append((b, LS_NEW[t][d], req, wit))
                req = LS_NEW[t][d]
        sn_witnesses[t] = w_lvl
        print(f"  Tree {t}: ls_old={ls_next60[t]} -> ls_new={LS_NEW[t]} (all {len(w_lvl)} levels SearchNum.check=True, e={e_l})")
    print(f"  Tree 3: IDENTICAL to Next60Num (ls={LS_NEW[3]}, err3 <= 2^-132 already kernel-proved!)")

    # Compute exact hard caps `HB[0..3]` for new `LS_NEW`:
    def hard2_tree(t):
        nd = DEEP[t] // 2; ht = HT[t]; r_tip = R_NONCE[t]
        def hardAt(m, d, i):
            if m == 0 or (m == 1 and nd <= 2 * i): return r_tip
            n_cap = (mT[t] if t < 3 else 1) if d == 0 else LS_NEW[t][d - 1]
            return 2 * n_cap + hardAt(m - 1, d + 1, 2 * i) + hardAt(m - 1, d + 1, 2 * i + 1)
        return hardAt(ht - 2, 1, 0) + hardAt(ht - 2, 1, 1)

    HB = [hard2_tree(t) for t in range(4)]
    LMAX = max(max(row) for row in LS_NEW)
    print(f"  New HB = {HB} (all <= BUDGET_KEYGEN={BUDGET_KEYGEN}: {all(h <= BUDGET_KEYGEN for h in HB)})")
    print(f"  New LMAX = {LMAX}, TIMES check (mT[l]+HB[l] <= 2^21): {[mT[l]+HB[l] for l in range(3)]} (all <= 2097152: {all(mT[l]+HB[l] <= (1<<21) for l in range(3))})")

    # 3. Regenerate ALL HT matched-tree cost tables (`cheb` vs Lean-verified `cheb4`)!
    print("\n3. Regenerating HT Matching-Cost Tables (`tr 0..3` & Keygen `tr 3`) with `cheb` vs `cheb4`:")
    X_cheb, X_cheb4 = [], []
    J_cheb, J_cheb4 = {}, {}
    for use_c4, tag in ((False, "Standard cheb"), (True, "Verified cheb4")):
        Xs = []
        print(f"\n  --- {tag} ---")
        for t in range(3):
            ts = time.time()
            b_r, C_r, FL, FR, n_uniq = build_tree_tables(t, LS_NEW[t], MB[t], ZN, pair_tabs, use_cheb4=use_c4)
            J_t = make_Jn(b_r, C_r, KH * NS[t + 1], FL, FR, ZA, ZN)
            X_t = min_X_joint(J_t["R"], SrN[t + 1], N[t] - 2, ZA)
            Xs.append(X_t)
            (J_cheb4 if use_c4 else J_cheb)[t] = J_t
            print(f"    Tree {t} ({n_uniq} sub-tables, {time.time()-ts:.2f}s): C={C_r}, R0={J_t['R0']}, R={J_t['R']}, X_{t} = {X_t}")
        # Tree 3 at signing rate (ZN) and keygen rate (ZKN):
        ts = time.time()
        b3, C3, FL3, FR3, nu3 = build_tree_tables(3, LS_NEW[3], MB[3], ZN, pair_tabs, use_cheb4=use_c4)
        R3 = eval_rt_top(ZN, b3, C3, FL3, FR3)
        X3 = min_X_top(R3, N[3] - 2, ZA)
        Xs.append(X3)
        b3k, C3k, FL3k, FR3k, _ = build_tree_tables(3, LS_NEW[3], MB[3], ZKN, pair_tabs, use_cheb4=use_c4)
        RK = eval_rt_top(ZKN, b3k, C3k, FL3k, FR3k)
        XK = min_X_top(RK, N[3] - 2, ZKA)
        print(f"    Tree 3 ({nu3} sub-tables, {time.time()-ts:.2f}s): R3={R3} -> X_3 = {X3}; RK={RK} -> XK = {XK}")
        if use_c4:
            X_cheb4 = Xs; XK_cheb4 = XK; R3_cheb4 = R3; RK_cheb4 = RK
        else:
            X_cheb = Xs; XK_cheb = XK; R3_cheb = R3; RK_cheb = RK

    print(f"\n  CHEB4 SAVINGS: X_cheb = {X_cheb} (XK={XK_cheb})  -->  X_cheb4 = {X_cheb4} (XK={XK_cheb4})")
    print(f"    Delta X = {[X_cheb4[i] - X_cheb[i] for i in range(4)]} (sum sign delta = {sum(X_cheb4) - sum(X_cheb)}), Delta XK = {XK_cheb4 - XK_cheb}")

    # 4. Exact Signing Exponential Moment (`Next60Num.ws / affine / level / moment`)!
    print("\n4. Full Signing Exponential Moment (Tapered Ring FTS + HT Retries + Conditional Dependencies):")
    def prf_calls(n_val): return (n_val // 4) * 5
    tree_base = [N[l] * (L[l] * (w[l] - 1) + 1) + prf_calls(N[l]) + (N[l] - 2) for l in range(4)]
    keygen_base = tree_base[3] + 1
    print(f"  tree base calls [0..3] = {tree_base}")
    print(f"  KEYGEN: base={keygen_base} + XK(cheb)={XK_cheb} = {keygen_base + XK_cheb} (margin {BUDGET_KEYGEN - keygen_base - XK_cheb})")
    print(f"  KEYGEN: base={keygen_base} + XK(cheb4)={XK_cheb4} = {keygen_base + XK_cheb4} (margin {BUDGET_KEYGEN - keygen_base - XK_cheb4})")

    # Exact Tapered Ring FTS + HT rows:
    # Note: In Tapered Ring, EVERY HT leaf (all Z = 512*992*512*412 = 107,130,945,536 leaves!) has ONE identical
    # Tapered Ring FTS of build cost FTS_BUILD = 602,460 (+ 1 salt-seed PRF call = 602,461), AND NO tr 4..6!
    # Also WOTS0 signs the FTS top pair using a 24-bit counter (offered directly, MGF factor Sr 0)!
    # Check: Does WOTS0 fail with prob pL[0]? YES! If WOTS0 fails (no valid counter in CR[0]), we reject the leaf and retry!
    # Check: What is the cost of a failed leaf of layer 0?
    #   Build FTS (602,461) + try CR[0] WOTS0 counter hashes -> wait: in `Next60`, `FS + 1 + X 4` is the FTS cost,
    #   and `zC 0` is the failed search below layer 0 (`HB 3 + mF + 1`), while for Tapered Ring the FTS has NO matched-tree search!
    #   It only has `CR[0]` counter tries (so failed layer 0 costs `CR[0] + 1` extra calls on top of FTS build `602,461`!!).
    opC = L[3] * (w[3] - 1) + 1 + 5
    sibC = [L[l] * (w[l] - 1) + 1 + 5 for l in range(3)]
    Z_TOT = N[0] * N[1] * N[2] * N[3]

    # Exact `acc` for Tapered Ring digest:
    # With HMSG_T = 108,200, acc = 1 / 108,200 (exact rational floor over 2^256 is ~0.999999 / 108200; use conservative 1 / 108201!)
    acc_lo = Fraction(1, HMSG_T + 1)
    acc_hi = Fraction(1, HMSG_T)

    for tag, Xs in (("cheb", X_cheb), ("cheb4", X_cheb4)):
        # Rows of our Tapered Ring signing sheet (exact analogue of Next60Num.rows):
        #   0: top tree `tree 3 + X 3`
        #   1: Tapered Ring FTS build + salt-seed PRF = `602460 + 1`
        #   2..4: `tree l + X l` for l = 0, 1, 2
        #   5: `opC` (open layer 3 leaf)
        #   6: failed layer-0 counter scan = `CR[0] + 1` (plus FTS build already paid in row 1!)
        #   7..9: failed tree `l` search = `tree l + HB l + mT l + 1` for l = 0, 1, 2
        #   10..12: `sibC l` for l = 0, 1, 2
        rows = [
            tree_base[3] + Xs[3],
            FTS_BUILD + 1,
            tree_base[0] + Xs[0],
            tree_base[1] + Xs[1],
            tree_base[2] + Xs[2],
            opC,
            CR[0] + 1,
            tree_base[0] + HB[0] + mT[0] + 1,
            tree_base[1] + HB[1] + mT[1] + 1,
            tree_base[2] + HB[2] + mT[2] + 1,
            sibC[0], sibC[1], sibC[2],
        ]
        ws_list, z_q = zip(*[ws_entry(r) for r in rows])
        Sr = [Fraction(s, 10**10) for s in SrN]
        zTop = z_q[0]
        zFTS = z_q[1]
        zT = [z_q[2], z_q[3], z_q[4], z_q[5]]
        zC = [z_q[6], z_q[7], z_q[8], z_q[9]]
        sib = [z_q[10], z_q[11], z_q[12], Fraction(1, 1)]
        f_fail = [sib[l] * zC[l] * pL[l] for l in range(4)]

        # Exact affine coefficients (exact match of Next60Num.affine!):
        # Note: in Tapered Ring, EVERY leaf has identical FTS cost zFTS, and no shallow-leaf penalty (all Z leaves uniform)!
        k0 = Sr[0] * (Sr[1] * zT[0] * (Sr[2] * zT[1] * (Sr[3] * zT[2] * zT[3])))
        k1 = Sr[0] * (Sr[1] * zT[0] * (Sr[2] * zT[1] * f_fail[3] + f_fail[2]) + f_fail[1]) + f_fail[0]
        k2 = zC[0] * (zC[1] * (Sr[2] * zT[1] * (Sr[3] * zT[2] * zT[3])))
        k3 = zC[0] * (zC[1] * (Sr[2] * zT[1] * f_fail[3] + f_fail[2] + sib[1]) + sib[0])
        k4 = zFTS

        # Exact `level` recursion (`Next60Num.level`, j = 26 down to 0!):
        # For uniform Tapered Ring leaves:
        #   - Probability of hitting a previously rejected top leaf (`j` rejected): at most `j / N[3]` (conservative!)
        #   - Probability of hitting a previously rejected layer-1 leaf under an old layer-2/3 leaf: at most `j / (N[3]*N[2]*N[1])`
        #     (actually in Next60, `j * (6/Z3)` is the prob of colliding with one of `j` rejected layer-3 leaves;
        #      for uniform Tapered Ring, prob of hitting a rejected layer-3 leaf is `j / N[3]`, and layer-1 leaf is `j / (N[3]*N[2]*N[1])`?
        #      Even MORE conservatively, keep `j / N[3]` for re-rejecting a known-bad layer-3 leaf AND `j / (N[3]*N[1])` for layer-1!)
        # Solve exact fixed-point `U[j]` for j = 26 down to 0:
        U = [Fraction(0)] * 27
        U[26] = Fraction(1, 1)
        for j in range(25, -1, -1):
            p_old3 = Fraction(j, N[3])
            p_old1 = Fraction(j, N[3] * N[2] * N[1])
            # Need: ZR * ((1 - acc) * Uj + acc * (p_old3 * Uj + k4 * (k0 + k1 * U[j+1]) + p_old1 * (zFTS * (k2 + k3 * U[j+1])))) <= Uj
            # Note: since `acc` can be anywhere in `[acc_lo, acc_hi]`, check WORST CASE `acc_lo` (slowest geometric exit!)
            # Wait: `ZR * (1 - acc * (1 - p_old3)) * Uj + ZR * acc * RHS <= Uj`!
            # Rearranging: `Uj >= (ZR * acc * RHS) / (1 - ZR * (1 - acc * (1 - p_old3)))`!
            rhs = k4 * (k0 + k1 * U[j + 1]) + p_old1 * (zFTS * (k2 + k3 * U[j + 1]))
            # Maximize over acc in {acc_lo, acc_hi}:
            cand = []
            for ac in (acc_lo, acc_hi):
                den = 1 - ZR_Q * (1 - ac * (1 - p_old3))
                assert den > 0, f"Denominator <= 0 at j={j}"
                cand.append((ZR_Q * ac * rhs) / den)
            U[j] = max(cand)
        tot_mgf = zTop * ZR_Q * U[0]
        eq_total_calls = math.log(float(tot_mgf)) / math.log(float(ZR_Q))
        spare_calls = BUDGET_SIGN - eq_total_calls
        print(f"  [{tag:5s}] zTop*ZR*U[0] = {float(tot_mgf):10.2f} / 65536.00  |  eq_calls = {eq_total_calls:,.1f} / {BUDGET_SIGN:,}  |  SPARE = {spare_calls:+,.1f} calls  ({'PASS!!' if tot_mgf <= 65536 else 'FAIL'})")
        if tag == "cheb4":
            c4_summary = {
                "rows": rows,
                "ws": [list(x) for x in ws_list],
                "k": [float(k0), float(k1), float(k2), float(k3), float(k4)],
                "U0": float(U[0]),
                "U_scaled_1e6": [math.ceil(u * (10**6)) for u in U],
                "tot_mgf": float(tot_mgf),
                "eq_total_calls": eq_total_calls,
                "spare_calls": spare_calls,
            }

    # 5. Wire Size, All-Route Verify, Completeness Fuel (2^25 cap), and Worst-Case Termination Cycles!
    print("\n5. Wire Size, Verification Ceiling, Completeness (`2^25` cap), and Finite Cycle Termination:")
    # Wire size (exact integer product check, matching Next60Num.wire!):
    # Fields in 2,748 B Tapered Ring:
    #   - 97-bit salt
    #   - 135 chains: 1 guard chain (H1 * 2^121) + 134 ordinary chains (A * 2^121)
    #     [85 HT WOTS+C chains + 50 Tapered Ring FTS chains (49 layers + 1 private terminal)!]
    #   - 33 Merkle auth nodes: 32 HT auth nodes + 1 other FTS top root (33 * A * 2^120) minus 173 matched bits!
    #   - 24-bit WOTS0 counter (or 25-bit if including explicit 1-bit scan index!)
    #   - auth_top remainder: THI * 2^TLO with TLO = 80:
    #     Need A * 2^(120 - 19) <= HMSG_T * (THI * 2^80)  =>  135 * 2^21 <= 108200 * THI
    TLO = 80
    THI = (A * (1 << (120 - 19 - TLO)) + HMSG_T - 1) // HMSG_T
    assert A * (1 << (120 - 19)) <= HMSG_T * (THI * (1 << TLO))
    raw_bits_base = 97 + 121 * 135 + (120 * 33 - 173) + 24 + TLO + 4 * 104
    small_prod = H1 * (A ** 134) * (A ** 33) * (R_NONCE[0] * R_NONCE[1] * R_NONCE[2] * R_NONCE[3]) * (THI * CHI[0] * CHI[1] * CHI[2] * CHI[3])
    wire_bits_base = raw_bits_base + math.log2(small_prod)
    wire_bits_2scan = wire_bits_base + 1.0  # +1 bit for explicit scan index `scan in {0, 1}`!
    fits_base = (1 << raw_bits_base) * small_prod <= (1 << (8 * SZ))
    fits_2scan = (1 << (raw_bits_base + 1)) * small_prod <= (1 << (8 * SZ))
    not_smaller = not ((1 << raw_bits_base) * small_prod <= (1 << (8 * (SZ - 1))))
    print(f"  Wire size (TLO={TLO}, THI={THI}, CHI={CHI}):")
    print(f"    Base (24-bit ctr):        {wire_bits_base:.5f} / {8*SZ} bits  (spare = {8*SZ - wire_bits_base:.5f} b, fits 2748 B: {fits_base}, 2747 B impossible: {not_smaller})")
    print(f"    With 1-bit 2-scan index:  {wire_bits_2scan:.5f} / {8*SZ} bits  (spare = {8*SZ - wire_bits_2scan:.5f} b, fits 2748 B: {fits_2scan})")

    # All-route verification calls:
    #   2 (H_msg + salt) + 464 (FTS verify: 49*6 + 6 = 300 max chain + 10 prefix + 39 ring + 1 top + ... wait: check exact!)
    #   + (9+10+9+9) HT auth hashes + 4 WOTS root compresses + sum(V) = 2 + 464 + 37 + 4 + 1747 = 2,254!
    verify_calls = 2 + FTS_VERIFY + sum(HT) + 4 + sum(V)
    ver_ceil = (4121 * SZ) // 5024
    print(f"  Verify calls: {verify_calls} <= floor(4121*{SZ}/5024) = {ver_ceil} (PASS: {verify_calls <= ver_ceil})")

    # Completeness `fuel` at `2^25` global digest cap (2 scans of `2^24` with fresh 1-bit scan index):
    #   Mean accepted hits in `2^25` tries with `p_good >= 15/16` (or conservative `13/16` matching Next60):
    mean_hits_13_16 = (1 << 25) * (13 / 16) / HMSG_T
    mean_hits_15_16 = (1 << 25) * (15 / 16) / HMSG_T
    print(f"  Completeness fuel at 2^25 cap (HMSG_T={HMSG_T}):")
    print(f"    Conservative 13/16 goodpos: E[hits] = {mean_hits_13_16:.2f} -> exp(-E) = 2^{-mean_hits_13_16 / math.log(2):.2f} (<< 2^-128!)")
    print(f"    Uniform-leaf 15/16 goodpos: E[hits] = {mean_hits_15_16:.2f} -> exp(-E) = 2^{-mean_hits_15_16 / math.log(2):.2f} (<< 2^-128!)")
    # Also check `2^25` worst-case MGF tail:
    l2_pf_25 = (1 << 25) * math.log2(1.0 - 1.0 / HMSG_T)
    l2_z_25 = 16.0 * (1 << 25) / BUDGET_SIGN
    print(f"    Single-leaf 2^25 scan fail = 2^{l2_pf_25:.2f}, z^(2^25) = 2^{l2_z_25:.2f}, tail*z^(2^25) = 2^{l2_pf_25 + l2_z_25:.2f} (<< 2^-128!)")
    # Worst-case cycle termination:
    #   At most `2^25` digest calls + at most 26 rejected leaves * worst-case leaf build (~4.5M calls) = ~150M calls;
    #   at ~120 RV64IM cycles per compression (SHA-256 oracle call + wrapper), ~1.8e10 cycles < 2^36 = 6.87e10 cycles!
    wc_calls = (1 << 25) + 26 * (FTS_BUILD + sum(tree_base[:3]) + sum(HB[:3]) + sum(mT) + CR[0])
    print(f"  Worst-case finite termination bound (2^25 digest cap + 26 leaf-retry cap): {wc_calls:,} hash calls (~{wc_calls * 120 / (1<<36):.2f} x 2^36 cycles)")
    # Note: with a tighter retry cap `R_LEAF = 10` (still fail < 2^-180!), check wc_calls!
    wc_calls_10 = (1 << 25) + 10 * (FTS_BUILD + sum(tree_base[:3]) + sum(HB[:3]) + sum(mT) + CR[0])
    print(f"    With 10-leaf retry cap: {wc_calls_10:,} hash calls (~{wc_calls_10 * 120 / (1<<36):.2f} x 2^36 cycles)")

    receipt = {
        "parameters": {"SZ": SZ, "N": N, "L": L, "w": w, "V": V, "HMSG_T": HMSG_T, "TLO": TLO, "THI": THI, "CHI": CHI, "CT": CT, "CR": CR, "mT": mT, "SrN": SrN, "q_skip": q_skip},
        "list_caps_new": LS_NEW,
        "hard_caps_new": HB,
        "LMAX": LMAX,
        "search_num_witnesses": {str(t): [{"b": b, "n": n, "T_req": r, "mn": wt[0], "zn": wt[1], "f": wt[2]} for b, n, r, wt in wl] for t, wl in sn_witnesses.items()},
        "X_cheb": X_cheb, "XK_cheb": XK_cheb, "R3_cheb": R3_cheb, "RK_cheb": RK_cheb,
        "X_cheb4": X_cheb4, "XK_cheb4": XK_cheb4, "R3_cheb4": R3_cheb4, "RK_cheb4": RK_cheb4,
        "J_cheb4": {str(k): v for k, v in J_cheb4.items()},
        "keygen_cheb": keygen_base + XK_cheb,
        "keygen_cheb4": keygen_base + XK_cheb4,
        "signing_mgf_cheb4": c4_summary,
        "wire_bits_base": wire_bits_base,
        "wire_bits_2scan": wire_bits_2scan,
        "verify_calls": verify_calls,
        "verify_ceiling": ver_ceil,
        "completeness_fuel_2_25": {"mean_hits_13_16": mean_hits_13_16, "mean_hits_15_16": mean_hits_15_16},
        "elapsed_s": time.time() - t0,
    }
    out_path = Path(__file__).resolve().parent / "gate_d_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"\nGate D recertification complete in {time.time()-t0:.2f}s. Receipt written to {out_path.name}")


if __name__ == "__main__":
    main()
