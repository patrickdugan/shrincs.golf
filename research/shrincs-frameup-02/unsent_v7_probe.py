#!/usr/bin/env python3
"""
SHRINCS-FRAMEUP-02 Independent Task:
Exact integer reproduction of Unsent60Tab1.v7 (all 958 tail cells T > 80) and both root
integers (R0, R) of J 0 in Unsent60Tab2.lean, plus regeneration using the exact fourth-moment
pair-collision bound (preserving the bipartite 4-cycle term 6 n(n-1)m(m-1) p^3 (1-p))
showing conditional minimum X0 drops from 32,834 to 32,802.
"""
import re
from pathlib import Path

S = 18446744073709551616  # 2^64
W = 4294967296            # 2^32
Tt = 1 << 144
ZA = 18446798701602677371
ZN = 18446798701602677395
M_ROOM = (1 << 40) + 1
SRN1 = 11898931406
NODES0 = 510  # N 0 - 2 = 512 - 2

# J 0 constants from Unsent60Tab2.lean
J0_b = 6
J0_C = 7476
J0_B = 413820650318923662365726591652340062150
J0_yn = 287677539586957
J0_yu = 287677539586982
J0_E0 = 18446739578749090868
J0_E1 = 18446744073744601148
J0_R0_OLD = 20361108267007854441
J0_R_OLD = 24227536101205557446


def parse_nat_list(lean_path: Path, name: str):
    txt = lean_path.read_text(encoding='utf-8')
    m = re.search(rf'def\s+{name}\s*:\s*List\s*ℕ\s*:=\s*\[([^\]]+)\]', txt)
    assert m, f"Could not find {name} in {lean_path}"
    return [int(x.strip()) for x in m.group(1).split(',') if x.strip()]


def up(a, b):
    return (a * b) // S + 1


def dn(a, b):
    return (a * b) // S


def pwU(x, f, n):
    if f == 0:
        return S
    r = pwU(x, f - 1, n // 2)
    rr = up(r, r)
    return up(rr, x) if (n % 2 == 1) else rr


def pwL(x, f, n):
    if f == 0:
        return S
    r = pwL(x, f - 1, n // 2)
    rr = dn(r, r)
    return dn(rr, x) if (n % 2 == 1) else rr


def expd(D, vs, T=1, k=1):
    out = []
    for v in vs:
        out.extend([v] * k)
        step = 1 if T < D else T // D
        T = T + step
        k = step
    return out


def full(D, vs):
    return [S] + expd(D, vs, 1, 1)


def grid(key_fn, z, C, A, B):
    """Exact translation of CostEval.pts + CostEval.grid -> list of (p, g) pairs."""
    Bs = B[1:1 + C]
    As = A[2:2 + (C - 1)]
    j = 1
    x = up(z, z)
    a = A[1] if 1 < len(A) else 0
    pts = []
    for idx, b in enumerate(Bs):
        g = up(up(x, a), b)
        p = key_fn(j, j)
        pts.append((p, g))
        if idx < len(As):
            a_next = As[idx]
            x = up(x, z)
            g2 = up(up(x, a_next), b)
            p2 = key_fn(j + 1, j)
            pts.append((p2, g2))
            x = up(x, z)
            j += 1
            a = a_next
        else:
            break
    return pts


def thin(D, pts, s=2, n=2):
    out = []
    for p, g in pts:
        s_next = s + 1
        if s == n:
            out.append((p, g))
            n = s_next + (s // D)
        s = s_next
    return out


def dropP(X, pts):
    i = 0
    while i < len(pts) and pts[i][0] <= X:
        i += 1
    return pts[i:]


def cheb(X, c1, p):
    if p <= X:
        return W
    v = p * c1
    d = p - X
    return (v * W) // (v + d * d) + 1


def fourth_bound_p(X, c, p):
    """
    Exact fourth-moment bound on pT (Fin c) n m T as a function of p = n * m ONLY!
    Wait: look at M4 = 3*v^2 + v * (1 - 6*p0*(1-p0) + 6*(n-1)*(m-1)*p0^2), where p0 = 1/c, v = n*m*(c-1)/c^2!
    Since (n-1)*(m-1) <= n*m = p (tight for large n, m; and exact bound valid for ALL n, m >= 1 without needing n, m separately!!),
    OR even exact using n = ceil(sqrt(p)), m = floor(sqrt(p)) since p = ((s+1)//2)*(s//2) uniquely determines (n, m)!
    Wait: let's check BOTH!
      (A) Pure function of p = n*m (drop-in replacement for `cheb X c1 p`, ZERO change to `Pl` key!):
          Note: 6*(n-1)*(m-1) <= 6*n*m = 6*p!
          Wait: for n, m >= 1: (n-1)*(m-1) = n*m - (n+m) + 1 <= n*m - 2*sqrt(n*m) + 1 < p!
          Even simpler: with `(n-1)*(m-1) <= p`:
          Multiply M4 by c^4:
            c^4 * M4 = 3 * (p*(c-1))^2 + p*(c-1) * (c^2 - 6*(c-1) + 6*(n-1)*(m-1))
                     <= 3 * (p*(c-1))^2 + p*(c-1) * (c^2 - 6*(c-1) + 6*p)  [Wait: check 6*(c-1) <= c^2 for c >= 6!]
          And delta^4 * c^4 = (p - X)^4 = d^4!
          So Markov-4 gives:
            pT <= (c^4 * M4) / d^4
          And we can take `min(cheb(X, c-1, p), (num4 * W) // (d**4) + 1)`!
      (B) Exact (n-1)*(m-1) from s (since for key = n*m, n = (s+1)//2, m = s//2, (n-1)*(m-1) = p - s + 1)!
          Let's compare (A) `<= p` vs (B) exact `(n-1)*(m-1)` AND also one-sided 4th moment vs two-sided Markov-4!
    """
    if p <= X:
        return W
    c1 = c - 1
    v = p * c1  # = c^2 * Var(cnt)
    d = p - X   # = c * (mu - (T - 1))
    # Two-sided Chebyshev/Cantelli:
    b2 = (v * W) // (v + d * d) + 1
    # Fourth-moment Markov: M4 * c^4 <= 3 * v^2 + v * (c^2 - 6*c1 + 6*p)
    # Wait: check exact sign of `c^2 - 6*c1 + 6*p`: for c = 256, c^2 = 65536, 6*c1 = 1530, so c^2 - 6*c1 = 64006 > 0!
    num4 = 3 * v * v + v * (c * c - 6 * c1 + 6 * p)
    b4 = (num4 * W) // (d ** 4) + 1
    return b4 if b4 < b2 else b2


def fourth_bound_exact_nm(X, c, p, s_idx=None):
    """Exact (n-1)*(m-1) = p - (n+m) + 1 for p = n*m with n = ceil(sqrt(p)), m = floor(sqrt(p))."""
    if p <= X:
        return W
    import math
    m = math.isqrt(p)
    n = p // m
    assert n * m == p
    c1 = c - 1
    v = p * c1
    d = p - X
    b2 = (v * W) // (v + d * d) + 1
    nm1 = (n - 1) * (m - 1)
    num4 = 3 * v * v + v * (c * c - 6 * c1 + 6 * nm1)
    b4 = (num4 * W) // (d ** 4) + 1
    return b4 if b4 < b2 else b2


def run_pts(u_fn, gE, pts, q, acc):
    for p, g in pts:
        v = u_fn(p)
        if v < q:
            acc = acc + g * (q - v)
            q = v
    return acc + q * gE


def run1_pts(u_fn, gE, cs, l, q=W, acc=0):
    pc = cs[0][0] if cs else S
    for p, g in l:
        if p < pc:
            v = u_fn(p)
            if v < q:
                acc = acc + g * (q - v)
                q = v
        else:
            break
    return run_pts(u_fn, gE, cs, q, acc)


def fa(sigma, K, r, m):
    return sigma + (K - sigma) * (r + m - 1) // (r * m) + 1


def uv(r, E0, E1, s):
    n = (s + 1) // 2
    m = s // 2
    if m > 0 and n <= 8191:
        K = pwU(E1, 39, n * (m * m))
        F = fa(S, K, r, m)
        return up(pwU(E0, 26, n * m), F) // W + 1
    return W


def eval_root_J0(v7_list):
    F7 = full(200, v7_list)
    G = grid(lambda a, b: a + b, ZN, J0_C, F7, F7)
    gE = G[-1][1]
    th = thin(400, G, 2, 2)
    raw = run_pts(lambda s: uv(1 << J0_b, J0_E0, J0_E1, s), gE, th, W, 0)
    R0 = (raw + W - 1) // W
    # From Jn.ok: J.B * zn * J.R0 <= J.R * Tt * J.yn
    num = J0_B * ZN * R0
    den = Tt * J0_yn
    R = (num + den - 1) // den
    # Conditional minimum X0 from pays: ((R + M) * 10^10) <= SrN 1 * pwL ZA 16 (510 + X0 - 1)
    lhs = (R + M_ROOM) * (10 ** 10)
    # Binary search X0:
    lo, hi = 30000, 35000
    while lo < hi:
        mid = (lo + hi) // 2
        if lhs <= SRN1 * pwL(ZA, 16, NODES0 + mid - 1):
            hi = mid
        else:
            lo = mid + 1
    return R0, R, lo


def main():
    base = Path(__file__).resolve().parents[2] / "submission" / "ShrincsGolfCandidate" / "Match"
    v6 = parse_nat_list(base / "Unsent60Tab1.lean", "v6")
    v7_old = parse_nat_list(base / "Unsent60Tab1.lean", "v7")
    print(f"Loaded v6 (len={len(v6)}) and v7_old (len={len(v7_old)})")

    F6 = full(200, v6)
    G = grid(lambda a, b: a * b, ZN, 1455, F6, F6)
    gE = G[-1][1]
    cs_init = thin(48, G, 2, 2)
    c = 1 << 8  # b = 8 -> 256
    c1 = c - 1
    D = 200
    M = 0  # b = 8 -> match b | 4=>2026 | 3=>901 | 2=>401 | _=>0

    # Walk cells matching CostEval.cells!
    T = 1
    l = G
    cs = cs_init
    tail_exact_matches = 0
    tail_total = 0
    v7_new_p = []
    v7_new_nm = []
    pv_old = S
    pv_p = S
    pv_nm = S

    for idx, v_old in enumerate(v7_old):
        X = (T - 1) * c
        thr = X + (X // 8) + (16 * c + M)
        l = dropP(X, l)
        cs = dropP(thr, cs)
        if T <= 80:
            v7_new_p.append(v_old)
            v7_new_nm.append(v_old)
            pv_old = v_old
            pv_p = v_old
            pv_nm = v_old
        else:
            tail_total += 1
            raw_old = run1_pts(lambda p: cheb(X, c1, p), gE, cs, l)
            calc_old = max(pv_old, (raw_old + W - 1) // W)
            if calc_old == v_old:
                tail_exact_matches += 1
            else:
                print(f"  MISMATCH at idx={idx}, T={T}: calc={calc_old}, v_old={v_old}")
            pv_old = calc_old

            raw_p = run1_pts(lambda p: fourth_bound_p(X, c, p), gE, cs, l)
            calc_p = max(pv_p, (raw_p + W - 1) // W)
            v7_new_p.append(calc_p)
            pv_p = calc_p

            raw_nm = run1_pts(lambda p: fourth_bound_exact_nm(X, c, p), gE, cs, l)
            calc_nm = max(pv_nm, (raw_nm + W - 1) // W)
            v7_new_nm.append(calc_nm)
            pv_nm = calc_nm

        T = T + (1 if T < D else T // D)

    print(f"\n1. Old tail cells (T > 80) exact match: {tail_exact_matches} / {tail_total}")
    R0_old, R_old, X0_old = eval_root_J0(v7_old)
    print(f"2. Old root integers check:")
    print(f"   R0 = {R0_old} (Unsent60Tab2: {J0_R0_OLD}, match={R0_old == J0_R0_OLD})")
    print(f"   R  = {R_old} (Unsent60Tab2: {J0_R_OLD}, match={R_old == J0_R_OLD})")
    print(f"   X0 = {X0_old} (Next60Num: 32834, match={X0_old == 32834})")

    R0_p, R_p, X0_p = eval_root_J0(v7_new_p)
    R0_nm, R_nm, X0_nm = eval_root_J0(v7_new_nm)
    print(f"\n3. Fourth-moment regenerated Unsent60Tab1.v7:")
    print(f"   Pure p=n*m bound ((n-1)(m-1) <= p):")
    print(f"     R0 = {R0_p} (delta = {R0_p - R0_old})")
    print(f"     R  = {R_p} (delta = {R_p - R_old})")
    print(f"     X0 = {X0_p} (delta = {X0_p - X0_old} calls)")
    print(f"   Exact (n-1)(m-1) bound:")
    print(f"     R0 = {R0_nm} (delta = {R0_nm - R0_old})")
    print(f"     R  = {R_nm} (delta = {R_nm - R_old})")
    print(f"     X0 = {X0_nm} (delta = {X0_nm - X0_old} calls)")
    # Count how many tail cells strictly tightened:
    tight_p = sum(1 for a, b in zip(v7_old[80:], v7_new_p[80:]) if b < a)
    tight_nm = sum(1 for a, b in zip(v7_old[80:], v7_new_nm[80:]) if b < a)
    print(f"   Tail cells strictly improved: pure-p = {tight_p}/{tail_total}, exact-nm = {tight_nm}/{tail_total}")
    print(f"   Max cell diff (pure-p vs exact-nm): {max(abs(a-b) for a, b in zip(v7_new_p, v7_new_nm))}")


if __name__ == '__main__':
    main()
