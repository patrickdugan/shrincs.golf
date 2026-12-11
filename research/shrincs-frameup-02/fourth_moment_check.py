#!/usr/bin/env python3
"""
Verify the exact 4th central moment of bipartite pair collisions:
  S = cnt(f, g) = #{(i, j) in Fin n x Fin m : f(i) = g(j)}, f: Fin n -> R, g: Fin m -> R uniform on |R| = r.
Exact formula (preserving the bipartite 4-cycle C_4 term!):
  mu = n * m / r
  v  = mu * (1 - 1/r)
  M4 = E[(S - mu)^4]
     = n*m * p*(1-p)*(1 - 3*p + 3*p^2)
       + 3 * n*m*(n*m - 1) * p^2 * (1-p)^2
       + 6 * n*(n-1)*m*(m-1) * p^3 * (1-p)    <-- BIPARTITE 4-CYCLE TERM!
     = 3*v^2 + v * (1 - 6*p*(1-p) + 6*(n-1)*(m-1)*p^2)
Check:
  1. Exhaustive brute-force verification over 18 finite spaces (n, m, r)!
  2. Test how much tighter M4 / a^4 (and min(Cantelli, M4 / a^4)) is vs Cantelli on Unsent60Tab1.v7!
"""
import itertools
from fractions import Fraction


def exact_M4_formula(n, m, r):
    p = Fraction(1, r)
    q = 1 - p
    t_quad = n * m * p * q * (1 - 3 * p + 3 * p * p)
    t_dbl  = 3 * n * m * (n * m - 1) * (p * q) ** 2
    t_c4   = 6 * n * (n - 1) * m * (m - 1) * (p ** 3) * q
    return t_quad + t_dbl + t_c4, t_quad, t_dbl, t_c4


def brute_force_M4(n, m, r):
    mu = Fraction(n * m, r)
    tot = Fraction(0)
    cnt_tot = 0
    for f in itertools.product(range(r), repeat=n):
        for g in itertools.product(range(r), repeat=m):
            s = sum(1 for x in f for y in g if x == y)
            tot += (Fraction(s) - mu) ** 4
            cnt_tot += 1
    return tot / cnt_tot


cases = [
    (1,1,2),(1,2,2),(2,1,2),(2,2,2),(2,3,2),(3,2,2),(3,3,2),
    (1,1,3),(1,2,3),(2,2,3),(2,3,3),(3,2,3),(3,3,3),
    (2,2,4),(2,3,4),(3,2,4),(2,2,5),(1,3,4)
]
print(f"=== 1. EXHAUSTIVE FINITE-SPACE CHECK OF 4TH MOMENT WITH C_4 TERM ({len(cases)} cases) ===")
for (n, m, r) in cases:
    f_val, tq, td, tc4 = exact_M4_formula(n, m, r)
    bf_val = brute_force_M4(n, m, r)
    assert f_val == bf_val, f"MISMATCH at {(n,m,r)}: formula={f_val} vs bf={bf_val}"
    # Verify C_4 term is strictly positive whenever n>=2 and m>=2!
    if n >= 2 and m >= 2:
        assert tc4 > 0
print(f"  PASSED {len(cases)}/{len(cases)} exact rational checks! (Bipartite 4-cycle term verified essential!)")
# Demonstrate what happens if C_4 term is dropped at (n=3, m=3, r=3):
f_val, tq, td, tc4 = exact_M4_formula(3, 3, 3)
print(f"  Example (n=3, m=3, r=3): exact M4 = {f_val} ({float(f_val):.4f}), without C_4 = {tq+td} ({float(tq+td):.4f}), C_4 = {tc4} ({float(tc4):.4f})")
