import math, time
from itertools import product, permutations
from fractions import Fraction

t0 = time.time()
W = tuple(w for w in product(range(7), repeat=5) if sum(w) == 12)
NW = len(W)

# 1. Exact ltBoundDP on sorted 5-tuples b0 <= b1 <= b2 <= b3 <= b4 in 1..7 (462 entries!)
# wordProdDP step:
def lt_bound_dp(b):
    dp = [0] * 13
    dp[0] = 1
    for bi in b:
        ndp = [0] * 13
        for s in range(13):
            v = dp[s]
            if v:
                for a in range(min(bi, 7)):
                    if s + a <= 12:
                        ndp[s + a] += v
        dp = ndp
    return dp[12]

lt_tab = {}
for b0 in range(1, 8):
    for b1 in range(b0, 8):
        for b2 in range(b1, 8):
            for b3 in range(b2, 8):
                for b4 in range(b3, 8):
                    lt_tab[(b0, b1, b2, b3, b4)] = lt_bound_dp((b0, b1, b2, b3, b4))
print(f"lt_tab entries={len(lt_tab)}, nonzero={sum(1 for v in lt_tab.values() if v > 0)}")

def lt_lookup(t, mask):
    bs = [t[u] if ((mask >> u) & 1) else 7 for u in range(5)]
    if 0 in bs: return 0
    bs.sort()
    return lt_tab[tuple(bs)]

# 2. Canonical S3 orbits for 7-tuple (c1..c7) with sum <= 5 (190 orbits including r=0!)
def canon_e3(cnt7):
    best = None
    for perm in permutations((0, 1, 2)):
        arr = [0] * 7
        for p in range(1, 8):
            np_ = (((p >> perm[0]) & 1) | (((p >> perm[1]) & 1) << 1) | (((p >> perm[2]) & 1) << 2))
            arr[np_ - 1] = cnt7[p - 1]
        t = tuple(arr)
        if best is None or t < best:
            best = t
    return best

orbits = set()
def gen_cnt7(idx, rem, cur):
    if idx == 6:
        orbits.add(canon_e3(tuple(cur + [rem])))
        return
    for v in range(rem + 1):
        gen_cnt7(idx + 1, rem - v, cur + [v])
for r in range(6):
    gen_cnt7(0, r, [])
orbits = sorted(orbits)
print(f"Total orbits (r=0..5): {len(orbits)}")

# Compute exact ieTerm3(orb) = sum_{t in W} lt(t, D0) * lt(t, D1) * lt(t, D2) for each orbit!
# Note: using wordCnt(5 - r, 12 - sum(t_0..t_{r-1})), we only loop over r coordinates!
word_cnt = [[0] * 13 for _ in range(6)]
word_cnt[0][0] = 1
for m in range(1, 6):
    for s in range(13):
        for a in range(7):
            if s >= a: word_cnt[m][s] += word_cnt[m - 1][s - a]

ie_term = {}
for orb in orbits:
    # Build concrete masks (m0, m1, m2) for the r = sum(orb) active coordinates 0..r-1!
    m0 = m1 = m2 = 0
    u = 0
    for p in range(1, 8):
        for _ in range(orb[p - 1]):
            if p & 1: m0 |= (1 << u)
            if p & 2: m1 |= (1 << u)
            if p & 4: m2 |= (1 << u)
            u += 1
    r = u
    tot = [0]
    # Loop over (t_0, ..., t_{r-1}) in 0..6 with sum <= 12:
    def rec(i, s_rem, cur):
        if i == r:
            wt = word_cnt[5 - r][s_rem]
            if wt:
                t5 = cur + (0,) * (5 - r)
                v0 = lt_lookup(t5, m0)
                if v0:
                    v1 = lt_lookup(t5, m1)
                    if v1:
                        v2 = lt_lookup(t5, m2)
                        if v2:
                            tot[0] += wt * v0 * v1 * v2
            return
        for a in range(min(7, s_rem + 1)):
            rec(i + 1, s_rem - a, cur + (a,))
    rec(0, 12, ())
    ie_term[orb] = tot[0]

# Now compute exact E3(orb) via subset inclusion-exclusion over ie_term (ONLY 2^r <= 32 lookups!)
e3_exact = {}
for orb in orbits:
    # Assign patterns to u = 0..r-1
    pats = []
    for p in range(1, 8):
        pats.extend([p] * orb[p - 1])
    r = len(pats)
    s_tot = 0
    for mask in range(1 << r):
        sub = [0] * 7
        for i in range(r):
            if (mask >> i) & 1:
                sub[pats[i] - 1] += 1
        sgn = -1 if (mask.bit_count() & 1) else 1
        s_tot += sgn * ie_term[canon_e3(tuple(sub))]
    e3_exact[orb] = s_tot # exact numerator over NW^4 = 1190^4!

DEN4 = NW ** 4
# Sanity check against our earlier exact_cov values!
# 3 full (mc=0): all 5 coords have pattern 7 -> (0,0,0,0,0,0,5)
print(f"Done in {time.time()-t0:.2f}s!")
print(f"  3 full (mc=0):         {e3_exact[canon_e3((0,0,0,0,0,0,5))] / DEN4:.6f} (expected 0.231831)")
print(f"  2 full + 1bit (mc=0):  {e3_exact[canon_e3((0,0,4,0,0,0,1))] / DEN4:.6f} (expected 0.111810)")
print(f"  2 full + 2bit (mc=0):  {e3_exact[canon_e3((0,0,3,0,0,0,2))] / DEN4:.6f} (expected 0.138622)")
print(f"  1 full + (3)+(28):     {e3_exact[canon_e3((0,0,0,0,2,3,0))] / DEN4:.6f} (expected 0.100643)")
print(f"  0 active (mc=31):      {e3_exact[canon_e3((0,0,0,0,0,0,0))] / DEN4:.6f} (expected 1.000000)")
