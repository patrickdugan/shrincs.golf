from pathlib import Path
import sys, time
import numpy as np
from itertools import product, permutations
sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_all30_witnesses as m

t0 = time.time()
W = tuple(w for w in product(range(7), repeat=5) if sum(w) == 12)
NW = len(W)
W_arr = np.array(W, dtype=np.int8)
tail_p = np.array([(W_arr[:, 0] >= v).mean() for v in range(7)], dtype=np.float64)
p_cov = np.zeros((13, NW, 5), dtype=np.float64)
for c in range(1, 13):
    for u in range(5):
        p_cov[c, :, u] = 1.0 - (1.0 - tail_p[W_arr[:, u]]) ** c
H = np.zeros((NW, 32), dtype=np.float64)
for ti in range(NW):
    lt = (W_arr < W_arr[ti]).astype(np.int32)
    msk = lt[:, 0] | (lt[:, 1] << 1) | (lt[:, 2] << 2) | (lt[:, 3] << 3) | (lt[:, 4] << 4)
    cnt = np.bincount(msk, minlength=32)
    for b in range(5):
        for s in range(32):
            if not (s & (1 << b)): cnt[s] += cnt[s | (1 << b)]
    H[ti] = cnt / float(NW)
sgn = np.array([(-1.0) ** s.bit_count() for s in range(32)])

# Exact Fna up to c = 10:
fna_cache = {}
def fna_val_ext(c_sorted):
    v = fna_cache.get(c_sorted)
    if v is not None: return v
    prod_v = np.ones(NW, dtype=np.float64)
    for u, c in enumerate(c_sorted):
        if c == 0:
            fna_cache[c_sorted] = 0.0; return 0.0
        if c <= 10:
            prod_v *= p_cov[c, :, u]
    v = float(prod_v.mean())
    fna_cache[c_sorted] = v
    return v

# Exact E3 cache by canonical (mc, m1<=m2<=m3):
e3_cache = {}
def e3_val(mc, m1, m2, m3):
    rem = 31 ^ mc
    if (m1 | m2 | m3) != rem: return 0.0
    key = (mc, m1, m2, m3)
    v = e3_cache.get(key)
    if v is not None: return v
    tot = np.zeros(NW)
    for s in range(32):
        if s & mc: continue
        tot += sgn[s] * H[:, s & m1] * H[:, s & m2] * H[:, s & m3]
    v = float(tot.mean())
    e3_cache[key] = v
    return v

# Monkey-patch cov_add_mask, cov_merge, cov_to_many, cov_val, cov_mask in m!
# Kind codes: 0=(0,mc), 1=(1,mc,m1), 2=(2,mc,m1,m2), 4=(4,mc,m1,m2,m3), 3=(3,mc,c0,c1,c2,c3,c4) with c<=10!
def _to_many_ext(cs):
    k = cs[0]
    if k == 0 or k == 3: return cs
    mc = cs[1]
    if mc == 31: return m.COV_FULL
    if k == 1: mws = (cs[2],)
    elif k == 2: mws = (cs[2], cs[3])
    else: mws = (cs[2], cs[3], cs[4])
    cnt = [0, 0, 0, 0, 0]
    for mw in mws:
        for u in range(5):
            if not ((mc >> u) & 1) and ((mw >> u) & 1):
                cnt[u] += 1
    for u in range(5):
        if cnt[u] >= 11:
            mc |= (1 << u); cnt[u] = 0
    return m.COV_FULL if mc == 31 else (3, mc, cnt[0], cnt[1], cnt[2], cnt[3], cnt[4])

def _cov_add_ext(cs, mc_add, mw_add):
    mc = cs[1] | mc_add
    if mc == 31: return m.COV_FULL
    rem = 31 ^ mc
    mw_add &= rem
    k = cs[0]
    if k == 0:
        return (0, mc) if mw_add == 0 else (1, mc, mw_add)
    if k == 1:
        m1 = cs[2] & rem
        if m1 == 0: return (0, mc) if mw_add == 0 else (1, mc, mw_add)
        if mw_add == 0: return (1, mc, m1)
        return (2, mc, m1, mw_add) if m1 <= mw_add else (2, mc, mw_add, m1)
    if k == 2:
        m1, m2 = cs[2] & rem, cs[3] & rem
        ms = [x for x in (m1, m2, mw_add) if x != 0]
        ms.sort()
        if len(ms) == 0: return (0, mc)
        if len(ms) == 1: return (1, mc, ms[0])
        if len(ms) == 2: return (2, mc, ms[0], ms[1])
        return (4, mc, ms[0], ms[1], ms[2])
    if k == 4:
        m1, m2, m3 = cs[2] & rem, cs[3] & rem, cs[4] & rem
        ms = [x for x in (m1, m2, m3, mw_add) if x != 0]
        ms.sort()
        if len(ms) == 0: return (0, mc)
        if len(ms) == 1: return (1, mc, ms[0])
        if len(ms) == 2: return (2, mc, ms[0], ms[1])
        if len(ms) == 3: return (4, mc, ms[0], ms[1], ms[2])
        # 4 non-zero word masks -> promote to many (c up to 10!)
        cnt = [0, 0, 0, 0, 0]
        for mw in ms:
            for u in range(5):
                if (mw >> u) & 1: cnt[u] += 1
        return (3, mc, cnt[0], cnt[1], cnt[2], cnt[3], cnt[4])
    # k == 3 (many)
    cnt = [cs[2], cs[3], cs[4], cs[5], cs[6]]
    for u in range(5):
        if (mc >> u) & 1:
            cnt[u] = 0
        else:
            if (mw_add >> u) & 1: cnt[u] += 1
            if cnt[u] >= 11:
                mc |= (1 << u); cnt[u] = 0
    return m.COV_FULL if mc == 31 else (3, mc, cnt[0], cnt[1], cnt[2], cnt[3], cnt[4])

def _cov_merge_ext(cs1, cs2):
    if cs1 == m.COV_ZERO: return cs2
    if cs2 == m.COV_ZERO: return cs1
    k1, k2 = cs1[0], cs2[0]
    if k2 == 0: return _cov_add_ext(cs1, cs2[1], 0)
    if k1 == 0: return _cov_add_ext(cs2, cs1[1], 0)
    if k2 == 1: return _cov_add_ext(cs1, cs2[1], cs2[2])
    if k1 == 1: return _cov_add_ext(cs2, cs1[1], cs1[2])
    if k2 == 2: return _cov_add_ext(_cov_add_ext(cs1, cs2[1], cs2[2]), 0, cs2[3])
    if k1 == 2: return _cov_add_ext(_cov_add_ext(cs2, cs1[1], cs1[2]), 0, cs1[3])
    if k2 == 4: return _cov_add_ext(_cov_add_ext(_cov_add_ext(cs1, cs2[1], cs2[2]), 0, cs2[3]), 0, cs2[4])
    if k1 == 4: return _cov_add_ext(_cov_add_ext(_cov_add_ext(cs2, cs1[1], cs1[2]), 0, cs1[3]), 0, cs1[4])
    mc = cs1[1] | cs2[1]
    if mc == 31: return m.COV_FULL
    cnt = [0, 0, 0, 0, 0]
    for u in range(5):
        if not ((mc >> u) & 1):
            v = cs1[2 + u] + cs2[2 + u]
            if v >= 11: mc |= (1 << u)
            else: cnt[u] = v
    return m.COV_FULL if mc == 31 else (3, mc, cnt[0], cnt[1], cnt[2], cnt[3], cnt[4])

def _cov_mask_ext(cs):
    k, mc = cs[0], cs[1]
    if k == 0: return mc
    if k == 1: return mc | cs[2]
    if k == 2: return mc | cs[2] | cs[3]
    if k == 4: return mc | cs[2] | cs[3] | cs[4]
    msk = mc
    for u in range(5):
        if cs[2 + u] > 0: msk |= (1 << u)
    return msk

_cv_cache = {}
def _cov_val_ext(cs):
    v = _cv_cache.get(cs)
    if v is not None: return v
    k, mc = cs[0], cs[1]
    rem = 31 ^ mc
    if rem == 0: v = 1.0
    elif k == 0: v = 0.0
    elif k == 1: v = m.E1[rem.bit_count()] if cs[2] == rem else 0.0
    elif k == 2:
        m1, m2 = cs[2], cs[3]
        if (m1 | m2) != rem: v = 0.0
        else:
            c = (m1 & m2).bit_count()
            a = (m1 & ~m2).bit_count()
            b = (m2 & ~m1).bit_count()
            v = m.E2[(a, b, c) if a <= b else (b, a, c)]
    elif k == 4:
        v = e3_val(mc, cs[2], cs[3], cs[4])
    else:
        c = [99 if ((mc >> u) & 1) else cs[2 + u] for u in range(5)]
        v = 0.0 if 0 in c else fna_val_ext(tuple(sorted(c)))
    _cv_cache[cs] = v
    return v

# Precompute FNA_LUT11 (12^5 = 248,832 entries, c=0..10 and 11=cut!)
FNA_LUT11 = np.zeros((12, 12, 12, 12, 12), dtype=np.float64)
p_lut = np.ones((12, NW), dtype=np.float64)
p_lut[0, :] = 0.0
for c in range(1, 11):
    p_lut[c, :] = 1.0 - (1.0 - tail_p[W_arr[:, 0]]) ** c
# Vectorized: compute for sorted 5-tuples (a<=b<=c<=d<=e) in 0..11 (only C(16,5)=4368 tuples!) and fill permutations!
p_by_u = [np.ones((12, NW), dtype=np.float64) for _ in range(5)]
for u in range(5):
    p_by_u[u][0, :] = 0.0
    for c in range(1, 11):
        p_by_u[u][c, :] = p_cov[c, :, u]
for a in range(12):
    pa = p_by_u[0][a]
    if a == 0: continue
    for b in range(a, 12):
        pab = pa * p_by_u[1][b]
        for c in range(b, 12):
            pabc = pab * p_by_u[2][c]
            for d in range(c, 12):
                pabcd = pabc * p_by_u[3][d]
                for e in range(d, 12):
                    val = float((pabcd * p_by_u[4][e]).mean())
                    for perm in set(permutations((a, b, c, d, e))):
                        FNA_LUT11[perm] = val

def _cs_to_vec5_ext(cs):
    k, mc = cs[0], cs[1]
    if k == 0:
        return [11 if (mc >> u) & 1 else 0 for u in range(5)]
    if k == 1:
        m1 = cs[2]
        return [11 if (mc >> u) & 1 else ((m1 >> u) & 1) for u in range(5)]
    if k == 2:
        m1, m2 = cs[2], cs[3]
        return [11 if (mc >> u) & 1 else (((m1 >> u) & 1) + ((m2 >> u) & 1)) for u in range(5)]
    if k == 4:
        m1, m2, m3 = cs[2], cs[3], cs[4]
        return [11 if (mc >> u) & 1 else (((m1 >> u) & 1) + ((m2 >> u) & 1) + ((m3 >> u) & 1)) for u in range(5)]
    return [11 if (mc >> u) & 1 else min(11, cs[2 + u]) for u in range(5)]

def _build_C_mat_ext(cs_list1, cs_list2):
    n1, n2 = len(cs_list1), len(cs_list2)
    V1 = np.array([_cs_to_vec5_ext(cs) for cs in cs_list1], dtype=np.int8)
    V2 = np.array([_cs_to_vec5_ext(cs) for cs in cs_list2], dtype=np.int8)
    C_mat = np.empty((n1, n2), dtype=np.float64)
    for r0 in range(0, n1, 512):
        r1 = min(n1, r0 + 512)
        S = np.minimum(11, V1[r0:r1, None, :] + V2[None, :, :])
        C_mat[r0:r1] = FNA_LUT11[S[:, :, 0], S[:, :, 1], S[:, :, 2], S[:, :, 3], S[:, :, 4]]
    idx1 = np.array([i for i, cs in enumerate(cs_list1) if cs[0] in (0, 1, 2, 4)], dtype=np.int32)
    idx2 = np.array([j for j, cs in enumerate(cs_list2) if cs[0] in (0, 1, 2, 4)], dtype=np.int32)
    if len(idx1) == 0 or len(idx2) == 0:
        return C_mat
    def unpack3(lst, idxs):
        c = np.array([lst[i][1] for i in idxs], dtype=np.int8)
        a = np.array([lst[i][2] if lst[i][0] in (1, 2, 4) else 0 for i in idxs], dtype=np.int8)
        b = np.array([lst[i][3] if lst[i][0] in (2, 4) else 0 for i in idxs], dtype=np.int8)
        d = np.array([lst[i][4] if lst[i][0] == 4 else 0 for i in idxs], dtype=np.int8)
        return c, a, b, d, (a | b | d)
    c1, a1, b1, d1, u1 = unpack3(cs_list1, idx1)
    c2, a2, b2, d2, u2 = unpack3(cs_list2, idx2)
    for r0 in range(0, len(idx1), 256):
        r1 = min(len(idx1), r0 + 256)
        mc = c1[r0:r1, None] | c2[None, :]
        rem = 31 ^ mc
        need_ok = (rem != 0) & (((u1[r0:r1, None] | u2[None, :]) & rem) == rem)
        if not np.any(need_ok): continue
        n_act = (
            ((a1[r0:r1, None] & rem) != 0).astype(np.int8)
            + ((b1[r0:r1, None] & rem) != 0).astype(np.int8)
            + ((d1[r0:r1, None] & rem) != 0).astype(np.int8)
            + ((a2[None, :] & rem) != 0).astype(np.int8)
            + ((b2[None, :] & rem) != 0).astype(np.int8)
            + ((d2[None, :] & rem) != 0).astype(np.int8)
        )
        fix_mask = need_ok & (n_act <= 3) & (n_act >= 1)
        ri, cj = np.nonzero(fix_mask)
        for k in range(len(ri)):
            ii = int(idx1[r0 + ri[k]])
            jj = int(idx2[cj[k]])
            C_mat[ii, jj] = _cov_val_ext(_cov_merge_ext(cs_list1[ii], cs_list2[jj]))
    return C_mat

m.cov_to_many = _to_many_ext
m.cov_add_mask = _cov_add_ext
m.cov_merge = _cov_merge_ext
m.cov_mask = _cov_mask_ext
m.cov_val = _cov_val_ext
m.cs_to_vec5 = _cs_to_vec5_ext
m.build_C_mat_fast = _build_C_mat_ext

# Also patch J0_CV[0] and J1_CV[0] to exact for q=11!
def exact_j0_cb(k, w, caf, cb):
    tot = np.zeros(NW)
    for s in range(32):
        if caf and (s & 1): continue
        if w > 0 and (s & 16): continue
        v = np.full(NW, sgn[s])
        if k > 0: v *= H[:, s] ** k
        if w > 0: v *= H[:, s & 15] ** w
        if cb > 0:
            bcb = np.zeros(NW)
            if not (s & 2): bcb += (4.0 / 7.0) * H[:, s & 1]
            if not (s & 4): bcb += (2.0 / 7.0) * H[:, s & 3]
            if not (s & 8): bcb += (1.0 / 7.0) * H[:, s & 7]
            v *= bcb ** cb
        tot += v
    return float(tot.mean())

def exact_j1(o, saf, sb):
    tot = np.zeros(NW)
    for s in range(32):
        if saf and (s & 1): continue
        v = np.full(NW, sgn[s])
        if o > 0: v *= H[:, s] ** o
        if sb > 0:
            bsb = np.zeros(NW)
            if not (s & 2): bsb += (8.0 / 15.0) * H[:, s & 1]
            if not (s & 4): bsb += (4.0 / 15.0) * H[:, s & 3]
            if not (s & 8): bsb += (2.0 / 15.0) * H[:, s & 7]
            if not (s & 16): bsb += (1.0 / 15.0) * H[:, s & 15]
            v *= bsb ** sb
        tot += v
    return float(tot.mean())

# Patch J0_CV[0] and J1_CV[0] for cb, sb <= 16 (fast <0.5s)
for (k, w, caf, cb) in list(m.J0_CV[0].keys()):
    if cb <= 16:
        m.J0_CV[0][(k, w, caf, cb)] = exact_j0_cb(16 if k == 5 else k, 16 if w == 5 else w, caf, cb)
for (o, saf, sb) in list(m.J1_CV[0].keys()):
    if sb <= 16:
        m.J1_CV[0][(o, saf, sb)] = exact_j1(16 if o == 5 else o, saf, sb)

print(f"Patched E3 + Fna(c<=10) + exact J0/J1 in {time.time()-t0:.2f}s! Running q=4, 8, 11, 16...", flush=True)
for q_test in (4, 8, 11, 16):
    k_hit, k_hit_max, cfg, use_s19, ex_pref = m.default_params_for_q(q_test)
    r = m.eval_q_complete(q_test, k_hit=k_hit, k_hit_max=k_hit_max, tier_cfg=cfg, include_comb=False, use_s19=use_s19, exact_prefix=(q_test <= 8))
    print(f"q={q_test:2d} WITH E3 + Fna10 + exact J0/J1: N_st={r['N_st']} direct={r['direct_bound']:.6e} cap={r['cap']*1e-42:.6e} ratio={r['ratio']:.5f} ({r['runtime_s']:.1f}s)", flush=True)
