#!/usr/bin/env python3
"""
100% Mathematically Sound 10-Block Sign-Free (CovSummary: E0/E1/E2 + FnaTab)
+ Exact Ring/Prefix Combiner Benchmark & Witness Generator across ALL 30 meanLoads.

Architecture (aligned with Lean CodeWMeanChain / CodeWMeanDP / CodeWMeanComb):
- Base 17-state RState chain matching CodeWMeanChain.lean bit-for-bit, plus optional
  passive 18th state `S1_9` (l_div=9: 0 in b=0, 0 in b=1 -> W2 in b=2 -> FAR in b=3).
- Optional exact prefix E3/E4 evaluation on prefix blocks b=-2,-1 (only nested prefix
  masks {1,3,7,15,31}, zero change to ring RState).
- 100% sound Ring Combiner partitioned via CodeWCovGame.shallow_from_children into:
    1. bothDirect (exact 2-donor pairwise drop + S1_EX[u]),
    2. shallow & ~bothDirect (exact 3-donor depth-1 cascade; exhaustive mod-2203
       verification proves <= 1 donor reaches ADJ1 at u or u+1, other 2 are MAX),
    3. deep_casc (~shallow, >= 4 donors, bounded by CodeWCovFrontier.regular/tilted
       series_{>=4}(z) + tailPrice(q, z)),
    4. double-combiner c2 (4-donor disjoint + 3-donor shared).
- 100% sound Prefix Combiner (l=9 via C_rec[0,q], l=1..8 via 3-sig bound, l=0 via n=q).
- Prefix-tree memoized non-FAR engine + O(q^3) factored b=0 seam + BLAS-factored DP.
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import argparse
import json
import math
import sys
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from itertools import product
from pathlib import Path
import numpy as np

REPO = Path(Path(__file__).resolve().parents[2])
SCRATCH = Path(str(Path(__file__).resolve().parent))
sys.path.insert(0, str(REPO / "research" / "shrincs-frameup-04"))

from gate_a_pareto_sweep import P_ENDPOINT, P_PREF, R_RING, compute_crec_table, exact_pw_h_lo

MEAN_LOADS = [4, 8] + list(range(11, 33)) + [34, 36, 40, 48, 64, 80]

# Verified bit-for-bit against RenewalTransfer.lean:1033 & CodeWQ10.lean:227
K_UNI_UB = [
    73950, 73950, 73950, 73950, 7314364, 7314364, 7314364, 7314364,
    36179528, 36179528, 73377005, 141952636, 263938440, 474599305, 829818966,
    1417972567, 2379893640, 3943955829, 6490220602, 10670753931, 17808375294,
    29794360013, 50625764004, 87564554718, 154142509631, 275489619203,
    497947942473, 906180667883, 1653215923369, 3012532979372, 5467269057691,
    9861247663456, 35307484261168, 35307484261168, 105988924027279,
    105988924027279, 10888908878495321, 10888908878495321, 10888908878495321,
    10888908878495321, 413935281483087361, 413935281483087361,
    413935281483087361, 413935281483087361, 413935281483087361,
    413935281483087361, 413935281483087361, 413935281483087361,
    231541280565570371585, 231541280565570371585, 231541280565570371585,
    231541280565570371585, 231541280565570371585, 231541280565570371585,
    231541280565570371585, 231541280565570371585, 231541280565570371585,
    231541280565570371585, 231541280565570371585, 231541280565570371585,
    231541280565570371585, 231541280565570371585, 231541280565570371585,
    231541280565570371585, 58776629857998593851393, 58776629857998593851393,
    58776629857998593851393, 58776629857998593851393, 58776629857998593851393,
    58776629857998593851393, 58776629857998593851393, 58776629857998593851393,
    58776629857998593851393, 58776629857998593851393, 58776629857998593851393,
    58776629857998593851393, 58776629857998593851393, 58776629857998593851393,
    58776629857998593851393, 58776629857998593851393,
]
ACTIVE_CAPS = list(K_UNI_UB)
ACTIVE_CAPS[8] = K_UNI_UB[10]
ACTIVE_CAPS[9] = K_UNI_UB[10]

N_WORDS = 1190
E1 = [x / (N_WORDS ** 2) for x in [1416100, 818593, 416553, 170907, 44319, 1190]]
E2, Fna = {}, {}
with open(SCRATCH / "stage2_consts.lean") as _f:
    _mode = None
    for _line in _f:
        _s = _line.strip()
        if _s.startswith("def fnaTabVal"):
            _mode = "fna"
        elif _s.startswith("def e2NumVal"):
            _mode = "e2"
        elif _s.startswith("| ") and "_" not in _s:
            _lhs, _rhs = _s[2:].split("=>")
            _nums = tuple(int(x.strip()) for x in _lhs.split(","))
            _val = int(_rhs.strip())
            if _mode == "fna":
                Fna[_nums] = _val / 1e9
            elif _mode == "e2":
                E2[_nums] = _val / (N_WORDS ** 3)

# Exact 1190-word geometry for certified E3 (156 canonical S3xS5 orbits, avgK_cdf5_eq_ie),
# extended Fna (c <= 10, CodeWMean.cdf5_avgK_le_Fna), and uncapped exact J0/J1 prefix tables!
_W_WORDS = np.array([w for w in product(range(7), repeat=5) if sum(w) == 12], dtype=np.int8)
assert len(_W_WORDS) == N_WORDS
_H_IE = np.zeros((N_WORDS, 32), dtype=np.float64)
for _ti in range(N_WORDS):
    _lt = (_W_WORDS < _W_WORDS[_ti]).astype(np.int32)
    _msk = _lt[:, 0] | (_lt[:, 1] << 1) | (_lt[:, 2] << 2) | (_lt[:, 3] << 3) | (_lt[:, 4] << 4)
    _cnt = np.bincount(_msk, minlength=32)
    for _bit in range(5):
        for _s in range(32):
            if not (_s & (1 << _bit)):
                _cnt[_s] += _cnt[_s | (1 << _bit)]
    _H_IE[_ti] = _cnt / float(N_WORDS)
_IE_SGN = np.array([(-1.0) ** s.bit_count() for s in range(32)], dtype=np.float64)

# Extended Fna(c <= 10) matching CodeWMean.cdf5_avgK_le_Fna (exact ceil_1e9 upper bound; FNA_CUT = 11)
FNA_CAP = 10
FNA_CUT = 11
_P_LT_1D = np.array([float((_W_WORDS[:, 0] < v).mean()) for v in range(7)], dtype=np.float64)
_P_LT_W = _P_LT_1D[_W_WORDS]  # shape (1190, 5)
_ONE_MINUS_POW = np.ones((FNA_CUT + 1, N_WORDS, 5), dtype=np.float64)
_ONE_MINUS_POW[0] = 0.0
for _c in range(1, FNA_CAP + 1):
    _ONE_MINUS_POW[_c] = 1.0 - (_P_LT_W ** _c)
# _ONE_MINUS_POW[FNA_CUT] = 1.0 (cut coordinate)

Fna_ext = {}
FNA_LUT = np.zeros((FNA_CUT + 1,) * 5, dtype=np.float64)
_FNA_SORTED_CACHE = {}
for _a0 in range(FNA_CAP + 1):
    for _a1 in range(_a0, FNA_CAP + 1):
        for _a2 in range(_a1, FNA_CAP + 1):
            for _a3 in range(_a2, FNA_CAP + 1):
                for _a4 in range(_a3, FNA_CAP + 1):
                    _t = (_a0, _a1, _a2, _a3, _a4)
                    if _a4 <= 4 and _t in Fna:
                        _v = Fna[_t]
                    elif _a4 == 0:
                        _v = 1.0
                    else:
                        _pr = np.ones(N_WORDS, dtype=np.float64)
                        for _u, _cu in enumerate(_t):
                            if _cu > 0: _pr *= _ONE_MINUS_POW[_cu, :, _u]
                        _v = math.ceil(float(_pr.mean()) * 1e9) / 1e9
                    Fna_ext[_t] = _v
# Populate dense (12^5 = 248,832, 2.0 MB) FNA_LUT via fast vectorized index mapping:
_grid_1d = np.arange(1, FNA_CUT + 1, dtype=np.int8)
_g0, _g1, _g2, _g3, _g4 = np.meshgrid(_grid_1d, _grid_1d, _grid_1d, _grid_1d, _grid_1d, indexing='ij')
_mapped = np.stack([_g0, _g1, _g2, _g3, _g4], axis=-1).reshape(-1, 5)
_mapped = np.where(_mapped == FNA_CUT, 0, _mapped)
_mapped.sort(axis=1)
_keys_lut = _mapped[:, 0] * 14641 + _mapped[:, 1] * 1331 + _mapped[:, 2] * 121 + _mapped[:, 3] * 11 + _mapped[:, 4]
_val_by_code = np.zeros(11 ** 5, dtype=np.float64)
for _t, _v in Fna_ext.items():
    _val_by_code[_t[0] * 14641 + _t[1] * 1331 + _t[2] * 121 + _t[3] * 11 + _t[4]] = _v
FNA_LUT[1:, 1:, 1:, 1:, 1:] = _val_by_code[_keys_lut].reshape((FNA_CUT,) * 5)

# Exact E3 table (156 canonical S_3 x S_5 orbits, certified via avgK_cdf5_eq_ie)
_PERMS3 = ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))
_E3_ORBIT_VAL = {}
def _canon_e3_key(rem, m1, m2, m3):
    sigs = []
    for i in range(5):
        if (rem >> i) & 1:
            sigs.append(((m1 >> i) & 1, (m2 >> i) & 1, (m3 >> i) & 1))
    best = None
    for p in _PERMS3:
        t = tuple(sorted((s[p[0]], s[p[1]], s[p[2]]) for s in sigs))
        if best is None or t < best: best = t
    return best

def _e3_exact_val(rem, m1, m2, m3):
    ck = _canon_e3_key(rem, m1, m2, m3)
    v = _E3_ORBIT_VAL.get(ck)
    if v is not None: return v
    acc = np.zeros(N_WORDS, dtype=np.float64)
    s = rem
    while True:
        acc += _IE_SGN[s] * _H_IE[:, s & m1] * _H_IE[:, s & m2] * _H_IE[:, s & m3]
        if s == 0: break
        s = (s - 1) & rem
    v = float(acc.mean())
    _E3_ORBIT_VAL[ck] = v
    return v

COV_ZERO = (0, 0)
COV_FULL = (0, 31)


def cov_add_mask(cs, mc_d, mw_d):
    kind = cs[0]
    mc = cs[1] | mc_d
    if mc == 31:
        return COV_FULL
    rem = 31 ^ mc
    mw = mw_d & rem
    if kind == 0:
        return (0, mc) if mw == 0 else (1, mc, mw)
    if kind == 1:
        m1 = cs[2] & rem
        if m1 == 0:
            return (0, mc) if mw == 0 else (1, mc, mw)
        if mw == 0:
            return (1, mc, m1)
        return (2, mc, m1, mw) if m1 <= mw else (2, mc, mw, m1)
    if kind == 2:
        m1, m2 = cs[2] & rem, cs[3] & rem
        if m1 == 0 and m2 == 0:
            return (0, mc) if mw == 0 else (1, mc, mw)
        if m1 == 0:
            return (1, mc, m2) if mw == 0 else ((2, mc, m2, mw) if m2 <= mw else (2, mc, mw, m2))
        if m2 == 0:
            return (1, mc, m1) if mw == 0 else ((2, mc, m1, mw) if m1 <= mw else (2, mc, mw, m1))
        if mw == 0:
            return (2, mc, m1, m2) if m1 <= m2 else (2, mc, m2, m1)
        if m1 <= m2:
            if mw <= m1: return (3, mc, mw, m1, m2)
            if mw <= m2: return (3, mc, m1, mw, m2)
            return (3, mc, m1, m2, mw)
        else:
            if mw <= m2: return (3, mc, mw, m2, m1)
            if mw <= m1: return (3, mc, m2, mw, m1)
            return (3, mc, m2, m1, mw)
    if kind == 3:
        m1, m2, m3 = cs[2] & rem, cs[3] & rem, cs[4] & rem
        nz = [x for x in (m1, m2, m3, mw) if x]
        ln = len(nz)
        if ln == 0: return (0, mc)
        if ln == 1: return (1, mc, nz[0])
        if ln == 2: return (2, mc, nz[0], nz[1]) if nz[0] <= nz[1] else (2, mc, nz[1], nz[0])
        if ln == 3:
            nz.sort()
            return (3, mc, nz[0], nz[1], nz[2])
        c0 = 0 if (mc & 1) else ((m1 & 1) + (m2 & 1) + (m3 & 1) + (mw & 1))
        c1 = 0 if (mc & 2) else (((m1 >> 1) & 1) + ((m2 >> 1) & 1) + ((m3 >> 1) & 1) + ((mw >> 1) & 1))
        c2 = 0 if (mc & 4) else (((m1 >> 2) & 1) + ((m2 >> 2) & 1) + ((m3 >> 2) & 1) + ((mw >> 2) & 1))
        c3 = 0 if (mc & 8) else (((m1 >> 3) & 1) + ((m2 >> 3) & 1) + ((m3 >> 3) & 1) + ((mw >> 3) & 1))
        c4 = 0 if (mc & 16) else (((m1 >> 4) & 1) + ((m2 >> 4) & 1) + ((m3 >> 4) & 1) + ((mw >> 4) & 1))
        return (4, mc, c0, c1, c2, c3, c4)
    c0, c1, c2, c3, c4 = cs[2], cs[3], cs[4], cs[5], cs[6]
    if mc & 1: c0 = 0
    elif mw & 1:
        c0 += 1
        if c0 >= FNA_CUT: mc |= 1; c0 = 0
    if mc & 2: c1 = 0
    elif mw & 2:
        c1 += 1
        if c1 >= FNA_CUT: mc |= 2; c1 = 0
    if mc & 4: c2 = 0
    elif mw & 4:
        c2 += 1
        if c2 >= FNA_CUT: mc |= 4; c2 = 0
    if mc & 8: c3 = 0
    elif mw & 8:
        c3 += 1
        if c3 >= FNA_CUT: mc |= 8; c3 = 0
    if mc & 16: c4 = 0
    elif mw & 16:
        c4 += 1
        if c4 >= FNA_CUT: mc |= 16; c4 = 0
    return COV_FULL if mc == 31 else (4, mc, c0, c1, c2, c3, c4)


def cov_merge(cs1, cs2):
    if cs1 == COV_ZERO: return cs2
    if cs2 == COV_ZERO: return cs1
    k1, k2 = cs1[0], cs2[0]
    if k2 == 0: return cov_add_mask(cs1, cs2[1], 0)
    if k1 == 0: return cov_add_mask(cs2, cs1[1], 0)
    if k2 == 1: return cov_add_mask(cs1, cs2[1], cs2[2])
    if k1 == 1: return cov_add_mask(cs2, cs1[1], cs1[2])
    if k2 == 2: return cov_add_mask(cov_add_mask(cs1, cs2[1], cs2[2]), 0, cs2[3])
    if k1 == 2: return cov_add_mask(cov_add_mask(cs2, cs1[1], cs1[2]), 0, cs1[3])
    if k2 == 3: return cov_add_mask(cov_add_mask(cov_add_mask(cs1, cs2[1], cs2[2]), 0, cs2[3]), 0, cs2[4])
    if k1 == 3: return cov_add_mask(cov_add_mask(cov_add_mask(cs2, cs1[1], cs1[2]), 0, cs1[3]), 0, cs1[4])
    mc = cs1[1] | cs2[1]
    if mc == 31: return COV_FULL
    c0 = c1 = c2 = c3 = c4 = 0
    if not (mc & 1):
        v = cs1[2] + cs2[2]
        if v >= FNA_CUT: mc |= 1
        else: c0 = v
    if not (mc & 2):
        v = cs1[3] + cs2[3]
        if v >= FNA_CUT: mc |= 2
        else: c1 = v
    if not (mc & 4):
        v = cs1[4] + cs2[4]
        if v >= FNA_CUT: mc |= 4
        else: c2 = v
    if not (mc & 8):
        v = cs1[5] + cs2[5]
        if v >= FNA_CUT: mc |= 8
        else: c3 = v
    if not (mc & 16):
        v = cs1[6] + cs2[6]
        if v >= FNA_CUT: mc |= 16
        else: c4 = v
    return COV_FULL if mc == 31 else (4, mc, c0, c1, c2, c3, c4)


def cov_to_many(cs):
    """100% sound projection `E2/E3 -> many (Fna(c<=10))` while preserving `E0/E1` exact!"""
    k, mc = cs[0], cs[1]
    if k == 2:
        m1, m2 = cs[2], cs[3]
        return (
            4, mc,
            (m1 & 1) + (m2 & 1), ((m1 >> 1) & 1) + ((m2 >> 1) & 1),
            ((m1 >> 2) & 1) + ((m2 >> 2) & 1), ((m1 >> 3) & 1) + ((m2 >> 3) & 1),
            ((m1 >> 4) & 1) + ((m2 >> 4) & 1),
        )
    if k == 3:
        m1, m2, m3 = cs[2], cs[3], cs[4]
        return (
            4, mc,
            (m1 & 1) + (m2 & 1) + (m3 & 1),
            ((m1 >> 1) & 1) + ((m2 >> 1) & 1) + ((m3 >> 1) & 1),
            ((m1 >> 2) & 1) + ((m2 >> 2) & 1) + ((m3 >> 2) & 1),
            ((m1 >> 3) & 1) + ((m2 >> 3) & 1) + ((m3 >> 3) & 1),
            ((m1 >> 4) & 1) + ((m2 >> 4) & 1) + ((m3 >> 4) & 1),
        )
    return cs


_COV_MASK_CACHE = {}
def cov_mask(cs):
    m = _COV_MASK_CACHE.get(cs)
    if m is not None: return m
    k = cs[0]
    if k == 0: m = cs[1]
    elif k == 1: m = cs[1] | cs[2]
    elif k == 2: m = cs[1] | cs[2] | cs[3]
    elif k == 3: m = cs[1] | cs[2] | cs[3] | cs[4]
    else:
        m = cs[1]
        if cs[2]: m |= 1
        if cs[3]: m |= 2
        if cs[4]: m |= 4
        if cs[5]: m |= 8
        if cs[6]: m |= 16
    _COV_MASK_CACHE[cs] = m
    return m


_COV_VAL_CACHE = {}
def cov_val(cs):
    v = _COV_VAL_CACHE.get(cs)
    if v is not None: return v
    kind, mc = cs[0], cs[1]
    rem = 31 ^ mc
    if rem == 0: v = 1.0
    elif kind == 0: v = 0.0
    elif kind == 1: v = E1[rem.bit_count()] if cs[2] == rem else 0.0
    elif kind == 2:
        m1, m2 = cs[2], cs[3]
        if (m1 | m2) != rem: v = 0.0
        else:
            c = (m1 & m2).bit_count()
            a = (m1 & ~m2).bit_count()
            b = (m2 & ~m1).bit_count()
            v = E2[(a, b, c) if a <= b else (b, a, c)]
    elif kind == 3:
        m1, m2, m3 = cs[2], cs[3], cs[4]
        v = _e3_exact_val(rem, m1, m2, m3) if (m1 | m2 | m3) == rem else 0.0
    else:
        c = cs[2:7]
        v = 0.0
        ok = True
        for u in range(5):
            if not ((mc >> u) & 1) and c[u] == 0:
                ok = False; break
        if ok: v = Fna_ext[tuple(sorted(c))]
    _COV_VAL_CACHE[cs] = v
    return v


def cs_to_vec5(cs):
    k, mc = cs[0], cs[1]
    if k == 0:
        return [FNA_CUT if (mc >> u) & 1 else 0 for u in range(5)]
    if k == 1:
        m1 = cs[2]
        return [FNA_CUT if (mc >> u) & 1 else ((m1 >> u) & 1) for u in range(5)]
    if k == 2:
        m1, m2 = cs[2], cs[3]
        return [FNA_CUT if (mc >> u) & 1 else (((m1 >> u) & 1) + ((m2 >> u) & 1)) for u in range(5)]
    if k == 3:
        m1, m2, m3 = cs[2], cs[3], cs[4]
        return [FNA_CUT if (mc >> u) & 1 else (((m1 >> u) & 1) + ((m2 >> u) & 1) + ((m3 >> u) & 1)) for u in range(5)]
    return [FNA_CUT if (mc >> u) & 1 else cs[2 + u] for u in range(5)]


def build_C_mat_fast(cs_list1, cs_list2):
    """Bit-exact C_mat[i1, i2] = cov_val(cov_merge(cs_list1[i1], cs_list2[i2])) for E0/E1/E2/E3 + Fna(c<=10)."""
    n1, n2 = len(cs_list1), len(cs_list2)
    V1 = np.array([cs_to_vec5(cs) for cs in cs_list1], dtype=np.int8)
    V2 = np.array([cs_to_vec5(cs) for cs in cs_list2], dtype=np.int8)
    C_mat = np.empty((n1, n2), dtype=np.float64)
    for r0 in range(0, n1, 512):
        r1 = min(n1, r0 + 512)
        S = np.minimum(FNA_CUT, V1[r0:r1, None, :] + V2[None, :, :])
        C_mat[r0:r1] = FNA_LUT[S[:, :, 0], S[:, :, 1], S[:, :, 2], S[:, :, 3], S[:, :, 4]]

    idx1 = np.array([i for i, cs in enumerate(cs_list1) if cs[0] <= 3], dtype=np.int32)
    idx2 = np.array([j for j, cs in enumerate(cs_list2) if cs[0] <= 3], dtype=np.int32)
    if len(idx1) == 0 or len(idx2) == 0:
        return C_mat
    c1 = np.array([cs_list1[i][1] for i in idx1], dtype=np.int8)
    a1 = np.array([cs_list1[i][2] if cs_list1[i][0] >= 1 else 0 for i in idx1], dtype=np.int8)
    b1 = np.array([cs_list1[i][3] if cs_list1[i][0] >= 2 else 0 for i in idx1], dtype=np.int8)
    d1 = np.array([cs_list1[i][4] if cs_list1[i][0] == 3 else 0 for i in idx1], dtype=np.int8)
    c2 = np.array([cs_list2[j][1] for j in idx2], dtype=np.int8)
    a2 = np.array([cs_list2[j][2] if cs_list2[j][0] >= 1 else 0 for j in idx2], dtype=np.int8)
    b2 = np.array([cs_list2[j][3] if cs_list2[j][0] >= 2 else 0 for j in idx2], dtype=np.int8)
    d2 = np.array([cs_list2[j][4] if cs_list2[j][0] == 3 else 0 for j in idx2], dtype=np.int8)
    u1 = a1 | b1 | d1
    u2 = a2 | b2 | d2
    for r0 in range(0, len(idx1), 256):
        r1 = min(len(idx1), r0 + 256)
        mc = c1[r0:r1, None] | c2[None, :]
        rem = 31 ^ mc
        need_ok = (rem != 0) & (((u1[r0:r1, None] | u2[None, :]) & rem) == rem)
        if not np.any(need_ok):
            continue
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
            C_mat[ii, jj] = cov_val(cov_merge(cs_list1[ii], cs_list2[jj]))
    return C_mat


# Lean-certified hazard constants for M = 2203 (matching CodeWMeanChain.lean:509-516)
hLoFAR = 427246e-9
hFAR = 468289e-9
hW2 = 492611e-9
hW10 = 980393e-9
hMAX = 1953125e-9
H3_MULT = 1.003

_pw_raw = exact_pw_h_lo(2203, R_RING)
pw_lo = [math.floor(min(_pw_raw[d:]) * 1e9) / 1e9 if d >= 11 else 0.0 for d in range(R_RING)]
for _d in range(15, R_RING):
    pw_lo[_d] = min(pw_lo[_d], hLoFAR)
assert pw_lo[11] == 0.0 and abs(pw_lo[12] - 244140e-9) < 1e-15 and abs(pw_lo[13] - 366210e-9) < 1e-15
assert abs(pw_lo[14] - hLoFAR) < 1e-15 and abs(pw_lo[15] - hLoFAR) < 1e-15

C_REC, P1_TAB, P_POS = compute_crec_table(2203, P_PREF, R_RING, p_rev=P_ENDPOINT, q_max=82)

# Exact 17-state CodeWMeanChain RState + optional passive S1_9 (l_div=9: 0 in b0, 0 in b1 -> W2 in b2)!
NAMES = [
    'ON_0', 'FAR', 'S1_a', 'S1_b', 'ON_W', 'S1_W', 'W1_a', 'W1_b',
    'W1_W', 'W2L', 'W2', 'C4_1', 'C4_2', 'MAX', 'ON_P', 'ADJ1', 'C4_1W', 'S1_9'
]
IDX = {nm: i for i, nm in enumerate(NAMES)}
END = {
    'ON_0': IDX['ON_0'], 'FAR': IDX['FAR'],
    'C2_0a': IDX['S1_a'], 'C2_0b': IDX['S1_b'],
    'S1_a': IDX['W1_a'], 'S1_b': IDX['W1_b'], 'S1_9': IDX['W2'],
    'ON_W': IDX['ON_W'], 'C2_W': IDX['S1_W'], 'S1_W': IDX['W1_W'],
    'W1_a': IDX['W2L'], 'W1_b': IDX['W2'], 'W1_W': IDX['W2'],
    'W2L': IDX['FAR'], 'W2': IDX['FAR'],
    'C4_0': IDX['C4_1'], 'C4_IN': IDX['C4_1W'],
    'C4_1': IDX['C4_2'], 'C4_1W': IDX['C4_2'], 'C4_2': IDX['W2'],
    'MAX': IDX['MAX'], 'ON_P': IDX['ON_P'], 'ADJ1': IDX['ADJ1'],
}
RING_NAMES = [
    'ON_0', 'S1_a', 'S1_b', 'ON_W', 'S1_W', 'W1_a', 'W1_b',
    'W1_W', 'W2L', 'W2', 'C4_1', 'C4_2', 'MAX', 'ON_P', 'ADJ1', 'C4_1W', 'S1_9'
]
SLOT = {IDX[nm]: k for k, nm in enumerate(RING_NAMES)}
NSLOT = len(RING_NAMES)
Z_ST = (0,) * NSLOT
ON_SET_IDX = (IDX['ON_0'], IDX['ON_W'], IDX['ON_P'])
(S_ON0, S_S1A, S_S1B, S_ONW, S_S1W, S_W1A, S_W1B,
 S_W1W, S_W2L, S_W2, S_C41, S_C42, S_MAX, S_ONP, S_ADJ, S_C41W, S_S19) = range(NSLOT)


def rc2_sched(d0):
    hi, lo = [], []
    for u in range(5):
        d = d0 + u
        if d <= 9: hi.append(0.0); lo.append(0.0)
        elif d == 10: hi.append(hW10); lo.append(0.0)
        elif d <= 14: hi.append(hW2); lo.append(pw_lo[d])
        else: hi.append(hFAR); lo.append(hLoFAR)
    return lo, hi


# Exact CodeWMeanChain.lean:532-553 schedules!
w1a_lo, w1a_hi = rc2_sched(9)                         # [0,0,0,pw12,pw13], [0,hW10,hW2,hW2,hW2]
w1b_lo, w1b_hi = [0.0] * 5, [0.0, 0.0, hW10, hW10, hW10]
w1c_lo, w1c_hi = [0.0] * 5, [0.0, 0.0, 0.0, hW10, hW10]  # for b=0 c23 (d=6,7)
w1b1_lo, w1b1_hi = rc2_sched(8)                          # for b=0 c1 (d=8)
w2l_lo, w2l_hi = rc2_sched(11)                        # [0,pw12,pw13,pw14,hLoFAR], [hW2,hW2,hW2,hW2,hFAR] (CodeWMeanChain.w2l!)
w2_lo, w2_hi = rc2_sched(10)                          # [0,0,pw12,pw13,pw14], [hW10,hW2,hW2,hW2,hW2] (CodeWMeanChain.w2!)
b1f_lo, b1f_hi = rc2_sched(13)                        # [pw13,pw14,hLoFAR,hLoFAR,hLoFAR], [hW2,hW2,hFAR,hFAR,hFAR] (ot,ca,c1 in b1!)

# Soundness assertions on pointwise schedule dominance:
for _d_chk in (11, 12, 13, 14, 15):
    _lo, _hi = rc2_sched(_d_chk)
    assert all(w2l_lo[u] <= _lo[u] + 1e-15 and w2l_hi[u] + 1e-15 >= _hi[u] for u in range(5))
for _d_chk in (13, 14, 15):
    _lo, _hi = rc2_sched(_d_chk)
    assert all(b1f_lo[u] <= _lo[u] + 1e-15 and b1f_hi[u] + 1e-15 >= _hi[u] for u in range(5))
for _d_chk in (10, 11, 12, 13, 14):
    _lo, _hi = rc2_sched(_d_chk)
    assert all(w2_lo[u] <= _lo[u] + 1e-15 and w2_hi[u] + 1e-15 >= _hi[u] for u in range(5))
for _d_chk in (5, 6, 7, 8):
    _lo, _hi = rc2_sched(_d_chk)
    assert all(w1b_lo[u] <= _lo[u] + 1e-15 and w1b_hi[u] + 1e-15 >= _hi[u] for u in range(5))
for _d_chk in (6, 7):
    _lo, _hi = rc2_sched(_d_chk)
    assert all(w1c_lo[u] <= _lo[u] + 1e-15 and w1c_hi[u] + 1e-15 >= _hi[u] for u in range(5))


def run_pmf_1donor(sn, steps, is_last, custom_sched=None, custom_end=None):
    on_set = ('ON_0', 'ON_W', 'ON_P')
    dp = {(sn, 0, 0, 0): 1.0}
    for u in range(steps):
        bit = 1 << u
        ndp = {}
        def add(k, v):
            if v > 0.0: ndp[k] = ndp.get(k, 0.0) + v
        bkt = 'a' if u == 0 else 'b'
        def do_sh(mc, mw, h_cnt, pr, hl, hh, stay_st, collapse_second=False):
            delta = hh - hl
            if collapse_second:
                if hh > 0.0:
                    add(('ON_P', mc, mw, h_cnt + 1), pr * (hh * 0.5))
                    add(('MAX', mc, mw, h_cnt + 1), pr * (hh * 0.5))
                    add(('MAX', mc | bit, mw, h_cnt + 1), pr * (hh * 0.5))
                    add(('MAX', mc, mw | bit, h_cnt + 1), pr * (hh * 0.5))
                add((stay_st, mc, mw, h_cnt), pr * (1.0 - 2.0 * hh))
                return
            if hl > 0.0:
                add(('ON_0', mc, mw, h_cnt + 1), pr * (hl * 0.5))
                add(('C2_0' + bkt, mc, mw, h_cnt + 1), pr * (hl * 0.5))
                add(('C2_0' + bkt, mc | bit, mw, h_cnt + 1), pr * (hl * 0.5))
                add(('C4_0', mc, mw | bit, h_cnt + 1), pr * (hl * 0.5))
            if delta > 0.0:
                add(('ON_W', mc, mw, h_cnt + 1), pr * (delta * 0.5))
                add(('C2_W', mc, mw, h_cnt + 1), pr * (delta * 0.5))
                add(('C2_W', mc | bit, mw, h_cnt + 1), pr * (delta * 0.5))
                add(('C4_IN', mc, mw | bit, h_cnt + 1), pr * (delta * 0.5))
            add((stay_st, mc, mw, h_cnt), pr * (1.0 - 2.0 * hh))

        for (st, mc, mw, h_cnt), pr in dp.items():
            if custom_sched is not None and st == sn:
                do_sh(mc, mw, h_cnt, pr, custom_sched[0][u], custom_sched[1][u], st)
            elif st == 'ON_0':
                add(('ON_0', mc, mw | bit, h_cnt), pr * 0.5)
                add(('C2_0' + bkt, mc | bit, mw, h_cnt), pr * 0.5)
            elif st in ('C2_0a', 'C2_0b', 'S1_a', 'S1_b', 'S1_9', 'C4_0', 'C4_1'):
                add((st, mc, mw, h_cnt), pr)
            elif st == 'ON_W':
                add(('ON_W', mc, mw | bit, h_cnt), pr * (0.5 - hW10 * 0.5))
                add(('ON_P', mc, mw | bit, h_cnt + 1), pr * (hW10 * 0.5))
                add(('C2_W', mc | bit, mw, h_cnt), pr * 0.5)
            elif st == 'ON_P':
                add(('ON_P', mc, mw | bit, h_cnt), pr * 0.5)
                add(('MAX', mc | bit, mw, h_cnt), pr * 0.5)
            elif st == 'ADJ1':
                add(('ON_0', mc, mw, h_cnt), pr * 0.25)
                add(('C2_0a', mc | bit, mw, h_cnt), pr * 0.25)
                add(('C4_0', mc, mw | bit, h_cnt), pr * 0.25)
                add(('C2_0a', mc, mw, h_cnt), pr * 0.25)
            elif st == 'FAR':  do_sh(mc, mw, h_cnt, pr, hLoFAR, hFAR, 'FAR')
            elif st == 'C2_W': do_sh(mc, mw, h_cnt, pr, 0.0, hW10, 'C2_W')
            elif st == 'S1_W': do_sh(mc, mw, h_cnt, pr, 0.0, hW10, 'S1_W')
            elif st == 'W1_a': do_sh(mc, mw, h_cnt, pr, w1a_lo[u], w1a_hi[u], 'W1_a')
            elif st == 'W1_b': do_sh(mc, mw, h_cnt, pr, w1b_lo[u], w1b_hi[u], 'W1_b')
            elif st == 'W1_W': do_sh(mc, mw, h_cnt, pr, 0.0, hW10, 'W1_W')
            elif st == 'W2L':  do_sh(mc, mw, h_cnt, pr, w2l_lo[u], w2l_hi[u], 'W2L')
            elif st == 'W2':   do_sh(mc, mw, h_cnt, pr, w2_lo[u], w2_hi[u], 'W2')
            elif st in ('C4_IN', 'C4_1W'): do_sh(mc, mw, h_cnt, pr, 0.0, hW10, st, collapse_second=True)
            else: do_sh(mc, mw, h_cnt, pr, 0.0, hMAX, st, collapse_second=True)
        dp = ndp

    agg, agg_main, agg_rehit = defaultdict(float), defaultdict(float), defaultdict(float)
    tot_p = 0.0
    for (st, mc, mw, h_cnt), pr in dp.items():
        tot_p += pr
        o = custom_end[st] if (custom_end and st in custom_end) else END[st]
        mwe = (mw | 16) if (is_last and st in on_set) else mw
        if h_cnt >= 2:
            if st in on_set:
                if h_cnt >= 3 or pr < 1e-9:
                    o = IDX['ON_P']; mc = mc | mwe; mwe = 0
                elif pr < 1e-7:
                    o = IDX['ON_P']
            else:
                o = IDX['MAX']
                if pr < 1e-6:
                    mc = mc | mwe; mwe = 0
        cs_out = cov_add_mask(COV_ZERO, mc, mwe)
        if sn in ('ON_W', 'ON_P') and h_cnt >= 1:
            agg_rehit[(o, cs_out)] += pr
            agg[(o, cs_out)] += pr
        else:
            agg_main[(o, cs_out)] += pr
            agg[(o, cs_out)] += pr
    assert abs(tot_p - 1.0) < 1e-11, f"Mass error for {sn}: {tot_p}"
    full_lst = [(o, cs, pr) for (o, cs), pr in agg.items()]
    if sn in ('ON_W', 'ON_P'):
        return full_lst, [(o, cs, pr) for (o, cs), pr in agg_main.items()], [(o, cs, pr) for (o, cs), pr in agg_rehit.items()]
    return full_lst


def build_s1_comb_sf(u, steps, is_last, cut_bit_u=None):
    """Exact post-block distribution of the ADJ1 paying donor starting at step `u`,
    with cut bit `1 << (u if cut_bit_u is None else cut_bit_u)`!"""
    bit_c = 1 << (u if cut_bit_u is None else cut_bit_u)
    if u == steps - 1:
        assert not is_last
        return [(IDX['ADJ1'], cov_add_mask(COV_ZERO, bit_c, 0), 1.0)]
    bit1 = 1 << (u + 1)
    dp = {
        ('ON_0', bit_c, 0): 0.25, ('C2_0b', bit_c | bit1, 0): 0.25,
        ('C4_0', bit_c, bit1): 0.25, ('C2_0b', bit_c, 0): 0.25,
    }
    for v in range(u + 2, steps):
        bit = 1 << v; ndp = {}
        for (st, mc, mw), pr in dp.items():
            if st == 'ON_0':
                ndp[('ON_0', mc, mw | bit)] = ndp.get(('ON_0', mc, mw | bit), 0.0) + pr * 0.5
                ndp[('C2_0b', mc | bit, mw)] = ndp.get(('C2_0b', mc | bit, mw), 0.0) + pr * 0.5
            else:
                ndp[(st, mc, mw)] = ndp.get((st, mc, mw), 0.0) + pr
        dp = ndp
    agg = defaultdict(float)
    for (st, mc, mw), pr in dp.items():
        o = END[st]
        mwe = (mw | 16) if (is_last and st == 'ON_0') else mw
        agg[(o, cov_add_mask(COV_ZERO, mc, mwe))] += pr
    return [(o, cs, pr) for (o, cs), pr in agg.items()]


CPMF_RI, CPMF_LA, ON_SPLIT_RI, ON_SPLIT_LA = {}, {}, {}, {}
for _i, _nm in enumerate(NAMES):
    _r_ri = run_pmf_1donor(_nm, 5, False)
    _r_la = run_pmf_1donor(_nm, 4, True)
    if _nm in ('ON_W', 'ON_P'):
        CPMF_RI[_i], ON_SPLIT_RI[_i] = _r_ri[0], (_r_ri[1], _r_ri[2])
        CPMF_LA[_i], ON_SPLIT_LA[_i] = _r_la[0], (_r_la[1], _r_la[2])
    else:
        CPMF_RI[_i], CPMF_LA[_i] = _r_ri, _r_la

# Verify P_ON_MAIN_UB soundness on ON_0, ON_W, ON_P, ADJ1!
P_ON_MAIN_UB = 0.032
for _sn in ('ON_0', 'ADJ1'):
    _pon = sum(pr for o, _, pr in CPMF_RI[IDX[_sn]] if o in ON_SET_IDX)
    assert _pon <= P_ON_MAIN_UB + 1e-12, f"P_ON_MAIN_UB violated by {_sn}: {_pon}"
for _sn in ('ON_W', 'ON_P'):
    _m_lst, _ = ON_SPLIT_RI[IDX[_sn]]
    _ptot = sum(pr for _, _, pr in _m_lst)
    _pon = sum(pr for o, _, pr in _m_lst if o in ON_SET_IDX) / _ptot
    assert _pon <= P_ON_MAIN_UB + 1e-12, f"P_ON_MAIN_UB violated by {_sn}: {_pon}"

CPMF_B1_FAR_FINE = run_pmf_1donor('B1F', 5, False, custom_sched=(b1f_lo, b1f_hi), custom_end={'B1F': IDX['FAR']})
CPMF_B1_FAR_COARSE = CPMF_RI[IDX['W2L']]  # d=11..15 = CodeWMeanChain.w2l!
# In b=0:
CPMF_CA = run_pmf_1donor('CA', 5, False, custom_sched=(w1a_lo, w1a_hi), custom_end={'CA': IDX['FAR']})
CPMF_C1 = run_pmf_1donor('C1', 5, False, custom_sched=(w1b1_lo, w1b1_hi), custom_end={'C1': IDX['FAR']})
CPMF_C23 = run_pmf_1donor('C23', 5, False, custom_sched=(w1c_lo, w1c_hi), custom_end={'C23': IDX['W2L']})
CPMF_C23_FAR = run_pmf_1donor('C23', 5, False, custom_sched=(w1c_lo, w1c_hi), custom_end={'C23': IDX['FAR']})
CPMF_CB_COARSE = run_pmf_1donor('CBC', 5, False, custom_sched=(w1b_lo, w1b_hi), custom_end={'CBC': IDX['FAR']})
CPMF_OT = run_pmf_1donor('OT', 5, False, custom_sched=(w2_lo, w2_hi), custom_end={'OT': IDX['FAR']})

S1_COMB_INT = [build_s1_comb_sf(u, 5, False) for u in range(5)]
S1_COMB_LA = [build_s1_comb_sf(u, 4, True) for u in range(3)]
# Shifted ADJ1 for shallow depth-1 cascades where ADJ1 starts at step u+1 (still cuts bit u!):
S1_COMB_SH1_INT = [build_s1_comb_sf(u + 1, 5, False, cut_bit_u=u) for u in range(4)] + [
    [(IDX['ON_P'], cov_add_mask(COV_ZERO, 1 << 4, 0), 1.0)]
]
S1_COMB_SH1_LA = [build_s1_comb_sf(u + 1, 4, True, cut_bit_u=u) for u in range(2)] + [[]]


def get_ring_comb_h(mode, u):
    h_far_u = b1f_hi[u] if mode == "b1" else (w2l_hi[u] if mode == "b1c" else hFAR)
    return {
        IDX['ON_0']: 0.0, IDX['FAR']: h_far_u * H3_MULT,
        IDX['S1_a']: 0.0, IDX['S1_b']: 0.0, IDX['S1_9']: 0.0,
        IDX['ON_W']: hW10 * H3_MULT, IDX['S1_W']: hW10 * H3_MULT,
        IDX['W1_a']: w1a_hi[u] * H3_MULT, IDX['W1_b']: w1b_hi[u] * H3_MULT,
        IDX['W1_W']: hW10 * H3_MULT,
        IDX['W2L']: w2l_hi[u] * H3_MULT, IDX['W2']: w2_hi[u] * H3_MULT,
        IDX['C4_1']: 0.0, IDX['C4_2']: hMAX * H3_MULT, IDX['MAX']: hMAX * H3_MULT,
        IDX['ON_P']: hMAX * H3_MULT, IDX['ADJ1']: 0.0, IDX['C4_1W']: hW10 * H3_MULT,
    }


def get_ring_next_h(mode, u):
    """Sound single-donor hazard at layer l+1 (step u+1) for shallow depth-1 cascades."""
    if u < 4:
        hn = dict(get_ring_comb_h(mode, u + 1))
        hn[IDX['ADJ1']] = hMAX * H3_MULT  # conservative on rare ADJ1
        return hn
    # u == 4: layer l+1 is step 0 of the NEXT block (mode="ri")!
    h0 = get_ring_comb_h("ri", 0)
    out = {}
    for nm in NAMES:
        si = IDX[nm]
        if nm in ('ON_0', 'S1_a', 'S1_b'): out[si] = 0.0
        elif nm == 'S1_9': out[si] = hW10 * H3_MULT
        elif nm == 'C4_1': out[si] = hMAX * H3_MULT
        elif nm == 'ADJ1': out[si] = hMAX * H3_MULT
        elif nm in ('ON_W', 'S1_W', 'W1_W', 'C4_1W'): out[si] = hW10 * H3_MULT
        elif nm in ('ON_P', 'MAX', 'C4_2'): out[si] = hMAX * H3_MULT
        else: out[si] = h0[END[nm]]
    return out


RING_H_RI = [get_ring_comb_h("ri", u) for u in range(5)]
RING_H_B1 = [get_ring_comb_h("b1", u) for u in range(5)]
RING_H_B1C = [get_ring_comb_h("b1c", u) for u in range(5)]
RING_HN_RI = [get_ring_next_h("ri", u) for u in range(5)]
RING_HN_B1 = [get_ring_next_h("b1", u) for u in range(5)]
RING_HN_B1C = [get_ring_next_h("b1c", u) for u in range(5)]

# Max future hazard over short-certificate window (layers l..l+8) for deep_casc z_eff:
DEEP_H_SLOT = {
    IDX['FAR']: hFAR * H3_MULT, IDX['W2L']: hW2 * H3_MULT,
    IDX['ON_0']: hW10 * H3_MULT, IDX['S1_a']: hW10 * H3_MULT, IDX['S1_b']: hW10 * H3_MULT, IDX['S1_9']: hW10 * H3_MULT,
    IDX['W1_a']: hW10 * H3_MULT, IDX['W1_b']: hW10 * H3_MULT, IDX['W2']: hW10 * H3_MULT,
    IDX['ON_W']: hW10 * H3_MULT, IDX['S1_W']: hW10 * H3_MULT, IDX['W1_W']: hW10 * H3_MULT, IDX['C4_1W']: hW10 * H3_MULT,
    IDX['C4_1']: hMAX * H3_MULT, IDX['C4_2']: hMAX * H3_MULT, IDX['MAX']: hMAX * H3_MULT,
    IDX['ON_P']: hMAX * H3_MULT, IDX['ADJ1']: hMAX * H3_MULT,
}

B0_H_OT = [x * H3_MULT for x in w2_hi]
B0_H_CA = [x * H3_MULT for x in w1a_hi]
B0_H_C1 = [x * H3_MULT for x in w1b1_hi]
B0_H_C23 = [x * H3_MULT for x in w1c_hi]
B0_H_CB = [x * H3_MULT for x in w1b_hi]
# Next-step hazards for b=0 shallow cascades (at u=4, layer l+1 is step 0 of b=1!):
B0_HN_OT = B0_H_OT[1:] + [b1f_hi[0] * H3_MULT]
B0_HN_CA = B0_H_CA[1:] + [b1f_hi[0] * H3_MULT]
B0_HN_C1 = B0_H_C1[1:] + [b1f_hi[0] * H3_MULT]
B0_HN_C23 = B0_H_C23[1:] + [w2l_hi[0] * H3_MULT]
B0_HN_CB = B0_H_CB[1:] + [w2l_hi[0] * H3_MULT]


def p_deep_casc_from_z(q, z_eff):
    """100% sound probability bounds (p_short_ge4, p_tail_ge11) for `extra(l,v) & ~shallow(l,v)`
    from CodeWCovFrontier.regular/tilted.
    By the mod-2203 parity + boundary-uniqueness theorem, EVERY short certificate (|c| >= 4, d <= 8)
    has AT MOST 1 donor reaching r(l_end) (<= (ON_P=1, MAX=3)), while deep tail (|c| >= 11, q >= 11)
    is bounded separately by `tailPrice(q, z_eff)`."""
    if q < 4 or z_eff <= 0.0:
        return 0.0, 0.0
    desc4_r = (q * (q - 1) * (q - 2) * (q - 3)) / (q ** 4)
    if z_eff <= 0.04:
        p_sh = desc4_r * (11.5 * (z_eff ** 4) + 3.5 * (z_eff ** 5))
    else:
        p_sh = desc4_r * 0.130 * ((z_eff / 0.225) ** 4)
    p_tail = 0.0
    if q >= 11:
        p_tail = (math.perm(q, 11) / (q ** 11)) * 0.214 * ((z_eff / 0.225) ** 11)
    return min(1.0, p_sh), min(1.0, p_tail)


# Fast 100%-exact uncapped prefix coverage engine (exact E0..Eq via ie_max_prod on _H_IE)
# Works for ALL q = 1..80 with ZERO capping on k, w, c1, c23, o, s9, sb!
_M_C23 = np.zeros((32, N_WORDS), dtype=np.float64)
_M_S678 = np.zeros((32, N_WORDS), dtype=np.float64)
_M_SB15 = np.zeros((32, N_WORDS), dtype=np.float64)
for _s in range(32):
    _m1 = 0.0 if (_s & 2) else _H_IE[:, _s & 1]
    _m2 = 0.0 if (_s & 4) else _H_IE[:, _s & 3]
    _m3 = 0.0 if (_s & 8) else _H_IE[:, _s & 7]
    _m4 = 0.0 if (_s & 16) else _H_IE[:, _s & 15]
    _M_C23[_s] = (4.0 / 6.0) * _m2 + (2.0 / 6.0) * _m3
    _M_S678[_s] = (8.0 / 14.0) * _m1 + (4.0 / 14.0) * _m2 + (2.0 / 14.0) * _m3
    _M_SB15[_s] = (8.0 / 15.0) * _m1 + (4.0 / 15.0) * _m2 + (2.0 / 15.0) * _m3 + (1.0 / 15.0) * _m4

_SUBSETS_OF = []
for _rem in range(32):
    _subs = []
    _s = _rem
    while True:
        _subs.append(_s)
        if _s == 0: break
        _s = (_s - 1) & _rem
    _SUBSETS_OF.append(tuple(_subs))


class ExactPrefixEngine:
    """Lazy vectorized exact E0..Eq prefix coverage tables (zero capping for any q <= 80!)."""
    def __init__(self, max_q):
        self.max_q = max_q
        q1 = max_q + 1
        # Precompute power matrices [s, N, m] -> shape (32, N_WORDS, q1) for instant matmul over m!
        self.p_c23 = np.ones((32, N_WORDS, q1), dtype=np.float64)
        self.p_s678 = np.ones((32, N_WORDS, q1), dtype=np.float64)
        self.p_sb15 = np.ones((32, N_WORDS, q1), dtype=np.float64)
        for m in range(1, q1):
            self.p_c23[:, :, m] = self.p_c23[:, :, m - 1] * _M_C23
            self.p_s678[:, :, m] = self.p_s678[:, :, m - 1] * _M_S678
            self.p_sb15[:, :, m] = self.p_sb15[:, :, m - 1] * _M_SB15
        # Precompute H powers for s in 0..31, k in 0..max_q (transpose [k, s, N])
        self.h_pow = np.ones((q1, 32, N_WORDS), dtype=np.float64)
        _HT = np.ascontiguousarray(_H_IE.T)
        for k in range(1, q1):
            self.h_pow[k] = self.h_pow[k - 1] * _HT
        self._c_j0f = {}
        self._c_j0c = {}
        self._c_j1 = {}
        self._c_j1s9 = {}

    def j0f_vec(self, mc_masks, k, w, caf, c1, max_c23):
        key = (mc_masks, k, w, caf, c1, max_c23)
        res = self._c_j0f.get(key)
        if res is not None: return res
        out = np.zeros(max_c23 + 1, dtype=np.float64)
        extra = (1 if caf else 0) | (2 if c1 else 0) | (16 if w else 0)
        hp_k = self.h_pow[k]; hp_w = self.h_pow[w]; hp_c1 = self.h_pow[c1]
        for mc in mc_masks:
            rem = 31 ^ (mc | extra)
            if rem == 0:
                out += 1.0
                continue
            acc = np.zeros(max_c23 + 1, dtype=np.float64)
            for s in _SUBSETS_OF[rem]:
                vec = hp_k[s]
                if w: vec = vec * hp_w[s & 15]
                if c1: vec = vec * hp_c1[s & 1]
                acc += _IE_SGN[s] * (vec @ self.p_c23[s, :, :max_c23 + 1])
            out += acc / float(N_WORDS)
        np.maximum(out, 0.0, out=out)
        self._c_j0f[key] = out
        return out

    def j0c_vec(self, mc_masks, k, w, caf, max_cb):
        key = (mc_masks, k, w, caf, max_cb)
        res = self._c_j0c.get(key)
        if res is not None: return res
        out = np.zeros(max_cb + 1, dtype=np.float64)
        extra = (1 if caf else 0) | (16 if w else 0)
        hp_k = self.h_pow[k]; hp_w = self.h_pow[w]
        for mc in mc_masks:
            rem = 31 ^ (mc | extra)
            if rem == 0:
                out += 1.0
                continue
            acc = np.zeros(max_cb + 1, dtype=np.float64)
            for s in _SUBSETS_OF[rem]:
                vec = hp_k[s]
                if w: vec = vec * hp_w[s & 15]
                acc += _IE_SGN[s] * (vec @ self.p_s678[s, :, :max_cb + 1])
            out += acc / float(N_WORDS)
        np.maximum(out, 0.0, out=out)
        self._c_j0c[key] = out
        return out

    def j1_vec(self, mc_masks, o, saf, max_sb):
        key = (mc_masks, o, saf, max_sb)
        res = self._c_j1.get(key)
        if res is not None: return res
        out = np.zeros(max_sb + 1, dtype=np.float64)
        extra = 1 if saf else 0
        hp_o = self.h_pow[o]
        for mc in mc_masks:
            rem = 31 ^ (mc | extra)
            if rem == 0:
                out += 1.0
                continue
            acc = np.zeros(max_sb + 1, dtype=np.float64)
            for s in _SUBSETS_OF[rem]:
                acc += _IE_SGN[s] * (hp_o[s] @ self.p_sb15[s, :, :max_sb + 1])
            out += acc / float(N_WORDS)
        np.maximum(out, 0.0, out=out)
        self._c_j1[key] = out
        return out

    def j1s9_vec(self, mc_masks, o, s9, saf, max_s678):
        key = (mc_masks, o, s9, saf, max_s678)
        res = self._c_j1s9.get(key)
        if res is not None: return res
        out = np.zeros(max_s678 + 1, dtype=np.float64)
        extra = (1 if saf else 0) | (16 if s9 else 0)
        hp_o = self.h_pow[o]; hp_9 = self.h_pow[s9]
        for mc in mc_masks:
            rem = 31 ^ (mc | extra)
            if rem == 0:
                out += 1.0
                continue
            acc = np.zeros(max_s678 + 1, dtype=np.float64)
            for s in _SUBSETS_OF[rem]:
                vec = hp_o[s]
                if s9: vec = vec * hp_9[s & 15]
                acc += _IE_SGN[s] * (vec @ self.p_s678[s, :, :max_s678 + 1])
            out += acc / float(N_WORDS)
        np.maximum(out, 0.0, out=out)
        self._c_j1s9[key] = out
        return out


_EXACT_PREF_ENGINE = None
def get_exact_prefix_engine(q_need):
    global _EXACT_PREF_ENGINE
    if _EXACT_PREF_ENGINE is None or _EXACT_PREF_ENGINE.max_q < q_need:
        _EXACT_PREF_ENGINE = ExactPrefixEngine(max(q_need, 36))
    return _EXACT_PREF_ENGINE


COMB = [[math.comb(n, k) if k <= n else 0 for k in range(85)] for n in range(85)]
FACT = [math.factorial(n) for n in range(85)]


def make_state_space(q, tier_cfg=None, use_s19=False):
    if tier_cfg is None:
        tier_cfg = default_params_for_q(q)[2]
    kon = min(q, tier_cfg["kon"])
    cap_pure = tier_cfg["cap_pure"]
    cap_mix = tier_cfg["cap_mix"]
    cap_t2 = tier_cfg["cap_t2"]
    cap_c4 = tier_cfg["cap_c4"]
    cap_adj = tier_cfg["cap_adj"]
    cap_max = tier_cfg["cap_max"]
    keep_w2l = tier_cfg["keep_w2l"]
    noW_cap = tier_cfg.get("noW_cap", 2)
    nsW_c4 = tier_cfg.get("nsW_c4", 3)
    cap_mix_hi = tier_cfg.get("cap_mix_hi", min(cap_mix, 2))

    def mk(**kw):
        arr = [0] * NSLOT
        for k, v in kw.items(): arr[RING_NAMES.index(k)] = v
        return tuple(arr)

    states, seen = [], set()
    def add_s(t):
        if sum(t) <= q and t not in seen: seen.add(t); states.append(t)

    # Tier 1: pure clean states (exact CodeWMeanChain 17-state, plus optional S1_9)
    for no0 in range(kon + 1):
        rem = min(q - no0, cap_pure if no0 <= 2 else min(cap_pure, 1))
        for sa in range(rem + 1):
            for sb in range(rem - sa + 1):
                for wa in range(rem - sa - sb + 1):
                    for wb in range(rem - sa - sb - wa + 1):
                        r2 = rem - sa - sb - wa - wb
                        if keep_w2l:
                            for w2l in range(r2 + 1):
                                for w2 in range(r2 - w2l + 1):
                                    add_s(mk(ON_0=no0, S1_a=sa, S1_b=sb, W1_a=wa, W1_b=wb, W2L=w2l, W2=w2))
                        else:
                            for w2 in range(r2 + 1):
                                add_s(mk(ON_0=no0, S1_a=sa, S1_b=sb, W1_a=wa, W1_b=wb, W2=w2))
        if use_s19:
            rem9 = min(q - no0, cap_pure if no0 <= 2 else 1)
            for s9 in range(1, rem9 + 1):
                for wa in range(rem9 - s9 + 1):
                    for wb in range(rem9 - s9 - wa + 1):
                        r2 = rem9 - s9 - wa - wb
                        if keep_w2l:
                            for w2l in range(r2 + 1):
                                for w2 in range(r2 - w2l + 1):
                                    add_s(mk(ON_0=no0, S1_9=s9, W1_a=wa, W1_b=wb, W2L=w2l, W2=w2))
                        else:
                            for w2 in range(r2 + 1):
                                add_s(mk(ON_0=no0, S1_9=s9, W1_a=wa, W1_b=wb, W2=w2))

    # Tier 1b: compact pure S1_b/W1_b/W2 + S1_b/W1_W cooling (NEVER promote zero-hazard S1_b -> S1_W!)
    for no0 in range(min(q, 2) + 1):
        rem_b = min(q - no0, 2 if cap_pure <= 1 else 3)
        for sb in range(rem_b + 1):
            for wb in range(rem_b - sb + 1):
                for w2 in range(rem_b - sb - wb + 1):
                    add_s(mk(ON_0=no0, S1_b=sb, W1_b=wb, W2=w2))
        for sb in range(1, min(q - no0, 2) + 1):
            for wW in range(1, min(q - no0 - sb, min(cap_t2, 5) - sb) + 1):
                add_s(mk(ON_0=no0, S1_b=sb, W1_W=wW))
    for no0 in range(min(q, kon) + 1):
        for cnt in range(1, min(q - no0, cap_t2) + 1):
            add_s(mk(ON_0=no0, S1_b=cnt))
            add_s(mk(ON_0=no0, W1_b=cnt))

    # Tier 2a: mixed ON_0/ON_W with S1_W/W1_W/W2
    for no0 in range(min(q, kon) + 1):
        for noW in range(min(q - no0, kon - no0, noW_cap) + 1):
            rem = min(q - no0 - noW, cap_mix if (no0 + noW) <= 2 else cap_mix_hi)
            for nsW in range(rem + 1):
                for wW in range(rem - nsW + 1):
                    for w2 in range(rem - nsW - wW + 1):
                        add_s(mk(ON_0=no0, ON_W=noW, S1_W=nsW, W1_W=wW, W2=w2))

    # Tier 2a+: compact 2-slot (S1_W, W1_W) cooling (prevents W1_W/W2 resetting to S1_W!)
    for no0 in range(min(q, 2) + 1):
        for nsW in range(1, min(q - no0, 3) + 1):
            for wW in range(1, min(q - no0 - nsW, min(cap_t2, 8) - nsW) + 1):
                add_s(mk(ON_0=no0, S1_W=nsW, W1_W=wW))
    for noW in range(1, min(q, 2) + 1):
        for nsW in range(1, min(q - noW, 2) + 1):
            for wW in range(1, min(q - noW - nsW, min(cap_t2, 5) - nsW) + 1):
                add_s(mk(ON_W=noW, S1_W=nsW, W1_W=wW))

    # Tier 2b: lumped ON_0, ON_W, and (ON_0=1,ON_W=1) with single-bucket cooling counts
    for no0 in range(min(q, max(kon, 3)) + 1):
        cm_t = cap_t2 if no0 <= kon else min(cap_t2, 2)
        for cnt in range(min(q - no0, cm_t) + 1):
            add_s(mk(ON_0=no0, S1_W=cnt))
            add_s(mk(ON_0=no0, W1_W=cnt))
            add_s(mk(ON_0=no0, W2=cnt))
    for noW in range(min(q, max(kon, 3)) + 1):
        cm_t = cap_t2 if noW <= kon else min(cap_t2, 3)
        for cnt in range(min(q - noW, cm_t) + 1):
            add_s(mk(ON_W=noW, S1_W=cnt))
            add_s(mk(ON_W=noW, W1_W=cnt))
            add_s(mk(ON_W=noW, W2=cnt))
    if q >= 2:
        for cnt in range(min(q - 2, cap_t2) + 1):
            add_s(mk(ON_0=1, ON_W=1, S1_W=cnt))
            add_s(mk(ON_0=1, ON_W=1, W1_W=cnt))
            add_s(mk(ON_0=1, ON_W=1, W2=cnt))

    # C4 states
    for no0 in range(min(q, 2) + 1):
        for wW in range(1, min(q - no0, nsW_c4) + 1):
            add_s(mk(ON_0=no0, W1_W=wW, C4_1=1))
            add_s(mk(ON_W=no0, W1_W=wW, C4_1W=1))
            if no0 <= 1:
                add_s(mk(ON_0=no0, W1_W=wW, C4_2=1))
        for nsW in range(min(q - no0, nsW_c4) + 1):
            for c1 in range(min(q - no0 - nsW, cap_c4) + 1):
                for c2 in range(min(q - no0 - nsW - c1, cap_c4 - c1) + 1):
                    if c1 + c2 > 0:
                        add_s(mk(ON_0=no0, S1_W=nsW, C4_1=c1, C4_2=c2))
                        add_s(mk(ON_W=no0, S1_W=nsW, C4_1=c1, C4_2=c2))
                        if c1 > 0:
                            add_s(mk(ON_W=no0, S1_W=nsW, C4_1W=c1, C4_2=c2))

    # ADJ1 states
    if cap_adj >= 1 and q >= 1:
        for no0 in range(min(q - 1, 2) + 1):
            for nsW in range(min(q - 1 - no0, 2) + 1):
                for c1 in range(min(q - 1 - no0 - nsW, 1) + 1):
                    add_s(mk(ON_0=no0, S1_W=nsW, ADJ1=1, C4_1=c1))
                    add_s(mk(ON_W=no0, S1_W=nsW, ADJ1=1, C4_1=c1))
                    if c1 > 0:
                        add_s(mk(ON_W=no0, S1_W=nsW, ADJ1=1, C4_1W=c1))

    # Tier 3: MAX / ON_P with sparse ladder up to q - noP (eliminates MAX=cap_max+1 -> MAX=q cliff!)
    def max_ladder(rem_q, dense_cap):
        vals = list(range(0, min(rem_q, dense_cap) + 1))
        m_cur = dense_cap
        step = 2
        while m_cur < rem_q:
            m_cur = min(rem_q, m_cur + step)
            vals.append(m_cur)
            if m_cur >= dense_cap + 8: step = 4
            if m_cur >= dense_cap + 24: step = 8
        return vals

    t3_ladders = {}
    for noP in range(min(q, max(kon + 1, 7)) + 1):
        cm_p = cap_max if noP <= 2 else min(cap_max, 6)
        lad = max_ladder(q - noP, cm_p)
        t3_ladders[noP] = lad
        for nm in lad:
            add_s(mk(MAX=nm, ON_P=noP))
    for noP in range(q + 1):
        add_s(mk(MAX=q - noP, ON_P=noP))

    t3_snap = {}
    for noP in range(q + 1):
        lad = t3_ladders.get(noP, [q - noP])
        sn = [0] * (q - noP + 1)
        pos = 0
        for m_val in range(q - noP + 1):
            while pos < len(lad) - 1 and lad[pos] < m_val:
                pos += 1
            sn[m_val] = lad[pos]
        t3_snap[noP] = sn

    idx_of = {st: i for i, st in enumerate(states)}

    def proj(t):
        if t in idx_of: return t
        no0, sa, sb, noW, nsW, wa, wb, wW, w2l, w2, c1, c2, nm, noP, nadj, c1W, s9 = t
        # Note DomLe: S1_9 <= W1_b <= W1_W <= S1_W <= MAX; W2L <= W2 <= W1_W <= S1_W <= MAX;
        #             S1_a, S1_b <= S1_W <= MAX; W1_a, W1_b <= W1_W <= S1_W <= MAX; ON_0 <= ON_W <= ON_P; ADJ1 <= ON_P!
        tot_s = sa + sb + nsW
        tot_w1 = wa + wb + s9 + wW
        tot_w2 = w2l + w2
        tot_c1 = c1 + c1W
        tot_c = tot_c1 + c2
        if nm == 0 and noP == 0:
            if nadj == 1 and c2 == 0 and tot_c1 <= 1 and no0 + noW <= 2:
                sw_all = tot_s + tot_w1 + tot_w2
                if noW == 0 and c1W == 0:
                    c = mk(ON_0=no0, S1_W=sw_all, ADJ1=1, C4_1=c1)
                    if c in idx_of: return c
                if c1W == 0:
                    c = mk(ON_W=no0 + noW, S1_W=sw_all, ADJ1=1, C4_1=c1)
                    if c in idx_of: return c
                c = mk(ON_W=no0 + noW, S1_W=sw_all, ADJ1=1, C4_1W=tot_c1)
                if c in idx_of: return c
            if nadj == 0:
                if tot_c == 0:
                    if noW == 0 and nsW == 0 and wW == 0:
                        if s9 > 0 and sa == 0 and sb == 0:
                            c = mk(ON_0=no0, S1_9=s9, W1_a=wa, W1_b=wb, W2=tot_w2)
                            if c in idx_of: return c
                        c = mk(ON_0=no0, S1_a=sa, S1_b=sb, W1_a=wa, W1_b=wb + s9, W2L=w2l, W2=w2)
                        if c in idx_of: return c
                        c = mk(ON_0=no0, S1_a=sa, S1_b=sb, W1_a=wa, W1_b=wb + s9, W2=tot_w2)
                        if c in idx_of: return c
                        if sa == 0:
                            c = mk(ON_0=no0, S1_b=sb, W1_W=tot_w1 + tot_w2)
                            if c in idx_of: return c
                        elif sb == 0:
                            c = mk(ON_0=no0, S1_a=sa, W1_W=tot_w1 + tot_w2)
                            if c in idx_of: return c
                    if noW == 0 and sb > 0 and tot_w1 == 0 and tot_w2 == 0:
                        c = mk(ON_0=no0, S1_b=sb, S1_W=sa + nsW)
                        if c in idx_of: return c
                    if noW == 0 and sa == 0 and nsW == 0 and sb > 0:
                        c = mk(ON_0=no0, S1_b=sb, W1_W=tot_w1 + tot_w2)
                        if c in idx_of: return c
                    for c in (
                        mk(ON_0=no0, ON_W=noW, S1_W=tot_s, W1_W=tot_w1, W2=tot_w2),
                        mk(ON_0=no0, ON_W=noW, S1_W=tot_s, W1_W=tot_w1 + tot_w2),
                        mk(ON_W=no0 + noW, S1_W=tot_s, W1_W=tot_w1, W2=tot_w2),
                        mk(ON_W=no0 + noW, S1_W=tot_s, W1_W=tot_w1 + tot_w2),
                        mk(ON_0=no0, ON_W=noW, S1_W=tot_s + tot_w1 + tot_w2),
                        mk(ON_W=no0 + noW, S1_W=tot_s + tot_w1 + tot_w2),
                    ):
                        if c in idx_of: return c
                elif tot_c <= cap_c4 and no0 + noW <= 3:
                    sw_all = tot_s + tot_w1 + tot_w2
                    if c1W == 0 and noW == 0:
                        if sa == 0 and nsW == 0 and tot_w1 == 0 and tot_w2 == 0 and sb > 0:
                            c = mk(ON_0=no0, S1_b=sb, C4_1=c1, C4_2=c2)
                            if c in idx_of: return c
                        if tot_s == 0:
                            c = mk(ON_0=no0, W1_W=tot_w1 + tot_w2, C4_1=c1, C4_2=c2)
                            if c in idx_of: return c
                        c = mk(ON_0=no0, S1_W=sw_all, C4_1=c1, C4_2=c2)
                        if c in idx_of: return c
                    if tot_s == 0:
                        c = mk(ON_W=no0 + noW, W1_W=tot_w1 + tot_w2, C4_1W=tot_c1, C4_2=c2)
                        if c in idx_of: return c
                    if c1W == 0:
                        c = mk(ON_W=no0 + noW, S1_W=sw_all, C4_1=c1, C4_2=c2)
                        if c in idx_of: return c
                    c = mk(ON_W=no0 + noW, S1_W=sw_all, C4_1W=tot_c1, C4_2=c2)
                    if c in idx_of: return c
        on_all = min(q, no0 + noW + noP + nadj)
        m_all = min(q - on_all, tot_s + tot_w1 + tot_w2 + tot_c + nm)
        return mk(MAX=t3_snap[on_all][m_all], ON_P=on_all)

    return states, idx_of, proj, mk


def drop_k_sound(t, q, k_drop, mk):
    """100% sound conservative drop of `k_drop` donors (weakest DomLe first, preserving
    individual slots whenever not dropped; incomparable slots only promoted if dropped)."""
    no0, sa, sb, noW, nsW, wa, wb, wW, w2l, w2, c1, c2, nm, noP, nadj, c1W, s9 = t
    nf = q - sum(t)
    # Chain of active states (weakest to strongest):
    # Note FAR <= W2L <= W2 <= W1_W <= S1_W <= MAX <= ON_P; W1_a, W1_b <= W1_W!
    # If nf >= k_drop, we drop ONLY from nf, leaving EVERY non-FAR slot untouched (exact!).
    if nf >= k_drop:
        return t, nf - k_drop
    # Otherwise drop all nf, then drop along DomLe chain (promoting incomparable W1_a/W1_b only if needed):
    rem = k_drop - nf
    nf_r = 0
    arr = [w2l, w2, wa + wb + wW, nsW, c1W, c2, nm, noW + noP]
    # Note: if we didn't even reach index 2 (wa+wb+wW) and rem == 0, keep wa, wb, wW separate!
    w2l_r = w2l; w2_r = w2; wa_r = wa; wb_r = wb; wW_r = wW
    nsW_r = nsW; c1W_r = c1W; c2_r = c2; nm_r = nm; noW_r = noW; noP_r = noP
    take = min(w2l_r, rem); w2l_r -= take; rem -= take
    take = min(w2_r, rem); w2_r -= take; rem -= take
    if rem > 0:
        tot_w1 = wa_r + wb_r + wW_r
        take = min(tot_w1, rem); tot_w1 -= take; rem -= take
        wa_r = 0; wb_r = 0; wW_r = tot_w1  # sound upper bound W1_a, W1_b <= W1_W
    take = min(nsW_r, rem); nsW_r -= take; rem -= take
    take = min(c1W_r, rem); c1W_r -= take; rem -= take
    take = min(c2_r, rem); c2_r -= take; rem -= take
    take = min(nm_r, rem); nm_r -= take; rem -= take
    if rem > 0:
        tot_onw = noW_r + noP_r
        take = min(tot_onw, rem); tot_onw -= take; rem -= take
        noW_r = 0; noP_r = tot_onw
    s9_r, sa_r, sb_r, c1_r, no0_r, nadj_r = s9, sa, sb, c1, no0, nadj
    for nm_idx in range(6):
        if rem == 0: break
        if nm_idx == 0: take = min(s9_r, rem); s9_r -= take; rem -= take
        elif nm_idx == 1: take = min(sa_r, rem); sa_r -= take; rem -= take
        elif nm_idx == 2: take = min(sb_r, rem); sb_r -= take; rem -= take
        elif nm_idx == 3: take = min(c1_r, rem); c1_r -= take; rem -= take
        elif nm_idx == 4: take = min(no0_r, rem); no0_r -= take; rem -= take
        elif nm_idx == 5: take = min(nadj_r, rem); nadj_r -= take; rem -= take
    return mk(
        ON_0=no0_r, S1_a=sa_r, S1_b=sb_r, S1_9=s9_r, ON_W=noW_r, S1_W=nsW_r,
        W1_a=wa_r, W1_b=wb_r, W1_W=wW_r, W2L=w2l_r, W2=w2_r,
        C4_1=c1_r, C4_1W=c1W_r, C4_2=c2_r, MAX=nm_r, ON_P=noP_r, ADJ1=nadj_r,
    ), nf_r


OFFPATH_SLOTS = (
    (S_S1W, IDX['S1_W']), (S_W1A, IDX['W1_a']), (S_W1B, IDX['W1_b']),
    (S_W1W, IDX['W1_W']), (S_W2L, IDX['W2L']), (S_W2, IDX['W2']),
    (S_C41W, IDX['C4_1W']), (S_C42, IDX['C4_2']), (S_MAX, IDX['MAX']),
)
PROMO_HI = {
    IDX['ON_0']: IDX['ON_W'], IDX['S1_a']: IDX['S1_W'],
    IDX['S1_b']: IDX['S1_W'], IDX['S1_9']: IDX['S1_W'], IDX['C4_1']: IDX['C4_1W'],
}


def compress_hi_lst(lst, to_t3=False):
    """100% sound outcome-state compression (ONLY used at k>=2 non-FAR or k>=3 FAR):
    - `to_t3=False`: promotes `o` up DomLe (`PROMO_HI` / `ON_P,MAX`); keeps `cs` EXACT for
      all `pr >= 1e-9` (never promotes `mw -> mc` on `pr >= 1e-9`!).
    - `to_t3=True` (k>=3 non-FAR or k>=4 FAR): promotes `o -> ON_P/MAX`, `cs -> cov_to_many(cs)`
      (keeping `E1` exact!), only collapsing `pr < 1e-9` (ON) / `pr < 1e-7` (non-ON)."""
    agg = defaultdict(float)
    for o, cs, pr in lst:
        is_on = (o in ON_SET_IDX)
        if to_t3:
            o2 = IDX['ON_P'] if is_on else IDX['MAX']
            if pr < (1e-9 if is_on else 1e-7):
                cs2 = (0, cov_mask(cs))
            else:
                cs2 = cov_to_many(cs)
        else:
            if pr < 1e-9:
                o2 = IDX['ON_P'] if is_on else IDX['MAX']
                cs2 = (0, cov_mask(cs))
            elif pr < (1e-9 if is_on else 1e-6):
                o2 = IDX['ON_P'] if is_on else IDX['MAX']
                cs2 = cs
            else:
                o2 = PROMO_HI.get(o, o)
                cs2 = cs
        agg[(o2, cs2)] += pr
    return [(o, cs, pr) for (o, cs), pr in agg.items()]


def eval_q_complete(q, k_hit=4, k_hit_max=5, tier_cfg=None, include_comb=True,
                    return_y=False, use_s19=False, exact_prefix=False, c23_to_far=None, diag=False):
    t0 = time.time()
    if tier_cfg is None:
        tier_cfg = default_params_for_q(q)[2]
    cap_max_cfg = tier_cfg["cap_max"]
    states, idx_of, proj, mk = make_state_space(q, tier_cfg=tier_cfg, use_s19=use_s19)
    N_st = len(states)
    proj_cache = {}
    def proj_c(t):
        res = proj_cache.get(t)
        if res is None:
            res = proj(t); proj_cache[t] = res
        return res

    add_proj_mat = np.empty((N_st, N_st), dtype=np.int32)
    for i1, s1 in enumerate(states):
        for i2, s2 in enumerate(states):
            add_proj_mat[i1, i2] = idx_of[proj_c(tuple(s1[j] + s2[j] for j in range(NSLOT)))]
    add_proj_list = add_proj_mat.tolist()

    # Precompute tier-3 collapse index for every state and fast 2D lookup t3_idx[nu][nm]
    t3_of_idx = np.empty(N_st, dtype=np.int32)
    for i, st in enumerate(states):
        on1 = min(q, st[S_ON0] + st[S_ONW] + st[S_ONP] + st[S_ADJ])
        m1 = sum(st) - on1
        t3_of_idx[i] = idx_of[proj_c(mk(MAX=m1, ON_P=on1))]
    t3_list = t3_of_idx.tolist()
    t3_idx = [[idx_of[proj_c(mk(MAX=min(q - nu, nm), ON_P=nu))] for nm in range(q - nu + 1)] for nu in range(q + 1)]

    cm_cache = {}
    def cm_c(cs1, cs2):
        if cs1 == COV_ZERO: return cs2
        if cs2 == COV_ZERO: return cs1
        k = (cs1, cs2) if cs1 <= cs2 else (cs2, cs1)
        r = cm_cache.get(k)
        if r is None:
            r = cov_merge(cs1, cs2)
            cm_cache[k] = r
        return r

    def split_stay_leave(lst, stay_idx):
        p_stay = 0.0; lv = []
        for o, cs, pr in lst:
            if o == stay_idx and cs == COV_ZERO: p_stay += pr
            else: lv.append((o, cs, pr))
        p_lv = max(0.0, 1.0 - p_stay)
        p_og = sum(pr for o, _, pr in lv if o in ON_SET_IDX) / p_lv if p_lv > 0.0 else 0.0
        return p_stay, p_lv, p_og, lv, compress_hi_lst(lv, to_t3=False), compress_hi_lst(lv, to_t3=True)

    z_idx = idx_of[Z_ST]

    def compress_dist_sound(d, is_last, force_t3=False, pr_thr=1e-12, force_many=False):
        """100% sound compression of a `(st_idx, cs) -> pr` dict:
        NEVER promotes `mw -> mc`, NEVER preserves-violates E1, and NEVER promotes
        normal entries to Tier-3 (`ON_P/MAX`) based on unscaled `pr` (in `far_pows[3]`,
        total mass is `p_lv^3 ~ 1e-7` so an unscaled `pr < 1e-8` threshold previously
        promoted 99.99% of `far_pows[3]` straight to `ON_P/MAX`!)."""
        if is_last:
            if not (force_t3 or force_many):
                return d
            out = {}
            for (_, cs), pr in d.items():
                kk = (z_idx, cov_to_many(cs))
                out[kk] = out.get(kk, 0.0) + pr
            return out
        if force_t3:
            out = {}
            for (si, cs), pr in d.items():
                kk = (t3_list[si], cov_to_many(cs))
                out[kk] = out.get(kk, 0.0) + pr
            return out
        if force_many:
            out = {}
            for (si, cs), pr in d.items():
                kk = (si, cov_to_many(cs))
                out[kk] = out.get(kk, 0.0) + pr
            return out
        return d

    def build_powers_idx(lst, lst_hi, lst_t3, max_k, is_last=False, hi_from=3, t3_from=4, cut_from=99):
        def to_grouped(l):
            g = defaultdict(dict)
            for o, cs, pr in l:
                if is_last or o not in SLOT: si = z_idx
                else:
                    sl = SLOT[o]
                    si = idx_of[proj_c(Z_ST[:sl] + (1,) + Z_ST[sl + 1:])]
                gd = g[cs]; gd[si] = gd.get(si, 0.0) + pr
            return {cs: list(gd.items()) for cs, gd in g.items()}
        g1 = to_grouped(lst)
        g2 = to_grouped(lst_hi)
        g3 = to_grouped(lst_t3)
        powers = [{(z_idx, COV_ZERO): 1.0}]
        for k in range(1, max_k + 1):
            prev = powers[-1]
            use = g1 if k < hi_from else (g2 if k < t3_from else g3)
            nxt = {}
            if is_last:
                if k >= cut_from:
                    p_agg = {}
                    for (_, cs1), pr1 in prev.items():
                        c1 = (0, cov_mask(cs1)); p_agg[c1] = p_agg.get(c1, 0.0) + pr1
                    u_agg = {}
                    for cs2, l2 in use.items():
                        c2 = (0, cov_mask(cs2)); u_agg[c2] = u_agg.get(c2, 0.0) + sum(pr2 for _, pr2 in l2)
                    for (_, m1), pr1 in p_agg.items():
                        for (_, m2), s2 in u_agg.items():
                            kk = (z_idx, (0, m1 | m2))
                            nxt[kk] = nxt.get(kk, 0.0) + pr1 * s2
                elif k >= t3_from:
                    p_agg = {}
                    for (_, cs1), pr1 in prev.items():
                        c1 = cov_to_many(cs1); p_agg[c1] = p_agg.get(c1, 0.0) + pr1
                    u_agg = {}
                    for cs2, l2 in use.items():
                        c2 = cov_to_many(cs2); u_agg[c2] = u_agg.get(c2, 0.0) + sum(pr2 for _, pr2 in l2)
                    for cs1, pr1 in p_agg.items():
                        for cs2, s2 in u_agg.items():
                            kk = (z_idx, cov_to_many(cm_c(cs1, cs2)))
                            nxt[kk] = nxt.get(kk, 0.0) + pr1 * s2
                else:
                    use_s = [(cs2, sum(pr2 for _, pr2 in l2)) for cs2, l2 in use.items()]
                    for (_, cs1), pr1 in prev.items():
                        for cs2, s2 in use_s:
                            kk = (z_idx, cm_c(cs1, cs2))
                            nxt[kk] = nxt.get(kk, 0.0) + pr1 * s2
            else:
                gp = defaultdict(dict)
                if k >= cut_from:
                    for (i1, cs1), pr1 in prev.items():
                        c1 = cov_mask(cs1); ti1 = t3_list[i1]
                        gd = gp[c1]; gd[ti1] = gd.get(ti1, 0.0) + pr1
                    gu = defaultdict(dict)
                    for cs2, l2 in use.items():
                        c2 = cov_mask(cs2); gd = gu[c2]
                        for i2, pr2 in l2:
                            ti2 = t3_list[i2]; gd[ti2] = gd.get(ti2, 0.0) + pr2
                    for m1, d1_s in gp.items():
                        l1 = list(d1_s.items())
                        for m2, d2_s in gu.items():
                            csm = (0, m1 | m2)
                            l2 = list(d2_s.items())
                            for i1, pr1 in l1:
                                row_ap = add_proj_list[i1]
                                for i2, pr2 in l2:
                                    kk = (t3_list[row_ap[i2]], csm)
                                    nxt[kk] = nxt.get(kk, 0.0) + pr1 * pr2
                elif k >= t3_from:
                    for (i1, cs1), pr1 in prev.items():
                        c1 = cov_to_many(cs1); ti1 = t3_list[i1]
                        gd = gp[c1]; gd[ti1] = gd.get(ti1, 0.0) + pr1
                    gu = defaultdict(dict)
                    for cs2, l2 in use.items():
                        c2 = cov_to_many(cs2); gd = gu[c2]
                        for i2, pr2 in l2:
                            ti2 = t3_list[i2]; gd[ti2] = gd.get(ti2, 0.0) + pr2
                    for cs1, d1_s in gp.items():
                        l1 = list(d1_s.items())
                        for cs2, d2_s in gu.items():
                            csm = cov_to_many(cm_c(cs1, cs2))
                            l2 = list(d2_s.items())
                            for i1, pr1 in l1:
                                row_ap = add_proj_list[i1]
                                for i2, pr2 in l2:
                                    kk = (t3_list[row_ap[i2]], csm)
                                    nxt[kk] = nxt.get(kk, 0.0) + pr1 * pr2
                else:
                    for (i1, cs1), pr1 in prev.items():
                        gd = gp[cs1]; gd[i1] = gd.get(i1, 0.0) + pr1
                    for cs1, d1_s in gp.items():
                        l1 = list(d1_s.items())
                        for cs2, l2 in use.items():
                            csm = cm_c(cs1, cs2)
                            for i1, pr1 in l1:
                                row_ap = add_proj_list[i1]
                                for i2, pr2 in l2:
                                    kk = (row_ap[i2], csm)
                                    nxt[kk] = nxt.get(kk, 0.0) + pr1 * pr2
            powers.append(nxt)
        return powers

    def on_surv_dist(son):
        q1 = 1.0 - P_ON_MAIN_UB
        return [(k, COMB[son][k] * (P_ON_MAIN_UB ** k) * (q1 ** (son - k))) for k in range(son + 1)]

    def poiss_bin_tail(groups, cap_k):
        dp = {(0, 0): 1.0}
        for cnt, plv, pog in groups:
            if cnt == 0 or plv == 0.0: continue
            g_dist = []
            for k in range(cnt + 1):
                pk = COMB[cnt][k] * (plv ** k) * ((1.0 - plv) ** (cnt - k))
                if pk < 1e-42 and k > cap_k + 2: break
                if pk == 0.0: continue
                for ko in range(k + 1):
                    pko = pk * COMB[k][ko] * (pog ** ko) * ((1.0 - pog) ** (k - ko))
                    if pko > 0.0: g_dist.append((k, ko, pko))
            ndp = defaultdict(float)
            for (kt, kon0), pr0 in dp.items():
                for k, ko, pko in g_dist:
                    ndp[(cap_k + 1 if kt + k > cap_k else kt + k, kon0 + ko)] += pr0 * pko
            dp = ndp
        out = defaultdict(float)
        for (kt, kon0), pr in dp.items():
            if kt > cap_k: out[kon0] += pr
        return dict(out)

    def poiss_bin_tail_km(groups, cap_k, cap_m):
        """100% sound tail distribution returning `{(km_clamped, k_on): prob}` for `sum k_g > cap_k`,
        where `km = sum(k_g - ko_g)` is clamped at `cap_m + 1` so untouched FAR donors STAY FAR!"""
        dp = {(0, 0, 0): 1.0}
        for cnt, plv, pog in groups:
            if cnt == 0 or plv == 0.0: continue
            g_dist = []
            for k in range(cnt + 1):
                pk = COMB[cnt][k] * (plv ** k) * ((1.0 - plv) ** (cnt - k))
                if pk < 1e-45 and k > cap_k + 4: break
                if pk == 0.0: continue
                for ko in range(k + 1):
                    pko = pk * COMB[k][ko] * (pog ** ko) * ((1.0 - pog) ** (k - ko))
                    if pko > 0.0: g_dist.append((k, k - ko, ko, pko))
            ndp = defaultdict(float)
            for (kt, km0, kon0), pr0 in dp.items():
                for k, km, ko, pko in g_dist:
                    nkt = cap_k + 1 if kt + k > cap_k else kt + k
                    nkm = cap_m + 1 if km0 + km > cap_m else km0 + km
                    ndp[(nkt, nkm, kon0 + ko)] += pr0 * pko
            dp = ndp
        out = defaultdict(float)
        for (kt, km0, kon0), pr in dp.items():
            if kt > cap_k: out[(km0, kon0)] += pr
        return dict(out)

    def poiss_bin_all_km(groups, cap_m):
        """Exact `{(km_clamped, k_on): prob}` across all hit counts `k >= 0` (untouched FAR stay FAR)."""
        dp = {(0, 0): 1.0}
        for cnt, plv, pog in groups:
            if cnt == 0 or plv == 0.0: continue
            g_dist = []
            for k in range(cnt + 1):
                pk = COMB[cnt][k] * (plv ** k) * ((1.0 - plv) ** (cnt - k))
                if pk < 1e-45 and k > cap_m + 4: break
                if pk == 0.0: continue
                for ko in range(k + 1):
                    pko = pk * COMB[k][ko] * (pog ** ko) * ((1.0 - pog) ** (k - ko))
                    if pko > 0.0: g_dist.append((k - ko, ko, pko))
            ndp = defaultdict(float)
            for (km0, kon0), pr0 in dp.items():
                for km, ko, pko in g_dist:
                    nkm = cap_m + 1 if km0 + km > cap_m else km0 + km
                    ndp[(nkm, kon0 + ko)] += pr0 * pko
            dp = ndp
        return dict(dp)

    def poiss_bin_all_on(groups):
        dp = {0: 1.0}
        for cnt, plv, pog in groups:
            p_on = plv * pog
            if cnt == 0 or p_on == 0.0: continue
            ndp = defaultdict(float)
            for a, pa in dp.items():
                for k in range(cnt + 1):
                    pk = COMB[cnt][k] * (p_on ** k) * ((1.0 - p_on) ** (cnt - k))
                    if pk < 1e-45 and k > 12: break
                    if pk > 0.0: ndp[a + k] += pa * pk
            dp = ndp
        return dict(dp)

    def convolve_on_dists(d1, d2):
        out = defaultdict(float)
        for a, pa in d1.items():
            for b, pb in d2.items():
                out[a + b] += pa * pb
        return dict(out)

    P_ONP_END = sum(pr for o, _, pr in CPMF_RI[IDX['ON_P']] if o == IDX['ON_P'])
    P_MAX_ONP = sum(pr for o, _, pr in CPMF_RI[IDX['MAX']] if o == IDX['ON_P'])
    assert P_MAX_ONP <= P_ON_MAIN_UB + 1e-12

    def fast_tier3_high_onp(noP, nm, nf, far_plv, far_pog, ex_on=0, ex_max=0):
        """100% sound exact-marginal Tier-3 transition (cov_val <= 1.0) preserving untouched FAR donors!"""
        # ON_P: ko_p stay ON_P, noP - ko_p drop to MAX
        # MAX:  ko_m hit ON_P, nm - ko_m stay MAX
        # FAR:  (km_f, ko_f) from poiss_bin_all_km; remaining nf - km_f - ko_f STAY FAR!
        dp_pm = defaultdict(float)
        for ko_p in range(noP + 1):
            p_p = COMB[noP][ko_p] * (P_ONP_END ** ko_p) * ((1.0 - P_ONP_END) ** (noP - ko_p))
            if p_p == 0.0: continue
            for ko_m in range(nm + 1):
                p_m = COMB[nm][ko_m] * (P_MAX_ONP ** ko_m) * ((1.0 - P_MAX_ONP) ** (nm - ko_m))
                if p_m < 1e-45 and ko_m > 10: break
                if p_m == 0.0: continue
                dp_pm[(noP - ko_p + nm - ko_m + ex_max, ko_p + ko_m + ex_on)] += p_p * p_m
        far_km = poiss_bin_all_km([(nf, far_plv, far_pog)], cap_max_cfg) if nf > 0 else {(0, 0): 1.0}
        row = defaultdict(float)
        for (m0, u0), p0 in dp_pm.items():
            for (km_f, ko_f), pf in far_km.items():
                nu = min(q, u0 + ko_f)
                nm_tot = min(q - nu, m0 + km_f)
                row[t3_idx[nu][nm_tot]] += p0 * pf
        return list(row.items())

    # Exact pairwise-drop helper for bothDirect (ZERO promotion of surviving W1_a/W1_b/W2L/W2!)
    def build_bothdirect_pairs(t_st, hu):
        nf_l = q - sum(t_st)
        # Slots with positive hazard at step u: (-1 = FAR, else slot index)
        act = []
        if nf_l > 0 and hu[IDX['FAR']] > 0.0:
            act.append((-1, nf_l, hu[IDX['FAR']]))
        for s_pos, nm in enumerate(RING_NAMES):
            c = t_st[s_pos]
            if c > 0:
                hv = hu[IDX[nm]]
                if hv > 0.0:
                    act.append((s_pos, c, hv))
        pairs = []
        for ia in range(len(act)):
            sa, ca, ha = act[ia]
            if ca >= 2:
                if sa == -1:
                    pairs.append((ca * (ca - 1) * ha * ha, t_st, nf_l - 2))
                else:
                    nt = list(t_st); nt[sa] -= 2
                    pairs.append((ca * (ca - 1) * ha * ha, tuple(nt), nf_l))
            for ib in range(ia + 1, len(act)):
                sb, cb, hb = act[ib]
                if sa == -1:
                    nt = list(t_st); nt[sb] -= 1
                    pairs.append((2.0 * ca * cb * ha * hb, tuple(nt), nf_l - 1))
                else:
                    nt = list(t_st); nt[sa] -= 1; nt[sb] -= 1
                    pairs.append((2.0 * ca * cb * ha * hb, tuple(nt), nf_l))
        return pairs

    # Collect ALL needed non-FAR tuples (states + exact pairwise drops + drop3 + drop4)
    fine_b0 = (q <= 36)
    use_b1_split = fine_b0 and (c23_to_far is not True)
    use_c23_far = True
    use_b1_fine = False
    K_NF_CAP = 3
    SINGLE_OFF_SLOTS = (S_MAX, S_S1W, S_W1W, S_W2, S_W2L, S_W1A, S_W1B)
    def is_fast_hi(t_sub):
        return t_sub[S_ONP] >= 5
    def kc_for(t_sub):
        sum_off = sum(t_sub[s] for s in SINGLE_OFF_SLOTS) + t_sub[S_C41W] + t_sub[S_C42]
        sum_act = t_sub[S_ONW] + t_sub[S_ONP] + sum_off
        if sum_act == 0:
            return 0
        # Pure single-slot off-path (e.g. MAX=m, W1_W=m, S1_W=m, W2=m) -> fast 1D power up to k_hit_max!
        n_nz_act = (1 if t_sub[S_ONW] else 0) + (1 if t_sub[S_ONP] else 0) + sum(1 for s in SINGLE_OFF_SLOTS if t_sub[s]) + (1 if t_sub[S_C41W] else 0) + (1 if t_sub[S_C42] else 0)
        if n_nz_act == 1 and t_sub[S_ONW] == 0 and t_sub[S_ONP] == 0:
            return min(sum_act, k_hit_max)
        if t_sub[S_ONP] >= 3:
            return min(sum_act, 3)
        if t_sub[S_ONP] >= 1 and sum_off >= 4:
            return min(sum_act, min(k_hit_max, 4))
        if sum_act >= 5:
            return min(sum_act, min(k_hit_max, 4))
        return min(sum_act, 3)

    def kc_comb(t_sub):
        sum_off = sum(t_sub[s] for s in SINGLE_OFF_SLOTS) + t_sub[S_C41W] + t_sub[S_C42]
        sum_act = t_sub[S_ONW] + t_sub[S_ONP] + sum_off
        return min(kc_for(t_sub), 3 if sum_act >= 4 else 2)

    all_needed_tk = set((t, kc_for(t)) for t in states if not is_fast_hi(t))
    comb_needed_tk = set()
    drop3_map, drop4_map = {}, {}
    if include_comb and q >= 2:
        h_tabs_used = (RING_H_RI, RING_H_B1) if use_b1_fine else (RING_H_RI, RING_H_B1C)
        for t in states:
            if is_fast_hi(t): continue
            for h_tab in h_tabs_used:
                for u in range(5):
                    for _, nt, _ in build_bothdirect_pairs(t, h_tab[u]):
                        if not is_fast_hi(nt):
                            tk = (nt, kc_comb(nt)); all_needed_tk.add(tk); comb_needed_tk.add(tk)
            if q >= 3:
                d3 = drop_k_sound(t, q, 3, mk)
                drop3_map[t] = d3
                if not is_fast_hi(d3[0]):
                    tk = (d3[0], kc_comb(d3[0])); all_needed_tk.add(tk); comb_needed_tk.add(tk)
            if q >= 4:
                d4 = drop_k_sound(t, q, 4, mk)
                drop4_map[t] = d4
                if not is_fast_hi(d4[0]):
                    tk = (d4[0], kc_comb(d4[0])); all_needed_tk.add(tk); comb_needed_tk.add(tk)
    max_slot_cnt = [max((t[j] for t, _ in all_needed_tk), default=0) for j in range(NSLOT)]

    # Precompute combiner extra PMFs (as state indices)
    def build_comb_extras(is_last):
        s1_list = S1_COMB_LA if is_last else S1_COMB_INT
        sh1_list = S1_COMB_SH1_LA if is_last else S1_COMB_SH1_INT
        nc = 3 if is_last else 5
        s1_ex, sh_u_ex, sh_u1_ex, deep_sh_ex, deep_tl_ex = [], [], [], [], []
        idx_m2 = z_idx if is_last else idx_of[proj_c(mk(MAX=min(q, 2)))]
        idx_on1m3 = z_idx if is_last else idx_of[proj_c(mk(ON_P=1, MAX=min(q - 1, 3)))]
        idx_on4 = z_idx if is_last else idx_of[proj_c(mk(ON_P=min(q, 4)))]
        for u in range(nc):
            # 1. bothDirect: ADJ1@u + C4_1
            ex = []
            for o, cs, pr in s1_list[u]:
                if is_last: si = z_idx
                else:
                    arr = [0] * NSLOT
                    if o in SLOT: arr[SLOT[o]] += 1
                    arr[S_C41] += 1
                    si = idx_of[proj_c(tuple(arr))]
                ex.append((si, cs, pr))
            s1_ex.append(ex)
            # 2a. shallow u (ADJ1@u + MAX=2)
            ex_su = []
            for o, cs, pr in s1_list[u]:
                if is_last: si = z_idx
                else:
                    si_o = z_idx if o not in SLOT else idx_of[proj_c(Z_ST[:SLOT[o]] + (1,) + Z_ST[SLOT[o] + 1:])]
                    si = int(add_proj_mat[si_o, idx_m2])
                ex_su.append((si, cs, pr))
            sh_u_ex.append(ex_su)
            # 2b. shallow u+1 (ADJ1@(u+1) with bit u cut + MAX=2)
            ex_su1 = []
            for o, cs, pr in sh1_list[u]:
                if is_last: si = z_idx
                else:
                    si_o = z_idx if o not in SLOT else idx_of[proj_c(Z_ST[:SLOT[o]] + (1,) + Z_ST[SLOT[o] + 1:])]
                    si = int(add_proj_mat[si_o, idx_m2])
                ex_su1.append((si, cs, pr))
            sh_u1_ex.append(ex_su1)
            # 3a. deep_short (|c|>=4, d<=8 -> <= 1 ON_P + 3 MAX by mod-2203 parity + boundary uniqueness!)
            deep_sh_ex.append([(idx_on1m3, cov_add_mask(COV_ZERO, 1 << u, 0), 1.0)])
            # 3b. deep_tail (|c|>=11, q>=11 -> all 4 dropped promoted to ON_P!)
            deep_tl_ex.append([(idx_on4, cov_add_mask(COV_ZERO, 1 << u, 0), 1.0)])
        # 4. double-combiner c2 (4-donor disjoint AND 3-donor shared)
        c2_4_ex, c2_3_ex = [], []
        for u1 in range(nc):
            for u2 in range(u1 + 1, nc):
                cs12 = cov_add_mask(COV_ZERO, (1 << u1) | (1 << u2), 0)
                if is_last:
                    c2_4_ex.append((u1, u2, [(z_idx, cs12, 1.0)]))
                    c2_3_ex.append((u1, u2, [(z_idx, cs12, 1.0)]))
                else:
                    e4, e3 = [], []
                    for j_on, pj in ((0, 9.0 / 16.0), (1, 6.0 / 16.0), (2, 1.0 / 16.0)):
                        nu4 = min(q, j_on); nm4 = min(q - nu4, 4 - j_on)
                        e4.append((idx_of[proj_c(mk(ON_P=nu4, MAX=nm4))], cs12, pj))
                        nu3 = min(q, j_on); nm3 = min(q - nu3, 3 - j_on)
                        e3.append((idx_of[proj_c(mk(ON_P=nu3, MAX=nm3))], cs12, pj))
                    c2_4_ex.append((u1, u2, e4))
                    c2_3_ex.append((u1, u2, e3))
        return s1_ex, sh_u_ex, sh_u1_ex, deep_sh_ex, deep_tl_ex, c2_4_ex, c2_3_ex

    EXT_INT = build_comb_extras(False)
    EXT_LA = build_comb_extras(True)

    # Fast prefix-tree memoized non-FAR engine!
    K_NF_CAP = 3
    ACT_OFF_SLOTS = (
        (S_S1W, IDX['S1_W']), (S_W1A, IDX['W1_a']), (S_W1B, IDX['W1_b']),
        (S_W1W, IDX['W1_W']), (S_W2L, IDX['W2L']), (S_W2, IDX['W2']),
        (S_C41W, IDX['C4_1W']), (S_C42, IDX['C4_2']), (S_MAX, IDX['MAX']),
    )

    def prepare_nonfar_engine(cpmf, on_split, is_last=False):
        off_info, off_pows, off_pows_hi = {}, {}, {}
        for s_pos, si in ACT_OFF_SLOTS:
            stay_idx = END[NAMES[si]]
            info = split_stay_leave(cpmf[si], stay_idx)
            off_info[si] = (stay_idx, info[0], info[1], info[2])
            mk_k = min(max_slot_cnt[s_pos], k_hit_max)
            off_pows[si] = build_powers_idx(info[3], info[4], info[5], mk_k, is_last=is_last, hi_from=2, t3_from=3, cut_from=4)
            off_pows_hi[si] = build_powers_idx(info[4], info[4], info[5], mk_k, is_last=is_last, hi_from=1, t3_from=2, cut_from=4)

        on_simple_pows = {}
        for s_pos, si in ((S_ON0, IDX['ON_0']), (S_ADJ, IDX['ADJ1'])):
            on_simple_pows[si] = build_powers_idx(cpmf[si], cpmf[si], cpmf[si], max_slot_cnt[s_pos], is_last=is_last, hi_from=99, t3_from=99)

        on_split_info = {}
        for s_pos, si in ((S_ONW, IDX['ON_W']), (S_ONP, IDX['ON_P'])):
            main_lst, rehit_lst = on_split[si]
            p_re = sum(pr for _, _, pr in rehit_lst)
            p_og_re = sum(pr for o, _, pr in rehit_lst if o in ON_SET_IDX) / p_re if p_re > 0.0 else 0.0
            mcnt = min(max_slot_cnt[s_pos], 5)
            re_hi = compress_hi_lst(rehit_lst, to_t3=False)
            re_t3 = compress_hi_lst(rehit_lst, to_t3=True)
            mp = build_powers_idx(main_lst, main_lst, main_lst, mcnt, is_last=is_last, hi_from=99, t3_from=(3 if si == IDX['ON_P'] else 4), cut_from=(4 if si == IDX['ON_P'] else 99))
            rp = build_powers_idx(rehit_lst, re_hi, re_t3, min(mcnt, K_NF_CAP), is_last=is_last, hi_from=2, t3_from=3, cut_from=4)
            on_split_info[si] = (p_re, p_og_re, mp, rp)

        def convolve_into(d1, d2, tgt, mu=1.0, stay_st_idx=-1, to_t3=False, to_cut=False):
            if not d1 or not d2: return
            if is_last:
                if len(d2) == 1 and (z_idx, COV_ZERO) in d2:
                    m2 = mu * d2[(z_idx, COV_ZERO)]
                    if to_cut:
                        for (_, cs1), pr1 in d1.items():
                            k = (z_idx, (0, cov_mask(cs1))); tgt[k] = tgt.get(k, 0.0) + pr1 * m2
                    elif to_t3:
                        for (_, cs1), pr1 in d1.items():
                            k = (z_idx, cov_to_many(cs1)); tgt[k] = tgt.get(k, 0.0) + pr1 * m2
                    else:
                        for k, pr1 in d1.items(): tgt[k] = tgt.get(k, 0.0) + pr1 * m2
                    return
                if to_cut:
                    a1 = {}
                    for (_, cs1), pr1 in d1.items():
                        m1 = cov_mask(cs1); a1[m1] = a1.get(m1, 0.0) + pr1 * mu
                    a2 = {}
                    for (_, cs2), pr2 in d2.items():
                        m2 = cov_mask(cs2); a2[m2] = a2.get(m2, 0.0) + pr2
                    for m1, p1m in a1.items():
                        for m2, p2 in a2.items():
                            k = (z_idx, (0, m1 | m2))
                            tgt[k] = tgt.get(k, 0.0) + p1m * p2
                elif to_t3:
                    a1 = {}
                    for (_, cs1), pr1 in d1.items():
                        c1 = cov_to_many(cs1); a1[c1] = a1.get(c1, 0.0) + pr1 * mu
                    a2 = {}
                    for (_, cs2), pr2 in d2.items():
                        c2 = cov_to_many(cs2); a2[c2] = a2.get(c2, 0.0) + pr2
                    for cs1, p1m in a1.items():
                        for cs2, p2 in a2.items():
                            k = (z_idx, cov_to_many(cm_c(cs1, cs2)))
                            tgt[k] = tgt.get(k, 0.0) + p1m * p2
                else:
                    for (_, cs1), pr1 in d1.items():
                        p1m = pr1 * mu
                        for (_, cs2), pr2 in d2.items():
                            k = (z_idx, cm_c(cs1, cs2))
                            tgt[k] = tgt.get(k, 0.0) + p1m * pr2
                return
            if len(d2) == 1 and (z_idx, COV_ZERO) in d2:
                m2 = mu * d2[(z_idx, COV_ZERO)]
                if stay_st_idx < 0:
                    if to_cut:
                        for (i1, cs1), pr1 in d1.items():
                            k = (t3_list[i1], (0, cov_mask(cs1))); tgt[k] = tgt.get(k, 0.0) + pr1 * m2
                    elif to_t3:
                        for (i1, cs1), pr1 in d1.items():
                            k = (t3_list[i1], cov_to_many(cs1)); tgt[k] = tgt.get(k, 0.0) + pr1 * m2
                    else:
                        for k, pr1 in d1.items(): tgt[k] = tgt.get(k, 0.0) + pr1 * m2
                else:
                    row_s = add_proj_list[stay_st_idx]
                    if to_cut:
                        for (i1, cs1), pr1 in d1.items():
                            k = (t3_list[row_s[i1]], (0, cov_mask(cs1))); tgt[k] = tgt.get(k, 0.0) + pr1 * m2
                    elif to_t3:
                        for (i1, cs1), pr1 in d1.items():
                            k = (t3_list[row_s[i1]], cov_to_many(cs1)); tgt[k] = tgt.get(k, 0.0) + pr1 * m2
                    else:
                        for (i1, cs1), pr1 in d1.items():
                            k = (row_s[i1], cs1); tgt[k] = tgt.get(k, 0.0) + pr1 * m2
                return
            g1 = defaultdict(dict)
            if to_cut:
                if stay_st_idx < 0:
                    for (i1, cs1), pr1 in d1.items():
                        m1 = cov_mask(cs1); bi = t3_list[i1]
                        gd = g1[m1]; gd[bi] = gd.get(bi, 0.0) + pr1 * mu
                else:
                    row_s = add_proj_list[stay_st_idx]
                    for (i1, cs1), pr1 in d1.items():
                        m1 = cov_mask(cs1); bi = t3_list[row_s[i1]]
                        gd = g1[m1]; gd[bi] = gd.get(bi, 0.0) + pr1 * mu
                g2 = defaultdict(dict)
                for (i2, cs2), pr2 in d2.items():
                    m2 = cov_mask(cs2); ti2 = t3_list[i2]
                    gd = g2[m2]; gd[ti2] = gd.get(ti2, 0.0) + pr2
                for m1, d1_s in g1.items():
                    l1 = list(d1_s.items())
                    for m2, d2_s in g2.items():
                        csm = (0, m1 | m2)
                        l2 = list(d2_s.items())
                        for bi, p1m in l1:
                            row_ap = add_proj_list[bi]
                            for i2, p2 in l2:
                                k = (t3_list[row_ap[i2]], csm)
                                tgt[k] = tgt.get(k, 0.0) + p1m * p2
                return
            if to_t3:
                if stay_st_idx < 0:
                    for (i1, cs1), pr1 in d1.items():
                        c1 = cov_to_many(cs1); bi = t3_list[i1]
                        gd = g1[c1]; gd[bi] = gd.get(bi, 0.0) + pr1 * mu
                else:
                    row_s = add_proj_list[stay_st_idx]
                    for (i1, cs1), pr1 in d1.items():
                        c1 = cov_to_many(cs1); bi = t3_list[row_s[i1]]
                        gd = g1[c1]; gd[bi] = gd.get(bi, 0.0) + pr1 * mu
                g2 = defaultdict(dict)
                for (i2, cs2), pr2 in d2.items():
                    c2 = cov_to_many(cs2); ti2 = t3_list[i2]
                    gd = g2[c2]; gd[ti2] = gd.get(ti2, 0.0) + pr2
                for cs1, d1_s in g1.items():
                    l1 = list(d1_s.items())
                    for cs2, d2_s in g2.items():
                        csm = cm_c(cs1, cs2)
                        l2 = list(d2_s.items())
                        for bi, p1m in l1:
                            row_ap = add_proj_list[bi]
                            for i2, p2 in l2:
                                k = (t3_list[row_ap[i2]], csm)
                                tgt[k] = tgt.get(k, 0.0) + p1m * p2
                return
            if stay_st_idx < 0:
                for (i1, cs1), pr1 in d1.items():
                    gd = g1[cs1]; gd[i1] = gd.get(i1, 0.0) + pr1 * mu
            else:
                row_s = add_proj_list[stay_st_idx]
                for (i1, cs1), pr1 in d1.items():
                    bi = row_s[i1]; gd = g1[cs1]; gd[bi] = gd.get(bi, 0.0) + pr1 * mu
            g2 = defaultdict(dict)
            for (i2, cs2), pr2 in d2.items():
                gd = g2[cs2]; gd[i2] = gd.get(i2, 0.0) + pr2
            for cs1, d1_s in g1.items():
                l1 = list(d1_s.items())
                for cs2, d2_s in g2.items():
                    csm = cm_c(cs1, cs2)
                    l2 = list(d2_s.items())
                    for bi, p1m in l1:
                        row_ap = add_proj_list[bi]
                        for i2, p2 in l2:
                            k = (row_ap[i2], csm)
                            tgt[k] = tgt.get(k, 0.0) + p1m * p2

        # Recursive prefix-tree memoization on active slots!
        # act_key = (noW, noP, nsW, wa, wb, wW, w2l, w2, c1W, c2, nm) [11 slots]
        ACT_SPEC = (
            ("ON", IDX['ON_W']), ("ON", IDX['ON_P']),
            ("OFF", IDX['S1_W']), ("OFF", IDX['W1_a']), ("OFF", IDX['W1_b']),
            ("OFF", IDX['W1_W']), ("OFF", IDX['W2L']), ("OFF", IDX['W2']),
            ("OFF", IDX['C4_1W']), ("OFF", IDX['C4_2']), ("OFF", IDX['MAX']),
        )
        ZERO_ACT = (0,) * 11
        byk_cache = {}
        on_comb_cache = {}

        def get_active_byk(act_key, k_cap_loc):
            s_act = sum(act_key)
            if k_cap_loc > s_act: k_cap_loc = s_act
            akey = (act_key, k_cap_loc)
            res = byk_cache.get(akey)
            if res is not None: return res
            # Find FIRST nonzero slot
            pos = -1
            for j in range(11):
                if act_key[j] > 0:
                    pos = j; break
            if pos < 0:
                res = [{(z_idx, COV_ZERO): 1.0}] + [{} for _ in range(k_cap_loc)]
                byk_cache[akey] = res
                return res
            cnt = act_key[pos]
            rest = act_key[:pos] + (0,) + act_key[pos + 1:]
            prev_byk = get_active_byk(rest, k_cap_loc)
            kind, si = ACT_SPEC[pos]
            nby_k = [{} for _ in range(k_cap_loc + 1)]
            if kind == "ON":
                _, _, main_pows, rehit_pows = on_split_info[si]
                for kr in range(min(cnt, k_cap_loc, len(rehit_pows) - 1) + 1):
                    cm = COMB[cnt][kr]
                    ck = (si, cnt, kr)
                    comb_d = on_comb_cache.get(ck)
                    if comb_d is None:
                        mp, rp = main_pows[cnt - kr], rehit_pows[kr]
                        if kr == 0: comb_d = mp
                        elif cnt - kr == 0: comb_d = rp
                        else:
                            comb_d = {}
                            convolve_into(mp, rp, comb_d, 1.0, -1, to_cut=(cnt >= 3 and kr >= 2))
                        on_comb_cache[ck] = comb_d
                    is_onp = (si == IDX['ON_P'])
                    for k1 in range(min(k_cap_loc - kr, len(prev_byk) - 1) + 1):
                        if prev_byk[k1]:
                            kk = k1 + kr
                            convolve_into(prev_byk[k1], comb_d, nby_k[kk], cm, -1,
                                          to_t3=(kk >= (2 if is_onp else 3)),
                                          to_cut=(kk >= 3 or (is_onp and cnt >= 4)))
            else:
                stay_idx, ps, _, _ = off_info[si]
                pows = off_pows[si]
                pows_hi = off_pows_hi[si]
                stay_slot = SLOT.get(stay_idx, -1)
                for k2 in range(min(cnt, k_cap_loc, len(pows) - 1) + 1):
                    mu = COMB[cnt][k2] * (ps ** (cnt - k2))
                    if mu == 0.0: continue
                    stay_add = cnt - k2
                    stay_st_idx = -1
                    if not is_last and stay_slot >= 0 and stay_add > 0:
                        arr = [0] * NSLOT; arr[stay_slot] = stay_add
                        stay_st_idx = idx_of[proj_c(tuple(arr))]
                    p_k2_exact = pows[k2]
                    p_k2_hi = pows_hi[k2] if k2 < len(pows_hi) else p_k2_exact
                    for k1 in range(min(k_cap_loc - k2, len(prev_byk) - 1) + 1):
                        if prev_byk[k1]:
                            p_use = p_k2_hi if (k1 >= 1 and k2 >= 1) else p_k2_exact
                            convolve_into(prev_byk[k1], p_use, nby_k[k1 + k2], mu, stay_st_idx, to_t3=(k1 + k2 >= 3), to_cut=(k1 + k2 >= 4))
            byk_cache[akey] = nby_k
            return nby_k

        active_merged_cache = {}
        def get_active_merged(act_key, k_cap_loc):
            akey = (act_key, k_cap_loc)
            res = active_merged_cache.get(akey)
            if res is None:
                byk = get_active_byk(act_key, k_cap_loc)
                m = defaultdict(float)
                for d in byk:
                    for k_sc, pr in d.items(): m[k_sc] += pr
                res = dict(m)
                active_merged_cache[akey] = res
            return res

        base_nf_cache = {}
        nf_cache = {}
        def get_nonfar_merged(t_sub, k_cap_loc):
            key = (t_sub, k_cap_loc)
            res = nf_cache.get(key)
            if res is not None: return res
            no0, sa, sb, noW, nsW, wa, wb, wW, w2l, w2, c1, c2, nm, noP, nadj, c1W, s9 = t_sub
            act_key = (noW, noP, nsW, wa, wb, wW, w2l, w2, c1W, c2, nm)
            bkey = (no0, nadj, act_key, k_cap_loc)
            cur = base_nf_cache.get(bkey)
            if cur is None:
                if no0 == 0 and nadj == 0:
                    cur = get_active_merged(act_key, k_cap_loc)
                else:
                    byk = get_active_byk(act_key, k_cap_loc)
                    on_d = {(z_idx, COV_ZERO): 1.0}
                    for cnt, si in ((no0, IDX['ON_0']), (nadj, IDX['ADJ1'])):
                        if cnt == 0: continue
                        d2 = on_simple_pows[si][cnt]
                        if len(on_d) == 1 and (z_idx, COV_ZERO) in on_d: on_d = d2
                        else:
                            nxt_o = {}; convolve_into(on_d, d2, nxt_o, 1.0, -1); on_d = nxt_o
                    m = {}
                    for kk, dk in enumerate(byk):
                        if dk:
                            convolve_into(dk, on_d, m, 1.0, -1, to_t3=(kk >= 3), to_cut=(kk >= 3))
                    cur = m
                base_nf_cache[bkey] = cur
            if not is_last and (sa or sb or s9 or c1):
                sh_idx = idx_of[proj_c(mk(W1_a=sa, W1_b=sb, W2=s9, C4_2=c1))]
                row_sh = add_proj_mat[sh_idx]
                shifted = defaultdict(float)
                for (i1, cs1), pr1 in cur.items():
                    shifted[(int(row_sh[i1]), cs1)] += pr1
                cur = dict(shifted)
            nf_cache[key] = cur
            return cur

        all_cs_nf = {COV_ZERO}
        comb_cs_nf = {COV_ZERO}
        for t, kc in all_needed_tk:
            d_m = get_nonfar_merged(t, kc)
            is_c = (t, kc) in comb_needed_tk
            for _, cs in d_m:
                all_cs_nf.add(cs)
                if is_c: comb_cs_nf.add(cs)

        s1_ex, sh_u_ex, sh_u1_ex, deep_sh_ex, deep_tl_ex, c2_4_ex, c2_3_ex = EXT_LA if is_last else EXT_INT
        extra_cs_set = set()
        if include_comb and q >= 2:
            for ex_grp in (s1_ex, sh_u_ex, sh_u1_ex, deep_sh_ex, deep_tl_ex):
                for ex in ex_grp:
                    for _, cs_e, _ in ex: extra_cs_set.add(cs_e)
            for _, _, ex in c2_4_ex:
                for _, cs_e, _ in ex: extra_cs_set.add(cs_e)
        # Put comb_cs_nf first so merge_ex_map only covers the small combiner cs subset!
        comb_cs_list = list(comb_cs_nf)
        rest_cs_list = [cs for cs in all_cs_nf if cs not in comb_cs_nf]
        cs_list = comb_cs_list + rest_cs_list
        n_cs_comb = len(comb_cs_list)
        cs_set = set(cs_list)
        for cs1 in comb_cs_list:
            for cs_e in extra_cs_set:
                cm = cm_c(cs1, cs_e)
                if cm not in cs_set:
                    cs_set.add(cm); cs_list.append(cm)
        cs_id_of = {cs: idx for idx, cs in enumerate(cs_list)}

        nf_enc = {}
        for key, d in nf_cache.items():
            if not d:
                nf_enc[key] = (np.empty(0, dtype=np.int32), np.empty(0, dtype=np.int32), np.empty(0, dtype=np.float64))
            else:
                st_a = np.array([k[0] for k in d], dtype=np.int32)
                cs_a = np.array([cs_id_of[k[1]] for k in d], dtype=np.int32)
                pr_a = np.array(list(d.values()), dtype=np.float64)
                nf_enc[key] = (st_a, cs_a, pr_a)

        merge_ex_map = {cs_e: np.array([cs_id_of[cm_c(cs, cs_e)] for cs in comb_cs_list], dtype=np.int32) for cs_e in extra_cs_set}
        return off_info, on_split_info, nf_enc, cs_list, cs_id_of, merge_ex_map, n_cs_comb

    eng_int = prepare_nonfar_engine(CPMF_RI, ON_SPLIT_RI, is_last=False)
    eng_la = prepare_nonfar_engine(CPMF_LA, ON_SPLIT_LA, is_last=True)

    def make_blas_block(cpmf_far, mode, eng, is_last=False, do_comb=True):
        off_info, on_split_info, nf_enc, cs_list, cs_id_of, merge_ex_map, n_cs_base = eng
        far_ps, far_plv, far_pog, far_lv, far_lv_hi, far_lv_t3 = split_stay_leave(cpmf_far, IDX['FAR'])
        far_pows = build_powers_idx(far_lv, far_lv_hi, far_lv_t3, min(q, k_hit), is_last=is_last, hi_from=3, t3_from=4, cut_from=6)
        n_fp = len(far_pows)

        far_cs_set = set()
        for d in far_pows:
            for _, cs in d: far_cs_set.add(cs)
        far_cs_list = list(far_cs_set)
        far_cs_id = {cs: j for j, cs in enumerate(far_cs_list)}
        N_fcs = len(far_cs_list)

        C_mat = build_C_mat_fast(cs_list, far_cs_list)
        C_mat_T = np.ascontiguousarray(C_mat.T)

        far_mats = []
        for kf in range(n_fp):
            d = far_pows[kf]
            if is_last:
                vec = np.zeros(N_fcs, dtype=np.float64)
                for (_, cs2), pr2 in d.items(): vec[far_cs_id[cs2]] += pr2
                far_mats.append(C_mat @ vec)
            else:
                st2_set = sorted(set(i2 for i2, _ in d))
                st2_pos = {i2: p for p, i2 in enumerate(st2_set)}
                Fm = np.zeros((len(st2_set), N_fcs), dtype=np.float64)
                for (i2, cs2), pr2 in d.items():
                    Fm[st2_pos[i2], far_cs_id[cs2]] += pr2
                far_mats.append((np.array(st2_set, dtype=np.int32), np.ascontiguousarray(Fm @ C_mat_T)))

        h_tab = RING_H_B1 if mode == "b1" else (RING_H_B1C if mode == "b1c" else RING_H_RI)
        hn_tab = RING_HN_B1 if mode == "b1" else (RING_HN_B1C if mode == "b1c" else RING_HN_RI)
        n_comb_steps = 3 if is_last else 5

        def shallow_hsums_u(t_st, u):
            """Exact distinct-3-donor sums for shallow depth-1 cascades at step u."""
            nf_l = q - sum(t_st)
            hu, hn = h_tab[u], hn_tab[u]
            huf, hnf = hu[IDX['FAR']], hn[IDX['FAR']]
            s1u = nf_l * huf; s1n = nf_l * hnf
            s2n = nf_l * (hnf ** 2); s3n = nf_l * (hnf ** 3)
            s11 = nf_l * huf * hnf; s12 = nf_l * huf * (hnf ** 2)
            for s_pos, nm in enumerate(RING_NAMES):
                c = t_st[s_pos]
                if c > 0:
                    si = IDX[nm]
                    a, b = hu[si], hn[si]
                    if a > 0.0: s1u += c * a
                    if b > 0.0: s1n += c * b; s2n += c * b * b; s3n += c * b * b * b
                    if a > 0.0 and b > 0.0: s11 += c * a * b; s12 += c * a * b * b
            p_unn = max(0.0, s1u * (s1n * s1n - s2n) - 2.0 * (s11 * s1n - s12))
            p_nnn = max(0.0, s1n * s1n * s1n - 3.0 * s1n * s2n + 2.0 * s3n)
            return p_unn, p_unn + p_nnn

        def z_eff_deep(t_st):
            nf_l = q - sum(t_st)
            z = nf_l * DEEP_H_SLOT[IDX['FAR']]
            for s_pos, nm in enumerate(RING_NAMES):
                c = t_st[s_pos]
                if c > 0: z += c * DEEP_H_SLOT[IDX[nm]]
            return z

        far_all_km_cache = {}
        def get_far_all_km(nf_sub):
            res = far_all_km_cache.get(nf_sub)
            if res is None:
                res = poiss_bin_all_km([(nf_sub, far_plv, far_pog)], cap_max_cfg) if nf_sub > 0 else {(0, 0): 1.0}
                far_all_km_cache[nf_sub] = res
            return res

        far_tail_km_cache = {}
        def get_far_tail_km(nf_sub):
            res = far_tail_km_cache.get(nf_sub)
            if res is None:
                res = poiss_bin_tail_km([(nf_sub, far_plv, far_pog)], k_hit, cap_max_cfg) if nf_sub > k_hit else {}
                far_tail_km_cache[nf_sub] = res
            return res

        def build_tail_vec(t_sub, nf_sub, k_cap_loc, ex_on=0, ex_max=0):
            nf_groups = []
            if t_sub[S_ONW] > 0: nf_groups.append((t_sub[S_ONW], on_split_info[IDX['ON_W']][0], on_split_info[IDX['ON_W']][1]))
            if t_sub[S_ONP] > 0: nf_groups.append((t_sub[S_ONP], on_split_info[IDX['ON_P']][0], on_split_info[IDX['ON_P']][1]))
            for s_pos, si in ACT_OFF_SLOTS:
                if t_sub[s_pos] > 0: nf_groups.append((t_sub[s_pos], off_info[si][2], off_info[si][3]))
            td_nf = poiss_bin_tail(nf_groups, k_cap_loc) if nf_groups else {}
            td_far = get_far_tail_km(nf_sub)
            if is_last:
                return sum(td_nf.values()) + sum(td_far.values())
            row = defaultdict(float)
            nonfar_cnt = sum(t_sub)
            son = t_sub[S_ON0] + t_sub[S_ONW] + t_sub[S_ONP] + t_sub[S_ADJ]
            s_surv = on_surv_dist(son)
            if td_nf:
                far_km = get_far_all_km(nf_sub)
                # Convolve (td_nf, s_surv) first -> (ks, ko_nf), then with far_km -> (km_f, ko_f); untouched FAR stay FAR!
                for ks, p_ks in s_surv:
                    base_m = nonfar_cnt - ks + ex_max
                    for ko_nf, p_nf in td_nf.items():
                        p12 = p_ks * p_nf
                        u12 = ks + ko_nf + ex_on
                        for (km_f, ko_f), p_f in far_km.items():
                            nu = min(q, u12 + ko_f)
                            nm = min(q - nu, base_m + km_f)
                            row[t3_idx[nu][nm]] += p12 * p_f
            if td_far:
                nf_on = poiss_bin_all_on(nf_groups)
                # Convolve (nf_on, s_surv) -> (ks, ko_nf), then with td_far -> (km_f, ko_f); untouched FAR stay FAR!
                for ks, p_ks in s_surv:
                    base_m = nonfar_cnt - ks + ex_max
                    for ko_nf, p_nf in nf_on.items():
                        p12 = p_ks * p_nf
                        u12 = ks + ko_nf + ex_on
                        for (km_f, ko_f), p_f in td_far.items():
                            nu = min(q, u12 + ko_f)
                            nm = min(q - nu, base_m + km_f)
                            row[t3_idx[nu][nm]] += p12 * p_f
            return list(row.items())

        far_ps_p = [far_ps ** j for j in range(q + 1)]
        row_meta = []
        tail_cache = {}
        def get_tail(t_sub, nf_sub, kc, ex_on, ex_max=0):
            key = (t_sub, nf_sub, kc, ex_on, ex_max)
            r = tail_cache.get(key)
            if r is None: r = build_tail_vec(t_sub, nf_sub, kc, ex_on, ex_max); tail_cache[key] = r
            return r

        needed_nf_set = set()
        s1_ex, sh_u_ex, sh_u1_ex, deep_sh_ex, deep_tl_ex, c2_4_ex, c2_3_ex = EXT_LA if is_last else EXT_INT
        for i, t in enumerate(states):
            nf = q - sum(t)
            if is_fast_hi(t):
                hi_row = 1.0 if is_last else fast_tier3_high_onp(t[S_ONP], sum(t) - t[S_ONP], nf, far_plv, far_pog)
                row_meta.append(("HI", hi_row))
                continue
            needed_nf_set.add(nf)
            kc = kc_for(t)
            td_dir = get_tail(t, nf, kc, 0, 0)
            comb_info = None
            if do_comb and q >= 2:
                # 1. Exact pairwise bothDirect per step u!
                bd_per_u = []
                p_u_tot = [0.0] * n_comb_steps
                for u in range(n_comb_steps):
                    prs = build_bothdirect_pairs(t, h_tab[u])
                    ent = []
                    for pp, nt, nnf in prs:
                        needed_nf_set.add(nnf)
                        kcn = kc_comb(nt)
                        tdn = get_tail(nt, nnf, kcn, 1, 1) if not is_fast_hi(nt) else (1.0 if is_last else fast_tier3_high_onp(nt[S_ONP], sum(nt) - nt[S_ONP], nnf, far_plv, far_pog, ex_on=1, ex_max=1))
                        ent.append((pp, nt, nnf, kcn, tdn))
                        p_u_tot[u] += pp
                    bd_per_u.append(ent)
                # 2. Shallow depth-1 cascade (3 distinct donors)
                sh_info = None
                if q >= 3:
                    d3t, d3nf = drop3_map[t]
                    needed_nf_set.add(d3nf)
                    kc3 = kc_comb(d3t)
                    td3 = get_tail(d3t, d3nf, kc3, 1, 2) if not is_fast_hi(d3t) else (1.0 if is_last else fast_tier3_high_onp(d3t[S_ONP], sum(d3t) - d3t[S_ONP], d3nf, far_plv, far_pog, ex_on=1, ex_max=2))
                    sh_us = []
                    max_sh_u = 2 if is_last else 5  # at b=7 u=2 (l=48), extra 49 = False!
                    for u in range(max_sh_u):
                        pu_a, pu_b = shallow_hsums_u(t, u)
                        if pu_a > 0.0 or pu_b > 0.0:
                            sh_us.append((u, pu_a, pu_b))
                    if sh_us:
                        sh_info = (d3t, d3nf, kc3, td3, sh_us)
                # 3. Deep cascade (>= 4 donors: short |c|>=4 gets (ON_P=1, MAX=3); tail |c|>=11 gets ON_P=4)
                deep_info = None
                if q >= 4:
                    max_dp_u = 1 if is_last else 5  # at b=7 u>=1 (l>=47), l+2>=49 -> extra=False!
                    p_dp_sh, p_dp_tl = p_deep_casc_from_z(q, z_eff_deep(t))
                    if p_dp_sh > 0.0 or p_dp_tl > 0.0:
                        d4t, d4nf = drop4_map[t]
                        needed_nf_set.add(d4nf)
                        kc4 = kc_comb(d4t)
                        td4_sh = get_tail(d4t, d4nf, kc4, 1, 3) if not is_fast_hi(d4t) else (1.0 if is_last else fast_tier3_high_onp(d4t[S_ONP], sum(d4t) - d4t[S_ONP], d4nf, far_plv, far_pog, ex_on=1, ex_max=3))
                        td4_tl = get_tail(d4t, d4nf, kc4, 4, 0) if not is_fast_hi(d4t) else (1.0 if is_last else fast_tier3_high_onp(d4t[S_ONP], sum(d4t) - d4t[S_ONP], d4nf, far_plv, far_pog, ex_on=4, ex_max=0))
                        deep_info = (d4t, d4nf, kc4, td4_sh, td4_tl, p_dp_sh, p_dp_tl, max_dp_u)
                # 4. Double combiner c2 (both 4-donor disjoint AND 3-donor shared!)
                c2_info = None
                if q >= 3:
                    # Single-step total upper bound including shallow + deep:
                    p_step_ub = [p_u_tot[u] for u in range(n_comb_steps)]
                    if sh_info is not None:
                        for u, pa, pb in sh_info[4]: p_step_ub[u] += pa + pb
                    if deep_info is not None:
                        for u in range(deep_info[7]): p_step_ub[u] += deep_info[5] + deep_info[6]
                    p12s = []
                    for idx_p, (u1, u2, _) in enumerate(c2_4_ex):
                        p12 = p_step_ub[u1] * p_step_ub[u2]
                        if p12 > 0.0: p12s.append((idx_p, p12))
                    if p12s:
                        d3t, d3nf = drop3_map[t]
                        needed_nf_set.add(d3nf)
                        kc3 = kc_comb(d3t)
                        td_c2_3 = get_tail(d3t, d3nf, kc3, 2, 1) if not is_fast_hi(d3t) else (1.0 if is_last else fast_tier3_high_onp(d3t[S_ONP], sum(d3t) - d3t[S_ONP], d3nf, far_plv, far_pog, ex_on=2, ex_max=1))
                        if q >= 4:
                            d4t, d4nf = drop4_map[t]
                            needed_nf_set.add(d4nf)
                            kc4 = kc_comb(d4t)
                            td_c2_4 = get_tail(d4t, d4nf, kc4, 2, 2) if not is_fast_hi(d4t) else (1.0 if is_last else fast_tier3_high_onp(d4t[S_ONP], sum(d4t) - d4t[S_ONP], d4nf, far_plv, far_pog, ex_on=2, ex_max=2))
                        else:
                            d4t = d4nf = kc4 = td_c2_4 = None
                        c2_info = (p12s, d3t, d3nf, kc3, td_c2_3, d4t, d4nf, kc4, td_c2_4)
                comb_info = (bd_per_u, sh_info, deep_info, c2_info)
            row_meta.append(("OK", t, nf, kc, td_dir, comb_info))

        needed_nf_list = sorted(needed_nf_set)

        # Precompute 1D binomial weight vectors far_w_nf[nf_v] of length n_fp (eliminates O(q * N_st * N_cs) W_dir_nf blowup!)
        far_w_nf = {}
        for nf_v in needed_nf_list:
            wv = np.zeros(n_fp, dtype=np.float64)
            for kf in range(min(nf_v, n_fp - 1) + 1):
                wv[kf] = COMB[nf_v][kf] * far_ps_p[nf_v - kf]
            far_w_nf[nf_v] = wv

        def eval_step(y_in=None, use_comb=True):
            if is_last:
                W_stack = np.stack(far_mats, axis=-1)  # shape (N_cs, n_fp)
            else:
                y_arr = np.asarray(y_in, dtype=np.float64)
                W_far = []
                for kf in range(n_fp):
                    st2_arr, FC_mat = far_mats[kf]
                    W_far.append(y_arr[add_proj_mat[:, st2_arr]] @ FC_mat)
                W_stack = np.ascontiguousarray(np.stack(W_far, axis=-1))  # shape (N_st, N_cs, n_fp)

            def dot_nf(t_sub, kc, nf_v):
                st_a, cs_a, pr_a = nf_enc[(t_sub, kc)]
                if len(pr_a) == 0: return 0.0
                if is_last:
                    kv = pr_a @ W_stack[cs_a]
                else:
                    kv = pr_a @ W_stack[st_a, cs_a]
                return float(np.dot(far_w_nf[nf_v], kv))

            ex_kvec_cache = {}
            def get_ex_kvec(tag, t_sub, kc, ex_list):
                ck = (tag, t_sub, kc)
                kv = ex_kvec_cache.get(ck)
                if kv is None:
                    st_a, cs_a, pr_a = nf_enc[(t_sub, kc)]
                    kv = np.zeros(n_fp, dtype=np.float64)
                    if len(pr_a) > 0 and ex_list:
                        if is_last:
                            for _, cs_e, pr_e in ex_list:
                                kv += pr_e * (pr_a @ W_stack[merge_ex_map[cs_e][cs_a]])
                        else:
                            for si_e, cs_e, pr_e in ex_list:
                                kv += pr_e * (pr_a @ W_stack[add_proj_mat[st_a, si_e], merge_ex_map[cs_e][cs_a]])
                    ex_kvec_cache[ck] = kv
                return kv

            y_out = np.zeros(N_st, dtype=np.float64)
            ex_dot_cache = {}
            def eval_ex(tag, t_sub, nf_sub, kc_sub, td_sub, ex_list):
                if is_fast_hi(t_sub):
                    return td_sub if is_last else sum(p * y_in[j] for j, p in td_sub)
                ck = (tag, t_sub, nf_sub)
                v = ex_dot_cache.get(ck)
                if v is None:
                    kv = get_ex_kvec(tag, t_sub, kc_sub, ex_list)
                    v = float(np.dot(far_w_nf[nf_sub], kv)) + (td_sub if is_last else sum(p * y_in[j] for j, p in td_sub))
                    ex_dot_cache[ck] = v
                return v

            for i, meta in enumerate(row_meta):
                if meta[0] == "HI":
                    y_out[i] = meta[1] if is_last else sum(p * y_in[j] for j, p in meta[1])
                    continue
                _, t, nf, kc, td_dir, comb_info = meta
                val = dot_nf(t, kc, nf)
                val += td_dir if is_last else sum(p * y_in[j] for j, p in td_dir)

                if use_comb and comb_info is not None:
                    bd_per_u, sh_info, deep_info, c2_info = comb_info
                    for u in range(n_comb_steps):
                        for pp, nt, nnf, kcn, tdn in bd_per_u[u]:
                            val += pp * eval_ex(("bd", u), nt, nnf, kcn, tdn, s1_ex[u])
                    if sh_info is not None:
                        d3t, d3nf, kc3, td3, sh_us = sh_info
                        for u, pa, pb in sh_us:
                            if pa > 0.0:
                                val += pa * eval_ex(("shu", u), d3t, d3nf, kc3, td3, sh_u_ex[u])
                            if pb > 0.0:
                                val += pb * eval_ex(("shu1", u), d3t, d3nf, kc3, td3, sh_u1_ex[u])
                    if deep_info is not None:
                        d4t, d4nf, kc4, td4_sh, td4_tl, p_dp_sh, p_dp_tl, max_dp_u = deep_info
                        for u in range(max_dp_u):
                            if p_dp_sh > 0.0:
                                val += p_dp_sh * eval_ex(("dpsh", u), d4t, d4nf, kc4, td4_sh, deep_sh_ex[u])
                            if p_dp_tl > 0.0:
                                val += p_dp_tl * eval_ex(("dptl", u), d4t, d4nf, kc4, td4_tl, deep_tl_ex[u])
                    if c2_info is not None:
                        p12s, d3t, d3nf, kc3, td_c2_3, d4t, d4nf, kc4, td_c2_4 = c2_info
                        for idx_p, p12 in p12s:
                            v3 = eval_ex(("c23", idx_p), d3t, d3nf, kc3, td_c2_3, c2_3_ex[idx_p][2])
                            if d4t is not None:
                                v4 = eval_ex(("c24", idx_p), d4t, d4nf, kc4, td_c2_4, c2_4_ex[idx_p][2])
                                val += p12 * max(v3, v4)
                            else:
                                val += p12 * v3
                y_out[i] = val
            return y_out

        return eval_step

    step_la = make_blas_block(CPMF_LA[IDX['FAR']], "ri", eng_la, is_last=True, do_comb=include_comb)
    step_ri = make_blas_block(CPMF_RI[IDX['FAR']], "ri", eng_int, is_last=False, do_comb=include_comb)
    step_b1 = make_blas_block(CPMF_B1_FAR_COARSE, "b1c", eng_int, is_last=False, do_comb=include_comb)

    def convolve_b0_dicts(d1, d2, to_t3=False, to_cut=False):
        if len(d1) == 1 and (z_idx, COV_ZERO) in d1:
            if to_cut:
                out = {}
                for (i2, cs2), p2 in d2.items():
                    kk = (t3_list[i2], (0, cov_mask(cs2))); out[kk] = out.get(kk, 0.0) + p2
                return out
            return compress_dist_sound(d2, False, force_t3=True) if to_t3 else d2
        if len(d2) == 1 and (z_idx, COV_ZERO) in d2:
            if to_cut:
                out = {}
                for (i1, cs1), p1 in d1.items():
                    kk = (t3_list[i1], (0, cov_mask(cs1))); out[kk] = out.get(kk, 0.0) + p1
                return out
            return compress_dist_sound(d1, False, force_t3=True) if to_t3 else d1
        g1 = defaultdict(dict)
        g2 = defaultdict(dict)
        if to_cut:
            for (i1, cs1), pr1 in d1.items():
                m1 = cov_mask(cs1); ti1 = t3_list[i1]
                gd = g1[m1]; gd[ti1] = gd.get(ti1, 0.0) + pr1
            for (i2, cs2), pr2 in d2.items():
                m2 = cov_mask(cs2); ti2 = t3_list[i2]
                gd = g2[m2]; gd[ti2] = gd.get(ti2, 0.0) + pr2
            out = {}
            for m1, d1_s in g1.items():
                l1 = list(d1_s.items())
                for m2, d2_s in g2.items():
                    csm = (0, m1 | m2)
                    l2 = list(d2_s.items())
                    for i1, p1 in l1:
                        row_ap = add_proj_list[i1]
                        for i2, p2 in l2:
                            kk = (t3_list[row_ap[i2]], csm)
                            out[kk] = out.get(kk, 0.0) + p1 * p2
            return out
        if to_t3:
            for (i1, cs1), pr1 in d1.items():
                c1 = cov_to_many(cs1); ti1 = t3_list[i1]
                gd = g1[c1]; gd[ti1] = gd.get(ti1, 0.0) + pr1
            for (i2, cs2), pr2 in d2.items():
                c2 = cov_to_many(cs2); ti2 = t3_list[i2]
                gd = g2[c2]; gd[ti2] = gd.get(ti2, 0.0) + pr2
            out = {}
            for cs1, d1_s in g1.items():
                l1 = list(d1_s.items())
                for cs2, d2_s in g2.items():
                    csm = cm_c(cs1, cs2)
                    l2 = list(d2_s.items())
                    for i1, p1 in l1:
                        row_ap = add_proj_list[i1]
                        for i2, p2 in l2:
                            kk = (t3_list[row_ap[i2]], csm)
                            out[kk] = out.get(kk, 0.0) + p1 * p2
            return out
        for (i1, cs1), pr1 in d1.items():
            gd = g1[cs1]; gd[i1] = gd.get(i1, 0.0) + pr1
        for (i2, cs2), pr2 in d2.items():
            gd = g2[cs2]; gd[i2] = gd.get(i2, 0.0) + pr2
        out = {}
        for cs1, d1_s in g1.items():
            l1 = list(d1_s.items())
            for cs2, d2_s in g2.items():
                csm = cm_c(cs1, cs2)
                l2 = list(d2_s.items())
                for i1, p1 in l1:
                    row_ap = add_proj_list[i1]
                    for i2, p2 in l2:
                        kk = (row_ap[i2], csm)
                        out[kk] = out.get(kk, 0.0) + p1 * p2
        return out

    # Exact 100% sound b=1 split engine: (nf - w2l_c) B1F (d>=13) + w2l_c W2L (d=11,12), ZERO extra states!
    W2L_SPLIT_MAX = min(q, 5 if q <= 20 else 6) if use_b1_split else 0
    def make_b1_split_eval(eng):
        off_info, on_split_info, nf_enc, cs_list, _, _, _ = eng
        b_ps, b_plv, b_pog, b_lv, b_lv_hi, b_lv_t3 = split_stay_leave(CPMF_B1_FAR_FINE, IDX['FAR'])
        w_ps, w_plv, w_pog, w_lv, w_lv_hi, w_lv_t3 = split_stay_leave(CPMF_B1_FAR_COARSE, IDX['FAR'])
        kh_b1 = min(q, k_hit)
        b_pows = build_powers_idx(b_lv, b_lv_hi, b_lv_t3, kh_b1, is_last=False, hi_from=3, t3_from=4, cut_from=6)
        w_pows = build_powers_idx(w_lv, w_lv_hi, w_lv_t3, min(kh_b1, W2L_SPLIT_MAX), is_last=False, hi_from=3, t3_from=4, cut_from=6)
        bw_keys = []
        bw_dicts = []
        bw_cs_set = set()
        for kf in range(kh_b1 + 1):
            for kw in range(min(kh_b1 - kf, W2L_SPLIT_MAX) + 1):
                if kw == 0: d = b_pows[kf]
                elif kf == 0: d = w_pows[kw]
                else: d = convolve_b0_dicts(b_pows[kf], w_pows[kw], to_t3=(kf + kw >= 4), to_cut=(kf + kw >= 6))
                bw_keys.append((kf, kw))
                bw_dicts.append(d)
                for _, cs in d: bw_cs_set.add(cs)
        bw_cs_list = list(bw_cs_set)
        bw_cs_id = {cs: j for j, cs in enumerate(bw_cs_list)}
        C_bw = build_C_mat_fast(cs_list, bw_cs_list)
        C_bw_T = np.ascontiguousarray(C_bw.T)
        bw_mats = []
        for d in bw_dicts:
            st2_set = sorted(set(i2 for i2, _ in d))
            st2_pos = {i2: p for p, i2 in enumerate(st2_set)}
            Fm = np.zeros((len(st2_set), len(bw_cs_list)), dtype=np.float64)
            for (i2, cs2), pr2 in d.items(): Fm[st2_pos[i2], bw_cs_id[cs2]] += pr2
            bw_mats.append((np.array(st2_set, dtype=np.int32), np.ascontiguousarray(Fm @ C_bw_T)))

        b_ps_p = [b_ps ** j for j in range(q + 1)]
        w_ps_p = [w_ps ** j for j in range(W2L_SPLIT_MAX + 1)]
        bw_w_cache = {}
        def get_bw_weights(nb, wc):
            key = (nb, wc)
            wv = bw_w_cache.get(key)
            if wv is None:
                wv = np.zeros(len(bw_keys), dtype=np.float64)
                for idx_k, (kf, kw) in enumerate(bw_keys):
                    if kf <= nb and kw <= wc:
                        wv[idx_k] = COMB[nb][kf] * b_ps_p[nb - kf] * COMB[wc][kw] * w_ps_p[wc - kw]
                bw_w_cache[key] = wv
            return wv

        bw_all_km_cache = {}
        def get_bw_all_km(nb, wc):
            key = (nb, wc)
            r = bw_all_km_cache.get(key)
            if r is None:
                grps = []
                if nb > 0: grps.append((nb, b_plv, b_pog))
                if wc > 0: grps.append((wc, w_plv, w_pog))
                r = poiss_bin_all_km(grps, cap_max_cfg) if grps else {(0, 0): 1.0}
                bw_all_km_cache[key] = r
            return r

        bw_tail_km_cache = {}
        def get_bw_tail_km(nb, wc):
            key = (nb, wc)
            r = bw_tail_km_cache.get(key)
            if r is None:
                if nb + wc <= k_hit:
                    r = {}
                else:
                    grps = []
                    if nb > 0: grps.append((nb, b_plv, b_pog))
                    if wc > 0: grps.append((wc, w_plv, w_pog))
                    r = poiss_bin_tail_km(grps, k_hit, cap_max_cfg)
                bw_tail_km_cache[key] = r
            return r

        # Precompute per-(i, wc) tail lists and state metadata!
        split_meta = []
        for i, t in enumerate(states):
            nf = q - sum(t)
            if is_fast_hi(t):
                # Sound upper bound: use w_plv, w_pog on all nf (same as y1_coarse on HI!)
                split_meta.append(("HI", fast_tier3_high_onp(t[S_ONP], sum(t) - t[S_ONP], nf, w_plv, w_pog)))
                continue
            kc = kc_for(t)
            nf_groups = []
            if t[S_ONW] > 0: nf_groups.append((t[S_ONW], on_split_info[IDX['ON_W']][0], on_split_info[IDX['ON_W']][1]))
            if t[S_ONP] > 0: nf_groups.append((t[S_ONP], on_split_info[IDX['ON_P']][0], on_split_info[IDX['ON_P']][1]))
            for s_pos, si in ACT_OFF_SLOTS:
                if t[s_pos] > 0: nf_groups.append((t[s_pos], off_info[si][2], off_info[si][3]))
            td_nf = poiss_bin_tail(nf_groups, kc) if nf_groups else {}
            nf_on = poiss_bin_all_on(nf_groups) if nf_groups else {0: 1.0}
            nonfar_cnt = sum(t)
            son = t[S_ON0] + t[S_ONW] + t[S_ONP] + t[S_ADJ]
            s_surv = on_surv_dist(son)
            tds_by_wc = []
            for wc_raw in range(W2L_SPLIT_MAX + 1):
                wc = min(nf, wc_raw)
                nb = nf - wc
                td_far = get_bw_tail_km(nb, wc)
                row = defaultdict(float)
                if td_nf:
                    far_km = get_bw_all_km(nb, wc)
                    for ks, p_ks in s_surv:
                        base_m = nonfar_cnt - ks
                        for ko_nf, p_nf in td_nf.items():
                            p12 = p_ks * p_nf; u12 = ks + ko_nf
                            for (km_f, ko_f), p_f in far_km.items():
                                nu = min(q, u12 + ko_f); nm = min(q - nu, base_m + km_f)
                                row[t3_idx[nu][nm]] += p12 * p_f
                if td_far:
                    for ks, p_ks in s_surv:
                        base_m = nonfar_cnt - ks
                        for ko_nf, p_nf in nf_on.items():
                            p12 = p_ks * p_nf; u12 = ks + ko_nf
                            for (km_f, ko_f), p_f in td_far.items():
                                nu = min(q, u12 + ko_f); nm = min(q - nu, base_m + km_f)
                                row[t3_idx[nu][nm]] += p12 * p_f
                tds_by_wc.append(list(row.items()))
            split_meta.append(("OK", t, nf, kc, tds_by_wc))

        def eval_split(y2_in, y1_coarse):
            y2_arr = np.asarray(y2_in, dtype=np.float64)
            W_list = [y2_arr[add_proj_mat[:, st2_arr]] @ FC_mat for st2_arr, FC_mat in bw_mats]
            W_stack = np.ascontiguousarray(np.stack(W_list, axis=-1))  # (N_st, N_cs, n_bw)
            ys = [np.zeros(N_st, dtype=np.float64) for _ in range(W2L_SPLIT_MAX + 1)]
            for i, meta in enumerate(split_meta):
                if meta[0] == "HI":
                    v = sum(p * y2_in[j] for j, p in meta[1])
                    for wc_raw in range(W2L_SPLIT_MAX + 1): ys[wc_raw][i] = v
                    continue
                _, t, nf, kc, tds_by_wc = meta
                st_a, cs_a, pr_a = nf_enc[(t, kc)]
                kv = pr_a @ W_stack[st_a, cs_a] if len(pr_a) > 0 else None
                for wc_raw in range(W2L_SPLIT_MAX + 1):
                    wc = min(nf, wc_raw); nb = nf - wc
                    val = float(np.dot(get_bw_weights(nb, wc), kv)) if kv is not None else 0.0
                    val += sum(p * y2_in[j] for j, p in tds_by_wc[wc_raw])
                    ys[wc_raw][i] = val
            ys.append(np.asarray(y1_coarse, dtype=np.float64))
            return ys

        return eval_split

    eval_b1_split = make_b1_split_eval(eng_int) if use_b1_split else None

    # 1. Backward sweep b = 7 -> b = 1
    y_uni_list = [None] * 8
    y_d = step_la(None, use_comb=False)
    if not include_comb and return_y: y_uni_list[7] = y_d.tolist()
    for blk in (6, 5, 4, 3, 2):
        y_d = step_ri(y_d, use_comb=False)
        if not include_comb and return_y: y_uni_list[blk] = y_d.tolist()
    y1_dir_coarse = step_b1(y_d, use_comb=False)
    y1_dir = eval_b1_split(y_d, y1_dir_coarse) if use_b1_split else [y1_dir_coarse]
    if not include_comb and return_y:
        y_uni_list[1] = y1_dir[0].tolist()
        y_uni_list[0] = y_uni_list[1]

    if include_comb:
        y_u = step_la(None, use_comb=True)
        if return_y: y_uni_list[7] = y_u.tolist()
        for blk in (6, 5, 4, 3, 2):
            y_u = step_ri(y_u, use_comb=True)
            if return_y: y_uni_list[blk] = y_u.tolist()
        y1_uni_coarse = step_b1(y_u, use_comb=True)
        if use_b1_split:
            y1_cdir_yu = step_b1(y_u, use_comb=False)
            b1_comb_delta = np.maximum(0.0, y1_uni_coarse - y1_cdir_yu)
            y1_uni_sp = eval_b1_split(y_u, y1_cdir_yu)
            y1_uni = [y_v + b1_comb_delta for y_v in y1_uni_sp]
            y1_uni[-1] = y1_uni_coarse
        else:
            y1_uni = [y1_uni_coarse]
        if return_y:
            y_uni_list[1] = y1_uni[-1].tolist()
            y_uni_list[0] = step_b1(y1_uni[-1], use_comb=True).tolist()
    else:
        y1_uni = y1_dir

    # 2. Exact Conditioned Prefix (b=-2, b=-1) + b=0 via BLAS-Factored Distributive Expansion!
    k_b0 = min(q, 6 if q >= 40 else (5 if q >= 24 else 4))
    ps_ca, pl_ca, og_ca, lv_ca, lv_ca_hi, lv_ca_t3 = split_stay_leave(CPMF_CA, IDX['FAR'])
    ps_ot, pl_ot, og_ot, lv_ot, lv_ot_hi, lv_ot_t3 = split_stay_leave(CPMF_OT, IDX['FAR'])
    fp_ca = build_powers_idx(lv_ca, lv_ca_hi, lv_ca_t3, k_b0, is_last=False, hi_from=3, t3_from=4, cut_from=5)
    fp_ot = build_powers_idx(lv_ot, lv_ot_hi, lv_ot_t3, k_b0, is_last=False, hi_from=3, t3_from=4, cut_from=5)

    F_b0_raw = {}
    b0_fcs_set = set()
    if fine_b0:
        ps_c1, pl_c1, og_c1, lv_c1, lv_c1_hi, lv_c1_t3 = split_stay_leave(CPMF_C1, IDX['FAR'])
        if use_c23_far:
            ps_c23, pl_c23, og_c23, lv_c23, lv_c23_hi, lv_c23_t3 = split_stay_leave(CPMF_C23_FAR, IDX['FAR'])
        else:
            ps_c23, pl_c23, og_c23, lv_c23, lv_c23_hi, lv_c23_t3 = split_stay_leave(CPMF_C23, IDX['W2L'])
        fp_c1 = build_powers_idx(lv_c1, lv_c1_hi, lv_c1_t3, k_b0, is_last=False, hi_from=3, t3_from=4, cut_from=5)
        fp_c23 = build_powers_idx(lv_c23, lv_c23_hi, lv_c23_t3, k_b0, is_last=False, hi_from=3, t3_from=4, cut_from=5)
        for ka in range(k_b0 + 1):
            for k1 in range(k_b0 - ka + 1):
                a1 = convolve_b0_dicts(fp_ca[ka], fp_c1[k1], to_t3=(ka + k1 >= 4), to_cut=(ka + k1 >= 5))
                for k23 in range(k_b0 - ka - k1 + 1):
                    a12 = convolve_b0_dicts(a1, fp_c23[k23], to_t3=(ka + k1 + k23 >= 4), to_cut=(ka + k1 + k23 >= 5))
                    for ko in range(k_b0 - ka - k1 - k23 + 1):
                        cur = convolve_b0_dicts(a12, fp_ot[ko], to_t3=(ka + k1 + k23 + ko >= 4), to_cut=(ka + k1 + k23 + ko >= 5))
                        F_b0_raw[(ka, k1, k23, ko)] = cur
                        for _, cs in cur: b0_fcs_set.add(cs)
    else:
        ps_cb, pl_cb, og_cb, lv_cb, lv_cb_hi, lv_cb_t3 = split_stay_leave(CPMF_CB_COARSE, IDX['FAR'])
        fp_cb = build_powers_idx(lv_cb, lv_cb_hi, lv_cb_t3, k_b0, is_last=False, hi_from=3, t3_from=4, cut_from=5)
        for ka in range(k_b0 + 1):
            for kb in range(k_b0 - ka + 1):
                ab = convolve_b0_dicts(fp_ca[ka], fp_cb[kb], to_t3=(ka + kb >= 4), to_cut=(ka + kb >= 5))
                for ko in range(k_b0 - ka - kb + 1):
                    cur = convolve_b0_dicts(ab, fp_ot[ko], to_t3=(ka + kb + ko >= 4), to_cut=(ka + kb + ko >= 5))
                    F_b0_raw[(ka, kb, ko)] = cur
                    for _, cs in cur: b0_fcs_set.add(cs)

    b0_fcs_list = list(b0_fcs_set)
    b0_fcs_id = {cs: j for j, cs in enumerate(b0_fcs_list)}
    F_b0_mats = {}
    F_b0_mass = {}
    for key, cur in F_b0_raw.items():
        F_b0_mass[key] = sum(cur.values())
        st2_set = sorted(set(i2 for i2, _ in cur))
        st2_pos = {i2: p for p, i2 in enumerate(st2_set)}
        Fm = np.zeros((len(st2_set), len(b0_fcs_list)), dtype=np.float64)
        for (i2, cs2), pr2 in cur.items(): Fm[st2_pos[i2], b0_fcs_id[cs2]] += pr2
        F_b0_mats[key] = (np.array(st2_set, dtype=np.int32), Fm)

    g_on_cache = {}
    def get_gon(o_cnt, adj_cnt=0, onp_cnt=0, c41_cnt=0, max_cnt=0):
        key = (o_cnt, adj_cnt, onp_cnt, c41_cnt, max_cnt)
        res = g_on_cache.get(key)
        if res is None:
            cur = {(z_idx, COV_ZERO): 1.0}
            force_t3_gon = (onp_cnt > 0 or max_cnt > 0)
            for si, cnt in ((IDX['ON_0'], o_cnt), (IDX['ADJ1'], adj_cnt), (IDX['ON_P'], onp_cnt), (IDX['MAX'], max_cnt)):
                if cnt == 0: continue
                lst = []
                for o, cs, pr in CPMF_RI[si]:
                    si_o = z_idx if o not in SLOT else idx_of[proj_c(Z_ST[:SLOT[o]] + (1,) + Z_ST[SLOT[o] + 1:])]
                    if force_t3_gon: si_o = int(t3_of_idx[si_o])
                    lst.append((si_o, cs, pr))
                for _ in range(cnt):
                    nxt = {}
                    g1 = defaultdict(list)
                    for (i1, cs1), pr1 in cur.items(): g1[cs1].append((i1, pr1))
                    g2 = defaultdict(list)
                    for i2, cs2, pr2 in lst: g2[cs2].append((i2, pr2))
                    for cs1, l1 in g1.items():
                        for cs2, l2 in g2.items():
                            csm = cm_c(cs1, cs2)
                            for i1, p1 in l1:
                                row_ap = add_proj_mat[i1]
                                for i2, p2 in l2:
                                    si_n = int(row_ap[i2])
                                    if force_t3_gon: si_n = int(t3_of_idx[si_n])
                                    kk = (si_n, csm)
                                    nxt[kk] = nxt.get(kk, 0.0) + p1 * p2
                    cur = compress_dist_sound(nxt, False, force_t3=force_t3_gon, pr_thr=1e-12) if (len(nxt) > 80) else nxt
            if c41_cnt > 0:
                sh_i = idx_of[proj_c(mk(C4_2=c41_cnt))]
                row_sh = add_proj_mat[sh_i]
                shifted = defaultdict(float)
                for (i1, cs1), pr1 in cur.items(): shifted[(int(row_sh[i1]), cs1)] += pr1
                cur = dict(shifted)
            res = cur
            g_on_cache[key] = res
        return res

    b0_V2 = np.array([cs_to_vec5(cs) for cs in b0_fcs_list], dtype=np.int8)
    b0_idx2_by_m = [[] for _ in range(32)]
    for _j2, _cs2 in enumerate(b0_fcs_list):
        if _cs2[0] <= 2:
            b0_idx2_by_m[cov_mask(_cs2)].append((_j2, _cs2))
    b0_cvec_cache = {}
    def get_b0_cvec(cs1):
        vec = b0_cvec_cache.get(cs1)
        if vec is None:
            v1 = np.array(cs_to_vec5(cs1), dtype=np.int8)
            S = np.minimum(5, v1[None, :] + b0_V2)
            vec = FNA_LUT[S[:, 0], S[:, 1], S[:, 2], S[:, 3], S[:, 4]].copy()
            if cs1[0] <= 2:
                need = 31 ^ cov_mask(cs1)
                for m2 in range(32):
                    if (m2 & need) != need or not b0_idx2_by_m[m2]: continue
                    for j2, cs2 in b0_idx2_by_m[m2]:
                        vec[j2] = cov_val(cm_c(cs1, cs2))
            b0_cvec_cache[cs1] = vec
        return vec

    b0_gon_enc_cache = {}
    def get_b0_gon_enc(o_cnt, adj_cnt, onp_cnt, c41_cnt, max_cnt, extra_tag, extra_pmf):
        gkey = (o_cnt, adj_cnt, onp_cnt, c41_cnt, max_cnt, extra_tag)
        enc = b0_gon_enc_cache.get(gkey)
        if enc is None:
            gon = get_gon(o_cnt, adj_cnt=adj_cnt, onp_cnt=onp_cnt, c41_cnt=c41_cnt, max_cnt=max_cnt)
            if extra_pmf is not None:
                cur = defaultdict(float)
                for (i1, cs1), pr1 in gon.items():
                    row_ap = add_proj_mat[i1]
                    for i_e, cs_e, pr_e in extra_pmf:
                        cur[(int(row_ap[i_e]), cm_c(cs1, cs_e))] += pr1 * pr_e
                gon = dict(cur)
            if not gon:
                enc = None
            else:
                st1_s = sorted(set(i1 for i1, _ in gon))
                cs1_s = list(set(cs1 for _, cs1 in gon))
                st1_p = {i1: p for p, i1 in enumerate(st1_s)}
                cs1_p = {cs1: p for p, cs1 in enumerate(cs1_s)}
                G1 = np.zeros((len(st1_s), len(cs1_s)), dtype=np.float64)
                for (i1, cs1), pr1 in gon.items():
                    G1[st1_p[i1], cs1_p[cs1]] += pr1
                C1 = np.vstack([get_b0_cvec(cs1) for cs1 in cs1_s])
                enc = (np.array(st1_s, dtype=np.int32), np.ascontiguousarray(G1 @ C1))
            b0_gon_enc_cache[gkey] = enc
        return enc

    b0_dist_cache = {}
    def get_b0_dist(o_cnt, k_tuple, adj_cnt, onp_cnt, c41_cnt, max_cnt, extra_tag=None, extra_pmf=None):
        key = (o_cnt, k_tuple, adj_cnt, onp_cnt, c41_cnt, max_cnt, extra_tag)
        res = b0_dist_cache.get(key)
        if res is None:
            enc = get_b0_gon_enc(o_cnt, adj_cnt, onp_cnt, c41_cnt, max_cnt, extra_tag, extra_pmf)
            if enc is None:
                res = []
            else:
                st1_arr, GC = enc
                st2_arr, Fm = F_b0_mats[k_tuple]
                W = GC @ Fm.T
                tgt = add_proj_mat[st1_arr[:, None], st2_arr[None, :]].ravel()
                vec = np.bincount(tgt, weights=W.ravel(), minlength=N_st)
                nz = np.nonzero(vec)[0]
                res = [(int(idx), float(vec[idx])) for idx in nz]
            b0_dist_cache[key] = res
        return res

    # Fast BLAS-factored b=0 S1_W upper-bound evaluator (10,000x faster than Python convolution!)
    ps_s1w, pl_s1w, og_s1w, lv_s1w, lv_s1w_hi, lv_s1w_t3 = split_stay_leave(CPMF_RI[IDX['S1_W']], IDX['W1_W'])
    k_s1w_cap = min(q, 6 if q >= 32 else (5 if q >= 16 else 4))
    fp_s1w = build_powers_idx(lv_s1w, lv_s1w_hi, lv_s1w_t3, k_s1w_cap, is_last=False, hi_from=2, t3_from=3, cut_from=4)
    s1w_fcs_set = set()
    for _d in fp_s1w:
        for _, _cs in _d: s1w_fcs_set.add(_cs)
    s1w_fcs_list = list(s1w_fcs_set)
    s1w_fcs_id = {cs: j for j, cs in enumerate(s1w_fcs_list)}
    s1w_V2 = np.array([cs_to_vec5(cs) for cs in s1w_fcs_list], dtype=np.int8)
    s1w_idx2_by_m = [[] for _ in range(32)]
    for _j2, _cs2 in enumerate(s1w_fcs_list):
        if _cs2[0] <= 2: s1w_idx2_by_m[cov_mask(_cs2)].append((_j2, _cs2))
    s1w_mats = []
    for _d in fp_s1w:
        st2_s = sorted(set(i2 for i2, _ in _d))
        st2_p = {i2: p for p, i2 in enumerate(st2_s)}
        Fm = np.zeros((len(st2_s), len(s1w_fcs_list)), dtype=np.float64)
        for (i2, cs2), pr2 in _d.items(): Fm[st2_p[i2], s1w_fcs_id[cs2]] += pr2
        s1w_mats.append((np.array(st2_s, dtype=np.int32), Fm))
    s1w_cvec_cache = {}
    def get_s1w_cvec(cs1):
        vec = s1w_cvec_cache.get(cs1)
        if vec is None:
            v1 = np.array(cs_to_vec5(cs1), dtype=np.int8)
            S = np.minimum(5, v1[None, :] + s1w_V2)
            vec = FNA_LUT[S[:, 0], S[:, 1], S[:, 2], S[:, 3], S[:, 4]].copy()
            if cs1[0] <= 2:
                need = 31 ^ cov_mask(cs1)
                for m2 in range(32):
                    if (m2 & need) != need or not s1w_idx2_by_m[m2]: continue
                    for j2, cs2 in s1w_idx2_by_m[m2]:
                        vec[j2] = cov_val(cm_c(cs1, cs2))
            s1w_cvec_cache[cs1] = vec
        return vec
    s1w_gon_enc_cache = {}
    def get_s1w_gon_enc(o_rem, adj_cnt, onp_cnt, c41_cnt, max_cnt, ex_tag, ex_pmf):
        gkey = (o_rem, adj_cnt, onp_cnt, c41_cnt, max_cnt, ex_tag)
        enc = s1w_gon_enc_cache.get(gkey)
        if enc is None:
            gon = get_gon(o_rem, adj_cnt=adj_cnt, onp_cnt=onp_cnt, c41_cnt=c41_cnt, max_cnt=max_cnt)
            cur = defaultdict(float)
            for (i1, cs1), pr1 in gon.items():
                row_ap = add_proj_mat[i1]
                for i_e, cs_e, pr_e in ex_pmf:
                    cur[(int(row_ap[i_e]), cm_c(cs1, cs_e))] += pr1 * pr_e
            if not cur:
                enc = None
            else:
                st1_s = sorted(set(i1 for i1, _ in cur))
                cs1_s = list(set(cs1 for _, cs1 in cur))
                st1_p = {i1: p for p, i1 in enumerate(st1_s)}
                cs1_p = {cs1: p for p, cs1 in enumerate(cs1_s)}
                G1 = np.zeros((len(st1_s), len(cs1_s)), dtype=np.float64)
                for (i1, cs1), pr1 in cur.items():
                    G1[st1_p[i1], cs1_p[cs1]] += pr1
                C1 = np.vstack([get_s1w_cvec(cs1) for cs1 in cs1_s])
                enc = (np.array(st1_s, dtype=np.int32), np.ascontiguousarray(G1 @ C1))
            s1w_gon_enc_cache[gkey] = enc
        return enc

    s1w_dist_cache = {}
    def get_s1w_ks_dist(o_rem, adj_cnt, onp_cnt, c41_cnt, max_cnt, ex_tag, ex_pmf, ks):
        key = (o_rem, adj_cnt, onp_cnt, c41_cnt, max_cnt, ex_tag, ks)
        res = s1w_dist_cache.get(key)
        if res is None:
            enc = get_s1w_gon_enc(o_rem, adj_cnt, onp_cnt, c41_cnt, max_cnt, ex_tag, ex_pmf)
            if enc is None:
                res = []
            else:
                st1_arr, GC = enc
                st2_arr, Fm = s1w_mats[ks]
                W = GC @ Fm.T
                tgt = add_proj_mat[st1_arr[:, None], st2_arr[None, :]].ravel()
                vec = np.bincount(tgt, weights=W.ravel(), minlength=N_st)
                nz = np.nonzero(vec)[0]
                res = [(int(idx), float(vec[idx])) for idx in nz]
            s1w_dist_cache[key] = res
        return res
    s1w_ub_cache = {}
    def eval_b0_s1w_ub(o_rem, m_rem, adj_cnt, onp_cnt, c41_cnt, max_cnt, ex_tag, ex_pmf, ex_on_tail, y1_vec):
        key = (o_rem, m_rem, adj_cnt, onp_cnt, c41_cnt, max_cnt, ex_tag, id(y1_vec))
        val = s1w_ub_cache.get(key)
        if val is not None: return val
        son = o_rem + adj_cnt + onp_cnt
        if son >= 6:
            tot = 0.0
            s_surv = {k: p for k, p in on_surv_dist(son)}
            m_on = poiss_bin_all_on(((m_rem, pl_s1w, og_s1w), (max_cnt, P_MAX_ONP, 1.0)))
            comb_on = convolve_on_dists(s_surv, m_on)
            for ko, p_ko in comb_on.items():
                nu = min(q, ko + ex_on_tail)
                tot += p_ko * float(y1_vec[idx_of[mk(MAX=q - nu, ON_P=nu)]])
            s1w_ub_cache[key] = tot
            return tot
        tot = 0.0
        kcap = min(m_rem, k_s1w_cap)
        for ks in range(kcap + 1):
            mu = COMB[m_rem][ks] * (ps_s1w ** (m_rem - ks))
            if mu == 0.0: continue
            stay_i = idx_of[proj_c(mk(W1_W=m_rem - ks))] if (m_rem - ks) > 0 else z_idx
            dist_ks = get_s1w_ks_dist(o_rem, adj_cnt, onp_cnt, c41_cnt, max_cnt, ex_tag, ex_pmf, ks)
            if not dist_ks: continue
            row_st = add_proj_mat[stay_i]
            v = 0.0
            for st_i, pb in dist_ks: v += pb * float(y1_vec[row_st[st_i]])
            tot += mu * v
        if m_rem > kcap:
            td = poiss_bin_tail(((m_rem, pl_s1w, og_s1w),), kcap)
            for k_on, p_kon in td.items():
                for ks_on, p_ks in on_surv_dist(son):
                    nu = min(q, ks_on + k_on + ex_on_tail)
                    tot += p_kon * p_ks * float(y1_vec[idx_of[mk(MAX=q - nu, ON_P=nu)]])
        s1w_ub_cache[key] = tot
        return tot

    use_ex_pref = exact_prefix and (q <= 12)
    if use_ex_pref:
        J0F_TAB, J1_TAB, J1S9_TAB = get_exact_prefix_tables(8 if q <= 8 else 12)
    else:
        J0F_TAB, J1_TAB, J1S9_TAB = J0_FINE_CV, J1_CV, J1_S9_CV

    def build_J1(q_eff, mc_masks):
        out = defaultdict(list)
        inv32 = [32.0 ** (-k) for k in range(q_eff + 1)]
        pow16 = [16.0 ** j for j in range(q_eff + 1)]
        pow15 = [15.0 ** j for j in range(q_eff + 1)]
        pow14 = [14.0 ** j for j in range(q_eff + 1)]
        for k in range(q_eff + 1):
            for o in range(k + 1):
                rem = k - o
                if use_s19:
                    for s9 in range(rem + 1):
                        rem2 = rem - s9
                        for sa in range(rem2 + 1):
                            sb = rem2 - sa
                            k_o = o if use_ex_pref else min(o, 5)
                            k_9 = s9 if use_ex_pref else min(s9, 5)
                            cv_sum = sum(J1S9_TAB[mc][(k_o, k_9, 1 if sa else 0, sb)] for mc in mc_masks)
                            if cv_sum == 0.0: continue
                            val = COMB[k][o] * COMB[rem][s9] * COMB[rem2][sa] * pow16[sa] * pow14[sb] * inv32[k] * cv_sum
                            if val > 0.0: out[k].append((o, s9, sa, sb, val))
                else:
                    for sa in range(rem + 1):
                        sb = rem - sa
                        k_o = o if use_ex_pref else min(o, 5)
                        cv_sum = sum(J1_TAB[mc][(k_o, 1 if sa else 0, sb)] for mc in mc_masks)
                        if cv_sum == 0.0: continue
                        val = COMB[k][o] * COMB[rem][sa] * pow16[sa] * pow15[sb] * inv32[k] * cv_sum
                        if val > 0.0: out[k].append((o, 0, sa, sb, val))
        return out

    tail_b0_cache = {}
    def get_b0_tail(groups_key, cap_k):
        key = (groups_key, cap_k)
        res = tail_b0_cache.get(key)
        if res is None:
            if fine_b0:
                ca, c1, c23, ot = groups_key
                res = poiss_bin_tail_km(((ca, pl_ca, og_ca), (c1, pl_c1, og_c1), (c23, pl_c23, og_c23), (ot, pl_ot, og_ot)), cap_k, cap_max_cfg)
            else:
                ca, cb, ot = groups_key
                res = poiss_bin_tail_km(((ca, pl_ca, og_ca), (cb, pl_cb, og_cb), (ot, pl_ot, og_ot)), cap_k, cap_max_cfg)
            tail_b0_cache[key] = res
        return res

    s1_int, sh_u_int, sh_u1_int, deep_sh_int, deep_tl_int, c2_4_int, c2_3_int = EXT_INT

    # Precompute O(q^2) AO tables for O(q^3) exact coarse b=0 seam (runs in < 0.05s even at q=80!)
    ps_ca_p_all = [ps_ca ** j for j in range(q + 1)]
    ps_ot_p_all = [ps_ot ** j for j in range(q + 1)]
    if not fine_b0:
        ps_cb_p_all = [ps_cb ** j for j in range(q + 1)]

    def eval_seam(q_eff, mc0_masks, mc1_masks, y1_tab, do_b0_comb=False,
                  adj_cnt=0, onp_cnt=0, c41_cnt=0, max_cnt=0, n_min=0):
        y1_coarse = y1_tab[-1]
        n_w2l_cap = len(y1_tab) - 1
        J1 = build_J1(q_eff, mc1_masks)
        inv2q = 2.0 ** (-q_eff)
        inv32 = [32.0 ** (-n) for n in range(q_eff + 1)]
        pow16 = [16.0 ** j for j in range(q_eff + 1)]
        pow8 = [8.0 ** j for j in range(q_eff + 1)]
        pow6 = [6.0 ** j for j in range(q_eff + 1)]
        pow14 = [14.0 ** j for j in range(q_eff + 1)]
        ps_ca_p = ps_ca_p_all
        ps_ot_p = ps_ot_p_all
        if fine_b0:
            ps_c1_p = [ps_c1 ** j for j in range(q_eff + 1)]
            ps_c23_p = [ps_c23 ** j for j in range(q_eff + 1)]
        else:
            ps_cb_p = ps_cb_p_all

        W_dir, W_tail = defaultdict(float), defaultdict(float)
        W_c1 = defaultdict(float) if do_b0_comb else None
        W_sh_u = defaultdict(float) if do_b0_comb else None
        W_sh_u1 = defaultdict(float) if do_b0_comb else None
        W_deep_sh = defaultdict(float) if do_b0_comb else None
        W_deep_tl = defaultdict(float) if do_b0_comb else None
        W_c2_ub = defaultdict(float) if do_b0_comb else None
        W_ctail = defaultdict(float) if do_b0_comb else None
        k_b0_c = min(k_b0, 3) if q >= 20 else k_b0

        # Build factored AO tables over s_ao = ot + ca (exact for n_min == 0 AND n_min == q_eff!)
        use_factored = (n_min == 0) or (n_min == q_eff)
        if use_factored:
            pow_half = [0.5 ** j for j in range(q_eff + 1)]
            pow_qtr = [0.25 ** j for j in range(q_eff + 1)]
            pow_14_64 = [(14.0 / 64.0) ** j for j in range(q_eff + 1)]
            pow_8_64 = [(8.0 / 64.0) ** j for j in range(q_eff + 1)]
            pow_6_64 = [(6.0 / 64.0) ** j for j in range(q_eff + 1)]
            pow_1_64 = [(1.0 / 64.0) ** j for j in range(q_eff + 1)]
            inv_fact = [1.0 / FACT[j] for j in range(q_eff + 1)]
            fq = float(FACT[q_eff])

            AO_dir = [[defaultdict(float) for _ in range(q_eff + 1)] for _ in range(2)]
            AO_tot = [[0.0] * (q_eff + 1) for _ in range(2)]
            AO_m = {}
            if do_b0_comb and q >= 2:
                for tag in ("oo", "oc", "cc", "o1", "c1", "base"):
                    AO_m[tag] = [[defaultdict(float) for _ in range(q_eff + 1)] for _ in range(2)]
            AO_mom = [[None] * (q_eff + 1) for _ in range(2)]

            for s_ao in range(q_eff + 1):
                for caf in (0, 1):
                    if n_min == q_eff:
                        if (caf == 0 and s_ao > 0) or (caf == 1 and s_ao == 0):
                            AO_mom[caf][s_ao] = [0.0] * 10
                            continue
                        ca_rng = (s_ao,)
                    else:
                        ca_rng = (0,) if caf == 0 else range(1, s_ao + 1)
                    mom = [0.0] * 10
                    for ca in ca_rng:
                        ot = s_ao - ca
                        wt_ao = inv_fact[ot] * inv_fact[ca] * pow_half[ot] * pow_qtr[ca]
                        AO_tot[caf][s_ao] += wt_ao
                        if do_b0_comb and q >= 2:
                            o_f, a_f = float(ot), float(ca)
                            mom[0] += wt_ao
                            mom[1] += wt_ao * o_f; mom[2] += wt_ao * a_f
                            mom[3] += wt_ao * o_f * o_f; mom[4] += wt_ao * o_f * a_f; mom[5] += wt_ao * a_f * a_f
                            mom[6] += wt_ao * o_f**3; mom[7] += wt_ao * o_f*o_f*a_f; mom[8] += wt_ao * o_f*a_f*a_f; mom[9] += wt_ao * a_f**3
                        for ka in range(min(ca, k_b0) + 1):
                            w_ka = wt_ao * COMB[ca][ka] * ps_ca_p[ca - ka]
                            for ko in range(min(ot, k_b0 - ka) + 1):
                                AO_dir[caf][s_ao][(ka, ko)] += w_ka * COMB[ot][ko] * ps_ot_p[ot - ko]
                        if do_b0_comb and q >= 2:
                            for tag, mult, ca2, ot2 in (
                                ("base", 1.0, ca, ot),
                                ("oo", ot * (ot - 1), ca, ot - 2),
                                ("oc", 2.0 * ot * ca, ca - 1, ot - 1),
                                ("cc", ca * (ca - 1), ca - 2, ot),
                                ("o1", 2.0 * ot, ca, ot - 1),
                                ("c1", 2.0 * ca, ca - 1, ot),
                            ):
                                if mult <= 0.0 or ca2 < 0 or ot2 < 0: continue
                                d_tgt = AO_m[tag][caf][s_ao]
                                wm = wt_ao * mult
                                for ka in range(min(ca2, k_b0_c) + 1):
                                    w_ka = wm * COMB[ca2][ka] * ps_ca_p[ca2 - ka]
                                    for ko in range(min(ot2, k_b0_c - ka) + 1):
                                        d_tgt[(ka, ko)] += w_ka * COMB[ot2][ko] * ps_ot_p[ot2 - ko]
                    AO_mom[caf][s_ao] = mom

            pl_ao_ub = max(pl_ot, pl_ca)
            og_ao_ub = max(og_ot, og_ca)
            b0_tail_ao_cache = {}
            def get_b0_tail_ao(s_ao_v, grp_rest, cap_k):
                key = (s_ao_v, grp_rest, cap_k)
                r = b0_tail_ao_cache.get(key)
                if r is None:
                    grps = ((s_ao_v, pl_ao_ub, og_ao_ub),) + grp_rest if s_ao_v > 0 else grp_rest
                    r = poiss_bin_tail_km(grps, cap_k, cap_max_cfg)
                    b0_tail_ao_cache[key] = r
                return r

        if fine_b0 and use_factored:
            # Exact O(q^4) factored fine b=0 seam (bit-identical to O(q^5), <0.4s up to q=36!)
            for k in range(q_eff + 1):
                if k not in J1: continue
                fk = inv_fact[k] * pow_1_64[k]
                if fk * fq < 1e-55: break
                kk_0 = k if use_ex_pref else min(k, 5)
                for w in range(q_eff - k + 1):
                    fkw = fq * fk * inv_fact[w] * pow_1_64[w]
                    if fkw < 1e-55: break
                    kw_0 = w if use_ex_pref else min(w, 5)
                    for c1 in range(q_eff - k - w + 1):
                        fkw1 = fkw * inv_fact[c1] * pow_8_64[c1]
                        if fkw1 < 1e-55: continue
                        kc1_0 = c1 if use_ex_pref else min(c1, 5)
                        for c23 in range(q_eff - k - w - c1 + 1):
                            s_ao = q_eff - k - w - c1 - c23
                            fkw12 = fkw1 * inv_fact[c23] * pow_6_64[c23]
                            for caf in (0, 1):
                                if AO_tot[caf][s_ao] == 0.0: continue
                                cv0 = sum(J0F_TAB[mc][(kk_0, kw_0, caf, kc1_0, c23)] for mc in mc0_masks)
                                if cv0 == 0.0: continue
                                p_kw12 = fkw12 * cv0
                                if p_kw12 * AO_tot[caf][s_ao] < 1e-55: continue
                                ao_d = AO_dir[caf][s_ao]
                                for k1 in range(min(c1, k_b0) + 1):
                                    w1 = p_kw12 * COMB[c1][k1] * ps_c1_p[c1 - k1]
                                    for k23 in range(min(c23, k_b0 - k1) + 1):
                                        w12 = w1 * COMB[c23][k23] * ps_c23_p[c23 - k23]
                                        w2l_eff = (c23 - k23) if use_b1_split else 0
                                        lim = k_b0 - k1 - k23
                                        for (ka, ko), wao in ao_d.items():
                                            if ka + ko <= lim:
                                                W_dir[(k, w, w2l_eff, (ka, k1, k23, ko))] += w12 * wao
                                m_b0 = s_ao + c1 + c23
                                if m_b0 > k_b0:
                                    p_tot = p_kw12 * AO_tot[caf][s_ao]
                                    for (km_b, k_on), p_kon in get_b0_tail_ao(s_ao, ((c1, pl_c1, og_c1), (c23, pl_c23, og_c23)), k_b0).items():
                                        m_base = min(cap_max_cfg + 1, km_b + w)
                                        W_tail[(k, m_base, k_on)] += p_tot * p_kon
                                if do_b0_comb and q >= 2:
                                    mom = AO_mom[caf][s_ao]
                                    p_tot = p_kw12 * mom[0]
                                    p_step_ub = [0.0] * 5
                                    for u in range(5):
                                        hot, hca, hc1, hc23 = B0_H_OT[u], B0_H_CA[u], B0_H_C1[u], B0_H_C23[u]
                                        hnot, hnca, hnc1, hnc23 = B0_HN_OT[u], B0_HN_CA[u], B0_HN_C1[u], B0_HN_C23[u]
                                        # 1) pairs in (ot, ca): c1, c23 unchanged
                                        for k1 in range(min(c1, k_b0_c) + 1):
                                            w1 = p_kw12 * COMB[c1][k1] * ps_c1_p[c1 - k1]
                                            for k23 in range(min(c23, k_b0_c - k1) + 1):
                                                w12 = w1 * COMB[c23][k23] * ps_c23_p[c23 - k23]
                                                w2l_eff = (c23 - k23) if use_b1_split else 0
                                                lim = k_b0_c - k1 - k23
                                                if hot > 0.0:
                                                    c_oo = w12 * hot * hot
                                                    for (ka, ko), wao in AO_m["oo"][caf][s_ao].items():
                                                        if ka + ko <= lim: W_c1[(u, k, w, w2l_eff, (ka, k1, k23, ko))] += c_oo * wao
                                                if hot > 0.0 and hca > 0.0:
                                                    c_oc = w12 * hot * hca
                                                    for (ka, ko), wao in AO_m["oc"][caf][s_ao].items():
                                                        if ka + ko <= lim: W_c1[(u, k, w, w2l_eff, (ka, k1, k23, ko))] += c_oc * wao
                                                if hca > 0.0:
                                                    c_cc = w12 * hca * hca
                                                    for (ka, ko), wao in AO_m["cc"][caf][s_ao].items():
                                                        if ka + ko <= lim: W_c1[(u, k, w, w2l_eff, (ka, k1, k23, ko))] += c_cc * wao
                                        # 2) pairs touching 1 in c1 and 1 in (ot, ca): c1 -> c1-1
                                        if hc1 > 0.0 and c1 >= 1:
                                            c1n = c1 - 1
                                            for k1 in range(min(c1n, k_b0_c) + 1):
                                                w1 = p_kw12 * c1 * hc1 * COMB[c1n][k1] * ps_c1_p[c1n - k1]
                                                for k23 in range(min(c23, k_b0_c - k1) + 1):
                                                    w12 = w1 * COMB[c23][k23] * ps_c23_p[c23 - k23]
                                                    w2l_eff = (c23 - k23) if use_b1_split else 0
                                                    lim = k_b0_c - k1 - k23
                                                    if hot > 0.0:
                                                        c_o1 = w12 * hot
                                                        for (ka, ko), wao in AO_m["o1"][caf][s_ao].items():
                                                            if ka + ko <= lim: W_c1[(u, k, w, w2l_eff, (ka, k1, k23, ko))] += c_o1 * wao
                                                    if hca > 0.0:
                                                        c_c1 = w12 * hca
                                                        for (ka, ko), wao in AO_m["c1"][caf][s_ao].items():
                                                            if ka + ko <= lim: W_c1[(u, k, w, w2l_eff, (ka, k1, k23, ko))] += c_c1 * wao
                                        # 3) pairs touching 1 in c23 and 1 in (ot, ca): c23 -> c23-1
                                        if hc23 > 0.0 and c23 >= 1:
                                            c23n = c23 - 1
                                            for k1 in range(min(c1, k_b0_c) + 1):
                                                w1 = p_kw12 * c23 * hc23 * COMB[c1][k1] * ps_c1_p[c1 - k1]
                                                for k23 in range(min(c23n, k_b0_c - k1) + 1):
                                                    w12 = w1 * COMB[c23n][k23] * ps_c23_p[c23n - k23]
                                                    w2l_eff = (c23n - k23) if use_b1_split else 0
                                                    lim = k_b0_c - k1 - k23
                                                    if hot > 0.0:
                                                        c_o1 = w12 * hot
                                                        for (ka, ko), wao in AO_m["o1"][caf][s_ao].items():
                                                            if ka + ko <= lim: W_c1[(u, k, w, w2l_eff, (ka, k1, k23, ko))] += c_o1 * wao
                                                    if hca > 0.0:
                                                        c_c1 = w12 * hca
                                                        for (ka, ko), wao in AO_m["c1"][caf][s_ao].items():
                                                            if ka + ko <= lim: W_c1[(u, k, w, w2l_eff, (ka, k1, k23, ko))] += c_c1 * wao
                                        # 4) pairs inside (c1, c23): (c1,c1), (c1,c23), (c23,c23)
                                        for mult_c, c1n, c23n in (
                                            (c1 * (c1 - 1) * hc1 * hc1, c1 - 2, c23),
                                            (2.0 * c1 * c23 * hc1 * hc23, c1 - 1, c23 - 1),
                                            (c23 * (c23 - 1) * hc23 * hc23, c1, c23 - 2),
                                        ):
                                            if mult_c <= 0.0 or c1n < 0 or c23n < 0: continue
                                            for k1 in range(min(c1n, k_b0_c) + 1):
                                                w1 = p_kw12 * mult_c * COMB[c1n][k1] * ps_c1_p[c1n - k1]
                                                for k23 in range(min(c23n, k_b0_c - k1) + 1):
                                                    w12 = w1 * COMB[c23n][k23] * ps_c23_p[c23n - k23]
                                                    w2l_eff = (c23n - k23) if use_b1_split else 0
                                                    lim = k_b0_c - k1 - k23
                                                    for (ka, ko), wao in AO_m["base"][caf][s_ao].items():
                                                        if ka + ko <= lim: W_c1[(u, k, w, w2l_eff, (ka, k1, k23, ko))] += w12 * wao
                                        bu = c1 * hc1 + c23 * hc23
                                        e_pair = (
                                            hot*hot * (mom[3] - mom[1]) + 2.0*hot*hca * mom[4] + hca*hca * (mom[5] - mom[2])
                                            + 2.0*bu * (hot*mom[1] + hca*mom[2])
                                            + (c1*(c1 - 1)*hc1*hc1 + 2.0*c1*c23*hc1*hc23 + c23*(c23 - 1)*hc23*hc23) * mom[0]
                                        )
                                        e_pair = max(0.0, e_pair)
                                        if m_b0 - 2 > k_b0_c and e_pair > 0.0:
                                            # Sound upper bound on tail after dropping 2 donors:
                                            for (km_b, k_on), p_kon in get_b0_tail_ao(s_ao, ((c1, pl_c1, og_c1), (c23, pl_c23, og_c23)), k_b0_c).items():
                                                m_base = min(cap_max_cfg + 1, km_b + w)
                                                W_ctail[(k, m_base, k_on)] += p_kw12 * e_pair * p_kon
                                        if q_eff >= 3:
                                            bn = c1 * hnc1 + c23 * hnc23 + (w * hW10 * H3_MULT if u == 4 else 0.0)
                                            c_o3 = hot * hnot * hnot
                                            c_o2a = hot * 2.0 * hnot * hnca + hca * hnot * hnot
                                            c_oa2 = hot * hnca * hnca + hca * 2.0 * hnot * hnca
                                            c_a3 = hca * hnca * hnca
                                            c_o2 = hot * 2.0 * bn * hnot + bu * hnot * hnot
                                            c_oa = hot * 2.0 * bn * hnca + hca * 2.0 * bn * hnot + bu * 2.0 * hnot * hnca
                                            c_a2 = hca * 2.0 * bn * hnca + bu * hnca * hnca
                                            c_o1 = hot * bn * bn + bu * 2.0 * bn * hnot
                                            c_a1 = hca * bn * bn + bu * 2.0 * bn * hnca
                                            c_0 = bu * bn * bn
                                            e_unn = (c_o3*mom[6] + c_o2a*mom[7] + c_oa2*mom[8] + c_a3*mom[9]
                                                     + c_o2*mom[3] + c_oa*mom[4] + c_a2*mom[5]
                                                     + c_o1*mom[1] + c_a1*mom[2] + c_0*mom[0])
                                            e_nnn = (
                                                (hnot**3)*mom[6] + 3.0*hnot*hnot*hnca*mom[7] + 3.0*hnot*hnca*hnca*mom[8] + (hnca**3)*mom[9]
                                                + 3.0*bn*(hnot*hnot*mom[3] + 2.0*hnot*hnca*mom[4] + hnca*hnca*mom[5])
                                                + 3.0*bn*bn*(hnot*mom[1] + hnca*mom[2]) + (bn**3)*mom[0]
                                            )
                                            if e_unn > 0.0: W_sh_u[(u, k)] += p_kw12 * e_unn
                                            if e_unn + e_nnn > 0.0: W_sh_u1[(u, k)] += p_kw12 * (e_unn + e_nnn)
                                    if q_eff >= 4:
                                        z_b0 = (s_ao + c1 + c23 + w + k) * hW10 * H3_MULT + (adj_cnt + onp_cnt + c41_cnt + max_cnt) * hMAX * H3_MULT
                                        p_dp_sh, p_dp_tl = p_deep_casc_from_z(q, z_b0)
                                        if p_dp_sh > 0.0:
                                            for u in range(5): W_deep_sh[(u, k)] += p_tot * p_dp_sh
                                        if p_dp_tl > 0.0:
                                            for u in range(5): W_deep_tl[(u, k)] += p_tot * p_dp_tl
                                    if q_eff >= 3:
                                        m_act = float(s_ao + c1 + c23)
                                        p_u_max = [max(B0_H_OT[u], B0_H_CA[u], B0_H_C1[u], B0_H_C23[u]) ** 2 * m_act * max(0.0, m_act - 1.0) for u in range(5)]
                                        for idx_p, (u1, u2, _) in enumerate(c2_4_int):
                                            p12 = p_u_max[u1] * p_u_max[u2]
                                            if p12 > 0.0: W_c2_ub[(idx_p, k)] += p_tot * p12
        elif (not fine_b0) and use_factored:
            # Exact O(q^3) factored coarse b=0 seam for q > 36!
            for k in range(q_eff + 1):
                if k not in J1: continue
                fk = inv_fact[k] * pow_1_64[k]
                if fk * fq < 1e-55: break
                for w in range(q_eff - k + 1):
                    fkw = fq * fk * inv_fact[w] * pow_1_64[w]
                    if fkw < 1e-55: break
                    kk_0 = min(k, 5); kw_0 = min(w, 5)
                    for cb in range(q_eff - k - w + 1):
                        s_ao = q_eff - k - w - cb
                        fkwb = fkw * inv_fact[cb] * pow_14_64[cb]
                        for caf in (0, 1):
                            if AO_tot[caf][s_ao] == 0.0: continue
                            cv0 = sum(J0_CV[mc][(kk_0, kw_0, caf, cb)] for mc in mc0_masks)
                            if cv0 == 0.0: continue
                            p_kwbc = fkwb * cv0
                            if p_kwbc * AO_tot[caf][s_ao] < 1e-55: continue
                            ao_d = AO_dir[caf][s_ao]
                            for kb in range(min(cb, k_b0) + 1):
                                wb = p_kwbc * COMB[cb][kb] * ps_cb_p[cb - kb]
                                lim = k_b0 - kb
                                for (ka, ko), wao in ao_d.items():
                                    if ka + ko <= lim:
                                        W_dir[(k, w, 0, (ka, kb, ko))] += wb * wao
                            m_b0 = s_ao + cb
                            if m_b0 > k_b0:
                                p_tot = p_kwbc * AO_tot[caf][s_ao]
                                for (km_b, k_on), p_kon in get_b0_tail_ao(s_ao, ((cb, pl_cb, og_cb),), k_b0).items():
                                    m_base = min(cap_max_cfg + 1, km_b + w)
                                    W_tail[(k, m_base, k_on)] += p_tot * p_kon
                            if do_b0_comb and q >= 2:
                                mom = AO_mom[caf][s_ao]
                                p_tot = p_kwbc * mom[0]
                                for u in range(5):
                                    hot, hca, hcb = B0_H_OT[u], B0_H_CA[u], B0_H_CB[u]
                                    hnot, hnca, hncb = B0_HN_OT[u], B0_HN_CA[u], B0_HN_CB[u]
                                    for kb in range(min(cb, k_b0_c) + 1):
                                        wb = p_kwbc * COMB[cb][kb] * ps_cb_p[cb - kb]
                                        lim = k_b0_c - kb
                                        if hot > 0.0:
                                            c_oo = wb * hot * hot
                                            for (ka, ko), wao in AO_m["oo"][caf][s_ao].items():
                                                if ka + ko <= lim: W_c1[(u, k, w, 0, (ka, kb, ko))] += c_oo * wao
                                        if hot > 0.0 and hca > 0.0:
                                            c_oc = wb * hot * hca
                                            for (ka, ko), wao in AO_m["oc"][caf][s_ao].items():
                                                if ka + ko <= lim: W_c1[(u, k, w, 0, (ka, kb, ko))] += c_oc * wao
                                        if hca > 0.0:
                                            c_cc = wb * hca * hca
                                            for (ka, ko), wao in AO_m["cc"][caf][s_ao].items():
                                                if ka + ko <= lim: W_c1[(u, k, w, 0, (ka, kb, ko))] += c_cc * wao
                                    if hcb > 0.0 and cb >= 1:
                                        cb2 = cb - 1
                                        for kb in range(min(cb2, k_b0_c) + 1):
                                            wb = p_kwbc * cb * hcb * COMB[cb2][kb] * ps_cb_p[cb2 - kb]
                                            lim = k_b0_c - kb
                                            if hot > 0.0:
                                                c_o1 = wb * hot
                                                for (ka, ko), wao in AO_m["o1"][caf][s_ao].items():
                                                    if ka + ko <= lim: W_c1[(u, k, w, 0, (ka, kb, ko))] += c_o1 * wao
                                            if hca > 0.0:
                                                c_c1 = wb * hca
                                                for (ka, ko), wao in AO_m["c1"][caf][s_ao].items():
                                                    if ka + ko <= lim: W_c1[(u, k, w, 0, (ka, kb, ko))] += c_c1 * wao
                                    if hcb > 0.0 and cb >= 2:
                                        cb2 = cb - 2
                                        for kb in range(min(cb2, k_b0_c) + 1):
                                            wb = p_kwbc * cb * (cb - 1) * hcb * hcb * COMB[cb2][kb] * ps_cb_p[cb2 - kb]
                                            lim = k_b0_c - kb
                                            for (ka, ko), wao in AO_m["base"][caf][s_ao].items():
                                                if ka + ko <= lim: W_c1[(u, k, w, 0, (ka, kb, ko))] += wb * wao
                                    e_pair = (
                                        hot*hot * (mom[3] - mom[1]) + 2.0*hot*hca * mom[4] + hca*hca * (mom[5] - mom[2])
                                        + 2.0*cb*hcb * (hot*mom[1] + hca*mom[2]) + cb*(cb - 1)*hcb*hcb * mom[0]
                                    )
                                    e_pair = max(0.0, e_pair)
                                    if m_b0 - 2 > k_b0_c and e_pair > 0.0:
                                        for (km_b, k_on), p_kon in get_b0_tail_ao(s_ao, ((cb, pl_cb, og_cb),), k_b0_c).items():
                                            m_base = min(cap_max_cfg + 1, km_b + w)
                                            W_ctail[(k, m_base, k_on)] += p_kwbc * e_pair * p_kon
                                    if q_eff >= 3:
                                        bn = cb * hncb + (w * hW10 * H3_MULT if u == 4 else 0.0)
                                        bu = cb * hcb
                                        c_o3 = hot * hnot * hnot
                                        c_o2a = hot * 2.0 * hnot * hnca + hca * hnot * hnot
                                        c_oa2 = hot * hnca * hnca + hca * 2.0 * hnot * hnca
                                        c_a3 = hca * hnca * hnca
                                        c_o2 = hot * 2.0 * bn * hnot + bu * hnot * hnot
                                        c_oa = hot * 2.0 * bn * hnca + hca * 2.0 * bn * hnot + bu * 2.0 * hnot * hnca
                                        c_a2 = hca * 2.0 * bn * hnca + bu * hnca * hnca
                                        c_o1 = hot * bn * bn + bu * 2.0 * bn * hnot
                                        c_a1 = hca * bn * bn + bu * 2.0 * bn * hnca
                                        c_0 = bu * bn * bn
                                        e_unn = (c_o3*mom[6] + c_o2a*mom[7] + c_oa2*mom[8] + c_a3*mom[9]
                                                 + c_o2*mom[3] + c_oa*mom[4] + c_a2*mom[5]
                                                 + c_o1*mom[1] + c_a1*mom[2] + c_0*mom[0])
                                        e_nnn = (
                                            (hnot**3)*mom[6] + 3.0*hnot*hnot*hnca*mom[7] + 3.0*hnot*hnca*hnca*mom[8] + (hnca**3)*mom[9]
                                            + 3.0*bn*(hnot*hnot*mom[3] + 2.0*hnot*hnca*mom[4] + hnca*hnca*mom[5])
                                            + 3.0*bn*bn*(hnot*mom[1] + hnca*mom[2]) + (bn**3)*mom[0]
                                        )
                                        if e_unn > 0.0: W_sh_u[(u, k)] += p_kwbc * e_unn
                                        if e_unn + e_nnn > 0.0: W_sh_u1[(u, k)] += p_kwbc * (e_unn + e_nnn)
                                if q_eff >= 4:
                                    z_b0 = (s_ao + cb + w + k) * hW10 * H3_MULT + (adj_cnt + onp_cnt + c41_cnt + max_cnt) * hMAX * H3_MULT
                                    p_dp_sh, p_dp_tl = p_deep_casc_from_z(q, z_b0)
                                    if p_dp_sh > 0.0:
                                        for u in range(5): W_deep_sh[(u, k)] += p_tot * p_dp_sh
                                    if p_dp_tl > 0.0:
                                        for u in range(5): W_deep_tl[(u, k)] += p_tot * p_dp_tl
                                if q_eff >= 3:
                                    m_act = float(s_ao + cb)
                                    p_u_max = [max(B0_H_OT[u], B0_H_CA[u], B0_H_CB[u]) ** 2 * m_act * max(0.0, m_act - 1.0) for u in range(5)]
                                    for idx_p, (u1, u2, _) in enumerate(c2_4_int):
                                        p12 = p_u_max[u1] * p_u_max[u2]
                                        if p12 > 0.0: W_c2_ub[(idx_p, k)] += p_tot * p12
        else:
            raise RuntimeError(f"Unsupported n_min={n_min} for q_eff={q_eff}")

        sw_idx_cache = {}
        def get_sw_idx(s9, sa, sb, w):
            key = (s9, sa, sb, w)
            si = sw_idx_cache.get(key)
            if si is None:
                si = idx_of[proj_c(mk(S1_9=s9, W1_a=sa, W1_b=sb, W2=w))]
                sw_idx_cache[key] = si
            return si

        def eval_weight_table(W_tab, extra_fn=None):
            by_key = defaultdict(lambda: defaultdict(float))
            for full_k, wt in W_tab.items():
                if wt == 0.0: continue
                if extra_fn is None:
                    k, w, w2l_c, k_tup = full_k; etag = None
                else:
                    etag, k, w, w2l_c, k_tup = full_k
                w2l_i = w2l_c if w2l_c < n_w2l_cap else n_w2l_cap
                for o, s9, sa, sb, p1 in J1[k]:
                    by_key[(o, k_tup, etag)][(s9, sa, sb, w, w2l_i)] += wt * p1
            tot = 0.0
            for (o, k_tup, etag), sw_d in by_key.items():
                son = o + adj_cnt + onp_cnt
                if son >= 6:
                    p_kt = F_b0_mass[k_tup]
                    n_k = sum(k_tup)
                    ex_u = 1 if extra_fn is not None else 0
                    ex_m = 1 if extra_fn is not None else 0
                    son_t = son + max_cnt
                    s_surv_t = on_surv_dist(son_t)
                    for (s9, sa, sb, w, w2l_i), pr_s in sw_d.items():
                        base_nf = s9 + sa + sb + w + c41_cnt + ex_m
                        v_hi = 0.0
                        for ks, p_ks in s_surv_t:
                            nu = min(q, ks + n_k + ex_u)
                            nm = min(q - nu, base_nf + (son_t - ks))
                            v_hi += p_ks * float(y1_coarse[idx_of[proj_c(mk(MAX=nm, ON_P=nu))]])
                        tot += pr_s * p_kt * v_hi
                    continue
                epmf = extra_fn(etag) if extra_fn is not None else None
                b0_d = get_b0_dist(o, k_tup, adj_cnt, onp_cnt, c41_cnt, max_cnt, extra_tag=etag, extra_pmf=epmf)
                if not b0_d: continue
                for (s9, sa, sb, w, w2l_i), pr_s in sw_d.items():
                    row_sw = add_proj_mat[get_sw_idx(s9, sa, sb, w)]
                    y1_u = y1_tab[w2l_i]
                    v = 0.0
                    for st_i, pb in b0_d: v += pb * float(y1_u[row_sw[st_i]])
                    tot += pr_s * v
            return tot

        tot_dir = eval_weight_table(W_dir, extra_fn=None)
        tot_tail = 0.0
        tail_by_ko = defaultdict(float)
        for (k, m_base, k_on), wt in W_tail.items():
            for o, s9, sa, sb, p1 in J1[k]:
                son_t = o + adj_cnt + onp_cnt + max_cnt
                for ks, p_ks in on_surv_dist(son_t):
                    nu = min(q, ks + k_on)
                    nm = min(q - nu, m_base + (k - o) + c41_cnt + (son_t - ks))
                    c = wt * p1 * p_ks * float(y1_coarse[idx_of[proj_c(mk(MAX=nm, ON_P=nu))]])
                    tot_tail += c
                    if diag: tail_by_ko[(o, k_on, nu, nm)] += c
        tot_dir += tot_tail
        if diag and not do_b0_comb:
            print(f"  [SEAM diag q={q}] W_dir={(tot_dir - tot_tail):.4e} ({(tot_dir - tot_tail)/tot_dir*100:.1f}%) | W_tail={tot_tail:.4e} ({tot_tail/tot_dir*100:.1f}%)", flush=True)
            by_osk = defaultdict(float); by_sw = defaultdict(float); by_hi = 0.0
            by_key = defaultdict(lambda: defaultdict(float))
            for (k, w, w2l_c, k_tup), wt in W_dir.items():
                if wt == 0.0: continue
                w2l_i = w2l_c if w2l_c < n_w2l_cap else n_w2l_cap
                for o, s9, sa, sb, p1 in J1[k]:
                    by_key[(o, k_tup)][(s9, sa, sb, w, w2l_i)] += wt * p1
            by_tgt = defaultdict(float); by_on_o = defaultdict(float)
            for (o, k_tup), sw_d in by_key.items():
                son = o + adj_cnt + onp_cnt
                if son >= 6:
                    p_kt = F_b0_mass[k_tup]; n_k = sum(k_tup); son_t = son + max_cnt; s_surv_t = on_surv_dist(son_t)
                    for (s9, sa, sb, w, w2l_i), pr_s in sw_d.items():
                        base_nf = s9 + sa + sb + w + c41_cnt
                        v_hi = sum(p_ks * float(y1_coarse[idx_of[proj_c(mk(MAX=min(q-min(q,ks+n_k), base_nf+son_t-ks), ON_P=min(q,ks+n_k)))]]) for ks, p_ks in s_surv_t)
                        by_hi += pr_s * p_kt * v_hi
                    continue
                b0_d = get_b0_dist(o, k_tup, adj_cnt, onp_cnt, c41_cnt, max_cnt)
                if not b0_d: continue
                for (s9, sa, sb, w, w2l_i), pr_s in sw_d.items():
                    row_sw = add_proj_mat[get_sw_idx(s9, sa, sb, w)]
                    y1_u = y1_tab[w2l_i]
                    v = 0.0
                    for st_i, pb in b0_d:
                        ti = row_sw[st_i]
                        c_st = pr_s * pb * float(y1_u[ti])
                        v += pb * float(y1_u[ti])
                        by_tgt[ti] += c_st
                        st_t = states[ti]
                        n_on_t = st_t[S_ON0] + st_t[S_ONW] + st_t[S_ONP] + st_t[S_ADJ]
                        by_on_o[(o, n_on_t)] += c_st
                    by_osk[(o, sum(k_tup))] += pr_s * v
                    by_sw[s9+sa+sb+w] += pr_s * v
            print(f"    son>=6={by_hi:.4e} ({by_hi/tot_dir*100:.1f}%)", flush=True)
            for (o, sk), vv in sorted(by_osk.items(), key=lambda x: -x[1])[:8]:
                print(f"    W_dir o={o} sum_k={sk}: {vv:.4e} ({vv/tot_dir*100:.1f}%)", flush=True)
            for (o, no), vv in sorted(by_on_o.items(), key=lambda x: -x[1])[:6]:
                print(f"    by (o={o}, n_on_out={no}): {vv:.4e} ({vv/tot_dir*100:.1f}%)", flush=True)
            for ti, vv in sorted(by_tgt.items(), key=lambda x: -x[1])[:8]:
                st_s = {RING_NAMES[j]: states[ti][j] for j in range(NSLOT) if states[ti][j]}
                print(f"    top_tgt {str(st_s):42s}: {vv:.4e} ({vv/tot_dir*100:.1f}%) y1c={y1_coarse[ti]:.3e}", flush=True)

        tot_b0_comb = 0.0
        if do_b0_comb and q >= 2:
            tot_b0_comb += eval_weight_table(W_c1, extra_fn=lambda u: s1_int[u])
            for W_sh, tag_p, ex_arr in ((W_sh_u, "shu", sh_u_int), (W_sh_u1, "shu1", sh_u1_int)):
                by_uo = defaultdict(float)
                for (u, k), wt in W_sh.items():
                    if wt == 0.0: continue
                    for o, s9, sa, sb, p1 in J1[k]:
                        by_uo[(u, o)] += wt * p1
                for (u, o), pr_uo in by_uo.items():
                    k_dr = min(3, q_eff)
                    r_nonon = q_eff - o
                    d_nonon = min(k_dr, r_nonon)
                    o3 = max(0, o - (k_dr - d_nonon))
                    m3 = r_nonon - d_nonon
                    tot_b0_comb += pr_uo * eval_b0_s1w_ub(o3, m3, adj_cnt, onp_cnt, c41_cnt, max_cnt, (tag_p, u), ex_arr[u], 1, y1_coarse)
            for W_dp, dp_tag, dp_ex, dp_tail_on in ((W_deep_sh, "dpsh", deep_sh_int, 1), (W_deep_tl, "dptl", deep_tl_int, 4)):
                by_uo = defaultdict(float)
                for (u, k), wt in W_dp.items():
                    if wt == 0.0: continue
                    for o, s9, sa, sb, p1 in J1[k]:
                        by_uo[(u, o)] += wt * p1
                for (u, o), pr_uo in by_uo.items():
                    k_dr = min(4, q_eff)
                    r_nonon = q_eff - o
                    d_nonon = min(k_dr, r_nonon)
                    o4 = max(0, o - (k_dr - d_nonon))
                    m4 = r_nonon - d_nonon
                    tot_b0_comb += pr_uo * eval_b0_s1w_ub(o4, m4, adj_cnt, onp_cnt, c41_cnt, max_cnt, (dp_tag, u), dp_ex[u], dp_tail_on, y1_coarse)
            by_po = defaultdict(float)
            for (idx_p, k), wt in W_c2_ub.items():
                if wt == 0.0: continue
                for o, s9, sa, sb, p1 in J1[k]:
                    by_po[(idx_p, o)] += wt * p1
            for (idx_p, o), pr_po in by_po.items():
                r_nonon = q_eff - o
                d3n = min(min(3, q_eff), r_nonon); o3 = max(0, o - (min(3, q_eff) - d3n)); m3 = r_nonon - d3n
                v3 = eval_b0_s1w_ub(o3, m3, adj_cnt, onp_cnt, c41_cnt, max_cnt, ("c23", idx_p), c2_3_int[idx_p][2], 2, y1_coarse)
                if q_eff >= 4:
                    d4n = min(4, r_nonon); o4 = max(0, o - (4 - d4n)); m4 = r_nonon - d4n
                    v4 = eval_b0_s1w_ub(o4, m4, adj_cnt, onp_cnt, c41_cnt, max_cnt, ("c24", idx_p), c2_4_int[idx_p][2], 2, y1_coarse)
                    tot_b0_comb += pr_po * max(v3, v4)
                else:
                    tot_b0_comb += pr_po * v3
            for (k, m_base, k_on), wt in W_ctail.items():
                for o, s9, sa, sb, p1 in J1[k]:
                    son_t = o + adj_cnt + onp_cnt + max_cnt
                    for ks, p_ks in on_surv_dist(son_t):
                        nu = min(q, ks + k_on + 1)
                        nm = min(q - nu, m_base + 1 + (k - o) + c41_cnt + (son_t - ks))
                        tot_b0_comb += wt * p1 * p_ks * float(y1_coarse[idx_of[proj_c(mk(MAX=nm, ON_P=nu))]])
        return tot_dir, tot_b0_comb

    direct_bound, _ = eval_seam(q, [0], [0], y1_dir, do_b0_comb=False)

    if include_comb:
        dir_pref_uni_ring, b0_comb_part = eval_seam(q, [0], [0], y1_uni, do_b0_comb=True)
        ring_comb = (dir_pref_uni_ring + b0_comb_part) - direct_bound
    else:
        ring_comb = 0.0

    # 3. Exact 100% Sound Prefix Combiner (l = 9, l = 1..8, l = 0)
    pref_comb = 0.0
    if include_comb and q >= 2:
        p_l9_dir = float(P1_TAB[0, q])
        p_l9_casc = max(0.0, float(C_REC[0, q]) - p_l9_dir)

        v_l9_d, v_l9_dc = eval_seam(q - 2, [0], [16], y1_uni, do_b0_comb=True, adj_cnt=1, c41_cnt=1)
        pref_comb += p_l9_dir * (v_l9_d + v_l9_dc)

        if p_l9_casc > 0.0:
            v_l9_c, v_l9_cc = eval_seam(q - 2, [1], [16], y1_uni, do_b0_comb=True, onp_cnt=2)
            pref_comb += p_l9_casc * (v_l9_c + v_l9_cc)

        if q >= 3:
            p_l8_dir = q * (q - 1) * (q - 2) / (2048.0 ** 3)
            p_l8_casc = 3.0 * (q / 2048.0) * float(C_REC[1, q]) + 2.0 * (float(C_REC[1, q]) ** 2)
            v_58_d, v_58_dc = eval_seam(q - 3, [0], [1, 2, 4, 8], y1_uni, do_b0_comb=True, adj_cnt=1, c41_cnt=1, max_cnt=1)
            v_14_d, v_14_dc = eval_seam(q - 3, [2, 4, 8, 16], [0], y1_uni, do_b0_comb=True, adj_cnt=1, c41_cnt=1, max_cnt=1)
            pref_comb += p_l8_dir * (v_58_d + v_58_dc + v_14_d + v_14_dc)
            if p_l8_casc > 0.0:
                v_58_c, v_58_cc = eval_seam(q - 3, [1], [1, 2, 4, 8], y1_uni, do_b0_comb=True, onp_cnt=3)
                v_14_c, v_14_cc = eval_seam(q - 3, [3, 5, 9, 17], [0], y1_uni, do_b0_comb=True, onp_cnt=3)
                pref_comb += p_l8_casc * (v_58_c + v_58_cc + v_14_c + v_14_cc)

        if q >= 27:
            v_l0, v_l0c = eval_seam(q, [1], [0], y1_uni, do_b0_comb=False, n_min=q)
            pref_comb += (v_l0 + v_l0c)

    total_bound = direct_bound + ring_comb + pref_comb
    cap = ACTIVE_CAPS[q - 1]
    ratio = total_bound * 1e42 / cap
    dt = time.time() - t0
    res = {
        "q": q, "N_st": N_st, "k_hit": k_hit, "k_hit_max": k_hit_max,
        "use_s19": use_s19, "exact_prefix": use_ex_pref, "tier_cfg": tier_cfg,
        "direct_bound": direct_bound, "ring_comb": ring_comb, "pref_comb": pref_comb,
        "total_bound": total_bound, "cap": cap, "ratio": ratio, "runtime_s": dt,
    }
    if return_y:
        res["states"] = [list(st) for st in states]
        res["y_tables"] = {f"y_{b}": y_uni_list[b] for b in range(8)}
    return res


def _worker(args):
    q, k_hit, k_hit_max, tier_cfg, use_s19, exact_prefix, return_y, include_comb = args
    return eval_q_complete(
        q, k_hit=k_hit, k_hit_max=k_hit_max, tier_cfg=tier_cfg,
        include_comb=include_comb, return_y=return_y, use_s19=use_s19, exact_prefix=exact_prefix,
    )


def default_params_for_q(q, force_17=False, force_s19=False, force_ex_pref=False):
    if q <= 4:
        cfg = dict(kon=4, cap_pure=3, cap_mix=3, cap_t2=4, cap_c4=2, nsW_c4=3, noW_cap=2, cap_adj=1, cap_max=4, keep_w2l=False)
        return (4, 4, cfg, force_s19, force_ex_pref)
    if q <= 8:
        cfg = dict(kon=3, cap_pure=2, cap_mix=3, cap_mix_hi=2, cap_t2=6, cap_c4=2, nsW_c4=5, noW_cap=2, cap_adj=1, cap_max=8, keep_w2l=False)
        return (5, 5, cfg, force_s19, force_ex_pref)
    if q <= 12:
        cfg = dict(kon=3, cap_pure=2, cap_mix=3, cap_mix_hi=2, cap_t2=8, cap_c4=2, nsW_c4=6, noW_cap=2, cap_adj=1, cap_max=8, keep_w2l=False)
        return (5, 5, cfg, force_s19, force_ex_pref)
    if q <= 20:
        cfg = dict(kon=3, cap_pure=1, cap_mix=3, cap_mix_hi=1, cap_t2=9, cap_c4=2, nsW_c4=6, noW_cap=2, cap_adj=1, cap_max=10, keep_w2l=False)
        return (6, 5, cfg, False, False)
    if q <= 36:
        cfg = dict(kon=3, cap_pure=1, cap_mix=2, cap_mix_hi=1, cap_t2=12, cap_c4=2, nsW_c4=8, noW_cap=2, cap_adj=1, cap_max=10, keep_w2l=False)
        return (8, 6, cfg, False, False)
    cfg = dict(kon=2, cap_pure=1, cap_mix=2, cap_mix_hi=1, cap_t2=min(q, 8 + q // 4), cap_c4=1, nsW_c4=min(q, 6 + q // 8), noW_cap=1, cap_adj=0, cap_max=10, keep_w2l=False)
    return (10 if q >= 56 else 9, 7, cfg, False, False)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--loads", type=str, default="all", help="Comma-separated loads or 'all'")
    ap.add_argument("--workers", type=int, default=10)
    ap.add_argument("--s19", action="store_true", help="Enable passive S1_9 state for q <= 12")
    ap.add_argument("--exact-prefix", action="store_true", help="Enable exact prefix E3/E4 for q <= 8")
    ap.add_argument("--no-comb", action="store_true", help="Skip ring and prefix combiners (direct bound only)")
    ap.add_argument("--export", action="store_true", help="Write scratch/mean_witnesses_30.json")
    args = ap.parse_args()

    loads = MEAN_LOADS if args.loads == "all" else [int(x) for x in args.loads.split(",")]
    t_all = time.time()
    jobs = [(q, *default_params_for_q(q, force_s19=args.s19, force_ex_pref=args.exact_prefix), args.export, not args.no_comb) for q in loads]

    results = {}
    if len(jobs) == 1 or args.workers <= 1:
        for job in jobs:
            r = _worker(job)
            results[r["q"]] = r
            print(f"  done q={r['q']:2d} N_st={r['N_st']:3d} ratio={r['ratio']:.5f} ({r['runtime_s']:.1f}s)", flush=True)
    else:
        with ProcessPoolExecutor(max_workers=min(args.workers, len(jobs))) as ex:
            futs = [ex.submit(_worker, job) for job in jobs]
            for fut in as_completed(futs):
                r = fut.result()
                results[r["q"]] = r
                print(f"  done q={r['q']:2d} N_st={r['N_st']:3d} ratio={r['ratio']:.5f} ({r['runtime_s']:.1f}s)", flush=True)

    print(f"\n{'q':>3s} | {'N_st':>4s} | {'direct*1e42':>11s} | {'ring_c*1e42':>11s} | {'pref_c*1e42':>11s} | {'total*1e42':>11s} | {'cap':>11s} | {'ratio':>7s} | {'dt':>5s}")
    print("-" * 98)
    max_ratio, worst_q = 0.0, -1
    for q in loads:
        r = results[q]
        if r["ratio"] > max_ratio:
            max_ratio, worst_q = r["ratio"], q
        flag = " PASS" if r["ratio"] < 1.0 else " FAIL!!!"
        print(
            f"{q:3d} | {r['N_st']:4d} | {r['direct_bound']*1e42:11.4e} | {r['ring_comb']*1e42:11.4e} | "
            f"{r['pref_comb']*1e42:11.4e} | {r['total_bound']*1e42:11.4e} | {r['cap']:11.4e} | "
            f"{r['ratio']:7.4f} | {r['runtime_s']:4.1f}s{flag}"
        )
    print("-" * 98)
    print(f"Elapsed wall time: {time.time() - t_all:.1f}s | Max ratio: {max_ratio:.5f} at q={worst_q}")

    if args.export:
        out_path = SCRATCH / "mean_witnesses_30.json"
        payload = {
            "description": "100% sound 10-block sign-free (E0/E1/E2+FnaTab) + Ring/Prefix Combiner witnesses for all 30 meanLoads",
            "ring_m": 2203,
            "hazards_1e9": {
                "hLoFAR": 427246, "hFAR": 468289, "hW2": 492611, "hW10": 980393, "hMAX": 1953125,
                "pw_lo": [round(x * 1e9) for x in pw_lo[:16]],
            },
            "meanLoads": loads,
            "max_ratio": max_ratio,
            "worst_q": worst_q,
            "witnesses": {str(q): results[q] for q in loads},
        }
        with open(out_path, "w") as f:
            json.dump(payload, f)
        sz_mb = out_path.stat().st_size / (1024 * 1024)
        print(f"Exported {out_path} ({sz_mb:.2f} MiB)")


if __name__ == "__main__":
    main()
