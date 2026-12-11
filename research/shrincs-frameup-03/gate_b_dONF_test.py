#!/usr/bin/env python3
r"""
Blazing-fast, 100%-SOUND `T_6_dONF` (`dON_F = {rON, rFAR}`) renewal operator test!

Key 100%-Sound Monotone Projection:
  - Core (when `n_onP == 0`, >99.9% of probability mass): exact 4D `(noF, ns, nw, nm)` with
    `noF <= K_ON`, `ns + nw + nm <= K_HOT`.
  - Shell (when `n_onP >= 1` OR `ns+nw+nm > K_HOT` OR `noF > K_ON`): promote `ON_F -> ON_P`
    (sound since `DomRel x ON_F -> DomRel x ON_P`) and `S1, W1 -> MAX` (sound since `S1, W1 <= MAX`),
    leaving ALL `FAR` donors untouched in `FAR`!
  - Cap (`noP > K_ON + 3`): promote remaining `FAR -> MAX`.
"""
import math, sys, time
from collections import defaultdict
from pathlib import Path
import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "research" / "shrincs-frameup-02"))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from tapered_ring_audit import ExactBlockRing
from gate_b_ablation import build_block_T, H_FAR, H_1024, H_MAX


def make_step_dONF(w1_h, shared_to_s1, b0_s1_zero=False):
    def step(st, mc, mw, pr, u, steps, bit, hf, add):
        if st == 'ON_F':
            add(('ON_F', mc, mw | bit), pr * (0.5 - H_FAR * 0.5))
            add(('ON_P', mc, mw | bit), pr * (H_FAR * 0.5))
            nxt_ex = 'C2_IN' if u < steps - 1 else 'MAX'
            add((nxt_ex, mc | bit, mw), pr * 0.5)
        elif st == 'ON_P':
            add(('ON_P', mc, mw | bit), pr * 0.5)
            add(('MAX',  mc | bit, mw), pr * 0.5)
        elif st == 'FAR':
            h = hf
            nxt_c2 = 'C2_IN' if u < steps - 1 else 'MAX'
            nxt_c4 = ('C2_IN' if (shared_to_s1 and u < steps - 1) else 'MAX')
            add(('ON_F',  mc, mw),       pr * (h * 0.5))
            add((nxt_c2,  mc, mw),       pr * (h * 0.5))
            add((nxt_c2,  mc | bit, mw), pr * (h * 0.5))
            add((nxt_c4,  mc, mw | bit), pr * (h * 0.5))
            add(('FAR',   mc, mw),       pr * (1.0 - 2.0 * h))
        elif st == 'C2_IN':
            h = H_FAR
            add(('ON_P', mc, mw),       pr * (h * 0.5))
            add(('MAX',  mc, mw),       pr * (h * 0.5))
            add(('MAX',  mc | bit, mw), pr * (h * 0.5))
            add(('MAX',  mc, mw | bit), pr * (h * 0.5))
            add(('C2_IN',mc, mw),       pr * (1.0 - 2.0 * h))
        elif st == 'S1':
            if b0_s1_zero:
                add(('S1', mc, mw), pr)
            else:
                h = H_FAR
                add(('ON_P', mc, mw),       pr * (h * 0.5))
                add(('MAX',  mc, mw),       pr * (h * 0.5))
                add(('MAX',  mc | bit, mw), pr * (h * 0.5))
                add(('MAX',  mc, mw | bit), pr * (h * 0.5))
                add(('S1',   mc, mw),       pr * (1.0 - 2.0 * h))
        elif st == 'W1':
            h = w1_h
            add(('ON_P', mc, mw),       pr * (h * 0.5))
            add(('MAX',  mc, mw),       pr * (h * 0.5))
            add(('MAX',  mc | bit, mw), pr * (h * 0.5))
            add(('MAX',  mc, mw | bit), pr * (h * 0.5))
            add(('W1',   mc, mw),       pr * (1.0 - 2.0 * h))
        else:  # MAX
            h = H_MAX
            add(('ON_P', mc, mw),       pr * (h * 0.5))
            add(('MAX',  mc, mw),       pr * (h * 0.5))
            add(('MAX',  mc | bit, mw), pr * (h * 0.5))
            add(('MAX',  mc, mw | bit), pr * (h * 0.5))
            add(('MAX',  mc, mw),       pr * (1.0 - 2.0 * h))
    return step


def run_T6_dONF(EB, T_b0, Pm_b0, T_ri, Pm_ri, T_la, q, K_ON=4, K_HOT=3, k_jump=6):
    """
    Fast exact multi-donor engine for 6-state `{0:ON_F, 1:FAR, 2:S1, 3:W1, 4:MAX, 5:ON_P}`!
    States represented as 5-tuple `(noF, ns, nw, nm, noP)`:
      - Core (`noP == 0`): `noF <= K_ON`, `ns + nw + nm <= K_HOT`
      - 2D Shell (`noF == ns == nw == 0`): `noP <= K_ON + 3`, `nm <= q - noP`
      - 1D Cap: `(0, 0, 0, q - noP, noP)` for all `noP <= q`
    """
    sw1 = np.broadcast_to(EB.signs[None, :] / EB.NW, (EB.NW, 1 << EB.g)).ravel().copy()
    As1 = EB.A_int_stay.ravel(); Ae1 = EB.A_int_exit.ravel()

    states = []
    seen = set()
    for noF in range(min(q, K_ON) + 1):
        rem = min(q - noF, K_HOT)
        for ns in range(rem + 1):
            for nw in range(rem - ns + 1):
                for nm in range(rem - ns - nw + 1):
                    st = (noF, ns, nw, nm, 0)
                    if st not in seen: seen.add(st); states.append(st)
    for noP in range(min(q, K_ON + 3) + 1):
        for nm in range(q - noP + 1):
            st = (0, 0, 0, nm, noP)
            if st not in seen: seen.add(st); states.append(st)
    for noP in range(q + 1):
        st = (0, 0, 0, q - noP, noP)
        if st not in seen: seen.add(st); states.append(st)
    idx_of = {st: i for i, st in enumerate(states)}

    def proj(noF, ns, nw, nm, noP):
        st = (noF, ns, nw, nm, noP)
        if st in idx_of:
            return idx_of[st]
        tot_on = noF + noP
        tot_hot = ns + nw + nm
        st2 = (0, 0, 0, tot_hot, tot_on)
        if st2 in idx_of:
            return idx_of[st2]
        return idx_of[(0, 0, 0, q - tot_on, tot_on)]

    def build_M(T_flat, Pm):
        D = T_flat.shape[2]
        N_st = len(states)
        M = np.zeros((N_st, N_st), dtype=np.float64)

        def pow_arr(vec, mp):
            out = np.empty((mp + 1, D), dtype=np.float64)
            out[0] = 1.0
            for k in range(1, mp + 1): out[k] = out[k - 1] * vec
            return out

        P55 = pow_arr(T_flat[5, 5], q); P54 = pow_arr(T_flat[5, 4], q)
        P45 = pow_arr(T_flat[4, 5], q); P44 = pow_arr(T_flat[4, 4], q)
        P11 = pow_arr(T_flat[1, 1], q)
        p_leave_far = float(1.0 - Pm[1, 1])
        p_max_onP = float(Pm[4, 5])
        p_onP_stay = float(Pm[5, 5])

        # Verify 2D shell completeness (`ON_P` only -> {4,5}, `MAX` only -> {4,5}):
        assert abs(Pm[5, 4] + Pm[5, 5] - 1.0) < 1e-12
        assert abs(Pm[4, 4] + Pm[4, 5] - 1.0) < 1e-12

        # Exact small-count multinomial cache for core states (`noF <= K_ON`, `ns,nw,nm <= K_HOT`)
        # Collapse any branch with `noP > 0` immediately to `(0, 0, 0, ns+nw+nm, noF+noP)`!
        M_cache = {}
        def get_m(s_in, cnt):
            if (s_in, cnt) in M_cache: return M_cache[(s_in, cnt)]
            cur = {(0, 0, 0, 0, 0): np.ones(D, dtype=np.float64)}
            active = [o for o in range(6) if Pm[s_in, o] > 0.0]
            for _ in range(cnt):
                nxt = {}
                for k, v in cur.items():
                    for o in active:
                        nk = (k[0]+(o==0), k[1]+(o==2), k[2]+(o==3), k[3]+(o==4), k[4]+(o==5))
                        if nk[4] > 0:
                            nk = (0, 0, 0, nk[1]+nk[2]+nk[3], nk[0]+nk[4])
                        prod = v * T_flat[s_in, o]
                        if nk in nxt: nxt[nk] += prod
                        else: nxt[nk] = prod
                cur = nxt
            M_cache[(s_in, cnt)] = cur
            return cur

        by_nf = defaultdict(list)
        for i, st in enumerate(states):
            by_nf[q - sum(st)].append((i, st))

        for nf, slist in by_nf.items():
            c_cap = min(nf, k_jump)
            c_keys, c_rows = [], []
            P10 = pow_arr(T_flat[1, 0], c_cap)
            P12 = pow_arr(T_flat[1, 2], c_cap)
            P14 = pow_arr(T_flat[1, 4], c_cap)
            for kl in range(c_cap + 1):
                cf = nf - kl; ck = math.comb(nf, kl)
                for c0 in range(kl + 1):
                    for c2 in range(kl - c0 + 1):
                        c4 = kl - c0 - c2
                        if (c0 and Pm[1,0]==0) or (c2 and Pm[1,2]==0) or (c4 and Pm[1,4]==0): continue
                        mult = ck * math.comb(kl, c0) * math.comb(kl - c0, c2)
                        c_keys.append((c0, c2, 0, c4, 0))
                        c_rows.append(mult * (P10[c0] * P12[c2] * P14[c4] * P11[cf]))
            C_mat = np.vstack(c_rows)

            for i, (noF, ns, nw, nm, noP) in slist:
                if nf > c_cap:
                    s_nf = noF + ns + nw + nm + noP
                    for k in range(c_cap + 1, nf + 1):
                        pk = math.comb(nf, k) * (p_leave_far ** k) * ((1.0 - p_leave_far) ** (nf - k))
                        no_ub = min(q, s_nf + k)
                        M[i, proj(0, 0, 0, q - no_ub, no_ub)] += pk

                if noF == 0 and ns == 0 and nw == 0:
                    # Exact blazing-fast 2D `(noP, nm)` shell! (Verified Pm[4,{4,5}]=1 and Pm[5,{4,5}]=1!)
                    a_cap = min(noP, 10)
                    b_cap = min(nm, 6)
                    if noP > a_cap:
                        for ao in range(a_cap + 1, noP + 1):
                            pa = math.comb(noP, ao) * (p_onP_stay ** ao) * ((1.0 - p_onP_stay) ** (noP - ao))
                            no_ub = min(q, ao + b_cap + c_cap)
                            M[i, proj(0, 0, 0, q - no_ub, no_ub)] += pa
                    if nm > b_cap:
                        for bo in range(b_cap + 1, nm + 1):
                            pb = math.comb(nm, bo) * (p_max_onP ** bo) * ((1.0 - p_max_onP) ** (nm - bo))
                            no_ub = min(q, noP + bo + c_cap)
                            M[i, proj(0, 0, 0, q - no_ub, no_ub)] += pb
                    ab_d = {}
                    for ao in range(a_cap + 1):
                        ca = math.comb(noP, ao)
                        for bo in range(b_cap + 1):
                            cb = math.comb(nm, bo)
                            key = (0, 0, 0, (noP - ao) + (nm - bo), ao + bo)
                            vec = (ca * cb) * (P55[ao] * P54[noP - ao] * P45[bo] * P44[nm - bo])
                            if key in ab_d: ab_d[key] += vec
                            else: ab_d[key] = vec
                    ab_keys = list(ab_d.keys())
                    AB_mat = np.vstack([ab_d[k] * sw1 for k in ab_keys])
                else:
                    cur = {(0, 0, 0, 0, 0): np.ones(D, dtype=np.float64)}
                    for s_in, cnt in ((0, noF), (2, ns), (3, nw), (4, nm)):
                        if cnt == 0: continue
                        d2 = get_m(s_in, cnt)
                        nxt = {}
                        for k1, v1 in cur.items():
                            for k2, v2 in d2.items():
                                nk = (k1[0]+k2[0], k1[1]+k2[1], k1[2]+k2[2], k1[3]+k2[3], k1[4]+k2[4])
                                if nk[4] > 0:
                                    nk = (0, 0, 0, nk[1]+nk[2]+nk[3], nk[0]+nk[4])
                                prod = v1 * v2
                                if nk in nxt: nxt[nk] += prod
                                else: nxt[nk] = prod
                        cur = nxt
                    ab_keys = list(cur.keys())
                    AB_mat = np.vstack([cur[k] * sw1 for k in ab_keys])

                G = AB_mat @ C_mat.T
                nz_r, nz_c = np.nonzero(G > 0.0)
                for r_idx, c_idx in zip(nz_r.tolist(), nz_c.tolist()):
                    rk = ab_keys[r_idx]; ck_t = c_keys[c_idx]
                    M[i, proj(rk[0]+ck_t[0], rk[1]+ck_t[1], rk[2]+ck_t[2], rk[3]+ck_t[3], rk[4]+ck_t[4])] += float(G[r_idx, c_idx])
        return M

    M_b0 = build_M(T_b0, Pm_b0)
    M_ri = build_M(T_ri, Pm_ri)
    U_la = T_la.sum(axis=1)
    k_la = np.array([
        float(np.dot((U_la[0]**noF)*(U_la[1]**(q-noF-ns-nw-nm-noP))*(U_la[2]**ns)*(U_la[3]**nw)*(U_la[4]**nm)*(U_la[5]**noP), sw1))
        for (noF, ns, nw, nm, noP) in states
    ])
    M_p = np.zeros((q + 1, q + 1), dtype=np.float64)
    for n_in in range(q + 1):
        for k in range(n_in + 1):
            M_p[n_in, k] = math.comb(n_in, k) * float(np.dot((As1**k) * (Ae1**(n_in - k)), sw1))
    v0 = np.array([math.comb(q, n) * (0.5**q) for n in range(q + 1)], dtype=np.float64)
    v10 = v0 @ M_p @ M_p
    p_f, p_s1, p_m = 1984.0 / 2047.0, 62.0 / 2047.0, 1.0 / 2047.0
    w_init = np.zeros(len(states), dtype=np.float64)
    for no in range(q + 1):
        k_off = q - no
        for ns in range(k_off + 1):
            for nm in range(k_off - ns + 1):
                nf = k_off - ns - nm
                pm = math.comb(k_off, ns) * math.comb(k_off - ns, nm) * (p_s1**ns) * (p_m**nm) * (p_f**nf)
                w_init[proj(no, ns, 0, nm, 0)] += v10[no] * pm
    return float((w_init @ M_b0 @ np.linalg.matrix_power(M_ri, 6)) @ k_la), len(states)


def main():
    t0 = time.time()
    EB = ExactBlockRing(c=6, g=5, E=12, shared=True)
    b0_mix = [
        (1024.0 / 1984.0, [H_1024, H_FAR,  H_FAR,  H_FAR,  H_FAR]),
        ( 512.0 / 1984.0, [0.0,    H_1024, H_FAR,  H_FAR,  H_FAR]),
        ( 256.0 / 1984.0, [0.0,    0.0,    H_1024, H_FAR,  H_FAR]),
        ( 128.0 / 1984.0, [0.0,    0.0,    0.0,    H_1024, H_FAR]),
        (  64.0 / 1984.0, [0.0,    0.0,    0.0,    0.0,    H_1024]),
    ]
    names = ['ON_F', 'FAR', 'S1', 'W1', 'MAX', 'ON_P']
    em = {'ON_F': 0, 'FAR': 1, 'C2_IN': 2, 'S1': 3, 'W1': 1, 'MAX': 4, 'ON_P': 5}

    for label, w1_h, sh_s1 in [
        ("V1: T_6_dONF (W1=1/1024, shared->MAX)", H_1024, False),
        ("V2: T_6_dONF (W1=1/512,  shared->S1) ", H_MAX,  True),
    ]:
        tb0, pb0 = build_block_T(EB, names, make_step_dONF(w1_h, sh_s1, True),  em, 5, False, b0_mix)
        tri, pri = build_block_T(EB, names, make_step_dONF(w1_h, sh_s1, False), em, 5, False)
        tla, _   = build_block_T(EB, names, make_step_dONF(w1_h, sh_s1, False), em, 4, True)
        vals = {}
        for q in (10, 12, 18):
            v, nst = run_T6_dONF(EB, tb0, pb0, tri, pri, tla, q, K_ON=4, K_HOT=3, k_jump=6)
            vals[q] = -math.log2(v)
            print(f"    {label} q={q:2d} (Nst={nst:3d}): {vals[q]:8.4f} b  ({time.time()-t0:.1f}s)", flush=True)
        print(f"  SUMMARY {label}: q=10: {vals[10]:.4f} | q=12: {vals[12]:.4f} | q=18: {vals[18]:.4f}\n", flush=True)


if __name__ == "__main__":
    main()
