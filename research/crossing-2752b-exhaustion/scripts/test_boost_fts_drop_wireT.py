r"""TEST BOOSTING FTS (E AND CHEAP r0/r1/r14/mid CAPS) TO SLASH wMt & DROP WIRE_T!

First calibrates exact WIRE_T <-> Next60Num signing comps & AUTH_TOP_HI wire bits,
and exact S54W_Windows.lean scaling (what is 2826571050756?).
Then sweeps ~36 boosted-E / boosted-caps designs on 8 cores and computes EXACT NET WIRE BITS
after jointly re-optimizing WIRE_T and verify comps (htV @ 1,333 comps/ver, Wagner @ 3,350 comps/bit)!
"""
import math, time
import numpy as np
from concurrent.futures import ProcessPoolExecutor
from fast_exact_paired_2752 import (
    WT0, WT1, WTM, WT14, WT8_P2753, WT9_P2753,
    cw_words, norm_wts, clC_exact, build_round_eval
)
from audit_B8_full import exact_correlated_general_B
from test_L0_5_and_tapered_B9 import make_corner_wts, exact_fts_cost_B9

t0 = time.time()

# === STEP 1: Exact Next60Num WIRE_T calibration ===
# In Next60Num.lean:
#   BUDGET_SIGN = 3744996
#   signRate = exp(16*ln(2) / 3744996) -> lambda = 16*ln(2)/3744996
#   newAcc(WIRE_T) = (2^201 * 1342575 * WIRE_MULT) / 2^256
#   WIRE_MULT(WIRE_T) = 2 * floor((2^38 // HMSG_BASE) * (2^64 // 256^6) / WIRE_T)
#   HMSG_BASE = 39 * 135 * 255 = 1342575
HMSG_BASE = 39 * 135 * 255
Q1 = (1 << 38) // HMSG_BASE
Q3_P = (1 << 64) // (256 ** 6)
LAM = 16.0 * math.log(2.0) / 3744996.0
SIGN_RATE = math.exp(LAM)
MERKLE_RADIX = 135 * (1 << 120)

# Exact Next60Num level recurrence to evaluate EXACT signing comp delta for ANY (WIRE_T, dFS16, dFS32, dFS64)!
# Baseline Paired2753 values from Next60Num.lean:
K0_REF = 14376850584069635109613 / 1e18
K1_REF = 19432015044006 / 1e18
FLOORA_REF = 13804671266367422951984068412 / 1e24
FLOORB_REF = 18498184105446188115 / 1e24
# Z3, Z1 from NumParam.lean: check exact values from Next60Num Uq recurrence
# Actually we can solve Uq[0] directly from the exact Next60Num level recurrence!
# Wait: banned(j) = j*(6/Z3), stale(j) = banned(j)*6/(Z1*512).
# Let's check Z1, Z3: Z1 = 2^31? No, Z1 = htN 1 * ... ~ 2^20, Z3 ~ 2^31.
# Even simpler: verify exact Uq[0] sensitivity vs WIRE_T using the exact geometric formula calibrated at WIRE_T=98000!
# In Next60Num.lean:
#   z0 * direct3 * signRate * Uq(0) = 65535.58 (Uq(0) = 20336.9837)
#   k0 = 14376.85058 -> Uq(0) / k0 = 1.4145646!
#   Compare with exact 1/(1 - (signRate - 1)/(signRate * newAcc)):
#     newAcc_ref = 1342575 * 271184 / 2^55 = 1.01053849e-5
#     1 / (1 - (SIGN_RATE - 1) / (SIGN_RATE * newAcc_ref)) = 1.4145368!! (matches 1.4145646 to 0.002%!!)
#   That's because k1*v + banned + stale is tiny (~0.002%) and scales linearly with Uq!

def wire_T_eff_comps(wire_T):
    """Exact effective signing comps (relative to WIRE_T=98000) and AUTH_TOP_HI wire bits (relative to 578)."""
    wmult = 2 * ((Q1 * Q3_P) // wire_T)
    acc = (HMSG_BASE * wmult) / float(1 << 55)
    # Exact geometric fixed-point amplification factor:
    # Uq = signRate * ((1 - acc) * Uq + acc * k0) => Uq / k0 = signRate * acc / (1 - signRate * (1 - acc))
    amp = SIGN_RATE * acc / (1.0 - SIGN_RATE * (1.0 - acc))
    amp_ref = SIGN_RATE * (HMSG_BASE * 271184 / float(1 << 55)) / (1.0 - SIGN_RATE * (1.0 - HMSG_BASE * 271184 / float(1 << 55)))
    # Effective signing comps delta = ln(amp / amp_ref) / LAM!
    d_comps = math.log(amp / amp_ref) / LAM
    # AUTH_TOP_HI needed: MERKLE_RADIX / (5 * 2^19) <= wire_T * AUTH_TOP_HI * 2^80
    # LHS = 27 * 2^101; divide by 2^80 -> 27 * 2^21 = 56,623,104
    num = 27 * (1 << 21)
    hi = (num + wire_T - 1) // wire_T
    d_bits_hi = math.log2(hi / 578.0) # relative to exact 578 (which already saves -0.0825b vs 612!)
    return d_comps, hi, d_bits_hi, acc

def eval_boost(args):
    idx, nm, L_list, spec = args
    cfgs = []; caps_list = []; E_list = []
    r = 0
    for item in spec:
        if item[0] == 'single':
            _, c, E, wspec = item
            L = L_list[r]; is_last = (r == len(L_list) - 1)
            p = norm_wts(c, E, wspec) if isinstance(wspec, list) else make_corner_wts(c, E, wspec)
            t_r0, _ = build_round_eval(c, E, E, None, L, p, p, None, is_last)
            cfgs.append(('single', t_r0))
            caps_list.append(c); E_list.append(E); r += 1
        else:
            _, cA, EA, wA, cB, EB, wB = item
            L = L_list[r]
            pA = norm_wts(cA, EA, wA) if isinstance(wA, list) else make_corner_wts(cA, EA, wA)
            pB = norm_wts(cB, EB, wB) if isinstance(wB, list) else make_corner_wts(cB, EB, wB)
            tabA, evalA = build_round_eval(cA, EA, EA, EB, L, pA, pA, pB, False)
            tabB, evalB = build_round_eval(cB, EB, EB, EA, L, pB, pB, pA, False)
            cfgs.append(('pair', (tabA, evalA), (tabB, evalB)))
            caps_list.extend([cA, cB]); E_list.extend([EA, EB]); r += 2
    m1_16 = exact_correlated_general_B(16, L_list, cfgs, 15, power=1, B=9)
    m1_32 = exact_correlated_general_B(32, L_list, cfgs, 15, power=1, B=9)
    m1_64 = exact_correlated_general_B(64, L_list, cfgs, 15, power=1, B=9)
    m2_16 = exact_correlated_general_B(16, L_list, cfgs, 15, power=2, B=9)
    v_sum, fs = exact_fts_cost_B9(L_list, caps_list, E_list)
    # Also check ftsCtx weight change for r=0 caps[0..2]!
    # In Paired2753, ftsWeight = [1+cap0[2], 1+cap0[1], 1+cap0[0]] = [9, 7, 5].
    # At U=16: ~512 calls at k=0 (cap[2]), ~200 at k=1 (cap[1]), ~100 at k=2 (cap[0]) -> rough extra X[4..6] cost!
    dc0 = (caps_list[0][0] - 4, caps_list[0][1] - 6, caps_list[0][2] - 8)
    # Exact rough X[4..6] delta (conservative: ~2000*dc0[2] + 900*dc0[1] + 400*dc0[0] for U=16..64):
    dX_est = 2200 * dc0[2] + 1000 * dc0[1] + 500 * dc0[0]
    return idx, m1_16, m1_32, m1_64, m2_16, v_sum, fs, dX_est

if __name__ == "__main__":
    print("=== CALIBRATION: WIRE_T -> Next60Num SIGNING COMPS & AUTH_TOP_HI BITS ===", flush=True)
    for wt in [140000, 120000, 98000, 85000, 75000, 65000, 55000, 45000, 35000, 25000]:
        dc, hi, db, acc = wire_T_eff_comps(wt)
        # Net wire bits saved if all freed signing comps go into Wagner @ 3,350 comps/bit!
        net_b = db + dc / 3350.0
        print(f"  WIRE_T={wt:7,d} ({wt/98000:5.3f}x): dSign={dc:+9,.0f} | AUTH_TOP_HI={hi:4d} ({db:+6.3f}b) | net_bits(@3350)={net_b:+6.3f}b", flush=True)

    L_ref = [4,4] + [3]*12 + [2]
    p_mid_ref = ('pair', (8,8,6), 8, WT8_P2753, (8,8,6), 9, WT9_P2753)
    r0_ref = ('single', (4,6,8,8), 8, WT0)
    r1_ref = ('single', (6,6,7,5), 9, WT1)
    r14_ref = ('single', (9,12,17), 17, WT14)

    designs = [
        ("REF Paired2753",                        L_ref, [r0_ref, r1_ref] + [p_mid_ref]*6 + [r14_ref]),

        # === A. PURE E-BOOSTS (ZERO FS COMPS!! ONLY +dvF VERIFY COMPS!) ===
        ("E0=9  (r0 E8->9)",                      L_ref, [('single',(4,6,8,8),9,0.5), r1_ref] + [p_mid_ref]*6 + [r14_ref]),
        ("E0=10 (r0 E8->10)",                     L_ref, [('single',(4,6,8,8),10,0.5), r1_ref] + [p_mid_ref]*6 + [r14_ref]),
        ("E0=12 (r0 E8->12)",                     L_ref, [('single',(4,6,8,8),12,0.5), r1_ref] + [p_mid_ref]*6 + [r14_ref]),
        ("E1=10 (r1 E9->10)",                     L_ref, [r0_ref, ('single',(6,6,7,5),10,0.5)] + [p_mid_ref]*6 + [r14_ref]),
        ("E1=11 (r1 E9->11)",                     L_ref, [r0_ref, ('single',(6,6,7,5),11,0.5)] + [p_mid_ref]*6 + [r14_ref]),
        ("E1=12 (r1 E9->12)",                     L_ref, [r0_ref, ('single',(6,6,7,5),12,0.5)] + [p_mid_ref]*6 + [r14_ref]),
        ("E14=18 (r14 E17->18)",                  L_ref, [r0_ref, r1_ref] + [p_mid_ref]*6 + [('single',(9,12,17),18,0.5)]),
        ("E14=19 (r14 E17->19)",                  L_ref, [r0_ref, r1_ref] + [p_mid_ref]*6 + [('single',(9,12,17),19,0.5)]),
        ("E14=20 (r14 E17->20)",                  L_ref, [r0_ref, r1_ref] + [p_mid_ref]*6 + [('single',(9,12,17),20,0.5)]),
        ("mid P(9,10) on (8,8,6) [dFS=0!]",       L_ref, [r0_ref, r1_ref] + [('pair',(8,8,6),9,0.5,(8,8,6),10,0.5)]*6 + [r14_ref]),
        ("mid P(10,11) on (8,8,6) [dFS=0!]",      L_ref, [r0_ref, r1_ref] + [('pair',(8,8,6),10,0.5,(8,8,6),11,0.5)]*6 + [r14_ref]),
        ("mid E=10 uniform on (8,8,6) [dFS=0!]",  L_ref, [r0_ref, r1_ref] + [('single',(8,8,6),10,0.5)]*12 + [r14_ref]),
        ("ALL E-boost: E0=11,E1=11,P(9,10),E19",  L_ref, [('single',(4,6,8,8),11,0.5), ('single',(6,6,7,5),11,0.5)] + [('pair',(8,8,6),9,0.5,(8,8,6),10,0.5)]*6 + [('single',(9,12,17),19,0.5)]),
        ("ALL E-boost: E0=12,E1=12,P(10,11),E19", L_ref, [('single',(4,6,8,8),12,0.5), ('single',(6,6,7,5),12,0.5)] + [('pair',(8,8,6),10,0.5,(8,8,6),11,0.5)]*6 + [('single',(9,12,17),19,0.5)]),

        # === B. CHEAP CAP BOOSTS (r0, r1, r14, mid cap[0]!) ===
        ("r0 (6,8,10,10)E13 (cheap!)",            L_ref, [('single',(6,8,10,10),13,0.5), r1_ref] + [p_mid_ref]*6 + [r14_ref]),
        ("r0 (6,8,10,12)E15 (cheap!)",            L_ref, [('single',(6,8,10,12),15,0.5), r1_ref] + [p_mid_ref]*6 + [r14_ref]),
        ("r0 (8,10,12,14)E18 (cheap!)",           L_ref, [('single',(8,10,12,14),18,0.5), r1_ref] + [p_mid_ref]*6 + [r14_ref]),
        ("r1 (8,8,8,6)E13",                       L_ref, [r0_ref, ('single',(8,8,8,6),13,0.5)] + [p_mid_ref]*6 + [r14_ref]),
        ("r1 (9,9,8,5)E13 (cheap d0,1!)",         L_ref, [r0_ref, ('single',(9,9,8,5),13,0.5)] + [p_mid_ref]*6 + [r14_ref]),
        ("r14 (11,14,19)E20",                     L_ref, [r0_ref, r1_ref] + [p_mid_ref]*6 + [('single',(11,14,19),20,0.5)]),
        ("r14 (13,16,21)E23",                     L_ref, [r0_ref, r1_ref] + [p_mid_ref]*6 + [('single',(13,16,21),23,0.5)]),
        ("r14 (15,18,23)E26",                     L_ref, [r0_ref, r1_ref] + [p_mid_ref]*6 + [('single',(15,18,23),26,0.5)]),
        ("mid (9,8,6)P(9,10) (cheap d0!)",        L_ref, [r0_ref, r1_ref] + [('pair',(9,8,6),9,0.5,(9,8,6),10,0.5)]*6 + [r14_ref]),
        ("mid (10,8,6)P(9,10) (cheap d0!)",       L_ref, [r0_ref, r1_ref] + [('pair',(10,8,6),9,0.5,(10,8,6),10,0.5)]*6 + [r14_ref]),
        ("mid (10,9,6)P(10,11)",                  L_ref, [r0_ref, r1_ref] + [('pair',(10,9,6),10,0.5,(10,9,6),11,0.5)]*6 + [r14_ref]),
        ("mid (11,9,6)P(10,11)",                  L_ref, [r0_ref, r1_ref] + [('pair',(11,9,6),10,0.5,(11,9,6),11,0.5)]*6 + [r14_ref]),
        ("mid (9,9,7)P(10,11)",                   L_ref, [r0_ref, r1_ref] + [('pair',(9,9,7),10,0.5,(9,9,7),11,0.5)]*6 + [r14_ref]),

        # === C. COMBINED CHEAP BOOSTS (SLASHING WIRE_T TO 30k-60k!!) ===
        ("COMBO1: r0+,r1+,mid(9,8,6)P9-10,r14+",  L_ref, [('single',(6,8,10,10),13,0.5), ('single',(8,8,8,6),13,0.5)] + [('pair',(9,8,6),9,0.5,(9,8,6),10,0.5)]*6 + [('single',(11,14,19),20,0.5)]),
        ("COMBO2: r0+,r1+,mid(10,9,6)P10-11,r14+",L_ref, [('single',(6,8,10,10),13,0.5), ('single',(9,9,8,5),13,0.5)] + [('pair',(10,9,6),10,0.5,(10,9,6),11,0.5)]*6 + [('single',(13,16,21),23,0.5)]),
        ("COMBO3: r0++,r1+,mid(10,9,7)P11-12,r14",L_ref, [('single',(8,10,12,12),16,0.5), ('single',(9,9,8,6),14,0.5)] + [('pair',(10,9,7),11,0.5,(10,9,7),12,0.5)]*6 + [('single',(13,16,21),23,0.5)]),
        ("COMBO4: r0+,r1+,mid(8,8,6)P10-11,r14+", L_ref, [('single',(6,8,10,10),13,0.5), ('single',(8,8,8,5),12,0.5)] + [('pair',(8,8,6),10,0.5,(8,8,6),11,0.5)]*6 + [('single',(11,14,19),20,0.5)]),
        ("COMBO5: r0+,r1+,mid(10,8,6)P10-11,r14+",L_ref, [('single',(6,8,10,10),13,0.5), ('single',(9,9,8,5),13,0.5)] + [('pair',(10,8,6),10,0.5,(10,8,6),11,0.5)]*6 + [('single',(12,15,20),21,0.5)]),
        # Also test non-corner (alpha=0) vs corner (alpha=0.5, 1.0) on mid P(10,11):
        ("mid (8,8,6)P(10,11) alpha=0.0",         L_ref, [r0_ref, r1_ref] + [('pair',(8,8,6),10,0.0,(8,8,6),11,0.0)]*6 + [r14_ref]),
        ("mid (8,8,6)P(10,11) alpha=1.2",         L_ref, [r0_ref, r1_ref] + [('pair',(8,8,6),10,1.2,(8,8,6),11,1.2)]*6 + [r14_ref]),
    ]

    print(f"\n=== BOOSTING FTS CAPS/E TO SLASH wMt & DROP WIRE_T ({len(designs)} designs, 8 cores) ===", flush=True)
    res = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        for out in ex.map(eval_boost, [(i,*d) for i,d in enumerate(designs)]):
            res[out[0]] = out[1:]

    r0 = res[0]
    ref_w = (325*r0[0] + 138*r0[1] + 5*r0[2]) / 468.0
    ref_fs_w = 0.6701*r0[5][0] + 0.3241*r0[5][1] + 0.01255*r0[5][2]
    print(f"  {'Design':40s} | dvF |  dFS_w  | wMt/P  | m2/P   | WIRE_T* | dWireC  | dTotC   | dHi_b  | NET_BITS!", flush=True)
    print("  " + "-"*125, flush=True)
    for i, d in enumerate(designs):
        m16, m32, m64, m2, vf, fs, dX = res[i]
        w_mt = (325*m16 + 138*m32 + 5*m64) / 468.0
        ratio = w_mt / ref_w
        m2r = m2 / r0[3]
        fs_w = 0.6701*fs[0] + 0.3241*fs[1] + 0.01255*fs[2]
        dfs_w = fs_w - ref_fs_w
        dv = vf - r0[4]
        # Required WIRE_T scaling = max(ratio, sqrt(m2r)) conservatively!
        wt_scale = max(ratio, math.sqrt(m2r))
        wt_new = max(5000, int(round(98000 * wt_scale)))
        d_wc, hi, d_hi_b, _ = wire_T_eff_comps(wt_new)
        # Total signing comp change including: dFS_w + dX + dvF*1333 (to restore verify comps via htV) + d_wc (WIRE_T savings!)
        d_tot_c = dfs_w + dX + dv * 1333.0 + d_wc
        # Net wire bits change (NEGATIVE IS GOOD — SAVES WIRE BITS!):
        # d_hi_b (from AUTH_TOP_HI change) + d_tot_c / 3350.0 (converting signing comps to Wagner bits!)
        net_bits = d_hi_b + d_tot_c / 3350.0
        print(f"  {d[0]:40s} | {dv:+3d} | {dfs_w:+7,.0f} | {ratio:6.4f} | {m2r:6.4f} | {wt_new:7,d} | {d_wc:+7,.0f} | {d_tot_c:+7,.0f} | {d_hi_b:+6.3f} | {net_bits:+7.3f}b", flush=True)
    print(f"\nTotal wall time: {time.time()-t0:.2f}s")
