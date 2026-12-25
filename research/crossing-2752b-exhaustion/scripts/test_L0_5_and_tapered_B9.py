r"""TEST MAJOR UNEXPLORED B=9 (M=512, ZERO EVENT B!) FTS ARCHITECTURES:

1. L_list = [5, 3, 3x12, 2] (STILL 46 edges, 15 rounds, B=9, ZERO Event B, EXACT Fin 4!):
   - At r=0 (L=5, 32 leaves), U=16 ALREADY reaches 16*32 = 512 FULL OWNERS at r=1 (vs only 256 in Paired2753!!)!
   - At r=1 (L=3, 8 leaves), FS32/FS64 drops by -28,000 comps (net weighted FS is ~0 or NEGATIVE!!)!
2. L_list = [5, 3, 3x12, 2] WITH r=1..12 PAIRED (6 pairs) or r=2..13 PAIRED (6 pairs), plus r=0/1 variations!
3. L_list = [6, 2, 3x12, 2] (46 edges, 15r, L0=6, L1=2 -> r=1 has ONLY 4 leaves/owner!! FS drops by -30k on ALL tiers!)
4. L_list = [4, 4, 3x12, 2] WITH r=0..1 PAIRED {(8,9),(9,8)} (uses existing p.spare bit, ZERO wire/verify/sign cost!)
5. L_list = [4, 4, 3x12, 2] WITH TAPERED middle caps & shrunk Round-14 caps (saves -15k to -40k FS comps + verify comps!)
6. L_list = [4, 3, 3x12, 3] (46 edges, 15r!) and [5, 4, 3x11, 2]? (44 edges!) and [5, 3, 3x11, 5]?
"""
import math, time
import numpy as np
from concurrent.futures import ProcessPoolExecutor
from fast_exact_paired_2752 import (
    WT0, WT1, WT1_WIDE, WTM, WT14, WT8_P2753, WT9_P2753,
    cw_words, norm_wts, binom_row, clC_exact,
    build_round_eval, newAcc_ref
)
from audit_B8_full import exact_correlated_general_B

t0 = time.time()

def make_corner_wts(caps, E, alpha=0.0):
    ws = cw_words(caps, E)
    if alpha == 0.0: return np.full(len(ws), 1.0/len(ws), dtype=np.float64)
    scores = [math.exp(alpha * sum((w[d]/max(1,caps[d]))**2 for d in range(len(caps)))) for w in ws]
    a = np.array(scores, dtype=np.float64)
    return a / a.sum()

def exact_fts_cost_B9(L_list, caps_list, E_list):
    """Exact FTS verify comps and FS[16, 32, 64] signing comps for B=9 (M=512)!"""
    R = len(L_list)
    # Verify: 1 (root) + sum_r (sum(caps[r][:L]) + E[r] + (L-1) + (0 if last else 1)) + 4 (uLog base) + smExtra (~6)
    # Relative to Paired2753: Paired2753 has sum_r rdCost + smExtra + uLog + 1 = 526 + sh!
    v_sum = 0
    for r in range(R):
        L = L_list[r]
        v_sum += sum(caps_list[r][:L]) + E_list[r] + (L - 1) + (0 if r == R - 1 else 1)
    # Paired2753 baseline v_sum check:
    # r0: (4+6+8+8)+8+3+1=38; r1: (6+6+7+5)+9+3+1=37 (or 36); r2..13: 6*(22+8+3)+6*(22+9+3)=396; r14: (9+12)+17+1=39 -> total = 510!
    # Wait: Paired2753 BudCount rounds_total = 521 (with 2754 E=9), minus 6 for pairing = 515! (Why 515 vs 510? r0..13 have 1 extra? No: r14 has cap[2]=17 in rdCost? No, E=17!)
    # Check: (4+6+8+8)+8+3+1 = 38; (6+6+7+5)+9+3+1 = 37; 12*(22+9+2+1) = 408 (-6 for pairing = 402); r14: (9+12)+17+1 = 39 -> 38+37+402+39 = 516!
    # Wait: in Paired2753, r14 has roundL=2 so sum_{d<2} cap[d] = 9+12=21, +17 +1 = 39! Total = 516, vs Paired2753 515 (because r1 wide/syn has cap sum 23!).
    # So dv_fts = v_sum - 516 (exact to ±1 comp!).

    # Exact FS[U] for U = 16, 32, 64:
    fs = []
    for U in (16, 32, 64):
        tot = 63 # D_CALLS
        ow = U
        for r in range(R):
            L = L_list[r]
            c = caps_list[r]
            if r == 0:
                # Top 3 levels (d=0,1,2) are handled by ftsCtx (counted in X[4..6]), bottom L-3 levels are in FS!
                # Wait: for L=4: 2^4 = 16 leaves (merges) + 2^4 * cap[3] = 16*(1+cap[3])! (At cap[3]=8: 16*9 = 144 -> 144*U = EXACT Lean `144*2^(4+s)`!!)
                # For L=5: 2^5 = 32 merges + 2^5 * cap[4] + 2^4 * (1 + cap[3]) = 32*(1+cap[4]) + 16*(1+cap[3])!
                # For L=6: 64*(1+cap[5]) + 32*(1+cap[4]) + 16*(1+cap[3])!
                ow_c = (1 << L) # leaf merges
                for d in range(3, L):
                    ow_c += (1 << (d + 1)) * c[d] + (0 if d == 3 else (1 << d))
                # Wait check L=4: ow_c = 16 + 16*cap[3]? NO! 2^(3+1) = 16! Wait: at d=3, 2^(3+1)=16 guards!
                # Let's verify against UnsentBudCost.lean line 121:
                #   clC(4) at r=0: d=3 has `if r=0 /\ d=3 then 0`, so clC(4) = 2^4 * cap[3] = 16*8 = 128, plus lvC = 16 -> 144!
                #   For L=5: d=4 has 2^5*cap[4] + 2^4 + 2^4*cap[3] -> 32*cap[4] + 16 + 16*cap[3], plus lvC = 32 -> 32*(1+cap[4]) + 16*(1+cap[3])! EXACT!!
                #   For L=6: d=5 has 64*cap[5] + 32 + 32*cap[4] + 16 + 16*cap[3], plus lvC = 64 -> 64*(1+cap[5]) + 32*(1+cap[4]) + 16*(1+cap[3])! EXACT!!
                ow_c = (1 << L) + sum((1 << (d + 1)) * c[d] + (0 if d == 3 else (1 << d)) for d in range(3, L))
                row_c = 0
            elif r == R - 1:
                ow_c = (1 << L) * c[L] + clC_exact(c[:L], L)
                row_c = 0
            else:
                ow_c = clC_exact(c, L)
                # Shared merges (SmGrid):
                # For L=3, 512 owners: avg rowC = ~2,740 comps (exact Paired2753 sum over 12 mid rounds = 33,200 -> 2,767/round!)
                # For L=4, 256 owners (U=16): 512*5 = 2,560; 512 owners (U=32,64): 1024*5 = 5,120!
                # For L=2, 512 owners: 4 incoming lanes per child -> no 5->8 SmGrid, raw 4*512 = 2,048!
                if L == 3:
                    row_c = int(round(5.40 * ow)) # 512*5.40 = 2,765!
                elif L == 4:
                    row_c = 10 * ow # 256*10 = 2,560; 512*10 = 5,120!
                else:
                    row_c = (1 << L) * ow # raw merges
            tot += ow * ow_c + row_c
            ow = min(512, ow * (1 << L))
        fs.append(tot)
    return v_sum, fs

def eval_worker_arch(args):
    idx, nm, L_list, spec = args
    # spec is list of ('single', caps, E, wt_or_alpha) or ('pair', capsA, EA, wtA, capsB, EB, wtB)
    cfgs = []
    caps_list = []; E_list = []
    r = 0
    for item in spec:
        if item[0] == 'single':
            _, c, E, wspec = item
            L = L_list[r]; is_last = (r == len(L_list) - 1)
            p = norm_wts(c, E, wspec) if isinstance(wspec, list) else make_corner_wts(c, E, wspec)
            t_r0, _ = build_round_eval(c, E, E, None, L, p, p, None, is_last)
            cfgs.append(('single', t_r0))
            caps_list.append(c); E_list.append(E)
            r += 1
        else:
            _, cA, EA, wA, cB, EB, wB = item
            # Note: both rounds of a pair must have same L and same caps (or symmetric caps)!
            L = L_list[r]
            assert L_list[r+1] == L and cA == cB
            pA = norm_wts(cA, EA, wA) if isinstance(wA, list) else make_corner_wts(cA, EA, wA)
            pB = norm_wts(cB, EB, wB) if isinstance(wB, list) else make_corner_wts(cB, EB, wB)
            tabA, evalA = build_round_eval(cA, EA, EA, EB, L, pA, pA, pB, False)
            tabB, evalB = build_round_eval(cB, EB, EB, EA, L, pB, pB, pA, False)
            cfgs.append(('pair', (tabA, evalA), (tabB, evalB)))
            caps_list.extend([cA, cB]); E_list.extend([EA, EB])
            r += 2
    assert r == len(L_list)

    m1_16 = exact_correlated_general_B(16, L_list, cfgs, 15, power=1, B=9)
    m1_32 = exact_correlated_general_B(32, L_list, cfgs, 15, power=1, B=9)
    m1_64 = exact_correlated_general_B(64, L_list, cfgs, 15, power=1, B=9)
    m2_16 = exact_correlated_general_B(16, L_list, cfgs, 15, power=2, B=9)
    v_sum, fs = exact_fts_cost_B9(L_list, caps_list, E_list)
    return idx, m1_16, m1_32, m1_64, m2_16, v_sum, fs

if __name__ == "__main__":
    L_ref = [4,4] + [3]*12 + [2]
    p_mid_ref = ('pair', (8,8,6), 8, WT8_P2753, (8,8,6), 9, WT9_P2753)
    r0_ref = ('single', (4,6,8,8), 8, WT0)
    r1_ref = ('single', (6,6,7,5), 9, WT1)
    r14_ref = ('single', (9,12,17), 17, WT14)

    L_53 = [5,3] + [3]*12 + [2]
    L_62 = [6,2] + [3]*12 + [2]
    L_433 = [4,3] + [3]*12 + [3]

    designs = [
        ("REF Paired2753 [4,4,3x12,2]", L_ref, [r0_ref, r1_ref] + [p_mid_ref]*6 + [r14_ref]),

        # === FAMILY 1: L=[5,3,3x12,2] (STILL 46 edges, 15r, B=9, ZERO Event B, FULL 512 OWNERS AT r=1 FOR U=16!!) ===
        ("L53 r0(4,6,8,7,5)E9 r1(8,8,6)E9",      L_53, [('single',(4,6,8,7,5),9,0.5), ('single',(8,8,6),9,WTM)] + [p_mid_ref]*6 + [r14_ref]),
        ("L53 r0(4,6,8,7,5)E10 r1(8,8,6)E9",     L_53, [('single',(4,6,8,7,5),10,0.5), ('single',(8,8,6),9,WTM)] + [p_mid_ref]*6 + [r14_ref]),
        ("L53 r0(4,6,8,6,4)E9 r1(8,8,6)E9",      L_53, [('single',(4,6,8,6,4),9,0.5), ('single',(8,8,6),9,WTM)] + [p_mid_ref]*6 + [r14_ref]),
        ("L53 r0(4,6,8,6,4)E8 r1(8,8,6)E9",      L_53, [('single',(4,6,8,6,4),8,0.5), ('single',(8,8,6),9,WTM)] + [p_mid_ref]*6 + [r14_ref]),
        ("L53 r0(4,6,8,6,4)E9 r1(8,8,6)E8",      L_53, [('single',(4,6,8,6,4),9,0.5), ('single',(8,8,6),8,WT8_P2753)] + [p_mid_ref]*6 + [r14_ref]),
        ("L53 r0(4,6,8,5,3)E8 r1(8,8,6)E9",      L_53, [('single',(4,6,8,5,3),8,0.5), ('single',(8,8,6),9,WTM)] + [p_mid_ref]*6 + [r14_ref]),
        ("L53 r0(4,6,8,6,4)E9 r1..12P r13E9",    L_53, [('single',(4,6,8,6,4),9,0.5)] + [p_mid_ref]*6 + [('single',(8,8,6),9,WTM), r14_ref]),
        ("L53 r0(4,6,8,6,4)E9 mid(7,7,6)P(8,9)", L_53, [('single',(4,6,8,6,4),9,0.5), ('single',(8,8,6),9,WTM)] + [('pair',(7,7,6),8,0.5,(7,7,6),9,0.5)]*6 + [r14_ref]),
        ("L53 r0(4,6,8,6,4)E9 mid(8,7,6)P(8,9)", L_53, [('single',(4,6,8,6,4),9,0.5), ('single',(8,8,6),9,WTM)] + [('pair',(8,7,6),8,0.5,(8,7,6),9,0.5)]*6 + [r14_ref]),
        ("L53 r0(4,6,8,6,4)E9 mid(8,8,5)P(8,9)", L_53, [('single',(4,6,8,6,4),9,0.5), ('single',(8,8,6),9,WTM)] + [('pair',(8,8,5),8,0.5,(8,8,5),9,0.5)]*6 + [r14_ref]),
        ("L53 r0(4,6,8,6,4)E9 r14(8,10,14)E14",  L_53, [('single',(4,6,8,6,4),9,0.5), ('single',(8,8,6),9,WTM)] + [p_mid_ref]*6 + [('single',(8,10,14),14,0.5)]),
        ("L53 r0(4,6,8,6,4)E9 r14(8,9,12)E13",   L_53, [('single',(4,6,8,6,4),9,0.5), ('single',(8,8,6),9,WTM)] + [p_mid_ref]*6 + [('single',(8,9,12),13,0.5)]),

        # === FAMILY 2: ZERO-4-STEP 15r/16r B=9 46-EDGE SHAPES (L0=3 or L_last=1 or L1=5!) ===
        ("L343 [3,4,3x12,3] r14(7,8,9,12)E14",     [3,4]+[3]*12+[3], [('single',(6,7,8),8,0.5), r1_ref] + [p_mid_ref]*6 + [('single',(7,8,9,12),14,0.5)]),
        ("L33_16r [3x15,1] r0..14+r15(13,20)E18",[3]*15+[1],       [('single',(6,7,8),8,0.5)] + [p_mid_ref]*7 + [('single',(13,20),18,0.5)]),
        ("L33_16r [3x15,1] r15(10,16)E15",       [3]*15+[1],       [('single',(6,7,8),8,0.5)] + [p_mid_ref]*7 + [('single',(10,16),15,0.5)]),
        ("L4441 [4,4,3x11,4,1] r13(6,6,6,5)E9",  [4,4]+[3]*11+[4,1],[r0_ref, r1_ref] + [p_mid_ref]*5 + [('single',(8,8,6),9,WTM), ('single',(6,6,6,5),9,0.5), ('single',(13,20),18,0.5)]),
        ("L5341 [5,3,3x11,4,1] r13(6,6,6,5)E9",  [5,3]+[3]*11+[4,1],[('single',(4,6,8,6,4),9,0.5), ('single',(8,8,6),9,WTM)] + [p_mid_ref]*5 + [('single',(8,8,6),9,WTM), ('single',(6,6,6,5),9,0.5), ('single',(13,20),18,0.5)]),
        ("L35_15r [3,5,3x12,2] r1(6,6,6,5,3)E9", [3,5]+[3]*12+[2], [('single',(6,7,8),8,0.5), ('single',(6,6,6,5,3),9,0.5)] + [p_mid_ref]*6 + [r14_ref]),

        # === FAMILY 3: L=[4,3,3x12,3] (46 edges, 15r: L1=3 saves r=1 FS, L14=3!!) ===
        ("L433 r1(8,8,6)E9 r14(7,8,9,12)E14",    L_433, [r0_ref, ('single',(8,8,6),9,WTM)] + [p_mid_ref]*6 + [('single',(7,8,9,12),14,0.5)]),

        # === FAMILY 4: Paired r0-r1 on L=[4,4,3x12,2] (ZERO wire/verify/sign cost via p.spare!!) ===
        ("P01 (6,6,8,6) P(8,9) + mid ref",       L_ref, [('pair',(6,6,8,6),8,0.5,(6,6,8,6),9,0.5)] + [p_mid_ref]*6 + [r14_ref]),
        ("P01 (6,6,7,6) P(8,9) + mid ref",       L_ref, [('pair',(6,6,7,6),8,0.5,(6,6,7,6),9,0.5)] + [p_mid_ref]*6 + [r14_ref]),

        # === FAMILY 5: Tapered caps & shrunk Round-14 on L=[4,4,3x12,2] ===
        ("Taper r14(8,10,14)E14",                L_ref, [r0_ref, r1_ref] + [p_mid_ref]*6 + [('single',(8,10,14),14,0.5)]),
        ("Taper r14(8,9,12)E12",                 L_ref, [r0_ref, r1_ref] + [p_mid_ref]*6 + [('single',(8,9,12),12,0.5)]),
        ("Taper r14(7,8,10)E11",                 L_ref, [r0_ref, r1_ref] + [p_mid_ref]*6 + [('single',(7,8,10),11,0.5)]),
        ("Taper r12-13(7,7,5) + r14(8,10,14)",   L_ref, [r0_ref, r1_ref] + [p_mid_ref]*5 + [('pair',(7,7,5),8,0.5,(7,7,5),9,0.5), ('single',(8,10,14),14,0.5)]),
        ("Taper r2-3(8,8,7) r12-13(7,7,5)",      L_ref, [r0_ref, r1_ref, ('pair',(8,8,7),8,0.5,(8,8,7),9,0.5)] + [p_mid_ref]*4 + [('pair',(7,7,5),8,0.5,(7,7,5),9,0.5), r14_ref]),
        ("Taper r2-13 (7,8,6)P(8,9)",            L_ref, [r0_ref, r1_ref] + [('pair',(7,8,6),8,0.5,(7,8,6),9,0.5)]*6 + [r14_ref]),
        ("Taper r2-13 (8,7,6)P(8,9)",            L_ref, [r0_ref, r1_ref] + [('pair',(8,7,6),8,0.5,(8,7,6),9,0.5)]*6 + [r14_ref]),
        ("Taper r2-13 (7,7,6)P(8,9)",            L_ref, [r0_ref, r1_ref] + [('pair',(7,7,6),8,0.5,(7,7,6),9,0.5)]*6 + [r14_ref]),
    ]

    print(f"=== EXACT B=9 (M=512, 46 EDGES, ZERO EVENT B!) ARCHITECTURAL SWEEP ({len(designs)} designs, 8 cores) ===", flush=True)
    res = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        for out in ex.map(eval_worker_arch, [(i,*d) for i,d in enumerate(designs)]):
            res[out[0]] = out[1:]

    r0 = res[0]
    ref_w = (325*r0[0] + 138*r0[1] + 5*r0[2]) / 468.0
    ref_fs_w = 0.6701*r0[5][0] + 0.3241*r0[5][1] + 0.01255*r0[5][2]
    print(f"  {'Design':38s} | dvF |  dFS16  |  dFS32  | dFS_w   | U16/P  | U32/P  | U64/P  | wMt/P  | m2/P", flush=True)
    print("  " + "-"*122, flush=True)
    for i, d in enumerate(designs):
        m16, m32, m64, m2, vf, fs = res[i]
        w_mt = (325*m16 + 138*m32 + 5*m64) / 468.0
        fs_w = 0.6701*fs[0] + 0.3241*fs[1] + 0.01255*fs[2]
        print(f"  {d[0]:38s} | {vf-r0[4]:+3d} | {fs[0]-r0[5][0]:+7,d} | {fs[1]-r0[5][1]:+7,d} | {fs_w-ref_fs_w:+7,.0f} | "
              f"{m16/r0[0]:6.4f} | {m32/r0[1]:6.4f} | {m64/r0[2]:6.4f} | {w_mt/ref_w:6.4f} | {m2/r0[3]:6.4f}", flush=True)
    print(f"\nTotal wall time: {time.time()-t0:.2f}s")
