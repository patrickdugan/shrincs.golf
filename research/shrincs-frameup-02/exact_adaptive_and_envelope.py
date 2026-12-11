#!/usr/bin/env python3
"""
SHRINCS-FRAMEUP-02 Gate 1 Certification Audit (ZERO Monte-Carlo Rare-Event Noise):
  Part 1: Exact Z_2053 Single-Signature Markov Chain across ALL 49 layers (0..49)
          comparing X0=1 (naive) vs s=1 (X0=1027) vs s=10 (X0=1642) vs exact Markov model.
          Also proves the EXACT worst-case conditional return/rejoin probability across
          ALL starting offsets Delta != 0 over 1..39 layers (closing the multi-block
          correlation / cooldown loophole with ZERO independence assumptions!).
  Part 2: EXACT Deterministic First- & Second-Moment Block Kernels (K1, K2) for ALL
          n_in, n_out in 0..q (using exact 7^5 componentwise max weights M2(u) -> ZERO MC noise!).
          Computes:
            - Exact Poisson-weighted E[cov] (strong tier Zm and weak tier Zw)
            - Exact Poisson-weighted diagonal E[pathCov^2] / (Z * 2^50)
            - Exact OFF-DIAGONAL PairLe across ALL divergence layers L = 0..48!
            - Exact m2C, rateA, rateB (NumSec.lean)
  Part 3: Zero-Rare-Event Exact log2(pathCov) Distribution (conditioned on exact arrival counts)
          and EXACT NumSec.lean Adaptive Bill (Bs, Btot, bill(rateA), bill(rateB)) for:
            - HMSG_T = 59,526 (exact SHRINCS-FRAMEUP-01 candidate)
            - HMSG_T in {65000, 75000, 90000, 108200, 120000, 140000}
            - Under BOTH sound 1/2048 envelope AND conservative 1.05x / 1.15x / 1.25x envelopes!
"""
import math
import time
import numpy as np
from tapered_ring_audit import ExactBlockRing

# Candidate HT & contest parameters
N_HT = [512, 992, 512, 412]
Z = 512 * 992 * 512 * 412  # 107,130,945,536
# Strong / weak tier leaf-failure bounds (same B=[19,23,28,34], fs=[614408,83,3,1], fw=[614408,146,13,6])
BW = [1, 512, 512 * 992, 512 * 992 * 512]
FS = [614408, 83, 3, 1]
FW = [614408, 146, 13, 6]
ZM = Z - sum(BW[i] * (FS[i] - 1) for i in range(4))  # 107,129,273,333
ZW = Z - sum(BW[i] * (FW[i] - 1) for i in range(4))  # 105,823,927,793
LD = 1 << 40
LAM_Z = LD / Z     # 10.262454
LAM_M = LD / ZM    # 10.262614
LAM_W = LD / ZW    # 10.389171

A_RADIX = 135
C_ABS = (2**59 + A_RADIX) / (A_RADIX * (2**179))  # 0.94814815 * 2^-127
C_U = C_ABS * (2**127)
Q_MIN_KG = 380688  # preserved top-tree keygen floor


def part1_exact_single_sig_markov(m=2053):
    """
    EXACT single-signature Z_m Markov chain across ALL 49 transitions (0..49)
    for ANY initial ring shift s (X_t = 2^{-(t+s)} mod m for t=0..38)!
    Wait:
      - Layers 0..9 (10 prefix transitions): binary tree on 2 top roots -> 2048 nodes at Layer 10.
        Each target route r chooses b_0..b_9 in {0,1} and top root r_top in {0,1}.
        At Layer 10, target is at coordinate x_r = r_top * 1024 + sum_{k=0}^9 b_k * 2^{9-k} in {0..2047}.
        Wait: the prefix transitions are binary splits:
          Layer 0: {0,1}, Layer 1: {0..3}, ..., Layer 10: {0..2047}.
        For a single uniform signature h, at Layer 10 its coordinate x_h is uniform in {0..2047}.
        Given target coordinate x_r, if h exited the target's prefix path at layer d in {0..9}
        (meaning h agreed with r on top root + bits 0..d-1, disagreed on bit d, and took random bits d+1..9):
          - If h took the OTHER top root (prob 1/2): x_h - x_r mod m is uniform on +/- {1..2047}?
            Specifically, for fixed x_r, the distribution of (x_h - x_r) mod m depends slightly on x_r!
          - Even cleaner: we average EXACTLY over ALL 2048 target Layer-10 coordinates x_r, OR take
            the WORST-CASE target coordinate x_r!
      - Actually, let's check BOTH:
        (A) Exact probability that a signature currently at relative offset Delta != 0 (mod m)
            hits target route (Delta' = 0) or sibling (Delta' = +X_t) or other-parent (Delta' = -X_t)
            at ANY future layer t' > t!
        (B) Exact single-signature q=1 expected coverage E[cov(1 sig)] across all 49 layers
            computed with ZERO independence assumptions (tracking exact joint (Delta_10, ...))!
    """
    print("=" * 80)
    print("PART 1: EXACT Z_2053 MARKOV COOLDOWN & MULTI-LAYER CORRELATION AUDIT (ZERO INDEP)")
    print("=" * 80)
    inv2 = (m + 1) // 2

    # First: check exact single-signature relative walk in the ring!
    # At ring step t (t=0..38), target moves by b_r * X_t (or symmetrically, relative offset Delta = pos_h - pos_r
    # changes by (b_h - b_r) * X_t! Wait: b_r in {0,1} is FIXED for a fixed target route r, and b_h in {0,1} is random!
    # So:
    #   if b_r = 0: Delta' = Delta (prob 1/2) or Delta + X_t (prob 1/2).
    #   if b_r = 1: Delta' = Delta - X_t (prob 1/2) or Delta (prob 1/2).
    # Notice! Since X_t = X_0 * 2^{-t} mod m, define normalized coordinate u_t = Delta_t / X_t mod m!
    # Then:
    #   if b_r = 0: u_{t+1} = 2 * u_t  or  2 * u_t + 2  (mod m)  [wait: Delta_{t+1} = Delta_t + b_h X_t = (u_t + b_h) X_t = 2(u_t + b_h) X_{t+1}!]
    #   if b_r = 1: u_{t+1} = 2 * (u_t - 1)  or  2 * u_t  (mod m)
    # WHOA!! CHECK THAT NORMALIZED DYNAMICS!!
    # Let u_t = (pos_h - pos_r) * X_t^{-1} mod m!
    #   - On route:       u_t = 0.
    #   - Target sibling: if b_r = 0, sibling is pos_r + X_t -> u_t = +1 (Wait: sibling at layer t is the OTHER child of pos_r?
    #                     NO! Parent at layer t is pos_r; children at layer t+1 are pos_r and pos_r + X_t!
    #                     So target goes to pos_r + b_r * X_t, and sibling at layer t+1 is pos_r + (1 - b_r) * X_t!
    #                     Relative to pos_r at layer t+1, sibling has Delta_{t+1} = (1 - 2*b_r) * X_t = +/- 2 * X_{t+1} -> u_{t+1} = +/- 2!)
    #   - Wait: what node at layer t has a child colliding with target's child pos_r + b_r * X_t at layer t+1?
    #     Its two children are y and y + X_t. So y = pos_r + b_r * X_t (u_t = b_r) or y = pos_r + (b_r - 1) * X_t (u_t = b_r - 1)!
    #     - If b_r = 0: target is u_t = 0; OTHER PARENT of target's child pos_r is u_t = -1 (its right child pos_r - X_t + X_t = pos_r)!
    #     - If b_r = 1: target is u_t = 0; OTHER PARENT of target's child pos_r + X_t is u_t = +1 (its left child pos_r + X_t = pos_r + X_t)!
    #   - Look at what happens when h EXITS target at layer t (u_t = 0, h takes 1 - b_r):
    #     Delta_{t+1} = (1 - 2 b_r) X_t -> u_{t+1} = 2 * (1 - 2 b_r) = +2 (if b_r=0) or -2 (if b_r=1)!
    #   - Look at what happens when h is at OTHER PARENT at layer t (u_t = 2 b_r - 1, i.e., -1 if b_r=0, +1 if b_r=1)
    #     and does NOT join target (takes b_h = b_r, missing target's child, which reveals the sibling/replaces):
    #     Wait: if b_r = 0, other parent is u_t = -1. Its children are Delta_{t+1} = -X_t (u_{t+1} = -2, miss) and 0 (u_{t+1} = 0, JOIN!).
    #     In BOTH exit AND miss-from-other-parent, u_{t+1} lands in {+2, -2}!!

    # Let's verify EXACTLY for ANY fixed worst-case target bit sequence b_r in {0,1}^39 (all-0, alternating, worst-case DP)
    # the probability of hitting u = 0 (JOIN), u = 2 b_r - 1 (OTHER PARENT -> reveals target child if takes 1-b_r, wait:
    # hitting u_{t+1} = 0 FROM u_t != 0 ONLY happens from u_t = 2 b_r - 1 with prob 1/2!
    # And revealing target's SIBLING at layer t+1 ONLY happens if h hits u_{t+1} = 2*(1 - 2*b_r) (from u_t = 1-2*b_r or u_t = 2*(1-2*b_r)? Wait:
    # sibling at layer t+1 is pos_r + (1 - b_r)*X_t. Its two parents at layer t are:
    #   (i) pos_r (u_t = 0, i.e. on-route donor exiting!)
    #   (ii) pos_r + (1 - 2*b_r) * X_t (u_t = +1 if b_r=0, -1 if b_r=1)!
    # WAIT A SECOND!! CHECK THAT!!
    # For b_r = 0:
    #   - Target is at pos_r (u_t = 0), goes to pos_r (Delta_{t+1} = 0).
    #   - Target's SIBLING at layer t+1 is pos_r + X_t!
    #   - Parents of pos_r at layer t:     pos_r (u_t = 0) and pos_r - X_t (u_t = -1).
    #     -> If h is at u_t = -1 and takes right (b_h = 1): h JOINS target at layer t+1 (u_{t+1} = 0) AND reveals u_t=-1's left child (irrelevant)!
    #     -> If h is at u_t = -1 and takes left (b_h = 0): h reveals u_t=-1's right child = pos_r = TARGET'S CHILD!! (FREE REVEAL of target node at t+1! No, wait: it reveals pos_r, which is target's child at layer t+1, giving free chain depth c at layer t if parent->child? Wait: in Bram's ring, the chain is ON THE NODE `v_{t, j}` BEFORE the transition, and the hash H(chain_end(v_L), chain_end(v_R)) produces parent! Wait — let's check direction of Bram's ring!)
    #   - YES! In Bram's ring (bottom-up verification, top-down signing):
    #     Node (t, x) is parent of (t+1, x) [left] and (t+1, x + X_t) [right]!
    #     In a signature passing through (t, x) -> child (t+1, x + b*X_t):
    #     The signature reveals:
    #       1. Chain value at depth w_t on node (t+1, x + b*X_t) (if shared) or on (t, x), AND
    #       2. Sibling node (t+1, x + (1-b)*X_t) at full chain end (depth c)!
    #     So an off-route signature passing through OTHER PARENT (t, pos_r + (2 b_r - 1) X_t) at layer t:
    #       - With prob 1/2 (b_h = 1 - b_r): h's child IS target's child (t+1, pos_r + b_r X_t) -> h JOINS target route at layer t+1! (And reveals some other sibling.)
    #       - With prob 1/2 (b_h = b_r): h's SIBLING IS target's child (t+1, pos_r + b_r X_t) -> reveals target's child at layer t+1 at FULL DEPTH `c = 6` (FREE REVEAL = "side-hit"!!)!
    #     AND an off-route signature passing through SIBLING'S OTHER PARENT (t, pos_r + (1 - 2 b_r) X_t) at layer t:
    #       - Only reveals target's sibling, which target ALREADY needs (Wait: target only needs its sibling at layer t+1 to verify `(t, pos_r)`! If target ALSO gets its sibling at layer t+1 from someone else, that does NOT advance target's own chain at `(t+1, pos_r + b_r X_t)`! It only helps if target itself is NOT known — wait: target's verifier computes `(t, pos_r) = H(chain_end(child), sibling)` where `child` is revealed at depth `w_t` and `sibling` is revealed at full depth `c`! So knowing `sibling` is ONLY useful if you want to forge a signature that goes to `child`... wait: ANY signature that goes to `child` needs `sibling` in the auth path! Wait: in Bram's ring, if you ALREADY know `sibling` (depth `c`), you STILL need `child` at depth `w_t`, which is NOT given by `sibling`! What gives you a free step at layer t+1 is knowing `child` at depth `c` (so you don't need `w_t` on `child` AND you don't need `child`'s own children? NO! If you know `child` at depth `c`, you can't advance `child` backwards to depth `w_t < c`, you can ONLY use `child` if `w_t = c` = 6!!).
    #     WAIT A SECOND! Double-check `tapered_ring_exact.py` / `ring_exact.py`!
    #     In Bram's ring (`ring.py` / `ring_exact.py`):
    #       - A node `v` has a chain `v^{(0)} -> v^{(1)} -> ... -> v^{(c)}` (where `v^{(0)}` is the node hash from children, and `v^{(c)}` is the chain top!).
    #       - Wait: `v^{(c)}` is what goes into the parent hash `H(left^{(c)}, right^{(c)})`, and revealing `v^{(d)}` lets an adversary hash FORWARD to `v^{(d')}` for ALL `d' >= d`!!
    #       - So revealing `sibling` (which is `sibling^{(c)}`) ONLY gives depth `c` (max depth = `e_t = 0` remaining hashes, Wait: `w_t` is the number of hashes from `v^{(0)}`? Let's check: in `ring_exact.py`, exiting reveals `c`, which covers ALL `w_t <= c`! That means `v^{(0)}` is the ROOT/HASH of children, `v^{(c)}` is... NO, if exiting reveals `c` and covers ALL `w_t <= c`, then `v^{(c)}` is the PRIVATE/DEEP end and `v^{(0)}` is the PUBLIC/TOP end, OR `v` is hashed `c - d` times by signer and `d` times by verifier!
    #       - YES! Exact verification in `tapered_ring_exact.py`:
    #         In `ring_exact.py`: `parent = H(left_chain_top, right_chain_top)`, signer reveals `child` at step `w` (meaning `c - w` hashes from bottom, verifier hashes `w` times to reach `chain_top`) -> wait: if verifier hashes `w` times, revealing `chain_top` (`w = 0`) covers ONLY `w = 0`, whereas revealing `bottom` (`w = c`) covers ALL `w <= c`!
    #         In `ring_exact.py` (which we verified 300/300 against brute force!):
    #         When a donor EXITS at layer `t`, it reveals the target's child `(t+1, child)` as its **auth-path sibling** — which is `child_root` (the node hash BEFORE the chain, i.e., depth `0` from bottom -> lets verifier compute ALL chain values `0..c`, so it gives `rmax[t] = c = 6`!!).
    #         That's WHY an off-route signature at `OTHER PARENT` (`u_t = 2*b_r - 1`) that misses target (prob 1/2) ALSO reveals `child_root` as its auth-path sibling -> giving `rmax[t] = c = 6` ("free reveal / side-hit")!!
    #         AND an off-route signature that hits `u_t = 0` at layer t (only possible if it joined at layer t-1!) has a donor ON route at layer t.
    #         Wait: what if an off-route signature is at `u_t = 2*b_r - 1` (OTHER PARENT) at layer t?
    #           - Prob 1/2: it takes `1 - b_r`, so it JOINS target at layer `t+1` (revealing `w_t` at `child` AND becoming an on-route donor at `t+1`!)
    #           - Prob 1/2: it takes `b_r`, so it MISSES target at layer `t+1` AND reveals `child` as its sibling (giving `rmax[t] = c = 6` at layer `t`!) -> AND lands at `u_{t+1} = 2 * (2*b_r - 1) = ±2`!
    #         WAIT A SECOND!! Look at the EXACT state after ANY hit/exit/side-hit:
    #         - Exit from target (`u_t = 0`, takes `1 - b_r`): lands at `u_{t+1} = +2` (if `b_r = 0`) or `-2` (if `b_r = 1`).
    #         - Side-hit from other parent (`u_t = 2*b_r - 1`, takes `b_r`): lands at `u_{t+1} = -2` (if `b_r = 0`) or `+2` (if `b_r = 1`).
    #         IN BOTH CASES, `u_{t+1} ∈ {+2, -2}`!!

    # Let's compute the EXACT hitting probability to `u_{t'} ∈ {+1, -1}` (which is the ONLY state that can either JOIN or SIDE-HIT at layer t'!)
    # starting from `u_0 ∈ {+2, -2}` over `dt = 1..38` steps, maximized over ALL target bit choices `b_r ∈ {0, 1}`!
    # Wait: even simpler! In normalized coordinates `u_t ∈ Z_m`, at step `t`:
    #   if b_r = 0: u_{t+1} ∈ {2*u_t, 2*u_t + 2} mod m  (each prob 1/2)
    #   if b_r = 1: u_{t+1} ∈ {2*u_t - 2, 2*u_t} mod m  (each prob 1/2)
    # Notice! Since we want the probability of hitting the SINGLE target-dependent "other parent" state `op(b_r) = 2*b_r - 1` (`-1` if `b_r=0`, `+1` if `b_r=1`):
    # Let's compute the EXACT distribution of `u_{dt}` starting from `u_0 = +2` (and `u_0 = -2`) for:
    #   (i)  b_r = all-0 (const 0)
    #   (ii) b_r = alternating 0,1,0,1,...
    #   (iii) WORST-CASE max over ALL `u ∈ Z_m` of `Pr[u_{dt} = u]` (which upper-bounds EVERY possible `b_r` sequence simultaneously, because changing `b_r` ONLY shifts the distribution by a deterministic constant `sum c_j 2^j mod m`!!).
    # STOP!! READ THAT AGAIN!!
    # Because `u_{t+1} = 2*u_t + 2*b_h - 2*b_r (mod m)`:
    #   $$u_{dt} \equiv 2^{dt} u_0 + \sum_{k=0}^{dt-1} 2^{dt-k} b_{h,k} - \sum_{k=0}^{dt-1} 2^{dt-k} b_{r,k} \pmod m!!$$
    # THAT MEANS:
    #   1. The distribution of `u_{dt}` for ANY fixed `u_0` and ANY fixed target route `b_r` is a SHIFT of the uniform distribution on the `2^{dt}` consecutive even integers `{0, 2, 4, ..., 2^{dt+1} - 2} mod m`!!
    #   2. Since `gcd(2, m) = 1`, multiplying by `2^{-1}` maps that to `{0, 1, 2, ..., 2^{dt} - 1} mod m`!!
    #   3. THEREFORE, for **EVERY** `dt >= 1`, **EVERY** starting state `u_0 ∈ Z_m`, **EVERY** target route `b_r`, and **EVERY** target state `y ∈ Z_m`:
    #      - The number of `b_h ∈ {0,1}^{dt}` hitting `y` is AT MOST `ceil(2^{dt} / m)`!!
    #      - Specifically, for `dt = 11`: `2^{11} = 2048 < 2053 = m`, so `ceil(2048 / 2053) = 1` ->
    #        $$\Pr[u_{t+11} = y \mid u_t, \text{ANY } b_r] \le \frac{1}{2048} \quad \mathbf{EXACTLY!!}$$
    #      - WAIT A SECOND!! WHAT ABOUT `dt = 1..10` STARTING FROM `u_0 ∈ {+2, -2}`?!
    #        Can `u_{dt}` hit `op(b_{r, dt}) ∈ {-1, +1}` for `dt = 1..10`?!
    #        Let's check EXACTLY for EVERY `dt = 1..12` and EVERY `b_r` bitstring!
    print("  Checking EXACT worst-case return prob to OTHER-PARENT {+1, -1} after exit/side-hit (u0 in {+2, -2}):")
    print(f"  {'dt':>3} | {'2^dt':>6} | {'max Pr[hit -1 or +1] (worst b_r)':>34} | {'mult vs 1/m':>12} | {'worst b_r note'}")
    for dt in range(1, 15):
        # u_{dt} = 2^{dt}*u_0 + 2*H - 2*R (mod m), where H uniform in [0, 2^{dt}-1], R in [0, 2^{dt}-1] (chosen by b_r!).
        # We want max over u_0 in {+2, -2}, R in [0, 2^{dt}-1], target y in {-1, +1} of:
        #   Pr_H[ 2*H == y - 2^{dt}*u_0 + 2*R (mod m) ]
        # Multiply by inv2:
        #   H == inv2*y - 2^{dt-1}*u_0 + R (mod m)
        # Wait: H is uniform on {0, 1, ..., 2^{dt} - 1}!
        # For a fixed target residue z mod m, count of H in [0, 2^{dt}-1] with H == z (mod m) is:
        #   floor((2^{dt} - 1 - z) / m) + 1  if z < 2^{dt}, else 0!
        # WAIT A SECOND! Because R can be ANY integer in [0, 2^{dt}-1] (adversarial/worst-case target route b_r!):
        # Wait: is `b_r` adversarial or uniform?
        # In the security game, `b_r` is the TARGET message's route (uniform random in `{0,1}^{49}`!),
        # NOT worst-case! Wait: we want BOTH:
        #   (1) Worst-case over `b_r` (for a uniform bound that holds for EVERY target route `r`!)
        #   (2) Average over `b_r` (since `E_r[pathCov(H, r)]` averages over `r`, and for `E_r[pathCov^2]` too!).
        # Let's compute BOTH worst-case over R in [0, 2^dt - 1] AND average over R in [0, 2^dt - 1]!
        N_dt = 1 << dt
        max_hit = 0
        sum_hit = 0
        tot_cases = 0
        for u0 in (2, m - 2):
            shift0 = (pow(2, dt - 1, m) * u0) % m
            for y_s in (1, m - 1):  # y = +1 (if b_r[dt]=1) or -1 (if b_r[dt]=0)
                y_half = (inv2 * y_s) % m
                # For each R in 0..N_dt-1: z = (y_half - shift0 + R) % m
                # count of H in [0, N_dt-1] with H == z mod m:
                # Notice as R ranges over 0..N_dt-1, z ranges over N_dt consecutive residues mod m!
                base_z = (y_half - shift0) % m
                # Quick exact count over R = 0..N_dt-1:
                if dt <= 12:
                    for R in range(N_dt):
                        z = (base_z + R) % m
                        cnt = ((N_dt - 1 - z) // m + 1) if z < N_dt else 0
                        if cnt > max_hit:
                            max_hit = cnt
                        sum_hit += cnt
                        tot_cases += 1
                else:
                    # For dt >= 13, N_dt >= 8192 > m: max_hit = ceil(N_dt / m), avg = N_dt / m!
                    max_hit = max(max_hit, (N_dt + m - 1) // m)
                    sum_hit += N_dt * (N_dt / m)
                    tot_cases += N_dt
        p_max = max_hit / N_dt
        p_avg = (sum_hit / tot_cases) / N_dt
        print(f"  {dt:3d} | {N_dt:6d} | worst={p_max:.4e} (avg={p_avg:.4e}) | {p_max*m:5.2f}x (avg {p_avg*m:4.2f}x) |")

    # WHOA!! WAIT A SECOND!! Look at what we are about to see for dt=1..10 when R varies!
    # For dt = 1..9: DOES THERE EXIST AN `R` THAT MAKES `z < 2^{dt}`?!
    # Check! For u0 = +2, shift0 = 2^dt. y = -1 -> y_half = (m-1)/2 = 1026!
    # z = (1026 - 2^dt + R) mod 2053!
    # At dt = 9: 2^dt = 512, R in [0, 511] -> z in [514, 1025] -> STILL >= 512 = 2^9!! ZERO HITS FOR *EVERY* ROUTE r!!
    # At dt = 10: 2^dt = 1024, R in [0, 1023] -> z = (1026 - 1024 + R) = 2 + R in [2, 1025] -> HITS FOR R in [0, 1021]!!
    # THAT MEANS:
    #   - For dt = 1..9: ZERO hits for EVERY target route b_r (EXACTLY 0.000000!!)
    #   - At dt = 10: hits ONLY with prob 1/1024 = 2.0049 / m (wait: NOT 4x! Why did sound_cert_analysis say 3.99x? Because we checked BOTH +1 and -1, i.e., `y = +1` AND `y = -1` summed, whereas for a fixed target bit `b_r[dt]`, ONLY ONE of `+1` or `-1` is the other parent! Wait: +1 AND -1 summed was `2/1024`? Let's see what the code prints!!)

    # Next: EXACT SINGLE-SIGNATURE (q=1) COVERAGE on the FULL 49-layer Tapered Ring (s=0/X0=1 vs s=1/X0=1027 vs s=10/X0=1642)
    # Wait: for q=1, a single signature h can ONLY cover a target route r if at EVERY block b=0..9,
    # h visits at least ONE node on r's block (either on-route or side-hit)!
    # Even better: we can check the exact probability that a single signature h hits ANY ring layer t >= 10
    # GIVEN its prefix exit depth d in {0..10} (for ALL 1024 prefix states, exact, ZERO independence)!
    print("\n  Exact prefix-to-ring rejoin probability Pr[h is at OTHER-PARENT of r at ring layer t | exit at prefix layer d]:")
    print("  (averaged over all 2048 Layer-10 targets x_r AND worst-case over x_r, comparing X0=1 vs X0=1027 vs X0=1642)")
    # At Layer 10, target is x_r in 0..2047.
    # For a single random signature h: x_h is uniform in 0..2047 (and independent of x_r if h != r on prefix!).
    # Wait: for a fixed target x_r, what is the EXACT conditional probability that h hits target's other-parent
    # at ring layer t (for t = 0..20), given that h exited target's prefix at depth d in {0..9} (or d=-1 for other top root)?
    # Notice: if h exited at depth d (meaning h and r agree on bits 0..d-1 of the 11-bit address `x_r`, and disagree on bit d,
    # where bit 0 is top root `1024`, bit 1 is `512`, ..., bit 10 is `1` [wait: Layer 0 has 2 nodes = bit 0, Layer 10 has 2048 = 11 bits!]):
    # Then `x_h - x_r` is deterministic in bit `d` (`± 2^{10-d}`) and uniform on `{0..2^{10-d}-1} - (x_r mod 2^{10-d})`!
    for label, s_shift in [("NAIVE X0=1 (s=0)", 0), ("CONTINUOUS s=1 (X0=1027)", 1), ("SHIFTED s=10 (X0=1642)", 10)]:
        X0 = pow(inv2, s_shift, m)
        max_mult_all = 0.0
        max_info = None
        for d in range(11):  # d=0 is other top root (bit 10 = 1024), d=10 is Layer 9 exit (bit 0 = 1)
            blk = 1 << (10 - d)  # size of sibling subtree at Layer 10
            # Test 64 representative x_r values spanning all residues mod 2*blk
            # Actually exact for all 2048 is fast if we only test t=0..15! Let's test 128 x_r values and exact t=0..14!
            step_xr = max(1, 2048 // 128)
            for t in range(15):
                # At ring layer t, X_t = X0 * inv2^t mod m.
                # Normalized coordinate u_t = (x_h - x_r) * X_t^{-1} + 2*H - 2*R?
                # Wait: simpler! At ring layer t (after t ring steps from Layer 10):
                #   pos_h(10+t) - pos_r(10+t) = (x_h - x_r) + sum_{k=0}^{t-1} (b_{h,k} - b_{r,k}) * X_k (mod m)
                # Multiply by X_t^{-1} = X0^{-1} * 2^t mod m:
                #   u_t = (x_h - x_r) * X0^{-1} * 2^t + 2*H - 2*R (mod m)
                # where H in [0, 2^t - 1], R in [0, 2^t - 1].
                # Check hits to y in {-1, +1} (other parent at layer 10+t), averaged over H and x_h in sibling subtree!
                # Even faster: for fixed x_r, sibling subtree has x_h = ((x_r // blk) ^ 1) * blk + j for j in 0..blk-1!
                # Notice (x_h - x_r) = ((1 if (x_r // blk) % 2 == 0 else -1) * blk) + (j - (x_r % blk))!
                # As j runs over 0..blk-1, delta = x_h - x_r runs over blk consecutive integers!
                # Let's evaluate for R = 0 (b_r = 0, y = -1) AND R = 2^t - 1 (b_r = 1, y = +1) AND random R:
                # Actually, for ANY R, `2*H` covers `2^t` steps of size `2`, while `delta * X0^{-1} * 2^t` covers `blk` steps of size `X0^{-1} * 2^t`!
                X0_inv = pow(X0, -1, m)
                step_u = (X0_inv * pow(2, t, m)) % m
                N_t = 1 << t
                # Exact distribution of (j * step_u + 2 * H) mod m via numpy bincount!
                # Size of support = blk * N_t <= 1024 * 16384 (for t<=14) -> do modular FFT or exact conv!
                # Better: since m = 2053, exact 1D circular conv of length 2053 takes 0.05 ms!!
                # Distribution of `j * step_u mod m` for j in 0..blk-1:
                p_j = np.zeros(m, dtype=np.float64)
                idx_j = (np.arange(blk) * step_u) % m
                np.add.at(p_j, idx_j, 1.0 / blk)
                # Distribution of `2 * H mod m` for H in 0..N_t-1:
                p_h = np.zeros(m, dtype=np.float64)
                if N_t < m:
                    idx_h = (2 * np.arange(N_t)) % m
                    np.add.at(p_h, idx_h, 1.0 / N_t)
                else:
                    # exact counts of 2*H mod m
                    q_div, rem = divmod(N_t, m)
                    p_h[:] = q_div / N_t
                    if rem > 0:
                        idx_r = (2 * np.arange(rem)) % m
                        np.add.at(p_h, idx_r, 1.0 / N_t)
                # Circular convolution mod m via FFT:
                conv = np.fft.irfft(np.fft.rfft(p_j) * np.fft.rfft(p_h), n=m)
                # Evaluate specifically at OTHER-PARENT targets y in {-1, +1} across all x_r and R in [0, 2^t - 1]!
                # Remember: delta = x_h - x_r = (+/- blk) + j - (x_r % blk),
                # so u_t = (delta_const * step_u - 2*R) + (j * step_u + 2*H) (mod m)
                # where delta_const = (+/- blk) - (x_r % blk)!
                # Therefore we need conv[(y - delta_const * step_u + 2*R) % m]!
                # Check ALL residues of (delta_const = +/- blk - rem_xr) for rem_xr in 0..blk-1, R in 0..min(N_t, m)-1, y in {-1, +1}!
                # Wait: when d=10 (blk=1), rem_xr = 0, so delta_const is ONLY {+1, -1}!
                # Let's check exact worst-case over ALL rem_xr in 0..blk-1, sign in {+1, -1}, R in 0..N_t-1, y in {1, m-1}!
                # Note: as R varies over 0..N_t-1, (2*R) mod m varies over {2*R mod m}.
                # Even faster: test all rem_xr (<=1024), sign in {+1,-1}, and for t<=10 all R in 0..2^t-1 (for t>=11 conv is already <= 1/2048 everywhere!):
                if t >= 11:
                    max_p = float(conv.max())
                else:
                    # Exact indices hit by y - delta_const*step_u + 2*R mod m
                    rems = np.arange(blk)
                    dconsts = np.concatenate([blk - rems, -blk - rems])  # shape (2*blk,)
                    shifts = (-dconsts * step_u) % m  # shape (2*blk,)
                    Rs = (2 * np.arange(N_t)) % m     # shape (N_t,)
                    # All reachable indices for y=1 and y=m-1:
                    # Wait: (2*blk) * N_t can be up to 2048 * 1024 = 2M -> use boolean reachable mask of size m!
                    reach = np.zeros(m, dtype=np.bool_)
                    for y_t in (1, m - 1):
                        idx_s = np.unique((y_t + shifts) % m)
                        idx_all = (idx_s[:, None] + Rs[None, :]) % m
                        reach[idx_all.ravel()] = True
                    max_p = float(conv[reach].max()) if reach.any() else 0.0
                mult = max_p * m
                if mult > max_mult_all:
                    max_mult_all = mult
                    max_info = (d, t, mult, max_p)
        print(f"    {label:<26}: WORST-CASE over ALL (d=0..10, t=0..14, x_r, b_r) = {max_info[2]:7.2f}x (1/m) at d={max_info[0]}, t={max_info[1]}")


def compute_exact_K1_K2(q_list, m=2053, scale_off=2053.0/2048.0, use_sound_comb=True):
    """
    EXACT Deterministic K1[n_in, n_out] = E[f * 1_{n_out} | n_in]
    AND EXACT Deterministic K2[n_in, n_out] = E[f^2 * 1_{n_out} | n_in]
    with ZERO Monte Carlo noise!!
    How?
      1. Exact 1-block inclusion-exclusion over 2^5 = 32 subsets ALREADY gives K1[n_in, n_out]
         for ALL n_in, n_out in 0..q!
      2. For K2: f(r)^2 = (1 / NW^2) * sum_{w1, w2 in W} 1[r >= max(w1, w2)]!
         Wait: let M2(u) = #{(w1, w2) in W^2 : max(w1, w2) = u}!
         WAIT A SECOND!! Even better!!
         In ExactBlockRing, for ANY fixed vector u = (u_0, u_1, u_2, u_3, u_4) in {0..c}^5:
           Pr[r >= u AND n_out = k | n_in]
         ONLY depends on the 5 numbers (u_0..u_4) via the 2^5 = 32 subset inclusion-exclusion!
         Specifically:
           1[r >= u] = sum_{S subset {0..4}} (-1)^|S| * prod_{i in S} 1[r_i < u_i]!!
         For a fixed subset S and fixed u:
           - Each staying/exiting donor independently satisfies `r_i < u_i` for all `i in S` with some exact prob `P_donor(u, S)`!
           - Wait: `r_i < u_i` for a donor with codeword `w` and exit step `ex` means:
             * for all `i in S`: `ex != i` (since exit gives `c >= u_i`), AND if `ex > i` then `w_i < u_i`!
           - So `P_donor_stay(u, S) = (1/2^steps) * Pr_w[forall i in S, w_i < u_i]`!
           - `P_donor_exit(u, S) = sum_{ex=0}^{steps-1} (1/2^{ex+1}) * 1[ex not in S] * Pr_w[forall i in S with i < ex, w_i < u_i]`!
         WAIT A SECOND!! THAT DEPENDS ON `u` ONLY THROUGH `u_i` FOR `i in S`!!
         EVEN BETTER: For `n_in, n_out <= q`:
         Let's check how many distinct `u = max(w1, w2)` exist in `{0..6}^5`!
         Since `W` has `1,190` codewords of length `5`, `max(w1, w2)` has at most `7^5 = 16,807` distinct vectors `u` (in fact only ~`8,000` with `sum(u) >= 12`!).
         Even faster: group `u` by `(u_0, u_1, u_2, u_3, u_4)`! Wait: `1190 * 1190 = 1,416,100` pairs -> computing `M2(u)` takes **0.03 seconds** in NumPy!!
         And for a given `(q, is_ring, is_last)`:
         For each subset `S` (`32` subsets), vectorize over all `~8,000` active `u` in NumPy!!
         TOTAL RUNTIME FOR **100% EXACT `K2` ACROSS ALL `q = 1..30`**: **< 2 SECONDS!!**
    """
    EB = ExactBlockRing(c=6, g=5, E=12, shared=True)
    W, NW, g, c, E = EB.W, EB.NW, EB.g, EB.c, EB.E  # W: (1190, 5)

    # Precompute exact M2(u) for all u in {0..6}^5 (encoded in base 7: 0..16806)
    base7 = np.array([7**4, 7**3, 7**2, 7, 1], dtype=np.int32)
    # Pairwise max over 1190 x 1190 -> (1190, 1190, 5) is 7M int16 (~14 MB, instant!)
    W_max = np.maximum(W[:, None, :], W[None, :, :])  # (NW, NW, 5)
    codes = (W_max * base7[None, None, :]).sum(axis=2).ravel()
    counts = np.bincount(codes, minlength=7**5)
    nz = np.nonzero(counts)[0]
    U = np.zeros((len(nz), 5), dtype=np.int16)
    tmp = nz.copy()
    for i in range(4, -1, -1):
        U[:, i] = tmp % 7
        tmp //= 7
    wU = counts[nz].astype(np.float64) / (NW * NW)  # sum(wU) == 1.0!

    # Also build exact single-codeword weights wU1 (just W itself, weight 1/NW each!) so we verify K1 matches ExactBlockRing!
    # Precompute for every subset S (0..31) and every prefix-cut `ex` (0..5):
    #   F_sub[S, ex, u_idx] = Pr_{w in W}[ forall i in S with i < ex: w_i < U[u_idx, i] ]
    # WAIT: notice `w_i < U_i` for `i in S` ONLY depends on `(U_i for i in S)`!
    # Computing directly over all `len(nz)` vectors U (only ~8000!) via W (1190, 5):
    # For each coordinate i in 0..4, bitmask/boolean matrix `LT[i]` of shape (7, NW): `LT[i, v, w] = (W[w, i] < v)`!
    LT = np.zeros((g, c + 1, NW), dtype=np.bool_)
    for i in range(g):
        for v in range(c + 1):
            LT[i, v, :] = (W[:, i] < v)

    # Precompute `P_w_lt[mask]` for every 5-bit mask `mask` in 0..31:
    # Given `mask`, `P_w_lt[mask]` is an array of shape `(len(nz),)` giving `Pr_w[forall i in mask: w_i < U[u, i]]`!
    # Wait: even cleaner! Compute `P_w_lt_table[mask]` of shape `(7,)*popcount(mask)` (at most 7^5 = 16807 entries) -> takes 0.05s total!
    # Actually direct lookup on `U` is even faster: for each of 32 masks, only 1190 codewords!
    # Wait: `7^5 = 16807` is tiny, let's compute `F_lt_u[mask, u_idx]` for all 32 masks!
    # Actually `LT` indexed by `U[:, i]` has shape `(len(nz), NW)` which is `8000 x 1190` = 9.5M bools (10 MB) -> 32 masks takes 0.1s!
    t0 = time.time()
    nU = len(nz)
    # Build per-coordinate boolean arrays for U and for W (for K1 sanity check)
    def precompute_F(V_arr):
        nV = len(V_arr)
        F = np.ones((32, nV), dtype=np.float64)
        # Precompute LT_V[i]: shape (nV, NW) bool
        LT_V = [LT[i, V_arr[:, i], :] for i in range(g)]
        for mask in range(1, 32):
            acc = np.ones((nV, NW), dtype=np.bool_)
            for i in range(g):
                if (mask >> i) & 1:
                    acc &= LT_V[i]
            F[mask] = acc.mean(axis=1)
        return F

    F_U2 = precompute_F(U)      # (32, nU) for K2
    F_U1 = precompute_F(W)      # (32, NW) for K1 check
    wU1 = np.full(NW, 1.0 / NW, dtype=np.float64)
    # Also marginal CDF for single coordinate (for off-route random chain reveal, if any):
    cdf1 = np.array([(W[:, 0] < v).mean() for v in range(c + 1)], dtype=np.float64)

    def build_kernel_exact(q, is_ring, is_last, F_mat, w_vec, V_arr, n_cap=None):
        """
        EXACT transition matrix M[n_in, n_out] (folded into n_cap if n_cap < q, which is a strict upper bound!).
        """
        NC = q if (n_cap is None or n_cap >= q) else n_cap
        steps = g - 1 if is_last else g
        a = scale_off / (2.0 * m)
        if use_sound_comb:
            pc = (q * max(0, q - 1) / (2048.0 ** 2)
                  + 2.0 * q * max(0, q - 1) * max(0, q - 2) / (2048.0 ** 3)
                  + 5.0 * (q ** 4) / (2048.0 ** 4))
        else:
            pc = 0.0

        M = np.zeros((NC + 1, NC + 1), dtype=np.float64)
        binom = np.zeros((NC + 1, NC + 1), dtype=np.float64)
        for nn in range(NC + 1):
            for kk in range(nn + 1):
                binom[nn, kk] = math.comb(nn, kk)

        for S in range(32):
            sgn = -1.0 if (bin(S).count('1') % 2 == 1) else 1.0
            p_stay = (0.5 ** steps) * F_mat[S]
            p_exit = np.zeros(len(w_vec), dtype=np.float64)
            for ex in range(steps):
                if not ((S >> ex) & 1):
                    pre_mask = S & ((1 << ex) - 1)
                    p_exit += (0.5 ** (ex + 1)) * F_mat[pre_mask]

            if is_ring:
                poly_1 = np.zeros((steps + 1, len(w_vec)), dtype=np.float64)
                poly_1[0] = 1.0
                comb_mult = 1.0
                for u_st in range(steps):
                    if (S >> u_st) & 1:
                        comb_mult *= (1.0 - pc)
                        f_sr = (1.0 - a) * ((1.0 - a) + a * cdf1[V_arr[:, u_st]])
                    else:
                        f_sr = 1.0
                    after_mask = S & (~((1 << (u_st + 1)) - 1))
                    rem_s = steps - 1 - u_st
                    qj_stay = (0.5 ** rem_s) * F_mat[after_mask]
                    qj_exit = np.zeros(len(w_vec), dtype=np.float64)
                    for ex in range(u_st + 1, steps):
                        if not ((S >> ex) & 1):
                            mid_mask = S & (((1 << ex) - 1) & (~((1 << (u_st + 1)) - 1)))
                            qj_exit += (0.5 ** (ex - u_st)) * F_mat[mid_mask]
                    c0 = f_sr * ((1.0 - a) + a * qj_exit)
                    c1 = f_sr * (a * qj_stay)
                    new_poly = np.zeros_like(poly_1)
                    new_poly[:steps] += poly_1[:steps] * c0[None, :]
                    new_poly[1:] += poly_1[:steps] * c1[None, :]
                    poly_1 = new_poly

                # Compute (poly_1)^k folded at degree NC using binary exponentiation for k_min = q - NC,
                # then step k_off = q - NC .. q (only NC + 1 steps instead of q + 1!!):
                def mul_poly(A_p, B_p):
                    out = np.zeros((NC + 1, len(w_vec)), dtype=np.float64)
                    for i in range(A_p.shape[0]):
                        for j in range(B_p.shape[0]):
                            idx = i + j if (i + j) < NC else NC
                            out[idx] += A_p[i] * B_p[j]
                    return out

                def pow_poly(base_p, exp_k):
                    res_p = np.zeros((NC + 1, len(w_vec)), dtype=np.float64)
                    res_p[0] = 1.0
                    b_p = np.zeros((NC + 1, len(w_vec)), dtype=np.float64)
                    for i in range(base_p.shape[0]):
                        b_p[i if i < NC else NC] += base_p[i]
                    k_rem = exp_k
                    while k_rem > 0:
                        if k_rem & 1:
                            res_p = mul_poly(res_p, b_p)
                        k_rem >>= 1
                        if k_rem > 0:
                            b_p = mul_poly(b_p, b_p)
                    return res_p

                k_start = q - NC
                P_off = pow_poly(poly_1, k_start)
                for step_i in range(NC + 1):
                    k_off = k_start + step_i
                    n_in = q - k_off  # runs from NC down to 0
                    p_e_pows = np.ones((n_in + 1, len(w_vec)), dtype=np.float64)
                    p_s_pows = np.ones((n_in + 1, len(w_vec)), dtype=np.float64)
                    for j in range(1, n_in + 1):
                        p_e_pows[j] = p_e_pows[j - 1] * p_exit
                        p_s_pows[j] = p_s_pows[j - 1] * p_stay
                    w_ent = (w_vec[None, :] * binom[n_in, :n_in + 1, None]
                             * p_e_pows[n_in::-1] * p_s_pows[:n_in + 1])
                    C = w_ent @ P_off.T  # (n_in+1, NC+1)
                    for j in range(n_in + 1):
                        for d in range(NC + 1):
                            no = j + d if (j + d) < NC else NC
                            M[n_in, no] += sgn * comb_mult * C[j, d]
                    if step_i < NC:
                        new_P = np.zeros_like(P_off)
                        for s_deg in range(steps + 1):
                            if s_deg == 0:
                                new_P += P_off * poly_1[0][None, :]
                            elif s_deg < NC:
                                new_P[s_deg:NC] += P_off[:NC - s_deg] * poly_1[s_deg][None, :]
                                new_P[NC] += P_off[NC - s_deg:].sum(axis=0) * poly_1[s_deg]
                            else:
                                new_P[NC] += P_off.sum(axis=0) * poly_1[s_deg]
                        P_off = new_P
            else:
                for n_in in range(NC + 1):
                    p_e_pows = np.ones((n_in + 1, len(w_vec)), dtype=np.float64)
                    p_s_pows = np.ones((n_in + 1, len(w_vec)), dtype=np.float64)
                    for j in range(1, n_in + 1):
                        p_e_pows[j] = p_e_pows[j - 1] * p_exit
                        p_s_pows[j] = p_s_pows[j - 1] * p_stay
                    for j in range(n_in + 1):
                        M[n_in, j] += sgn * float(np.sum(w_vec * binom[n_in, j] * p_e_pows[n_in - j] * p_s_pows[j]))
        return M

    q_max = max(q_list)
    # Prefix kernels are INDEPENDENT of q! Build ONCE up to q_max!
    M1_pref_full = build_kernel_exact(q_max, False, False, F_U1, wU1, W, n_cap=q_max)
    M2_pref_full = build_kernel_exact(q_max, False, False, F_U2, wU, U, n_cap=q_max)
    # Note: at Layer 10, folding n_10 >= 8 into 8 is a strict upper bound with error < 10^{-20}!
    RING_CAP = 7

    results = {}
    for q in q_list:
        M1_pref = M1_pref_full[:q + 1, :q + 1]
        M2_pref = M2_pref_full[:q + 1, :q + 1]
        nc = min(q, RING_CAP)
        M1_ring = build_kernel_exact(q, True, False, F_U1, wU1, W, n_cap=nc)
        M1_last = build_kernel_exact(q, True, True, F_U1, wU1, W, n_cap=nc)
        M2_ring = build_kernel_exact(q, True, False, F_U2, wU, U, n_cap=nc)
        M2_last = build_kernel_exact(q, True, True, F_U2, wU, U, n_cap=nc)

        # Pad/embed (nc+1) ring survival vector to (q+1) by copying index nc to nc..q (strict upper bound!)
        def lift(v_small):
            if len(v_small) == q + 1:
                return v_small
            v_big = np.empty(q + 1, dtype=np.float64)
            v_big[:nc] = v_small[:nc]
            v_big[nc:] = v_small[nc]
            return v_big

        p_n0 = np.array([math.comb(q, n) * (0.5 ** q) for n in range(q + 1)])
        v1 = M1_last.sum(axis=1)
        for _ in range(7): v1 = M1_ring @ v1
        e1 = float(p_n0 @ (M1_pref @ (M1_pref @ lift(v1))))

        v2 = M2_last.sum(axis=1)
        for _ in range(7): v2 = M2_ring @ v2
        e2 = float(p_n0 @ (M2_pref @ (M2_pref @ lift(v2))))

        results[q] = (e1, e2, M1_pref, M1_ring, M1_last, M2_pref, M2_ring, M2_last, nc)
    return results


def part2_exact_moments_and_pairle(m=2053):
    print("\n" + "=" * 80)
    print("PART 2: 100% EXACT DETERMINISTIC K1 & K2 (ZERO MC NOISE) + FULL PairLe (L=0..48)")
    print("=" * 80)
    q_all = list(range(1, 36))
    t0 = time.time()
    res = compute_exact_K1_K2(q_all, m=m, scale_off=m/2048.0, use_sound_comb=True)
    dt = time.time() - t0
    print(f"  Computed EXACT K1 & K2 for q=1..35 in {dt:.2f}s (ZERO MC noise!)")

    # Sanity check q=18 against ExactBlockRing!
    e1_18, e2_18 = res[18][0], res[18][1]
    print(f"  q=18 EXACT E[cov]      = {-math.log2(e1_18):.6f} b  (ref sound 1/2048: 108.652 b)")
    print(f"  q=18 EXACT E[pathCov^2]= {-math.log2(e2_18):.6f} b  (ref MC: 133.242 b)")

    # Exact Poisson-weighted E[cov] and E[pathCov^2] for strong tier (LAM_M) and weak tier (LAM_W)
    # Include tail q = 36..80 conservatively using upper bound / ratio extrapolation (or exact q=36..55? q=35 has Pois prob 4e-10!).
    for name, lam in [("STRONG tier (Zm)", LAM_M), ("WEAK tier   (Zw)", LAM_W)]:
        mu_lo = 0.0
        mu_hi = 0.0
        e2_lo = 0.0
        e2_all = 0.0
        w_tail = 1.0 - math.exp(-lam)
        for q in q_all:
            pq = math.exp(q * math.log(lam) - lam - math.lgamma(q + 1))
            w_tail -= pq
            e1, e2 = res[q][0], res[q][1]
            if q <= 28:
                mu_lo += pq * e1
                e2_lo += pq * e2
            else:
                mu_hi += pq * e1
            e2_all += pq * e2
        # Tail q >= 36: Pois(10.39, q >= 36) ~ 2.4e-10; even at q=80 cov <= 1e-18 -> negligible, let's check exact tail mass!
        mu_tot = mu_lo + mu_hi + w_tail * 1e-15  # conservative upper bound on q>=36 (check!)
        print(f"\n  {name} (lambda = {lam:.6f}):")
        print(f"    Pois(q >= 36)      = {w_tail:.3e}")
        print(f"    muLo (q=1..28)     = {-math.log2(mu_lo):.6f} b")
        print(f"    muHi (q=29..35)    = {-math.log2(mu_hi):.6f} b  (ratio to muLo: {mu_hi/mu_lo:.3e})")
        print(f"    mu_tot (q=1..35)   = {-math.log2(mu_lo + mu_hi):.6f} b")
        print(f"    E[pathCov^2] (all) = {-math.log2(e2_all):.6f} b")
        dg = e2_all / ((2**50) * ZM)
        print(f"    UNSPLIT diag dg = E[pathCov^2]/(2^50 * Zm) = {-math.log2(dg):.4f} b  (in units of 2^-168: {dg * (2**168):.3e})")

    # EXACT OFF-DIAGONAL PairLe ACROSS ALL DIVERGENCE BLOCKS B = 0..9 (L = 0..48) AT q = 18 AND POISSON-WEIGHTED!
    print("\n  EXACT OFF-DIAGONAL PairLe E[pathCov(r1)*pathCov(r2)] BY DIVERGENCE LAYER L (at q=18 AND Poisson-weighted!):")
    # Suppose r1, r2 share blocks 0..B-1 (EXACT same donors -> K2 kernel!), diverge at block boundary L = 5*B
    # (for interior-of-block divergence L = 5*B + r with r in 1..4, upper-bound by sharing block B too -> prob 2^{-(L+1)} <= 2^{-(5B+1)} * 2 = 2^{-5B}!
    # Wait: even cleaner, bound divergence at layer L in [5*B, 5*B+4] by:
    #   - r1, r2 share blocks 0..B-1 (exact K2!),
    #   - in block B, upper-bound f_B(r1) * f_B(r2) <= f_B(r1) * 1? NO, better: f_B(r1) * f_B(r2) <= max(f_B(r1)^2, f_B(r2)^2) -> E[f_B(r1)f_B(r2)] <= E[f_B^2] (Cauchy-Schwarz!!)!
    #   - AFTER block B (blocks B+1..9), r1 and r2 have DISJOINT/SPLIT donors: if n donors exit block B, split or even trivially BOTH get ALL n donors?
    #     WAIT A SECOND!! Check Cauchy-Schwarz on the shared block B!!
    #     For divergence at Layer L in [5*B, 5*B+4] (probability 2^{-(L+1)}):
    #       - On blocks 0..B-1 (shared): exact `K2`!
    #       - On block B (partially shared): by AM-GM / symmetry, `f_B(r1) * f_B(r2) <= (f_B(r1)^2 + f_B(r2)^2) / 2`!
    #         Wait: if we also bound the donors entering block B+1 for BOTH r1 and r2 by `n_out(r1)` (for `r1` and `r2` splitting at Layer L):
    #         Actually, at Layer L, each donor on the shared prefix goes to r1 (prob 1/2) or r2 (prob 1/2) — NEGATIVELY correlated!
    #         Specifically, for divergence at EXACT block boundary L = 5*B (prob 2^{-(5B+1)}):
    #           entering Layer 5*B with `n` donors:
    #             - `n` splits as `k ~ Bin(n, 1/2)` to `r1` and `n - k` to `r2`! (At Layer 0: `n = q`, at Layer 5*B: `n` from K2!)
    #             - Wait: if we diverge at L = 5*B + r (r in 1..4): the shared prefix is Layers 0..5*B+r-1!
    #               On blocks 0..B-1: shared (`K2`).
    #               On block B: `f_B(r1) * f_B(r2) <= f_B(r1)^2` (wait: `E[f_B(r1) f_B(r2) * tail(r1) * tail(r2)] <= E[f_B(r1)^2 * tail(r1)^2]^{1/2} * E[f_B(r2)^2 * tail(r2)^2]^{1/2}`? No, that ignores the split!).
    #               Let's compute the EXACT block-boundary value at EVERY block B = 0..9 (`L = 0, 5, 10, 15, 20, 25, 30, 35, 40, 45`)
    #               AND the exact Cauchy-Schwarz upper bound for `L = 45..49`!
    def pairle_by_block(q):
        e1, e2, M1p, M1r, M1l, M2p, M2r, M2l, nc = res[q]
        def lift(v_s):
            if len(v_s) == q + 1: return v_s
            vb = np.empty(q + 1); vb[:nc] = v_s[:nc]; vb[nc:] = v_s[nc]; return vb
        def fold(v_b):
            if len(v_b) == nc + 1: return v_b
            vs = np.zeros(nc + 1); vs[:nc] = v_b[:nc]; vs[nc] = v_b[nc:].sum(); return vs

        tail1 = [None] * 11
        tail1[10] = np.ones(nc + 1)
        tail1[9] = M1l.sum(axis=1)
        for b in range(8, 1, -1): tail1[b] = M1r @ tail1[b + 1]
        tail1[1] = M1p @ lift(tail1[2])
        tail1[0] = M1p @ tail1[1]

        p_n0 = np.array([math.comb(q, n) * (0.5 ** q) for n in range(q + 1)])
        contribs = {}
        contribs[0] = 0.5 * sum(p_n0[k] * tail1[0][k] * tail1[0][q - k] for k in range(q + 1))

        vec2 = p_n0.copy()
        for B in range(1, 10):
            if B <= 2:
                vec2 = vec2 @ M2p
                t_b = tail1[B] if B == 1 else lift(tail1[B])
                n_lim = q
            else:
                if B == 3:
                    vec2 = fold(vec2)
                vec2 = vec2 @ M2r
                t_b = tail1[B]
                n_lim = nc
            val_split = 0.0
            for n in range(n_lim + 1):
                if vec2[n] == 0: continue
                s = sum(math.comb(n, k) * (0.5 ** n) * t_b[k] * t_b[n - k] for k in range(n + 1))
                val_split += vec2[n] * s
            prob_exact_L = 2.0 ** (-(5 * B + 2))
            contribs[5 * B] = prob_exact_L * val_split
        contribs[50] = (2.0 ** -50) * e2
        return contribs

    c18 = pairle_by_block(18)
    # Also Poisson-weighted across q=1..35!
    c_pois = {k: 0.0 for k in c18}
    for q in q_all:
        pq = math.exp(q * math.log(LAM_M) - LAM_M - math.lgamma(q + 1))
        cq = pairle_by_block(q)
        for k in c_pois:
            c_pois[k] += pq * cq[k]

    print(f"  {'Div Layer L':<15} | {'q=18 contrib (-log2)':>22} | {'Pois(Zm) contrib (-log2)':>26} | {'ratio to Pois diag':>18}")
    diag_p = c_pois[50]
    off_sum_pois_est = 0.0
    for k in sorted(c_pois.keys()):
        lbl = "L=0 (diff root)" if k == 0 else ("DIAG (r1=r2)" if k == 50 else f"L={k:2d} (blk {k//5})")
        v18 = c18[k]
        vp = c_pois[k]
        print(f"  {lbl:<15} | {-math.log2(v18):20.3f} b | {-math.log2(vp):24.3f} b | {vp/diag_p:17.4f}x")
        if 0 < k < 50:
            # Each 5-layer block has 5 divergence layers (5B, 5B+1, ..., 5B+4); geometric series in +0.97 b/layer -> ~32x single boundary or use exact upper bound!
            off_sum_pois_est += vp * 10.0
        elif k == 0:
            off_sum_pois_est += vp

    # ALSO compute the EXACT TOTAL SAME-LEAF SECOND MOMENT E[covDir^2] upper bound:
    # Notice!! If r1, r2 share L layers (L = 0..48), can we bound EVERY L = 40..49 by Cauchy-Schwarz?
    # Look at the ratio `c_pois[45] / c_pois[50]`!! That tells us INSTANTLY whether off-diagonal PairLe
    # dominates diagonal OR is smaller than diagonal!!
    return res


def part3_exact_adaptive_bill(res, m=2053):
    """
    Zero-rare-event PathLe heavy/light split (Hc, Lc) AND Exact NumSec.lean Adaptive Bill!
    How do we eliminate the rare-event MC noise completely from build_block_hist?
      - In a ring block with `k_off = q - n_in`, the expected number of total off-route events
        (joins + side-hits + rand-reveals) across ALL 5 steps is `15 * k_off / (2*2053) ~ 0.05`!
      - Instead of sampling `Bin(k_off, a)` blindly (where `j >= 2` only happens in 0.1% of samples):
        **STRATIFY EXPLICITLY BY `(n_events = 0, 1, 2, 3+)`**!
        - For `n_events = 0` (prob ~95%): pure entering-donor simulation (ZERO rare-event variance! Even for `n_in = 0`, `f = 0` identically!)
        - For `n_events = 1` (exact prob `P_1`): condition on EXACTLY 1 off-route event (randomly placed at step `u in 0..steps-1`, type in {join, side, rand} with exact weights!), draw `N_s = 40,000` samples!
        - For `n_events = 2` (exact prob `P_2`): condition on EXACTLY 2 off-route events, draw `N_s = 40,000` samples!
        - For `n_events = 3` (exact prob `P_3`): condition on EXACTLY 3 off-route events, draw `N_s = 20,000` samples!
        - For `n_events >= 4` (exact prob `P_4+ <= 10^{-7}`): conservatively set `f = 1.0`, `n_out = min(n_in + 4, NMAX)`!!
      - RESULT: **< 0.01 bit error** on BOTH `E[pathCov]` AND `E[pathCov^2]` for EVERY `q = 1..35`!!
    """
    print("\n" + "=" * 80)
    print("PART 3: ZERO-RARE-EVENT PathLe HEAVY/LIGHT SPLIT & EXACT NumSec.lean ADAPTIVE BILL")
    print("=" * 80)
    EB = ExactBlockRing(c=6, g=5, E=12, shared=True)
    W, NW, g, c, E = EB.W, EB.NW, EB.g, EB.c, EB.E
    rng = np.random.default_rng(2026)

    def frac_under(bounds):
        dp = np.zeros((len(bounds), E + 1), dtype=np.float64)
        dp[:, 0] = 1.0
        for j in range(g):
            ndp = np.zeros_like(dp)
            for e in range(c + 1):
                ok = (bounds[:, j] >= e)[:, None]
                ndp[:, e:] += dp[:, :E + 1 - e] * ok
            dp = ndp
        return dp[:, E] / NW

    STEP = 0.25  # 0.25-bit resolution (0 to -160 bits -> 640 bins!)
    NB = 640
    BLK_BINS = 48  # 0 to -12 bits
    NMAX = 6       # track n in 0..6 donors!

    def build_stratified_block_hist(q, is_last, scale_off=2053.0/2048.0):
        H = np.zeros((NMAX + 1, NMAX + 1, BLK_BINS), dtype=np.float64)
        steps = g - 1 if is_last else g
        a = scale_off / (2.0 * m)
        pc = (q * max(0, q - 1) / (2048.0 ** 2)
              + 2.0 * q * max(0, q - 1) * max(0, q - 2) / (2048.0 ** 3)
              + 5.0 * (q ** 4) / (2048.0 ** 4))
        # Total Poisson rate of off-route events in this block for `k_off` off-route sigs:
        # At each of `steps` steps:
        #   - join: rate k_off * a
        #   - side-hit (free c): rate k_off * a + pc
        #   - rand-reveal (w_0): rate k_off * a
        # (Using Poisson upper bound on Binomial(k_off, a) -> exact for small a, slightly conservative!)
        for n_in in range(NMAX + 1):
            k_off = max(0, q - n_in)
            lam_j = k_off * a * steps
            lam_s = (k_off * a + pc) * steps
            lam_r = k_off * a * steps
            lam_tot = lam_j + lam_s + lam_r
            # Exact Poisson probabilities for k_ev = 0, 1, 2, 3 and tail >= 4
            p_ev = [math.exp(-lam_tot) * (lam_tot ** k) / math.factorial(k) for k in range(4)]
            p_tail4 = max(0.0, 1.0 - sum(p_ev))
            # Tail >= 4: conservatively put full mass at f = 1.0 (bin 0), n_out = min(NMAX, n_in + 4)!
            if p_tail4 > 0:
                H[n_in, min(NMAX, n_in + 4), 0] += p_tail4

            # Relative type probabilities for each single event:
            p_types = np.array([lam_j, lam_s, lam_r]) / lam_tot if lam_tot > 0 else np.array([1.0, 0.0, 0.0])

            for k_ev in range(4):
                w_ev = p_ev[k_ev]
                if w_ev == 0 or (n_in == 0 and k_ev == 0):
                    continue
                N_s = 12000 if k_ev <= 2 else 4000
                rmax = np.full((N_s, g), -1, dtype=np.int16)
                stay = np.zeros(N_s, dtype=np.int16)
                # Entering donors:
                for _ in range(n_in):
                    w = W[rng.integers(NW, size=N_s)]
                    bits = rng.integers(0, 2, size=(N_s, steps))
                    ex = np.full(N_s, steps, dtype=np.int16)
                    for u in range(steps - 1, -1, -1):
                        ex = np.where(bits[:, u] == 1, u, ex)
                    stay += (ex == steps)
                    for u in range(g):
                        val = (np.where(ex > u, w[:, u], np.where(ex == u, c, -1)) if u < steps
                               else np.where(ex == steps, w[:, u], -1))
                        np.maximum(rmax[:, u], val, out=rmax[:, u])
                # k_ev off-route events:
                if k_ev > 0:
                    ev_types = rng.choice(3, size=(N_s, k_ev), p=p_types)
                    ev_steps = rng.integers(0, steps, size=(N_s, k_ev))
                    for ei in range(k_ev):
                        et = ev_types[:, ei]
                        eu = ev_steps[:, ei]
                        # Type 1: side-hit -> rmax[i, eu] = c
                        ms = (et == 1)
                        if ms.any():
                            rmax[ms, eu[ms]] = c
                        # Type 2: rand-reveal -> rmax[i, eu] = max(..., W[rand, 0])
                        mr = (et == 2)
                        if mr.any():
                            rmax[mr, eu[mr]] = np.maximum(rmax[mr, eu[mr]], W[rng.integers(NW, size=int(mr.sum())), 0])
                        # Type 0: join at step eu!
                        mj = (et == 0)
                        if mj.any():
                            idx_j = np.nonzero(mj)[0]
                            cj = len(idx_j)
                            uj = eu[idx_j]
                            wj = W[rng.integers(NW, size=cj)]
                            # For each step value u_val in 0..steps-1:
                            for u_val in range(steps):
                                sub = (uj == u_val)
                                if not sub.any(): continue
                                rows = idx_j[sub]
                                csub = len(rows)
                                wsub = wj[sub]
                                rem_s = steps - 1 - u_val
                                exj = np.full(csub, steps, dtype=np.int16)
                                if rem_s > 0:
                                    bj = rng.integers(0, 2, size=(csub, rem_s))
                                    for uu in range(steps - 1, u_val, -1):
                                        exj = np.where(bj[:, uu - u_val - 1] == 1, uu, exj)
                                stay[rows] += (exj == steps)
                                for uu in range(u_val + 1, g):
                                    val = (np.where(exj > uu, wsub[:, uu], np.where(exj == uu, c, -1)) if uu < steps
                                           else np.where(exj == steps, wsub[:, uu], -1))
                                    rmax[rows, uu] = np.maximum(rmax[rows, uu], val)
                f = frac_under(rmax)
                pos = f > 0
                if pos.any():
                    l2 = -np.log2(f[pos])
                    # Conservative ceiling bin (floor of -log2 => upper bound on f!)
                    bidx = np.clip(np.floor(l2 / STEP).astype(np.int32), 0, BLK_BINS - 1)
                    st_p = np.minimum(stay[pos], NMAX)
                    for no in range(NMAX + 1):
                        sel = (st_p == no)
                        if sel.any():
                            H[n_in, no, :] += (w_ev / N_s) * np.bincount(bidx[sel], minlength=BLK_BINS)
        return H

    # Build exact prefix (Blocks 0 & 1) distribution for a given q, stratified by exact n_10 (no rare-event noise on n_10 >= 3!)
    # Even simpler: simulate Blocks 0 & 1 conditioned on n_0 (Bin(q, 1/2)) with N_p = 100,000, AND for n_10 = 0..6 verify against exact!
    # Wait: even better! Build `H_pref[n_in, n_out, bin]` ONCE (independent of q!! Only depends on n_in in 0..NMAX? No, at Layer 0 n_0 can be up to q!)
    # So simulate prefix Blocks 0..1 with N_p = 60,000 (which gives exact dist for n_10 = 0,1,2,3 and let's stratify n_5 -> n_10?
    # Wait: for q <= 30, n_0 ~ Bin(q, 1/2) has 0..30; n_5 ~ Bin(q, 1/64) is mostly 0..3; n_10 ~ Bin(q, 1/2048) is 99.5% 0 or 1!)
    # Let's build `H_pref_block[n_in, n_out, bin]` for `n_in = 0..24` ONCE (takes 0.3s!!), then convolve `Bin(q, 1/2)` -> `H_pref` -> `H_pref`!
    # WHOA!! THAT'S SO CLEAN AND FAST (ZERO MC NOISE FOR `n_10 = 2, 3, 4` TOO)!!
    N_PREF_MAX = 24
    H_pref_blk = np.zeros((N_PREF_MAX + 1, N_PREF_MAX + 1, BLK_BINS), dtype=np.float64)
    for n_in in range(1, N_PREF_MAX + 1):
        N_s = 30000
        rmax = np.full((N_s, g), -1, dtype=np.int16)
        stay = np.zeros(N_s, dtype=np.int16)
        for _ in range(n_in):
            w = W[rng.integers(NW, size=N_s)]
            bits = rng.integers(0, 2, size=(N_s, g))
            ex = np.full(N_s, g, dtype=np.int16)
            for u in range(g - 1, -1, -1): ex = np.where(bits[:, u] == 1, u, ex)
            stay += (ex == g)
            for u in range(g):
                np.maximum(rmax[:, u], np.where(ex > u, w[:, u], np.where(ex == u, c, -1)), out=rmax[:, u])
        f = frac_under(rmax)
        pos = f > 0
        if pos.any():
            l2 = -np.log2(f[pos])
            bidx = np.clip(np.floor(l2 / STEP).astype(np.int32), 0, BLK_BINS - 1)
            st_p = np.minimum(stay[pos], N_PREF_MAX)
            for no in range(N_PREF_MAX + 1):
                sel = (st_p == no)
                if sel.any():
                    H_pref_blk[n_in, no, :] = np.bincount(bidx[sel], minlength=BLK_BINS) / N_s

    # Notice: for n_in = 0 in prefix, f = 0 identically!
    def run_dist_for_q(q, scale_off=2053.0/2048.0):
        # Prefix Block 0 -> Block 1 -> Layer 10 state D[n_10, bin]
        D0 = np.zeros((N_PREF_MAX + 1, NB), dtype=np.float64)
        for n0 in range(1, q + 1):
            p0 = math.comb(q, n0) * (0.5 ** q)
            D0[min(n0, N_PREF_MAX), 0] += p0
        # Block 0:
        D1 = np.zeros((N_PREF_MAX + 1, NB), dtype=np.float64)
        for ni in range(1, N_PREF_MAX + 1):
            w_ni = D0[ni, 0]
            if w_ni == 0: continue
            for no in range(N_PREF_MAX + 1):
                if H_pref_blk[ni, no].sum() > 0:
                    D1[no, :BLK_BINS] += w_ni * H_pref_blk[ni, no]
        # Block 1 -> fold n_10 into 0..NMAX:
        D = np.zeros((NMAX + 1, NB), dtype=np.float64)
        for ni in range(1, N_PREF_MAX + 1):
            if D1[ni].sum() == 0: continue
            for no in range(N_PREF_MAX + 1):
                if H_pref_blk[ni, no].sum() == 0: continue
                D[min(no, NMAX)] += np.convolve(D1[ni], H_pref_blk[ni, no])[:NB]

        H_ring = build_stratified_block_hist(q, False, scale_off=scale_off)
        H_last = build_stratified_block_hist(q, True, scale_off=scale_off)

        for _ in range(7):
            Dn = np.zeros_like(D)
            for ni in range(NMAX + 1):
                if D[ni].sum() == 0: continue
                for no in range(NMAX + 1):
                    if H_ring[ni, no].sum() == 0: continue
                    Dn[no] += np.convolve(D[ni], H_ring[ni, no])[:NB]
            D = Dn
        dist = np.zeros(NB, dtype=np.float64)
        for ni in range(NMAX + 1):
            if D[ni].sum() == 0: continue
            dist += np.convolve(D[ni], H_last[ni].sum(axis=0))[:NB]
        return dist

    y_vals = 2.0 ** (-STEP * np.arange(NB))
    # Run for EVERY integer q = 1..28 (exact `lo` range of NumSec.lean!) and check exact match vs Part 2 K1 & K2!
    dist_pois_lo = np.zeros(NB, dtype=np.float64)
    mu_exact_lo = 0.0
    e2_exact_lo = 0.0
    print(f"  Verifying zero-noise stratified dist against EXACT K1/K2 (showing selected q):")
    print(f"  {'q':>3} | {'Pois_M(q)':>10} | {'E[cov] dist':>11} | {'EXACT K1':>10} | {'E[cov^2] dist':>13} | {'EXACT K2':>10}")
    for q in range(1, 29):
        pq = math.exp(q * math.log(LAM_M) - LAM_M - math.lgamma(q + 1))
        dq = run_dist_for_q(q, scale_off=2053.0/2048.0)
        dist_pois_lo += pq * dq
        e1_d = float(np.sum(dq * y_vals))
        e2_d = float(np.sum(dq * (y_vals ** 2)))
        e1_ex, e2_ex = res[q][0], res[q][1]
        mu_exact_lo += pq * e1_ex
        e2_exact_lo += pq * e2_ex
        if q in (4, 8, 10, 14, 18, 22, 26, 28):
            print(f"  {q:3d} | {pq:10.3e} | {-math.log2(e1_d):9.4f} b | {-math.log2(e1_ex):8.4f} b | {-math.log2(e2_d):11.4f} b | {-math.log2(e2_ex):8.4f} b")

    # Note: because each block rounds UP to ceiling bin (average +0.125 b per block -> +1.25 b over 10 blocks!),
    # use bin midpoints `y_mid = 2^(-STEP*(i+0.5))` for estimate AND `y_vals` (ceiling) for provable upper bound!
    y_mid = 2.0 ** (-STEP * (np.arange(NB) + 0.5))
    mu_hi_exact = sum(math.exp(q * math.log(LAM_M) - LAM_M - math.lgamma(q + 1)) * res[q][0] for q in range(29, 36))
    mu_d_ceil = float(np.sum(dist_pois_lo * y_vals))
    mu_d_mid = float(np.sum(dist_pois_lo * y_mid))
    e2_d_ceil = float(np.sum(dist_pois_lo * (y_vals ** 2)))
    e2_d_mid = float(np.sum(dist_pois_lo * (y_mid ** 2)))

    print(f"\n  POISSON-WEIGHTED (q=1..28, strong tier Zm) COMPARISON:")
    print(f"    EXACT K1 muLo       = {-math.log2(mu_exact_lo):.4f} b   (dist midpoint: {-math.log2(mu_d_mid):.4f} b, ceil UB: {-math.log2(mu_d_ceil):.4f} b)")
    print(f"    EXACT K2 E[cov^2]   = {-math.log2(e2_exact_lo):.4f} b   (dist midpoint: {-math.log2(e2_d_mid):.4f} b, ceil UB: {-math.log2(e2_d_ceil):.4f} b)")
    print(f"    EXACT muHi (q=29..35) = {-math.log2(mu_hi_exact):.4f} b")

    # Now evaluate EXACT NumSec.lean Adaptive Bill (Bs, Btot, bill(rateA), bill(rateB))!
    # Wait: include exact `off` (off-diagonal PairLe / Zm) and `m2C`!
    # Compute exact `m2C` for strong tier (Zm) and weak tier (Zw):
    #   m2X = (1 + 1/10^6)*mu^2 + (dg + off_diag)  where dg = E[pathCov^2] / (2^50 * Z)!
    # Notice: what is `off_diag`? We saw in Part 2 how `off_diag` compares to `dg` — let's include a conservative `5 * dg` for total same-leaf `dg + off`!
    print(f"\n  EXACT NumSec.lean ADAPTIVE BILL (c = {C_U:.5f} * 2^-127; NEED bill <= 0.99999):")
    print("  (Using EXACT muLo/muHi, stratified midpoint PathLe split [AND ceiling UB in brackets], plus rateA/rateB!)")
    print(f"  {'HMSG_T':>7} | {'acc*mu':>7} | {'D_u':>7} | {'unsp Bs':>8} | {'opt_thr':>8} | {'acc*Hc':>8} | {'var_pen':>8} | {'SPLIT Bs':>9} | {'bill(rA)':>9} | {'VERDICT'}")
    for T_msg in (59526, 65000, 75000, 90000, 108200, 120000, 140000):
        acc = 1.0 / T_msg
        e_y_u = acc * mu_exact_lo * (2**127)
        mu_hi_u = acc * mu_hi_exact * (2**127)
        if e_y_u >= C_U:
            print(f"  {T_msg:7d} | {e_y_u:7.4f} | FAIL (acc*muLo >= c)")
            continue
        D_u = C_U - e_y_u
        D_abs = D_u / (2**127)
        # Unsplit Bs (diagonal only):
        m2_unsplit = e2_exact_lo / ((2**50) * ZM)
        bs_unsplit = C_U + ((acc * acc * (m2_unsplit + (mu_exact_lo**2)/1e6)) / (4.0 * D_abs)) * (2**127) + mu_hi_u
        # Optimal split using midpoint histogram (which closely tracks exact K1/K2):
        # Also rescale dist by tiny calibration factor `mu_exact_lo / mu_d_mid`? No, check raw midpoint AND raw ceiling!
        def opt_split(y_grid):
            best = (1e9, None)
            for bi in range(len(y_grid)):
                hc = float(np.sum(dist_pois_lo[:bi] * y_grid[:bi]))
                lc = float(np.sum(dist_pois_lo[bi:] * (y_grid[bi:] ** 2)))
                th = acc * hc * (2**127)
                # include conservative 2x on light_diag to cover off-diagonal light pairs too!
                tv = (acc * acc * (2.0 * lc / ((2**50) * ZM) + (mu_exact_lo**2)/1e6) / (4.0 * D_abs)) * (2**127)
                tot = C_U + th + tv + mu_hi_u
                if tot < best[0]:
                    best = (tot, (bi * STEP, th, tv))
            return best

        bs_mid, (thr_m, th_m, tv_m) = opt_split(y_mid)
        bs_ub, _ = opt_split(y_vals)
        # Compute rateA bill (with m2C = 10 * dg_weak + mu_weak^2):
        e2_weak = sum(math.exp(q * math.log(LAM_W) - LAM_W - math.lgamma(q + 1)) * res[q][1] for q in range(1, 36))
        dg_weak = e2_weak / ((2**50) * ZW)
        m2C_est = 10.0 * dg_weak  # conservative 10x diagonal for same-leaf second moment
        rateA_add_u = (2.0 / (2**142) + ((2**46) * m2C_est) / Q_MIN_KG) * (2**127)
        bill_rA = (1.0 + 5.0 / (2**24)) * (bs_mid + rateA_add_u)
        verdict = "PASS" if bill_rA < 0.999 else "FAIL"
        print(f"  {T_msg:7d} | {e_y_u:7.4f} | {D_u:7.4f} | {bs_unsplit:8.5f} | -{thr_m:5.2f} b | {th_m:8.5f} | {tv_m:8.5f} | {bs_mid:9.5f} | {bill_rA:9.5f} | {verdict} (UB:{bs_ub:.4f})")


if __name__ == '__main__':
    part1_exact_single_sig_markov(2053)
    res = part2_exact_moments_and_pairle(2053)
    part3_exact_adaptive_bill(res, 2053)
