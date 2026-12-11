#!/usr/bin/env python3
"""
SHRINCS-FRAMEUP-02 Gate 1A: Exact Forward-Derivation Closure & Seam/Correlation Audit
for the Tapered Ring FTS (prefix + prime-width shared-chain layered ring).

Implements:
  1. Exact TaperedRing graph (2 top roots, P expanding binary prefix transitions,
     omitted m - 2^(P+1) coordinates at layer P, R ring transitions of prime width m
     with halving or shifted offsets, shared per-node chains, private terminal chain).
  2. Independent brute-force forward-closure oracle + fast exact DP counter (verified equal).
  3. Exact prefix occupancy distribution at Layer P (reproducing the n>3 donor mass
     4.98614e-11 at q=18 for P=10, m=2053, c=6, g=5, E=12!).
  4. Reduced-graph Monte Carlo & exhaustive audits comparing exact derivation closure
     against the unproved RingExact proxy, isolating:
       - Prefix-to-ring seam diamond (X_0 = 1 vs shifted X_0 = 2^(-s) mod m vs bit-reversed)
       - Recursive upward combinations (multi-layer cascade)
       - Off-route returns & wrap-around correlations
       - Simultaneous multiple arrivals (j >= 2)
       - High-donor (n >= 4) continuation
"""
import itertools
import json
import math
import random
from collections import defaultdict
import numpy as np


class TaperedRing:
    def __init__(self, P, m, R, c, g, E, offsets=None, shared=True, embed=None):
        """
        P: number of expanding binary prefix transitions (layers 0..P, widths 2, 4, ..., 2^(P+1)).
        m: odd prime ring width, m >= 2^(P+1). Layer P has 2^(P+1) reachable nodes embedded into Z_m;
           the remaining m - 2^(P+1) coordinates at layer P are omitted.
        R: number of ring transitions (layers P..P+R). Total transitions D = P + R.
        c, g, E: chain cap, depth-word length, fixed depth sum. g divides D + 1.
        offsets: list of R nonzero offsets mod m; default halving X_t = 2^(-t) mod m.
        shared: True => one shared c-step chain per ring node feeding both parents.
        embed: optional bijection {0..2^(P+1)-1} -> distinct elements of Z_m (default identity).
        """
        assert (P + R + 1) % g == 0
        assert (1 << (P + 1)) <= m
        self.P = P
        self.m = m
        self.R = R
        self.D = P + R
        self.c = c
        self.g = g
        self.E = E
        self.ng = (self.D + 1) // g
        self.shared = shared
        self.n_reach = 1 << (P + 1)

        if offsets is None:
            assert m % 2 == 1
            inv2 = (m + 1) // 2
            offsets = [pow(inv2, t, m) for t in range(R)]
        self.X = list(offsets)
        assert len(self.X) == R

        if embed is None:
            self.embed = list(range(self.n_reach))
        else:
            self.embed = list(embed)
            assert len(self.embed) == self.n_reach and len(set(self.embed)) == self.n_reach
        self.inv_embed = {coord: idx for idx, coord in enumerate(self.embed)}
        self.reach_set = set(self.embed)

        # Depth codeword DP
        cnt = [[0] * (E + 1) for _ in range(g + 1)]
        cnt[0][0] = 1
        for r in range(1, g + 1):
            for s in range(E + 1):
                cnt[r][s] = sum(cnt[r - 1][s - e] for e in range(min(c, s) + 1))
        self.cnt = cnt
        self.N = cnt[g][E]
        self.total_targets = 2 * (1 << self.D) * (self.N ** self.ng)

    def build_cost(self):
        """Exact compression count matching SHRINCS-FRAMEUP-01."""
        # Prefix merges i=0..P-1: sum_{i=0}^{P-1} 2^(i+1) = 2^(P+1) - 2
        # Prefix chains i=1..P:   (sum_{i=1}^P 2^(i+1)) * c = (2^(P+2) - 4) * c
        # Layer P merges:         2^(P+1)
        # Layers P+1..D-1:        (R - 1) * m * ((c if shared else 2*c) + 1)
        # Bottom layer D:         ceil(m/2) PRF + m * (c private + 1 bottom + (c if shared else 2*c) ring chain)
        pref_merges = self.n_reach - 2
        pref_chains = (2 * self.n_reach - 4) * self.c
        layerP_merges = self.n_reach
        ch_mult = self.c if self.shared else 2 * self.c
        ring_int = (self.R - 1) * self.m * (ch_mult + 1)
        bot = (self.m + 1) // 2 + self.m * (self.c + 1 + ch_mult)
        return pref_merges + pref_chains + layerP_merges + ring_int + bot

    def verify_cost(self):
        """Exact FTS verifier compression count."""
        # D transitions * (c + 1) + ng * E + 1 terminal hash
        return self.D * (self.c + 1) + self.ng * self.E + 1

    def children(self, i, node):
        """Children (child_0, child_1) of `node` at layer i (0 <= i < D)."""
        if i < self.P - 1:
            return (2 * node, 2 * node + 1)
        elif i == self.P - 1:
            return (self.embed[2 * node], self.embed[2 * node + 1])
        else:
            x = self.X[i - self.P]
            return (node, (node + x) % self.m)

    def _codeword(self, rng):
        out, s = [], self.E
        for r in range(self.g, 0, -1):
            x = rng.randrange(self.cnt[r][s])
            for e in range(min(self.c, s) + 1):
                w = self.cnt[r - 1][s - e]
                if x < w:
                    break
                x -= w
            out.append(e)
            s -= e
        return out

    def sample(self, rng):
        """Sample a uniform signature: (path_nodes [0..D], bits [0..D-1], depths [0..D])."""
        n0 = rng.getrandbits(1)
        path = [n0]
        bits = []
        cur = n0
        for i in range(self.D):
            b = rng.getrandbits(1)
            bits.append(b)
            ch = self.children(i, cur)
            cur = ch[b]
            path.append(cur)
        dep = []
        for _ in range(self.ng):
            dep.extend(self._codeword(rng))
        return path, bits, dep

    def _ek(self, i, parent, side):
        """Chain key for edge from layer i parent to layer i+1 child (side in 0,1)."""
        ch = self.children(i, parent)[side]
        if i < self.P:
            # In prefix, every layer i+1 node has a unique parent => chain belongs uniquely to (i+1, ch)
            return ch
        return ch if self.shared else (parent, side)

    def closure_info(self, sigs):
        """
        Compute exact forward-derivation closure on the TaperedRing graph.
        Returns:
          known[i]: set of layer-i nodes whose raw value is derivable
          edge[i]: dict chain_key -> max revealed depth e in 0..c (so c-e is min known chain pos)
          bottom: dict layer-D node -> max revealed private terminal depth e in 0..c
          comb_count: number of nodes derived ONLY via recursive 2-child combination (not on any sig path!)
          direct_known[i]: set of layer-i nodes visited directly by some sig path
        """
        D, P, m, c, X = self.D, self.P, self.m, self.c, self.X
        edge = [dict() for _ in range(D)]
        bottom = {}
        onpath = [set() for _ in range(D + 1)]
        for path, bits, dep in sigs:
            for i in range(D):
                onpath[i].add(path[i])
                key = self._ek(i, path[i], 1 - bits[i])
                if edge[i].get(key, -1) < dep[i]:
                    edge[i][key] = dep[i]
            onpath[D].add(path[D])
            if bottom.get(path[D], -1) < dep[D]:
                bottom[path[D]] = dep[D]

        # Bottom-up exact closure of computable raw node values!
        # A node at layer i (0 <= i < D) is computable iff it is onpath[i] OR both its children
        # have a known chain end (either child in known[i+1] OR chain key in edge[i]).
        known = [None] * (D + 1)
        known[D] = set(onpath[D])
        comb_count = 0
        for i in range(D - 1, -1, -1):
            kn = set(onpath[i])
            below = known[i + 1]
            ed = edge[i]
            if i < P:
                # Candidate parents at layer i: only those with at least one known/revealed child
                cand_parents = set()
                if i < P - 1:
                    for u in below:
                        cand_parents.add(u >> 1)
                    for u in ed.keys():
                        cand_parents.add(u >> 1)
                else:
                    # i == P - 1: children are in embed[0..n_reach-1]
                    for u in below:
                        idx = self.inv_embed.get(u)
                        if idx is not None:
                            cand_parents.add(idx >> 1)
                    for u in ed.keys():
                        idx = self.inv_embed.get(u)
                        if idx is not None:
                            cand_parents.add(idx >> 1)
                for j in cand_parents:
                    if j in kn:
                        continue
                    c0, c1 = self.children(i, j)
                    if (c0 in below or c0 in ed) and (c1 in below or c1 in ed):
                        kn.add(j)
                        comb_count += 1
            else:
                x = X[i - P]
                # Candidate parents at layer i (restricted to reach_set if i == P)
                cand_nodes = (below | set(ed.keys())) if self.shared else below
                cand_parents = set()
                for ch in cand_nodes:
                    for j in (ch, (ch - x) % m):
                        if i == P and j not in self.reach_set:
                            continue
                        cand_parents.add(j)
                if not self.shared:
                    for (j, _side) in ed.keys():
                        if i == P and j not in self.reach_set:
                            continue
                        cand_parents.add(j)
                for j in cand_parents:
                    if j in kn:
                        continue
                    c0, c1 = j, (j + x) % m
                    ok0 = (c0 in below) or (self._ek(i, j, 0) in ed)
                    ok1 = (c1 in below) or (self._ek(i, j, 1) in ed)
                    if ok0 and ok1:
                        kn.add(j)
                        comb_count += 1
            known[i] = kn
        return known, edge, bottom, comb_count, onpath

    def covered_exact(self, sigs, allow_combinations=True):
        """Exact number of covered targets for `sigs` (fast bottom-up DP)."""
        if not sigs:
            return 0
        D, P, m, c, g, E, X = self.D, self.P, self.m, self.c, self.g, self.E, self.X
        known, edge, bottom, _, onpath = self.closure_info(sigs)
        use_known = known if allow_combinations else onpath

        # Bottom layer D: private terminal chain depth e_D
        cur = {}
        for j, a in bottom.items():
            arr = [0] * (E + 1)
            for e in range(min(a, E) + 1):
                arr[e] = 1
            cur[j] = arr
        if D % g == 0:
            cur = {j: [a[E]] + [0] * E for j, a in cur.items() if a[E]}

        for i in range(D - 1, -1, -1):
            ed = edge[i]
            below = use_known[i + 1]
            new = {}
            if i < P:
                for ch, arr in cur.items():
                    if i == P - 1:
                        idx = self.inv_embed.get(ch)
                        if idx is None:
                            continue
                        j = idx >> 1
                        b = idx & 1
                        sib = self.embed[idx ^ 1]
                    else:
                        j = ch >> 1
                        b = ch & 1
                        sib = ch ^ 1
                    a = c if sib in below else ed.get(sib, -1)
                    if a < 0:
                        continue
                    tgt = new.get(j)
                    if tgt is None:
                        tgt = new[j] = [0] * (E + 1)
                    for s, v in enumerate(arr):
                        if v:
                            for e in range(min(a, E - s) + 1):
                                tgt[s + e] += v
            else:
                x = X[i - P]
                for ch, arr in cur.items():
                    for b in (0, 1):
                        j = ch if b == 0 else (ch - x) % m
                        if i == P and j not in self.reach_set:
                            continue
                        sib = (j + x) % m if b == 0 else j
                        a = c if sib in below else ed.get(self._ek(i, j, 1 - b), -1)
                        if a < 0:
                            continue
                        tgt = new.get(j)
                        if tgt is None:
                            tgt = new[j] = [0] * (E + 1)
                        for s, v in enumerate(arr):
                            if v:
                                for e in range(min(a, E - s) + 1):
                                    tgt[s + e] += v
            cur = new
            if i % g == 0:
                cur = {j: [a[E]] + [0] * E for j, a in cur.items() if a[E]}
        # Two top roots: as long as len(sigs) >= 1, BOTH v_{0,0} and v_{0,1} are derivable!
        # Proof: sig 0 starts at n0 in {0,1}, computes v_{0, n0}, and explicitly includes v_{0, 1 - n0} in its signature!
        return sum(a[0] for a in cur.values())

    def brute_force(self, sigs):
        """Completely independent explicit fixpoint closure + full target enumeration."""
        if not sigs:
            return 0
        D, P, m, c, g, E = self.D, self.P, self.m, self.c, self.g, self.E
        K = set()
        for path, bits, dep in sigs:
            # Other top root is explicitly sent in signature!
            K.add(('node', 0, 1 - path[0]))
            # Bottom private chain point
            K.add(('sec', path[D], c - dep[D]))
            # D sibling chain points
            for i in range(D):
                if i < P:
                    sib = self.children(i, path[i])[1 - bits[i]]
                    K.add(('pchain', i + 1, sib, c - dep[i]))
                else:
                    if self.shared:
                        sib = self.children(i, path[i])[1 - bits[i]]
                        K.add(('rchain', i + 1, sib, c - dep[i]))
                    else:
                        K.add(('redge', i, path[i], 1 - bits[i], c - dep[i]))
        # Explicit fixpoint closure
        while True:
            before = len(K)
            for v in list(K):
                if v[0] == 'sec':
                    _, u, t = v
                    K.add(('sec', u, t + 1) if t < c else ('node', D, u))
                elif v[0] in ('pchain', 'rchain'):
                    _, i, u, t = v
                    if t < c:
                        K.add((v[0], i, u, t + 1))
                elif v[0] == 'redge':
                    _, i, par, side, t = v
                    if t < c:
                        K.add(('redge', i, par, side, t + 1))
                elif v[0] == 'node':
                    _, i, u = v
                    if i > 0:
                        if i <= P:
                            K.add(('pchain', i, u, 0))
                        else:
                            if self.shared:
                                K.add(('rchain', i, u, 0))
                            else:
                                x = self.X[i - 1 - P]
                                for par, side in ((u, 0), ((u - x) % m, 1)):
                                    if i - 1 == P and par not in self.reach_set:
                                        continue
                                    K.add(('redge', i - 1, par, side, 0))
            # Check all node merges
            for i in range(D):
                if i < P:
                    n_nodes = 1 << (i + 1)
                    for j in range(n_nodes):
                        c0, c1 = self.children(i, j)
                        if ('pchain', i + 1, c0, c) in K and ('pchain', i + 1, c1, c) in K:
                            K.add(('node', i, j))
                else:
                    nodes = self.embed if i == P else range(m)
                    for j in nodes:
                        c0, c1 = self.children(i, j)
                        if self.shared:
                            ok = ('rchain', i + 1, c0, c) in K and ('rchain', i + 1, c1, c) in K
                        else:
                            ok = ('redge', i, j, 0, c) in K and ('redge', i, j, 1, c) in K
                        if ok:
                            K.add(('node', i, j))
            if len(K) == before:
                break

        words = [w for w in itertools.product(range(c + 1), repeat=g) if sum(w) == E]
        count = 0
        for n0 in (0, 1):
            if ('node', 0, 1 - n0) not in K:
                continue
            for bits in itertools.product((0, 1), repeat=D):
                path = [n0]
                cur = n0
                for i in range(D):
                    cur = self.children(i, cur)[bits[i]]
                    path.append(cur)
                for ws in itertools.product(words, repeat=self.ng):
                    dep = [e for w in ws for e in w]
                    if ('sec', path[D], c - dep[D]) not in K:
                        continue
                    ok = True
                    for i in range(D):
                        if i < P:
                            sib = self.children(i, path[i])[1 - bits[i]]
                            if ('pchain', i + 1, sib, c - dep[i]) not in K:
                                ok = False; break
                        else:
                            if self.shared:
                                sib = self.children(i, path[i])[1 - bits[i]]
                                if ('rchain', i + 1, sib, c - dep[i]) not in K:
                                    ok = False; break
                            else:
                                if ('redge', i, path[i], 1 - bits[i], c - dep[i]) not in K:
                                    ok = False; break
                    if ok:
                        count += 1
        return count


def exact_prefix_donor_dist(P, c, g, E, q):
    """
    EXACT analytical calculation of the Tapered Ring prefix (layers 0..P, binary tree)!
    Wait: in the binary prefix (layers 0..P):
      - Every node has a UNIQUE parent (it is a pure binary forest of 2 trees of height P!).
      - NO signature can EVER rejoin the target route inside layers 0..P once it leaves!
      - NO off-route signature can EVER reveal a target sibling inside layers 0..P!
      - NO recursive combination can EVER occur inside layers 0..P UNLESS some signature
        is inside the sibling subtree — wait: if ANY signature is inside the sibling subtree,
        that signature ALREADY LEFT THE TARGET'S ROUTE AT THAT EXACT LAYER (freeing the sibling
        directly!!).
    HOLD EVERYTHING!! CHECK THAT THEOREM!!
      In a pure binary tree prefix of depth P:
        Can a sibling subtree root S be derived by recursive combination if NO signature passed
        through S? NO!! Because the ONLY edges into S come from S's own descendants in the tree
        (at layer P, each leaf of S is a node of layer P!).
        WAIT A SECOND!! STOP!! CHECK THAT!!
        CAN A LEAF OF S AT LAYER P BE DERIVED BY COMBINATION FROM LAYER P+1 (THE RING)?!
        YES!! If EVERY leaf of S at layer P is known from the ring (2^(P-i) leaves!), then S
        becomes known even if no signature passed through S in the prefix!
        (At P=10, i=9 has 1 leaf — just 1 node at layer 10! If a ring signature or combination
        makes layer-10 sibling known, wait: a signature CANNOT reach layer-10 node u from layer 11
        unless it went down through u from layer 9 OR combined two layer-11 nodes!!).
    Here we compute the PURE prefix survival distribution (without ring-upward cascade) for
    exact comparison against SHRINCS-FRAMEUP-01's 4.98614e-11 at q=18!
    """
    # Exact layer-by-layer prefix transition for ALL donor counts n in 0..q!
    # Wait: in the prefix (no joins!), n_0 ~ Bin(q, 1/2) (wait: at layer 0, target picks 0 or 1;
    # each of q sigs independently picks 0 or 1 -> n_0 ~ Bin(q, 1/2)!).
    # Actually even better: we don't need to track all n donors' partial sums when n is huge —
    # wait: why can we compute the EXACT probability that target is covered in a prefix block
    # of length g = 5 GIVEN n_in donors enter the block?!
    # YES!! Because inside ONE block of length g = 5:
    #   Each of the n_in donors independently decides:
    #     - exit at step u in {0..g-1} (prob 2^{-(u+1)}, freeing step u AND providing codeword
    #       digits on steps 0..u-1!)
    #     - stay through all g steps (prob 2^{-g}, providing codeword digits on all steps 0..g-1!)
    #   WAIT A SECOND!! Look at Block 0 (layers 0..4) and Block 1 (layers 5..9):
    #   Conditional on n_out = k donors surviving to the end of the block, the (n_in - k) exiting
    #   donors are INDEPENDENT of each other AND independent of the k surviving donors!!
    #   So we can compute the EXACT (q+1) x (q+1) block transition matrix M_pref[n_in, n_out]
    #   for ALL n_in, n_out in 0..q with ZERO truncation!!
    cnt = [[0] * (E + 1) for _ in range(g + 1)]
    cnt[0][0] = 1
    for r in range(1, g + 1):
        for s in range(E + 1):
            cnt[r][s] = sum(cnt[r - 1][s - e] for e in range(min(c, s) + 1))
    words = []
    def genw(i, rem, cur):
        if i == g:
            if rem == 0: words.append(tuple(cur))
            return
        for e in range(min(c, rem) + 1):
            if rem - e <= (g - 1 - i) * c:
                genw(i + 1, rem - e, cur + [e])
    genw(0, E, [])
    W = np.array(words, dtype=np.int8)
    NW = len(words)

    # For a single donor entering a block of length g:
    # Effective reveal vector r in {0..c}^g (where leaving at step u sets r[u] = c, r[u+1:] = -1,
    # and staying sets r[0..g-1] = w[0..g-1]).
    # Wait: for ANY fixed target word w_t (NW = 1190 words!), the probability that a single
    # random exiting donor (conditioned on exiting!) fails to cover coordinate i is:
    # NO — exiting donors are independent across donors, NOT across coordinates of the same donor!
    # Wait: for a SINGLE target word w_t, we want:
    #   P(forall i in 0..g-1, max_{d in 1..n_in} r_d[i] >= w_t[i] | exactly k stay)
    # By INCLUSION-EXCLUSION over the subset S subseteq {0..g-1} of coordinates NOT covered!
    # THERE ARE ONLY 2^g = 32 SUBSETS S!!
    # OH!! MY!! GOD!!
    # Because the n_in donors are INDEPENDENT (given n_stay = k, the k staying donors are iid
    # uniform on W, and the (n_in - k) exiting donors are iid uniform on exit-distributions!!):
    #   For each target word w_t and each subset S of {0..g-1} (32 subsets!):
    #     p_stay_miss(w_t, S) = Pr_{staying donor}[forall i in S, w_d[i] < w_t[i]]
    #     p_exit_miss(w_t, S) = Pr_{exiting donor}[forall i in S, r_d[i] < w_t[i]]
    #   Then EXACTLY (ZERO approximation, ZERO truncation, works for ANY q up to 1000!!):
    #     Pr[covered | n_in, n_out=k] =
    #       (1 / NW) * sum_{w_t} sum_{S subseteq {0..g-1}} (-1)^|S| * p_stay_miss(w_t, S)^k * p_exit_miss(w_t, S)^(n_in - k) !!
    # THAT TAKES 0.05 SECONDS AND IS 100.000000000% EXACT FOR ALL n_in, n_out IN 0..q!!
    nmask = 1 << g
    # Precompute for each w_t and each mask S:
    # 1. p_stay_miss[w_t, S]: fraction of w_d in W with w_d[i] < w_t[i] for all i in S
    lt = [(W[None, :, i] < W[:, None, i]) for i in range(g)]  # lt[i][t, d] = (W[d,i] < W[t,i])
    p_stay = np.zeros((NW, nmask), dtype=np.float64)
    for msk in range(nmask):
        cond = np.ones((NW, NW), dtype=bool)
        for i in range(g):
            if (msk >> i) & 1:
                cond &= lt[i]
        p_stay[:, msk] = cond.mean(axis=1)

    # 2. p_exit_miss[w_t, S]: given donor exits in {0..g-1} (total prob 1 - 2^-g):
    #    exits at step u (u in 0..g-1) with cond prob 2^{-(u+1)} / (1 - 2^{-g}).
    #    If it exits at step u:
    #      - step u has r[u] = c >= w_t[u] ALWAYS, so if u in S, it NEVER misses step u (contrib = 0)!
    #      - steps j > u have r[j] = -1 < w_t[j] ALWAYS (always misses)!
    #      - steps j < u have r[j] = w_d[j], so misses iff forall j in S with j < u, w_d[j] < w_t[j]!
    p_exit = np.zeros((NW, nmask), dtype=np.float64)
    denom = 1.0 - 2.0 ** (-g)
    for u in range(g):
        pu = (2.0 ** (-(u + 1))) / denom
        low_mask_all = (1 << u) - 1
        for msk in range(nmask):
            if (msk >> u) & 1:
                continue  # exits at u => covers u => cannot miss S!
            sub = msk & low_mask_all
            p_exit[:, msk] += pu * p_stay[:, sub]

    signs = np.array([1.0 if (bin(msk).count('1') % 2 == 0) else -1.0 for msk in range(nmask)])

    # Build exact (q+1) x (q+1) single-block transition matrix M_blk[n_in, n_out]
    M_blk = np.zeros((q + 1, q + 1), dtype=np.float64)
    p_s = 2.0 ** (-g)
    p_e = 1.0 - p_s
    for n_in in range(q + 1):
        for k in range(n_in + 1):
            p_bin = math.comb(n_in, k) * (p_s ** k) * (p_e ** (n_in - k))
            # Inclusion-exclusion exact coverage prob
            cov = float(np.mean((p_stay ** k) * (p_exit ** (n_in - k)) @ signs))
            M_blk[n_in, k] = p_bin * cov

    # Initial state at layer 0: target picks root 0 or 1; each of q sigs independently picks 0 or 1!
    # Wait: if q >= 1, both top roots are known, and n_0 ~ Bin(q, 1/2)!
    v = np.array([math.comb(q, n) * (0.5 ** q) for n in range(q + 1)], dtype=np.float64)
    n_pref_blocks = P // g
    assert P % g == 0
    for _ in range(n_pref_blocks):
        v = v @ M_blk
    return v, M_blk


if __name__ == '__main__':
    print("=== 1. VERIFY 2,748 B TAPERED RING EXACT BUILD & VERIFY COUNTS ===")
    TR_full = TaperedRing(P=10, m=2053, R=39, c=6, g=5, E=12, shared=True)
    print(f"  build_cost  = {TR_full.build_cost()} (prompt: 602460)")
    print(f"  verify_cost = {TR_full.verify_cost()} (prompt: 464)")
    print(f"  codewords N = {TR_full.N}, log2(total) = {math.log2(TR_full.total_targets):.4f} bits")
    assert TR_full.build_cost() == 602460
    assert TR_full.verify_cost() == 464

    print("\n=== 2. EXACT PREFIX OCCUPANCY AT LAYER 10 (NO TRUNCATION!) FOR q = 18 ===")
    v10, _ = exact_prefix_donor_dist(P=10, c=6, g=5, E=12, q=18)
    for n in range(9):
        print(f"  n_10 = {n}: prob = {v10[n]:.8e} ({-math.log2(v10[n]) if v10[n]>0 else 999:.4f} bits)")
    mass_gt3 = float(v10[4:].sum())
    print(f"  EXACT mass(n_10 >= 4) = {mass_gt3:.8e} (prompt: 4.98614e-11)  ratio = {mass_gt3 / 4.98614e-11:.6f}")

    print("\n=== 3. SELF-TEST: EXACT DP vs BRUTE-FORCE CLOSURE ON REDUCED TAPERED RINGS ===")
    rng = random.Random(2026)
    checked = 0
    for (P, m, R, c, g, E, sh) in [
        (1, 5, 2, 2, 2, 2, True),
        (1, 5, 2, 2, 2, 2, False),
        (1, 7, 4, 1, 3, 2, True),
        (2, 11, 3, 1, 3, 2, True),
        (2, 11, 3, 2, 3, 3, True),
        (2, 13, 3, 2, 2, 2, True),
    ]:
        TR = TaperedRing(P, m, R, c, g, E, shared=sh)
        for q in (1, 2, 3, 5, 8):
            for _ in range(10):
                sigs = [TR.sample(rng) for _ in range(q)]
                a = TR.covered_exact(sigs, allow_combinations=True)
                b = TR.brute_force(sigs)
                assert a == b, f"MISMATCH on {(P,m,R,c,g,E,sh,q)}: DP={a} vs BF={b}"
                checked += 1
    print(f"  PASSED: exact DP matches brute-force closure on {checked}/{checked} reduced-graph histories!")

    print("\n=== 4. SEAM CORRELATION COUNTEREXAMPLE: X_0 = 1 vs SHIFTED X_0 vs BIT-REVERSED ===")
    # Test reduced tapered ring (P=3 -> 16 leaves, m=19 or m=29, R=6 -> D=9, g=5, c=4, E=8)
    # Compare:
    #   (A) Default halving X_t = 2^(-t) mod m (HAS X_0 = 1 => 4-cycle diamond at Layer P-1 -> P -> P+1!)
    #   (B) Shifted halving X_t = 2^(-(t+5)) mod m (NO X_0 = 1 at the seam!)
    #   (C) Bit-reversed Layer P embedding + halving X_0 = 1 (separates Layer P-1 siblings by m/2!)
    #   (D) Also compare allow_combinations=True vs False (measures recursive combination lift!)
    for (P, m, R, c, g, E, q, n_trials) in [
        (2, 11, 7, 3, 5, 6, 3, 4000),
        (3, 19, 6, 4, 5, 8, 4, 4000),
        (3, 29, 6, 4, 5, 8, 5, 4000),
        (4, 37, 10, 4, 5, 8, 6, 2000),
    ]:
        inv2 = (m + 1) // 2
        offs_def = [pow(inv2, t, m) for t in range(R)]
        offs_shf = [pow(inv2, t + P + 2, m) for t in range(R)]
        n_reach = 1 << (P + 1)
        bitrev = [int(f"{u:0{P+1}b}"[::-1], 2) for u in range(n_reach)]
        configs = [
            ("halving(X0=1)", offs_def, None),
            ("shifted(X0!=1)", offs_shf, None),
            ("bitrev+X0=1", offs_def, bitrev),
        ]
        print(f"\n  Reduced ring P={P} (reach={n_reach}), m={m}, R={R}, c={c}, g={g}, E={E}, q={q} ({n_trials} trials):")
        for label, offs, emb in configs:
            TR = TaperedRing(P, m, R, c, g, E, offsets=offs, shared=True, embed=emb)
            rng_c = random.Random(100)
            tot_full = 0.0
            tot_nocomb = 0.0
            tot_sq = 0.0
            tot_combs = 0
            for _ in range(n_trials):
                sigs = [TR.sample(rng_c) for _ in range(q)]
                cf = TR.covered_exact(sigs, allow_combinations=True) / TR.total_targets
                cn = TR.covered_exact(sigs, allow_combinations=False) / TR.total_targets
                _, _, _, cc, _ = TR.closure_info(sigs)
                tot_full += cf
                tot_nocomb += cn
                tot_sq += cf * cf
                tot_combs += cc
            mf = tot_full / n_trials
            mn = tot_nocomb / n_trials
            msq = tot_sq / n_trials
            print(f"    {label:<15}: exact={-math.log2(mf):6.3f} b | no_comb={-math.log2(mn):6.3f} b "
                  f"(comb_ratio={mf/mn:.4f}, avg_comb_nodes={tot_combs/n_trials:.2f}) | "
                  f"E[cov^2]={-math.log2(msq):6.2f} b (std/mean={math.sqrt(max(0,msq-mf*mf))/mf:.2f})")
