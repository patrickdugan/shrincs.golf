import ShrincsGolfCandidate.Match.Machine.HtSignBlk

/-! # `hs_path`: nonce and path of a layer, from the heap of its tree to the signature memory -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev haP (i : Nat) : Word := SG_PC_hs_path + BitVec.ofNat 64 (4 * i)
abbrev haC (i n : Nat) : List (BitVec 32) := (CODE_hs_path.drop i).take n

theorem ha_steps (i n : Nat) {r : Result} (h : symRun {} (haC i n) (haP i) 60 = some r) (hin : i + n ≤ CODE_hs_path.length) (s : MachineState)
    (hpc : s.pc = haP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub codeAt_SG_hs_path i n hin) s hpc ho
theorem ha_steps' (i n : Nat) {r : Result} (h : symRun { noAlias := true } (haC i n) (haP i) 60 = some r) (hin : i + n ≤ CODE_hs_path.length) (s : MachineState)
    (hpc : s.pc = haP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub codeAt_SG_hs_path i n hin) s hpc ho

shrincs_block pW0 := symRun {} (haC 0 3) (haP 0) 60
shrincs_block pW1 := symRun {} (haC 3 2) (haP 3) 60
shrincs_block p0 := symRun {} (haC 5 7) (haP 5) 60
shrincs_block p1 := symRun {} (haC 12 12) (haP 12) 60
shrincs_block p2 := symRun {} (haC 24 1) (haP 24) 60

/-- Wrapper entry: halve `a2`, load destination pointer `t1 = mem[F+160]`, and `jal t4, raw`. -/
theorem pW0_run {s : MachineState} {n F D : Nat} (hpc : s.pc = haP 0) (hn : n < 4096) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h12 : s.getReg .x12 = BitVec.ofNat 64 n) (hD : s.getMem (BitVec.ofNat 64 (F + 160)) = BitVec.ofNat 64 D) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = haP 5 ∧ t.getReg .x29 = haP 3 ∧ t.getReg .x6 = BitVec.ofNat 64 D ∧ t.getReg .x12 = BitVec.ofNat 64 (n / 2) ∧
      RegsPreserved [.x6, .x12, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e1 : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := bv_shr_ofNat_eq n 1 (by omega)
  refine ⟨_, ha_steps 0 3 pW0 (by decide) s hpc ?_, by simp only [Result.toState_pc, pW0.res, E.eval]; decide,
    by simp only [Result.toState_getReg, RegFile.get, pW0.res, E.eval]; decide, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [pW0.res, h2, h12, sh1, e1, hD]
  · exact accN0 (by omega) (by omega)

/-- Wrapper exit: store updated destination pointer `t1` to `mem[F+160]` and `ret`. -/
theorem pW1_run {s : MachineState} {F : Nat} (hpc : s.pc = haP 3) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getMem (BitVec.ofNat 64 (F + 160)) = s.getReg .x6 ∧
      RegsPreserved [] s t ∧ MemEqOutside [(F + 160, F + 168)] s t := by
  refine ⟨_, ha_steps 3 2 pW1 (by decide) s hpc ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [pW1.res, h2]
  · exact accN0 (by omega) (by omega)
  · first | rfl | simp
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

/-- Raw entry: store the nonce from `H + 32 * n + 24` to `0x1a20 + 8 * l`. Works for `l < 5` (including BGS `l = 4`). -/
theorem p0_run {s : MachineState} {l n H : Nat} {v : Word} (hpc : s.pc = haP 5) (hl : l < 5) (hn : n < 2048) (hH8 : H % 8 = 0) (hH : H ≤ 0x100000)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h11 : s.getReg .x11 = BitVec.ofNat 64 H) (h12 : s.getReg .x12 = BitVec.ofNat 64 n)
    (hv : s.getMem (BitVec.ofNat 64 (H + 32 * n + 24)) = v) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = haP 12 ∧ t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = v ∧
      RegsPreserved [.x5, .x7, .x28] s t ∧ MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * l + 8)] s t := by
  have e3 := shlN (a := l) (k := 3) (by decide) (by omega)
  have e5 := shlN (a := n) (k := 5) (by decide) (by omega)
  have a0 : H + n * 2 ^ 5 + 24 = H + 32 * n + 24 := by omega
  have a1 : n * 2 ^ 5 + H + 24 = H + 32 * n + 24 := by omega
  have a2 : BitVec.ofNat 64 (8192 + l * 2 ^ 3 + 18446744073709550112) = BitVec.ofNat 64 (0x1a20 + 8 * l) := by interval_cases l <;> decide
  have a3 : BitVec.ofNat 64 (l * 2 ^ 3 + 8192 + 18446744073709550112) = BitVec.ofNat 64 (0x1a20 + 8 * l) := by interval_cases l <;> decide
  refine ⟨_, ha_steps 5 7 p0 (by decide) s hpc ?_, by simp only [Result.toState_pc, p0.res, E.eval]; decide, ?_,
    SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [p0.res, h10, h11, h12, sh3, sh5, e3, e5, a0, a1, a2, a3, hv]
  · exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · rw [if_pos (congrArg (BitVec.ofNat 64) (by omega))]
  · rw [if_neg (ha _ (by omega) (by omega))]

/-- One path node. The third word of a Merkle node is 0. -/
theorem p1_run {s : MachineState} {n H D : Nat} {nd : Node} (hpc : s.pc = haP 12) (hn : n < 2048) (hH8 : H % 8 = 0) (hH : H ≤ 0x100000) (hD8 : D % 8 = 0) (hD : D + 32 ≤ 2 ^ 24)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 n) (h11 : s.getReg .x11 = BitVec.ofNat 64 H) (h6 : s.getReg .x6 = BitVec.ofNat 64 D) (hm : NodeAt s (BitVec.ofNat 64 (H + 32 * (n ^^^ 1))) nd) (hk : InMerkle nd) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = (if n / 2 = 1 then haP 24 else haP 12) ∧ NodeAt t (BitVec.ofNat 64 D) nd ∧ t.getReg .x12 = BitVec.ofNat 64 (n / 2) ∧
      t.getReg .x6 = BitVec.ofNat 64 (D + 32) ∧ RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t ∧ MemEqOutside [(D, D + 24)] s t := by
  have hx : n ^^^ 1 < 2048 := xor1_lt (k := 11) hn (by decide)
  obtain ⟨m0, m1, _⟩ := hm
  simp only [bv_ofNat_add] at m0 m1
  have e5 := shlN (a := n ^^^ 1) (k := 5) (by decide) (by omega)
  have a1 : (n ^^^ 1) * 2 ^ 5 = 32 * (n ^^^ 1) := by omega
  have e1 : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := bv_shr_ofNat_eq n 1 (by omega)
  have hs := ha_steps 12 12 p1 (by decide) s hpc (by
    ev [p1.res, h12, h11, h6, xor1N (show n < 2 ^ 16 by omega), sh5, e5, a1]
    generalize n ^^^ 1 = y at *
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  refine ⟨_, hs, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [p1.res, h12, h11, h6, xor1N (show n < 2 ^ 16 by omega), sh1, sh5, e5, e1, a1, m0, m1, merkle_hiBit_zero hk, bne_iff_ne]
  · by_cases h : n / 2 = 1
    · rw [if_pos h, if_neg (by rw [h]; exact fun h => h rfl)]
    · rw [if_neg h, if_pos (ofNat_ne (by omega) (by decide) h)]
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

/-- Raw return via `jr t4`. -/
theorem p2_run {s : MachineState} (hpc : s.pc = haP 24) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, ha_steps 24 1 p2 (by decide) s hpc (by simp [Result.obligs, p2.res, Oblig.all]),
    by ev [p2.res]; rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-! ### The copy of the path -/

theorem copy_run {H e N : Nat} {o : List Node} (hH8 : H % 8 = 0) (hHlo : 0x50000 ≤ H) (hH : H ≤ 0x100000) (he : e < 2048) (hN : e / 2 ^ N = 1) (hk : ∀ x ∈ o, InMerkle x) (hlen : o.length = N) :
    ∀ (r j D : Nat) (s : MachineState), j + (r + 1) = N → D % 8 = 0 → D + 32 * (r + 1) ≤ 0x4000 → s.pc = haP 12 →
      (∀ i < N, NodeAt s (BitVec.ofNat 64 (H + 32 * (e / 2 ^ i ^^^ 1))) (o.getD i 0)) → s.getReg .x12 = BitVec.ofNat 64 (e / 2 ^ j) → s.getReg .x11 = BitVec.ofNat 64 H →
      s.getReg .x6 = BitVec.ofNat 64 D →
    ∃ t, Steps signImage s (12 * (r + 1)) (12 * (r + 1)) t ∧ t.pc = haP 24 ∧ (∀ i < r + 1, NodeAt t (BitVec.ofNat 64 (D + 32 * i)) (o.getD (j + i) 0)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (D + 32 * (r + 1)) ∧ RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t ∧ MemEqOutside [(D, D + 32 * (r + 1))] s t := by
  have hmk : ∀ i < N, InMerkle (o.getD i 0) := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hk _ (List.getElem_mem _)
  have hle : ∀ j, e / 2 ^ j < 2048 := fun j => (Nat.div_le_self _ _).trans_lt he
  intro r
  induction r with
  | zero =>
    intro j D s hj hD8 hD hpc hn h12 h11 h6
    obtain ⟨t, st, p, nd, _, v6, r1, m1⟩ := p1_run hpc (hle j) hH8 hH hD8 (by omega) h12 h11 h6 (hn j (by omega)) (hmk j (by omega))
    rw [Nat.div_div_eq_div_mul, ← pow_succ, show j + 1 = N by omega, if_pos hN] at p
    refine ⟨t, st, p, fun i hi => ?_, v6, r1, m1.mono fun a ha => by rngat ha; omega⟩
    obtain rfl : i = 0 := by omega
    exact nd
  | succ r ih =>
    intro j D s hj hD8 hD hpc hn h12 h11 h6
    obtain ⟨t, st, p, nd, v12, v6, r1, m1⟩ := p1_run hpc (hle j) hH8 hH hD8 (by omega) h12 h11 h6 (hn j (by omega)) (hmk j (by omega))
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at p v12
    have h3 : e / 2 ^ (j + 1) ≠ 1 := fun h => by
      have h4 : e / 2 ^ N = e / 2 ^ (j + 1) / 2 ^ (r + 1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
      rw [h, hN, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))] at h4; omega
    rw [if_neg h3] at p
    obtain ⟨t', st', p', nd', v6', r2, m2⟩ := ih (j + 1) (D + 32) t (by omega) (by omega) (by omega) p
      (fun i hi => node_frame m1 (hn i hi) (by have := xor1_lt (k := 11) (hle i) (by decide); omega) (by rng; omega)) v12 ((r1 _ (by decide)).trans h11) v6
    refine ⟨t', (st.trans st').of_eq (by ring) (by ring), p', fun i hi => ?_, by rw [v6']; congr 1; ring, r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact node_frame m2 nd (by omega) (by rng; omega)
      · have := nd' (i - 1) (by omega)
        rwa [show D + 32 + 32 * (i - 1) = D + 32 * i by omega, show j + 1 + (i - 1) = j + i by omega] at this
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m2 a (by rng; omega), m1 a (by rng; omega)]

/-- Raw `hs_path` entry (`SG_PC_hs_path + 20`): stores nonce to `0x1a20 + 8 * l`, copies `N ≥ 1` path nodes to `D`, returns via `jr t4`. Shared by `hs_path` and `bgs_sign`. -/
theorem pathRaw_run {s : MachineState} {l H D e N : Nat} {o : List Node} {v : Word} (hl : l < 5) (hH8 : H % 8 = 0) (hHlo : 0x50000 ≤ H) (hH : H ≤ 0x100000)
    (hDlo : 0x30a0 ≤ D) (hD8 : D % 8 = 0) (hN0 : 1 ≤ N) (hD : D + 32 * N ≤ 0x4000) (he : e < 2048) (hN : e / 2 ^ N = 1)
    (hk : ∀ x ∈ o, InMerkle x) (hlen : o.length = N) (hpc : s.pc = haP 5)
    (x10 : s.getReg .x10 = BitVec.ofNat 64 l) (x11 : s.getReg .x11 = BitVec.ofNat 64 H) (x12 : s.getReg .x12 = BitVec.ofNat 64 e)
    (x6 : s.getReg .x6 = BitVec.ofNat 64 D) (hv : s.getMem (BitVec.ofNat 64 (H + 32 * e + 24)) = v)
    (hsib : ∀ i < N, NodeAt s (BitVec.ofNat 64 (H + 32 * (e / 2 ^ i ^^^ 1))) (o.getD i 0)) :
    ∃ t, Steps signImage s (8 + 12 * N) (8 + 12 * N) t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      (∀ i < N, NodeAt t (BitVec.ofNat 64 (D + 32 * i)) (o.getD i 0)) ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = v ∧ t.getReg .x6 = BitVec.ofNat 64 (D + 32 * N) ∧
      RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t ∧ MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * l + 8), (D, D + 32 * N)] s t := by
  obtain ⟨r, hr⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
  have hle : ∀ j, e / 2 ^ j < 2048 := fun j => (Nat.div_le_self _ _).trans_lt he
  obtain ⟨t1, s1, p1, w1, r1, m1⟩ := p0_run hpc hl he hH8 hH x10 x11 x12 hv
  obtain ⟨t2, s2, p2, nd, w6, r2, m2⟩ := copy_run hH8 hHlo hH he hN hk hlen r 0 D t1 (by omega) hD8 (by omega) p1
    (fun i hi => node_frame m1 (hsib i hi) (by have := xor1_lt (k := 11) (hle i) (by decide); omega) (by rng; omega))
    (by rw [pow_zero, Nat.div_one]; exact (r1 _ (by decide)).trans x12) ((r1 _ (by decide)).trans x11) ((r1 _ (by decide)).trans x6)
  have R12 : RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t2 := r1.trans r2 (by decide) (by decide)
  obtain ⟨t3, s3, p3, r3, m3⟩ := p2_run p2
  refine ⟨t3, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), by rw [p3, R12 _ (by decide)],
    fun i hi => by
      have := nd i (by omega)
      rw [Nat.zero_add] at this
      exact node_frame (rs := []) (fun a _ => m3 a) this (by omega) (by simp),
    by rw [m3, fr m2 (by omega) (by rng; omega), w1],
    by rw [r3 _ (by simp), w6, hr],
    R12.trans r3 (fun _ h => h) (by decide),
    fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m3, m2 a (by rng; omega), m1 a (by rng; omega)]⟩

/-- The path and the nonce of a layer in the signature memory, and the place of the next path node. -/
structure PathPost (p : HTPos) (l F : Nat) (o : List Node × Nat) (s t : MachineState) : Prop where
  path : ∀ j < nP p l, NodeAt t (BitVec.ofNat 64 (mnodeA (laySlot p l + j))) (o.1.getD j 0)
  non : t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = BitVec.ofNat 64 o.2
  pt : PT t F (pEnd p l)
  regs : RegsPreserved [.x5, .x6, .x7, .x12, .x28, .x29] s t
  mem : MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * l + 8), (mnodeA (laySlot p l), mnodeA (pEnd p l)), (F + 160, F + 168)] s t

/-- **`hs_path`**: `a0` layer, `a1` heap, `a2` leaf node. -/
theorem path_run {s : MachineState} {F l H : Nat} {gp : HTPos} {p : VT × VT} (hF : Fr F) (hl : l < 4) (hH8 : H % 8 = 0) (hHlo : 0x50000 ≤ H) (hH : H ≤ 0x100000)
    (hpc : s.pc = SG_PC_hs_path) (x2 : s.getReg .x2 = BitVec.ofNat 64 F) (x10 : s.getReg .x10 = BitVec.ofNat 64 l) (x11 : s.getReg .x11 = BitVec.ofNat 64 H)
    (x12 : s.getReg .x12 = BitVec.ofNat 64 (lfN l (gp.leafAt l))) (hD : PT s F (laySlot gp l)) (hh : PairAt s (BitVec.ofNat 64 H) (htShape l) p) :
    ∃ t k, k ≤ 130 ∧ Steps signImage s k k t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ PathPost gp l F (openPair p (leafRoute l (gp.leafAt l))) s t := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  obtain ⟨hlf, hsh, hu, hus, h37, hn7, hn9, _, _, hnP⟩ := pos_nums gp hl
  obtain ⟨he, hw, hlen⟩ := route_ok l hl _ hlf
  have hlt := (lfN_lt l hl _ hlf).1
  have hpw : 2 ^ htHeight l ≤ 1024 := by interval_cases l <;> decide
  have hlen' : (leafRoute l (gp.leafAt l)).length = nP gp l := hlen
  have P := open_at hh he (fun h0 => by rw [h0, List.length_nil] at hlen'; omega)
  have hone := walk_div (leafRoute l (gp.leafAt l)) 1
  rw [hw, hlen'] at P; rw [hw, hlen'] at hone
  generalize openPair p (leafRoute l (gp.leafAt l)) = o at *
  generalize lfN l (gp.leafAt l) = n at *
  have hno := P.non
  rw [bv_ofNat_add, ← Nat.add_assoc] at hno
  obtain ⟨t1, s1, p1, v29, v6, v12, r1, m1⟩ := pW0_run (hpc.trans (by decide)) (by omega) hf8 (by omega) x2 x12 hD
  have h37' : laySlot gp l + nP gp l ≤ 37 := h37
  have hM : mnodeA (laySlot gp l) = 0x30a0 + 32 * laySlot gp l := rfl
  have hE : mnodeA (pEnd gp l) = mnodeA (laySlot gp l) + 32 * nP gp l := by unfold mnodeA pEnd; ring
  have hle : ∀ j, n / 2 / 2 ^ j < 2048 := fun j => (Nat.div_le_self _ _).trans_lt (by omega)
  obtain ⟨t2, s2, p2, nd, w1, w6, r2, m2⟩ := pathRaw_run (l := l) (H := H) (D := mnodeA (laySlot gp l)) (e := n / 2) (N := nP gp l) (o := o.1) (v := BitVec.ofNat 64 o.2)
    (by omega) hH8 hHlo hH (by omega) (by omega) (by omega) (by omega) (by omega) hone P.mer P.len p1
    ((r1 _ (by decide)).trans x10) ((r1 _ (by decide)).trans x11) v12 v6 ((m1 _).trans hno)
    (fun i hi => node_frame (rs := []) (fun a _ => m1 a) (by have := P.sib i hi; rwa [bv_ofNat_add] at this) (by have := xor1_lt (k := 11) (hle i) (by decide); omega) (by simp))
  rw [v29, show haP 3 &&& ~~~1#64 = haP 3 by decide] at p2
  have R12 : RegsPreserved [.x5, .x6, .x7, .x12, .x28, .x29] s t2 := r1.trans r2 (by decide) (by decide)
  obtain ⟨u, su, pu, wu, r3, m3⟩ := pW1_run p2 hf8 (by omega) ((R12 _ (by decide)).trans x2)
  refine ⟨u, _, ?_, (s1.trans s2).trans su, by rw [pu, R12 _ (by decide)], fun j hj => ?_, ?_, ?_, R12.trans r3 (fun _ h => h) (by decide), fun a ha => ?_⟩
  · omega
  · have hh := nd j hj
    rw [show mnodeA (laySlot gp l) + 32 * j = mnodeA (laySlot gp l + j) by unfold mnodeA; ring] at hh
    have : mnodeA (laySlot gp l + j) = mnodeA (laySlot gp l) + 32 * j := by unfold mnodeA; ring
    exact node_frame m3 hh (by omega) (by rng; omega)
  · rw [fr m3 (by omega) (by rng; omega), w1]
  · rw [PT, wu, w6, hE]
  · rw [hE] at ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m3 a (by rng; omega), m2 a (by rng; omega), m1]

end ShrincsGolfCandidate.S2769.Machine.HtS
