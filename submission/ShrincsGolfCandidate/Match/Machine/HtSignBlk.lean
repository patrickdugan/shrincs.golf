import ShrincsGolfCandidate.Match.Machine.HtSignRest

/-! # the straight-line blocks of `ht_sign` up to the sibling leaf -/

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

shrincs_block b1 := symRun {} (hsC 15 14) (hsP 15) 60
shrincs_block b2 := symRun {} (hsC 29 9) (hsP 29) 60
shrincs_block b3 := symRun {} (hsC 38 8) (hsP 38) 60
shrincs_block b4 := symRun {} (hsC 46 1) (hsP 46) 60
shrincs_block hl1 := symRun {} (CODE_hs_leaf.take 5) SG_PC_hs_leaf 60
shrincs_block hl2 := symRun {} ((CODE_hs_leaf.drop 5).take 12) (SG_PC_hs_leaf + 20#64) 60
shrincs_block hub := symRun { noAlias := true } CODE_hs_ub SG_PC_hs_ub 60
shrincs_block hdrGo := symRun {} ((CODE_hs_again.drop 11).take 7) (SG_PC_hs_again + 44#64) 60
shrincs_block hdrPad := symRun {} ((CODE_hash_merge_m.drop 10).take 2) (SG_PC_hash_merge_m + 40#64) 60
shrincs_block b6 := symRun {} (hsC 59 3) (hsP 59) 60
shrincs_block b6a := symRun {} (hsC 62 2) (hsP 62) 60
shrincs_block b7 := symRun {} (hsC 64 6) (hsP 64) 60
shrincs_block b8 := symRun {} (CODE_hs_coefs.take 5) SG_PC_hs_coefs 60
shrincs_block bL := symRun {} (hsC 131 1) (hsP 131) 60
shrincs_block bJ := symRun {} (hsC 132 1) (hsP 132) 60
shrincs_block bA := symRun {} (hsC 133 4) (hsP 133) 60

/-! ### Tools -/

macro "ev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all,
    Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, $ts,*])

theorem sh3 : (3#64 : Word).toNat % 64 = 3 := rfl
theorem sh4 : (4#64 : Word).toNat % 64 = 4 := rfl
theorem sh5 : (5#64 : Word).toNat % 64 = 5 := rfl
theorem sh7 : (7#64 : Word).toNat % 64 = 7 := rfl
theorem sh1 : (1#64 : Word).toNat % 64 = 1 := rfl
theorem sh2 : (2#64 : Word).toNat % 64 = 2 := rfl

theorem shlN {a k : Nat} (hk : k < 64) (h : a * 2 ^ k < 2 ^ 64) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := bv_shl_ofNat_eq a k hk h

theorem xor1N {n : Nat} (h : n < 2 ^ 16) : BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (n := n) (by omega), bv_ofNat_toNat_of_lt (n := n ^^^ 1) (lt_trans (Nat.xor_lt_two_pow h (by decide)) (by decide))]; rfl

theorem xor1_lt {n k : Nat} (h : n < 2 ^ k) (hk : 1 ≤ k) : n ^^^ 1 < 2 ^ k := Nat.xor_lt_two_pow h (Nat.one_lt_two_pow (by omega))

/-- Words written to one range. -/
theorem memOne {s t : MachineState} {lo hi : Nat} (hhi : hi < 2 ^ 64) (h : ∀ a : Word, (∀ n : Nat, lo ≤ n → n < hi → a ≠ BitVec.ofNat 64 n) → t.getMem a = s.getMem a) :
    MemEqOutside [(lo, hi)] s t := fun a ha => h a (by rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega)

theorem ne0 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = False := eq_false (ofNat_ne ha hb h)

theorem hs_steps' (i n : Nat) {r : Result} (h : symRun { noAlias := true } (hsC i n) (hsP i) 60 = some r) (hin : hsIdx i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_sign (hsIdx i) n hin) s hpc ho

theorem posNat_lt (p : HTPos) : p.nat < 2 ^ 37 := by
  have h0 := p.lf0.isLt; have h1 := p.lf1.isLt; have h2 := p.lf2.isLt; have h3 := p.lf3.isLt
  simp only [htN] at h0 h1 h2 h3
  unfold HTPos.nat; omega

/-! ### From the start of a layer to its sibling leaf -/

section
variable {l : Nat} (hl : l < 4)
include hl

theorem b1_run {s : MachineState} {gd : GoodDigest} (hpc : s.pc = hsP 15) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) (hgd : DigestInMem s gd) :
    ∃ t, Steps signImage s 14 14 t ∧ t.pc = SG_PC_leaf_pos ∧ t.getReg .x1 = hsP 29 ∧ t.getReg .x10 = BitVec.ofNat 64 (gd.pos.leafAt l) ∧
      t.getReg .x11 = BitVec.ofNat 64 (htDeep l) ∧ t.getReg .x21 = BitVec.ofNat 64 (htTree l gd.pos.nat) ∧ t.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt l) ∧
      t.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l) ∧ RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x21, .x22, .x27, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m0 := mv.h; have m2 := mv.off; have m13 := mv.deep
  have g0 := hgd.pos; have g1 := hgd.leaf l hl
  simp only [bv_ofNat_add, hR, ADDR_POS] at m0 m2 m13 g0 g1
  have e7 := shlN (a := l) (k := 7) (by decide) (by omega)
  have e3 := shlN (a := l) (k := 3) (by decide) (by omega)
  have a0 : l * 2 ^ 7 + 16775792 = 16775792 + 128 * l := by omega
  have a2 : l * 2 ^ 7 + 16775808 = 16775792 + 128 * l + 16 := by omega
  have a13 : l * 2 ^ 7 + 16775896 = 16775792 + 128 * l + 104 := by omega
  have a3 : l * 2 ^ 3 + 4328 = 4320 + (8 + 8 * l) := by omega
  have a0' : 16775792 + l * 2 ^ 7 = 16775792 + 128 * l := by omega
  have a2' : 16775792 + l * 2 ^ 7 + 16 = 16775792 + 128 * l + 16 := by omega
  have a13' : 16775792 + l * 2 ^ 7 + 104 = 16775792 + 128 * l + 104 := by omega
  have a3' : 4096 + l * 2 ^ 3 + 232 = 4320 + (8 + 8 * l) := by omega
  have htp' : (0x1000000#64 : Word) + 18446744073709550192#64 = 16775792#64 := by decide
  refine ⟨_, hs_steps 15 14 b1 (by decide) s hpc ?_, by simp only [Result.toState_pc, b1.res, E.eval], rfl, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [b1.res, hgp, htp, htp', h20, sh7, sh3, e7, e3, a0, a2, a13, a3, a0', a2', a13', a3', m0, m2, m13, g0, g1]
  · simp only [accN0 (a := 16775792 + 128 * l) (by omega) (by omega), accN0 (a := 16775792 + 128 * l + 16) (by omega) (by omega),
      accN0 (a := 16775792 + 128 * l + 104) (by omega) (by omega), accN0 (a := 4320 + (8 + 8 * l)) (by omega) (by omega), and_true]
    try decide
  · have hh : htHeight l + htBitOffset l < 64 := by interval_cases l <;> decide
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hh, bv_shr_ofNat_eq _ _ (lt_trans (posNat_lt gd.pos) (by decide)), htTree, Nat.add_comm]

theorem b2_run {s : MachineState} {sh ix : Nat} (hpc : s.pc = hsP 29) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) (hsh : sh ≤ 1) (h10 : s.getReg .x10 = BitVec.ofNat 64 ix) (h11 : s.getReg .x11 = BitVec.ofNat 64 sh) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = (if l = 3 then hsP 38 else hsP 131) ∧ t.getReg .x23 = BitVec.ofNat 64 (2 ^ (htHeight l - sh) + ix) ∧
      t.getReg .x24 = BitVec.ofNat 64 sh ∧ t.getReg .x25 = 0x100000#64 ∧ RegsPreserved [.x5, .x6, .x23, .x24, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m0 := mv.h
  rw [← h27] at m0
  have hh : 9 ≤ htHeight l ∧ htHeight l ≤ 10 := by interval_cases l <;> decide
  refine ⟨_, hs_steps 29 9 b2 (by decide) s hpc ?_, ?_, ?_, rfl |>.trans h11, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b2.res, h27]; exact accN0 (by omega) (by omega)
  · ev [b2.res, h20, bne_iff_ne]
    by_cases h : l = 3
    · rw [if_pos h, if_neg (by rw [h]; exact fun h => h rfl)]; decide
    · rw [if_neg h, if_pos (ofNat_ne (by omega) (by decide) h)]; decide
  · ev [b2.res, m0, h10, h11]
    rw [bv_ofNat_sub (by omega) (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), shlN (a := 1) (by omega) (by
      rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)), bv_ofNat_add, Nat.one_mul]
end

/-- Word 152: layer 0 reads its sibling leaf, layers 1 and 2 make it. -/
theorem bL_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 131) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = (if l = 0 then hsP 133 else hsP 132) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps 131 1 bL (by decide) s hpc (by simp [Result.obligs, bL.res, Oblig.all]), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  ev [bL.res, h20, beq_iff_eq]
  by_cases h : l = 0
  · subst h; rw [if_pos rfl]; decide
  · rw [if_neg h, if_neg (ofNat_ne (by omega) (by decide) h)]; decide

theorem bJ_run {s : MachineState} (hpc : s.pc = hsP 132) : ∃ t, Steps signImage s 1 1 t ∧ t.pc = hsP 46 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 132 1 bJ (by decide) s hpc (by simp [Result.obligs, bJ.res, Oblig.all]), by simp only [Result.toState_pc, bJ.res, E.eval]; decide,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- Words 154 to 158: the sibling leaf of layer 0, from `ADDR_AUTH0`. -/
theorem bA_run {s : MachineState} {nd : Node} (hpc : s.pc = hsP 133) (hgp : s.getReg .x3 = 0x1000#64) (hm : NodeAt s (BitVec.ofNat 64 0x1360) nd) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = hsP 59 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ RegsPreserved [.x5, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨m0, m1, m2⟩ := hm
  simp only [bv_ofNat_add, Nat.reduceAdd] at m0 m1 m2
  refine ⟨_, hs_steps 133 4 bA (by decide) s hpc ?_, by simp only [Result.toState_pc, bA.res, E.eval]; decide, ⟨?_, ?_, ?_⟩, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [bA.res, hgp]
  all_goals first | exact m0 | exact m1 | exact m2 | decide

/-- The path node of height `j` next to heap index `n`. -/
theorem b3_run {s : MachineState} {n : Nat} {nd : Node} (hpc : s.pc = hsP 38) (hn : n < 2048) (h23 : s.getReg .x23 = BitVec.ofNat 64 n)
    (hm : NodeAt s (BitVec.ofNat 64 (0x50000 + 32 * (n ^^^ 1))) nd) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = hsP 59 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ t.getReg .x25 = 0x50000#64 ∧
      RegsPreserved [.x5, .x10, .x11, .x12, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hx : n ^^^ 1 < 2048 := xor1_lt (k := 11) hn (by decide)
  obtain ⟨m0, m1, m2⟩ := hm
  simp only [bv_ofNat_add] at m1 m2
  have e5 := shlN (a := n ^^^ 1) (k := 5) (by decide) (by omega)
  have a0 : (n ^^^ 1) * 2 ^ 5 + 327680 = 0x50000 + 32 * (n ^^^ 1) := by omega
  have a1 : (n ^^^ 1) * 2 ^ 5 + 327688 = 0x50000 + 32 * (n ^^^ 1) + 8 := by omega
  have a2 : (n ^^^ 1) * 2 ^ 5 + 327696 = 0x50000 + 32 * (n ^^^ 1) + 16 := by omega
  refine ⟨_, hs_steps 38 8 b3 (by decide) s hpc ?_, by simp only [Result.toState_pc, b3.res, E.eval]; decide, ⟨?_, ?_, ?_⟩, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [b3.res, h23, xor1N (show n < 2 ^ 16 by omega), sh5, e5, a0, a1, a2, m0, m1, m2]
  generalize n ^^^ 1 = y at *
  exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩

/-- `jal hs_coefs` from either place, then the jump to `coefs`. -/
theorem b8_run {s : MachineState} {l tree lf : Nat} (hpc : s.pc = SG_PC_hs_coefs) (hl : l < 4) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = SG_PC_mulmod + FIELD_coefs ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 (lf / 4) ∧ t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      RegsPreserved [.x10, .x11, .x12, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hc : CodeAt signImage SG_PC_hs_coefs (CODE_hs_coefs.take 5) := by have := CodeAt.sub codeAt_SG_hs_coefs 0 5 (by decide); simpa using this
  have m1 := mv.n
  simp only [bv_ofNat_add] at m1
  refine ⟨_, symRun_sound b8 hc s hpc ?_, by simp only [Result.toState_pc, b8.res, E.eval]; decide, rfl |>.trans h20, rfl |>.trans h21, ?_, ?_, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  · ev [b8.res, h27]; exact accN0 (by omega) (by omega)
  · ev [b8.res, h22, sh2]; exact bv_shr_ofNat_eq lf 2 (by omega)
  · ev [b8.res, h27, m1]

theorem b4_run {s : MachineState} (hpc : s.pc = hsP 46) : ∃ t, Steps signImage s 1 1 t ∧ t.pc = SG_PC_hs_leaf ∧ t.getReg .x1 = hsP 59 ∧
    RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 46 1 b4 (by decide) s hpc (by simp [Result.obligs, b4.res, Oblig.all]), by simp only [Result.toState_pc, b4.res, E.eval], rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem ofNat_sub16 {F : Nat} (h1 : 16 ≤ F) (h2 : F < 2 ^ 64) : BitVec.ofNat 64 F + 18446744073709551600#64 = BitVec.ofNat 64 (F - 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt h2, bv_ofNat_toNat_of_lt (n := F - 16) (by omega)]
  change (F + 18446744073709551600) % 2 ^ 64 = F - 16
  omega

theorem hl1_run {s : MachineState} {F : Nat} (hpc : s.pc = SG_PC_hs_leaf) (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = SG_PC_hs_coefs ∧ t.getReg .x1 = SG_PC_hs_leaf + 20#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (F - 16) ∧
      t.getReg .x14 = 0x4700#64 ∧ t.getMem (BitVec.ofNat 64 (F - 16)) = s.getReg .x1 ∧
      RegsPreserved [.x1, .x2, .x14] s t ∧ MemEqOutside [(F - 16, F - 8)] s t := by
  have hc : CodeAt signImage SG_PC_hs_leaf (CODE_hs_leaf.take 5) := by have := CodeAt.sub codeAt_SG_hs_leaf 0 5 (by decide); simpa using this
  have hsub := ofNat_sub16 (by omega : 16 ≤ F) (by omega)
  refine ⟨_, symRun_sound hl1 hc s hpc ?_, by simp only [Result.toState_pc, hl1.res, E.eval],
    by simp only [Result.toState_getReg, RegFile.get, hl1.res, E.eval]; decide, ?_, rfl, ?_,
    SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [hl1.res, h2, hsub]
  · exact accN0 (by omega) (by omega)
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

theorem hl2_run {s : MachineState} {l tree lf F : Nat} {ret : Word} (hpc : s.pc = SG_PC_hs_leaf + 20#64) (hl : l < 4) (hlf : lf < 1024)
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (F - 16)) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) (hra : s.getMem (BitVec.ofNat 64 (F - 16)) = ret) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = SG_PC_ht_leaf ∧ t.getReg .x1 = ret ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x12 = BitVec.ofNat 64 (lf ^^^ 1) ∧
      t.getReg .x13 = 0#64 ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧ t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧
      t.getReg .x16 = 0x4700#64 ∧ RegsPreserved [.x1, .x2, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have hc : CodeAt signImage (SG_PC_hs_leaf + 20#64) ((CODE_hs_leaf.drop 5).take 12) := CodeAt.sub codeAt_SG_hs_leaf 5 12 (by decide)
  have m3 := mv.L; have m4 := mv.w
  simp only [bv_ofNat_add] at m3 m4
  obtain ⟨W, hW⟩ : ∃ W, htW l = W + 1 := ⟨htW l - 1, by have := nums hl; omega⟩
  have := nums hl
  have hadd16 : BitVec.ofNat 64 (F - 16) + 16#64 = BitVec.ofNat 64 F := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, Nat.sub_add_cancel (by omega)]
  refine ⟨_, symRun_sound hl2 hc s hpc ?_, by simp only [Result.toState_pc, hl2.res, E.eval],
    by ev [hl2.res, h2, hra], by ev [hl2.res, h2, hadd16],
    rfl |>.trans h20, rfl |>.trans h21, ?_, rfl, ?_, ?_, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [hl2.res, h27, h2]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · ev [hl2.res, h22]; exact xor1N (by omega)
  · ev [hl2.res, h27, m3]
  · simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hl2.res, h27, bv_ofNat_add 16775792, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl]
    rw [bv_ofNat_add, m4, hW, ofNat_dec (by omega)]; rfl

theorem hdr_or_all : ∀ l < 4, ∀ lf < 1024, (BitVec.ofNat 64 (l * 2 ^ 8) ||| 4#64) ||| BitVec.ofNat 64 (lf * 2 ^ 12) = BitVec.ofNat 64 (4 + l * 2 ^ 8 + lf * 2 ^ 12) := by
  decide +kernel

theorem hsUb_run {s : MachineState} {l tr lf cr : Nat} {cap : Word} (hpc : s.pc = SG_PC_hs_ub) (hl : l < 4) (hlf : lf < 1024)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tr) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 cr) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (hm : s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * l + 56)) = cap) :
    ∃ t, Steps signImage s 17 17 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getMem (ubA 0) = BitVec.ofNat 64 (4 + l * 2 ^ 8 + lf * 2 ^ 12) ∧ t.getMem (ubA 8) = BitVec.ofNat 64 tr ∧
      t.getMem (ubA 48) = 0#64 ∧ t.getMem (ubA 56) = 0#64 ∧ t.getMem (ubA 96) = BitVec.ofNat 64 cr ∧
      t.getMem (ubA 104) = BitVec.ofNat 64 (RODATA_LO + 128 * l) ∧ t.getMem (ubA 112) = cap ∧
      t.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K ∧ t.getMem (ubA 144) = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧ MemEqOutside [(0x4900, 0x49b8)] s t := by
  have hR : RODATA_LO = 16775792 := rfl
  have e8 := shlN (a := l) (k := 8) (by decide) (by omega)
  have e12 := shlN (a := lf) (k := 12) (by decide) (by omega)
  have eh := hdr_or_all l hl lf hlf
  have s8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have s12 : (12#64 : Word).toNat % 64 = 12 := rfl
  rw [hR] at h27 hm ⊢
  have q : ∀ n : Nat, n < 0x5000 → (BitVec.ofNat 64 (16775792 + 128 * l + 56) = BitVec.ofNat 64 n) = False := fun n hn => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have q' : ∀ n : Nat, n < 0x5000 → (BitVec.ofNat 64 n = BitVec.ofNat 64 (16775792 + 128 * l + 56)) = False := fun n hn => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have ac : accessValid (BitVec.ofNat 64 (16775792 + 128 * l + 56)) 8 = true := accN0 (by omega) (by omega)
  have hs := symRun_sound hub codeAt_SG_hs_ub s hpc (by
    ev [hub.res, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh]
    simp [q, q', ac]
    try decide)
  refine ⟨_, hs, by ev [hub.res]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp [SKIP_K]
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · have k : ∀ n : Nat, 0x4900 ≤ n → n < 0x49b8 → a ≠ BitVec.ofNat 64 n := ha
    ev [hub.res, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]
    simp [k]

/-- Shared tail `CODE_hs_again[11..17]` + `hash_merge_m[10..11]` (`hdr_go`): writes header, tree, and zero padding to `ADDR_HBUF` and enters `hash64_go`. -/
theorem hdrGo_run {s : MachineState} {l tr lf : Nat} (hpc : s.pc = SG_PC_hs_again + 44#64) (hgp : s.getReg .x3 = 0x1000#64)
    (hl : l < 4) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tr)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = SG_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) ∧
      t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)) = BitVec.ofNat 64 (4 + l * 2 ^ 8 + lf * 2 ^ 12) ∧
      t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 1)) = BitVec.ofNat 64 tr ∧
      t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 6)) = 0#64 ∧
      t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 7)) = 0#64 ∧
      RegsPreserved [.x6, .x7] s t ∧ MemEqOutside [(0x1000, 0x1010), (0x1030, 0x1040)] s t := by
  have hc : CodeAt signImage (SG_PC_hs_again + 44#64) ((CODE_hs_again.drop 11).take 7) := CodeAt.sub codeAt_SG_hs_again 11 7 (by decide)
  have hc2 : CodeAt signImage (SG_PC_hash_merge_m + 40#64) ((CODE_hash_merge_m.drop 10).take 2) := CodeAt.sub codeAt_SG_hash_merge_m 10 2 (by decide)
  have e8 := shlN (a := l) (k := 8) (by decide) (by omega)
  have e12 := shlN (a := lf) (k := 12) (by decide) (by omega)
  have eh := hdr_or_all l hl lf hlf
  have s8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have s12 : (12#64 : Word).toNat % 64 = 12 := rfl
  have st1 : Steps signImage s 7 7 (hdrGo.res.toState s) := symRun_sound hdrGo hc s hpc (by ev [hdrGo.res, hgp]; decide)
  have p1 : (hdrGo.res.toState s).pc = SG_PC_hash_merge_m + 40#64 := by simp only [Result.toState_pc, hdrGo.res, E.eval]; decide
  have r1 : RegsPreserved [.x6, .x7] s (hdrGo.res.toState s) := SymState.regsPreserved rfl s _
  have st2 : Steps signImage (hdrGo.res.toState s) 2 2 (hdrPad.res.toState (hdrGo.res.toState s)) :=
    symRun_sound hdrPad hc2 (hdrGo.res.toState s) p1 (by ev [hdrPad.res, r1 .x3 (by decide), hgp]; decide)
  have r2 : RegsPreserved [] (hdrGo.res.toState s) (hdrPad.res.toState (hdrGo.res.toState s)) := SymState.regsPreserved rfl _ _
  refine ⟨_, st1.trans st2, by simp only [Result.toState_pc, hdrPad.res, E.eval]; decide, ?_, ?_, ?_, ?_,
    r1.trans r2 (fun _ h => h) (by decide), fun a ha => ?_⟩
  · ev [hdrPad.res, hdrGo.res, r1 .x3 (by decide), hgp, h20, h21, h22, s8, s12, e8, e12, eh, ADDR_HBUF]; simp
  · ev [hdrPad.res, hdrGo.res, r1 .x3 (by decide), hgp, h20, h21, h22, s8, s12, e8, e12, eh, ADDR_HBUF]; simp
  · ev [hdrPad.res, r1 .x3 (by decide), hgp, ADDR_HBUF]; simp
  · ev [hdrPad.res, r1 .x3 (by decide), hgp, ADDR_HBUF]; simp
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    have h0 : a ≠ 0x1000#64 := fun e => by subst e; simp at ha
    have h1 : a ≠ 0x1008#64 := fun e => by subst e; simp at ha
    have h6 : a ≠ 0x1030#64 := fun e => by subst e; simp at ha
    have h7 : a ≠ 0x1038#64 := fun e => by subst e; simp at ha
    ev [hdrPad.res, hdrGo.res, r1 .x3 (by decide), hgp, h0, h1, h6, h7]; simp [h0, h1, h6, h7]

/-- The sibling leaf goes to the frame. -/
theorem b6_run {s : MachineState} {nd : Node} {F : Nat} (hpc : s.pc = hsP 59) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = hsP 62 ∧ NodeAt t (BitVec.ofNat 64 (F + 168)) nd ∧ RegsPreserved [] s t ∧ MemEqOutside [(F + 168, F + 192)] s t := by
  have q : ∀ i j : Nat, i < 200 → j < 200 → i ≠ j → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj h => ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨_, hs_steps 59 3 b6 (by decide) s hpc ?_, by simp only [Result.toState_pc, b6.res, E.eval]; decide, ⟨?_, ?_, ?_⟩,
    SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b6.res, h2, hn.1, hn.2.1, hn.2.2, Nat.add_assoc, Nat.reduceAdd]
  · exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · simp [q]
  · simp [q]
  · simp
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

theorem b6a_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 62) (hl : l < 4) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = SG_PC_divmod_128_64 ∧ t.getReg .x1 = hsP 64 ∧ t.getReg .x12 = BitVec.ofNat 64 (htCarryT l) ∧
      RegsPreserved [.x1, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m3 := mv.T
  simp only [bv_ofNat_add] at m3
  refine ⟨_, hs_steps 62 2 b6a (by decide) s hpc ?_, by simp only [Result.toState_pc, b6a.res, E.eval], rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b6a.res, h27]; exact accN0 (by omega) (by omega)
  · ev [b6a.res, h27, m3]

/-- Store of the quotient. Round 0 goes to the repeated message call, the others to the tree below. -/
theorem b7_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 64) (hgp : s.getReg .x3 = 0x1000#64) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, Steps signImage s 6 6 t ∧ t.pc = (if l = 0 then hsP 110 else hsP 70) ∧ t.getReg .x8 = s.getReg .x12 ∧ t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l)) = s.getReg .x10 ∧
      t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l + 8)) = s.getReg .x11 ∧ RegsPreserved [.x5, .x6, .x8] s t ∧ MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16)] s t := by
  have e4 := shlN (a := l) (k := 4) (by decide) (by omega)
  have a0 : 4096 + l * 2 ^ 4 + 160 = 0x10a0 + 16 * l := by omega
  have a1 : 4096 + l * 2 ^ 4 + 168 = 0x10a0 + 16 * l + 8 := by omega
  refine ⟨_, hs_steps 64 6 b7 (by decide) s hpc ?_, ?_, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b7.res, hgp, h20, sh4, e4, a0, a1, beq_iff_eq]
  · exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · by_cases h : l = 0
    · rw [if_pos h, if_pos (by rw [h])]; decide
    · rw [if_neg h, if_neg (ofNat_ne (by omega) (by decide) h)]; decide
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

end ShrincsGolfCandidate.S2769.Machine.HtS
