import ShrincsGolfCandidate.Match.Machine.HtVerChains

/-! # `ht_verify`: counter hash, digits and lowest path node of one layer -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

shrincs_block b16a := symRun { noAlias := true } (sl 2 10) (pcv 2) 60
shrincs_block b16b := symRun { noAlias := true } (sl 12 10) (pcv 12) 60
shrincs_block bHmm := symRun { noAlias := true } (CODE_hash_merge_m.take 12) VF_PC_hash_merge_m 30
shrincs_block b65 := symRun { noAlias := true } (sl 22 7) (pcv 22) 60
shrincs_block b72 := symRun { noAlias := true } (sl 29 2) (pcv 29) 60
shrincs_block b74 := symRun { noAlias := true } (sl 31 16) (pcv 31) 60
shrincs_block b91 := symRun { noAlias := true } (sl 47 5) (pcv 47) 60

/-! ### Numbers -/

theorem hdr_wots (l lf ctr : Nat) (a b : Node) (hl : l < 16) (hlf : lf < 4096) (hc : ctr < 2 ^ 24) :
    ((((((BitVec.ofNat 64 l <<< 8) ||| 4#64) ||| (BitVec.ofNat 64 lf <<< 12)) ||| (BitVec.ofNat 64 ctr <<< 24)) ||| (BitVec.ofNat 64 (nodeHiBit a) <<< 48)) |||
        (BitVec.ofNat 64 (nodeHiBit b) <<< 49)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49) := by
  rw [BitVec.or_comm (BitVec.ofNat 64 l <<< 8) 4#64]
  have h1 := nodeHiBit_lt2 a
  have h2 := nodeHiBit_lt2 b
  rw [bv_or_shift_eq_add (a := 4) (by decide) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (by omega) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]

theorem tree_shr (q : HTPos) (l : Nat) (hl : l < 4) :
    BitVec.ofNat 64 q.nat >>> ((BitVec.ofNat 64 (htHeight l) + BitVec.ofNat 64 (htBitOffset l)).toNat % 64) = BitVec.ofNat 64 (htTree l q.nat) := by
  have h := posNat_lt q
  rw [show (BitVec.ofNat 64 (htHeight l) + BitVec.ofNat 64 (htBitOffset l)).toNat % 64 = htBitOffset l + htHeight l by interval_cases l <;> decide,
    bv_shr_ofNat_eq _ _ (by omega)]
  rfl

theorem hWotsX_words (a : BitVec 256) : hWotsX a = (a.extractLsb' 0 64).toNat + (a.extractLsb' 64 64).toNat * 2 ^ 64 + (a.extractLsb' 128 64).toNat % 2 ^ 16 * 2 ^ 128 := by
  simp only [hWotsX, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem small_consts : ∀ l < 4, K_HIT_144 * htCarryT l < 2 ^ 64 ∧ htCarryT l < 2 ^ 64 ∧ 0 < htCarryT l ∧ htMaxCtr l ≤ 2 ^ 24 ∧
    htAuth0HiRadix l * 2 ^ 104 * htCarryT l ≤ 2 ^ 128 ∧ 2 ^ 80 ≤ N_HTX l := by decide +kernel

theorem carried_fit {l rem c : Nat} (hl : l < 4) (hr : rem < htAuth0HiRadix l * 2 ^ 104) (hc : c < htCarryT l) : rem * htCarryT l + c < 2 ^ 128 := by
  obtain ⟨_, _, _, _, h, _⟩ := small_consts l hl
  have h1 : (rem + 1) * htCarryT l ≤ htAuth0HiRadix l * 2 ^ 104 * htCarryT l := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul] at h1
  omega

/-! ### The counter hash -/

abbrev headClob : List Reg := callerClob ++ [.x9, .x18, .x19]

/-- Counter of layer `l`, as in `verifyLayerM`. -/
def ctrAt (sg : ParsedSig) (l : Nat) : Nat := if h : l < 4 then sg.ctr ⟨l, h⟩ else 0

theorem sp_word (a : Nat) : BitVec.ofNat 64 (spn s0) + BitVec.ofNat 64 a = BitVec.ofNat 64 (spn s0 + a) := bv_ofNat_add _ _

theorem hdr_wots0_hi (l lf ctr : Nat) (a b : Node) (hl : l < 16) (hlf : lf < 4096) (hc : ctr < 2 ^ 24)
    (ha : nodeHiBit a = 0) (hb : nodeHiBit b = 0) :
    ((((BitVec.ofNat 64 l <<< 8) ||| 4#64) ||| (BitVec.ofNat 64 lf <<< 12)) ||| (BitVec.ofNat 64 ctr <<< 24)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
        nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49) := by
  have h := hdr_wots l lf ctr a b hl hlf hc
  rw [ha, hb] at h ⊢
  simpa using h

private theorem head_hmm (u : MachineState) (hpc : u.pc = VF_PC_hash_merge_m) (h3 : u.getReg .x3 = 0x1000#64)
    (w0v w1v w2v w3v w4v w5v : Word) (h10 : u.getReg .x10 = w0v) (h11 : u.getReg .x11 = w1v) (h12 : u.getReg .x12 = w2v)
    (h13 : u.getReg .x13 = w3v) (h14 : u.getReg .x14 = 0#64) (h15 : u.getReg .x15 = w4v) (h16 : u.getReg .x16 = w5v) (h17 : u.getReg .x17 = 0#64) :
    ∃ v, Steps verifyImage u 12 12 v ∧ v.pc = VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) ∧
      RegsPreserved [.x7] u v ∧ MemEqOutside [(0x1000, 0x1060)] u v ∧
      (∀ j < 8, v.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) =
        (fun j => match j with
          | 0 => w0v | 1 => w1v | 2 => w2v | 3 => w3v | 4 => w4v | 5 => w5v | _ => 0#64) j) := by
  have sHmm := symRun_sound bHmm (by have h := CodeAt.sub codeAt_VF_hash_merge_m 0 12 (by decide); rwa [show VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 0) = VF_PC_hash_merge_m from BitVec.add_zero _] at h) u hpc (by
    simp only [Result.obligs, bHmm.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h3]; decide)
  have rHmm : RegsPreserved [.x7] u (bHmm.res.toState u) := SymState.regsPreserved rfl u _
  have mHmm : MemEqOutside [(0x1000, 0x1060)] u (bHmm.res.toState u) := fun a ha => by
    have h := ha (0x1000, 0x1060) (by simp)
    apply memEval_eq_of_ne
    simp only [bHmm.res, List.forall_mem_cons, Addr.eval, E.eval, h3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; revert h; decide)
  have pHmm : (bHmm.res.toState u).pc = VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) := rfl
  have w0 : (bHmm.res.toState u).getMem 4096#64 = w0v := by
    simp only [Result.toState, SymState.toState_getMem, bHmm.res, memEval, Addr.eval, E.eval, BinOp.eval, h3, h10, h14, h17]
    simp
  have wm : (bHmm.res.toState u).getMem 4104#64 = w1v ∧ (bHmm.res.toState u).getMem 4112#64 = w2v ∧
      (bHmm.res.toState u).getMem 4120#64 = w3v ∧ (bHmm.res.toState u).getMem 4128#64 = w4v ∧ (bHmm.res.toState u).getMem 4136#64 = w5v ∧
      (bHmm.res.toState u).getMem 4144#64 = 0#64 ∧ (bHmm.res.toState u).getMem 4152#64 = 0#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Result.toState, SymState.toState_getMem, bHmm.res, memEval, Addr.eval, E.eval, h3, h11, h12, h13, h15, h16]
  refine ⟨bHmm.res.toState u, sHmm, pHmm, rHmm, mHmm, fun j hj => ?_⟩
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := wm
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [w0, w1, w2, w3, w4, w5, w6, w7]

theorem head_hash (V : Env s0 gd p authTop) {s : MachineState} {l : Nat} {msg : Node × Node} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 2)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0)) (hx3 : s.getReg .x3 = 0x1000#64) (hx4 : s.getReg .x4 = 0x1000000#64) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l)
    (h1 : NodeRegs s .x12 .x13 .x14 msg.1) (h2 : NodeRegs s .x15 .x16 .x17 msg.2) (hhi1 : nodeHiBit msg.1 = 0) (hhi2 : nodeHiBit msg.2 = 0) :
    SimRun verifyImage s (hQuery (wireHWots l (htTree l gd.pos.nat) (gd.pos.leafAt l) (ctrAt p l) msg.1 msg.2)) 38 (fun t a c =>
      t.pc = pcv 22 ∧ HoutAt t a ∧ LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧ t.getReg .x12 = BitVec.ofNat 64 0x1040 ∧ RegsPreserved headClob s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 37 1) := by
  have hsp := V.spn_spec
  have hctr : ctrAt p l < 2 ^ 24 := by
    unfold ctrAt; rw [dif_pos hl]; exact lt_of_lt_of_le (V.enc.1 ⟨l, hl⟩) (small_consts l hl).2.2.2.1
  obtain ⟨_, _, _, _, _, hN, _⟩ := htL_le l hl
  have hlf : gd.pos.leafAt l < 1024 := by
    have : gd.pos.leafAt l < htN l := by
      interval_cases l
      exacts [gd.pos.lf0.isLt, gd.pos.lf1.isLt, gd.pos.lf2.isLt, gd.pos.lf3.isLt]
    omega
  have k7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have k3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have k8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have k12 : (12#64 : Word).toNat % 64 = 12 := rfl
  have k24 : (24#64 : Word).toNat % 64 = 24 := rfl
  have a0 : 16775792#64 + BitVec.ofNat 64 l <<< 7 = BitVec.ofNat 64 (0xfffa70 + 128 * l) := by interval_cases l <;> rfl
  have a2 : BitVec.ofNat 64 (0xfffa70 + 128 * l) + 16#64 = BitVec.ofNat 64 (0xfffa70 + 128 * l + 8 * 2) := by interval_cases l <;> rfl
  have aL : 0x1000#64 + BitVec.ofNat 64 l <<< 3 + 232#64 = BitVec.ofNat 64 (0x10e8 + 8 * l) := by interval_cases l <;> rfl
  have aC : 0x1000#64 + BitVec.ofNat 64 l <<< 3 + 112#64 = BitVec.ofNat 64 (0x1070 + 8 * l) := by interval_cases l <;> rfl
  have a4 : (0x1000000#64 : Word) + 18446744073709550192#64 = 16775792#64 := rfl
  have aP : (0x1000#64 : Word) + 224#64 = 4320#64 := rfl
  have g0 := V.row hF hl 0 (by decide)
  have g2 := V.row hF hl 2 (by decide)
  have gP : s.getMem 4320#64 = BitVec.ofNat 64 gd.pos.nat := (V.get hF 0x10e0 (by unfold Saf; omega)).trans V.dig.pos
  have gL : s.getMem (BitVec.ofNat 64 (0x10e8 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l) := by
    rw [V.get hF _ (by unfold Saf; omega), ← V.dig.leaf l hl]
    exact congrArg _ (by interval_cases l <;> rfl)
  have gC : s.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (ctrAt p l) := by
    rw [V.get hF _ (by unfold Saf; omega)]
    unfold ctrAt; rw [dif_pos hl, ← V.sig.ctr ⟨l, hl⟩]
    exact congrArg _ (bv_ofNat_add 0x1070 (8 * l)).symm
  have vv : ∀ n, n % 8 = 0 → n + 8 ≤ 0x1000000 → accessValid (BitVec.ofNat 64 n) 8 = true := fun n => ofNat_valid
  have n1 : s.getReg .x12 = nodeLo0 msg.1 := h1.1
  have n2 : s.getReg .x13 = nodeLo1 msg.1 := h1.2.1
  have n3 : s.getReg .x14 = 0#64 := by rw [h1.2.2, hhi1]
  have n4 : s.getReg .x15 = nodeLo0 msg.2 := h2.1
  have n5 : s.getReg .x16 = nodeLo1 msg.2 := h2.2.1
  have n6 : s.getReg .x17 = 0#64 := by rw [h2.2.2, hhi2]
  have s1a := stp b16a (by decide) s hpc (by
    simp only [Result.obligs, b16a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3, hx4, hx8, k7, k3, a4, aP, a0, a2, BitVec.add_zero]
    exact ⟨vv _ (by omega) (by omega), vv _ (by omega) (by omega), by decide⟩)
  have r1a : RegsPreserved headClob s (b16a.res.toState s) := SymState.regsPreserved rfl s _
  have m1a : ∀ a, (b16a.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have t9 : (b16a.res.toState s).getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l) := by
    simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval, BinOp.eval, hx4, hx8, k7, a4, a0]
  have t18 : (b16a.res.toState s).getReg .x18 = BitVec.ofNat 64 (htTree l gd.pos.nat) := by
    rw [← tree_shr gd.pos l hl]
    simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval, BinOp.eval, hx3, hx4, hx8, k7, a4, aP, a0, a2, gP, g2]
    rw [show s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l)) = BitVec.ofNat 64 (htHeight l) from g0]
    rfl
  have t5 : (b16a.res.toState s).getReg .x5 = 0x1000#64 + BitVec.ofNat 64 l <<< 3 := by
    simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval, BinOp.eval, hx3, hx8, k3]
  have t2 : (b16a.res.toState s).getReg .x2 = BitVec.ofNat 64 (spn s0) := (r1a .x2 (by decide)).trans hx2
  have t3 : (b16a.res.toState s).getReg .x3 = 0x1000#64 := (r1a .x3 (by decide)).trans hx3
  have t8 : (b16a.res.toState s).getReg .x8 = BitVec.ofNat 64 l := (r1a .x8 (by decide)).trans hx8
  have t12 : (b16a.res.toState s).getReg .x12 = nodeLo0 msg.1 := (by simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval]; exact n1)
  have t13 : (b16a.res.toState s).getReg .x13 = nodeLo1 msg.1 := (by simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval]; exact n2)
  have t14 : (b16a.res.toState s).getReg .x14 = 0#64 := (by simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval]; exact n3)
  have t15 : (b16a.res.toState s).getReg .x15 = nodeLo0 msg.2 := (by simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval]; exact n4)
  have t16 : (b16a.res.toState s).getReg .x16 = nodeLo1 msg.2 := (by simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval]; exact n5)
  have t17 : (b16a.res.toState s).getReg .x17 = 0#64 := (by simp only [Result.toState, SymState.toState_getReg, b16a.res, RegFile.get, E.eval]; exact n6)
  have tp : (b16a.res.toState s).pc = pcv 12 := rfl
  generalize b16a.res.toState s = s' at *
  have s1b := stp b16b (by decide) s' tp (by
    simp only [Result.obligs, b16b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, t5, aL, aC]
    exact ⟨vv _ (by omega) (by omega), vv _ (by omega) (by omega)⟩)
  have r1b : RegsPreserved headClob s' (b16b.res.toState s') := SymState.regsPreserved rfl s' _
  have m1b : ∀ a, (b16b.res.toState s').getMem a = s'.getMem a := SymState.memEq_of_nil rfl s' _
  have s1 := s1a.trans s1b
  have r1 : RegsPreserved headClob s (b16b.res.toState s') := r1a.trans r1b (fun _ h => h) (fun _ h => h)
  have m1 : ∀ a, (b16b.res.toState s').getMem a = s.getMem a := fun a => (m1b a).trans (m1a a)
  have u9 : (b16b.res.toState s').getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t9
  have u18 : (b16b.res.toState s').getReg .x18 = BitVec.ofNat 64 (htTree l gd.pos.nat) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t18
  have u19 : (b16b.res.toState s').getReg .x19 = BitVec.ofNat 64 (gd.pos.leafAt l) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval, BinOp.eval, t5, aL, m1a, gL]
  have u10a : (b16b.res.toState s').getReg .x10 = ((((BitVec.ofNat 64 l <<< 8) ||| 4#64) ||| (BitVec.ofNat 64 (gd.pos.leafAt l) <<< 12)) ||| (BitVec.ofNat 64 (ctrAt p l) <<< 24)) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval, BinOp.eval, t8, t5, aL, aC, m1a, gL, gC, k8, k12, k24]
  have u10 : (b16b.res.toState s').getReg .x10 = BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (gd.pos.leafAt l % 4096) * 2 ^ 12 + (ctrAt p l % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49) :=
    u10a.trans (hdr_wots0_hi l (gd.pos.leafAt l) (ctrAt p l) msg.1 msg.2 (by omega) (by omega) hctr hhi1 hhi2)
  have u11 : (b16b.res.toState s').getReg .x11 = BitVec.ofNat 64 (htTree l gd.pos.nat) := by
    simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval, t18]
  have u12 : (b16b.res.toState s').getReg .x12 = nodeLo0 msg.1 := (by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t12)
  have u13 : (b16b.res.toState s').getReg .x13 = nodeLo1 msg.1 := (by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t13)
  have u14 : (b16b.res.toState s').getReg .x14 = 0#64 := (by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t14)
  have u15 : (b16b.res.toState s').getReg .x15 = nodeLo0 msg.2 := (by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t15)
  have u16 : (b16b.res.toState s').getReg .x16 = nodeLo1 msg.2 := (by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t16)
  have u17 : (b16b.res.toState s').getReg .x17 = 0#64 := (by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]; exact t17)
  have u2 : (b16b.res.toState s').getReg .x2 = BitVec.ofNat 64 (spn s0) := (r1b .x2 (by decide)).trans t2
  have u3 : (b16b.res.toState s').getReg .x3 = 0x1000#64 := (r1b .x3 (by decide)).trans t3
  have u8 : (b16b.res.toState s').getReg .x8 = BitVec.ofNat 64 l := (r1b .x8 (by decide)).trans t8
  have p1 : (b16b.res.toState s').pc = VF_PC_hash_merge_m := by simp only [Result.toState_pc, b16b.res, E.eval]
  have ura : (b16b.res.toState s').getReg .x1 = pcv 22 := by simp only [Result.toState, SymState.toState_getReg, b16b.res, RegFile.get, E.eval]
  generalize b16b.res.toState s' = u at *
  obtain ⟨v, sHmm, pHmm, rHmm, mHmm, hw⟩ := head_hmm u p1 u3 _ _ _ _ _ _ u10 u11 u12 u13 u14 u15 u16 u17
  have v1 : v.getReg .x1 = pcv 22 := (rHmm .x1 (by decide)).trans ura
  have v2 : v.getReg .x2 = BitVec.ofNat 64 (spn s0) := (rHmm .x2 (by decide)).trans u2
  have v3 : v.getReg .x3 = 0x1000#64 := (rHmm .x3 (by decide)).trans u3
  have v8 : v.getReg .x8 = BitVec.ofNat 64 l := (rHmm .x8 (by decide)).trans u8
  have v9 : v.getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l) := (rHmm .x9 (by decide)).trans u9
  have v18 : v.getReg .x18 = BitVec.ofNat 64 (htTree l gd.pos.nat) := (rHmm .x18 (by decide)).trans u18
  have v19 : v.getReg .x19 = BitVec.ofNat 64 (gd.pos.leafAt l) := (rHmm .x19 (by decide)).trans u19
  have hh := hash64Go_spec codeAt_VF_hash_merge_m v pHmm v3 _ hw
  refine (simPre (s1.trans sHmm) hh (Q := _) ?_).conseq (by simp only [b16a.res, b16b.res]; decide) (fun _ _ _ h _ => h)
  rintro t a c ⟨h1, -, -, -, h12, ha0, ha1, ha2, ha3, h3, h4, rfl⟩
  refine ⟨by rw [h1, v1]; decide, fun j hj => ?_,
    ⟨(h3 .x2 (by decide)).trans v2, (h3 .x3 (by decide)).trans v3, (h3 .x8 (by decide)).trans v8, (h3 .x9 (by decide)).trans v9, (h3 .x18 (by decide)).trans v18, (h3 .x19 (by decide)).trans v19⟩,
    h12, (r1.trans rHmm (fun _ h => h) (by decide)).trans h3 (fun _ h => h) (by decide),
    fun a ha => (h4 a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; have := ha (0x1000, 0x1060) (by simp); simp only at this ⊢; omega)).trans ((mHmm a ha).trans (m1 a)),
    costMono (costAdd (costSteps _ _) (show Cost ⟨6, 5 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩ 5 1 by simp [Cost]; omega)) (by simp only [b16a.res, b16b.res]; decide) (by decide)⟩
  interval_cases j
  · simpa using ha0
  · exact ha1
  · exact ha2
  · exact ha3

/-! ### The answer -/

/-- Sibling leaf in memory, with no bits to copy. -/
def A0 (t : MachineState) (nd : Node) : Prop := t.getMem (BitVec.ofNat 64 0x1360) = nodeLo0 nd ∧ t.getMem (BitVec.ofNat 64 0x1368) = nodeLo1 nd ∧
  t.getMem (BitVec.ofNat 64 0x1378) = 0#64 ∧ nodeHiBit nd = 0

theorem node_words {V : Nat} (h : V < 2 ^ 128) : nodeLo0 (BitVec.ofNat 129 V) = BitVec.ofNat 64 (V % 2 ^ 64) ∧ nodeLo1 (BitVec.ofNat 129 V) = BitVec.ofNat 64 (V / 2 ^ 64) ∧
    nodeHiBit (BitVec.ofNat 129 V) = 0 := by
  have hn : (BitVec.ofNat 129 V).toNat = V := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [nodeLo0, BitVec.extractLsb'_toNat, hn, BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.mod_mod]
  · rw [nodeLo1, BitVec.extractLsb'_toNat, hn, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  · rw [nodeHiBit, BitVec.getLsbD, Nat.testBit_lt_two_pow (by rw [hn]; omega)]; rfl

/-- The range check of the sibling leaf. -/
theorem hi_lt {V : Nat} (h : V < 2 ^ 128) : (BitVec.ofNat 64 (V / 2 ^ 64) >>> 56).ult 135#64 = decide (V < MERKLE_RADIX) := by
  rw [bv_shr_ofNat_eq _ _ (by omega), bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (135#64 : Word).toNat = 135 from rfl, show MERKLE_RADIX = 135 * 2 ^ 120 from rfl]
  refine decide_eq_decide.2 ?_
  omega

/-- Digits and sibling leaf. -/
def headO (sg : ParsedSig) (l : Nat) (a : BitVec 256) : Option (List Nat × Node) :=
  match decodeHWots l a with
  | none => none
  | some (ds, c) => match auth0Join l (sg.carried l) c with
    | none => none
    | some nd => some (ds, nd)

abbrev hdRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (spn s0 - 48, spn s0)]

theorem head_ans (V : Env s0 gd p authTop) {s : MachineState} {l tree lf : Nat} {a : BitVec 256} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 22) (hA : HoutAt s a)
    (hR : LR s0 l tree lf s) (hx12 : s.getReg .x12 = BitVec.ofNat 64 0x1040) :
    ∃ t n cyc, n ≤ 11556 ∧ cyc ≤ 12130 ∧ Steps verifyImage s n cyc t ∧ RegsPreserved callerClob s t ∧ MemEqOutside (hdRng s0) s t ∧
      match headO p l a with
      | none => t.pc = 0x10f0#64
      | some (ds, nd) => t.pc = pcv 52 ∧ WotsOK l ds ∧ WDigs t ds (htL l) ∧ A0 t nd := by
  have hid : ∀ r ∈ callerClob, r ∈ callerClob := fun _ h => h
  have hsp := V.spn_spec
  obtain ⟨c1, c2, c3, _, _, c6⟩ := small_consts l hl
  have hNp := nHtx_pos l
  have hrow : ∀ i < 16, s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by
    rw [bv_ofNat_add]; exact V.row hF hl i hi
  have hval : ∀ i < 16, accessValid (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  -- division
  have s1 := stp b65 (by decide) s hpc (by
    simp only [Result.obligs, b65.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hR.x9, hx12, and_true]
    exact ⟨hval 11 (by decide), hval 10 (by decide), hval 9 (by decide), by decide, by decide, by decide⟩)
  have r1 : RegsPreserved callerClob s (b65.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b65.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u10 : (b65.res.toState s).getReg .x10 = a.extractLsb' 0 64 := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, hx12]; simpa using hA 0 (by decide)
  have u11 : (b65.res.toState s).getReg .x11 = a.extractLsb' 64 64 := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hx12]; exact hA 1 (by decide)
  have u12 : (b65.res.toState s).getReg .x12 = a.extractLsb' 128 64 := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hx12]; exact hA 2 (by decide)
  have u13 : (b65.res.toState s).getReg .x13 = BitVec.ofNat 64 (N_HTX l % 2 ^ 64) := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hR.x9]; exact hrow 9 (by decide)
  have u14 : (b65.res.toState s).getReg .x14 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hR.x9]; exact hrow 10 (by decide)
  have u15 : (b65.res.toState s).getReg .x15 = BitVec.ofNat 64 (htBarrettM l) := by
    simp only [Result.toState, SymState.toState_getReg, b65.res, RegFile.get, E.eval, BinOp.eval, hR.x9]; exact hrow 11 (by decide)
  have p1 : (b65.res.toState s).pc = VF_PC_divmod_144_nhtx := rfl
  have l1 : (b65.res.toState s).getReg .x1 = pcv 29 := rfl
  generalize b65.res.toState s = u at *
  obtain ⟨v, k2, y2, hk2, hy2, s2, p2, v10, v11, v12, r2, m2⟩ := divmod144_spec codeAt_VF_divmod_144_nhtx u p1 l _ _ _ u10 u11 u12 u13 u14 u15
  rw [← hWotsX_words] at v10 v11 v12
  have hX : hWotsX a < 2 ^ 144 := (a.extractLsb' 0 144).isLt
  have hQ : hWotsX a / N_HTX l < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    have := Nat.mul_le_mul_right (2 ^ 64) c6
    omega)
  have hdec : hWotsX a < K_HIT_144 * htCarryT l * N_HTX l ↔ hWotsX a / N_HTX l < K_HIT_144 * htCarryT l := (Nat.div_lt_iff_lt_mul hNp).symm
  have hrk : hWotsX a % N_HTX l < N_HTX l := Nat.mod_lt _ hNp
  unfold headO decodeHWots
  simp only [hdec]
  generalize hWotsX a / N_HTX l = Q at *
  generalize hWotsX a % N_HTX l = rk at *
  have rv : RegsPreserved callerClob s v := r1.trans r2 hid (by decide)
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have v9 := (rv .x9 (by decide)).trans hR.x9
  -- range check
  have s3 := stp b72 (by decide) v (by rw [p2, l1]; decide) (by
    simp only [Result.obligs, b72.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v9, and_true]; exact hval 8 (by decide))
  have p3 : (b72.res.toState v).pc = if Q < K_HIT_144 * htCarryT l then pcv 31 else 0x10f0#64 := by
    simp only [Result.toState, SymState.toState_pc, b72.res, E.eval, BinOp.eval, CmpOp.eval, v9, v10, mv]
    rw [show s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + 64#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l) from hrow 8 (by decide), bv_uge_eq,
      bv_ofNat_toNat_of_lt c1, bv_ofNat_toNat_of_lt hQ]
    simp only [decide_eq_true_eq]
    by_cases h : Q < K_HIT_144 * htCarryT l
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]
  have r3 : RegsPreserved callerClob s (b72.res.toState v) := rv.trans (SymState.regsPreserved (clob := callerClob) rfl v _) hid hid
  have m3 : ∀ a, (b72.res.toState v).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have w10 : (b72.res.toState v).getReg .x10 = BitVec.ofNat 64 Q := v10
  have w11 : (b72.res.toState v).getReg .x11 = BitVec.ofNat 64 rk := by
    refine (show _ = v.getReg .x11 from rfl).trans (v11.trans ?_)
    apply BitVec.eq_of_toNat_eq; simp
  have w12 : (b72.res.toState v).getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := v12
  have s123 := (s1.trans s2).trans s3
  generalize b72.res.toState v = w at *
  by_cases h1 : Q < K_HIT_144 * htCarryT l
  swap
  · rw [if_neg h1] at p3
    simp only [if_neg h1]
    exact ⟨w, _, _, by change 7 + k2 + 2 ≤ _; omega, by change 7 + y2 + 2 ≤ _; omega, s123, r3, fun a _ => m3 a, p3⟩
  rw [if_pos h1] at p3
  simp only [if_pos h1]
  -- lowest path node
  have hcl : Q % htCarryT l < htCarryT l := Nat.mod_lt _ c3
  have hrem : p.carried l < htAuth0HiRadix l * 2 ^ 104 := by
    rw [ParsedSig.carried, dif_pos hl]
    exact V.enc.2.2.2.1 ⟨l, hl⟩
  have hfit := carried_fit hl hrem hcl
  obtain ⟨f1, f2, -, -⟩ := u128_mul_add_merkle c2 (hcl.trans c2) hfit
  have hcar := V.sig.carried l hl
  have k4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have aR : 0x1000#64 + BitVec.ofNat 64 l <<< 4 + 160#64 = BitVec.ofNat 64 (0x10a0 + 16 * l) := by interval_cases l <;> rfl
  have aR8 : 0x1000#64 + BitVec.ofNat 64 l <<< 4 + 168#64 = BitVec.ofNat 64 (0x10a8 + 16 * l) := by interval_cases l <;> rfl
  have md : ∀ x, BitVec.ofNat 64 (x % 2 ^ 64) = BitVec.ofNat 64 x := fun x => by apply BitVec.eq_of_toNat_eq; simp
  have gR : w.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l)) = BitVec.ofNat 64 (p.carried l % 2 ^ 64) := by
    rw [m3, V.get hF _ (by unfold Saf; omega), md, ← hcar.1]; exact congrArg _ (by interval_cases l <;> rfl)
  have gR8 : w.getMem (BitVec.ofNat 64 (0x10a8 + 16 * l)) = BitVec.ofNat 64 (p.carried l / 2 ^ 64) := by
    rw [m3, V.get hF _ (by unfold Saf; omega), ← hcar.2]; exact congrArg _ (by interval_cases l <;> rfl)
  have w3 := (r3 .x3 (by decide)).trans hR.x3
  have w9 := (r3 .x9 (by decide)).trans hR.x9
  have w8 := (r3 .x8 (by decide)).trans hR.x8
  have gT : w.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + 48#64) = BitVec.ofNat 64 (htCarryT l) := (m3 _).trans (hrow 6 (by decide))
  have s4 := stp b74 (by decide) w p3 (by
    simp only [Result.obligs, b74.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, w3, w9, w8, k4, aR, aR8, and_true]
    exact ⟨ofNat_valid (by omega) (by omega), ofNat_valid (by omega) (by omega), hval 6 (by decide)⟩)
  have y30 : (b74.res.toState w).getReg .x30 = BitVec.ofNat 64 ((p.carried l * htCarryT l + Q % htCarryT l) % 2 ^ 64) := by
    rw [← f1]
    simp only [Result.toState, SymState.toState_getReg, b74.res, RegFile.get, E.eval, BinOp.eval, w3, w9, w8, w10, k4, aR, aR8, gR, gR8, gT, rv64_remu_ofNat Q _ hQ c3 c2]
  have y31 : (b74.res.toState w).getReg .x31 = BitVec.ofNat 64 ((p.carried l * htCarryT l + Q % htCarryT l) / 2 ^ 64) := by
    rw [← f2]
    simp only [Result.toState, SymState.toState_getReg, b74.res, RegFile.get, E.eval, BinOp.eval, w3, w9, w8, w10, k4, aR, aR8, gR, gR8, gT, rv64_remu_ofNat Q _ hQ c3 c2]
  have y3 : (b74.res.toState w).getReg .x3 = BitVec.ofNat 64 0x1000 := w3
  have p4 : (b74.res.toState w).pc = if p.carried l * htCarryT l + Q % htCarryT l < MERKLE_RADIX then pcv 47 else 0x10f0#64 := by
    have e : (b74.res.toState w).pc = if (!BitVec.ult ((b74.res.toState w).getReg .x31 >>> 56) 135#64) = true then 0x10f0#64 else pcv 47 := rfl
    rw [e, y31, hi_lt hfit]
    by_cases h : p.carried l * htCarryT l + Q % htCarryT l < MERKLE_RADIX
    · rw [if_pos h, decide_eq_true h]; rfl
    · rw [if_neg h, decide_eq_false h]; rfl
  have r4 : RegsPreserved callerClob s (b74.res.toState w) := r3.trans (SymState.regsPreserved (clob := callerClob) rfl w _) hid hid
  have m4 : ∀ a, (b74.res.toState w).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl w _ a).trans (m3 a)
  have x11 : (b74.res.toState w).getReg .x11 = BitVec.ofNat 64 rk := w11
  have x12 : (b74.res.toState w).getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := w12
  have s1234 := s123.trans s4
  unfold auth0Join
  generalize b74.res.toState w = z at *
  by_cases h2 : p.carried l * htCarryT l + Q % htCarryT l < MERKLE_RADIX
  swap
  · rw [if_neg h2] at p4
    simp only [if_neg (show ¬ p.carried l * htCarryT l + Q % htCarryT l < MERKLE_RADIX from h2)]
    exact ⟨z, _, _, by simp only [b65.res, b72.res, b74.res]; omega, by simp only [b65.res, b72.res, b74.res]; omega, s1234, r4, fun a _ => m4 a, p4⟩
  rw [if_pos h2] at p4
  simp only [if_pos (show p.carried l * htCarryT l + Q % htCarryT l < MERKLE_RADIX from h2)]
  obtain ⟨d0, d1, d2⟩ := node_words hfit
  -- digits
  have e1 : BitVec.ofNat 64 0x1000 + 864#64 = BitVec.ofNat 64 0x1360 := rfl
  have e2 : BitVec.ofNat 64 0x1000 + 872#64 = BitVec.ofNat 64 0x1368 := rfl
  have e3 : BitVec.ofNat 64 0x1000 + 888#64 = BitVec.ofNat 64 0x1378 := rfl
  have s5 := stp b91 (by decide) z p4 (by
    simp only [Result.obligs, b91.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, y3, e1, e2, e3, and_true]
    exact ⟨by decide, by decide, by decide⟩)
  have r5 : RegsPreserved callerClob s (b91.res.toState z) := r4.trans (SymState.regsPreserved (clob := callerClob) rfl z _) hid hid
  have m5 : MemEqOutside [(0x1360, 0x1380)] s (b91.res.toState z) := fun a ha => by
    have h := ha (0x1360, 0x1380) (by simp)
    rw [← m4]
    apply memEval_eq_of_ne
    simp only [b91.res, List.forall_mem_cons, Addr.eval, E.eval, y3, e1, e2, e3]
    refine ⟨?_, ?_, ?_, by simp⟩ <;> (rintro rfl; revert h; decide)
  have n5 : A0 (b91.res.toState z) (BitVec.ofNat 129 (p.carried l * htCarryT l + Q % htCarryT l)) := by
    unfold A0
    rw [d0, d1, ← y30, ← y31]
    refine ⟨?_, ?_, ?_, d2⟩ <;> simp [Result.toState, SymState.toState_getMem, b91.res, memEval, Addr.eval, E.eval, y3]
  have p5 : (b91.res.toState z).pc = VF_PC_divmod_128_64 + WOTS_unrank_wots := rfl
  have l5 : (b91.res.toState z).getReg .x1 = pcv 52 := rfl
  have x10 : (b91.res.toState z).getReg .x10 = BitVec.ofNat 64 (0xfffa70 + 128 * l) := (r4 .x9 (by decide)).trans hR.x9
  have x11' : (b91.res.toState z).getReg .x11 = BitVec.ofNat 64 rk := x11
  have x12' : (b91.res.toState z).getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := x12
  have x2 := (r5 .x2 (by decide)).trans hR.x2
  have s15 := s1234.trans s5
  generalize b91.res.toState z = y at *
  have hFy : Fr s0 y := hF.step m5 (by simp)
  have x2n : (y.getReg .x2).toNat = spn s0 := by rw [x2, bv_ofNat_toNat_of_lt (by omega)]
  have mn : (BitVec.ofNat 64 (0xfffa70 + 128 * l)).toNat = 0xfffa70 + 128 * l := bv_ofNat_toNat_of_lt (by omega)
  have hV := (htL_le l hl).2.2.2.2.2.2
  have hL := (htL_le l hl).1
  obtain ⟨t, k6, y6, hk6, hy6, s6, ⟨p6, r6, m6⟩, D⟩ := unrankWots_spec wotsAt_VF y p5 l rk (BitVec.ofNat 64 (0xfffa70 + 128 * l)) hl hrk
    (fun i hi => by
      rw [bv_ofNat_add, V.get hFy _ (by unfold Saf; omega), ← bv_ofNat_add]; exact V.ro.meta hl i hi)
    (by rw [mn]; omega) (by rw [mn, x2n]; omega) (by rw [mn]; unfold MEMORY_BYTES; omega)
    (fun k hk x hx => by
      have hdA : dpA l = 0x28000 ∨ dpA l = 0x10000 := by unfold dpA; split_ifs <;> simp
      rw [V.get hFy _ (by unfold Saf; omega)]; exact V.dp l hl k hk x hx)
    ⟨by rw [x2n]; omega, by rw [x2n]; omega, by rw [x2n]; unfold MEMORY_BYTES; omega⟩ ((r5 .x3 (by decide)).trans hR.x3) x10 x11' x12'
  have hst : stk y 48 = (spn s0 - 48, spn s0) := by unfold stk; rw [x2n]
  rw [hst] at m6
  refine ⟨t, _, _, ?_, ?_, s15.trans s6, r5.trans r6 hid hid, fun a ha => ?_, p6.trans (by rw [l5]; decide), Bud.unrankWots_ok hl hrk, D, ?_⟩
  · simp only [b65.res, b72.res, b74.res, b91.res]; omega
  · simp only [b65.res, b72.res, b74.res, b91.res]; omega
  · have q1 := ha (0x1260, 0x1310) (by simp)
    have q2 := ha (spn s0 - 48, spn s0) (by simp)
    rw [m6 a (by intro r hr; simp at hr; rcases hr with rfl | rfl
                 · simp only at q1 ⊢; omega
                 · exact q2), m5 a fun r hr => ha r (by simp at hr; simp [hr])]
  · have mq : ∀ n, 0x1360 ≤ n → n < 0x1380 → t.getMem (BitVec.ofNat 64 n) = y.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
      m6 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl <;> simp only <;> omega)
    exact ⟨(mq _ (by omega) (by omega)).trans n5.1, (mq _ (by omega) (by omega)).trans n5.2.1, (mq _ (by omega) (by omega)).trans n5.2.2.1, n5.2.2.2⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer
