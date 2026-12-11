import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame

/-! # Lane T2: straight-line blocks of the leaf loop of `ht_tree` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

def trA : List (BitVec 32) := ((treeC0.drop 12).drop 8).take 2
def trB : List (BitVec 32) := ((treeC0.drop 12).drop 10).take 5
def trC : List (BitVec 32) := ((treeC0.drop 12).drop 15).take 5
def trD : List (BitVec 32) := (treeC1.drop 0).take 1
def trE : List (BitVec 32) := (treeC1.drop 1).take 4
def trF : List (BitVec 32) := (treeC1.drop 5).take 2
def trG : List (BitVec 32) := (treeC1.drop 7).take 1
def trH : List (BitVec 32) := (treeC1.drop 8).take 7
def trR : List (BitVec 32) := (treeC2.drop 0).take 5
def trS : List (BitVec 32) := (treeC3.drop 0).take 13
shrincs_block trASym := symRun {} trA 0x1000#64 40
shrincs_block trBSym := symRun {} trB 0x1000#64 40
shrincs_block trCSym := symRun {} trC 0x1000#64 40
shrincs_block trDSym := symRun {} trD 0x1000#64 40
shrincs_block trESym := symRun {} trE 0x1000#64 40
shrincs_block trFSym := symRun {} trF 0x1000#64 40
shrincs_block trGSym := symRun {} trG 0x1000#64 40
shrincs_block trHSym := symRun {} trH 0x1000#64 40
shrincs_block trRSym := symRun {} trR 0x1000#64 40
shrincs_block trSSym := symRun { noAlias := true } trS 0x1000#64 40

/-- Registers that `ht_tree` keeps in its leaf loop: frame `F`, heap `H`, metadata row `M`, next leaf `i`. -/
structure TreeRegs (t : MachineState) (F l tree H M : Nat) (pr op : Word) (i : Nat) : Prop where
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r3 : t.getReg .x3 = 0x1000#64
  r8 : t.getReg .x8 = BitVec.ofNat 64 l
  r9 : t.getReg .x9 = BitVec.ofNat 64 tree
  r18 : t.getReg .x18 = BitVec.ofNat 64 H
  r19 : t.getReg .x19 = pr
  r20 : t.getReg .x20 = op
  r21 : t.getReg .x21 = BitVec.ofNat 64 M
  r22 : t.getReg .x22 = BitVec.ofNat 64 i

theorem TreeRegs.keep {s t : MachineState} {F l tree H M : Nat} {pr op : Word} {i : Nat} (h : TreeRegs s F l tree H M pr op i)
    {cl : List Reg} (hr : RegsPreserved cl s t) (hc : ∀ r ∈ [Reg.x2, .x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22], r ∉ cl) : TreeRegs t F l tree H M pr op i := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hc
  obtain ⟨h1, hgp, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  exact ⟨(hr _ h1).trans h.r2, (hr _ hgp).trans h.r3, (hr _ h2).trans h.r8, (hr _ h3).trans h.r9, (hr _ h4).trans h.r18, (hr _ h5).trans h.r19, (hr _ h6).trans h.r20,
    (hr _ h7).trans h.r21, (hr _ h8).trans h.r22⟩

/-- The entries of the metadata row that `ht_tree` reads. -/
structure MetaR (t : MachineState) (M l : Nat) : Prop where
  m0 : t.getMem (BitVec.ofNat 64 M) = BitVec.ofNat 64 (htHeight l)
  m8 : t.getMem (BitVec.ofNat 64 M + 8#64) = BitVec.ofNat 64 (htN l)
  m24 : t.getMem (BitVec.ofNat 64 M + 24#64) = BitVec.ofNat 64 (htL l)
  m32 : t.getMem (BitVec.ofNat 64 M + 32#64) = BitVec.ofNat 64 (htW l)
  m104 : t.getMem (BitVec.ofNat 64 M + 104#64) = BitVec.ofNat 64 (htDeep l)
  m112 : t.getMem (BitVec.ofNat 64 M + 112#64) = BitVec.ofNat 64 (slotA (1 + htChainOff l))

theorem shr_ofNat (n k : Nat) (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n >>> k : Word) = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => by
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem and3_ofNat (i : Nat) : (BitVec.ofNat 64 i &&& 3#64 : Word) = BitVec.ofNat 64 (i % 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change i % 2 ^ 64 &&& (2 ^ 2 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  omega

section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T) {F l tree H M : Nat} {pr op : Word} {i : Nat}
include hT

theorem trA_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x50#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = T.ht_tree + (if i % 4 = 0 then 0x58#64 else 0x84#64) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_reloc trASym rfl (piece (off' := 0x50#64) hT.ht_tree_s0 8 2 (by decide) rfl) s hpc (by simp [Result.obligs, trASym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, trASym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, and3_ofNat]
  by_cases h0 : i % 4 = 0
  · rw [h0]; exact bv_reloc_off _ _ _ _ rfl
  · have : (BitVec.ofNat 64 (i % 4) != 0#64) = true := bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) h0)
    rw [this, if_neg h0]; exact bv_reloc_off _ _ _ _ rfl

theorem trB_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x58#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = T.ht_tree + (if BitVec.ofNat 64 (i / 4) = pr >>> 2 then 0x84#64 else 0x6c#64) ∧ RegsPreserved [.x5, .x12, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x12 = BitVec.ofNat 64 (i / 4) ∧ t.getReg .x23 = ADDR_COEF_B := by
  have e : (BitVec.ofNat 64 i >>> ((2#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (i / 4) := shr_ofNat i 2 hi
  have hs : (2#64 : Word).toNat % 64 = 2 := rfl
  refine ⟨_, symRun_reloc trBSym rfl (piece (off' := 0x58#64) hT.ht_tree_s0 10 5 (by decide) rfl) s hpc (by simp [Result.obligs, trBSym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, rfl⟩
  · simp only [SymState.toState_pc, trBSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r19, e]
    rw [hs]
    by_cases h0 : BitVec.ofNat 64 (i / 4) = pr >>> 2
    · rw [if_pos h0, if_pos (beq_iff_eq.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl
    · rw [if_neg h0, if_neg (fun h => h0 (beq_iff_eq.mp h))]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, trBSym.res, RegFile.get, E.eval, BinOp.eval, h.r22, e]

theorem trC_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x6c#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) (h23 : s.getReg .x23 = ADDR_COEF_B) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = T.ht_tree + 0x80#64 ∧ RegsPreserved [.x10, .x11, .x13, .x14, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      t.getReg .x14 = ADDR_COEF_A ∧ t.getReg .x23 = ADDR_COEF_A := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc trCSym rfl (piece (off' := 0x6c#64) hT.ht_tree_s0 15 5 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trCSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, ?_, ?_, ?_⟩
  · simp only [Result.obligs, trCSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_getReg, trCSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m8]
  all_goals
    simp only [SymState.toState_getReg, trCSym.res, RegFile.get, E.eval, BinOp.eval, h23]
    decide

theorem trD_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x84#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = T.ht_tree + (if BitVec.ofNat 64 i = pr then 0x88#64 else 0x98#64) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_reloc trDSym rfl (piece (off' := 0x84#64) hT.ht_tree_s1 0 1 (by decide) rfl) s hpc (by simp [Result.obligs, trDSym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, trDSym.res, E.eval, CmpOp.eval, h.r22, h.r19]
  by_cases h0 : BitVec.ofNat 64 i = pr
  · rw [if_pos h0, if_neg (fun h => bne_iff_ne.mp h h0)]; exact bv_reloc_off _ _ _ _ rfl
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl

theorem trE_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x88#64) (hgp : s.getReg .x3 = 0x1000#64) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = T.ht_tree + 0xc4#64 ∧ RegsPreserved [.x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem ADDR_AUTH0 ∧ t.getReg .x11 = s.getMem (ADDR_AUTH0 + 8#64) ∧ t.getReg .x12 = s.getMem (ADDR_AUTH0 + 16#64) := by
  refine ⟨_, symRun_reloc trESym rfl (piece (off' := 0x88#64) hT.ht_tree_s1 1 4 (by decide) rfl) s hpc (by
      simp only [Result.obligs, trESym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide),
    bv_reloc_off _ _ _ _ (by simp [trESym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩ <;>
  simp only [SymState.toState_getReg, trESym.res, RegFile.get, E.eval, hgp] <;> rfl

theorem trF_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x98#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = T.ht_tree + (if BitVec.ofNat 64 i = op then 0xa0#64 else 0xa4#64) ∧ RegsPreserved [.x13] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = BitVec.ofNat 64 0 := by
  refine ⟨_, symRun_reloc trFSym rfl (piece (off' := 0x98#64) hT.ht_tree_s1 5 2 (by decide) rfl) s hpc (by simp [Result.obligs, trFSym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl⟩
  simp only [SymState.toState_pc, trFSym.res, E.eval, CmpOp.eval, h.r22, h.r20]
  by_cases h0 : BitVec.ofNat 64 i = op
  · rw [if_pos h0, if_neg (fun h => bne_iff_ne.mp h h0)]; exact bv_reloc_off _ _ _ _ rfl
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl

theorem trG_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xa0#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = T.ht_tree + 0xa4#64 ∧ RegsPreserved [.x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc trGSym rfl (piece (off' := 0xa0#64) hT.ht_tree_s1 7 1 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trGSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [Result.obligs, trGSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_getReg, trGSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m112]

theorem trH_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xa4#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l) (hl : l < 4)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = T.ht_tree + 0xc0#64 ∧ RegsPreserved [.x10, .x11, .x12, .x14, .x15, .x16] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x12 = BitVec.ofNat 64 i ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧
      t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x16 = s.getReg .x23 := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc trHSym rfl (piece (off' := 0xa4#64) hT.ht_tree_s1 8 7 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trHSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, h.r22, ?_, ?_, rfl⟩
  · simp only [Result.obligs, trHSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_getReg, trHSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m24]
  · simp only [SymState.toState_getReg, trHSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m32]
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem trR_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xc4#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = T.ht_tree + 0xd8#64 ∧ RegsPreserved [.x10, .x11, .x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 i ∧ t.getReg .x11 = BitVec.ofNat 64 (htDeep l) ∧ t.getReg .x13 = s.getReg .x10 ∧ t.getReg .x14 = s.getReg .x11 ∧
      t.getReg .x15 = s.getReg .x12 := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_reloc trRSym rfl (piece (off' := 0xc4#64) hT.ht_tree_s2 0 5 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trRSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r22, ?_, rfl, rfl, rfl⟩
  · simp only [Result.obligs, trRSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r21]
    oblw
  · simp only [SymState.toState_getReg, trRSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m104]

/-- Heap slot of leaf `i`. -/
def leafSlot (l i : Nat) : Nat := 2 ^ (htHeight l - shallow l i) + leafIdx l i

theorem trS_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0xdc#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : 0x200000 ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) (hH8 : H % 8 = 0) (hH : H + 0x10000 ≤ 0x200000) (hq : leafSlot l i < 2048)
    (hhb : htHeight l ≤ 10) (hh : shallow l i ≤ htHeight l) (hi : i < 1000) (hN : htN l ≤ 992)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (leafIdx l i)) (h11 : s.getReg .x11 = BitVec.ofNat 64 (shallow l i)) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = T.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x110#64) ∧ RegsPreserved [.x5, .x6, .x22] s t ∧
      MemEqOutside [(H + 32 * leafSlot l i, H + 32 * leafSlot l i + 32)] s t ∧ t.getReg .x22 = BitVec.ofNat 64 (i + 1) ∧
      t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i)) = s.getReg .x13 ∧ t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i) + 8#64) = s.getReg .x14 ∧
      t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i) + 16#64) = s.getReg .x15 := by
  unfold MEMORY_BYTES at hMhi
  have e1 : (1#64 <<< ((BitVec.ofNat 64 (htHeight l) - BitVec.ofNat 64 (shallow l i) : Word).toNat % 64) : Word) = BitVec.ofNat 64 (2 ^ (htHeight l - shallow l i)) := by
    rw [bv_ofNat_sub hh (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : htHeight l - shallow l i < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, shl_ofNat, Nat.one_mul]
  have e2 : (BitVec.ofNat 64 H + (BitVec.ofNat 64 (2 ^ (htHeight l - shallow l i)) + BitVec.ofNat 64 (leafIdx l i)) <<< ((5#64 : Word).toNat % 64) : Word) =
      BitVec.ofNat 64 (H + 32 * leafSlot l i) := by
    rw [← BitVec.ofNat_add, show (5#64 : Word).toNat % 64 = 5 from rfl, shl_ofNat, ← BitVec.ofNat_add, Nat.mul_comm _ (2 ^ 5)]; rfl
  have e4 : (BitVec.ofNat 64 i + 1#64 : Word) = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
  generalize leafSlot l i = q at *
  refine ⟨_, symRun_reloc trSSym rfl (piece (off' := 0xdc#64) hT.ht_tree_s3 0 13 (by decide) rfl) s hpc ?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, trSSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, e1, e2]
    oblw
  · simp only [SymState.toState_pc, trSSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r21, hm.m8, e4, ult_ofNat (show i + 1 < 2 ^ 64 by omega) (show htN l < 2 ^ 64 by omega)]
    by_cases h0 : i + 1 < htN l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [trSSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, e1, e2] <;> rintro rfl <;> natw at ha' <;> omega
  · exact (congrArg (· + 1#64) h.r22).trans e4
  all_goals
    simp only [SymState.toState_getMem, trSSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, e1, e2, BitVec.add_zero]
    memw

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
