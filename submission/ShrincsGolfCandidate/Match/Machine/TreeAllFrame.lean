import ShrincsGolfCandidate.Match.Machine.TreeAllBlocks

/-! # Lane T2: entry, exit, and the blocks of the level loops of `ht_tree` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

def trT : List (BitVec 32) := (treeC3.drop 13).take 3
def trP2 : List (BitVec 32) := ((treeC0.drop 12).drop 0).take 8
shrincs_block trTSym := symRun {} trT 0x1000#64 40
shrincs_block trP2Sym := symRun {} trP2 0x1000#64 40

abbrev treeSave : List (Reg × Nat) := treeSv
/-- Registers that `ht_tree` changes before it restores them. -/
def treeAll : List Reg := callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25]

theorem treeFrame (F : Nat) :
    (BitVec.ofNat 64 (F + 112) + 18446744073709551504#64 : Word) = BitVec.ofNat 64 (F + 0) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551512#64 : Word) = BitVec.ofNat 64 (F + 8) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551520#64 : Word) = BitVec.ofNat 64 (F + 16) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551528#64 : Word) = BitVec.ofNat 64 (F + 24) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551536#64 : Word) = BitVec.ofNat 64 (F + 32) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (F + 40) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551552#64 : Word) = BitVec.ofNat 64 (F + 48) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551560#64 : Word) = BitVec.ofNat 64 (F + 56) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551568#64 : Word) = BitVec.ofNat 64 (F + 64) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551576#64 : Word) = BitVec.ofNat 64 (F + 72) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551584#64 : Word) = BitVec.ofNat 64 (F + 80) ∧
    (BitVec.ofNat 64 (F + 112) + 18446744073709551600#64 : Word) = BitVec.ofNat 64 (F + 96) :=
  ⟨below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num)⟩

section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T) {F l tree H M : Nat} {pr op : Word} {i : Nat}
include hT

theorem trP_spec (hP : TreePro image T) (s : MachineState) (hpc : s.pc = T.tree_in) (hgp : s.getReg .x3 = 0x1000#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112))
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 H)
    (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) :
    ∃ t k, k ≤ 22 ∧ Steps image s k k t ∧ t.pc = T.ht_tree + 0x50#64 ∧ RegsPreserved treeAll s t ∧ MemEqOutside [(F, F + 112)] s t ∧
      TreeRegs t F l tree H M pr op 0 ∧ Saved treeSave F s t ∧ t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16 := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  -- [yG] the frame (own stores, or the shared save block)
  obtain ⟨t0, k0, hk0, st0, pc0, sp0, rg0, mu0, sv0⟩ := hP s F hpc hsp hF8 hFhi
  have k0' : ∀ r, r ≠ .x2 → r ≠ .x29 → t0.getReg r = s.getReg r := rg0
  have e96 : (BitVec.ofNat 64 F + 96#64 : Word) = BitVec.ofNat 64 (F + 96) := bv_ofNat_add F 96
  have st1 := symRun_reloc trP2Sym rfl (piece (off' := 0x30#64) hT.ht_tree_s0 0 8 (by decide) rfl) t0 pc0 (by
    simp only [Result.obligs, trP2Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp0, e96]
    oblw)
  refine ⟨_, k0 + 8, by omega, Steps.of_eq (st0.trans st1) (by simp [trP2Sym.res] <;> omega) (by simp [trP2Sym.res] <;> omega),
    bv_reloc_off _ _ _ _ (by simp [trP2Sym.res, E.eval]), fun r hr => ?_, fun a ha => ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, fun p hp => ?_, ?_⟩
  · rw [SymState.regsPreserved (clob := [.x8, .x9, .x18, .x19, .x20, .x21, .x22]) rfl t0 _ r (by revert hr; cases r <;> decide)]
    exact k0' r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide))
  · have ha0 := ha _ List.mem_cons_self
    simp only at ha0
    have h1 : MemEqOutside [(F + 96, F + 104)] t0 (trP2Sym.res.st.toState t0 (trP2Sym.res.pc.eval t0 + (T.ht_tree + 0x30#64 - 0x1000#64))) :=
      SymState.memEqOutside t0 _ (by
        intro kv hkv b hb
        simp only [trP2Sym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        have hb' := hb _ List.mem_cons_self
        subst hkv; simp only [Addr.eval, E.eval, sp0, e96]; rintro rfl; natw at hb'; omega)
    rw [h1 a (by simp only [List.forall_mem_singleton]; omega), mu0 a (by simp only [List.forall_mem_singleton]; omega)]
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; exact sp0
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [k0' .x3 (by decide) (by decide)]; exact hgp
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [k0' .x10 (by decide) (by decide)]; exact ha0
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [k0' .x11 (by decide) (by decide)]; exact ha1
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [k0' .x12 (by decide) (by decide)]; exact ha2
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [k0' .x13 (by decide) (by decide)]; exact ha3
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [k0' .x14 (by decide) (by decide)]; exact ha4
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [k0' .x15 (by decide) (by decide)]; exact ha5
  · have h96 : p.2 ≤ 80 := by revert p; decide
    rw [← sv0 p hp]
    simp only [SymState.toState_getMem, trP2Sym.res, memEval, Addr.eval, E.eval, sp0, e96]
    memw
  · simp only [SymState.toState_getMem, trP2Sym.res, memEval, Addr.eval, E.eval, sp0, e96]
    memw
    exact k0' .x16 (by decide) (by decide)

/-- Entry of the keygen routine: `ra` and the table address go to the frame, nothing else is saved. -/
theorem trPK_spec (hP : TreeProK image T) (s : MachineState) (hpc : s.pc = T.tree_in) (hgp : s.getReg .x3 = 0x1000#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112))
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 H)
    (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) :
    ∃ t k, k ≤ 22 ∧ Steps image s k k t ∧ t.pc = T.ht_tree + 0x50#64 ∧ RegsPreserved treeAll s t ∧ MemEqOutside [(F, F + 112)] s t ∧
      TreeRegs t F l tree H M pr op 0 ∧ t.getMem (BitVec.ofNat 64 (F + 0)) = s.getReg .x1 ∧ t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16 := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  -- the frame of keygen: `ra` only
  obtain ⟨t0, k0, hk0, st0, pc0, sp0, rg0, mu0, sv0⟩ := hP s F hpc hsp hF8 hFhi
  have k0' : ∀ r, r ≠ .x2 → r ≠ .x29 → t0.getReg r = s.getReg r := rg0
  have e96 : (BitVec.ofNat 64 F + 96#64 : Word) = BitVec.ofNat 64 (F + 96) := bv_ofNat_add F 96
  have st1 := symRun_reloc trP2Sym rfl (piece (off' := 0x30#64) hT.ht_tree_s0 0 8 (by decide) rfl) t0 pc0 (by
    simp only [Result.obligs, trP2Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp0, e96]
    oblw)
  refine ⟨_, k0 + 8, by omega, Steps.of_eq (st0.trans st1) (by simp [trP2Sym.res] <;> omega) (by simp [trP2Sym.res] <;> omega),
    bv_reloc_off _ _ _ _ (by simp [trP2Sym.res, E.eval]), fun r hr => ?_, fun a ha => ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_, ?_⟩
  · rw [SymState.regsPreserved (clob := [.x8, .x9, .x18, .x19, .x20, .x21, .x22]) rfl t0 _ r (by revert hr; cases r <;> decide)]
    exact k0' r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide))
  · have ha0 := ha _ List.mem_cons_self
    simp only at ha0
    have h1 : MemEqOutside [(F + 96, F + 104)] t0 (trP2Sym.res.st.toState t0 (trP2Sym.res.pc.eval t0 + (T.ht_tree + 0x30#64 - 0x1000#64))) :=
      SymState.memEqOutside t0 _ (by
        intro kv hkv b hb
        simp only [trP2Sym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        have hb' := hb _ List.mem_cons_self
        subst hkv; simp only [Addr.eval, E.eval, sp0, e96]; rintro rfl; natw at hb'; omega)
    rw [h1 a (by simp only [List.forall_mem_singleton]; omega), mu0 a (by simp only [List.forall_mem_singleton]; omega)]
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; exact sp0
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [k0' .x3 (by decide) (by decide)]; exact hgp
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [k0' .x10 (by decide) (by decide)]; exact ha0
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [k0' .x11 (by decide) (by decide)]; exact ha1
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [k0' .x12 (by decide) (by decide)]; exact ha2
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [k0' .x13 (by decide) (by decide)]; exact ha3
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [k0' .x14 (by decide) (by decide)]; exact ha4
  · simp only [SymState.toState_getReg, trP2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [k0' .x15 (by decide) (by decide)]; exact ha5
  · rw [← sv0]
    simp only [SymState.toState_getMem, trP2Sym.res, memEval, Addr.eval, E.eval, sp0, e96]
    memw
  · simp only [SymState.toState_getMem, trP2Sym.res, memEval, Addr.eval, E.eval, sp0, e96]
    memw
    exact k0' .x16 (by decide) (by decide)

/-- Exit (own loads, or `restore`). -/
theorem trX_spec (hX : TreeEpi image T) (s : MachineState) (hpc : s.pc = T.ht_tree + 0x120#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t k, k ≤ 15 ∧ Steps image s k k t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: .x5 :: treeSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 112) ∧ ∀ p ∈ treeSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) :=
  hX s F hpc hsp hF8 hFhi

/-- Arguments of the search. -/
theorem trT_spec (s : MachineState) (hpc : s.pc = T.ht_tree + 0x110#64) (h : TreeRegs s F l tree H M pr op i) (hF8 : F % 8 = 0) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = T.ht_tree + 0x11c#64 ∧ RegsPreserved [.x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem (BitVec.ofNat 64 (F + 96)) ∧ t.getReg .x11 = BitVec.ofNat 64 H ∧ t.getReg .x12 = BitVec.ofNat 64 tree := by
  unfold MEMORY_BYTES at hFhi
  refine ⟨_, symRun_reloc trTSym rfl (piece (off' := 0x110#64) hT.ht_tree_s3 13 3 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trTSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [Result.obligs, trTSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.r2]
    oblw
  · simp only [SymState.toState_getReg, trTSym.res, RegFile.get, E.eval, BinOp.eval, h.r2, BitVec.ofNat_add]
  · exact h.r18
  · exact h.r9

end

/-- A state that differs from `s` in the registers `x8, x9, x18 … x25` only, for which the frame of `t` holds every register of `treeSave`:
the leaf loop asks for `Saved treeSave F s t`, and the keygen routine saves `ra` only. -/
theorem fakeSaved (s t : MachineState) (F : Nat) (h0 : t.getMem (BitVec.ofNat 64 (F + 0)) = s.getReg .x1) :
    ∃ s' : MachineState, (∀ a, s'.getMem a = s.getMem a) ∧ (∀ r, r ∉ treeAll → s'.getReg r = s.getReg r) ∧ s'.getReg .x1 = s.getReg .x1 ∧
      s'.getReg .x16 = s.getReg .x16 ∧ Saved treeSave F s' t := by
  refine ⟨{ s with regs := fun r => match r with
      | .x8 => t.getMem (BitVec.ofNat 64 (F + 8)) | .x9 => t.getMem (BitVec.ofNat 64 (F + 16)) | .x18 => t.getMem (BitVec.ofNat 64 (F + 24))
      | .x19 => t.getMem (BitVec.ofNat 64 (F + 32)) | .x20 => t.getMem (BitVec.ofNat 64 (F + 40)) | .x21 => t.getMem (BitVec.ofNat 64 (F + 48))
      | .x22 => t.getMem (BitVec.ofNat 64 (F + 56)) | .x23 => t.getMem (BitVec.ofNat 64 (F + 64)) | .x24 => t.getMem (BitVec.ofNat 64 (F + 72))
      | .x25 => t.getMem (BitVec.ofNat 64 (F + 80)) | r => s.regs r },
    fun _ => rfl, fun r hr => ?_, rfl, rfl, ?_⟩
  · cases r <;> first | rfl | exact absurd (by decide) hr
  · intro p hp
    simp only [treeSave, treeSv, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    all_goals rfl

end ShrincsGolfCandidate.S2769.Machine.TreeT
