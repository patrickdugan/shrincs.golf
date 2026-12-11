import ShrincsGolfCandidate.Match.Machine.TreeLeafLay

/-! # [yG] Frames of `ht_leaf` and `ht_tree` with their own stores and loads (the keygen image)

The statements `LeafPro`, `LeafEpi`, `TreePro`, `TreeEpi` of `TreeLeafLay.lean` for code that saves and restores the
registers itself: `addi sp; sd ..` at the entry, `ld ..; addi sp; ret` at the exit. -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

def foLF : List (BitVec 32) := (CODE_ht_leaf_s0.drop 0).take 11
def foLX : List (BitVec 32) := (CODE_ht_leaf_s5.drop 0).take 11
def foTF : List (BitVec 32) := (treeC0.drop 0).take 12
def foTX : List (BitVec 32) := (treeC4.drop 0).take 12
shrincs_block foLFSym := symRun {} foLF 0x1000#64 30
shrincs_block foLXSym := symRun {} foLX 0x1000#64 30
shrincs_block foTFSym := symRun {} foTF 0x1000#64 40
shrincs_block foTXSym := symRun {} foTX 0x1000#64 40
def foTFK : List (BitVec 32) := (treeK0.drop 0).take 2
def foTXK : List (BitVec 32) := (treeK4.drop 0).take 1
shrincs_block foTFKSym := symRun {} foTFK 0x1000#64 40
shrincs_block foTXKSym := symRun {} foTXK 0x1000#64 40

theorem treeFrame0 (F : Nat) :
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
    (BitVec.ofNat 64 (F + 112) + 18446744073709551584#64 : Word) = BitVec.ofNat 64 (F + 80) :=
  ⟨below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num),
    below_sp F 112 _ _ (by norm_num), below_sp F 112 _ _ (by norm_num)⟩

theorem not_mem_x5 {L : List Reg} {r : Reg} (h : r ∉ Reg.x2 :: Reg.x5 :: L) : r ∉ Reg.x2 :: L := fun hm => h (by
  rcases List.mem_cons.1 hm with rfl | hm
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))

section
variable {image : Image} {En : TreeEnt}

theorem leafPro_old (h0 : CodeAt image (En.ht_leaf + 0#64) foLF) (hin : En.leaf_in = En.ht_leaf) (hx : En.lx = false) : LeafPro image En := by
  intro s F hpc hsp hF8 hFhi
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := leafFrame F
  have st1 := symRun_reloc foLFSym rfl h0 s (by rw [hpc, hin, BitVec.add_zero]) (by
    simp only [Result.obligs, foLFSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
    oblw)
  generalize hq : foLFSym.res.pc.eval s + (En.ht_leaf + 0#64 - 0x1000#64) = q at st1
  have p1 : q = En.ht_leaf + 0x2c#64 := hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [foLFSym.res, E.eval]))
  refine ⟨_, 11, by decide, st1, p1, ?_, fun r h2 _ => SymState.regsPreserved (clob := [.x2]) rfl s _ r (by simpa using h2), ?_, ?_, ?_⟩
  · simp only [SymState.toState_getReg, foLFSym.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [foLFSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> rintro rfl <;>
      natw at ha' <;> omega
  · simp only [Saved, leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, foLFSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> memw
  · rw [hx]; intro p hp; simp [lxL] at hp

theorem leafEpi_old (h5 : CodeAt image (En.ht_leaf + 0x140#64) CODE_ht_leaf_s5) (hx : En.lx = false) : LeafEpi image En := by
  intro s F hpc hsp hF8 hFhi
  rw [hx]
  unfold MEMORY_BYTES at hFhi
  have st1 := symRun_reloc foLXSym rfl (piece (off' := 0x140#64) h5 0 11 (by decide) rfl) s hpc (by
    simp only [Result.obligs, foLXSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp]
    oblw)
  have pc1 := bv_reloc_off En.ht_leaf 0x140#64 (foLXSym.res.pc.eval s) 0x16c#64 (by simp [foLXSym.res, E.eval])
  have st2 := Steps.of_ret h5 11 rfl (foLXSym.res.st.toState s (foLXSym.res.pc.eval s + (En.ht_leaf + 0x140#64 - 0x1000#64)))
    (by rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl)
  refine ⟨_, 12, by decide, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    simp only [lxL, List.append_nil] at hr
    exact SymState.regsPreserved (clob := .x2 :: leafSave.map Prod.fst) rfl s _ r (not_mem_x5 hr)
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, foLXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]
  · simp only [lxL, List.append_nil, leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, foLXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

theorem treePro_old (h0 : CodeAt image (En.ht_tree + 0#64) foTF) (hin : En.tree_in = En.ht_tree) : TreePro image En := by
  intro s F hpc hsp hF8 hFhi
  unfold MEMORY_BYTES at hFhi
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := treeFrame0 F
  refine ⟨_, 12, by decide, symRun_reloc foTFSym rfl h0 s (by rw [hpc, hin, BitVec.add_zero]) ?_,
    bv_reloc_off _ _ _ _ (by simp [foTFSym.res, E.eval]), ?_, fun r h2 _ => SymState.regsPreserved (clob := [.x2]) rfl s _ r (by simpa using h2), ?_, ?_⟩
  · simp only [Result.obligs, foTFSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10]
    oblw
  · simp only [SymState.toState_getReg, foTFSym.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [foTFSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10] <;>
      rintro rfl <;> natw at ha' <;> omega
  · simp only [Saved, treeSv, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, foTFSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10] <;> memw

theorem treeEpi_old (h4 : CodeAt image (En.ht_tree + 0x120#64) treeC4) : TreeEpi image En := by
  intro s F hpc hsp hF8 hFhi
  unfold MEMORY_BYTES at hFhi
  have st1 := symRun_reloc foTXSym rfl (piece (off' := 0x120#64) h4 0 12 (by decide) rfl) s hpc (by
    simp only [Result.obligs, foTXSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    oblw)
  have pc1 := bv_reloc_off En.ht_tree 0x120#64 (foTXSym.res.pc.eval s) 0x150#64 (by simp [foTXSym.res, E.eval])
  have st2 := Steps.of_ret h4 12 rfl (foTXSym.res.st.toState s (foTXSym.res.pc.eval s + (En.ht_tree + 0x120#64 - 0x1000#64)))
    (by rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl)
  refine ⟨_, 13, by decide, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x2 :: treeSv.map Prod.fst) rfl s _ r (not_mem_x5 hr)
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, foTXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add]
  · simp only [treeSv, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, foTXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

/-- Entry of the keygen routine: `sp` goes down by 112 and `ra` goes to the frame; nothing else is saved. -/
theorem treeProK_old (h0 : CodeAt image (En.ht_tree + 0x28#64) foTFK) (hin : En.tree_in = En.ht_tree + 0x28#64) : TreeProK image En := by
  intro s F hpc hsp hF8 hFhi
  unfold MEMORY_BYTES at hFhi
  have f0 := (treeFrame0 F).1
  refine ⟨_, 2, by decide, symRun_reloc foTFKSym rfl h0 s (by rw [hpc, hin]) ?_,
    bv_reloc_off _ _ _ _ (by simp [foTFKSym.res, E.eval]), ?_, fun r h2 _ => SymState.regsPreserved (clob := [.x2]) rfl s _ r (by simpa using h2), ?_, ?_⟩
  · simp only [Result.obligs, foTFKSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, f0]
    oblw
  · simp only [SymState.toState_getReg, foTFKSym.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [foTFKSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    subst hkv; simp only [Addr.eval, E.eval, hsp, f0]; rintro rfl; natw at ha'; omega
  · simp only [SymState.toState_getMem, foTFKSym.res, memEval, Addr.eval, E.eval, hsp, f0]
    memw

/-- Exit of the keygen routine: `ra` comes back; `sp` and the registers `s0 … s9` are left as they are. -/
theorem treeEpiK_old (h4 : CodeAt image (En.ht_tree + 0x120#64) treeK4) : TreeEpiK image En := by
  intro s F hpc hsp hF8 hFhi
  unfold MEMORY_BYTES at hFhi
  have st1 := symRun_reloc foTXKSym rfl (piece (off' := 0x120#64) h4 0 1 (by decide) rfl) s hpc (by
    simp only [Result.obligs, foTXKSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    oblw)
  have pc1 := bv_reloc_off En.ht_tree 0x120#64 (foTXKSym.res.pc.eval s) 0x124#64 (by simp [foTXKSym.res, E.eval])
  have st2 := Steps.of_ret h4 1 rfl (foTXKSym.res.st.toState s (foTXKSym.res.pc.eval s + (En.ht_tree + 0x120#64 - 0x1000#64)))
    (by rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl)
  refine ⟨_, 2, by decide, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := [.x1]) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · simp only [treeSaveK, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, foTXKSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
