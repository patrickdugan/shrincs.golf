import ShrincsGolfCandidate.Match.Machine.SgSave
import ShrincsGolfCandidate.Match.Machine.TreeFrameOld

/-! # [yG] Frames of `ht_leaf` and `ht_tree` in the sign image: the shared save block and `restore`

`ht_leaf`: `addi sp, sp, -128 ; jal t4, save` (all thirteen slots) at the entry, `addi t0, sp, 128 ; j restore` at the exit.
`ht_tree`: `addi sp, sp, -112 ; jal t4, save + 8` (slots of `s9 .. ra`), `addi t0, sp, 112 ; j restore + 8`.
The body bases of the proofs (`TreeEnt.ht_leaf`, `TreeEnt.ht_tree`) are 9 and 10 words before the entries, so the body
words keep their offsets. -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-- The slots written by the shared save block (from slot `j`) as a `Saved` list. -/
theorem saved_of_slots {L : List (Reg × Nat)} {F j : Nat} {s t : MachineState}
    (h : ∀ i, j ≤ i → i < 13 → t.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (SgSave.saveReg i))
    (hL : ∀ p ∈ L, ∃ i < 13, j ≤ i ∧ p.1 = SgSave.saveReg i ∧ p.2 = 96 - 8 * i) : Saved L F s t := fun p hp => by
  obtain ⟨i, hi, hji, h1, h2⟩ := hL p hp
  rw [h1, h2]; exact h i hji hi

def sgEL : List (BitVec 32) := (CODE_SG_ht_leaf.drop 71).take 2
def sgET : List (BitVec 32) := (CODE_SG_ht_tree.drop 62).take 2
def sgRA : List (BitVec 32) := (CODE_restore.drop 0).take 14
def sgRB : List (BitVec 32) := (CODE_restore.drop 2).take 12
shrincs_block sgELSym := symRun {} sgEL 0x1000#64 2
shrincs_block sgETSym := symRun {} sgET 0x1000#64 2
shrincs_block sgRASym := symRun {} sgRA 0x1000#64 30
shrincs_block sgRBSym := symRun {} sgRB 0x1000#64 30

section
variable {En : TreeEnt}

theorem leafPro_SG (hin : En.leaf_in = SG_PC_ht_leaf) (hb : En.ht_leaf + 0x2c#64 = SG_PC_ht_leaf + BitVec.ofNat 64 (4 * 0) + BitVec.ofNat 64 (4 * 2))
    (hx : En.lx = true) : LeafPro signImage En := by
  intro s F hpc hsp hF8 hFhi
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨t, st, tp, t2, tr, ts, tm⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_ht_leaf 0 2 (by decide +kernel)) 0 (by decide)
    0xf80#12 5860#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (hin.trans (by decide))) F
    (SgSave.sp_sub 128 _ hsp (by decide) (by decide) (by omega)) hF8 (by omega)
  refine ⟨t, 16 - 0, by decide, st, tp.trans hb.symm, t2, tr, SgSave.save_out (by omega) tm 104 (by decide), saved_of_slots ts (by decide), ?_⟩
  rw [hx]; exact saved_of_slots ts (by decide)

theorem treePro_SG (hin : En.tree_in = SG_PC_ht_tree) (hb : En.ht_tree + 0x30#64 = SG_PC_ht_tree + BitVec.ofNat 64 (4 * 0) + BitVec.ofNat 64 (4 * 2)) :
    TreePro signImage En := by
  intro s F hpc hsp hF8 hFhi
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨t, st, tp, t2, tr, ts, tm⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_ht_tree 0 2 (by decide +kernel)) 2 (by decide)
    0xf90#12 5576#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (hin.trans (by decide))) F
    (SgSave.sp_sub 112 _ hsp (by decide) (by decide) (by omega)) hF8 (by omega)
  exact ⟨t, 16 - 2, by decide, st, tp.trans hb.symm, t2, tr, SgSave.save_out (by omega) tm 88 (by decide), saved_of_slots ts (by decide)⟩

theorem leafEpi_SG (hb : En.ht_leaf + 0x140#64 = SG_PC_ht_leaf + BitVec.ofNat 64 (4 * 71)) (hx : En.lx = true) : LeafEpi signImage En := by
  intro s F hpc hsp hF8 hFhi
  rw [hx]
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have r1 := symRun_reloc sgELSym rfl (CodeAt.sub codeAt_SG_ht_leaf 71 2 (by decide)) s (hpc.trans hb) (by trivial)
  set u := sgELSym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u2 : u.getReg .x2 = BitVec.ofNat 64 F := (ur .x2 (by decide)).trans hsp
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (F + 128) := by
    rw [hu, SymState.toState_getReg]; dsimp only [sgELSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]; exact bv_ofNat_add F 128
  have up : u.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 0) := by rw [hu, SymState.toState_pc]; dsimp only [sgELSym.res, E.eval]; rfl
  have r2 := symRun_reloc sgRASym rfl (CodeAt.sub codeAt_SG_restore 0 14 (by decide)) u up (by
    simp only [Result.obligs, sgRASym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u2]
    oblw)
  set v := sgRASym.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u v := SymState.regsPreserved rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [sgRASym.res, E.eval])
  have r3 := Steps.of_ret codeAt_SG_restore 14 rfl v vp
  have ld : ∀ (r : Reg) (o : Nat), v.getReg r = u.getMem (u.getReg .x2 + BitVec.ofNat 64 o) → v.getReg r = s.getMem (BitVec.ofNat 64 (F + o)) := by
    intro r o h; rw [h, u2, um, bv_ofNat_add]
  have g1 : v.getReg .x1 = s.getMem (BitVec.ofNat 64 (F + 0)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g8 : v.getReg .x8 = s.getMem (BitVec.ofNat 64 (F + 8)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g9 : v.getReg .x9 = s.getMem (BitVec.ofNat 64 (F + 16)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g18 : v.getReg .x18 = s.getMem (BitVec.ofNat 64 (F + 24)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g19 : v.getReg .x19 = s.getMem (BitVec.ofNat 64 (F + 32)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g20 : v.getReg .x20 = s.getMem (BitVec.ofNat 64 (F + 40)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g21 : v.getReg .x21 = s.getMem (BitVec.ofNat 64 (F + 48)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g22 : v.getReg .x22 = s.getMem (BitVec.ofNat 64 (F + 56)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g23 : v.getReg .x23 = s.getMem (BitVec.ofNat 64 (F + 64)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g24 : v.getReg .x24 = s.getMem (BitVec.ofNat 64 (F + 72)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g25 : v.getReg .x25 = s.getMem (BitVec.ofNat 64 (F + 80)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g26 : v.getReg .x26 = s.getMem (BitVec.ofNat 64 (F + 88)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g27 : v.getReg .x27 = s.getMem (BitVec.ofNat 64 (F + 96)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval])
  have g2 : v.getReg .x2 = BitVec.ofNat 64 (F + 128) := by
    rw [← u5, hv, SymState.toState_getReg]; simp [sgRASym.res, RegFile.get, E.eval, BinOp.eval]
  clear_value v u
  have s17 : Steps signImage s 17 17 (v.setPC (v.getReg .x1 &&& ~~~1#64)) := (r1.trans r2).trans r3
  refine ⟨_, 17, le_rfl, s17, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    have hv' : r ∉ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] := by
      revert hr; cases r <;> decide
    rw [vr r hv', ur r (by revert hr; cases r <;> decide)]
  · rw [MachineState.getMem_setPC, vm, um]
  · rw [MachineState.getReg_setPC, g2]
  · intro p hp
    simp only [leafSave, lxL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [MachineState.getReg_setPC]
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> assumption

theorem treeEpi_SG (hb : En.ht_tree + 0x120#64 = SG_PC_ht_tree + BitVec.ofNat 64 (4 * 62)) : TreeEpi signImage En := by
  intro s F hpc hsp hF8 hFhi
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have r1 := symRun_reloc sgETSym rfl (CodeAt.sub codeAt_SG_ht_tree 62 2 (by decide)) s (hpc.trans hb) (by trivial)
  set u := sgETSym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u2 : u.getReg .x2 = BitVec.ofNat 64 F := (ur .x2 (by decide)).trans hsp
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (F + 112) := by
    rw [hu, SymState.toState_getReg]; dsimp only [sgETSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]; exact bv_ofNat_add F 112
  have up : u.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 2) := by rw [hu, SymState.toState_pc]; dsimp only [sgETSym.res, E.eval]; rfl
  have r2 := symRun_reloc sgRBSym rfl (CodeAt.sub codeAt_SG_restore 2 12 (by decide)) u up (by
    simp only [Result.obligs, sgRBSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u2]
    oblw)
  set v := sgRBSym.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] u v := SymState.regsPreserved rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [sgRBSym.res, E.eval])
  have r3 := Steps.of_ret codeAt_SG_restore 14 rfl v vp
  have ld : ∀ (r : Reg) (o : Nat), v.getReg r = u.getMem (u.getReg .x2 + BitVec.ofNat 64 o) → v.getReg r = s.getMem (BitVec.ofNat 64 (F + o)) := by
    intro r o h; rw [h, u2, um, bv_ofNat_add]
  have g1 : v.getReg .x1 = s.getMem (BitVec.ofNat 64 (F + 0)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g8 : v.getReg .x8 = s.getMem (BitVec.ofNat 64 (F + 8)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g9 : v.getReg .x9 = s.getMem (BitVec.ofNat 64 (F + 16)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g18 : v.getReg .x18 = s.getMem (BitVec.ofNat 64 (F + 24)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g19 : v.getReg .x19 = s.getMem (BitVec.ofNat 64 (F + 32)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g20 : v.getReg .x20 = s.getMem (BitVec.ofNat 64 (F + 40)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g21 : v.getReg .x21 = s.getMem (BitVec.ofNat 64 (F + 48)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g22 : v.getReg .x22 = s.getMem (BitVec.ofNat 64 (F + 56)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g23 : v.getReg .x23 = s.getMem (BitVec.ofNat 64 (F + 64)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g24 : v.getReg .x24 = s.getMem (BitVec.ofNat 64 (F + 72)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g25 : v.getReg .x25 = s.getMem (BitVec.ofNat 64 (F + 80)) := ld _ _ (by rw [hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval])
  have g2 : v.getReg .x2 = BitVec.ofNat 64 (F + 112) := by
    rw [← u5, hv, SymState.toState_getReg]; simp [sgRBSym.res, RegFile.get, E.eval, BinOp.eval]
  clear_value v u
  have s15 : Steps signImage s 15 15 (v.setPC (v.getReg .x1 &&& ~~~1#64)) := (r1.trans r2).trans r3
  refine ⟨_, 15, le_rfl, s15, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    have hv' : r ∉ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] := by
      revert hr; cases r <;> decide
    rw [vr r hv', ur r (by revert hr; cases r <;> decide)]
  · rw [MachineState.getMem_setPC, vm, um]
  · rw [MachineState.getReg_setPC, g2]
  · simp only [treeSv, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC]
    exact ⟨g1, g8, g9, g18, g19, g20, g21, g22, g23, g24, g25⟩

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
