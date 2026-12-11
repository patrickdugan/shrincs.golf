import ShrincsGolfCandidate.Match.Machine.SrTop
import ShrincsGolfCandidate.Match.Machine.SrCall
import ShrincsGolfCandidate.Match.Machine.SrBatchUBlk

/-! # Tree search, part 6: straight-line blocks (`SrTopBlk.lean`) -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev bS (i n : Nat) : List (BitVec 32) := (CODE_ms_search.drop i).take n

shrincs_block kE := symRun {} (bS 0 18) 0x1000#64 18
shrincs_block kE2 := symRun {} (bS 18 6) 0x1000#64 6
shrincs_block kZ1 := symRun {} (bS 24 3) 0x1000#64 9
shrincs_block kZ2 := symRun {} (bS 27 2) 0x1000#64 2
shrincs_block kZ3 := symRun {} (bS 29 10) 0x1000#64 19
shrincs_block kL := symRun {} (bS 39 3) 0x1000#64 3
shrincs_block kF1 := symRun {} (bS 68 1) 0x1000#64 1
shrincs_block kF2 := symRun {} (bS 69 2) 0x1000#64 2
shrincs_block kV := symRun {} (bS 71 1) 0x1000#64 9
shrincs_block kV2 := symRun {} (bS 72 2) 0x1000#64 2
shrincs_block kR := symRun {} (bS 74 3) 0x1000#64 3
shrincs_block kR2 := symRun {} (bS 78 1) 0x1000#64 9
shrincs_block kN := symRun {} (bS 79 3) 0x1000#64 9
shrincs_block kP0 := symRun {} (bS 83 2) 0x1000#64 2
shrincs_block kPV := symRun {} (bS 85 1) 0x1000#64 9
shrincs_block kPV2 := symRun {} (bS 86 2) 0x1000#64 2
shrincs_block kP1 := symRun {} (bS 89 8) 0x1000#64 8
shrincs_block kP2 := symRun {} (bS 97 4) 0x1000#64 9
shrincs_block kP3 := symRun { noAlias := true } (bS 101 6) 0x1000#64 6
shrincs_block kPN := symRun {} (bS 107 3) 0x1000#64 9
shrincs_block kPE := symRun {} (bS 110 2) 0x1000#64 2
shrincs_block kS := symRun {} (bS 113 1) 0x1000#64 1
shrincs_block kD := symRun {} (bS 114 1) 0x1000#64 9
shrincs_block kD2 := symRun {} (bS 115 3) 0x1000#64 3
shrincs_block kM := symRun {} (bS 282 3) 0x1000#64 9
shrincs_block kM2 := symRun {} (bS 285 5) 0x1000#64 9
shrincs_block kQ0 := symRun {} (bS 291 5) 0x1000#64 7
shrincs_block kQ1 := symRun {} (bS 296 2) 0x1000#64 9
shrincs_block kQ2 := symRun {} (bS 298 2) 0x1000#64 2
shrincs_block kQ3a := symRun {} (bS 301 2) 0x1000#64 2
shrincs_block kQ3b := symRun {} (bS 304 1) 0x1000#64 1
shrincs_block kQ4 := symRun {} (bS 305 3) 0x1000#64 3
shrincs_block kQ5 := symRun {} (bS 308 2) 0x1000#64 9
shrincs_block kQ6 := symRun {} (bS 310 1) 0x1000#64 1
shrincs_block kX := symRun {} (bS 321 14) 0x1000#64 14

variable {image : Image} {b : Word}

theorem tE (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 0) (h0 : Ok (s.getReg .x2 + 18446744073709551472#64)) (h1 : Ok (s.getReg .x2 + 18446744073709551480#64)) (h2 : Ok (s.getReg .x2 + 18446744073709551488#64)) (h3 : Ok (s.getReg .x2 + 18446744073709551496#64)) (h4 : Ok (s.getReg .x2 + 18446744073709551504#64)) (h5 : Ok (s.getReg .x2 + 18446744073709551512#64)) (h6 : Ok (s.getReg .x2 + 18446744073709551520#64)) (h7 : Ok (s.getReg .x2 + 18446744073709551528#64)) (h8 : Ok (s.getReg .x2 + 18446744073709551536#64)) (h9 : Ok (s.getReg .x2 + 18446744073709551544#64)) (h10 : Ok (s.getReg .x2 + 18446744073709551552#64)) (h11 : Ok (s.getReg .x2 + 18446744073709551560#64)) (h12 : Ok (s.getReg .x2 + 18446744073709551568#64)) (h13 : Ok (s.getReg .x2 + 18446744073709551576#64)) :
    ∃ t, Stp image b 18 18 [.x2, .x9, .x18, .x19] s t ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551472#64 ∧
      t.getReg .x9 = s.getReg .x10 ∧
      t.getReg .x18 = s.getReg .x12 ∧
      t.getReg .x19 = s.getReg .x11 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 18446744073709551576#64 then s.getReg .x10 else if a = s.getReg .x2 + 18446744073709551568#64 then s.getReg .x27 else if a = s.getReg .x2 + 18446744073709551560#64 then s.getReg .x26 else if a = s.getReg .x2 + 18446744073709551552#64 then s.getReg .x25 else if a = s.getReg .x2 + 18446744073709551544#64 then s.getReg .x24 else if a = s.getReg .x2 + 18446744073709551536#64 then s.getReg .x23 else if a = s.getReg .x2 + 18446744073709551528#64 then s.getReg .x22 else if a = s.getReg .x2 + 18446744073709551520#64 then s.getReg .x21 else if a = s.getReg .x2 + 18446744073709551512#64 then s.getReg .x20 else if a = s.getReg .x2 + 18446744073709551504#64 then s.getReg .x19 else if a = s.getReg .x2 + 18446744073709551496#64 then s.getReg .x18 else if a = s.getReg .x2 + 18446744073709551488#64 then s.getReg .x9 else if a = s.getReg .x2 + 18446744073709551480#64 then s.getReg .x8 else if a = s.getReg .x2 + 18446744073709551472#64 then s.getReg .x1 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kE rfl (CodeAt.sub hc 0 18 (by decide)) s hpc (by simp only [Result.obligsSafe, kE.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, kE.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kE.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tE2 {p : Nat} (hc : CodeAt image (ad b p) (bS 18 6)) (s : MachineState) (hpc : s.pc = ad b p) (h0 : Ok (s.getReg .x10)) (h1 : Ok (s.getReg .x10 + 8#64)) (h2 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 6 (p + 6) [.x5, .x6, .x20, .x21, .x22, .x23] s t ∧
      t.getReg .x20 = s.getMem (s.getReg .x10) ∧
      t.getReg .x21 = s.getMem (s.getReg .x10 + 8#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x10 + 16#64) ∧
      t.getReg .x22 = 0x110000#64 ∧
      t.getReg .x5 = 0x110000#64 ∧
      t.getReg .x6 = 0x128000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kE2 rfl hc s hpc (by simp only [Result.obligsSafe, kE2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kE2.res, E.eval]
  exact (bv_reloc_eq (ad b p) 4120#64 24#64 rfl).trans (by unfold ad; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2)

theorem tZ1 {p : Nat} (hc : CodeAt image (ad b p) (bS 24 3)) (s : MachineState) (hpc : s.pc = ad b p) (h0 : Ok (s.getReg .x5)) :
    ∃ t, Stp image b 3 (if (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat then p else p + 3) [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kZ1 rfl hc s hpc (by simp only [Result.obligsSafe, kZ1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, kZ1.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  simp only [SymState.toState_pc, kZ1.res, E.eval, CmpOp.eval, BinOp.eval, BitVec.ult, decide_eq_true_eq]
  by_cases hlt : (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat
  · simp only [hlt, ↓reduceIte]
    exact (bv_reloc_eq (ad b p) 4096#64 0#64 rfl).trans (BitVec.add_zero _)
  · simp only [hlt, ↓reduceIte]
    exact (bv_reloc_eq (ad b p) 4108#64 12#64 rfl).trans (by unfold ad; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2)

theorem tZ2 {p : Nat} (hc : CodeAt image (ad b p) (bS 27 2)) (s : MachineState) (hpc : s.pc = ad b p) :
    ∃ t, Stp image b 2 (p + 2) [.x5, .x6] s t ∧
      t.getReg .x5 = 0x5b8000#64 ∧
      t.getReg .x6 = 0xdd3000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kZ2 rfl hc s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kZ2.res, E.eval]
  exact (bv_reloc_eq (ad b p) 4104#64 8#64 rfl).trans (by unfold ad; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2)

theorem tL (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 39) :
    ∃ t, Stp image b 3 48 [.x8, .x24] s t ∧
      t.getReg .x8 = 1#64 ∧
      t.getReg .x24 = s.getReg .x22 + 32#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kL rfl (hc.sub 39 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kL.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-- Word 67 is a detour (`SrGo`); 68 and 69 are also entries of the joint search, as are 83, 117 and 313. -/
theorem tF1 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 68) (h0 : Ok (s.getReg .x19 + 120#64)) :
    ∃ t, Stp image b 1 69 [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 120#64 then s.getReg .x11 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kF1 rfl (hc.sub 68 1 (by decide)) s hpc (by simp only [Result.obligsSafe, kF1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kF1.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kF1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tF2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 69) :
    ∃ t, Stp image b 2 71 [.x8, .x27] s t ∧
      t.getReg .x8 = 2#64 ∧
      t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kF2 rfl (hc.sub 69 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kF2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tV (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 71) :
    ∃ t, Stp image b 1 (if s.getReg .x8 = s.getReg .x27 then 72 else 74) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kV rfl (hc.sub 71 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kV.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tV2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 72) :
    ∃ t, Stp image b 2 74 [.x9, .x27] s t ∧
      t.getReg .x27 = s.getReg .x27 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kV2 rfl (hc.sub 72 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kV2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tR (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 74) (h0 : Ok (s.getReg .x22 + s.getReg .x8 <<< 5)) :
    ∃ t, Stp image b 3 77 [.x5, .x25] s t ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + s.getReg .x8 <<< 5) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kR rfl (hc.sub 74 3 (by decide)) s hpc (by simp only [Result.obligsSafe, kR.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kR.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tR2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 78) :
    ∃ t, Stp image b 1 (if s.getReg .x17 = 0#64 then 79 else 112) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kR2 rfl (hc.sub 78 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kR2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tN (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 79) :
    ∃ t, Stp image b 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 71 else 82) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kN rfl (hc.sub 79 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kN.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tP0 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 83) :
    ∃ t, Stp image b 2 85 [.x8, .x27] s t ∧
      t.getReg .x8 = 2#64 ∧
      t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kP0 rfl (hc.sub 83 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kP0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tPV (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 85) :
    ∃ t, Stp image b 1 (if s.getReg .x8 = s.getReg .x27 then 86 else 88) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kPV rfl (hc.sub 85 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPV.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tPV2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 86) :
    ∃ t, Stp image b 2 88 [.x9, .x27] s t ∧
      t.getReg .x27 = s.getReg .x27 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kPV2 rfl (hc.sub 86 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPV2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem ok_add18_av2 {a : Word} (h : safeAccessValid (a + 16#64) 8 = true) : safeAccessValid (a + 18#64) 2 = true := by
  rw [show a + 18#64 = (a + 16#64) + 2#64 by rw [BitVec.add_assoc]; rfl]
  exact ok_to_av2_add h (Or.inl rfl)

theorem tP1 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 89) (h0 : Ok ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) (h1 : Ok (s.getReg .x13 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) * 24#64)) (h2 : Ok ((s.getReg .x13 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) * 24#64) + 8#64)) :
    ∃ t, SafeSteps image s 8 11 t ∧ t.pc = ad b 97 ∧ RegsPreserved [.x5, .x7, .x14, .x15, .x28, .x31] s t ∧
      t.getReg .x31 = (s.getReg .x19 + s.getReg .x8 <<< 5) ∧
      t.getReg .x28 = (s.getReg .x13 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) * 24#64) ∧
      t.getReg .x14 = s.getMem (s.getReg .x13 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) * 24#64) ∧
      t.getReg .x15 = s.getMem ((s.getReg .x13 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) * 24#64) + 8#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_safe_reloc kP1 rfl (hc.sub 89 8 (by decide)) s hpc (by simp only [Result.obligsSafe, kP1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]; exact ⟨h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _,
    (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kP1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tP2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 97) (h0 : Ok (s.getReg .x31)) (h1 : Ok (s.getReg .x31 + 8#64)) (h2 : Ok (s.getReg .x31 + 16#64)) :
    ∃ t, Stp image b 4 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 101 else 107) [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x31 + 16#64 then 0#64 else if a = s.getReg .x31 + 8#64 then s.getReg .x15 else if a = s.getReg .x31 then s.getReg .x14 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kP2 rfl (hc.sub 97 4 (by decide)) s hpc (by simp only [Result.obligsSafe, kP2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kP2.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kP2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tP3 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 101) (h0 : Ok (s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64)) (h1 : Ok (s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64)) (h2 : Ok (s.getReg .x28 + 16#64)) (hne : s.getReg .x28 + 16#64 ≠ s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64) :
    ∃ t, Stp image b 6 107 [.x5, .x6] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64 then (s.getMem (s.getReg .x28 + 16#64) <<< 32) >>> 48 else if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64 then (s.getMem (s.getReg .x28 + 16#64) <<< 48) >>> 48 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kP3 rfl (hc.sub 101 6 (by decide)) s hpc (by simp only [Result.obligsSafe, kP3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, hne, ok_add18_av2 h2, h0, ok_sub16_align8 h2, ok_to_av2 h2⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kP3.res, memEval, Addr.eval, E.eval, BitVec.add_zero, unop_hu0_eq, unop_hu2_eq] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kP3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tPN (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 107) :
    ∃ t, Stp image b 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 85 else 110) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kPN rfl (hc.sub 107 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPN.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tPE (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 110) :
    ∃ t, Stp image b 2 321 [.x10] s t ∧
      t.getReg .x10 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kPE rfl (hc.sub 110 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPE.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tS (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 113) :
    ∃ t, Stp image b 1 114 [.x8] s t ∧
      t.getReg .x8 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kS rfl (hc.sub 113 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tD (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 114) :
    ∃ t, Stp image b 1 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 115 else 118) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kD rfl (hc.sub 114 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kD.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tD2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 115) :
    ∃ t, Stp image b 3 114 [.x8, .x9] s t ∧
      t.getReg .x8 = s.getReg .x8 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kD2 rfl (hc.sub 115 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kD2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tM (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 282) :
    ∃ t, Stp image b 3 (if s.getReg .x8 &&& 1#64 = 0#64 then 114 else 285) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kM rfl (hc.sub 282 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kM.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tM2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 285) :
    ∃ t, Stp image b 5 (if (s.getReg .x8 + 18446744073709551615#64) >>> 1 = 1#64 then 290 else 133) [.x5, .x8, .x9] s t ∧
      t.getReg .x8 = (s.getReg .x8 + 18446744073709551615#64) >>> 1 ∧
      t.getReg .x9 = s.getReg .x9 + 18446744073709551552#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kM2 rfl (hc.sub 285 5 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kM2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tQ0 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 291) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getReg .x6) + s.getMem (s.getReg .x9 + 120#64))) :
    ∃ t, Stp image b 5 296 [.x5, .x6, .x27] s t ∧
      t.getReg .x27 = (s.getMem (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getReg .x6) + s.getMem (s.getReg .x9 + 120#64)) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kQ0 rfl (hc.sub 291 5 (by decide)) s hpc (by simp only [Result.obligsSafe, kQ0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨ok_align8 h2, ok_to_av4 h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    by simp only [SymState.toState_getReg, kQ0.res, RegFile.get, E.eval, unop_wu0_eq, BitVec.add_zero]; rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ1 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 296) :
    ∃ t, Stp image b 2 (if s.getReg .x27 = 0#64 then 321 else 298) [.x10] s t ∧
      t.getReg .x10 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kQ1 rfl (hc.sub 296 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ1.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tQ2 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 298) :
    ∃ t, Stp image b 2 300 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kQ2 rfl (hc.sub 298 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ3 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 301) (h0 : Ok (s.getReg .x10)) (h1 : Ok (s.getReg .x9 + 88#64)) (h2 : Ok (s.getReg .x9 + 104#64)) (h3 : Ok (s.getReg .x9 + 120#64)) (h4 : Ok ((BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3))) :
    ∃ t, Stp image b 14 305 [.x5, .x6, .x11, .x29, .x30, .x31] s t ∧
      t.getReg .x5 = (s.getMem (BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3) <<< 32) >>> 32 ∧
      t.getReg .x11 = (s.getMem (BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3) <<< 32) >>> 32 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have r1 := symRun_safe_reloc kQ3a rfl (hc.sub 301 2 (by decide)) s hpc (by simp only [Result.obligsSafe, kQ3a.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h1)
  have p1 : kQ3a.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 301) - 0x1000#64) = ad b 303 := by
    dsimp only [kQ3a.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p1] at r1
  set s1 := kQ3a.res.st.toState s (ad b 303) with hs1
  have g1 : RegsPreserved [.x5, .x31] s s1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have s1_5 : s1.getReg .x5 = 3#64 := rfl
  have s1_31 : s1.getReg .x31 = s.getMem (s.getReg .x9 + 88#64) := rfl
  have q1 : s1.pc = ad b 303 := rfl
  obtain ⟨s2, r2, p2, r2_29, g2, m2⟩ := call29 hc (i := 303) (k := 311) rfl rfl rfl s1 q1
  have g12 : RegsPreserved [.x5, .x29, .x31] s s2 := g1.trans g2 (by decide) (by decide)
  have m12 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have s2_5 : s2.getReg .x5 = 3#64 := (g2 .x5 (by decide)).trans s1_5
  have s2_31 : s2.getReg .x31 = s.getMem (s.getReg .x9 + 88#64) := (g2 .x31 (by decide)).trans s1_31
  have s2_9 : s2.getReg .x9 = s.getReg .x9 := g12 .x9 (by decide)
  have s2_10 : s2.getReg .x10 = s.getReg .x10 := g12 .x10 (by decide)
  obtain ⟨s3, r3, p3, g3, s3_5, _, _, m3⟩ := msBucket_spec hc s2 p2
    (by rw [s2_5, s2_9, s2_10, s2_31, m12, m12, m12]; exact h4)
    (by rw [s2_9]; exact h3) (by rw [s2_9]; exact h2) (by rw [s2_10]; exact h0)
  rw [r2_29, hc.even] at p3
  rw [s2_5, s2_9, s2_10, s2_31, m12, m12, m12, m12] at s3_5
  have r4 := symRun_safe_reloc kQ3b rfl (hc.sub 304 1 (by decide)) s3 p3 (by trivial)
  have p4 : kQ3b.res.pc.eval s3 + (b + BitVec.ofNat 64 (4 * 304) - 0x1000#64) = ad b 305 := by
    dsimp only [kQ3b.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p4] at r4
  set t := kQ3b.res.st.toState s3 (ad b 305)
  have g4 : RegsPreserved [.x11] s3 t := SymState.regsPreserved rfl s3 _
  have m4 : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil rfl s3 _
  have g123 : RegsPreserved [.x5, .x6, .x29, .x30, .x31] s s3 := g12.trans g3 (by decide) (by decide)
  have t5 : t.getReg .x5 = s3.getReg .x5 := g4 .x5 (by decide)
  have t11 : t.getReg .x11 = s3.getReg .x5 + 18446744073709551615#64 := rfl
  exact ⟨t, ⟨((r1.trans r2).trans r3).trans r4, rfl, g123.trans g4 (by decide) (by decide)⟩,
    t5.trans s3_5, t11.trans (congrArg (· + 18446744073709551615#64) s3_5), fun a => (m4 a).trans ((m3 a).trans (m12 a))⟩

theorem tQ4 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 305) (h0 : Ok (s.getReg .x19 + 120#64)) (h1 : Ok (s.getReg .x19 + 88#64)) :
    ∃ t, Stp image b 3 308 [.x6] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 88#64 then s.getReg .x27 + 18446744073709551615#64 else if a = s.getReg .x19 + 120#64 then s.getReg .x11 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kQ4 rfl (hc.sub 305 3 (by decide)) s hpc (by simp only [Result.obligsSafe, kQ4.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kQ4.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kQ4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ5 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 308) (h0 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 2 (if s.getReg .x5 = 0#64 then 296 else 310) [.x27] s t ∧
      t.getReg .x27 = s.getMem (s.getReg .x10 + 16#64) >>> 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kQ5 rfl (hc.sub 308 2 (by decide)) s hpc (by simp only [Result.obligsSafe, kQ5.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨ok_sub16_align8 h0, ok_add22_av2 h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    by simp only [SymState.toState_getReg, kQ5.res, RegFile.get, E.eval, unop_hu6_eq]; rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ5.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tQ6 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 310) :
    ∃ t, Stp image b 1 82 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kQ6 rfl (hc.sub 310 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ6.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tX (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 321) (h0 : Ok (s.getReg .x2)) (h1 : Ok (s.getReg .x2 + 8#64)) (h2 : Ok (s.getReg .x2 + 16#64)) (h3 : Ok (s.getReg .x2 + 24#64)) (h4 : Ok (s.getReg .x2 + 32#64)) (h5 : Ok (s.getReg .x2 + 40#64)) (h6 : Ok (s.getReg .x2 + 48#64)) (h7 : Ok (s.getReg .x2 + 56#64)) (h8 : Ok (s.getReg .x2 + 64#64)) (h9 : Ok (s.getReg .x2 + 72#64)) (h10 : Ok (s.getReg .x2 + 80#64)) (h11 : Ok (s.getReg .x2 + 88#64)) (h12 : Ok (s.getReg .x2 + 96#64)) :
    ∃ t, Stp image b 14 335 [.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] s t ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧
      t.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) ∧
      t.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) ∧
      t.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) ∧
      t.getReg .x20 = s.getMem (s.getReg .x2 + 40#64) ∧
      t.getReg .x21 = s.getMem (s.getReg .x2 + 48#64) ∧
      t.getReg .x22 = s.getMem (s.getReg .x2 + 56#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x2 + 64#64) ∧
      t.getReg .x24 = s.getMem (s.getReg .x2 + 72#64) ∧
      t.getReg .x25 = s.getMem (s.getReg .x2 + 80#64) ∧
      t.getReg .x26 = s.getMem (s.getReg .x2 + 88#64) ∧
      t.getReg .x27 = s.getMem (s.getReg .x2 + 96#64) ∧
      t.getReg .x2 = s.getReg .x2 + 144#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kX rfl (CodeAt.sub hc 321 14 (by decide)) s hpc (by simp only [Result.obligsSafe, kX.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kX.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-! ### The frame, as the rest of the proof sees it

`ms_search` is entered at `en` and is at word 18 after `p` steps; from word 346 it is back in the caller after `q` steps. Words 14 to 345
are the same code in both images (`SearchAt`). The entry and the exit need not be: `tE` and `tX` are the 13 stores and the 13 loads that the
routine carries itself; an image may go through shared save and restore blocks instead, which also change `t4` on the way in and `t0` on
the way out. -/

/-- The entry: statement of `tE`, from `en`, in `p` steps. -/
def Enter (image : Image) (b en : Word) (p : Nat) : Prop :=
  ∀ (s : MachineState), s.pc = en → Ok (s.getReg .x2 + 18446744073709551472#64) → Ok (s.getReg .x2 + 18446744073709551480#64) → Ok (s.getReg .x2 + 18446744073709551488#64) → Ok (s.getReg .x2 + 18446744073709551496#64) → Ok (s.getReg .x2 + 18446744073709551504#64) → Ok (s.getReg .x2 + 18446744073709551512#64) → Ok (s.getReg .x2 + 18446744073709551520#64) → Ok (s.getReg .x2 + 18446744073709551528#64) → Ok (s.getReg .x2 + 18446744073709551536#64) → Ok (s.getReg .x2 + 18446744073709551544#64) → Ok (s.getReg .x2 + 18446744073709551552#64) → Ok (s.getReg .x2 + 18446744073709551560#64) → Ok (s.getReg .x2 + 18446744073709551568#64) → Ok (s.getReg .x2 + 18446744073709551576#64) →
    ∃ t, Stp image b p 18 ([.x2, .x9, .x18, .x19] ++ [.x29]) s t ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551472#64 ∧
      t.getReg .x9 = s.getReg .x10 ∧
      t.getReg .x18 = s.getReg .x12 ∧
      t.getReg .x19 = s.getReg .x11 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 18446744073709551576#64 then s.getReg .x10 else if a = s.getReg .x2 + 18446744073709551568#64 then s.getReg .x27 else if a = s.getReg .x2 + 18446744073709551560#64 then s.getReg .x26 else if a = s.getReg .x2 + 18446744073709551552#64 then s.getReg .x25 else if a = s.getReg .x2 + 18446744073709551544#64 then s.getReg .x24 else if a = s.getReg .x2 + 18446744073709551536#64 then s.getReg .x23 else if a = s.getReg .x2 + 18446744073709551528#64 then s.getReg .x22 else if a = s.getReg .x2 + 18446744073709551520#64 then s.getReg .x21 else if a = s.getReg .x2 + 18446744073709551512#64 then s.getReg .x20 else if a = s.getReg .x2 + 18446744073709551504#64 then s.getReg .x19 else if a = s.getReg .x2 + 18446744073709551496#64 then s.getReg .x18 else if a = s.getReg .x2 + 18446744073709551488#64 then s.getReg .x9 else if a = s.getReg .x2 + 18446744073709551480#64 then s.getReg .x8 else if a = s.getReg .x2 + 18446744073709551472#64 then s.getReg .x1 else s.getMem a

/-- The exit: statement of `tX` and of the return after it, in `q` steps. -/
def Leave (image : Image) (b : Word) (q : Nat) : Prop :=
  ∀ (s : MachineState), s.pc = ad b 321 → Ok (s.getReg .x2) → Ok (s.getReg .x2 + 8#64) → Ok (s.getReg .x2 + 16#64) → Ok (s.getReg .x2 + 24#64) → Ok (s.getReg .x2 + 32#64) → Ok (s.getReg .x2 + 40#64) → Ok (s.getReg .x2 + 48#64) → Ok (s.getReg .x2 + 56#64) → Ok (s.getReg .x2 + 64#64) → Ok (s.getReg .x2 + 72#64) → Ok (s.getReg .x2 + 80#64) → Ok (s.getReg .x2 + 88#64) → Ok (s.getReg .x2 + 96#64) →
    ∃ t, SafeSteps image s q q t ∧ t.pc = s.getMem (s.getReg .x2) &&& ~~~1#64 ∧
      RegsPreserved (.x5 :: [.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]) s t ∧
      t.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) ∧
      t.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) ∧
      t.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) ∧
      t.getReg .x20 = s.getMem (s.getReg .x2 + 40#64) ∧
      t.getReg .x21 = s.getMem (s.getReg .x2 + 48#64) ∧
      t.getReg .x22 = s.getMem (s.getReg .x2 + 56#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x2 + 64#64) ∧
      t.getReg .x24 = s.getMem (s.getReg .x2 + 72#64) ∧
      t.getReg .x25 = s.getMem (s.getReg .x2 + 80#64) ∧
      t.getReg .x26 = s.getMem (s.getReg .x2 + 88#64) ∧
      t.getReg .x27 = s.getMem (s.getReg .x2 + 96#64) ∧
      t.getReg .x2 = s.getReg .x2 + 144#64 ∧
      ∀ a, t.getMem a = s.getMem a

theorem enter_old (hc : CodeAt image b CODE_ms_search) : Enter image b b 18 := fun s hpc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => by
  obtain ⟨t, h, r⟩ := tE hc s (hpc.trans (BitVec.add_zero _).symm) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact ⟨t, ⟨h.run, h.pc, fun r hr => h.regs r fun hm => hr (List.mem_append_left _ hm)⟩, r⟩

theorem leave_old (hc : CodeAt image b CODE_ms_search) : Leave image b 15 := fun s hpc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => by
  obtain ⟨t, h, e1, r⟩ := tX hc s hpc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact ⟨_, h.run.trans (SafeSteps.of_ret hc 335 rfl t h.pc), congrArg (· &&& ~~~1#64) e1, fun r hr => h.regs r fun hm => hr (List.mem_cons_of_mem _ hm), r⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
