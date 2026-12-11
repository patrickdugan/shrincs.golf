import ShrincsGolfCandidate.Match.Machine.SrTopMain
import ShrincsGolfCandidate.Match.Machine.SgSave

/-! # Tree search: the frame of `ms_search` in the sign image (`SrFrameSG.lean`)

Sign enters `ms_search` with `addi sp, sp, -144 ; jal t4, save`, stores `a0` at `104(sp)`, runs the
un-unrolled clearing loops (`0x110000..0x128000` and `0x5b8000..0xdd3000`), and leaves with
`addi t0, sp, 144 ; j restore`. Words 20..301 match `CODE_ms_search[39..320]` at base
`SG_B_ms_search = SG_PC_ms_search - 76#64` (19 words before entry). -/

namespace ShrincsGolfCandidate.S2769.Machine

/-- Where word 0 of `ms_search` would be in the sign image: 19 words before its entry. -/
abbrev SG_B_ms_search : BitVec 64 := SG_PC_ms_search - 76#64

namespace Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe

theorem searchAt_sg : SearchAt signImage SG_B_ms_search := by
  have h := CodeAt.sub codeAt_SG_ms_search 20 282 (by decide +kernel)
  rw [show (CODE_SG_ms_search.drop 20).take 282 = (CODE_ms_search.drop 39).take 282 from by decide +kernel] at h
  refine ⟨?_⟩
  rw [show ad SG_B_ms_search 39 = SG_PC_ms_search + BitVec.ofNat 64 (4 * 20) from by decide]
  exact h

end Sr

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block kEs := symRun {} (bS 14 4) 0x1000#64 4
shrincs_block kXs := symRun {} ((CODE_SG_ms_search.drop 302).take 2) 0x1000#64 2
shrincs_block kXr := symRun {} ((CODE_restore.drop 0).take 14) 0x1000#64 14

private theorem tEs_sg (s : MachineState) (hpc : s.pc = ad SG_B_ms_search 21) (h0 : Ok (s.getReg .x2 + 104#64)) :
    ∃ t, Stp signImage SG_B_ms_search 4 25 [.x9, .x18, .x19] s t ∧
      t.getReg .x9 = s.getReg .x10 ∧
      t.getReg .x18 = s.getReg .x12 ∧
      t.getReg .x19 = s.getReg .x11 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 104#64 then s.getReg .x10 else s.getMem a := by
  have hc : CodeAt signImage (ad SG_B_ms_search 21) (bS 14 4) := by
    have h := CodeAt.sub codeAt_SG_ms_search 2 4 (by decide +kernel)
    rw [show (CODE_SG_ms_search.drop 2).take 4 = bS 14 4 from by decide +kernel,
      show SG_PC_ms_search + BitVec.ofNat 64 (4 * 2) = ad SG_B_ms_search 21 from by decide] at h
    exact h
  refine ⟨_, ⟨symRun_safe_reloc kEs rfl hc s hpc (by simp only [Result.obligsSafe, kEs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, kEs.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kEs.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem ok_nat {a : Word} (h : Ok a) : a.toNat % 8 = 0 ∧ a.toNat + 8 ≤ MEMORY_BYTES := by
  have h' : (decide (a.toNat + 8 ≤ MEMORY_BYTES) && decide (a.toNat % 8 = 0)) = true := safeAccessValid_accessValid h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  exact ⟨h'.2, h'.1⟩

theorem frk {v : Word} {F : Nat} (h : v + 18446744073709551472#64 = BitVec.ofNat 64 F) (k : Nat) (c : Word) (hc : c = 18446744073709551472#64 + BitVec.ofNat 64 k) :
    v + c = BitVec.ofNat 64 (F + k) := by
  rw [hc, ← BitVec.add_assoc, h, bv_ofNat_add]

theorem enter_mem {s t1 : MachineState} {F : Nat} (a : Word) (r10 : t1.getReg .x10 = s.getReg .x10)
    (sl : ∀ i, 0 ≤ i → i < 13 → t1.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (SgSave.saveReg i))
    (ou : ∀ a, (∀ i, 0 ≤ i → i < 13 → a ≠ BitVec.ofNat 64 (F + (96 - 8 * i))) → t1.getMem a = s.getMem a) :
    (if a = BitVec.ofNat 64 (F + 104) then t1.getReg .x10 else t1.getMem a) = if a = BitVec.ofNat 64 (F + 104) then s.getReg .x10 else if a = BitVec.ofNat 64 (F + 96) then s.getReg .x27 else if a = BitVec.ofNat 64 (F + 88) then s.getReg .x26 else if a = BitVec.ofNat 64 (F + 80) then s.getReg .x25 else if a = BitVec.ofNat 64 (F + 72) then s.getReg .x24 else if a = BitVec.ofNat 64 (F + 64) then s.getReg .x23 else if a = BitVec.ofNat 64 (F + 56) then s.getReg .x22 else if a = BitVec.ofNat 64 (F + 48) then s.getReg .x21 else if a = BitVec.ofNat 64 (F + 40) then s.getReg .x20 else if a = BitVec.ofNat 64 (F + 32) then s.getReg .x19 else if a = BitVec.ofNat 64 (F + 24) then s.getReg .x18 else if a = BitVec.ofNat 64 (F + 16) then s.getReg .x9 else if a = BitVec.ofNat 64 (F + 8) then s.getReg .x8 else if a = BitVec.ofNat 64 F then s.getReg .x1 else s.getMem a := by
  by_cases c104 : a = BitVec.ofNat 64 (F + 104)
  · rw [if_pos c104, if_pos c104]; exact r10
  rw [if_neg c104, if_neg c104]
  by_cases c96 : a = BitVec.ofNat 64 (F + 96)
  · rw [if_pos c96, c96]; exact SgSave.slot_at sl 0 96 (by decide) (by decide) rfl
  rw [if_neg c96]
  by_cases c88 : a = BitVec.ofNat 64 (F + 88)
  · rw [if_pos c88, c88]; exact SgSave.slot_at sl 1 88 (by decide) (by decide) rfl
  rw [if_neg c88]
  by_cases c80 : a = BitVec.ofNat 64 (F + 80)
  · rw [if_pos c80, c80]; exact SgSave.slot_at sl 2 80 (by decide) (by decide) rfl
  rw [if_neg c80]
  by_cases c72 : a = BitVec.ofNat 64 (F + 72)
  · rw [if_pos c72, c72]; exact SgSave.slot_at sl 3 72 (by decide) (by decide) rfl
  rw [if_neg c72]
  by_cases c64 : a = BitVec.ofNat 64 (F + 64)
  · rw [if_pos c64, c64]; exact SgSave.slot_at sl 4 64 (by decide) (by decide) rfl
  rw [if_neg c64]
  by_cases c56 : a = BitVec.ofNat 64 (F + 56)
  · rw [if_pos c56, c56]; exact SgSave.slot_at sl 5 56 (by decide) (by decide) rfl
  rw [if_neg c56]
  by_cases c48 : a = BitVec.ofNat 64 (F + 48)
  · rw [if_pos c48, c48]; exact SgSave.slot_at sl 6 48 (by decide) (by decide) rfl
  rw [if_neg c48]
  by_cases c40 : a = BitVec.ofNat 64 (F + 40)
  · rw [if_pos c40, c40]; exact SgSave.slot_at sl 7 40 (by decide) (by decide) rfl
  rw [if_neg c40]
  by_cases c32 : a = BitVec.ofNat 64 (F + 32)
  · rw [if_pos c32, c32]; exact SgSave.slot_at sl 8 32 (by decide) (by decide) rfl
  rw [if_neg c32]
  by_cases c24 : a = BitVec.ofNat 64 (F + 24)
  · rw [if_pos c24, c24]; exact SgSave.slot_at sl 9 24 (by decide) (by decide) rfl
  rw [if_neg c24]
  by_cases c16 : a = BitVec.ofNat 64 (F + 16)
  · rw [if_pos c16, c16]; exact SgSave.slot_at sl 10 16 (by decide) (by decide) rfl
  rw [if_neg c16]
  by_cases c8 : a = BitVec.ofNat 64 (F + 8)
  · rw [if_pos c8, c8]; exact SgSave.slot_at sl 11 8 (by decide) (by decide) rfl
  rw [if_neg c8]
  by_cases c0 : a = BitVec.ofNat 64 F
  · rw [if_pos c0, c0]
    have h := SgSave.slot_at sl 12 0 (by decide) (by decide) rfl
    rw [Nat.add_zero] at h; exact h
  rw [if_neg c0]
  exact ou a fun i _ hi e => by
    interval_cases i <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.add_zero] at e
    · exact c96 e
    · exact c88 e
    · exact c80 e
    · exact c72 e
    · exact c64 e
    · exact c56 e
    · exact c48 e
    · exact c40 e
    · exact c32 e
    · exact c24 e
    · exact c16 e
    · exact c8 e
    · exact c0 e

/-- **Entry of `ms_search` in sign**: `addi sp, -144; jal t4, save`, words 2..5, then `entryR_sg`. -/
theorem frameIn_sg : FrameIn id Pre signImage SG_B_ms_search SG_PC_ms_search := fun T s hT hpc P => by
  obtain ⟨F8, F0, F1⟩ := hT.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have k0 : s.getReg .x2 + 18446744073709551472#64 = BitVec.ofNat 64 (T.F + 0) := spk P.sp (by omega) rfl (by decide)
  have k8 : s.getReg .x2 + 18446744073709551480#64 = BitVec.ofNat 64 (T.F + 8) := spk P.sp (by omega) rfl (by decide)
  have k16 : s.getReg .x2 + 18446744073709551488#64 = BitVec.ofNat 64 (T.F + 16) := spk P.sp (by omega) rfl (by decide)
  have k24 : s.getReg .x2 + 18446744073709551496#64 = BitVec.ofNat 64 (T.F + 24) := spk P.sp (by omega) rfl (by decide)
  have k32 : s.getReg .x2 + 18446744073709551504#64 = BitVec.ofNat 64 (T.F + 32) := spk P.sp (by omega) rfl (by decide)
  have k40 : s.getReg .x2 + 18446744073709551512#64 = BitVec.ofNat 64 (T.F + 40) := spk P.sp (by omega) rfl (by decide)
  have k48 : s.getReg .x2 + 18446744073709551520#64 = BitVec.ofNat 64 (T.F + 48) := spk P.sp (by omega) rfl (by decide)
  have k56 : s.getReg .x2 + 18446744073709551528#64 = BitVec.ofNat 64 (T.F + 56) := spk P.sp (by omega) rfl (by decide)
  have k64 : s.getReg .x2 + 18446744073709551536#64 = BitVec.ofNat 64 (T.F + 64) := spk P.sp (by omega) rfl (by decide)
  have k72 : s.getReg .x2 + 18446744073709551544#64 = BitVec.ofNat 64 (T.F + 72) := spk P.sp (by omega) rfl (by decide)
  have k80 : s.getReg .x2 + 18446744073709551552#64 = BitVec.ofNat 64 (T.F + 80) := spk P.sp (by omega) rfl (by decide)
  have k88 : s.getReg .x2 + 18446744073709551560#64 = BitVec.ofNat 64 (T.F + 88) := spk P.sp (by omega) rfl (by decide)
  have k96 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 (T.F + 96) := spk P.sp (by omega) rfl (by decide)
  have k104 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (T.F + 104) := spk P.sp (by omega) rfl (by decide)
  obtain ⟨t1, st1, p1, x2, r1, sl, ou⟩ := SgSave.pro_spec_safe (CodeAt.sub codeAt_SG_ms_search 0 2 (by decide +kernel)) 0 (by decide) 0xf70#12 8748#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide)
    s (hpc.trans (by decide)) T.F (by rw [show signExtend12 0xf70#12 = 18446744073709551472#64 from by decide, k0, Nat.add_zero]) F8 (by omega)
    (fun i _ hi => Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega))
  have q104 : t1.getReg .x2 + 104#64 = BitVec.ofNat 64 (T.F + 104) := by rw [x2, bv_ofNat_add]
  obtain ⟨s1, ⟨st2, tp, tr⟩, g9, g18, g19, m2⟩ := tEs_sg t1 (p1.trans (by decide)) (by rw [q104]; exact ok (by omega) (by omega) (Or.inr (by omega)))
  have h1 : Stp signImage SG_B_ms_search 20 25 ([.x2, .x9, .x18, .x19] ++ [.x29]) s s1 :=
    ⟨st1.trans st2, tp, fun r hr => by rw [tr r (by revert hr; cases r <;> decide), r1 r (by revert hr; cases r <;> decide) (by revert hr; cases r <;> decide)]⟩
  have m1 : ∀ a, s1.getMem a = if a = BitVec.ofNat 64 (T.F + 104) then s.getReg .x10 else if a = BitVec.ofNat 64 (T.F + 96) then s.getReg .x27 else if a = BitVec.ofNat 64 (T.F + 88) then s.getReg .x26 else if a = BitVec.ofNat 64 (T.F + 80) then s.getReg .x25 else if a = BitVec.ofNat 64 (T.F + 72) then s.getReg .x24 else if a = BitVec.ofNat 64 (T.F + 64) then s.getReg .x23 else if a = BitVec.ofNat 64 (T.F + 56) then s.getReg .x22 else if a = BitVec.ofNat 64 (T.F + 48) then s.getReg .x21 else if a = BitVec.ofNat 64 (T.F + 40) then s.getReg .x20 else if a = BitVec.ofNat 64 (T.F + 32) then s.getReg .x19 else if a = BitVec.ofNat 64 (T.F + 24) then s.getReg .x18 else if a = BitVec.ofNat 64 (T.F + 16) then s.getReg .x9 else if a = BitVec.ofNat 64 (T.F + 8) then s.getReg .x8 else if a = BitVec.ofNat 64 T.F then s.getReg .x1 else s.getMem a := fun a => by
    rw [m2 a, q104]; exact enter_mem a (r1 _ (by decide) (by decide)) sl ou
  have o1 : MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s s1 := out_of (ws := [T.F + 0, T.F + 8, T.F + 16, T.F + 24, T.F + 32, T.F + 40, T.F + 48, T.F + 56, T.F + 64, T.F + 72, T.F + 80, T.F + 88, T.F + 96, T.F + 104]) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13⟩ := hx
      rw [m1, if_neg x13, if_neg x12, if_neg x11, if_neg x10, if_neg x9, if_neg x8, if_neg x7, if_neg x6, if_neg x5, if_neg x4, if_neg x3, if_neg x2, if_neg x1, if_neg (by simpa using x0)]) (by simp; omega)
  have sv : Sav T s s1 := by
    have g : ∀ x y, x ≤ 104 → y ≤ 104 → x ≠ y → BitVec.ofNat 64 (T.F + x) ≠ BitVec.ofNat 64 (T.F + y) := fun x y _ _ h => ne' (by omega) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · show s1.getMem _ = _; rw [m1, if_pos rfl, P.a0]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show s1.getMem _ = _; rw [m1, if_neg (g 0 104 (by decide) (by decide) (by decide)), if_neg (g 0 96 (by decide) (by decide) (by decide)), if_neg (g 0 88 (by decide) (by decide) (by decide)), if_neg (g 0 80 (by decide) (by decide) (by decide)), if_neg (g 0 72 (by decide) (by decide) (by decide)), if_neg (g 0 64 (by decide) (by decide) (by decide)), if_neg (g 0 56 (by decide) (by decide) (by decide)), if_neg (g 0 48 (by decide) (by decide) (by decide)), if_neg (g 0 40 (by decide) (by decide) (by decide)), if_neg (g 0 32 (by decide) (by decide) (by decide)), if_neg (g 0 24 (by decide) (by decide) (by decide)), if_neg (g 0 16 (by decide) (by decide) (by decide)), if_neg (g 0 8 (by decide) (by decide) (by decide)), if_pos (by simp)]
      · show s1.getMem _ = _; rw [m1, if_neg (g 8 104 (by decide) (by decide) (by decide)), if_neg (g 8 96 (by decide) (by decide) (by decide)), if_neg (g 8 88 (by decide) (by decide) (by decide)), if_neg (g 8 80 (by decide) (by decide) (by decide)), if_neg (g 8 72 (by decide) (by decide) (by decide)), if_neg (g 8 64 (by decide) (by decide) (by decide)), if_neg (g 8 56 (by decide) (by decide) (by decide)), if_neg (g 8 48 (by decide) (by decide) (by decide)), if_neg (g 8 40 (by decide) (by decide) (by decide)), if_neg (g 8 32 (by decide) (by decide) (by decide)), if_neg (g 8 24 (by decide) (by decide) (by decide)), if_neg (g 8 16 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 16 104 (by decide) (by decide) (by decide)), if_neg (g 16 96 (by decide) (by decide) (by decide)), if_neg (g 16 88 (by decide) (by decide) (by decide)), if_neg (g 16 80 (by decide) (by decide) (by decide)), if_neg (g 16 72 (by decide) (by decide) (by decide)), if_neg (g 16 64 (by decide) (by decide) (by decide)), if_neg (g 16 56 (by decide) (by decide) (by decide)), if_neg (g 16 48 (by decide) (by decide) (by decide)), if_neg (g 16 40 (by decide) (by decide) (by decide)), if_neg (g 16 32 (by decide) (by decide) (by decide)), if_neg (g 16 24 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 24 104 (by decide) (by decide) (by decide)), if_neg (g 24 96 (by decide) (by decide) (by decide)), if_neg (g 24 88 (by decide) (by decide) (by decide)), if_neg (g 24 80 (by decide) (by decide) (by decide)), if_neg (g 24 72 (by decide) (by decide) (by decide)), if_neg (g 24 64 (by decide) (by decide) (by decide)), if_neg (g 24 56 (by decide) (by decide) (by decide)), if_neg (g 24 48 (by decide) (by decide) (by decide)), if_neg (g 24 40 (by decide) (by decide) (by decide)), if_neg (g 24 32 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 32 104 (by decide) (by decide) (by decide)), if_neg (g 32 96 (by decide) (by decide) (by decide)), if_neg (g 32 88 (by decide) (by decide) (by decide)), if_neg (g 32 80 (by decide) (by decide) (by decide)), if_neg (g 32 72 (by decide) (by decide) (by decide)), if_neg (g 32 64 (by decide) (by decide) (by decide)), if_neg (g 32 56 (by decide) (by decide) (by decide)), if_neg (g 32 48 (by decide) (by decide) (by decide)), if_neg (g 32 40 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 40 104 (by decide) (by decide) (by decide)), if_neg (g 40 96 (by decide) (by decide) (by decide)), if_neg (g 40 88 (by decide) (by decide) (by decide)), if_neg (g 40 80 (by decide) (by decide) (by decide)), if_neg (g 40 72 (by decide) (by decide) (by decide)), if_neg (g 40 64 (by decide) (by decide) (by decide)), if_neg (g 40 56 (by decide) (by decide) (by decide)), if_neg (g 40 48 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 48 104 (by decide) (by decide) (by decide)), if_neg (g 48 96 (by decide) (by decide) (by decide)), if_neg (g 48 88 (by decide) (by decide) (by decide)), if_neg (g 48 80 (by decide) (by decide) (by decide)), if_neg (g 48 72 (by decide) (by decide) (by decide)), if_neg (g 48 64 (by decide) (by decide) (by decide)), if_neg (g 48 56 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 56 104 (by decide) (by decide) (by decide)), if_neg (g 56 96 (by decide) (by decide) (by decide)), if_neg (g 56 88 (by decide) (by decide) (by decide)), if_neg (g 56 80 (by decide) (by decide) (by decide)), if_neg (g 56 72 (by decide) (by decide) (by decide)), if_neg (g 56 64 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 64 104 (by decide) (by decide) (by decide)), if_neg (g 64 96 (by decide) (by decide) (by decide)), if_neg (g 64 88 (by decide) (by decide) (by decide)), if_neg (g 64 80 (by decide) (by decide) (by decide)), if_neg (g 64 72 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 72 104 (by decide) (by decide) (by decide)), if_neg (g 72 96 (by decide) (by decide) (by decide)), if_neg (g 72 88 (by decide) (by decide) (by decide)), if_neg (g 72 80 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 80 104 (by decide) (by decide) (by decide)), if_neg (g 80 96 (by decide) (by decide) (by decide)), if_neg (g 80 88 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 88 104 (by decide) (by decide) (by decide)), if_neg (g 88 96 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 96 104 (by decide) (by decide) (by decide)), if_pos rfl]
  have hE2 : CodeAt signImage (ad SG_B_ms_search 25) (bS 18 6) := by
    have h := CodeAt.sub codeAt_SG_ms_search 6 6 (by decide +kernel)
    rw [show (CODE_SG_ms_search.drop 6).take 6 = bS 18 6 from by decide +kernel,
      show SG_PC_ms_search + BitVec.ofNat 64 (4 * 6) = ad SG_B_ms_search 25 from by decide] at h; exact h
  have hZ1 : CodeAt signImage (ad SG_B_ms_search 31) (bS 24 3) := by
    have h := CodeAt.sub codeAt_SG_ms_search 12 3 (by decide +kernel)
    rw [show (CODE_SG_ms_search.drop 12).take 3 = bS 24 3 from by decide +kernel,
      show SG_PC_ms_search + BitVec.ofNat 64 (4 * 12) = ad SG_B_ms_search 31 from by decide] at h; exact h
  have hZ2 : CodeAt signImage (ad SG_B_ms_search 34) (bS 27 2) := by
    have h := CodeAt.sub codeAt_SG_ms_search 15 2 (by decide +kernel)
    rw [show (CODE_SG_ms_search.drop 15).take 2 = bS 27 2 from by decide +kernel,
      show SG_PC_ms_search + BitVec.ofNat 64 (4 * 15) = ad SG_B_ms_search 34 from by decide] at h; exact h
  have hZ3 : CodeAt signImage (ad SG_B_ms_search 36) (bS 24 3) := by
    have h := CodeAt.sub codeAt_SG_ms_search 17 3 (by decide +kernel)
    rw [show (CODE_SG_ms_search.drop 17).take 3 = bS 24 3 from by decide +kernel,
      show SG_PC_ms_search + BitVec.ofNat 64 (4 * 17) = ad SG_B_ms_search 36 from by decide] at h; exact h
  obtain ⟨t, ht⟩ := entryR_sg searchAt_sg hE2 hZ1 hZ2 hZ3 hT P h1 ((tr .x2 (by decide)).trans x2) (g9.trans (r1 _ (by decide) (by decide)))
    (g18.trans (r1 _ (by decide) (by decide))) (g19.trans (r1 _ (by decide) (by decide))) o1 sv
  exact ⟨t, 20 + 3224075, le_rfl, ht⟩

/-- **Exit of `ms_search` in sign**: `addi t0, sp, 144 ; j restore`, the thirteen loads, `addi sp, t0, 0 ; ret`. -/
theorem leave_sg : Leave signImage SG_B_ms_search 17 := fun s hpc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => by
  have r1 := symRun_safe_reloc kXs rfl (CodeAt.sub codeAt_SG_ms_search 302 2 (by decide +kernel)) s (hpc.trans (by decide)) (by trivial)
  set u := kXs.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u2 : u.getReg .x2 = s.getReg .x2 := ur .x2 (by decide)
  have u5 : u.getReg .x5 = s.getReg .x2 + 144#64 := by
    rw [hu, SymState.toState_getReg]; simp [kXs.res, RegFile.get, E.eval, BinOp.eval]
  have up : u.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 0) := by rw [hu, SymState.toState_pc]; dsimp only [kXs.res, E.eval]; rfl
  have r2 := symRun_safe_reloc kXr rfl (CodeAt.sub codeAt_SG_restore 0 14 (by decide)) u up (by
    simp only [Result.obligsSafe, kXr.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, u2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> with_reducible assumption)
  set v := kXr.res.st.toState u _ with hv
  have vr : RegsPreserved [.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u v := SymState.regsPreserved rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [kXr.res, E.eval])
  have r3 := SafeSteps.of_ret codeAt_SG_restore 14 rfl v vp
  have ld : ∀ (r : Reg) (o : Nat), v.getReg r = u.getMem (u.getReg .x2 + BitVec.ofNat 64 o) → v.getReg r = s.getMem (s.getReg .x2 + BitVec.ofNat 64 o) := by
    intro r o h; rw [h, u2, um]
  have g1 : v.getReg .x1 = s.getMem (s.getReg .x2) := by
    have h := ld .x1 0 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
    rwa [BitVec.add_zero] at h
  have g8 : v.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) := ld _ 8 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g9 : v.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) := ld _ 16 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g18 : v.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) := ld _ 24 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g19 : v.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) := ld _ 32 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g20 : v.getReg .x20 = s.getMem (s.getReg .x2 + 40#64) := ld _ 40 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g21 : v.getReg .x21 = s.getMem (s.getReg .x2 + 48#64) := ld _ 48 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g22 : v.getReg .x22 = s.getMem (s.getReg .x2 + 56#64) := ld _ 56 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g23 : v.getReg .x23 = s.getMem (s.getReg .x2 + 64#64) := ld _ 64 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g24 : v.getReg .x24 = s.getMem (s.getReg .x2 + 72#64) := ld _ 72 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g25 : v.getReg .x25 = s.getMem (s.getReg .x2 + 80#64) := ld _ 80 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g26 : v.getReg .x26 = s.getMem (s.getReg .x2 + 88#64) := ld _ 88 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g27 : v.getReg .x27 = s.getMem (s.getReg .x2 + 96#64) := ld _ 96 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g2 : v.getReg .x2 = s.getReg .x2 + 144#64 := by
    rw [← u5, hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval]
  clear_value v u
  have s17 : SafeSteps signImage s 17 17 (v.setPC (v.getReg .x1 &&& ~~~1#64)) := (r1.trans r2).trans r3
  refine ⟨_, s17, ?_, fun r hr => ?_, ?_⟩
  · show v.getReg .x1 &&& ~~~1#64 = _
    rw [g1]
  · rw [MachineState.getReg_setPC, vr r (by revert hr; cases r <;> decide), ur r (by revert hr; cases r <;> decide)]
  · simp only [MachineState.getReg_setPC, MachineState.getMem_setPC]
    exact ⟨g8, g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g2, fun a => (vm a).trans (um a)⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
