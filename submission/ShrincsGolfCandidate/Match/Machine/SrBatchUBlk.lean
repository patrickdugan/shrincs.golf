import ShrincsGolfCandidate.Match.Machine.SrBatchNeed

/-! # Tree search, second phase: the straight-line blocks between the calls. `uN` starts at instruction `N` of `ms_search`. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

theorem evO (x y : Word) : BinOp.or.eval x y = x ||| y := rfl
theorem evLr (x y : Word) : BinOp.sll.eval x y = x <<< (y.toNat % 64) := rfl
macro "sr_ev2" b:ident : tactic => `(tactic| (simp only [Result.obligsSafe, SymState.toState_getMem, $b:ident, Oblig.allSafe, Oblig.holdsSafe, memEval, Addr.eval, E.eval, evA, evN, evO,
  evL _ 16 (by decide), evL _ 32 (by decide), evL _ 6 (by decide), evL _ 5 (by decide), evL _ 3 (by decide), evL _ 1 (by decide), evR _ 32 (by decide), evR _ 48 (by decide),
  BitVec.add_zero] <;> try simp only [evLr]))

shrincs_block cu200 := symRun { noAlias := true } (bs 194 7) 0x1000#64 9
theorem u200 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 194) (h0 : Ok ((((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64))) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (s.getReg .x9 + 104#64)) :
    ∃ t, Stp image b 7 201 [.x5, .x6, .x26, .x27] s t ∧
      t.getReg .x5 = (((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x6 = s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x26 = 0#64 ∧
      t.getReg .x27 = ((s.getMem ((((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64))) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu200 rfl (hc.sub 194 7 (by decide)) s hpc (by sr_ev2 cu200.res; exact ⟨ok_align8 h0, ok_to_av4 h0, h1, h2⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl),
    by simp only [SymState.toState_getReg, cu200.res, RegFile.get, E.eval, evA, evL _ 1 (by decide), evLr, unop_wu0_eq, BitVec.add_zero], SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu200.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu209 := symRun { noAlias := true } (bs 201 1) 0x1000#64 9
theorem u209 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 201) :
    ∃ t, Stp image b 1 (if s.getReg .x27 = 0#64 then 251 else 202) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu209 rfl (hc.sub 201 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu209.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu210 := symRun { noAlias := true } (bs 202 1) 0x1000#64 9
theorem u210 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 202) :
    ∃ t, Stp image b 1 203 [.x14] s t ∧
      t.getReg .x14 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu210 rfl (hc.sub 202 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu210.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu212 := symRun { noAlias := true } (bs 204 2) 0x1000#64 2
theorem u212 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 204) :
    ∃ t, Stp image b 2 206 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu212 rfl (hc.sub 204 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu212.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu215 := symRun { noAlias := true } (bs 207 3) 0x1000#64 3
theorem u215 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 207) :
    ∃ t, Stp image b 3 (if ((s.getReg .x8) <<< 1).toNat < (s.getReg .x20).toNat then 210 else 211) [.x5, .x31] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 1 ∧
      t.getReg .x31 = s.getReg .x23 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu215 rfl (hc.sub 207 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu215.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu218 := symRun { noAlias := true } (bs 210 1) 0x1000#64 9
theorem u218 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 210) (h0 : Ok (s.getReg .x9 + 88#64)) :
    ∃ t, Stp image b 1 211 [.x31] s t ∧
      t.getReg .x31 = s.getMem (s.getReg .x9 + 88#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu218 rfl (hc.sub 210 1 (by decide)) s hpc (by sr_ev2 cu218.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu218.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem decode_jr29 : decodeInstruction 0x000e8067#32 = some (.base (.JALR .x0 .x29 0#12)) := rfl

theorem of_jr29 {code : List (BitVec 32)} (hcode : CodeAt image b code) (idx : Nat) (hw : code[idx]? = some 0x000e8067#32)
    (s : MachineState) (hpc : s.pc = ad b idx) :
    SafeSteps image s 1 1 (s.setPC (s.getReg .x29 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x29 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_jr29]
  have hs : ordinaryStep s (.base (.JALR .x0 .x29 0#12)) = some (s.setPC (s.getReg .x29 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)

theorem call29 (hc : SearchAt image b) {i k : Nat} {w : BitVec 32} {off : BitVec 21}
    (hw : CODE_ms_search[i]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x29 off)))
    (ho : BitVec.ofNat 64 (4 * i) + signExtend21 off = BitVec.ofNat 64 (4 * k))
    (s : MachineState) (hpc : s.pc = ad b i) (hi : 39 ≤ i ∧ i + 1 ≤ 321 := by decide) :
    ∃ t, SafeSteps image s 1 1 t ∧ t.pc = ad b k ∧ t.getReg .x29 = ad b (i + 1) ∧ RegsPreserved [.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 : ((CODE_ms_search.drop i).take 1)[0]? = some w := by
    rw [List.getElem?_take, if_pos (by decide), List.getElem?_drop]; exact hw
  have hf : fetch image s = some (.base (.JAL .x29 off)) := by
    rw [CodeAt.fetch_at (hc.sub i 1 hi) 0 w h0 s (hpc.trans (BitVec.add_zero _).symm), hd]
  have hs : ordinaryStep s (.base (.JAL .x29 off)) = some ((s.setReg .x29 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  refine ⟨_, SafeSteps.step hf hs trivial (SafeSteps.refl _), ?_, ?_, fun r hr => ?_, fun a => rfl⟩
  · show s.pc + signExtend21 off = ad b k; rw [hpc, ad, BitVec.add_assoc, ho]
  · rw [← adAdd b i 1, ← hpc]; rfl
  · rw [MachineState.getReg_setPC]
    have hne : r ≠ .x29 := by simpa using hr
    cases r <;> first | rfl | exact absurd rfl hne

shrincs_block cuBucket := symRun { noAlias := true } (bs 311 9) 0x1000#64 9

/-- Shared `ms_bucket` helper (`CODE_ms_search[311..320]`): returns via `jr x29`. -/
theorem msBucket_spec (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 311)
    (h0 : Ok ((s.getReg .x5 <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) + ((s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3)))
    (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (s.getReg .x9 + 104#64)) (h3 : Ok (s.getReg .x10)) :
    ∃ t, SafeSteps image s 10 10 t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x30] s t ∧
      t.getReg .x5 = (s.getMem ((s.getReg .x5 <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) + ((s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3)) <<< 32) >>> 32 ∧
      t.getReg .x6 = s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x30 = (s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have r1 := symRun_safe_reloc cuBucket rfl (hc.sub 311 9 (by decide)) s hpc (by sr_ev2 cuBucket.res; exact ⟨ok_align8 h0, ok_to_av4 h0, h1, h2, h3⟩)
  have p1 : cuBucket.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 311) - 0x1000#64) = ad b 320 := by
    dsimp only [cuBucket.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p1] at r1
  have hcode : CodeAt image (ad b 320) (bs 320 1) := hc.sub 320 1 (by decide)
  have r2 := of_jr29 hcode 0 rfl (cuBucket.res.st.toState s (ad b 320)) (BitVec.add_zero _).symm
  have g1 : RegsPreserved [.x5, .x6, .x30] s (cuBucket.res.st.toState s (ad b 320)) := SymState.regsPreserved rfl s _
  refine ⟨_, r1.trans r2, by show (cuBucket.res.st.toState s (ad b 320)).getReg .x29 &&& ~~~1#64 = _; rw [g1 .x29 (by decide)], fun r hr => by rw [MachineState.getReg_setPC]; exact g1 r hr,
    by rw [MachineState.getReg_setPC]; simp only [SymState.toState_getReg, cuBucket.res, RegFile.get, E.eval, evA, evN, evL _ 3 (by decide), evLr, unop_wu0_eq],
    by rw [MachineState.getReg_setPC]; rfl,
    by rw [MachineState.getReg_setPC]; simp only [SymState.toState_getReg, cuBucket.res, RegFile.get, E.eval, evN, evL _ 3 (by decide)],
    fun a => by rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a⟩

shrincs_block cu219a := symRun { noAlias := true } (bs 211 1) 0x1000#64 1
theorem u219 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 211) (h0 : Ok (((s.getReg .x5 ||| 1#64) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) + ((s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3))) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (s.getReg .x9 + 104#64)) (h3 : Ok (s.getReg .x10)) :
    ∃ t, Stp image b 12 213 [.x5, .x6, .x29, .x30] s t ∧
      t.getReg .x5 = (s.getMem (((s.getReg .x5 ||| 1#64) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) + ((s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3)) <<< 32) >>> 32 ∧
      t.getReg .x6 = s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x30 = (s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have r1 := symRun_safe_reloc cu219a rfl (hc.sub 211 1 (by decide)) s hpc (by trivial)
  have p1 : cu219a.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 211) - 0x1000#64) = ad b 212 := by
    dsimp only [cu219a.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p1] at r1
  have g1 : RegsPreserved [.x5] s (cu219a.res.st.toState s (ad b 212)) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (cu219a.res.st.toState s (ad b 212)).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x5_1 : (cu219a.res.st.toState s (ad b 212)).getReg .x5 = s.getReg .x5 ||| 1#64 := rfl
  have q1 : (cu219a.res.st.toState s (ad b 212)).pc = ad b 212 := rfl
  generalize cu219a.res.st.toState s (ad b 212) = s1 at *
  obtain ⟨s2, r2, p2, ra2, g2, m2⟩ := call29 hc (i := 212) (k := 311) rfl rfl (by decide) s1 q1
  have k2 : ∀ r, r ≠ .x5 → r ≠ .x29 → s2.getReg r = s.getReg r := fun r h5 h29 =>
    (g2 r (by simpa using h29)).trans (g1 r (by simpa using h5))
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have x5_2 : s2.getReg .x5 = s.getReg .x5 ||| 1#64 := (g2 .x5 (by decide)).trans x5_1
  obtain ⟨t, r3, p3, g3, t5, t6, t30, m3⟩ := msBucket_spec hc s2 p2
    (by rw [x5_2, k2 .x9 (by decide) (by decide), k2 .x10 (by decide) (by decide), k2 .x31 (by decide) (by decide), M2, M2, M2]; exact h0)
    (by rw [k2 .x9 (by decide) (by decide)]; exact h1)
    (by rw [k2 .x9 (by decide) (by decide)]; exact h2)
    (by rw [k2 .x10 (by decide) (by decide)]; exact h3)
  rw [ra2, hc.even] at p3
  rw [x5_2, k2 .x9 (by decide) (by decide), k2 .x10 (by decide) (by decide), k2 .x31 (by decide) (by decide), M2, M2, M2, M2] at t5
  rw [k2 .x9 (by decide) (by decide), M2] at t6
  rw [k2 .x10 (by decide) (by decide), k2 .x31 (by decide) (by decide), M2] at t30
  refine ⟨t, ⟨(r1.trans r2).trans r3, p3, fun r hr => ?_⟩, t5, t6, t30, fun a => (m3 a).trans (M2 a)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  exact (g3 r (by simp [hr])).trans (k2 r hr.1 hr.2.2.1)

shrincs_block cu229 := symRun { noAlias := true } (bs 213 1) 0x1000#64 3
theorem u229 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 213) (h0 : Ok (s.getReg .x2 + 112#64)) :
    ∃ t, Stp image b 1 214 [] s t ∧
      t.getReg .x5 = s.getReg .x5 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 112#64 then s.getReg .x5 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu229 rfl (hc.sub 213 1 (by decide)) s hpc (by sr_ev2 cu229.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), fun a => by sr_ev2 cu229.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu229.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu232 := symRun { noAlias := true } (bs 214 2) 0x1000#64 2
theorem u232 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 214) (h0 : Ok (s.getReg .x2 + 112#64)) :
    ∃ t, Stp image b 2 (if s.getMem (s.getReg .x2 + 112#64) = 0#64 then 242 else 216) [.x7] s t ∧
      t.getReg .x7 = s.getMem (s.getReg .x2 + 112#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu232 rfl (hc.sub 214 2 (by decide)) s hpc (by sr_ev2 cu232.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu232.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu234 := symRun { noAlias := true } (bs 216 2) 0x1000#64 2
theorem u234 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 216) (h0 : Ok (s.getReg .x9 + 16#64)) :
    ∃ t, Stp image b 2 (if s.getReg .x26 = s.getMem (s.getReg .x9 + 16#64) then 242 else 218) [.x5] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x9 + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu234 rfl (hc.sub 216 2 (by decide)) s hpc (by sr_ev2 cu234.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu234.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu236 := symRun { noAlias := true } (bs 218 9) 0x1000#64 9
theorem u236 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 218) (h0 : ((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1179648#64 ≠ s.getReg .x2 + 128#64) (h1 : Ok (((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1179648#64)) (h2 : Ok (s.getReg .x2 + 128#64)) :
    ∃ t, Stp image b 9 227 [.x5, .x6, .x10, .x11] s t ∧
      t.getReg .x5 = s.getMem (((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1179648#64) ∧
      t.getReg .x6 = 1179648#64 ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = s.getReg .x7 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 128#64 then (s.getReg .x27 + 18446744073709551615#64) ||| ((s.getReg .x7 + 18446744073709551615#64) <<< 16) else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu236 rfl (hc.sub 218 9 (by decide)) s hpc (by sr_ev2 cu236.res; exact ⟨h0, h1, h2⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), (rfl), fun a => by sr_ev2 cu236.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu236.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu246 := symRun { noAlias := true } (bs 228 4) 0x1000#64 5
theorem u246 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 228) (h0 : Ok (s.getReg .x2 + 112#64)) (h1 : Ok (s.getReg .x11 + 16#64)) :
    ∃ t, Stp image b 4 (if s.getReg .x5 = 0#64 then 232 else 236) [.x6] s t ∧
      t.getReg .x6 = s.getReg .x5 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 112#64 then (s.getMem (s.getReg .x11 + 16#64)) >>> 48 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu246 rfl (hc.sub 228 4 (by decide)) s hpc (by sr_ev2 cu246.res; exact ⟨h0, ok_sub16_align8 h1, ok_add22_av2 h1⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), fun a => by sr_ev2 cu246.res; rw [unop_hu6_eq] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu246.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu252 := symRun { noAlias := true } (bs 233 1) 0x1000#64 9
theorem u252 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 233) (h0 : Ok (s.getReg .x2 + 128#64)) :
    ∃ t, Stp image b 1 234 [.x12] s t ∧
      t.getReg .x12 = s.getMem (s.getReg .x2 + 128#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu252 rfl (hc.sub 233 1 (by decide)) s hpc (by sr_ev2 cu252.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu252.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu254 := symRun { noAlias := true } (bs 235 1) 0x1000#64 9
theorem u254 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 235) :
    ∃ t, Stp image b 1 236 [.x6] s t ∧
      t.getReg .x6 = s.getReg .x25 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu254 rfl (hc.sub 235 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu254.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu255 := symRun { noAlias := true } (bs 236 6) 0x1000#64 6
theorem u255 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 236) (h0 : Ok (((s.getReg .x26) <<< 3) + 1212416#64)) :
    ∃ t, Stp image b 6 214 [.x5, .x7, .x26] s t ∧
      t.getReg .x5 = ((s.getReg .x26) <<< 3) + 1212416#64 ∧
      t.getReg .x7 = (s.getReg .x26) <<< 3 ∧
      t.getReg .x26 = s.getReg .x26 + 1#64 ∧
      ∀ a, t.getMem a = if a = ((s.getReg .x26) <<< 3) + 1212416#64 then s.getReg .x6 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu255 rfl (hc.sub 236 6 (by decide)) s hpc (by sr_ev2 cu255.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), fun a => by sr_ev2 cu255.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu255.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu261 := symRun { noAlias := true } (bs 242 1) 0x1000#64 9
theorem u261 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 242) :
    ∃ t, Stp image b 1 243 [.x14] s t ∧
      t.getReg .x14 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu261 rfl (hc.sub 242 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu261.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu263 := symRun { noAlias := true } (bs 244 2) 0x1000#64 2
theorem u263 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 244) (h0 : Ok (s.getReg .x9 + 16#64)) :
    ∃ t, Stp image b 2 (if s.getReg .x26 = s.getMem (s.getReg .x9 + 16#64) then 251 else 246) [.x5] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x9 + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu263 rfl (hc.sub 244 2 (by decide)) s hpc (by sr_ev2 cu263.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu263.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu265 := symRun { noAlias := true } (bs 246 2) 0x1000#64 2
theorem u265 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 246) :
    ∃ t, Stp image b 2 248 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu265 rfl (hc.sub 246 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu265.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu268 := symRun { noAlias := true } (bs 249 2) 0x1000#64 3
theorem u268 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 249) (h0 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 2 201 [.x27] s t ∧
      t.getReg .x27 = (s.getMem (s.getReg .x10 + 16#64)) >>> 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu268 rfl (hc.sub 249 2 (by decide)) s hpc (by sr_ev2 cu268.res; exact ⟨ok_sub16_align8 h0, ok_add22_av2 h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    by simp only [SymState.toState_getReg, cu268.res, RegFile.get, E.eval, evA, unop_hu6_eq], SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu268.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu273 := symRun { noAlias := true } (bs 253 2) 0x1000#64 3
theorem u273 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 253) :
    ∃ t, Stp image b 2 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 255 else 256) [.x31] s t ∧
      t.getReg .x31 = s.getReg .x23 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu273 rfl (hc.sub 253 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu273.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu275 := symRun { noAlias := true } (bs 255 1) 0x1000#64 9
theorem u275 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 255) (h0 : Ok (s.getReg .x9 + 24#64)) :
    ∃ t, Stp image b 1 256 [.x31] s t ∧
      t.getReg .x31 = s.getMem (s.getReg .x9 + 24#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu275 rfl (hc.sub 255 1 (by decide)) s hpc (by sr_ev2 cu275.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu275.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu276 := symRun { noAlias := true } (bs 256 2) 0x1000#64 9
theorem u276 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 256) :
    ∃ t, Run image s t 5 ∧ t.pc = ad b 258 ∧ RegsPreserved [.x5, .x31] s t ∧
      t.getReg .x5 = s.getReg .x8 &&& 1#64 ∧
      t.getReg .x31 = s.getReg .x31 * (s.getReg .x8 &&& 1#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨cu276.res.steps, cu276.res.cycles, by decide, by decide, symRun_safe_reloc cu276 rfl (hc.sub 256 2 (by decide)) s hpc (by trivial)⟩, ?_, SymState.regsPreserved rfl s _, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu276.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu278 := symRun { noAlias := true } (bs 258 6) 0x1000#64 6
theorem u278 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 258) (h0 : Ok (s.getReg .x9 + 56#64)) (h1 : Ok (s.getReg .x9 + 40#64)) :
    ∃ t, Stp image b 6 264 [.x5, .x6] s t ∧
      t.getReg .x5 = ((s.getReg .x8) <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 56#64) ∧
      t.getReg .x6 = ((s.getReg .x8) <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 56#64) + ((s.getReg .x31) <<< 3) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu278 rfl (hc.sub 258 6 (by decide)) s hpc (by sr_ev2 cu278.res; exact ⟨h0, h1⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu278.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu287 := symRun { noAlias := true } (bs 267 5) 0x1000#64 5
theorem u287 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 267) (h0 : Ok (s.getReg .x9 + 56#64)) :
    ∃ t, Stp image b 5 272 [.x11, .x12, .x14, .x15] s t ∧
      t.getReg .x11 = 1212416#64 ∧
      t.getReg .x12 = ((s.getReg .x26) <<< 3) + 1212416#64 ∧
      t.getReg .x14 = 48#64 ∧
      t.getReg .x15 = s.getMem (s.getReg .x9 + 56#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu287 rfl (hc.sub 267 5 (by decide)) s hpc (by sr_ev2 cu287.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu287.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu292 := symRun { noAlias := true } (bs 272 1) 0x1000#64 9
theorem u292 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 272) :
    ∃ t, Stp image b 1 (if (s.getReg .x11).toNat < (s.getReg .x12).toNat then 273 else 282) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu292 rfl (hc.sub 272 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu292.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu293 := symRun { noAlias := true } (bs 273 7) 0x1000#64 7
theorem u293 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 273) (h0 : Ok (s.getReg .x13 + s.getMem (s.getReg .x11) * 24#64 + 16#64)) (h1 : Ok (s.getReg .x11)) :
    ∃ t, SafeSteps image s 7 10 t ∧ t.pc = ad b (if (s.getMem (s.getReg .x13 + s.getMem (s.getReg .x11) * 24#64 + 16#64)) >>> 48 = 0#64 then 280 else 272) ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧
      t.getReg .x5 = (s.getMem (s.getReg .x13 + s.getMem (s.getReg .x11) * 24#64 + 16#64)) >>> 48 ∧
      t.getReg .x10 = s.getMem (s.getReg .x11) ∧
      t.getReg .x11 = s.getReg .x11 + 8#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_safe_reloc cu293 rfl (hc.sub 273 7 (by decide)) s hpc (by sr_ev2 cu293.res; simp only [evM]; exact ⟨ok_sub16_align8 h0, ok_add22_av2 h0, h1⟩), ?_, SymState.regsPreserved rfl s _,
    by simp only [SymState.toState_getReg, cu293.res, RegFile.get, E.eval, evA, evM, unop_hu6_eq, BitVec.add_zero], (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; simp only [cu293.res, E.eval, evA, evM, unop_hu6_eq]; exact pcF (by sr_c) rfl rfl

shrincs_block cu303 := symRun { noAlias := true } (bs 281 1) 0x1000#64 9
theorem u303 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 281) :
    ∃ t, Stp image b 1 272 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu303 rfl (hc.sub 281 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu303.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu122 := symRun { noAlias := true } (bs 118 3) 0x1000#64 3
theorem u122 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 118) (h0 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 5))) :
    ∃ t, Stp image b 3 121 [.x5, .x24, .x25] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 5 ∧
      t.getReg .x24 = s.getReg .x22 + ((s.getReg .x8) <<< 5) ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 5)) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu122 rfl (hc.sub 118 3 (by decide)) s hpc (by sr_ev2 cu122.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu122.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu125 := symRun { noAlias := true } (bs 121 1) 0x1000#64 9
theorem u125 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 121) :
    ∃ t, Stp image b 1 (if (s.getReg .x25).toNat < (s.getReg .x21).toNat then 122 else 125) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu125 rfl (hc.sub 121 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu125.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu128 := symRun { noAlias := true } (bs 124 1) 0x1000#64 9
theorem u128 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 124) :
    ∃ t, Stp image b 1 121 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu128 rfl (hc.sub 124 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu128.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu129 := symRun { noAlias := true } (bs 125 3) 0x1000#64 3
theorem u129 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 125) (h0 : Ok (s.getReg .x24 + 8#64)) :
    ∃ t, Stp image b 3 128 [.x5, .x26] s t ∧
      t.getReg .x5 = 1212416#64 ∧
      t.getReg .x26 = 0#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x24 + 8#64 then s.getReg .x25 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu129 rfl (hc.sub 125 3 (by decide)) s hpc (by sr_ev2 cu129.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), fun a => by sr_ev2 cu129.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu129.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu136 := symRun { noAlias := true } (bs 132 1) 0x1000#64 9
theorem u136 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 132) :
    ∃ t, Stp image b 1 251 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu136 rfl (hc.sub 132 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu136.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu137 := symRun { noAlias := true } (bs 133 3) 0x1000#64 3
theorem u137 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 133) (h0 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 5))) :
    ∃ t, Stp image b 3 136 [.x5, .x24, .x25] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 5 ∧
      t.getReg .x24 = s.getReg .x22 + ((s.getReg .x8) <<< 5) ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 5)) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu137 rfl (hc.sub 133 3 (by decide)) s hpc (by sr_ev2 cu137.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu137.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu140 := symRun { noAlias := true } (bs 136 2) 0x1000#64 2
theorem u140 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 136) (h0 : Ok (s.getReg .x9 + 16#64)) :
    ∃ t, Stp image b 2 (if (s.getReg .x25).toNat < (s.getMem (s.getReg .x9 + 16#64)).toNat then 138 else 164) [.x5] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x9 + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu140 rfl (hc.sub 136 2 (by decide)) s hpc (by sr_ev2 cu140.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu140.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu142 := symRun { noAlias := true } (bs 138 2) 0x1000#64 2
theorem u142 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 138) (h0 : Ok (s.getReg .x24 + 24#64)) :
    ∃ t, Stp image b 2 (if s.getMem (s.getReg .x24 + 24#64) = 0#64 then 140 else 160) [.x7] s t ∧
      t.getReg .x7 = s.getMem (s.getReg .x24 + 24#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu142 rfl (hc.sub 138 2 (by decide)) s hpc (by sr_ev2 cu142.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu142.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu144 := symRun { noAlias := true } (bs 140 7) 0x1000#64 7
theorem u144 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 140) (h0 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64)) (h1 : Ok (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64)) (h2 : Ok (s.getReg .x24 + 8#64)) :
    ∃ t, Stp image b 7 (if (s.getMem (s.getReg .x24 + 8#64)).toNat < (s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) + s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64)).toNat then 147 else 164) [.x5, .x6, .x7, .x28, .x29] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x24 + 8#64) ∧
      t.getReg .x6 = s.getReg .x22 + ((s.getReg .x8) <<< 6) ∧
      t.getReg .x7 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) ∧
      t.getReg .x28 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64) ∧
      t.getReg .x29 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) + s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu144 rfl (hc.sub 140 7 (by decide)) s hpc (by sr_ev2 cu144.res; exact ⟨h0, h1, h2⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu144.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu151 := symRun { noAlias := true } (bs 147 3) 0x1000#64 3
theorem u151 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 147) :
    ∃ t, Stp image b 3 (if s.getReg .x5 &&& 1#64 = 0#64 then 151 else 150) [.x6, .x10] s t ∧
      t.getReg .x6 = s.getReg .x5 &&& 1#64 ∧
      t.getReg .x10 = (s.getReg .x5) >>> 1 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu151 rfl (hc.sub 147 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu151.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu154 := symRun { noAlias := true } (bs 150 1) 0x1000#64 9
theorem u154 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 150) :
    ∃ t, Stp image b 1 151 [.x7] s t ∧
      t.getReg .x7 = s.getReg .x28 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu154 rfl (hc.sub 150 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu154.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu155 := symRun { noAlias := true } (bs 151 1) 0x1000#64 9
theorem u155 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 151) :
    ∃ t, Stp image b 1 (if (s.getReg .x10).toNat < (s.getReg .x7).toNat then 155 else 152) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu155 rfl (hc.sub 151 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu155.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu156 := symRun { noAlias := true } (bs 152 3) 0x1000#64 3
theorem u156 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 152) (h0 : Ok (s.getReg .x24 + 8#64)) :
    ∃ t, Stp image b 3 136 [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 1#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x24 + 8#64 then s.getReg .x5 + 1#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu156 rfl (hc.sub 152 3 (by decide)) s hpc (by sr_ev2 cu156.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), fun a => by sr_ev2 cu156.res <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu156.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu159 := symRun { noAlias := true } (bs 155 3) 0x1000#64 3
theorem u159 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 155) :
    ∃ t, Stp image b 3 158 [.x8, .x9] s t ∧
      t.getReg .x8 = ((s.getReg .x8) <<< 1) + s.getReg .x6 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu159 rfl (hc.sub 155 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu159.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu163 := symRun { noAlias := true } (bs 159 1) 0x1000#64 9
theorem u163 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 159) :
    ∃ t, Stp image b 1 136 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu163 rfl (hc.sub 159 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu163.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu167 := symRun { noAlias := true } (bs 163 1) 0x1000#64 9
theorem u167 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 163) :
    ∃ t, Stp image b 1 136 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc cu167 rfl (hc.sub 163 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu167.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

end ShrincsGolfCandidate.S2769.Machine.Sr
