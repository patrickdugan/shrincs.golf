import ShrincsGolfCandidate.Match.Machine.SrTopMain
import ShrincsGolfCandidate.Match.Machine.SrFrameSG
import ShrincsGolfCandidate.Match.Machine.MsSpecC
import ShrincsGolfCandidate.Match.Machine.ImgKeygen

/-! # Tree search: the frame of `ms_search` in the keygen image (`SrFrameKG.lean`)

In keygen, `KG_ms_search` runs once on already-zeroed memory (`0x110000..0xdd3000`), receiving
`tab = sp`, `heap = s6`, and `w = 0`. Its 11-word prologue jumps straight into the shared body
`CODE_ms_search[39..320]` at `KG_B_ms_search = KG_PC_ms_search - 112#64` (28 words before entry). -/

namespace ShrincsGolfCandidate.S2769.Machine

/-- Where word 0 of `ms_search` would be in the keygen image: 28 words before its entry. -/
abbrev KG_B_ms_search : BitVec 64 := KG_PC_ms_search - 112#64

namespace Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe

theorem searchAt_kg : SearchAt keygenImage KG_B_ms_search := by
  have h := CodeAt.sub codeAt_KG_ms_search 11 282 (by decide +kernel)
  rw [show (CODE_KG_ms_search.drop 11).take 282 = (CODE_ms_search.drop 39).take 282 from by decide +kernel] at h
  refine ⟨?_⟩
  rw [show ad KG_B_ms_search 39 = KG_PC_ms_search + BitVec.ofNat 64 (4 * 11) from by decide]
  exact h

end Sr

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block kEk := symRun { noAlias := true } ((CODE_KG_ms_search.drop 0).take 11) 0x1000#64 20
shrincs_block kXk := symRun {} ((CODE_KG_ms_search.drop 293).take 2) 0x1000#64 2

/-- The caller as the frame of keygen holds it: only `ra` is saved. -/
def fkK (s : MachineState) : MachineState := { s with regs := fun r => match r with
    | .x8 => s.getMem (s.getReg .x2 + 18446744073709551480#64)
    | .x9 => s.getMem (s.getReg .x2 + 18446744073709551488#64)
    | .x18 => s.getMem (s.getReg .x2 + 18446744073709551496#64)
    | .x19 => s.getMem (s.getReg .x2 + 18446744073709551504#64)
    | .x20 => s.getMem (s.getReg .x2 + 18446744073709551512#64)
    | .x21 => s.getMem (s.getReg .x2 + 18446744073709551520#64)
    | .x22 => s.getMem (s.getReg .x2 + 18446744073709551528#64)
    | .x23 => s.getMem (s.getReg .x2 + 18446744073709551536#64)
    | .x24 => s.getMem (s.getReg .x2 + 18446744073709551544#64)
    | .x25 => s.getMem (s.getReg .x2 + 18446744073709551552#64)
    | .x26 => s.getMem (s.getReg .x2 + 18446744073709551560#64)
    | .x27 => s.getMem (s.getReg .x2 + 18446744073709551568#64)
    | r => s.regs r }

theorem tXk (s : MachineState) (hpc : s.pc = ad KG_B_ms_search 321) (h0 : Ok (s.getReg .x2)) :
    ∃ t, Stp keygenImage KG_B_ms_search 2 323 [.x2, .x1] s t ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧ t.getReg .x2 = s.getReg .x2 + 144#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kXk rfl (CodeAt.sub codeAt_KG_ms_search 293 2 (by decide +kernel)) s (hpc.trans (by decide)) (by simp only [Result.obligsSafe, kXk.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kXk.res, E.eval]; first | rfl | decide

variable {T : Tab}

/-- **The entry in keygen**: 11 prologue steps + 3 `tL` steps = 14 steps straight to `m1_look` (word 48)! -/
theorem frameIn_kg : FrameIn fkK PreKG keygenImage KG_B_ms_search KG_PC_ms_search := fun T s hT hpc P => by
  obtain ⟨F8, F0, F1⟩ := hT.F
  obtain ⟨b8, b1⟩ := hT.tb
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hp := hT.hp
  have hpo := hT.hpo
  have ht := hT.tip0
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
  have hspTb : s.getReg .x2 = BitVec.ofNat 64 T.tb := by rw [P.sp, P.tbEq]
  have htb : T.tb = T.F + 144 := P.tbEq
  have hne : ∀ x y, x ≤ 144 → y ≤ 144 → x ≠ y → BitVec.ofNat 64 (T.F + x) ≠ BitVec.ofNat 64 (T.F + y) :=
    fun x y _ _ h => ne' (by omega) (by omega) (by omega)
  have hst1 := symRun_safe_reloc kEk rfl (CodeAt.sub codeAt_KG_ms_search 0 11 (by decide +kernel)) s (hpc.trans (by decide)) (by
    simp only [Result.obligsSafe, kEk.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, k0, k104]
    simp only [P.sp, ad8]
    repeat' apply And.intro
    all_goals first
      | exact ok (by omega) (by omega)
      | exact hne _ _ (by decide) (by decide) (by decide)
      | exact ne' (by omega) (by omega) (by omega))
  set u := kEk.res.st.toState s (kEk.res.pc.eval s + (KG_PC_ms_search + BitVec.ofNat 64 (4 * 0) - 0x1000#64)) with hu
  have upc : u.pc = ad KG_B_ms_search 39 := by rw [hu, SymState.toState_pc]; dsimp only [kEk.res, E.eval]; decide
  have h1 : Stp keygenImage KG_B_ms_search 11 39 [.x2, .x9, .x10, .x18, .x19, .x20, .x21, .x22, .x23] s u :=
    ⟨hst1, upc, SymState.regsPreserved rfl s _⟩
  have mu : ∀ a, u.getMem a = if a = BitVec.ofNat 64 (T.F + 104) then BitVec.ofNat 64 T.tb else if a = BitVec.ofNat 64 (T.F + 0) then s.getReg .x1 else s.getMem a := fun a => by
    rw [hu, SymState.toState_getMem]; simp only [kEk.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, k0, k104]; rw [hspTb]
  have ou1 : MemEqOutside [(T.F, T.F + 112)] s u := out_of (ws := [T.F + 0, T.F + 104]) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      rw [mu, if_neg hx.2, if_neg hx.1]) (by simp; omega)
  obtain ⟨t, h2, g8, g24, m2⟩ := tL searchAt_kg u upc
  have run := h1.trans h2 (.x2 :: allClob)
  have ou' : MemEqOutside [(T.F, T.F + 112)] s t := fun a ha => (m2 a).trans (ou1 a ha)
  have oo : MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s t := fun a ha => ou' a (fun r hr => ha r (by simp_all))
  have u2 : u.getReg .x2 = BitVec.ofNat 64 T.F := by rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, BinOp.eval, k0, Nat.add_zero]
  have u9 : u.getReg .x9 = BitVec.ofNat 64 T.tb := by rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, hspTb]
  have u18 : u.getReg .x18 = T.x2 := by rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, P.x2_0]
  have u19 : u.getReg .x19 = BitVec.ofNat 64 T.hp := by rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, P.s6]
  have u22 : u.getReg .x22 = 0x110000#64 := by rw [hu, SymState.toState_getReg]; rfl
  have u20 : u.getReg .x20 = BitVec.ofNat 64 T.tip0 := by
    rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, hspTb, ← P.w0.1]; exact P.tab 0 (by decide) 0 (by decide)
  have u21 : u.getReg .x21 = BitVec.ofNat 64 T.R := by
    rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, BinOp.eval, hspTb, ad8, ← P.w0.2.1]; exact P.tab 0 (by decide) 1 (by decide)
  have u23 : u.getReg .x23 = if T.few then 7#64 else 0#64 := by
    rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, BinOp.eval, hspTb, ad8, ← P.w0.2.2]; exact P.tab 0 (by decide) 2 (by decide)
  have sv : Sav T (fkK s) t := by
    refine ⟨?_, ?_⟩
    · show t.getMem _ = _; rw [m2, mu, if_pos rfl]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show t.getMem _ = s.getReg .x1; rw [m2, mu, if_neg (hne 0 104 (by decide) (by decide) (by decide)), if_pos rfl]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551480#64); rw [m2, mu, if_neg (hne 8 104 (by decide) (by decide) (by decide)), if_neg (hne 8 0 (by decide) (by decide) (by decide)), k8]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551488#64); rw [m2, mu, if_neg (hne 16 104 (by decide) (by decide) (by decide)), if_neg (hne 16 0 (by decide) (by decide) (by decide)), k16]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551496#64); rw [m2, mu, if_neg (hne 24 104 (by decide) (by decide) (by decide)), if_neg (hne 24 0 (by decide) (by decide) (by decide)), k24]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551504#64); rw [m2, mu, if_neg (hne 32 104 (by decide) (by decide) (by decide)), if_neg (hne 32 0 (by decide) (by decide) (by decide)), k32]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551512#64); rw [m2, mu, if_neg (hne 40 104 (by decide) (by decide) (by decide)), if_neg (hne 40 0 (by decide) (by decide) (by decide)), k40]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551520#64); rw [m2, mu, if_neg (hne 48 104 (by decide) (by decide) (by decide)), if_neg (hne 48 0 (by decide) (by decide) (by decide)), k48]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551528#64); rw [m2, mu, if_neg (hne 56 104 (by decide) (by decide) (by decide)), if_neg (hne 56 0 (by decide) (by decide) (by decide)), k56]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551536#64); rw [m2, mu, if_neg (hne 64 104 (by decide) (by decide) (by decide)), if_neg (hne 64 0 (by decide) (by decide) (by decide)), k64]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551544#64); rw [m2, mu, if_neg (hne 72 104 (by decide) (by decide) (by decide)), if_neg (hne 72 0 (by decide) (by decide) (by decide)), k72]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551552#64); rw [m2, mu, if_neg (hne 80 104 (by decide) (by decide) (by decide)), if_neg (hne 80 0 (by decide) (by decide) (by decide)), k80]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551560#64); rw [m2, mu, if_neg (hne 88 104 (by decide) (by decide) (by decide)), if_neg (hne 88 0 (by decide) (by decide) (by decide)), k88]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551568#64); rw [m2, mu, if_neg (hne 96 104 (by decide) (by decide) (by decide)), if_neg (hne 96 0 (by decide) (by decide) (by decide)), k96]
  refine ⟨t, 14, by decide, run, ?_, g8, (h2.keep .x9).trans u9, by rw [g24, u22]; rfl, sv,
    P.z1.out ou' (by omega) (by simp; omega), P.z2.out ou' (by omega) (by simp; omega), oo⟩
  refine ⟨(h2.keep .x2).trans u2, (h2.keep .x3).trans ((h1.keep .x3).trans P.gp), (h2.keep .x18).trans u18, (h2.keep .x19).trans u19,
    (h2.keep .x20).trans u20, (h2.keep .x21).trans u21, (h2.keep .x22).trans u22, (h2.keep .x23).trans u23,
    fun d hd k hk => (out_at ou' (by omega) (by simp; omega)).trans (P.tab d hd k hk),
    fun i hi hi' => ⟨nodeAt_out ou' (P.inp i hi hi').1 (by omega) (by simp; omega), nodeAt_out ou' (P.inp i hi hi').2 (by omega) (by simp; omega)⟩⟩

theorem clob_splitK : ∀ r ∈ Reg.x2 :: allClob, r ∈ msKG ∨ r ∈ [Reg.x2, .x1] := by decide

/-- **The exit in keygen**: 3 steps. The caller gets back `sp` and `ra` only. -/
theorem frameOut_kg : FrameOut fkK msKG keygenImage KG_B_ms_search 3 := fun T s u hT hs S hu g hpc => by
  have hF := hT.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have s0 : u.getMem (u.getReg .x2) = s.getReg .x1 := by
    have h := S.2 (0, Reg.x1) (by simp)
    rw [hu]; exact h
  obtain ⟨v, st, e1, e2, m⟩ := tXk u hpc (by rw [hu]; exact ok (by omega) (by omega))
  refine ⟨_, st.run.trans (SafeSteps.of_ret codeAt_KG_ms_search 295 rfl v (st.pc.trans (by decide))), ?_, fun r hr => ?_, ?_, fun a => ?_⟩
  · exact congrArg (· &&& ~~~1#64) (e1.trans s0)
  · rw [MachineState.getReg_setPC]
    by_cases hk : r ∈ [Reg.x2, .x1]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · rw [e2, hu, hs]; exact ad8 _ _
      · exact absurd (by decide) hr
    · rw [st.regs r hk]
      exact g r fun h => (clob_splitK r h).elim hr hk
  · rw [MachineState.getReg_setPC]; exact st.regs .x10 (by decide)
  · rw [MachineState.getMem_setPC]; exact m a

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
