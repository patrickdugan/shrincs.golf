import ShrincsGolfCandidate.Match.Machine.SrSortBlk
import ShrincsGolfCandidate.Match.Machine.SrShared
import ShrincsGolfCandidate.Match.Machine.ImgKeygen

/-! # Tree search, second phase: blocks of the loops without a call

Indices count from `ms_search` (`bs`) or from `ms_mark` (`bm`). -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000

abbrev bs (i n : Nat) : List (BitVec 32) := (CODE_ms_search.drop i).take n
abbrev bm (i n : Nat) : List (BitVec 32) := (CODE_ms_mark.drop i).take n

shrincs_block ms2F := symRun {} (bs 128 4) 0x1000#64 9
shrincs_block ms2Z := symRun {} (bs 171 3) 0x1000#64 9
shrincs_block ms2T := symRun {} (bs 264 3) 0x1000#64 9
shrincs_block ms2H := symRun {} (bs 183 1) 0x1000#64 9
shrincs_block ms2H1 := symRun {} (bs 184 10) 0x1000#64 11
shrincs_block ms2M := symRun {} (bm 10 1) 0x1000#64 9
shrincs_block ms2M1 := symRun { noAlias := true } (bm 11 13) 0x1000#64 13

variable {image : Image} {b : Word}

/-- `m2_fill`. -/
theorem lF (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 128) (h : Ok (s.getReg .x5)) :
    ∃ t, Stp image b 4 (if (s.getReg .x26 + 1#64).toNat < (s.getReg .x25).toNat then 128 else 132) [.x5, .x26] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      t.getReg .x26 = s.getReg .x26 + 1#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then s.getReg .x26 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc ms2F rfl (hc.sub 128 4 (by decide)) s hpc (by simp only [Result.obligsSafe, ms2F.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, ms2F.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [ms2F.res, E.eval]; exact pcT (by sr_c) rfl rfl

/-- `m2_zhl`. -/
theorem lZ (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 171) (h : Ok (s.getReg .x6)) :
    ∃ t, Stp image b 3 (if (s.getReg .x6 + 8#64).toNat < (s.getReg .x5).toNat then 171 else 174) [.x6] s t ∧
      t.getReg .x6 = s.getReg .x6 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x6 then 0#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc ms2Z rfl (hc.sub 171 3 (by decide)) s hpc (by simp only [Result.obligsSafe, ms2Z.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, ms2Z.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [ms2Z.res, E.eval]; exact pcT (by sr_c) rfl rfl

/-- `m2_zt`. -/
theorem lT (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 264) (h : Ok (s.getReg .x5)) :
    ∃ t, Stp image b 3 (if (s.getReg .x6).toNat < (s.getReg .x5 + 8#64).toNat then 267 else 264) [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc ms2T rfl (hc.sub 264 3 (by decide)) s hpc (by simp only [Result.obligsSafe, ms2T.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, ms2T.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [ms2T.res, E.eval]; exact pcF (by sr_c) rfl rfl

/-- `m2_hl`: end test. -/
theorem lH (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 183) :
    ∃ t, Stp image b 1 (if s.getReg .x5 = 0#64 then 194 else 184) [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc ms2H rfl (hc.sub 183 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [ms2H.res, E.eval]; exact pcT (by sr_c) rfl rfl

/-- Address in `MS_HL` of the left index in a last word. -/
abbrev hlA (w : Word) : Word := (w <<< 48) >>> 45

/-- Last word of the entry before number `x`, as `mm_loop` finds it. -/
abbrev mwA (a3 x : Word) : Word := a3 + (x + 18446744073709551615#64) * 24#64 + 16#64
/-- Offset in `MS_MARK` of the right index in a last word. -/
abbrev riA (w : Word) : Word := ((w <<< 32) >>> 48) <<< 3

theorem evA (x y : Word) : BinOp.add.eval x y = x + y := rfl
theorem evM (x y : Word) : BinOp.mul.eval x y = x * y := rfl
theorem evN (x y : Word) : BinOp.and.eval x y = x &&& y := rfl
theorem evL (x : Word) (k : Nat) (hk : k < 64) : BinOp.sll.eval x (BitVec.ofNat 64 k) = x <<< k := by
  show x <<< (_ % 64) = _; rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk]
theorem evR (x : Word) (k : Nat) (hk : k < 64) : BinOp.srl.eval x (BitVec.ofNat 64 k) = x >>> k := by
  show x >>> (_ % 64) = _; rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk]
macro "sr_ev" b:ident : tactic => `(tactic| simp only [Result.obligsSafe, SymState.toState_getMem, $b:ident, Oblig.allSafe, Oblig.holdsSafe, memEval, Addr.eval, E.eval, evA, evM, evN,
  evL _ 48 (by decide), evL _ 32 (by decide), evL _ 3 (by decide), evL _ 1 (by decide), evR _ 45 (by decide), evR _ 48 (by decide), hlA, riA, mwA, BitVec.add_zero])

private theorem unop_hu0_shl3 (w : Word) : (UnOp.ld .hu 0).eval w <<< 3 = hlA w := by
  rw [unop_hu0_eq]; unfold hlA
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hx := w.isLt; omega

/-- `m2_hl`: one entry. The word before `x6` is the last word of the entry. -/
theorem lH1 (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 184) {w e : Word} (hw : s.getMem (s.getReg .x6 + 18446744073709551608#64) = w)
    (he : s.getReg .x31 + hlA w = e) (h1 : Ok (s.getReg .x6 + 18446744073709551608#64)) (h2 : Ok e) (h3 : Ok (s.getReg .x30 + 18446744073709551608#64)) :
    ∃ t, Stp image b 10 183 [.x5, .x6, .x7, .x28, .x29, .x30] s t ∧
      t.getReg .x5 = s.getReg .x5 + 18446744073709551615#64 ∧
      t.getReg .x6 = s.getReg .x6 + 18446744073709551592#64 ∧
      t.getReg .x30 = s.getReg .x30 + 18446744073709551608#64 ∧
      ∀ a, t.getMem a = if a = e then s.getReg .x5 else if a = s.getReg .x30 + 18446744073709551608#64 then s.getMem e else s.getMem a := by
  subst hw; subst he
  have hx6_al : (s.getReg .x6).toNat % 8 = 0 := by
    have h1' := ok_align8 h1
    rw [BitVec.toNat_add] at h1'
    have h8 : (18446744073709551608#64 : Word).toNat = 2 ^ 64 - 8 := rfl
    have hlt := (s.getReg .x6).isLt
    omega
  refine ⟨_, ⟨symRun_safe_reloc ms2H1 rfl (hc.sub 184 10 (by decide)) s hpc (by
      sr_ev ms2H1.res; rw [unop_hu0_shl3]; exact ⟨h3, h2, hx6_al, ok_to_av2 h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), fun a => by sr_ev ms2H1.res; rw [unop_hu0_shl3]⟩
  rw [SymState.toState_pc]; dsimp only [ms2H1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-- `mm_loop`: end test. -/
theorem lM (hc : CodeAt image b CODE_ms_mark) (s : MachineState) (hpc : s.pc = ad b 10) :
    ∃ t, Stp image b 1 (if s.getReg .x5 = 0#64 then 24 else 11) [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc ms2M rfl (CodeAt.sub hc 10 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [ms2M.res, E.eval]; exact pcT (by sr_c) rfl rfl

/-- `mm_loop`: one entry. -/
theorem lM1 (hc : CodeAt image b CODE_ms_mark) (s : MachineState) (hpc : s.pc = ad b 11) (hx30 : s.getReg .x30 = 24#64) {wa w e n : Word}
    (ha : mwA (s.getReg .x13) (s.getReg .x5) = wa) (hw : s.getMem wa = w)
    (he : s.getReg .x31 + riA w = e) (hn : (s.getReg .x5 + 18446744073709551615#64) <<< 3 + 0x17e000#64 = n) (h1 : Ok wa) (h2 : Ok e) (h3 : Ok n) (hne : n ≠ e) :
    ∃ t, SafeSteps image s 13 16 t ∧ t.pc = ad b 10 ∧ RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧
      t.getReg .x5 = s.getMem n ∧
      ∀ a, t.getMem a = if a = e then s.getReg .x5 &&& s.getReg .x14 else s.getMem a := by
  subst hw; subst he; subst hn; subst ha
  have hwa_al : (s.getReg .x13 + (s.getReg .x5 + 18446744073709551615#64) * 24#64).toNat % 8 = 0 := by
    have h1' : (mwA (s.getReg .x13) (s.getReg .x5)).toNat % 8 = 0 := by
      exact ok_align8 h1
    have hsub : s.getReg .x13 + (s.getReg .x5 + 18446744073709551615#64) * 24#64 + 16#64 = mwA (s.getReg .x13) (s.getReg .x5) := rfl
    rw [← hsub, BitVec.toNat_add] at h1'
    have h2 : (16#64 : Word).toNat = 16 := rfl
    omega
  have h18 : s.getReg .x13 + (s.getReg .x5 + 18446744073709551615#64) * 24#64 + 18#64 = mwA (s.getReg .x13) (s.getReg .x5) + 2#64 := by
    have hsub : s.getReg .x13 + (s.getReg .x5 + 18446744073709551615#64) * 24#64 + 16#64 = mwA (s.getReg .x13) (s.getReg .x5) := rfl
    rw [← hsub]; generalize s.getReg .x13 + (s.getReg .x5 + 18446744073709551615#64) * 24#64 = base
    rw [BitVec.add_assoc]; rfl
  refine ⟨_, symRun_safe_reloc ms2M1 rfl (CodeAt.sub hc 11 13 (by decide)) s hpc (by
      sr_ev ms2M1.res; rw [hx30, unop_hu2_eq, h18]; exact ⟨hne, h3, h2, hwa_al, ok_to_av2_add h1 (Or.inl rfl)⟩), ?_, SymState.regsPreserved rfl s _,
    by
      refine (SymState.toState_getReg _ s _ .x5).trans ?_
      refine Eq.trans (b := E.eval s (E.ld (E.bin .add (E.bin .sll (E.bin .add (E.reg .x5) (E.c 18446744073709551615#64)) (E.c 3#64)) (E.c 0x17e000#64)))) rfl ?_
      sr_ev ms2M1.res, fun a => by sr_ev ms2M1.res; rw [hx30, unop_hu2_eq]⟩
  rw [SymState.toState_pc]; dsimp only [ms2M1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

end ShrincsGolfCandidate.S2769.Machine.Sr
