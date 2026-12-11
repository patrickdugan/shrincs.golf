import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.Hash

/-! # `run_fold`, `fold_go`, `fold_buf`, `fold_ok`: proofs of the statements in `FoldSpec.lean`, for any image -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Blocks -/

private def rfHead : List (BitVec 32) := CODE_KG_run_fold.take 5
private def rfSel : List (BitVec 32) := (CODE_KG_run_fold.drop 5).take 1
private def rfIni : List (BitVec 32) := (CODE_KG_run_fold.drop 6).take 5
private def rfPair : List (BitVec 32) := (CODE_KG_run_fold.drop 11).take 17
private def rfBeq : List (BitVec 32) := (CODE_KG_run_fold.drop 28).take 1
private def rfSet : List (BitVec 32) := (CODE_KG_run_fold.drop 29).take 23
private def rfPre : List (BitVec 32) := (CODE_KG_run_fold.drop 52).take 7
private def rfPost : List (BitVec 32) := (CODE_KG_run_fold.drop 60).take 12
private def rfAdd : List (BitVec 32) := (CODE_KG_run_fold.drop 72).take 1
private def rfEnd : List (BitVec 32) := (CODE_KG_run_fold.drop 73).take 2
private def rfFin : List (BitVec 32) := (CODE_KG_run_fold.drop 75).take 3

shrincs_block rfHeadS := symRun {} rfHead 0x1000#64 8
shrincs_block rfSelS := symRun {} rfSel 0x1000#64 4
shrincs_block rfIniS := symRun {} rfIni 0x1000#64 8
shrincs_block rfPairS := symRun { noAlias := true } rfPair 0x1000#64 20
shrincs_block rfBeqS := symRun {} rfBeq 0x1000#64 4
shrincs_block rfSetS := symRun {} rfSet 0x1000#64 30
shrincs_block rfPreS := symRun {} rfPre 0x1000#64 10
shrincs_block rfPostS := symRun {} rfPost 0x1000#64 16
shrincs_block rfAddS := symRun {} rfAdd 0x1000#64 4
shrincs_block rfEndS := symRun {} rfEnd 0x1000#64 4
shrincs_block rfFinS := symRun {} rfFin 0x1000#64 6
private def fbBody : List (BitVec 32) := CODE_fold_buf.take 5
shrincs_block fbS := symRun {} fbBody 0x1000#64 10
private def foHead : List (BitVec 32) := CODE_fold_ok.take 8
private def foC1a : List (BitVec 32) := (CODE_fold_ok.drop 8).take 2
private def foC1b : List (BitVec 32) := (CODE_fold_ok.drop 10).take 2
private def foC1c : List (BitVec 32) := (CODE_fold_ok.drop 12).take 1
private def foC2a : List (BitVec 32) := (CODE_fold_ok.drop 13).take 2
private def foC2b : List (BitVec 32) := (CODE_fold_ok.drop 15).take 2
private def foC2c : List (BitVec 32) := (CODE_fold_ok.drop 17).take 1
private def foC3a : List (BitVec 32) := (CODE_fold_ok.drop 18).take 2
private def foC3b : List (BitVec 32) := (CODE_fold_ok.drop 20).take 2
private def foC3c : List (BitVec 32) := (CODE_fold_ok.drop 22).take 1
private def foFail : List (BitVec 32) := (CODE_fold_ok.drop 23).take 1
private def foOk : List (BitVec 32) := (CODE_fold_ok.drop 25).take 1
shrincs_block foHeadS := symRun {} foHead 0x1000#64 12
shrincs_block foC1aS := symRun {} foC1a 0x1000#64 4
shrincs_block foC1bS := symRun {} foC1b 0x1000#64 4
shrincs_block foC1cS := symRun {} foC1c 0x1000#64 4
shrincs_block foC2aS := symRun {} foC2a 0x1000#64 4
shrincs_block foC2bS := symRun {} foC2b 0x1000#64 4
shrincs_block foC2cS := symRun {} foC2c 0x1000#64 4
shrincs_block foC3aS := symRun {} foC3a 0x1000#64 4
shrincs_block foC3bS := symRun {} foC3b 0x1000#64 4
shrincs_block foC3cS := symRun {} foC3c 0x1000#64 4
shrincs_block foFailS := symRun {} foFail 0x1000#64 4
shrincs_block foOkS := symRun {} foOk 0x1000#64 4

/-! ### `fold_go`, `fold_buf` -/

theorem foldBuf_of_safe {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_buf) : FoldBufSafe image b := by
  intro s L hpc hgp h7 h22 h10
  have hst := symRun_safe_reloc fbS (by rfl) (show CodeAt image b fbBody by simpa [fbBody] using CodeAt.sub hc 0 5 (by decide)) s hpc (by simp [Result.obligsSafe, fbS.res, Oblig.allSafe])
  set u := fbS.res.st.toState s (fbS.res.pc.eval s + (b - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 5) := by
    simp only [hu, SymState.toState_pc, fbS.res, E.eval]; exact bv_reloc_eq b _ _ rfl
  have hreg : RegsPreserved [.x5, .x6, .x10, .x24] s u := SymState.regsPreserved rfl s _
  refine ⟨_, SafeSteps.of_eq (hst.trans (SafeSteps.of_ret hc 5 rfl u hupc)) rfl rfl, ?_, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbS.res, RegFile.get, E.eval, BinOp.eval, h10, hgp]
    interval_cases L <;> decide
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbS.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> rfl
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hreg .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hreg r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

/-! ### `fold_ok` -/

theorem foldBuf_of {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_buf) : FoldBuf image b := by
  intro s l hpc hgp hl1 hl2 ha0
  obtain ⟨t, hs, h⟩ := foldBuf_of_safe hc s l hpc hgp hl1 hl2 ha0
  exact ⟨t, hs.toSteps, h⟩

private theorem foNat (l : Nat) (hl : l < 4) : (htL l = 21 ∧ foldA l = 18 ∧ foldM l = 9 ∧ htW l = 54 ∧ l % 2 = 0) ∨ (htL l = 22 ∧ foldA l = 19 ∧ foldM l = 10 ∧ htW l = 43 ∧ l % 2 = 1) := by
  interval_cases l <;> decide

/-- Return `3` (from `[25]`) or `0` (from `[23]`). -/
private theorem fo_finish {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) (P : Prop) [Decidable P]
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * if P then 25 else 23)) :
    ∃ t, Steps image s 2 2 t ∧ (t.getReg .x10 = if P then 3#64 else 0#64) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  by_cases hP : P
  · rw [if_pos hP] at hpc
    have hst := symRun_reloc foOkS (by rfl) (show CodeAt image _ foOk by simpa [foOk] using CodeAt.sub hc 25 1 (by decide)) s hpc (by simp [Result.obligs, foOkS.res, Oblig.all])
    set u := foOkS.res.st.toState s (foOkS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hu
    have hupc : u.pc = b + BitVec.ofNat 64 (4 * 26) := by simp only [hu, SymState.toState_pc, foOkS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
    have hur : RegsPreserved [.x10] s u := SymState.regsPreserved rfl s _
    refine ⟨_, Steps.of_eq (hst.trans (Steps.of_ret hc 26 rfl u hupc)) rfl rfl, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
    · rw [MachineState.getReg_setPC, if_pos hP]; simp [hu, foOkS.res, RegFile.get, E.eval]
    · change u.getReg .x1 &&& ~~~1#64 = _; rw [hur .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact hur r hr
    · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [if_neg hP] at hpc
    have hst := symRun_reloc foFailS (by rfl) (show CodeAt image _ foFail by simpa [foFail] using CodeAt.sub hc 23 1 (by decide)) s hpc (by simp [Result.obligs, foFailS.res, Oblig.all])
    set u := foFailS.res.st.toState s (foFailS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hu
    have hupc : u.pc = b + BitVec.ofNat 64 (4 * 24) := by simp only [hu, SymState.toState_pc, foFailS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
    have hur : RegsPreserved [.x10] s u := SymState.regsPreserved rfl s _
    refine ⟨_, Steps.of_eq (hst.trans (Steps.of_ret hc 24 rfl u hupc)) rfl rfl, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
    · rw [MachineState.getReg_setPC, if_neg hP]; simp [hu, foFailS.res, RegFile.get, E.eval]
    · change u.getReg .x1 &&& ~~~1#64 = _; rw [hur .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact hur r hr
    · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

private theorem bv_geu_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ((!BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = true) ↔ y ≤ x := by
  simp only [BitVec.ult, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, Bool.not_eq_true', decide_eq_false_iff_not]; omega

private theorem bv_ltu_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = true) ↔ x < y := by
  simp only [BitVec.ult, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, decide_eq_true_eq]

/-- Clause 1 (`[8..12]`): `3 ≤ d0 ∨ m - 3 ≤ d2 ∨ m ≤ d1` -> `[13]` else `[23]`. -/
private theorem fo_c1 {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) (m d0 d1 d2 : Nat)
    (hm : m = 9 ∨ m = 10) (hd0 : d0 < 2 ^ 64) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 8))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 m) (h7 : s.getReg .x7 = BitVec.ofNat 64 d0)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 d1) (h10 : s.getReg .x10 = BitVec.ofNat 64 d2) :
    ∃ u k, k ≤ 5 ∧ Steps image s k k u ∧ RegsPreserved [.x5] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.pc = b + BitVec.ofNat 64 (4 * if 3 ≤ d0 ∨ m - 3 ≤ d2 ∨ m ≤ d1 then 13 else 23) := by
  have hm3 : (BitVec.ofNat 64 m + 0xfffffffffffffffd#64 : Word) = BitVec.ofNat 64 (m - 3) := by rcases hm with rfl | rfl <;> decide
  have hst1 := symRun_reloc foC1aS (by rfl) (show CodeAt image _ foC1a by simpa [foC1a] using CodeAt.sub hc 8 2 (by decide)) s hpc (by simp [Result.obligs, foC1aS.res, Oblig.all])
  set u1 := foC1aS.res.st.toState s (foC1aS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] s u1 := SymState.regsPreserved rfl s _
  have hm1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h1 : 3 ≤ d0
  · refine ⟨u1, 2, by omega, hst1, hr1, hm1, ?_⟩
    rw [if_pos (Or.inl h1)]
    simp only [hu1, SymState.toState_pc, foC1aS.res, E.eval, BinOp.eval, h7, CmpOp.eval]
    rw [if_pos ((bv_geu_iff hd0 (by omega)).2 h1)]; exact bv_reloc_off b _ _ _ rfl
  · have hp1 : u1.pc = b + BitVec.ofNat 64 (4 * 10) := by
      simp only [hu1, SymState.toState_pc, foC1aS.res, E.eval, BinOp.eval, h7, CmpOp.eval]
      rw [if_neg (by rw [bv_geu_iff hd0 (by omega)]; exact h1)]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc foC1bS (by rfl) (show CodeAt image _ foC1b by simpa [foC1b] using CodeAt.sub hc 10 2 (by decide)) u1 hp1 (by simp [Result.obligs, foC1bS.res, Oblig.all])
    set u2 := foC1bS.res.st.toState u1 (foC1bS.res.pc.eval u1 + ((b + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with hu2
    have hr2 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved rfl u1 _
    have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    by_cases h2 : m - 3 ≤ d2
    · refine ⟨u2, 4, by omega, hst1.trans hst2, hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun a => (hm2 a).trans (hm1 a), ?_⟩
      rw [if_pos (Or.inr (Or.inl h2))]
      simp only [hu2, SymState.toState_pc, foC1bS.res, E.eval, BinOp.eval, hr1 .x10 (by decide), hr1 .x6 (by decide), h10, h6, hm3, CmpOp.eval]
      rw [if_pos ((bv_geu_iff hd2 (by omega)).2 h2)]; exact bv_reloc_off b _ _ _ rfl
    · have hp2 : u2.pc = b + BitVec.ofNat 64 (4 * 12) := by
        simp only [hu2, SymState.toState_pc, foC1bS.res, E.eval, BinOp.eval, hr1 .x10 (by decide), hr1 .x6 (by decide), h10, h6, hm3, CmpOp.eval]
        rw [if_neg (by rw [bv_geu_iff hd2 (by omega)]; exact h2)]; exact bv_reloc_off b _ _ _ rfl
      have hst3 := symRun_reloc foC1cS (by rfl) (show CodeAt image _ foC1c by simpa [foC1c] using CodeAt.sub hc 12 1 (by decide)) u2 hp2 (by simp [Result.obligs, foC1cS.res, Oblig.all])
      set u3 := foC1cS.res.st.toState u2 (foC1cS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hu3
      have hr3 : RegsPreserved [] u2 u3 := SymState.regsPreserved rfl u2 _
      refine ⟨u3, 5, le_rfl, (hst1.trans hst2).trans hst3, (hr1.trans hr2 (fun _ h => h) (fun _ h => h)).trans hr3 (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil rfl u2 _ a).trans ((hm2 a).trans (hm1 a)), ?_⟩
      simp only [hu3, SymState.toState_pc, foC1cS.res, E.eval, hr2 .x28 (by decide), hr1 .x28 (by decide), hr2 .x6 (by decide), hr1 .x6 (by decide), h28, h6, CmpOp.eval]
      by_cases h3 : m ≤ d1
      · rw [if_pos (Or.inr (Or.inr h3)), if_neg (by rw [bv_ltu_iff hd1 (by omega)]; omega)]; exact bv_reloc_off b _ _ _ rfl
      · rw [if_pos ((bv_ltu_iff hd1 (by omega)).2 (by omega)), if_neg (fun h => h.elim h1 (fun h => h.elim h2 h3))]; exact bv_reloc_off b _ _ _ rfl

/-- Clause 2 (`[13..17]`): `3 ≤ d1 ∨ 6 ≤ d0 ∨ m ≤ d2` -> `[18]` else `[23]`. -/
private theorem fo_c2 {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) (m d0 d1 d2 : Nat)
    (hm : m = 9 ∨ m = 10) (hd0 : d0 < 2 ^ 64) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 13))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 m) (h7 : s.getReg .x7 = BitVec.ofNat 64 d0)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 d1) (h10 : s.getReg .x10 = BitVec.ofNat 64 d2) :
    ∃ u k, k ≤ 5 ∧ Steps image s k k u ∧ RegsPreserved [.x5] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.pc = b + BitVec.ofNat 64 (4 * if 3 ≤ d1 ∨ 6 ≤ d0 ∨ m ≤ d2 then 18 else 23) := by
  have hst1 := symRun_reloc foC2aS (by rfl) (show CodeAt image _ foC2a by simpa [foC2a] using CodeAt.sub hc 13 2 (by decide)) s hpc (by simp [Result.obligs, foC2aS.res, Oblig.all])
  set u1 := foC2aS.res.st.toState s (foC2aS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] s u1 := SymState.regsPreserved rfl s _
  have hm1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h1 : 3 ≤ d1
  · refine ⟨u1, 2, by omega, hst1, hr1, hm1, ?_⟩
    rw [if_pos (Or.inl h1)]
    simp only [hu1, SymState.toState_pc, foC2aS.res, E.eval, BinOp.eval, h28, CmpOp.eval]
    rw [if_pos ((bv_geu_iff hd1 (by omega)).2 h1)]; exact bv_reloc_off b _ _ _ rfl
  · have hp1 : u1.pc = b + BitVec.ofNat 64 (4 * 15) := by
      simp only [hu1, SymState.toState_pc, foC2aS.res, E.eval, BinOp.eval, h28, CmpOp.eval]
      rw [if_neg (by rw [bv_geu_iff hd1 (by omega)]; exact h1)]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc foC2bS (by rfl) (show CodeAt image _ foC2b by simpa [foC2b] using CodeAt.sub hc 15 2 (by decide)) u1 hp1 (by simp [Result.obligs, foC2bS.res, Oblig.all])
    set u2 := foC2bS.res.st.toState u1 (foC2bS.res.pc.eval u1 + ((b + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hu2
    have hr2 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved rfl u1 _
    have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    by_cases h2 : 6 ≤ d0
    · refine ⟨u2, 4, by omega, hst1.trans hst2, hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun a => (hm2 a).trans (hm1 a), ?_⟩
      rw [if_pos (Or.inr (Or.inl h2))]
      simp only [hu2, SymState.toState_pc, foC2bS.res, E.eval, BinOp.eval, hr1 .x7 (by decide), h7, CmpOp.eval]
      rw [if_pos ((bv_geu_iff hd0 (by omega)).2 h2)]; exact bv_reloc_off b _ _ _ rfl
    · have hp2 : u2.pc = b + BitVec.ofNat 64 (4 * 17) := by
        simp only [hu2, SymState.toState_pc, foC2bS.res, E.eval, BinOp.eval, hr1 .x7 (by decide), h7, CmpOp.eval]
        rw [if_neg (by rw [bv_geu_iff hd0 (by omega)]; exact h2)]; exact bv_reloc_off b _ _ _ rfl
      have hst3 := symRun_reloc foC2cS (by rfl) (show CodeAt image _ foC2c by simpa [foC2c] using CodeAt.sub hc 17 1 (by decide)) u2 hp2 (by simp [Result.obligs, foC2cS.res, Oblig.all])
      set u3 := foC2cS.res.st.toState u2 (foC2cS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hu3
      have hr3 : RegsPreserved [] u2 u3 := SymState.regsPreserved rfl u2 _
      refine ⟨u3, 5, le_rfl, (hst1.trans hst2).trans hst3, (hr1.trans hr2 (fun _ h => h) (fun _ h => h)).trans hr3 (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil rfl u2 _ a).trans ((hm2 a).trans (hm1 a)), ?_⟩
      simp only [hu3, SymState.toState_pc, foC2cS.res, E.eval, hr2 .x10 (by decide), hr1 .x10 (by decide), hr2 .x6 (by decide), hr1 .x6 (by decide), h10, h6, CmpOp.eval]
      by_cases h3 : m ≤ d2
      · rw [if_pos (Or.inr (Or.inr h3)), if_neg (by rw [bv_ltu_iff hd2 (by omega)]; omega)]; exact bv_reloc_off b _ _ _ rfl
      · rw [if_pos ((bv_ltu_iff hd2 (by omega)).2 (by omega)), if_neg (fun h => h.elim h1 (fun h => h.elim h2 h3))]; exact bv_reloc_off b _ _ _ rfl

/-- Clause 3 (`[18..22]`): `m - 6 ≤ d2 ∨ m - 3 ≤ d1 ∨ m ≤ d0` -> `[25]` else `[23]`. -/
private theorem fo_c3 {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) (m d0 d1 d2 : Nat)
    (hm : m = 9 ∨ m = 10) (hd0 : d0 < 2 ^ 64) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 18))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 m) (h7 : s.getReg .x7 = BitVec.ofNat 64 d0)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 d1) (h10 : s.getReg .x10 = BitVec.ofNat 64 d2) :
    ∃ u k, k ≤ 5 ∧ Steps image s k k u ∧ RegsPreserved [.x5] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.pc = b + BitVec.ofNat 64 (4 * if m - 6 ≤ d2 ∨ m - 3 ≤ d1 ∨ m ≤ d0 then 25 else 23) := by
  have hm6 : (BitVec.ofNat 64 m + 0xfffffffffffffffa#64 : Word) = BitVec.ofNat 64 (m - 6) := by rcases hm with rfl | rfl <;> decide
  have hm3 : (BitVec.ofNat 64 m + 0xfffffffffffffffd#64 : Word) = BitVec.ofNat 64 (m - 3) := by rcases hm with rfl | rfl <;> decide
  have hst1 := symRun_reloc foC3aS (by rfl) (show CodeAt image _ foC3a by simpa [foC3a] using CodeAt.sub hc 18 2 (by decide)) s hpc (by simp [Result.obligs, foC3aS.res, Oblig.all])
  set u1 := foC3aS.res.st.toState s (foC3aS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] s u1 := SymState.regsPreserved rfl s _
  have hm1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h1 : m - 6 ≤ d2
  · refine ⟨u1, 2, by omega, hst1, hr1, hm1, ?_⟩
    rw [if_pos (Or.inl h1)]
    simp only [hu1, SymState.toState_pc, foC3aS.res, E.eval, BinOp.eval, h10, h6, hm6, CmpOp.eval]
    rw [if_pos ((bv_geu_iff hd2 (by omega)).2 h1)]; exact bv_reloc_off b _ _ _ rfl
  · have hp1 : u1.pc = b + BitVec.ofNat 64 (4 * 20) := by
      simp only [hu1, SymState.toState_pc, foC3aS.res, E.eval, BinOp.eval, h10, h6, hm6, CmpOp.eval]
      rw [if_neg (by rw [bv_geu_iff hd2 (by omega)]; exact h1)]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc foC3bS (by rfl) (show CodeAt image _ foC3b by simpa [foC3b] using CodeAt.sub hc 20 2 (by decide)) u1 hp1 (by simp [Result.obligs, foC3bS.res, Oblig.all])
    set u2 := foC3bS.res.st.toState u1 (foC3bS.res.pc.eval u1 + ((b + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hu2
    have hr2 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved rfl u1 _
    have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    by_cases h2 : m - 3 ≤ d1
    · refine ⟨u2, 4, by omega, hst1.trans hst2, hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun a => (hm2 a).trans (hm1 a), ?_⟩
      rw [if_pos (Or.inr (Or.inl h2))]
      simp only [hu2, SymState.toState_pc, foC3bS.res, E.eval, BinOp.eval, hr1 .x28 (by decide), hr1 .x6 (by decide), h28, h6, hm3, CmpOp.eval]
      rw [if_pos ((bv_geu_iff hd1 (by omega)).2 h2)]; exact bv_reloc_off b _ _ _ rfl
    · have hp2 : u2.pc = b + BitVec.ofNat 64 (4 * 22) := by
        simp only [hu2, SymState.toState_pc, foC3bS.res, E.eval, BinOp.eval, hr1 .x28 (by decide), hr1 .x6 (by decide), h28, h6, hm3, CmpOp.eval]
        rw [if_neg (by rw [bv_geu_iff hd1 (by omega)]; exact h2)]; exact bv_reloc_off b _ _ _ rfl
      have hst3 := symRun_reloc foC3cS (by rfl) (show CodeAt image _ foC3c by simpa [foC3c] using CodeAt.sub hc 22 1 (by decide)) u2 hp2 (by simp [Result.obligs, foC3cS.res, Oblig.all])
      set u3 := foC3cS.res.st.toState u2 (foC3cS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hu3
      have hr3 : RegsPreserved [] u2 u3 := SymState.regsPreserved rfl u2 _
      refine ⟨u3, 5, le_rfl, (hst1.trans hst2).trans hst3, (hr1.trans hr2 (fun _ h => h) (fun _ h => h)).trans hr3 (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil rfl u2 _ a).trans ((hm2 a).trans (hm1 a)), ?_⟩
      simp only [hu3, SymState.toState_pc, foC3cS.res, E.eval, hr2 .x7 (by decide), hr1 .x7 (by decide), hr2 .x6 (by decide), hr1 .x6 (by decide), h7, h6, CmpOp.eval]
      by_cases h3 : m ≤ d0
      · rw [if_pos (Or.inr (Or.inr h3)), if_pos ((bv_geu_iff hd0 (by omega)).2 h3)]; exact bv_reloc_off b _ _ _ rfl
      · rw [if_neg (by rw [bv_geu_iff hd0 (by omega)]; exact h3), if_neg (fun h => h.elim h1 (fun h => h.elim h2 h3))]; exact bv_reloc_off b _ _ _ rfl

theorem foldOk_of {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) : FoldOk image b := by
  intro s l ds hpc _hgp hl h10 hw hds
  have hN := foNat l hl
  have hst0 := symRun_reloc foHeadS (by rfl) (show CodeAt image b foHead by simpa [foHead] using CodeAt.sub hc 0 8 (by decide)) s hpc (by
    simp only [Result.obligs, foHeadS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h10]
    clear * - hl; interval_cases l <;> decide)
  set u := foHeadS.res.st.toState s (foHeadS.res.pc.eval s + (b - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 8) := by
    simp only [hu, SymState.toState_pc, foHeadS.res, E.eval]; exact bv_reloc_eq b _ _ rfl
  have hur : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (foldM l) := by
    simp only [hu, SymState.toState_getReg, foHeadS.res, RegFile.get, E.eval, BinOp.eval, h10]
    rcases hN with ⟨hL, _, hM, -⟩ | ⟨hL, _, hM, -⟩ <;> (rw [hL, hM]; decide)
  have u7 : u.getReg .x7 = BitVec.ofNat 64 (ds.getD (foldA l) 0) := by
    simp only [hu, SymState.toState_getReg, foHeadS.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact (congrArg s.getMem (by rcases hN with ⟨hL, hA, -⟩ | ⟨hL, hA, -⟩ <;> (rw [hL, hA]; decide))).trans (hw (foldA l) (by omega))
  have u28 : u.getReg .x28 = BitVec.ofNat 64 (ds.getD (foldA l + 1) 0) := by
    simp only [hu, SymState.toState_getReg, foHeadS.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact (congrArg s.getMem (by rcases hN with ⟨hL, hA, -⟩ | ⟨hL, hA, -⟩ <;> (rw [hL, hA]; decide))).trans (hw (foldA l + 1) (by omega))
  have u10 : u.getReg .x10 = BitVec.ofNat 64 (ds.getD (foldA l + 2) 0) := by
    simp only [hu, SymState.toState_getReg, foHeadS.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact (congrArg s.getMem (by rcases hN with ⟨hL, hA, -⟩ | ⟨hL, hA, -⟩ <;> (rw [hL, hA]; decide))).trans (hw (foldA l + 2) (by omega))
  have hm : foldM l = 9 ∨ foldM l = 10 := by omega
  have hd0 := hds (foldA l) (by omega)
  have hd1 := hds (foldA l + 1) (by omega)
  have hd2 := hds (foldA l + 2) (by omega)
  obtain ⟨v1, k1, hk1, st1, rv1, mv1, pv1⟩ := fo_c1 hc (foldM l) _ _ _ hm hd0 hd1 hd2 u hupc u6 u7 u28 u10
  by_cases hC1 : 3 ≤ ds.getD (foldA l) 0 ∨ foldM l - 3 ≤ ds.getD (foldA l + 2) 0 ∨ foldM l ≤ ds.getD (foldA l + 1) 0
  · rw [if_pos hC1] at pv1
    obtain ⟨v2, k2, hk2, st2, rv2, mv2, pv2⟩ := fo_c2 hc (foldM l) _ _ _ hm hd0 hd1 hd2 v1 pv1
      (by rw [rv1 .x6 (by decide), u6]) (by rw [rv1 .x7 (by decide), u7]) (by rw [rv1 .x28 (by decide), u28]) (by rw [rv1 .x10 (by decide), u10])
    by_cases hC2 : 3 ≤ ds.getD (foldA l + 1) 0 ∨ 6 ≤ ds.getD (foldA l) 0 ∨ foldM l ≤ ds.getD (foldA l + 2) 0
    · rw [if_pos hC2] at pv2
      obtain ⟨v3, k3, hk3, st3, rv3, mv3, pv3⟩ := fo_c3 hc (foldM l) _ _ _ hm hd0 hd1 hd2 v2 pv2
        (by rw [rv2 .x6 (by decide), rv1 .x6 (by decide), u6]) (by rw [rv2 .x7 (by decide), rv1 .x7 (by decide), u7])
        (by rw [rv2 .x28 (by decide), rv1 .x28 (by decide), u28]) (by rw [rv2 .x10 (by decide), rv1 .x10 (by decide), u10])
      obtain ⟨t, st4, t10, tpc, rt, mt⟩ := fo_finish hc (foldM l - 6 ≤ ds.getD (foldA l + 2) 0 ∨ foldM l - 3 ≤ ds.getD (foldA l + 1) 0 ∨ foldM l ≤ ds.getD (foldA l) 0) v3 pv3
      have hall : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t :=
        (((hur.trans rv1 (fun _ h => h) (by decide)).trans rv2 (fun _ h => h) (by decide)).trans rv3 (fun _ h => h) (by decide)).trans rt (fun _ h => h) (by decide)
      refine ⟨t, 8 + k1 + k2 + k3 + 2, by omega, (((hst0.trans st1).trans st2).trans st3).trans st4, ?_, ?_, hall, fun a => by rw [mt, mv3, mv2, mv1, hum]⟩
      · rw [t10]; apply if_congr _ rfl rfl; unfold FoldOK; dsimp only; exact ⟨fun h3 => ⟨hC1, hC2, h3⟩, fun h => h.2.2⟩
      · rw [tpc, rv3 .x1 (by decide), rv2 .x1 (by decide), rv1 .x1 (by decide), hur .x1 (by decide)]
    · rw [if_neg hC2] at pv2
      obtain ⟨t, st3, t10, tpc, rt, mt⟩ := fo_finish hc False v2 (by simpa using pv2)
      have hall : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t :=
        ((hur.trans rv1 (fun _ h => h) (by decide)).trans rv2 (fun _ h => h) (by decide)).trans rt (fun _ h => h) (by decide)
      refine ⟨t, 8 + k1 + k2 + 2, by omega, ((hst0.trans st1).trans st2).trans st3, ?_, ?_, hall, fun a => by rw [mt, mv2, mv1, hum]⟩
      · rw [t10, if_neg id, if_neg (by unfold FoldOK; dsimp only; intro h; exact hC2 h.2.1)]
      · rw [tpc, rv2 .x1 (by decide), rv1 .x1 (by decide), hur .x1 (by decide)]
  · rw [if_neg hC1] at pv1
    obtain ⟨t, st2, t10, tpc, rt, mt⟩ := fo_finish hc False v1 (by simpa using pv1)
    have hall : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t :=
      (hur.trans rv1 (fun _ h => h) (by decide)).trans rt (fun _ h => h) (by decide)
    refine ⟨t, 8 + k1 + 2, by omega, (hst0.trans st1).trans st2, ?_, ?_, hall, fun a => by rw [mt, mv1, hum]⟩
    · rw [t10, if_neg id, if_neg (by unfold FoldOK; dsimp only; intro h; exact hC1 h.1)]
    · rw [tpc, rv1 .x1 (by decide), hur .x1 (by decide)]

/-! ### The pair blocks -/

/-- One pair block. -/
private def PB (s : MachineState) (tree : Nat) (es : List Node) (p : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 (pairA p)) = BitVec.ofNat 64 ((nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2) * 2 ^ 41) ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 16)) = BitVec.ofNat 64 tree ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 40)) = nodeLo0 (pairOf es p).1 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 48)) = nodeLo1 (pairOf es p).1 ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 56)) = nodeLo0 (pairOf es p).2 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 64)) = nodeLo1 (pairOf es p).2

private theorem PB.frame {s t : MachineState} {tree : Nat} {es : List Node} {p : Nat} (h : PB s tree es p)
    (hm : ∀ d, d = 0 ∨ d = 16 ∨ d = 40 ∨ d = 48 ∨ d = 56 ∨ d = 64 → t.getMem (BitVec.ofNat 64 (pairA p + d)) = s.getMem (BitVec.ofNat 64 (pairA p + d))) : PB t tree es p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨(hm 0 (by omega)).trans h0, (hm 16 (by omega)).trans h1, (hm 40 (by omega)).trans h2, (hm 48 (by omega)).trans h3, (hm 56 (by omega)).trans h4, (hm 64 (by omega)).trans h5⟩

private theorem hiMask_bit (es : List Node) (i : Nat) : hiMaskOf es / 2 ^ i % 2 = nodeHiBit (es.getD i 0) := by
  by_cases h : i < es.length
  · rw [hiMaskOf_bit es h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by omega), Nat.div_eq_of_lt (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))]
    decide

private theorem hiMask_pair (es : List Node) (p : Nat) : hiMaskOf es / 4 ^ p % 4 = nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2 := by
  have h0 := hiMask_bit es (2 * p)
  have h1 := hiMask_bit es (2 * p + 1)
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
  rw [show (4 : Nat) ^ p = 2 ^ (2 * p) by rw [pow_mul]; norm_num]
  simp only [pairOf]; omega

private theorem pair_bits {m : Nat} (hm : m < 2 ^ 64) : ((BitVec.ofNat 64 m &&& 3#64) <<< 41 : Word) = BitVec.ofNat 64 (m % 4 * 2 ^ 41) := by
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofNat 64 m &&& 3#64).toNat = m % 4 := by
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hm]; exact Nat.and_two_pow_sub_one_eq_mod m 2
  rw [BitVec.toNat_shiftLeft, e, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

private theorem pair_step {image : Image} {b : Word} (hc : CodeAt image b CODE_KG_run_fold) (tree : Nat) (es : List Node) (hes : es.length < 64) (p k : Nat) (hp : p < 10) (hk : k < 10) (s : MachineState)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 11)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (pairA p)) (h28 : s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (k + 1)) (h30 : s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p)) (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (hm : ∀ i, i = 2 * p ∨ i = 2 * p + 1 → s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) :
    ∃ t, SafeSteps image s 17 17 t ∧ PB t tree es p ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, pairA p + 72)] s t ∧
      t.getReg .x7 = BitVec.ofNat 64 (pairA (p + 1)) ∧ t.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * (p + 1)) ∧ t.getReg .x29 = BitVec.ofNat 64 k ∧
      t.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ (p + 1)) ∧ t.pc = b + BitVec.ofNat 64 (4 * if k = 0 then 28 else 11) := by
  have hH : hiMaskOf es / 4 ^ p < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hst := symRun_safe_reloc rfPairS (by rfl) (show CodeAt image _ rfPair by simpa [rfPair] using CodeAt.sub hc 11 17 (by decide)) s hpc (by
    simp only [Result.obligsSafe, rfPairS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h7, h28, pairA]
    interval_cases p <;> decide)
  have hdec : BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := bv_add_neg_one (by omega)
  have m0 := hm (2 * p) (by omega)
  have m1 := hm (2 * p + 1) (by omega)
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := hiMask_pair es p
    have e0 := pair_bits hH
    rw [hb] at e0
    simp only [PB, pairOf] at e0 ⊢
    generalize es.getD (2 * p) 0 = A at *
    generalize es.getD (2 * p + 1) 0 = B at *
    generalize hiMaskOf es / 4 ^ p = H at *
    simp only [SymState.toState_getMem, rfPairS.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28, h30, h14]
    interval_cases p <;> simp [pairA] at m0 m1 e0 ⊢ <;> simp_all
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [rfPairS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    simp only [pairA] at h0 h7
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rintro rfl; simp only [Addr.eval, E.eval, h7, BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega)
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h7, pairA]; interval_cases p <;> rfl
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h28]; interval_cases p <;> rfl
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h29]; exact hdec
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h30]
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 _) >>> 2).toNat = _
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hH, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ p)) (by positivity)) hH)]
  · simp only [SymState.toState_pc, rfPairS.res, E.eval, BinOp.eval, h29, hdec, CmpOp.eval]
    interval_cases k <;> exact bv_reloc_off b _ _ _ rfl

private theorem pair_loop {image : Image} {b : Word} (hc : CodeAt image b CODE_KG_run_fold) (tree M : Nat) (es : List Node) (hes : es.length < 64) (hM : M ≤ 10) :
    ∀ (k p : Nat) (s : MachineState), p + (k + 1) = M → s.pc = b + BitVec.ofNat 64 (4 * 11) → s.getReg .x7 = BitVec.ofNat 64 (pairA p) → s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p) →
      s.getReg .x29 = BitVec.ofNat 64 (k + 1) → s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p) → s.getReg .x14 = BitVec.ofNat 64 tree →
      (∀ i < 2 * M, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) →
      ∃ t, SafeSteps image s (17 * (k + 1)) (17 * (k + 1)) t ∧ (∀ q, p ≤ q → q < M → PB t tree es q) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, 0x38d0)] s t ∧
        t.pc = b + BitVec.ofNat 64 (4 * 28) := by
  intro k
  induction k with
  | zero =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨t, hst, hpb, hr, hme, -, -, -, -, hpt⟩ := pair_step hc tree es hes p 0 (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    refine ⟨t, hst, fun q h1 h2 => by obtain rfl : q = p := by omega
                                      exact hpb, hr, hme.mono ?_, hpt⟩
    intro a ha rng hrng
    have h0 := ha _ (List.mem_singleton.2 rfl)
    rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega
  | succ k ih =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨u, hst, hpb, hr, hme, g7, g28, g29, g30, hpu⟩ := pair_step hc tree es hes p (k + 1) (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    rw [if_neg (by omega)] at hpu
    have hlow : ∀ i < 2 * M, ∀ d, d = 0x1610 ∨ d = 0x1618 → u.getMem (BitVec.ofNat 64 (d + 16 * i)) = s.getMem (BitVec.ofNat 64 (d + 16 * i)) := fun i hi d hd =>
      hme _ (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [pairA]; omega)
    obtain ⟨t, hst', hpb', hr', hme', hpt⟩ := ih (p + 1) u (by omega) hpu g7 g28 g29 g30 (by rw [hr .x14 (by decide), h14])
      (fun i hi => by rw [hlow i hi _ (Or.inl rfl), hlow i hi _ (Or.inr rfl)]; exact hm i hi)
    refine ⟨t, SafeSteps.of_eq (hst.trans hst') (by ring) (by ring), fun q h1 h2 => ?_, hr.trans hr' (by decide) (by decide), ?_, hpt⟩
    · by_cases h : q = p
      · subst h
        exact hpb.frame fun d hd => hme' _ (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      · exact hpb' q (by omega) h2
    · refine (hme.mono ?_).trans (hme'.mono ?_) <;>
        (intro a ha rng hrng
         have h0 := ha _ (List.mem_singleton.2 rfl)
         rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega)

/-! ### The steps of an absorbing chain -/

private theorem fold_node (ans : BitVec 256) :
    nodeLo0 (chainNodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (chainNodeOf ans) = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (rv64_remu (ans.extractLsb' 128 64) 135#64 <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) = rv64_remu (ans.extractLsb' 128 64) 135#64 >>> 7 :=
  node_c1_parts ans HI_A (by decide) (by decide)

private theorem fold_bits (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (BitVec.ofNat 64 ((b + 2 * c) * 2 ^ 41) ||| (BitVec.ofNat 64 a <<< 40) : Word) = BitVec.ofNat 64 (a + 2 * b + 4 * c) <<< 40 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

/-- Header of a step: the stored top bits of the pair, the top bit of the node, and the fixed part. -/
private theorem fold_hdr (K l lf c st : Nat) (x y z : Node) :
    ((BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2 ^ 41) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< 40)) ||| packHdr0 0 K l lf c st 0 : Word) = packHdr0 0 K l lf c st (hiMaskOf [x, y, z]) := by
  have hm : hiMaskOf [x, y, z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by simp [hiMaskOf]; ring
  have hx := nodeHiBit_lt2 x
  have hy := nodeHiBit_lt2 y
  have hz := nodeHiBit_lt2 z
  rw [hm, fold_bits _ _ _ hx hy hz, BitVec.or_comm]
  exact packHdr0_or_hiMask K l lf c st _ (by omega)

/-- Registers and pair blocks at the head of the loop, `n` steps before the end. -/
private structure LoopSt (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node) : Prop where
  h5 : s.getReg .x5 = 0#64
  h7 : s.getReg .x7 = 1#64 <<< 33
  h10 : 0 < n → s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8)
  h11 : s.getReg .x11 = 64#64
  h12 : s.getReg .x12 = ADDR_HOUT
  h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  h14 : s.getReg .x14 = 135#64
  h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l)
  h16 : s.getReg .x16 = BitVec.ofNat 64 n
  h17 : s.getReg .x17 = 13832#64
  node : NodeRegs s .x28 .x29 .x30 x
  blk : ∀ p < foldM l, PB s tree es p

/-- Registers that the loop changes. -/
private def lpClob : List Reg := [.x6, .x10, .x13, .x16, .x28, .x29, .x30, .x31]
/-- Memory that a chain changes. -/
private abbrev foldRng : List (Nat × Nat) := [(0x1000, 0x1060), (0x3600, 0x38d0)]

private theorem ix_next {l c st : Nat} (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (h : st + 1 ≤ htW l - 2) :
    (foldIx l c st = 0 → foldIx l c (st + 1) = foldM l - 1) ∧ (foldIx l c st ≠ 0 → foldIx l c (st + 1) = foldIx l c st - 1) := by
  unfold foldIx
  rcases foNat l hl with ⟨hL, hA, h1, h2, -⟩ | ⟨hL, hA, h1, h2, -⟩ <;> (rw [hL] at hcL; rw [hA] at hcA ⊢; rw [h2] at h ⊢; rw [h1]; interval_cases c <;> omega)

/-- After the hash call: next node, next header, next pair block. -/
private theorem fold_post {image : Image} {b : Word} (hc : CodeAt image b CODE_KG_run_fold) (l tree lf c st n : Nat) (es : List Node) (ans : BitVec 256) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 60)) (h5 : s.getReg .x5 = 0#64) (h7 : s.getReg .x7 = 1#64 <<< 33) (h10 : s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8))
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0) (h14 : s.getReg .x14 = 135#64)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (n + 1)) (h17 : s.getReg .x17 = 13832#64)
    (hw0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64) (hw1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64) (hw2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hblk : ∀ p < foldM l, PB s tree es p) :
    ∃ t k cy, k ≤ 15 ∧ cy ≤ 18 ∧ SafeSteps image s k cy t ∧ LoopSt t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 75 else 52) ∧
      RegsPreserved lpClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hN := foNat l hl
  have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
  have hst1 := symRun_safe_reloc rfPostS (by rfl) (show CodeAt image _ rfPost by simpa [rfPost] using CodeAt.sub hc 60 12 (by decide)) s hpc (by
    simp only [Result.obligsSafe, rfPostS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h12, ADDR_HOUT]; decide)
  set u := rfPostS.res.st.toState s (rfPostS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 60)) - 0x1000#64)) with hu
  have hur : RegsPreserved [.x6, .x13, .x16, .x28, .x29, .x30] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u13 : u.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st + 1) 0 := by
    simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h13, h7]
    exact packHdr0_add_step KIND_F_HT l lf c st (by omega)
  have u16 : u.getReg .x16 = BitVec.ofNat 64 n := by
    simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h16]
    exact bv_add_neg_one (by omega)
  have unode : NodeRegs u .x28 .x29 .x30 (chainNodeOf ans) := by
    obtain ⟨e0, e1, e2⟩ := fold_node ans
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h12, h14, hw0, hw1, hw2]
    · exact e0.symm
    · exact e1.symm
    · exact e2.symm
  -- the pointer before the last two instructions
  have hmid : ∃ v k, k ≤ 1 ∧ SafeSteps image u k k v ∧ v.pc = b + BitVec.ofNat 64 (4 * 73) ∧ RegsPreserved [.x10] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧
      v.getReg .x10 = BitVec.ofNat 64 (pairA (if foldIx l c st = 0 then foldM l else foldIx l c st) + 8) := by
    by_cases h0 : foldIx l c st = 0
    · have hupc : u.pc = b + BitVec.ofNat 64 (4 * 72) := by
        simp only [hu, SymState.toState_pc, rfPostS.res, E.eval, h10, h17, h0, CmpOp.eval]; exact bv_reloc_off b _ _ _ rfl
      have hst2 := symRun_safe_reloc rfAddS (by rfl) (show CodeAt image _ rfAdd by simpa [rfAdd] using CodeAt.sub hc 72 1 (by decide)) u hupc (by simp [Result.obligsSafe, rfAddS.res, Oblig.allSafe])
      refine ⟨_, 1, le_rfl, hst2, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _, ?_⟩
      · simp only [SymState.toState_pc, rfAddS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
      · simp only [SymState.toState_getReg, rfAddS.res, RegFile.get, E.eval, BinOp.eval, hur .x10 (by decide), hur .x15 (by decide), h10, h15, h0, if_true, ← BitVec.ofNat_add, pairA]
        congr 1; ring
    · refine ⟨u, 0, by omega, SafeSteps.refl u, ?_, RegsPreserved.refl _ _, fun _ => rfl, ?_⟩
      · have hne : BitVec.ofNat 64 (pairA (foldIx l c st) + 8) ≠ 13832#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)] at this; simp only [pairA] at this
          have e : (13832#64).toNat = 13832 := rfl
          omega
        simp only [hu, SymState.toState_pc, rfPostS.res, E.eval, h10, h17, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off b _ _ _ rfl
      · rw [hur .x10 (by decide), h10, if_neg h0]
  obtain ⟨v, k, hk, hstv, hvpc, hvr, hvm, v10⟩ := hmid
  have hst3 := symRun_safe_reloc rfEndS (by rfl) (show CodeAt image _ rfEnd by simpa [rfEnd] using CodeAt.sub hc 73 2 (by decide)) v hvpc (by simp [Result.obligsSafe, rfEndS.res, Oblig.allSafe])
  set t := rfEndS.res.st.toState v (rfEndS.res.pc.eval v + ((b + BitVec.ofNat 64 (4 * 73)) - 0x1000#64)) with ht
  have htr : RegsPreserved [.x10] v t := SymState.regsPreserved rfl v _
  have htm : ∀ a, t.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hut : RegsPreserved [.x10] u t := hvr.trans htr (fun _ h => h) (fun _ h => h)
  have hall : RegsPreserved lpClob s t := hur.trans hut (by decide) (by decide)
  have hmem : ∀ a, t.getMem a = s.getMem a := fun a => by rw [htm, hvm, hum]
  refine ⟨t, 12 + k + 2, 15 + k + 2, by omega, by omega, (hst1.trans hstv).trans hst3, ⟨?_, ?_, fun hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hall, hmem⟩
  · rw [hall .x5 (by decide), h5]
  · rw [hall .x7 (by decide), h7]
  · simp only [ht, SymState.toState_getReg, rfEndS.res, RegFile.get, E.eval, BinOp.eval, v10]
    have hx := ix_next hl hcA hcL (show st + 1 ≤ htW l - 2 by omega)
    have e : ∀ q q' : Nat, q < 11 → q' + 1 = q → (BitVec.ofNat 64 (pairA q + 8) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (pairA q' + 8) := by
      intro q q' hq hq'; subst hq'
      have : q' < 10 := by omega
      interval_cases q' <;> decide
    by_cases h0 : foldIx l c st = 0
    · rw [if_pos h0, hx.1 h0]; exact e _ _ (by omega) (by omega)
    · rw [if_neg h0, hx.2 h0]; exact e _ _ (by omega) (by omega)
  · rw [hall .x11 (by decide), h11]
  · rw [hall .x12 (by decide), h12]
  · rw [hut .x13 (by decide), u13]
  · rw [hall .x14 (by decide), h14]
  · rw [hall .x15 (by decide), h15]
  · rw [hut .x16 (by decide), u16]
  · rw [hall .x17 (by decide), h17]
  · exact ⟨by rw [hut .x28 (by decide)]; exact unode.1, by rw [hut .x29 (by decide)]; exact unode.2.1, by rw [hut .x30 (by decide)]; exact unode.2.2⟩
  · exact fun p hp => (hblk p hp).frame fun d _ => hmem _
  · simp only [ht, SymState.toState_pc, rfEndS.res, E.eval, hvr .x16 (by decide), u16, CmpOp.eval]
    by_cases h0 : n = 0
    · subst h0; exact bv_reloc_off b _ _ _ rfl
    · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
      simp only [bne_iff_ne, if_pos hne, if_neg h0]; exact bv_reloc_off b _ _ _ rfl

private theorem fold_step {image : Image} {b : Word} (hc : CodeAt image b CODE_KG_run_fold) (l tree lf c st n : Nat) (x : Node) (es : List Node) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 52)) (h : LoopSt s l tree lf c st (n + 1) x es) :
    SafeSimRun image s (hQuery (wireFold l tree lf c st x (pairOf es (foldIx l c st)))) 23 fun t ans k =>
      LoopSt t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 75 else 52) ∧ RegsPreserved lpClob s t ∧ MemEqOutside foldRng s t ∧ Cost k 25 1 := by
  have hN := foNat l hl
  have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
  have h10 := h.h10 (by omega)
  have hB := h.blk _ hp8
  generalize hP : pairOf es (foldIx l c st) = P at *
  have hp : foldIx l c st < 10 := by omega
  have hst1 := symRun_safe_reloc rfPreS (by rfl) (show CodeAt image _ rfPre by simpa [rfPre] using CodeAt.sub hc 52 7 (by decide)) s hpc (by
    simp only [Result.obligsSafe, rfPreS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10, pairA]
    generalize foldIx l c st = p at hp
    clear * - hp
    interval_cases p <;> decide)
  set u := rfPreS.res.st.toState s (rfPreS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 52)) - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 59) := by
    simp only [hu, SymState.toState_pc, rfPreS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
  have hur : RegsPreserved [.x6, .x31] s u := SymState.regsPreserved rfl s _
  -- what the block writes
  have hne : ∀ a : Nat, a < 2 ^ 64 → a ≠ pairA (foldIx l c st) + 8 → a ≠ pairA (foldIx l c st) + 24 → a ≠ pairA (foldIx l c st) + 32 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ha e1 e2 e3
    rw [hu, SymState.toState_getMem]
    refine memEval_eq_of_ne s _ _ fun kv hkv => ?_
    simp only [rfPreS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, h10, BitVec.toNat_add, BitVec.toNat_ofNat, pairA] at this e1 e2 e3; omega)
  have hmo : MemEqOutside foldRng s u := fun a ha => by
    have h1 := ha (0x3600, 0x38d0) (by simp)
    have := hne a.toNat a.isLt (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega)
    simpa using this
  have hf : fetch image u = some (.base .ECALL) := by rw [CodeAt.fetch_at hc 59 0x00000073#32 rfl u hupc, decode_ecall]
  have u10 : u.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8) := by rw [hur .x10 (by decide), h10]
  have u11 : u.getReg .x11 = 64#64 := by rw [hur .x11 (by decide), h.h11]
  have u12 : u.getReg .x12 = ADDR_HOUT := by rw [hur .x12 (by decide), h.h12]
  have eN : (BitVec.ofNat 64 (pairA (foldIx l c st) + 8)).toNat = pairA (foldIx l c st) + 8 := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u _ ADDR_HOUT 1 u10 u11 u12 le_rfl (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA, MEMORY_BYTES]; omega) (by decide) (by decide)
  have hq : hashInput u = wireFold l tree lf c st x P := by
    unfold wireFold wireCircuit
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ u10 u11 (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA]; omega)
    have hk : ∀ a, a < 2 ^ 63 → a ≠ pairA (foldIx l c st) + 8 → a ≠ pairA (foldIx l c st) + 24 → a ≠ pairA (foldIx l c st) + 32 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha => hne a (by omega)
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hB
    rw [hP] at b0 b2 b3 b4 b5
    intro j hj
    rw [← BitVec.ofNat_add]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_pos rfl, ← fold_hdr]
      rw [← b0, ← h.node.2.2, ← h.h13]
      have e8 : s.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA (foldIx l c st)) := by
        rw [h10]; generalize foldIx l c st = p at hp; clear * - hp; interval_cases p <;> decide
      simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, e8, h10]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp
    · exact (hk (pairA (foldIx l c st) + 16) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b1
    · simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h.node.1, h.node.2.1]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp [nodesPayloadWord]
    · simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h.node.1, h.node.2.1]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp [nodesPayloadWord]
    · exact (hk (pairA (foldIx l c st) + 40) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b2
    · exact (hk (pairA (foldIx l c st) + 48) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b3
    · exact (hk (pairA (foldIx l c st) + 56) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b4
    · exact (hk (pairA (foldIx l c st) + 64) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b5
  have hhash := SafeSimRun.of_hash hf (by rw [hur .x5 (by decide), h.h5]) hv ⟨Or.inl (by rw [u10, u11, show (64#64 : Word).toNat = 64 from rfl, bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)]; simp only [pairA, VM_LO]; omega), Or.inl (by rw [u12]; decide)⟩ hq
  refine ((SafeSimRun.steps_then hst1 hhash).then_steps_var (M := 15) ?_).conseq (by decide) fun t a k hp _ => hp
  rintro _ ans k ⟨k', ⟨rfl, rfl⟩, _, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [u12] at hw
  have hwo : ∀ a : Word, a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat → (writeHash u ans).getMem a = u.getMem a := fun a ha => by
    apply writeHash_getMem_ne u ans a <;> (rw [u12]; rintro rfl; revert ha; decide)
  obtain ⟨t, k, cy, hk, hcy, hst2, hL, hpt, hrt, hmt⟩ := fold_post hc l tree lf c st n es ans hl hcA hcL hst (writeHash u ans) (by rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl)
    (by rw [writeHash_getReg, hur .x5 (by decide), h.h5]) (by rw [writeHash_getReg, hur .x7 (by decide), h.h7]) (by rw [writeHash_getReg, u10]) (by rw [writeHash_getReg, u11])
    (by rw [writeHash_getReg, u12]) (by rw [writeHash_getReg, hur .x13 (by decide), h.h13]) (by rw [writeHash_getReg, hur .x14 (by decide), h.h14])
    (by rw [writeHash_getReg, hur .x15 (by decide), h.h15]) (by rw [writeHash_getReg, hur .x16 (by decide), h.h16]) (by rw [writeHash_getReg, hur .x17 (by decide), h.h17])
    hw.1 hw.2.1 hw.2.2.1
    (fun q hq => (h.blk q hq).frame fun d hd => by
      have e : (BitVec.ofNat 64 (pairA q + d)).toNat = pairA q + d := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
      rw [hwo _ (by rw [e]; simp only [pairA]; omega)]
      exact hne _ (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega))
  refine ⟨k, cy, t, hk, hst2, hL, hpt, ?_, fun a ha => ?_, ?_⟩
  · exact hur.trans ((writeHash_regsPreserved lpClob u ans).trans hrt (fun _ h => h) (fun _ h => h)) (by decide) (fun _ h => h)
  · have h1 := ha (0x1000, 0x1060) (by simp)
    rw [hmt, hwo a (by omega), hmo a ha]
  · simp only [Cost, ExecCost.add, wireFold, wireCircuit, mkQuery_blocks, rfPreS.res]; omega

private theorem fold_loop {image : Image} {b : Word} (hc : CodeAt image b CODE_KG_run_fold) (l tree lf c : Nat) (es : List Node) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) :
    ∀ (n st : Nat) (x : Node) (s : MachineState), st + n ≤ htW l - 1 → s.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 75 else 52) → LoopSt s l tree lf c st n x es →
      SafeSimRun image s (foldChainM l tree lf c es st n x) (23 * n) fun t y k =>
        NodeRegs t .x28 .x29 .x30 y ∧ (∀ p < foldM l, PB t tree es p) ∧ t.pc = b + BitVec.ofNat 64 (4 * 75) ∧ RegsPreserved lpClob s t ∧ MemEqOutside foldRng s t ∧ Cost k (25 * n) n := by
  intro n
  induction n with
  | zero =>
    intro st x s _ hpc h
    refine (SafeSimRun.of_steps_val x (SafeSteps.refl s)).conseq (by omega) ?_
    rintro t y k ⟨rfl, rfl, rfl⟩ _
    exact ⟨h.node, h.blk, hpc, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp [Cost]⟩
  | succ n ih =>
    intro st x s hst hpc h
    rw [if_neg (by omega)] at hpc
    refine ((fold_step hc l tree lf c st n x es hl hcA hcL hst s hpc h).bind fun u ans k hu _ => ih (st + 1) (chainNodeOf ans) u (by omega) hu.2.1 hu.1).conseq (by omega) ?_
    rintro t y k ⟨u, ans, k1, k2, ⟨-, -, hr1, hm1, hk1⟩, -, ⟨hn, hb, hp, hr2, hm2, hk2⟩, -, rfl⟩ _
    refine ⟨hn, hb, hp, hr1.trans hr2 (fun _ h => h) (fun _ h => h), hm1.trans hm2, ?_⟩
    simp only [Cost, ExecCost.add] at *; constructor
    · have := hk1.1; have := hk2.1; rw [Nat.mul_add]; omega
    · omega

/-! ### `run_fold` -/

private theorem hdr_toNat (K l lf c : Nat) : (packHdr0 0 K l lf c 0 0).toNat = (K % 16) * 2 ^ 8 + (l % 16) * 2 ^ 12 + (lf % 4096) * 2 ^ 16 + (c % 32) * 2 ^ 28 := by
  unfold packHdr0
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hdr_chain (K l lf c : Nat) (hc : c < 32) : (packHdr0 0 K l lf c 0 0 >>> 28 : Word) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, hdr_toNat, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hdr_layer (K l lf c : Nat) : ((packHdr0 0 K l lf c 0 0 >>> 12) &&& 1#64 : Word) = BitVec.ofNat 64 (l % 2) := by
  apply BitVec.eq_of_toNat_eq
  have e : (1#64 : Word).toNat = 2 ^ 1 - 1 := rfl
  rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, hdr_toNat, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem rf_head {image : Image} {b : Word} (hc : CodeAt image b CODE_KG_run_fold) (s : MachineState) (l lf c : Nat) (hl : l < 4) (hcL : c < 32) (hpc : s.pc = b)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) :
    ∃ u, SafeSteps image s 5 5 u ∧ u.pc = b + BitVec.ofNat 64 (4 * if c < foldA l then 79 else 5) ∧ RegsPreserved [.x5, .x6, .x7] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x5 = BitVec.ofNat 64 c ∧ u.getReg .x6 = BitVec.ofNat 64 (l % 2) ∧ u.getReg .x7 = BitVec.ofNat 64 (foldA l) := by
  have hN := foNat l hl
  have hst := symRun_safe_reloc rfHeadS (by rfl) (show CodeAt image b rfHead by simpa [rfHead] using CodeAt.sub hc 0 5 (by decide)) s hpc (by simp [Result.obligsSafe, rfHeadS.res, Oblig.allSafe])
  have e5 := hdr_chain KIND_F_HT l lf c hcL
  have e6 := hdr_layer KIND_F_HT l lf c
  have e7 : (BitVec.ofNat 64 (l % 2) + 18#64 : Word) = BitVec.ofNat 64 (foldA l) := by
    clear * - hl; interval_cases l <;> decide
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, rfHeadS.res, E.eval, BinOp.eval, h13]
    change (if CmpOp.ltu.eval (packHdr0 0 KIND_F_HT l lf c 0 0 >>> 28) (((packHdr0 0 KIND_F_HT l lf c 0 0 >>> 12) &&& 1#64) + 18#64) then _ else _) + _ = _
    rw [e5, e6, e7]
    simp only [CmpOp.eval, BitVec.ult, bv_ofNat_toNat_of_lt (show c < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show foldA l < 2 ^ 64 by omega), decide_eq_true_eq]
    by_cases h : c < foldA l
    · simp only [if_pos h]; exact bv_reloc_eq b _ _ rfl
    · simp only [if_neg h]; exact bv_reloc_eq b _ _ rfl
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e5
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e6
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]
    exact (congrArg (· + 18#64) e6).trans e7

/-- To word 28, with the pair blocks in place. -/
private theorem rf_pairs {image : Image} {b : Word} (hc : CodeAt image b CODE_KG_run_fold) (s : MachineState) (l tree c : Nat) (es : List Node) (hl : l < 4) (hcL : c < 32) (hes : es.length = foldA l)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 5)) (h5 : s.getReg .x5 = BitVec.ofNat 64 c) (h6 : s.getReg .x6 = BitVec.ofNat 64 (l % 2)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (foldA l))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 tree) (hE : if c = foldA l then EndsIn s l es else PairBlk s l tree es) :
    ∃ u k, k + 43 ≤ foldC l c ∧ SafeSteps image s k k u ∧ u.pc = b + BitVec.ofNat 64 (4 * 28) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s u ∧ MemEqOutside foldRng s u ∧ ∀ p < foldM l, PB u tree es p := by
  have hN := foNat l hl
  have hst := symRun_safe_reloc rfSelS (by rfl) (show CodeAt image _ rfSel by simpa [rfSel] using CodeAt.sub hc 5 1 (by decide)) s hpc (by simp [Result.obligsSafe, rfSelS.res, Oblig.allSafe])
  set u := rfSelS.res.st.toState s (rfSelS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hu
  have hur : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h : c = foldA l
  · rw [if_pos h] at hE
    have hupc : u.pc = b + BitVec.ofNat 64 (4 * 6) := by
      simp only [hu, SymState.toState_pc, rfSelS.res, E.eval, h5, h7, h, CmpOp.eval, bne_self_eq_false, Bool.false_eq_true, if_false]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_safe_reloc rfIniS (by rfl) (show CodeAt image _ rfIni by simpa [rfIni] using CodeAt.sub hc 6 5 (by decide)) u hupc (by simp [Result.obligsSafe, rfIniS.res, Oblig.allSafe])
    set v := rfIniS.res.st.toState u (rfIniS.res.pc.eval u + ((b + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with hv
    have hvr : RegsPreserved [.x7, .x28, .x29, .x30] u v := SymState.regsPreserved rfl u _
    have hvm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
    obtain ⟨t, hst3, hpb, hr, hme, hpt⟩ := pair_loop hc tree (foldM l) es (by omega) (by omega) (foldM l - 1) 0 v (by omega)
      (by simp only [hv, SymState.toState_pc, rfIniS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval]; rfl)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval])
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval, BinOp.eval, hur .x6 (by decide), h6]
          clear * - hl; interval_cases l <;> decide)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval, BinOp.eval, hur .x24 (by decide), hE.hi, pow_zero, Nat.div_one])
      (by rw [hvr .x14 (by decide), hur .x14 (by decide), h14])
      (fun i hi => by rw [hvm, hum, hvm, hum]; exact hE.mem i hi)
    refine ⟨t, 1 + 5 + 17 * (foldM l - 1 + 1), by rw [foldC, if_pos h]; omega, (hst.trans hst2).trans hst3, hpt, ?_, fun a ha => ?_, fun p hp => hpb p (by omega) hp⟩
    · exact (hur.trans hvr (c := [.x7, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans hr (by decide) (by decide)
    · have h1 := ha (0x3600, 0x38d0) (by simp)
      rw [hme a (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; exact h1), hvm, hum]
  · rw [if_neg h] at hE
    have hne : BitVec.ofNat 64 c ≠ BitVec.ofNat 64 (foldA l) := by
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
    refine ⟨u, 1, by rw [foldC, if_neg h]; omega, hst, ?_, hur.mono (by decide), fun a _ => hum a, fun p hp => PB.frame (hE p hp) fun d _ => hum _⟩
    simp only [hu, SymState.toState_pc, rfSelS.res, E.eval, h5, h7, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off b _ _ _ rfl

private theorem rfSet_ptr (l c st : Nat) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st ≤ htW l - 2) :
    (rv64_remu ((BitVec.ofNat 64 c <<< 1) + BitVec.ofNat 64 c + 34#64 - BitVec.ofNat 64 st) (BitVec.ofNat 64 (l % 2) + 9#64) * 72#64 + 13832#64 : Word) =
      BitVec.ofNat 64 (pairA (foldIx l c st) + 8) := by
  have hN := foNat l hl
  have hc22 : c < 22 := by omega
  have e1 : ((BitVec.ofNat 64 c <<< 1) + BitVec.ofNat 64 c + 34#64 : Word) = BitVec.ofNat 64 (3 * c + 34) := by
    clear * - hc22; interval_cases c <;> decide
  have e2 : (BitVec.ofNat 64 (l % 2) + 9#64 : Word) = BitVec.ofNat 64 (foldM l) := by
    clear * - hl; interval_cases l <;> decide
  have e3 : rv64_remu (BitVec.ofNat 64 (3 * c + 34 - st)) (BitVec.ofNat 64 (foldM l)) = BitVec.ofNat 64 (foldIx l c st) := by
    have hne : BitVec.ofNat 64 (foldM l) ≠ 0#64 := by
      clear * - hl; interval_cases l <;> decide
    have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hne, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    unfold foldIx
    rcases hN with ⟨hL, hA, hM, hW, _⟩ | ⟨hL, hA, hM, hW, _⟩ <;> (rw [hL] at hcL; rw [hA] at hcA ⊢; rw [hW] at hst ⊢; rw [hM]; interval_cases c <;> omega)
  rw [e1, e2, bv_ofNat_sub (by omega) (by omega), e3, show (72#64 : Word) = BitVec.ofNat 64 72 from rfl, show (13832#64 : Word) = BitVec.ofNat 64 13832 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1; unfold pairA; ring

theorem runFoldHigh_of_safe {image : Image} {b : Word} (hc : CodeAt image b CODE_KG_run_fold) : RunFoldHighSafe image b := by
  intro s l tree lf c st n x es hpc _hgp hl hcA hcL hst hes ha hE
  have hN := foNat l hl
  obtain ⟨u, hst1, hupc, hur, hum, u5, u6, u7⟩ := rf_head hc s l lf c hl (by omega) hpc ha.hdr
  rw [if_neg (by omega)] at hupc
  obtain ⟨v, k, hk, hst2, hvpc, hvr, hvm, hvb⟩ := rf_pairs hc u l tree c es hl (by omega) hes hupc u5 u6 u7 (by rw [hur .x14 (by decide), ha.tree]) (by
    split_ifs at hE ⊢
    · exact ⟨fun i hi => by rw [hum, hum]; exact hE.mem i hi, by rw [hur .x24 (by decide)]; exact hE.hi⟩
    · exact fun p hp => PB.frame (hE p hp) fun d _ => hum _)
  have hsv : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s v := hur.trans hvr (by decide) (by decide)
  have hmv : MemEqOutside foldRng s v := fun a ha => by rw [hvm a ha, hum]
  have v5 : v.getReg .x5 = BitVec.ofNat 64 c := by rw [hvr .x5 (by decide), u5]
  have v6 : v.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hvr .x6 (by decide), u6]
  have hst3 := symRun_safe_reloc rfBeqS (by rfl) (show CodeAt image _ rfBeq by simpa [rfBeq] using CodeAt.sub hc 28 1 (by decide)) v hvpc (by simp [Result.obligsSafe, rfBeqS.res, Oblig.allSafe])
  set w := rfBeqS.res.st.toState v (rfBeqS.res.pc.eval v + ((b + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hw
  have hwr : RegsPreserved [] v w := SymState.regsPreserved rfl v _
  have hwm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hsw : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s w := hsv.trans hwr (fun _ h => h) (by decide)
  have hmw : MemEqOutside foldRng s w := fun a ha => by rw [hwm, hmv a ha]
  by_cases h0 : n = 0
  · subst h0
    have hwpc : w.pc = b + BitVec.ofNat 64 (4 * 78) := by
      simp only [hw, SymState.toState_pc, rfBeqS.res, E.eval, hsv .x16 (by decide), ha.n, CmpOp.eval]; exact bv_reloc_off b _ _ _ rfl
    refine (SafeSimRun.of_steps_val x (((hst1.trans hst2).trans hst3).trans (SafeSteps.of_ret hc 78 rfl w hwpc))).conseq (by simp only [rfBeqS.res]; omega) ?_
    rintro t y k' ⟨rfl, rfl, rfl⟩ _
    refine ⟨⟨?_, ?_, ?_⟩, fun p hp => PB.frame (hvb p hp) fun d _ => by rw [MachineState.getMem_setPC, hwm], ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
    · rw [MachineState.getReg_setPC, hsw .x10 (by decide)]; exact ha.node.1
    · rw [MachineState.getReg_setPC, hsw .x11 (by decide)]; exact ha.node.2.1
    · rw [MachineState.getReg_setPC, hsw .x12 (by decide)]; exact ha.node.2.2
    · change w.getReg .x1 &&& ~~~1#64 = _; rw [hsw .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact (hsw.mono (by decide)) r hr
    · rw [MachineState.getMem_setPC]; exact hmw a ha
    · simp only [Cost, rfBeqS.res]; omega
  · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
    have hwpc : w.pc = b + BitVec.ofNat 64 (4 * 29) := by
      simp only [hw, SymState.toState_pc, rfBeqS.res, E.eval, hsv .x16 (by decide), ha.n, CmpOp.eval, beq_iff_eq, if_neg hne]; exact bv_reloc_off b _ _ _ rfl
    have hst4 := symRun_safe_reloc rfSetS (by rfl) (show CodeAt image _ rfSet by simpa [rfSet] using CodeAt.sub hc 29 23 (by decide)) w hwpc (by simp [Result.obligsSafe, rfSetS.res, Oblig.allSafe])
    set z := rfSetS.res.st.toState w (rfSetS.res.pc.eval w + ((b + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with hz
    have hzr : RegsPreserved leafClob w z := SymState.regsPreserved rfl w _
    have hzm : ∀ a, z.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have w5 : w.getReg .x5 = BitVec.ofNat 64 c := by rw [hwr .x5 (by decide), v5]
    have w6 : w.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hwr .x6 (by decide), v6]
    have w15 : w.getReg .x15 = BitVec.ofNat 64 st := by rw [hsw .x15 (by decide), ha.st]
    have hL : LoopSt z l tree lf c st n x es := by
      refine ⟨?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun p hp => PB.frame (hvb p hp) fun d _ => by rw [hzm, hwm]⟩ <;>
        simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
      · rfl
      · exact rfSet_ptr l c st hl hcA hcL (by omega)
      · rw [hsw .x13 (by decide), ha.hdr]; exact packHdr0_or_step KIND_F_HT l lf c st (by omega)
      · clear * - hl; interval_cases l <;> decide
      · rw [hsw .x16 (by decide), ha.n]
      · rw [hsw .x10 (by decide)]; exact ha.node.1
      · rw [hsw .x11 (by decide)]; exact ha.node.2.1
      · rw [hsw .x12 (by decide)]; exact ha.node.2.2
    have hrun := fold_loop hc l tree lf c es hl hcA hcL n st x z hst (by
      rw [if_neg h0]; simp only [hz, SymState.toState_pc, rfSetS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl) hL
    refine ((SafeSimRun.steps_then (((hst1.trans hst2).trans hst3).trans hst4) hrun).then_steps_var (M := 4) (Q := fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (foldC l c + 28 * n) n) ?_).conseq
      (by simp only [rfBeqS.res, rfSetS.res]; omega) fun t a k hp _ => hp
    rintro t y _ ⟨k', ⟨tn, tb, tpc, tr, tm, tk⟩, -, rfl⟩ -
    have hst5 := symRun_safe_reloc rfFinS (by rfl) (show CodeAt image _ rfFin by simpa [rfFin] using CodeAt.sub hc 75 3 (by decide)) t tpc (by simp [Result.obligsSafe, rfFinS.res, Oblig.allSafe])
    set f := rfFinS.res.st.toState t (rfFinS.res.pc.eval t + ((b + BitVec.ofNat 64 (4 * 75)) - 0x1000#64)) with hf
    have hfpc : f.pc = b + BitVec.ofNat 64 (4 * 78) := by
      simp only [hf, SymState.toState_pc, rfFinS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
    have hfr : RegsPreserved [.x10, .x11, .x12] t f := SymState.regsPreserved rfl t _
    have hfm : ∀ a, f.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    have hall : RegsPreserved leafClob s f :=
      ((hsw.trans hzr (c := leafClob) (by decide) (fun _ h => h)).trans tr (c := leafClob) (fun _ h => h) (by decide)).trans hfr (fun _ h => h) (by decide)
    refine ⟨4, 4, _, le_rfl, hst5.trans (SafeSteps.of_ret hc 78 rfl f hfpc), ⟨?_, ?_, ?_⟩, fun p hp => PB.frame (tb p hp) fun d _ => by rw [MachineState.getMem_setPC, hfm], ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; exact tn.1
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; exact tn.2.1
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; exact tn.2.2
    · change f.getReg .x1 &&& ~~~1#64 = _; rw [hall .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact hall r hr
    · rw [MachineState.getMem_setPC, hfm, tm a ha, hzm, hmw a ha]
    · simp only [Cost, ExecCost.add, rfBeqS.res, rfSetS.res, Nat.zero_add, Nat.add_zero] at tk ⊢; omega

/-- An ordinary chain. -/
theorem runFoldLow_of_safe {image : Image} {b rc : Word} (h : FoldAt image b rc) : RunFoldLowSafe image b := by
  intro s l tree lf c st n x hpc hgp hl hcA hst ha
  have hN := foNat l hl
  obtain ⟨u, hst1, hupc, hur, hum, -, -, -⟩ := rf_head h.fold s l lf c hl (by omega) hpc ha.hdr
  rw [if_pos hcA] at hupc
  have hupc' : u.pc = rc := by rw [hupc, h.adj]
  have hrun := runChain_spec_safe h.chain u hupc' (by rw [hur .x3 (by decide), hgp]) KIND_F_HT l lf c tree st n false x hst
    (by rw [hur .x10 (by decide)]; exact ha.node.1) (by rw [hur .x11 (by decide)]; exact ha.node.2.1)
    (by rw [hur .x12 (by decide)]; exact ha.node.2.2) (by rw [hur .x13 (by decide), ha.hdr]) (by rw [hur .x14 (by decide), ha.tree]) (by rw [hur .x15 (by decide), ha.st])
    (by rw [hur .x16 (by decide), ha.n]) (by rw [hur .x17 (by decide), ha.z]; rfl)
  rw [chainIdeal_eq_htChainM] at hrun
  refine (SafeSimRun.steps_then hst1 hrun).conseq (by omega) ?_
  rintro t y _ ⟨k, ⟨tpc, t0, t1, t2, tr, tm, -, tcy, tb, -⟩, -, rfl⟩ -
  refine ⟨⟨t0, t1, t2⟩, ⟨by rw [tpc, hur .x1 (by decide)], hur.trans tr (by decide) (by decide), fun a ha => by rw [tm a ha, hum]⟩, ?_⟩
  simp only [Cost, ExecCost.add, tb, Nat.zero_add]
  have e : (23 + ORACLE_QUERY_RISCV_CYCLES) * n = 23 * n + ORACLE_QUERY_RISCV_CYCLES * n := by ring
  rw [e] at tcy
  generalize ORACLE_QUERY_RISCV_CYCLES * n = q at *
  omega

theorem runFoldHigh_of {image : Image} {b : Word} (hc : CodeAt image b CODE_KG_run_fold) : RunFoldHigh image b :=
  fun s l tree lf c st n x es hpc hgp hl hcA hcL hst hes ha he =>
    (runFoldHigh_of_safe hc s l tree lf c st n x es hpc hgp hl hcA hcL hst hes ha he).toSimRun

theorem runFoldLow_of {image : Image} {b rc : Word} (h : FoldAt image b rc) : RunFoldLow image b :=
  fun s l tree lf c st n x hpc hgp hl hcA hst ha =>
    (runFoldLow_of_safe h s l tree lf c st n x hpc hgp hl hcA hst ha).toSimRun

end ShrincsGolfCandidate.S2769.Machine
