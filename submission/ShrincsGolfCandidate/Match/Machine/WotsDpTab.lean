import ShrincsGolfCandidate.Match.Machine.WotsDpMath

/-! # Lane W: `build_dp0_only` -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

private def dpI : List (BitVec 32) := CODE_build_dp0_only.take 6
private def dpA' : List (BitVec 32) := (CODE_build_dp0_only.drop 6).take 4
private def dpB : List (BitVec 32) := (CODE_build_dp0_only.drop 10).take 1
private def dpC : List (BitVec 32) := (CODE_build_dp0_only.drop 11).take 8
private def dp0 : List (BitVec 32) := (CODE_build_dp0_only.drop 19).take 5
private def dp1 : List (BitVec 32) := (CODE_build_dp0_only.drop 24).take 5
private def dpS : List (BitVec 32) := (CODE_build_dp0_only.drop 29).take 4
private def dpK : List (BitVec 32) := (CODE_build_dp0_only.drop 33).take 3
shrincs_block dpIs := symRun {} dpI 0x1000#64 30
shrincs_block dpAs := symRun {} dpA' 0x1000#64 30
shrincs_block dpBs := symRun {} dpB 0x1000#64 30
shrincs_block dpCs := symRun {} dpC 0x1000#64 30
shrincs_block dp0s := symRun {} dp0 0x1000#64 30
shrincs_block dp1s := symRun {} dp1 0x1000#64 30
shrincs_block dpSs := symRun {} dpS 0x1000#64 30
shrincs_block dpKs := symRun {} dpK 0x1000#64 30
private theorem dpIi : allPcIndep dpI = true := rfl
private theorem dpAi : allPcIndep dpA' = true := rfl
private theorem dpBi : allPcIndep dpB = true := rfl
private theorem dpCi : allPcIndep dpC = true := rfl
private theorem dp0i : allPcIndep dp0 = true := rfl
private theorem dp1i : allPcIndep dp1 = true := rfl
private theorem dpSi : allPcIndep dpS = true := rfl
private theorem dpKi : allPcIndep dpK = true := rfl

/-- Word `y` of row `i`; the entries start at word 64. -/
def cell (tbl i y : Nat) : Nat := tbl + 8192 * i + 8 * y

theorem mask2 : ∀ n < 512, ((BitVec.ofNat 64 n + 2#64) &&& 18446744073709551614#64) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * (n / 2 * 2 + 2)) := by
  decide +kernel

/-- Number of entries written in row `k + 1`. -/
def rowN (w V k : Nat) : Nat := min ((k + 1) * (w - 1)) V / 2 * 2 + 2

section
variable {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_only) (s : MachineState)
include hc

theorem elem0 (hpc : s.pc = b + BitVec.ofNat 64 (4 * 19)) {P Q R : Nat} (h28 : s.getReg .x28 = BitVec.ofNat 64 P) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 R) (hP : P % 8 = 0 ∧ P + 32 ≤ MEMORY_BYTES) (hQ : Q % 8 = 0 ∧ Q + 32 ≤ MEMORY_BYTES)
    (hR : R % 8 = 0 ∧ R + 32 ≤ MEMORY_BYTES) : let v := s.getReg .x7 + s.getMem (BitVec.ofNat 64 (P + 0)) - s.getMem (BitVec.ofNat 64 (Q + 0))
    ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 24) ∧ t.getReg .x7 = v ∧ RegsPreserved [.x5, .x6, .x7] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (R + 0) then v else s.getMem a := by
  intro v
  have e1 : s.getReg .x28 + 0#64 = BitVec.ofNat 64 (P + 0) := by rw [h28]; exact ofNat_add P 0
  have e2 : s.getReg .x30 + 0#64 = BitVec.ofNat 64 (Q + 0) := by rw [h30]; exact ofNat_add Q 0
  have e3 : s.getReg .x10 + 0#64 = BitVec.ofNat 64 (R + 0) := by rw [h10]; exact ofNat_add R 0
  have f1 : s.getReg .x28 = BitVec.ofNat 64 (P + 0) := h28
  have f2 : s.getReg .x30 = BitVec.ofNat 64 (Q + 0) := h30
  have h := symRun_reloc dp0s dp0i (CodeAt.sub hc 19 5 (by decide)) s hpc (by
    simp only [Result.obligs, dp0s.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, e2, e3]
    exact ⟨valid8 (by omega) (by omega), valid8 (by omega) (by omega), valid8 (by omega) (by omega)⟩)
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [dp0s.res, E.eval]), ?_, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [SymState.toState_getReg, dp0s.res, RegFile.get, E.eval, BinOp.eval, f1, f2]; rfl
  · simp only [SymState.toState_getMem, dp0s.res, memEval, Addr.eval, E.eval, BinOp.eval, f1, f2, e3]; rfl

theorem elem1 (hpc : s.pc = b + BitVec.ofNat 64 (4 * 24)) {P Q R : Nat} (h28 : s.getReg .x28 = BitVec.ofNat 64 P) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 R) (hP : P % 8 = 0 ∧ P + 32 ≤ MEMORY_BYTES) (hQ : Q % 8 = 0 ∧ Q + 32 ≤ MEMORY_BYTES)
    (hR : R % 8 = 0 ∧ R + 32 ≤ MEMORY_BYTES) : let v := s.getReg .x7 + s.getMem (BitVec.ofNat 64 (P + 8)) - s.getMem (BitVec.ofNat 64 (Q + 8))
    ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 29) ∧ t.getReg .x7 = v ∧ RegsPreserved [.x5, .x6, .x7] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (R + 8) then v else s.getMem a := by
  intro v
  have e1 : s.getReg .x28 + 8#64 = BitVec.ofNat 64 (P + 8) := by rw [h28]; exact ofNat_add P 8
  have e2 : s.getReg .x30 + 8#64 = BitVec.ofNat 64 (Q + 8) := by rw [h30]; exact ofNat_add Q 8
  have e3 : s.getReg .x10 + 8#64 = BitVec.ofNat 64 (R + 8) := by rw [h10]; exact ofNat_add R 8
  have h := symRun_reloc dp1s dp1i (CodeAt.sub hc 24 5 (by decide)) s hpc (by
    simp only [Result.obligs, dp1s.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, e2, e3]
    exact ⟨valid8 (by omega) (by omega), valid8 (by omega) (by omega), valid8 (by omega) (by omega)⟩)
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [dp1s.res, E.eval]), ?_, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [SymState.toState_getReg, dp1s.res, RegFile.get, E.eval, BinOp.eval, e1, e2]; rfl
  · simp only [SymState.toState_getMem, dp1s.res, memEval, Addr.eval, E.eval, BinOp.eval, e1, e2, e3]; rfl

theorem dpI_run (hpc : s.pc = b) {tbl w : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54) (h10 : s.getReg .x10 = BitVec.ofNat 64 tbl)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 w) : ∃ t, Steps image s 6 6 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 6) ∧ t.getReg .x14 = BitVec.ofNat 64 (w - 1) ∧
      t.getReg .x15 = BitVec.ofNat 64 (8 * w) ∧ t.getReg .x16 = BitVec.ofNat 64 1 ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl 0 64) ∧
      RegsPreserved leafClob s t ∧ t.getReg .x11 = s.getReg .x11 ∧ t.getReg .x13 = s.getReg .x13 ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (cell tbl 0 64) then 1#64 else s.getMem a := by
  have e : s.getReg .x10 + 512#64 = BitVec.ofNat 64 (cell tbl 0 64) := by rw [h10]; exact ofNat_add tbl 512
  have h := symRun_reloc dpIs dpIi (by have h := CodeAt.sub hc 0 6 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc (by
    simp only [Result.obligs, dpIs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e]
    exact valid8 (by unfold cell; omega) (by unfold cell MEMORY_BYTES; omega))
  refine ⟨_, h, bv_reloc_eq b _ _ rfl, ?_, ?_, rfl, e, SymState.regsPreserved rfl s _, rfl, rfl, fun a => ?_⟩
  · refine (sub_imm _ 1#64 18446744073709551615#64 (by decide)).trans ?_
    change s.getReg .x12 - 1#64 = _
    rw [h12]; exact bv_ofNat_sub hw0 (by omega)
  · simp only [SymState.toState_getReg, dpIs.res, RegFile.get, E.eval, BinOp.eval, h12]
    exact (bv_shl_ofNat_eq w 3 (by decide) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
  · simp only [SymState.toState_getMem, dpIs.res, memEval, Addr.eval, E.eval, e]

theorem dpHead (hpc : s.pc = b + BitVec.ofNat 64 (4 * 6)) {tbl w V k : Nat} (ht : tbl ≤ 0x28000) (hw : w ≤ 54) (hV : V ≤ 445) (hk : k ≤ 10)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 V) (h14 : s.getReg .x14 = BitVec.ofNat 64 (w - 1)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (8 * w))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (k + 1)) (h17 : s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64)) :
    ∃ t n c, n ≤ 13 ∧ c ≤ 16 ∧ Steps image s n c t ∧ t.pc = b + BitVec.ofNat 64 (4 * 19) ∧ t.getReg .x28 = BitVec.ofNat 64 (cell tbl k 64) ∧
      t.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 - w)) ∧ t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧ t.getReg .x7 = BitVec.ofNat 64 0 ∧
      t.getReg .x29 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧ t.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + rowN w V k)) ∧
      RegsPreserved [.x5, .x7, .x10, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hp : (k + 1) * (w - 1) ≤ 11 * 53 := Nat.mul_le_mul (by omega) (by omega)
  -- the larger of the two counts
  have h1 := symRun_reloc dpAs dpAi (CodeAt.sub hc 6 4 (by decide)) s hpc (by simp [Result.obligs, dpAs.res, Oblig.all])
  have p1 : (dpAs.res.st.toState s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 6) - 0x1000#64))).pc =
      if (s.getReg .x16 * s.getReg .x14).ult (s.getReg .x13) = true then b + BitVec.ofNat 64 (4 * 11) else b + BitVec.ofNat 64 (4 * 10) :=
    br_pc (x := 4116#64) (y := 4112#64) rfl (by decide) (by decide)
  have a5 : (dpAs.res.st.toState s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 6) - 0x1000#64))).getReg .x5 = s.getReg .x16 * s.getReg .x14 := rfl
  have a29 : (dpAs.res.st.toState s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 6) - 0x1000#64))).getReg .x29 = s.getReg .x17 + 8192#64 := rfl
  have r1 : RegsPreserved [.x5, .x29, .x30] s _ := SymState.regsPreserved (st := dpAs.res.st) rfl s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
  have m1 := SymState.memEq_of_nil (st := dpAs.res.st) rfl s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
  have hst : dpAs.res.steps = 4 ∧ dpAs.res.cycles = 7 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h1
  generalize dpAs.res.st.toState s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 6) - 0x1000#64)) = t at *
  rw [h16, h14, bv_ofNat_mul] at a5 p1
  rw [h13, ofNat_ult (by omega) (by omega)] at p1
  simp only [decide_eq_true_eq] at p1
  have mid : ∃ u n, n ≤ 1 ∧ Steps image t n n u ∧ u.pc = b + BitVec.ofNat 64 (4 * 11) ∧ u.getReg .x5 = BitVec.ofNat 64 (min ((k + 1) * (w - 1)) V) ∧
      RegsPreserved [.x5] t u ∧ ∀ a, u.getMem a = t.getMem a := by
    by_cases hlt : (k + 1) * (w - 1) < V
    · rw [if_pos hlt] at p1
      exact ⟨t, 0, by omega, Steps.refl t, p1, by rw [a5, min_eq_left hlt.le], RegsPreserved.refl _ _, fun _ => rfl⟩
    · rw [if_neg hlt] at p1
      have h2 := symRun_reloc dpBs dpBi (CodeAt.sub hc 10 1 (by decide)) t p1 (by simp [Result.obligs, dpBs.res, Oblig.all])
      refine ⟨_, 1, le_rfl, h2, bv_reloc_off b _ _ _ (by simp [dpBs.res, E.eval]), ?_, SymState.regsPreserved rfl t _, SymState.memEq_of_nil rfl t _⟩
      change t.getReg .x13 = _
      rw [r1 .x13 (by decide), h13, min_eq_right (by omega)]
  obtain ⟨u, n, hn, s2, p2, b5, r2, m2⟩ := mid
  have u17 : u.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) := by rw [r2 .x17 (by decide), r1 .x17 (by decide), h17]
  have u15 : u.getReg .x15 = BitVec.ofNat 64 (8 * w) := by rw [r2 .x15 (by decide), r1 .x15 (by decide), h15]
  have u29 : u.getReg .x29 = BitVec.ofNat 64 (cell tbl (k + 1) 64) := by
    rw [r2 .x29 (by decide), a29, h17]; exact (ofNat_add _ 8192).trans (congrArg (BitVec.ofNat 64) (by unfold cell; omega))
  have h3 := symRun_reloc dpCs dpCi (CodeAt.sub hc 11 8 (by decide)) u p2 (by simp [Result.obligs, dpCs.res, Oblig.all])
  refine ⟨_, _, _, ?_, ?_, (h1.trans s2).trans h3, bv_reloc_off b _ _ _ (by simp [dpCs.res, E.eval]), u17, ?_, u29, rfl, u29, ?_,
    (r1.trans r2 (c := [.x5, .x7, .x10, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans
      (SymState.regsPreserved (clob := [.x5, .x7, .x10, .x28, .x29, .x30, .x31]) rfl u _) (fun _ h => h) (fun _ h => h),
    fun a => (SymState.memEq_of_nil rfl u _ a).trans ((m2 a).trans (m1 a))⟩
  · change 4 + n + 8 ≤ 13; omega
  · change 7 + n + 8 ≤ 16; omega
  · simp only [SymState.toState_getReg, dpCs.res, RegFile.get, E.eval, BinOp.eval, u17, u15]
    rw [bv_ofNat_sub (by unfold cell; omega) (by unfold cell; omega)]
    exact congrArg (BitVec.ofNat 64) (by unfold cell; omega)
  · simp only [SymState.toState_getReg, dpCs.res, RegFile.get, E.eval, BinOp.eval, u17, b5]
    refine (congrArg (BitVec.ofNat 64 (cell tbl k 64) + ·) (mask2 _ (by omega))).trans ?_
    rw [ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold cell rowN; omega)

theorem dpS_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 29)) : ∃ t, Steps image s 4 4 t ∧
    t.pc = (if (s.getReg .x28 + 16#64).ult (s.getReg .x31) = true then b + BitVec.ofNat 64 (4 * 19) else b + BitVec.ofNat 64 (4 * 33)) ∧
    t.getReg .x10 = s.getReg .x10 + 16#64 ∧ t.getReg .x28 = s.getReg .x28 + 16#64 ∧ t.getReg .x30 = s.getReg .x30 + 16#64 ∧
    RegsPreserved [.x10, .x28, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc dpSs dpSi (CodeAt.sub hc 29 4 (by decide)) s hpc (by simp [Result.obligs, dpSs.res, Oblig.all])
  exact ⟨_, h, br_pc (x := 4056#64) (y := 4112#64) rfl (by decide) (by decide), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem dpK_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 33)) : ∃ t, Steps image s 3 3 t ∧
    t.pc = (if (!(s.getReg .x11).ult (s.getReg .x16 + 1#64)) = true then b + BitVec.ofNat 64 (4 * 6) else b + BitVec.ofNat 64 (4 * 36)) ∧
    t.getReg .x17 = s.getReg .x29 ∧ t.getReg .x16 = s.getReg .x16 + 1#64 ∧ RegsPreserved [.x16, .x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc dpKs dpKi (CodeAt.sub hc 33 3 (by decide)) s hpc (by simp [Result.obligs, dpKs.res, Oblig.all])
  exact ⟨_, h, br_pc (x := 3988#64) (y := 4108#64) rfl (by decide) (by decide), rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
end

end ShrincsGolfCandidate.S2769.Machine.WDp
