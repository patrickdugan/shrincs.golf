import ShrincsGolfCandidate.Match.Machine.HtSignSib
import ShrincsGolfCandidate.Match.Machine.HtSignPath

/-! # layer 3 is opened, words 231 to 242 of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block d0 := symRun {} (hsC 163 3) (hsP 163) 60
shrincs_block d1 := symRun {} (hsC 166 3) (hsP 166) 60
shrincs_block d2 := symRun {} (hsC 169 4) (hsP 169) 60
shrincs_block d3 := symRun {} (hsC 173 1) (hsP 173) 60

theorem d0_run {s : MachineState} (hpc : s.pc = hsP 163) (h6 : s.getReg .x6 = BitVec.ofNat 64 0x4420) : ∃ t, Steps signImage s 3 3 t ∧ t.pc = SG_PC_hs_coefs ∧ t.getReg .x1 = hsP 166 ∧ t.getReg .x14 = ADDR_COEF_B ∧
    t.getReg .x20 = BitVec.ofNat 64 3 ∧ RegsPreserved [.x1, .x14, .x20] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 163 3 d0 (by decide) s hpc (by simp [Result.obligs, d0.res, Oblig.all]), by simp only [Result.toState_pc, d0.res, E.eval], rfl,
    (by show s.getReg .x6 + 18446744073709551328#64 = _; rw [h6]; rfl), rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem d1_run {s : MachineState} (hpc : s.pc = hsP 166) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) 3) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = SG_PC_ht_open3 ∧ t.getReg .x1 = hsP 169 ∧ t.getReg .x10 = s.getReg .x22 ∧ t.getReg .x11 = BitVec.ofNat 64 (slotA (1 + htChainOff 3)) ∧
      RegsPreserved [.x1, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775792 := rfl
  have m3 := mv.chn
  simp only [bv_ofNat_add] at m3
  refine ⟨_, hs_steps 166 3 d1 (by decide) s hpc ?_, by simp only [Result.toState_pc, d1.res, E.eval], rfl, rfl, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [d1.res, h27]; exact accN0 (by omega) (by omega)
  · ev [d1.res, h27, m3]

theorem d2_run {s : MachineState} (hpc : s.pc = hsP 169) : ∃ t, Steps signImage s 4 4 t ∧ t.pc = SG_PC_hs_path ∧ t.getReg .x1 = hsP 173 ∧ t.getReg .x10 = BitVec.ofNat 64 3 ∧
    t.getReg .x11 = s.getReg .x25 ∧ t.getReg .x12 = s.getReg .x23 ∧ RegsPreserved [.x1, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 169 4 d2 (by decide) s hpc (by simp [Result.obligs, d2.res, Oblig.all]), by simp only [Result.toState_pc, d2.res, E.eval], rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem d3_run {s : MachineState} (hpc : s.pc = hsP 173) : ∃ t, Steps signImage s 1 1 t ∧ t.pc = hsP 174 ∧ t.getReg .x10 = -1 ∧ RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 173 1 d3 (by decide) s hpc (by simp [Result.obligs, d3.res, Oblig.all]), by simp only [Result.toState_pc, d3.res, E.eval]; decide, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem digs_lt {l : Nat} {ds : List Nat} (hl : l < 4) (h : WotsOK l ds) (c : Nat) : ds.getD c 0 < htW l := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge c ds.length with hc | hc
  · rw [List.getElem?_eq_getElem hc]; exact h.2.1 _ (List.getElem_mem hc)
  · rw [List.getElem?_eq_none hc]; interval_cases l <;> decide

theorem top_spec : TopSpec := by
  intro s seed t3 gd F pre ds hF hpc hgp h6 henv hr hw hnd
  have hl4 : 3 < 4 := by decide
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  obtain ⟨o1, o2, o3⟩ := off_nums hl4
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn gd.pos hl4
  have e37 : pEnd gd.pos 3 = 37 := (pos_nums gd.pos hl4).2.2.2.2.2.2.2.2.1 rfl
  have hlfN := (pos_nums gd.pos hl4).1
  have hsb := (sib_ok 3 hl4 _ hlfN).1
  have ht0 : htTree 3 gd.pos.nat = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (posNat_lt gd.pos) (by decide))
  have eF : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨t1, s1, p1, v1, v14, v20, r1, m1⟩ := d0_run hpc h6
  have E1 := henv.same m1
  have M1 : MemEqOutside [] s t1 := fun a _ => m1 a
  have lr1 : LR t1 F 3 3 (topH 3) gd.pos := ⟨(r1 _ (by decide)).trans hr.x2, v20, (r1 _ (by decide)).trans hr.x21, (r1 _ (by decide)).trans hr.x22, (r1 _ (by decide)).trans hr.x23,
    (r1 _ (by decide)).trans hr.x25, (r1 _ (by decide)).trans hr.x27⟩
  have hco := coef_run (i := 166) (by decide) hF hl4 (cbuf (Or.inr rfl)) lr1 E1 p1 ((r1 .x3 (by decide)).trans hgp) v1 v14
  rw [ht0] at hco
  rw [signTopM]
  refine srun s1 (m := 82000) (sbind (m₂ := 42000) hco ?_ (by decide)) (by decide)
  rintro t2 co c2 ⟨p2, r2, m2, hco2, k2⟩
  rw [show ADDR_COEF_B.toNat = 0x4300 from rfl, coR] at m2
  have E2 := E1.frame m2 (by rng; unfold Free; simp only; omega)
  have lr2 := lr1.keep (r2.mono (by decide))
  obtain ⟨t4, s4, p4, v1', v10, v11, r4, m4⟩ := d1_run p2 lr2.x27 (E2.mt hl4)
  have M4 : MemEqOutside [] t2 t4 := fun a _ => m4 a
  have lr4 := lr2.keep (r4.mono (by decide))
  have x2 : (t4.getReg .x2).toNat = F := by rw [lr4.x2, eF]
  have hop := open_run t4 p4 ((r4 .x3 (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp))) (gd.pos.leafAt 3) co ds hlfN (coefB_frame M4 hco2 (by simp)) hw.got.lt
    (wdigs_frame M4 (wdigs_frame m2 (wdigs_frame M1 hw.got.wd (by decide) (by simp)) (by decide) (by rng; omega)) (by decide) (by simp))
    (by unfold StackOK MEMORY_BYTES; rw [x2]; omega) (v10.trans lr2.x22) v11
  refine srun s4 (m := 41300) (sbind (m₂ := 140) hop ?_ (by decide)) (by decide)
  rintro t5 ⟨_, ch⟩ c5 ⟨⟨p5, r5, m5⟩, hch, k5⟩
  rw [v1', ret_hsP (by decide)] at p5
  simp only [stk, x2] at m5
  have E5 := (E2.same m4).frame m5 (by rng; unfold Free; simp only; omega)
  have lr5 := lr4.keep (r5.mono (by decide))
  obtain ⟨t6, s6, p6, v1'', w10, w11, w12, r6, m6⟩ := d2_run p5
  have lr6 := lr5.keep (r6.mono (by decide))
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (slotA (1 + htChainOff 3), slotA 133), (0x4000, 0x40a0), (0x4300, 0x4428), (F - 304, F)] s t6 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m6, m5 a (by rng; omega), m4, m2 a (by rng; omega), m1]
  obtain ⟨t7, k, hk, s7, p7, P⟩ := path_run (H := 0x50000) (gp := gd.pos) hF hl4 (by decide) (by decide) (by decide) p6 lr6.x2 w10 (w11.trans lr5.x25) (w12.trans lr5.x23)
    (hw.pt.frame M5 (by omega) (by rng; omega)) (E5.same m6).top.pair
  rw [v1'', ret_hsP (by decide)] at p7
  obtain ⟨t8, s8, p8, z10, r8, m8⟩ := d3_run p7
  have m7 := P.mem
  rw [e37] at m7
  have M7 : MemEqOutside [(0x1a20 + 8 * 3, 0x1a20 + 8 * 3 + 8), (mnodeA (laySlot gd.pos 3), mnodeA 37), (F + 160, F + 168)] t6 t8 := fun a ha => (m8 a).trans (m7 a ha)
  have M8 : MemEqOutside [] t7 t8 := fun a _ => m8 a
  have M : MemEqOutside (topR gd.pos F) s t8 := fun a ha => by
    unfold topR at ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [M7 a (by rng; omega), M5 a (by rng; omega)]
  have M' := M
  unfold topR at M'
  have R : RegsPreserved allClob s t8 := (((((r1.trans r2 (c := allClob) (by decide) (by decide)).trans r4 (c := allClob) (fun _ h => h) (by decide)).trans r5 (c := allClob) (fun _ h => h) (by decide)).trans r6
    (c := allClob) (fun _ h => h) (by decide)).trans P.regs (c := allClob) (fun _ h => h) (by decide)).trans r8 (fun _ h => h) (by decide)
  refine sdone ((s6.trans s7).trans s8) ⟨p8, z10, ⟨?_, ?_, ?_, fun c hc => ?_, fun j hj => ?_⟩, R, M,
    cost_mono (cost_add (cost_st _ _) (cost_add k2 (cost_add (cost_st _ _) (cost_add k5 (cost_st _ _))))) (by omega) (by omega)⟩ (by omega)
  · rw [← hw.got.ctr, ctr_addr]; exact fr M' (by decide) (by rng; omega)
  · rw [NonceAt, non_addr, m8, P.non, authPath]
  · rw [← hnd]; exact w2_frame hl4 M' hw.rem (by rng; omega)
  · have e : slotA (1 + htChainOff 3 + c) = slotA (1 + htChainOff 3) + 32 * c := by unfold slotA; ring
    exact node_frame M7 (node_frame (rs := []) (fun a _ => m6 a) (hch c hc) (by omega) (by simp)) (by omega) (by rng; omega)
  · have hj' : j < nP gd.pos 3 := hj
    have e : mnodeA (laySlot gd.pos 3 + j) + 32 ≤ mnodeA (pEnd gd.pos 3) := by unfold mnodeA pEnd; omega
    have := node_frame M8 (P.path j hj) (by omega) (by simp)
    rw [authPath]; exact this

end ShrincsGolfCandidate.S2769.Machine.HtS
