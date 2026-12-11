import ShrincsGolfCandidate.Match.Machine.HtSignBase
import ShrincsGolfCandidate.Match.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldRun
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeLeaf

/-! # `ht_open3` -/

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

/-- Field routines in the sign image. -/
theorem fieldSG : FieldAt signImage SG_PC_mulmod :=
  ⟨⟨rfl, rfl⟩, codeAt_SG_mulmod, codeAt_SG_coefs, codeAt_SG_poly_at⟩

abbrev hoP (i : Nat) : Word := SG_PC_ht_open3 + BitVec.ofNat 64 (4 * i)
abbrev hoC (i n : Nat) : List (BitVec 32) := (CODE_ht_open3.drop i).take n

theorem ho_steps (i n : Nat) {r : Result} (h : symRun {} (hoC i n) (hoP i) 60 = some r) (hin : i + n ≤ CODE_ht_open3.length) (s : MachineState)
    (hpc : s.pc = hoP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_open3 i n hin) s hpc ho

/-! ### Frames -/

theorem ofN {a k : Nat} (h : a + k < 2 ^ 64) : (BitVec.ofNat 64 a + BitVec.ofNat 64 k).toNat = a + k := by
  rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt h]
theorem accN {a k : Nat} (h8 : a % 8 = 0) (hk : k % 8 = 0) (hhi : a + k + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 a + BitVec.ofNat 64 k) 8 = true :=
  acc8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8) hk (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hhi)
theorem accN0 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 a) 8 = true := by
  simpa using accN (k := 0) h8 rfl hhi

theorem node_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {nd : Node} (hm : MemEqOutside rs s t) (h : NodeAt s (BitVec.ofNat 64 a) nd)
    (ha : a + 24 < 2 ^ 64) (hr : ∀ rng ∈ rs, rng.2 ≤ a ∨ a + 24 ≤ rng.1) : NodeAt t (BitVec.ofNat 64 a) nd := by
  refine NodeAt.of_memEqOutside hm h (fun r h => ?_) (fun r h => ?_) (fun r h => ?_) <;> have := hr r h
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofN (by omega)]; omega
  · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, ofN (by omega)]; omega

theorem wdigs_frame {rs : List (Nat × Nat)} {s t : MachineState} {ds : List Nat} {n : Nat} (hm : MemEqOutside rs s t) (h : WDigs s ds n) (hn : n ≤ 22)
    (hr : ∀ rng ∈ rs, rng.2 ≤ 0x1260 ∨ 0x1310 ≤ rng.1) : WDigs t ds n := fun c hc => (hm _ fun r hrm => by
  have := hr r hrm; rw [ofN (a := 0x1260) (by omega)]; omega).trans (h c hc)

theorem coefB_frame {rs : List (Nat × Nat)} {s t : MachineState} {cs : List Nat} (hm : MemEqOutside rs s t) (h : CoefAt s ADDR_COEF_B cs)
    (hr : ∀ rng ∈ rs, rng.2 ≤ 0x4300 ∨ 0x4428 ≤ rng.1) : CoefAt t ADDR_COEF_B cs := by
  have := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, (hm _ fun r hrm => ?_).trans h.last⟩
  · have e : ADDR_COEF_B + BitVec.ofNat 64 (32 * i) = BitVec.ofNat 64 (0x4300 + 32 * i) := (BitVec.ofNat_add ..).symm
    rw [e]; exact node_frame hm (e ▸ h.mem i hi) (by omega) fun r hrm => by have := hr r hrm; omega
  · have := hr r hrm
    rw [show (288#64 : Word) = BitVec.ofNat 64 288 from rfl, ofN (a := 0x4300) (by omega)]; omega

/-! ### Blocks -/

theorem ret_hsP {i : Nat} (hi : i < 1000) : hsP i &&& ~~~1#64 = hsP i := by
  apply bv_and_not_one_of_even; rw [hsP, BitVec.toNat_add, bv_ofNat_toNat_of_lt (n := 4 * hsIdx i) (by unfold hsIdx; split_ifs <;> omega)]; simp only [SG_PC_ht_sign, BitVec.toNat_ofNat]; unfold hsIdx; split_ifs <;> omega

shrincs_block o1 := symRun {} (hoC 0 9) (hoP 0) 60

/-- `ht_open3`: the opening of layer 3 is `ht_leaf`, which saves the opened values in the slots. -/
theorem open_run (s : MachineState) (hpc : s.pc = SG_PC_ht_open3) (hgp : s.getReg .x3 = 0x1000#64) (lf : Nat) (cs ds : List Nat) (hlf : lf < htN 3) (hcs : CoefAt s ADDR_COEF_B cs)
    (hds : ∀ c, ds.getD c 0 < htW 3) (hw : WDigs s ds (htL 3)) (hsp : StackOK s 160) (ha0 : s.getReg .x10 = BitVec.ofNat 64 lf)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (slotA (1 + htChainOff 3))) :
    SimRun signImage s (htLeafM 3 0 lf cs ds) 41109 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (slotA (1 + htChainOff 3), slotA 133), stk s 160] ∧
      (∀ c < htL 3, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 3 + c))) (r.2.getD c 0)) ∧ Cost c 48509 926) := by
  obtain ⟨t, s1, p1, v10, v11, v12, v13, v14, v15, v16, r1, m1⟩ : ∃ t, Steps signImage s 9 9 t ∧ t.pc = SG_PC_ht_leaf ∧ t.getReg .x10 = 3#64 ∧ t.getReg .x11 = 0#64 ∧
      t.getReg .x12 = s.getReg .x10 ∧ t.getReg .x13 = s.getReg .x11 ∧ t.getReg .x14 = 22#64 ∧ t.getReg .x15 = 42#64 ∧ t.getReg .x16 = ADDR_COEF_B ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
    refine ⟨_, ho_steps 0 9 o1 (by decide) s (hpc.trans (by decide)) (by simp [Result.obligs, o1.res, Oblig.all]), by simp only [Result.toState_pc, o1.res, E.eval],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
    all_goals first | rfl | (simp [Result.toState, o1.res, E.eval, BinOp.eval]; done)
  have x2 : t.getReg .x2 = s.getReg .x2 := r1 _ (by decide)
  have x1 : t.getReg .x1 = s.getReg .x1 := r1 _ (by decide)
  have M1 : MemEqOutside [] s t := fun a _ => m1 a
  have hsv : slotA (1 + htChainOff 3) ≠ 0 := by decide
  refine srun s1 ((htLeaf_spec treeAt_SG t p1 3 0 lf cs ds ADDR_COEF_B (slotA (1 + htChainOff 3)) (by decide) hlf (cbuf (Or.inr rfl)) (coefB_frame M1 hcs (by simp)) hds
    (Or.inr ⟨rfl, wdigs_frame M1 hw (by decide) (by simp)⟩) (by unfold StackOK at hsp ⊢; rw [x2]; exact hsp) ((r1 .x3 (by decide)).trans hgp) v10 v11 (v12.trans ha0) (v13.trans ha1) v14 v15 v16).conseq le_rfl ?_) (by decide)
  rintro u r c ⟨⟨pu, ru, mu⟩, _, _, hn, hc⟩ _
  rw [if_neg hsv, show slotA (1 + htChainOff 3) + 32 * htL 3 = slotA 133 by decide] at mu
  refine ⟨⟨by rw [pu, x1], r1.trans ru (by decide) (fun _ h => h), fun a ha => ?_⟩, fun c hc => ?_, cost_mono (cost_pre hc) (by decide) (by decide)⟩
  · rw [mu a (by simpa only [stk, x2] using ha), m1]
  · have := hn hsv c hc
    rwa [show slotA (1 + htChainOff 3) + 32 * c = slotA (1 + htChainOff 3 + c) by simp only [slotA]; omega] at this

end ShrincsGolfCandidate.S2769.Machine.HtS
