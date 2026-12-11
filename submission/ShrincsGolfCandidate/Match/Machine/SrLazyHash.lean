import ShrincsGolfCandidate.Match.Machine.SrShared
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase

/-! # Tree search, part 3: `ms_hjoin` and `ms_htip` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.Img (CallAt)
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)

set_option maxRecDepth 8000

shrincs_block hS := symRun {} ((CODE_ms_hjoin.drop 0).take 1) 0x1000#64 1
shrincs_block hJ := symRun {} ((CODE_ms_hjoin.drop 1).take 10) 0x1000#64 10
shrincs_block hR := symRun {} ((CODE_ms_hjoin.drop 13).take 1) 0x1000#64 1
shrincs_block hT' := symRun {} ((CODE_ms_htip.drop 1).take 13) 0x1000#64 13
shrincs_block hU := symRun {} ((CODE_ms_htip.drop 14).take 3) 0x1000#64 3
shrincs_block hV := symRun {} ((CODE_ms_htip.drop 17).take 3) 0x1000#64 3

variable {image : Image} {b : Word} {T : Tab}

theorem adad (b : Word) (i j : Nat) : b + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * j) = ad b (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]

/-- A call at instruction `j` of a routine at `ad b i`. -/
theorem callAt {code : List (BitVec 32)} {i : Nat} (hc : CodeAt image (ad b i) code) (j k : Nat) (w : BitVec 32) (off : BitVec 21) (hw : (code.drop j).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off))) (ho : BitVec.ofNat 64 (4 * (i + j)) + signExtend21 off = BitVec.ofNat 64 (4 * k))
    (hl : j + 1 ≤ code.length) : CallAt image (ad b (i + j)) (ad b k) := by
  refine ⟨w, off, ?_, hd, by rw [BitVec.add_assoc, ho]⟩
  have := CodeAt.sub hc j 1 hl
  rwa [hw, adad] at this

theorem ofN {x k : Nat} : BitVec.ofNat 64 x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x + k) := (BitVec.ofNat_add _ _).symm

/-- Registers that the hash routines change. -/
def hCl : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

/-- The common tail: call `hash_merge_m`, call `hout_nodem`, return to the saved address. `p`: instruction of the first call. -/
theorem call_step_safe {image : Image} {p tgt : Word} (hc : CallAt image p tgt) (s : MachineState) (hpc : s.pc = p) :
    ∃ t, SafeSteps image s 1 1 t ∧ t.pc = tgt ∧ t.getReg .x1 &&& ~~~1#64 = p + 4#64 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w, off, hw, hd, ht⟩ := hc
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hw 0 w rfl s (hpc.trans (BitVec.add_zero p).symm), hd]
  refine ⟨_, SafeSteps.of_jal_ra hf, by change s.pc + signExtend21 off = tgt; rw [hpc]; exact ht,
    by rw [jal_getReg_x1, hpc]; exact bv_ret_align hw 1, fun r hr => jal_getReg_ne s _ _ (by simpa using hr), jal_getMem s _ _⟩

theorem tail_spec (hb : SrAt image b) (hT : TabOK T) {p : Nat} (c1 : CallAt image (ad b p) (ad b 584)) (c2 : CallAt image (ad b (p + 1)) (ad b 602))
    (hc : CodeAt image (ad b (p + 2)) ((CODE_ms_hjoin.drop 13).take 2)) (s : MachineState) (hpc : s.pc = ad b p) {ra : Word} (hsp : s.getReg .x2 = BitVec.ofNat 64 T.F)
    (hgp : s.getReg .x3 = 0x1000#64)
    (hra : s.getMem (BitVec.ofNat 64 (T.F + 120)) = ra) {q : Node → Node → Query} {x y : Node} (hq : IsAsk q (s.getReg .x10) (s.getReg .x11))
    (hx : s.getReg .x12 = nodeLo0 x ∧ s.getReg .x13 = nodeLo1 x ∧ s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit x))
    (hy : s.getReg .x15 = nodeLo0 y ∧ s.getReg .x16 = nodeLo1 y ∧ s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit y)) :
    Amt image s (hQuery (q x y)) 38 fun t a _ m => m = 1 ∧ t.pc = ra &&& ~~~1#64 ∧ t.getReg .x1 = ra ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved (.x1 :: hCl) s t ∧ MemEqOutside [(0x1000, 0x1060)] s t := by
  obtain ⟨kind, layer, w, i1, i2, st, h1, h2, h3⟩ := hq
  rw [h3]
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t1, a1, p1, r1, k1, m1⟩ := call_step_safe c1 s hpc
  have g : ∀ r, r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr => k1 r (by simpa using hr)
  have H := hashMergeN_spec_safe hb.merge t1 p1 ((g _ (by decide)).trans hgp) kind layer w i1 i2 st x y ((g _ (by decide)).trans h1) ((g _ (by decide)).trans h2) ((g _ (by decide)).trans hx.1)
    ((g _ (by decide)).trans hx.2.1) ((g _ (by decide)).trans hx.2.2) ((g _ (by decide)).trans hy.1) ((g _ (by decide)).trans hy.2.1) ((g _ (by decide)).trans hy.2.2)
  refine (SafeSimRun.then_steps_var (M := 19) (SafeSimRun.steps_then a1 H) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t2 a c ⟨c', ⟨p2, w0, w8, w16, _, k2, m2, rfl⟩, _, rfl⟩ _
  obtain ⟨t3, a3, p3, r3, k3, m3⟩ := call_step_safe c2 t2 (by rw [p2, r1]; exact adad b p 1)
  obtain ⟨t4, kh, ch, hkh, hch, a4, p4, v0, v1, v2, k4, m4⟩ := houtNodeM_any_spec hb.hout t3 p3 ((k3 .x3 (by decide)).trans ((k2 .x3 (by decide)).trans ((g _ (by decide)).trans hgp))) a ((m3 _).trans w0) ((m3 _).trans w8) ((m3 _).trans w16)
  have K4 : RegsPreserved (.x1 :: hCl) s t4 :=
    ((k1.trans k2 (by decide) (by decide) : RegsPreserved (.x1 :: hCl) s t2).trans k3 (fun _ h => h) (by decide)).trans k4 (fun _ h => h) (by decide)
  have M4 : MemEqOutside [(0x1000, 0x1060)] s t4 := fun z hz => by rw [m4, m3, m2 z hz, m1]
  have sp4 : t4.getReg .x2 = BitVec.ofNat 64 T.F := (K4 _ (by decide)).trans hsp
  have sv : t4.getMem (BitVec.ofNat 64 (T.F + 120)) = ra := by
    rw [M4 _ (by intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at Fhi; omega)]; dsimp only; omega), hra]
  have e120 : BitVec.ofNat 64 T.F + 120#64 = BitVec.ofNat 64 (T.F + 120) := ofN
  have hc1 : CodeAt image (ad b (p + 2)) ((CODE_ms_hjoin.drop 13).take 1) := by
    have := CodeAt.sub hc 0 1 (by decide)
    rwa [Nat.mul_zero, BitVec.add_zero, List.drop_zero, List.take_take] at this
  have a5 := symRun_safe_reloc hR rfl hc1 t4 (by rw [p4, r3]; exact adad b (p + 1) 1) (by
    simp only [Result.obligsSafe, hR.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp4, e120]
    exact safeAccessValid_of_align8 (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)))
  generalize hz : hR.res.pc.eval t4 + (ad b (p + 2) - 0x1000#64) = z at a5
  have p5 : z = ad b (p + 2) + 4#64 := hz.symm.trans (by
    have := bv_reloc_off (ad b (p + 2)) 0#64 0x1004#64 4#64 rfl
    rwa [BitVec.add_zero] at this)
  have x1 : (hR.res.st.toState t4 z).getReg .x1 = ra := by
    simp only [SymState.toState_getReg, hR.res, RegFile.get, E.eval, BinOp.eval, sp4, e120, sv]
  have a6 := SafeSteps.of_ret hc 1 rfl (hR.res.st.toState t4 z) p5
  refine ⟨_, _, _, ?_, ((a3.trans a4).trans a5).trans a6, 38, le_rfl, ?_, ?_, rfl, ?_, x1, v0, v1, ?_, ?_, ?_⟩
  · simp only [hR.res]; omega
  · simp only [ExecCost.add, hR.res]; omega
  · simp only [ExecCost.add, hR.res]; omega
  · rw [x1]; rfl
  · exact v2.trans (by rw [merkle_hiBit_zero (inMerkle_merkleNodeOf a)])
  · exact (K4.trans (SymState.regsPreserved (st := hR.res.st) (clob := [.x1]) rfl t4 z) (fun _ h => h) (by decide) : RegsPreserved (.x1 :: hCl) s _)
  · exact fun y hy => (SymState.memEq_of_nil (st := hR.res.st) rfl t4 z y).trans (M4 y hy)

/-- `sd ra,120(sp)`, the first instruction of both routines. -/
theorem save_spec (hT : TabOK T) {p : Nat} (hc : CodeAt image (ad b p) ((CODE_ms_hjoin.drop 0).take 1)) (s : MachineState) (hpc : s.pc = ad b p)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 T.F) :
    ∃ t, SafeSteps image s 1 1 t ∧ t.pc = ad b (p + 1) ∧ (∀ r, t.getReg r = s.getReg r) ∧ t.getMem (BitVec.ofNat 64 (T.F + 120)) = s.getReg .x1 ∧
      MemEqOutside [(T.F + 120, T.F + 128)] s t := by
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  have e120 : BitVec.ofNat 64 T.F + 120#64 = BitVec.ofNat 64 (T.F + 120) := ofN
  have a := symRun_safe_reloc hS rfl hc s hpc (by
    simp only [Result.obligsSafe, hS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hsp, e120]
    exact safeAccessValid_of_align8 (by omega) (by omega) (Or.inr (by unfold VM_HI; omega)))
  refine ⟨_, a, ?_, fun r => SymState.regsPreserved (st := hS.res.st) (clob := []) rfl s _ r (by simp), ?_, fun z hz => ?_⟩
  · rw [SymState.toState_pc, ← adad]
    have := bv_reloc_off (ad b p) 0#64 0x1004#64 4#64 rfl
    rwa [BitVec.add_zero] at this
  · simp only [SymState.toState_getMem, hS.res, memEval, Addr.eval, E.eval, hsp, e120, if_true]
  · simp only [SymState.toState_getMem, hS.res, memEval, Addr.eval, E.eval, hsp, e120]
    rw [if_neg]
    rintro rfl
    have := hz _ List.mem_cons_self
    rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at Fhi; omega)] at this
    dsimp only at this; omega

/-- **`ms_hjoin`** (`askP`): a0, a1 = addresses of the two values. -/
theorem hjoin_spec (hb : SrAt image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 359) (hE : Env T s) {i : Nat} (hi : T.Nd i) (hd : i.log2 < 10) (hat : AtN T s i)
    {q : Node → Node → Query} (hq : IsAsk q (T.hdJ i) T.x2) {x y : Node} {pa pb : Nat} (h10 : s.getReg .x10 = BitVec.ofNat 64 pa) (h11 : s.getReg .x11 = BitVec.ofNat 64 pb)
    (ha : pa % 8 = 0 ∧ 0x1060 ≤ pa ∧ pa + 16 ≤ 0xe00000) (hb' : pb % 8 = 0 ∧ 0x1060 ≤ pb ∧ pb + 16 ≤ 0xe00000) (hx : Val s pa x) (hy : Val s pb y) :
    Amt image s (hQuery (q x y)) 50 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t := by
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t8, thi, tsafe⟩ := hT.tb
  have Fhi' := Fhi
  unfold MEMORY_BYTES at Fhi'
  obtain ⟨t1, a1, p1, k1, v1, m1⟩ := save_spec hT (by simpa using CodeAt.sub hb.hjoin 0 1 (by decide)) s hpc hE.sp
  have far : ∀ z, z + 8 ≤ T.F + 120 → t1.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z) := fun z hz => m1 _ (by
    intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega)]; dsimp only; omega)
  have tabw : t1.getMem (BitVec.ofNat 64 (T.row i + 48)) = T.w i.log2 6 := by
    rw [m1 _ (by
      intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by unfold Tab.row; unfold MEMORY_BYTES at thi; omega)]; dsimp only
      have := (hT.tbo (T.row i + 48) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
      unfold Scr at this; omega)]
    exact hE.tab _ hd 6 (by decide)
  have e1 : ∀ z k, BitVec.ofNat 64 z + BitVec.ofNat 64 k = BitVec.ofNat 64 (z + k) := fun _ _ => ofN
  have x10 := (k1 .x10).trans h10
  have x11 := (k1 .x11).trans h11
  have x9 := (k1 .x9).trans hat.2
  have x8 := (k1 .x8).trans hat.1
  have x18 := (k1 .x18).trans hE.s2
  have a2 := symRun_safe_reloc hJ rfl (CodeAt.sub hb.hjoin 1 10 (by decide)) t1 (by rw [p1, adad]) (by
    simp only [Result.obligsSafe, hJ.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, x10, x11, x9, e1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine safeAccessValid_of_align8 ?_ ?_ ?_ <;> (try unfold Tab.row) <;> (try unfold VM_LO VM_HI) <;> (try rcases tsafe with tsafe | tsafe) <;> first | omega | (left; omega) | (right; omega))
  generalize hz : hJ.res.pc.eval t1 + _ = z at a2
  have p2 : z = ad b 370 := hz.symm.trans ((bv_reloc_off (ad b 359) _ 0x1028#64 44#64 rfl).trans (adad b 359 11))
  have k2 : RegsPreserved hCl t1 (hJ.res.st.toState t1 z) := SymState.regsPreserved (st := hJ.res.st) rfl t1 z
  have m2 := SymState.memEq_of_nil (st := hJ.res.st) rfl t1 z
  have H := tail_spec hb hT (p := 370) (callAt hb.hjoin 11 584 0x358000ef#32 _ rfl rfl (by decide) (by decide)) (callAt hb.hjoin 12 602 0x39c000ef#32 _ rfl rfl (by decide) (by decide))
    (by have := CodeAt.sub hb.hjoin 13 2 (by decide); rwa [adad] at this) (hJ.res.st.toState t1 z) p2 ((k2 _ (by decide)).trans ((k1 _).trans hE.sp)) ((k2 _ (by decide)).trans ((k1 _).trans hE.gp)) ((m2 _).trans v1)
    (q := q) (x := x) (y := y) (by
      simp only [SymState.toState_getReg, hJ.res, RegFile.get, E.eval, BinOp.eval, x8, x9, x18, e1, tabw, BitVec.add_zero]
      exact hq) (by
      simp only [SymState.toState_getReg, hJ.res, RegFile.get, E.eval, BinOp.eval, x10, e1, far pa (by omega), far (pa + 8) (by omega), hx.1, hx.2.1, hx.2.2, true_and]) (by
      simp only [SymState.toState_getReg, hJ.res, RegFile.get, E.eval, BinOp.eval, x11, e1, far pb (by omega), far (pb + 8) (by omega), hy.1, hy.2.1, hy.2.2, true_and])
  refine (Amt.steps (k1 := 11) (a1.trans a2) (by decide) (by decide) (H.mono (K' := 39) (by omega) ?_))
  rintro t a k m _ ⟨hm, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨hm, h1, h3, h4, h5, fun r hr => ?_, fun w hw => ?_⟩
  · by_cases hr1 : r = .x1
    · rw [hr1]; exact h2
    · rw [h6 r (by simp [hr1, hr]), k2 r hr, k1]
  · rw [h7 w (fun r hr => hw r (by simp_all)), m2, m1 w (fun r hr => hw r (by simp_all))]

/-- **`ms_htip`** (`tipP`): nonce `n` in s9. -/
theorem htip_spec (hb : SrAt image b) (hT : TabOK T) (s : MachineState) (hpc : s.pc = ad b 374) (hE : Env T s) {i n : Nat} (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0)
    (hd : i.log2 < 10) (hat : AtN T s i) (h25 : s.getReg .x25 = BitVec.ofNat 64 n) {q : Node → Node → Query} (hq : IsAsk q (T.hdT i n) (T.w1T i)) :
    Amt image s (hQuery (q (T.inp i).1 (T.inp i).2)) 56 fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved hCl s t ∧ MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t := by
  obtain ⟨F8, Flo, Fhi⟩ := hT.F
  obtain ⟨t8, thi, tsafe⟩ := hT.tb
  obtain ⟨p8, phi⟩ := hT.hp
  have Fhi' := Fhi
  unfold MEMORY_BYTES at Fhi'
  obtain ⟨t1, a1, p1, k1, v1, m1⟩ := save_spec hT (by
    have := CodeAt.sub hb.htip 0 1 (by decide)
    rwa [Nat.mul_zero, BitVec.add_zero, show (CODE_ms_htip.drop 0).take 1 = (CODE_ms_hjoin.drop 0).take 1 from rfl] at this) s hpc hE.sp
  have far : ∀ z, z + 8 ≤ T.F + 120 → t1.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z) := fun z hz => m1 _ (by
    intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega)]; dsimp only; omega)
  have tabw : t1.getMem (BitVec.ofNat 64 (T.row i + 48)) = T.w i.log2 6 := by
    rw [m1 _ (by
      intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by unfold Tab.row; unfold MEMORY_BYTES at thi; omega)]; dsimp only
      have := (hT.tbo (T.row i + 48) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
      unfold Scr at this; omega)]
    exact hE.tab _ hd 6 (by decide)
  have e1 : ∀ z k, BitVec.ofNat 64 z + BitVec.ofNat 64 k = BitVec.ofNat 64 (z + k) := fun _ _ => ofN
  have e6 : BitVec.ofNat 64 i <<< (6 : Nat) = BitVec.ofNat 64 (64 * i) := by rw [bv_shl_ofNat_eq i 6 (by decide) (by have := hT.tip0; omega)]; congr 1; omega
  have x9 := (k1 .x9).trans hat.2
  have x8 := (k1 .x8).trans hat.1
  have x18 := (k1 .x18).trans hE.s2
  have x19 := (k1 .x19).trans hE.s3
  have x20 := (k1 .x20).trans hE.s4
  have x23 := (k1 .x23).trans hE.s7
  have x25 := (k1 .x25).trans h25
  obtain ⟨⟨l0, l1, l2⟩, r0, r1, r2⟩ := hE.inp i hi hi2
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofN, ← far _ (by omega)] at l1 r1
  rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, ofN, ← far _ (by omega)] at l2 r2
  rw [← far _ (by omega)] at l0 r0
  simp only [Nat.add_assoc, Nat.reduceAdd] at l0 l1 l2 r0 r1 r2
  have a2 := symRun_safe_reloc hT' rfl (CodeAt.sub hb.htip 1 13 (by decide)) t1 (by rw [p1, adad]) (by
    simp only [Result.obligsSafe, hT'.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, x8, x9, x19, e1]
    have e6' : BitVec.ofNat 64 i <<< ((6#64 : Word).toNat % 64) = BitVec.ofNat 64 (64 * i) := e6
    simp only [e6', e1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine safeAccessValid_of_align8 ?_ ?_ ?_ <;> (try unfold Tab.row) <;> (try unfold VM_LO VM_HI) <;> (try rcases tsafe with tsafe | tsafe) <;> first | omega | (left; omega) | (right; omega))
  generalize hz : hT'.res.pc.eval t1 + _ = z at a2
  have k2 : RegsPreserved hCl t1 (hT'.res.st.toState t1 z) := SymState.regsPreserved (st := hT'.res.st) rfl t1 z
  have m2 := SymState.memEq_of_nil (st := hT'.res.st) rfl t1 z
  have V : (hT'.res.st.toState t1 z).getReg .x10 = T.w i.log2 6 + BitVec.ofNat 64 n <<< 33 ∧ (hT'.res.st.toState t1 z).getReg .x11 = T.x2 := by
    simp only [SymState.toState_getReg, hT'.res, RegFile.get, E.eval, BinOp.eval, x9, x18, x25, e1, tabw]
    exact ⟨rfl, trivial⟩
  have X : (hT'.res.st.toState t1 z).getReg .x12 = nodeLo0 (T.inp i).1 ∧ (hT'.res.st.toState t1 z).getReg .x13 = nodeLo1 (T.inp i).1 ∧
      (hT'.res.st.toState t1 z).getReg .x14 = BitVec.ofNat 64 (nodeHiBit (T.inp i).1) := by
    simp only [SymState.toState_getReg, hT'.res, RegFile.get, E.eval, BinOp.eval, x8, x19]
    change t1.getMem (_ + BitVec.ofNat 64 i <<< 6) = _ ∧ t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _ ∧ t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _
    rw [e6]; simp only [e1, Nat.add_assoc]; exact ⟨l0, l1, l2⟩
  have Y : (hT'.res.st.toState t1 z).getReg .x15 = nodeLo0 (T.inp i).2 ∧ (hT'.res.st.toState t1 z).getReg .x16 = nodeLo1 (T.inp i).2 ∧
      (hT'.res.st.toState t1 z).getReg .x17 = BitVec.ofNat 64 (nodeHiBit (T.inp i).2) := by
    simp only [SymState.toState_getReg, hT'.res, RegFile.get, E.eval, BinOp.eval, x8, x19]
    change t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _ ∧ t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _ ∧ t1.getMem (_ + BitVec.ofNat 64 i <<< 6 + _) = _
    rw [e6]; simp only [e1, Nat.add_assoc]; exact ⟨r0, r1, r2⟩
  have P2 : z = ad b (if T.few then 391 else 388) := by
    rw [← hz]
    dsimp only [hT'.res, E.eval]
    simp only [x23]
    cases T.few
    · exact (bv_reloc_off (ad b 374) _ 0x1034#64 56#64 rfl).trans (adad b 374 14)
    · exact (bv_reloc_off (ad b 374) _ 0x1040#64 68#64 rfl).trans (adad b 374 17)
  have pc2 : (hT'.res.st.toState t1 z).pc = z := rfl
  have a2' : SafeSteps image t1 13 13 (hT'.res.st.toState t1 z) := a2
  clear a2 hz
  generalize hT'.res.st.toState t1 z = t2 at *
  -- the two ways to the header
  obtain ⟨t3, a3, p3, k3, m3, h10, h11⟩ : ∃ t3, SafeSteps image t2 3 3 t3 ∧ t3.pc = ad b 394 ∧ RegsPreserved [.x6, .x10, .x11] t2 t3 ∧ (∀ a, t3.getMem a = t2.getMem a) ∧
      t3.getReg .x10 = T.hdT i n ∧ t3.getReg .x11 = T.w1T i := by
    have y8 : t2.getReg .x8 = BitVec.ofNat 64 i := (k2 _ (by decide)).trans x8
    have y20 : t2.getReg .x20 = BitVec.ofNat 64 T.tip0 := (k2 _ (by decide)).trans x20
    unfold Tab.hdT Tab.w1T
    cases hf : T.few
    · rw [hf] at P2
      refine ⟨_, symRun_safe_reloc hU rfl (CodeAt.sub hb.htip 14 3 (by decide)) t2 (by rw [pc2, P2, adad]; rfl) trivial, ?_, SymState.regsPreserved (st := hU.res.st) rfl t2 _,
        SymState.memEq_of_nil (st := hU.res.st) rfl t2 _, ?_, ?_⟩
      · exact (bv_reloc_off (ad b 374) _ 0x1018#64 80#64 rfl).trans (adad b 374 20)
      · simp only [SymState.toState_getReg, hU.res, RegFile.get, E.eval, BinOp.eval, y8, V.1]; rfl
      · exact V.2
    · rw [hf] at P2
      refine ⟨_, symRun_safe_reloc hV rfl (CodeAt.sub hb.htip 17 3 (by decide)) t2 (by rw [pc2, P2, adad]; rfl) trivial, ?_, SymState.regsPreserved (st := hV.res.st) rfl t2 _,
        SymState.memEq_of_nil (st := hV.res.st) rfl t2 _, ?_, ?_⟩
      · exact (bv_reloc_off (ad b 374) _ 0x100c#64 80#64 rfl).trans (adad b 374 20)
      · rw [if_pos rfl, BitVec.add_zero]; exact V.1
      · simp only [SymState.toState_getReg, hV.res, RegFile.get, E.eval, BinOp.eval, y8, y20, V.2]; rfl
  have hf_j : fetch image t3 = some (.base (.JAL .x0 (BitVec.ofInt 21 (-96)))) := by
    rw [CodeAt.fetch_at hb.htip 20 0xfa1ff06f#32 rfl t3 (by rw [p3, adad])]; rfl
  have a3j := SafeSteps.of_jal hf_j
  set t3' := (t3.setReg .x0 (t3.pc + 4#64)).setPC (t3.pc + signExtend21 (BitVec.ofInt 21 (-96))) with ht3'
  have p3' : t3'.pc = ad b 370 := by
    change t3.pc + signExtend21 (BitVec.ofInt 21 (-96)) = _
    rw [p3]; unfold ad; rw [BitVec.add_assoc]; rfl
  have r3' : ∀ r, t3'.getReg r = t3.getReg r := fun r => by rw [ht3', MachineState.getReg_setPC]; simp [MachineState.setReg]
  have m3' : ∀ a, t3'.getMem a = t3.getMem a := fun a => by rw [ht3', MachineState.getMem_setPC, MachineState.getMem_setReg]
  have g : ∀ r, r ∉ [Reg.x6, .x10, .x11] → t3'.getReg r = t2.getReg r := fun r hr => (r3' r).trans (k3 r hr)
  have H := tail_spec hb hT (p := 370) (callAt hb.hjoin 11 584 0x358000ef#32 _ rfl rfl (by decide) (by decide)) (callAt hb.hjoin 12 602 0x39c000ef#32 _ rfl rfl (by decide) (by decide))
    (by have := CodeAt.sub hb.hjoin 13 2 (by decide); rwa [adad] at this) t3' p3'
    ((g _ (by decide)).trans ((k2 _ (by decide)).trans ((k1 _).trans hE.sp))) ((g _ (by decide)).trans ((k2 _ (by decide)).trans ((k1 _).trans hE.gp))) ((m3' _).trans ((m3 _).trans ((m2 _).trans v1))) (q := q) (by rw [r3', r3', h10, h11]; exact hq)
    (by rw [g _ (by decide), g _ (by decide), g _ (by decide)]; exact X) (by rw [g _ (by decide), g _ (by decide), g _ (by decide)]; exact Y)
  refine (Amt.steps (k1 := 18) (((a1.trans a2').trans a3).trans a3j) (by decide) (by decide) (H.mono (K' := 38) le_rfl ?_))
  rintro t a k m _ ⟨hm, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨hm, h1, h3, h4, h5, fun r hr => ?_, fun w hw => ?_⟩
  · by_cases hr1 : r = .x1
    · rw [hr1]; exact h2
    · rw [h6 r (by simp [hr1, hr]), r3', k3 r (fun h => hr ((by decide : ∀ r ∈ [Reg.x6, .x10, .x11], r ∈ hCl) r h)), k2 r hr, k1]
  · rw [h7 w (fun r hr => hw r (by simp_all)), m3', m3, m2, m1 w (fun r hr => hw r (by simp_all))]

end ShrincsGolfCandidate.S2769.Machine.Sr.Z
