import ShrincsGolfCandidate.Match.Machine.TreeLeafField

/-! # Lane F, part 1: calls of `mulmod`, and `poly_at` -/

namespace ShrincsGolfCandidate.S2769.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-- Not `rfl` lemmas on purpose: with those, `simp` leaves casts that the kernel checks very slowly for large numbers. -/
theorem wadd (a b : Word) : (a + b).toNat = (a.toNat + b.toNat) % 18446744073709551616 := by rw [BitVec.toNat_add]
theorem wof (k : Nat) : (BitVec.ofNat 64 k).toNat = k % 18446744073709551616 := by rw [BitVec.toNat_ofNat]

/-- Two addresses differ; an 8-byte access is valid. -/
macro "lane_ne" : tactic => `(tactic| (intro h; replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega))
macro "lane_acc" : tactic => `(tactic| (apply accessValid_of_nat <;> simp only [wadd, wof] <;> omega))

/-- A word that a block stored relative to register `r`. -/
theorem read_reg (st : SymState) (s : MachineState) (pc : Word) (r : Reg) (off : Word) {v : E} (h : readMem {} ⟨some (.reg r), off⟩ st.mem = some (v, [])) :
    (st.toState s pc).getMem (s.getReg r + off) = v.eval s := by
  rw [SymState.toState_getMem]; exact readMem_sound h s (by simp)

/-- `jal ra, mulmod`: 51 instructions, 75 cycles. -/
theorem mmCall_safe {image : Image} {b : Word} (hc : CodeAt image b mulmodC) {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x1 off))) (htgt : s.pc + signExtend21 off = b)
    (hal : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64) (acc x c : Nat)
    (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs s .x14 .x15 .x16 c) :
    ∃ t, SafeSteps image s 51 75 t ∧ t.pc = s.pc + 4#64 ∧ RegsPreserved (.x1 :: mulmodClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) ∧ t.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) := by
  have s1 := SafeSteps.of_jal_ra hf
  have hr : ∀ r, r ≠ .x1 → ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).getReg r = s.getReg r :=
    fun r h => jal_getReg_ne s _ _ h
  have h1 := jal_getReg_x1 s (s.pc + 4#64) (s.pc + signExtend21 off)
  have hm := jal_getMem s (s.pc + 4#64) (s.pc + signExtend21 off)
  have hp : ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).pc = b := htgt
  generalize (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) = u at *
  obtain ⟨t, st, ⟨rp, rr, rm⟩, v1, v2⟩ := mulmod_spec_safe hc u hp acc x c hacc hx hcP hcx
    ⟨(hr _ (by decide)).trans ha.1, (hr _ (by decide)).trans ha.2.1, (hr _ (by decide)).trans ha.2.2⟩ ((hr _ (by decide)).trans h13)
    ⟨(hr _ (by decide)).trans hcr.1, (hr _ (by decide)).trans hcr.2.1, (hr _ (by decide)).trans hcr.2.2⟩
  refine ⟨t, (s1.trans st).of_eq rfl rfl, by rw [rp, h1, hal], fun r h => ?_, fun m => (rm m (by simp)).trans (hm m), v1, v2⟩
  simp only [List.mem_cons, not_or] at h
  exact (rr r h.2).trans (hr r h.1)

/-- The three words of a field element. -/
theorem node_nat {x : Nat} (hx : x < P_F) : nodeLo0 (BitVec.ofNat 129 x) = BitVec.ofNat 64 x ∧ nodeLo1 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x / 2 ^ 64) ∧
    nodeHiBit (BitVec.ofNat 129 x) = x / 2 ^ 128 := by
  have hP : P_F < 2 ^ 129 := by norm_num [P_F]
  have e : (BitVec.ofNat 129 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [nodeLo0, BitVec.extractLsb'_toNat, e]; simp
  · apply BitVec.eq_of_toNat_eq; rw [nodeLo1, BitVec.extractLsb'_toNat, e, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  · rw [nodeHiBit, BitVec.getLsbD, e, Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_true_eq]
    have : x / 2 ^ 128 < 2 := by omega
    split_ifs <;> omega

/-- A number in a 32-byte slot, read as three words. -/
theorem nodeAt_nat {s : MachineState} {a : Word} {x : Nat} (hx : x < P_F) : NodeAt s a (BitVec.ofNat 129 x) ↔
    s.getMem a = BitVec.ofNat 64 x ∧ s.getMem (a + 8#64) = BitVec.ofNat 64 (x / 2 ^ 64) ∧ s.getMem (a + 16#64) = BitVec.ofNat 64 (x / 2 ^ 128) := by
  obtain ⟨h0, h1, h2⟩ := node_nat hx
  rw [NodeAt, h0, h1, h2]

theorem nodeRegs_nat {s : MachineState} {a b c : Reg} {x : Nat} (hx : x < P_F) (h : NatRegs s a b c x) : NodeRegs s a b c (BitVec.ofNat 129 x) := by
  obtain ⟨h0, h1, h2⟩ := node_nat hx
  rw [NodeRegs, h0, h1, h2]; exact h

/-- A sum that does not wrap. -/
theorem add_nat {a : Word} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem ret_align {b : Word} (hb : b.toNat % 4 = 0) (k : Nat) : (b + BitVec.ofNat 64 (4 * k)) &&& ~~~1#64 = b + BitVec.ofNat 64 (4 * k) := by
  apply bv_and_not_one_of_even
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### `poly_at` -/

private def paA : List (BitVec 32) := paInitC
private def paB : List (BitVec 32) := paLoadC
private def paC : List (BitVec 32) := paStepC
private def paE : List (BitVec 32) := (polyAtC.drop 14).take 2
private def paR : List (BitVec 32) := (CODE_restore.drop 10).take 4
shrincs_block paSymA := symRun {} paA 0x1000#64 30
shrincs_block paSymB := symRun {} paB 0x1000#64 30
shrincs_block paSymC := symRun {} paC 0x1000#64 30
shrincs_block paSymE := symRun {} paE 0x1000#64 10
shrincs_block paSymR := symRun {} paR 0x1000#64 10
private theorem paIndA : allPcIndep paA = true := rfl
private theorem paIndB : allPcIndep paB = true := rfl
private theorem paIndC : allPcIndep paC = true := rfl
private theorem paIndR : allPcIndep paR = true := rfl

theorem getD_mem {cs : List Nat} {i : Nat} (hi : i < cs.length) : cs.getD i 0 ∈ cs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi

theorem polyAt_drop (x : Nat) (cs : List Nat) (i : Nat) (hi : i < cs.length) :
    polyAt x (cs.drop i) = (polyAt x (cs.drop (i + 1)) * x + cs.getD i 0) % P_F := by
  rw [List.drop_eq_getElem_cons hi, polyAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, Nat.add_comm, Nat.mul_comm]

/-- One turn of the loop (generic over KG and SG). -/
theorem pa_step_gen_safe {image : Image} {b p : Word} (hm : CodeAt image b mulmodC)
    (hB : CodeAt image (p + BitVec.ofNat 64 (4 * 6)) paLoadC)
    (hJ : CallAt image (p + BitVec.ofNat 64 (4 * 9)) b)
    (hC : CodeAt image (p + BitVec.ofNat 64 (4 * 10)) paStepC)
    (hp4 : p.toNat % 4 = 0)
    (x acc c i : Nat) (a : Word) (hx : x < 2 ^ 32) (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 296 ≤ VM_LO)
    (hi : i < 9) (hacc : acc < P_F) (hcP : c < P_F) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 6))
    (h8 : s.getReg .x8 = a + BitVec.ofNat 64 (32 * i)) (h9 : s.getReg .x9 = a) (h13 : s.getReg .x13 = BitVec.ofNat 64 x)
    (hA : NatRegs s .x10 .x11 .x12 acc) (hn : NodeAt s (a + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 c)) :
    ∃ t, SafeSteps image s 56 80 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if i = 0 then 12 else 6) ∧ RegsPreserved (.x8 :: callerClob) s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ (∀ j, i = j + 1 → t.getReg .x8 = a + BitVec.ofNat 64 (32 * j)) ∧ t.getReg .x13 = BitVec.ofNat 64 x ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) := by
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have hVL : VM_LO = 0xe00000 := rfl
  have hA8 : (a + BitVec.ofNat 64 (32 * i)).toNat = a.toNat + 32 * i := add_nat (by omega)
  rw [nodeAt_nat hcP] at hn
  have s1 := symRun_safe_reloc paSymB paIndB hB s hpc (by
    simp only [Result.obligsSafe, paSymB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h8]
    refine ⟨?_, ?_, ?_⟩ <;> (apply safeAccessValid_of_nat; (simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat]; omega); (simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat]; omega); (left; simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat, VM_LO]; omega)))
  have r1 : RegsPreserved [.x14, .x15, .x16] s (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64))) :=
    SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := paSymB.res.st) rfl s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
  have v1 : NatRegs (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64))) .x14 .x15 .x16 c := by
    simp only [NatRegs, SymState.toState_getReg, paSymB.res, RegFile.get, E.eval, BinOp.eval, h8, hn.1, hn.2.1, hn.2.2, and_self]
  have p1 : (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64))).pc = p + BitVec.ofNat 64 (4 * 9) :=
    bv_reloc_off p _ _ _ (by simp [paSymB.res, E.eval])
  generalize paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64)) = t1 at *
  obtain ⟨wJ, offJ, hcJ, hdJ, htJ⟩ := hJ
  have hf : fetch image t1 = some (.base (.JAL .x1 offJ)) := by
    rw [CodeAt.fetch_at hcJ 0 wJ rfl t1 (p1.trans (BitVec.add_zero _).symm), hdJ]
  obtain ⟨t2, s2, p2, r2, m2, v2, -⟩ := mmCall_safe hm hf (by rw [p1]; exact htJ)
    (by rw [p1, BitVec.add_assoc]; exact ret_align hp4 10) acc x c hacc hx.le hcP (fun h => absurd h (by omega))
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩ ((r1 _ (by decide)).trans h13) v1
  rw [p1, BitVec.add_assoc] at p2
  have s3 := symRun_safe_reloc paSymC paIndC hC t2 p2 (by simp [Result.obligsSafe, paSymC.res, Oblig.allSafe])
  have r12 : RegsPreserved callerClob s t2 := r1.trans r2 (by decide) (by decide)
  have e8 := (r12 .x8 (by decide)).trans h8
  have e9 := (r12 .x9 (by decide)).trans h9
  have eg : (a + BitVec.ofNat 64 (32 * i) + 18446744073709551584#64).toNat = a.toNat + 32 * i - 32 := by
    rw [BitVec.toNat_add, hA8, BitVec.toNat_ofNat]; omega
  refine ⟨_, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, paSymC.res, E.eval, BinOp.eval, CmpOp.eval, e8, e9, bv_uge_eq, eg, decide_eq_true_eq]
    by_cases h0 : i = 0
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
  · exact r12.trans (SymState.regsPreserved (clob := [.x8]) rfl t2 _) (by decide) (by decide)
  · intro m
    rw [SymState.memEq_of_nil (st := paSymC.res.st) rfl t2 _ m, m2, m1]
  · rintro j rfl
    simp only [SymState.toState_getReg, paSymC.res, RegFile.get, E.eval, BinOp.eval, e8]
    apply BitVec.eq_of_toNat_eq
    rw [eg, add_nat (by omega)]; omega
  · exact ((r2 .x13 (by decide)).trans (r1 .x13 (by decide))).trans h13
  · exact v2

/-- The loop, entered with the coefficients above `i` done (generic over KG and SG). -/
theorem pa_loop_gen_safe {image : Image} {b p : Word} (hm : CodeAt image b mulmodC)
    (hB : CodeAt image (p + BitVec.ofNat 64 (4 * 6)) paLoadC)
    (hJ : CallAt image (p + BitVec.ofNat 64 (4 * 9)) b)
    (hC : CodeAt image (p + BitVec.ofNat 64 (4 * 10)) paStepC)
    (hp4 : p.toNat % 4 = 0)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 296 ≤ VM_LO)
    (hlen : cs.length ≤ 9) (hlt : ∀ y ∈ cs, y < P_F) :
    ∀ i < cs.length, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 6) → s.getReg .x8 = a + BitVec.ofNat 64 (32 * i) → s.getReg .x9 = a →
      s.getReg .x13 = BitVec.ofNat 64 x → NatRegs s .x10 .x11 .x12 (polyAt x (cs.drop (i + 1))) →
      (∀ j < cs.length, NodeAt s (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0))) →
      ∃ t, SafeSteps image s (56 * (i + 1)) (80 * (i + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 12) ∧ RegsPreserved (.x8 :: callerClob) s t ∧
        (∀ m, t.getMem m = s.getMem m) ∧ NatRegs t .x10 .x11 .x12 (polyAt x cs) := by
  intro i
  induction i with
  | zero =>
    intro hi s hpc h8 h9 h13 hacc hmem
    obtain ⟨t, st, pt, rt, mt, -, -, vt⟩ := pa_step_gen_safe hm hB hJ hC hp4 x _ _ 0 a hx ha8 ha1 ha2 (by omega) (polyAt_lt x _) (hlt _ (getD_mem hi)) s hpc h8 h9 h13 hacc (hmem _ hi)
    rw [← polyAt_drop x cs 0 hi] at vt
    exact ⟨t, st, pt, rt, mt, vt⟩
  | succ i ih =>
    intro hi s hpc h8 h9 h13 hacc hmem
    obtain ⟨t, st, pt, rt, mt, e8, e13, vt⟩ := pa_step_gen_safe hm hB hJ hC hp4 x _ _ (i + 1) a hx ha8 ha1 ha2 (by omega) (polyAt_lt x _) (hlt _ (getD_mem hi)) s hpc h8 h9 h13 hacc (hmem _ hi)
    rw [← polyAt_drop x cs (i + 1) hi] at vt
    obtain ⟨u, su, pu, ru, mu, vu⟩ := ih (by omega) t pt (e8 i rfl) ((rt .x9 (by decide)).trans h9) e13 vt
      (fun j hj => by have h := hmem j hj; simpa only [NodeAt, mt] using h)
    exact ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun m => (mu m).trans (mt m), vu⟩

/-- Generic body of `poly_at` (words `0..11` after the 2-word prologue): clobbers `x8, x9 :: callerClob`, leaves memory untouched. -/
theorem pa_body_gen_safe {image : Image} {b p : Word} (hm : CodeAt image b mulmodC)
    (hA : CodeAt image p paInitC)
    (hB : CodeAt image (p + BitVec.ofNat 64 (4 * 6)) paLoadC)
    (hJ : CallAt image (p + BitVec.ofNat 64 (4 * 9)) b)
    (hC : CodeAt image (p + BitVec.ofNat 64 (4 * 10)) paStepC)
    (hp4 : p.toNat % 4 = 0)
    (s : MachineState) (hpc : s.pc = p)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    ∃ t, SafeSteps image s (6 + 56 * cs.length) (6 + 80 * cs.length) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 12) ∧
      RegsPreserved (.x8 :: .x9 :: callerClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      NatRegs t .x10 .x11 .x12 (polyAt x cs) := by
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have hVL : VM_LO = 0xe00000 := rfl
  have hAA : a.toNat % 8 = 0 ∧ 32 ≤ a.toNat ∧ a.toNat + 296 < 0x200000 ∧ a.toNat + 296 ≤ MEMORY_BYTES := by rcases ha with rfl | rfl | rfl <;> decide
  have hpos := hcs.pos
  have hlen := hcs.len
  have s1 := symRun_safe_reloc paSymA paIndA hA s hpc (by
    simp only [Result.obligsSafe, paSymA.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, ha1]; apply safeAccessValid_of_nat; (simp only [wadd, wof]; omega); (simp only [wadd, wof]; omega); (left; simp only [wadd, wof, VM_LO]; omega))
  have v1 : (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).getReg .x8 = s.getMem (a + 288#64) ∧
      (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).getReg .x9 = a ∧
      (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).getReg .x13 = BitVec.ofNat 64 x ∧
      NatRegs (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))) .x10 .x11 .x12 0 := by
    simp only [NatRegs, SymState.toState_getReg, paSymA.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, Nat.zero_div, and_self]
  have r1 : RegsPreserved [.x8, .x9, .x10, .x11, .x12, .x13] s (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := paSymA.res.st) rfl s (paSymA.res.pc.eval s + (p - 0x1000#64))
  have p1 : (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).pc = p + BitVec.ofNat 64 (4 * 6) := bv_reloc_eq p _ _ rfl
  generalize paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64)) = t1 at *
  have hN : ∀ j < cs.length, NodeAt t1 (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0)) := fun j hj => by
    have h := hcs.mem j hj; simpa only [NodeAt, m1] using h
  obtain ⟨t2, s2, p2, r2, m2, v2⟩ := pa_loop_gen_safe hm hB hJ hC hp4 x a cs hx hAA.1 hAA.2.1 (by rcases ha with rfl | rfl | rfl <;> decide) hlen hcs.lt (cs.length - 1) (by omega) t1 p1 (v1.1.trans hcs.last) v1.2.1 v1.2.2.1
    (by rw [List.drop_eq_nil_of_le (by omega)]; exact v1.2.2.2) hN
  refine ⟨t2, (s1.trans s2).of_eq (by simp only [paSymA.res]; omega) (by simp only [paSymA.res]; omega), p2,
    r1.trans r2 (by decide) (by decide), fun m => (m2 m).trans (m1 m), v2⟩

/-- `poly_at` in the sign image (`SgSave` + `restore`). -/

theorem mmCall {image : Image} {b : Word} (hc : CodeAt image b mulmodC) {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x1 off))) (htgt : s.pc + signExtend21 off = b)
    (hal : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64) (acc x c : Nat)
    (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs s .x14 .x15 .x16 c) :
    ∃ t, Steps image s 51 75 t ∧ t.pc = s.pc + 4#64 ∧ RegsPreserved (.x1 :: mulmodClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) ∧ t.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) := by
  obtain ⟨t, hs, h⟩ := mmCall_safe hc hf htgt hal acc x c hacc hx hcP hcx ha h13 hcr
  exact ⟨t, hs.toSteps, h⟩

theorem pa_body_gen {image : Image} {b p : Word} (hm : CodeAt image b mulmodC)
    (hA : CodeAt image p paInitC)
    (hB : CodeAt image (p + BitVec.ofNat 64 (4 * 6)) paLoadC)
    (hJ : CallAt image (p + BitVec.ofNat 64 (4 * 9)) b)
    (hC : CodeAt image (p + BitVec.ofNat 64 (4 * 10)) paStepC)
    (hp4 : p.toNat % 4 = 0)
    (s : MachineState) (hpc : s.pc = p)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    ∃ t, Steps image s (6 + 56 * cs.length) (6 + 80 * cs.length) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 12) ∧
      RegsPreserved (.x8 :: .x9 :: callerClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      NatRegs t .x10 .x11 .x12 (polyAt x cs) := by
  obtain ⟨t, hs, h⟩ := pa_body_gen_safe hm hA hB hJ hC hp4 s hpc x a cs hx ha hcs ha0 ha1
  exact ⟨t, hs.toSteps, h⟩

theorem polyAt_run {image : Image} {b : Word} (hF : FieldAt image b)
    (s : MachineState) (hpc : s.pc = b + FIELD_poly_at)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (hsp : StackOK s 32) (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    ∃ t k cyc, k ≤ 540 ∧ cyc ≤ 760 ∧ Steps image s k cyc t ∧ NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret s t callerClob [stk s 32] := by
  obtain ⟨rfl, rfl⟩ := hF.isSG
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have hVL : VM_LO = 0xe00000 := rfl
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hA : a.toNat % 8 = 0 ∧ 32 ≤ a.toNat ∧ a.toNat + 296 < 0x200000 ∧ a.toNat + 296 ≤ MEMORY_BYTES := by rcases ha with rfl | rfl | rfl <;> decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  have hlen := hcs.len
  obtain ⟨F, hFn⟩ : ∃ F, (s.getReg .x2).toNat = F + 32 := ⟨(s.getReg .x2).toNat - 32, by omega⟩
  have hspF : s.getReg .x2 = BitVec.ofNat 64 (F + 32) := by rw [← hFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨t1, s1, p1, e2, r1, sl1, ou1⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_poly_at 0 2 (by decide +kernel)) 10 (by decide)
    0xfe0#12 5964#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) F
    (SgSave.sp_sub 32 _ hspF (by decide) (by decide) (by omega)) (by omega) (by omega)
  have m1 : MemEqOutside [stk s 32] s t1 := by
    have h := SgSave.save_out (F := F) (j := 10) (by omega) ou1 32 (by decide)
    simpa only [stk, hFn, show F + 32 - 32 = F by omega] using h
  have hk : ∀ k < 296, t1.getMem (a + BitVec.ofNat 64 k) = s.getMem (a + BitVec.ofNat 64 k) := fun k hk => m1 _ fun r hr => by
    rw [List.mem_singleton.1 hr, add_nat (by omega)]; simp only [stk]; omega
  have hcs1 : CoefAt t1 a cs := ⟨hcs.pos, hcs.len, hcs.lt, fun j hj => by
    obtain ⟨h0, h1, h2⟩ := hcs.mem j hj
    rw [BitVec.add_assoc, bv_ofNat_add] at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [hk _ (by omega), h0]
    · rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h1]
    · rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h2],
    (hk 288 (by omega)).trans hcs.last⟩
  have hBody := pa_body_gen codeAt_SG_mulmod
    (CodeAt.sub codeAt_SG_poly_at 2 6 (by decide +kernel))
    (by have h := CodeAt.sub codeAt_SG_poly_at 8 3 (by decide +kernel); exact h)
    ⟨0xe25ff0ef#32, _, CodeAt.sub codeAt_SG_poly_at 11 1 (by decide +kernel), rfl, by decide⟩
    (by have h := CodeAt.sub codeAt_SG_poly_at 12 2 (by decide +kernel); exact h)
    (by decide) t1 p1 x a cs hx ha hcs1 ((r1 .x10 (by decide) (by decide)).trans ha0) ((r1 .x11 (by decide) (by decide)).trans ha1)
  obtain ⟨t2, s2, p2, r2, m2, v2⟩ := hBody
  have t2sp : t2.getReg .x2 = BitVec.ofNat 64 F := (r2 .x2 (by decide)).trans e2
  have s3 := symRun_reloc paSymE rfl (CodeAt.sub codeAt_SG_poly_at 14 2 (by decide +kernel)) t2 (p2.trans (by decide)) (by trivial)
  set u := paSymE.res.st.toState t2 _ with hu
  have ur : RegsPreserved [.x5] t2 u := SymState.regsPreserved rfl t2 _
  have um : ∀ m, u.getMem m = t2.getMem m := SymState.memEq_of_nil rfl t2 _
  have u2 : u.getReg .x2 = BitVec.ofNat 64 F := (ur .x2 (by decide)).trans t2sp
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (F + 32) := by
    rw [hu, SymState.toState_getReg]; dsimp only [paSymE.res, RegFile.get, E.eval, BinOp.eval]; rw [t2sp]; exact bv_ofNat_add F 32
  have up : u.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 10) := by rw [hu, SymState.toState_pc]; dsimp only [paSymE.res, E.eval]; rfl
  have s4 := symRun_reloc paSymR paIndR (CodeAt.sub codeAt_SG_restore 10 4 (by decide)) u up (by
    simp only [Result.obligs, paSymR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u2]
    refine ⟨?_, ?_, ?_⟩ <;> lane_acc)
  set v := paSymR.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9] u v := SymState.regsPreserved rfl u _
  have vm : ∀ m, v.getMem m = u.getMem m := SymState.memEq_of_nil rfl u _
  have vp : v.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [paSymR.res, E.eval])
  have s5 := Steps.of_ret codeAt_SG_restore 14 rfl v vp
  have w1 : t2.getMem (BitVec.ofNat 64 F) = s.getReg .x1 := (m2 _).trans (by have h := SgSave.slot_at sl1 12 0 (by decide) (by decide) rfl; rw [Nat.add_zero] at h; exact h)
  have w8 : t2.getMem (BitVec.ofNat 64 (F + 8)) = s.getReg .x8 := (m2 _).trans (SgSave.slot_at sl1 11 8 (by decide) (by decide) rfl)
  have w9 : t2.getMem (BitVec.ofNat 64 (F + 16)) = s.getReg .x9 := (m2 _).trans (SgSave.slot_at sl1 10 16 (by decide) (by decide) rfl)
  have g1 : v.getReg .x1 = s.getReg .x1 := by
    rw [hv, SymState.toState_getReg]; simp only [paSymR.res, RegFile.get, E.eval, BinOp.eval, u2, um, BitVec.add_zero, w1]
  have g8 : v.getReg .x8 = s.getReg .x8 := by
    rw [hv, SymState.toState_getReg]; simp only [paSymR.res, RegFile.get, E.eval, BinOp.eval, u2, um, bv_ofNat_add, w8]
  have g9 : v.getReg .x9 = s.getReg .x9 := by
    rw [hv, SymState.toState_getReg]; simp only [paSymR.res, RegFile.get, E.eval, BinOp.eval, u2, um, bv_ofNat_add, w9]
  have g2 : v.getReg .x2 = s.getReg .x2 := by
    rw [hv, SymState.toState_getReg]; simp only [paSymR.res, RegFile.get, E.eval, BinOp.eval, u5, BitVec.add_zero, hspF]
  refine ⟨_, _, _, ?_, ?_, (((s1.trans s2).trans s3).trans s4).trans s5, ?_, ?_, ?_, ?_⟩
  · simp only [paSymE.res, paSymR.res]; omega
  · simp only [paSymE.res, paSymR.res]; omega
  · refine nodeRegs_nat (polyAt_lt x cs) ?_
    simp only [NatRegs, MachineState.getReg_setPC]
    rw [vr .x10 (by decide), ur .x10 (by decide), vr .x11 (by decide), ur .x11 (by decide), vr .x12 (by decide), ur .x12 (by decide)]; exact v2
  · change v.getReg .x1 &&& ~~~1#64 = _; rw [g1]
  · intro r hr
    rw [MachineState.getReg_setPC]
    by_cases h : r ∈ [Reg.x1, .x2, .x8, .x9]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      exacts [g1, g2, g8, g9]
    · rw [vr r h, ur r (by revert hr h; cases r <;> decide), r2 r (by revert hr h; cases r <;> decide), r1 r (by revert hr h; cases r <;> decide) (by revert hr h; cases r <;> decide)]
  · intro m hm
    exact (vm m).trans ((um m).trans ((m2 m).trans (m1 m hm)))

end ShrincsGolfCandidate.S2769.Machine.FieldRun
