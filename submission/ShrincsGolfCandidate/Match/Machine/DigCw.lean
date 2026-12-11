import ShrincsGolfCandidate.Match.Machine.DigCwModel
import ShrincsGolfCandidate.S2795.Machine.FieldRunCoef

/-! # Lane D, part 2: `unrank_cw` (25w) runs as its model -/

namespace ShrincsGolfCandidate.S2769.Machine.Dig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun

set_option maxRecDepth 8000

theorem rob_lt (a : Nat) : rob a < 256 := Nat.mod_lt _ (by decide)

/-- A byte of the data section. -/
theorem ro_byte {s : MachineState} (h : RodataAt s) {a : Nat} (ha : a < 1424) : (s.getByte (BitVec.ofNat 64 (RODATA_LO + a))).zeroExtend 64 = BitVec.ofNat 64 (rob a) := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have e1 : (BitVec.ofNat 64 RODATA_LO).toNat = RODATA_LO := by rw [wof]; omega
  have h1 := getByte_aligned_eq s (BitVec.ofNat 64 RODATA_LO) (by omega) (a / 8) (a % 8) (Nat.mod_lt _ (by decide)) (by omega)
  rw [e1, Nat.div_add_mod, bv_ofNat_add, h _ (by omega)] at h1
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (lt_trans (rob_lt a) (by decide)), BitVec.zeroExtend, BitVec.toNat_setWidth, extractByte, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, rob, Nat.mul_comm (a % 8) 8]
  omega

/-- `lbu` from the data section. -/
theorem lbu_ro {image : Image} {p : Word} {code : List (BitVec 32)} (hc : CodeAt image p code) (idx : Nat) {w : BitVec 32} (hw : code[idx]? = some w)
    {rd rs : Reg} {off : BitVec 12} (hd : decodeInstruction w = some (.base (.LBU rd rs off))) (hrd : rd ≠ .x0) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx))
    (hro : RodataAt s) {a : Nat} (ha : a < 1424) (hA : s.getReg rs + signExtend12 off = BitVec.ofNat 64 (RODATA_LO + a)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * (idx + 1)) ∧ RegsPreserved [rd] s t ∧ t.getReg rd = BitVec.ofNat 64 (rob a) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have st := Steps.of_lbu ((CodeAt.fetch_at hc idx w hw s hpc).trans hd) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
  rw [hA, ro_byte hro ha] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc]; congr 1; exact bv_ofNat_add _ 4
  · rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s rd r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq hrd
  · simp

private def cwA : List (BitVec 32) := CODE_unrank_cw.take 4
private def cwB : List (BitVec 32) := (CODE_unrank_cw.drop 7).take 3
private def cwC : List (BitVec 32) := (CODE_unrank_cw.drop 10).take 2
private def cwH : List (BitVec 32) := (CODE_unrank_cw.drop 13).take 1
private def cwI : List (BitVec 32) := (CODE_unrank_cw.drop 14).take 4
private def cwJ : List (BitVec 32) := (CODE_unrank_cw.drop 18).take 6
shrincs_block cwSymA := symRun {} cwA 0x1000#64 30
shrincs_block cwSymB := symRun {} cwB 0x1000#64 30
shrincs_block cwSymC := symRun {} cwC 0x1000#64 30
shrincs_block cwSymH := symRun {} cwH 0x1000#64 30
shrincs_block cwSymI := symRun {} cwI 0x1000#64 30
shrincs_block cwSymJ := symRun {} cwJ 0x1000#64 30
private theorem cwIndA : allPcIndep cwA = true := rfl
private theorem cwIndB : allPcIndep cwB = true := rfl
private theorem cwIndC : allPcIndep cwC = true := rfl
private theorem cwIndH : allPcIndep cwH = true := rfl
private theorem cwIndI : allPcIndep cwI = true := rfl
private theorem cwIndJ : allPcIndep cwJ = true := rfl

/-- A block without obligations, stores and branches: only the values matter. -/
theorem plain_block {image : Image} {p : Word} {code sub : List (BitVec 32)} {res : Result} {fuel : Nat} (hc : CodeAt image p code) (idx len : Nat) (hs : (code.drop idx).take len = sub)
    (hlen : idx + len ≤ code.length) (hrun : symRun {} sub 0x1000#64 fuel = some res) (hind : allPcIndep sub = true) (hobl : res.st.obl = []) (hmem : res.st.mem = [])
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) :
    ∃ t, Steps image s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧ t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧ ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen) s hpc (by rw [Result.obligs, hobl]; trivial), fun r => SymState.toState_getReg .., rfl,
    fun _ h => SymState.regsPreserved h s _,    SymState.memEq_of_nil hmem s _⟩

theorem bv_ult_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [bv_ult_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

/-- The inner loop (words 12..17). -/
theorem cw_in {image : Image} {p : Word} (hc : CodeAt image p CODE_unrank_cw) (q e : Nat) (he : e < 256) :
    ∀ f k d k' d' st, k < 256 → cwIn q e f k d = some (k', d', st) → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 12) → RodataAt s →
      s.getReg .x30 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * q + (e - d))) → s.getReg .x29 = BitVec.ofNat 64 d →
      s.getReg .x11 = BitVec.ofNat 64 k →
      ∃ t, Steps image s st st t ∧ t.pc = p + BitVec.ofNat 64 (4 * 18) ∧ RegsPreserved [.x11, .x29, .x30, .x31] s t ∧
        t.getReg .x11 = BitVec.ofNat 64 k' ∧ t.getReg .x29 = BitVec.ofNat 64 d' ∧ ∀ m, t.getMem m = s.getMem m := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  intro f
  induction f with
  | zero => intro k d k' d' st _ h; simp [cwIn] at h
  | succ f ih =>
    intro k d k' d' st hk256 h s hpc hro h30 h29 h11
    rw [cwIn] at h
    by_cases hg : d ≤ e ∧ 832 + 32 * q + (e - d) < 1424
    swap
    · rw [if_neg hg] at h; cases h
    rw [if_pos hg] at h
    obtain ⟨t2, s2, p2, r2, e31, m2⟩ := lbu_ro hc 12 rfl (rd := .x31) (rs := .x30) (off := 0#12) rfl (by decide) s hpc hro hg.2 ((BitVec.add_zero _).trans h30)
    obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 13 1 rfl (by decide) cwSymH cwIndH rfl rfl t2 p2
    replace r3 : RegsPreserved [] t2 t3 := r3 _ rfl
    have hC := rob_lt (832 + 32 * q + (e - d))
    generalize rob (832 + 32 * q + (e - d)) = C at *
    have r13 : RegsPreserved [.x31] s t3 := r2.trans r3 (fun _ h => h) (by decide)
    have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if k < C then 18 else 14) := by
      rw [p3]
      simp only [cwSymH.res, E.eval, CmpOp.eval, e31, (r2 .x11 (by decide)).trans h11, bv_ult_nat (by omega : k < 2 ^ 64) (by omega : C < 2 ^ 64), decide_eq_true_eq]
      split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
    have mm : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (m2 m)
    split_ifs at h with hlt
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [if_pos hlt] at p3'
      exact ⟨t3, s2.trans s3, p3', r13.mono (by decide), (r13 _ (by decide)).trans h11, (r13 _ (by decide)).trans h29, mm⟩
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨k1, d1, st1⟩, h, hx⟩ := h
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      rw [if_neg hlt] at p3'
      have hd1 : d + 1 ≤ e := by
        cases f with
        | zero => simp [cwIn] at h
        | succ f' =>
          rw [cwIn] at h
          by_contra hc'; rw [if_neg (fun h' => hc' h'.1)] at h; cases h
      obtain ⟨t4, s4, v4, p4, r4, m4⟩ := plain_block hc 14 4 rfl (by decide) cwSymI cwIndI rfl rfl t3 p3'
      replace r4 : RegsPreserved [.x11, .x29, .x30] t3 t4 := r4 _ rfl
      have f29 : t4.getReg .x29 = BitVec.ofNat 64 (d + 1) := by
        rw [v4]; simp only [cwSymI.res, RegFile.get, E.eval, BinOp.eval]
        rw [r13 .x29 (by decide), h29]; exact bv_ofNat_add _ 1
      have f11 : t4.getReg .x11 = BitVec.ofNat 64 (k - C) := by
        rw [v4]; simp only [cwSymI.res, RegFile.get, E.eval, BinOp.eval]
        rw [r13 .x11 (by decide), h11, r3 .x31 (by decide), e31, bv_ofNat_sub (by omega) (by omega)]
      have f30 : t4.getReg .x30 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * q + (e - (d + 1)))) := by
        rw [v4]; simp only [cwSymI.res, RegFile.get, E.eval, BinOp.eval]
        rw [r13 .x30 (by decide), h30]
        rw [show RODATA_LO + (832 + 32 * q + (e - d)) = RODATA_LO + (832 + 32 * q + (e - (d + 1))) + 1 by omega]
        exact bv_add_neg_one (by omega)
      have p4' : t4.pc = p + BitVec.ofNat 64 (4 * 12) := p4.trans (bv_reloc_off p _ _ _ (by simp [cwSymI.res, E.eval]))
      obtain ⟨t5, s5, p5, r5, e11, e29', m5⟩ := ih _ _ _ _ _ (by omega) h t4 p4' (fun i hi => (m4 _).trans ((mm _).trans (hro i hi))) f30 f29 f11
      exact ⟨t5, (((s2.trans s3).trans s4).trans s5).of_eq (by simp only [cwSymH.res, cwSymI.res]; omega) (by simp only [cwSymH.res, cwSymI.res]; omega),
        p5, (r13.trans r4 (by decide) (by decide)).trans r5 (fun _ h => h) (fun _ h => h), e11, e29', fun m => (m5 m).trans ((m4 m).trans (mm m))⟩

/-- Registers at the head of the outer loop (word 10). -/
structure CwSt (t : MachineState) (n q i e k : Nat) : Prop where
  x11 : t.getReg .x11 = BitVec.ofNat 64 k
  x13 : t.getReg .x13 = BitVec.ofNat 64 (n - i)
  x14 : t.getReg .x14 = BitVec.ofNat 64 e
  x16 : t.getReg .x16 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * (q + i)))
  x17 : t.getReg .x17 = BitVec.ofNat 64 (0x1240 + 8 * i)

def cwClob : List Reg := [.x11, .x13, .x14, .x16, .x17, .x29, .x30, .x31]

/-- One turn of the outer loop. -/
theorem cw_turn {image : Image} {p : Word} (hc : CodeAt image p CODE_unrank_cw) (n q i e k k' d st f : Nat) (hn : n < 256) (hq : q < 256) (hi : i < 4) (hin_lt : i < n) (he : e < 256)
    (hk : k < 256) (hin : cwIn (q + i) e f k 0 = some (k', d, st)) (hd : d ≤ e) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 10))
    (hro : RodataAt s) (hS : CwSt s n q i e k) :
    ∃ t N, N ≤ st + 8 ∧ Steps image s N N t ∧ t.pc = p + BitVec.ofNat 64 (4 * if i + 1 < n then 10 else 24) ∧ RegsPreserved cwClob s t ∧ CwSt t n q (i + 1) (e - d) k' ∧
      t.getMem (BitVec.ofNat 64 (0x1240 + 8 * i)) = BitVec.ofNat 64 d ∧ ∀ m, m ≠ BitVec.ofNat 64 (0x1240 + 8 * i) → t.getMem m = s.getMem m := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block hc 10 2 rfl (by decide) cwSymC cwIndC rfl rfl s hpc
  replace r1 : RegsPreserved [.x29, .x30] s t1 := r1 _ rfl
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 12) := p1.trans (bv_reloc_off p _ _ _ (by simp [cwSymC.res, E.eval]))
  have e30 : t1.getReg .x30 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * (q + i) + (e - 0))) := by
    rw [v1]; simp only [cwSymC.res, RegFile.get, E.eval, BinOp.eval, hS.x16, hS.x14, Nat.sub_zero]
    rw [bv_ofNat_add, Nat.add_assoc]
  obtain ⟨t6, s6, p6, r6, f11, f29, m6⟩ := cw_in hc (q + i) e he f k 0 k' d st hk hin t1 p1 (fun j hj => (m1 _).trans (hro j hj)) e30 (v1 _) ((r1 _ (by decide)).trans hS.x11)
  have r16 : RegsPreserved [.x11, .x29, .x30, .x31] s t6 := r1.trans r6 (by decide) (by decide)
  have hA : t6.getReg .x17 = BitVec.ofNat 64 (0x1240 + 8 * i) := (r16 _ (by decide)).trans hS.x17
  have s7 := symRun_reloc cwSymJ cwIndJ (CodeAt.sub hc 18 6 (by decide)) t6 p6 (by
    simp only [Result.obligs, cwSymJ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hA, BitVec.add_zero]
    lane_acc)
  set u := cwSymJ.res.st.toState t6 (cwSymJ.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 18) - 0x1000#64)) with hu
  have m7 : ∀ m, u.getMem m = if m = BitVec.ofNat 64 (0x1240 + 8 * i) then BitVec.ofNat 64 d else t6.getMem m := fun m => by
    rw [hu, ← hA, ← f29, SymState.toState_getMem]
    simp only [cwSymJ.res, memEval, Addr.eval, E.eval, BitVec.add_zero]
  have r7 : RegsPreserved [.x13, .x14, .x16, .x17] t6 u := SymState.regsPreserved rfl t6 _
  have r17 : RegsPreserved cwClob s u := r16.trans r7 (by decide) (by decide)
  have e13 : t6.getReg .x13 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - (i + 1)) := by
    rw [r16 _ (by decide), hS.x13, show n - i = n - (i + 1) + 1 by omega]
    exact bv_add_neg_one (by omega)
  refine ⟨u, _, ?_, (s1.trans s6).trans s7, ?_, r17, ⟨(r7 _ (by decide)).trans f11, ?_, ?_, ?_, ?_⟩, ?_, fun m hm => ?_⟩
  · simp only [cwSymC.res, cwSymJ.res]; omega
  · simp only [hu, SymState.toState_pc, cwSymJ.res, E.eval, BinOp.eval, CmpOp.eval, e13]
    by_cases hlt : i + 1 < n
    · have hne : (BitVec.ofNat 64 (n - (i + 1)) != 0#64) = true := by
        rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      rw [if_pos hlt, if_pos hne]; exact bv_reloc_off p _ _ _ (by decide)
    · have hze : n - (i + 1) = 0 := by omega
      rw [if_neg hlt, hze]; exact bv_reloc_off p _ _ _ (by decide)
  · simp only [hu, SymState.toState_getReg, cwSymJ.res, RegFile.get, E.eval, BinOp.eval]; exact e13
  · simp only [hu, SymState.toState_getReg, cwSymJ.res, RegFile.get, E.eval, BinOp.eval]
    rw [r16 _ (by decide), hS.x14, f29, bv_ofNat_sub hd (by omega)]
  · simp only [hu, SymState.toState_getReg, cwSymJ.res, RegFile.get, E.eval, BinOp.eval]
    rw [r16 .x16 (by decide), hS.x16, bv_ofNat_add]; congr 1
  · simp only [hu, SymState.toState_getReg, cwSymJ.res, RegFile.get, E.eval, BinOp.eval, hA, bv_ofNat_add]; congr 1
  · rw [m7, if_pos rfl]
  · rw [m7, if_neg hm, m6, m1]

/-- The outer loop. -/
theorem cw_out {image : Image} {p : Word} (hc : CodeAt image p CODE_unrank_cw) (r n q : Nat) (hn : n < 256) (hq : q < 256) :
    ∀ f i e k ds st, cwOut r n q f i e k = some (ds, st) → i < n → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 10) → RodataAt s → CwSt s n q i e k →
      ∃ t N, N ≤ st ∧ Steps image s N N t ∧ t.pc = p + BitVec.ofNat 64 (4 * 24) ∧ RegsPreserved cwClob s t ∧ n ≤ 4 ∧
        (∀ j, i ≤ j → j < n → t.getMem (BitVec.ofNat 64 (0x1240 + 8 * j)) = BitVec.ofNat 64 (ds.getD (j - i) 0)) ∧ MemEqOutside [(0x1240 + 8 * i, 0x1260)] s t := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  intro f
  induction f with
  | zero => intro i e k ds st h; simp [cwOut] at h
  | succ f ih =>
    intro i e k ds st h hin s hpc hro hS
    rw [cwOut] at h
    by_cases hg : i < 4 ∧ e < 256 ∧ k < 256
    swap
    · rw [if_neg hg] at h; cases h
    rw [if_pos hg] at h
    split at h
    · cases h
    · rename_i k' d st1 h1
      by_cases hd : d ≤ e
      swap
      · rw [if_neg hd] at h; cases h
      rw [if_pos hd] at h
      split_ifs at h with hn1
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨⟨ds2, st2⟩, h, hx⟩ := h
        simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        obtain ⟨t, N, hN, s1, p1, r1, S1, w1, m1⟩ := cw_turn hc n q i e k k' d st1 _ hn hq hg.1 hin hg.2.1 hg.2.2 h1 hd s hpc hro hS
        rw [if_pos hn1] at p1
        have hro1 : RodataAt t := fun j hj => (m1 _ (adr_ne (by omega) (by omega) (by omega))).trans (hro j hj)
        obtain ⟨u, N2, hN2, s2, p2, r2, n4, w2, m2⟩ := ih (i + 1) _ _ _ _ h hn1 t p1 hro1 S1
        refine ⟨u, N + N2, by omega, s1.trans s2, p2, r1.trans r2 (fun _ h => h) (fun _ h => h), n4, fun j h1 h2 => ?_, fun m hm => ?_⟩
        · by_cases hj : j = i
          · subst hj
            rw [m2, w1, Nat.sub_self]; · rfl
            intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
          · rw [w2 j (by omega) h2, show j - i = j - (i + 1) + 1 by omega, List.getD_cons_succ]
        · have h0 := hm _ (List.mem_singleton_self _)
          simp only at h0
          rw [m2, m1]
          · rintro rfl
            rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
          · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨t, N, hN, s1, p1, r1, S1, w1, m1⟩ := cw_turn hc n q i e k k' d st1 _ hn hq hg.1 hin hg.2.1 hg.2.2 h1 hd s hpc hro hS
        rw [if_neg hn1] at p1
        refine ⟨t, N, hN, s1, p1, r1, by omega, fun j h1 h2 => ?_, fun m hm => m1 m ?_⟩
        · obtain rfl : j = i := by omega
          rw [w1, Nat.sub_self]; rfl
        · rintro rfl
          have h0 := hm _ (List.mem_singleton_self _)
          rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega

theorem cwRun_spec (r k : Nat) (hr : r < 15) (hk : k < S2795.roundN r) : rob (712 + 8 * r + 4) = (S2795.caps r).length ∧ ∃ st ≤ 280, cwRun r k = some (S2795.digitsOf r k, st) := by
  have h := cwCheck_all r hr
  rw [cwCheck, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  have h2 := congrArg (fun l => l[k]?) h.2
  have hl : k < (S2795.words r).length := by rw [S2795.words_length r hr]; exact hk
  simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, List.getElem?_eq_getElem hl, Option.some.injEq] at h2
  have e : S2795.digitsOf r k = (S2795.words r)[k] := by rw [S2795.digitsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl
  rw [e]
  revert h2
  rcases cwRun r k with _ | ⟨ds, st⟩
  · simp
  · simp only
    split_ifs with h4
    · intro h5; exact ⟨st, h4, by rw [Option.some.inj h5]⟩
    · simp

theorem unrankCw_run {image : Image} {p : Word} (hc : CodeAt image p CODE_unrank_cw) (s : MachineState) (hpc : s.pc = p) (htp : s.getReg .x4 = 0x1000000#64) (r k : Nat)
    (hr : r < 15) (hk : k < S2795.roundN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r) (ha1 : s.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 300 ∧ cyc ≤ 300 ∧ Steps image s n cyc t ∧ Ret s t leafClob [(0x1240, 0x1260)] ∧ FDigs t r (S2795.digitsOf r k) ∧
      t.getReg .x12 = ADDR_BGS_DIGS := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  obtain ⟨hn, st, hst, hrun⟩ := cwRun_spec r k hr hk
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block hc 0 4 rfl (by decide) cwSymA cwIndA rfl rfl s (hpc.trans (BitVec.add_zero p).symm)
  replace r1 : RegsPreserved [.x5, .x6, .x16] s t1 := r1 _ rfl
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 4) := p1.trans (bv_reloc_off p _ _ _ (by simp [cwSymA.res, E.eval]))
  have e5 : t1.getReg .x5 = BitVec.ofNat 64 (RODATA_LO + (712 + 8 * r)) := by
    rw [v1]; simp only [cwSymA.res, RegFile.get, E.eval, BinOp.eval, ha0, htp]
    rw [show (3#64 : Word).toNat % 64 = 3 from rfl, bv_shl_ofNat_eq _ 3 (by decide) (by omega)]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have e16 : t1.getReg .x16 = BitVec.ofNat 64 (RODATA_LO + 832) := by
    rw [v1]; simp only [cwSymA.res, RegFile.get, E.eval, BinOp.eval, htp]; rfl
  obtain ⟨t2, s2, p2, r2, e13, m2⟩ := lbu_ro hc 4 rfl (rd := .x13) (rs := .x5) (off := 4#12) rfl (by decide) t1 p1 (fun i hi => (m1 _).trans (hro i hi)) (a := 712 + 8 * r + 4) (by omega)
    (by rw [e5]; exact bv_ofNat_add _ 4)
  have g2 : ∀ m, t2.getMem m = s.getMem m := fun m => (m2 m).trans (m1 m)
  obtain ⟨t3, s3, p3, r3, e14, m3⟩ := lbu_ro hc 5 rfl (rd := .x14) (rs := .x5) (off := 5#12) rfl (by decide) t2 p2 (fun i hi => (g2 _).trans (hro i hi)) (a := 712 + 8 * r + 5) (by omega)
    (by rw [r2 _ (by decide), e5]; exact bv_ofNat_add _ 5)
  have g3 : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (g2 m)
  obtain ⟨t4, s4, p4, r4, e15, m4⟩ := lbu_ro hc 6 rfl (rd := .x15) (rs := .x5) (off := 6#12) rfl (by decide) t3 p3 (fun i hi => (g3 _).trans (hro i hi)) (a := 712 + 8 * r + 6) (by omega)
    (by rw [r3 _ (by decide), r2 _ (by decide), e5]; exact bv_ofNat_add _ 6)
  have g4 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (g3 m)
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := plain_block hc 7 3 rfl (by decide) cwSymB cwIndB rfl rfl t4 p4
  replace r5 : RegsPreserved [.x15, .x16, .x17] t4 t5 := r5 _ rfl
  replace p5 : t5.pc = p + BitVec.ofNat 64 (4 * 10) := p5.trans (bv_reloc_off p _ _ _ (by simp [cwSymB.res, E.eval]))
  have r04 : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s t5 :=
    (((r1.trans r2 (c := [.x5, .x6, .x13, .x14, .x15, .x16, .x17]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5
      (fun _ h => h) (by decide)
  have e16_5 : t5.getReg .x16 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * (rob (712 + 8 * r + 6) + 0))) := by
    rw [v5]; simp only [cwSymB.res, RegFile.get, E.eval, BinOp.eval]
    rw [r4 .x16 (by decide), r3 .x16 (by decide), r2 .x16 (by decide), e16, e15,
      show (5#64 : Word).toNat % 64 = 5 from rfl, bv_shl_ofNat_eq _ 5 (by decide) (by have := rob_lt (712 + 8 * r + 6); omega), bv_ofNat_add]
    congr 1; omega
  have e17_5 : t5.getReg .x17 = BitVec.ofNat 64 (0x1240 + 8 * 0) := by
    rw [v5]; simp only [cwSymB.res, RegFile.get, E.eval]
    rw [r4 .x12 (by decide), r3 .x12 (by decide), r2 .x12 (by decide), r1 .x12 (by decide), ha2]
  have hS : CwSt t5 (rob (712 + 8 * r + 4)) (rob (712 + 8 * r + 6)) 0 (rob (712 + 8 * r + 5)) k :=
    ⟨(r04 _ (by decide)).trans ha1, by rw [r5 _ (by decide), r4 _ (by decide), r3 _ (by decide), e13, Nat.sub_zero],
      by rw [r5 _ (by decide), r4 _ (by decide), e14], e16_5, e17_5⟩
  have hpos : 0 < (S2795.caps r).length := by unfold S2795.caps; split_ifs <;> simp
  obtain ⟨t6, N, hN, s6, p6, r6, hn4, w6, m6⟩ := cw_out hc r _ _ (rob_lt _) (rob_lt _) 4 0 _ k _ st hrun (by omega) t5 p5 (fun i hi => (m5 _).trans ((g4 _).trans (hro i hi))) hS
  have s7 := Steps.of_ret hc 24 rfl t6 p6
  have r07 : RegsPreserved leafClob s t6 := r04.trans r6 (by decide) (by decide)
  refine ⟨_, _, _, ?_, ?_, (((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7, ⟨?_, fun r hr => MachineState.getReg_setPC.trans (r07 r hr), fun m hm => ?_⟩, fun d hd => ?_,
    MachineState.getReg_setPC.trans (((r6 .x12 (by decide)).trans (r04 .x12 (by decide))).trans ha2)⟩
  · simp only [cwSymA.res, cwSymB.res]; omega
  · simp only [cwSymA.res, cwSymB.res]; omega
  · change t6.getReg .x1 &&& ~~~1#64 = _
    rw [r07 _ (by decide)]
  · exact (m6 m hm).trans ((m5 m).trans (g4 m))
  · have h := w6 d (by omega) (by omega)
    rw [← bv_ofNat_add, Nat.sub_zero] at h
    exact h

end ShrincsGolfCandidate.S2769.Machine.Dig
