import ShrincsGolfCandidate.Match.Machine.UnpackHead

/-! # Lane U: chain values (instructions 101 to 131) -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-! ### Digit bounds -/

theorem smallRad_le : ∀ i < 185, 0 < smallRad.getD i 0 ∧ (14 ≤ i → smallRad.getD i 0 ≤ 512) ∧ (16 ≤ i → smallRad.getD i 0 ≤ 155) ∧ smallRad.getD i 0 < 2 ^ 24 := by decide +kernel
theorem dig_lt (N : Nat) {i : Nat} (h : i < 185) : dig N i < smallRad.getD i 0 := Nat.mod_lt _ (smallRad_le i h).1

/-! ### Expected words -/

/-- Bit 120 of slots 128 to 132: three bits behind the stream, then digit 14. -/
def bitT (_sig : Sig) (N : Nat) : Nat := dig N 14
theorem bitT_lt (sig : Sig) (N : Nat) : bitT sig N < 2 ^ 64 := by
  have h2 := dig_lt N (i := 14) (by decide)
  have h3 := (smallRad_le 14 (by decide)).2.1 (by decide)
  unfold bitT; omega
/-- Word that holds bit 120 of slot `i` as its lowest bit. -/
def bitW (sig : Sig) (N i : Nat) : Nat := if i < 64 then byt sig 2583 8 / 2 ^ i else if i < 128 then byt sig 2591 8 / 2 ^ (i - 64) else bitT sig N / 2 ^ (i - 128)
/-- Second word of slot `i`. -/
def slot1 (sig : Sig) (N i : Nat) : Nat := byt sig (15 * i) 15 / 2 ^ 64 + bitW sig N i % 2 * 2 ^ 56 + dig N (16 + i) * 2 ^ 57
/-- Third word of slot `i`. -/
def slot2 (N i : Nat) : Nat := dig N (16 + i) / 2 ^ 7

/-- Slots `0 .. k - 1` are in memory. -/
def Slots (t : MachineState) (sig : Sig) (N k : Nat) : Prop := ∀ i < k,
  t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i)) = BitVec.ofNat 64 (byt sig (15 * i) 15 % 2 ^ 64) ∧
  t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + 8)) = BitVec.ofNat 64 (slot1 sig N i) ∧ t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + 16)) = BitVec.ofNat 64 (slot2 N i)

theorem Slots.keep {t u : MachineState} {sig : Sig} {N k : Nat} (h : Slots t sig N k) (hk : k ≤ 133) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, r.2 ≤ 0x2000 ∨ 0x2000 + 32 * k ≤ r.1) : Slots u sig N k := fun i hi => by
  have key : ∀ j < 24, u.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + j)) = t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + j)) := fun j hj =>
    hm _ fun r hr => by have := hrs r hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have h0 := key 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, key 8 (by decide), key 16 (by decide)]
  exact h i hi

/-- Salt and counters are in memory. -/
structure Hd (t : MachineState) (sig : Sig) (N : Nat) : Prop where
  r0 : t.getMem 0x1060#64 = BitVec.ofNat 64 (byt sig 2572 8)
  r1 : t.getMem 0x1068#64 = BitVec.ofNat 64 (byt sig 2580 3 + dig N 15 * 2 ^ 24)
  ctr : ∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (dig N l)

theorem Hd.keep {t u : MachineState} {sig : Sig} {N : Nat} (h : Hd t sig N) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, 0x1090 ≤ r.1) : Hd u sig N where
  r0 := (hm _ fun r hr => .inl (lt_of_lt_of_le (by decide) (hrs r hr))).trans h.r0
  r1 := (hm _ fun r hr => .inl (lt_of_lt_of_le (by decide) (hrs r hr))).trans h.r1
  ctr l hl := (hm _ fun r hr => by have := hrs r hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega).trans (h.ctr l hl)

/-! ### One slot -/

structure SlotI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  s0 : t.getReg .x8 = BitVec.ofNat 64 (80 + 15 * k)
  s3 : t.getReg .x19 = 0x1a00#64
  s4 : t.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * k)
  digs : Digs t N 185
  slots : Slots t sig N k
  hd : Hd t sig N

theorem SlotI.next {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} {s t : MachineState} (h : SlotI s0 sp sig N k s)
    (hk : k < 133) {clob : List Reg} (hr : RegsPreserved clob s t) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob) ∧ Reg.x19 ∉ clob)
    (h8 : t.getReg .x8 = BitVec.ofNat 64 (80 + 15 * k + 15)) (h20 : t.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * k + 32))
    (hm : MemEqOutside [(0x2000 + 32 * k, 0x2000 + 32 * k + 24)] s t)
    (h0 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k)) = BitVec.ofNat 64 (byt sig (15 * k) 15 % 2 ^ 64))
    (h1 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k + 8)) = BitVec.ofNat 64 (slot1 sig N k))
    (h2 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k + 16)) = BitVec.ofNat 64 (slot2 N k)) : SlotI s0 sp sig N (k + 1) t where
  fr := h.fr.next hsp hr hc.1 hm (by simp only [List.mem_singleton, forall_eq]; omega)
  s0 := by rw [h8]; congr 1
  s3 := (hr _ hc.2).trans h.s3
  s4 := by rw [h20]; congr 1
  digs := h.digs.keep le_rfl hm (by simp only [List.mem_singleton, forall_eq]; omega)
  slots i hi := by
    by_cases hik : i = k
    · subst hik; exact ⟨h0, h1, h2⟩
    · exact (h.slots.keep (by omega) hm (by simp)) i (by omega)
  hd := h.hd.keep hm (by simp only [List.mem_singleton, forall_eq]; omega)

/-- Three stores of one slot. -/
theorem slot_stores {t u : MachineState} {p : Nat} {a b c : Word} (hp : p < 2 ^ 63) (hm : ∀ x, u.getMem x =
      if x = BitVec.ofNat 64 (p + 16) then c else if x = BitVec.ofNat 64 (p + 8) then b else if x = BitVec.ofNat 64 p then a else t.getMem x) :
    MemEqOutside [(p, p + 24)] t u ∧ u.getMem (BitVec.ofNat 64 p) = a ∧ u.getMem (BitVec.ofNat 64 (p + 8)) = b ∧ u.getMem (BitVec.ofNat 64 (p + 16)) = c := by
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · have := hx _ List.mem_cons_self
    have hne : ∀ j < 24, x ≠ BitVec.ofNat 64 (p + j) := by
      rintro j hj rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
  · rw [hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hm, if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hm, if_pos rfl]

/-! ### Chain values: 59 to 83 -/

shrincs_block cA := symRun {} (ucut 58 1) (PU 58) 29
shrincs_block cB := symRun {} (ucut 59 3) (PU 59) 29
shrincs_block cC := symRun {} (ucut 62 3) (PU 62) 29
shrincs_block cD := symRun {} (ucut 65 2) (PU 65) 29
shrincs_block cG := symRun {} (ucut 68 15) (PU 68) 29

structure ChainI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop extends SlotI s0 sp sig N k t where
  pc : t.pc = PU (if k < 133 then 58 else 83)
  s1 : t.getReg .x9 = BitVec.ofNat 64 k
  s2 : t.getReg .x18 = 133#64
  s5 : t.getReg .x21 = BitVec.ofNat 64 (bitT sig N)
  s6 : t.getReg .x22 = 2663#64
  s7 : t.getReg .x23 = BitVec.ofNat 64 (0x1a00 + 8 * (16 + k))

theorem sub_imm (a k : Nat) (hk : k ≤ a) (ha : a < 2 ^ 64) : BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (a - k) := by
  rw [bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt ha]; exact hk), bv_ofNat_toNat_of_lt ha]

theorem srl_num (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 64) : BitVec.ofNat 64 x >>> ((BitVec.ofNat 64 k).toNat % 64) = BitVec.ofNat 64 (x / 2 ^ k) := by
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk, bv_shr_ofNat_eq _ _ hx]

theorem byt_lo8 (sig : Sig) (j : Nat) : byt sig j 8 = byt sig j 15 % 2 ^ 64 := by
  have h := byt_sub sig j 15 0 8 (by decide)
  simpa using h

theorem byt_hi7 (sig : Sig) (j : Nat) : byt sig (j + 8) 7 = byt sig j 15 / 2 ^ 64 := by
  have h := byt_sub sig j 15 8 7 (by decide)
  have hlt := byt_lt sig j 15
  have hq : byt sig j 15 / 2 ^ 64 < 2 ^ 56 := by omega
  rw [h, show 8 * 8 = 64 from rfl, show 8 * 7 = 56 from rfl, Nat.mod_eq_of_lt hq]

theorem mid_byte_eq {t : MachineState} {sig : Sig} (h : readBuffer t 80 S_BYTES = sig) (j : Nat) (hj : j < S_BYTES) :
    (t.getByte (BitVec.ofNat 64 (80 + j))).zeroExtend 64 = BitVec.ofNat 64 (byt sig j 1) := by
  have hb : (t.getByte (BitVec.ofNat 64 (80 + j))).toNat = byt sig j 1 := by
    rw [byt, ← rb_num h j 1 (by unfold S_BYTES at hj; omega)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
    by_cases hi : i < 8
    · rw [readBuffer_getLsbD t (80 + j) 1 i hi, show 80 + j + i / 8 = 80 + j by omega, Nat.mod_eq_of_lt hi]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hb, BitVec.toNat_ofNat]

theorem mid_bit_eq (sig : Sig) (N k : Nat) (hk : k < 128) :
    (byt sig (2583 + k / 8) 1 / 2 ^ (k % 8)) % 2 = bitW sig N k % 2 := by
  have hlt1 : (byt sig (2583 + k / 8) 1 / 2 ^ (k % 8)) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hlt2 : bitW sig N k % 2 < 2 := Nat.mod_lt _ (by decide)
  have htb : ∀ j n i, i < 8 * n → (byt sig j n).testBit i = sig.getLsbD (8 * j + i) := fun j n i hi => by
    rw [byt, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow, ← BitVec.testBit_toNat, Nat.add_comm]
  have hd : decide ((byt sig (2583 + k / 8) 1 / 2 ^ (k % 8)) % 2 = 1) = decide (bitW sig N k % 2 = 1) := by
    rw [← Nat.testBit_eq_decide_div_mod_eq, htb (2583 + k / 8) 1 (k % 8) (by omega)]
    unfold bitW
    by_cases h64 : k < 64
    · rw [if_pos h64, ← Nat.testBit_eq_decide_div_mod_eq, htb 2583 8 k (by omega)]; congr 1; omega
    · rw [if_neg h64, if_pos hk, ← Nat.testBit_eq_decide_div_mod_eq, htb 2591 8 (k - 64) (by omega)]; congr 1; omega
  by_cases ha : (byt sig (2583 + k / 8) 1 / 2 ^ (k % 8)) % 2 = 1 <;>
    by_cases hb : bitW sig N k % 2 = 1 <;> simp_all

/-- Choice of the byte/word with bit 120 (`63..68 -> 69`). -/
theorem bit_sel (sig : Sig) (N k : Nat) (hk : k < 133) (s : MachineState) (hpc : s.pc = PU 62)
    (hraw : readBuffer s 80 S_BYTES = sig) (h9 : s.getReg .x9 = BitVec.ofNat 64 k)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (bitT sig N)) (h22 : s.getReg .x22 = 2663#64) :
    ∃ t v6, Go 6 s t ∧ t.pc = PU 68 ∧ v6 < 2 ^ 64 ∧ t.getReg .x6 = BitVec.ofNat 64 v6 ∧
      (v6 / 2 ^ (k % 8)) % 2 = bitW sig N k % 2 ∧ RegsPreserved [.x5, .x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have b5 := bitT_lt sig N
  have g1 := go_sym cC 3 (by decide) (by decide) s hpc (by simp [Result.obligs, cC.res, Oblig.all])
  have hm1 : ∀ a, (cC.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have k1 : RegsPreserved [.x5, .x6] s (cC.res.toState s) := SymState.regsPreserved (by decide) s _
  have v6_1 : (cC.res.toState s).getReg .x6 = BitVec.ofNat 64 (bitT sig N) := by
    simp only [Result.toState_getReg, cC.res, RegFile.get, E.eval, BinOp.eval, h21]
  have hu : (BitVec.ofNat 64 k).ult 128#64 = decide (k < 128) := onat_ult (by omega) (by decide)
  have p1 : (cC.res.toState s).pc = PU (if k < 128 then 65 else 68) := by
    simp only [Result.toState_pc, cC.res, E.eval, CmpOp.eval, h9, hu]
    by_cases h : k < 128 <;> simp only [h] <;> rfl
  generalize cC.res.toState s = t1 at *
  by_cases c1 : k < 128
  · rw [if_pos c1] at p1
    have e9 : t1.getReg .x9 = BitVec.ofNat 64 k := (k1 .x9 (by decide)).trans h9
    have e22 : t1.getReg .x22 = 2663#64 := (k1 .x22 (by decide)).trans h22
    have g2 := go_sym cD 2 (by decide) (by decide) t1 p1 (by simp [Result.obligs, cD.res, Oblig.all])
    have k2 : RegsPreserved [.x5] t1 (cD.res.toState t1) := SymState.regsPreserved (by decide) t1 _
    have hm2 : ∀ a, (cD.res.toState t1).getMem a = t1.getMem a := fun _ => rfl
    have e5 : (cD.res.toState t1).getReg .x5 = BitVec.ofNat 64 (2663 + k / 8) := by
      simp only [Result.toState_getReg, cD.res, RegFile.get, E.eval, BinOp.eval, e9, e22]
      rw [show (3#64 : Word).toNat % 64 = 3 from rfl, bv_shr_ofNat_eq k 3 (by omega), show 2 ^ 3 = 8 from rfl,
          show (2663#64 : Word) = BitVec.ofNat 64 2663 from rfl, bv_ofNat_add]
    have p2 : (cD.res.toState t1).pc = PU 67 := rfl
    generalize cD.res.toState t1 = t2 at *
    have hf : fetch verifyImage t2 = some (.base (.LBU .x6 .x5 0#12)) := by
      have hp2 : t2.pc = VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 67) := by rw [p2]; rfl
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 67 0x0002c303#32 rfl t2 hp2]; rfl
    have haddr : t2.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (2663 + k / 8) := by rw [e5]; simp [signExtend12]
    have hval : accessValid (t2.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstLbu := Steps.of_lbu hf hval
    have g3 : Go 1 t2 _ := ⟨1, 1, le_rfl, le_rfl, hstLbu⟩
    have hm12 : ∀ a, t2.getMem a = s.getMem a := fun a => (hm2 a).trans (hm1 a)
    have hraw2 : readBuffer t2 80 S_BYTES = sig := by
      rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
      rw [readBuffer_getLsbD t2 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]; unfold MachineState.getByte; rw [hm12]
    refine ⟨_, byt sig (2583 + k / 8) 1, ((g1.trans g2).trans g3).mono (by decide), ?_, lt_trans (byt_lt sig _ 1) (by decide), ?_,
      mid_bit_eq sig N k c1, (k1.trans k2 (fun _ h => h) (by decide)).trans (fun r hr => by
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; decide))]) (fun _ h => h) (fun _ h => h),
      fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm12]⟩
    · change t2.pc + 4#64 = PU 68; rw [p2]; rfl
    · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr,
          show 2663 + k / 8 = 80 + (2583 + k / 8) by omega]
      exact mid_byte_eq hraw2 (2583 + k / 8) (by unfold S_BYTES; omega)
  · rw [if_neg c1] at p1
    refine ⟨t1, bitT sig N, g1.mono (by decide), p1, b5, v6_1, ?_, k1, hm1⟩
    unfold bitW
    rw [if_neg (by omega), if_neg c1, show k % 8 = k - 128 by omega]

theorem chain_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 133) (s : MachineState)
    (h : ChainI s0 sp sig N k s) : ∃ t, Go 124 s t ∧ ChainI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g1 := go_sym cA 1 (by decide) (by decide) s hpc (by simp [Result.obligs, cA.res, Oblig.all])
  have k1 : RegsPreserved [.x1] s (cA.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (cA.res.toState s).getMem a = s.getMem a := fun a => rfl
  have f1 := h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have e1 : (cA.res.toState s).getReg .x1 = PU 59 := rfl
  have e8 : (cA.res.toState s).getReg .x8 = BitVec.ofNat 64 (80 + 15 * k) := h.s0
  have p1 : (cA.res.toState s).pc = VF_PC_load_le_bytes := rfl
  generalize cA.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, w8_2, k2, m2⟩ := call_load8_r3 t1 p1 sig f1.raw _ (by omega) e8
  rw [e1] at p2
  rw [show 80 + 15 * k - 80 = 15 * k by omega, byt_lo8] at v2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28] s t2 := k1.trans k2 (by decide) (by decide)
  have m12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have h20_2 := (k12 .x20 (by decide)).trans h.s4
  have g3 := go_sym cB 3 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, cB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h20_2, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  have k3 : RegsPreserved [.x1, .x11] t2 (cB.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m3 : ∀ x, (cB.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x2000 + 32 * k) then BitVec.ofNat 64 (byt sig (15 * k) 15 % 2 ^ 64) else t2.getMem x := fun x => by
    simp only [Result.toState_getMem, cB.res, memEval, Addr.eval, E.eval, h20_2, v2, BitVec.add_zero]
  have f3 := (h.fr.next hsp k12 (by decide) (rs := []) (fun a _ => m12 a) (by simp)).next hsp k3 (by decide) (store_frame m3 (by omega)) (by simp only [List.mem_singleton, forall_eq]; omega)
  have e1_3 : (cB.res.toState t2).getReg .x1 = PU 62 := rfl
  have e8_3 : (cB.res.toState t2).getReg .x8 = BitVec.ofNat 64 (80 + 15 * k + 8) := (k3 .x8 (by decide)).trans w8_2
  have e11_3 : (cB.res.toState t2).getReg .x11 = BitVec.ofNat 64 7 := rfl
  have p3 : (cB.res.toState t2).pc = VF_PC_load_le_bytes + 4#64 := rfl
  generalize cB.res.toState t2 = t3 at *
  obtain ⟨t4, g4, p4, v4, w8_4, k4, m4⟩ := call_llb_r3 t3 p3 sig f3.raw _ 7 (by decide) (by decide) (by omega) e8_3 e11_3
  rw [e1_3] at p4
  rw [show 80 + 15 * k + 8 - 80 = 15 * k + 8 by omega, byt_hi7] at v4
  have k14 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28] s t4 := (k12.trans k3 (fun _ h => h) (by decide)).trans k4 (fun _ h => h) (by decide)
  have hraw4 : readBuffer t4 80 S_BYTES = sig := by
    rw [← f3.raw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD t4 80 S_BYTES b hb, readBuffer_getLsbD t3 80 S_BYTES b hb]; unfold MachineState.getByte; rw [m4]
  obtain ⟨t5, v6, g5, p5, hv6lt, h6_5, hbit5, k5, m5⟩ := bit_sel sig N k hk t4 p4 hraw4 ((k14 _ (by decide)).trans h.s1)
    ((k14 _ (by decide)).trans h.s5) ((k14 _ (by decide)).trans h.s6)
  have k15 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28] s t5 := k14.trans k5 (fun _ h => h) (by decide)
  have h8 := (k5 .x8 (by decide)).trans w8_4
  have h9 := (k15 .x9 (by decide)).trans h.s1
  have h10 := (k5 .x10 (by decide)).trans v4
  have h18 := (k15 .x18 (by decide)).trans h.s2
  have h20 := (k15 .x20 (by decide)).trans h.s4
  have h23 := (k15 .x23 (by decide)).trans h.s7
  have hd : t5.getMem (BitVec.ofNat 64 (0x1a00 + 8 * (16 + k))) = BitVec.ofNat 64 (dig N (16 + k)) := by
    rw [m5, m4, m3, if_neg (by rw [onat_inj] <;> omega), m12, h.digs _ (by omega)]
  have g6 := go_sym cG 15 (by decide) (by decide) t5 p5 (by
    simp only [Result.obligs, cG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h23, h20, bv_ofNat_add, BitVec.add_zero, and_true]
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> omega)
  have hL := byt_lt sig (15 * k) 15
  have hD := dig_lt N (i := 16 + k) (by omega)
  have hD' := (smallRad_le (16 + k) (by omega)).2.2.1 (by omega)
  have hA : byt sig (15 * k) 15 / 2 ^ 64 < 2 ^ 56 := by omega
  have h7_eq : BitVec.ofNat 64 k &&& 7#64 = BitVec.ofNat 64 (k % 8) := by
    rw [show (7#64 : Word) = BitVec.ofNat 64 (2 ^ 3 - 1) from rfl, bv_and_mask_eq _ 3 (by decide), bv_ofNat_toNat_of_lt (by omega)]; rfl
  have eb : (BitVec.ofNat 64 v6 >>> ((BitVec.ofNat 64 k &&& 7#64).toNat % 64)) &&& 1#64 = BitVec.ofNat 64 (bitW sig N k % 2) := by
    rw [h7_eq, srl_num _ _ hv6lt (by omega), show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, bv_and_mask_eq _ 1 (by decide),
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hv6lt), pow_one, hbit5]
  have e2 : (BitVec.ofNat 64 (byt sig (15 * k) 15 / 2 ^ 64) ||| BitVec.ofNat 64 (bitW sig N k % 2) <<< 56) ||| BitVec.ofNat 64 (dig N (16 + k)) <<< 57 =
      BitVec.ofNat 64 (slot1 sig N k) := by
    rw [or_glue hA (by decide), or_glue (by omega) (by decide), slot1]
  have e3 : BitVec.ofNat 64 (dig N (16 + k)) >>> 7 = BitVec.ofNat 64 (slot2 N k) := by
    rw [bv_shr_ofNat_eq _ _ (by omega), slot2]
  have m6 : ∀ x, (cG.res.toState t5).getMem x = if x = BitVec.ofNat 64 (0x2000 + 32 * k + 16) then BitVec.ofNat 64 (slot2 N k) else
      if x = BitVec.ofNat 64 (0x2000 + 32 * k + 8) then BitVec.ofNat 64 (slot1 sig N k) else
      if x = BitVec.ofNat 64 (0x2000 + 32 * k) then BitVec.ofNat 64 (byt sig (15 * k) 15 % 2 ^ 64) else s.getMem x := fun x => by
    rw [← m12 x, ← m3 x, ← m4 x, ← m5 x, ← e2, ← e3, ← eb]
    simp only [Result.toState_getMem, cG.res, memEval, Addr.eval, E.eval, BinOp.eval, h23, h20, hd, h6_5, h9, h10, bv_ofNat_add, BitVec.add_zero]
    rfl
  obtain ⟨m, q0, q1, q2⟩ := slot_stores (by omega) m6
  have k6 : RegsPreserved [.x6, .x7, .x9, .x10, .x20, .x23, .x28, .x29] t5 (cG.res.toState t5) := SymState.regsPreserved (by decide) t5 _
  have k16 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x20, .x23, .x28, .x29] s (cG.res.toState t5) := k15.trans k6 (by decide) (by decide)
  have hu : (BitVec.ofNat 64 (k + 1)).ult 133#64 = decide (k + 1 < 133) := onat_ult (by omega) (by decide)
  refine ⟨_, (((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).mono (by decide), h.toSlotI.next hsp (by omega) k16 (by decide) ?_ ?_ m q0 q1 q2, ?_, ?_,
    (k16 _ (by decide)).trans h.s2, (k16 _ (by decide)).trans h.s5, (k16 _ (by decide)).trans h.s6, ?_⟩
  · rw [(k6 .x8 (by decide)).trans h8]
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h20, bv_ofNat_add]
  · simp only [Result.toState_pc, cG.res, E.eval, CmpOp.eval, BinOp.eval, h9, h18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 133 <;> simp only [h] <;> rfl
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h9, bv_ofNat_add]
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h23, bv_ofNat_add]; congr 1

/-- The loop. -/
theorem slots_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : ChainI s0 sp sig N 0 s) : ∃ t, Go 16492 s t ∧ ChainI s0 sp sig N 133 t :=
  Go.loop (n := 133) (a := 124) (fun _ hi s hs => chain_step hsp hi s hs) h

end ShrincsGolfCandidate.S2769.Machine.UnpackU
