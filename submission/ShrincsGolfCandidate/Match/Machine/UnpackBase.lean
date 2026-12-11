import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.S2795.Machine.DivLimbs
import ShrincsGolfCandidate.S2795.Machine.WindowReader
import ShrincsGolfCandidate.Match.Bind2Codec

/-! # Lane U: bounded runs, loops, the frame of `unpack_sig`, and its R3 calls -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Bounded runs -/

/-- `verify` runs from `s` to `t` in at most `n` steps and `n` cycles. -/
def Go (n : Nat) (s t : MachineState) : Prop := ∃ k c, k ≤ n ∧ c ≤ n ∧ Steps verifyImage s k c t

theorem Go.refl (s : MachineState) : Go 0 s s := ⟨0, 0, le_rfl, le_rfl, Steps.refl _⟩
theorem Go.trans {a b : Nat} {s t u : MachineState} (h : Go a s t) (h' : Go b t u) : Go (a + b) s u := by
  obtain ⟨k, c, h1, h2, h3⟩ := h
  obtain ⟨k', c', h1', h2', h3'⟩ := h'
  exact ⟨k + k', c + c', by omega, by omega, h3.trans h3'⟩
theorem Go.mono {a b : Nat} {s t : MachineState} (h : Go a s t) (hab : a ≤ b) : Go b s t := by
  obtain ⟨k, c, h1, h2, h3⟩ := h
  exact ⟨k, c, by omega, by omega, h3⟩

/-- A loop of `n` rounds of cost at most `a`. -/
theorem Go.loop {I : Nat → MachineState → Prop} {n a : Nat} (hstep : ∀ i < n, ∀ s, I i s → ∃ t, Go a s t ∧ I (i + 1) t) {s : MachineState} (h0 : I 0 s) :
    ∃ t, Go (n * a) s t ∧ I n t := by
  have : ∀ m ≤ n, ∃ t, Go (m * a) s t ∧ I m t := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨s, (Go.refl s).mono (by omega), h0⟩
    | succ m ih =>
      intro hm
      obtain ⟨t, h1, h2⟩ := ih (by omega)
      obtain ⟨u, h3, h4⟩ := hstep m (by omega) t h2
      exact ⟨u, (h1.trans h3).mono (by rw [Nat.succ_mul]), h4⟩
  exact this n le_rfl

/-- Address of instruction `k` of `unpack_sig` (0-indexed, len 107 at `0x16a8`). -/
abbrev PU (k : Nat) : Word := BitVec.ofNat 64 (0x16a8 + 4 * k)
abbrev ucut (k len : Nat) : List (BitVec 32) := (CODE_unpack_sig.drop k).take len

theorem codeU (k len : Nat) (h : k + len ≤ 107) : CodeAt verifyImage (PU k) (ucut k len) := by
  have hlen : CODE_unpack_sig.length = 107 := by decide +kernel
  have h1 := CodeAt.sub codeAt_VF_unpack_sig k len (by omega)
  have h2 : VF_PC_unpack_sig + BitVec.ofNat 64 (4 * k) = PU k := by
    rw [show VF_PC_unpack_sig = BitVec.ofNat 64 0x16a8 from rfl, bv_ofNat_add]
  rwa [h2] at h1

theorem go_sym {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg (ucut k len) (PU k) fuel = some r)
    (n : Nat) (h : k + len ≤ 107) (hn : r.steps ≤ n ∧ r.cycles ≤ n) (s : MachineState) (hpc : s.pc = PU k) (hobl : r.obligs s) : Go n s (r.toState s) :=
  ⟨_, _, hn.1, hn.2, symRun_sound hrun (codeU k len h) s hpc hobl⟩

/-! ### Words -/

theorem onat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this
  · rintro rfl; rfl

theorem onat_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [bv_ult_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem valid8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true := accessValid_of_align8 h8 hhi

/-- Glue a low part and a shifted high part. -/
theorem or_glue {a b k : Nat} (ha : a < 2 ^ k) (hk : k < 64) : BitVec.ofNat 64 a ||| BitVec.ofNat 64 b <<< k = BitVec.ofNat 64 (a + b * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have ha' : a < 2 ^ 64 := lt_trans ha (Nat.pow_lt_pow_right (by decide) hk)
  have h1 := nat_lor_eq_add_of_shift (b := b) ha
  have h2 : (BitVec.ofNat 64 b <<< k) = BitVec.ofNat 64 (b * 2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rw [h2, ← BitVec.ofNat_or, ← h1, Nat.shiftLeft_eq]

/-! ### The frame -/

/-- Work memory that `unpack_sig` writes, without its stack. -/
def wrk : List (Nat × Nat) := [(0x1060, 0x1070), (0x1090, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0)]

/-- What stays true from the prologue to the epilogue: signature, radices, slot 0 of the frame (never written), frame. -/
structure Fr (s0 : MachineState) (sp : Nat) (sig : Sig) (t : MachineState) : Prop where
  raw : readBuffer t 80 S_BYTES = sig
  ro : ∀ k < 17, t.getMem (BitVec.ofNat 64 (RO_HEAD + 8 * k)) = BitVec.ofNat 64 (smallRad.getD k 0)
  spv : t.getReg .x2 = BitVec.ofNat 64 sp
  ra : t.getMem (BitVec.ofNat 64 sp) = s0.getMem (BitVec.ofNat 64 sp)
  gp : t.getReg .x3 = 0x1000#64
  tp : t.getReg .x4 = 0x1000000#64
  mem : MemEqOutside (wrk ++ [(sp - 80, sp)]) s0 t

theorem Fr.next {s0 t u : MachineState} {sp : Nat} {sig : Sig} (h : Fr s0 sp sig t) (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {clob : List Reg}
    (hr : RegsPreserved clob t u) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob)) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, (0x1060 ≤ r.1 ∧ r.2 ≤ 0x1070 ∨ 0x1090 ≤ r.1 ∧ r.2 ≤ 0x10e0) ∨ 0x1800 ≤ r.1 ∧ r.2 ≤ 0x1fc8 ∨ 0x2000 ≤ r.1 ∧ r.2 ≤ 0x30a0) : Fr s0 sp sig u where
  raw := by
    rw [← h.raw]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD u 80 S_BYTES b hb, readBuffer_getLsbD t 80 S_BYTES b hb]
    unfold MachineState.getByte
    have hb' : b < 8 * 2758 := hb
    rw [hm _ fun r hr => by
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
      have := hrs r hr; omega]
  ro k hk := by
    rw [← h.ro k hk]
    refine hm _ fun r hr => ?_
    have := hrs r hr
    rw [bv_ofNat_toNat_of_lt (by unfold RO_HEAD; omega)]
    unfold RO_HEAD; omega
  spv := (hr _ hc.1).trans h.spv
  ra := by
    rw [← h.ra]
    refine hm _ fun r hr => ?_
    have := hrs r hr
    rw [bv_ofNat_toNat_of_lt hsp.2]; omega
  gp := (hr _ hc.2.1).trans h.gp
  tp := (hr _ hc.2.2).trans h.tp
  mem a ha := by
    rw [← h.mem a ha]
    refine hm a fun r hr => ?_
    have := hrs r hr
    have h1a := ha (0x1060, 0x1070) (by simp [wrk])
    have h1b := ha (0x1090, 0x10e0) (by simp [wrk])
    have h2 := ha (0x1800, 0x1fc8) (by simp [wrk])
    have h3 := ha (0x2000, 0x30a0) (by simp [wrk])
    omega

/-! ### Bytes of the signature -/

theorem rb_num {t : MachineState} {sig : Sig} (h : readBuffer t 80 S_BYTES = sig) (j n : Nat) (hj : j + n ≤ 2758) :
    (readBuffer t (80 + j) n).toNat = sig.toNat / 2 ^ (8 * j) % 2 ^ (8 * n) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.testBit_toNat]
  by_cases hi : i < 8 * n
  · rw [← h, readBuffer_getLsbD t (80 + j) n i hi, readBuffer_getLsbD t 80 S_BYTES (i + 8 * j) (by show _ < 8 * 2758; omega), decide_eq_true hi, Bool.true_and,
      show 80 + (i + 8 * j) / 8 = 80 + j + i / 8 by omega, show (i + 8 * j) % 8 = i % 8 by omega]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false hi, Bool.false_and]

/-- `n` bytes of the signature from byte `j` on. -/
def byt (sig : Sig) (j n : Nat) : Nat := sig.toNat / 2 ^ (8 * j) % 2 ^ (8 * n)
theorem byt_lt (sig : Sig) (j n : Nat) : byt sig j n < 2 ^ (8 * n) := Nat.mod_lt _ (by positivity)

/-! ### R3 `load_le_bytes` (11 words: `+0 = load8`, `+4 = load_le`, advances `x8`) -/

private def r3Llb0    : List (BitVec 32) := CODE_load_le_bytes.take 1
private def r3LlbInit : List (BitVec 32) := (CODE_load_le_bytes.drop 1).take 3
private def r3LlbBody : List (BitVec 32) := (CODE_load_le_bytes.drop 5).take 5

shrincs_block r3Llb0Sym    := symRun {} r3Llb0    0x1000#64 4
shrincs_block r3LlbInitSym := symRun {} r3LlbInit 0x1000#64 6
shrincs_block r3LlbBodySym := symRun {} r3LlbBody 0x1000#64 8

def llbR3Clob : List Reg := [.x6, .x7, .x8, .x10, .x28]
def load8R3Clob : List Reg := [.x6, .x7, .x8, .x10, .x11, .x28]

private theorem r3_byte_zeroExtend (b : BitVec 8) : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem r3_or_byte_shift {acc : Nat} {b : BitVec 8} {k : Nat} (hacc : acc < 2 ^ (8 * k)) (hk : k < 8) :
    BitVec.ofNat 64 acc ||| (b.zeroExtend 64 <<< (8 * k)) = BitVec.ofNat 64 (acc + b.toNat * 2 ^ (8 * k)) := by
  rw [r3_byte_zeroExtend]
  have hlt : b.toNat * 2 ^ (8 * k) < 2 ^ 64 := by
    have h1 : b.toNat * 2 ^ (8 * k) < 2 ^ 8 * 2 ^ (8 * k) := Nat.mul_lt_mul_of_pos_right b.isLt (Nat.pow_pos (by decide))
    have h2 : (2 : Nat) ^ 8 * 2 ^ (8 * k) ≤ 2 ^ 64 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le h1 h2
  exact bv_or_shift_eq_add hacc (by omega) hlt

private theorem r3_sum_lt (s : MachineState) (base n : Nat) :
    ∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i) < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hb : (s.getByte (BitVec.ofNat 64 (base + k))).toNat ≤ 2 ^ 8 - 1 := Nat.le_pred_of_lt (BitVec.isLt _)
    have hmul : (s.getByte (BitVec.ofNat 64 (base + k))).toNat * 2 ^ (8 * k) ≤ (2 ^ 8 - 1) * 2 ^ (8 * k) := Nat.mul_le_mul_right _ hb
    have hpow : (2 : Nat) ^ (8 * (k + 1)) = 2 ^ 8 * 2 ^ (8 * k) := by rw [← pow_add]; congr 1; omega
    have hsub : (2 ^ 8 - 1) * 2 ^ (8 * k) + 1 * 2 ^ (8 * k) = 2 ^ 8 * 2 ^ (8 * k) := by rw [← Nat.add_mul]; rfl
    rw [Nat.one_mul] at hsub; omega

private theorem r3_readBuffer_eq_sum (s : MachineState) (ptr0 n : Nat) (hn8 : n ≤ 8) :
    BitVec.ofNat 64 (∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) =
      BitVec.ofNat 64 (readBuffer s ptr0 n).toNat := by
  have hlt := r3_sum_lt s ptr0 n
  have h2 : 2 ^ (8 * n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (lt_of_lt_of_le (readBuffer s ptr0 n).isLt h2)]
  apply Nat.eq_of_testBit_eq; intro b
  rw [BitVec.testBit_toNat]
  by_cases hb : b < 8 * n
  · rw [readBuffer_getLsbD s ptr0 n b hb]
    have key : ∀ m ≤ n, ∀ b < 8 * m,
        (∑ i ∈ Finset.range m, (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)).testBit b =
          (s.getByte (BitVec.ofNat 64 (ptr0 + b / 8))).getLsbD (b % 8) := by
      intro m
      induction m with
      | zero => intro _ b hb'; omega
      | succ k ih =>
        intro hk b hb'
        rw [Finset.sum_range_succ, Nat.add_comm, Nat.mul_comm,
            Nat.two_pow_add_eq_or_of_lt (r3_sum_lt s ptr0 k), Nat.testBit_or, Nat.testBit_two_pow_mul]
        by_cases hlt8 : b < 8 * k
        · rw [decide_eq_false (by omega), Bool.false_and, Bool.false_or]
          exact ih (by omega) b hlt8
        · have hd : b / 8 = k := by omega
          have hm : b - 8 * k = b % 8 := by omega
          rw [decide_eq_true (by omega), Bool.true_and, hd, hm,
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (r3_sum_lt s ptr0 k) (Nat.pow_le_pow_right (by decide) (by omega))),
              Bool.or_false, BitVec.testBit_toNat]
    exact key n le_rfl b hb
  · rw [BitVec.getLsbD_of_ge _ _ (by omega),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem r3_llb_loop (ptr0 n : Nat) (hn8 : n ≤ 8) (hmem : ptr0 + n ≤ 0x1000000) :
    ∀ (rem k : Nat), k + (rem + 1) = n → ∀ s : MachineState,
      s.pc = VF_PC_load_le_bytes + BitVec.ofNat 64 (4 * 4) →
      s.getReg .x10 = BitVec.ofNat 64 (∑ i ∈ Finset.range k, (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) →
      s.getReg .x6 = BitVec.ofNat 64 (8 * k) →
      s.getReg .x7 = BitVec.ofNat 64 (ptr0 + n) →
      s.getReg .x8 = BitVec.ofNat 64 (ptr0 + k) →
      ∃ t : MachineState,
        Steps verifyImage s (6 * (rem + 1)) (6 * (rem + 1)) t ∧
        t.pc = VF_PC_load_le_bytes + BitVec.ofNat 64 (4 * 10) ∧
        t.getReg .x10 = BitVec.ofNat 64 (∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) ∧
        t.getReg .x8 = BitVec.ofNat 64 (ptr0 + n) ∧
        RegsPreserved llbR3Clob s t ∧
        ∀ a, t.getMem a = s.getMem a := by
  intro rem
  induction rem with
  | zero =>
    intro k hkn s hpc hx10 hx6 hx7 hx8
    have hf : fetch verifyImage s = some (.base (.LBU .x28 .x8 0#12)) := by
      rw [CodeAt.fetch_at codeAt_VF_load_le_bytes 4 0x00044e03#32 rfl s hpc]; rfl
    have haddr : s.getReg .x8 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + k) := by rw [hx8]; simp [signExtend12]
    have hval : accessValid (s.getReg .x8 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstLbu := Steps.of_lbu hf hval
    set u1 := (s.setReg .x28 ((s.getByte (s.getReg .x8 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = VF_PC_load_le_bytes + BitVec.ofNat 64 (4 * 5) := by change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
    have hstB := symRun_reloc r3LlbBodySym rfl (CodeAt.sub codeAt_VF_load_le_bytes 5 5 (by decide)) u1 hu1pc (by simp [Result.obligs, r3LlbBodySym.res, Oblig.all])
    set u2 := r3LlbBodySym.res.st.toState u1 _ with hu2
    have hr1 : RegsPreserved llbR3Clob s u1 := fun r hr => by
      have hne : Reg.x28 ≠ r := fun h => hr (by subst h; decide)
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
    have hr2 : RegsPreserved llbR3Clob u1 u2 := SymState.regsPreserved rfl u1 _
    have hm1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have u1_10 : u1.getReg .x10 = s.getReg .x10 := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    have u1_6 : u1.getReg .x6 = BitVec.ofNat 64 (8 * k) := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
    have u1_7 : u1.getReg .x7 = BitVec.ofNat 64 (ptr0 + n) := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx7]
    have u1_8 : u1.getReg .x8 = BitVec.ofNat 64 (ptr0 + k) := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx8]
    have u1_28 : u1.getReg .x28 = (s.getByte (BitVec.ofNat 64 (ptr0 + k))).zeroExtend 64 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr]
    have hadd1 : BitVec.ofNat 64 (ptr0 + k) + 1#64 = BitVec.ofNat 64 (ptr0 + n) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hultF : (BitVec.ofNat 64 (ptr0 + n)).ult (BitVec.ofNat 64 (ptr0 + n)) = false := by simp [BitVec.ult]
    have hsh : (BitVec.ofNat 64 (8 * k)).toNat % 64 = 8 * k := by rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨u2, Steps.of_eq (hstLbu.trans hstB) (by simp [r3LlbBodySym.res]) (by simp [r3LlbBodySym.res]), ?_, ?_, ?_,
      hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun a => by rw [SymState.memEq_of_nil rfl, hm1]⟩
    · simp only [hu2, SymState.toState_pc, r3LlbBodySym.res, E.eval, BinOp.eval, CmpOp.eval, u1_8, u1_7, hadd1, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off _ _ _ _ rfl
    · simp only [hu2, SymState.toState_getReg, r3LlbBodySym.res, RegFile.get, E.eval, BinOp.eval, u1_10, u1_6, u1_28, hx10, hsh]
      rw [show n = k + 1 by omega, Finset.sum_range_succ]
      exact r3_or_byte_shift (r3_sum_lt s ptr0 k) (by omega)
    · simp only [hu2, SymState.toState_getReg, r3LlbBodySym.res, RegFile.get, E.eval, BinOp.eval, u1_8, hadd1]
  | succ r ih =>
    intro k hkn s hpc hx10 hx6 hx7 hx8
    have hf : fetch verifyImage s = some (.base (.LBU .x28 .x8 0#12)) := by
      rw [CodeAt.fetch_at codeAt_VF_load_le_bytes 4 0x00044e03#32 rfl s hpc]; rfl
    have haddr : s.getReg .x8 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + k) := by rw [hx8]; simp [signExtend12]
    have hval : accessValid (s.getReg .x8 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstLbu := Steps.of_lbu hf hval
    set u1 := (s.setReg .x28 ((s.getByte (s.getReg .x8 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = VF_PC_load_le_bytes + BitVec.ofNat 64 (4 * 5) := by change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
    have hstB := symRun_reloc r3LlbBodySym rfl (CodeAt.sub codeAt_VF_load_le_bytes 5 5 (by decide)) u1 hu1pc (by simp [Result.obligs, r3LlbBodySym.res, Oblig.all])
    set u2 := r3LlbBodySym.res.st.toState u1 _ with hu2
    have hr1 : RegsPreserved llbR3Clob s u1 := fun r hr => by
      have hne : Reg.x28 ≠ r := fun h => hr (by subst h; decide)
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
    have hr2 : RegsPreserved llbR3Clob u1 u2 := SymState.regsPreserved rfl u1 _
    have hm1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hm2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil rfl, hm1]
    have hbyte2 : ∀ a, u2.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hm2]
    have u1_10 : u1.getReg .x10 = s.getReg .x10 := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    have u1_6 : u1.getReg .x6 = BitVec.ofNat 64 (8 * k) := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
    have u1_7 : u1.getReg .x7 = BitVec.ofNat 64 (ptr0 + n) := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx7]
    have u1_8 : u1.getReg .x8 = BitVec.ofNat 64 (ptr0 + k) := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx8]
    have u1_28 : u1.getReg .x28 = (s.getByte (BitVec.ofNat 64 (ptr0 + k))).zeroExtend 64 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr]
    have hadd1 : BitVec.ofNat 64 (ptr0 + k) + 1#64 = BitVec.ofNat 64 (ptr0 + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hultT : (BitVec.ofNat 64 (ptr0 + (k + 1))).ult (BitVec.ofNat 64 (ptr0 + n)) = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : ptr0 + (k + 1) < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : ptr0 + n < 2 ^ 64), decide_eq_true (by omega)]
    have hsh : (BitVec.ofNat 64 (8 * k)).toNat % 64 = 8 * k := by rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hu2pc : u2.pc = VF_PC_load_le_bytes + BitVec.ofNat 64 (4 * 4) := by
      simp only [hu2, SymState.toState_pc, r3LlbBodySym.res, E.eval, BinOp.eval, CmpOp.eval, u1_8, u1_7, hadd1, hultT, ↓reduceIte]
      exact bv_reloc_off _ _ _ _ rfl
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 (∑ i ∈ Finset.range (k + 1), (u2.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) := by
      simp only [hu2, SymState.toState_getReg, r3LlbBodySym.res, RegFile.get, E.eval, BinOp.eval, u1_10, u1_6, u1_28, hx10, hsh, hbyte2]
      rw [Finset.sum_range_succ]; exact r3_or_byte_shift (r3_sum_lt s ptr0 k) (by omega)
    have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 (8 * (k + 1)) := by
      simp only [hu2, SymState.toState_getReg, r3LlbBodySym.res, RegFile.get, E.eval, BinOp.eval, u1_6,
          show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 (ptr0 + n) := by
      simp only [hu2, SymState.toState_getReg, r3LlbBodySym.res, RegFile.get, E.eval, u1_7]
    have hu2_8 : u2.getReg .x8 = BitVec.ofNat 64 (ptr0 + (k + 1)) := by
      simp only [hu2, SymState.toState_getReg, r3LlbBodySym.res, RegFile.get, E.eval, BinOp.eval, u1_8, hadd1]
    obtain ⟨t, hstR, htpc, ht10, ht8, hregR, hmemR⟩ := ih (k + 1) (by omega) u2 hu2pc hu2_10 hu2_6 hu2_7 hu2_8
    refine ⟨t, Steps.of_eq ((hstLbu.trans hstB).trans hstR) (by simp [r3LlbBodySym.res]; omega) (by simp [r3LlbBodySym.res]; omega),
      htpc, by simpa only [hbyte2] using ht10, ht8,
      (hr1.trans hr2 (fun _ h => h) (fun _ h => h)).trans hregR (fun _ h => h) (fun _ h => h),
      fun a => (hmemR a).trans (hm2 a)⟩

theorem call_llb_r3 (s : MachineState) (hpc : s.pc = VF_PC_load_le_bytes + 4#64) (sig : Sig) (hraw : readBuffer s 80 S_BYTES = sig) (p n : Nat)
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hj : 80 ≤ p ∧ p + n ≤ 2838) (h8 : s.getReg .x8 = BitVec.ofNat 64 p) (h11 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t, Go (4 + 6 * n) s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) n) ∧ t.getReg .x8 = BitVec.ofNat 64 (p + n) ∧
      RegsPreserved llbR3Clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨rem, rfl⟩ : ∃ rem, n = rem + 1 := ⟨n - 1, by omega⟩
  have hstI := symRun_reloc r3LlbInitSym rfl (CodeAt.sub codeAt_VF_load_le_bytes 1 3 (by decide)) s hpc (by simp [Result.obligs, r3LlbInitSym.res, Oblig.all])
  set u := r3LlbInitSym.res.st.toState s _ with hu
  have hupc : u.pc = VF_PC_load_le_bytes + BitVec.ofNat 64 (4 * 4) := by
    simp only [hu, SymState.toState_pc, r3LlbInitSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have hrI : RegsPreserved llbR3Clob s u := SymState.regsPreserved rfl s _
  have hmI : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu7 : u.getReg .x7 = BitVec.ofNat 64 (p + (rem + 1)) := by
    simp only [hu, SymState.toState_getReg, r3LlbInitSym.res, RegFile.get, E.eval, BinOp.eval, h8, h11, bv_ofNat_add]
  obtain ⟨v, hstL, hvpc, hv10, hv8, hrL, hmL⟩ := r3_llb_loop p (rem + 1) hn8 (by omega) rem 0 (by omega) u hupc
    (by simp [hu, r3LlbInitSym.res, RegFile.get, E.eval]) (by simp [hu, r3LlbInitSym.res, RegFile.get, E.eval])
    hu7 (by simp [hu, r3LlbInitSym.res, RegFile.get, E.eval, h8])
  have hret := Steps.of_ret codeAt_VF_load_le_bytes 10 rfl v hvpc
  have hall : RegsPreserved llbR3Clob s v := hrI.trans hrL (fun _ h => h) (fun _ h => h)
  have hbytes : ∀ a, u.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmI]
  refine ⟨_, ⟨_, _, by simp [r3LlbInitSym.res], by simp [r3LlbInitSym.res], (hstI.trans hstL).trans hret⟩,
    by change v.getReg .x1 &&& ~~~1#64 = _; rw [hall .x1 (by decide)], ?_, hv8,
    fun r hr => (MachineState.getReg_setPC ..).trans (hall r hr),
    fun a => (MachineState.getMem_setPC ..).trans ((hmL a).trans (hmI a))⟩
  rw [MachineState.getReg_setPC, hv10]
  simp only [hbytes]
  rw [r3_readBuffer_eq_sum s p (rem + 1) hn8, byt, ← rb_num hraw (p - 80) (rem + 1) (by omega), show 80 + (p - 80) = p by omega]

theorem call_load8_r3 (s : MachineState) (hpc : s.pc = VF_PC_load_le_bytes) (sig : Sig) (hraw : readBuffer s 80 S_BYTES = sig) (p : Nat)
    (hj : 80 ≤ p ∧ p + 8 ≤ 2838) (h8 : s.getReg .x8 = BitVec.ofNat 64 p) :
    ∃ t, Go 53 s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) 8) ∧ t.getReg .x8 = BitVec.ofNat 64 (p + 8) ∧
      RegsPreserved load8R3Clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hst0 := symRun_reloc r3Llb0Sym rfl (by simpa [r3Llb0] using CodeAt.sub codeAt_VF_load_le_bytes 0 1 (by decide)) s hpc (by simp [Result.obligs, r3Llb0Sym.res, Oblig.all])
  set u := r3Llb0Sym.res.st.toState s _ with hu
  have hupc : u.pc = VF_PC_load_le_bytes + 4#64 := by
    simp only [hu, SymState.toState_pc, r3Llb0Sym.res, E.eval]; exact bv_reloc_eq _ _ _ rfl
  have hr0 : RegsPreserved [.x11] s u := SymState.regsPreserved rfl s _
  have hm0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hrawU : readBuffer u 80 S_BYTES = sig := by
    rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD u 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]; unfold MachineState.getByte; rw [hm0]
  obtain ⟨t, gt, pt, t10, t8, rt, mt⟩ := call_llb_r3 u hupc sig hrawU p 8 (by decide) (by decide) hj
    ((hr0 .x8 (by decide)).trans h8) (by simp [hu, r3Llb0Sym.res, RegFile.get, E.eval])
  exact ⟨t, (Go.trans ⟨1, 1, le_rfl, le_rfl, hst0⟩ gt).mono (by decide), by rw [pt, hr0 .x1 (by decide)],
    t10, t8, hr0.trans rt (by decide) (by decide), fun a => (mt a).trans (hm0 a)⟩

/-! ### R3 `divmod_limbs32` (14 words, fixed 40 limbs, 326 steps / 566 cycles) -/

abbrev ADDR_SMALL_LIMBS : Word := 0x1800#64

private def r3DmlInit : List (BitVec 32) := CODE_divmod_limbs32.take 4
private def r3DmlLoop : List (BitVec 32) := (CODE_divmod_limbs32.drop 4).take 8
private def r3DmlFin  : List (BitVec 32) := (CODE_divmod_limbs32.drop 12).take 1

shrincs_block r3DmlInitSym := symRun {} r3DmlInit 0x1000#64 8
shrincs_block r3DmlLoopSym := symRun {} r3DmlLoop 0x1000#64 12
shrincs_block r3DmlFinSym  := symRun {} r3DmlFin  0x1000#64 4

private theorem r3_dml_loop (N D : Nat) (hD0 : 0 < D) (hD32 : D < 2 ^ 32) :
    ∀ (i : Nat), i < 40 → ∀ s : MachineState,
      s.pc = VF_PC_divmod_limbs32 + BitVec.ofNat 64 (4 * 4) →
      s.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_SMALL_LIMBS →
      s.getReg .x7 = BitVec.ofNat 64 ((N / 2 ^ (32 * (i + 1))) % D) →
      s.getReg .x10 = BitVec.ofNat 64 D →
      (∀ j ≤ i, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 ((N / 2 ^ (32 * j)) % 2 ^ 32)) →
      (∀ j, i < j → j < 40 → s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (((N / D) / 2 ^ (32 * j)) % 2 ^ 32)) →
      ∃ t : MachineState,
        Steps verifyImage s (8 * (i + 1)) (14 * (i + 1)) t ∧
        t.pc = VF_PC_divmod_limbs32 + BitVec.ofNat 64 (4 * 12) ∧
        t.getReg .x7 = BitVec.ofNat 64 (N % D) ∧
        (∀ j < 40, t.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (((N / D) / 2 ^ (32 * j)) % 2 ^ 32)) ∧
        RegsPreserved divmodLimbs32Clob s t ∧
        MemEqOutside [(0x1800, 0x1800 + 8 * (i + 1))] s t := by
  intro i
  induction i with
  | zero =>
    intro _hi s hpc hx5 hx6 hx7 hx10 hlo hhi
    have haddr0 : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 0) = ADDR_SMALL_LIMBS := by simp [BitVec.add_zero]
    have hstL := symRun_reloc r3DmlLoopSym rfl (CodeAt.sub codeAt_VF_divmod_limbs32 4 8 (by decide)) s hpc (by
      simp only [Result.obligs, r3DmlLoopSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5, haddr0, BitVec.add_zero, and_true]; decide)
    set t := r3DmlLoopSym.res.st.toState s _ with ht
    have hregL : RegsPreserved divmodLimbs32Clob s t := SymState.regsPreserved (by decide) s _
    have hlimb0 : s.getMem ADDR_SMALL_LIMBS = BitVec.ofNat 64 (N % 2 ^ 32) := by simpa [haddr0] using hlo 0 le_rfl
    have hrem : (N / 2 ^ 32) % D < D := Nat.mod_lt _ hD0
    have hcur_eq : (BitVec.ofNat 64 ((N / 2 ^ 32) % D) <<< 32) ||| BitVec.ofNat 64 (N % 2 ^ 32) =
        BitVec.ofNat 64 (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) := by
      rw [BitVec.or_comm]
      have h1 := bv_or_shift_eq_add (a := N % 2 ^ 32) (b := (N / 2 ^ 32) % D) (k := 32) (Nat.mod_lt _ (by decide)) (by decide)
        (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_trans hrem hD32) (by positivity)) (by decide))
      simpa [Nat.add_comm] using h1
    have hcur_lt64 : ((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32 < 2 ^ 64 := by
      have h1 : ((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32 < D * 2 ^ 32 := by
        have hle : ((N / 2 ^ 32) % D) + 1 ≤ D := hrem
        have hlt : N % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        nlinarith
      exact lt_trans h1 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hD32 (by positivity)) (by decide))
    have hN_split : N = ((N / 2 ^ 32) / D * 2 ^ 32) * D + (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) := by
      have h1 := Nat.div_add_mod N (2 ^ 32); have h2 := Nat.div_add_mod (N / 2 ^ 32) D; nlinarith
    have hdiv0 : (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) / D = (N / D) % 2 ^ 32 := by
      have hq : N / D = (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) / D + (N / 2 ^ 32) / D * 2 ^ 32 := by
        conv_lhs => rw [hN_split, Nat.add_comm]; rw [Nat.add_mul_div_right _ _ hD0]
      have hlt32 : (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) / D < 2 ^ 32 := by
        apply (Nat.div_lt_iff_lt_mul hD0).mpr
        have hle : ((N / 2 ^ 32) % D) + 1 ≤ D := hrem
        have hlt : N % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        nlinarith
      rw [hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt32]
    have hrem0 : (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) % D = N % D := by
      conv_rhs => rw [hN_split, Nat.add_comm]; rw [Nat.add_mul_mod_self_right]
    have hmem_out : MemEqOutside [(0x1800, 0x1808)] s t := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [ht, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
        intro kv hkv; simp only [r3DmlLoopSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hx5, haddr0, BitVec.add_zero] at h1
        change a.toNat = 0x1800 at h1; omega)]
    refine ⟨t, Steps.of_eq hstL (by decide) (by decide),
      by simp only [ht, SymState.toState_pc, r3DmlLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, haddr0]
         rw [show (!BitVec.ult (ADDR_SMALL_LIMBS + 18446744073709551608#64) ADDR_SMALL_LIMBS) = false by decide]
         simp only [Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off _ _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, r3DmlLoopSym.res, RegFile.get, E.eval, BinOp.eval,
           hx5, hx7, hx10, haddr0, BitVec.add_zero, hlimb0, show (32#64 : Word).toNat % 64 = 32 from rfl,
           show 32 * (0 + 1) = 32 from rfl, hcur_eq, rv64_remu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hrem0],
      fun j hj => by
        by_cases hj0 : j = 0
        · subst hj0
          simp only [ht, SymState.toState_getMem, r3DmlLoopSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hx5, hx7, hx10, haddr0, BitVec.add_zero, hlimb0, show (32#64 : Word).toNat % 64 = 32 from rfl,
            show 32 * (0 + 1) = 32 from rfl, ↓reduceIte, hcur_eq,
            rv64_divu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hdiv0, Nat.mul_zero, pow_zero, Nat.div_one]
        · have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)).toNat = 0x1800 + 8 * j := by
            rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_out _ (by intro r hr; simp at hr; subst hr; omega)]; exact hhi j (by omega) hj,
      hregL, hmem_out⟩
  | succ i ih =>
    intro _hi s hpc hx5 hx6 hx7 hx10 hlo hhi
    set addrI := ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) with haddrI
    have haddrI_toNat : addrI.toNat = 0x1800 + 8 * (i + 1) := by
      rw [haddrI, BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hstL := symRun_reloc r3DmlLoopSym rfl (CodeAt.sub codeAt_VF_divmod_limbs32 4 8 (by decide)) s hpc (by
      simp only [Result.obligs, r3DmlLoopSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5, ← haddrI, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddrI_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddrI_toNat]; omega))
    set u := r3DmlLoopSym.res.st.toState s _ with hu
    have hregL : RegsPreserved divmodLimbs32Clob s u := SymState.regsPreserved (by decide) s _
    have hdec : addrI + 18446744073709551608#64 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) := by
      rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
          bv_add_neg_imm (by rw [haddrI_toNat]; omega), haddrI_toNat]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hgeu : (!BitVec.ult (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) ADDR_SMALL_LIMBS) = true := by
      have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
        rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      simp only [BitVec.ult, ha, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, decide_eq_false (by omega : ¬(0x1800 + 8 * i < 0x1800)), Bool.not_false]
    have hM_def : N / 2 ^ (32 * (i + 1)) = (N / 2 ^ (32 * (i + 2))) * 2 ^ 32 + (N / 2 ^ (32 * (i + 1))) % 2 ^ 32 := by
      have h1 := Nat.div_add_mod (N / 2 ^ (32 * (i + 1))) (2 ^ 32)
      rw [Nat.div_div_eq_div_mul, ← pow_add, show 32 * (i + 1) + 32 = 32 * (i + 2) by omega] at h1; linarith
    set M := N / 2 ^ (32 * (i + 1))
    set Mhi := N / 2 ^ (32 * (i + 2))
    have hrem : Mhi % D < D := Nat.mod_lt _ hD0
    have hlimbI : s.getMem addrI = BitVec.ofNat 64 (M % 2 ^ 32) := hlo (i + 1) le_rfl
    have hcur_eq : (BitVec.ofNat 64 (Mhi % D) <<< 32) ||| BitVec.ofNat 64 (M % 2 ^ 32) = BitVec.ofNat 64 ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) := by
      rw [BitVec.or_comm]
      have h1 := bv_or_shift_eq_add (a := M % 2 ^ 32) (b := Mhi % D) (k := 32) (Nat.mod_lt _ (by decide)) (by decide)
        (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_trans hrem hD32) (by positivity)) (by decide))
      simpa [Nat.add_comm] using h1
    have hcur_lt64 : (Mhi % D) * 2 ^ 32 + M % 2 ^ 32 < 2 ^ 64 := by
      have h1 : (Mhi % D) * 2 ^ 32 + M % 2 ^ 32 < D * 2 ^ 32 := by
        have hle : Mhi % D + 1 ≤ D := hrem; have hlt : M % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide); nlinarith
      exact lt_trans h1 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hD32 (by positivity)) (by decide))
    have hM_split : M = (Mhi / D * 2 ^ 32) * D + ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) := by
      have h2 := Nat.div_add_mod Mhi D; nlinarith
    have hdivI : ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) / D = ((N / D) / 2 ^ (32 * (i + 1))) % 2 ^ 32 := by
      have hq : M / D = ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) / D + Mhi / D * 2 ^ 32 := by
        conv_lhs => rw [hM_split, Nat.add_comm]; rw [Nat.add_mul_div_right _ _ hD0]
      have hlt32 : ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) / D < 2 ^ 32 := by
        apply (Nat.div_lt_iff_lt_mul hD0).mpr
        have hle : Mhi % D + 1 ≤ D := hrem; have hlt : M % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide); nlinarith
      have hcomm : M / D = (N / D) / 2 ^ (32 * (i + 1)) := by
        simp only [M, Nat.div_div_eq_div_mul]; rw [Nat.mul_comm]
      rw [← hcomm, hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt32]
    have hremI : ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) % D = M % D := by
      conv_rhs => rw [hM_split, Nat.add_comm]; rw [Nat.add_mul_mod_self_right]
    have hmem_u : ∀ a : Word, a ≠ addrI → u.getMem a = s.getMem a := fun a ha => by
      rw [hu, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
        intro kv hkv; simp only [r3DmlLoopSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; simpa only [Addr.eval, E.eval, hx5, ← haddrI, BitVec.add_zero] using ha)]
    have hmem_addrI : u.getMem addrI = BitVec.ofNat 64 (((N / D) / 2 ^ (32 * (i + 1))) % 2 ^ 32) := by
      simp only [hu, SymState.toState_getMem, r3DmlLoopSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx5, hx7, hx10, ← haddrI, BitVec.add_zero, hlimbI, show (32#64 : Word).toNat % 64 = 32 from rfl,
        ↓reduceIte, hcur_eq, rv64_divu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hdivI]
    have hupc : u.pc = VF_PC_divmod_limbs32 + BitVec.ofNat 64 (4 * 4) := by
      simp only [hu, SymState.toState_pc, r3DmlLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, ← haddrI, hdec, hgeu, ↓reduceIte]
      exact bv_reloc_off _ _ _ _ rfl
    have hu5 : u.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) := by
      simp only [hu, SymState.toState_getReg, r3DmlLoopSym.res, RegFile.get, E.eval, BinOp.eval, hx5, ← haddrI, hdec]
    have hu6 : u.getReg .x6 = ADDR_SMALL_LIMBS := by simp [hu, r3DmlLoopSym.res, RegFile.get, E.eval, hx6]
    have hu7 : u.getReg .x7 = BitVec.ofNat 64 (M % D) := by
      simp only [hu, SymState.toState_getReg, r3DmlLoopSym.res, RegFile.get, E.eval, BinOp.eval,
        hx5, hx7, hx10, ← haddrI, BitVec.add_zero, hlimbI, show (32#64 : Word).toNat % 64 = 32 from rfl,
        hcur_eq, rv64_remu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hremI]
    have hu10 : u.getReg .x10 = BitVec.ofNat 64 D := by simp [hu, r3DmlLoopSym.res, RegFile.get, E.eval, hx10]
    have hne_j : ∀ j < 40, j ≠ i + 1 → ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j) ≠ addrI := fun j hj hne heq => by
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega), haddrI_toNat] at h1; omega
    obtain ⟨t, hstR, htpc, ht7, htmem, hregR, hmemR⟩ := ih (by omega) u hupc hu5 hu6 hu7 hu10
      (fun j hj => by rw [hmem_u _ (hne_j j (by omega) (by omega))]; exact hlo j (by omega))
      (fun j hj1 hj2 => by
        by_cases hj' : j = i + 1
        · subst hj'; exact hmem_addrI
        · rw [hmem_u _ (hne_j j hj2 hj')]; exact hhi j (by omega) hj2)
    refine ⟨t, Steps.of_eq (hstL.trans hstR) (by rw [show r3DmlLoopSym.res.steps = 8 from rfl]; omega)
      (by rw [show r3DmlLoopSym.res.cycles = 14 from rfl]; omega),
      htpc, ht7, htmem, hregL.trans hregR (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    have h0 := ha _ List.mem_cons_self
    rw [hmemR a (by intro r hr; simp at hr; subst hr; omega), hmem_u a (by intro heq; rw [heq, haddrI_toNat] at h0; omega)]

theorem call_dml_r3 (s : MachineState) (hpc : s.pc = VF_PC_divmod_limbs32) (N D : Nat) (hD0 : 0 < D) (hD : D < 2 ^ 32) (hl : LimbsInMem s 40 N)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 D) :
    ∃ t, Go 566 s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (N % D) ∧ LimbsInMem t 40 (N / D) ∧
      RegsPreserved divmodLimbs32Clob s t ∧ MemEqOutside [(0x1800, 0x1940)] s t := by
  have hstI := symRun_reloc r3DmlInitSym rfl (by simpa [r3DmlInit] using CodeAt.sub codeAt_VF_divmod_limbs32 0 4 (by decide)) s hpc (by simp [Result.obligs, r3DmlInitSym.res, Oblig.all])
  set u := r3DmlInitSym.res.st.toState s _ with hu
  have hupc : u.pc = VF_PC_divmod_limbs32 + BitVec.ofNat 64 (4 * 4) := by
    simp only [hu, SymState.toState_pc, r3DmlInitSym.res, E.eval]; exact bv_reloc_eq _ _ _ rfl
  have hrI : RegsPreserved divmodLimbs32Clob s u := SymState.regsPreserved rfl s _
  have hmI : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu5 : u.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 39) := by
    simp only [hu, SymState.toState_getReg, r3DmlInitSym.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hu6 : u.getReg .x6 = ADDR_SMALL_LIMBS := by
    simp only [hu, SymState.toState_getReg, r3DmlInitSym.res, RegFile.get, E.eval, BinOp.eval]
  have hu7 : u.getReg .x7 = BitVec.ofNat 64 ((N / 2 ^ (32 * 40)) % D) := by
    rw [Nat.div_eq_of_lt hl.1, Nat.zero_mod]; simp [hu, r3DmlInitSym.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = BitVec.ofNat 64 D := by simp [hu, r3DmlInitSym.res, RegFile.get, E.eval, h10]
  obtain ⟨v, hstL, hvpc, hv7, hvmem, hrL, hmL⟩ := r3_dml_loop N D hD0 hD 39 (by decide) u hupc hu5 hu6 hu7 hu10
    (fun j hj => by rw [hmI]; exact hl.2 j (by omega)) (fun j hj1 hj2 => by omega)
  have hstF := symRun_reloc r3DmlFinSym rfl (CodeAt.sub codeAt_VF_divmod_limbs32 12 1 (by decide)) v hvpc (by simp [Result.obligs, r3DmlFinSym.res, Oblig.all])
  set w := r3DmlFinSym.res.st.toState v _ with hw
  have hwpc : w.pc = VF_PC_divmod_limbs32 + BitVec.ofNat 64 (4 * 13) := by
    simp only [hw, SymState.toState_pc, r3DmlFinSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have hrF : RegsPreserved divmodLimbs32Clob v w := SymState.regsPreserved rfl v _
  have hmF : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hret := Steps.of_ret codeAt_VF_divmod_limbs32 13 rfl w hwpc
  have hall : RegsPreserved divmodLimbs32Clob s w := (hrI.trans hrL (fun _ h => h) (fun _ h => h)).trans hrF (fun _ h => h) (fun _ h => h)
  refine ⟨_, ⟨_, _, by simp [r3DmlInitSym.res, r3DmlFinSym.res], by simp [r3DmlInitSym.res, r3DmlFinSym.res], ((hstI.trans hstL).trans hstF).trans hret⟩,
    by change w.getReg .x1 &&& ~~~1#64 = _; rw [hall .x1 (by decide)],
    by simp [hw, r3DmlFinSym.res, RegFile.get, E.eval, hv7],
    ⟨lt_of_le_of_lt (Nat.div_le_self N D) hl.1, fun j hj => by rw [MachineState.getMem_setPC, hmF]; exact hvmem j hj⟩,
    fun r hr => (MachineState.getReg_setPC ..).trans (hall r hr),
    fun a ha => by rw [MachineState.getMem_setPC, hmF, hmL a ha, hmI]⟩

end ShrincsGolfCandidate.S2769.Machine.UnpackU
