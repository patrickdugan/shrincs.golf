import ShrincsGolfCandidate.Match.Bind2Dec
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs

/-! # `pack_sig`: tools, `muladd_limbs32`, stores, and the mixed-radix number (`CODE_pack_sig[203..229]`) -/

namespace ShrincsGolfCandidate.S2769.Machine.PackP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bind2
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false


/-! ### Symbolic-state helpers -/

theorem _root_.ShrincsGolfCandidate.S2795.Machine.Base.RegsPreserved.pcComp {c : List Reg} {s t u : MachineState}
    (h1 : RegsPreserved c s t) (h2 : RegsPreserved c t u) : RegsPreserved c s u := h1.trans h2 (fun _ h => h) (fun _ h => h)
theorem _root_.ShrincsGolfCandidate.S2795.Machine.Base.RegsPreserved.pcWeaken {c1 c2 : List Reg} {s t : MachineState}
    (h : RegsPreserved c1 s t) (hsub : ∀ r ∈ c1, r ∈ c2) : RegsPreserved c2 s t := h.mono hsub
theorem _root_.ShrincsGolfCandidate.S2795.Machine.Base.MemEqOutside.pcWeaken {r1 r2 : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r1 s t) (hsub : ∀ rng1 ∈ r1, ∃ rng2 ∈ r2, rng2.1 ≤ rng1.1 ∧ rng1.2 ≤ rng2.2) : MemEqOutside r2 s t := by
  refine h.mono fun a ha rng1 hrng1 => ?_
  obtain ⟨rng2, hrng2, hlo, hhi⟩ := hsub rng1 hrng1
  rcases ha rng2 hrng2 with hlt | hge
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
theorem regsPreserved_of_sym {clob : List Reg} {st : SymState} (h : regFilePreserved clob st.regs = true) (s : MachineState) (pc : Word) :
    RegsPreserved clob s (st.toState s pc) := SymState.regsPreserved h s pc
theorem pkMem_cons_eq {s : MachineState} {a : Word} {k : Addr} {v : E} {m : SymMem} (h : a = k.eval s) :
    memEval s ((k, v) :: m) a = v.eval s := by simp [memEval, h]
theorem pkMem_cons_ne {s : MachineState} {a : Word} {k : Addr} {v : E} {m : SymMem} (h : a ≠ k.eval s) :
    memEval s ((k, v) :: m) a = memEval s m a := by simp [memEval, h]
theorem pkIte_true {s : MachineState} {op : CmpOp} {x y a b : E} (h : op.eval (x.eval s) (y.eval s) = true) :
    (E.ite op x y a b).eval s = a.eval s := by simp [E.eval, h]
theorem pkIte_false {s : MachineState} {op : CmpOp} {x y a b : E} (h : op.eval (x.eval s) (y.eval s) = false) :
    (E.ite op x y a b).eval s = b.eval s := by simp [E.eval, h]
theorem pkAcc {a : Word} (hhi : a.toNat + 8 ≤ MEMORY_BYTES) (hal : a.toNat % 8 = 0) : accessValid a 8 = true := accessValid_of_nat a 8 hhi hal
theorem bv_slli32_srli32 (x : Word) : (x <<< (32 : Nat)) >>> (32 : Nat) = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  have hx := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)) (by decide))]
  omega
theorem bv_srli_toNat (x : Word) (sh : Nat) : x >>> sh = BitVec.ofNat 64 (x.toNat / 2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
theorem bv_not_slt_zero {n : Nat} (hn : n < 2 ^ 63) : (!(BitVec.ofNat 64 n).slt 0#64) = true := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    show (0#64 : Word).toNat = 0 from rfl, Bool.not_eq_true', decide_eq_false_iff_not]
  split_ifs <;> omega
theorem bv_dec (j : Nat) : BitVec.ofNat 64 (j + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j := by
  rw [show BitVec.ofNat 64 (j + 1) = BitVec.ofNat 64 j + 1#64 from (bv_ofNat_add j 1).symm,
    BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]

/-! ### Memory -/

/-- Output bytes: the first `n` bytes of the signature buffer. -/
def SigBytesAt (s : MachineState) (p : ParsedSig) (n : Nat) : Prop :=
  ∀ k < n, s.getByte (0x50#64 + BitVec.ofNat 64 k) = (encodeSig p).extractLsb' (8 * k) 8

/-- 40 limbs of 32 bits. -/
def LimbsAt (s : MachineState) (ls : List Nat) : Prop :=
  ls.length = 40 ∧ FracCodec.LimbsOK ls ∧
  ∀ i < 40, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (ls.getD i 0)

/-- The digits of the mixed-radix part. -/
def SmallDigsAt (s : MachineState) (p : ParsedSig) : Prop :=
  ∀ k < 185, s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ((smallDigits p).getD k 0)

theorem LimbsAt.of_memEq {s t : MachineState} {ls : List Nat} (h : LimbsAt s ls) (hm : ∀ a, t.getMem a = s.getMem a) : LimbsAt t ls :=
  ⟨h.1, h.2.1, fun i hi => (hm _).trans (h.2.2 i hi)⟩

theorem LimbsAt.keep {s t : MachineState} {ls : List Nat} {rs : List (Nat × Nat)} (h : LimbsAt s ls)
    (hm : MemEqOutside rs s t) (hd : ∀ r ∈ rs, r.2 ≤ 0x1800 ∨ 0x1940 ≤ r.1) : LimbsAt t ls :=
  ⟨h.1, h.2.1, fun i hi => by
    rw [hm _ fun r hr => by
      have : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
      rw [this]; have := hd r hr; omega]
    exact h.2.2 i hi⟩

/-- What `pack_sig` reads besides the nodes and the digits that the grinders left. -/
structure PkIn (s : MachineState) (p : ParsedSig) : Prop where
  r0 : s.getMem ADDR_R97 = p.r.extractLsb' 0 64
  r1 : s.getMem (ADDR_R97 + 8#64) = (p.r.extractLsb' 64 33).setWidth 64
  ctr : ∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (p.ctr l)
  top : W2At s ADDR_CARRY p.authTopRem
  carried : ∀ l < 4, W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (p.carried l)
  chains : ∀ i < 133, NodeAt s (BitVec.ofNat 64 (slotA i)) (p.chainLike i)

/-- The 36 nodes and the two leaves that choose the row of matched bits. -/
structure NdIn (s : MachineState) (nds : List Node) (q : HTPos) : Prop where
  nodes : ∀ j < 36, NodeAt s (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0)
  lf1 : s.getMem 0x10f0#64 = BitVec.ofNat 64 q.lf1.val
  lf3 : s.getMem 0x1100#64 = BitVec.ofNat 64 q.lf3.val

theorem pkIn_of_memEqOutside {s t : MachineState} {p : ParsedSig} {rs : List (Nat × Nat)} (h : PkIn s p) (hm : MemEqOutside rs s t)
    (hf : ∀ r ∈ rs, 0x10e0 ≤ r.1 ∨ r.2 ≤ 0x1060) (hn : ∀ r ∈ rs, 0x30a0 ≤ r.1 ∨ r.2 ≤ 0x2000) : PkIn t p where
  r0 := (hm _ fun r hr => by rcases hf r hr with h1 | h2 <;> simp [ADDR_R97] <;> omega).trans h.r0
  r1 := (hm _ fun r hr => by rcases hf r hr with h1 | h2 <;> simp [ADDR_R97] <;> omega).trans h.r1
  ctr l := (hm _ fun r hr => by
    have hl := l.isLt; rcases hf r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CTRS]; omega)).trans (h.ctr l)
  top :=
    ⟨(hm _ fun r hr => by rcases hf r hr with h1 | h2 <;> simp [ADDR_CARRY] <;> omega).trans h.top.1,
     (hm _ fun r hr => by rcases hf r hr with h1 | h2 <;> simp [ADDR_CARRY] <;> omega).trans h.top.2⟩
  carried c hc :=
    ⟨(hm _ fun r hr => by rcases hf r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY]; omega)).trans (h.carried c hc).1,
     (hm _ fun r hr => by rcases hf r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY]; omega)).trans (h.carried c hc).2⟩
  chains i hi := (h.chains i hi).of_memEqOutside hm
    (fun r hr => by rcases hn r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, slotA]; omega))
    (fun r hr => by rcases hn r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, slotA]; omega))
    (fun r hr => by rcases hn r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, slotA]; omega))

theorem ndIn_of_memEqOutside {s t : MachineState} {nds : List Node} {q : HTPos} {rs : List (Nat × Nat)} (h : NdIn s nds q) (hm : MemEqOutside rs s t)
    (hf : ∀ r ∈ rs, 0x1108 ≤ r.1 ∨ r.2 ≤ 0x10f0) (hn : ∀ r ∈ rs, 0x3520 ≤ r.1 ∨ r.2 ≤ 0x30a0) : NdIn t nds q where
  nodes i hi := (h.nodes i hi).of_memEqOutside hm
    (fun r hr => by rcases hn r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, mnodeA]; omega))
    (fun r hr => by rcases hn r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, mnodeA]; omega))
    (fun r hr => by rcases hn r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, mnodeA]; omega))
  lf1 := (hm _ fun r hr => by rcases hf r hr with h1 | h2 <;> simp <;> omega).trans h.lf1
  lf3 := (hm _ fun r hr => by rcases hf r hr with h1 | h2 <;> simp <;> omega).trans h.lf3

theorem rodataAt_of_memEqOutside {s t : MachineState} {rs : List (Nat × Nat)} (h : RodataAt s) (hm : MemEqOutside rs s t)
    (hd : ∀ r ∈ rs, r.2 ≤ RODATA_LO) : RodataAt t := fun i hi => by
  rw [hm _ (fun r hr => by
    have := hd r hr; right; rw [bv_ofNat_toNat_of_lt (by simp only [RODATA_LO]; omega)]; simp only [RODATA_LO] at *; omega)]
  exact h i hi

theorem SigBytesAt.of_memEqOutside {s t : MachineState} {p : ParsedSig} {n : Nat} {rs : List (Nat × Nat)}
    (hn : n ≤ 2758) (h : SigBytesAt s p n) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0xb28 ≤ r.1 ∨ r.2 ≤ 0x50) : SigBytesAt t p n := by
  intro k hk
  unfold MachineState.getByte
  have hka : (0x50#64 + BitVec.ofNat 64 k).toNat = 0x50 + k := by
    rw [BitVec.toNat_add, show (0x50#64 : Word).toNat = 0x50 from rfl,
      bv_ofNat_toNat_of_lt (by omega)]; omega
  have hal : (alignToDword (0x50#64 + BitVec.ofNat 64 k)).toNat = ((0x50 + k) / 8) * 8 := by
    rw [alignToDword_toNat, hka]; omega
  rw [hm _ (fun r hr => by rcases hdisj r hr with h1 | h2 <;> (rw [hal]; omega))]
  exact h k hk

theorem SmallDigsAt.of_memEqOutside {s t : MachineState} {p : ParsedSig} {rs : List (Nat × Nat)}
    (h : SmallDigsAt s p) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0x1fd0 ≤ r.1 ∨ r.2 ≤ 0x1a00) : SmallDigsAt t p := by
  intro k hk
  rw [hm _ (fun r hr => by rcases hdisj r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega))]
  exact h k hk

/-! ### Calls -/

/-- Word `i` of `pack_sig`, and the offset of a jump there to `tgt`: no proof names an address. -/
abbrev jw (i : Nat) : BitVec 32 := CODE_pack_sig.getD i 0
abbrev ji (i : Nat) (tgt : Word) : BitVec 21 := (tgt - (SG_PC_pack_sig + BitVec.ofNat 64 (4 * i))).setWidth 21

/-- A `jal ra` of `pack_sig` to `tgt`. -/
theorem pk_call {image : Image} {code : List (BitVec 32)} {base : Word} (hc : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21) (tgt : Word)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = tgt) (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = tgt ∧ (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
  refine ⟨(s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm), Steps.of_jal_ra (by rw [CodeAt.fetch_at hc idx w hw s hpc, hdec]), ?_, ?_, ?_, ?_⟩
  · dsimp only [MachineState.setPC]; rw [hpc, htgt]
  · intro r hr; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  · intro a; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
    have h4 : base + BitVec.ofNat 64 (4 * idx) + 4#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
      rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega]
    rw [h4]; exact bv_ret_align hc (idx + 1)

/-! ### R3 `store_le_bytes` (7w: `+0` sets `a2 = 8`, `+4` stores `a2` bytes from `a1` to `s0`, advancing `s0`) -/

private def slbR3Init0 : List (BitVec 32) := CODE_store_le_bytes.take 1
private def slbR3Init1 : List (BitVec 32) := (CODE_store_le_bytes.drop 1).take 1
private def slbR3Body  : List (BitVec 32) := (CODE_store_le_bytes.drop 3).take 3

shrincs_block slbR3Init0Sym := symRun {} slbR3Init0 0x1000#64 4
shrincs_block slbR3Init1Sym := symRun {} slbR3Init1 0x1000#64 4
shrincs_block slbR3BodySym  := symRun {} slbR3Body  0x1000#64 8

def storeLeR3Clob : List Reg := [.x5, .x8, .x11]
def store8R3Clob  : List Reg := [.x5, .x8, .x11, .x12]

private theorem slbR3_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_store_le_bytes)
    (ptr0 n : Nat) (hn8 : n ≤ 8) (hmem : ptr0 + n ≤ 0x1000000) (val : Word) :
    ∀ (rem k : Nat) (_hkn : k + (rem + 1) = n) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 2) →
      s.getReg .x5 = BitVec.ofNat 64 (ptr0 + n) →
      s.getReg .x8 = BitVec.ofNat 64 (ptr0 + k) →
      s.getReg .x11 = val >>> (8 * k) →
      ∃ t : MachineState,
        Steps image s (4 * (rem + 1)) (4 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 6) ∧
        t.getReg .x8 = BitVec.ofNat 64 (ptr0 + n) ∧
        RegsPreserved storeLeR3Clob s t ∧
        (∀ i, k ≤ i → i < n → t.getByte (BitVec.ofNat 64 (ptr0 + i)) = val.extractLsb' (8 * i) 8) ∧
        (∀ a : Word, (∀ i, k ≤ i → i < n → a ≠ BitVec.ofNat 64 (ptr0 + i)) → t.getByte a = s.getByte a) ∧
        (∀ wa : Word, (∀ i, k ≤ i → i < n → wa ≠ alignToDword (BitVec.ofNat 64 (ptr0 + i))) → t.getMem wa = s.getMem wa) := by
  intro rem; induction rem with
  | zero =>
    intro k hkn s hpc hx5 hx8 hx11
    have hf_sb : fetch image s = some (.base (.SB .x8 .x11 0#12)) := by
      rw [CodeAt.fetch_at hcode 2 0x00b40023#32 rfl s hpc]; rfl
    have haddr : s.getReg .x8 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hx8]; simp [signExtend12]
    have hval : accessValid (s.getReg .x8 + signExtend12 0#12) 1 = true := by
      rw [haddr]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstSb := Steps.of_sb hf_sb hval
    have hbyte_eq : (s.getReg .x11).truncate 8 = val.extractLsb' (8 * k) 8 := by
      rw [hx11]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
    set u1 := (s.setByte (s.getReg .x8 + signExtend12 0#12) ((s.getReg .x11).truncate 8)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 3) := by rw [hu1]; dsimp only [MachineState.setPC]; rw [hpc, BitVec.add_assoc]; rfl
    have hstB := symRun_reloc slbR3BodySym rfl (CodeAt.sub hcode 3 3 (by decide)) u1 hu1pc
      (by simp [Result.obligs, slbR3BodySym.res, Oblig.all])
    set u2 := slbR3BodySym.res.st.toState u1 _ with hu2
    have hreg1 : RegsPreserved storeLeR3Clob s u1 := fun r _ => by rw [hu1, MachineState.getReg_setPC]; rfl
    have hreg2 : RegsPreserved storeLeR3Clob u1 u2 := SymState.regsPreserved rfl u1 _
    have hmem2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (ptr0 + n) := by rw [hu1, MachineState.getReg_setPC]; exact hx5
    have hu1_8 : u1.getReg .x8 = BitVec.ofNat 64 (ptr0 + k) := by rw [hu1, MachineState.getReg_setPC]; exact hx8
    have hadd1 : BitVec.ofNat 64 (ptr0 + k) + 1#64 = BitVec.ofNat 64 (ptr0 + n) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1; omega
    have hultF : (BitVec.ofNat 64 (ptr0 + n)).ult (BitVec.ofNat 64 (ptr0 + n)) = false := by
      rw [BitVec.ult]; simp
    refine ⟨u2, Steps.of_eq (hstSb.trans hstB) (by dsimp only [slbR3BodySym.res]) (by dsimp only [slbR3BodySym.res]),
      ?_, ?_, hreg1.pcComp hreg2, ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_pc, slbR3BodySym.res, E.eval, BinOp.eval, CmpOp.eval, hu1_8, hu1_5, hadd1, hultF]
      exact bv_reloc_off base _ _ _ rfl
    · simp only [hu2, SymState.toState_getReg, slbR3BodySym.res, RegFile.get, E.eval, BinOp.eval, hu1_8, hadd1]
    · intro i hki hin
      obtain rfl : i = k := by omega
      unfold MachineState.getByte; rw [hmem2, hu1, MachineState.getMem_setPC]
      change (s.setByte (s.getReg .x8 + signExtend12 0#12) _).getByte (BitVec.ofNat 64 (ptr0 + i)) = _
      rw [haddr, getByte_setByte_eq, hbyte_eq]
    · intro a ha
      unfold MachineState.getByte; rw [hmem2, hu1, MachineState.getMem_setPC]
      change (s.setByte (s.getReg .x8 + signExtend12 0#12) _).getByte a = s.getByte a
      rw [haddr, getByte_setByte_ne _ _ _ _ (ha k le_rfl (by omega))]
    · intro wa hwa
      rw [hmem2, hu1, MachineState.getMem_setPC, haddr, getMem_setByte_ne _ _ _ _ (hwa k le_rfl (by omega))]
  | succ rem' ih =>
    intro k hkn s hpc hx5 hx8 hx11
    have hf_sb : fetch image s = some (.base (.SB .x8 .x11 0#12)) := by
      rw [CodeAt.fetch_at hcode 2 0x00b40023#32 rfl s hpc]; rfl
    have haddr : s.getReg .x8 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hx8]; simp [signExtend12]
    have hval : accessValid (s.getReg .x8 + signExtend12 0#12) 1 = true := by
      rw [haddr]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstSb := Steps.of_sb hf_sb hval
    have hbyte_eq : (s.getReg .x11).truncate 8 = val.extractLsb' (8 * k) 8 := by
      rw [hx11]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
    set u1 := (s.setByte (s.getReg .x8 + signExtend12 0#12) ((s.getReg .x11).truncate 8)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 3) := by rw [hu1]; dsimp only [MachineState.setPC]; rw [hpc, BitVec.add_assoc]; rfl
    have hstB := symRun_reloc slbR3BodySym rfl (CodeAt.sub hcode 3 3 (by decide)) u1 hu1pc
      (by simp [Result.obligs, slbR3BodySym.res, Oblig.all])
    set u2 := slbR3BodySym.res.st.toState u1 _ with hu2
    have hreg1 : RegsPreserved storeLeR3Clob s u1 := fun r _ => by rw [hu1, MachineState.getReg_setPC]; rfl
    have hreg2 : RegsPreserved storeLeR3Clob u1 u2 := SymState.regsPreserved rfl u1 _
    have hmem2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (ptr0 + n) := by rw [hu1, MachineState.getReg_setPC]; exact hx5
    have hu1_8 : u1.getReg .x8 = BitVec.ofNat 64 (ptr0 + k) := by rw [hu1, MachineState.getReg_setPC]; exact hx8
    have hu1_11 : u1.getReg .x11 = val >>> (8 * k) := by rw [hu1, MachineState.getReg_setPC]; exact hx11
    have hadd1 : BitVec.ofNat 64 (ptr0 + k) + 1#64 = BitVec.ofNat 64 (ptr0 + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1
    have hultT : (BitVec.ofNat 64 (ptr0 + (k + 1))).ult (BitVec.ofNat 64 (ptr0 + n)) = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : ptr0 + (k + 1) < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : ptr0 + n < 2 ^ 64), decide_eq_true (by omega)]
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 2) := by
      simp only [hu2, SymState.toState_pc, slbR3BodySym.res, E.eval, BinOp.eval, CmpOp.eval, hu1_8, hu1_5, hadd1, hultT]
      exact bv_reloc_off base _ _ _ rfl
    have hu2_11 : u2.getReg .x11 = val >>> (8 * (k + 1)) := by
      simp only [hu2, SymState.toState_getReg, slbR3BodySym.res, RegFile.get, E.eval, BinOp.eval,
        hu1_11, show (8#64 : Word).toNat % 64 = 8 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, show 8 * k + 8 = 8 * (k + 1) by omega]
    obtain ⟨t, hstT, htpc, ht8, hregT, hbytT, hbytOutT, hmemOutT⟩ := ih (k + 1) (by omega) u2 hu2pc
      (by simp [hu2, slbR3BodySym.res, RegFile.get, E.eval, hu1_5])
      (by simp [hu2, slbR3BodySym.res, RegFile.get, E.eval, BinOp.eval, hu1_8, hadd1])
      hu2_11
    refine ⟨t, Steps.of_eq (hstSb.trans (hstB.trans hstT))
        (by simp [slbR3BodySym.res]; omega) (by simp [slbR3BodySym.res]; omega),
      htpc, ht8, hreg1.pcComp (hreg2.pcComp hregT), ?_, ?_, ?_⟩
    · intro i hki hin
      by_cases hik : i = k
      · subst hik
        rw [hbytOutT (BitVec.ofNat 64 (ptr0 + i)) (fun j hj1 hj2 heq => by
          have := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)]
        unfold MachineState.getByte; rw [hmem2, hu1, MachineState.getMem_setPC]
        change (s.setByte (s.getReg .x8 + signExtend12 0#12) _).getByte (BitVec.ofNat 64 (ptr0 + i)) = _
        rw [haddr, getByte_setByte_eq, hbyte_eq]
      · exact hbytT i (by omega) hin
    · intro a ha
      rw [hbytOutT a (fun i hi1 hi2 => ha i (by omega) hi2)]
      unfold MachineState.getByte; rw [hmem2, hu1, MachineState.getMem_setPC]
      change (s.setByte (s.getReg .x8 + signExtend12 0#12) _).getByte a = s.getByte a
      rw [haddr, getByte_setByte_ne _ _ _ _ (ha k le_rfl (by omega))]
    · intro wa hwa
      rw [hmemOutT wa (fun i hi1 hi2 => hwa i (by omega) hi2), hmem2, hu1, MachineState.getMem_setPC,
        haddr, getMem_setByte_ne _ _ _ _ (hwa k le_rfl (by omega))]

theorem storeLeR3_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_store_le_bytes) (s : MachineState) (hpc : s.pc = base + 4#64)
    (ptr val : Word) (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hmem : ptr.toNat + n ≤ 0x1000000)
    (hx8 : s.getReg .x8 = ptr) (ha1 : s.getReg .x11 = val) (ha2 : s.getReg .x12 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps image s (2 + 4 * n) (2 + 4 * n) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x8 = ptr + BitVec.ofNat 64 n ∧
      RegsPreserved storeLeR3Clob s t ∧
      (∀ i < n, t.getByte (ptr + BitVec.ofNat 64 i) = val.extractLsb' (8 * i) 8) ∧
      (∀ a : Word, (∀ i < n, a ≠ ptr + BitVec.ofNat 64 i) → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, (∀ i < n, wa ≠ alignToDword (ptr + BitVec.ofNat 64 i)) → t.getMem wa = s.getMem wa) := by
  have hstI := symRun_reloc slbR3Init1Sym rfl (CodeAt.sub hcode 1 1 (by decide)) s hpc
    (by simp [Result.obligs, slbR3Init1Sym.res, Oblig.all])
  set u1 := slbR3Init1Sym.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [hu1, SymState.toState_pc, slbR3Init1Sym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregI : RegsPreserved storeLeR3Clob s u1 := SymState.regsPreserved rfl s _
  have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hptr_eq : ptr = BitVec.ofNat 64 ptr.toNat := BitVec.eq_of_toNat_eq (by simp)
  have hadd_i : ∀ i, ptr + BitVec.ofNat 64 i = BitVec.ofNat 64 (ptr.toNat + i) := fun i => by
    conv_lhs => rw [hptr_eq]; exact bv_ofNat_add _ _
  obtain ⟨u2, hstL, hu2pc, hu2_8, hregL, hbytL, hbytOutL, hmemOutL⟩ :=
    slbR3_loop hcode ptr.toNat n hn8 hmem val (n - 1) 0 (by omega) u1 hu1pc
      (by simp only [hu1, SymState.toState_getReg, slbR3Init1Sym.res, RegFile.get, E.eval, BinOp.eval, hx8, ha2]
          conv_lhs => rw [hptr_eq]; exact bv_ofNat_add _ _)
      (by simp only [hu1, SymState.toState_getReg, slbR3Init1Sym.res, RegFile.get, E.eval, hx8, Nat.add_zero]; exact hptr_eq)
      (by simp [hu1, slbR3Init1Sym.res, RegFile.get, E.eval, ha1])
  have hret := Steps.of_ret hcode 6 rfl u2 hu2pc
  have hregAll := hregI.pcComp hregL
  refine ⟨_, Steps.of_eq (hstI.trans (hstL.trans hret))
      (by simp [slbR3Init1Sym.res]; omega) (by simp [slbR3Init1Sym.res]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u2.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)]
  · rw [MachineState.getReg_setPC, hu2_8, hadd_i n]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro i hi; rw [hadd_i i]; unfold MachineState.getByte; rw [MachineState.getMem_setPC]; exact hbytL i (Nat.zero_le _) hi
  · intro a ha
    have h1 := hbytOutL a (fun i _ hi => by rw [← hadd_i i]; exact ha i hi)
    unfold MachineState.getByte at h1 ⊢
    rw [MachineState.getMem_setPC, h1, hmemI]
  · intro wa hwa; rw [MachineState.getMem_setPC, hmemOutL wa (fun i _ hi => by rw [← hadd_i i]; exact hwa i hi), hmemI]

theorem store8R3_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_store_le_bytes) (s : MachineState) (hpc : s.pc = base)
    (ptr val : Word) (hmem : ptr.toNat + 8 ≤ 0x1000000)
    (hx8 : s.getReg .x8 = ptr) (ha1 : s.getReg .x11 = val) :
    ∃ t : MachineState,
      Steps image s 35 35 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x8 = ptr + 8#64 ∧
      RegsPreserved store8R3Clob s t ∧
      (∀ i < 8, t.getByte (ptr + BitVec.ofNat 64 i) = val.extractLsb' (8 * i) 8) ∧
      (∀ a : Word, (∀ i < 8, a ≠ ptr + BitVec.ofNat 64 i) → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, (∀ i < 8, wa ≠ alignToDword (ptr + BitVec.ofNat 64 i)) → t.getMem wa = s.getMem wa) := by
  have hst0 := symRun_reloc slbR3Init0Sym rfl (CodeAt.sub hcode 0 1 (by decide)) s (by rw [hpc]; exact (BitVec.add_zero base).symm)
    (by simp [Result.obligs, slbR3Init0Sym.res, Oblig.all])
  set u := slbR3Init0Sym.res.st.toState s _ with hu
  have hupc : u.pc = base + 4#64 := by
    simp only [hu, SymState.toState_pc, slbR3Init0Sym.res, E.eval]; exact bv_reloc_off base 0#64 0x1004#64 4#64 rfl
  have hreg0 : RegsPreserved [.x12] s u := SymState.regsPreserved rfl s _
  have hmem0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨t, hst1, htpc, ht8, hreg1, hbyt, hbytOut, hmemOut⟩ :=
    storeLeR3_spec hcode u hupc ptr val 8 (by decide) (by decide) hmem
      ((hreg0 .x8 (by decide)).trans hx8) ((hreg0 .x11 (by decide)).trans ha1) rfl
  refine ⟨t, Steps.of_eq (hst0.trans hst1) rfl rfl, htpc.trans (by rw [hreg0 .x1 (by decide)]), ht8,
    (hreg0.pcWeaken (by decide)).pcComp (hreg1.pcWeaken (by decide)), hbyt,
    fun a ha => (hbytOut a ha).trans (by unfold MachineState.getByte; rw [hmem0]),
    fun wa hwa => (hmemOut wa hwa).trans (hmem0 wa)⟩

theorem ps_call_store_le
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_store_le_bytes + 4#64)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx))
    (ptr val : Word) (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (hlo : 0x50 ≤ ptr.toNat) (hhi : ptr.toNat + n ≤ 0xb28)
    (hx8 : s.getReg .x8 = ptr) (ha1 : s.getReg .x11 = val) (ha2 : s.getReg .x12 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps signImage s (3 + 4 * n) (3 + 4 * n) t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x8 = ptr + BitVec.ofNat 64 n ∧
      RegsPreserved (.x1 :: storeLeR3Clob) s t ∧
      MemEqOutside [(0x50, 0xb28)] s t ∧
      (∀ i < n, t.getByte (ptr + BitVec.ofNat 64 i) = val.extractLsb' (8 * i) 8) ∧
      (∀ a : Word, (∀ i < n, a ≠ ptr + BitVec.ofNat 64 i) → t.getByte a = s.getByte a) := by
  obtain ⟨s1, hjal, hs1pc, hs1r, hs1m, hra⟩ := pk_call codeAt_SG_pack_sig idx w imm _ hw hdec htgt s hpc
  obtain ⟨t, hst, htpc, ht8, htpr, hbyt, hbytOut, hmemOut⟩ :=
    storeLeR3_spec codeAt_SG_store_le_bytes s1 hs1pc ptr val n hn1 hn8 (by omega)
      ((hs1r .x8 (by decide)).trans hx8) ((hs1r .x11 (by decide)).trans ha1) ((hs1r .x12 (by decide)).trans ha2)
  refine ⟨t, Steps.of_eq (hjal.trans hst) (by omega) (by omega), htpc.trans hra, ht8, ?_, ?_, hbyt, fun a ha => ?_⟩
  · intro r hr
    rw [htpr r (fun h => hr (List.mem_cons_of_mem _ h)), hs1r r (fun h => hr (h ▸ List.mem_cons_self ..))]
  · intro wa hwa
    have hwa' := hwa (0x50, 0xb28) (List.mem_cons_self ..)
    dsimp only at hwa'
    rw [hmemOut wa (fun i hi heq => by
      have hn := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hn
      omega), hs1m]
  · rw [hbytOut a ha]; unfold MachineState.getByte; rw [hs1m]

theorem ps_call_store8
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx))
    (ptr val : Word) (hlo : 0x50 ≤ ptr.toNat) (hhi : ptr.toNat + 8 ≤ 0xb28)
    (hx8 : s.getReg .x8 = ptr) (ha1 : s.getReg .x11 = val) :
    ∃ t : MachineState,
      Steps signImage s 36 36 t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x8 = ptr + 8#64 ∧
      RegsPreserved (.x1 :: store8R3Clob) s t ∧
      MemEqOutside [(0x50, 0xb28)] s t ∧
      (∀ i < 8, t.getByte (ptr + BitVec.ofNat 64 i) = val.extractLsb' (8 * i) 8) ∧
      (∀ a : Word, (∀ i < 8, a ≠ ptr + BitVec.ofNat 64 i) → t.getByte a = s.getByte a) := by
  obtain ⟨s1, hjal, hs1pc, hs1r, hs1m, hra⟩ := pk_call codeAt_SG_pack_sig idx w imm _ hw hdec htgt s hpc
  obtain ⟨t, hst, htpc, ht8, htpr, hbyt, hbytOut, hmemOut⟩ :=
    store8R3_spec codeAt_SG_store_le_bytes s1 hs1pc ptr val (by omega)
      ((hs1r .x8 (by decide)).trans hx8) ((hs1r .x11 (by decide)).trans ha1)
  refine ⟨t, Steps.of_eq (hjal.trans hst) rfl rfl, htpc.trans hra, ht8, ?_, ?_, hbyt, fun a ha => ?_⟩
  · intro r hr
    rw [htpr r (fun h => hr (List.mem_cons_of_mem _ h)), hs1r r (fun h => hr (h ▸ List.mem_cons_self ..))]
  · intro wa hwa
    have hwa' := hwa (0x50, 0xb28) (List.mem_cons_self ..)
    dsimp only at hwa'
    rw [hmemOut wa (fun i hi heq => by
      have hn := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hn
      omega), hs1m]
  · rw [hbytOut a ha]; unfold MachineState.getByte; rw [hs1m]

private def malPre  : List (BitVec 32) := CODE_muladd_limbs32.take 4
private def malIter : List (BitVec 32) := (CODE_muladd_limbs32.drop 4).take 9

shrincs_block malPreSym  := symRun {} malPre  0x1000#64 8
shrincs_block malIterSym := symRun {} malIter 0x1000#64 12

private theorem malIndepPre  : allPcIndep malPre  = true := rfl
private theorem malIndepIter : allPcIndep malIter = true := rfl

private theorem malPresPre  : regFilePreserved [.x5, .x6, .x7] malPreSym.res.st.regs = true := rfl
private theorem malPresIter : regFilePreserved [.x5, .x7, .x28, .x29] malIterSym.res.st.regs = true := rfl
private theorem malMemPre   : malPreSym.res.st.mem = [] := rfl

private theorem mulAddLimbs32_drop (D : Nat) (ls : List Nat) (k c : Nat) (hk : k < ls.length) :
    let l := ls.getD k 0
    let v := l * D + c
    FracCodec.mulAddLimbs32 D (ls.drop k) c =
      (v % 2 ^ 32 :: (FracCodec.mulAddLimbs32 D (ls.drop (k + 1)) (v / 2 ^ 32)).1,
       (FracCodec.mulAddLimbs32 D (ls.drop (k + 1)) (v / 2 ^ 32)).2) := by
  have hcons : ls.drop k = ls[k] :: ls.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hget : ls.getD k 0 = ls[k] := by simp [List.getD_eq_getElem?_getD, hk]
  dsimp only; rw [hcons, hget, FracCodec.mulAddLimbs32]

private theorem muladd_loop {image : Image} (hc : CodeAt image SG_PC_muladd_limbs32 CODE_muladd_limbs32)
    (D : Nat) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = 40) (hok : FracCodec.LimbsOK ls) :
    ∀ (rem k c : Nat), k + rem = 40 → rem > 0 → c < 2 ^ 32 →
    ∀ (s : MachineState),
      s.pc = SG_PC_muladd_limbs32 + 0x10#64 →
      s.getReg .x10 = BitVec.ofNat 64 D →
      s.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) →
      s.getReg .x6 = ADDR_SMALL_LIMBS + 320#64 →
      s.getReg .x7 = BitVec.ofNat 64 c →
      (∀ i, k ≤ i → i < 40 → s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (ls.getD i 0)) →
      ∃ t : MachineState,
        Steps image s (9 * rem) (12 * rem) t ∧
        t.pc = SG_PC_muladd_limbs32 + 0x34#64 ∧
        RegsPreserved [.x5, .x7, .x28, .x29] s t ∧
        MemEqOutside [(0x1800 + 8 * k, 0x1940)] s t ∧
        (∀ i < rem, t.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + i))) =
          BitVec.ofNat 64 ((FracCodec.mulAddLimbs32 D (ls.drop k) c).1.getD i 0)) := by
  intro rem; induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem' ih =>
    intro k c hkrem _ hcLt s hpc ha0 h5 h6 h7 hmem
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_muladd_limbs32
    have hptrN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)).toNat = 0x1800 + 8 * k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
    have hst := symRun_reloc malIterSym malIndepIter (CodeAt.sub hc 4 9 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, malIterSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h5, BitVec.add_zero]
          exact pkAcc (by rw [hptrN]; omega) (by rw [hptrN]; omega))
    set s1 := malIterSym.res.st.toState s (malIterSym.res.pc.eval s + ((base + 0x10#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x5, .x7, .x28, .x29] s s1 := regsPreserved_of_sym malPresIter s _
    have hs1m : MemEqOutside [(0x1800 + 8 * k, 0x1800 + 8 * k + 8)] s s1 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [malIterSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval]; rw [h5, BitVec.add_zero]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hptrN] at h; omega)
    have hl_lt : ls.getD k 0 < 2 ^ 32 := by
      have hk44 : k < ls.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk44, Option.getD_some]
      exact hok ls[k] (List.getElem_mem hk44)
    have hno := FracCodec.mulAddStep_noOverflow hD hl_lt hcLt
    set l := ls.getD k 0
    set v := l * D + c
    have hv_eq : s.getMem (s.getReg .x5) * s.getReg .x10 + s.getReg .x7 = BitVec.ofNat 64 v := by
      rw [h5, hmem k le_rfl (by omega), ha0, h7]
      apply BitVec.eq_of_toNat_eq
      have hlD : l * D < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega : l < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : D < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64),
        bv_ofNat_toNat_of_lt hno.1, Nat.mod_eq_of_lt hlD, Nat.mod_eq_of_lt hno.1]
    have hs1_5 : s1.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [malIterSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h5, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs1_7 : s1.getReg .x7 = BitVec.ofNat 64 (v / 2 ^ 32) := by
      rw [SymState.toState_getReg]; dsimp only [malIterSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [hv_eq, show (32#64 : Word).toNat % 64 = 32 from rfl, bv_srli_toNat, bv_ofNat_toNat_of_lt hno.1]
    have hs1_cur : s1.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (v % 2 ^ 32) := by
      rw [SymState.toState_getMem]; dsimp only [malIterSym.res]
      rw [pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h5, BitVec.add_zero])]
      dsimp only [E.eval, BinOp.eval, Addr.eval]
      rw [hv_eq, show (32#64 : Word).toNat % 64 = 32 from rfl, bv_slli32_srli32, bv_ofNat_toNat_of_lt hno.1]
    have hdrop := mulAddLimbs32_drop D ls k c (by omega)
    cases rem' with
    | zero =>
      have hk43 : k = 39 := by omega
      have hs1pc : s1.pc = base + 0x34#64 := by
        rw [SymState.toState_pc]; dsimp only [malIterSym.res]
        rw [pkIte_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h5, h6]
          simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x10#64 0x1024#64 0x34#64 (by decide)
      refine ⟨s1, Steps.of_eq hst (by dsimp only [malIterSym.res]) (by dsimp only [malIterSym.res]),
        hs1pc, hs1pr, hs1m.pcWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩), ?_⟩
      intro i hi; have hi0 : i = 0 := by omega
      subst hi0; rw [Nat.add_zero, hs1_cur, hdrop]; rfl
    | succ rem'' =>
      have hs1pc : s1.pc = base + 0x10#64 := by
        rw [SymState.toState_pc]; dsimp only [malIterSym.res]
        rw [pkIte_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h5, h6]
          simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x10#64 0x1000#64 0x10#64 (by decide)
      obtain ⟨t, hst2, htpc, htpr, htm2, htmem⟩ := ih (k + 1) (v / 2 ^ 32) (by omega) (by omega) hno.2 s1 hs1pc
        ((hs1pr .x10 (by simp)).trans ha0) hs1_5 ((hs1pr .x6 (by simp)).trans h6) hs1_7
        (fun i hi1 hi2 => (hs1m _ (fun r hr => by
          simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega)).trans
          (hmem i (by omega) hi2))
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by dsimp only [malIterSym.res]; omega) (by dsimp only [malIterSym.res]; omega),
        htpc, hs1pr.pcComp htpr,
        (hs1m.pcWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
          (htm2.pcWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)), ?_⟩
      intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, htm2 _ (fun r hr => by simp at hr; subst hr; left; rw [hptrN]; omega), hs1_cur, hdrop]; rfl
      | succ i' =>
        rw [show k + (i' + 1) = (k + 1) + i' by omega, htmem i' (by omega), hdrop]; rfl

theorem muladdLimbs32_spec {image : Image} (hc : CodeAt image SG_PC_muladd_limbs32 CODE_muladd_limbs32)
    (D carry : Nat) (ls : List Nat) (hD : D ≤ 2 ^ 32) (hcarry : carry < 2 ^ 32)
    (s : MachineState) (hpc : s.pc = SG_PC_muladd_limbs32)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 carry)
    (hls : LimbsAt s ls) :
    ∃ t : MachineState,
      Steps image s 365 485 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1940)] s t ∧
      LimbsAt t (FracCodec.mulAddLimbs32 D ls carry).1 := by
  set base := SG_PC_muladd_limbs32
  have hstPre := symRun_reloc malPreSym malIndepPre (CodeAt.sub hc 0 4 (by decide)) s hpc (by trivial)
  set s1 := malPreSym.res.st.toState s (malPreSym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x10#64 := by
    rw [SymState.toState_pc]; dsimp only [malPreSym.res, E.eval]; exact bv_reloc_off base 0#64 0x1010#64 0x10#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x7] s s1 := regsPreserved_of_sym malPresPre s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil malMemPre s _
  obtain ⟨s2, hstL, hs2pc, hs2pr, hs2m, hs2limbs⟩ := muladd_loop hc D hD ls hls.1 hls.2.1 40 0 carry rfl (by decide) hcarry s1 hs1pc
    ((hs1pr .x10 (by simp)).trans ha0)
    (by rw [SymState.toState_getReg]; dsimp only [malPreSym.res, RegFile.get, E.eval, BinOp.eval]; decide)
    (by rw [SymState.toState_getReg]; dsimp only [malPreSym.res, RegFile.get, E.eval, BinOp.eval]; decide)
    (by rw [SymState.toState_getReg]; dsimp only [malPreSym.res, RegFile.get, E.eval, BinOp.eval]; exact ha1)
    (fun i _ hi => (hs1m _).trans (hls.2.2 i hi))
  have hret := Steps.of_ret hc 13 rfl s2 hs2pc
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  have hok' := (FracCodec.mulAddLimbs32_ok hD hls.2.1 hcarry).1
  refine ⟨t, Steps.of_eq ((hstPre.trans hstL).trans hret) (by dsimp only [malPreSym.res]) (by dsimp only [malPreSym.res]),
    by dsimp only [t, MachineState.setPC]; rw [hs2pr .x1 (by simp), hs1pr .x1 (by simp)],
    fun r hr => by
      dsimp only [t]; rw [MachineState.getReg_setPC, hs2pr r (fun h => hr (by revert h; cases r <;> decide)),
        hs1pr r (fun h => hr (by revert h; cases r <;> decide))],
    fun a ha => by dsimp only [t]; rw [MachineState.getMem_setPC, hs2m a ha, hs1m a],
    ⟨by rw [FracCodec.length_mulAddLimbs32, hls.1], hok', fun i hi => by
      dsimp only [t]; rw [MachineState.getMem_setPC]; simpa using hs2limbs i hi⟩⟩

/-- A call of `muladd_limbs32` when the result fits. -/
theorem ps_call_muladd
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_muladd_limbs32)
    (D carry : Nat) (ls : List Nat) (hD : D ≤ 2 ^ 32) (hcarry : carry < 2 ^ 32)
    (hfit : FracCodec.ofLimbs ls * D + carry < 2 ^ (32 * 40))
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 carry)
    (hls : LimbsAt s ls) :
    ∃ (ls' : List Nat) (t : MachineState),
      Steps signImage s 366 486 t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1940)] s t ∧
      LimbsAt t ls' ∧
      FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * D + carry := by
  obtain ⟨s1, hjal, hs1pc, hs1r, hs1m, hra⟩ := pk_call codeAt_SG_pack_sig idx w imm _ hw hdec htgt s hpc
  obtain ⟨t, hst, htpc, htpr, htm, htls⟩ := muladdLimbs32_spec codeAt_SG_muladd_limbs32 D carry ls hD hcarry s1 hs1pc
    ((hs1r .x10 (by decide)).trans ha0) ((hs1r .x11 (by decide)).trans ha1) (hls.of_memEq hs1m)
  have hsp := FracCodec.mulAddLimbs32_spec D ls carry
  rw [hls.1] at hsp
  have hc0 : (FracCodec.mulAddLimbs32 D ls carry).2 = 0 := by
    by_contra hne
    have hge : 2 ^ (32 * 40) ≤ 2 ^ (32 * 40) * (FracCodec.mulAddLimbs32 D ls carry).2 :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
    omega
  rw [hc0, Nat.mul_zero, Nat.add_zero] at hsp
  refine ⟨(FracCodec.mulAddLimbs32 D ls carry).1, t,
    Steps.of_eq (hjal.trans hst) (by decide) (by decide), htpc.trans hra, fun r hr => ?_, fun a ha => (htm a ha).trans (hs1m a), htls, hsp⟩
  rw [htpr r (fun h => hr (List.mem_cons_of_mem _ h)), hs1r r (fun h => hr (h ▸ List.mem_cons_self ..))]


/-! ### Frame of the body -/

/-- Registers that the body after `s3` is set may change. -/
def bodyClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x20, .x21, .x22, .x23]
def bodyRange : List (Nat × Nat) := [(80, 2856), (0x1800, 0x1fd0), (0x3600, 0x3810)]
def Fr (s t : MachineState) : Prop := RegsPreserved bodyClob s t ∧ MemEqOutside bodyRange s t

theorem Fr.refl (s : MachineState) : Fr s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem Fr.trans {s t u : MachineState} (h : Fr s t) (h' : Fr t u) : Fr s u := ⟨h.1.pcComp h'.1, h.2.trans h'.2⟩
/-- A run that changes no memory. -/
theorem Fr.mk' {c : List Reg} {s t : MachineState} (h : RegsPreserved c s t) (hc : ∀ r ∈ c, r ∈ bodyClob) (hm : ∀ a, t.getMem a = s.getMem a) : Fr s t :=
  ⟨h.pcWeaken hc, fun a _ => hm a⟩

theorem Fr.sig {s t : MachineState} {p : ParsedSig} (h : Fr s t) (hs : PkIn s p) : PkIn t p :=
  pkIn_of_memEqOutside hs h.2 (by decide) (by decide)
theorem Fr.nd {s t : MachineState} {nds : List Node} {q : HTPos} (h : Fr s t) (hs : NdIn s nds q) : NdIn t nds q :=
  ndIn_of_memEqOutside hs h.2 (by decide) (by decide)
theorem Fr.ro {s t : MachineState} (h : Fr s t) (hs : RodataAt s) : RodataAt t := rodataAt_of_memEqOutside hs h.2 (by decide)
theorem Fr.x19 {s t : MachineState} (h : Fr s t) : t.getReg .x19 = s.getReg .x19 := h.1 .x19 (by decide)

/-! ### Digits already written -/

/-- Digits `a` to `b - 1` of the mixed-radix part are in place. -/
def Digs (s : MachineState) (p : ParsedSig) (a b : Nat) : Prop :=
  ∀ k, a ≤ k → k < b → s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ((smallDigits p).getD k 0)

theorem digA {k : Nat} (h : k < 185) : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega

theorem Digs.keep {s t : MachineState} {p : ParsedSig} {a b : Nat} {rs : List (Nat × Nat)} (h : Digs s p a b) (hb : b ≤ 185) (hm : MemEqOutside rs s t)
    (hd : ∀ r ∈ rs, r.2 ≤ 0x1a00 + 8 * a ∨ 0x1a00 + 8 * b ≤ r.1) : Digs t p a b := fun k h1 h2 => by
  rw [hm _ fun r hr => by rw [digA (by omega)]; have := hd r hr; omega]
  exact h k h1 h2

theorem Digs.memEq {s t : MachineState} {p : ParsedSig} {a b : Nat} (h : Digs s p a b) (hm : ∀ x, t.getMem x = s.getMem x) : Digs t p a b :=
  fun k h1 h2 => (hm _).trans (h k h1 h2)

theorem Digs.snoc {s : MachineState} {p : ParsedSig} {a b : Nat} (h : Digs s p a b)
    (h' : s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * b)) = BitVec.ofNat 64 ((smallDigits p).getD b 0)) : Digs s p a (b + 1) := fun k h1 h2 => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | rfl
  · exact h k h1 h3
  · exact h'

theorem SigBytesAt.memEq {s t : MachineState} {p : ParsedSig} {n : Nat} (h : SigBytesAt s p n) (hm : ∀ x, t.getMem x = s.getMem x) : SigBytesAt t p n :=
  fun k hk => by unfold MachineState.getByte; rw [hm]; exact h k hk

/-! ### A store that extends the signature -/

theorem bufA {n : Nat} (h : n ≤ 2768) : (0x50#64 + BitVec.ofNat 64 n).toNat = 0x50 + n := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Only the first `m'` of the `m` stored bytes belong to the signature so far (`store_le` entry at `+4`). -/
theorem ps_store' (p : ParsedSig) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_store_le_bytes + 4#64)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx)) (n m m' : Nat) (hm' : m' ≤ m) (val : Word) (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (hn : n + m ≤ 2762)
    (hx8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 n) (ha1 : s.getReg .x11 = val) (ha2 : s.getReg .x12 = BitVec.ofNat 64 m)
    (hsig : SigBytesAt s p n) (hbits : ∀ k < 8 * m', (encodeSig p).getLsbD (8 * n + k) = val.getLsbD k) :
    ∃ t, Steps signImage s (3 + 4 * m) (3 + 4 * m) t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (n + m) ∧
      RegsPreserved (.x8 :: callerClob) s t ∧ MemEqOutside [(0x50, 0xb28)] s t ∧ SigBytesAt t p (n + m') := by
  have hN := bufA (n := n) (by omega)
  obtain ⟨t, st, tp, t8, tr, tm, tb, tz⟩ := ps_call_store_le idx w imm hw hdec htgt s hpc _ val m hm1 hm8 (by rw [hN]; omega) (by rw [hN]; omega) hx8 ha1 ha2
  refine ⟨t, st, tp, by rw [t8, BitVec.add_assoc, bv_ofNat_add], tr.pcWeaken (by decide), tm, fun k hk => ?_⟩
  by_cases h : k < n
  · rw [tz _ fun b hb he => ?_]
    · exact hsig k h
    · have := congrArg BitVec.toNat he; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  · obtain ⟨b, rfl⟩ : ∃ b, k = n + b := ⟨k - n, by omega⟩
    rw [← bv_ofNat_add, ← BitVec.add_assoc, tb b (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', ← hbits (8 * b + i) (by omega), show 8 * n + (8 * b + i) = 8 * (n + b) + i by omega]

theorem ps_store (p : ParsedSig) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_store_le_bytes + 4#64)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx)) (n m : Nat) (val : Word) (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (hn : n + m ≤ 2758)
    (hx8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 n) (ha1 : s.getReg .x11 = val) (ha2 : s.getReg .x12 = BitVec.ofNat 64 m)
    (hsig : SigBytesAt s p n) (hbits : ∀ k < 8 * m, (encodeSig p).getLsbD (8 * n + k) = val.getLsbD k) :
    ∃ t, Steps signImage s (3 + 4 * m) (3 + 4 * m) t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (n + m) ∧
      RegsPreserved (.x8 :: callerClob) s t ∧ MemEqOutside [(0x50, 0xb28)] s t ∧ SigBytesAt t p (n + m) :=
  ps_store' p idx w imm hw hdec htgt s hpc n m m le_rfl val hm1 hm8 (by omega) hx8 ha1 ha2 hsig hbits

theorem ps_store8' (p : ParsedSig) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx)) (n m' : Nat) (hm' : m' ≤ 8) (val : Word) (hn : n + 8 ≤ 2762)
    (hx8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 n) (ha1 : s.getReg .x11 = val)
    (hsig : SigBytesAt s p n) (hbits : ∀ k < 8 * m', (encodeSig p).getLsbD (8 * n + k) = val.getLsbD k) :
    ∃ t, Steps signImage s 36 36 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (n + 8) ∧
      RegsPreserved (.x8 :: callerClob) s t ∧ MemEqOutside [(0x50, 0xb28)] s t ∧ SigBytesAt t p (n + m') := by
  have hN := bufA (n := n) (by omega)
  obtain ⟨t, st, tp, t8, tr, tm, tb, tz⟩ := ps_call_store8 idx w imm hw hdec htgt s hpc _ val (by rw [hN]; omega) (by rw [hN]; omega) hx8 ha1
  refine ⟨t, st, tp, by rw [t8, BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add], tr.pcWeaken (by decide), tm, fun k hk => ?_⟩
  by_cases h : k < n
  · rw [tz _ fun b hb he => ?_]
    · exact hsig k h
    · have := congrArg BitVec.toNat he; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  · obtain ⟨b, rfl⟩ : ∃ b, k = n + b := ⟨k - n, by omega⟩
    rw [← bv_ofNat_add, ← BitVec.add_assoc, tb b (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', ← hbits (8 * b + i) (by omega), show 8 * n + (8 * b + i) = 8 * (n + b) + i by omega]

theorem ps_store8 (p : ParsedSig) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx)) (n : Nat) (val : Word) (hn : n + 8 ≤ 2758)
    (hx8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 n) (ha1 : s.getReg .x11 = val)
    (hsig : SigBytesAt s p n) (hbits : ∀ k < 64, (encodeSig p).getLsbD (8 * n + k) = val.getLsbD k) :
    ∃ t, Steps signImage s 36 36 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (n + 8) ∧
      RegsPreserved (.x8 :: callerClob) s t ∧ MemEqOutside [(0x50, 0xb28)] s t ∧ SigBytesAt t p (n + 8) :=
  ps_store8' p idx w imm hw hdec htgt s hpc n 8 le_rfl val (by omega) hx8 ha1 hsig hbits

/-! ### Two stores: the low and the high word at `s4` (R3: 5 words, advances `s0`) -/

private def pA : List (BitVec 32) := [0x000a3583#32]
private def pB : List (BitVec 32) := [0x008a3583#32]
shrincs_block pASym := symRun {} pA 0x1000#64 10
shrincs_block pBSym := symRun {} pB 0x1000#64 10
shrincs_block li7Sym := symRun {} [0x00700613#32] 0x1000#64 10
shrincs_block li5Sym := symRun {} [0x00500613#32] 0x1000#64 10
shrincs_block li3Sym := symRun {} [0x00300613#32] 0x1000#64 10
private theorem pAi : allPcIndep pA = true := rfl
private theorem pBi : allPcIndep pB = true := rfl
def liW (m : Nat) : BitVec 32 := if m = 7 then 0x00700613#32 else if m = 5 then 0x00500613#32 else 0x00300613#32

/-- `li a2, m`. -/
private theorem li_run (m : Nat) (hm : m = 7 ∨ m = 5 ∨ m = 3) {b : Word} (hc : CodeAt signImage b [liW m]) (s : MachineState) (hpc : s.pc = b) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = b + 4#64 ∧ t.getReg .x12 = BitVec.ofNat 64 m ∧ RegsPreserved [.x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  rcases hm with rfl | rfl | rfl
  · exact ⟨_, symRun_reloc li7Sym rfl hc s hpc (by trivial), bv_reloc_eq b _ _ rfl, rfl, regsPreserved_of_sym rfl s _, SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_, symRun_reloc li5Sym rfl hc s hpc (by trivial), bv_reloc_eq b _ _ rfl, rfl, regsPreserved_of_sym rfl s _, SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_, symRun_reloc li3Sym rfl hc s hpc (by trivial), bv_reloc_eq b _ _ rfl, rfl, regsPreserved_of_sym rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem ps_pair (p : ParsedSig) (idx m : Nat) (hm : m = 7 ∨ m = 5 ∨ m = 3) (hcA : (CODE_pack_sig.drop idx).take 1 = pA)
    (hcB : (CODE_pack_sig.drop (idx + 2)).take 1 = pB) (hcL : (CODE_pack_sig.drop (idx + 3)).take 1 = [liW m]) (w1 w2 : BitVec 32) (i1 i2 : BitVec 21)
    (hw1 : CODE_pack_sig[idx + 1]? = some w1) (hd1 : decodeInstruction w1 = some (.base (.JAL .x1 i1)))
    (ht1 : SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) + signExtend21 i1 = SG_PC_store_le_bytes)
    (hw2 : CODE_pack_sig[idx + 4]? = some w2) (hd2 : decodeInstruction w2 = some (.base (.JAL .x1 i2)))
    (ht2 : SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 4)) + signExtend21 i2 = SG_PC_store_le_bytes + 4#64) (hlen : idx + 5 ≤ CODE_pack_sig.length)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx)) (n : Nat) (hn : n + (8 + m) ≤ 2758) (src : Nat) (hs8 : src % 8 = 0)
    (hs1 : 0xb28 ≤ src) (hs2 : src ≤ 0x4000) (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 n) (h20 : s.getReg .x20 = BitVec.ofNat 64 src)
    (hsig : SigBytesAt s p n) (hlo : ∀ k < 64, (encodeSig p).getLsbD (8 * n + k) = (s.getMem (BitVec.ofNat 64 src)).getLsbD k)
    (hhi : ∀ k < 8 * m, (encodeSig p).getLsbD (8 * n + 64 + k) = (s.getMem (BitVec.ofNat 64 src + 8#64)).getLsbD k) :
    ∃ t, Steps signImage s (42 + 4 * m) (42 + 4 * m) t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 5)) ∧
      t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (n + (8 + m)) ∧
      RegsPreserved (.x8 :: callerClob) s t ∧ MemEqOutside [(0x50, 0xb28)] s t ∧ SigBytesAt t p (n + (8 + m)) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hN : (BitVec.ofNat 64 src).toNat = src := bv_ofNat_toNat_of_lt (by omega)
  have hN8 : (BitVec.ofNat 64 src + 8#64).toNat = src + 8 := by rw [BitVec.toNat_add, hN]; simp only [BitVec.toNat_ofNat]; omega
  have hpcn : ∀ a b : Nat, SG_PC_pack_sig + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 (4 * b) = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (a + b)) :=
    fun a b => by rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add]
  have hca := CodeAt.sub codeAt_SG_pack_sig idx 1 (by omega); rw [hcA] at hca
  have r1 := symRun_reloc pASym pAi hca s hpc
    (by dsimp only [Result.obligs, Oblig.all, pASym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h20, BitVec.add_zero]; exact pkAcc (by rw [hN]; omega) (by rw [hN]; omega))
  set s1 := pASym.res.st.toState s _ with e1
  have p1 : s1.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [← hpcn]; exact bv_reloc_eq _ _ _ rfl
  have g1 : RegsPreserved [.x11] s s1 := regsPreserved_of_sym rfl s _
  have m1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨s2, r2, p2, s2_8, g2, m2, b2⟩ := ps_store8 p (idx + 1) w1 i1 hw1 hd1 ht1 s1 p1 n (s.getMem (BitVec.ofNat 64 src)) (by omega)
    ((g1 .x8 (by decide)).trans h8)
    (by rw [e1, SymState.toState_getReg]; dsimp only [pASym.res, RegFile.get, E.eval, Addr.eval]; rw [h20]) (hsig.memEq m1) hlo
  have g2' : RegsPreserved (.x8 :: callerClob) s s2 := (g1.pcWeaken (by decide)).pcComp g2
  have m2' : MemEqOutside [(0x50, 0xb28)] s s2 := fun a ha => (m2 a ha).trans (m1 a)
  have hr1 : s2.getMem (BitVec.ofNat 64 src + 8#64) = s.getMem (BitVec.ofNat 64 src + 8#64) :=
    m2' _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [hN8]; show 0xb28 ≤ _; omega)
  have hcb := CodeAt.sub codeAt_SG_pack_sig (idx + 2) 1 (by omega); rw [hcB] at hcb
  have r3 := symRun_reloc pBSym pBi hcb s2 p2
    (by dsimp only [Result.obligs, Oblig.all, pBSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [g2' .x20 (by decide), h20]; exact pkAcc (by rw [hN8]; omega) (by rw [hN8]; omega))
  set s3 := pBSym.res.st.toState s2 _ with e3
  have p3 : s3.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 3)) := by
    rw [show idx + 3 = idx + 2 + 1 from rfl, ← hpcn]; exact bv_reloc_eq _ _ _ rfl
  have g3 : RegsPreserved [.x11] s2 s3 := regsPreserved_of_sym rfl s2 _
  have m3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rfl s2 _
  have hcl := CodeAt.sub codeAt_SG_pack_sig (idx + 3) 1 (by omega); rw [hcL] at hcl
  obtain ⟨s4, r4, p4, v4, g4, m4⟩ := li_run m hm hcl s3 p3
  obtain ⟨s5, r5, p5, s5_8, g5, m5, b5⟩ := ps_store p (idx + 4) w2 i2 hw2 hd2 ht2 s4 (by rw [p4]; exact hpcn (idx + 3) 1) (n + 8) m
    (s.getMem (BitVec.ofNat 64 src + 8#64)) (by omega) (by omega) (by omega)
    ((g4 .x8 (by decide)).trans ((g3 .x8 (by decide)).trans s2_8))
    (by rw [g4 .x11 (by decide), e3, SymState.toState_getReg]; dsimp only [pBSym.res, RegFile.get, E.eval, Addr.eval]
        rw [g2' .x20 (by decide), h20]; exact hr1)
    v4 ((b2.memEq m3).memEq m4) (fun k hk => by rw [← hhi k hk, show 8 * (n + 8) + k = 8 * n + 64 + k by omega])
  refine ⟨s5, Steps.of_eq ((((r1.trans r2).trans r3).trans r4).trans r5) ?_ ?_, p5, by rw [s5_8, Nat.add_assoc],
    ((g2'.pcComp (g3.pcWeaken (by decide))).pcComp (g4.pcWeaken (by decide))).pcComp g5,
    m2'.trans (fun a ha => (m5 a ha).trans ((m4 a).trans (m3 a))), by rw [← Nat.add_assoc]; exact b5⟩
  · dsimp only [pASym.res, pBSym.res]; omega
  · dsimp only [pASym.res, pBSym.res]; omega

/-! ### Loops -/

/-- A loop of `N` passes of at most `K` steps, each a frame step. -/
theorem loop_run {Inv : Nat → MachineState → Prop} (N K : Nat)
    (step : ∀ i < N, ∀ s, Inv i s → ∃ t k, k ≤ K ∧ Steps signImage s k k t ∧ Inv (i + 1) t ∧ Fr s t) (s : MachineState) (h0 : Inv 0 s) :
    ∃ t k, k ≤ K * N ∧ Steps signImage s k k t ∧ Inv N t ∧ Fr s t := by
  suffices h : ∀ n ≤ N, ∃ t k, k ≤ K * n ∧ Steps signImage s k k t ∧ Inv n t ∧ Fr s t from h N le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨s, 0, by omega, Steps.refl .., h0, Fr.refl s⟩
  | succ n ih =>
    intro hn
    obtain ⟨t, k, hk, st, hi, hf⟩ := ih (by omega)
    obtain ⟨u, k', hk', st', hi', hf'⟩ := step n (by omega) t hi
    exact ⟨u, k + k', by rw [Nat.mul_succ]; omega, st.trans st', hi', hf.trans hf'⟩


/-! ### The number from digit `k` on -/

def tailVal (p : ParsedSig) (k : Nat) : Nat := FracCodec.encode (smallRad.drop k) ((smallDigits p).drop k)

theorem smallDigits_lt_rad {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k < 185) : (smallDigits p).getD k 0 < smallRad.getD k 0 := by
  have h := (FracCodec.valid_iff_getD smallRad (smallDigits p)).mp (valid_smallDigits hp)
  exact h.2 k (by rw [smallDigits_length]; exact hk)

theorem tailVal_step (p : ParsedSig) (k : Nat) (hk : k < 185) : tailVal p k = (smallDigits p).getD k 0 + smallRad.getD k 0 * tailVal p (k + 1) := by
  have hrl : k < smallRad.length := by rw [smallRad_length]; exact hk
  have hxl : k < (smallDigits p).length := by rw [smallDigits_length]; exact hk
  unfold tailVal
  rw [List.drop_eq_getElem_cons hrl, List.drop_eq_getElem_cons hxl, FracCodec.encode_cons, List.getD_eq_getElem _ _ hrl, List.getD_eq_getElem _ _ hxl]

theorem tailVal_185 (p : ParsedSig) : tailVal p 185 = 0 := by
  unfold tailVal; rw [List.drop_eq_nil_of_le (by rw [smallRad_length]), FracCodec.encode_nil_left]

theorem tailVal_lt {p : ParsedSig} (hp : Encodable p) : ∀ k, k ≤ 185 → tailVal p k < 2 ^ (32 * 40) := by
  have h0 : tailVal p 0 < 2 ^ (32 * 40) :=
    lt_of_lt_of_le (lt_of_lt_of_le (FracCodec.encode_lt (valid_smallDigits hp)) smallRad_prod) (Nat.pow_le_pow_right (by decide) (by decide))
  intro k
  induction k with
  | zero => exact fun _ => h0
  | succ k ih =>
    intro hk
    refine lt_of_le_of_lt ?_ (ih (by omega))
    have hr := smallDigits_lt_rad hp k (by omega)
    rw [tailVal_step p k (by omega)]
    exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_left _ _)

theorem rad_tri : ∀ j < 56, ∀ i < 3, smallRad.getD (17 + 3 * j + i) 0 = 135 := by decide +kernel
theorem rad_head_le : ∀ k < 17, smallRad.getD k 0 ≤ 2 ^ 32 := by decide +kernel

/-! ### Blocks -/

private def tI : List (BitVec 32) := (CODE_pack_sig.drop 139).take 3
private def tC : List (BitVec 32) := (CODE_pack_sig.drop 142).take 9
private def tD : List (BitVec 32) := (CODE_pack_sig.drop 152).take 2
private def hI : List (BitVec 32) := (CODE_pack_sig.drop 154).take 2
private def hA : List (BitVec 32) := (CODE_pack_sig.drop 156).take 2
private def hD : List (BitVec 32) := (CODE_pack_sig.drop 159).take 3
shrincs_block tCSym := symRun {} tC 0x1000#64 20
shrincs_block tDSym := symRun {} tD 0x1000#64 10
shrincs_block tISym := symRun {} tI 0x1000#64 10
shrincs_block hISym := symRun {} hI 0x1000#64 10
shrincs_block hASym := symRun {} hA 0x1000#64 10
shrincs_block hDSym := symRun {} hD 0x1000#64 10
private theorem tCi : allPcIndep tC = true := rfl
private theorem tDi : allPcIndep tD = true := rfl
private theorem tIi : allPcIndep tI = true := rfl
private theorem hIi : allPcIndep hI = true := rfl
private theorem hAi : allPcIndep hA = true := rfl
private theorem hDi : allPcIndep hD = true := rfl

private theorem bv_sub24 (n : Nat) : BitVec.ofNat 64 (n + 24) + 0xffffffffffffffe8#64 = BitVec.ofNat 64 n := by
  rw [← bv_ofNat_add, BitVec.add_assoc, show (BitVec.ofNat 64 24 + 0xffffffffffffffe8#64 : Word) = 0#64 from by decide, BitVec.add_zero]

private theorem bv_sub8 (n : Nat) : BitVec.ofNat 64 (n + 8) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 n := by
  rw [← bv_ofNat_add, BitVec.add_assoc, show (BitVec.ofNat 64 8 + 0xfffffffffffffff8#64 : Word) = 0#64 from by decide, BitVec.add_zero]

/-- One pass of `pm1`: three digits. -/
private theorem tri_step (p : ParsedSig) (hp : Encodable p) (j : Nat) (hj : j < 56) (ls : List Nat) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 142)) (hdg : SmallDigsAt s p) (hls : LimbsAt s ls)
    (hval : FracCodec.ofLimbs ls = tailVal p (17 + 3 * (j + 1))) (h9 : s.getReg .x9 = ADDR_SMALL_DIGS + 136#64)
    (h18 : s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (17 + 3 * j))) (h20 : s.getReg .x20 = 135#64) :
    ∃ ls' t k c, k ≤ 420 ∧ c ≤ 580 ∧ Steps signImage s k c t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if 0 < j then 142 else 154)) ∧
      t.getReg .x18 = s.getReg .x18 + 0xffffffffffffffe8#64 ∧
      RegsPreserved (.x18 :: callerClob) s t ∧ MemEqOutside [(0x1800, 0x1940)] s t ∧
      LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p (17 + 3 * j) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hoff : ∀ i < 3, ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (17 + 3 * j)) + BitVec.ofNat 64 (8 * i) =
      ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (17 + 3 * j + i)) := fun i _ => by rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add]
  have hN : ∀ i < 3, (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (17 + 3 * j + i))).toNat = 0x1a00 + 8 * (17 + 3 * j + i) := fun i _ => by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
  have hacc : ∀ i < 3, accessValid (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (17 + 3 * j)) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [hoff i hi]; exact pkAcc (by rw [hN i hi]; omega) (by rw [hN i hi]; omega)
  have hd : ∀ i < 3, s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (17 + 3 * j)) + BitVec.ofNat 64 (8 * i)) =
      BitVec.ofNat 64 ((smallDigits p).getD (17 + 3 * j + i) 0) := fun i hi => by rw [hoff i hi]; exact hdg _ (by omega)
  have hlt : ∀ i < 3, (smallDigits p).getD (17 + 3 * j + i) 0 < 135 := fun i hi => by
    rw [← rad_tri j hj i hi]; exact smallDigits_lt_rad hp _ (by omega)
  have htv : tailVal p (17 + 3 * j) = tailVal p (17 + 3 * (j + 1)) * (135 * 135 * 135) +
      (((smallDigits p).getD (17 + 3 * j + 2) 0 * 135 + (smallDigits p).getD (17 + 3 * j + 1) 0) * 135 + (smallDigits p).getD (17 + 3 * j + 0) 0) := by
    rw [tailVal_step p (17 + 3 * j) (by omega), tailVal_step p (17 + 3 * j + 1) (by omega), tailVal_step p (17 + 3 * j + 2) (by omega),
      rad_tri j hj 1 (by decide), rad_tri j hj 2 (by decide), show smallRad.getD (17 + 3 * j) 0 = 135 from rad_tri j hj 0 (by decide),
      show 17 + 3 * (j + 1) = 17 + 3 * j + 2 + 1 by omega, Nat.add_zero]
    ring_nf
  have d0 := hd 0 (by decide); have d1 := hd 1 (by decide); have d2 := hd 2 (by decide)
  have l0 := hlt 0 (by decide); have l1 := hlt 1 (by decide); have l2 := hlt 2 (by decide)
  have a0 := hacc 0 (by decide); have a1 := hacc 1 (by decide); have a2 := hacc 2 (by decide)
  generalize (smallDigits p).getD (17 + 3 * j + 0) 0 = e0 at *
  generalize (smallDigits p).getD (17 + 3 * j + 1) 0 = e1 at *
  generalize (smallDigits p).getD (17 + 3 * j + 2) 0 = e2 at *
  simp only [Nat.mul_zero, Nat.mul_one, show 8 * 2 = 16 from rfl, BitVec.add_zero] at a0 a1 a2 d0 d1 d2
  have s2 := symRun_reloc tCSym tCi (CodeAt.sub codeAt_SG_pack_sig 142 9 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, tCSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h18]; simp only [BitVec.add_zero]; exact ⟨a0, a1, a2⟩)
  set v := tCSym.res.st.toState s _ with hv
  have vp : v.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 151) := by
    rw [hv, SymState.toState_pc]; dsimp only [tCSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have vr : RegsPreserved [.x7, .x10, .x11] s v := regsPreserved_of_sym rfl s _
  have vm : ∀ a, v.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have v10 : v.getReg .x10 = BitVec.ofNat 64 (135 * 135 * 135) := by
    rw [hv, SymState.toState_getReg]; dsimp only [tCSym.res, RegFile.get, E.eval, BinOp.eval]
  have v11 : v.getReg .x11 = BitVec.ofNat 64 ((e2 * 135 + e1) * 135 + e0) := by
    rw [hv, SymState.toState_getReg]; dsimp only [tCSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [h18, h20, d0, d1, d2, show (135#64 : Word) = BitVec.ofNat 64 135 from rfl]; simp only [bv_ofNat_mul, bv_ofNat_add]
  obtain ⟨ls', w, s3, wp, wr, wm, wls, wval⟩ :=
    ps_call_muladd 151 (jw 151) (ji 151 SG_PC_muladd_limbs32) rfl rfl (by decide) (135 * 135 * 135) ((e2 * 135 + e1) * 135 + e0) ls (by omega) (by omega)
      (by rw [hval, ← htv]; exact tailVal_lt hp _ (by omega)) v vp v10 v11 (hls.of_memEq vm)
  have hw : RegsPreserved callerClob s w := (vr.pcWeaken (by decide)).pcComp (wr.pcWeaken (by decide))
  have s4 := symRun_reloc tDSym tDi (CodeAt.sub codeAt_SG_pack_sig 152 2 (by decide)) w wp (by trivial)
  set t := tDSym.res.st.toState w _ with ht
  have tr : RegsPreserved [.x18] w t := regsPreserved_of_sym rfl w _
  have tm : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
  have w9 := (hw .x9 (by decide)).trans h9
  have w18 := (hw .x18 (by decide)).trans h18
  refine ⟨ls', t, _, _, ?_, ?_, (s2.trans s3).trans s4, ?_, ?_, (hw.pcWeaken (by decide)).pcComp (tr.pcWeaken (by decide)),
    fun a ha => (tm a).trans ((wm a ha).trans (vm a)), wls.of_memEq tm, by rw [wval, hval, htv]⟩
  · dsimp only [tCSym.res, tDSym.res]; omega
  · dsimp only [tCSym.res, tDSym.res]; omega
  · rw [ht, SymState.toState_pc]; dsimp only [tDSym.res]
    cases j with
    | zero =>
      rw [pkIte_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [w18, w9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    | succ j' =>
      rw [pkIte_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [w18, w9, bv_uge_eq]
        rw [BitVec.add_assoc, show 8 * (17 + 3 * (j' + 1)) = 8 * (17 + 3 * j') + 24 by omega, bv_sub24]
        rw [digA (by omega), show (ADDR_SMALL_DIGS + 136#64 : Word).toNat = 0x1a88 from rfl]; exact decide_eq_true (by omega)), if_pos (Nat.succ_pos _)]
      dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [ht, SymState.toState_getReg]; dsimp only [tDSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hw .x18 (by decide)]

theorem smallDigsAt_limbs {s t : MachineState} {p : ParsedSig} (h : SmallDigsAt s p) (hm : MemEqOutside [(0x1800, 0x1940)] s t) : SmallDigsAt t p :=
  h.of_memEqOutside hm (fun r hr => by simp at hr; subst hr; right; decide)

private theorem tri_loop (p : ParsedSig) (hp : Encodable p) : ∀ j, j < 56 → ∀ (ls : List Nat) (s : MachineState),
    s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 142) → SmallDigsAt s p → LimbsAt s ls → FracCodec.ofLimbs ls = tailVal p (17 + 3 * (j + 1)) →
    s.getReg .x9 = ADDR_SMALL_DIGS + 136#64 → s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (17 + 3 * j)) → s.getReg .x20 = 135#64 →
    ∃ ls' t k c, k ≤ 420 * (j + 1) ∧ c ≤ 580 * (j + 1) ∧ Steps signImage s k c t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 154) ∧
      RegsPreserved (.x18 :: callerClob) s t ∧ MemEqOutside [(0x1800, 0x1940)] s t ∧
      LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p 17 := by
  intro j; induction j with
  | zero =>
    intro hj ls s hpc hdg hls hval h9 h18 h20
    obtain ⟨ls', t, k, c, hk, hc, st, tp, -, tr, tm, tl, tv⟩ := tri_step p hp 0 hj ls s hpc hdg hls hval h9 h18 h20
    exact ⟨ls', t, k, c, hk, hc, st, tp, tr, tm, tl, tv⟩
  | succ j ih =>
    intro hj ls s hpc hdg hls hval h9 h18 h20
    obtain ⟨l1, u, k, c, hk, hc, st, up, u18, ur, um, ul, uv⟩ := tri_step p hp (j + 1) hj ls s hpc hdg hls hval h9 h18 h20
    obtain ⟨ls', t, k', c', hk', hc', st', tp, tr, tm, tl, tv⟩ := ih (by omega) l1 u up (smallDigsAt_limbs hdg um) ul uv ((ur .x9 (by decide)).trans h9)
      (by rw [u18, h18, BitVec.add_assoc, show 8 * (17 + 3 * (j + 1)) = 8 * (17 + 3 * j) + 24 by omega, bv_sub24])
      ((ur .x20 (by decide)).trans h20)
    exact ⟨ls', t, _, _, by omega, by omega, st.trans st', tp, ur.pcComp tr, um.trans tm, tl, tv⟩

/-! ### The 17 head digits -/

theorem roHead_at {s : MachineState} (h : RodataAt s) (k : Nat) (hk : k < 17) :
    s.getMem (BitVec.ofNat 64 RO_HEAD + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (smallRad.getD k 0) := by
  have e : BitVec.ofNat 64 RO_HEAD + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (RODATA_LO + 8 * (72 + k)) := by
    rw [bv_ofNat_add, show RO_HEAD + 8 * k = RODATA_LO + 8 * (72 + k) by simp only [RO_HEAD, RODATA_LO]; omega]
  rw [e, h (72 + k) (by omega)]
  have : ∀ k < 17, roWords.getD (72 + k) 0 = BitVec.ofNat 64 (smallRad.getD k 0) := by decide +kernel
  exact this k hk

private theorem head_step (p : ParsedSig) (hp : Encodable p) (j : Nat) (hj : j < 17) (ls : List Nat) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 156)) (hro : RodataAt s) (hdg : SmallDigsAt s p) (hls : LimbsAt s ls)
    (hval : FracCodec.ofLimbs ls = tailVal p (j + 1)) (h18 : s.getReg .x18 = BitVec.ofNat 64 RO_HEAD + BitVec.ofNat 64 (8 * j))
    (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) (h20 : s.getReg .x20 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * j)) :
    ∃ ls' t, Steps signImage s 371 491 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if 0 < j then 156 else 162)) ∧
      t.getReg .x18 = s.getReg .x18 + 0xfffffffffffffff8#64 ∧ t.getReg .x20 = s.getReg .x20 + 0xfffffffffffffff8#64 ∧
      RegsPreserved (.x18 :: .x20 :: callerClob) s t ∧ MemEqOutside [(0x1800, 0x1940)] s t ∧ LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p j := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroN : (BitVec.ofNat 64 RO_HEAD + BitVec.ofNat 64 (8 * j)).toNat = RO_HEAD + 8 * j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, RO_HEAD]; omega
  have hdgN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * j)).toNat = 0x1a00 + 8 * j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
  have s1 := symRun_reloc hASym hAi (CodeAt.sub codeAt_SG_pack_sig 156 2 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hASym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h18, h20]; simp only [BitVec.add_zero]
        exact ⟨pkAcc (by rw [hdgN]; omega) (by rw [hdgN]; omega), pkAcc (by rw [hroN]; simp only [RO_HEAD]; omega) (by rw [hroN]; simp only [RO_HEAD]; omega)⟩)
  set u := hASym.res.st.toState s _ with hu
  have up : u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 158) := by
    rw [hu, SymState.toState_pc]; dsimp only [hASym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have ur : RegsPreserved [.x10, .x11] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have htv : tailVal p j = tailVal p (j + 1) * smallRad.getD j 0 + (smallDigits p).getD j 0 := by rw [tailVal_step p j (by omega)]; ring
  have hr := rad_head_le j hj
  have hd := smallDigits_lt_rad hp j (by omega)
  obtain ⟨ls', w, s3, wp, wr, wm, wls, wval⟩ :=
    ps_call_muladd 158 (jw 158) (ji 158 SG_PC_muladd_limbs32) rfl rfl (by decide) (smallRad.getD j 0) ((smallDigits p).getD j 0) ls hr (by omega)
      (by rw [hval, ← htv]; exact tailVal_lt hp _ (by omega)) u up
      (by rw [hu, SymState.toState_getReg]; dsimp only [hASym.res, RegFile.get, E.eval, Addr.eval]; rw [h18]; exact roHead_at hro j hj)
      (by rw [hu, SymState.toState_getReg]; dsimp only [hASym.res, RegFile.get, E.eval, Addr.eval]; rw [h20]; exact hdg j (by omega)) (hls.of_memEq um)
  have hw : RegsPreserved callerClob s w := (ur.pcWeaken (by decide)).pcComp (wr.pcWeaken (by decide))
  have w19 := (hw .x19 (by decide)).trans h19
  have w20 := (hw .x20 (by decide)).trans h20
  have s4 := symRun_reloc hDSym hDi (CodeAt.sub codeAt_SG_pack_sig 159 3 (by decide)) w wp (by trivial)
  set t := hDSym.res.st.toState w _ with ht
  have tr : RegsPreserved [.x18, .x20] w t := regsPreserved_of_sym rfl w _
  have tm : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
  refine ⟨ls', t, Steps.of_eq ((s1.trans s3).trans s4) rfl rfl, ?_, ?_, ?_, (hw.pcWeaken (by decide)).pcComp (tr.pcWeaken (by decide)),
    fun a ha => (tm a).trans ((wm a ha).trans (um a)), wls.of_memEq tm, by rw [wval, hval, htv]⟩
  · rw [ht, SymState.toState_pc]; dsimp only [hDSym.res]
    cases j with
    | zero =>
      rw [pkIte_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [w20, w19]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    | succ j' =>
      rw [pkIte_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [w20, w19, bv_uge_eq]
        rw [BitVec.add_assoc, show 8 * (j' + 1) = 8 * j' + 8 by omega, bv_sub8]
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; exact decide_eq_true (by omega)), if_pos (Nat.succ_pos _)]
      dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [ht, SymState.toState_getReg]; dsimp only [hDSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hw .x18 (by decide)]
  · rw [ht, SymState.toState_getReg]; dsimp only [hDSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hw .x20 (by decide)]

private theorem head_loop (p : ParsedSig) (hp : Encodable p) : ∀ j, j < 17 → ∀ (ls : List Nat) (s : MachineState),
    s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 156) → RodataAt s → SmallDigsAt s p → LimbsAt s ls → FracCodec.ofLimbs ls = tailVal p (j + 1) →
    s.getReg .x18 = BitVec.ofNat 64 RO_HEAD + BitVec.ofNat 64 (8 * j) → s.getReg .x19 = ADDR_SMALL_DIGS → s.getReg .x20 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * j) →
    ∃ ls' t, Steps signImage s (371 * (j + 1)) (491 * (j + 1)) t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 162) ∧
      RegsPreserved (.x18 :: .x20 :: callerClob) s t ∧ MemEqOutside [(0x1800, 0x1940)] s t ∧ LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p 0 := by
  intro j; induction j with
  | zero =>
    intro hj ls s hpc hro hdg hls hval h18 h19 h20
    obtain ⟨ls', t, st, tp, -, -, tr, tm, tl, tv⟩ := head_step p hp 0 hj ls s hpc hro hdg hls hval h18 h19 h20
    exact ⟨ls', t, st, tp, tr, tm, tl, tv⟩
  | succ j ih =>
    intro hj ls s hpc hro hdg hls hval h18 h19 h20
    obtain ⟨l1, u, st, up, u18, u20, ur, um, ul, uv⟩ := head_step p hp (j + 1) hj ls s hpc hro hdg hls hval h18 h19 h20
    obtain ⟨ls', t, st', tp, tr, tm, tl, tv⟩ := ih (by omega) l1 u up (rodataAt_of_memEqOutside hro um (fun r hr => by simp at hr; subst hr; decide))
      (smallDigsAt_limbs hdg um) ul uv
      (by rw [u18, h18, BitVec.add_assoc, show 8 * (j + 1) = 8 * j + 8 by omega, bv_sub8])
      ((ur .x19 (by decide)).trans h19)
      (by rw [u20, h20, BitVec.add_assoc, show 8 * (j + 1) = 8 * j + 8 by omega, bv_sub8])
    exact ⟨ls', t, Steps.of_eq (st.trans st') (by omega) (by omega), tp, ur.pcComp tr, um.trans tm, tl, tv⟩

/-- `CODE_pack_sig[139..161]`: all 185 digits. -/
theorem ps_horner_spec (p : ParsedSig) (hp : Encodable p) (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 139))
    (htp : s.getReg .x4 = 0x1000000#64) (hro : RodataAt s) (hdg : SmallDigsAt s p) (hls : LimbsAt s (List.replicate 40 0)) (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ ls' t k c, k ≤ 31000 ∧ c ≤ 42000 ∧ Steps signImage s k c t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 162) ∧
      RegsPreserved (.x9 :: .x18 :: .x20 :: callerClob) s t ∧ MemEqOutside [(0x1800, 0x1940)] s t ∧
      LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = FracCodec.encode smallRad (smallDigits p) := by
  have s0 := symRun_reloc tISym tIi (CodeAt.sub codeAt_SG_pack_sig 139 3 (by decide)) s hpc (by trivial)
  set u := tISym.res.st.toState s _ with hu
  have up : u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 142) := by
    rw [hu, SymState.toState_pc]; dsimp only [tISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have ur : RegsPreserved [.x9, .x18, .x20] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨l1, v, k1, c1, hk1, hc1, s1, vp, vr, vm, vl, vv⟩ := tri_loop p hp 55 (by decide) _ u up (fun k hk => (um _).trans (hdg k hk)) (hls.of_memEq um)
    (by rw [show 17 + 3 * (55 + 1) = 185 from rfl, tailVal_185]; rfl)
    (by rw [hu, SymState.toState_getReg]; dsimp only [tISym.res, RegFile.get, E.eval, BinOp.eval]; rw [h19])
    (by rw [hu, SymState.toState_getReg]; dsimp only [tISym.res, RegFile.get, E.eval, BinOp.eval]; rw [h19])
    (by rw [hu, SymState.toState_getReg]; rfl)
  have vm' : MemEqOutside [(0x1800, 0x1940)] s v := fun a ha => (vm a ha).trans (um a)
  have vr' : RegsPreserved (.x9 :: .x18 :: .x20 :: callerClob) s v := (ur.pcWeaken (by decide)).pcComp (vr.pcWeaken (by decide))
  have s2 := symRun_reloc hISym hIi (CodeAt.sub codeAt_SG_pack_sig 154 2 (by decide)) v vp (by trivial)
  set w := hISym.res.st.toState v _ with hw
  have wp : w.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 156) := by
    rw [hw, SymState.toState_pc]; dsimp only [hISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have wr : RegsPreserved [.x18, .x20] v w := regsPreserved_of_sym rfl v _
  have wm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have wm' : MemEqOutside [(0x1800, 0x1940)] s w := fun a ha => (wm a).trans (vm' a ha)
  have wr' : RegsPreserved (.x9 :: .x18 :: .x20 :: callerClob) s w := vr'.pcComp (wr.pcWeaken (by decide))
  obtain ⟨ls', t, s3, tp, tr, tm, tl, tv⟩ := head_loop p hp 16 (by decide) l1 w wp
    (rodataAt_of_memEqOutside hro wm' (fun r hr => by simp at hr; subst hr; decide)) (smallDigsAt_limbs hdg wm') (vl.of_memEq wm) vv
    (by rw [hw, SymState.toState_getReg]; dsimp only [hISym.res, RegFile.get, E.eval, BinOp.eval]; rw [vr' .x4 (by decide), htp]; rfl)
    ((wr' .x19 (by decide)).trans h19)
    (by rw [hw, SymState.toState_getReg]; dsimp only [hISym.res, RegFile.get, E.eval, BinOp.eval]; rw [vr' .x19 (by decide), h19])
  refine ⟨ls', t, _, _, ?_, ?_, ((s0.trans s1).trans s2).trans s3, tp, wr'.pcComp (tr.pcWeaken (by decide)), wm'.trans tm, tl, tv⟩
  · dsimp only [tISym.res, hISym.res]; omega
  · dsimp only [tISym.res, hISym.res]; omega

end ShrincsGolfCandidate.S2769.Machine.PackP
