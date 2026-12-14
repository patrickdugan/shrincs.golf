import ShrincsGolfCandidate.Match.Tapered.MachineDecode

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 5 instructions, 5 ordinary cycles. -/
def shiftInitCode : List (BitVec 32) := [
  0x03f37a93#32, 0x00335b13#32, 0xff8b7b13#32, 0xe9840b93#32, 0x0100006f#32]

shrincs_block shiftInitRun := symRun {noAlias := true} shiftInitCode 0x1000#64 5

theorem shiftInit_at : CodeAt verifyImage 0x1b6c#64 shiftInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def shiftLeftWordCode : List (BitVec 32) := [
  0x016b8cb3#32, 0x000cbc03#32, 0xfe0a86e3#32]

shrincs_block shiftLeftWordRun := symRun {noAlias := true} shiftLeftWordCode 0x1000#64 3

theorem shiftLeftWord_at : CodeAt verifyImage 0x1b8c#64 shiftLeftWordCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def shiftPairCode : List (BitVec 32) := [
  0x008cbc83#32, 0x006c5c33#32, 0x001c9c93#32, 0x014c9cb3#32, 0x018cec33#32,
  0xfd5ff06f#32]

shrincs_block shiftPairRun := symRun {noAlias := true} shiftPairCode 0x1000#64 6

theorem shiftPair_at : CodeAt verifyImage 0x1b98#64 shiftPairCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def shiftStoreCode : List (BitVec 32) := [
  0x018bb023#32, 0x008b8b93#32, 0x02cb8463#32]

shrincs_block shiftStoreRun := symRun {noAlias := true} shiftStoreCode 0x1000#64 3

theorem shiftStore_at : CodeAt verifyImage 0x1b80#64 shiftStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! Each nonzero shift takes a word from the following two limbs. The forward
write cursor stays strictly below both source addresses. -/
def moveRegs : List Reg := [.x21,.x22,.x23,.x24,.x25]

theorem limb_next (i : ℕ) : limbCell i + 8#64 = limbCell (i+1) := by
  rw [limbCell,limbCell,show 8#64 = BitVec.ofNat 64 8 by rfl,bv_ofNat_add,Nat.mul_succ,Nat.add_assoc]

theorem shift_result (n i b : ℕ) (ha : 64 < b) (hb : b < 128) {x : Word} (hx : x.toNat = b) :
    ((limbAt n (i+2) <<< 1) <<< ((~~~x).toNat % 64)) |||
      (limbAt n (i+1) >>> (x.toNat % 64)) = limbAt (n/2^b) i := by
  have hh : limbAt n (i+2) = hi64 (chunk n (i+1)) := by
    rw [limbAt,chunk_next];rfl
  rw [hh,limbAt,join_dynamic hx,chunk,slice_add,limbAt,chunk,Nat.div_div_eq_div_mul,← pow_add]
  change slice n _ = slice n _
  congr 1;omega

structure ShiftBase (s : MachineState) (b : ℕ) : Prop where
  bits : s.getReg .x6 = BitVec.ofNat 64 b
  neg : s.getReg .x20 = ~~~(BitVec.ofNat 64 b)
  bound : s.getReg .x12 = limbCell 31

structure ShiftAt (s : MachineState) (b i : ℕ) : Prop extends ShiftBase s b where
  pc : s.pc = if i = 31 then 0x1bb0 else 0x1b8c
  test : s.getReg .x21 ≠ 0
  step : s.getReg .x22 = 8#64
  ptr : s.getReg .x23 = limbCell i

theorem shift_begin {s : MachineState} {b : ℕ} (ha : 64 < b) (hb : b < 128)
    (hp : s.pc = 0x1b6c) (hf : s.getReg .x8 = 16320336) (h : ShiftBase s b) :
    ∃ u, Steps verifyImage s 5 5 u ∧ ShiftAt u b 0 ∧ RegsPreserved moveRegs s u ∧
      u.mem = s.mem := by
  have hv := symRun_reloc shiftInitRun rfl shiftInit_at s hp (by trivial)
  refine ⟨_,hv,⟨⟨h.bits,h.neg,h.bound⟩,rfl,?_,?_,?_⟩,SymState.regsPreserved rfl _ _,rfl⟩
  · change s.getReg .x6 &&& 63#64 ≠ 0
    rw [ne_eq,BitVec.toNat_eq,mod64 (j:=b) (by rw [h.bits,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]),show (0 : Word).toNat = 0 by rfl];omega
  · change (s.getReg .x6 >>> 3) &&& 18446744073709551608#64 = 8#64
    rw [h.bits];interval_cases b <;> decide
  · change s.getReg .x8 + 18446744073709551256#64 = _
    rw [hf];rfl

theorem shift_load {s : MachineState} {b i : ℕ} (hi : i < 31) (h : ShiftAt s b i) :
    ∃ u, Steps verifyImage s 3 3 u ∧ u.pc = 0x1b98 ∧ u.getReg .x25 = limbCell (i+1) ∧
      u.getReg .x24 = s.getMem (limbCell (i+1)) ∧ RegsPreserved [.x24,.x25] s u ∧ u.mem = s.mem := by
  have hv := limb_valid (i:=i+1) (by omega)
  have ho : shiftLeftWordRun.res.obligs s := by
    simp only [Result.obligs,shiftLeftWordRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,h.ptr,h.step,limb_next,show 0#64 = (0 : Word) by rfl,add_zero,hv]
  have hu := symRun_reloc shiftLeftWordRun rfl shiftLeftWord_at s
    (h.pc.trans (if_neg hi.ne)) ho
  refine ⟨_,hu,?_,?_,?_,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [SymState.toState_pc,shiftLeftWordRun.res,E.eval,CmpOp.eval,beq_iff_eq,
      show 0#64 = (0 : Word) by rfl,if_neg h.test]
    rfl
  · change s.getReg .x23 + s.getReg .x22 = _
    rw [h.ptr,h.step,limb_next]
  · simp only [SymState.toState_getReg,shiftLeftWordRun.res,RegFile.get,E.eval,BinOp.eval,
      h.ptr,h.step,limb_next,show 0#64 = (0 : Word) by rfl]


def pairMoves : List Reg := [.x24,.x25]
theorem shifted_pair {s : MachineState} {b i n : ℕ}
    (ha : 64 < b) (hb : b < 128) (hi : i < 31) (h : ShiftAt s b i)
    (h1 : s.getMem (limbCell (i+1)) = limbAt n (i+1))
    (h2 : s.getMem (limbCell (i+2)) = limbAt n (i+2)) :
    ∃ u, Steps verifyImage s 9 9 u ∧ u.pc = 0x1b80 ∧ u.getReg .x24 = limbAt (n/2^b) i ∧
      RegsPreserved pairMoves s u ∧ u.mem = s.mem := by
  obtain ⟨v,hv,pv,av,bv,gv,mv⟩ := shift_load hi h
  have hu := limb_valid (i:=i+2) (by omega)
  have ho : shiftPairRun.res.obligs v := by
    simp only [Result.obligs,shiftPairRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,av,limb_next,hu]
  have hx := symRun_reloc shiftPairRun rfl shiftPair_at v pv ho
  refine ⟨_,hv.trans hx,rfl,?_,gv.trans (SymState.regsPreserved (clob:=pairMoves) rfl _ _)
    (fun _ g => g) (fun _ g => g),mv⟩
  have hd : v.getMem (limbCell (i+2)) = limbAt n (i+2) := (congrFun mv _).trans h2
  have he : v.getReg .x20 = ~~~(v.getReg .x6) := by
    rw [gv _ (by decide),gv .x6 (by decide),h.bits,h.neg]
  have ht : (v.getReg .x6).toNat = b := by
    rw [gv _ (by decide),h.bits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  simp only [SymState.toState_getReg,shiftPairRun.res,RegFile.get,E.eval,BinOp.eval,av,
    limb_next,hd,bv,h1,he]
  exact shift_result n i b ha hb ht

theorem shift_one {s : MachineState} {b i n : ℕ}
    (ha : 64 < b) (hb : b < 128) (hi : i < 31) (h : ShiftAt s b i)
    (h1 : s.getMem (limbCell (i+1)) = limbAt n (i+1))
    (h2 : s.getMem (limbCell (i+2)) = limbAt n (i+2)) :
    ∃ u, Steps verifyImage s 12 12 u ∧ ShiftAt u b (i+1) ∧ RegsPreserved moveRegs s u ∧
      ∀ a, u.getMem a = if a = limbCell i then limbAt (n/2^b) i else s.getMem a := by
  obtain ⟨v,hv,pv,xv,gv,mv⟩ := shifted_pair ha hb hi h h1 h2
  have hp := (gv .x23 (by decide)).trans h.ptr
  have hd := (gv .x12 (by decide)).trans h.bound
  have hu := limb_valid (i:=i) (by omega)
  have ho : shiftStoreRun.res.obligs v := by
    simp only [Result.obligs,shiftStoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hp,
      show 0#64 = (0 : Word) from rfl,add_zero,hu]
  have hx := symRun_reloc shiftStoreRun rfl shiftStore_at v pv ho
  refine ⟨_,hv.trans hx,⟨⟨(gv _ (by decide)).trans h.bits,(gv _ (by decide)).trans h.neg,
    hd⟩,?_,?_,(gv _ (by decide)).trans h.step,?_⟩,gv.trans
      (SymState.regsPreserved (clob:=moveRegs) rfl _ _) (by simp [pairMoves,moveRegs])
      (fun _ g => g),?_⟩
  · have he : limbCell (i+1) = limbCell 31 ↔ i+1=31 := by
      rw [BitVec.toNat_eq,limb_nat (by omega),limb_nat (by decide)];omega
    simp only [SymState.toState_pc,shiftStoreRun.res,E.eval,BinOp.eval,CmpOp.eval,hp,hd,
      limb_next,beq_iff_eq,he]
    split <;> rfl
  · change v.getReg .x21 ≠ 0
    rw [gv _ (by decide)];exact h.test
  · change v.getReg .x23 + 8#64 = _
    rw [hp,limb_next]
  · intro a
    simp only [SymState.toState_getMem,shiftStoreRun.res,memEval,Addr.eval,E.eval,hp,xv,
      show 0#64 = (0 : Word) from rfl,add_zero,show v.getMem a = s.getMem a from congrFun mv _]


theorem shift_loop {s : MachineState} {b n : ℕ}
    (ha : 64 < b) (hb : b < 128) (h : ShiftAt s b 0) (hx : vectorAt s n 33)
    (i : ℕ) (hi : i ≤ 31) :
    ∃ u, Steps verifyImage s (12*i) (12*i) u ∧ ShiftAt u b i ∧ RegsPreserved moveRegs s u ∧
      vectorAt u (n/2^b) i ∧ beyond s u i := by
  induction i with
  | zero =>
    exact ⟨s,.refl _,h,fun _ _ => rfl,fun _ hj => False.elim (by omega),fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,hv,cv,gv,xv,mv⟩ := ih (by omega)
    have hread (j : ℕ) (hj : i < j) (hk : j < 33) : v.getMem (limbCell j) = limbAt n j := by
      rw [mv _ (Or.inr (by rw [limb_nat (by omega)];omega)),hx _ hk]
    obtain ⟨u,hu,cu,gu,mu⟩ := shift_one ha hb hi cv (hread (i+1) (by omega) (by omega))
      (hread (i+2) (by omega) (by omega))
    refine ⟨u,(hv.trans hu).of_eq (by omega) (by omega),cu,gv.trans gu
      (fun _ g => g) (fun _ g => g),?_,?_⟩
    · intro j hj
      rw [mu]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · rw [if_neg (limb_ne (by omega) (by omega) (by omega)),xv _ lt]
      · rw [if_pos rfl]
    · intro a he
      unfold outBuffer at he
      rw [mu,if_neg,mv _ (by unfold outBuffer;omega)]
      intro e
      rw [e,limb_nat (by omega)] at he
      omega

theorem shift_all {s : MachineState} {b n : ℕ} (ha : 64 < b) (hb : b < 128)
    (hp : s.pc = 0x1b6c) (hf : s.getReg .x8 = 16320336) (h : ShiftBase s b)
    (hx : vectorAt s n 33) :
    ∃ u, Steps verifyImage s 377 377 u ∧ u.pc = 0x1bb0 ∧
      RegsPreserved moveRegs s u ∧ vectorAt u (n/2^b) 31 ∧ beyond s u 31 := by
  obtain ⟨v,hv,cv,gv,mv⟩ := shift_begin ha hb hp hf h
  have xv : vectorAt v n 33 := fun i hi => (congrFun mv _).trans (hx i hi)
  obtain ⟨u,hu,cu,gu,xu,mu⟩ := shift_loop ha hb cv xv 31 le_rfl
  exact ⟨_,hv.trans hu,cu.pc.trans (if_pos rfl),gv.trans gu (fun _ g => g) (fun _ g => g),
    xu,fun a he => (mu a he).trans (congrFun mv _)⟩

theorem vector_short {s : MachineState} {n k : ℕ} (h : vectorAt s n k) {l : ℕ}
    (hl : l ≤ k) : vectorAt s n l := fun i hi => h i (by omega)

theorem zero_limb {n i k : ℕ} (hn : n < 2^(64*k)) (hi : k ≤ i) : limbAt n i = 0 := by
  have h : n < 2^(64*i) := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))
  rw [limbAt,chunk,Nat.div_eq_of_lt h];rfl

theorem vector_pad {s u : MachineState} {m n : ℕ} (hx : vectorAt s m 33)
    (hy : vectorAt u n 31) (hm : beyond s u 31)
    (hl : m < 2^(64*31)) (hr : n < 2^(64*31)) : vectorAt u n 33 := by
  intro i hi
  by_cases h : i < 31
  · exact hy i h
  rw [hm _ (Or.inr (by rw [limb_nat (by omega)];omega)),hx _ hi,
    zero_limb hl (by omega),zero_limb hr (by omega)]

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native
