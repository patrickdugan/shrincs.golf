import ShrincsGolfCandidate.Match.Tapered.MachinePath

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- Two layers can omit one path node each. -/
def omissions (p : Pos) := HT.shallow p 1 + HT.shallow p 3
def used (n : ℕ) := 3667-116*n

theorem omission_bound (p : Pos) : omissions p ≤ 2 := by
  unfold omissions HT.shallow;split_ifs <;> decide

theorem padding_shape (p : Pos) :
    (HT.slotBits p).length = 32-omissions p ∧
      HT.streamOff p authSlots = used (omissions p) := by
  have sh (l : ℕ) : HT.shallow p l ≤ 1 := by unfold HT.shallow;split <;> decide
  have eh (l : ℕ) (e : deep l = N l) : HT.shallow p l = 0 := by
    have hn : 0 < N l := by unfold N;split <;> decide
    have hl : HT.leaf p l < N l := Nat.mod_lt _ hn
    exact if_neg (by omega)
  have hs (l : ℕ) : HT.skip p l = fun j => if j = 0 then 0 else
      (mb.getD l []).getD (HT.pathLen p l - j - 2) 0 := rfl
  have h1 := sh 1
  have h3 := sh 3
  simp only [HT.streamOff,HT.slotBits,show List.range 4 = [0,1,2,3] by decide,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,hs,HT.slotCount,HT.pathLen,
    omissions,eh 0 rfl,eh 2 rfl]
  generalize HT.shallow p 1 = a at *
  generalize HT.shallow p 3 = b at *
  interval_cases a <;> interval_cases b <;> decide +kernel

set_option exponentiation.threshold 5000 in
theorem stream_lt (z : HTFields) : HT.stream z < 2^3667 := z.2.2.2.2.2.isLt

def highOK (z : HTFields) (n : ℕ) : Prop :=
  ∀ k, 32-n ≤ k → k < 32 → HT.hi z k = 0

theorem padding_iff (p : Pos) (z : HTFields) :
    HT.padOK p z = true ↔ highOK z (omissions p) ∧ HT.stream z < 2^(used (omissions p)) := by
  obtain ⟨ha,hb⟩ := slot_bounds p
  simp only [HT.padOK,Bool.and_eq_true,decide_eq_true_eq,ha,hb,true_and]
  simp only [
    (padding_shape p).1,(padding_shape p).2,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    decide_eq_true_eq,beq_iff_eq]
  unfold highOK
  constructor
  · rintro ⟨hlo,hhi⟩
    exact ⟨fun i hi hj => (hhi i hj).resolve_left (by omega),hlo⟩
  · rintro ⟨hhi,hlo⟩
    refine ⟨hlo,?_⟩
    intro i hi
    exact or_iff_not_imp_left.mpr (fun hx => hhi i (by omega) hi)

/-- 14 instructions, 17 ordinary cycles. -/
def setupPadCode : List (BitVec 32) := [
  0x00001537#32, 0xe135061b#32, 0xf8c00513#32, 0x02a58733#32, 0x00c70533#32,
  0x04050693#32, 0x00559513#32, 0x00359793#32, 0x40a787b3#32, 0x01460533#32,
  0x00f50533#32, 0x23d50793#32, 0x00058813#32, 0x00100513#32]

shrincs_block setupPadRun := symRun {noAlias := true} setupPadCode 0x1000#64 14

theorem setupPad_at : CodeAt verifyImage 0x1480#64 setupPadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def padHighCode : List (BitVec 32) := [
  0x0007b883#32, 0x3c089663#32]

shrincs_block padHighRun := symRun {noAlias := true} padHighCode 0x1000#64 2

theorem padHigh_at : CodeAt verifyImage 0x14b8#64 padHighCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def padNextCode : List (BitVec 32) := [
  0xfff80813#32, 0x01878793#32, 0xfe0818e3#32]

shrincs_block padNextRun := symRun {noAlias := true} padNextCode 0x1000#64 3

theorem padNext_at : CodeAt verifyImage 0x14c0#64 padNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def padRangeCode : List (BitVec 32) := [
  0xfffff7b7#32, 0x1ad7879b#32, 0x06f76063#32]

shrincs_block padRangeRun := symRun {noAlias := true} padRangeCode 0x1000#64 3

theorem padRange_at : CodeAt verifyImage 0x14cc#64 padRangeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 14 ordinary cycles. -/
def padStartCode : List (BitVec 32) := [
  0x07400713#32, 0x02e585b3#32, 0x40b605b3#32, 0x0036d693#32, 0xff86f693#32,
  0x00011637#32, 0x08060613#32, 0x00c68633#32, 0x00860613#32, 0x000016b7#32,
  0xe126869b#32]

shrincs_block padStartRun := symRun {noAlias := true} padStartCode 0x1000#64 11

theorem padStart_at : CodeAt verifyImage 0x14d8#64 padStartCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def padSliceCode : List (BitVec 32) := [
  0xff863703#32, 0x00063783#32, 0x04058813#32, 0x00b75733#32, 0xfff84813#32,
  0x00179793#32, 0x010797b3#32, 0x00e7e733#32, 0x36071263#32]

shrincs_block padSliceRun := symRun {noAlias := true} padSliceCode 0x1000#64 9

theorem padSlice_at : CodeAt verifyImage 0x1504#64 padSliceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def padAdvanceCode : List (BitVec 32) := [
  0x04058593#32, 0x00860613#32, 0xfcb6fae3#32]

shrincs_block padAdvanceRun := symRun {noAlias := true} padAdvanceCode 0x1000#64 3

theorem padAdvance_at : CodeAt verifyImage 0x1528#64 padAdvanceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure Same (s u : MachineState) : Prop where
  mem : u.mem = s.mem
  sp : u.getReg .x2 = s.getReg .x2
  fp : u.getReg .x8 = s.getReg .x8
  fields : u.getReg .x20 = s.getReg .x20

theorem Same.trans {s u v : MachineState} (h : Same s u) (g : Same u v) : Same s v :=
  ⟨g.mem.trans h.mem,g.sp.trans h.sp,g.fp.trans h.fp,g.fields.trans h.fields⟩

theorem Same.frame {s u : MachineState} (h : Same s u) (g : Frame .verify s) : Frame .verify u :=
  ⟨h.sp.trans g.1,(congrFun h.mem _).trans g.2⟩

theorem Same.packed {s u : MachineState} {z : HTFields} (h : Same s u) (g : PackedPath s z) :
    PackedPath u z := by
  cases s;cases u
  have := h.mem
  cases this
  exact ⟨g.src,g.high⟩

def BadPad (s : MachineState) := s.pc = 0x1888 ∧ s.getReg .x10 = 1

theorem BadPad.done {s : MachineState} (h : BadPad s) (hf : Frame .verify s) : Finished s false :=
  ⟨h.1,hf,by rw [h.2];decide⟩

def PadResult (u : MachineState) (P : Prop) := (P ∧ u.pc = 0x1534) ∨ (¬P ∧ BadPad u)

theorem upper_zero {x i : ℕ} :
    slice x i = 0 ∧ x < 2^(i+64) ↔ x < 2^i := by
  have h : slice x i = 0 ↔ x / 2^i % 2^64 = 0 := by
    rw [BitVec.toNat_eq,slice,lo_nat];rfl
  have he (k : ℕ) : x / 2^k = 0 ↔ x < 2^k := by
    rw [Nat.div_eq_zero_iff,or_iff_right (Nat.two_pow_pos k).ne']
  rw [h,← he i,← he (i+64),pow_add,← Nat.div_div_eq_div_mul]
  omega

theorem shifted_not (a : Word) : (~~~(a + 64#64)).toNat % 64 = (~~~a).toNat % 64 := by
  rw [shift_count,shift_count,BitVec.toNat_add,show (64#64).toNat=64 by rfl];omega

structure PadRegs (s : MachineState) (j : ℕ) : Prop where
  bad : s.getReg .x10 = 1
  index : (s.getReg .x11).toNat + 64 = j
  ptr : s.getReg .x12 = cell streamBase (j/64+1)
  limit : s.getReg .x13 = 3602

theorem first_cell (n : ℕ) :
    cell streamBase (n+1) + 18446744073709551608#64 = cell streamBase n := by
  rw [← cell_next,add_assoc,show 8#64+18446744073709551608#64 = 0#64 by rfl,BitVec.add_zero]

theorem read_slice {s : MachineState} {z : HTFields} {j : ℕ}
    (hp : s.pc = 0x1504) (h : PadRegs s j) (hs : source s z) (hj : j < 3667) :
    ∃ u, Steps verifyImage s 9 9 u ∧ Same s u ∧ PadRegs u j ∧
      u.pc = (if slice (HT.stream z) j = 0 then 0x1528 else 0x1888) := by
  have ho : padSliceRun.res.obligs s := by
    simp only [Result.obligs,padSliceRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.ptr,
      first_cell,show 0#64 = (0 : Word) by rfl,add_zero]
    exact ⟨source_valid _ (by omega),source_valid _ (by omega)⟩
  have hh := symRun_reloc padSliceRun rfl padSlice_at s hp ho
  refine ⟨_,hh,⟨rfl,rfl,rfl,rfl⟩,⟨h.bad,h.index,h.ptr,h.limit⟩,?_⟩
  have hi := h.index
  have ha := add64 (a:=s.getReg .x11) rfl (by omega)
  have he := stream_pair z (ha.trans hi) 0
  rw [shifted_not,ha,show ((s.getReg .x11).toNat+64)%64 = (s.getReg .x11).toNat%64 by omega] at he
  simp only [Nat.mul_zero,Nat.add_zero] at he
  simp only [SymState.toState_pc,padSliceRun.res,E.eval,BinOp.eval,CmpOp.eval,h.ptr,
    first_cell,show 0#64 = (0 : Word) by rfl,hs _ (by omega : j/64 < 62),
    hs _ (by omega : j/64+1 < 62),show 18446744073709551615#64 = BitVec.allOnes 64 by rfl,
    BitVec.xor_allOnes,shifted_not,show (1#64).toNat % 64 = 1 by rfl,he,
    bne_iff_ne,ne_eq]
  split_ifs <;> rfl


def padPC (j : ℕ) : Word := if j < 3667 then 0x1504 else 0x1534

theorem advance_slice {s : MachineState} {j : ℕ}
    (hp : s.pc = 0x1528) (h : PadRegs s j) (hj : j < 3667) :
    ∃ u, Steps verifyImage s 3 3 u ∧ Same s u ∧ PadRegs u (j+64) ∧ u.pc = padPC (j+64) := by
  have hh := symRun_reloc padAdvanceRun rfl padAdvance_at s hp (by trivial)
  have hi := h.index
  have he := (add64 (a:=s.getReg .x11) rfl (by omega)).trans hi
  refine ⟨_,hh,⟨rfl,rfl,rfl,rfl⟩,⟨h.bad,congrArg (·+64) he,?_,h.limit⟩,?_⟩
  · change s.getReg .x12 + 8#64 = _
    rw [h.ptr,cell_next,show (j+64)/64 = j/64+1 by omega]
  · simp only [SymState.toState_pc,padAdvanceRun.res,E.eval,BinOp.eval,CmpOp.eval,h.limit,
      Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_toNat_lt,he,
      show (3602 : Word).toNat=3602 by rfl,padPC]
    split_ifs <;> first | rfl | omega


set_option exponentiation.threshold 5000 in
theorem check_stream {z : HTFields} (n j : ℕ) (s : MachineState)
    (hn : 3667 ≤ j+64*n) (hp : s.pc = padPC j) (h : PadRegs s j) (hs : source s z) :
    ∃ u m, Steps verifyImage s m m u ∧ m ≤ 12*n ∧ Same s u ∧ PadResult u (HT.stream z < 2^j) := by
  induction n generalizing j s with
  | zero =>
    have hj : 3667 ≤ j := by omega
    rw [padPC,if_neg (by omega)] at hp
    exact ⟨_,_,.refl _,le_rfl,⟨rfl,rfl,rfl,rfl⟩,
      Or.inl ⟨lt_of_lt_of_le (stream_lt z) (Nat.pow_le_pow_right (by decide) hj),hp⟩⟩
  | succ n ih =>
    by_cases hj : j < 3667
    · rw [padPC,if_pos hj] at hp
      obtain ⟨v,hv,mv,cv,pv⟩ := read_slice hp h hs hj
      rw [← upper_zero]
      split at pv
      · rename_i hz
        obtain ⟨t,ht,mt,ct,pt⟩ := advance_slice pv cv hj
        have hs' : source t z := fun i hi => (congrFun (mt.mem.trans mv.mem) _).trans (hs i hi)
        obtain ⟨u,m,hu,hm,mu,cu⟩ := ih (j+64) t (by omega) pt ct hs'
        refine ⟨u,_,(hv.trans ht).trans hu,by omega,(mv.trans mt).trans mu,?_⟩
        rw [and_iff_right hz];exact cu
      · rename_i hz
        exact ⟨_,_,hv,by omega,mv,Or.inr ⟨fun e => hz e.1,pv,cv.bad⟩⟩
    · rw [padPC,if_neg hj] at hp
      exact ⟨_,_,.refl _,Nat.zero_le _,⟨rfl,rfl,rfl,rfl⟩,
        Or.inl ⟨lt_of_lt_of_le (stream_lt z) (Nat.pow_le_pow_right (by decide) (by omega)),hp⟩⟩

structure PadSetup (s : MachineState) (n : ℕ) : Prop where
  bad : s.getReg .x10 = 1
  count : s.getReg .x11 = BitVec.ofNat 64 n
  width : s.getReg .x12 = 3603
  plus : s.getReg .x13 = BitVec.ofNat 64 (used n)
  neg : s.getReg .x14 = -BitVec.ofNat 64 (116*n)

def highPC (m : ℕ) : Word := if m = 0 then 0x14cc else 0x14b8
structure HighRegs (s : MachineState) (m : ℕ) : Prop where
  ptr : s.getReg .x15 = highAddr (32-m)
  rem : s.getReg .x16 = BitVec.ofNat 64 m

theorem setup_pad {s : MachineState} {n : ℕ}
    (hp : s.pc = 0x1480) (hf : s.getReg .x20 = 65552)
    (hc : s.getReg .x11 = BitVec.ofNat 64 n) (hn : n ≤ 2) (hn' : 0 < n) :
    ∃ u, Steps verifyImage s 14 17 u ∧ Same s u ∧ PadSetup u n ∧ HighRegs u n ∧
      u.pc = highPC n := by
  have hh := symRun_reloc setupPadRun rfl setupPad_at s hp (by trivial)
  refine ⟨_,hh,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,hc,rfl,?_,?_⟩,⟨?_,hc⟩,by rw [highPC,if_neg hn'.ne'];rfl⟩
  all_goals simp only [SymState.toState_getReg,setupPadRun.res,RegFile.get,E.eval,BinOp.eval,hf,hc]
  all_goals interval_cases n <;> rfl

theorem read_high {s : MachineState} {z : HTFields} {n m : ℕ}
    (hp : s.pc = highPC (m+1)) (h : PadSetup s n) (g : HighRegs s (m+1))
    (ht : PackedPath s z) (hm : m < 2) :
    ∃ u, Steps verifyImage s 2 2 u ∧ Same s u ∧ PadSetup u n ∧ HighRegs u (m+1) ∧
      u.pc = (if HT.hi z (32-(m+1)) = 0 then 0x14c0 else 0x1888) := by
  have ho : padHighRun.res.obligs s := by
    simp only [Result.obligs,padHighRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      g.ptr,show 0#64 = (0 : Word) by rfl,add_zero]
    exact (high_bounds (by omega)).2
  have hh := symRun_reloc padHighRun rfl padHigh_at s hp ho
  refine ⟨_,hh,⟨rfl,rfl,rfl,rfl⟩,⟨h.bad,h.count,h.width,h.plus,h.neg⟩,⟨g.ptr,g.rem⟩,?_⟩
  have he : s.getMem (highAddr (32-(m+1))) = 0#64 ↔ HT.hi z (32-(m+1)) = 0 := by
    rw [BitVec.toNat_eq,ht.high _ (by omega)];rfl
  simp only [SymState.toState_pc,padHighRun.res,E.eval,CmpOp.eval,g.ptr,bne_iff_ne,ne_eq,he]
  split_ifs <;> rfl

theorem advance_high {s : MachineState} {n m : ℕ} (hp : s.pc = 0x14c0) (h : PadSetup s n)
    (g : HighRegs s (m+1)) (hm : m < 2) :
    ∃ u, Steps verifyImage s 3 3 u ∧ Same s u ∧ PadSetup u n ∧ HighRegs u m ∧
      u.pc = highPC m := by
  have hh := symRun_reloc padNextRun rfl padNext_at s hp (by trivial)
  refine ⟨_,hh,⟨rfl,rfl,rfl,rfl⟩,⟨h.bad,h.count,h.width,h.plus,h.neg⟩,⟨?_,?_⟩,?_⟩
  all_goals simp only [SymState.toState_pc,SymState.toState_getReg,padNextRun.res,RegFile.get,
    E.eval,BinOp.eval,CmpOp.eval,g.ptr,g.rem]
  all_goals interval_cases m <;> rfl


theorem high_succ {m : ℕ} (hm : m < 2) (z : HTFields) :
    highOK z (m+1) ↔ HT.hi z (32-(m+1)) = 0 ∧ highOK z m := by
  constructor
  · exact fun h => ⟨h _ le_rfl (by omega),fun i hi => h i (by omega)⟩
  · rintro ⟨h,hr⟩ i hi hi'
    by_cases he : i = 32-(m+1)
    · rw [he,h]
    · exact hr i (by omega) hi'

theorem check_high {z : HTFields} {n : ℕ} (m : ℕ) (s : MachineState)
    (hp : s.pc = highPC m) (h : PadSetup s n) (g : HighRegs s m)
    (ht : PackedPath s z) (hm : m ≤ 2) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 5*m ∧ Same s u ∧ PadSetup u n ∧
      ((highOK z m ∧ u.pc = 0x14cc) ∨ (¬highOK z m ∧ BadPad u)) := by
  induction m generalizing s with
  | zero =>
    exact ⟨_,_,.refl _,le_rfl,⟨rfl,rfl,rfl,rfl⟩,h,Or.inl ⟨fun _ hi hj => by omega,hp⟩⟩
  | succ m ih =>
    have hm' : m < 2 := by omega
    obtain ⟨v,hv,mv,cv,gv,pv⟩ := read_high hp h g ht hm'
    rw [high_succ hm']
    split at pv
    · rename_i hz
      obtain ⟨t,ht',mt,ct,gt,pt⟩ := advance_high pv cv gv hm'
      have hv' := mv.trans mt
      obtain ⟨u,k,hu,hk,mu,cu,pu⟩ := ih t pt ct gt (hv'.packed ht) hm'.le
      refine ⟨_,_,(hv.trans ht').trans hu,by omega,hv'.trans mu,cu,?_⟩
      rw [and_iff_right hz];exact pu
    · rename_i hz
      exact ⟨_,_,hv,by omega,mv,cv,Or.inr ⟨fun e => hz e.1,pv,cv.bad⟩⟩

theorem start_slices {s : MachineState} {n : ℕ} (hp : s.pc = 0x14cc)
    (h : PadSetup s n) (hn : n ≤ 2) (hn' : 0 < n) :
    ∃ u, Steps verifyImage s 14 17 u ∧ Same s u ∧ PadRegs u (used n) ∧
      u.pc = padPC (used n) := by
  have hh := symRun_reloc padRangeRun rfl padRange_at s hp (by trivial)
  obtain ⟨v,hv,mv,cv,pv⟩ : ∃ v, Steps verifyImage s 3 3 v ∧ Same s v ∧
      PadSetup v n ∧ v.pc = 0x14d8 := by
    refine ⟨_,hh,⟨rfl,rfl,rfl,rfl⟩,⟨h.bad,h.count,h.width,h.plus,h.neg⟩,?_⟩
    simp only [SymState.toState_pc,padRangeRun.res,E.eval,CmpOp.eval,h.neg]
    interval_cases n <;> rfl
  have ht := symRun_reloc padStartRun rfl padStart_at v pv (by trivial)
  refine ⟨_,hv.trans ht,mv.trans ⟨rfl,rfl,rfl,rfl⟩,⟨cv.bad,?_,?_,rfl⟩,?_⟩
  all_goals simp only [SymState.toState_pc,SymState.toState_getReg,padStartRun.res,RegFile.get,
    E.eval,BinOp.eval,cv.count,cv.width,cv.plus]
  all_goals interval_cases n <;> rfl

def padEntry (p : Pos) : Word := if omissions p = 0 then 0x1534 else 0x1480

set_option exponentiation.threshold 5000 in
theorem padding {s : MachineState} {p : Pos} {z : HTFields}
    (hp : s.pc = padEntry p) (hf : s.getReg .x20 = 65552)
    (hc : s.getReg .x11 = BitVec.ofNat 64 (omissions p)) (hd : PackedPath s z) :
    ∃ u m c, Steps verifyImage s m c u ∧ m ≤ 86 ∧ c ≤ 92 ∧ Same s u ∧
      PadResult u (HT.padOK p z = true) := by
  have hn := omission_bound p
  rw [padding_iff]
  unfold padEntry at hp
  split at hp
  · rename_i hzero
    rw [hzero]
    exact ⟨_,_,_,.refl _,by decide,by decide,⟨rfl,rfl,rfl,rfl⟩,
      Or.inl ⟨⟨fun _ hi hj => by omega,stream_lt z⟩,hp⟩⟩
  · rename_i hne
    obtain ⟨v,hv,mv,cv,gv,pv⟩ := setup_pad hp hf hc hn (by omega)
    obtain ⟨t,k,ht,hk,mt,ct,pt⟩ := check_high _ v pv cv gv (mv.packed hd) hn
    rcases pt with ⟨hz,pt⟩|⟨hz,bt⟩
    · obtain ⟨w,hw,mw,cw,pw⟩ := start_slices pt ct hn (by omega)
      have m := (mv.trans mt).trans mw
      obtain ⟨u,n,hu,hu',mu,ru⟩ :=
        check_stream 4 _ w (by unfold used;omega) pw cw (m.packed hd).src
      rw [and_iff_right hz]
      exact ⟨_,_,_,((hv.trans ht).trans hw).trans hu,by omega,by omega,m.trans mu,ru⟩
    · exact ⟨_,_,_,hv.trans ht,by omega,by omega,mv.trans mt,Or.inr ⟨fun e => hz e.1,bt⟩⟩

structure BeforePad (s : MachineState) (pk : BitVec 128) (x : ParsedSig) (q : Digest) (top : ℕ) :
    Prop where
  pc : s.pc = padEntry q.1
  count : s.getReg .x11 = BitVec.ofNat 64 (omissions q.1)
  frame : Frame .verify s
  fp : s.getReg .x8 = 16320800
  fields : s.getReg .x20 = 65552
  fts : FtsVerify.Loaded s q x.2.1.opening x.2.1.other
  levels : LevelData s pk q.1 x.2.2 x.1.2.2.val top
  salts0 : (s.getMem (FtsVerify.digit 51)).toNat = salts x.2.2 0
  cursor : Cursor s q.1 0
  bound : top*2^19 < merkleRadix

theorem BeforePad.ready {s u : MachineState} {pk : BitVec 128} {x : ParsedSig} {q : Digest} {top : ℕ}
    (h : BeforePad s pk x q top) (hm : Same s u) (hp : u.pc = 0x1534) :
    PathVerify.Decoded u pk x q top := by
  have he (a : Word) : u.getMem a = s.getMem a := congrFun hm.mem a
  refine ⟨hp,hm.frame h.frame,hm.fp.trans h.fp,hm.fields.trans h.fields,h.fts.transfer hm.mem,
    h.levels.keep (fun a _ => he a),?_,⟨?_,?_⟩,h.bound⟩
  all_goals rw [he]
  exact h.salts0
  exact h.cursor.slot
  exact h.cursor.off


def afterTop (pk : BitVec 128) (x : ParsedSig) (q : Digest) (top : ℕ) :=
  if HT.padOK q.1 x.2.2 then HT.verifyPath ask pk x q.1 q.route top else pure false

def Verdict (maxBlocks maxCycles : ℕ) (u : MachineState) (ok : Bool) (c : ExecCost) :=
  Finished u ok ∧ c.calls = c.blocks ∧ c.blocks ≤ maxBlocks ∧ c.cycles ≤ maxCycles ∧
    c.cycles ≤ 130*c.blocks+(maxCycles+520-130*maxBlocks)

theorem after_top {s : MachineState} {pk : BitVec 128} {x : ParsedSig} {q : Digest} {top : ℕ}
    (h : BeforePad s pk x q top) :
    SimRun verifyImage s (afterTop pk x q top) 212778 (Verdict 2253 461609) := by
  obtain ⟨u,m,c,hu,hm,hc,mu,ru⟩ := padding h.pc h.fields h.count h.levels.data
  rcases ru with ⟨hz,pu⟩|⟨hz,bu⟩
  · rw [afterTop,if_pos hz]
    have hh := verify_path (h.ready mu pu)
    refine (SimRun.steps_then hu hh).conseq (by omega) ?_
    rintro v ok fee ⟨a,⟨hv,ha,ba,ta,wa⟩,_,rfl⟩ _
    refine ⟨hv,?_,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega
  · rw [afterTop,if_neg hz]
    refine (SimRun.of_steps_val false hu).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨bu.done (mu.frame h.frame),rfl,Nat.zero_le _,by change c ≤ _;omega,by change c ≤ 169239;omega⟩

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 56 instructions, 56 ordinary cycles. -/
def mapPosCode : List (BitVec 32) := [
  0xee643823#32, 0xeef43423#32, 0xeec43023#32, 0xecb43c23#32, 0x00012537#32,
  0xd9050593#32, 0x0185b603#32, 0x000126b7#32, 0xdb068713#32, 0x00073c23#32,
  0x13863793#32, 0x0017c813#32, 0x000118b7#32, 0x06088293#32, 0x0102bc23#32,
  0xfff78793#32, 0xf647f793#32, 0x00c787b3#32, 0x00012337#32, 0xdd030393#32,
  0x0105be03#32, 0x00f3bc23#32, 0x00c73823#32, 0x00961613#32, 0x01c60633#32,
  0x200e3793#32, 0x0017ce93#32, 0x01d2b823#32, 0xfff78793#32, 0xf007f793#32,
  0x01c787b3#32, 0x00f3b823#32, 0x00c73423#32, 0x0085b583#32, 0x00561713#32,
  0x00a61613#32, 0x40e60633#32, 0x00b60633#32, 0x3c05b713#32, 0x00174793#32,
  0x00f2b423#32, 0xfff70713#32, 0xe2077713#32, 0xd9053503#32, 0x00b705b3#32,
  0x00b3b423#32, 0xdac6b823#32, 0x20053593#32, 0x0015c613#32, 0x06c8b023#32,
  0xfff58593#32, 0xf005f593#32, 0x00a58533#32, 0x010785b3#32, 0xdca33823#32,
  0x0a058c63#32]

shrincs_block mapPosRun := symRun {noAlias := true} mapPosCode 0x1000#64 56

theorem mapPos_at : CodeAt verifyImage 0x13a0#64 mapPosCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- Map the verifier leaf array into the address convention of the shared
index and tree arithmetic lemmas. No change to the machine under execution. -/
def leafView (s : MachineState) : MachineState :=
  {s with mem := fun a => if a = 362016 then s.getMem 73104 else
    if a = 362024 then s.getMem 73112 else if a = 362032 then s.getMem 73120 else s.getMem 73128}

def leafCell (i : ℕ) := cell 73104 i
def treeCell (i : ℕ) := cell 73136 i

theorem view_word (s : MachineState) {i : ℕ} (hi : i < 4) :
    Digits.leafWord (leafView s) i = s.getMem (leafCell i) := by
  interval_cases i <;> rfl

def positionsMem (s : MachineState) (a : Word) :=
  let v := leafView s
  if a = idxPtr 0 then Digits.idx v 0 else
  if a = shPtr 0 then Digits.light v 0 else
  if a = treeCell 0 then Digits.t0 v else
  if a = idxPtr 1 then Digits.idx v 1 else
  if a = shPtr 1 then Digits.light v 1 else
  if a = treeCell 1 then Digits.t1 v else
  if a = idxPtr 2 then Digits.idx v 2 else
  if a = shPtr 2 then Digits.light v 2 else
  if a = treeCell 2 then Digits.leafWord v 3 else
  if a = idxPtr 3 then Digits.idx v 3 else
  if a = shPtr 3 then Digits.light v 3 else
  if a = treeCell 3 then (0 : Word) else
  if a = 16320504 then s.getReg .x11 else
  if a = 16320512 then s.getReg .x12 else
  if a = 16320520 then s.getReg .x15 else
  if a = 16320528 then s.getReg .x6 else s.getMem a

def mapped (s : MachineState) (p : Pos) := mapPosRun.res.st.toState s (padEntry p)

theorem mapped_mem (s : MachineState) (p : Pos) (hf : s.getReg .x8 = 16320800) (a : Word) :
    (mapped s p).getMem a = positionsMem s a := by
  simp only [mapped,SymState.toState_getMem,mapPosRun.res,memEval,Addr.eval,E.eval,BinOp.eval,hf]
  rfl

def Leaves (s : MachineState) (p : Pos) :=
  ∀ i, i < 4 → (s.getMem (leafCell i)).toNat = HT.leaf p i

theorem Leaves.view {s : MachineState} {p : Pos} (h : Leaves s p) :
    ∀ i, i < 4 → (Digits.leafWord (leafView s) i).toNat = HT.leaf p i :=
  fun i hi => by rw [view_word s hi,h i hi]

theorem light_value {s : MachineState} {p : Pos} {i : ℕ} (h : Leaves s p) (hi : i < 4) :
    Digits.light (leafView s) i = BitVec.ofNat 64 (HT.shallow p i) := by
  apply BitVec.eq_of_toNat_eq
  rw [(Digits.index_math _ p _ hi (h.view i hi)).2,bv_ofNat_toNat_of_lt
    (by unfold HT.shallow;split <;> decide)]


theorem count_light {s : MachineState} {p : Pos} (h : Leaves s p) :
    Digits.light (leafView s) 1 + Digits.light (leafView s) 3 =
      BitVec.ofNat 64 (omissions p) := by
  rw [light_value h (by decide : 1 < 4),light_value h (by decide : 3 < 4),
    bv_ofNat_add,omissions]

theorem map_steps {s : MachineState} {p : Pos} (hp : s.pc = 0x13a0)
    (hf : s.getReg .x8 = 16320800) (h : Leaves s p) :
    Steps verifyImage s 56 56 (mapped s p) ∧ (mapped s p).pc = padEntry p ∧
      (mapped s p).getReg .x11 = BitVec.ofNat 64 (omissions p) := by
  have ho : mapPosRun.res.obligs s := by
    simp only [Result.obligs,mapPosRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf]
    repeat' apply And.intro
    all_goals decide
  have hh := symRun_reloc mapPosRun rfl mapPos_at s hp ho
  have hc := count_light h
  have he : BitVec.ofNat 64 (omissions p) = 0#64 ↔ omissions p = 0 := by
    rw [BitVec.toNat_eq,bv_ofNat_toNat_of_lt (by have := omission_bound p;omega)]
    rfl
  have hs : mapPosRun.res.pc.eval s + (0x13a0#64 - 0x1000#64) = padEntry p := by
    simp only [mapPosRun.res,E.eval,CmpOp.eval,beq_iff_eq]
    change (if Digits.light (leafView s) 1 + Digits.light (leafView s) 3 = 0#64
      then _ else _) + _ = _
    simp only [hc,he,padEntry]
    split <;> rfl
  rw [hs] at hh
  exact ⟨hh,rfl,hc⟩

def rankRegs (s : MachineState) : Digits.Quad :=
  ⟨s.getReg .x11,s.getReg .x12,s.getReg .x15,s.getReg .x6⟩

def savedCell (a : Word) := a.toNat < 69728 ∨ (69760 ≤ a.toNat ∧ a.toNat < 73096) ∨
  (74968 ≤ a.toNat ∧ a.toNat < 74984) ∨ 16320792 ≤ a.toNat

def SavedInput (s u : MachineState) :=
  ∀ a, savedCell a → u.getMem a = s.getMem a

theorem SavedInput.trans {s u v : MachineState} (h : SavedInput s u) (g : SavedInput u v) :
    SavedInput s v := fun a ha => (g a ha).trans (h a ha)

theorem mapped_keep {s : MachineState} (p : Pos) (hf : s.getReg .x8 = 16320800)
    (a : Word) (ha : savedCell a ∨ a = 16320352 ∨ a = 16320344 ∨ (73096 ≤ a.toNat ∧ a.toNat < 73136)) :
    (mapped s p).getMem a = s.getMem a := by
  rw [mapped_mem s p hf,positionsMem]
  repeat' rw [if_neg (by intro he;subst a;exact absurd ha (by unfold savedCell;decide))]

theorem mapped_rank {s : MachineState} (p : Pos) (hf : s.getReg .x8 = 16320800) :
    Caller.verifier.input (mapped s p) = rankRegs s := by
  simp only [Caller.input,mapped_mem s p hf]
  rfl

theorem stored_trees (s : MachineState) :
    positionsMem s (cell 73136 0) = Digits.t0 (leafView s) ∧
    positionsMem s (cell 73136 1) = Digits.t1 (leafView s) ∧
    positionsMem s (cell 73136 2) = Digits.leafWord (leafView s) 3 ∧
    positionsMem s (cell 73136 3) = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals rw [positionsMem]
  all_goals repeat' first | rw [if_neg (by decide)] | rw [if_pos (by decide)]

theorem mapped_coordinates {s : MachineState} {p : Pos} (hf : s.getReg .x8 = 16320800)
    (h : Leaves s p) (l : ℕ) (hl : l < 4) : Coordinates (mapped s p) p l := by
  obtain ⟨a,b,c,d⟩ := Digits.tree_math _ p h.view
  constructor
  · rw [mapped_mem s p hf]
    interval_cases l
    rw [(stored_trees s).1,a]
    rw [(stored_trees s).2.1,b]
    rw [(stored_trees s).2.2.1,c]
    rw [(stored_trees s).2.2.2];exact d
  · rw [mapped_keep p hf _ (Or.inr (Or.inr (Or.inr (by interval_cases l <;> decide))))]
    exact h l hl

theorem mapped_shape {s : MachineState} {p : Pos} (hf : s.getReg .x8 = 16320800)
    (h : Leaves s p) (l : ℕ) (hl : l < 4) :
    (mapped s p).getMem (shPtr l) = BitVec.ofNat 64 (HT.shallow p l) ∧
    (mapped s p).getMem (idxPtr l) = BitVec.ofNat 64 (HT.index p l) := by
  have hi : Digits.idx (leafView s) l = BitVec.ofNat 64 (HT.index p l) := by
    rw [BitVec.toNat_eq,(Digits.index_math _ p _ hl (h.view l hl)).1,
      bv_ofNat_toNat_of_lt (by have := PathVerify.index_bound p hl;omega)]
  have hs := light_value h hl
  rw [mapped_mem s p hf,mapped_mem s p hf]
  interval_cases l <;> exact ⟨hs,hi⟩

/-- Fields carried unchanged past HMSG, position decoding and the padding checks. -/
structure Payload (s : MachineState) (pk : BitVec 128) (x : ParsedSig) : Prop where
  key : PublicKeyAt s pk
  ctr : (s.getMem 70288).toNat = x.1.2.2.val
  peer : NodeAt s (FtsVerify.digit 0) x.2.1.other
  cut : NodeAt s (FtsVerify.digit 1) x.2.1.opening.privateCut
  edge : ∀ j, j < 49 → NodeAt s (FtsVerify.digit (j+2)) (x.2.1.opening.edge j)
  salts0 : (s.getMem (FtsVerify.digit 51)).toNat = salts x.2.2 0
  auth : ∀ l, l < 4 → remData s x.2.2 l
  nodes : ∀ l, l < 4 → ∀ j, j < L l → NodeAt s (cutAddr l j) (HT.cut x.2.2 l j)
  data : PackedPath s x.2.2
  slot : s.getMem slotPtr = 0
  off : s.getMem offPtr = 0
  tables : ∀ a : Word, 16320816 ≤ a.toNat → s.getMem a = Caller.verifier.loaded.getMem a

theorem SavedInput.node {s u : MachineState} {a : Word} {x : Node} (h : SavedInput s u)
    (ha : a.toNat < 69712) (hx : NodeAt s a x) : NodeAt u a x := by
  refine copy_node hx ⟨h _ (Or.inl (by omega)),h _ (Or.inl ?_),h _ (Or.inl ?_)⟩
  · rw [BitVec.toNat_add,show (8#64).toNat = 8 by rfl];omega
  · rw [BitVec.toNat_add,show (16#64).toNat = 16 by rfl];omega

theorem Payload.keep {s u : MachineState} {pk : BitVec 128} {x : ParsedSig}
    (h : Payload s pk x) (hm : SavedInput s u) : Payload u pk x := by
  refine ⟨⟨?_,?_⟩,?_,hm.node (by decide) h.peer,hm.node (by decide) h.cut,?_,?_,?_,?_,
    ⟨?_,?_⟩,?_,?_,?_⟩
  · rw [hm _ (Or.inl (by decide)),h.key.low]
  · rw [hm _ (Or.inl (by decide)),h.key.high]
  · rw [hm _ (by unfold savedCell;decide),h.ctr]
  · intro j hj
    refine hm.node ?_ (h.edge j hj)
    rw [FtsVerify.digit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  · rw [hm _ (Or.inl (by decide)),h.salts0]
  · intro l hl
    unfold remData
    rw [hm _ (Or.inl (by interval_cases l <;> decide)),
      hm _ (Or.inl (by interval_cases l <;> decide))]
    exact h.auth l hl
  · intro l hl j hj
    refine hm.node ?_ (h.nodes l hl j hj)
    rw [cut_addr hl hj];have := chain_bound hl hj;omega
  · intro i hi
    rw [hm _ (Or.inr (Or.inl ?_)),h.data.src _ hi]
    rw [cell_nat (by unfold room;decide : room streamBase 62) hi.le,
      show streamBase.toNat = 69760 from rfl];omega
  · intro i hi
    rw [hm _ (Or.inl ?_),h.data.high _ hi]
    rw [(high_bounds hi).1];omega
  · rw [hm _ (by unfold savedCell;decide),h.slot]
  · rw [hm _ (by unfold savedCell;decide),h.off]
  · intro a ha
    rw [hm _ (by unfold savedCell;omega),h.tables a ha]


theorem Payload.layers {s : MachineState} {pk : BitVec 128} {x : ParsedSig} {p : Pos} {t : ℕ}
    (h : Payload s pk x) (ht : TopData s t)
    (hc : ∀ l, l < 4 → Coordinates s p l)
    (hg : ∀ l, l < 4 → s.getMem (shPtr l) = BitVec.ofNat 64 (HT.shallow p l) ∧
      s.getMem (idxPtr l) = BitVec.ofNat 64 (HT.index p l)) :
    LevelData s pk p x.2.2 x.1.2.2.val t := by
  refine ⟨h.key,h.ctr,ht,h.data,?_⟩
  intro l hl
  refine ⟨?_,(loaded_bounds l hl).keep hl h.tables,(CarryWord.constants l hl).keep hl h.tables,
    (loaded_books hl).keep hl h.tables,h.auth l hl,⟨?_,(hg l hl).1,(hg l hl).2⟩,hc l hl,?_,h.nodes l hl⟩
  · rw [h.tables _ (by interval_cases l <;> decide),loaded_nonce l hl]
  · rw [h.tables _ (by interval_cases l <;> decide),loaded_heights hl]
  · unfold PathVerify.Table
    rw [h.tables _ (by interval_cases l <;> decide)]
    exact loaded_table hl

structure AtMap (s : MachineState) (pk : BitVec 128) (x : ParsedSig) (q : Digest) (top : ℕ) :
    Prop where
  pc : s.pc = 0x13a0
  frame : Frame .verify s
  fp : s.getReg .x8 = 16320800
  fields : s.getReg .x20 = 65552
  payload : Payload s pk x
  topWord : TopData s top
  bound : top*2^19 < merkleRadix
  pos : (s.getMem 73096).toNat = q.1.val
  leaves : Leaves s q.1
  fit : (rankRegs s).num < 2^242
  rank : (rankRegs s).num % routes = q.2.val

theorem enter_pad {s : MachineState} {pk : BitVec 128} {x : ParsedSig} {q : Digest} {top : ℕ}
    (h : AtMap s pk x q top) :
    Steps verifyImage s 56 56 (mapped s q.1) ∧ BeforePad (mapped s q.1) pk x q top := by
  obtain ⟨hs,hp,hc⟩ := map_steps h.pc h.fp h.leaves
  have hm := mapped_keep q.1 h.fp
  have d := h.payload.keep (u:=mapped s q.1) (fun a ha => hm a (Or.inl ha))
  have ht : TopData (mapped s q.1) top := by
    constructor <;> rw [hm _ (by unfold savedCell;decide)]
    exacts [h.topWord.lo,h.topWord.hi]
  have hd := d.layers ht (mapped_coordinates h.fp h.leaves) (mapped_shape h.fp h.leaves)
  have hp₀ : ((mapped s q.1).getMem 0x11d88).toNat = q.1.val := by
    rw [hm _ (by unfold savedCell;decide)];exact h.pos
  refine ⟨hs,hp,hc,⟨h.frame.1,?_⟩,h.fp,h.fields,
    ⟨hp₀,d.cut,d.edge,d.peer,?_,?_,(loaded_tables .verifier).preserve d.tables⟩,
    hd,d.salts0,⟨d.slot,?_⟩,h.bound⟩
  · rw [hm _ (by unfold savedCell;decide)];exact h.frame.2
  · rw [mapped_rank _ h.fp];exact h.fit
  · rw [mapped_rank _ h.fp,h.rank]
  · rw [d.off];rfl


theorem after_map {s : MachineState} {pk : BitVec 128} {x : ParsedSig} {q : Digest} {top : ℕ}
    (h : AtMap s pk x q top) :
    SimRun verifyImage s (afterTop pk x q top) 212834 (Verdict 2253 461665) := by
  obtain ⟨hs,hp⟩ := enter_pad h
  refine (SimRun.steps_then hs (after_top hp)).conseq le_rfl ?_
  rintro v ok c ⟨a,⟨hv,ha,ba,ta,wa⟩,_,rfl⟩ _
  refine ⟨hv,?_,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 7 instructions, 7 ordinary cycles. -/
def posInitCode : List (BitVec 32) := [
  0x00100713#32, 0x00f91837#32, 0xa0080813#32, 0x000128b7#32, 0xd9088893#32,
  0x000122b7#32, 0x00080393#32]

shrincs_block posInitRun := symRun {noAlias := true} posInitCode 0x1000#64 7

theorem posInit_at : CodeAt verifyImage 0x12a4#64 posInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def posRadCode : List (BitVec 32) := [
  0x0003be03#32]

shrincs_block posRadRun := symRun {noAlias := true} posRadCode 0x1000#64 1

theorem posRad_at : CodeAt verifyImage 0x12c0#64 posRadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 46 instructions, 94 ordinary cycles. -/
def posSplitCode : List (BitVec 32) := [
  0x02035e93#32, 0x03ceff33#32, 0x020f1f13#32, 0x00d37333#32, 0x006f6f33#32,
  0x03ced333#32, 0x02031313#32, 0x03cf5eb3#32, 0x01d36333#32, 0x03cf7eb3#32,
  0x020e9e93#32, 0x0207df13#32, 0x01eeeeb3#32, 0x03ceff33#32, 0x020f1f13#32,
  0x00d7f7b3#32, 0x00ff6f33#32, 0x03ced7b3#32, 0x02079793#32, 0x03cf5eb3#32,
  0x01d7e7b3#32, 0x03cf7eb3#32, 0x020e9e93#32, 0x02065f13#32, 0x01eeeeb3#32,
  0x03ceff33#32, 0x020f1f13#32, 0x00d67633#32, 0x00cf6f33#32, 0x03ced633#32,
  0x02061613#32, 0x03cf5eb3#32, 0x01d66633#32, 0x03cf7eb3#32, 0x020e9e93#32,
  0x0205df13#32, 0x01eeeeb3#32, 0x03ceff33#32, 0x020f1f13#32, 0x00d5f5b3#32,
  0x00bf6f33#32, 0x03ced5b3#32, 0x02059593#32, 0x03cf5eb3#32, 0x01d5e5b3#32,
  0x03cf7eb3#32]

shrincs_block posSplitRun := symRun {noAlias := true} posSplitCode 0x1000#64 46

theorem posSplit_at : CodeAt verifyImage 0x12c4#64 posSplitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 15 ordinary cycles. -/
def posStoreCode : List (BitVec 32) := [
  0x01d8b023#32, 0x02ee8eb3#32, 0x01d50533#32, 0xd8a2b423#32, 0x02ee0733#32,
  0x00838393#32, 0x02080e13#32, 0x00888893#32, 0xf3c392e3#32]

shrincs_block posStoreRun := symRun {noAlias := true} posStoreCode 0x1000#64 9

theorem posStore_at : CodeAt verifyImage 0x137c#64 posStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def posRadix (i : ℕ) := cell 16321024 i

theorem loaded_radix (i : ℕ) (hi : i < 4) :
    Caller.verifier.loaded.getMem (posRadix i) = BitVec.ofNat 64 (N i) := by
  apply image_word .verifier (26+i) _ _ (by interval_cases i <;> decide)
    (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
  interval_cases i <;> decide +kernel

def posPC (i : ℕ) : Word := if i=4 then 0x13a0 else 0x12c0
def posChanged : List Reg := [.x6,.x7,.x10,.x11,.x12,.x14,.x15,.x17,.x28,.x29,.x30]
structure PosRegs (s : MachineState) (n i : ℕ) : Prop where
  pc : s.pc = posPC i
  base : s.getReg .x5 = 73728
  start : s.getReg .x16 = 16321024
  rad : s.getReg .x7 = posRadix i
  dst : s.getReg .x17 = leafCell i
  mask : s.getReg .x13 = 0xffffffff
  remaining : (rankRegs s).num = n / HT.span i
  acc : (s.getReg .x10).toNat = n % HT.span i
  multiple : (s.getReg .x14).toNat = HT.span i

theorem init_pos {s : MachineState} {n : ℕ} (hp : s.pc = 0x12a4)
    (hz : s.getReg .x10 = 0) (hm : s.getReg .x13 = 0xffffffff) (hr : (rankRegs s).num = n) :
    ∃ u, Steps verifyImage s 7 7 u ∧ Same s u ∧ PosRegs u n 0 := by
  have hh := symRun_reloc posInitRun rfl posInit_at s hp (by trivial)
  refine ⟨_,hh,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,hm,?_,?_,rfl⟩
  · rw [HT.span,Nat.div_one];exact hr
  · change (s.getReg .x10).toNat = _
    rw [hz,HT.span,Nat.mod_one];rfl

theorem separate {s : MachineState} (hp : s.pc = 0x12c4)
    (h : s.getReg .x13 = 0xffffffff) :
    ∃ u, Steps verifyImage s 46 94 u ∧ u.pc = 0x137c ∧
      rankRegs u = (Digits.divide (rankRegs s) (s.getReg .x28)).1 ∧
      u.getReg .x29 = (Digits.divide (rankRegs s) (s.getReg .x28)).2 ∧
      RegsPreserved [.x6,.x11,.x12,.x15,.x29,.x30] s u ∧ u.mem = s.mem := by
  have hh := symRun_reloc posSplitRun rfl posSplit_at s hp
    (by simp only [Result.obligs,posSplitRun.res,Oblig.all])
  refine ⟨_,hh,rfl,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  all_goals simp only [rankRegs,SymState.toState_getReg,posSplitRun.res,RegFile.get,E.eval,
    BinOp.eval,h,Digits.divide,Digits.part,Digits.join,BitVec.zero_shiftLeft,BitVec.zero_or,
    show (32#64).toNat % 64 = 32 from rfl]


theorem split_pos {s : MachineState} {n i : ℕ} (h : PosRegs s n i) (hi : i < 4)
    (hd : s.getMem (posRadix i) = BitVec.ofNat 64 (N i)) :
    ∃ u, Steps verifyImage s 47 95 u ∧ u.pc = 0x137c ∧
      (rankRegs u).num = n / HT.span (i+1) ∧ (u.getReg .x29).toNat = Digits.digit n i ∧
      u.getReg .x28 = BitVec.ofNat 64 (N i) ∧
      RegsPreserved [.x6,.x11,.x12,.x15,.x28,.x29,.x30] s u ∧ u.mem = s.mem := by
  have ho : posRadRun.res.obligs s := by
    simp only [Result.obligs,posRadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.rad]
    interval_cases i <;> decide
  have hp := h.pc.trans (if_neg hi.ne)
  have hh := symRun_reloc posRadRun rfl posRad_at s hp ho
  obtain ⟨v,hv,pv,rv,bv,gv,kv,mv⟩ : ∃ v, Steps verifyImage s 1 1 v ∧ v.pc = 0x12c4 ∧
      rankRegs v = rankRegs s ∧ v.getReg .x28 = BitVec.ofNat 64 (N i) ∧
      RegsPreserved [.x28] s v ∧ v.getReg .x13 = 0xffffffff ∧ v.mem = s.mem := by
    refine ⟨_,hh,rfl,rfl,?_,SymState.regsPreserved rfl _ _,h.mask,rfl⟩
    simp only [SymState.toState_getReg,posRadRun.res,RegFile.get,E.eval,h.rad,
      show 0#64 = (0 : Word) by rfl,hd]
  obtain ⟨u,hu,pu,ru,du,gu,mu⟩ := separate pv kv
  have gr : RegsPreserved [.x6,.x11,.x12,.x15,.x28,.x29,.x30] s u :=
    gv.trans gu (by simp) (by simp)
  obtain ⟨hn,hnp,hns,_⟩ := Digits.toNat_radix i hi
  have he := Digits.divide_spec (rankRegs v) (v.getReg .x28)
    (by rw [bv,hn];exact hnp) (by rw [bv,hn];exact hns)
  rw [bv,hn,rv,h.remaining] at he
  rw [bv,rv] at ru du
  refine ⟨_,hv.trans hu,pu,?_,?_,(gu _ (by decide)).trans bv,gr,mu.trans mv⟩
  · rw [ru,he.1,Nat.div_div_eq_div_mul,HT.span]
  · rw [du,he.2];rfl

def joinedPos (s : MachineState) := s.getReg .x10 + s.getReg .x29 * s.getReg .x14

structure SplitAt (s : MachineState) (n i : ℕ) : Prop where
  pc : s.pc = 0x137c
  base : s.getReg .x5 = 73728
  start : s.getReg .x16 = 16321024
  rad : s.getReg .x7 = posRadix i
  dst : s.getReg .x17 = leafCell i
  mask : s.getReg .x13 = 0xffffffff
  remaining : (rankRegs s).num = n / HT.span (i+1)
  acc : (s.getReg .x10).toNat = n % HT.span i
  multiple : (s.getReg .x14).toNat = HT.span i
  factor : s.getReg .x28 = BitVec.ofNat 64 (N i)
  digit : (s.getReg .x29).toNat = Digits.digit n i

theorem after_division {s : MachineState} {n i : ℕ} (h : PosRegs s n i) (hi : i < 4)
    (hd : s.getMem (posRadix i) = BitVec.ofNat 64 (N i)) :
    ∃ u, Steps verifyImage s 47 95 u ∧ SplitAt u n i ∧
      RegsPreserved posChanged s u ∧ u.mem = s.mem := by
  obtain ⟨u,hu,pu,ru,du,fu,gu,mu⟩ := split_pos h hi hd
  refine ⟨_,hu,⟨pu,?_,?_,?_,?_,?_,ru,?_,?_,fu,du⟩,
    fun r hr => gu r (fun h => hr (by simp [posChanged] at h ⊢;tauto)),mu⟩
  all_goals rw [gu _ (by decide)]
  exacts [h.base,h.start,h.rad,h.dst,h.mask,h.acc,h.multiple]

theorem pos_arithmetic {s : MachineState} {n i : ℕ} (hi : i < 4) (h : SplitAt s n i) :
    (joinedPos s).toNat = n % HT.span (i+1) ∧
    (s.getReg .x28 * s.getReg .x14).toNat = HT.span (i+1) := by
  obtain ⟨hn,_,_,hsp⟩ := Digits.toNat_radix i hi
  have hu : n % HT.span i + Digits.digit n i * HT.span i = n % HT.span (i+1) := by
    rw [HT.span,Nat.mod_mul,Nat.mul_comm (Digits.digit n i)];rfl
  have hv : n % HT.span (i+1) < 2^64 := lt_trans
    (Nat.mod_lt _ (show 0 < HT.span (i+1) by interval_cases i <;> decide)) hsp
  constructor
  · rw [joinedPos,BitVec.toNat_add,BitVec.toNat_mul,h.acc,h.digit,h.multiple,
      Nat.mod_eq_of_lt (show Digits.digit n i * HT.span i < 2^64 by omega),hu,Nat.mod_eq_of_lt hv]
  · rw [BitVec.toNat_mul,h.factor,hn,h.multiple,Nat.mul_comm,← HT.span.eq_2,Nat.mod_eq_of_lt hsp]

def storedDigit (s : MachineState) (i : ℕ) (a : Word) :=
  if a = 73096 then joinedPos s else if a = leafCell i then s.getReg .x29 else s.getMem a

theorem store_pos {s : MachineState} {n i : ℕ} (hi : i < 4) (h : SplitAt s n i) :
    ∃ u, Steps verifyImage s 9 15 u ∧ PosRegs u n (i+1) ∧
      RegsPreserved posChanged s u ∧ (∀ a, u.getMem a = storedDigit s i a) := by
  have ho : posStoreRun.res.obligs s := by
    simp only [Result.obligs,posStoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.dst,h.base]
    interval_cases i <;> decide
  have hh := symRun_reloc posStoreRun rfl posStore_at s h.pc ho
  obtain ⟨ha,hf⟩ := pos_arithmetic hi h
  refine ⟨_,hh,⟨?_,h.base,h.start,?_,?_,h.mask,h.remaining,ha,hf⟩,
    SymState.regsPreserved rfl s _,?_⟩
  · simp only [SymState.toState_pc,posStoreRun.res,E.eval,BinOp.eval,CmpOp.eval,h.rad,h.start]
    interval_cases i <;> decide
  · change s.getReg .x7 + 8#64 = _
    rw [h.rad,posRadix,cell_next];rfl
  · change s.getReg .x17 + 8#64 = _
    rw [h.dst,leafCell,cell_next];rfl
  · intro a
    simp only [SymState.toState_getMem,posStoreRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.dst,h.base,show 0#64 = (0 : Word) from rfl,add_zero]
    rfl

def outsidePos (a : Word) := a.toNat < 73096 ∨ 73136 ≤ a.toNat
def OtherWords (s u : MachineState) := ∀ a, outsidePos a → u.getMem a = s.getMem a
def radicesAt (s : MachineState) :=
  ∀ i, i < 4 → s.getMem (posRadix i) = BitVec.ofNat 64 (N i)

structure Extract (s : MachineState) (n i : ℕ) : Prop extends PosRegs s n i where
  table : radicesAt s
  written : ∀ j, j < i → (s.getMem (leafCell j)).toNat = Digits.digit n j
  total : 0 < i → (s.getMem 73096).toNat = n % HT.span i

theorem leaf_separate {i j : ℕ} (hi : i < 4) (hj : j < i) : leafCell j ≠ leafCell i := by
  have hj' : j < 4 := by omega
  interval_cases i <;> interval_cases j <;> decide

theorem position_step {s : MachineState} {n i : ℕ} (hi : i < 4) (h : Extract s n i) :
    ∃ u, Steps verifyImage s 56 110 u ∧ Extract u n (i+1) ∧
      RegsPreserved posChanged s u ∧ OtherWords s u := by
  obtain ⟨v,hv,cv,gv,mv⟩ := after_division h.toPosRegs hi (h.table _ hi)
  obtain ⟨u,hu,cu,gu,mu⟩ := store_pos hi cv
  have hm : OtherWords s u := by
    intro a ha
    rw [mu,storedDigit,if_neg (by intro he;subst a;exact absurd ha (by unfold outsidePos;decide)),
      if_neg (by intro he;subst a;interval_cases i <;> exact absurd ha (by unfold outsidePos;decide))]
    exact congrFun mv a
  refine ⟨u,hv.trans hu,⟨cu,?_,?_,?_⟩,gv.trans gu (fun _ e => e) (fun _ e => e),hm⟩
  · intro j hj
    rw [hm _ (by interval_cases j <;> unfold outsidePos <;> decide),h.table j hj]
  · intro j hj
    have hj' : j < 4 := by omega
    rw [mu,storedDigit,if_neg (by interval_cases j <;> decide)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · rw [if_neg (leaf_separate hi lt),show v.getMem (leafCell j) = s.getMem _ from congrFun mv _,
        h.written _ lt]
    · rw [if_pos rfl,cv.digit]
  · intro _
    rw [mu,storedDigit,if_pos rfl,(pos_arithmetic hi cv).1]

theorem position_loop {s : MachineState} {n : ℕ} (h : Extract s n 0) (i : ℕ) (hi : i ≤ 4) :
    ∃ u, Steps verifyImage s (56*i) (110*i) u ∧ Extract u n i ∧
      RegsPreserved posChanged s u ∧ OtherWords s u := by
  induction i with
  | zero => exact ⟨s,.refl _,h,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,hv,cv,gv,mv⟩ := ih (by omega)
    obtain ⟨u,hu,cu,gu,mu⟩ := position_step (by omega) cv
    exact ⟨u,(hv.trans hu).of_eq (by omega) (by omega),cu,
      gv.trans gu (fun _ e => e) (fun _ e => e),fun a ha => (mu a ha).trans (mv a ha)⟩


structure AtPosition (s : MachineState) (pk : BitVec 128) (x : ParsedSig) (a : Answer) (top : ℕ) :
    Prop where
  pc : s.pc = 0x12a4
  frame : Frame .verify s
  fp : s.getReg .x8 = 16320800
  fields : s.getReg .x20 = 65552
  payload : Payload s pk x
  topWord : TopData s top
  bound : top*2^19 < merkleRadix
  zero : s.getReg .x10 = 0
  mask : s.getReg .x13 = 0xffffffff
  num : (rankRegs s).num = a.toNat / HMSG_T

theorem to_map {s : MachineState} {pk : BitVec 128} {x : ParsedSig} {q : Digest} {top : ℕ}
    {a : Answer} {k : Carry} (h : AtPosition s pk x a top) (hd : decodeHMsg a = some (k,q)) :
    ∃ u, Steps verifyImage s 231 447 u ∧ AtMap u pk x q top := by
  obtain ⟨v,hv,mv,cv⟩ := init_pos h.pc h.zero h.mask h.num
  have hv' : Extract v (a.toNat/HMSG_T) 0 := by
    refine ⟨cv,?_,fun _ hi => by omega,fun he => by omega⟩
    intro i hi
    rw [show v.getMem (posRadix i) = s.getMem _ from congrFun mv.mem _,
      h.payload.tables _ (by interval_cases i <;> decide),loaded_radix i hi]
  obtain ⟨u,hu,cu,gu,mu⟩ := position_loop hv' 4 le_rfl
  have hm : OtherWords s u := fun b hb => (mu b hb).trans (congrFun mv.mem b)
  have hg : SavedInput s u := fun b hb => hm b (by unfold savedCell at hb;unfold outsidePos;omega)
  obtain ⟨hp,hr⟩ := Digits.digest_exact a k q hd
  have hr' := cu.remaining
  rw [HT.span_top] at hr'
  refine ⟨u,hv.trans hu,cu.pc,⟨(gu _ (by decide)).trans (mv.sp.trans h.frame.1),?_⟩,
    (gu _ (by decide)).trans (mv.fp.trans h.fp),(gu _ (by decide)).trans (mv.fields.trans h.fields),
    h.payload.keep hg,⟨?_,?_⟩,h.bound,?_,?_,?_,?_⟩
  · rw [hg _ (by unfold savedCell;decide)];exact h.frame.2
  · rw [hm _ (by unfold outsidePos;decide),h.topWord.lo]
  · rw [hm _ (by unfold outsidePos;decide),h.topWord.hi]
  · rw [cu.total (by decide),HT.span_top,hp]
  · intro i hi
    rw [cu.written i hi,Digits.digit_exact _ _ hp i hi]
  · rw [hr']
    have hh := a.isLt
    rw [show positions = 107139301376 by decide,HMSG_T];omega
  · rw [hr',hr]

theorem after_position {s : MachineState} {pk : BitVec 128} {x : ParsedSig} {q : Digest} {top : ℕ}
    {a : Answer} {k : Carry} (h : AtPosition s pk x a top) (hd : decodeHMsg a = some (k,q)) :
    SimRun verifyImage s (afterTop pk x q top) 213065 (Verdict 2253 462112) := by
  obtain ⟨u,hu,cu⟩ := to_map h hd
  refine (SimRun.steps_then hu (after_map cu)).conseq le_rfl ?_
  rintro v ok c ⟨b,⟨hv,ha,ba,ta,wa⟩,_,rfl⟩ _
  refine ⟨hv,?_,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 40 instructions, 61 ordinary cycles. -/
def accumHCode : List (BitVec 32) := [
  0xf3843503#32, 0x02075613#32, 0x000265b7#32, 0x9905859b#32, 0x02b677b3#32,
  0x02079793#32, 0x02071713#32, 0x02075713#32, 0x00e7e733#32, 0x02b777b3#32,
  0x02079793#32, 0x02085893#32, 0x0117e7b3#32, 0x02b7f8b3#32, 0x02089893#32,
  0x02081813#32, 0x02085813#32, 0x0108e833#32, 0x02b878b3#32, 0x02089893#32,
  0x0206d293#32, 0x0058e8b3#32, 0x02b8f2b3#32, 0x02029293#32, 0x02069693#32,
  0x0206d693#32, 0x00d2e2b3#32, 0x02b2f6b3#32, 0x02069693#32, 0x02055313#32,
  0x0066e333#32, 0x02b376b3#32, 0x02069693#32, 0x02051513#32, 0x02055513#32,
  0x00010a37#32, 0x010a0a13#32, 0x548a3e03#32, 0x540a3e83#32, 0x00a6e3b3#32]

shrincs_block accumHRun := symRun {noAlias := true} accumHCode 0x1000#64 40

theorem accumH_at : CodeAt verifyImage 0x1180#64 accumHCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 14 instructions, 26 ordinary cycles. -/
def testHighCode : List (BitVec 32) := [
  0x02b3f533#32, 0x02be06b3#32, 0x02bebe33#32, 0x00de06b3#32, 0x02be8e33#32,
  0x00ae0533#32, 0xe4a43023#32, 0x01c53533#32, 0x00a68533#32, 0xe2a43c23#32,
  0x02555693#32, 0x08600e13#32, 0x00100513#32, 0x62de6a63#32]

shrincs_block testHighRun := symRun {noAlias := true} testHighCode 0x1000#64 14

theorem testHigh_at : CodeAt verifyImage 0x1220#64 testHighCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 19 instructions, 43 ordinary cycles. -/
def divideHCode : List (BitVec 32) := [
  0x00000513#32, 0xfff00693#32, 0x0206d693#32, 0x02b65e33#32, 0x02b75733#32,
  0x02b7d7b3#32, 0x02b85833#32, 0x02b8d633#32, 0x02b2d8b3#32, 0x02b352b3#32,
  0x02b3d5b3#32, 0x02029293#32, 0x00b2e5b3#32, 0x02061613#32, 0x01166633#32,
  0x02079793#32, 0x0107e7b3#32, 0x020e1e13#32, 0x00ee6333#32]

shrincs_block divideHRun := symRun {noAlias := true} divideHCode 0x1000#64 19

theorem divideH_at : CodeAt verifyImage 0x1258#64 divideHCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def upperPart (r x : Word) := Digits.join r (x >>> 32)
def lowerPart (r x : Word) := Digits.join (rv64_remu (upperPart r x) 154000) (x &&& 0xffffffff)
def remainder (r x : Word) := rv64_remu (lowerPart r x) 154000

def r3 (a : Answer) := remainder 0#64 (d a)
def r2 (a : Answer) := remainder (r3 a) (c a)
def r1 (a : Answer) := remainder (r2 a) (b a)
def lastPart (a : Answer) := lowerPart (r1 a) (Scan.a a)
def carryWord (a : Answer) := rv64_remu (lastPart a) 154000

structure Parts (s : MachineState) (a : Answer) : Prop where
  divisor : s.getReg .x11 = 154000
  dh : s.getReg .x12 = d a >>> 32
  dl : s.getReg .x14 = lowerPart 0#64 (d a)
  ch : s.getReg .x15 = upperPart (r3 a) (c a)
  cl : s.getReg .x16 = lowerPart (r3 a) (c a)
  bh : s.getReg .x17 = upperPart (r2 a) (b a)
  bl : s.getReg .x5 = lowerPart (r2 a) (b a)
  ah : s.getReg .x6 = upperPart (r1 a) (Scan.a a)
  al : s.getReg .x7 = lastPart a

theorem carry_mod (a : Answer) : (carryWord a).toNat = a.toNat % HMSG_T := by
  have hh := (Digits.divide_spec (Digits.words a) 154000 (by decide) (by decide)).2
  rw [Digits.words_num] at hh
  exact hh

theorem carry_digit {a : Answer} {k : Carry} {q : Digest} (hd : decodeHMsg a = some (k,q)) :
    (carryWord a).toNat = k.val := by
  rw [carry_mod,← Scan.carry_spec,(Scan.fields hd).2.1]

theorem truncate32 (w : Word) :
    (w <<< 32) >>> 32 = w &&& 0xffffffff := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,BitVec.toNat_and,show (0xffffffff : Word).toNat = 2^32-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

def topFields (s : MachineState) (x : ParsedSig) :=
  s.getMem (FtsVerify.digit 56) = lo64 x.2.2.2.2.1.val ∧
  s.getMem (FtsVerify.digit 56 + 8#64) = hi64 x.2.2.2.2.1.val

structure RangePass (s : MachineState) (pk : BitVec 128) (x : ParsedSig) (a : Answer) : Prop where
  pc : s.pc = 0x1180
  frame : Frame .verify s
  fp : s.getReg .x8 = 16320800
  payload : Payload s pk x
  digit : topFields s x
  low : s.getMem 16320600 = Scan.a a
  mid : s.getReg .x13 = b a
  high : s.getReg .x16 = c a
  last : s.getReg .x14 = d a


def accumulatedH (s : MachineState) := accumHRun.res.st.toState s 0x1220

theorem accum_h {s : MachineState} {pk : BitVec 128} {x : ParsedSig} {a : Answer}
    (h : RangePass s pk x a) :
    Steps verifyImage s 40 61 (accumulatedH s) ∧ Parts (accumulatedH s) a ∧
      (accumulatedH s).getReg .x20 = 65552 ∧ (accumulatedH s).getReg .x8 = 16320800 ∧
      (accumulatedH s).getReg .x29 = lo64 x.2.2.2.2.1.val ∧
      (accumulatedH s).getReg .x28 = hi64 x.2.2.2.2.1.val := by
  have ho : accumHRun.res.obligs s := by
    simp only [Result.obligs,accumHRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp]
    decide
  have hh := symRun_reloc accumHRun rfl accumH_at s h.pc ho
  refine ⟨hh,?_,rfl,h.fp,h.digit.1,h.digit.2⟩
  constructor
  all_goals simp only [accumulatedH,SymState.toState_getReg,accumHRun.res,RegFile.get,E.eval,
    BinOp.eval,h.fp,h.mid,h.high,h.last,
    show (16320800 : Word) + 18446744073709551416#64 = 16320600 by rfl,h.low,
    show (32#64).toNat % 64 = 32 by rfl,truncate32,lowerPart,upperPart,lastPart,r1,r2,r3,
    remainder,Digits.join,BitVec.zero_shiftLeft,BitVec.zero_or]
  all_goals rfl

def upperSibling (x : ParsedSig) (k : Carry) := x.2.2.2.2.1.val * HMSG_T + k.val

theorem top_size (x : ParsedSig) (k : Carry) :
    x.2.2.2.2.1.val < 2^128 ∧ upperSibling x k < 2^128 := by
  have hx := x.2.2.2.2.1.isLt
  have hk := k.isLt
  unfold THI TLO at hx
  unfold upperSibling
  unfold HMSG_T at hk ⊢
  omega

theorem high_limit {n : ℕ} (hn : n < 2^128) :
    (134#64).ult (hi64 n >>> 37) = true ↔ ¬ n*2^19 < merkleRadix := by
  rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_ushiftRight,hi_nat,Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show n / 2^64 < 2^64 by omega),Nat.div_div_eq_div_mul,← pow_add]
  change 134 < n / 2^101 ↔ ¬n*2^19 < 135*2^120
  omega

theorem top_product (x : ParsedSig) {a : Answer} {q : Digest} {k : Carry}
    (hd : decodeHMsg a = some (k,q)) :
    lo64 x.2.2.2.2.1.val * 154000 + carryWord a = lo64 (upperSibling x k) ∧
      joinHi x.2.2.2.2.1.val 154000 (carryWord a) = hi64 (upperSibling x k) := by
  have hb := (top_size x k).1
  have hw : (154000 : Word).toNat = HMSG_T := rfl
  constructor
  · rw [mul_comm,(mul128 154000 _ hb).1,BitVec.toNat_eq,BitVec.toNat_add,
      lo_nat,carry_digit hd,lo_nat,hw,Nat.mod_add_mod,Nat.mul_comm,upperSibling]
  · rw [join_hi hb,hw,carry_digit hd,upperSibling]

def topPC (t : ℕ) : Word := if t*2^19 < merkleRadix then 0x1258 else 0x1888

def tested (s : MachineState) (t : ℕ) := testHighRun.res.st.toState s (topPC t)

theorem top_step {s : MachineState} {x : ParsedSig} {a : Answer} {q : Digest} {k : Carry}
    (hp : s.pc = 0x1220) (hf : s.getReg .x8 = 16320800)
    (h : Parts s a) (hl : s.getReg .x29 = lo64 x.2.2.2.2.1.val)
    (hh : s.getReg .x28 = hi64 x.2.2.2.2.1.val) (hd : decodeHMsg a = some (k,q)) :
    Steps verifyImage s 14 26 (tested s (upperSibling x k)) := by
  have ho : testHighRun.res.obligs s := by
    simp only [Result.obligs,testHighRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf]
    decide
  have hrun := symRun_reloc testHighRun rfl testHigh_at s hp ho
  have he := (top_product x hd).2
  unfold joinHi borrow carryWord at he
  have hv : testHighRun.res.pc.eval s + (0x1220#64 - 0x1000#64) = topPC (upperSibling x k) := by
    simp only [testHighRun.res,E.eval,BinOp.eval,CmpOp.eval,h.divisor,h.al,hl,hh,
      show (37#64).toNat % 64 = 37 by rfl,he,high_limit (top_size x k).2,topPC]
    split_ifs <;> rfl
  rw [hv] at hrun
  exact hrun


theorem top_store {s : MachineState} {x : ParsedSig} {a : Answer} {q : Digest} {k : Carry}
    (hf : s.getReg .x8 = 16320800) (h : Parts s a)
    (hl : s.getReg .x29 = lo64 x.2.2.2.2.1.val) (hh : s.getReg .x28 = hi64 x.2.2.2.2.1.val)
    (hd : decodeHMsg a = some (k,q)) (w : Word) :
    (tested s (upperSibling x k)).getMem w =
      if w = 16320344 then hi64 (upperSibling x k) else
      if w = 16320352 then lo64 (upperSibling x k) else s.getMem w := by
  obtain ⟨elo,ehi⟩ := top_product x hd
  unfold joinHi borrow carryWord at ehi
  unfold carryWord at elo
  rw [tested,SymState.toState_getMem]
  simp only [testHighRun.res,memEval,Addr.eval,E.eval,BinOp.eval,hf,h.divisor,h.al,hl,hh,ehi]
  rw [elo]
  rfl

structure Tested (s : MachineState) (pk : BitVec 128) (x : ParsedSig) (a : Answer) (t : ℕ) :
    Prop where
  pc : s.pc = topPC t
  frame : Frame .verify s
  fp : s.getReg .x8 = 16320800
  fields : s.getReg .x20 = 65552
  payload : Payload s pk x
  topWord : TopData s t
  parts : Parts s a
  bad : s.getReg .x10 = 1

theorem tested_step {s : MachineState} {pk : BitVec 128} {x : ParsedSig} {a : Answer} {q : Digest}
    {v : MachineState} {k : Carry} (h : RangePass s pk x a)
    (hd : decodeHMsg a = some (k,q)) (pv : v.pc = 0x1220) (cv : Parts v a)
    (fv : v.getReg .x20 = 65552) (gv : v.getReg .x8 = 16320800)
    (lv : v.getReg .x29 = lo64 x.2.2.2.2.1.val) (rv : v.getReg .x28 = hi64 x.2.2.2.2.1.val)
    (sv : v.getReg .x2 = 16320336) (mv : v.mem = s.mem) :
    ∃ u, Steps verifyImage v 14 26 u ∧ Tested u pk x a (upperSibling x k) := by
  have hu := top_step (x:=x) (s:=v) pv gv cv lv rv hd
  have hm := top_store (x:=x) gv cv lv rv hd
  have hs : SavedInput s (tested v (upperSibling x k)) := by
    intro w hw
    rw [hm,if_neg (by intro he;subst w;exact absurd hw (by unfold savedCell;decide)),
      if_neg (by intro he;subst w;exact absurd hw (by unfold savedCell;decide))]
    exact congrFun mv w
  refine ⟨_,hu,rfl,⟨sv,?_⟩,gv,fv,h.payload.keep hs,⟨?_,?_⟩,
    ⟨cv.divisor,cv.dh,cv.dl,cv.ch,cv.cl,cv.bh,cv.bl,cv.ah,cv.al⟩,rfl⟩
  · rw [hs _ (by unfold savedCell;decide)];exact h.frame.2
  · rw [hm,if_neg (by decide),if_pos rfl]
  · rw [hm,if_pos rfl]

theorem join_top {s : MachineState} {pk : BitVec 128} {x : ParsedSig} {a : Answer} {q : Digest}
    {k : Carry} (h : RangePass s pk x a) (hd : decodeHMsg a = some (k,q)) :
    ∃ u, Steps verifyImage s 54 87 u ∧ Tested u pk x a (upperSibling x k) := by
  obtain ⟨hv,cv,fv,gv,lv,rv⟩ := accum_h h
  obtain ⟨u,hu,cu⟩ := tested_step h hd rfl cv fv gv lv rv h.frame.1 rfl
  exact ⟨u,hv.trans hu,cu⟩

def dividedH (s : MachineState) := divideHRun.res.st.toState s 0x12a4

theorem digest_quotient {s : MachineState} {a : Answer} (h : Parts s a) :
    (rankRegs (dividedH s)).num = a.toNat / HMSG_T := by
  have he : rankRegs (dividedH s) = (Digits.divide (Digits.words a) 154000).1 := by
    simp only [rankRegs,dividedH,SymState.toState_getReg,divideHRun.res,RegFile.get,E.eval,
      BinOp.eval,h.divisor,h.dh,h.dl,h.ch,h.cl,h.bh,h.bl,h.ah,h.al,
      show (32#64).toNat % 64 = 32 from rfl,Digits.divide,Digits.part,Digits.words,
      lastPart,r1,r2,r3,remainder,lowerPart,upperPart,Digits.join,
      BitVec.zero_shiftLeft,BitVec.zero_or]
  rw [he,(Digits.divide_spec _ 154000 (by decide) (by decide)).1,Digits.words_num]
  rfl

theorem to_position {s : MachineState} {pk : BitVec 128} {x : ParsedSig} {a : Answer} {t : ℕ}
    (h : Tested s pk x a t) (ht : t*2^19 < merkleRadix) :
    Steps verifyImage s 19 43 (dividedH s) ∧ AtPosition (dividedH s) pk x a t := by
  have hp := h.pc
  rw [topPC,if_pos ht] at hp
  have hh := symRun_reloc divideHRun rfl divideH_at s hp
    (by simp only [Result.obligs,divideHRun.res,Oblig.all])
  exact ⟨hh,rfl,⟨h.frame.1,h.frame.2⟩,h.fp,h.fields,h.payload.keep (fun _ _ => rfl),
    ⟨h.topWord.lo,h.topWord.hi⟩,ht,rfl,rfl,digest_quotient h.parts⟩


theorem joined_digest {dec : Option (Carry × Digest)} {k : Carry} {q : Digest}
    {join : Carry → Option ℕ} {t : ℕ} {P : Prop} [Decidable P]
    (hd : dec = some (k,q)) (hj : join k = if P then some t else none)
    (valid : Pos → Bool) (f : Digest → ℕ → OracleComp HashSpec Bool) :
    HT.withDigest dec join valid f =
      if P then (if valid q.1 then f q t else pure false) else pure false := by
  rw [hd,HT.withDigest,hj]
  by_cases h : P
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]

theorem digest_branch (pk : BitVec 128) (x : ParsedSig) {a : Answer} {q : Digest}
    {k : Carry} (hd : decodeHMsg a = some (k,q)) :
    HT.verifyDigest ask pk x a =
      if upperSibling x k * 2^19 < merkleRadix then afterTop pk x q (upperSibling x k)
      else pure false := by
  have he : HT.joinTop x.2.2 k =
      if upperSibling x k * 2^19 < merkleRadix then some (upperSibling x k) else none := rfl
  exact joined_digest hd he (fun p => HT.padOK p x.2.2)
    (fun d => HT.verifyPath ask pk x d.1 d.route)

theorem after_range {s : MachineState} {pk : BitVec 128} {x : ParsedSig} {a : Answer} {q : Digest}
    {k : Carry} (h : RangePass s pk x a) (hd : decodeHMsg a = some (k,q)) :
    SimRun verifyImage s (HT.verifyDigest ask pk x a) 213138 (Verdict 2253 462242) := by
  obtain ⟨u,hu,cu⟩ := join_top h hd
  rw [digest_branch pk x hd]
  by_cases ht : upperSibling x k * 2^19 < merkleRadix
  · rw [if_pos ht]
    obtain ⟨hv,cv⟩ := to_position cu ht
    refine (SimRun.steps_then (hu.trans hv) (after_position cv hd)).conseq le_rfl ?_
    rintro v ok c ⟨b,⟨hw,ha,ba,ta,wa⟩,_,rfl⟩ _
    refine ⟨hw,?_,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega
  · rw [if_neg ht]
    have hp := cu.pc
    rw [topPC,if_neg ht] at hp
    refine (SimRun.of_steps_val false hu).conseq (by decide) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨BadPad.done ⟨hp,cu.bad⟩ cu.frame,rfl,Nat.zero_le _,by decide,by decide⟩

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 6 instructions, 6 ordinary cycles. -/
def checkDCode : List (BitVec 32) := [
  0xf4043683#32, 0xf5043703#32, 0xf4843803#32, 0xffffd537#32, 0x4375059b#32,
  0x02b71263#32]

shrincs_block checkDRun := symRun {noAlias := true} checkDCode 0x1000#64 6

theorem checkD_at : CodeAt verifyImage 0x1134#64 checkDCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def checkCCode : List (BitVec 32) := [
  0x00f91537#32, 0x93053583#32, 0x02b81263#32]

shrincs_block checkCRun := symRun {noAlias := true} checkCCode 0x1000#64 3

theorem checkC_at : CodeAt verifyImage 0x114c#64 checkCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def checkBCode : List (BitVec 32) := [
  0x00f91537#32, 0x93853583#32, 0x00100513#32, 0x00d5fe63#32]

shrincs_block checkBRun := symRun {noAlias := true} checkBCode 0x1000#64 4

theorem checkB_at : CodeAt verifyImage 0x1158#64 checkBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def rejectBCode : List (BitVec 32) := [
  0x7200006f#32]

shrincs_block rejectBRun := symRun {noAlias := true} rejectBCode 0x1000#64 1

theorem rejectB_at : CodeAt verifyImage 0x1168#64 rejectBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def passDCode : List (BitVec 32) := [
  0x00100513#32, 0x00b76863#32]

shrincs_block passDRun := symRun {noAlias := true} passDCode 0x1000#64 2

theorem passD_at : CodeAt verifyImage 0x116c#64 passDCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def rejectDCode : List (BitVec 32) := [
  0x7140006f#32]

shrincs_block rejectDRun := symRun {noAlias := true} rejectDCode 0x1000#64 1

theorem rejectD_at : CodeAt verifyImage 0x1174#64 rejectDCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def passCCode : List (BitVec 32) := [
  0x00100513#32, 0x70b87663#32]

shrincs_block passCRun := symRun {noAlias := true} passCCode 0x1000#64 2

theorem passC_at : CodeAt verifyImage 0x1178#64 passCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def maxD : Word := 0xffffffffffffd437
def maxC : Word := 0x60a3aa450eaaf4b8
def maxB : Word := 0x8204ddafda000000

structure RangeBounds (s : MachineState) : Prop where
  middle : s.getMem 16320816 = maxC
  low : s.getMem 16320824 = 0x8204ddafd9ffffff

theorem range_bounds : RangeBounds Caller.verifier.loaded := by
  constructor
  · apply image_word .verifier 0 _ _ rfl (by change _ ≤ verifyData.length;rw [verifyData_length];decide)
    decide +kernel
  · apply image_word .verifier 1 _ _ rfl (by change _ ≤ verifyData.length;rw [verifyData_length];decide)
    decide +kernel

structure RangeWords (s : MachineState) (a : Answer) : Prop where
  mid : s.getReg .x13 = b a
  high : s.getReg .x16 = c a
  last : s.getReg .x14 = d a

structure DigestMem (s : MachineState) (a : Answer) : Prop where
  low : s.getMem 16320600 = Scan.a a
  mid : s.getMem 16320608 = b a
  high : s.getMem 16320616 = c a
  last : s.getMem 16320624 = d a

theorem high_compare {s : MachineState} {a : Answer} (hp : s.pc = 0x1134)
    (hf : s.getReg .x8 = 16320800) (h : DigestMem s a) :
    ∃ u, Steps verifyImage s 6 6 u ∧ Same s u ∧ RangeWords u a ∧ u.getReg .x11 = maxD ∧
      u.pc = (if d a ≠ maxD then 0x116c else 0x114c) := by
  have ho : checkDRun.res.obligs s := by
    simp only [Result.obligs,checkDRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf]
    decide
  have hh := symRun_reloc checkDRun rfl checkD_at s hp ho
  refine ⟨_,hh,⟨rfl,rfl,rfl,rfl⟩,⟨?_,?_,?_⟩,rfl,?_⟩
  all_goals simp only [SymState.toState_pc,SymState.toState_getReg,checkDRun.res,RegFile.get,
    E.eval,BinOp.eval,CmpOp.eval,hf]
  · exact h.mid
  · exact h.high
  · exact h.last
  · simp only [bne_iff_ne]
    change (if s.getMem 16320624 ≠ maxD then _ else _) + _ = _
    rw [h.last];split <;> rfl

theorem middle_compare {s : MachineState} {a : Answer} (hp : s.pc = 0x114c)
    (h : RangeWords s a) (ht : RangeBounds s) :
    ∃ u, Steps verifyImage s 3 3 u ∧ Same s u ∧ RangeWords u a ∧ u.getReg .x11 = maxC ∧
      u.pc = (if c a ≠ maxC then 0x1178 else 0x1158) := by
  have ho : checkCRun.res.obligs s := by
    simp only [Result.obligs,checkCRun.res,Oblig.all]
  have hh := symRun_reloc checkCRun rfl checkC_at s hp ho
  refine ⟨_,hh,⟨rfl,rfl,rfl,rfl⟩,⟨h.mid,h.high,h.last⟩,ht.middle,?_⟩
  simp only [SymState.toState_pc,checkCRun.res,E.eval,CmpOp.eval,h.high,bne_iff_ne]
  change (if c a ≠ s.getMem 16320816 then _ else _) + _ = _
  rw [ht.middle];split <;> rfl


theorem low_compare {s : MachineState} {a : Answer} (hp : s.pc = 0x1158)
    (h : RangeWords s a) (ht : RangeBounds s) :
    ∃ u, Steps verifyImage s 4 4 u ∧ Same s u ∧ RangeWords u a ∧ u.getReg .x10 = 1 ∧
      u.pc = (if b a < maxB then 0x1180 else 0x1168) := by
  have hh := symRun_reloc checkBRun rfl checkB_at s hp (by trivial)
  refine ⟨_,hh,⟨rfl,rfl,rfl,rfl⟩,⟨h.mid,h.high,h.last⟩,rfl,?_⟩
  have he : ¬(s.getMem 16320824 < b a) ↔ b a < maxB := by
    rw [ht.low,BitVec.lt_def,BitVec.lt_def,
      show (0x8204ddafd9ffffff : Word).toNat = 0x8204ddafd9ffffff by rfl,
      show maxB.toNat = 0x8204ddafda000000 by rfl]
    omega
  simp only [SymState.toState_pc,checkBRun.res,E.eval,CmpOp.eval,h.mid,
    Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_lt]
  change (if ¬(s.getMem 16320824 < b a) then _ else _) + _ = _
  simp only [he]
  split <;> rfl

theorem branch_d {s : MachineState} {a : Answer} (hp : s.pc = 0x116c)
    (h : RangeWords s a) (hb : s.getReg .x11 = maxD) :
    ∃ u, Steps verifyImage s 2 2 u ∧ Same s u ∧ RangeWords u a ∧ u.getReg .x10 = 1 ∧
      u.pc = (if d a < maxD then 0x1180 else 0x1174) := by
  have hh := symRun_reloc passDRun rfl passD_at s hp (by trivial)
  refine ⟨_,hh,⟨rfl,rfl,rfl,rfl⟩,⟨h.mid,h.high,h.last⟩,rfl,?_⟩
  simp only [SymState.toState_pc,passDRun.res,E.eval,CmpOp.eval,h.last,hb,BitVec.ult_iff_lt]
  split <;> rfl

theorem branch_c {s : MachineState} {a : Answer} (hp : s.pc = 0x1178)
    (h : RangeWords s a) (hb : s.getReg .x11 = maxC) :
    ∃ u, Steps verifyImage s 2 2 u ∧ Same s u ∧ RangeWords u a ∧ u.getReg .x10 = 1 ∧
      u.pc = (if c a < maxC then 0x1180 else 0x1888) := by
  have hh := symRun_reloc passCRun rfl passC_at s hp (by trivial)
  refine ⟨_,hh,⟨rfl,rfl,rfl,rfl⟩,⟨h.mid,h.high,h.last⟩,rfl,?_⟩
  simp only [SymState.toState_pc,passCRun.res,E.eval,CmpOp.eval,h.high,hb,
    Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_lt]
  split_ifs <;> rfl

theorem range_fail {s : MachineState} (hp : s.pc = 0x1168 ∨ s.pc = 0x1174)
    (hb : s.getReg .x10 = 1) : ∃ u, Steps verifyImage s 1 1 u ∧ Same s u ∧ BadPad u := by
  rcases hp with hp|hp
  · have hh := symRun_reloc rejectBRun rfl rejectB_at s hp (by trivial)
    exact ⟨_,hh,⟨rfl,rfl,rfl,rfl⟩,rfl,hb⟩
  · have hh := symRun_reloc rejectDRun rfl rejectD_at s hp (by trivial)
    exact ⟨_,hh,⟨rfl,rfl,rfl,rfl⟩,rfl,hb⟩

theorem RangeBounds.same {s u : MachineState} (h : RangeBounds s) (hu : Same s u) :
    RangeBounds u := ⟨(congrFun hu.mem _).trans h.middle,(congrFun hu.mem _).trans h.low⟩

theorem compare_digest {s : MachineState} {a : Answer} (hp : s.pc = 0x1134)
    (hf : s.getReg .x8 = 16320800) (h : DigestMem s a) (ht : RangeBounds s) :
    ∃ u m, Steps verifyImage s m m u ∧ m ≤ 14 ∧ Same s u ∧
      ((Scan.inRange a ∧ u.pc = 0x1180 ∧ RangeWords u a) ∨ (¬Scan.inRange a ∧ BadPad u)) := by
  obtain ⟨v,hv,mv,cv,bv,pv⟩ := high_compare hp hf h
  unfold Scan.inRange
  rw [← show maxD = 0xffffffffffffd437 from rfl,← show maxC = 0x60a3aa450eaaf4b8 from rfl]
  by_cases ed : d a ≠ maxD
  · rw [if_pos ed] at pv ⊢
    obtain ⟨u,hu,mu,cu,bu,pu⟩ := branch_d pv cv bv
    split at pu
    · rename_i hl
      exact ⟨_,_,hv.trans hu,by decide,mv.trans mu,Or.inl ⟨hl,pu,cu⟩⟩
    · rename_i hl
      obtain ⟨w,hw,mw,bw⟩ := range_fail (Or.inr pu) bu
      exact ⟨_,_,(hv.trans hu).trans hw,by decide,(mv.trans mu).trans mw,Or.inr ⟨hl,bw⟩⟩
  · rw [if_neg ed] at pv ⊢
    obtain ⟨t,ht',mt,ct,bt,pt⟩ := middle_compare pv cv (ht.same mv)
    have st := hv.trans ht'
    have keep := mv.trans mt
    by_cases ec : c a ≠ maxC
    · rw [if_pos ec] at pt ⊢
      obtain ⟨u,hu,mu,cu,bu,pu⟩ := branch_c pt ct bt
      refine ⟨_,_,st.trans hu,by decide,keep.trans mu,?_⟩
      split at pu
      · rename_i hl
        exact Or.inl ⟨hl,pu,cu⟩
      · rename_i hl
        exact Or.inr ⟨hl,pu,bu⟩
    · rw [if_neg ec] at pt ⊢
      obtain ⟨u,hu,mu,cu,bu,pu⟩ := low_compare pt ct (ht.same keep)
      split at pu
      · rename_i hl
        exact ⟨_,_,st.trans hu,by decide,keep.trans mu,Or.inl ⟨hl,pu,cu⟩⟩
      · rename_i hl
        obtain ⟨w,hw,mw,bw⟩ := range_fail (Or.inl pu) bu
        exact ⟨_,_,(st.trans hu).trans hw,le_rfl,(keep.trans mu).trans mw,Or.inr ⟨hl,bw⟩⟩

structure AfterH (s : MachineState) (pk : BitVec 128) (x : ParsedSig) (a : Answer) : Prop where
  pc : s.pc = 0x1134
  frame : Frame .verify s
  fp : s.getReg .x8 = 16320800
  payload : Payload s pk x
  digit : topFields s x
  reply : DigestMem s a

theorem digest_bad (a : Answer) : decodeHMsg a = none ↔ ¬ Scan.inRange a := by
  rw [Scan.inRange_spec,decodeHMsg,Radix.fromBits]
  split <;> simp [*]


theorem after_hmsg {s : MachineState} {pk : BitVec 128} {x : ParsedSig} {a : Answer}
    (h : AfterH s pk x a) :
    SimRun verifyImage s (HT.verifyDigest ask pk x a) 213152 (Verdict 2253 462256) := by
  have ht : RangeBounds s := by
    constructor <;> rw [h.payload.tables _ (by decide)]
    exact range_bounds.middle
    exact range_bounds.low
  obtain ⟨u,m,hu,hm,mu,ru⟩ := compare_digest h.pc h.fp h.reply ht
  rcases ru with ⟨hr,hp,hg⟩|⟨hr,hb⟩
  · have he (w : Word) : u.getMem w = s.getMem w := congrFun mu.mem w
    have ho : RangePass u pk x a := ⟨hp,mu.frame h.frame,mu.fp.trans h.fp,
      h.payload.keep (fun w _ => he w),⟨(he _).trans h.digit.1,(he _).trans h.digit.2⟩,
      (he _).trans h.reply.low,hg.mid,hg.high,hg.last⟩
    obtain ⟨⟨k,q⟩,hd⟩ := Option.ne_none_iff_exists'.mp (show decodeHMsg a ≠ none from
      fun e => (digest_bad a).mp e hr)
    refine (SimRun.steps_then hu (after_range ho hd)).conseq (by omega) ?_
    rintro v ok c ⟨b,⟨hw,ha,ba,ta,wa⟩,_,rfl⟩ _
    refine ⟨hw,?_,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega
  · rw [HT.verifyDigest,(digest_bad a).mpr hr,HT.withDigest]
    refine (SimRun.of_steps_val false hu).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨hb.done (mu.frame h.frame),rfl,Nat.zero_le _,by change m ≤ _;omega,by change m ≤ 169886;omega⟩

/-- 20 instructions, 20 ordinary cycles. -/
def hmsgSendCode : List (BitVec 32) := [
  0x00010537#32, 0x00053583#32, 0x00853503#32, 0x00300613#32, 0xeec43c23#32,
  0xf0b43023#32, 0xf0a43423#32, 0x03003503#32, 0xf0a43823#32, 0x03803503#32,
  0xf0a43c23#32, 0x04003503#32, 0xf2a43023#32, 0x04803503#32, 0xf2a43423#32,
  0xf2043823#32, 0xef840513#32, 0x04000593#32, 0xf3840613#32, 0x00000293#32]

shrincs_block hmsgSendRun := symRun {noAlias := true} hmsgSendCode 0x1000#64 20

theorem hmsgSend_at : CodeAt verifyImage 0x10e0#64 hmsgSendCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def signedNonce (x : ParsedSig) : Nonce := (x.1.1,x.1.2.1)
def nonceAt (s : MachineState) (x : ParsedSig) :=
  (s.getMem 65536).toNat + (s.getMem 65544).toNat * 2^64 = nonceNum (signedNonce x)

structure Unpacked (s : MachineState) (pk : BitVec 128) (msg : Answer) (x : ParsedSig) :
    Prop where
  frame : Frame .verify s
  fp : s.getReg .x8 = 16320800
  payload : Payload s pk x
  digit : topFields s x
  nonce : nonceAt s x
  message : Scan.message s msg

def hmsgWords (s : MachineState) : ℕ → Word
  | 0 => 3
  | 1 => s.getMem 65536
  | 2 => s.getMem 65544
  | 3 => s.getMem 48
  | 4 => s.getMem 56
  | 5 => s.getMem 64
  | 6 => s.getMem 72
  | _ => 0

def hmsgSent (s : MachineState) := hmsgSendRun.res.st.toState s 0x1130

theorem message_store {s : MachineState} (hf : s.getReg .x8 = 16320800) (w : Word) :
    (hmsgSent s).getMem w = storeBlock s 16320536 (hmsgWords s) w := by
  simp only [hmsgSent,SymState.toState_getMem,hmsgSendRun.res,memEval,Addr.eval,E.eval,
    hf]
  rfl

set_option exponentiation.threshold 1024 in
theorem message_packet {s : MachineState} {pk : BitVec 128} {msg : Answer} {x : ParsedSig}
    (h : Unpacked s pk msg x) :
    S2795.Wire.packWords 8 (hmsgWords s) = msgBlock (signedNonce x) msg := by
  apply BitVec.eq_of_toNat_eq
  rw [msgBlock_exact]
  simp only [S2795.Wire.packWords_toNat,Finset.sum_range_succ,Finset.sum_range_zero,hmsgWords]
  have hm := h.message
  have hn := h.nonce
  unfold Scan.message at hm
  unfold nonceAt at hn
  rw [← hm,← hn]
  norm_num [show (0 : Word).toNat = 0 from rfl,show (3 : Word).toNat = 3 from rfl]
  ring

theorem prepare_msg {s : MachineState} (hp : s.pc = 0x10e0) (hf : s.getReg .x8 = 16320800) :
    Steps verifyImage s 20 20 (hmsgSent s) ∧ (hmsgSent s).getReg .x5 = 0 ∧
    (hmsgSent s).getReg .x10 = 16320536 ∧ (hmsgSent s).getReg .x11 = 64 ∧
      (hmsgSent s).getReg .x12 = 16320600 := by
  have ho : hmsgSendRun.res.obligs s := by
    simp only [Result.obligs,hmsgSendRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf]
    repeat' apply And.intro
    all_goals decide
  have hh := symRun_reloc hmsgSendRun rfl hmsgSend_at s hp ho
  refine ⟨hh,rfl,?_,rfl,?_⟩
  all_goals simp only [hmsgSent,SymState.toState_getReg,hmsgSendRun.res,RegFile.get,E.eval,
    BinOp.eval,hf];rfl


theorem message_saved {s : MachineState} (a : Answer) (hf : s.getReg .x8 = 16320800)
    (hd : (hmsgSent s).getReg .x12 = 16320600) :
    SavedInput s (writeHash (hmsgSent s) a) := by
  intro w hw
  rw [writeHash_getMem_ne,message_store hf,storeBlock]
  · repeat' rw [if_neg (by intro he;subst w;exact absurd hw (by unfold savedCell;decide))]
  all_goals rw [hd];intro he;subst w;exact absurd hw (by unfold savedCell;decide)

theorem call_hmsg {s : MachineState} {pk : BitVec 128} {msg : Answer} {x : ParsedSig}
    (hp : s.pc = 0x10e0) (h : Unpacked s pk msg x) :
    SimRun verifyImage s (ask (msgBlock (signedNonce x) msg)) 21 (fun u a c =>
      AfterH u pk x a ∧ c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles = 150) := by
  obtain ⟨hv,h₅,h₁,h₂,h₃⟩ := prepare_msg hp h.fp
  have valid : hashArgumentsValid (hmsgSent s) = true :=
    hashArgumentsValid_of _ _ _ 1 h₁ h₂ h₃ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx : hashInput (hmsgSent s) = asQuery (msgBlock (signedNonce x) msg) := by
    rw [read_block (message_store (s:=s) h.fp) (by decide) (by decide) h₁ h₂,message_packet h]
  have he : fetch verifyImage (hmsgSent s) = some (.base .ECALL) := by
    unfold fetch;rw [show (hmsgSent s).pc = 0x1130 from rfl];rfl
  refine (SimRun.steps_then hv (SimRun.of_hash he h₅ valid hx)).conseq le_rfl ?_
  rintro u a fee ⟨cost,⟨rfl,rfl⟩,_,rfl⟩ _
  have hm := message_saved a h.fp h₃
  have hw := writeHash_getMem_words (hmsgSent s) a
  rw [h₃] at hw
  refine ⟨⟨(writeHash_pc _ _).trans (by rfl),⟨?_,?_⟩,?_,h.payload.keep hm,⟨?_,?_⟩,
    ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2⟩⟩,rfl,rfl,rfl⟩
  · rw [writeHash_getReg];exact h.frame.1
  · rw [hm _ (by unfold savedCell;decide)];exact h.frame.2
  · rw [writeHash_getReg];exact h.fp
  · rw [hm _ (Or.inl (by decide))];exact h.digit.1
  · rw [hm _ (Or.inl (by decide))];exact h.digit.2

def verifyParsed (pk : BitVec 128) (msg : Answer) (x : ParsedSig) : OracleComp HashSpec Bool := do
  let a ← ask (msgBlock (signedNonce x) msg)
  HT.verifyDigest ask pk x a

theorem verify_parsed {s : MachineState} {pk : BitVec 128} {msg : Answer} {x : ParsedSig}
    (hp : s.pc = 0x10e0) (h : Unpacked s pk msg x) :
    SimRun verifyImage s (verifyParsed pk msg x) 213173 (Verdict 2254 462406) := by
  have hh := call_hmsg hp h
  unfold verifyParsed
  refine (SimRun.bind (m₂:=213152) (P₂:=fun _ _ _ => Verdict 2253 462256) hh
    ?_).conseq le_rfl ?_
  · rintro u a c ⟨hu,_⟩ _
    exact after_hmsg hu
  · rintro v ok c ⟨u,a,c₁,c₂,⟨_,ca,ba,ta⟩,_,⟨hv,cb,bb,tb,wb⟩,_,rfl⟩ _
    refine ⟨hv,?_,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

attribute [local irreducible] decode layout HT.verifyDigest HT.verifyIdeal Contest.verifyIdeal

theorem on_wire (msg : Message) (pk : PublicKey) (sig : Sig) {x : ParsedSig}
    (hd : decode sig = some x) :
    idealProgram .verify (msg,pk,sig) =
      (fun ok => if ok then some () else none) <$> verifyParsed pk msg x := by
  have he : HT.verifyIdeal ask pk msg sig = verifyParsed pk msg x := by
    unfold HT.verifyIdeal
    rw [hd]
    rfl
  rw [idealProgram,Contest.verifyIdeal,he]

theorem enter_parsed {s : MachineState} (hp : s.pc = 0x10dc) (hz : s.getReg .x10 ≠ 0) :
    Steps verifyImage s 1 1 (s.setPC 0x10e0) := by
  have he : fetch verifyImage s = some (.base (.BEQ .x10 .x0 0x7a8)) := by
    unfold fetch;rw [hp];rfl
  have ha : Steps verifyImage s 1 1 (execInstrBr s (.BEQ .x10 .x0 0x7a8)) :=
    Steps.step he rfl (.refl _)
  simp only [execInstrBr,show s.getReg .x0 = 0 from rfl,beq_iff_eq,if_neg hz,hp] at ha
  exact ha

theorem canonical (msg : Message) (pk : PublicKey) (sig : Sig) {x : ParsedSig}
    (hd : decode sig = some x) {k c : ℕ} {s : MachineState}
    (hu : Steps verifyImage (innerStart .verify (msg,pk,sig)) k c s)
    (hp : s.pc = 0x10dc) (hz : s.getReg .x10 ≠ 0)
    (hf : Unpacked s pk msg x) (hk : k ≤ 86633) (hc : c ≤ 86633) :
    Body .verify (msg,pk,sig) := by
  have hv := hu.trans (enter_parsed hp hz)
  have hi : Unpacked (s.setPC 0x10e0) pk msg x :=
    ⟨hf.frame,hf.fp,hf.payload.keep (fun _ _ => rfl),hf.digit,hf.nonce,hf.message⟩
  have hh := verify_parsed rfl hi
  apply body_of_lockstep
  refine inner_to_body .verify _ _ (k+1+213173) ?_ ?_
  · change 17 + (k + 1 + 213173 + 15) ≤ 2^36 - 9
    omega
  · rw [on_wire msg pk sig hd]
    refine (SimRun.steps_then hv (hh.map (fun ok => if ok then some () else none))).conseq le_rfl ?_
    rintro u a d ⟨cost,⟨ok,⟨hw,_,_,_,hcw⟩,rfl⟩,_,rfl⟩ _
    refine ⟨hw.1,hw.2.1,Levels.Finished.result hw,?_⟩
    simp only [↓reduceIte,ExecCost.add]
    omega


/-- All inputs, including noncanonical encodings, use the same unpacker. -/
theorem after_unpack (msg : Message) (pk : PublicKey) (sig : Sig)
    {k c : ℕ} {s : MachineState}
    (hu : Steps verifyImage (innerStart .verify (msg,pk,sig)) k c s)
    (hp : s.pc = 0x10dc) (hf : Frame .verify s)
    (hz : s.getReg .x10 ≠ 0 ↔ sig.toNat < layout.size)
    (hx : ∀ x, decode sig = some x → Unpacked s pk msg x)
    (hk : k ≤ 86633) (hc : c ≤ 86633) : Body .verify (msg,pk,sig) := by
  cases hd : decode sig with
  | none =>
    have hh := (reject_high sig).mp hd
    exact noncanonical msg pk sig hh hu hp
      (by by_contra hn;exact (not_lt.mpr hh) (hz.mp hn)) hf (by omega) (by omega)
  | some x =>
    have hh : sig.toNat < layout.size := lt_of_not_ge fun h =>
      (by have he := (reject_high sig).mpr h;rw [hd] at he;contradiction)
    exact canonical msg pk sig hd hu hp (hz.mpr hh) (hx x hd) hk hc

/-- 40 instructions, 40 ordinary cycles. -/
def checkTailCode : List (BitVec 32) := [
  0xe9843503#32, 0xea043583#32, 0x00b56533#32, 0xea843583#32, 0xeb043603#32,
  0xeb843683#32, 0xec043703#32, 0xec843783#32, 0x00c5e5b3#32, 0x00b56533#32,
  0x00e6e6b3#32, 0x00f6e6b3#32, 0xed043583#32, 0xed843603#32, 0xee043703#32,
  0xee843783#32, 0x00d56533#32, 0x00c5e5b3#32, 0x00e5e5b3#32, 0x00f5e5b3#32,
  0x00b56533#32, 0xef043583#32, 0xef843603#32, 0xf0043683#32, 0xf0843703#32,
  0xf1043783#32, 0x00c5e5b3#32, 0x00d5e5b3#32, 0x00e5e5b3#32, 0x00f5e5b3#32,
  0xf1843603#32, 0xf2043683#32, 0xf2843703#32, 0xf3043783#32, 0x00b56533#32,
  0x00d66633#32, 0x00e66633#32, 0x00f66633#32, 0x00c56533#32, 0x00153513#32]

shrincs_block checkTailRun := symRun {noAlias := true} checkTailCode 0x1000#64 40

theorem checkTail_at : CodeAt verifyImage 0x1d70#64 checkTailCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 12 instructions, 12 ordinary cycles. -/
def unpackPopCode : List (BitVec 32) := [
  0x16813083#32, 0x16013403#32, 0x15813483#32, 0x15013903#32, 0x14813983#32,
  0x14013a03#32, 0x13813a83#32, 0x13013b03#32, 0x12813b83#32, 0x12013c03#32,
  0x11813c83#32, 0x17010113#32]

shrincs_block unpackPopRun := symRun {noAlias := true} unpackPopCode 0x1000#64 12

theorem unpackPop_at : CodeAt verifyImage 0x1e10#64 unpackPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def limbCell (i : ℕ) : Word := BitVec.ofNat 64 (16319976+8*i)
def cleared (s : MachineState) := ∀ i, i < 20 → s.getMem (limbCell i) = 0#64
def tailState (s : MachineState) := checkTailRun.res.st.toState s 0x1e10

theorem check_tail {s : MachineState} (hp : s.pc = 0x1d70) (hf : s.getReg .x8 = 16320336) :
    Steps verifyImage s 40 40 (tailState s) ∧ ((tailState s).getReg .x10 ≠ 0 ↔ cleared s) := by
  have ho : checkTailRun.res.obligs s := by
    simp only [Result.obligs,checkTailRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf]
    decide
  refine ⟨symRun_reloc checkTailRun rfl checkTail_at s hp ho,?_⟩
  simp only [tailState,SymState.toState_getReg,checkTailRun.res,RegFile.get,E.eval,
    BinOp.eval,hf]

  have one (x : Word) : ((if x.ult 1#64 then (1 : Word) else 0) ≠ 0) ↔ x = 0#64 := by
    simp only [BitVec.ult_iff_toNat_lt,show (1#64).toNat = 1 from rfl,Nat.lt_one_iff,
      show x.toNat = 0 ↔ x = 0#64 from (BitVec.toNat_eq (x:=x) (y:=0#64)).symm]
    split <;> rename_i hx <;> simp [hx]
  rw [one]
  simp only [BitVec.or_eq_zero_iff]
  constructor
  · intro h i hi
    rcases h with ⟨⟨⟨⟨⟨⟨h0,h1⟩,⟨h2,h3⟩⟩,⟨⟨h4,h5⟩,h6⟩⟩,⟨⟨⟨h7,h8⟩,h9⟩,h10⟩⟩,⟨⟨⟨⟨h11,h12⟩,h13⟩,h14⟩,h15⟩⟩,⟨⟨⟨h16,h17⟩,h18⟩,h19⟩⟩
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · exact h13
    · exact h14
    · exact h15
    · exact h16
    · exact h17
    · exact h18
    · exact h19
  · intro h
    repeat' apply And.intro
    · exact h 0 (by decide)
    · exact h 1 (by decide)
    · exact h 2 (by decide)
    · exact h 3 (by decide)
    · exact h 4 (by decide)
    · exact h 5 (by decide)
    · exact h 6 (by decide)
    · exact h 7 (by decide)
    · exact h 8 (by decide)
    · exact h 9 (by decide)
    · exact h 10 (by decide)
    · exact h 11 (by decide)
    · exact h 12 (by decide)
    · exact h 13 (by decide)
    · exact h 14 (by decide)
    · exact h 15 (by decide)
    · exact h 16 (by decide)
    · exact h 17 (by decide)
    · exact h 18 (by decide)
    · exact h 19 (by decide)


structure UnpackFrame (s : MachineState) : Prop where
  sp : s.getReg .x2 = 16319968
  fp : s.getReg .x8 = 16320336
  link : s.getMem 16320328 = 0x10dc
  saved : s.getMem 16320320 = 16320800
  outer : s.getMem 16320792 = 0x1018

theorem unpackRet_at : CodeAt verifyImage 0x1e40#64 [0x00008067#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def popTail (s : MachineState) := unpackPopRun.res.st.toState s 0x1e40

theorem pop_unpacked {s : MachineState} (hp : s.pc = 0x1e10) (hf : UnpackFrame s) :
    ∃ u, Steps verifyImage s 13 13 u ∧ u.pc = 0x10dc ∧ Frame .verify u ∧
      u.getReg .x8 = 16320800 ∧ u.getReg .x10 = s.getReg .x10 ∧
      ∀ a, u.getMem a = s.getMem a := by
  have ho : unpackPopRun.res.obligs s := by
    simp only [Result.obligs,unpackPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf.sp]
    decide
  have hu : Steps verifyImage s 12 12 (popTail s) :=
    symRun_reloc unpackPopRun rfl unpackPop_at s hp ho
  have hv := Steps.of_ret unpackRet_at 0 rfl (popTail s) rfl
  refine ⟨_,hu.trans hv,?_,⟨?_,hf.outer⟩,?_,rfl,fun _ => rfl⟩
  · change (popTail s).getReg .x1 &&& ~~~1#64 = _
    simp only [popTail,SymState.toState_getReg,unpackPopRun.res,RegFile.get,E.eval,hf.sp]
    change s.getMem 16320328 &&& ~~~1#64 = _
    rw [hf.link];rfl
  · change (popTail s).getReg .x2 = _
    simp only [popTail,SymState.toState_getReg,unpackPopRun.res,RegFile.get,E.eval,BinOp.eval,hf.sp]
    rfl
  · change (popTail s).getReg .x8 = _
    simp only [popTail,SymState.toState_getReg,unpackPopRun.res,RegFile.get,E.eval,hf.sp]
    exact hf.saved

theorem residual_return {s : MachineState} (hp : s.pc = 0x1d70) (hf : UnpackFrame s) :
    ∃ u, Steps verifyImage s 53 53 u ∧ u.pc = 0x10dc ∧ Frame .verify u ∧
      u.getReg .x8 = 16320800 ∧ (u.getReg .x10 ≠ 0 ↔ cleared s) ∧
      ∀ a, u.getMem a = s.getMem a := by
  obtain ⟨hu,hz⟩ := check_tail hp hf.fp
  obtain ⟨v,hv,pv,fv,gv,av,mv⟩ := pop_unpacked (s:=tailState s) rfl
    ⟨hf.sp,hf.fp,hf.link,hf.saved,hf.outer⟩
  exact ⟨v,hu.trans hv,pv,fv,gv,by rw [av,hz],mv⟩

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 210000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-! The unpacker uses two descending multiword divisions. The 31-word loop
extracts the mixed radices and the 20-word loop extracts groups of base-135
digits. Both split each word in half before DIVU and REMU. -/

def chunk (n i : ℕ) := n / 2^(64*i)
def limbAt (n i : ℕ) := lo64 (chunk n i)
def vectorAt (s : MachineState) (n k : ℕ) :=
  ∀ i, i < k → s.getMem (limbCell i) = limbAt n i

theorem chunk_next (n i : ℕ) : chunk n (i+1) = chunk n i / 2^64 := by
  rw [chunk,chunk,Nat.mul_succ,pow_add,Nat.div_div_eq_div_mul]

theorem chunk_div (n k i : ℕ) : chunk (n/k) i = chunk n i / k := by
  rw [chunk,chunk,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm]

theorem limb_div (n i : ℕ) (r p : Word) (hp : 0 < p.toNat) (hs : p.toNat ≤ 2^32)
    (hr : r.toNat = chunk n (i+1) % p.toNat) :
    (Digits.part r (limbAt n i) p).1 = limbAt (n/p.toNat) i ∧
      (Digits.part r (limbAt n i) p).2.toNat = chunk n i % p.toNat := by
  have h := Digits.part_spec r (limbAt n i) p hp hs (hr.trans_lt (Nat.mod_lt _ hp))
  rw [hr,chunk_next,limbAt,lo_nat,Nat.mul_comm (_ % p.toNat) (2^64),← Nat.mod_mul,
    Nat.mul_comm (2^64) p.toNat] at h
  unfold limbAt
  rw [BitVec.toNat_eq,lo_nat,chunk_div,
    ← Nat.mod_mul_right_div_self,← Nat.mod_mod_of_dvd (chunk n i) (dvd_mul_right p.toNat (2^64)),
    eq_comm,eq_comm (a := (Digits.part ..).2.toNat),Nat.div_mod_unique hp]
  exact h.symm

def divPtr (i : ℕ) := cell 16319968 i
theorem divPtr_step (i : ℕ) : divPtr (i+1) = limbCell i := by
  rw [divPtr,cell,limbCell,show (16319968 : Word) = BitVec.ofNat 64 16319968 by rfl,
    bv_ofNat_add,show 16319968+8*(i+1) = 16319976+8*i by omega]

theorem limb_nat {i : ℕ} (hi : i < 34) : (limbCell i).toNat = 16319976+8*i := by
  rw [limbCell,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem limb_ne {i j : ℕ} (hi : i < 34) (hj : j < 34) (hne : i ≠ j) :
    limbCell i ≠ limbCell j := by
  rw [ne_eq,BitVec.toNat_eq,limb_nat hi,limb_nat hj];omega

theorem limb_valid {i : ℕ} (hi : i < 34) : accessValid (limbCell i) 8 = true := by
  apply accessValid_of_nat <;> rw [limb_nat hi]
  · unfold MEMORY_BYTES;omega
  · omega

theorem divPtr_ne {i : ℕ} (hi : i ≤ 31) : divPtr i ≠ 16319968 ↔ i ≠ 0 := by
  cases i with
  | zero => simp [show divPtr 0 = 16319968 from rfl]
  | succ i =>
    rw [divPtr_step,ne_eq,BitVec.toNat_eq,limb_nat (by omega),
      show (16319968 : Word).toNat = 16319968 from rfl]
    omega

/-- 16 instructions, 28 ordinary cycles. -/
def divLongCode : List (BitVec 32) := [
  0x000f3f83#32, 0x020a9a93#32, 0x020fd913#32, 0x012ae933#32, 0x034979b3#32,
  0x02099993#32, 0x00afffb3#32, 0x01f9efb3#32, 0x03495933#32, 0x02091913#32,
  0x034fd9b3#32, 0x01396933#32, 0x012f3023#32, 0xff8f0f13#32, 0x034ffab3#32,
  0xfcbf12e3#32]

shrincs_block divLongRun := symRun {noAlias := true} divLongCode 0x1000#64 16

theorem divLong_at : CodeAt verifyImage 0x1bd4#64 divLongCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 16 instructions, 28 ordinary cycles. -/
def divShortCode : List (BitVec 32) := [
  0x000fb903#32, 0x020e9e93#32, 0x02095993#32, 0x013eeeb3#32, 0x03eef9b3#32,
  0x02099993#32, 0x00a97933#32, 0x0129e933#32, 0x03eedeb3#32, 0x020e9e93#32,
  0x03e959b3#32, 0x013eeeb3#32, 0x01dfb023#32, 0xff8f8f93#32, 0x03e97eb3#32,
  0xfcbf92e3#32]

shrincs_block divShortRun := symRun {noAlias := true} divShortCode 0x1000#64 16

theorem divShort_at : CodeAt verifyImage 0x1cbc#64 divShortCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
def perPC (wide : Bool) : Word := if wide then 0x1bd4 else 0x1cbc
def remReg (wide : Bool) : Reg := if wide then .x21 else .x29
def ptrReg (wide : Bool) : Reg := if wide then .x30 else .x31
def radixReg (wide : Bool) : Reg := if wide then .x20 else .x30
def divWrites (wide : Bool) : List Reg :=
  if wide then [.x18,.x19,.x21,.x30,.x31] else [.x18,.x19,.x29,.x31]

structure DivState (wide : Bool) (s : MachineState) (i n : ℕ) (p : Word) : Prop where
  pc : s.pc = if i = 0 then perPC wide + 64#64 else perPC wide
  mask : s.getReg .x10 = 0xffffffff
  base : s.getReg .x11 = 16319968
  divisor : s.getReg (radixReg wide) = p
  cursor : s.getReg (ptrReg wide) = divPtr i
  carry : (s.getReg (remReg wide)).toNat = chunk n i % p.toNat

def divMem (s : MachineState) (i n : ℕ) (p : Word) (a : Word) :=
  if a = limbCell i then limbAt (n/p.toNat) i else s.getMem a


theorem divPtr_sub (i : ℕ) : divPtr (i+1) + 18446744073709551608#64 = divPtr i :=
  cell_prev _ _

theorem div_changes {w : Bool} {s : MachineState} {n i : ℕ} {p : Word} (hi : i < 31)
    (hp : 0 < p.toNat) (hs : p.toNat ≤ 2^32) (h : DivState w s (i+1) n p)
    (hx : s.getMem (limbCell i) = limbAt n i) :
    ∃ u, Steps verifyImage s 16 28 u ∧ DivState w u i n p ∧
      RegsPreserved (divWrites w) s u ∧ ∀ a, u.getMem a = divMem s i n p a := by
  obtain ⟨hq,hr⟩ := limb_div n i _ _ hp hs h.carry
  have hv : accessValid (divPtr (i+1)) 8 = true := by
    rw [divPtr_step];exact limb_valid (by omega)
  have he := divPtr_ne (i:=i) (by omega)
  have hm := h.mask
  have hb := h.base
  have hd := h.divisor
  have hc := h.cursor
  have hh := h.pc.trans (if_neg (Nat.succ_ne_zero _))
  rw [← divPtr_step] at hx
  cases w
  · have ho : divShortRun.res.obligs s := by
      change s.getReg .x31 = _ at hc
      simp only [Result.obligs,divShortRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hc,
        show 0#64 = (0 : Word) from rfl,add_zero,hv]
    have hu := symRun_reloc divShortRun rfl divShort_at s hh ho
    refine ⟨_,hu,⟨?_,hm,hb,hd,?_,?_⟩,SymState.regsPreserved rfl _ _,?_⟩
    · change s.getReg .x31 = _ at hc
      simp only [SymState.toState_pc,divShortRun.res,E.eval,BinOp.eval,CmpOp.eval,hc,hb,
        divPtr_sub,bne_iff_ne,he]
      by_cases h0 : i = 0
      · rw [if_neg (not_not.mpr h0),if_pos h0];rfl
      · rw [if_pos h0,if_neg h0];rfl
    · change s.getReg .x31 + 18446744073709551608#64 = divPtr i
      simp only [ptrReg,↓reduceIte,Bool.false_eq_true] at hc;rw [hc,divPtr_sub]
    · change s.getReg .x31 = _ at hc
      change s.getReg .x30 = p at hd
      change (Digits.part (s.getReg .x29) _ _).2.toNat = _ at hr
      simp only [show remReg false = Reg.x29 from rfl,SymState.toState_getReg,divShortRun.res,RegFile.get,E.eval,
        BinOp.eval,hc,hm,hd,show 0#64 = (0 : Word) from rfl,hx]
      exact hr
    · intro a
      change s.getReg .x31 = _ at hc
      change s.getReg .x30 = p at hd
      simp only [SymState.toState_getMem,divShortRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
        hc,hd,hm,show 0#64 = (0 : Word) from rfl,add_zero,hx,divMem,← divPtr_step]
      rw [← hq]
      rfl
  · have ho : divLongRun.res.obligs s := by
      change s.getReg .x30 = _ at hc
      simp only [Result.obligs,divLongRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hc,
        show 0#64 = (0 : Word) from rfl,add_zero,hv]
    have hu := symRun_reloc divLongRun rfl divLong_at s hh ho
    refine ⟨_,hu,⟨?_,hm,hb,hd,?_,?_⟩,SymState.regsPreserved rfl _ _,?_⟩
    · change s.getReg .x30 = _ at hc
      simp only [SymState.toState_pc,divLongRun.res,E.eval,BinOp.eval,CmpOp.eval,hc,hb,
        divPtr_sub,bne_iff_ne,he]
      by_cases h0 : i = 0
      · rw [if_neg (not_not.mpr h0),if_pos h0];rfl
      · rw [if_pos h0,if_neg h0];rfl
    · change s.getReg .x30 + 18446744073709551608#64 = divPtr i
      simp only [ptrReg,↓reduceIte] at hc;rw [hc,divPtr_sub]
    · change s.getReg .x30 = _ at hc
      change s.getReg .x20 = p at hd
      change (Digits.part (s.getReg .x21) _ _).2.toNat = _ at hr
      simp only [show remReg true = Reg.x21 from rfl,SymState.toState_getReg,divLongRun.res,RegFile.get,E.eval,
        BinOp.eval,hc,hm,hd,show 0#64 = (0 : Word) from rfl,hx]
      exact hr
    · intro a
      change s.getReg .x30 = _ at hc
      change s.getReg .x20 = p at hd
      simp only [SymState.toState_getMem,divLongRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
        hc,hd,hm,show 0#64 = (0 : Word) from rfl,add_zero,hx,divMem,← divPtr_step]
      rw [← hq]
      rfl

def outBuffer (i : ℕ) (a : Word) := a.toNat < 16319976 ∨ 16319976 + 8*i ≤ a.toNat
def beyond (s u : MachineState) (i : ℕ) := ∀ a, outBuffer i a → u.getMem a = s.getMem a

theorem div_iterate {w : Bool} {n : ℕ} {p : Word} (hp : 0 < p.toNat) (hs : p.toNat ≤ 2^32)
    (i : ℕ) (hi : i ≤ 31) {s : MachineState} (h : DivState w s i n p) (hx : vectorAt s n i) :
    ∃ u, Steps verifyImage s (16*i) (28*i) u ∧ DivState w u 0 n p ∧
      RegsPreserved (divWrites w) s u ∧ vectorAt u (n/p.toNat) i ∧ beyond s u i := by
  induction i generalizing s with
  | zero =>
    exact ⟨s,.refl _,h,fun _ _ => rfl,fun _ hj => False.elim (by omega),fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,hv,cv,gv,mv⟩ := div_changes hi hp hs h (hx i (by omega))
    have hm : vectorAt v n i := by
      intro j hj
      rw [mv,divMem,if_neg (limb_ne (by omega) (by omega) (by omega)),hx _ (by omega)]
    obtain ⟨u,hu,cu,gu,xu,mu⟩ := ih (by omega) cv hm
    refine ⟨u,(hv.trans hu).of_eq (by omega) (by omega),cu,
      gv.trans gu (fun _ h => h) (fun _ h => h),?_,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact xu _ lt
      · rw [mu _ (Or.inr (by rw [limb_nat (by omega)])),mv,divMem,if_pos rfl]
    · intro a ha
      unfold outBuffer at ha
      rw [mu a (by unfold outBuffer;omega),mv,divMem,if_neg]
      intro he
      rw [he,limb_nat (by omega)] at ha
      omega

theorem run_division {w : Bool} {n i : ℕ} {p : Word} (hi : 0 < i) (hk : i ≤ 31)
    (hp : 0 < p.toNat) (hs : p.toNat ≤ 2^32) (hn : n < 2^(64*i)) {s : MachineState}
    (pc : s.pc = perPC w) (hm : s.getReg .x10 = 0xffffffff) (hb : s.getReg .x11 = 16319968)
    (hd : s.getReg (radixReg w) = p) (hc : s.getReg (ptrReg w) = divPtr i)
    (hr : s.getReg (remReg w) = 0) (hx : vectorAt s n i) :
    ∃ u, Steps verifyImage s (16*i) (28*i) u ∧ u.pc = perPC w + 64#64 ∧
      (u.getReg (remReg w)).toNat = n % p.toNat ∧ RegsPreserved (divWrites w) s u ∧
      vectorAt u (n/p.toNat) i ∧ beyond s u i := by
  have h : DivState w s i n p :=
    ⟨by rw [if_neg hi.ne',pc],hm,hb,hd,hc,by rw [hr,chunk,Nat.div_eq_of_lt hn,Nat.zero_mod];rfl⟩
  obtain ⟨u,hu,cu,gu,xu,mu⟩ := div_iterate hp hs i hk h hx
  exact ⟨u,hu,cu.pc.trans (if_pos rfl),by simpa [chunk] using cu.carry,gu,xu,mu⟩

theorem zero_chunks {n k : ℕ} (ht : chunk n k = 0) (hw : ∀ i, i < k → limbAt n i = 0#64) :
    n = 0 := by
  induction k with
  | zero => simpa [chunk] using ht
  | succ k ih =>
    have hh := congrArg BitVec.toNat (hw k (by omega))
    rw [limbAt,lo_nat,show (0#64).toNat = 0 from rfl] at hh
    rw [chunk_next] at ht
    have h := Nat.mod_add_div (chunk n k) (2^64)
    rw [hh,ht,Nat.mul_zero,Nat.add_zero] at h
    exact ih h.symm (fun i hi => hw i (by omega))

set_option exponentiation.threshold 24000 in
theorem cleared_iff {s : MachineState} {r : ℕ}
    (hr : r < 2^1280) (hw : vectorAt s r 20) :
    cleared s ↔ r = 0 := by
  constructor
  · intro h
    apply zero_chunks (k:=20) (Nat.div_eq_of_lt hr)
    exact fun i hi => (hw i hi).symm.trans (h i hi)
  · rintro rfl i hi
    rw [hw _ hi,limbAt,chunk,Nat.zero_div];rfl

/-- In order: other root, private cut, four packed salts, four
authentication remainders and the final sibling. -/
def wideBits : ℕ → ℕ
  | 0 => 120 | 1 => 121 | 2 => 0 | 7 => 80 | _ => 104
def wideFactor : ℕ → ℕ
  | 0 => 135 | 1 => 143 | 2 => 13200 | 3 => 156 | 4 => 158 | 5 => 182 | 6 => 158 | _ => 1839
def wideBase (j : ℕ) := 2^(wideBits j) * wideFactor j
def wideProd : ℕ → ℕ
  | 0 => 1
  | j+1 => wideProd j * wideBase j

def wideInput (n i : ℕ) := n / 2^20002 / wideProd i
def headInput (n i : ℕ) := wideInput n 8 / 135^i

set_option exponentiation.threshold 24000 in
theorem unpack_size : layout.size = 2^20002 * wideProd 8 * 135^166 := by
  rw [layout_same_size]
  simp only [header,ftsFields,htFields,four,Radix.prod,Radix.digit,Radix.vec_size]
  decide +kernel

set_option exponentiation.threshold 24000 in
theorem head_bound (sig : Sig) (i : ℕ) : headInput sig.toNat i < 2^1280 := by
  apply lt_of_le_of_lt (Nat.div_le_self _ (135^i))
  unfold wideInput
  rw [Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul (by decide +kernel)]
  exact lt_of_lt_of_le sig.isLt (by decide +kernel)

set_option exponentiation.threshold 24000 in
theorem canonical_iff (n : ℕ) : headInput n 166 = 0 ↔ n < layout.size := by
  rw [headInput,wideInput,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,unpack_size]
  exact Nat.div_eq_zero_iff_lt (by decide +kernel)

theorem cleared_wire {s : MachineState} {sig : Sig}
    (hw : vectorAt s (headInput sig.toNat 166) 20) : cleared s ↔ sig.toNat < layout.size :=
  (cleared_iff (head_bound sig 166) hw).trans (canonical_iff _)

def headSlot (i : ℕ) := if i < 49 then i+2 else i+8
def headAddr (i : ℕ) := FtsVerify.digit (headSlot i)
def headLow (n i : ℕ) := n / 2^(3788+121*i) % 2^121
def headDigit (n i : ℕ) := headInput n i % 135
def headNode (n i : ℕ) := BitVec.ofNat 129 (headLow n i + 2^121 * headDigit n i)

theorem headAddr_nat {i : ℕ} (hi : i < 166) : (headAddr i).toNat = 65552 + 24*headSlot i := by
  unfold headAddr FtsVerify.digit headSlot
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  split <;> omega

theorem headAddr_inc {i : ℕ} (hi : i < 166) (k : Word) (hk : k.toNat < 24) :
    (headAddr i+k).toNat = 65552 + 24*headSlot i + k.toNat := by
  rw [BitVec.toNat_add,headAddr_nat hi,Nat.mod_eq_of_lt]
  unfold headSlot;split <;> omega

theorem head_valid {i : ℕ} (hi : i < 166) (k : Word) (hk : k.toNat < 24)
    (hm : k.toNat % 8 = 0) : accessValid (headAddr i+k) 8 = true := by
  apply accessValid_of_nat <;> rw [headAddr_inc hi k hk]
  · unfold headSlot MEMORY_BYTES;split <;> omega
  · omega

theorem head_ne {i j : ℕ} (hi : i < 166) (hj : j < 166) (hne : i ≠ j)
    {a b : Word} (ha : a.toNat < 24) (hb : b.toNat < 24) : headAddr i+a ≠ headAddr j+b := by
  rw [ne_eq,BitVec.toNat_eq,headAddr_inc hi _ ha,headAddr_inc hj _ hb]
  unfold headSlot;split_ifs <;> omega

def lowPair (s : MachineState) (n i : ℕ) :=
  s.getMem (headAddr i) = lo64 (headLow n i) ∧
    s.getMem (headAddr i+8#64) = hi64 (headLow n i)

def digitDone (s : MachineState) (n i : ℕ) :=
  if i < 134 then NodeAt s (headAddr i) (headNode n i)
  else (s.getMem (headAddr i)).toNat = headDigit n i

def HeadData (s : MachineState) (n j : ℕ) :=
  ∀ i, i < 166 → (i < j → digitDone s n i) ∧ (j ≤ i → i < 134 → lowPair s n i)

theorem head_join {x : ℕ} (hx : x < 2^121) {a : Word} (ha : a.toNat < 135) :
    registers (lo64 x) ((a <<< 57) ||| hi64 x) (a >>> 7) =
      BitVec.ofNat 129 (x + 2^121 * a.toNat) ∧ (a >>> 7).toNat < 2 := by
  have hh : (hi64 x).toNat < 2^57 := by rw [hi_nat];omega
  rw [registers,BitVec.or_comm,concatenate _ _ 57 7 rfl hh,hi_nat,lo_nat,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  constructor
  · congr 1;omega
  · omega

def putHead (s : MachineState) (i : ℕ) (x a : Word) : Word :=
  if i < 134 then
    if a = headAddr i + 16#64 then x >>> 7
    else if a = headAddr i + 8#64 then (x <<< 57) ||| s.getMem (headAddr i + 8#64)
    else s.getMem a
  else if a = headAddr i then x else s.getMem a

theorem put_done {s u : MachineState} {n i : ℕ} {x : Word}
    (hi : i < 166) (hx : x.toNat = headDigit n i) (hd : HeadData s n i)
    (hm : ∀ a, u.getMem a = putHead s i x a) : digitDone u n i := by
  unfold digitDone
  split
  next h =>
    obtain ⟨lo,mid⟩ := (hd i hi).2 le_rfl h
    have hw := head_join (x:=headLow n i) (Nat.mod_lt _ (by decide))
      (a:=x) (hx.trans_lt (Nat.mod_lt _ (by decide)))
    have he (a : Word) : a ≠ a + 16#64 ∧ a ≠ a + 8#64 ∧ a + 8#64 ≠ a + 16#64 := by
      simp only [ne_eq,BitVec.toNat_eq,BitVec.toNat_add,show (8#64).toNat = 8 by rfl,
        show (16#64).toNat = 16 by rfl]
      have := a.isLt;omega
    obtain ⟨e,f,g⟩ := he (headAddr i)
    simp only [NodeAt,hm,putHead,if_pos h,if_neg e,if_neg f,if_neg g,↓reduceIte,lo,mid]
    rw [hx] at hw
    exact hw
  next h => rw [hm,putHead,if_neg h,if_pos rfl,hx]


theorem HeadData.copy {s u : MachineState} {n i j : ℕ} (hi : i < 166)
    (h : HeadData s n j) (hm : ∀ a : Word, a.toNat < 24 →
      u.getMem (headAddr i+a) = s.getMem (headAddr i+a)) :
    (i < j → digitDone u n i) ∧ (j ≤ i → i < 134 → lowPair u n i) := by
  have he : u.getMem (headAddr i) = s.getMem (headAddr i) := by
    simpa using hm 0 (by decide)
  have ha := hm 8#64 (by decide)
  have hb := hm 16#64 (by decide)
  simp only [digitDone,NodeAt,lowPair,he,ha,hb]
  exact h i hi

theorem put_progress {s u : MachineState} {n i : ℕ} {x : Word}
    (hi : i < 166) (hx : x.toNat = headDigit n i) (hd : HeadData s n i)
    (hm : ∀ a, u.getMem a = putHead s i x a) : HeadData u n (i+1) := by
  intro j hj
  by_cases he : j = i
  · subst j;exact ⟨fun _ => put_done hi hx hd hm,fun hf => False.elim (by omega)⟩
  have hv : ∀ a : Word, a.toNat < 24 →
      u.getMem (headAddr j+a) = s.getMem (headAddr j+a) := by
    intro a ha
    have h0 : headAddr j+a ≠ headAddr i := by
      simpa using head_ne hj hi he ha (b:=0) (by decide)
    rw [hm,putHead,if_neg (head_ne hj hi he ha (by decide : (16#64).toNat < 24)),
      if_neg (head_ne hj hi he ha (by decide : (8#64).toNat < 24)),if_neg h0,ite_self]
  obtain ⟨ha,hb⟩ := hd.copy hj hv
  exact ⟨fun h => ha (by omega),fun h => hb (by omega)⟩

def keepHead (a : Word) := a.toNat < 65600 ∨
  66776 ≤ a.toNat ∧ a.toNat < 66920 ∨ 69728 ≤ a.toNat

def sameHead (s u : MachineState) := ∀ a, keepHead a → u.getMem a = s.getMem a

theorem head_keep {i : ℕ} (hi : i < 166) (a : Word) (ha : a.toNat < 24) :
    ¬ keepHead (headAddr i+a) := by
  unfold keepHead
  rw [headAddr_inc hi _ ha]
  unfold headSlot;split <;> omega

theorem put_keeps {s u : MachineState} {i : ℕ} {x : Word} (hi : i < 166)
    (hm : ∀ a, u.getMem a = putHead s i x a) : sameHead s u := by
  intro a ha
  have hn (b : Word) (hb : b.toNat < 24) : a ≠ headAddr i + b :=
    fun h => head_keep hi b hb (h ▸ ha)
  have hz : a ≠ headAddr i := by simpa using hn 0 (by decide)
  rw [hm,putHead,if_neg (hn 16#64 (by decide)),if_neg (hn 8#64 (by decide)),if_neg hz,ite_self]

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 130000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 2 instructions, 5 ordinary cycles. -/
def headRemCode : List (BitVec 32) := [
  0x031ef9b3#32, 0xff22e4e3#32]

shrincs_block headRemRun := symRun {noAlias := true} headRemCode 0x1000#64 2

theorem headRem_at : CodeAt verifyImage 0x1d2c#64 headRemCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def headSelectCode : List (BitVec 32) := [
  0x00200a13#32, 0x00696463#32]

shrincs_block headSelectRun := symRun {noAlias := true} headSelectCode 0x1000#64 2

theorem headSelect_at : CodeAt verifyImage 0x1d34#64 headSelectCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def headEightCode : List (BitVec 32) := [
  0x00800a13#32]

shrincs_block headEightRun := symRun {noAlias := true} headEightCode 0x1000#64 1

theorem headEight_at : CodeAt verifyImage 0x1d3c#64 headEightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 12 instructions, 12 ordinary cycles. -/
def headWriteCode : List (BitVec 32) := [
  0x012a0a33#32, 0x003a1a93#32, 0x005a1a13#32, 0x415a0a33#32, 0x01448a33#32,
  0x008a3a83#32, 0x03999b13#32, 0x016aeab3#32, 0x015a3423#32, 0x0079d993#32,
  0x013a3823#32, 0xfb1ff06f#32]

shrincs_block headWriteRun := symRun {noAlias := true} headWriteCode 0x1000#64 12

theorem headWrite_at : CodeAt verifyImage 0x1d40#64 headWriteCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def headSmallCode : List (BitVec 32) := [
  0x013fb023#32]

shrincs_block headSmallRun := symRun {noAlias := true} headSmallCode 0x1000#64 1

theorem headSmall_at : CodeAt verifyImage 0x1d18#64 headSmallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 7 ordinary cycles. -/
def headNextCode : List (BitVec 32) := [
  0x031edeb3#32, 0x00190913#32, 0x018f8f93#32, 0xf7e908e3#32]

shrincs_block headNextRun := symRun {noAlias := true} headNextCode 0x1000#64 4

theorem headNext_at : CodeAt verifyImage 0x1d1c#64 headNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def headBias (i : ℕ) : Word := if i < 49 then 2 else 8
def scaled (x : Word) := (x <<< 5) - (x <<< 3)
def unshifted (i : ℕ) := FtsVerify.digit (i+8)
def headRegs : List Reg := [.x19,.x20,.x21,.x22]

theorem head_address {i : ℕ} (hi : i < 166) :
    65552#64 + scaled (headBias i + BitVec.ofNat 64 i) = headAddr i := by
  rw [BitVec.toNat_eq,headAddr_nat hi,scaled,BitVec.toNat_add,BitVec.toNat_sub,
    BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
    BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  unfold headBias headSlot
  split
  · rw [show (2 : Word).toNat = 2 by rfl];omega
  · rw [show (8 : Word).toNat = 8 by rfl];omega

theorem store_big {s : MachineState} {i : ℕ} (hi : i < 134) (hp : s.pc = 0x1d40)
    (hs : s.getReg .x9 = 65552#64) (hj : s.getReg .x18 = BitVec.ofNat 64 i)
    (hb : s.getReg .x20 = headBias i) :
    ∃ u, Steps verifyImage s 12 12 u ∧ u.pc = 0x1d1c ∧ RegsPreserved headRegs s u ∧
      ∀ a, u.getMem a = putHead s i (s.getReg .x19) a := by
  have ha := head_address (i:=i) (by omega)
  unfold scaled at ha
  have hu := head_valid (i:=i) (by omega) 8#64 (by decide) (by decide)
  have hv := head_valid (i:=i) (by omega) 16#64 (by decide) (by decide)
  have ho : headWriteRun.res.obligs s := by
    simp only [Result.obligs,headWriteRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      hs,hb,hj,show (5#64).toNat % 64 = 5 by rfl,show (3#64).toNat % 64 = 3 by rfl,ha,hu,hv,and_self]
  have hh := symRun_reloc headWriteRun rfl headWrite_at s hp ho
  refine ⟨_,hh,rfl,SymState.regsPreserved rfl _ _,?_⟩
  intro a
  simp only [SymState.toState_getMem,headWriteRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
    hs,hb,hj,show (5#64).toNat % 64 = 5 by rfl,show (3#64).toNat % 64 = 3 by rfl,ha,
    putHead,if_pos hi]
  rw [BitVec.or_comm (s.getMem (headAddr i + 8#64))];rfl


theorem store_small {s : MachineState} {i : ℕ} (hi : i < 166) (hl : 134 ≤ i)
    (hp : s.pc = 0x1d18) (hs : s.getReg .x31 = unshifted i) :
    ∃ u, Steps verifyImage s 1 1 u ∧ u.pc = 0x1d1c ∧ RegsPreserved headRegs s u ∧
      ∀ a, u.getMem a = putHead s i (s.getReg .x19) a := by
  have hb : s.getReg .x31 = headAddr i := by
    rw [hs,unshifted,headAddr,headSlot,if_neg (by omega)]
  have hv : accessValid (headAddr i) 8 = true := by
    simpa using head_valid hi 0 (by decide) (by decide)
  have ho : headSmallRun.res.obligs s := by
    simp only [Result.obligs,headSmallRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hb,
      show 0#64 = (0 : Word) from rfl,add_zero,hv]
  have hh := symRun_reloc headSmallRun rfl headSmall_at s hp ho
  refine ⟨_,hh,rfl,SymState.regsPreserved rfl _ _,?_⟩
  intro a
  simp only [SymState.toState_getMem,headSmallRun.res,memEval,Addr.eval,E.eval,hb,
    show 0#64 = (0 : Word) from rfl,add_zero,putHead,if_neg (not_lt.mpr hl)]

theorem select_bias {s : MachineState} {i : ℕ} (hi : i < 134)
    (hp : s.pc = 0x1d34) (hj : s.getReg .x18 = BitVec.ofNat 64 i) (hb : s.getReg .x6 = 49) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 3 ∧ u.pc = 0x1d40 ∧ u.getReg .x20 = headBias i ∧
      RegsPreserved [.x20] s u ∧ u.mem = s.mem := by
  have hv := symRun_reloc headSelectRun rfl headSelect_at s hp (by trivial)
  have he : ((s.getReg .x18).ult (s.getReg .x6) = true) ↔ i < 49 := by
    rw [hj,hb,BitVec.ult_iff_toNat_lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  by_cases h : i < 49
  · refine ⟨_,2,hv,by decide,?_,by rw [headBias,if_pos h];rfl,SymState.regsPreserved rfl _ _,rfl⟩
    simp only [SymState.toState_pc,headSelectRun.res,E.eval,CmpOp.eval,he,if_pos h]
    rfl
  · let t := headSelectRun.res.st.toState s 0x1d3c
    have ht : Steps verifyImage s 2 2 t := by
      simp only [headSelectRun.res,E.eval,CmpOp.eval,he,if_neg h] at hv
      exact hv
    have hu := symRun_reloc headEightRun rfl headEight_at t rfl (by trivial)
    have hg : RegsPreserved [.x20] s t := SymState.regsPreserved rfl _ _
    exact ⟨_,3,ht.trans hu,by decide,rfl,by rw [headBias,if_neg h];rfl,
      hg.trans (SymState.regsPreserved (clob:=[.x20]) rfl _ _) (fun _ g => g) (fun _ g => g),rfl⟩


theorem write_digit {s : MachineState} {i : ℕ} (hi : i < 166)
    (hp : s.pc = if i < 134 then 0x1d34 else 0x1d18)
    (hs : s.getReg .x9 = 65552#64) (hj : s.getReg .x18 = BitVec.ofNat 64 i)
    (hb : s.getReg .x6 = 49) (ha : s.getReg .x31 = unshifted i) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 15 ∧ u.pc = 0x1d1c ∧ RegsPreserved headRegs s u ∧
      ∀ a, u.getMem a = putHead s i (s.getReg .x19) a := by
  by_cases h : i < 134
  · obtain ⟨v,k,hv,hk,pv,bv,gv,mv⟩ := select_bias h (hp.trans (if_pos h)) hj hb
    obtain ⟨u,hu,pu,gu,mu⟩ := store_big h pv ((gv _ (by decide)).trans hs)
      ((gv _ (by decide)).trans hj) bv
    refine ⟨u,_,hv.trans hu,by omega,pu,gv.trans gu (by simp [headRegs]) (fun _ g => g),?_⟩
    intro a
    rw [mu,gv .x19 (by decide)];simp only [putHead,MachineState.getMem,mv]
  · obtain ⟨u,hu,pu,gu,mu⟩ := store_small hi (not_lt.mp h) (hp.trans (if_neg h)) ha
    exact ⟨u,1,hu,by decide,pu,gu,mu⟩

def groupRest (n i e : ℕ) := headInput n i % 135^(e-i)

theorem group_step (n i e : ℕ) (hi : i < e) :
    groupRest n i e % 135 = headDigit n i ∧ groupRest n i e / 135 = groupRest n (i+1) e := by
  have hx : e-i = e-(i+1)+1 := by omega
  unfold groupRest headDigit headInput
  rw [hx,pow_succ',Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul,pow_succ]
  exact ⟨rfl,rfl⟩

structure HeadFixed (s : MachineState) : Prop where
  first : s.getReg .x9 = 65552#64
  threshold : s.getReg .x5 = 133
  split : s.getReg .x6 = 49
  base : s.getReg .x17 = 135

structure HeadRun (s : MachineState) (n i e : ℕ) : Prop extends HeadFixed s where
  pc : s.pc = if i = e then 0x1c98 else 0x1d2c
  index : s.getReg .x18 = BitVec.ofNat 64 i
  rest : (s.getReg .x29).toNat = groupRest n i e
  stop : s.getReg .x30 = BitVec.ofNat 64 e
  ptr : s.getReg .x31 = unshifted i

theorem head_rem {s : MachineState} {n i e : ℕ} (hi : i < e) (he : e ≤ 166)
    (h : HeadRun s n i e) :
    ∃ u, Steps verifyImage s 2 5 u ∧ u.pc = (if i < 134 then 0x1d34 else 0x1d18) ∧
      (u.getReg .x19).toNat = headDigit n i ∧ RegsPreserved [.x19] s u ∧ u.mem = s.mem := by
  have hh := symRun_reloc headRemRun rfl headRem_at s (h.pc.trans (if_neg hi.ne)) (by trivial)
  refine ⟨_,hh,?_,?_,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [SymState.toState_pc,headRemRun.res,E.eval,CmpOp.eval,h.threshold,h.index,
      BitVec.ult_iff_toNat_lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
      show (133 : Word).toNat = 133 from rfl]
    split_ifs <;> first | rfl | omega
  · change (rv64_remu (s.getReg .x29) (s.getReg .x17)).toNat = _
    rw [h.base,rv64_remu_toNat _ _ (by decide),h.rest]
    exact (group_step n i e hi).1


def innerWrites : List Reg := [.x18,.x19,.x20,.x21,.x22,.x29,.x31]

theorem advance_digit {s v : MachineState} {n i e : ℕ} (hi : i < e) (he : e ≤ 166)
    (h : HeadRun s n i e) (g : RegsPreserved headRegs s v) (hp : v.pc = 0x1d1c) :
    ∃ u, Steps verifyImage v 4 7 u ∧ HeadRun u n (i+1) e ∧ RegsPreserved innerWrites v u ∧
      u.mem = v.mem := by
  have hh := symRun_reloc headNextRun rfl headNext_at v hp (by trivial)
  have hj := (g .x18 (by decide)).trans h.index
  have hs := (g .x30 (by decide)).trans h.stop
  have hk : v.getReg .x18 + 1#64 = BitVec.ofNat 64 (i+1) := by rw [hj];exact bv_ofNat_add ..
  have heq : v.getReg .x18 + 1#64 = v.getReg .x30 ↔ i+1=e := by
    rw [hk,hs,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have ha := (g .x31 (by decide)).trans h.ptr
  refine ⟨_,hh,⟨⟨(g _ (by decide)).trans h.first,(g _ (by decide)).trans h.threshold,
    (g _ (by decide)).trans h.split,(g _ (by decide)).trans h.base⟩,?_,hk,?_,hs,?_⟩,
    SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [SymState.toState_pc,headNextRun.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,heq]
    split <;> rfl
  · change (rv64_divu (v.getReg .x29) (v.getReg .x17)).toNat = _
    rw [g _ (by decide),g .x17 (by decide),h.base,rv64_divu_toNat _ _ (by decide),h.rest]
    exact (group_step n i e hi).2
  · change v.getReg .x31 + 24#64 = _
    rw [ha,unshifted,unshifted,FtsVerify.digit,FtsVerify.digit,
      show 24#64 = BitVec.ofNat 64 24 by rfl,bv_ofNat_add]
    congr 1

theorem digit_step {s : MachineState} {n i e : ℕ} (hi : i < e) (he : e ≤ 166)
    (h : HeadRun s n i e) (hd : HeadData s n i) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 21 ∧ c ≤ 27 ∧ HeadRun u n (i+1) e ∧
      RegsPreserved innerWrites s u ∧ HeadData u n (i+1) ∧ sameHead s u := by
  have hu : i < 166 := by omega
  obtain ⟨v,hv,pv,rv,gv,mv⟩ := head_rem hi he h
  obtain ⟨t,k,ht,hk,pt,gt,mt⟩ := write_digit hu pv ((gv _ (by decide)).trans h.first)
    ((gv _ (by decide)).trans h.index) ((gv _ (by decide)).trans h.split)
    ((gv _ (by decide)).trans h.ptr)
  have gm : RegsPreserved headRegs s t := gv.trans gt (by simp [headRegs]) (fun _ h => h)
  obtain ⟨u,hstep,cu,gu,mu⟩ := advance_digit hi he h gm pt
  have hm (a : Word) : u.getMem a = putHead s i (v.getReg .x19) a := by
    rw [show u.getMem a = t.getMem a from congrFun mu a,mt]
    simp only [putHead,MachineState.getMem,mv]
  refine ⟨u,_,_,(hv.trans ht).trans hstep,by omega,by omega,cu,?_,
    put_progress hu rv hd hm,put_keeps hu hm⟩
  exact gm.trans gu (by simp [headRegs,innerWrites]) (fun _ h => h)


theorem write_group {s : MachineState} {n i e : ℕ} (h : HeadRun s n i e)
    (hd : HeadData s n i) (hi : i ≤ e) (he : e ≤ 166) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 21*(e-i) ∧ c ≤ 27*(e-i) ∧
      u.pc = 0x1c98 ∧ RegsPreserved innerWrites s u ∧ HeadData u n e ∧ sameHead s u := by
  induction hi using Nat.decreasingInduction generalizing s with
  | self =>
    exact ⟨s,0,0,.refl _,Nat.zero_le _,Nat.zero_le _,h.pc.trans (if_pos rfl),
      fun _ _ => rfl,hd,fun _ _ => rfl⟩
  | of_succ i hi ih =>
    obtain ⟨v,a,b,hv,ha,hb,cv,gv,dv,mv⟩ := digit_step hi he h hd
    obtain ⟨u,k,c,hu,hk,hc,pu,gu,du,mu⟩ := ih cv dv
    exact ⟨_,_,_,hv.trans hu,by omega,by omega,pu,gv.trans gu (fun _ g => g) (fun _ g => g),
      du,fun a ha => (mu a ha).trans (mv a ha)⟩

/-- 13 instructions, 13 ordinary cycles. -/
def grpInitCode : List (BitVec 32) := [
  0x00000e93#32, 0xf3040613#32, 0x0c048693#32, 0x13cc3737#32, 0x7617071b#32,
  0x000047b7#32, 0x7317879b#32, 0x0a400813#32, 0x08700893#32, 0x08500293#32,
  0x03100313#32, 0x0a200393#32, 0x0100006f#32]

shrincs_block grpInitRun := symRun {noAlias := true} grpInitCode 0x1000#64 13

theorem grpInit_at : CodeAt verifyImage 0x1c64#64 grpInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def grpBeginCode : List (BitVec 32) := [
  0x000e8e13#32, 0x00078f13#32, 0x010e8463#32]

shrincs_block grpBeginRun := symRun {noAlias := true} grpBeginCode 0x1000#64 3

theorem grpBegin_at : CodeAt verifyImage 0x1ca4#64 grpBeginCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def grpFullCode : List (BitVec 32) := [
  0x00070f13#32]

shrincs_block grpFullRun := symRun {noAlias := true} grpFullCode 0x1000#64 1

theorem grpFull_at : CodeAt verifyImage 0x1cb0#64 grpFullCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def grpCursorCode : List (BitVec 32) := [
  0x00000e93#32, 0x00060f93#32]

shrincs_block grpCursorRun := symRun {noAlias := true} grpCursorCode 0x1000#64 2

theorem grpCursor_at : CodeAt verifyImage 0x1cb4#64 grpCursorCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def grpCountCode : List (BitVec 32) := [
  0x00200f13#32, 0x010e0463#32]

shrincs_block grpCountRun := symRun {noAlias := true} grpCountCode 0x1000#64 2

theorem grpCount_at : CodeAt verifyImage 0x1cfc#64 grpCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def grpFourCode : List (BitVec 32) := [
  0x00400f13#32]

shrincs_block grpFourRun := symRun {noAlias := true} grpFourCode 0x1000#64 1

theorem grpFour_at : CodeAt verifyImage 0x1d04#64 grpFourCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def grpStartCode : List (BitVec 32) := [
  0x01cf0f33#32, 0x00068f93#32, 0x000e0913#32, 0x0180006f#32]

shrincs_block grpStartRun := symRun {noAlias := true} grpStartCode 0x1000#64 4

theorem grpStart_at : CodeAt verifyImage 0x1d08#64 grpStartCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def grpEndCode : List (BitVec 32) := [
  0x004e0e93#32, 0x06068693#32, 0x0c7e7863#32]

shrincs_block grpEndRun := symRun {noAlias := true} grpEndCode 0x1000#64 3

theorem grpEnd_at : CodeAt verifyImage 0x1c98#64 grpEndCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def groupSize (j : ℕ) := if 4*j = 164 then 2 else 4
def groupPos (j : ℕ) := min (4*j) 166
def groupDiv (j : ℕ) := BitVec.ofNat 64 (135^groupSize j)

theorem group_bounds {j : ℕ} (hj : j < 42) :
    groupPos j = 4*j ∧ groupPos (j+1) = 4*j + groupSize j ∧
    0 < groupSize j ∧ groupSize j ≤ 4 ∧ groupPos (j+1) ≤ 166 := by
  unfold groupPos groupSize
  split <;> omega

theorem div_bounds (j : ℕ) :
    (groupDiv j).toNat = 135^groupSize j ∧ 0 < (groupDiv j).toNat ∧ (groupDiv j).toNat ≤ 2^32 := by
  unfold groupDiv groupSize
  split <;> decide

def groupTemps : List Reg := [.x18,.x19,.x20,.x21,.x22,.x29,.x30,.x31]
structure GroupFixed (s : MachineState) : Prop extends HeadFixed s where
  mask : s.getReg .x10 = 0xffffffff
  bottom : s.getReg .x11 = 16319968
  high : s.getReg .x12 = divPtr 20
  many : s.getReg .x14 = 332150625
  few : s.getReg .x15 = 18225
  last : s.getReg .x16 = 164
  stop : s.getReg .x7 = 162

structure GroupIndex (s : MachineState) (j : ℕ) : Prop extends GroupFixed s where
  index : s.getReg .x28 = BitVec.ofNat 64 (4*j)
  dst : s.getReg .x13 = unshifted (4*j)

structure GroupIn (s : MachineState) (j : ℕ) : Prop extends GroupFixed s where
  pc : s.pc = if j = 42 then 0x1d70 else 0x1ca4
  index : s.getReg .x29 = BitVec.ofNat 64 (4*j)
  dst : s.getReg .x13 = unshifted (4*j)

theorem GroupIndex.keep {s u : MachineState} {j : ℕ} (h : GroupIndex s j)
    (g : RegsPreserved groupTemps s u) : GroupIndex u j :=
  ⟨⟨⟨(g _ (by decide)).trans h.first,(g _ (by decide)).trans h.threshold,
    (g _ (by decide)).trans h.split,(g _ (by decide)).trans h.base⟩,
    (g _ (by decide)).trans h.mask,(g _ (by decide)).trans h.bottom,(g _ (by decide)).trans h.high,
    (g _ (by decide)).trans h.many,(g _ (by decide)).trans h.few,(g _ (by decide)).trans h.last,
    (g _ (by decide)).trans h.stop⟩,(g _ (by decide)).trans h.index,(g _ (by decide)).trans h.dst⟩

theorem group_select {s : MachineState} {j : ℕ} (hj : j < 42) (h : GroupIn s j) :
    ∃ v k, Steps verifyImage s k k v ∧ k ≤ 4 ∧ GroupIndex v j ∧ v.pc = 0x1cb4 ∧
      v.getReg .x30 = groupDiv j ∧ v.mem = s.mem ∧ v.getReg .x2 = s.getReg .x2 ∧
      v.getReg .x8 = s.getReg .x8 := by
  have hv := symRun_reloc grpBeginRun rfl grpBegin_at s (h.pc.trans (if_neg hj.ne)) (by trivial)
  have he : s.getReg .x29 = s.getReg .x16 ↔ 4*j=164 := by
    rw [h.index,h.last,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  by_cases hl : 4*j=164
  · refine ⟨_,3,hv,by decide,⟨⟨⟨h.first,h.threshold,h.split,h.base⟩,
      h.mask,h.bottom,h.high,h.many,h.few,h.last,h.stop⟩,h.index,h.dst⟩,?_,?_,rfl,rfl,rfl⟩
    · simp only [SymState.toState_pc,grpBeginRun.res,E.eval,CmpOp.eval,beq_iff_eq,he,if_pos hl]
      rfl
    · rw [groupDiv,groupSize,if_pos hl];exact h.few
  · let t := grpBeginRun.res.st.toState s 0x1cb0
    have ht : Steps verifyImage s 3 3 t := by
      simp only [grpBeginRun.res,E.eval,CmpOp.eval,beq_iff_eq,he,if_neg hl] at hv
      exact hv
    have hu := symRun_reloc grpFullRun rfl grpFull_at t rfl (by trivial)
    refine ⟨_,4,ht.trans hu,by decide,⟨⟨⟨h.first,h.threshold,h.split,h.base⟩,
      h.mask,h.bottom,h.high,h.many,h.few,h.last,h.stop⟩,h.index,h.dst⟩,rfl,?_,rfl,rfl,rfl⟩
    rw [groupDiv,groupSize,if_neg hl];exact h.many

set_option exponentiation.threshold 24000 in
theorem group_divide {s : MachineState} {j : ℕ} {sig : Sig} (hj : j < 42)
    (h : GroupIndex s j) (hp : s.pc = 0x1cb4) (hd : s.getReg .x30 = groupDiv j)
    (hx : vectorAt s (headInput sig.toNat (4*j)) 20) :
    ∃ u, Steps verifyImage s 322 562 u ∧ u.pc = 0x1cfc ∧ GroupIndex u j ∧
      (u.getReg .x29).toNat = groupRest sig.toNat (4*j) (groupPos (j+1)) ∧
      vectorAt u (headInput sig.toNat (groupPos (j+1))) 20 ∧ beyond s u 20 ∧
      u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x8 = s.getReg .x8 := by
  let t := grpCursorRun.res.st.toState s 0x1cbc
  have ht : Steps verifyImage s 2 2 t :=
    symRun_reloc grpCursorRun rfl grpCursor_at s hp (by trivial)
  obtain ⟨hn,ha,hb⟩ := div_bounds j
  obtain ⟨u,hu,pu,ru,gu,xu,mu⟩ := run_division (w:=false) (s:=t) (i:=20)
    (by decide) (by decide) ha hb (head_bound sig (4*j)) rfl h.mask h.bottom hd h.high rfl hx
  have gs : RegsPreserved groupTemps s u :=
    (show RegsPreserved groupTemps s t from SymState.regsPreserved rfl _ _).trans gu
      (fun _ g => g) (by simp [divWrites,groupTemps])
  refine ⟨u,ht.trans hu,pu,h.keep gs,?_,?_,mu,gs _ (by decide),gs _ (by decide)⟩
  · change (u.getReg .x29).toNat = _ at ru
    rw [ru,groupRest,(group_bounds hj).2.1,Nat.add_sub_cancel_left,hn]
  · rw [(group_bounds hj).2.1,headInput,pow_add,← Nat.div_div_eq_div_mul,← hn]
    exact xu


theorem group_count {s : MachineState} {j : ℕ} (hj : j < 42) (h : GroupIndex s j)
    (hp : s.pc = 0x1cfc) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 3 ∧ u.pc = 0x1d08 ∧
      u.getReg .x30 = BitVec.ofNat 64 (groupSize j) ∧ RegsPreserved [.x30] s u ∧
      u.mem = s.mem := by
  have hv := symRun_reloc grpCountRun rfl grpCount_at s hp (by trivial)
  have he : s.getReg .x28 = s.getReg .x16 ↔ 4*j=164 := by
    rw [h.index,h.last,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  by_cases hl : 4*j=164
  · refine ⟨_,2,hv,by decide,?_,by rw [groupSize,if_pos hl];rfl,
      SymState.regsPreserved rfl _ _,rfl⟩
    simp only [SymState.toState_pc,grpCountRun.res,E.eval,CmpOp.eval,beq_iff_eq,he,if_pos hl]
    rfl
  · let t := grpCountRun.res.st.toState s 0x1d04
    have ht : Steps verifyImage s 2 2 t := by
      simp only [grpCountRun.res,E.eval,CmpOp.eval,beq_iff_eq,he,if_neg hl] at hv
      exact hv
    have hu := symRun_reloc grpFourRun rfl grpFour_at t rfl (by trivial)
    have hg : RegsPreserved [.x30] s t := SymState.regsPreserved rfl _ _
    exact ⟨_,3,ht.trans hu,by decide,rfl,by rw [groupSize,if_neg hl];rfl,
      hg.trans (SymState.regsPreserved (clob:=[.x30]) rfl _ _) (fun _ g => g) (fun _ g => g),rfl⟩

theorem group_start {s : MachineState} {j n : ℕ} (hj : j < 42) (h : GroupIndex s j)
    (hp : s.pc = 0x1d08) (hk : s.getReg .x30 = BitVec.ofNat 64 (groupSize j))
    (hr : (s.getReg .x29).toNat = groupRest n (4*j) (groupPos (j+1))) :
    ∃ u, Steps verifyImage s 4 4 u ∧ HeadRun u n (4*j) (groupPos (j+1)) ∧
      RegsPreserved groupTemps s u ∧ u.mem = s.mem := by
  have ht := symRun_reloc grpStartRun rfl grpStart_at s hp (by trivial)
  obtain ⟨_,he,hpos,_⟩ := group_bounds hj
  refine ⟨_,ht,⟨⟨h.first,h.threshold,h.split,h.base⟩,?_,h.index,hr,?_,h.dst⟩,
    SymState.regsPreserved rfl _ _,rfl⟩
  · rw [if_neg (by omega)];rfl
  · change s.getReg .x30 + s.getReg .x28 = _
    rw [hk,h.index,bv_ofNat_add,he,Nat.add_comm]

theorem group_end {s : MachineState} {j : ℕ} (hj : j < 42) (h : GroupIndex s j)
    (hp : s.pc = 0x1c98) :
    ∃ u, Steps verifyImage s 3 3 u ∧ GroupIn u (j+1) ∧ u.mem = s.mem ∧
      u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x8 = s.getReg .x8 := by
  have ht := symRun_reloc grpEndRun rfl grpEnd_at s hp (by trivial)
  refine ⟨_,ht,⟨⟨⟨h.first,h.threshold,h.split,h.base⟩,h.mask,h.bottom,h.high,
    h.many,h.few,h.last,h.stop⟩,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · simp only [SymState.toState_pc,grpEndRun.res,E.eval,CmpOp.eval,h.stop,h.index]
    interval_cases j <;> decide
  · change s.getReg .x28 + 4#64 = _
    rw [h.index,show 4#64 = BitVec.ofNat 64 4 by rfl,bv_ofNat_add,Nat.mul_succ]
  · change s.getReg .x13 + 96#64 = _
    rw [h.dst,unshifted,unshifted,FtsVerify.digit,FtsVerify.digit,
      show 96#64 = BitVec.ofNat 64 96 by rfl,bv_ofNat_add]
    congr 1

structure HeadPreserved (s u : MachineState) : Prop where
  sp : u.getReg .x2 = s.getReg .x2
  fp : u.getReg .x8 = s.getReg .x8
  mem : ∀ a, keepHead a → outBuffer 20 a → u.getMem a = s.getMem a

theorem HeadPreserved.trans {s v u : MachineState} (h : HeadPreserved s v) (g : HeadPreserved v u) :
    HeadPreserved s u :=
  ⟨g.sp.trans h.sp,g.fp.trans h.fp,fun a ha he => (g.mem a ha he).trans (h.mem a ha he)⟩

theorem HeadPreserved.frame {s u : MachineState} (h : HeadPreserved s u)
    (hf : UnpackFrame s) : UnpackFrame u := by
  refine ⟨h.sp.trans hf.sp,h.fp.trans hf.fp,?_,?_,?_⟩
  · rw [h.mem _ (by unfold keepHead;decide) (by unfold outBuffer;decide),hf.link]
  · rw [h.mem _ (by unfold keepHead;decide) (by unfold outBuffer;decide),hf.saved]
  · rw [h.mem _ (by unfold keepHead;decide) (by unfold outBuffer;decide),hf.outer]

structure GroupState (s : MachineState) (sig : Sig) (j : ℕ) : Prop extends GroupIn s j where
  digits : HeadData s sig.toNat (groupPos j)
  value : vectorAt s (headInput sig.toNat (groupPos j)) 20

theorem HeadData.after_div {s u : MachineState} {n i : ℕ} (h : HeadData s n i)
    (hm : beyond s u 20) : HeadData u n i := by
  intro j hj
  apply h.copy hj
  intro a ha
  apply hm
  left
  rw [headAddr_inc hj a ha]
  unfold headSlot
  split <;> omega

theorem vectorAt.after_write {s u : MachineState} {n : ℕ} (h : vectorAt s n 20)
    (hm : sameHead s u) : vectorAt u n 20 := by
  intro j hj
  rw [hm _ (by unfold keepHead;rw [limb_nat (by omega)];omega),h _ hj]

theorem group_step_run {s : MachineState} {sig : Sig} {j : ℕ}
    (hj : j < 42) (h : GroupState s sig j) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 420 ∧ c ≤ 684 ∧
      GroupState u sig (j+1) ∧ HeadPreserved s u := by
  obtain ⟨hpos,hend,hsize,hmax,hfinal⟩ := group_bounds hj
  obtain ⟨v,a,hv,ha,cv,pv,dv,mv,sv,fv⟩ := group_select hj h.toGroupIn
  have hx : vectorAt v (headInput sig.toNat (4*j)) 20 := by
    rw [← hpos]
    intro i hi;exact (congrFun mv _).trans (h.value _ hi)
  obtain ⟨t,ht,pt,ct,rt,xt,mt,st,ft⟩ := group_divide hj cv pv dv hx
  obtain ⟨w,b,hw,hb,pw,bw,gw,mw⟩ := group_count hj ct pt
  have cw := ct.keep (gw.mono (by simp [groupTemps]))
  obtain ⟨y,hy,cy,gy,my⟩ := group_start hj cw pw bw
    (by rw [gw _ (by decide),rt])
  have hm : beyond s y 20 := by
    intro i hi
    exact (congrFun my _).trans ((congrFun mw _).trans ((mt i hi).trans (congrFun mv _)))
  have hd := h.digits.after_div hm
  rw [hpos] at hd
  obtain ⟨z,k,c,hz,hk,hc,pz,gz,dz,mz⟩ := write_group cy hd (by omega) hfinal
  have cz := (cw.keep gy).keep (gz.mono (by simp [groupTemps,innerWrites]))
  obtain ⟨u,hu,cu,mu,su,fu⟩ := group_end hj cz pz
  have hzu : sameHead y u := fun i hi => (congrFun mu i).trans (mz i hi)
  have htu : sameHead t u := fun i hi =>
    (hzu i hi).trans ((congrFun my _).trans (congrFun mw _))
  refine ⟨u,_,_,(((((hv.trans ht).trans hw).trans hy).trans hz).trans hu),by omega,by omega,
    ⟨cu,dz.after_div (fun i _ => congrFun mu i),xt.after_write htu⟩,⟨?_,?_,?_⟩⟩
  · rw [su,gz _ (by decide),gy _ (by decide),gw _ (by decide),st,sv]
  · rw [fu,gz _ (by decide),gy _ (by decide),gw _ (by decide),ft,fv]
  · exact fun a e f => (hzu a e).trans (hm a f)


theorem group_loop {s : MachineState} {sig : Sig} (h : GroupState s sig 0)
    (j : ℕ) (hj : j ≤ 42) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 420*j ∧ c ≤ 684*j ∧
      GroupState u sig j ∧ HeadPreserved s u := by
  induction j with
  | zero => exact ⟨s,0,0,.refl _,le_rfl,le_rfl,h,⟨rfl,rfl,fun _ _ _ => rfl⟩⟩
  | succ j ih =>
    obtain ⟨v,a,b,hv,ha,hb,cv,pv⟩ := ih (by omega)
    obtain ⟨u,k,c,hu,hk,hc,cu,pu⟩ := group_step_run hj cv
    exact ⟨_,_,_,hv.trans hu,by omega,by omega,cu,pv.trans pu⟩

structure BeforeHeads (s : MachineState) (sig : Sig) : Prop where
  pc : s.pc = 0x1c64
  frame : UnpackFrame s
  first : s.getReg .x9 = 65552#64
  mask : s.getReg .x10 = 0xffffffff
  base : s.getReg .x11 = 16319968
  words : vectorAt s (headInput sig.toNat 0) 20
  low : ∀ i, i < 134 → lowPair s sig.toNat i

theorem begin_groups {s : MachineState} {sig : Sig} (h : BeforeHeads s sig) :
    ∃ u, Steps verifyImage s 13 13 u ∧ GroupState u sig 0 ∧ HeadPreserved s u := by
  have hv := symRun_reloc grpInitRun rfl grpInit_at s h.pc (by trivial)
  have hd : HeadData s sig.toNat 0 :=
    fun i _ => ⟨fun hi => False.elim (by omega),fun _ => h.low i⟩
  refine ⟨_,hv,⟨⟨⟨⟨h.first,rfl,rfl,rfl⟩,h.mask,h.base,?_,rfl,rfl,rfl,rfl⟩,rfl,rfl,?_⟩,
    hd.after_div (fun _ _ => rfl),h.words⟩,⟨rfl,rfl,fun _ _ _ => rfl⟩⟩
  · change s.getReg .x8 + 18446744073709551408#64 = _
    rw [h.frame.fp];rfl
  · change s.getReg .x9 + 192#64 = _
    rw [h.first];rfl

/-- Forty-one four-digit divisions and the final two-digit division, then
the full residual check and return to the verifier. -/
theorem unpack_heads {s : MachineState} {sig : Sig} (h : BeforeHeads s sig) :
    ∃ u k c, Steps verifyImage s k c u ∧ k ≤ 17706 ∧ c ≤ 28794 ∧ u.pc = 0x10dc ∧
      Frame .verify u ∧ u.getReg .x8 = 16320800 ∧ (u.getReg .x10 ≠ 0 ↔ sig.toNat < layout.size) ∧
      HeadData u sig.toNat 166 ∧ ∀ a, keepHead a → outBuffer 20 a → u.getMem a = s.getMem a := by
  obtain ⟨v,hv,cv,pv⟩ := begin_groups h
  obtain ⟨t,k,c,ht,hk,hc,ct,pt⟩ := group_loop cv 42 le_rfl
  have hp := pv.trans pt
  obtain ⟨u,hu,pu,fu,gu,zu,mu⟩ := residual_return (ct.pc.trans (if_pos rfl)) (hp.frame h.frame)
  have he : cleared t ↔ sig.toNat < layout.size := cleared_wire (sig:=sig) ct.value
  have hd : HeadData u sig.toNat 166 := ct.digits.after_div (fun a _ => mu a)
  exact ⟨u,_,_,(hv.trans ht).trans hu,by omega,by omega,pu,fu,gu,zu.trans he,hd,
    fun a e f => (mu a).trans (hp.mem a e f)⟩

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native
