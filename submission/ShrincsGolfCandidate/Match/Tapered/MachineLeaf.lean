import ShrincsGolfCandidate.Match.Tapered.MachineKey

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

open S2769 (P_F polyAt)
namespace Field

/-! The leaf routine evaluates a polynomial modulo P_F. The multiply-add
splits each operand into 64, 57 and 8 bits, then uses the same reduction
as the descending coefficient division. -/

def macLo (a w d : Word) := a*w+d
def macHi (a w d : Word) := rv64_mulhu a w + borrow (macLo a w d) (a*w)

theorem mac_pair (a w d : Word) :
    macLo a w d = lo64 (a.toNat*w.toNat + d.toNat) ∧
    macHi a w d = hi64 (a.toNat*w.toNat + d.toNat) := by
  have hl : a*w = lo64 (a.toNat*w.toNat) := by rw [BitVec.toNat_eq,lo_nat,BitVec.toNat_mul]
  have hh : rv64_mulhu a w = hi64 (a.toNat*w.toNat) := by
    rw [BitVec.toNat_eq,hi_nat,← mulhu_toNat,Nat.mod_eq_of_lt (BitVec.isLt _)]
  rw [macHi,macLo,hl,hh,add_carry,add_low]
  exact ⟨rfl,rfl⟩

def macNext (a w d u : Word) := macHi a w d + borrow (macLo a w d + u) (macLo a w d)

theorem mac_pair_next (a w d u : Word) :
    macLo a w d + u = lo64 (a.toNat*w.toNat + d.toNat + u.toNat) ∧
    macNext a w d u = hi64 (a.toNat*w.toNat + d.toNat + u.toNat) := by
  obtain ⟨hl,hh⟩ := mac_pair a w d
  rw [macNext,hl,hh,add_carry,add_low]
  exact ⟨rfl,rfl⟩

def shortMid (b : Word) := b &&& mask57
def upperBits (b c : Word) := (c <<< 7) ||| (b >>> 57)

theorem short_value (b : Word) : (shortMid b).toNat = b.toNat % 2^57 := by
  rw [shortMid,BitVec.toNat_and,mask57,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide),
    Nat.and_two_pow_sub_one_eq_mod]

theorem bits_value {b c : Word} (hc : c.toNat < 2^57) :
    (upperBits b c).toNat = b.toNat/2^57 + c.toNat*2^7 := by
  have hx := b.isLt
  rw [upperBits,BitVec.or_comm,concatenate _ _ 7 57 rfl (by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];omega),
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hc]

theorem digits_value {n : ℕ} (hn : n < P_F) :
    (lo64 n).toNat + (shortMid (hi64 n)).toNat*2^64 +
      (upperBits (hi64 n) (highBit n)).toNat*2^121 = n ∧
    (upperBits (hi64 n) (highBit n)).toNat < 135 := by
  unfold P_F at hn
  rw [short_value,bits_value (by rw [highBit,BitVec.toNat_ofNat];omega),lo_nat,hi_nat,
    highBit,BitVec.toNat_ofNat]
  omega

theorem mac_small (a w d : Word) (hw : w.toNat ≤ 264) :
    a.toNat*w.toNat + d.toNat < 265*2^64 := by
  have := Nat.mul_le_mul_left a.toNat hw
  have := d.isLt
  have := a.isLt
  omega

theorem short_mod (n : ℕ) : shortMid (lo64 n) = lo64 (n%2^57) := by
  rw [BitVec.toNat_eq,short_value,lo_nat,lo_nat];omega


def cross (x d : ℕ) (w : Word) :=
  macLo (shortMid (hi64 x)) w (shortMid (hi64 d)) + macHi (lo64 x) w (lo64 d)
def highCross (x d : ℕ) (w : Word) :=
  macNext (shortMid (hi64 x)) w (shortMid (hi64 d)) (macHi (lo64 x) w (lo64 d))
def totalHigh (x d : ℕ) (w : Word) :=
  upperBits (hi64 d) (highBit d) + upperBits (hi64 x) (highBit x)*w +
    upperBits (cross x d w) (highCross x d w)

theorem product_bound {x d : ℕ} {w : Word} (hx : x < P_F) (hd : d < P_F) (hw : w.toNat ≤ 264) :
    d + w.toNat*x < P_F*2^32 := by
  have := Nat.mul_le_mul_right x hw
  omega

theorem mac_value {x d : ℕ} {w : Word} (hx : x < P_F) (hd : d < P_F) (hw : w.toNat ≤ 264) :
    let n := d+w.toNat*x
    macLo (lo64 x) w (lo64 d) = lo64 (n%2^121) ∧
      shortMid (cross x d w) = hi64 (n%2^121) ∧ (totalHigh x d w).toNat = n/2^121 := by
  intro n
  let p := (lo64 x).toNat*w.toNat + (lo64 d).toNat
  let q := (shortMid (hi64 x)).toNat*w.toNat + (shortMid (hi64 d)).toNat
  let r := (upperBits (hi64 x) (highBit x)).toNat*w.toNat + (upperBits (hi64 d) (highBit d)).toNat
  obtain ⟨ex,ux⟩ := digits_value hx
  obtain ⟨ed,ud⟩ := digits_value hd
  have hp : p < 265*2^64 := mac_small _ _ _ hw
  have hq : q < 265*2^64 := mac_small _ _ _ hw
  have hr : r < 135*265 := by
    have hh := Nat.mul_le_mul_left (upperBits (hi64 x) (highBit x)).toNat hw
    unfold r;omega
  have he : n = p + q * 2^64 + r * 2^121 := by
    unfold n
    calc
      _ = ((lo64 d).toNat + (shortMid (hi64 d)).toNat*2^64 +
            (upperBits (hi64 d) (highBit d)).toNat*2^121) +
          w.toNat*((lo64 x).toNat + (shortMid (hi64 x)).toNat*2^64 +
            (upperBits (hi64 x) (highBit x)).toNat*2^121) := by rw [ex,ed]
      _ = _ := by unfold p q r;ring
  obtain ⟨hl,hb⟩ := mac_pair (lo64 x) w (lo64 d)
  have hb' : (macHi (lo64 x) w (lo64 d)).toNat = p/2^64 := by
    rw [hb,hi_nat];change p/2^64%2^64 = _;omega
  obtain ⟨e1,e2⟩ := mac_pair_next (shortMid (hi64 x)) w (shortMid (hi64 d))
    (macHi (lo64 x) w (lo64 d))
  rw [hb'] at e1 e2
  have b : cross x d w = lo64 (q+p/2^64) := e1
  have c : highCross x d w = hi64 (q+p/2^64) := e2
  have hu : (upperBits (cross x d w) (highCross x d w)).toNat = (q+p/2^64)/2^57 := by
    rw [b,c,bits_value (by rw [hi_nat];omega),lo_nat,hi_nat];omega
  refine ⟨?_,?_,?_⟩
  · rw [hl,BitVec.toNat_eq,lo_nat,lo_nat (n%2^121)]
    change p%2^64 = _;omega
  · rw [b,BitVec.toNat_eq,short_value,lo_nat,hi_nat];omega
  · have en : (upperBits (hi64 d) (highBit d) + upperBits (hi64 x) (highBit x)*w).toNat = r := by
      unfold r at *
      rw [BitVec.toNat_add,BitVec.toNat_mul];omega
    rw [totalHigh,BitVec.toNat_add,hu,en];omega

end Field

/-- 8 instructions, 14 ordinary cycles. -/
def polyLoadCode : List (BitVec 32) := [
  0xff063803#32, 0xff863883#32, 0x00063283#32, 0x02b7b333#32, 0x02b787b3#32,
  0x01078833#32, 0x00f837b3#32, 0x00f307b3#32]

shrincs_block polyLoadRun := symRun {noAlias := true} polyLoadCode 0x1928#64 8

theorem polyLoad_at : CodeAt keygenImage 0x1928#64 polyLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 16 ordinary cycles. -/
def polyMidCode : List (BitVec 32) := [
  0x01377333#32, 0x02b333b3#32, 0x02b30333#32, 0x0138fe33#32, 0x01c30e33#32,
  0x006e3333#32, 0x00638333#32, 0x00fe03b3#32, 0x01c3b7b3#32, 0x00f307b3#32]

shrincs_block polyMidRun := symRun {noAlias := true} polyMidCode 0x1948#64 10

theorem polyMid_at : CodeAt keygenImage 0x1948#64 polyMidCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 13 instructions, 16 ordinary cycles. -/
def polyHighCode : List (BitVec 32) := [
  0x03975713#32, 0x00769693#32, 0x00e6e6b3#32, 0x02b686b3#32, 0x0398d713#32,
  0x00729293#32, 0x00e2e733#32, 0x00d706b3#32, 0x0393d713#32, 0x00779793#32,
  0x00f76733#32, 0x00e687b3#32, 0x0133f733#32]

shrincs_block polyHighRun := symRun {noAlias := true} polyHighCode 0x1970#64 13

theorem polyHigh_at : CodeAt keygenImage 0x1970#64 polyHighCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 10 ordinary cycles. -/
def polyRoughCode : List (BitVec 32) := [
  0x0397d6b3#32, 0x00369893#32, 0x40d886b3#32, 0x00d806b3#32, 0x0106b833#32,
  0x01070733#32, 0xf1371ee3#32]

shrincs_block polyRoughRun := symRun {noAlias := true} polyRoughCode 0x19a4#64 7

theorem polyRough_at : CodeAt keygenImage 0x19a4#64 polyRoughCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def polyLargeCode : List (BitVec 32) := [
  0xff96b813#32, 0x00184813#32, 0xf15ff06f#32]

shrincs_block polyLargeRun := symRun {noAlias := true} polyLargeCode 0x19c0#64 3

theorem polyLarge_at : CodeAt keygenImage 0x19c0#64 polyLargeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def polySmallCode : List (BitVec 32) := [
  0x03975813#32]

shrincs_block polySmallRun := symRun {noAlias := true} polySmallCode 0x18d8#64 1

theorem polySmall_at : CodeAt keygenImage 0x18d8#64 polySmallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 11 ordinary cycles. -/
def polyAdjustCode : List (BitVec 32) := [
  0xfff50513#32, 0x0397f7b3#32, 0xf7a78893#32, 0x0018b893#32, 0x0108f833#32,
  0x41000833#32, 0x00f868b3#32, 0x00787793#32]

shrincs_block polyAdjustRun := symRun {noAlias := true} polyAdjustCode 0x18dc#64 8

theorem polyAdjust_at : CodeAt keygenImage 0x18dc#64 polyAdjustCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def polyFinishCode : List (BitVec 32) := [
  0x00f687b3#32, 0x00d7b6b3#32, 0x00d706b3#32, 0x0396d713#32, 0x00e888b3#32,
  0x0136f6b3#32, 0x03989713#32, 0x00d76733#32, 0x0078d693#32, 0xfe860613#32,
  0xde050ae3#32]

shrincs_block polyFinishRun := symRun {noAlias := true} polyFinishCode 0x18fc#64 11

theorem polyFinish_at : CodeAt keygenImage 0x18fc#64 polyFinishCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def polyStartCode : List (BitVec 32) := [
  0xe20b3503#32, 0x00190d13#32, 0xe60500e3#32]

shrincs_block polyStartRun := symRun {noAlias := true} polyStartCode 0x18a4#64 3

theorem polyStart_at : CodeAt keygenImage 0x18a4#64 polyStartCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def polySetCode : List (BitVec 32) := [
  0x00000793#32, 0x00000713#32, 0x00000693#32, 0x015d05b3#32, 0x00351613#32,
  0x00551813#32, 0x40c80633#32, 0x00cc0633#32, 0xff860613#32, 0x0540006f#32]

shrincs_block polySetRun := symRun {noAlias := true} polySetCode 0x18b0#64 10

theorem polySet_at : CodeAt keygenImage 0x18b0#64 polySetCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

open S2769 (P_F polyAt)
namespace Horner
open KeyRoot.Field

def changingRegs : List Reg := [.x5,.x6,.x7,.x13,.x14,.x15,.x16,.x17,.x28]
structure Preserves (s u : MachineState) : Prop where
  regs : RegsPreserved changingRegs s u
  mem : u.mem = s.mem

theorem Preserves.trans {s u v : MachineState} (h : Preserves s u) (k : Preserves u v) :
    Preserves s v := ⟨fun r hr => (k.regs r hr).trans (h.regs r hr),k.mem.trans h.mem⟩

structure Acc (s : MachineState) (x : ℕ) : Prop where
  lo : s.getReg .x15 = lo64 x
  mid : s.getReg .x14 = hi64 x
  hi : s.getReg .x13 = highBit x

structure Loaded (s : MachineState) (x d : ℕ) (w : Word) : Prop where
  pc : s.pc = 0x1948
  lo : s.getReg .x16 = macLo (lo64 x) w (lo64 d)
  carry : s.getReg .x15 = macHi (lo64 x) w (lo64 d)
  mx : s.getReg .x14 = hi64 x
  hx : s.getReg .x13 = highBit x
  md : s.getReg .x17 = hi64 d
  hd : s.getReg .x5 = highBit d

theorem load_digit {s : MachineState} {i d x : ℕ} {w : Word}
    (hi : i < 25) (hp : s.pc = 0x1928) (hs : s.getReg .x12 = coeffPtr i + 16#64)
    (hw : s.getReg .x11 = w) (ha : Acc s x) (hd : VerifyInput.ValueAt s (coeffPtr i) d) :
    ∃ u, Steps keygenImage s 8 14 u ∧ Preserves s u ∧ Loaded u x d w := by
  have h0 : s.getReg .x12 + 18446744073709551600#64 = coeffPtr i := by
    rw [hs,add_assoc];exact add_zero _
  have h1 : s.getReg .x12 + 18446744073709551608#64 = coeffPtr i+8#64 := by
    rw [hs,add_assoc];rfl
  have v0 : accessValid (coeffPtr i) 8 = true := by
    apply accessValid_of_nat <;> rw [coeff_addr hi] <;> (try unfold MEMORY_BYTES) <;> omega
  have v1 : accessValid (coeffPtr i+8#64) 8 = true := by
    apply accessValid_of_nat <;> rw [coeff_mid hi] <;> (try unfold MEMORY_BYTES) <;> omega
  have v2 : accessValid (s.getReg .x12) 8 = true := by
    rw [hs];apply accessValid_of_nat <;> rw [coeff_high hi] <;> (try unfold MEMORY_BYTES) <;> omega
  have ho : polyLoadRun.res.obligs s := by
    simp only [Result.obligs,polyLoadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64 = (0:Word) by rfl,add_zero,h0,h1,v0,v1,v2]
    trivial
  refine ⟨_,symRun_sound polyLoadRun polyLoad_at s hp ho,⟨?_,rfl⟩,rfl,?_,?_,ha.mid,ha.hi,?_,?_⟩
  · intro r hr;cases r <;> simp [changingRegs] at hr <;> rfl
  · simp only [Result.toState,SymState.toState_getReg,polyLoadRun.res,RegFile.get,E.eval,
      BinOp.eval,ha.lo,hw,h0,hd.low];rfl
  · simp only [Result.toState,SymState.toState_getReg,polyLoadRun.res,RegFile.get,E.eval,
      BinOp.eval,ha.lo,hw,h0,hd.low];rfl
  · change s.getMem (s.getReg .x12 + 18446744073709551608#64) = _
    rw [h1,hd.mid]
  · simp only [Result.toState,SymState.toState_getReg,polyLoadRun.res,RegFile.get,E.eval,hs]
    rw [highBit,← hd.high,BitVec.ofNat_toNat,BitVec.setWidth_eq]

structure Crossed (s : MachineState) (x d : ℕ) (w : Word) : Prop where
  pc : s.pc = 0x1970
  lo : s.getReg .x16 = macLo (lo64 x) w (lo64 d)
  mid : s.getReg .x7 = cross x d w
  carry : s.getReg .x15 = highCross x d w
  mx : s.getReg .x14 = hi64 x
  hx : s.getReg .x13 = highBit x
  md : s.getReg .x17 = hi64 d
  hd : s.getReg .x5 = highBit d

theorem mul_mid {s : MachineState} {x d : ℕ} {w : Word} (hw : s.getReg .x11 = w)
    (hm : s.getReg .x19 = mask57) (h : Loaded s x d w) :
    ∃ u, Steps keygenImage s 10 16 u ∧ Preserves s u ∧ Crossed u x d w := by
  refine ⟨_,symRun_sound polyMidRun polyMid_at s h.pc (by trivial),⟨?_,rfl⟩,
    rfl,h.lo,?_,?_,h.mx,h.hx,h.md,h.hd⟩
  · intro r hr;cases r <;> simp [changingRegs] at hr <;> rfl
  · simp only [Result.toState,SymState.toState_getReg,polyMidRun.res,RegFile.get,E.eval,
      BinOp.eval,h.mx,h.md,hm,hw,h.carry];rfl
  · simp only [Result.toState,SymState.toState_getReg,polyMidRun.res,RegFile.get,E.eval,
      BinOp.eval,h.mx,h.md,hm,hw,h.carry];rfl

structure Product (s : MachineState) (n : ℕ) : Prop where
  pc : s.pc = 0x19a4
  lo : s.getReg .x16 = lo64 (n%2^121)
  mid : s.getReg .x14 = hi64 (n%2^121)
  hi : (s.getReg .x15).toNat = n/2^121

theorem mul_high {s : MachineState} {x d : ℕ} {w : Word}
    (hx : x < P_F) (hd : d < P_F) (hw : w.toNat ≤ 264) (hr : s.getReg .x11 = w)
    (hm : s.getReg .x19 = mask57) (h : Crossed s x d w) :
    ∃ u, Steps keygenImage s 13 16 u ∧ Preserves s u ∧ Product u (d+w.toNat*x) := by
  obtain ⟨a,b,c⟩ := mac_value hx hd hw
  refine ⟨_,symRun_sound polyHighRun polyHigh_at s h.pc (by trivial),⟨?_,rfl⟩,
    rfl,h.lo.trans a,?_,?_⟩
  · intro r hn;cases r <;> simp [changingRegs] at hn <;> rfl
  · simp only [Result.toState,SymState.toState_getReg,polyHighRun.res,RegFile.get,E.eval,
      BinOp.eval,h.mid,hm];exact b
  · simp only [Result.toState,SymState.toState_getReg,polyHighRun.res,RegFile.get,E.eval,
      BinOp.eval,h.mx,h.md,h.hx,h.hd,hr,h.carry,h.mid]
    rw [← c]
    rw [show (57#64).toNat % 64 = 57 from rfl,BitVec.or_comm (cross x d w >>> 57)]
    rfl

end Horner

open S2769 (P_F polyAt)
namespace Horner
open KeyRoot.Field

def branch (n : ℕ) : Word := if hi64 (rough n) = mask57 then 0x19c0 else 0x18d8

structure Uncorrected (s : MachineState) (n : ℕ) : Prop where
  pc : s.pc = branch n
  lo : s.getReg .x13 = lo64 (rough n)
  mid : s.getReg .x14 = hi64 (rough n)
  hi : (s.getReg .x15).toNat = n/2^121

theorem estimate {s : MachineState} {n : ℕ} (h : Product s n) (hn : n < P_F*2^32)
    (hm : s.getReg .x19 = mask57) (hd : s.getReg .x25 = 135#64) :
    ∃ u, Steps keygenImage s 7 10 u ∧ Preserves s u ∧ Uncorrected u n := by
  let u := polyRoughRun.res.toState s
  obtain ⟨hl,hb⟩ := rough_words hn (quotient h.hi).1
  have hx : u.getReg .x13 = lo64 (rough n) := by
    simp only [u,Result.toState,SymState.toState_getReg,polyRoughRun.res,RegFile.get,
      E.eval,BinOp.eval,h.lo,hd]
    exact hl
  have hy : u.getReg .x14 = hi64 (rough n) := by
    simp only [u,Result.toState,SymState.toState_getReg,polyRoughRun.res,RegFile.get,
      E.eval,BinOp.eval,h.lo,h.mid,hd]
    exact hb
  refine ⟨u,symRun_sound polyRoughRun polyRough_at s h.pc (by trivial),
    ⟨?_,rfl⟩,?_,hx,hy,h.hi⟩
  · intro r hr;cases r <;> simp [changingRegs] at hr <;> rfl
  · have ep : u.pc = if u.getReg .x14 ≠ s.getReg .x19 then 0x18d8 else 0x19c0 := by
      simp only [u,Result.toState,SymState.toState_pc,SymState.toState_getReg,
        polyRoughRun.res,RegFile.get,E.eval,CmpOp.eval,bne_iff_ne]
      rfl
    rw [ep,hy,hm,ite_not];rfl

structure Tested (s : MachineState) (n : ℕ) : Prop where
  pc : s.pc = 0x18dc
  lo : s.getReg .x13 = lo64 (rough n)
  mid : s.getReg .x14 = hi64 (rough n)
  hi : (s.getReg .x15).toNat = n/2^121
  test : s.getReg .x16 = flag (rough n)

theorem test {s : MachineState} {n : ℕ} (h : Uncorrected s n) (hn : n < P_F*2^32) :
    ∃ u k, k ≤ 3 ∧ Steps keygenImage s k k u ∧ Preserves s u ∧ Tested u n := by
  have hx : rough n < 2^122 := by have := (rough_size hn).2.1;omega
  by_cases hh : hi64 (rough n) = mask57
  · have hu := symRun_sound polyLargeRun polyLarge_at s (h.pc.trans (if_pos hh)) (by trivial)
    refine ⟨_,3,by decide,hu,⟨?_,rfl⟩,rfl,h.lo,h.mid,h.hi,?_⟩
    · intro r hr;cases r <;> simp [changingRegs] at hr <;> rfl
    · simp only [Result.toState,SymState.toState_getReg,polyLargeRun.res,RegFile.get,
        E.eval,BinOp.eval,h.lo]
      exact large_flag hx hh
  · have hu := symRun_sound polySmallRun polySmall_at s (h.pc.trans (if_neg hh)) (by trivial)
    refine ⟨_,1,by decide,hu,⟨?_,rfl⟩,rfl,h.lo,h.mid,h.hi,?_⟩
    · intro r hr;cases r <;> simp [changingRegs] at hr <;> rfl
    · simp only [Result.toState,SymState.toState_getReg,polySmallRun.res,RegFile.get,
        E.eval,BinOp.eval,h.mid]
      exact small_flag hx hh

def updated := Reg.x10 :: Reg.x12 :: changingRegs
def exitPC (i : ℕ) : Word := if i=0 then 0x1718 else 0x1928
def cursor (i : ℕ) := coeffPtr i + 18446744073709551608#64
theorem cursor_step (i : ℕ) : cursor (i+1) = coeffPtr i + 16#64 := by
  rw [cursor,coeffPtr,coeffPtr,cell,cell,Nat.mul_succ,Nat.mul_add,← bv_ofNat_add,
    ← add_assoc,add_assoc (81448 + BitVec.ofNat 64 (8 * (3*i)))];rfl

theorem cursor_decr (i : ℕ) : cursor (i+1) + 18446744073709551592#64 = cursor i := by
  rw [cursor_step,add_assoc];rfl

theorem decr (i : ℕ) : BitVec.ofNat 64 (i+1) + 18446744073709551615#64 = BitVec.ofNat 64 i := by
  rw [← bv_ofNat_add,add_assoc,show BitVec.ofNat 64 1 + 18446744073709551615#64 = (0:Word) by decide,add_zero]

structure EndStep (s u : MachineState) (n i : ℕ) : Prop where
  pc : u.pc = exitPC i
  count : u.getReg .x10 = BitVec.ofNat 64 i
  point : u.getReg .x12 = cursor i
  regs : RegsPreserved updated s u
  mem : u.mem = s.mem
  acc : Acc u (n%P_F)

end Horner

open S2769 (P_F polyAt)
namespace Horner
open KeyRoot.Field

structure Adjusted (v : MachineState) (n i : ℕ) (r : Word) : Prop where
  pc : v.pc = 0x18fc
  count : v.getReg .x10 = BitVec.ofNat 64 i
  point : v.getReg .x12 = cursor (i+1)
  mask : v.getReg .x19 = mask57
  lo : v.getReg .x13 = lo64 (rough n)
  mid : v.getReg .x14 = hi64 (rough n)
  rem : r.toNat = shiftR n
  top : v.getReg .x17 = (0#64 - bumpFlag r (flag (rough n))) ||| r
  low : v.getReg .x15 = (0#64 - bumpFlag r (flag (rough n))) &&& 7#64

theorem adjust {s : MachineState} {n i : ℕ} (h : Tested s n)
    (hm : s.getReg .x19 = mask57) (hd : s.getReg .x25 = 135#64)
    (hc : s.getReg .x10 = BitVec.ofNat 64 (i+1)) (hp : s.getReg .x12 = cursor (i+1)) :
    ∃ v r, Steps keygenImage s 8 11 v ∧ RegsPreserved updated s v ∧ v.mem = s.mem ∧
      Adjusted v n i r := by
  let v := polyAdjustRun.res.toState s
  have hv := symRun_sound polyAdjustRun polyAdjust_at s h.pc (by trivial)
  have gv : RegsPreserved updated s v := by
    intro r hr;cases r <;> simp [updated,changingRegs] at hr <;> rfl
  have cnt : v.getReg .x10 = BitVec.ofNat 64 i := by
    change s.getReg .x10 + 18446744073709551615#64 = _
    rw [hc,decr]
  let r := rv64_remu (s.getReg .x15) 135#64
  let b := bumpFlag r (flag (rough n))
  have hr : r.toNat = shiftR n := (quotient h.hi).2
  have ve : v.getReg .x17 = (0#64 - b) ||| r := by
    simp only [v,b,r,Result.toState,SymState.toState_getReg,polyAdjustRun.res,RegFile.get,
      E.eval,BinOp.eval,hd,h.test];rfl
  have vf : v.getReg .x15 = (0#64 - b) &&& 7#64 := by
    simp only [v,b,r,Result.toState,SymState.toState_getReg,polyAdjustRun.res,RegFile.get,
      E.eval,BinOp.eval,hd,h.test];rfl
  exact ⟨v,r,hv,gv,rfl,rfl,cnt,hp,hm,h.lo,h.mid,hr,ve,vf⟩

theorem pack {v : MachineState} {n i : ℕ} {r : Word} (h : Adjusted v n i r)
    (hn : n < P_F*2^32) (hi : i < 25) :
    ∃ u, Steps keygenImage v 11 11 u ∧ EndStep v u n i := by
  let u := polyFinishRun.res.toState v
  have hu := symRun_sound polyFinishRun polyFinish_at v h.pc (by trivial)
  have gu : RegsPreserved updated v u := by
    intro r hr;cases r <;> simp [updated,changingRegs] at hr <;> rfl
  let b := bumpFlag r (flag (rough n))
  have hq : (BitVec.ofNat 64 (shiftQ n)).toNat = shiftQ n := by
    have := (rough_size hn).1
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have spec := correct hn h.rem hq
  dsimp only at spec
  have ve : v.getReg .x17 = (0#64 - b) ||| r := h.top
  have vf : v.getReg .x15 = (0#64 - b) &&& 7#64 := h.low
  have vl := h.lo
  have vb := h.mid
  have vm := h.mask
  have y : u.getReg .x15 = lo64 (rough n) + ((0#64 - b) &&& 7#64) := by
    simp only [u,Result.toState,SymState.toState_getReg,polyFinishRun.res,RegFile.get,
      E.eval,BinOp.eval,vl,vf]
  let z := hi64 (rough n) + borrow (u.getReg .x15) (lo64 (rough n))
  have t : u.getReg .x17 = upperWord r b z := by
    simp only [z,u,Result.toState,SymState.toState_getReg,polyFinishRun.res,RegFile.get,
      E.eval,BinOp.eval,ve,vl,vb,borrow,upperWord];rfl
  have a : u.getReg .x14 = attach z (u.getReg .x17) := by
    simp only [z,u,Result.toState,SymState.toState_getReg,polyFinishRun.res,RegFile.get,
      E.eval,BinOp.eval,vl,vb,vm,borrow,attach];rfl
  refine ⟨u,hu,?_,h.count,?_,gu,rfl,
    y.trans spec.1,?_,?_⟩
  · have he : BitVec.ofNat 64 i = 0#64 ↔ i=0 := by
      rw [BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
    simp only [u,Result.toState,SymState.toState_pc,polyFinishRun.res,E.eval,
      CmpOp.eval,beq_iff_eq,h.count,he,exitPC];rfl
  · change v.getReg .x12 + 18446744073709551592#64 = _
    rw [h.point,cursor_decr]
  · rw [a,t];unfold z;rw [y];exact spec.2.1
  · change u.getReg .x17 >>> 7 = _
    rw [t];unfold z;rw [y];exact spec.2.2.1

theorem finish {s : MachineState} {n i : ℕ} (h : Tested s n) (hn : n < P_F*2^32)
    (hi : i < 25) (hm : s.getReg .x19 = mask57) (hd : s.getReg .x25 = 135#64)
    (hc : s.getReg .x10 = BitVec.ofNat 64 (i+1)) (hp : s.getReg .x12 = cursor (i+1)) :
    ∃ u, Steps keygenImage s 19 22 u ∧ EndStep s u n i := by
  obtain ⟨v,r,hv,gv,mv,cv⟩ := adjust h hm hd hc hp
  obtain ⟨u,hu,cu⟩ := pack cv hn hi
  exact ⟨u,hv.trans hu,cu.pc,cu.count,cu.point,gv.trans cu.regs (fun _ e => e) (fun _ e => e),
    cu.mem.trans mv,cu.acc⟩

theorem step {s : MachineState} {x d i : ℕ} {w : Word}
    (hx : x < P_F) (hd : d < P_F) (hw : w.toNat ≤ 264) (hi : i < 25)
    (pc : s.pc = 0x1928) (hc : s.getReg .x10 = BitVec.ofNat 64 (i+1))
    (hp : s.getReg .x12 = cursor (i+1)) (hr : s.getReg .x11 = w)
    (hm : s.getReg .x19 = mask57) (hz : s.getReg .x25 = 135#64)
    (ha : Acc s x) (hv : VerifyInput.ValueAt s (coeffPtr i) d) :
    ∃ u k c, Steps keygenImage s k c u ∧ k ≤ 60 ∧ c ≤ 81 ∧ EndStep s u (d+w.toNat*x) i := by
  obtain ⟨a,sa,ma,ca⟩ := load_digit hi pc (hp.trans (cursor_step _)) hr ha hv
  obtain ⟨b,sb,mb,cb⟩ := mul_mid ((ma.regs _ (by decide)).trans hr)
    ((ma.regs _ (by decide)).trans hm) ca
  have mab := ma.trans mb
  obtain ⟨e,se,me,ce⟩ := mul_high hx hd hw ((mab.regs _ (by decide)).trans hr)
    ((mab.regs _ (by decide)).trans hm) cb
  have m := mab.trans me
  have bound := product_bound hx hd hw
  obtain ⟨f,sf,mf,cf⟩ := estimate ce bound ((m.regs _ (by decide)).trans hm)
    ((m.regs _ (by decide)).trans hz)
  obtain ⟨v,l,hl,sv,mv,cv⟩ := test cf bound
  have p := (m.trans mf).trans mv
  obtain ⟨u,su,cu⟩ := finish cv bound hi ((p.regs _ (by decide)).trans hm)
    ((p.regs _ (by decide)).trans hz) ((p.regs _ (by decide)).trans hc) ((p.regs _ (by decide)).trans hp)
  refine ⟨u,_,_,((((sa.trans sb).trans se).trans sf).trans sv).trans su,by omega,by omega,
    cu.pc,cu.count,cu.point,?_,cu.mem.trans p.mem,cu.acc⟩
  exact p.regs.trans cu.regs (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q))
    (fun _ q => q)

end Horner

open S2769 (P_F polyAt startOf)
namespace Horner
open KeyRoot.Field

theorem poly_lt (x : ℕ) (co : List ℕ) : polyAt x co < P_F := by
  cases co with
  | nil => exact show 0 < P_F by decide
  | cons d co => rw [polyAt];exact Nat.mod_lt _ (by decide)

theorem drop_one (x : ℕ) (co : List ℕ) (i : ℕ) (hi : i < co.length) :
    polyAt x (co.drop i) = (co.getD i 0 + x * polyAt x (co.drop (i+1)))%P_F := by
  rw [List.drop_eq_getElem_cons hi,polyAt,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,Option.getD_some]

structure State (s : MachineState) (co : List ℕ) (i : ℕ) (w : Word) : Prop where
  pc : s.pc = exitPC i
  data : CoeffAt s co
  count : s.getReg .x10 = BitVec.ofNat 64 i
  point : s.getReg .x12 = cursor i
  arg : s.getReg .x11 = w
  mask : s.getReg .x19 = mask57
  div : s.getReg .x25 = 135#64
  acc : Acc s (polyAt w.toNat (co.drop i))

theorem loop {co : List ℕ} {w : Word} (hw : w.toNat ≤ 264)
    (i : ℕ) (hi : i ≤ co.length) {s : MachineState} (h : State s co i w) :
    ∃ u k c, Steps keygenImage s k c u ∧ k ≤ 60*i ∧ c ≤ 81*i ∧
      State u co 0 w ∧ RegsPreserved updated s u ∧ u.mem = s.mem := by
  induction i generalizing s with
  | zero => exact ⟨s,0,0,.refl _,le_rfl,le_rfl,h,fun _ _ => rfl,rfl⟩
  | succ i ih =>
    have hp := h.pc.trans (if_neg i.succ_ne_zero)
    obtain ⟨v,k,c,hv,hk,hc,cv⟩ := step (poly_lt _ _) (h.data.bounded i hi) hw
      (hi.trans h.data.length.2) hp h.count h.point h.arg h.mask h.div h.acc (h.data.data i hi)
    have keep : keepLeafArea s v := by
      intro a _;unfold MachineState.getMem;rw [cv.mem]
    have g := cv.regs
    have hs : State v co i w :=
      ⟨cv.pc,keep.coeff h.data,cv.count,cv.point,(g _ (by decide)).trans h.arg,
        (g _ (by decide)).trans h.mask,(g _ (by decide)).trans h.div,
        by rw [drop_one _ _ _ hi];exact cv.acc⟩
    obtain ⟨u,l,d,hu,hl,hd,cu,gu,mu⟩ := ih (by omega) hs
    exact ⟨_,_,_,hv.trans hu,by omega,by omega,cu,
      g.trans gu (fun _ a => a) (fun _ a => a),mu.trans cv.mem⟩

def writes := Reg.x11 :: Reg.x26 :: updated
def arg (j c : ℕ) := BitVec.ofNat 64 (22*j+c+1)

theorem arg_nat {j c : ℕ} (hj : j < 12) (hc : c < 22) :
    (arg j c).toNat = 22*j+c+1 := by rw [arg,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem ptr_from_count {i : ℕ} (hi : i ≤ 25) :
    (81448:Word) + ((BitVec.ofNat 64 i <<< 5) - (BitVec.ofNat 64 i <<< 3)) +
      18446744073709551608#64 = cursor i := by
  rw [cursor]
  by_cases h : i=25
  · subst i;decide
  · rw [coeff_target (by omega)]

theorem init {s : MachineState} {j c : ℕ} {co : List ℕ}
    (h : CoeffAt s co) (hp : s.pc = 0x18a4) (hm : s.getReg .x19 = mask57)
    (hz : s.getReg .x25 = 135#64) (hx : s.getReg .x22 = 81920)
    (hb : s.getReg .x24 = 81448) (hj : s.getReg .x21 = BitVec.ofNat 64 (22*j))
    (hc : s.getReg .x18 = BitVec.ofNat 64 c) :
    ∃ u, Steps keygenImage s 13 13 u ∧ State u co co.length (arg j c) ∧
      u.getReg .x26 = BitVec.ofNat 64 (c+1) ∧ RegsPreserved writes s u ∧ u.mem = s.mem := by
  let v := polyStartRun.res.toState s
  let u := polySetRun.res.toState v
  have ho : polyStartRun.res.obligs s := by
    simp only [Result.obligs,polyStartRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hx]
    decide
  have hv := symRun_sound polyStartRun polyStart_at s hp ho
  have he : s.getMem 81440 ≠ 0#64 := by
    intro e;have ht := h.count;rw [e] at ht;exact h.length.1.ne ht
  have pv : v.pc = 0x18b0 := by
    simp only [v,Result.toState,SymState.toState_pc,polyStartRun.res,E.eval,
      CmpOp.eval,beq_iff_eq,hx]
    change (if s.getMem 81440 = 0#64 then _ else _) = _
    rw [if_neg he];rfl
  have hu := symRun_sound polySetRun polySet_at v pv (by trivial)
  have cnt : v.getReg .x10 = BitVec.ofNat 64 co.length := by
    simp only [v,Result.toState,SymState.toState_getReg,polyStartRun.res,RegFile.get,E.eval,hx]
    rw [← h.count,BitVec.ofNat_toNat,BitVec.setWidth_eq];rfl
  have next : v.getReg .x26 = BitVec.ofNat 64 (c+1) := by
    change s.getReg .x18 + 1#64 = _
    rw [hc];exact bv_ofNat_add _ _
  refine ⟨u,hv.trans hu,⟨?_,keepLeafArea.coeff (s:=s) (fun _ _ => rfl) h,cnt,?_,?_,hm,hz,?_⟩,
    next,?_,rfl⟩
  · rw [exitPC,if_neg h.length.1.ne'];rfl
  · simp only [u,Result.toState,SymState.toState_getReg,polySetRun.res,RegFile.get,E.eval,
      BinOp.eval,cnt,show v.getReg .x24 = 81448 from hb]
    exact ptr_from_count h.length.2
  · change v.getReg .x26 + v.getReg .x21 = _
    rw [next,show v.getReg .x21 = BitVec.ofNat 64 (22*j) from hj,bv_ofNat_add,arg,
      show c+1+22*j = 22*j+c+1 by omega]
  · rw [List.drop_length,polyAt];exact ⟨rfl,rfl,rfl⟩
  · intro r hr;cases r <;> simp [writes,updated,changingRegs] at hr <;> rfl


def output (s : MachineState) : FtsVerify.Triple := ⟨s.getReg .x15,s.getReg .x14,s.getReg .x13⟩

theorem acc_holds {s : MachineState} {x : ℕ} (h : Acc s x) (hx : x < P_F) :
    (output s).Holds (BitVec.ofNat 129 x) := by
  unfold P_F at hx
  simp only [output,FtsVerify.Triple.Holds,registers,h.lo,h.mid,h.hi,lo_nat,hi_nat,highBit,
    BitVec.toNat_ofNat]
  constructor
  · congr 1;omega
  · omega

theorem start_value {s : MachineState} {g j c : ℕ} {co : List ℕ}
    (hg : g < 35) (hj : j < S2769.grpLeaves 3 g) (hc : c < 22)
    (h : Acc s (polyAt (arg j c).toNat co)) :
    (output s).Holds (startOf co (HT.leaf (atLeaf origin 3 (12*g+j)) 3) c) := by
  have hi : 12*g+j < N 3 := by
    have := (group_count g hg).2.2.2
    change 12*g+j < 412;omega
  have hj' : j < 12 := by rw [group_size] at hj;omega
  have hx : (12*g+j)%12 = j := by omega
  have hd := acc_holds h (poly_lt _ _)
  rw [startOf,(atLeaf_spec origin 3 _ (by decide) hi).1,hx]
  rw [arg_nat hj' hc] at hd
  exact hd

/-- Machine Horner traversal of all 9 or 25 coefficients at the chain's
evaluation point. The result uses three registers and includes the 129th bit. -/
theorem run {s : MachineState} {g j c : ℕ} {co : List ℕ}
    (hg : g < 35) (hj : j < S2769.grpLeaves 3 g) (hc : c < 22)
    (h : CoeffAt s co) (hp : s.pc = 0x18a4) (hm : s.getReg .x19 = mask57)
    (hz : s.getReg .x25 = 135#64) (hx : s.getReg .x22 = 81920)
    (hb : s.getReg .x24 = 81448) (hl : s.getReg .x21 = BitVec.ofNat 64 (22*j))
    (hr : s.getReg .x18 = BitVec.ofNat 64 c) :
    ∃ u k cost, Steps keygenImage s k cost u ∧ k ≤ 1513 ∧ cost ≤ 2038 ∧
      u.pc = 0x1718 ∧ u.getReg .x26 = BitVec.ofNat 64 (c+1) ∧
      (output u).Holds (startOf co (HT.leaf (atLeaf origin 3 (12*g+j)) 3) c) ∧
      RegsPreserved writes s u ∧ u.mem = s.mem := by
  have hj' : j < 12 := by rw [group_size] at hj;omega
  have hw : (arg j c).toNat ≤ 264 := by rw [arg_nat hj' hc];omega
  obtain ⟨v,hv,cv,nv,gv,mv⟩ := init h hp hm hz hx hb hl hr
  obtain ⟨u,k,d,hu,hk,hd,cu,gu,mu⟩ := loop hw co.length le_rfl cv
  have := h.length.2
  have acc := cu.acc
  rw [List.drop_zero] at acc
  exact ⟨u,_,_,hv.trans hu,by omega,by omega,cu.pc.trans (if_pos rfl),
    (gu _ (by decide)).trans nv,start_value hg hj hc acc,
    gv.trans gu (fun _ p => p) (fun _ p => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ p)),mu.trans mv⟩

end Horner

end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

theorem kwPush_at : CodeAt keygenImage 0x1b00#64 saveChainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def kwHeadCode : List (BitVec 32) := [
  0x00050893#32, 0x02f59593#32, 0x03961513#32, 0x00a5e533#32, 0x01300593#32,
  0x30550313#32, 0x10b67063#32]

shrincs_block kwHeadRun := symRun {noAlias := true} kwHeadCode 0x1b30#64 7

theorem kwHead_at : CodeAt keygenImage 0x1b30#64 kwHeadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def kwClearCode : List (BitVec 32) := [
  0xfa043423#32, 0xfa043023#32, 0xf8043c23#32, 0xf8043823#32, 0xf8043423#32,
  0xf8043023#32, 0xf6043c23#32, 0xf6043823#32, 0x28e68a63#32]

shrincs_block kwClearRun := symRun {noAlias := true} kwClearCode 0x1b4c#64 9

theorem kwClear_at : CodeAt keygenImage 0x1b4c#64 kwClearCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 14 instructions, 14 ordinary cycles. -/
def kwSetupCode : List (BitVec 32) := [
  0x00083783#32, 0x00883e83#32, 0x01083803#32, 0x03e69513#32, 0x00a36f33#32,
  0x00100513#32, 0x03e51f93#32, 0xfff00513#32, 0x00755493#32, 0x08700913#32,
  0xf7040513#32, 0x04000593#32, 0xf5040613#32, 0x00000293#32]

shrincs_block kwSetupRun := symRun {noAlias := true} kwSetupCode 0x1b70#64 14

theorem kwSetup_at : CodeAt keygenImage 0x1b70#64 kwSetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def kwWriteCode : List (BitVec 32) := [
  0x00f8b023#32, 0x01d8b423#32, 0x0108b823#32, 0x1d40006f#32]

shrincs_block kwWriteRun := symRun {noAlias := true} kwWriteCode 0x1c38#64 4

theorem kwWrite_at : CodeAt keygenImage 0x1c38#64 kwWriteCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def kwCopyCode : List (BitVec 32) := [
  0x01083503#32, 0x00883583#32, 0x00083603#32, 0x00a8b823#32, 0x00b8b423#32,
  0x00c8b023#32]

shrincs_block kwCopyRun := symRun {noAlias := true} kwCopyCode 0x1e00#64 6

theorem kwCopy_at : CodeAt keygenImage 0x1e00#64 kwCopyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 12 instructions, 12 ordinary cycles. -/
def kwPopCode : List (BitVec 32) := [
  0x10813083#32, 0x10013403#32, 0x0f813483#32, 0x0f013903#32, 0x0e813983#32,
  0x0e013a03#32, 0x0d813a83#32, 0x0d013b03#32, 0x0c813b83#32, 0x0c013c03#32,
  0x11010113#32, 0x00008067#32]

shrincs_block kwPopRun := symRun {noAlias := true} kwPopCode 0x1e18#64 12

theorem kwPop_at : CodeAt keygenImage 0x1e18#64 kwPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

namespace KWalk

def fp : Word := 16775920
def src : Word := 16776512
def dst : Word := 16776448
theorem stack : Room fp := by unfold Room;decide

structure Args (s : MachineState) (p : Pos) (j i last : ℕ) (x : Node) : Prop where
  pc : s.pc = 0x1b00
  sp : s.getReg .x2 = fp
  out : s.getReg .x10 = dst
  leaf : (s.getReg .x11).toNat = HT.leaf p 3
  chain : (s.getReg .x12).toNat = j
  ctr : (s.getReg .x13).toNat = i
  stop : (s.getReg .x14).toNat = last
  table : s.getReg .x15 = fp
  ptr : s.getReg .x16 = src
  input : NodeAt s src x

structure Base (s u : MachineState) : Prop where
  sp : u.getReg .x2 = back fp 272
  regs : keeps s u
  saved : SavedRegs s u fp

structure Active (s u : MachineState) : Prop extends Base s u where
  frame : u.getReg .x8 = fp
  dest : u.getReg .x17 = dst

def Keep (s u : MachineState) :=
  ∀ a, Distant fp a → untouched a src → u.getMem a = s.getMem a

structure Written (s u : MachineState) (x : Node) : Prop extends Base s u where
  pc : u.pc = 0x1e18
  out : NodeAt u dst x
  mem : ∀ a, Distant fp a → untouched a src → untouched a dst → u.getMem a = s.getMem a

structure Returned (s u : MachineState) (x : Node) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  regs : ∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r
  out : NodeAt u dst x
  mem : ∀ a, Distant fp a → untouched a src → untouched a dst → u.getMem a = s.getMem a

structure Pushed (s u : MachineState) : Prop extends Base s u where
  pc : u.pc = 0x1b30
  frame : u.getReg .x8 = fp
  args : RegsPreserved [.x2,.x8] s u
  mem : ∀ a, Distant fp a → u.getMem a = s.getMem a

theorem push {s : MachineState} (hp : s.pc = 0x1b00) (hs : s.getReg .x2 = fp) :
    ∃ u, Steps keygenImage s 12 12 u ∧ Pushed s u := by
  have ho : saveChainRun.res.obligs s := by
    simp only [Result.obligs,saveChainRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    decide
  have hu := symRun_reloc saveChainRun rfl kwPush_at s hp ho
  let u := saveChainRun.res.st.toState s 0x1b30
  have hm : ∀ a, u.getMem a = saveMem s fp a := by
    intro a
    simp only [u,SymState.toState_getMem,saveChainRun.res,memEval,Addr.eval,E.eval,hs]
    rfl
  have gr : RegsPreserved [.x2,.x8] s u := SymState.regsPreserved rfl s _
  refine ⟨u,hu,⟨⟨?_,?_,save_stack hm⟩,rfl,?_,gr,save_keep stack hm⟩⟩
  · simp only [u,SymState.toState_getReg,saveChainRun.res,RegFile.get,E.eval,BinOp.eval,hs];rfl
  · intro r hr
    apply gr
    cases r <;> simp [liveRegs] at hr <;> decide
  · simp only [u,SymState.toState_getReg,saveChainRun.res,RegFile.get,E.eval,hs]

theorem header {p : Pos} {j : ℕ} {a b : Word}
    (ha : a.toNat = HT.leaf p 3) (hb : b.toNat = j) (hj : j < 22) :
    (((a <<< 47) ||| (b <<< 57)) + 773#64).toNat = Fast.headerWord p 3 j 0 := by
  have hf := Address.leaf_lt p 3
  have he : (a <<< 47).toNat = a.toNat * 2^47 := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add,concatenate _ _ 57 7 rfl (by omega),he,ha,hb,
    show (773#64).toNat = 773 from rfl,Fast.headerWord,HT.tree_top]
  omega

structure Begin (s u : MachineState) (p : Pos) (j i last : ℕ) (x : Node) :
    Prop extends Active s u where
  pc : u.pc = if j < 19 then 0x1b4c else 0x1c48
  header : (u.getReg .x6).toNat = Fast.headerWord p 3 j 0
  chain : (u.getReg .x12).toNat = j
  ctr : (u.getReg .x13).toNat = i
  stop : (u.getReg .x14).toNat = last
  table : u.getReg .x15 = fp
  ptr : u.getReg .x16 = src
  input : NodeAt u src x
  mem : ∀ a, Distant fp a → u.getMem a = s.getMem a

theorem enter {s : MachineState} {p : Pos} {j i last : ℕ} {x : Node}
    (h : Args s p j i last x) (hj : j < 22) :
    ∃ u, Steps keygenImage s 19 19 u ∧ Begin s u p j i last x := by
  obtain ⟨v,hv,cv⟩ := push h.pc h.sp
  let u := kwHeadRun.res.toState v
  have hu := symRun_sound kwHeadRun kwHead_at v cv.pc (by trivial)
  have hc : (v.getReg .x12).toNat = j := by rw [cv.args _ (by decide),h.chain]
  have hl : (v.getReg .x11).toNat = HT.leaf p 3 := by rw [cv.args _ (by decide),h.leaf]
  have hm : ∀ a, Distant fp a → u.getMem a = s.getMem a := cv.mem
  refine ⟨u,hv.trans hu,⟨⟨⟨cv.sp,?_,cv.saved⟩,cv.frame,(cv.args _ (by decide)).trans h.out⟩,
    ?_,?_,hc,?_,?_,(cv.args _ (by decide)).trans h.table,(cv.args _ (by decide)).trans h.ptr,?_,hm⟩⟩
  · intro r hr;refine Eq.trans ?_ (cv.regs r hr)
    cases r <;> simp [liveRegs] at hr <;> rfl
  · simp only [u,Result.toState,SymState.toState_pc,kwHeadRun.res,E.eval,CmpOp.eval,
      Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_toNat_lt,hc,show (19#64).toNat = 19 by rfl]
    rw [ite_not];rfl
  · simp only [u,Result.toState,SymState.toState_getReg,kwHeadRun.res,RegFile.get,E.eval,BinOp.eval]
    exact header hl hc hj
  · change (v.getReg .x13).toNat = _
    rw [cv.args _ (by decide),h.ctr]
  · change (v.getReg .x14).toNat = _
    rw [cv.args _ (by decide),h.stop]
  · rw [NodeAt,hm _ (by right;decide),hm _ (by right;decide),hm _ (by right;decide)]
    exact h.input


theorem pop {s u : MachineState} {x : Node} (sp : s.getReg .x2 = fp) (h : Written s u x) :
    ∃ v, Steps keygenImage u 12 12 v ∧ Returned s v x := by
  have ho : kwPopRun.res.obligs u := by
    simp only [Result.obligs,kwPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    decide
  let v := kwPopRun.res.toState u
  have hv := symRun_sound kwPopRun kwPop_at u h.pc ho
  have eq : ∀ r ∈ saved, v.getReg r = s.getReg r := by
    intro r hr
    rw [← h.saved r hr]
    cases r <;> simp [saved] at hr
    all_goals simp only [v,Result.toState,SymState.toState_getReg,kwPopRun.res,RegFile.get,E.eval,h.sp]
    all_goals rfl
  refine ⟨v,hv,?_,?_,h.out,h.mem⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [eq _ (by decide)]
  · intro r hr
    by_cases hs : r ∈ saved
    · exact eq r hs
    have hn : r = .x2 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 := by
      cases r <;> simp [FtsVerify.preserved,saved] at hr hs ⊢
    rcases hn with rfl|rfl|rfl|rfl
    · simp only [v,Result.toState,SymState.toState_getReg,kwPopRun.res,RegFile.get,E.eval,
        BinOp.eval,h.sp,sp]
      exact rfl
    · exact h.regs .x25 (by decide)
    · exact h.regs .x26 (by decide)
    · exact h.regs .x27 (by decide)

end KWalk

namespace KWalk

def cleared (s : MachineState) := kwClearRun.res.toState s

theorem clear_mem {s : MachineState} (hf : s.getReg .x8 = fp) :
    scratchOnly fp s (cleared s) := by
  intro a ha
  have ne (n : ℕ) (hn : n ≤ 144) (h : 88 ≤ n) : a ≠ back fp n := by
    have := stack.1
    intro he
    rw [outsideScratch,he,stack.addr (by omega) (by omega)] at ha
    omega
  rw [cleared,Result.toState,SymState.toState_getMem]
  apply memEval_eq_of_ne
  simp only [kwClearRun.res,List.forall_mem_cons,Addr.eval,E.eval,hf]
  exact ⟨ne 144 (by decide) (by decide),ne 136 (by decide) (by decide),
    ne 128 (by decide) (by decide),ne 120 (by decide) (by decide),ne 112 (by decide) (by decide),
    ne 104 (by decide) (by decide),ne 96 (by decide) (by decide),ne 88 (by decide) (by decide),
    by simp⟩

theorem clear_pad {s : MachineState} (hf : s.getReg .x8 = fp) (i : ℕ) (hi : 4 ≤ i) (hb : i < 8) :
    (cleared s).getMem (back fp 144 + BitVec.ofNat 64 (8*i)) = 0 := by
  rw [back_plus fp 144 _ (by omega) (by decide),cleared,Result.toState,SymState.toState_getMem]
  simp only [kwClearRun.res,memEval,Addr.eval,E.eval,hf,back,BitVec.add_right_inj]
  interval_cases i <;> rfl

theorem clear_steps {s u : MachineState} {p : Pos} {j i last : ℕ} {x : Node}
    (h : Begin s u p j i last x) (hj : j < 19) (hi : i < last) :
    Steps keygenImage u 9 9 (cleared u) ∧ (cleared u).pc = 0x1b70 := by
  have ho : kwClearRun.res.obligs u := by
    simp only [Result.obligs,kwClearRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
    decide
  refine ⟨symRun_sound kwClearRun kwClear_at u (h.pc.trans (if_pos hj)) ho,?_⟩
  have he : u.getReg .x13 ≠ u.getReg .x14 := by rw [ne_eq,BitVec.toNat_eq,h.ctr,h.stop];omega
  simp only [cleared,Result.toState,SymState.toState_pc,kwClearRun.res,E.eval,
    CmpOp.eval,beq_iff_eq,if_neg he]
  rfl

structure Plain (s v : MachineState) (p : Pos) (j i last : ℕ) (x : Node) : Prop extends Active s v where
  walk : Fast.WalkState .keygen v p 3 j i last x
  buf : v.getReg .x12 = back fp 176
  mem : ∀ a, Distant fp a → v.getMem a = s.getMem a

theorem start_plain {s u : MachineState} {p : Pos} {j i last : ℕ} {x : Node}
    (h : Begin s u p j i last x) (hj : j < 19) (hi : i < last) :
    ∃ t, Steps keygenImage u 23 23 t ∧ Plain s t p j i last x := by
  let v := cleared u
  let t := kwSetupRun.res.toState v
  obtain ⟨hv,pv⟩ := clear_steps h hj hi
  have hf : v.getReg .x8 = fp := h.frame
  have hp : v.getReg .x16 = src := h.ptr
  have ho : kwSetupRun.res.obligs v := by
    simp only [Result.obligs,kwSetupRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hp]
    decide
  have ht := symRun_sound kwSetupRun kwSetup_at v pv ho
  have ht1 : t.getReg .x10 = back fp 144 := by
    simp only [t,Result.toState,SymState.toState_getReg,kwSetupRun.res,RegFile.get,E.eval,BinOp.eval,hf]
    rfl
  have ht2 : t.getReg .x12 = back fp 176 := by
    simp only [t,Result.toState,SymState.toState_getReg,kwSetupRun.res,RegFile.get,E.eval,BinOp.eval,hf]
    rfl
  have mv := clear_mem h.frame
  have safe : ∀ a, Distant fp a → v.getMem a = s.getMem a :=
    fun a ha => (mv a ha.out).trans (h.mem a ha)
  have input : NodeAt v src x := by
    rw [NodeAt,mv _ (by right;decide),mv _ (by right;decide),mv _ (by right;decide)]
    exact h.input
  have hh : (v.getReg .x6).toNat = Fast.headerWord p 3 j 0 := h.header
  have hc : (v.getReg .x13).toNat = i := h.ctr
  have ht3 : t.getReg .x30 = BitVec.ofNat 64 (Fast.headerWord p 3 j i) := by
    simp only [t,Result.toState,SymState.toState_getReg,kwSetupRun.res,RegFile.get,E.eval,BinOp.eval]
    exact with_stage (by decide : 3<4) (by omega : j<32) hh hc
  refine ⟨t,hv.trans ht,⟨⟨⟨h.sp,?_,mv.saved stack h.saved⟩,hf,h.dest⟩,
    ⟨⟨rfl,plain_hash_valid stack t ht1 rfl ht2,rfl,rfl,rfl,rfl⟩,hc,h.stop,rfl,ht3,?_,?_,?_,?_⟩,
    ht2,safe⟩⟩
  · intro r hr;refine Eq.trans ?_ (h.regs r hr)
    cases r <;> simp [liveRegs] at hr <;> rfl
  · change (t.getReg .x16).toNat < 2
    simp only [t,Result.toState,SymState.toState_getReg,kwSetupRun.res,RegFile.get,E.eval,hp]
    exact input.2
  · change registers (t.getReg .x15) (t.getReg .x29) (t.getReg .x16) = _
    simp only [t,Result.toState,SymState.toState_getReg,kwSetupRun.res,RegFile.get,E.eval,hp]
    exact input.1
  · intro m hm hb
    rw [Fast.wordAt,ht1]
    exact clear_pad h.frame _ hm hb
  · rw [ht1,ht2];rfl

end KWalk

namespace KWalk

theorem out_far : Far fp dst := ⟨Or.inr (by decide),Or.inr (by decide),Or.inr (by decide)⟩
theorem in_far : Far fp src := ⟨Or.inr (by decide),Or.inr (by decide),Or.inr (by decide)⟩

def result (s : MachineState) : FtsVerify.Triple := ⟨s.getReg .x15,s.getReg .x29,s.getReg .x16⟩

theorem store_plain {s v : MachineState} {y : Node} {last : ℕ} (h : Active s v)
    (ha : Fast.Arrived .keygen v last y) (hm : ∀ a, Distant fp a → v.getMem a = s.getMem a) :
    ∃ u, Steps keygenImage v 4 4 u ∧ Written s u y := by
  have ho : kwWriteRun.res.obligs v := by
    simp only [Result.obligs,kwWriteRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.dest]
    decide
  let u := kwWriteRun.res.toState v
  have hu := symRun_sound kwWriteRun kwWrite_at v ha.pc ho
  have he : ∀ a, u.getMem a = storeNode v dst (result v) a := by
    intro a
    simp only [u,Result.toState,SymState.toState_getMem,kwWriteRun.res,memEval,Addr.eval,E.eval,h.dest,
      show 0#64 = (0:Word) by rfl,add_zero];rfl
  have hx : (result v).Holds y := ⟨ha.node,ha.high⟩
  obtain ⟨hy,mu⟩ := store_spec he hx
  have keep : SavedRegs s u fp :=
    h.saved.keep stack (fun a hl hh => mu a (not_spilled stack out_far hl hh))
  refine ⟨u,hu,⟨⟨h.sp,?_,keep⟩,rfl,hy,fun a hl _ hd => (mu _ hd).trans (hm a hl)⟩⟩
  intro r hr;refine Eq.trans ?_ (h.regs _ hr)
  cases r <;> simp [liveRegs] at hr <;> rfl

theorem finish_plain {s u v : MachineState} {p : Pos} {j i last n : ℕ} {x y : Node}
    {fee : ExecCost} (sp : s.getReg .x2 = fp) (h : Plain s u p j i last x)
    (hv : Fast.Done .keygen u last n v y fee) :
    ∃ z, Steps keygenImage v 16 16 z ∧ Returned s z y := by
  have hm := plain_keep stack h.buf hv.mem
  have hg : Active s v := by
    refine ⟨⟨(hv.regs _ (by decide)).trans h.sp,?_,hm.saved stack h.saved⟩,
      (hv.regs _ (by decide)).trans h.frame,(hv.regs _ (by decide)).trans h.dest⟩
    intro r hr
    refine (hv.regs _ ?_).trans (h.regs _ hr)
    cases r <;> simp [liveRegs] at hr <;> decide
  obtain ⟨w,hw,cw⟩ := store_plain hg hv.out (fun a ha => (hm a ha.out).trans (h.mem a ha))
  obtain ⟨z,hz,cz⟩ := pop sp cw
  exact ⟨_,hw.trans hz,cz⟩

theorem ordinary {s : MachineState} {p : Pos} {j i last n : ℕ} {x : Node}
    (h : Args s p j i last x) (hj : j < 19) (hi : i < last) (hb : last ≤ 42)
    (hs : i+n = last) (ends : List Node) :
    Within keygenImage s (HT.walkM ask p 3 j ends n i x) (58+171*n) (fun u y => Returned s u y) := by
  obtain ⟨v,hv,cv⟩ := enter h (by omega)
  obtain ⟨u,hu,cu⟩ := start_plain cv hj hi
  have ha : Fast.At .keygen u p 3 j i last x := by
    rw [Fast.At,if_neg hi.ne];exact cu.walk
  have ht := Fast.walk .keygen p 3 j last ends (by decide) hj (by omega) n i u x hs ha
  have hm : Within keygenImage u (HT.walkM ask p 3 j ends n i x) (171*n)
      (fun v y => ∃ fee, Fast.Done .keygen u last n v y fee) := by
    refine ht.conseq (by omega) ?_
    intro t y c hc _
    exact ⟨⟨_,hc⟩,by rw [hc.spent]⟩
  have hf := hm.suffix_steps (e:=16) (Q:=fun v y => Returned s v y) (by
    rintro t y ⟨fee,hfee⟩
    obtain ⟨z,hz,cz⟩ := finish_plain h.sp cu hfee
    exact ⟨z,_,_,hz,le_rfl,le_rfl,cz⟩)
  exact (Within.prefix_steps (hv.trans hu) hf le_rfl le_rfl).weaken (by omega) (fun _ _ k => k)

theorem copy_out {s u : MachineState} {x : Node} (h : Active s u)
    (hp : u.pc = 0x1e00) (hs : u.getReg .x16 = src) (hx : NodeAt u src x) (hm : Keep s u) :
    ∃ v, Steps keygenImage u 6 6 v ∧ Written s v x := by
  have ho : kwCopyRun.res.obligs u := by
    simp only [Result.obligs,kwCopyRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.dest,hs]
    decide
  let v := kwCopyRun.res.toState u
  have hv := symRun_sound kwCopyRun kwCopy_at u hp ho
  have he : ∀ a, v.getMem a =
      if a = dst then u.getMem src else if a = dst+8#64 then u.getMem (src+8#64) else
      if a = dst+16#64 then u.getMem (src+16#64) else u.getMem a := by
    intro a
    simp only [v,Result.toState,SymState.toState_getMem,kwCopyRun.res,memEval,Addr.eval,E.eval,h.dest,hs,
      show 0#64 = (0:Word) by rfl,add_zero]
    rfl
  have mv (a : Word) (ha : untouched a dst) : v.getMem a = u.getMem a := by
    rw [he,if_neg ha.1,if_neg ha.2.1,if_neg ha.2.2]
  have keep : SavedRegs s v fp :=
    h.saved.keep stack (fun a hl hh => mv a (not_spilled stack out_far hl hh))
  refine ⟨v,hv,⟨⟨h.sp,?_,keep⟩,rfl,?_,fun a hl hr hd => (mv _ hd).trans (hm a hl hr)⟩⟩
  · intro r hr;refine Eq.trans ?_ (h.regs _ hr)
    cases r <;> simp [liveRegs] at hr <;> rfl
  · simp [NodeAt,he]
    simpa [NodeAt] using hx

end KWalk

end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 1 instruction, 1 ordinary cycle. -/
def kwTestCode : List (BitVec 32) := [
  0x1ae6fc63#32]

shrincs_block kwTestRun := symRun {noAlias := true} kwTestCode 0x1c48#64 1

theorem kwTest_at : CodeAt keygenImage 0x1c48#64 kwTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def kwEnterCode : List (BitVec 32) := [
  0x00161513#32, 0x40d60633#32, 0x00c50533#32, 0xff050393#32, 0x03e69e13#32,
  0x00a00e93#32, 0x01200f13#32, 0x08700f93#32, 0x00100493#32, 0x03e49493#32,
  0x1340006f#32]

shrincs_block kwEnterRun := symRun {noAlias := true} kwEnterCode 0x1c4c#64 11

theorem kwEnter_at : CodeAt keygenImage 0x1c4c#64 kwEnterCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 6 ordinary cycles. -/
def kwPairCode : List (BitVec 32) := [
  0x03d3f2b3#32, 0x00129293#32, 0x025f6663#32]

shrincs_block kwPairRun := symRun {noAlias := true} kwPairCode 0x1da8#64 3

theorem kwPair_at : CodeAt keygenImage 0x1da8#64 kwPairCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def kwFirstCode : List (BitVec 32) := [
  0x00329513#32, 0x00529593#32, 0x40a585b3#32, 0x00b78533#32, 0x00053603#32,
  0x00853583#32, 0x01053503#32, 0x00128293#32, 0xea5f72e3#32]

shrincs_block kwFirstRun := symRun {noAlias := true} kwFirstCode 0x1db4#64 9

theorem kwFirst_at : CodeAt keygenImage 0x1db4#64 kwFirstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def kwSecondCode : List (BitVec 32) := [
  0x00329913#32, 0x00529293#32, 0x412282b3#32, 0x005782b3#32, 0x0002b983#32,
  0x0082b903#32, 0x0102b283#32]

shrincs_block kwSecondRun := symRun {noAlias := true} kwSecondCode 0x1c78#64 7

theorem kwSecond_at : CodeAt keygenImage 0x1c78#64 kwSecondCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def kwPadJumpCode : List (BitVec 32) := [
  0x0180006f#32]

shrincs_block kwPadJumpRun := symRun {noAlias := true} kwPadJumpCode 0x1dd8#64 1

theorem kwPadJump_at : CodeAt keygenImage 0x1dd8#64 kwPadJumpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def kwPadCode : List (BitVec 32) := [
  0x00000293#32, 0x00000913#32, 0x00000993#32, 0xe99ff06f#32]

shrincs_block kwPadRun := symRun {noAlias := true} kwPadCode 0x1df0#64 4

theorem kwPad_at : CodeAt keygenImage 0x1df0#64 kwPadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 41 instructions, 41 ordinary cycles. -/
def kwSendCode : List (BitVec 32) := [
  0x006e6a33#32, 0x0026da93#32, 0x00083b03#32, 0x00883b83#32, 0x01083c03#32,
  0xef443823#32, 0x028b1a13#32, 0x015a6a33#32, 0xef443c23#32, 0x018b5a13#32,
  0x028b9a93#32, 0x014aea33#32, 0xf1443023#32, 0x018bda13#32, 0x028c1c13#32,
  0x014c6a33#32, 0x02961a93#32, 0x015a6a33#32, 0xf1443423#32, 0x01765613#32,
  0x02959a13#32, 0x00ca6633#32, 0xf0c43823#32, 0x0175d593#32, 0x02951513#32,
  0x00b56533#32, 0x02a99593#32, 0x00a5e533#32, 0xf0a43c23#32, 0x0169d513#32,
  0x02a91593#32, 0x00a5e533#32, 0xf2a43023#32, 0x01695513#32, 0x02a29293#32,
  0x00a2e533#32, 0xf2a43423#32, 0xef040513#32, 0x04000593#32, 0xf3040613#32,
  0x00000293#32]

shrincs_block kwSendRun := symRun {noAlias := true} kwSendCode 0x1c94#64 41

theorem kwSend_at : CodeAt keygenImage 0x1c94#64 kwSendCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 27 instructions, 33 ordinary cycles. -/
def kwReadCode : List (BitVec 32) := [
  0xf4043503#32, 0xf3043583#32, 0xf3843603#32, 0xf4843283#32, 0x03f57533#32,
  0x00751513#32, 0x03965913#32, 0x01256533#32, 0x0012d913#32, 0x01250533#32,
  0x03f29293#32, 0x43f2d293#32, 0x0442f293#32, 0x00550533#32, 0x03f57533#32,
  0x00761613#32, 0x00765613#32, 0x03951293#32, 0x00c2e633#32, 0x00755513#32,
  0x00b83023#32, 0x00c83423#32, 0x00a83823#32, 0x00168693#32, 0xfff38393#32,
  0x009e0e33#32, 0x04d70e63#32]

shrincs_block kwReadRun := symRun {noAlias := true} kwReadCode 0x1d3c#64 27

theorem kwRead_at : CodeAt keygenImage 0x1d3c#64 kwReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

namespace KWalk

def EndTable (s : MachineState) (es : List Node) :=
  es.length = 19 ∧ ∀ i, i < 19 → NodeAt s (endAddr fp i) (es.getD i 0)

theorem ep_addr {i : ℕ} (hi : i < 22) : (endAddr fp i).toNat = 16775920+24*i := by
  rw [endAddr,BitVec.toNat_add,show fp.toNat = 16775920 by rfl,BitVec.toNat_ofNat];omega
theorem ep_mid {i : ℕ} (hi : i < 22) : (endAddr fp i+8#64).toNat = 16775928+24*i := by
  rw [BitVec.toNat_add,ep_addr hi,show (8#64).toNat = 8 by rfl];omega
theorem ep_high {i : ℕ} (hi : i < 22) : (endAddr fp i+16#64).toNat = 16775936+24*i := by
  rw [BitVec.toNat_add,ep_addr hi,show (16#64).toNat = 16 by rfl];omega

theorem ep_valid {i : ℕ} (hi : i < 22) : accessible (endAddr fp i) := by
  refine ⟨?_,?_,?_⟩
  · apply accessValid_of_nat <;> rw [ep_addr hi] <;> (try unfold MEMORY_BYTES) <;> omega
  · apply accessValid_of_nat <;> rw [ep_mid hi] <;> (try unfold MEMORY_BYTES) <;> omega
  · apply accessValid_of_nat <;> rw [ep_high hi] <;> (try unfold MEMORY_BYTES) <;> omega

theorem away {a : Word} (ha : a.toNat < 16776448) : untouched a src ∧ untouched a dst := by
  have ne (p : Word) (hp : 16776448 ≤ p.toNat) : a ≠ p :=
    fun e => by rw [e] at ha;omega
  exact ⟨⟨ne _ (by decide),ne _ (by decide),ne _ (by decide)⟩,
    ne _ (by decide),ne _ (by decide),ne _ (by decide)⟩

theorem Keep.table {s u : MachineState} {es : List Node} (h : Keep s u) (he : EndTable s es) :
    EndTable u es := by
  refine ⟨he.1,?_⟩
  intro i hi
  have eq (a : Word) (ha : 16775920 ≤ a.toNat ∧ a.toNat < 16776448) :=
    h a (Or.inr ha.1) (away ha.2).1
  rw [NodeAt,eq _ (by rw [ep_addr (by omega)];omega),eq _ (by rw [ep_mid (by omega)];omega),
    eq _ (by rw [ep_high (by omega)];omega)]
  exact he.2 i hi

structure FoldRegs (s : MachineState) (p : Pos) (j i last : ℕ) : Prop where
  head : (s.getReg .x6).toNat = Fast.headerWord p 3 j 0
  ctr : (s.getReg .x13).toNat = i
  stop : (s.getReg .x14).toNat = last
  index : (s.getReg .x7).toNat = countAt 3 j i
  shift : s.getReg .x28 = s.getReg .x13 <<< 62
  modulus : s.getReg .x29 = 10#64
  limit : s.getReg .x30 = 18#64
  radix : s.getReg .x31 = 135#64
  inc : s.getReg .x9 = 1#64 <<< 62
  table : s.getReg .x15 = fp
  ptr : s.getReg .x16 = src

structure Fold (s u : MachineState) (p : Pos) (j i last : ℕ) (x : Node) : Prop extends Active s u where
  pc : u.pc = 0x1da8
  ctl : FoldRegs u p j i last
  input : NodeAt u src x
  mem : Keep s u

theorem fold_index {a b : Word} {j i : ℕ} (hc : a.toNat = j) (hd : b.toNat = i)
    (hj : 19 ≤ j) (hb : j < 22) (hi : i < 42) :
    ((a <<< 1) + (a-b) + 18446744073709551600#64).toNat = countAt 3 j i := by
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,hc,hd,show (18446744073709551600#64).toNat = 2^64-16 from rfl,
    countAt,show L 3 = 22 by rfl,show w 3 = 43 by rfl]
  omega

theorem enter_fold {s u : MachineState} {p : Pos} {j i last : ℕ} {x : Node}
    (h : Begin s u p j i last x) (hj : 19 ≤ j) (hb : j < 22) (hi : i < last) (hn : last ≤ 42) :
    ∃ t, Steps keygenImage u 12 12 t ∧ Fold s t p j i last x := by
  let v := kwTestRun.res.toState u
  have hv := symRun_sound kwTestRun kwTest_at u (h.pc.trans (if_neg (not_lt_of_ge hj))) (by trivial)
  have pv : v.pc = 0x1c4c := by
    simp only [v,Result.toState,SymState.toState_pc,kwTestRun.res,E.eval,CmpOp.eval,
      Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_toNat_lt,h.ctr,h.stop,hi];rfl
  let t := kwEnterRun.res.toState v
  have ht := symRun_sound kwEnterRun kwEnter_at v pv (by trivial)
  have hc : (v.getReg .x12).toNat = j := h.chain
  have hd : (v.getReg .x13).toNat = i := h.ctr
  have ix : (t.getReg .x7).toNat = countAt 3 j i := by
    simp only [t,Result.toState,SymState.toState_getReg,kwEnterRun.res,RegFile.get,E.eval,BinOp.eval]
    exact fold_index hc hd hj hb (hi.trans_le hn)
  refine ⟨t,hv.trans ht,⟨⟨⟨h.sp,?_,h.saved⟩,h.frame,h.dest⟩,rfl,
    ⟨h.header,h.ctr,h.stop,ix,rfl,rfl,rfl,rfl,rfl,h.table,h.ptr⟩,h.input,fun a ha _ => h.mem a ha⟩⟩
  intro r hr;refine Eq.trans ?_ (h.regs _ hr)
  cases r <;> simp [liveRegs] at hr <;> rfl

end KWalk

namespace KWalk

theorem select_row {s : MachineState} {p : Pos} {j i last : ℕ}
    (hp : s.pc = 0x1da8) (h : FoldRegs s p j i last) :
    ∃ u, Steps keygenImage s 3 6 u ∧ u.pc = 0x1db4 ∧ (u.getReg .x5).toNat = rowAt 3 j i ∧
      RegsPreserved [.x5] s u ∧ u.mem = s.mem := by
  have ht : rowAt 3 j i < 19 := by
    rw [rowAt,show fM 3 = 10 by rfl];omega
  have hv : (rv64_remu (s.getReg .x7) (s.getReg .x29) <<< 1).toNat = rowAt 3 j i := by
    rw [BitVec.toNat_shiftLeft,rv64_remu_toNat _ _ (by rw [h.modulus];decide),h.index,h.modulus,
      show (10#64).toNat = 10 by rfl,Nat.shiftLeft_eq,rowAt,show fM 3 = 10 by rfl]
    omega
  have he : ¬ 18 < rowAt 3 j i := by omega
  refine ⟨_,symRun_sound kwPairRun kwPair_at s hp (by trivial),?_,hv,SymState.regsPreserved rfl _ _,rfl⟩
  simp only [Result.toState,SymState.toState_pc,kwPairRun.res,E.eval,BinOp.eval,CmpOp.eval,
    show (1#64).toNat % 64 = 1 by rfl,BitVec.ult_iff_toNat_lt,hv,h.limit,
    show (18#64).toNat = 18 by rfl,if_neg he]
  rfl

theorem first {s : MachineState} {d : ℕ} {x : Node}
    (hp : s.pc = 0x1db4) (ha : s.getReg .x15 = fp) (hd : (s.getReg .x5).toNat = d)
    (hb : s.getReg .x30 = 18#64) (hr : d < 19) (hx : NodeAt s (endAddr fp d) x) :
    ∃ u, Steps keygenImage s 9 9 u ∧ u.pc = (if d+1 < 19 then 0x1c78 else 0x1dd8) ∧
      (u.getReg .x5).toNat = d+1 ∧ (firstEnd u).Holds x ∧
      RegsPreserved [.x5,.x10,.x11,.x12] s u ∧ u.mem = s.mem := by
  have he := end_offset hd (by omega)
  have hv := ep_valid (show d<22 by omega)
  have ho : kwFirstRun.res.obligs s := by
    simp only [Result.obligs,kwFirstRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (3#64).toNat % 64 = 3 by rfl,show (5#64).toNat % 64 = 5 by rfl,he,ha,
      show 0#64 = (0:Word) by rfl,add_zero]
    exact ⟨hv.2.2,hv.2.1,hv.1⟩
  have hi : (s.getReg .x5 + 1#64).toNat = d+1 := by
    rw [BitVec.toNat_add,hd,show (1#64).toNat = 1 by rfl];omega
  refine ⟨_,symRun_sound kwFirstRun kwFirst_at s hp ho,?_,hi,?_,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [Result.toState,SymState.toState_pc,kwFirstRun.res,E.eval,BinOp.eval,CmpOp.eval,
      Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_toNat_lt,hi,hb,show (18#64).toNat = 18 by rfl,
      show ¬ 18 < d+1 ↔ d+1 < 19 by omega]
    split <;> rfl
  · simp only [firstEnd,Result.toState,SymState.toState_getReg,kwFirstRun.res,RegFile.get,E.eval,BinOp.eval,
      show (3#64).toNat % 64 = 3 by rfl,show (5#64).toNat % 64 = 5 by rfl,he,ha]
    exact hx

theorem second {s : MachineState} {d : ℕ} {x : Node}
    (hp : s.pc = 0x1c78) (ha : s.getReg .x15 = fp) (hd : (s.getReg .x5).toNat = d)
    (hn : d < 19) (hx : NodeAt s (endAddr fp d) x) :
    ∃ u, Steps keygenImage s 7 7 u ∧ u.pc = 0x1c94 ∧ (secondEnd u).Holds x ∧
      RegsPreserved pairRegs s u ∧ u.mem = s.mem := by
  have he := end_offset hd (by omega)
  have hv := ep_valid (show d<22 by omega)
  have ho : kwSecondRun.res.obligs s := by
    simp only [Result.obligs,kwSecondRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (3#64).toNat % 64 = 3 by rfl,show (5#64).toNat % 64 = 5 by rfl,he,ha,
      show 0#64 = (0:Word) by rfl,add_zero]
    exact ⟨hv.2.2,hv.2.1,hv.1⟩
  refine ⟨_,symRun_sound kwSecondRun kwSecond_at s hp ho,rfl,?_,SymState.regsPreserved rfl _ _,rfl⟩
  simp only [secondEnd,Result.toState,SymState.toState_getReg,kwSecondRun.res,RegFile.get,E.eval,BinOp.eval,
    show (3#64).toNat % 64 = 3 by rfl,show (5#64).toNat % 64 = 5 by rfl,he,ha]
  exact hx

theorem pad {s : MachineState} (hp : s.pc = 0x1dd8) :
    ∃ u, Steps keygenImage s 5 5 u ∧ u.pc = 0x1c94 ∧ (secondEnd u).Holds 0 ∧
      RegsPreserved pairRegs s u ∧ u.mem = s.mem := by
  have hv := symRun_sound kwPadJumpRun kwPadJump_at s hp (by trivial)
  let v := kwPadJumpRun.res.toState s
  have hu := symRun_sound kwPadRun kwPad_at v rfl (by trivial)
  refine ⟨_,hv.trans hu,rfl,?_,?_,rfl⟩
  · change (FtsVerify.Triple.mk 0 0 0).Holds 0
    exact ⟨by decide +kernel,by decide⟩
  · intro r hr;cases r <;> simp [pairRegs] at hr <;> rfl


def message (u : MachineState) :=
  foldWords (u.getReg .x28 ||| u.getReg .x6) (u.getReg .x13 >>> 2)
    (loadNode u (u.getReg .x16)) (firstEnd u) (secondEnd u)

theorem query {s u : MachineState} {j i last : ℕ} {p : Pos} {x : Node} {es : List Node}
    (h : Fold s u p j i last x) (hj : 19 ≤ j) (hb : j < 22) (hi : i < 42) (he : EndTable s es) :
    ∃ t k, Steps keygenImage u k (k+3) t ∧ k ≤ 19 ∧ t.pc = 0x1c94 ∧
      S2795.Wire.packWords 8 (message t) = HT.step p 3 j i es x ∧
      RegsPreserved loadRegs u t ∧ t.mem = u.mem := by
  have table := h.mem.table he
  let d := rowAt 3 j i
  have hr : d < 19 := by unfold d;rw [rowAt,show fM 3 = 10 by rfl];omega
  obtain ⟨v,hv,pv,iv,gv,mv⟩ := select_row h.pc h.ctl
  have tv : EndTable v es := by
    refine ⟨he.1,?_⟩
    intro m hm;unfold NodeAt MachineState.getMem;rw [mv];exact table.2 _ hm
  obtain ⟨w,hw,pw,iw,xw,gw,mw⟩ := first pv ((gv _ (by decide)).trans h.ctl.table)
    iv ((gv _ (by decide)).trans h.ctl.limit) hr (tv.2 _ hr)
  obtain ⟨t,m,ht,bt,pt,yt,gt,mt⟩ : ∃ t m, Steps keygenImage w m m t ∧ m ≤ 7 ∧
      t.pc = 0x1c94 ∧ (secondEnd t).Holds (es.getD (d+1) 0) ∧
      RegsPreserved pairRegs w t ∧ t.mem = w.mem := by
    split at pw
    · rename_i hy
      have hy' : NodeAt w (endAddr fp (d+1)) (es.getD (d+1) 0) := by
        unfold NodeAt MachineState.getMem;rw [mw];exact tv.2 _ hy
      obtain ⟨t,ht,ct⟩ := second pw ((gw _ (by decide)).trans ((gv _ (by decide)).trans h.ctl.table))
        iw hy hy'
      exact ⟨t,7,ht,le_rfl,ct⟩
    · rename_i hy
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [he.1];exact not_lt.mp hy)]
      obtain ⟨t,ht,ct⟩ := pad pw
      exact ⟨t,5,ht,by decide,ct⟩
  have gt' : RegsPreserved loadRegs u t := by
    intro r hreg
    refine (gt r ?_).trans ((gw r ?_).trans (gv r ?_))
    all_goals cases r <;> simp [loadRegs] at hreg <;> decide
  have mt' := mt.trans (mw.trans mv)
  have xf : (firstEnd t).Holds (es.getD d 0) := by
    rw [firstEnd,gt _ (by decide),gt _ (by decide),gt _ (by decide)];exact xw
  have xx : (loadNode t (t.getReg .x16)).Holds x := by
    rw [gt' _ (by decide),h.ctl.ptr]
    change NodeAt t src x
    unfold NodeAt MachineState.getMem;rw [mt'];exact h.input
  have ctr : (t.getReg .x13).toNat = i := by rw [gt' _ (by decide),h.ctl.ctr]
  have head : (t.getReg .x6).toNat = Fast.headerWord p 3 j 0 := by rw [gt' _ (by decide),h.ctl.head]
  have stage : t.getReg .x28 = t.getReg .x13 <<< 62 := by
    rw [gt' _ (by decide),gt' _ (by decide),h.ctl.shift]
  have hd : (t.getReg .x13 >>> 2).toNat = i/4 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,ctr]
  have hrun := (hv.trans hw).trans ht
  rw [show 6+9+m = 3+9+m+3 by omega] at hrun
  refine ⟨_,_,hrun,by omega,pt,?_,gt',mt'⟩
  simp only [HT.step,if_neg (not_lt_of_ge (show L 3-3 ≤ j from hj))]
  apply fold_block xx xf yt (by rw [hd];omega)
  rw [stage,BitVec.or_comm,with_stage (by decide) (by omega) head ctr,BitVec.toNat_ofNat,
    hd,Fast.header_split _ _ _ _ (by decide) (by omega)]
  simp [Fast.headerWord]

end KWalk

namespace KWalk

def sent (s : MachineState) := kwSendRun.res.toState s

theorem packet {s : MachineState} (hf : s.getReg .x8 = fp) (a : Word) :
    (sent s).getMem a = storeBlock s (back fp 272) (message s) a := by
  rw [sent,Result.toState,SymState.toState_getMem]
  simp only [kwSendRun.res,memEval,Addr.eval,E.eval,BinOp.eval,hf,
    show 0#64 = (0 : Word) from rfl]
  unfold storeBlock
  rw [back_plus fp 272 56 (by decide) (by decide)]
  rw [back_plus fp 272 48 (by decide) (by decide)]
  rw [back_plus fp 272 40 (by decide) (by decide)]
  rw [back_plus fp 272 32 (by decide) (by decide)]
  rw [back_plus fp 272 24 (by decide) (by decide)]
  rw [back_plus fp 272 16 (by decide) (by decide)]
  rw [back_plus fp 272 8 (by decide) (by decide)]
  rw [back_plus fp 272 0 (by decide) (by decide)]
  rfl

structure Reply (s v : MachineState) (ans : Answer) : Prop where
  pc : v.pc = 0x1d3c
  reply : FoldReply v fp ans
  regs : RegsPreserved sendRegs s v
  mem : scratchOnly fp s v

theorem send {s : MachineState} {q : Block} (hp : s.pc = 0x1c94) (hf : s.getReg .x8 = fp)
    (ha : s.getReg .x16 = src) (hq : S2795.Wire.packWords 8 (message s) = q) :
    Within keygenImage s (ask q) 171 (Reply s) := by
  have ho : kwSendRun.res.obligs s := by
    simp only [Result.obligs,kwSendRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf,ha]
    decide
  have hs : Steps keygenImage s 41 41 (sent s) := symRun_sound kwSendRun kwSend_at s hp ho
  have hg : RegsPreserved sendRegs s (sent s) := SymState.regsPreserved rfl s _
  have h₁ : (sent s).getReg .x10 = back fp 272 := by
    simp only [sent,Result.toState,SymState.toState_getReg,kwSendRun.res,RegFile.get,E.eval,BinOp.eval,hf];rfl
  have h₂ : (sent s).getReg .x11 = 64 := rfl
  have h₃ : (sent s).getReg .x12 = back fp 208 := by
    simp only [sent,Result.toState,SymState.toState_getReg,kwSendRun.res,RegFile.get,E.eval,BinOp.eval,hf];rfl
  have h₅ : (sent s).getReg .x5 = 0 := rfl
  have hm := packet hf
  have hv : hashArgumentsValid (sent s) = true := by
    apply hashArgumentsValid_of _ _ _ 1 h₁ h₂ h₃ (by decide) <;> decide
  have hx : hashInput (sent s) = asQuery q := by
    rw [read_block hm _ _ h₁ h₂,hq] <;> decide
  have he : fetch keygenImage (sent s) = some (.base .ECALL) := by
    unfold fetch;rw [show (sent s).pc = 0x1d38 from rfl];rfl
  refine (SimRun.steps_then hs (SimRun.of_hash he h₅ hv hx)).conseq (by decide) ?_
  rintro v ans cost ⟨fee,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (sent s) ans
  rw [h₃,back_plus fp 208 8 (by decide) (by decide),back_plus fp 208 16 (by decide) (by decide),
    back_plus fp 208 24 (by decide) (by decide)] at hw
  exact ⟨⟨(writeHash_pc _ _).trans rfl,⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2⟩,
    fun r h => (writeHash_getReg _ _ _).trans (hg r h),sent_safe stack h₃ hm ans⟩,le_rfl⟩

def advanced (s : MachineState) := kwReadRun.res.toState s

theorem read_mem {s : MachineState} {ans : Answer}
    (hf : s.getReg .x8 = fp) (hm : s.getReg .x31 = 135#64) (hr : FoldReply s fp ans)
    (a : Word) :
    (advanced s).getMem a = storeNode s (s.getReg .x16) (chainNode ans) a := by
  rw [advanced,Result.toState,SymState.toState_getMem]
  simp only [kwReadRun.res,memEval,Addr.eval,E.eval,BinOp.eval,hf,hm,
    show fp+18446744073709551408#64 = back fp 208 by rfl,
    show fp+18446744073709551416#64 = back fp 200 by rfl,
    show fp+18446744073709551424#64 = back fp 192 by rfl,
    show fp+18446744073709551432#64 = back fp 184 by rfl,
    hr.first,hr.second,hr.third,hr.fourth,
    show (63#64).toNat % 64 = 63 from rfl,parity,show (7#64).toNat % 64 = 7 from rfl,mask_low,
    show 0#64 = (0 : Word) from rfl,add_zero]
  rw [add_right_comm _ (d ans >>> ((1#64).toNat % 64))]
  rfl

end KWalk

namespace KWalk

def readChanged : List Reg := [.x5,.x10,.x11,.x12,.x13,.x7,.x18,.x28]
def changed := Reg.x13 :: Reg.x7 :: Reg.x28 :: beforeRead

theorem read_step {s : MachineState} {i last : ℕ} (hp : s.pc = 0x1d3c)
    (hf : s.getReg .x8 = fp) (ha : s.getReg .x16 = src)
    (hi : (s.getReg .x13).toNat = i) (hl : (s.getReg .x14).toNat = last) (hb : i < last) :
    Steps keygenImage s 27 33 (advanced s) ∧ RegsPreserved readChanged s (advanced s) ∧
    (advanced s).pc = (if i+1 = last then 0x1e00 else 0x1da8) ∧
    ((advanced s).getReg .x13).toNat = i+1 ∧
    (advanced s).getReg .x7 = s.getReg .x7 + 18446744073709551615#64 ∧
    (advanced s).getReg .x28 = s.getReg .x28 + s.getReg .x9 := by
  have ho : kwReadRun.res.obligs s := by
    simp only [Result.obligs,kwReadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf,ha]
    decide
  have hx : (s.getReg .x13 + 1#64).toNat = i+1 := by
    have := (s.getReg .x14).isLt
    rw [BitVec.toNat_add,hi,show (1#64).toNat = 1 by rfl];omega
  have he : s.getReg .x14 = s.getReg .x13 + 1#64 ↔ i+1 = last := by
    rw [BitVec.toNat_eq,hx,hl,eq_comm]
  refine ⟨symRun_sound kwReadRun kwRead_at s hp ho,SymState.regsPreserved rfl _ _,?_,hx,rfl,rfl⟩
  simp only [advanced,Result.toState,SymState.toState_pc,kwReadRun.res,E.eval,
    BinOp.eval,CmpOp.eval,beq_iff_eq,he]
  split <;> rfl

structure Copy (s u : MachineState) (x : Node) : Prop extends Active s u where
  pc : u.pc = 0x1e00
  source : u.getReg .x16 = src
  input : NodeAt u src x
  mem : Keep s u

def At (s u : MachineState) (p : Pos) (j i last : ℕ) (x : Node) :=
  if i=last then Copy s u x else Fold s u p j i last x

theorem advance {s u v t : MachineState} {j i last : ℕ} {p : Pos} {x : Node} {ans : Answer}
    (hj : j < 22) (hb : last ≤ 42) (hi : i < last) (hu : Fold s u p j i last x)
    (gv : RegsPreserved loadRegs u v) (mv : v.mem = u.mem) (ht : Reply v t ans) :
    Steps keygenImage t 27 33 (advanced t) ∧
    At s (advanced t) p j (i+1) last (reduce chainRadix ans) := by
  have gt : RegsPreserved beforeRead u t :=
    gv.trans ht.regs (by simp [loadRegs,beforeRead]) (by simp [sendRegs,beforeRead])
  have hs := (gt _ (by decide)).trans hu.ctl.ptr
  have hf := (gt _ (by decide)).trans hu.frame
  have ctr : (t.getReg .x13).toNat = i := by rw [gt _ (by decide),hu.ctl.ctr]
  have stop : (t.getReg .x14).toNat = last := by rw [gt _ (by decide),hu.ctl.stop]
  have mod := (gt _ (by decide)).trans hu.ctl.radix
  obtain ⟨hz,gz,pz,iz,dz,sz⟩ := read_step ht.pc hf hs ctr stop hi
  have g : RegsPreserved changed u (advanced t) := gt.trans gz
    (by simp [changed,beforeRead]) (by simp [changed,readChanged,beforeRead])
  have hm := read_mem hf mod ht.reply
  rw [hs] at hm
  obtain ⟨hx,mz⟩ := store_spec hm (chain_node ans)
  have mt : scratchOnly fp u t := fun a ha => (ht.mem a ha).trans (congrFun mv a)
  have saved := (mt.saved stack hu.saved).keep stack (v:=advanced t)
    (fun a ha hb => mz a (not_spilled stack in_far ha hb))
  have gg : keeps s (advanced t) := by
    intro r hr
    refine (g _ ?_).trans (hu.regs r hr)
    cases r <;> simp [liveRegs] at hr <;> decide
  have frame : Active s (advanced t) :=
    ⟨⟨(g _ (by decide)).trans hu.sp,gg,saved⟩,(g _ (by decide)).trans hu.frame,
      (g _ (by decide)).trans hu.dest⟩
  have keep : Keep s (advanced t) := fun a ha hn =>
    (mz a hn).trans ((mt a ha.out).trans (hu.mem a ha hn))
  have ptr := (g _ (by decide)).trans hu.ctl.ptr
  refine ⟨hz,?_⟩
  by_cases he : i+1=last
  · rw [At,if_pos he]
    exact ⟨frame,pz.trans (if_pos he),ptr,hx,keep⟩
  rw [At,if_neg he]
  refine ⟨frame,pz.trans (if_neg he),⟨?_,iz,?_,?_,?_,
    (g _ (by decide)).trans hu.ctl.modulus,(g _ (by decide)).trans hu.ctl.limit,
    (g _ (by decide)).trans hu.ctl.radix,(g _ (by decide)).trans hu.ctl.inc,
    (g _ (by decide)).trans hu.ctl.table,ptr⟩,hx,keep⟩
  · rw [g _ (by decide),hu.ctl.head]
  · rw [g _ (by decide),hu.ctl.stop]
  · rw [dz,gt _ (by decide)]
    exact count_down (by decide) hj (show i+1 < 42 by omega) hu.ctl.index
  · rw [sz,gt _ (by decide),gt _ (by decide),hu.ctl.shift,hu.ctl.inc]
    exact inc_stage hu.ctl.ctr iz


theorem one_fold {s u : MachineState} {j i last : ℕ} {p : Pos} {x : Node} {es : List Node}
    (hj : 19 ≤ j) (hj' : j < 22) (hb : last ≤ 42) (hi : i < last)
    (h : Fold s u p j i last x) (he : EndTable s es) :
    Within keygenImage u (ask (HT.step p 3 j i es x)) 226
      (fun t y => At s t p j (i+1) last (reduce chainRadix y)) := by
  obtain ⟨v,k,hv,hk,pv,qv,gv,mv⟩ := query h hj hj' (by omega) he
  have hs := send pv ((gv _ (by decide)).trans h.frame) ((gv _ (by decide)).trans h.ctl.ptr) qv
  refine (Within.prefix_steps hv hs (by omega : k ≤ 22) (by omega)).suffix_steps (e:=33) ?_
  intro t ans ht
  obtain ⟨hz,cz⟩ := advance hj' hb hi h gv mv ht
  exact ⟨_,_,_,hz,by decide,le_rfl,cz⟩

theorem fold_loop {s : MachineState} {j last : ℕ} {p : Pos} {es : List Node}
    (hj : 19 ≤ j) (hj' : j < 22) (hb : last ≤ 42) (he : EndTable s es)
    (n i : ℕ) {u : MachineState} {x : Node} (hs : i+n = last) (h : At s u p j i last x) :
    Within keygenImage u (HT.walkM ask p 3 j es n i x) (226*n) (Copy s) := by
  induction n generalizing i u x with
  | zero =>
    rw [Nat.add_zero] at hs
    rw [At,if_pos hs] at h
    rw [HT.walkM]
    exact Within.ret x h
  | succ n ih =>
    have hi : i < last := by omega
    rw [At,if_neg hi.ne] at h
    rw [HT.walkM,Nat.mul_succ,Nat.add_comm (226*n) 226]
    exact (one_fold hj hj' hb hi h he).bind (fun _ _ hv => ih (i+1) (by omega) hv)

theorem folded {s : MachineState} {p : Pos} {j i last n : ℕ} {x : Node} {es : List Node}
    (h : Args s p j i last x) (hj : 19 ≤ j) (hj' : j < 22) (hi : i < last) (hb : last ≤ 42)
    (hs : i+n = last) (he : EndTable s es) :
    Within keygenImage s (HT.walkM ask p 3 j es n i x) (49+226*n) (fun u y => Returned s u y) := by
  obtain ⟨v,hv,cv⟩ := enter h hj'
  obtain ⟨t,ht,ct⟩ := enter_fold cv hj hj' hi hb
  have ha : At s t p j i last x := by rw [At,if_neg hi.ne];exact ct
  have hm := fold_loop hj hj' hb he n i hs ha
  have hf := hm.suffix_steps (e:=18) (Q:=fun u y => Returned s u y) (by
    intro u y hu
    obtain ⟨w,hw,cw⟩ := copy_out hu.toActive hu.pc hu.source hu.input hu.mem
    obtain ⟨z,hz,cz⟩ := pop h.sp cw
    exact ⟨z,_,_,hw.trans hz,le_rfl,le_rfl,cz⟩)
  exact (Within.prefix_steps (hv.trans ht) hf le_rfl le_rfl).weaken (by omega) (fun _ _ k => k)

/-- The six calls in a top-layer chain have positive length, ending at
steps 8, 16, 24, 32, 40 and 42. The last three chains read the original
19 endpoints, with the missing twentieth endpoint supplied as zero. -/
theorem run {s : MachineState} {p : Pos} {j i last n : ℕ} {x : Node} {es : List Node}
    (h : Args s p j i last x) (hj : j < 22) (hi : i < last) (hb : last ≤ 42)
    (hs : i+n = last) (he : 19 ≤ j → EndTable s es) :
    Within keygenImage s (HT.walkM ask p 3 j es n i x) (58+226*n) (fun u y => Returned s u y) := by
  rcases lt_or_ge j 19 with h0|h0
  · exact (ordinary h h0 hi hb hs es).weaken (by omega) (fun _ _ hh => hh)
  · exact (folded h h0 hj hi hb hs (he h0)).weaken (by omega) (fun _ _ hh => hh)

end KWalk

end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 12 instructions, 12 ordinary cycles. -/
def callFirstCode : List (BitVec 32) := [
  0xf8f43023#32, 0xf8e43423#32, 0xf8d43823#32, 0xf4040513#32, 0x00800713#32,
  0xd3040793#32, 0xf8040813#32, 0x00048593#32, 0x00090613#32, 0x00000693#32,
  0x00000097#32, 0x3c0080e7#32]

shrincs_block callFirstRun := symRun {noAlias := true} callFirstCode 0x1718#64 12

theorem callFirst_at : CodeAt keygenImage 0x1718#64 callFirstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def prepNextCode : List (BitVec 32) := [
  0xf4043503#32, 0xf4843583#32, 0xf5043603#32, 0xf8a43023#32, 0xf8b43423#32,
  0xf8c43823#32]

shrincs_block prepNextRun := symRun {noAlias := true} prepNextCode 0x1000#64 6

theorem prepNext_at : CodeAt keygenImage 0x1748#64 prepNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def callEightCode : List (BitVec 32) := [
  0xf4040513#32, 0x00800693#32, 0x01000713#32, 0xd3040793#32, 0xf8040813#32,
  0x00048593#32, 0x00090613#32, 0x00000097#32, 0x384080e7#32]

shrincs_block callEightRun := symRun {noAlias := true} callEightCode 0x1760#64 9

theorem callEight_at : CodeAt keygenImage 0x1760#64 callEightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def call16Code : List (BitVec 32) := [
  0xf4040513#32, 0x01000693#32, 0x01800713#32, 0xd3040793#32, 0xf8040813#32,
  0x00048593#32, 0x00090613#32, 0x00000097#32, 0x348080e7#32]

shrincs_block call16Run := symRun {noAlias := true} call16Code 0x179c#64 9

theorem call16_at : CodeAt keygenImage 0x179c#64 call16Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def call24Code : List (BitVec 32) := [
  0xf4040513#32, 0x01800693#32, 0x02000713#32, 0xd3040793#32, 0xf8040813#32,
  0x00048593#32, 0x00090613#32, 0x00000097#32, 0x30c080e7#32]

shrincs_block call24Run := symRun {noAlias := true} call24Code 0x17d8#64 9

theorem call24_at : CodeAt keygenImage 0x17d8#64 call24Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def call32Code : List (BitVec 32) := [
  0xf4040513#32, 0x02000693#32, 0x02800713#32, 0xd3040793#32, 0xf8040813#32,
  0x00048593#32, 0x00090613#32, 0x00000097#32, 0x2d0080e7#32]

shrincs_block call32Run := symRun {noAlias := true} call32Code 0x1814#64 9

theorem call32_at : CodeAt keygenImage 0x1814#64 call32Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def call40Code : List (BitVec 32) := [
  0xf4040513#32, 0x02800693#32, 0x02a00713#32, 0xd3040793#32, 0xf8040813#32,
  0x00048593#32, 0x00090613#32, 0x00000097#32, 0x294080e7#32]

shrincs_block call40Run := symRun {noAlias := true} call40Code 0x1850#64 9

theorem call40_at : CodeAt keygenImage 0x1850#64 call40Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

namespace KWalk

/-- Calls can change the chain's input and output plus the stack frame.
The table at the bottom of the caller's frame is preserved. -/
def protectedAddr (a : Word) := Distant fp a ∧ untouched a src ∧ untouched a dst
def working : List Reg := [.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26]
structure Respects (s u : MachineState) : Prop where
  regs : ∀ r ∈ working, u.getReg r = s.getReg r
  mem : ∀ a, protectedAddr a → u.getMem a = s.getMem a

theorem Respects.trans {s u v : MachineState} (h : Respects s u) (k : Respects u v) :
    Respects s v :=
  ⟨fun _ hr => (k.regs _ hr).trans (h.regs _ hr),fun _ ha => (k.mem _ ha).trans (h.mem _ ha)⟩

theorem Respects.table {s u : MachineState} {es : List Node}
    (h : Respects s u) (he : EndTable s es) : EndTable u es := by
  refine ⟨he.1,?_⟩
  intro i hi
  have eq (a : Word) (ha : 16775920 ≤ a.toNat ∧ a.toNat < 16776448) :=
    h.mem a ⟨Or.inr ha.1,away ha.2⟩
  rw [NodeAt,eq _ (by rw [ep_addr (by omega)];omega),eq _ (by rw [ep_mid (by omega)];omega),
    eq _ (by rw [ep_high (by omega)];omega)]
  exact he.2 i hi

structure CallerRegs (s : MachineState) (p : Pos) (j : ℕ) : Prop where
  sp : s.getReg .x2 = fp
  frame : s.getReg .x8 = 16776640
  leaf : (s.getReg .x9).toNat = HT.leaf p 3
  chain : (s.getReg .x18).toNat = j

theorem CallerRegs.move {s u : MachineState} {p : Pos} {j : ℕ}
    (h : CallerRegs s p j) (k : Respects s u) : CallerRegs u p j := by
  refine ⟨(k.regs _ (by decide)).trans h.sp,(k.regs _ (by decide)).trans h.frame,?_,?_⟩
  · rw [k.regs _ (by decide),h.leaf]
  · rw [k.regs _ (by decide),h.chain]

structure Invocation (s u : MachineState) (p : Pos) (j i last : ℕ) (ret : Word) (x : Node) : Prop where
  args : Args u p j i last x
  ra : u.getReg .x1 = ret
  kept : Respects s u

structure After (s u : MachineState) (ret : Word) (x : Node) : Prop where
  pc : u.pc = ret
  out : NodeAt u dst x
  kept : Respects s u

theorem invoke {s u : MachineState} {p : Pos} {j i last n : ℕ} {x : Node} {es : List Node}
    {ret : Word} (h : Invocation s u p j i last ret x) (he : 19 ≤ j → EndTable s es)
    (hr : ret &&& ~~~1#64 = ret) (hj : j < 22) (hi : i < last) (hb : last ≤ 42) (hs : i+n = last) :
    Within keygenImage u (HT.walkM ask p 3 j es n i x) (58+226*n)
      (fun v y => After s v ret y) := by
  refine (run h.args hj hi hb hs (fun q => h.kept.table (he q))).weaken le_rfl ?_
  intro v y hv
  refine ⟨by rw [hv.pc,h.ra,hr],hv.out,h.kept.trans ⟨?_,fun a ha => hv.mem _ ha.1 ha.2.1 ha.2.2⟩⟩
  intro r hx;apply hv.regs
  cases r <;> simp [working] at hx <;> decide

theorem first_call {s : MachineState} {p : Pos} {j : ℕ} {x : Node}
    (hp : s.pc = 0x1718) (h : CallerRegs s p j) (hx : (Horner.output s).Holds x) :
    ∃ u, Steps keygenImage s 12 12 u ∧ Invocation s u p j 0 8 0x1748 x := by
  have ho : callFirstRun.res.obligs s := by
    simp only [Result.obligs,callFirstRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
    decide
  let u := callFirstRun.res.toState s
  have hu := symRun_sound callFirstRun callFirst_at s hp ho
  have he : ∀ a, u.getMem a = storeNode s src (Horner.output s) a := by
    intro a
    simp only [u,Result.toState,SymState.toState_getMem,callFirstRun.res,memEval,Addr.eval,E.eval,h.frame]
    rfl
  obtain ⟨hy,mu⟩ := store_spec he hx
  refine ⟨u,hu,⟨⟨rfl,h.sp,?_,h.leaf,h.chain,rfl,rfl,?_,?_,hy⟩,rfl,
    ⟨?_,fun a ha => mu _ ha.2.1⟩⟩⟩
  · simp only [u,Result.toState,SymState.toState_getReg,callFirstRun.res,RegFile.get,E.eval,BinOp.eval,h.frame];rfl
  · simp only [u,Result.toState,SymState.toState_getReg,callFirstRun.res,RegFile.get,E.eval,BinOp.eval,h.frame];rfl
  · simp only [u,Result.toState,SymState.toState_getReg,callFirstRun.res,RegFile.get,E.eval,BinOp.eval,h.frame];rfl
  · intro r hr;cases r <;> simp [working] at hr <;> rfl

inductive Part | b | c | d | e | f
def Part.first : Part → ℕ | .b => 8 | .c => 16 | .d => 24 | .e => 32 | .f => 40
def Part.last : Part → ℕ | .b => 16 | .c => 24 | .d => 32 | .e => 40 | .f => 42
def Part.fromPC : Part → Word
  | .b => 0x1748 | .c => 0x1784 | .d => 0x17c0 | .e => 0x17fc | .f => 0x1838
def Part.ret : Part → Word
  | .b => 0x1784 | .c => 0x17c0 | .d => 0x17fc | .e => 0x1838 | .f => 0x1874

theorem prep_at (a : Part) : CodeAt keygenImage a.fromPC prepNextCode := by
  cases a
  · exact prepNext_at
  all_goals exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem copy_next {s u : MachineState} {p : Pos} {j : ℕ} {x : Node} {a : Part}
    (h : CallerRegs s p j) (hu : After s u a.fromPC x) :
    ∃ v, Steps keygenImage u 6 6 v ∧ v.pc = a.fromPC+24 ∧ NodeAt v src x ∧ Respects s v := by
  have hf := (h.move hu.kept).frame
  have ho : prepNextRun.res.obligs u := by
    simp only [Result.obligs,prepNextRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf]
    decide
  let v := prepNextRun.res.st.toState u (a.fromPC+24)
  have hv : Steps keygenImage u 6 6 v := by
    have ht := symRun_reloc prepNextRun rfl (prep_at a) u hu.pc ho
    have he : prepNextRun.res.pc.eval u + (a.fromPC-0x1000#64) = a.fromPC + 24 := by cases a <;> rfl
    rw [he] at ht;exact ht
  have he : ∀ z, v.getMem z = storeNode u src (loadNode u dst) z := by
    intro z
    simp only [v,SymState.toState_getMem,prepNextRun.res,memEval,Addr.eval,E.eval,hf];rfl
  obtain ⟨hy,mu⟩ := store_spec he (show (loadNode u dst).Holds x from hu.out)
  refine ⟨v,hv,rfl,hy,hu.kept.trans ⟨?_,fun z hz => mu _ hz.2.1⟩⟩
  intro r hr;cases r <;> simp [working] at hr <;> rfl

end KWalk

namespace KWalk

theorem next_call {s v : MachineState} {p : Pos} {j : ℕ} {x : Node} (a : Part)
    (h : CallerRegs s p j) (hp : v.pc = a.fromPC + 24) (hx : NodeAt v src x) (hm : Respects s v) :
    ∃ t, Steps keygenImage v 9 9 t ∧ Invocation s t p j a.first a.last a.ret x := by
  have g := h.move hm
  cases a
  case' b => refine ⟨_,symRun_sound callEightRun callEight_at v hp (by trivial),?_⟩
  case' c => refine ⟨_,symRun_sound call16Run call16_at v hp (by trivial),?_⟩
  case' d => refine ⟨_,symRun_sound call24Run call24_at v hp (by trivial),?_⟩
  case' e => refine ⟨_,symRun_sound call32Run call32_at v hp (by trivial),?_⟩
  case' f => refine ⟨_,symRun_sound call40Run call40_at v hp (by trivial),?_⟩
  all_goals
    refine ⟨⟨rfl,g.sp,?_,g.leaf,g.chain,rfl,rfl,?_,?_,hx⟩,rfl,hm.trans ⟨?_,fun _ _ => rfl⟩⟩
    case refine_4 => intro r hr;cases r <;> simp [working] at hr <;> rfl
    · change v.getReg .x8 + 18446744073709551424#64 = _;rw [g.frame];rfl
    · change v.getReg .x8 + 18446744073709550896#64 = _;rw [g.frame];rfl
    · change v.getReg .x8 + 18446744073709551488#64 = _;rw [g.frame];rfl

theorem later {s u : MachineState} {p : Pos} {j : ℕ} {x : Node} {es : List Node}
    (a : Part) (h : CallerRegs s p j) (hj : j < 22) (he : 19 ≤ j → EndTable s es)
    (hu : After s u a.fromPC x) :
    Within keygenImage u (HT.walkM ask p 3 j es (a.last-a.first) a.first x)
      (73+226*(a.last-a.first)) (fun t y => After s t a.ret y) := by
  obtain ⟨v,hv,pv,xv,mv⟩ := copy_next (a:=a) h hu
  obtain ⟨t,ht,ct⟩ := next_call a h pv xv mv
  have hs : a.first < a.last := by cases a <;> decide
  have hw := invoke ct he (by cases a <;> decide) hj hs (by cases a <;> decide)
    (Nat.add_sub_of_le hs.le)
  exact (Within.prefix_steps (hv.trans ht) hw le_rfl le_rfl).weaken (by omega) (fun _ _ hh => hh)

theorem sparse {s : MachineState} {p : Pos} {j : ℕ} {x : Node} {es : List Node}
    (hp : s.pc = 0x1718) (h : CallerRegs s p j) (hx : (Horner.output s).Holds x)
    (hj : j < 22) (he : 19 ≤ j → EndTable s es) :
    Within keygenImage s (sparseM (HT.walkM ask p 3 j es) x) 9927
      (fun u y => After s u 0x1874 y.last) := by
  obtain ⟨v,hv,cv⟩ := first_call hp h hx
  have ha := Within.prefix_steps hv (invoke (n:=8) cv he (by decide) hj
    (by decide) (by decide) rfl) le_rfl le_rfl
  rw [sparseM]
  refine ha.bind (e:=8049) ?_
  intro u a au
  refine (later .b h hj he au).bind (e:=6168) ?_
  intro v b bv
  refine (later .c h hj he bv).bind (e:=4287) ?_
  intro w c cw
  refine (later .d h hj he cw).bind (e:=2406) ?_
  intro t d dt
  refine (later .e h hj he dt).bind (e:=525) ?_
  intro z e ez
  refine (later .f h hj he ez).bind (e:=0) ?_
  intro r y yr
  exact Within.ret _ yr

end KWalk

end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 28 instructions, 34 ordinary cycles. -/
def leafPrologueCode : List (BitVec 32) := [
  0xd3010113#32, 0x2c113423#32, 0x2c813023#32, 0x2a913c23#32, 0x2b213823#32,
  0x2b313423#32, 0x2b413023#32, 0x29513c23#32, 0x29613823#32, 0x29713423#32,
  0x29813023#32, 0x27913c23#32, 0x27a13823#32, 0x2d010413#32, 0x00050493#32,
  0x00000913#32, 0xfff00513#32, 0x00755993#32, 0x00c00513#32, 0x02a4f533#32,
  0x01600a13#32, 0x03450ab3#32, 0x00014b37#32, 0xd3040b93#32, 0x00014c37#32,
  0xe28c0c13#32, 0x08700c93#32, 0x19c0006f#32]

shrincs_block leafPrologueRun := symRun {noAlias := true} leafPrologueCode 0x169c#64 28

theorem leafPrologue_at : CodeAt keygenImage 0x169c#64 leafPrologueCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 12 instructions, 12 ordinary cycles. -/
def endStoreCode : List (BitVec 32) := [
  0xf4043503#32, 0xf4843583#32, 0xf5043603#32, 0x00391693#32, 0x00591913#32,
  0x40d906b3#32, 0x00db86b3#32, 0x00a6b023#32, 0x00b6b423#32, 0x00c6b823#32,
  0x000d0913#32, 0x134d0663#32]

shrincs_block endStoreRun := symRun {noAlias := true} endStoreCode 0x1874#64 12

theorem endStore_at : CodeAt keygenImage 0x1874#64 endStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 46 instructions, 46 ordinary cycles. -/
def leafPacketCode : List (BitVec 32) := [
  0x02f49493#32, 0x30648513#32, 0xef843583#32, 0xf0043603#32, 0xf0843683#32,
  0xf1043703#32, 0xf1843783#32, 0xf2043803#32, 0xf2843883#32, 0xf3043283#32,
  0xf3843303#32, 0xf4a43023#32, 0x02859513#32, 0xf4a43423#32, 0x0185d593#32,
  0x02861513#32, 0x00b56533#32, 0xf4a43823#32, 0x01865613#32, 0x02869693#32,
  0x00c6e633#32, 0x02971513#32, 0x00c56533#32, 0xf4a43c23#32, 0x01775713#32,
  0x02979513#32, 0x00e56533#32, 0xf6a43023#32, 0x0177d793#32, 0x02981813#32,
  0x00f86533#32, 0x02a89593#32, 0x00a5e533#32, 0xf6a43423#32, 0x0168d513#32,
  0x02a29593#32, 0x00a5e533#32, 0xf6a43823#32, 0x0162d513#32, 0x02a31313#32,
  0x00a36533#32, 0xf6a43c23#32, 0xf4040513#32, 0x04000593#32, 0xf8040613#32,
  0x00000293#32]

shrincs_block leafPacketRun := symRun {noAlias := true} leafPacketCode 0x19cc#64 46

theorem leafPacket_at : CodeAt keygenImage 0x19cc#64 leafPacketCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 16 instructions, 25 ordinary cycles. -/
def leafReduceCode : List (BitVec 32) := [
  0xf8043503#32, 0xf9043583#32, 0xf8843603#32, 0xf9843683#32, 0x08700713#32,
  0x02e5f5b3#32, 0x00859593#32, 0x03865793#32, 0x00f5e5b3#32, 0x02e6f6b3#32,
  0x00d585b3#32, 0x02e5f5b3#32, 0x00861613#32, 0x00865613#32, 0x03859593#32,
  0x00c5e5b3#32]

shrincs_block leafReduceRun := symRun {noAlias := true} leafReduceCode 0x1a88#64 16

theorem leafReduce_at : CodeAt keygenImage 0x1a88#64 leafReduceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 14 instructions, 14 ordinary cycles. -/
def leafReturnCode : List (BitVec 32) := [
  0x2c813083#32, 0x2c013403#32, 0x2b813483#32, 0x2b013903#32, 0x2a813983#32,
  0x2a013a03#32, 0x29813a83#32, 0x29013b03#32, 0x28813b83#32, 0x28013c03#32,
  0x27813c83#32, 0x27013d03#32, 0x2d010113#32, 0x00008067#32]

shrincs_block leafReturnRun := symRun {noAlias := true} leafReturnCode 0x1ac8#64 14

theorem leafReturn_at : CodeAt keygenImage 0x1ac8#64 leafReturnCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

namespace TopLeaf
open KWalk

def keep (s u : MachineState) :=
  ∀ a : Word, a.toNat < 16775648 ∨ 16776544 ≤ a.toNat → u.getMem a = s.getMem a

theorem keep_work {s u : MachineState} (h : Respects s u) : keep s u := by
  intro a ha
  apply h.mem a
  have ne (x : Word) (hx : 16775648 ≤ x.toNat ∧ x.toNat < 16776544) : a ≠ x :=
    fun e => by rw [e] at ha;omega
  exact ⟨by rcases ha with hp|hp;exact Or.inl hp;exact Or.inr (show 16775920 ≤ a.toNat by omega),
    ⟨ne _ (by decide),ne _ (by decide),ne _ (by decide)⟩,
    ne _ (by decide),ne _ (by decide),ne _ (by decide)⟩

structure Local (s u : MachineState) : Prop where
  mem : ∀ a : Word, a.toNat < 16775648 ∨ 16776640 ≤ a.toNat → u.getMem a = s.getMem a
  ra : u.getMem 16776632 = s.getReg .x1
  index : u.getMem 16776616 = s.getReg .x9
  left : u.getMem 16776608 = s.getReg .x18
  base : u.getMem 16776600 = s.getReg .x19
  inv : u.getMem 16776592 = s.getReg .x20
  limit : u.getMem 16776584 = s.getReg .x21
  first : u.getMem 16776576 = s.getReg .x22
  stop : u.getMem 16776568 = s.getReg .x23
  dest : u.getMem 16776560 = s.getReg .x24

theorem Local.move {s u v : MachineState} (h : Local s u) (k : keep u v) : Local s v :=
  ⟨fun a ha => (k a (by omega)).trans (h.mem _ ha),(k _ (by decide)).trans h.ra,
    (k _ (by decide)).trans h.index,(k _ (by decide)).trans h.left,(k _ (by decide)).trans h.base,
    (k _ (by decide)).trans h.inv,(k _ (by decide)).trans h.limit,(k _ (by decide)).trans h.first,
    (k _ (by decide)).trans h.stop,(k _ (by decide)).trans h.dest⟩

theorem Local.coeff {s u : MachineState} {co : List ℕ} (h : Local s u) (hc : CoeffAt s co) :
    CoeffAt u co := by
  refine ⟨hc.length,by rw [h.mem _ (by decide),hc.count],?_,hc.bounded⟩
  intro i hi
  have hb := hi.trans_le hc.length.2
  have z := hc.data i hi
  exact ⟨(h.mem _ (by rw [coeff_addr hb];omega)).trans z.low,
    (h.mem _ (by rw [coeff_mid hb];omega)).trans z.mid,
    by rw [h.mem _ (by rw [coeff_high hb];omega),z.high]⟩

def pos (g j : ℕ) := atLeaf origin 3 (12*g+j)
def nextPC (c : ℕ) : Word := if c=22 then 0x19cc else 0x18a4
def Ends (u : MachineState) (es : List Node) :=
  ∀ d, d < es.length → NodeAt u (endAddr KWalk.fp d) (es.getD d 0)

structure RowRegs (u : MachineState) (g j c : ℕ) : Prop where
  sp : u.getReg .x2 = KWalk.fp
  frame : u.getReg .x8 = 16776640
  leaf : u.getReg .x9 = BitVec.ofNat 64 (12*g+j)
  chain : u.getReg .x18 = BitVec.ofNat 64 c
  mask : u.getReg .x19 = Field.mask57
  stop : u.getReg .x20 = 22#64
  offset : u.getReg .x21 = BitVec.ofNat 64 (22*j)
  len : u.getReg .x22 = 81920
  table : u.getReg .x23 = KWalk.fp
  coeff : u.getReg .x24 = 81448
  modulus : u.getReg .x25 = 135#64

structure RowAt (s u : MachineState) (g j c : ℕ) (es : List Node) : Prop where
  pc : u.pc = nextPC c
  regs : RowRegs u g j c
  stack : Local s u
  ends : Ends u es

theorem leaf_ok {g j : ℕ} (hg : g < 35) (hj : j < S2769.grpLeaves 3 g) :
    12*g+j < 412 ∧ j < 12 ∧ HT.leaf (pos g j) 3 = 12*g+j := by
  have hi : 12*g+j < 412 := by have := (group_count g hg).2.2.2;omega
  exact ⟨hi,by rw [group_size] at hj;omega,(atLeaf_spec origin 3 _ (by decide) hi).1⟩

theorem offset_val {g j : ℕ} (hg : g < 35) (hj : j < S2769.grpLeaves 3 g) :
    rv64_remu (BitVec.ofNat 64 (12*g+j)) 12#64 * 22#64 = BitVec.ofNat 64 (22*j) := by
  have := leaf_ok hg hj
  simp only [BitVec.toNat_eq,BitVec.toNat_mul,rv64_remu_toNat _ _ (by decide : 12#64 ≠ 0),
    BitVec.toNat_ofNat]
  rw [show 12 % (2:ℕ)^64 = 12 by decide,show 22 % (2:ℕ)^64 = 22 by decide]
  rw [Nat.mod_eq_of_lt (by omega : 12*g+j < 2^64),show (12*g+j)%12 = j by omega,Nat.mul_comm j]

def save (s : MachineState) (a : Word) : Word :=
  if a = 16776544 then s.getReg .x26 else
  if a = 16776552 then s.getReg .x25 else
  if a = 16776560 then s.getReg .x24 else
  if a = 16776568 then s.getReg .x23 else
  if a = 16776576 then s.getReg .x22 else
  if a = 16776584 then s.getReg .x21 else
  if a = 16776592 then s.getReg .x20 else
  if a = 16776600 then s.getReg .x19 else
  if a = 16776608 then s.getReg .x18 else
  if a = 16776616 then s.getReg .x9 else
  if a = 16776624 then s.getReg .x8 else
  if a = 16776632 then s.getReg .x1 else
  s.getMem a

theorem save_all {s u : MachineState} (hm : ∀ a, u.getMem a = save s a) : Local s u := by
  constructor
  · intro a ha
    rw [hm,save]
    repeat' rw [if_neg (by intro e;subst a;exact absurd ha (by decide))]
  all_goals rw [hm];rfl

theorem save_local {s : MachineState} (hs : s.getReg .x2 = 16776640) :
    Local s (leafPrologueRun.res.toState s) := by
  apply save_all
  intro a
  simp only [Result.toState,SymState.toState_getMem,leafPrologueRun.res,memEval,Addr.eval,E.eval,hs]
  rfl

theorem prologue {s : MachineState} {seed : Seed} {g j : ℕ} {co : List ℕ} {xs : List Leaf}
    (hg : g < 35) (hj : j < S2769.grpLeaves 3 g) (h : LeafCall s seed g j co xs) :
    ∃ u, Steps keygenImage s 28 34 u ∧ RowAt s u g j 0 [] := by
  let u := leafPrologueRun.res.toState s
  have ho : leafPrologueRun.res.obligs s := by
    simp only [Result.obligs,leafPrologueRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    decide
  have hm : Local s u := save_local h.sp
  refine ⟨u,symRun_sound leafPrologueRun leafPrologue_at s h.pc ho,
    ⟨rfl,⟨?_,?_,h.arg,rfl,rfl,rfl,?_,rfl,?_,rfl,rfl⟩,hm,fun _ hi => False.elim (by simp at hi)⟩⟩
  · simp only [u,Result.toState,SymState.toState_getReg,leafPrologueRun.res,RegFile.get,E.eval,BinOp.eval,h.sp];rfl
  · simp only [u,Result.toState,SymState.toState_getReg,leafPrologueRun.res,RegFile.get,E.eval,h.sp]
  · simp only [u,Result.toState,SymState.toState_getReg,leafPrologueRun.res,RegFile.get,E.eval,BinOp.eval,h.arg]
    exact offset_val hg hj
  · simp only [u,Result.toState,SymState.toState_getReg,leafPrologueRun.res,RegFile.get,E.eval,BinOp.eval,h.sp];rfl

end TopLeaf

namespace TopLeaf
open KWalk

theorem RowRegs.move {s u : MachineState} {g j c : ℕ}
    (h : RowRegs s g j c) (k : Respects s u) : RowRegs u g j c :=
  ⟨(k.regs _ (by decide)).trans h.sp,(k.regs _ (by decide)).trans h.frame,
    (k.regs _ (by decide)).trans h.leaf,(k.regs _ (by decide)).trans h.chain,
    (k.regs _ (by decide)).trans h.mask,(k.regs _ (by decide)).trans h.stop,
    (k.regs _ (by decide)).trans h.offset,(k.regs _ (by decide)).trans h.len,
    (k.regs _ (by decide)).trans h.table,(k.regs _ (by decide)).trans h.coeff,
    (k.regs _ (by decide)).trans h.modulus⟩

theorem Ends.move {s u : MachineState} {es : List Node} (h : Ends s es)
    (hn : es.length ≤ 22) (k : Respects s u) : Ends u es := by
  intro i hi
  have eq (a : Word) (ha : 16775920 ≤ a.toNat ∧ a.toNat < 16776448) :=
    k.mem a ⟨Or.inr ha.1,away ha.2⟩
  rw [NodeAt,eq _ (by rw [ep_addr (by omega)];omega),eq _ (by rw [ep_mid (by omega)];omega),
    eq _ (by rw [ep_high (by omega)];omega)]
  exact h i hi

theorem untouched_end {a : Word} {c : ℕ} (hc : c < 22)
    (ha : a.toNat < 16775920+24*c ∨ 16776448 ≤ a.toNat) : untouched a (endAddr KWalk.fp c) := by
  refine ⟨?_,?_,?_⟩
  · intro e;rw [e,ep_addr hc] at ha;omega
  · intro e;rw [e,ep_mid hc] at ha;omega
  · intro e;rw [e,ep_high hc] at ha;omega

theorem Ends.append {s u : MachineState} {es : List Node} {c : ℕ} {x : Node}
    (h : Ends s es) (hn : es.length = c) (hc : c < 22)
    (hx : NodeAt u (endAddr KWalk.fp c) x)
    (hm : ∀ a, untouched a (endAddr KWalk.fp c) → u.getMem a = s.getMem a) :
    Ends u (es++[x]) := by
  subst c
  intro i hi
  rw [List.length_append,List.length_singleton] at hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
  · have eq (a : Word) (ha : a.toNat < 16775920+24*es.length) :=
      hm a (untouched_end hc (Or.inl ha))
    rw [NodeAt,eq _ (by rw [ep_addr (by omega)];omega),eq _ (by rw [ep_mid (by omega)];omega),
      eq _ (by rw [ep_high (by omega)];omega),List.getD_eq_getElem?_getD,List.getElem?_append_left lt]
    exact h i lt
  · simpa [List.getD_eq_getElem?_getD] using hx

def stored (s : MachineState) := endStoreRun.res.toState s

theorem store_end {s : MachineState} {g j c : ℕ}
    (hc : c < 22) (h : RowRegs s g j c) (a : Word) :
    (stored s).getMem a = storeNode s (endAddr KWalk.fp c) (loadNode s dst) a := by
  have hd : (s.getReg .x18).toNat = c := by
    rw [h.chain,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have he := end_offset hd hc.le
  simp only [stored,Result.toState,SymState.toState_getMem,endStoreRun.res,memEval,Addr.eval,
    E.eval,BinOp.eval,h.frame,h.table,show (3#64).toNat % 64 = 3 by rfl,
    show (5#64).toNat % 64 = 5 by rfl,he,show 0#64 = (0:Word) by rfl,add_zero]
  rfl

theorem end_step {s u : MachineState} {g j c : ℕ} {es : List Node} {x : Node}
    (hc : c < 22) (hl : es.length = c) (hp : u.pc = 0x1874)
    (h : RowRegs u g j c) (hz : Local s u) (he : Ends u es) (hx : NodeAt u dst x)
    (hn : u.getReg .x26 = BitVec.ofNat 64 (c+1)) :
    Steps keygenImage u 12 12 (stored u) ∧ RowAt s (stored u) g j (c+1) (es++[x]) := by
  have hd : (u.getReg .x18).toNat = c := by
    rw [h.chain,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have eq := end_offset hd hc.le
  have hv := ep_valid hc
  have ho : endStoreRun.res.obligs u := by
    simp only [Result.obligs,endStoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.frame,h.table,show (3#64).toNat % 64 = 3 by rfl,show (5#64).toNat % 64 = 5 by rfl,
      eq,show 0#64 = (0:Word) by rfl,add_zero]
    exact ⟨hv.2.2,hv.2.1,hv.1,by decide⟩
  obtain ⟨hy,hm⟩ := store_spec (store_end hc h) (show (loadNode u dst).Holds x from hx)
  have hk : keep u (stored u) := fun a ha => hm a (untouched_end hc (by omega))
  refine ⟨symRun_sound endStoreRun endStore_at u hp ho,⟨?_,
    ⟨h.sp,h.frame,h.leaf,hn,h.mask,h.stop,h.offset,h.len,h.table,h.coeff,h.modulus⟩,
    hz.move hk,he.append hl hc hy hm⟩⟩
  have hf : u.getReg .x26 = u.getReg .x20 ↔ c+1=22 := by
    rw [hn,h.stop,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  simp only [stored,Result.toState,SymState.toState_pc,endStoreRun.res,E.eval,CmpOp.eval,
    beq_iff_eq,hf,nextPC];rfl

end TopLeaf

namespace TopLeaf
open KWalk
open S2795.Scheme (seqM)

theorem one {s u : MachineState} {co : List ℕ} {g j c : ℕ} {es vs : List Node}
    (hg : g < 35) (hj : j < S2769.grpLeaves 3 g) (hc : c < 22) (hco : CoeffAt s co)
    (hl : vs.length = c) (h : RowAt s u g j c vs) (ht : 19 ≤ c → EndTable u es) :
    Within keygenImage u (chainM (pos g j) 3 co [] es c) 11977
      (fun v a => RowAt s v g j (c+1) (vs++[a.last])) := by
  have z := h.regs
  obtain ⟨v,k,b,hv,hk,hb,pv,nv,xv,gv,mv⟩ := Horner.run hg hj hc (h.stack.coeff hco)
    (h.pc.trans (if_neg hc.ne)) z.mask z.modulus z.len z.coeff z.offset z.chain
  have zv : RowRegs v g j c :=
    ⟨(gv _ (by decide)).trans z.sp,(gv _ (by decide)).trans z.frame,
      (gv _ (by decide)).trans z.leaf,(gv _ (by decide)).trans z.chain,
      (gv _ (by decide)).trans z.mask,(gv _ (by decide)).trans z.stop,
      (gv _ (by decide)).trans z.offset,(gv _ (by decide)).trans z.len,
      (gv _ (by decide)).trans z.table,(gv _ (by decide)).trans z.coeff,
      (gv _ (by decide)).trans z.modulus⟩
  have ht' (q : 19 ≤ c) : EndTable v es :=
    Keep.table (s:=u) (fun a _ _ => congrFun mv a) (ht q)
  have he : Ends v vs := by
    intro d hd;unfold NodeAt MachineState.getMem;rw [mv];exact h.ends d hd
  have hz := h.stack.move (v:=v) (fun a _ => congrFun mv a)
  have hr : CallerRegs v (pos g j) c := by
    refine ⟨zv.sp,zv.frame,?_,?_⟩
    · have hi := leaf_ok hg hj
      rw [zv.leaf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),hi.2.2]
    · rw [zv.chain,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have hd := sparse pv hr xv hc ht'
  have ha := Within.prefix_steps hv hd (hk.trans (by decide : 1513 ≤ 2038)) hb
  simp only [chainM,↓reduceIte]
  refine ha.suffix_steps (e:=12)
    (Q:=fun v a => RowAt s v g j (c+1) (vs++[a.last])) ?_
  intro w a hw
  have keep := hw.kept
  have hw26 := (hw.kept.regs _ (by decide)).trans nv
  obtain ⟨ht,ct⟩ := end_step hc hl hw.pc (zv.move keep) (hz.move (keep_work keep))
    (he.move (by omega) keep) hw.out hw26
  exact ⟨_,_,_,ht,le_rfl,le_rfl,ct⟩

def Ready (c n : ℕ) (vs es : List Node) :=
  c+n ≤ 19 ∨ (19 ≤ c ∧ es.length = 19 ∧ ∀ d, d < 19 → vs.getD d 0 = es.getD d 0)

theorem Ready.snoc {c n : ℕ} {vs es : List Node}
    (h : Ready c (n+1) vs es) (hl : vs.length = c) (x : Node) :
    Ready (c+1) n (vs++[x]) es := by
  rcases h with le|⟨h1,h2,h3⟩
  · exact Or.inl (by omega)
  · refine Or.inr ⟨by omega,h2,?_⟩
    intro d hd
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega)]
    exact h3 d hd

theorem batch {s : MachineState} {co : List ℕ} {g j : ℕ} {es : List Node}
    (hg : g < 35) (hj : j < S2769.grpLeaves 3 g) (hco : CoeffAt s co)
    (n c : ℕ) {u : MachineState} {vs : List Node} (hn : c+n ≤ 22) (hl : vs.length = c)
    (h : RowAt s u g j c vs) (he : Ready c n vs es) :
    Within keygenImage u (seqM (chainM (pos g j) 3 co [] es) n c) (n*11977)
      (fun v ys => ys.length = n ∧ RowAt s v g j (c+n) (vs++ys.map Chain.last)) := by
  induction n generalizing c u vs with
  | zero =>
    rw [seqM,Nat.zero_mul]
    exact Within.ret [] ⟨rfl,by simpa using h⟩
  | succ n ih =>
    have ht : 19 ≤ c → EndTable u es := by
      intro hc
      rcases he with le|⟨_,h1,h2⟩
      · omega
      · exact ⟨h1,fun i hi => by rw [← h2 i hi];exact h.ends _ (by omega)⟩
    rw [seqM,Nat.succ_mul,Nat.add_comm (n*11977)]
    refine (one hg hj (by omega) hco hl h ht).bind ?_
    intro v a hv
    have hr := ih (c+1) (by omega) (by simp [hl]) hv (he.snoc hl a.last)
    have hm := hr.map (List.cons a)
      (Q:=fun w ys => ys.length = n+1 ∧ RowAt s w g j (c+(n+1)) (vs++ys.map Chain.last))
      (by
        rintro w ys ⟨len,k⟩
        refine ⟨by simp [len],?_⟩
        simpa only [List.map_cons,List.append_assoc,List.singleton_append,
          show c+1+n=c+(n+1) by omega] using k)
    rwa [map_eq_bind_pure_comp] at hm

def Runs (co : List ℕ) (g j : ℕ) := do
  let xs ← seqM (chainM (pos g j) 3 co [] []) 19 0
  let ts ← seqM (chainM (pos g j) 3 co [] (xs.map Chain.last)) 3 19
  pure (xs,ts)

structure AllChains (s u : MachineState) (g j : ℕ) (xs ts : List Chain) : Prop where
  first : xs.length = 19
  last : ts.length = 3
  row : RowAt s u g j 22 (xs.map Chain.last ++ ts.map Chain.last)

theorem run_chains {s : MachineState} {seed : Seed} {g j : ℕ} {co : List ℕ} {xs : List Leaf}
    (hg : g < 35) (hj : j < S2769.grpLeaves 3 g) (h : LeafCall s seed g j co xs) :
    Within keygenImage s (Runs co g j) (34 + (19*11977 + 3*11977))
      (fun v pair => AllChains s v g j pair.1 pair.2) := by
  obtain ⟨u,hu,cu⟩ := prologue hg hj h
  refine Within.prefix_steps hu ?_ (by decide) le_rfl
  have a := batch (es:=[]) hg hj h.coeff 19 0 (by decide) rfl cu (Or.inl le_rfl)
  unfold Runs
  refine a.bind ?_
  rintro v ys ⟨hy,hv⟩
  simp only [List.nil_append] at hv
  have ht : (ys.map Chain.last).length = 19 := by rw [List.length_map,hy]
  have b := batch (es:=ys.map Chain.last) hg hj h.coeff 3 19 le_rfl ht hv
    (Or.inr ⟨le_rfl,ht,fun _ _ => rfl⟩)
  refine b.bind (e:=0) ?_
  rintro w ts ⟨hs,hw⟩
  exact Within.ret _ ⟨hy,hs,hw⟩

end TopLeaf

end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

namespace TopLeaf
open KWalk

def head (s : MachineState) := (s.getReg .x9 <<< 47) + 774#64
def packet (s : MachineState) := foldWords (head s) 0
  (loadNode s (endAddr KWalk.fp 19)) (loadNode s (endAddr KWalk.fp 20))
  (loadNode s (endAddr KWalk.fp 21))

theorem endpoint {s u : MachineState} {g j : ℕ} {xs ts : List Chain}
    (h : AllChains s u g j xs ts) (i : ℕ) (hi : i < 3) :
    (loadNode u (endAddr KWalk.fp (19+i))).Holds ((ts.map Chain.last).getD i 0) := by
  have h1 : (xs.map Chain.last).length = 19 := by simp [h.first]
  have h2 : (ts.map Chain.last).length = 3 := by simp [h.last]
  have he := h.row.ends (19+i) (by rw [List.length_append,h1,h2];omega)
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),h1,
    show 19+i-19 = i by omega] at he
  exact he

theorem packet_value {s u : MachineState} {g j : ℕ} {xs ts : List Chain}
    (hg : g < 35) (hj : j < S2769.grpLeaves 3 g) (h : AllChains s u g j xs ts) :
    S2795.Wire.packWords 8 (packet u) = HT.leafBlock (pos g j) 3 (ts.map Chain.last) := by
  have H := leaf_ok hg hj
  unfold packet HT.leafBlock
  apply fold_block (endpoint h 0 (by decide)) (endpoint h 1 (by decide))
    (endpoint h 2 (by decide)) (by decide)
  rw [head,h.row.regs.leaf,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    BitVec.toNat_ofNat,show (774#64).toNat = 774 by rfl,HT.tree_top,H.2.2,
    show (0:Word).toNat = 0 by rfl]
  omega

def sending (s : MachineState) := leafPacketRun.res.toState s

theorem packet_store {s : MachineState} (hf : s.getReg .x8 = 16776640) (a : Word) :
    (sending s).getMem a = storeBlock s dst (packet s) a := by
  simp only [sending,Result.toState,SymState.toState_getMem,leafPacketRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,hf,storeBlock,packet,foldWords]
  rw [BitVec.or_comm (mix40 _ _),show (0:Word) = 0#64 by rfl,BitVec.or_zero]
  rfl

structure Hashed (s u : MachineState) (ans : Answer) : Prop where
  pc : u.pc = 0x1a88
  sp : u.getReg .x2 = KWalk.fp
  frame : u.getReg .x8 = 16776640
  stack : Local s u
  a0 : u.getMem 16776512 = ans.extractLsb' 0 64
  a1 : u.getMem 16776520 = b ans
  a2 : u.getMem 16776528 = c ans
  a3 : u.getMem 16776536 = d ans

theorem hash_leaf {s u : MachineState} {g j : ℕ} {xs ts : List Chain}
    (hg : g < 35) (hj : j < S2769.grpLeaves 3 g) (h : AllChains s u g j xs ts) :
    Within keygenImage u (ask (HT.leafBlock (pos g j) 3 (ts.map Chain.last))) 176 (Hashed s) := by
  have hf := h.row.regs.frame
  have hp := h.row.pc.trans (if_pos rfl)
  have ho : leafPacketRun.res.obligs u := by
    simp only [Result.obligs,leafPacketRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf]
    decide
  have step : Steps keygenImage u 46 46 (sending u) :=
    symRun_sound leafPacketRun leafPacket_at u hp ho
  have h₁ : (sending u).getReg .x10 = dst := by
    simp only [sending,Result.toState,SymState.toState_getReg,leafPacketRun.res,RegFile.get,
      E.eval,BinOp.eval,hf];rfl
  have h₂ : (sending u).getReg .x11 = 64 := rfl
  have h₃ : (sending u).getReg .x12 = src := by
    simp only [sending,Result.toState,SymState.toState_getReg,leafPacketRun.res,RegFile.get,
      E.eval,BinOp.eval,hf];rfl
  have h₅ : (sending u).getReg .x5 = 0 := rfl
  have hm := packet_store hf
  have hv : hashArgumentsValid (sending u) = true := by
    apply hashArgumentsValid_of _ _ _ 1 h₁ h₂ h₃ (by decide) <;> decide
  have hx : hashInput (sending u) = asQuery (HT.leafBlock (pos g j) 3 (ts.map Chain.last)) := by
    rw [read_block hm _ _ h₁ h₂,packet_value hg hj h] <;> decide
  have he : fetch keygenImage (sending u) = some (.base .ECALL) := by
    unfold fetch;rw [show (sending u).pc = 0x1a84 from rfl];rfl
  refine (SimRun.steps_then step (SimRun.of_hash he h₅ hv hx)).conseq (by decide) ?_
  rintro v ans cost ⟨fee,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (sending u) ans
  rw [h₃] at hw
  have safe : keep u (writeHash (sending u) ans) := by
    intro a ha
    rw [writeHash_getMem_ne,hm,storeBlock]
    · repeat' rw [if_neg (by intro e;subst a;exact absurd ha (by decide))]
    all_goals rw [h₃];intro e;subst a;exact absurd ha (by decide)
  have hr := writeHash_getReg (sending u) ans
  exact ⟨⟨(writeHash_pc _ _).trans rfl,(hr _).trans h.row.regs.sp,(hr _).trans hf,
    h.row.stack.move safe,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2⟩,le_rfl⟩

end TopLeaf


namespace TopLeaf
open KWalk

structure Returning (s u : MachineState) (x : Node) : Prop where
  pc : u.pc = 0x1ac8
  sp : u.getReg .x2 = KWalk.fp
  stack : Local s u
  node : (nodeRegs u).Holds x

theorem merkle_leaf {s u : MachineState} {ans : Answer} (h : Hashed s u ans) :
    ∃ v, Steps keygenImage u 16 25 v ∧ Returning s v (reduce merkleRadix ans) := by
  let v := leafReduceRun.res.toState u
  have ho : leafReduceRun.res.obligs u := by
    simp only [Result.obligs,leafReduceRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
    decide
  have hv := symRun_sound leafReduceRun leafReduce_at u h.pc ho
  have hm : v.getReg .x11 = (merkleHigh ans <<< 56) ||| (b ans &&& 0x00ffffffffffffff) := by
    simp only [v,Result.toState,SymState.toState_getReg,leafReduceRun.res,RegFile.get,E.eval,
      BinOp.eval,h.frame,show (16776640:Word)+18446744073709551496#64 = 16776520 by rfl,
      show (16776640:Word)+18446744073709551504#64 = 16776528 by rfl,
      show (16776640:Word)+18446744073709551512#64 = 16776536 by rfl,
      h.a1,h.a2,h.a3,show (8#64).toNat % 64 = 8 from rfl,show (56#64).toNat % 64 = 56 from rfl,
      show 135#64 = (135:Word) from rfl,merge_prefix,mask_mid]
    rfl
  have hl : v.getReg .x10 = ans.extractLsb' 0 64 := by
    simp only [v,Result.toState,SymState.toState_getReg,leafReduceRun.res,RegFile.get,E.eval,h.frame]
    exact h.a0
  refine ⟨v,hv,⟨rfl,h.sp,h.stack.move (fun _ _ => rfl),?_,show (0:Word).toNat < 2 by decide⟩⟩
  change registers (v.getReg .x10) (v.getReg .x11) 0 = _
  rw [hl,hm,BitVec.or_comm];exact merkle ans

theorem leaf_return {s u : MachineState} {seed : Seed} {g j : ℕ} {co : List ℕ} {xs : List Leaf}
    {leaf : Leaf} (h : LeafCall s seed g j co xs) (hl : xs.length ≤ 412)
    (z : Returning s u leaf.node) :
    ∃ v, Steps keygenImage u 14 14 v ∧ RowDone v seed g j co xs leaf := by
  let v := leafReturnRun.res.toState u
  have ho : leafReturnRun.res.obligs u := by
    simp only [Result.obligs,leafReturnRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,z.sp]
    decide
  have hv := symRun_sound leafReturnRun leafReturn_at u z.pc ho
  have frame : Local s v := z.stack.move (fun _ _ => rfl)
  have outside : preserveCoeff s v := by
    intro a ha;exact frame.mem _ (by unfold outsideCoeff at ha;omega)
  obtain ⟨stable,leaves⟩ := outside.shell h.stable h.leaves hl
  have sp : v.getReg .x2 = 16776640 := by
    simp only [v,Result.toState,SymState.toState_getReg,leafReturnRun.res,RegFile.get,E.eval,BinOp.eval,z.sp];rfl
  have ra : v.getReg .x1 = s.getReg .x1 := by
    simp only [v,Result.toState,SymState.toState_getReg,leafReturnRun.res,RegFile.get,E.eval,z.sp]
    exact z.stack.ra
  have pc : v.pc = 0x126c := by
    change v.getReg .x1 &&& ~~~1#64 = _
    rw [ra,h.ret];rfl
  refine ⟨v,hv,⟨⟨sp,⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,stable,frame.coeff h.coeff,?_,?_⟩,pc,leaves,?_⟩⟩
  all_goals try simp only [v,Result.toState,SymState.toState_getReg,leafReturnRun.res,RegFile.get,E.eval,z.sp]
  · exact z.stack.left.trans h.group.left
  · exact z.stack.base.trans h.group.base
  · exact z.stack.inv.trans h.group.inv
  · exact z.stack.limit.trans h.group.limit
  · exact z.stack.first.trans h.group.start
  · exact z.stack.stop.trans h.group.stop
  · exact z.stack.index.trans h.index
  · exact z.stack.dest.trans h.dest
  · exact z.node

end TopLeaf


namespace TopLeaf

def finalNode (p : Pos) (pair : List Chain × List Chain) : OracleComp HashSpec Leaf := do
  let ans ← ask (HT.leafBlock p 3 (pair.2.map Chain.last))
  pure ⟨reduce merkleRadix ans,pair.1 ++ pair.2⟩

theorem program (g j : ℕ) (co : List ℕ) :
    leafProgram co g j = (Runs co g j >>= finalNode (pos g j)) := by
  simp only [leafProgram,buildLeafM,Runs,bind_assoc,pure_bind,finalNode,pos,
    show L 3-3 = 19 from rfl]

theorem build_spec : BuildSpec 263743 := by
  intro s seed g j co xs hg hj hl h
  have len : xs.length ≤ 412 := by have := (leaf_ok hg hj).1;omega
  rw [program]
  refine (run_chains hg hj h).bind (e:=215) ?_
  rintro u ⟨as,ts⟩ hc
  unfold finalNode
  refine (hash_leaf hg hj hc).bind (e:=39) ?_
  intro v ans hv
  obtain ⟨w,hw,cw⟩ := merkle_leaf hv
  let leaf : Leaf := ⟨reduce merkleRadix ans,as++ts⟩
  obtain ⟨z,hz,cz⟩ := leaf_return (leaf:=leaf) h len cw
  exact Within.prefix_steps (hw.trans hz) (Within.ret _ cz) (by decide : 16+14 ≤ 39) le_rfl

end TopLeaf

/-- All 35 groups and 412 leaves, including PRF generation, field
arithmetic, every walk, the final leaf compression and the stores. -/
theorem leaves_verified : LeafSpec 115095431 :=
  leaf_spec coeff_spec TopLeaf.build_spec

theorem keygen_of_search {d : ℕ} (hs : SearchSpec d)
    (bound : 115095431 + d + 217 < CYCLE_LIMIT) (sk : SecretKey) : Body .keygen sk :=
  keygen_body leaves_verified hs bound sk

end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
