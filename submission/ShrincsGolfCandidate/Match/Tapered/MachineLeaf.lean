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
