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
