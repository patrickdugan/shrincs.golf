import ShrincsGolfCandidate.Match.Tapered.MachineFts

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace CarryWord
open Routing Limbs Contest RingWalk FtsVerify Levels

/- Generic high multiplication and subtraction adapted from Match.Machine.UOne. -/
theorem mulhu_toNat (a b : Word) :
    (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold rv64_mulhu
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have ha128 : a.toNat < 2 ^ 128 := lt_trans a.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hb128 : b.toNat < 2 ^ 128 := lt_trans b.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  rw [Nat.mod_eq_of_lt ha128, Nat.mod_eq_of_lt hb128]
  have h1 : a.toNat * b.toNat < 2 ^ 128 := by
    have ha := a.isLt; have hb := b.isLt
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    rw [h128]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  rw [Nat.mod_eq_of_lt h1]
  have h2 : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  exact Nat.mod_eq_of_lt h2

theorem sub128_eq {X P R : Nat} (hPR : P + R = X) (hR : R < 2 ^ 128) :
    let w0 := BitVec.ofNat 64 (X % 2 ^ 64)
    let w1 := BitVec.ofNat 64 ((X / 2 ^ 64) % 2 ^ 64)
    let p0 := BitVec.ofNat 64 (P % 2 ^ 64)
    let p1 := BitVec.ofNat 64 ((P / 2 ^ 64) % 2 ^ 64)
    let b  : Word := if w0.ult p0 = true then 1 else 0
    w0 - p0 = BitVec.ofNat 64 (R % 2 ^ 64) ∧
    w1 - p1 - b = BitVec.ofNat 64 (R / 2 ^ 64) := by
  intro w0 w1 p0 p1 b
  have hXlo : X % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64) % 2 ^ 64 := by rw [← hPR, Nat.add_mod]
  have hXhi : (X / 2 ^ 64) % 2 ^ 64 = ((P / 2 ^ 64) % 2 ^ 64 + R / 2 ^ 64 +
      (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64) % 2 ^ 64 := by
    have hP := (Nat.div_add_mod P (2 ^ 64)).symm
    have hR' := (Nat.div_add_mod R (2 ^ 64)).symm
    have hsum : X = 2 ^ 64 * (P / 2 ^ 64 + R / 2 ^ 64) + (P % 2 ^ 64 + R % 2 ^ 64) := by
      rw [← hPR]; linarith
    rw [hsum, Nat.mul_add_div (by positivity : 0 < 2 ^ 64)]
    rw [show P / 2 ^ 64 + R / 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64 =
        P / 2 ^ 64 + (R / 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64) by ring]
    rw [Nat.add_mod, Nat.add_mod ((P / 2 ^ 64) % 2 ^ 64)]
    simp [Nat.add_assoc]
  have hw0 : w0.toNat = X % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hw1 : w1.toNat = (X / 2 ^ 64) % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hp0 : p0.toNat = P % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hp1 : p1.toNat = (P / 2 ^ 64) % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hRhi : R / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  have hPlt : P % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hRlt : R % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hlo : w0 - p0 = BitVec.ofNat 64 (R % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hw0, hp0, bv_ofNat_toNat_of_lt hRlt, hXlo]
    by_cases hc : P % 2 ^ 64 + R % 2 ^ 64 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hc]
      have : 2 ^ 64 - P % 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64) = R % 2 ^ 64 + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hRlt]
    · have hsub : (P % 2 ^ 64 + R % 2 ^ 64) % 2 ^ 64 = P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64 := by
        have hlt2 : P % 2 ^ 64 + R % 2 ^ 64 < 2 * 2 ^ 64 := by omega
        have h1 : P % 2 ^ 64 + R % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) + 2 ^ 64 := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      have : 2 ^ 64 - P % 2 ^ 64 + (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) = R % 2 ^ 64 := by omega
      rw [this, Nat.mod_eq_of_lt hRlt]
  have hb_eq : b.toNat = (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64 := by
    simp only [b, BitVec.ult, hw0, hp0, hXlo]
    by_cases hc : P % 2 ^ 64 + R % 2 ^ 64 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc]
      have hnot : ¬ (P % 2 ^ 64 + R % 2 ^ 64 < P % 2 ^ 64) := by omega
      rw [decide_eq_false hnot]; rfl
    · have hdiv1 : (P % 2 ^ 64 + R % 2 ^ 64) / 2 ^ 64 = 1 := by
        have h1 : P % 2 ^ 64 + R % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) + 1 * 2 ^ 64 := by omega
        rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod1 : (P % 2 ^ 64 + R % 2 ^ 64) % 2 ^ 64 = P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64 := by
        have h1 : P % 2 ^ 64 + R % 2 ^ 64 = (P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) + 2 ^ 64 := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv1, hmod1]
      have hlt' : P % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64 < P % 2 ^ 64 := by omega
      rw [decide_eq_true hlt']; rfl
  refine ⟨hlo, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt hRhi]
  have hw1_eq : w1 = p1 + BitVec.ofNat 64 (R / 2 ^ 64) + b := by
    apply BitVec.eq_of_toNat_eq
    rw [hw1, hXhi, BitVec.toNat_add, BitVec.toNat_add, hp1, bv_ofNat_toNat_of_lt hRhi, hb_eq]
    rw [Nat.mod_add_mod]
  rw [hw1_eq]
  have hcancel : p1 + BitVec.ofNat 64 (R / 2 ^ 64) + b - p1 - b = BitVec.ofNat 64 (R / 2 ^ 64) := by
    abel
  rw [hcancel, bv_ofNat_toNat_of_lt hRhi]

def input (x : Answer) := x.toNat % 2^144
def inverse (l : ℕ) := 2^160 / NX l
def approx (l n : ℕ) := n / 2^80 * inverse l / 2^80

theorem nx_bounds (l : ℕ) (hl : l < 4) :
    0 < NX l ∧ 2 * NX l < 2^128 ∧ inverse l < 2^64 ∧ 0 < CT l ∧ CT l < 2^64 := by
  interval_cases l <;> decide

/-- The reciprocal estimate never overshoots, and needs at most one
correction for every 144-bit input, even above the rejection threshold. -/
theorem approximation (l n : ℕ) (hl : l < 4) (hn : n < 2^144) :
    approx l n * NX l ≤ n ∧ n < approx l n * NX l + 2 * NX l ∧ approx l n < 2^33 := by
  interval_cases l <;> norm_num [approx,inverse,NX] <;> omega

def wordQ (l : ℕ) (x : Answer) :=
  rv64_mulhu (BitVec.ofNat 64 (inverse l)) ((c x <<< 48) ||| (b x >>> 16)) >>> 16

theorem upper_input (x : Answer) :
    ((c x <<< 48) ||| (b x >>> 16)).toNat = input x / 2^80 := by
  have hh : (b x >>> 16).toNat < 2^48 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];have := (b x).isLt;omega
  rw [BitVec.or_comm,concatenate _ _ 48 16 rfl hh,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,input,input_value,highWord,bv_shl_shr_toNat _ _ (by decide)]
  have := (lowWord x).isLt
  have := (b x).isLt
  omega

theorem wordQ_spec (l : ℕ) (hl : l < 4) (x : Answer) :
    (wordQ l x).toNat = approx l (input x) := by
  rw [wordQ,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,mulhu_toNat,
    bv_ofNat_toNat_of_lt (nx_bounds l hl).2.2.1,upper_input,Nat.mul_comm,
    Nat.div_div_eq_div_mul,← pow_add]
  rfl

def lo64 (n : ℕ) := BitVec.ofNat 64 (n % 2^64)
def hi64 (n : ℕ) := BitVec.ofNat 64 (n / 2^64 % 2^64)
def borrow (a b : Word) : Word := if a.ult b then 1 else 0

theorem lo_nat (n : ℕ) : (lo64 n).toNat = n % 2^64 :=
  bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))

theorem hi_nat (n : ℕ) : (hi64 n).toNat = n / 2^64 % 2^64 :=
  bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))

theorem input_words (x : Answer) : lo64 (input x) = lowWord x ∧ hi64 (input x) = b x := by
  rw [input,input_value,BitVec.toNat_eq,lo_nat,BitVec.toNat_eq (x := hi64 _),hi_nat]
  have := (lowWord x).isLt
  have := (b x).isLt
  omega

theorem mul128 (q : Word) (n : ℕ) (hn : n < 2^128) :
    q * lo64 n = lo64 (q.toNat * n) ∧
    rv64_mulhu q (lo64 n) + q * hi64 n = hi64 (q.toNat * n) := by
  constructor
  · rw [BitVec.toNat_eq,BitVec.toNat_mul,lo_nat,lo_nat,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod]
  · rw [BitVec.toNat_eq,BitVec.toNat_add,mulhu_toNat,BitVec.toNat_mul,lo_nat,hi_nat,hi_nat,
      Nat.mod_eq_of_lt (show n / 2^64 < 2^64 by omega)]
    have hs : q.toNat * n = q.toNat * (n % 2^64) + (q.toNat * (n / 2^64)) * 2^64 := by
      rw [Nat.mul_assoc,← Nat.mul_add,show n % 2^64 + n / 2^64 * 2^64 = n by omega]
    rw [hs,Nat.add_mul_div_right _ _ (by decide),Nat.add_mod, Nat.mod_mod,← Nat.add_mod]

theorem diff128 {n p r : ℕ} (h : p+r=n) (hr : r < 2^128) :
    lo64 n - lo64 p = lo64 r ∧ hi64 n - hi64 p - borrow (lo64 n) (lo64 p) = hi64 r := by
  have hd := sub128_eq h hr
  unfold hi64
  rw [Nat.mod_eq_of_lt (show r / 2^64 < 2^64 by omega)]
  exact hd

def residual (l : ℕ) (x : Answer) := input x - approx l (input x) * NX l

theorem residual_spec (l : ℕ) (hl : l < 4) (x : Answer) :
    approx l (input x) * NX l + residual l x = input x ∧
      residual l x < 2 * NX l ∧ residual l x < 2^128 := by
  have := (nx_bounds l hl).2.1
  obtain ⟨ha,hb,_⟩ := approximation l (input x) hl (Nat.mod_lt _ (by decide))
  unfold residual
  omega

theorem first_subtraction (l : ℕ) (hl : l < 4) (x : Answer) :
    let q := wordQ l x
    let m := q * lo64 (NX l)
    lowWord x - m = lo64 (residual l x) ∧
    b x - (rv64_mulhu q (lo64 (NX l)) + q * hi64 (NX l)) - borrow (lowWord x) m =
      hi64 (residual l x) := by
  obtain ⟨he,_,hr⟩ := residual_spec l hl x
  have h := diff128 he hr
  rw [(input_words x).1,(input_words x).2] at h
  obtain ⟨h₁,h₂⟩ := mul128 (wordQ l x) (NX l) (by have := (nx_bounds l hl).2.1;omega)
  rw [wordQ_spec l hl] at h₁ h₂
  dsimp only
  rw [h₁,h₂]
  exact h

def adjust (r n : ℕ) : ℕ := if r < n then 0 else 1
def takeWord (r n : ℕ) : Word := if r < n then 1 else 0
def corrected (r n : ℕ) := if r < n then r else r-n

theorem adjust_bit (r n : ℕ) :
    takeWord r n ^^^ 1#64 = BitVec.ofNat 64 (adjust r n) := by
  unfold takeWord adjust
  split <;> rfl

theorem compare_high {r n : ℕ} (hr : r < 2^128) (hn : n < 2^128)
    (he : hi64 r ≠ hi64 n) :
    borrow (hi64 r) (hi64 n) = takeWord r n := by
  have he' : (hi64 r).toNat ≠ (hi64 n).toNat := fun h => he (BitVec.eq_of_toNat_eq h)
  rw [hi_nat,hi_nat] at he'
  simp only [borrow,takeWord,BitVec.ult_iff_toNat_lt,hi_nat]
  split_ifs <;> first | rfl | omega

theorem compare_low {r n : ℕ} (hr : r < 2^128) (hn : n < 2^128)
    (he : hi64 r = hi64 n) :
    borrow (lo64 r) (lo64 n) = takeWord r n := by
  rw [BitVec.toNat_eq,hi_nat,hi_nat] at he
  simp only [borrow,takeWord,BitVec.ult_iff_toNat_lt,lo_nat]
  split_ifs <;> first | rfl | omega

theorem second_subtraction {r n : ℕ} (hr : r < 2^128) :
    let m := -(BitVec.ofNat 64 (adjust r n))
    lo64 r - (m &&& lo64 n) = lo64 (corrected r n) ∧
    hi64 r - (m &&& hi64 n) - borrow (lo64 r) (m &&& lo64 n) = hi64 (corrected r n) := by
  dsimp only
  unfold adjust corrected
  split
  · have hz : borrow (lo64 r) 0#64 = 0 := by
      simp [borrow,BitVec.ult_iff_toNat_lt]
    rw [show -(BitVec.ofNat 64 0) = 0#64 by rfl,BitVec.zero_and,BitVec.zero_and,hz]
    simp
  · rw [show -(BitVec.ofNat 64 1) = BitVec.allOnes 64 by rfl,BitVec.allOnes_and,BitVec.allOnes_and]
    exact diff128 (by omega) (by omega)

theorem division_result (l : ℕ) (hl : l < 4) (x : Answer) :
    let n := NX l
    let r := residual l x
    approx l (input x) + adjust r n = input x / n ∧
    corrected r n = input x % n := by
  intro n r
  obtain ⟨he,hb,_⟩ := residual_spec l hl x
  have ht : approx l (input x) * n + r = input x := he
  have hh : r < 2*n := hb
  have hp : 0 < n := (nx_bounds l hl).1
  have hm : (approx l (input x) + adjust r n) * n + corrected r n = input x := by
    unfold adjust corrected
    split
    · simpa using ht
    · rw [Nat.succ_mul];omega
  have small : corrected r n < n := by unfold corrected;split <;> omega
  generalize approx l (input x)+adjust r n = q at *
  have hd : input x / n = q := by
    exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul];omega)
  refine ⟨hd.symm,?_⟩
  have hv := Nat.div_add_mod (input x) n
  rw [hd,Nat.mul_comm] at hv
  omega

theorem quotient_word (l : ℕ) (hl : l < 4) (x : Answer) :
    (BitVec.ofNat 64 (adjust (residual l x) (NX l)) + wordQ l x).toNat = input x / NX l := by
  have hq := (approximation l (input x) hl (Nat.mod_lt _ (by decide))).2.2
  have ht : adjust (residual l x) (NX l) ≤ 1 := by unfold adjust;split <;> decide
  rw [BitVec.toNat_add,wordQ_spec l hl,BitVec.toNat_ofNat]
  have := (division_result l hl x).1
  omega

def nxPtr (l : ℕ) := BitVec.ofNat 64 (16324384 + 16*l)
def inversePtr (l : ℕ) := cell 16320896 l
def ctPtr (l : ℕ) := cell 16320928 l

structure Constants (s : MachineState) (l : ℕ) : Prop where
  inv : s.getMem (inversePtr l) = BitVec.ofNat 64 (inverse l)
  ct : s.getMem (ctPtr l) = BitVec.ofNat 64 (CT l)
  lo : s.getMem (nxPtr l) = lo64 (NX l)
  hi : s.getMem (nxPtr l+8#64) = hi64 (NX l)

theorem constants (l : ℕ) (hl : l < 4) : Constants Caller.verifier.loaded l := by
  constructor
  · apply image_word .verifier (10+l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
    interval_cases l <;> decide +kernel
  · apply image_word .verifier (14+l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
    interval_cases l <;> decide +kernel
  · apply image_word .verifier (446+2*l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
    interval_cases l <;> decide +kernel
  · apply image_word .verifier (447+2*l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
    interval_cases l <;> decide +kernel

theorem Constants.keep {s u : MachineState} {l : ℕ} (h : Constants s l) (hl : l < 4)
    (hm : ∀ p : Word, 16320816 ≤ p.toNat → u.getMem p = s.getMem p) :
    Constants u l := by
  constructor
  · rw [hm _ (by interval_cases l <;> decide),h.inv]
  · rw [hm _ (by interval_cases l <;> decide),h.ct]
  · rw [hm _ (by interval_cases l <;> decide),h.lo]
  · rw [hm _ (by interval_cases l <;> decide),h.hi]

theorem constants_setup (i : Input candidate.sizes .verify) (l : ℕ) (hl : l < 4) :
    Constants (setup .verify (bodyStart .verify i)) l :=
  (constants l hl).keep hl (setup_data .verifier i)

structure Start (s : MachineState) (l : ℕ) (x : Answer) : Prop where
  pc : s.pc = 0x16ac
  layer : (s.getReg .x19).toNat = l
  off : s.getReg .x22 = BitVec.ofNat 64 (8*l)
  ptr : s.getReg .x26 = nxPtr l
  low : s.getReg .x10 = lowWord x
  mid : s.getReg .x11 = b x
  top : s.getReg .x12 = c x <<< 48
  tables : Constants s l

theorem from_screen {s u : MachineState} {l : ℕ} {z : HTFields} {x : Answer}
    (h : Screened s u z l (some x)) (hl : l < 4) (ht : Constants s l) :
    Start u l x := by
  obtain ⟨_,hp,v,hv,hu⟩ := h
  refine ⟨hp,?_,?_,?_,hu.lo,hu.mid,hu.sh,ht.keep hl ?_⟩
  · rw [hu.regs _ (by decide),hv.regs.layer]
  · rw [hu.regs _ (by decide),hv.regs.off]
  · rw [hu.regs _ (by decide)];exact hv.regs.mul
  · intro a ha
    refine (congrFun hu.mem a).trans (hv.mem a (by unfold outsideWord;omega) ?_)
    intro he
    rw [he] at ha
    have := (nonce_addr hl).2
    omega

/-- 19 instructions, 31 ordinary cycles. -/
def estimateCode : List (BitVec 32) := [
  0x0105d693#32, 0x00f91737#32, 0x98070713#32, 0x01670733#32, 0x00073703#32,
  0x00d667b3#32, 0x008d3683#32, 0x000d3603#32, 0x02f73733#32, 0x01075d93#32,
  0x02dd8733#32, 0x02cdb7b3#32, 0x00e78733#32, 0x02cd87b3#32, 0x40e585b3#32,
  0x00f53733#32, 0x40e585b3#32, 0x40f50533#32, 0x00d58663#32]

shrincs_block estimateRun := symRun {noAlias := true} estimateCode 0x1000#64 19

theorem estimate_at : CodeAt verifyImage 0x16ac#64 estimateCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def useHighCode : List (BitVec 32) := [
  0x00d5b733#32, 0x0080006f#32]

shrincs_block useHighRun := symRun {noAlias := true} useHighCode 0x1000#64 2

theorem useHigh_at : CodeAt verifyImage 0x16f8#64 useHighCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def useLowCode : List (BitVec 32) := [
  0x00c53733#32]

shrincs_block useLowRun := symRun {noAlias := true} useLowCode 0x1000#64 1

theorem useLow_at : CodeAt verifyImage 0x1700#64 useLowCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 13 instructions, 13 ordinary cycles. -/
def correctCode : List (BitVec 32) := [
  0x00174493#32, 0x40900733#32, 0x00d776b3#32, 0x00c77733#32, 0x00e53633#32,
  0x00f917b7#32, 0x9a078793#32, 0x016787b3#32, 0x0007b903#32, 0x40d585b3#32,
  0x40c58633#32, 0x40e505b3#32, 0x00098513#32]

shrincs_block correctRun := symRun {noAlias := true} correctCode 0x1000#64 13

theorem correct_at : CodeAt verifyImage 0x1704#64 correctCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def estimateTemps : List Reg := [.x10,.x11,.x12,.x13,.x14,.x15,.x27]

structure Estimated (s u : MachineState) (l : ℕ) (x : Answer) : Prop where
  pc : u.pc = if hi64 (residual l x) = hi64 (NX l) then 0x1700 else 0x16f8
  q : u.getReg .x27 = wordQ l x
  a : u.getReg .x10 = lo64 (residual l x)
  b : u.getReg .x11 = hi64 (residual l x)
  n : u.getReg .x12 = lo64 (NX l)
  m : u.getReg .x13 = hi64 (NX l)
  regs : RegsPreserved estimateTemps s u
  mem : u.mem = s.mem

theorem estimate_steps {s : MachineState} {l : ℕ} {x : Answer}
    (h : Start s l x) (hl : l < 4) :
    ∃ u, Steps verifyImage s 19 31 u ∧ Estimated s u l x := by
  have ho : estimateRun.res.obligs s := by
    simp only [Result.obligs,estimateRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.off,h.ptr]
    interval_cases l <;> decide
  have hh := symRun_reloc estimateRun rfl estimate_at s h.pc ho
  have inv : s.getMem (BitVec.ofNat 64 (8*l) + 16320896#64) = BitVec.ofNat 64 (inverse l) := by
    rw [add_comm];exact h.tables.inv
  obtain ⟨ha,hb⟩ := first_subtraction l hl x
  refine ⟨_,hh,?_,?_,?_,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  all_goals simp only [SymState.toState_pc,SymState.toState_getReg,estimateRun.res,
    RegFile.get,E.eval,BinOp.eval,CmpOp.eval,h.off,h.ptr,h.top,h.mid,h.low,inv,
    h.tables.hi,h.tables.lo,show (16#64).toNat % 64 = 16 by rfl,beq_iff_eq]
  · simp only [wordQ,borrow] at hb
    rw [hb];split <;> rfl
  · rfl
  · exact ha
  · exact hb


structure Compared (s u : MachineState) (l : ℕ) (x : Answer) : Prop where
  pc : u.pc = 0x1704
  q : u.getReg .x27 = wordQ l x
  a : u.getReg .x10 = lo64 (residual l x)
  b : u.getReg .x11 = hi64 (residual l x)
  n : u.getReg .x12 = lo64 (NX l)
  m : u.getReg .x13 = hi64 (NX l)
  test : u.getReg .x14 = takeWord (residual l x) (NX l)
  regs : RegsPreserved estimateTemps s u
  mem : u.mem = s.mem

theorem compare_steps {s u : MachineState} {l : ℕ} {x : Answer} (h : Estimated s u l x)
    (hl : l < 4) :
    ∃ v n, Steps verifyImage u n n v ∧ n ≤ 2 ∧ Compared s v l x := by
  have hr := (residual_spec l hl x).2.2
  have hn : NX l < 2^128 := by have := (nx_bounds l hl).2.1;omega
  have hp := h.pc
  obtain ⟨v,n,hv,hc,pv,rv,mv,flag⟩ : ∃ v n, Steps verifyImage u n n v ∧ n ≤ 2 ∧
      v.pc = 0x1704 ∧ RegsPreserved [.x14] u v ∧ v.mem = u.mem ∧
      v.getReg .x14 = takeWord (residual l x) (NX l) := by
    split at hp
    · rename_i he
      have hh := symRun_reloc useLowRun rfl useLow_at u hp (by trivial)
      refine ⟨_,_,hh,by decide,rfl,SymState.regsPreserved rfl u _,rfl,?_⟩
      simp only [SymState.toState_getReg,useLowRun.res,RegFile.get,E.eval,BinOp.eval,h.a,h.n]
      exact compare_low hr hn he
    · rename_i he
      have hh := symRun_reloc useHighRun rfl useHigh_at u hp (by trivial)
      refine ⟨_,_,hh,by decide,rfl,SymState.regsPreserved rfl u _,rfl,?_⟩
      simp only [SymState.toState_getReg,useHighRun.res,RegFile.get,E.eval,BinOp.eval,h.b,h.m]
      exact compare_high hr hn he
  exact ⟨v,n,hv,hc,pv,(rv _ (by decide)).trans h.q,(rv _ (by decide)).trans h.a,
    (rv _ (by decide)).trans h.b,(rv _ (by decide)).trans h.n,(rv _ (by decide)).trans h.m,
    flag,h.regs.trans rv (fun _ a => a) (by simp [estimateTemps]),mv.trans h.mem⟩

def divTemps : List Reg := [.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x18,.x27]

structure Ranked (s u : MachineState) (l : ℕ) (x : Answer) : Prop where
  pc : u.pc = 0x1738
  layer : (u.getReg .x10).toNat = l
  lo : u.getReg .x11 = lo64 (input x % NX l)
  hi : u.getReg .x12 = hi64 (input x % NX l)
  q : (u.getReg .x9 + u.getReg .x27).toNat = input x / NX l
  ct : u.getReg .x18 = BitVec.ofNat 64 (CT l)
  regs : RegsPreserved divTemps s u
  mem : u.mem = s.mem

theorem correction_steps {s u : MachineState} {l : ℕ} {x : Answer} (h : Start s l x)
    (hc : Compared s u l x) (hl : l < 4) :
    ∃ v, Steps verifyImage u 13 13 v ∧ Ranked s v l x := by
  have ho := (hc.regs .x22 (by decide)).trans h.off
  have hy := (hc.regs .x19 (by decide))
  have hm : u.getMem (BitVec.ofNat 64 (8*l) + 16320928#64) = BitVec.ofNat 64 (CT l) := by
    rw [add_comm];exact (congrFun hc.mem _).trans h.tables.ct
  have hv : correctRun.res.obligs u := by
    simp only [Result.obligs,correctRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ho]
    interval_cases l <;> decide
  have hh := symRun_reloc correctRun rfl correct_at u hc.pc hv
  have rr : RegsPreserved divTemps u (correctRun.res.st.toState u 0x1738) :=
    SymState.regsPreserved rfl u _
  refine ⟨_,hh,rfl,?_,?_,?_,?_,?_,hc.regs.trans rr
    (by simp [estimateTemps,divTemps]) (fun _ a => a),hc.mem⟩
  all_goals simp only [SymState.toState_getReg,correctRun.res,RegFile.get,E.eval,
    BinOp.eval,ho,hy,hc.a,hc.b,hc.n,hc.m,hc.q,hc.test,hm,adjust_bit]
  · exact h.layer
  all_goals try exact quotient_word l hl x
  all_goals rw [show 0#64 = (0 : Word) by rfl,zero_sub,← (division_result l hl x).2]
  · exact (second_subtraction (n := NX l) (residual_spec l hl x).2.2).1
  · exact (second_subtraction (n := NX l) (residual_spec l hl x).2.2).2


theorem rank_steps {s : MachineState} {l : ℕ} {x : Answer} (h : Start s l x) (hl : l < 4) :
    ∃ u n m, Steps verifyImage s n m u ∧ n ≤ 34 ∧ m ≤ 46 ∧ Ranked s u l x := by
  obtain ⟨t,ht,ct⟩ := estimate_steps h hl
  obtain ⟨v,n,hv,hn,cv⟩ := compare_steps ct hl
  obtain ⟨u,hu,cu⟩ := correction_steps h cv hl
  exact ⟨_,_,_,(ht.trans hv).trans hu,by omega,by omega,cu⟩

theorem Ranked.carry {s u : MachineState} {l : ℕ} {x : Answer} (h : Ranked s u l x)
    (hl : l < 4) :
    (rv64_remu (u.getReg .x9 + u.getReg .x27) (u.getReg .x18)).toNat =
      input x / NX l % CT l := by
  obtain ⟨hp,ht⟩ := (nx_bounds l hl).2.2.2
  have he : u.getReg .x18 ≠ 0#64 := by
    rw [Ne,BitVec.toNat_eq,h.ct,bv_ofNat_toNat_of_lt ht,show (0#64).toNat = 0 by rfl]
    omega
  rw [rv64_remu_toNat _ _ he,h.q,h.ct,bv_ofNat_toNat_of_lt ht]

end CarryWord
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace CarryWord
open Routing Limbs Contest RingWalk FtsVerify Levels

theorem unrank_jump (s : MachineState) (hp : s.pc = 0x1738) :
    ∃ u, Steps verifyImage s 2 2 u ∧ u.pc = 0x24c8 ∧
      u.getReg .x1 &&& ~~~1#64 = 0x1740 ∧ RegsPreserved [.x1] s u ∧ u.mem = s.mem := by
  let v := execInstrBr s (.AUIPC .x1 1)
  have hf : fetch verifyImage s = some (.base (.AUIPC .x1 1)) := by unfold fetch;rw [hp];rfl
  have h : Steps verifyImage s 1 1 v := Steps.step hf rfl (.refl _)
  have pv : v.pc = 0x173c := by change s.pc + 4 = _; rw [hp]; rfl
  have hv : fetch verifyImage v = some (.base (.JALR .x1 .x1 0xd90)) := by unfold fetch;rw [pv];rfl
  have h2 : Steps verifyImage v 1 1 (execInstrBr v (.JALR .x1 .x1 0xd90)) :=
    Steps.step hv rfl (.refl _)
  refine ⟨_,h.trans h2,?_,?_,?_,rfl⟩
  · simp only [v,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0),hp]
    rfl
  · change (v.pc + 4) &&& ~~~1#64 = _
    rw [pv]; rfl
  · intro r hr
    have ne : r ≠ .x1 := by simpa using hr
    simp only [v,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ne)]

structure AtUnrank (s : MachineState) (l r : ℕ) : Prop where
  pc : s.pc = 0x24c8
  ret : s.getReg .x1 &&& ~~~1#64 = 0x1740
  layer : (s.getReg .x10).toNat = l
  lo : s.getReg .x11 = lo64 r
  hi : s.getReg .x12 = hi64 r

def Dispatched (s v : MachineState) (z : HTFields) (l : ℕ) : Option Answer → Prop
  | none => Finished v false
  | some x => AtUnrank v l (input x % NX l) ∧
      ∃ u t, Screened s u z l (some x) ∧ Ranked u t l x ∧
        RegsPreserved [.x1] t v ∧ v.mem = t.mem

/-- Dispatch to the prefix table search, or reject at the 144-bit limit. -/
theorem to_unrank {s : MachineState} {z : HTFields} {l k : ℕ} {p : Pos} {pair : Node × Node}
    (h : AtLevel s z l pair) (hl : l < 4) (hk : k < 2^24) (hc : Coordinates s p l)
    (hr : (s.getMem (nonceRad l)).toNat = R_nonce l) (hc₀ : (s.getMem 70288).toNat = k)
    (hf : Frame .verify s) (hb : Bounds s l) (ht : Constants s l) :
    SimRun verifyImage s (screen l <$> ask (HT.wordBlock p l k pair)) 112
      (fun u result c => Dispatched s u z l result ∧ c.calls = 1 ∧
        c.blocks = 1 ∧ c.cycles ≤ 256) := by
  apply (screen_word h hl hk hc hr hc₀ hf hb).then_steps_var (M := 36)
  rintro u (_|x) fee ⟨hu,h₁,h₂,h₃⟩ _
  · refine ⟨0,0,u,by decide,.refl _,hu,?_,?_,?_⟩ <;> simp [ExecCost.add,h₁,h₂]
    omega
  · obtain ⟨v,n,m,hv,hn,hm,cv⟩ := rank_steps (from_screen hu hl ht) hl
    obtain ⟨t,htt,pt,rt,gt,mt⟩ := unrank_jump v cv.pc
    have hh : AtUnrank t l (input x % NX l) := by
      refine ⟨pt,rt,?_,?_,?_⟩ <;> rw [gt _ (by decide)]
      · exact cv.layer
      · exact cv.lo
      · exact cv.hi
    refine ⟨_,_,t,?_,hv.trans htt,⟨hh,u,v,hu,cv,gt,mt⟩,?_,?_,?_⟩ <;>
      simp [ExecCost.add,h₁,h₂] <;> omega

/-- Read the coefficients of the packed integer starting at its constant term. -/
def unpackCoefficients (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v % base :: unpackCoefficients base n (v / base)

theorem coefficient_at (base : ℕ) : ∀ {n j : ℕ} (_hj : j < n) (v : ℕ),
    (unpackCoefficients base n v).getD j 0 = v / base ^ j % base
  | n + 1, 0, _, v => by simp [unpackCoefficients]
  | n + 1, j + 1, hj, v => by
    simp only [unpackCoefficients, List.getD_cons_succ]
    rw [coefficient_at base (by omega : j < n), Nat.div_div_eq_div_mul, Nat.pow_succ,
      Nat.mul_comm base (base ^ j)]

def packedRow (w n V : ℕ) : List ℕ :=
  unpackCoefficients (2 ^ 160) (V + 1) (((2 ^ (160 * w) - 1) / (2 ^ 160 - 1)) ^ n)

def row (l n : ℕ) : List ℕ :=
  ((packedRow (w l) n (V l)).scanl Nat.add 0).drop 1

def diff (l n : ℕ) : List ℕ :=
  (row l n).zipWith Nat.sub (List.replicate (w l) 0 ++ row l n)

/-- Each cumulative row fits 128 bits. Its sliding differences are
exactly the next coefficients extracted from the specification. -/
def rowsOK (l : ℕ) : Prop :=
  row l 0 = List.replicate (V l + 1) 1 ∧
  coef (w l) (L l) (V l) = NX l ∧
  ∀ n < L l, diff l n = packedRow (w l) (n+1) (V l) ∧
    (row l n).all (fun x => decide (x < 2^128)) = true

instance (l : ℕ) : Decidable (rowsOK l) := by unfold rowsOK; infer_instance

set_option maxRecDepth 100000 in
theorem rows₀ : rowsOK 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows₁ : rowsOK 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows₂ : rowsOK 2 := by decide +kernel

theorem rows {l : ℕ} (hl : l < 4) : rowsOK l := by
  interval_cases l
  · exact rows₀
  · exact rows₁
  · exact rows₂
  · exact rows₁

theorem unpack_len (b k x : ℕ) : (unpackCoefficients b k x).length = k := by
  induction k generalizing x <;> simp [unpackCoefficients, *]

theorem packed_len (l n : ℕ) : (packedRow (w l) n (V l)).length = V l + 1 := by
  rw [packedRow,unpack_len]

theorem row_len (l n : ℕ) : (row l n).length = V l + 1 := by
  simp [row,packed_len]

def pref (l n i : ℕ) : ℕ :=
  ((packedRow (w l) n (V l)).scanl Nat.add 0).getD i 0

theorem pref_zero (l n : ℕ) : pref l n 0 = 0 := by simp [pref,List.getD_eq_getElem?_getD]

theorem row_at (l n i : ℕ) : (row l n).getD i 0 = pref l n (i+1) := by
  simp only [row,pref,List.getD_eq_getElem?_getD,List.getElem?_drop,Nat.add_comm 1]

theorem row_lookup {l i : ℕ} (n : ℕ) (hi : i ≤ V l) :
    (row l n)[i]? = some (pref l n (i+1)) := by
  rw [← row_at,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [row_len];omega)]
  rfl

theorem packed_at {l i : ℕ} (n : ℕ) (hi : i ≤ V l) :
    (packedRow (w l) n (V l)).getD i 0 = coef (w l) n i := by
  rw [packedRow,coefficient_at _ (by omega),← pow_mul];rfl

theorem pref_step {l i : ℕ} (n : ℕ) (hi : i ≤ V l) :
    pref l n (i+1) = pref l n i + coef (w l) n i := by
  rw [← packed_at n hi]
  unfold pref
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem
    (by simp only [List.length_scanl,packed_len];omega : i+1 <
      ((packedRow (w l) n (V l)).scanl Nat.add 0).length),
    List.getElem?_eq_getElem (by rw [List.length_scanl,packed_len];omega :
      i < ((packedRow (w l) n (V l)).scanl Nat.add 0).length),
    List.getElem?_eq_getElem (by rw [packed_len];omega :
      i < (packedRow (w l) n (V l)).length),Option.getD_some,List.getElem_succ_scanl]
  rfl

theorem pref_mono {l i j : ℕ} (n : ℕ) (he : i ≤ j) (hj : j ≤ V l + 1) :
    pref l n i ≤ pref l n j := by
  induction j with
  | zero => have : i = 0 := by omega
            rw [this]
  | succ j ih =>
    by_cases h : i = j+1
    · rw [h]
    · rw [pref_step _ (by omega)]
      exact (ih (by omega) (by omega)).trans (Nat.le_add_right ..)

theorem fits {l n i : ℕ} (hl : l < 4) (hn : n < L l) (hi : i ≤ V l) :
    pref l n (i+1) < 2^128 := by
  exact of_decide_eq_true (List.all_eq_true.mp ((rows hl).2.2 n hn).2 _
    (List.mem_of_getElem? (row_lookup n hi)))

theorem advancing {l n : ℕ} (hl : l < 4) (hn : n < L l) :
    advance (w l) (row l n) = row l (n+1) := by
  change ((diff l n).scanl Nat.add 0).drop 1 = _
  rw [((rows hl).2.2 n hn).1];rfl

theorem window {l n t : ℕ} (hl : l < 4) (hn : n < L l) (ht : t ≤ V l) :
    coef (w l) (n+1) t = pref l n (t+1) - pref l n (t - (w l - 1)) := by
  have hw : 1 ≤ w l := by interval_cases l <;> decide
  have he : (List.replicate (w l) 0 ++ row l n)[t]? =
      some (pref l n (t - (w l - 1))) := by
    by_cases h : t < w l
    · rw [List.getElem?_append_left (by simpa),show t - (w l - 1) = 0 by omega,pref_zero]
      simp [h]
    · rw [List.getElem?_append_right (by simp;omega),List.length_replicate,
        show t - (w l - 1) = t - w l + 1 by omega]
      exact row_lookup n (by omega)
  rw [← packed_at _ ht,← ((rows hl).2.2 n hn).1,diff,
    List.getD_eq_getElem?_getD,List.getElem?_zipWith,row_lookup _ ht,he]
  rfl

theorem origin_rank {l r : ℕ} (hl : l < 4) (hr : r < NX l) :
    r < coef (w l) (L l) (V l) := by rw [(rows hl).2.1];exact hr

theorem row_of_zero {l : ℕ} (hl : l < 4) {i : ℕ} (hi : i ≤ V l) :
    pref l 0 (i+1) = 1 := by
  have h := row_lookup 0 hi
  rw [(rows hl).1,List.getElem?_replicate,if_pos (by omega)] at h
  exact (Option.some.inj h).symm

def need (l n t r : ℕ) : ℕ := pref l n (t+1) - r

structure Bracket (l n target left right : ℕ) : Prop where
  le : left ≤ right
  left_lt : pref l n left < target
  right_ge : target ≤ pref l n (right+1)

theorem initial_bracket {l n t r : ℕ} (hl : l < 4) (hn : n < L l)
    (ht : t ≤ V l) (hr : r < coef (w l) (n+1) t) :
    Bracket l n (need l n t r) (t - (w l - 1)) t := by
  rw [window hl hn ht] at hr
  unfold need
  exact ⟨by omega,by omega,by omega⟩

theorem select_in_bracket {l n t i target : ℕ} (ht : t ≤ V l)
    (hb : Bracket l n target i i) :
    ∀ (k d r : ℕ), d + k ≤ t → d ≤ t-i → t-i ≤ d+k → i ≤ t →
      r + target = pref l n (t-d+1) →
      HT.selectDigit (w l) n t k d r = (t-i,pref l n (i+1)-target)
  | 0,d,r,_,_,_,_,he => by
    rw [HT.selectDigit,show t-i = d by omega,show i = t-d by omega]
    simp [← he]
  | k+1,d,r,hk,hd,hi,hit,he => by
    have h := pref_step n (show t-d ≤ V l by omega)
    rw [HT.selectDigit]
    by_cases hd' : i = t-d
    · have := hb.left_lt
      rw [hd'] at this
      rw [if_pos (by omega),show t-i = d by omega,hd']
      simp [← he]
    · have hle := (hb.right_ge).trans (pref_mono n (show i+1 ≤ t-d by omega) (by omega))
      rw [if_neg (by omega)]
      apply select_in_bracket ht hb k <;> try omega
      rw [show t-(d+1)+1 = t-d by omega]
      omega

theorem digit_spec {l n t r i : ℕ} (hl : l < 4) (hn : n < L l) (ht : t ≤ V l)
    (hr : r < coef (w l) (n+1) t) (hi : t - (w l - 1) ≤ i) (hit : i ≤ t)
    (hb : Bracket l n (need l n t r) i i) :
    let q := pref l n (i+1) - need l n t r
    HT.unrank (w l) (n+1) t r = (t-i) :: HT.unrank (w l) n i q ∧
    q < coef (w l) n i ∧ t-i < w l := by
  have hw : 1 ≤ w l := by interval_cases l <;> decide
  have h := select_in_bracket ht hb (min (w l - 1) t) 0 r (by omega) (by omega)
    (by omega) hit (by rw [window hl hn ht] at hr;unfold need;rw [Nat.sub_zero];omega)
  rw [HT.unrank,h]
  dsimp only
  rw [show t - (t-i) = i by omega]
  have := hb.left_lt
  have := pref_step n (show i ≤ V l by omega)
  have := hb.right_ge
  exact ⟨rfl,by omega,by omega⟩

theorem done_spec {l t r : ℕ} (hl : l < 4) (ht : t ≤ V l) (hr : r < coef (w l) 0 t) :
    t = 0 ∧ r = 0 := by
  have h := row_of_zero hl ht
  rw [pref_step _ ht] at h
  cases t with
  | zero => omega
  | succ t =>
    rw [row_of_zero hl (by omega)] at h
    omega

/-- A 128-bit entry at byte offset p in the image. -/
def AtBytes (xs : List Byte) (p v : ℕ) : Prop :=
  ∀ j < 16, xs[p+j]? = some (BitVec.ofNat 8 (v >>> (8*j)))

theorem AtBytes.append {xs : List Byte} {p v : ℕ} (h : AtBytes xs p v) (ys : List Byte) :
    AtBytes (xs ++ ys) p v := by
  intro j hj
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp (h j hj)).choose]
  exact h j hj

theorem AtBytes.skip {xs : List Byte} {p v : ℕ} (h : AtBytes xs p v) (ys : List Byte) :
    AtBytes (ys ++ xs) (ys.length + p) v := by
  intro j hj
  rw [List.getElem?_append_right (by omega),show ys.length+p+j-ys.length = p+j by omega]
  exact h j hj

theorem entry {xs : List ℕ} {i v : ℕ} (h : xs[i]? = some v) :
    AtBytes (xs.flatMap (little 16)) (16*i) v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst a
      apply AtBytes.append
      intro j hj
      simp [little,hj]
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm,← little_length 16 a]
      exact (ih h).skip _

theorem prefix_entry {l i : ℕ} (hl : l < 4) (hi : i ≤ V l) :
    ∀ (k m n : ℕ), n < k → m+k ≤ L l →
      AtBytes (prefixData (w l) k (row l m)) (n*((V l+1)*16)+16*i)
        (pref l (m+n) (i+1))
  | 0,_,_,hn,_ => by omega
  | k+1,m,0,_,_ => by
    rw [prefixData,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
    exact (entry (row_lookup m hi)).append _
  | k+1,m,n+1,hn,hm => by
    rw [prefixData,advancing hl (by omega),show m+(n+1) = m+1+n by omega]
    have h := (prefix_entry hl hi k (m+1) n (by omega) (by omega)).skip
      ((row l m).flatMap (little 16))
    rw [flatten_length,row_len] at h
    rw [Nat.succ_mul,Nat.add_comm (n * _),Nat.add_assoc]
    exact h


def tableOffset : ℕ → ℕ
  | 0 => 454
  | 2 => 38486
  | _ => 20974

def cellIndex (l n i : ℕ) := tableOffset l + 2*(n*(V l+1)+i)

theorem image_entry {l n i : ℕ} (hl : l < 4) (hn : n < L l) (hi : i ≤ V l) :
    AtBytes verifyData (8 * cellIndex l n i) (pref l n (i+1)) := by
  have h : AtBytes (wordTable l) (n*((V l+1)*16)+16*i) (pref l n (i+1)) := by
    rw [wordTable,← (rows hl).1]
    simpa only [Nat.zero_add] using prefix_entry hl hi (L l) 0 n hn (by omega)
  have hv (xs : List Byte) (hx : xs.length = 3632) :
      AtBytes (xs ++ wordTable 0 ++ wordTable 1 ++ wordTable 2)
        (8 * cellIndex l n i) (pref l n (i+1)) := by
    unfold cellIndex
    rw [show 8 * (tableOffset l + 2*(n*(V l+1)+i)) =
        tableOffset l * 8 + (n*((V l+1)*16)+16*i) by ring]
    interval_cases l
    · rw [show tableOffset 0 * 8 = xs.length by rw [hx];decide]
      exact ((h.skip xs).append _).append _
    · rw [show tableOffset 1 * 8 = (xs ++ wordTable 0).length by
        rw [List.length_append,hx,wordTable_length];decide]
      exact (h.skip _).append _
    · rw [show tableOffset 2 * 8 = (xs ++ wordTable 0 ++ wordTable 1).length by
        rw [List.length_append,List.length_append,hx,wordTable_length,wordTable_length];decide]
      exact h.skip _
    · rw [show tableOffset 3 * 8 = (xs ++ wordTable 0).length by
        rw [List.length_append,hx,wordTable_length];decide]
      rw [show wordTable 1 = wordTable 3 by rfl]
      exact (h.skip _).append _
  rw [verifyData]
  apply hv
  rw [flatten_length]; decide +kernel

theorem AtBytes.half {xs : List Byte} {p v j : ℕ} (h : AtBytes xs p v) (hj : j ≤ 1) :
    bytesToWordLE ((xs.drop (p+8*j)).take 8) = BitVec.ofNat 64 (v >>> (64*j)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hz := extractByte_bytesToWordLE ((xs.drop (p+8*j)).take 8) (i/8) (by omega)
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.add_assoc,h _ (by omega)] at hz
  have hx := congrArg (fun b : Byte => b.getLsbD (i%8)) hz
  simp only [extractByte_getLsbD,show i%8 < 8 by omega,decide_true,Bool.true_and,
    show i/8*8+i%8=i by omega,Option.getD_some,BitVec.getLsbD_ofNat,Nat.testBit_shiftRight,
    show 8*(8*j+i/8)+i%8=64*j+i by omega] at hx
  rw [hx,BitVec.getLsbD_ofNat,Nat.testBit_shiftRight,decide_eq_true hi,Bool.true_and]

def rowPtr (l n : ℕ) := cell Caller.verifier.addr (tableOffset l + 2*(n*(V l+1)))
def location (l n i : ℕ) := cell Caller.verifier.addr (cellIndex l n i)

theorem row_address (l n i : ℕ) :
    rowPtr l n + (BitVec.ofNat 64 i <<< 4) = location l n i := by
  have he : BitVec.ofNat 64 i <<< 4 = BitVec.ofNat 64 (16*i) := by
    rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.shiftLeft_eq,show 2^4=16 by rfl,Nat.mul_comm 16 i,Nat.mod_mul_mod]
  rw [rowPtr,location,cell,cell,he,add_assoc,bv_ofNat_add,cellIndex]
  congr 2
  ring

theorem data_room : room Caller.verifier.addr 57050 := by unfold room;decide

theorem inside {l n i : ℕ} (hl : l < 4) (hn : n < L l) (hi : i ≤ V l) :
    454 ≤ cellIndex l n i ∧ cellIndex l n i + 2 ≤ 57050 := by
  unfold cellIndex
  interval_cases l <;> norm_num [L,V,tableOffset] at * <;> omega

theorem loadable {l n i : ℕ} (hl : l < 4) (hn : n < L l) (hi : i ≤ V l) :
    accessValid (location l n i) 8 = true ∧ accessValid (location l n i + 8#64) 8 = true ∧
    16324448 ≤ (location l n i).toNat ∧ 16324448 ≤ (location l n i + 8#64).toNat := by
  have := inside hl hn hi
  rw [location,cell_next,cell_nat data_room (by omega),cell_nat data_room (by omega),
    show Caller.verifier.addr.toNat = 16320816 by rfl]
  exact ⟨cell_valid data_room (by omega),cell_valid data_room (by omega),by omega,by omega⟩

def PrefixRow (s : MachineState) (l n : ℕ) : Prop := ∀ i ≤ V l,
  s.getMem (location l n i) = lo64 (pref l n (i+1)) ∧
  s.getMem (location l n i + 8#64) = hi64 (pref l n (i+1))

theorem loaded_row {l n : ℕ} (hl : l < 4) (hn : n < L l) :
    PrefixRow Caller.verifier.loaded l n := by
  intro i hi
  have hin := inside hl hn hi
  have h := image_entry hl hn hi
  constructor
  · apply image_word .verifier (cellIndex l n i) _ _ rfl
      (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
    have hx := h.half (j:=0) (by decide)
    simp only [Nat.mul_zero,Nat.add_zero,Nat.shiftRight_zero] at hx
    change bytesToWordLE ((verifyData.drop _).take 8) = _
    rw [hx,BitVec.toNat_eq,lo_nat,BitVec.toNat_ofNat]
  · rw [location,cell_next]
    apply image_word .verifier (cellIndex l n i+1) _ _ rfl
      (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
    have hx := h.half (j:=1) (by decide)
    change bytesToWordLE ((verifyData.drop _).take 8) = _
    rw [Nat.mul_add,hx,BitVec.toNat_eq,hi_nat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
      Nat.mul_one]


theorem PrefixRow.keep {s u : MachineState} {l n : ℕ} (h : PrefixRow s l n)
    (hl : l < 4) (hn : n < L l)
    (hm : ∀ a : Word, 16324448 ≤ a.toNat → u.getMem a = s.getMem a) :
    PrefixRow u l n := by
  intro i hi
  obtain ⟨_,_,h₀,h₁⟩ := loadable hl hn hi
  rw [hm _ h₀,hm _ h₁]
  exact h i hi

end CarryWord
end ShrincsGolfCandidate.Match.Tapered.Native
