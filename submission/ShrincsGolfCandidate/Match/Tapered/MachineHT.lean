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

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace CarryWord
open Routing Limbs Contest RingWalk FtsVerify Levels

/-- 6 instructions, 6 ordinary cycles. -/
def midHiCode : List (BitVec 32) := [
  0x009909b3#32, 0x0019d993#32, 0x00499a13#32, 0x014e8a33#32, 0x008a3a83#32,
  0x00ca8863#32]

shrincs_block midHiRun := symRun {noAlias := true} midHiCode 0x1000#64 6

theorem midHi_at : CodeAt verifyImage 0x262c#64 midHiCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def cmpHiCode : List (BitVec 32) := [
  0x00caba33#32, 0xfc0a0ee3#32]

shrincs_block cmpHiRun := symRun {noAlias := true} cmpHiCode 0x1000#64 2

theorem cmpHi_at : CodeAt verifyImage 0x2644#64 cmpHiCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def midLoCode : List (BitVec 32) := [
  0x000a3a03#32, 0x00ba3a33#32, 0xfc0a06e3#32]

shrincs_block midLoRun := symRun {noAlias := true} midLoCode 0x1000#64 3

theorem midLo_at : CodeAt verifyImage 0x2650#64 midLoCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def setRightCode : List (BitVec 32) := [
  0x00098913#32, 0xf734f2e3#32]

shrincs_block setRightRun := symRun {noAlias := true} setRightCode 0x1000#64 2

theorem setRight_at : CodeAt verifyImage 0x2624#64 setRightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def setLeftCode : List (BitVec 32) := [
  0x00198493#32, 0xfd24e6e3#32]

shrincs_block setLeftRun := symRun {noAlias := true} setLeftCode 0x1000#64 2

theorem setLeft_at : CodeAt verifyImage 0x265c#64 setLeftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def mid (a b : ℕ) := (a+b)/2
def probeRegs : List Reg := [.x19,.x20,.x21]

structure Search (s : MachineState) (l n target a b : ℕ) : Prop where
  pc : s.pc = 0x262c
  tab : PrefixRow s l n
  ptr : s.getReg .x29 = rowPtr l n
  left : s.getReg .x9 = BitVec.ofNat 64 a
  right : s.getReg .x18 = BitVec.ofNat 64 b
  lo : s.getReg .x11 = lo64 target
  hi : s.getReg .x12 = hi64 target

structure Midpoint (s u : MachineState) (l n target m : ℕ) : Prop where
  pc : u.pc = if hi64 (pref l n (m+1)) = hi64 target then 0x2650 else 0x2644
  index : u.getReg .x19 = BitVec.ofNat 64 m
  ptr : u.getReg .x20 = location l n m
  high : u.getReg .x21 = hi64 (pref l n (m+1))
  regs : RegsPreserved probeRegs s u
  mem : u.mem = s.mem

theorem smallV {l : ℕ} (hl : l < 4) : V l ≤ 512 := by interval_cases l <;> decide

theorem mid_eq {a b : ℕ} (ha : a < b) (hb : b ≤ 512) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 a) >>> 1 = BitVec.ofNat 64 (mid a b) := by
  rw [bv_ofNat_add,BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,mid]
  omega

theorem read_middle {s : MachineState} {l n target a b : ℕ}
    (h : Search s l n target a b) (hl : l < 4) (hn : n < L l)
    (ha : a < b) (hb : b ≤ V l) :
    ∃ u, Steps verifyImage s 6 6 u ∧ Midpoint s u l n target (mid a b) := by
  have hm : mid a b ≤ V l := by unfold mid;omega
  have he := mid_eq ha (hb.trans (smallV hl))
  have hv : midHiRun.res.obligs s := by
    simp only [Result.obligs,midHiRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.right,h.left,h.ptr,show (1#64).toNat % 64 = 1 by rfl,
      show (4#64).toNat % 64 = 4 by rfl,he,row_address]
    exact (loadable hl hn hm).2.1
  have hh := symRun_reloc midHiRun rfl midHi_at s h.pc hv
  refine ⟨_,hh,?_,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  all_goals simp only [SymState.toState_pc,SymState.toState_getReg,midHiRun.res,
    RegFile.get,E.eval,BinOp.eval,CmpOp.eval,h.right,h.left,h.ptr,h.hi,
    show (1#64).toNat % 64 = 1 by rfl,show (4#64).toNat % 64 = 4 by rfl,
    he,row_address,(h.tab _ hm).2,beq_iff_eq]
  split <;> rfl

def cmpNext (v target : ℕ) : Word := if v < target then 0x265c else 0x2624

theorem high_step {s : MachineState} {v t : ℕ} (hp : s.pc = 0x2644)
    (hv : v < 2^128) (ht : t < 2^128) (he : hi64 v ≠ hi64 t)
    (h₁ : s.getReg .x21 = hi64 v) (h₂ : s.getReg .x12 = hi64 t) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 3 ∧ u.pc = cmpNext v t ∧
      RegsPreserved [.x20] s u ∧ u.mem = s.mem := by
  have hh := symRun_reloc cmpHiRun rfl cmpHi_at s hp (by trivial)
  obtain ⟨u,hu,pu,ru,mu⟩ : ∃ u, Steps verifyImage s 2 2 u ∧
      u.pc = (if v < t then 0x264c else 0x2624) ∧ RegsPreserved [.x20] s u ∧ u.mem = s.mem := by
    refine ⟨_,hh,?_,SymState.regsPreserved rfl s _,rfl⟩
    simp only [SymState.toState_pc,cmpHiRun.res,E.eval,BinOp.eval,CmpOp.eval,h₁,h₂]
    have hb := compare_high hv ht he
    unfold borrow at hb
    rw [hb,takeWord]
    split <;> rfl
  unfold cmpNext
  split
  · rename_i he'
    rw [if_pos he'] at pu
    have hf : fetch verifyImage u = some (.base (.JAL .x0 16)) := by unfold fetch;rw [pu];rfl
    have hj : Steps verifyImage u 1 1 (execInstrBr u (.JAL .x0 16)) :=
      Steps.step hf rfl (.refl _)
    refine ⟨_,_,hu.trans hj,by decide,?_,ru,mu⟩
    change u.pc + _ = _
    rw [pu];rfl
  · rename_i he'
    exact ⟨_,_,hu,by decide,by rwa [if_neg he'] at pu,ru,mu⟩

theorem low_step {s : MachineState} {v t : ℕ} {addr : Word} (hp : s.pc = 0x2650)
    (hv : v < 2^128) (ht : t < 2^128) (he : hi64 v = hi64 t)
    (h₁ : s.getReg .x20 = addr) (h₂ : s.getReg .x11 = lo64 t)
    (hm : s.getMem addr = lo64 v) (ha : accessValid addr 8 = true) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 3 ∧ u.pc = cmpNext v t ∧
      RegsPreserved [.x20] s u ∧ u.mem = s.mem := by
  have ho : midLoRun.res.obligs s := by
    simp only [Result.obligs,midLoRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h₁]
    rw [show 0#64 = (0 : Word) by rfl,add_zero];exact ha
  have hh := symRun_reloc midLoRun rfl midLo_at s hp ho
  refine ⟨_,_,hh,by decide,?_,SymState.regsPreserved rfl s _,rfl⟩
  simp only [SymState.toState_pc,midLoRun.res,E.eval,BinOp.eval,CmpOp.eval,h₁,h₂,hm]
  have hb := compare_low hv ht he
  unfold borrow at hb
  rw [hb,takeWord,cmpNext]
  split <;> rfl


structure Probed (s u : MachineState) (l n target m : ℕ) : Prop where
  pc : u.pc = cmpNext (pref l n (m+1)) target
  index : u.getReg .x19 = BitVec.ofNat 64 m
  regs : RegsPreserved probeRegs s u
  mem : u.mem = s.mem

theorem probe {s : MachineState} {l n target a b : ℕ}
    (h : Search s l n target a b) (hl : l < 4) (hn : n < L l)
    (ha : a < b) (hb : b ≤ V l) (ht : target < 2^128) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 9 ∧ Probed s u l n target (mid a b) := by
  have hm : mid a b ≤ V l := by unfold mid;omega
  have hv := fits hl hn hm
  obtain ⟨v,hv',cv⟩ := read_middle h hl hn ha hb
  have hp := cv.pc
  obtain ⟨u,k,hu,hk,pu,ru,mu⟩ : ∃ u k, Steps verifyImage v k k u ∧ k ≤ 3 ∧
      u.pc = cmpNext (pref l n (mid a b+1)) target ∧ RegsPreserved [.x20] v u ∧ u.mem = v.mem := by
    split at hp
    · rename_i he
      exact low_step hp hv ht he cv.ptr ((cv.regs _ (by decide)).trans h.lo)
        ((congrFun cv.mem _).trans (h.tab _ hm).1) (loadable hl hn hm).1
    · rename_i he
      exact high_step hp hv ht he cv.high ((cv.regs _ (by decide)).trans h.hi)
  refine ⟨_,_,hv'.trans hu,by omega,pu,(ru _ (by decide)).trans cv.index,?_,mu.trans cv.mem⟩
  apply cv.regs.trans ru (fun _ => id)
  simp [probeRegs]

def searchRegs : List Reg := [.x9,.x18,.x19,.x20,.x21]

structure BoundsStep (s u : MachineState) (a b : ℕ) : Prop where
  pc : u.pc = if a < b then 0x262c else 0x258c
  left : u.getReg .x9 = BitVec.ofNat 64 a
  right : u.getReg .x18 = BitVec.ofNat 64 b
  regs : RegsPreserved searchRegs s u
  mem : u.mem = s.mem

theorem set_right {s : MachineState} {a m : ℕ} (hp : s.pc = 0x2624)
    (ha : a ≤ m) (hm : m ≤ 512) (h₁ : s.getReg .x9 = BitVec.ofNat 64 a)
    (h₂ : s.getReg .x19 = BitVec.ofNat 64 m) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 3 ∧ BoundsStep s u a m := by
  have hh := symRun_reloc setRightRun rfl setRight_at s hp (by trivial)
  refine ⟨_,_,hh,by decide,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  all_goals simp only [SymState.toState_pc,SymState.toState_getReg,setRightRun.res,
    E.eval,RegFile.get,CmpOp.eval,h₁,h₂,Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_toNat_lt,
    bv_ofNat_toNat_of_lt (by omega : a < 2^64),bv_ofNat_toNat_of_lt (by omega : m < 2^64)]
  split_ifs <;> rfl

theorem set_left {s : MachineState} {b m : ℕ} (hp : s.pc = 0x265c)
    (hm : m < b) (hb : b ≤ 512) (h₁ : s.getReg .x18 = BitVec.ofNat 64 b)
    (h₂ : s.getReg .x19 = BitVec.ofNat 64 m) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 3 ∧ BoundsStep s u (m+1) b := by
  have hh := symRun_reloc setLeftRun rfl setLeft_at s hp (by trivial)
  obtain ⟨u,hu,pu,lu,ru,gu,mu⟩ : ∃ u, Steps verifyImage s 2 2 u ∧
      u.pc = (if m+1 < b then 0x262c else 0x2664) ∧
      u.getReg .x9 = BitVec.ofNat 64 (m+1) ∧ u.getReg .x18 = BitVec.ofNat 64 b ∧
      RegsPreserved searchRegs s u ∧ u.mem = s.mem := by
    refine ⟨_,hh,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
    all_goals simp only [SymState.toState_pc,SymState.toState_getReg,setLeftRun.res,
      E.eval,RegFile.get,BinOp.eval,CmpOp.eval,h₁,h₂,
      bv_ofNat_add,BitVec.ult_iff_toNat_lt,
      bv_ofNat_toNat_of_lt (by omega : m+1 < 2^64),bv_ofNat_toNat_of_lt (by omega : b < 2^64)]
    split <;> rfl
  split at pu
  · rename_i he
    exact ⟨_,_,hu,by decide,by rw [if_pos he];exact pu,lu,ru,gu,mu⟩
  · rename_i he
    have hf : fetch verifyImage u = some (.base (.JAL .x0 0x1fff28)) := by
      unfold fetch;rw [pu];rfl
    have hj : Steps verifyImage u 1 1 (execInstrBr u (.JAL .x0 0x1fff28)) :=
      Steps.step hf rfl (.refl _)
    have hs : Steps verifyImage u 1 1 (u.setPC 0x258c) := by
      simp only [execInstrBr,pu] at hj
      exact hj
    refine ⟨_,_,hu.trans hs,by decide,?_,lu,ru,gu,mu⟩
    rw [if_neg he];rfl

theorem narrow {s : MachineState} {l n target a b d : ℕ}
    (h : Search s l n target a b) (hl : l < 4) (hn : n < L l)
    (ha : a < b) (hb : b ≤ V l) (ht : target < 2^128)
    (hB : Bracket l n target a b) (hd : b+1 ≤ a + 2*d) :
    ∃ u k i j, Steps verifyImage s k k u ∧ k ≤ 12 ∧ a ≤ i ∧ j ≤ b ∧
      j+1 ≤ i+d ∧ Bracket l n target i j ∧ BoundsStep s u i j := by
  obtain ⟨v,k,hv,hk,cv⟩ := probe h hl hn ha hb ht
  have h₁ : a ≤ mid a b := by unfold mid;omega
  have h₂ : mid a b < b := by unfold mid;omega
  have h₃ := hb.trans (smallV hl)
  have pg : RegsPreserved searchRegs s v := cv.regs.mono (by simp [probeRegs,searchRegs])
  have hp := cv.pc
  unfold cmpNext at hp
  split at hp
  · rename_i hlt
    obtain ⟨u,j,hu,hj,cu⟩ := set_left hp h₂ h₃ ((cv.regs _ (by decide)).trans h.right) cv.index
    exact ⟨u,_,mid a b+1,b,hv.trans hu,by omega,by omega,le_rfl,by unfold mid;omega,
      ⟨h₂,hlt,hB.right_ge⟩,cu.pc,cu.left,cu.right,
      pg.trans cu.regs (fun _ => id) (fun _ => id),cu.mem.trans cv.mem⟩
  · rename_i hge
    obtain ⟨u,j,hu,hj,cu⟩ := set_right hp h₁ (by omega) ((cv.regs _ (by decide)).trans h.left) cv.index
    exact ⟨u,_,a,mid a b,hv.trans hu,by omega,le_rfl,by omega,by unfold mid;omega,
      ⟨h₁,hB.left_lt,le_of_not_gt hge⟩,cu.pc,cu.left,cu.right,
      pg.trans cu.regs (fun _ => id) (fun _ => id),cu.mem.trans cv.mem⟩

structure Found (s u : MachineState) (l n target a b i : ℕ) : Prop where
  pc : u.pc = 0x258c
  index : u.getReg .x9 = BitVec.ofNat 64 i
  lower : a ≤ i
  upper : i ≤ b
  bracket : Bracket l n target i i
  regs : RegsPreserved searchRegs s u
  mem : u.mem = s.mem

theorem binary_steps {l n target : ℕ} (hl : l < 4) (hn : n < L l) (ht : target < 2^128)
    (fuel : ℕ) {s : MachineState} {a b : ℕ}
    (h : Search s l n target a b) (ha : a < b) (hb : b ≤ V l)
    (hB : Bracket l n target a b) (hd : b+1 ≤ a + 2^fuel) :
    ∃ u k i, Steps verifyImage s k k u ∧ k ≤ 12*fuel ∧ Found s u l n target a b i := by
  induction fuel generalizing s a b with
  | zero => simp only [pow_zero] at hd;omega
  | succ d ih =>
    rw [pow_succ,Nat.mul_comm _ 2] at hd
    obtain ⟨v,k,i,j,hv,hk,hi,hj,hij,hbr,cv⟩ := narrow h hl hn ha hb ht hB hd
    have hp := cv.pc
    split at hp
    · rename_i hlt
      have h' : Search v l n target i j := by
        refine ⟨hp,?_,(cv.regs _ (by decide)).trans h.ptr,cv.left,cv.right,
          (cv.regs _ (by decide)).trans h.lo,(cv.regs _ (by decide)).trans h.hi⟩
        exact h.tab.keep hl hn (fun x _ => congrFun cv.mem x)
      obtain ⟨u,r,x,hu,hr,cu⟩ := ih h' hlt (by omega) hbr hij
      exact ⟨u,_,x,hv.trans hu,by omega,cu.pc,cu.index,hi.trans cu.lower,cu.upper.trans hj,
        cu.bracket,cv.regs.trans cu.regs (fun _ => id) (fun _ => id),cu.mem.trans cv.mem⟩
    · rename_i hge
      have he : i = j := le_antisymm hbr.le (le_of_not_gt hge)
      subst j
      exact ⟨v,k,i,hv,by omega,hp,cv.left,hi,hj,hbr,cv.regs,cv.mem⟩

/-- 13 instructions, 13 ordinary cycles. -/
def makeNeedCode : List (BitVec 32) := [
  0x00489493#32, 0x009e84b3#32, 0x0004b903#32, 0x0084b483#32, 0x00b939b3#32,
  0x40c484b3#32, 0x41348633#32, 0x41c884b3#32, 0x0098b9b3#32, 0xfff98993#32,
  0x0099f4b3#32, 0x40b905b3#32, 0xf714fae3#32]

shrincs_block makeNeedRun := symRun {noAlias := true} makeNeedCode 0x1000#64 13

theorem makeNeed_at : CodeAt verifyImage 0x25e8#64 makeNeedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def startRightCode : List (BitVec 32) := [
  0x00088913#32]

shrincs_block startRightRun := symRun {noAlias := true} startRightCode 0x1000#64 1

theorem startRight_at : CodeAt verifyImage 0x261c#64 startRightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem clamp_sub {a b : ℕ} (ha : a ≤ 512) (hb : b ≤ 65) :
    let x := BitVec.ofNat 64 a
    let y := x - BitVec.ofNat 64 b
    (borrow x y + 18446744073709551615#64) &&& y = BitVec.ofNat 64 (a-b) := by
  simp only [borrow,BitVec.ult_iff_toNat_lt,BitVec.toNat_sub,BitVec.toNat_ofNat]
  split
  · rw [show (1 : Word) + 18446744073709551615#64 = 0#64 from rfl,BitVec.zero_and,
      show a-b=0 by omega]
  · rw [show (0 : Word) + 18446744073709551615#64 = BitVec.allOnes 64 from rfl,
      BitVec.allOnes_and,BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_ofNat,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega

theorem smallW {l : ℕ} (hl : l < 4) : w l - 1 ≤ 65 := by interval_cases l <;> decide

structure ReadRank (s : MachineState) (l n t r : ℕ) : Prop where
  pc : s.pc = 0x25e8
  tab : PrefixRow s l n
  ptr : s.getReg .x29 = rowPtr l n
  cap : s.getReg .x28 = BitVec.ofNat 64 (w l - 1)
  sum : s.getReg .x17 = BitVec.ofNat 64 t
  lo : s.getReg .x11 = lo64 r
  hi : s.getReg .x12 = hi64 r

def needRegs : List Reg := [.x9,.x11,.x12,.x18,.x19,.x20,.x21]

structure NeedReady (s v : MachineState) (l n t r : ℕ) : Prop where
  pc : v.pc = if t - (w l - 1) < t then 0x261c else 0x258c
  left : v.getReg .x9 = BitVec.ofNat 64 (t - (w l - 1))
  lo : v.getReg .x11 = lo64 (need l n t r)
  hi : v.getReg .x12 = hi64 (need l n t r)
  regs : RegsPreserved needRegs s v
  mem : v.mem = s.mem

theorem need_steps {s : MachineState} {l n t r : ℕ} (h : ReadRank s l n t r)
    (hl : l < 4) (hn : n < L l) (ht : t ≤ V l) (hr : r < coef (w l) (n+1) t) :
    ∃ v, Steps verifyImage s 13 13 v ∧ NeedReady s v l n t r := by
  have ha := loadable hl hn ht
  have ho : makeNeedRun.res.obligs s := by
    simp only [Result.obligs,makeNeedRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,h.sum,h.ptr,show (4#64).toNat % 64 = 4 by rfl,row_address,
      show 0#64 = (0 : Word) by rfl,add_zero,ha.1,ha.2.1,and_self]
  have hh := symRun_reloc makeNeedRun rfl makeNeed_at s h.pc ho
  rw [window hl hn ht] at hr
  have hn' : need l n t r < 2^128 := (Nat.sub_le _ _).trans_lt (fits hl hn ht)
  obtain ⟨lo,hi⟩ := diff128 (show r + need l n t r = pref l n (t+1) by unfold need;omega) hn'
  have ht' := ht.trans (smallV hl)
  have hd := clamp_sub ht' (smallW hl)
  simp only [borrow] at hd hi
  refine ⟨_,hh,?_,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  all_goals simp only [SymState.toState_pc,SymState.toState_getReg,makeNeedRun.res,E.eval,
    RegFile.get,BinOp.eval,CmpOp.eval,h.ptr,h.sum,h.lo,h.hi,h.cap,
    show (4#64).toNat % 64 = 4 by rfl,row_address,(h.tab t ht).1,(h.tab t ht).2,lo,hi,hd]
  simp only [Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_toNat_lt,
    bv_ofNat_toNat_of_lt (by omega : t - (w l - 1) < 2^64),
    bv_ofNat_toNat_of_lt (by omega : t < 2^64)]
  split_ifs <;> rfl

theorem run_right {s : MachineState} (hp : s.pc = 0x261c) :
    ∃ u, Steps verifyImage s 2 2 u ∧ u.pc = 0x262c ∧ u.getReg .x18 = s.getReg .x17 ∧
      RegsPreserved [.x18] s u ∧ u.mem = s.mem := by
  have hh := symRun_reloc startRightRun rfl startRight_at s hp (by trivial)
  obtain ⟨v,hv,pv,rv,gv,mv⟩ : ∃ v, Steps verifyImage s 1 1 v ∧ v.pc = 0x2620 ∧
      v.getReg .x18 = s.getReg .x17 ∧ RegsPreserved [.x18] s v ∧ v.mem = s.mem :=
    ⟨_,hh,rfl,rfl,SymState.regsPreserved rfl s _,rfl⟩
  have hf : fetch verifyImage v = some (.base (.JAL .x0 12)) := by unfold fetch;rw [pv];rfl
  have hj : Steps verifyImage v 1 1 (execInstrBr v (.JAL .x0 12)) :=
    Steps.step hf rfl (.refl _)
  have hs : Steps verifyImage v 1 1 (v.setPC 0x262c) := by
    simp only [execInstrBr,pv] at hj; exact hj
  exact ⟨_,hv.trans hs,rfl,rv,gv,mv⟩

structure Selected (s u : MachineState) (l n t r i : ℕ) : Prop where
  pc : u.pc = 0x258c
  index : u.getReg .x9 = BitVec.ofNat 64 i
  lo : u.getReg .x11 = lo64 (need l n t r)
  hi : u.getReg .x12 = hi64 (need l n t r)
  lower : t - (w l - 1) ≤ i
  upper : i ≤ t
  bracket : Bracket l n (need l n t r) i i
  regs : RegsPreserved needRegs s u
  mem : u.mem = s.mem

/-- Up to 66 choices give at most seven binary search iterations.
The initial equality branch skips the loop entirely. -/
theorem find_digit {s : MachineState} {l n t r : ℕ} (h : ReadRank s l n t r)
    (hl : l < 4) (hn : n < L l) (ht : t ≤ V l) (hr : r < coef (w l) (n+1) t) :
    ∃ u k i, Steps verifyImage s k k u ∧ k ≤ 99 ∧ Selected s u l n t r i := by
  obtain ⟨v,hv,cv⟩ := need_steps h hl hn ht hr
  have hB := initial_bracket hl hn ht hr
  have hp := cv.pc
  split at hp
  · rename_i he
    obtain ⟨u,hu,pu,ru,gu,mu⟩ := run_right hp
    have hg : RegsPreserved needRegs s u := cv.regs.trans gu (fun _ => id) (by simp [needRegs])
    have hm := mu.trans cv.mem
    have h' : Search u l n (need l n t r) (t-(w l - 1)) t :=
      ⟨pu,h.tab.keep hl hn (fun x _ => congrFun hm x),(hg _ (by decide)).trans h.ptr,
        (gu _ (by decide)).trans cv.left,ru.trans ((cv.regs _ (by decide)).trans h.sum),
        (gu _ (by decide)).trans cv.lo,(gu _ (by decide)).trans cv.hi⟩
    have ht' : need l n t r < 2^128 := (Nat.sub_le _ _).trans_lt (fits hl hn ht)
    obtain ⟨y,k,i,hy,hk,cy⟩ := binary_steps hl hn ht' 7 h' he ht hB (by have := smallW hl;omega)
    refine ⟨_,_,i,(hv.trans hu).trans hy,by omega,cy.pc,cy.index,
      (cy.regs _ (by decide)).trans h'.lo,(cy.regs _ (by decide)).trans h'.hi,cy.lower,
      cy.upper,cy.bracket,hg.trans cy.regs (fun _ => id) ?_,cy.mem.trans hm⟩
    simp [needRegs,searchRegs]
  · rename_i he
    have he' : t - (w l - 1) = t := by omega
    rw [he'] at hB
    exact ⟨v,13,t,hv,by decide,hp,by rw [cv.left,he'],cv.lo,cv.hi,he'.le,le_rfl,
      hB,cv.regs,cv.mem⟩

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

/-- 12 instructions, 12 ordinary cycles. -/
def storeDigitCode : List (BitVec 32) := [
  0x00449913#32, 0x012e8933#32, 0x00093983#32, 0x00893903#32, 0x409888b3#32,
  0x00b9ba33#32, 0x40c90633#32, 0x41460633#32, 0x40b985b3#32, 0x00351913#32,
  0x01238933#32, 0x01193023#32]

shrincs_block storeDigitRun := symRun {noAlias := true} storeDigitCode 0x1000#64 12

theorem storeDigit_at : CodeAt verifyImage 0x258c#64 storeDigitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def bumpDigitCode : List (BitVec 32) := [
  0x01c8c8b3#32, 0x0018b893#32, 0x01130333#32, 0x00150513#32, 0x00d538b3#32,
  0x411008b3#32, 0x01e8f8b3#32, 0x00489893#32, 0x011e8eb3#32, 0x00048893#32,
  0x09f50263#32]

shrincs_block bumpDigitRun := symRun {noAlias := true} bumpDigitCode 0x1000#64 11

theorem bumpDigit_at : CodeAt verifyImage 0x25bc#64 bumpDigitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def digsBase : Word := 0x12428
def digs (j : ℕ) := cell digsBase j

theorem digs_room : room digsBase 22 := by unfold room; decide

theorem digs_address (j : ℕ) : digsBase + (BitVec.ofNat 64 j <<< 3) = digs j := by
  unfold digs cell
  congr 1
  rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,show 2^3=8 by rfl,Nat.mul_comm 8 j,Nat.mod_mul_mod]

theorem digs_nat {j : ℕ} (hj : j ≤ 22) : (digs j).toNat = 74792 + 8*j :=
  cell_nat digs_room hj

theorem smallL {l : ℕ} (hl : l < 4) : 20 ≤ L l ∧ L l ≤ 22 := by interval_cases l <;> decide

structure Counters (s : MachineState) (l j f : ℕ) : Prop where
  full : s.getReg .x6 = BitVec.ofNat 64 f
  base : s.getReg .x7 = digsBase
  index : s.getReg .x10 = BitVec.ofNat 64 j
  len : s.getReg .x13 = BitVec.ofNat 64 (L l)
  cap : s.getReg .x28 = BitVec.ofNat 64 (w l - 1)
  stride : s.getReg .x30 = ~~~(BitVec.ofNat 64 (V l))
  stop : s.getReg .x31 = BitVec.ofNat 64 (L l)

theorem Counters.keep {s u : MachineState} {l j f : ℕ} (h : Counters s l j f)
    (hg : RegsPreserved (.x17 :: needRegs) s u) : Counters u l j f :=
  ⟨(hg _ (by decide)).trans h.full,(hg _ (by decide)).trans h.base,
    (hg _ (by decide)).trans h.index,(hg _ (by decide)).trans h.len,
    (hg _ (by decide)).trans h.cap,(hg _ (by decide)).trans h.stride,
    (hg _ (by decide)).trans h.stop⟩

structure Stored (s u : MachineState) (j i d q : ℕ) : Prop where
  pc : u.pc = 0x25bc
  next : u.getReg .x9 = BitVec.ofNat 64 i
  lo : u.getReg .x11 = lo64 q
  hi : u.getReg .x12 = hi64 q
  digit : u.getReg .x17 = BitVec.ofNat 64 d
  regs : RegsPreserved (.x17 :: needRegs) s u
  mem : ∀ a, u.getMem a = if a = digs j then BitVec.ofNat 64 d else s.getMem a

theorem store_digit {s v : MachineState} {l n t r i j f : ℕ} (h : ReadRank s l n t r)
    (hc : Counters s l j f) (hv : Selected s v l n t r i)
    (hl : l < 4) (hn : n < L l) (ht : t ≤ V l) (hj : j < L l) :
    ∃ u, Steps verifyImage v 12 12 u ∧ Stored s u j i (t-i) (pref l n (i+1) - need l n t r) := by
  have hi := hv.upper.trans ht
  have ha := loadable hl hn hi
  have hj' := hj.trans_le (smallL hl).2
  have hp := (hv.regs _ (by decide : Reg.x29 ∉ needRegs)).trans h.ptr
  have hb := (hv.regs _ (by decide : Reg.x7 ∉ needRegs)).trans hc.base
  have hx := (hv.regs _ (by decide : Reg.x10 ∉ needRegs)).trans hc.index
  have hs := (hv.regs _ (by decide : Reg.x17 ∉ needRegs)).trans h.sum
  have ho : storeDigitRun.res.obligs v := by
    simp only [Result.obligs,storeDigitRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,hv.index,hp,hb,hx,show (4#64).toNat % 64 = 4 by rfl,row_address,
      show (3#64).toNat % 64 = 3 by rfl,digs_address,show 0#64 = (0 : Word) by rfl,add_zero]
    repeat' first | constructor | exact ha.1 | exact ha.2.1 | exact cell_valid digs_room hj'
  have hh := symRun_reloc storeDigitRun rfl storeDigit_at v hv.pc ho
  have memEq (a : Word) : v.getMem a = s.getMem a := congrFun hv.mem a
  have hv₀ := (memEq _).trans (h.tab _ hi).1
  have hv₁ := (memEq _).trans (h.tab _ hi).2
  have hq : pref l n (i+1) - need l n t r < 2^128 := (Nat.sub_le _ _).trans_lt (fits hl hn hi)
  obtain ⟨lo,high⟩ := diff128 (Nat.add_sub_of_le hv.bracket.right_ge) hq
  unfold borrow at high
  have he := bv_ofNat_sub hv.upper ((ht.trans (smallV hl)).trans_lt (by decide))
  refine ⟨_,hh,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp only [SymState.toState_getReg,storeDigitRun.res,RegFile.get,E.eval,hv.index]
  · simp only [SymState.toState_getReg,storeDigitRun.res,RegFile.get,E.eval,BinOp.eval,
      hv.index,hp,hv.lo,show (4#64).toNat % 64 = 4 by rfl,row_address,hv₀,lo]
  · simp only [SymState.toState_getReg,storeDigitRun.res,RegFile.get,E.eval,BinOp.eval,
      hv.index,hp,hv.lo,hv.hi,show (4#64).toNat % 64 = 4 by rfl,row_address,hv₀,hv₁,high]
  · simp only [SymState.toState_getReg,storeDigitRun.res,RegFile.get,E.eval,BinOp.eval,
      hv.index,hs,he]
  · exact hv.regs.trans (SymState.regsPreserved (clob := .x17 :: needRegs) rfl v _)
      (fun r hr => List.mem_cons_of_mem _ hr) (fun _ => id)
  · intro a
    simp only [SymState.toState_getMem,storeDigitRun.res,memEval,Addr.eval,E.eval,
      BinOp.eval,hv.index,hb,hx,hs,he,show (3#64).toNat % 64 = 3 by rfl,digs_address,
      show 0#64 = (0 : Word) by rfl,add_zero]
    rw [memEq]

theorem prev_row (l n : ℕ) :
    rowPtr l (n+1) + ((~~~(BitVec.ofNat 64 (V l))) <<< 4) = rowPtr l n := by
  have e : (~~~(BitVec.ofNat 64 (V l))) <<< 4 =
      -BitVec.ofNat 64 (16*(V l + 1)) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.not_eq_neg_add,
      show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 by rfl,
      show 1#64 = BitVec.ofNat 64 1 by rfl,← neg_add',neg_mul,
      bv_ofNat_add,BitVec.ofNat_mul_ofNat,Nat.mul_comm]
  rw [e,← sub_eq_add_neg,sub_eq_iff_eq_add,rowPtr,rowPtr,cell,cell,add_assoc,bv_ofNat_add]
  congr 2
  ring

theorem row_update {l j n : ℕ} (hl : l < 4) (hj : j + (n+1) = L l) :
    let k := BitVec.ofNat 64 (j+1)
    let x := (0 : Word) - (if k.ult (BitVec.ofNat 64 (L l)) then 1 else 0)
    rowPtr l n + ((x &&& ~~~(BitVec.ofNat 64 (V l))) <<< 4) = rowPtr l (n-1) := by
  have := smallL hl
  simp only [BitVec.ult_iff_toNat_lt,bv_ofNat_toNat_of_lt (by omega : j+1 < 2^64),
    bv_ofNat_toNat_of_lt (by omega : L l < 2^64)]
  cases n with
  | zero =>
    rw [if_neg (by omega),sub_self,show (0 : Word) = 0#64 by rfl,BitVec.zero_and,
      show 0#64 <<< 4 = (0 : Word) by rfl,add_zero]
  | succ n =>
    rw [if_pos (by omega),show (0 : Word)-1 = BitVec.allOnes 64 by rfl,BitVec.allOnes_and]
    exact prev_row l n

def hit (l d : ℕ) := if d = w l - 1 then 1 else 0

theorem full_count {l d : ℕ} (hl : l < 4) (hd : d < w l) (f : ℕ) :
    BitVec.ofNat 64 f + (if (BitVec.ofNat 64 d ^^^ BitVec.ofNat 64 (w l-1)).ult 1#64
       then 1 else 0) = BitVec.ofNat 64 (f + hit l d) := by
  have hh (x : Word) : x.ult 1#64 = true ↔ x = 0#64 := by
    rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_eq,show (1#64).toNat = 1 by rfl,
      show (0#64).toNat = 0 by rfl];omega
  have := smallW hl
  simp only [hh,BitVec.xor_eq_zero_iff,BitVec.toNat_eq (x := BitVec.ofNat 64 d),
    bv_ofNat_toNat_of_lt (by omega : d < 2^64),bv_ofNat_toNat_of_lt (by omega : w l - 1 < 2^64),
    hit,BitVec.ofNat_add]
  split <;> rfl

def digitRegs : List Reg := .x6 :: .x10 :: .x29 :: .x17 :: needRegs

structure Position (s : MachineState) (l n t r : ℕ) : Prop where
  pc : s.pc = if n = 0 then 0x2668 else 0x25e8
  ptr : s.getReg .x29 = rowPtr l (n-1)
  sum : s.getReg .x17 = BitVec.ofNat 64 t
  lo : s.getReg .x11 = lo64 r
  hi : s.getReg .x12 = hi64 r
  last : n = 0 → s.getReg .x9 = BitVec.ofNat 64 t

structure NextDigit (s u : MachineState) (l j n i d q f : ℕ) : Prop where
  pos : Position u l n i q
  cnt : Counters u l (j+1) (f+hit l d)
  regs : RegsPreserved digitRegs s u
  mem : ∀ a, u.getMem a = if a = digs j then BitVec.ofNat 64 d else s.getMem a

def incRegs : List Reg := [.x6,.x10,.x17,.x29]

theorem bump_digit {s v : MachineState} {l n t r j i d q f : ℕ} (h : ReadRank s l n t r)
    (hc : Counters s l j f) (hv : Stored s v j i d q) (hl : l < 4)
    (hj : j+(n+1) = L l) (hd : d < w l) :
    ∃ u, Steps verifyImage v 11 11 u ∧ NextDigit s u l j n i d q f := by
  have hh := symRun_reloc bumpDigitRun rfl bumpDigit_at v hv.pc (by trivial)
  have cv := hc.keep hv.regs
  have ptr := (hv.regs _ (by decide : Reg.x29 ∉ .x17 :: needRegs)).trans h.ptr
  have hL := smallL hl
  obtain ⟨u,hu,pu,su,fu,ju,tu,gu,mu⟩ : ∃ u, Steps verifyImage v 11 11 u ∧
      u.pc = (if n = 0 then 0x2668 else 0x25e8) ∧
      u.getReg .x17 = BitVec.ofNat 64 i ∧ u.getReg .x6 = BitVec.ofNat 64 (f+hit l d) ∧
      u.getReg .x10 = BitVec.ofNat 64 (j+1) ∧ u.getReg .x29 = rowPtr l (n-1) ∧
      RegsPreserved incRegs v u ∧ u.mem = v.mem := by
    refine ⟨_,hh,?_,?_,?_,?_,?_,SymState.regsPreserved rfl v _,rfl⟩
    all_goals simp only [SymState.toState_pc,SymState.toState_getReg,bumpDigitRun.res,
      RegFile.get,E.eval,BinOp.eval,CmpOp.eval,cv.index,cv.full,cv.len,cv.stop,cv.cap,
      cv.stride,hv.digit,hv.next,ptr,bv_ofNat_add,beq_iff_eq,
      show (4#64).toNat % 64 = 4 by rfl]
    · simp only [BitVec.toNat_eq (x := BitVec.ofNat 64 (j+1)),bv_ofNat_toNat_of_lt (by omega : j+1 < 2^64),
        bv_ofNat_toNat_of_lt (by omega : L l < 2^64),show j+1 = L l ↔ n = 0 by omega]
      split <;> rfl
    · exact full_count hl hd f
    · exact row_update hl hj
  refine ⟨u,hu,⟨pu,tu,su,(gu _ (by decide)).trans hv.lo,(gu _ (by decide)).trans hv.hi,
      fun _ => (gu _ (by decide)).trans hv.next⟩,
    ⟨fu,(gu _ (by decide)).trans cv.base,ju,(gu _ (by decide)).trans cv.len,
      (gu _ (by decide)).trans cv.cap,(gu _ (by decide)).trans cv.stride,
      (gu _ (by decide)).trans cv.stop⟩,hv.regs.trans gu ?_ ?_,fun a => (congrFun mu a).trans (hv.mem a)⟩
  · intro r hr;exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  · simp [incRegs,digitRegs]

def HasRows (s : MachineState) (l : ℕ) : Prop := ∀ n < L l, PrefixRow s l n

theorem HasRows.after {s u : MachineState} {l j n i d q f : ℕ}
    (h : HasRows s l) (hl : l < 4) (hj : j < L l) (hu : NextDigit s u l j n i d q f) :
    HasRows u l := by
  intro k hk
  apply (h k hk).keep hl hk
  intro a ha
  rw [hu.mem,if_neg]
  intro he
  rw [he,digs_nat (hj.trans_le (smallL hl).2).le] at ha
  have := smallL hl
  omega

structure Emitted (s u : MachineState) (l j f n t : ℕ) (ds : List ℕ) : Prop where
  pc : u.pc = 0x2668
  zero : u.getReg .x9 = 0
  full : u.getReg .x6 = BitVec.ofNat 64 (f + ds.count (w l - 1))
  len : ds.length = n
  sum : ds.sum = t
  digits : ∀ d ∈ ds, d < w l
  data : ∀ k < n, u.getMem (digs (j+k)) = BitVec.ofNat 64 (ds.getD k 0)
  regs : RegsPreserved digitRegs s u
  mem : ∀ a, (∀ k < n, a ≠ digs (j+k)) → u.getMem a = s.getMem a

theorem Emitted.cons {s u v : MachineState} {l j f n t i d q : ℕ} {ds : List ℕ}
    (hv : Emitted u v l (j+1) (f + hit l d) n i ds) (hl : l < 4)
    (hj : j+(n+1) = L l) (hd : d < w l) (ht : d+i=t) (hu : NextDigit s u l j n i d q f) :
    Emitted s v l j f (n+1) t (d::ds) := by
  have := smallL hl
  refine ⟨hv.pc,hv.zero,?_,by rw [List.length_cons,hv.len],by rw [List.sum_cons,hv.sum,ht],
    ?_,?_,hu.regs.trans hv.regs (fun _ => id) (fun _ => id),?_⟩
  · rw [hv.full,List.count_cons]
    simp only [hit,beq_iff_eq]
    congr 1;omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact hd
    · exact hv.digits x h
  · intro k hk
    cases k with
    | zero =>
      have hne (k : ℕ) (hk : k < n) : digs j ≠ digs (j+1+k) :=
        cell_ne digs_room (by omega) (by omega) (by omega)
      rw [Nat.add_zero,hv.mem _ hne,hu.mem,if_pos rfl,List.getD_cons_zero]
    | succ k =>
      rw [show j+(k+1) = j+1+k by omega,List.getD_cons_succ]
      exact hv.data k (by omega)
  · intro a ha
    have he (k : ℕ) (hk : k < n) : a ≠ digs (j+1+k) := by
      rw [show j+1+k = j+(k+1) by omega];exact ha _ (by omega)
    rw [hv.mem _ he,hu.mem,if_neg (show a ≠ digs j from ha 0 (by omega))]

theorem digit_loop {l : ℕ} (hl : l < 4) (n : ℕ) {s : MachineState} {j f t r : ℕ}
    (h : Position s l n t r) (hc : Counters s l j f) (hs : HasRows s l) (hj : j+n=L l)
    (ht : t ≤ V l) (hr : r < coef (w l) n t) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 122*n ∧
      Emitted s u l j f n t (HT.unrank (w l) n t r) := by
  induction n generalizing s j f t r with
  | zero =>
    obtain ⟨rfl,rfl⟩ := done_spec hl ht hr
    rw [HT.unrank]
    exact ⟨s,0,.refl _,le_rfl,by simpa using h.pc,h.last rfl,
      by simpa using hc.full,rfl,rfl,by simp,by simp,.refl _ _,fun _ _ => rfl⟩
  | succ n ih =>
    have hn : n < L l := by omega
    have hh : ReadRank s l n t r :=
      ⟨by simpa using h.pc,hs _ hn,h.ptr,hc.cap,h.sum,h.lo,h.hi⟩
    obtain ⟨v,k,i,hv,hk,cv⟩ := find_digit hh hl hn ht hr
    obtain ⟨he,hq,hd⟩ := digit_spec hl hn ht hr cv.lower cv.upper cv.bracket
    obtain ⟨a,ha,ca⟩ := store_digit hh hc cv hl hn ht (by omega)
    obtain ⟨b,hb,cb⟩ := bump_digit hh hc ca hl hj hd
    obtain ⟨u,m,hu,hm,cu⟩ := ih cb.pos cb.cnt (hs.after hl (by omega) cb) (by omega)
      (cv.upper.trans ht) hq
    rw [he]
    exact ⟨_,_,((hv.trans ha).trans hb).trans hu,by omega,
      cu.cons hl hj hd (Nat.sub_add_cancel cv.upper) cb⟩

def wordDigits (l r : ℕ) : List ℕ := HT.unrank (w l) (L l) (V l) r

theorem word_loop {s : MachineState} {l r : ℕ} (hl : l < 4) (hr : r < NX l)
    (h : Position s l (L l) (V l) r) (hc : Counters s l 0 0) (hs : HasRows s l) :
    ∃ u k, Steps verifyImage s k k u ∧ k ≤ 2684 ∧
      Emitted s u l 0 0 (L l) (V l) (wordDigits l r) := by
  obtain ⟨u,k,hu,hk,cu⟩ := digit_loop hl (L l) h hc hs (Nat.zero_add _) le_rfl (origin_rank hl hr)
  exact ⟨_,_,hu,by have := smallL hl;omega,cu⟩

def foldedOK (l : ℕ) (ds : List ℕ) : Bool :=
  let a := L l - 3
  !foldBad (fM l) (ds.getD a 0) (ds.getD (a+1) 0) (ds.getD (a+2) 0)

theorem Emitted.valid {s u : MachineState} {l : ℕ} {ds : List ℕ}
    (h : Emitted s u l 0 0 (L l) (V l) ds) :
    HT.validDigits l ds = (decide (ds.count (w l - 1) ≤ 2) && foldedOK l ds) := by
  have ha : ds.all (fun d => decide (d < w l)) = true :=
    List.all_eq_true.mpr (fun d hd => decide_eq_true (h.digits d hd))
  simp only [HT.validDigits,h.len,h.sum,beq_self_eq_true,ha,Bool.true_and,foldedOK]

theorem Emitted.keep {s u : MachineState} {l : ℕ} {ds : List ℕ}
    (h : Emitted s u l 0 0 (L l) (V l) ds) (hl : l < 4)
    (a : Word) (ha : a.toNat < 74792 ∨ 74968 ≤ a.toNat) :
    u.getMem a = s.getMem a := by
  apply h.mem
  intro k hk he
  have := smallL hl
  rw [he,digs_nat (by omega)] at ha
  omega

theorem Emitted.get {s u : MachineState} {l : ℕ} {ds : List ℕ}
    (h : Emitted s u l 0 0 (L l) (V l) ds) (hl : l < 4) {k : ℕ} (hk : k < L l) :
    (u.getMem (digs k)).toNat = ds.getD k 0 ∧ ds.getD k 0 < w l := by
  have hd : ds.getD k 0 < w l := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [h.len];exact hk)]
    exact h.digits _ (List.getElem_mem _)
  have hg := h.data k hk
  rw [Nat.zero_add] at hg
  exact ⟨by rw [hg,bv_ofNat_toNat_of_lt (by have := smallW hl;omega)],hd⟩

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

/-- 13 instructions, 13 ordinary cycles. -/
def layerIdxCode : List (BitVec 32) := [
  0x00351793#32, 0x00f916b7#32, 0x96068693#32, 0x00f686b3#32, 0x0006b683#32,
  0x00f91737#32, 0x9e070713#32, 0x00f70733#32, 0x00f91837#32, 0x94080813#32,
  0x00200893#32, 0x00f807b3#32, 0x01150863#32]

shrincs_block layerIdxRun := symRun {noAlias := true} layerIdxCode 0x1000#64 13

theorem layerIdx_at : CodeAt verifyImage 0x24c8#64 layerIdxCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def ptrOneCode : List (BitVec 32) := [
  0x00fbaeb7#32, 0x8a0e8e93#32, 0x00c0006f#32]

shrincs_block ptrOneRun := symRun {noAlias := true} ptrOneCode 0x1000#64 3

theorem ptrOne_at : CodeAt verifyImage 0x24fc#64 ptrOneCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def ptrTwoCode : List (BitVec 32) := [
  0x00fdceb7#32, 0xbe0e8e93#32]

shrincs_block ptrTwoRun := symRun {noAlias := true} ptrTwoCode 0x1000#64 2

theorem ptrTwo_at : CodeAt verifyImage 0x2508#64 ptrTwoCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def rowSetupCode : List (BitVec 32) := [
  0x00073e03#32, 0x0007b883#32, 0xffe68793#32, 0xfff68713#32, 0x00051663#32]

shrincs_block rowSetupRun := symRun {noAlias := true} rowSetupCode 0x1000#64 5

theorem rowSetup_at : CodeAt verifyImage 0x2510#64 rowSetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def ptrZeroCode : List (BitVec 32) := [
  0x00f91eb7#32, 0x760e8e93#32]

shrincs_block ptrZeroRun := symRun {noAlias := true} ptrZeroCode 0x1000#64 2

theorem ptrZero_at : CodeAt verifyImage 0x2524#64 ptrZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 24 instructions, 27 ordinary cycles. -/
def digitFrameCode : List (BitVec 32) := [
  0xfc010113#32, 0x02113c23#32, 0x02813823#32, 0x02913423#32, 0x03213023#32,
  0x01313c23#32, 0x01413823#32, 0x01513423#32, 0x04010413#32, 0x00000313#32,
  0x00000513#32, 0xffd68293#32, 0xfffe0e13#32, 0x0017d813#32, 0x00188393#32,
  0x027703b3#32, 0x00439393#32, 0x007e8eb3#32, 0xfff8cf13#32, 0x0016bf93#32,
  0x01f68fb3#32, 0x000123b7#32, 0x42838393#32, 0x0600006f#32]

shrincs_block digitFrameRun := symRun {noAlias := true} digitFrameCode 0x1000#64 24

theorem digitFrame_at : CodeAt verifyImage 0x252c#64 digitFrameCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def lengths (l : ℕ) : Word := BitVec.ofNat 64 (8*l) + 16320864#64
def widths (l : ℕ) : Word := BitVec.ofNat 64 (8*l) + 16320992#64
def sums (l : ℕ) : Word := BitVec.ofNat 64 (8*l) + 16320832#64

structure Parameters (s : MachineState) (l : ℕ) : Prop where
  len : s.getMem (lengths l) = BitVec.ofNat 64 (L l)
  width : s.getMem (widths l) = BitVec.ofNat 64 (w l)
  sum : s.getMem (sums l) = BitVec.ofNat 64 (V l)

theorem loaded_params {l : ℕ} (hl : l < 4) : Parameters Caller.verifier.loaded l := by
  constructor
  · apply image_word .verifier (6+l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
    interval_cases l <;> decide +kernel
  · apply image_word .verifier (22+l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
    interval_cases l <;> decide +kernel
  · apply image_word .verifier (2+l) _ _ (by interval_cases l <;> decide)
      (by change _ ≤ verifyData.length;rw [verifyData_length];omega)
    interval_cases l <;> decide +kernel

def idxRegs : List Reg := [.x13,.x14,.x15,.x16,.x17,.x28,.x29]

structure Indexed (s v : MachineState) (l : ℕ) : Prop where
  pc : v.pc = if l = 2 then 0x2508 else 0x24fc
  len : v.getReg .x13 = BitVec.ofNat 64 (L l)
  width : v.getReg .x14 = widths l
  sum : v.getReg .x15 = sums l
  regs : RegsPreserved idxRegs s v
  mem : v.mem = s.mem

theorem index_layer {s : MachineState} {l r : ℕ} (h : AtUnrank s l r) (hl : l < 4)
    (hp : Parameters s l) : ∃ v, Steps verifyImage s 13 13 v ∧ Indexed s v l := by
  have he : s.getReg .x10 = BitVec.ofNat 64 l := by rw [← h.layer];simp
  have hx : (BitVec.ofNat 64 l <<< 3) = BitVec.ofNat 64 (8*l) := by interval_cases l <;> decide
  have ho : layerIdxRun.res.obligs s := by
    simp only [Result.obligs,layerIdxRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,he,show (3#64).toNat % 64 = 3 by rfl,hx]
    interval_cases l <;> decide
  have hh := symRun_reloc layerIdxRun rfl layerIdx_at s h.pc ho
  refine ⟨_,hh,?_,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  all_goals simp only [SymState.toState_pc,SymState.toState_getReg,layerIdxRun.res,
    RegFile.get,E.eval,BinOp.eval,CmpOp.eval,he,show (3#64).toNat % 64 = 3 by rfl,hx]
  · interval_cases l <;> rfl
  · exact hp.len
  · rfl
  · rfl

def firstTable (l : ℕ) : Word := if l = 2 then 16628704 else 16488608

theorem choose_table {s : MachineState} {l : ℕ}
    (hp : s.pc = if l = 2 then 0x2508 else 0x24fc) :
    ∃ v k, Steps verifyImage s k k v ∧ k ≤ 3 ∧ v.pc = 0x2510 ∧
      v.getReg .x29 = firstTable l ∧ RegsPreserved [.x29] s v ∧ v.mem = s.mem := by
  unfold firstTable
  split at hp
  · rename_i he
    have hh := symRun_reloc ptrTwoRun rfl ptrTwo_at s hp (by trivial)
    rw [if_pos he]
    exact ⟨_,_,hh,by decide,rfl,rfl,SymState.regsPreserved rfl s _,rfl⟩
  · rename_i he
    have hh := symRun_reloc ptrOneRun rfl ptrOne_at s hp (by trivial)
    rw [if_neg he]
    exact ⟨_,_,hh,by decide,rfl,rfl,SymState.regsPreserved rfl s _,rfl⟩

structure Prepared (s v : MachineState) (l : ℕ) : Prop where
  pc : v.pc = 0x252c
  len : v.getReg .x13 = BitVec.ofNat 64 (L l)
  last : v.getReg .x14 = BitVec.ofNat 64 (L l-1)
  prev : v.getReg .x15 = BitVec.ofNat 64 (L l-2)
  sum : v.getReg .x17 = BitVec.ofNat 64 (V l)
  width : v.getReg .x28 = BitVec.ofNat 64 (w l)
  tab : v.getReg .x29 = rowPtr l 0
  regs : RegsPreserved idxRegs s v
  mem : v.mem = s.mem

theorem choose_zero {s : MachineState} {l : ℕ} (hl : l < 4)
    (hp : s.pc = if l = 0 then 0x2524 else 0x252c) (ht : s.getReg .x29 = firstTable l) :
    ∃ v k, Steps verifyImage s k k v ∧ k ≤ 2 ∧ v.pc = 0x252c ∧
      v.getReg .x29 = rowPtr l 0 ∧ RegsPreserved [.x29] s v ∧ v.mem = s.mem := by
  split at hp
  · rename_i he
    subst l
    have hh := symRun_reloc ptrZeroRun rfl ptrZero_at s hp (by trivial)
    exact ⟨_,_,hh,by decide,rfl,rfl,SymState.regsPreserved rfl s _,rfl⟩
  · rename_i he
    refine ⟨s,0,.refl _,by decide,hp,?_,.refl _ _,rfl⟩
    rw [ht]
    interval_cases l <;> first | rfl | contradiction

theorem prepare {s : MachineState} {l r : ℕ} (h : AtUnrank s l r) (hl : l < 4)
    (hp : Parameters s l) : ∃ v k, Steps verifyImage s k k v ∧ k ≤ 23 ∧ Prepared s v l := by
  obtain ⟨v,hv,cv⟩ := index_layer h hl hp
  obtain ⟨t,k,ht,hk,pt,tt,gt,mt⟩ := choose_table cv.pc
  have hlen := (gt _ (by decide : Reg.x13 ∉ [.x29])).trans cv.len
  have hwidth := (gt _ (by decide : Reg.x14 ∉ [.x29])).trans cv.width
  have hsum := (gt _ (by decide : Reg.x15 ∉ [.x29])).trans cv.sum
  have hreg : RegsPreserved idxRegs s t :=
    cv.regs.trans gt (fun _ => id) (by simp [idxRegs])
  have he : t.getReg .x10 = BitVec.ofNat 64 l := by
    rw [hreg _ (by decide),← h.layer];simp
  have hw : t.getMem (widths l) = BitVec.ofNat 64 (w l) :=
    (congrFun (mt.trans cv.mem) _).trans hp.width
  have hs : t.getMem (sums l) = BitVec.ofNat 64 (V l) :=
    (congrFun (mt.trans cv.mem) _).trans hp.sum
  have ho : rowSetupRun.res.obligs t := by
    simp only [Result.obligs,rowSetupRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hwidth,hsum]
    interval_cases l <;> decide
  have hh := symRun_reloc rowSetupRun rfl rowSetup_at t pt ho
  obtain ⟨u,hu,pu,au,bu,su,wu,gu,mu⟩ : ∃ u, Steps verifyImage t 5 5 u ∧
      u.pc = (if l = 0 then 0x2524 else 0x252c) ∧
      u.getReg .x14 = BitVec.ofNat 64 (L l-1) ∧ u.getReg .x15 = BitVec.ofNat 64 (L l-2) ∧
      u.getReg .x17 = BitVec.ofNat 64 (V l) ∧ u.getReg .x28 = BitVec.ofNat 64 (w l) ∧
      RegsPreserved [.x14,.x15,.x17,.x28] t u ∧ u.mem = t.mem := by
    refine ⟨_,hh,?_,?_,?_,?_,?_,SymState.regsPreserved rfl t _,rfl⟩
    all_goals simp only [SymState.toState_pc,SymState.toState_getReg,rowSetupRun.res,
      RegFile.get,E.eval,BinOp.eval,CmpOp.eval,he,hlen,hwidth,hsum,hw,hs]
    all_goals interval_cases l <;> rfl
  obtain ⟨z,m,hz,hm,pz,tz,gz,mz⟩ := choose_zero hl pu ((gu _ (by decide)).trans tt)
  have hg : RegsPreserved idxRegs s u :=
    hreg.trans gu (fun _ => id) (by simp [idxRegs])
  exact ⟨_,_,((hv.trans ht).trans hu).trans hz,by omega,pz,
    (gz _ (by decide)).trans ((gu _ (by decide)).trans hlen),
    (gz _ (by decide)).trans au,(gz _ (by decide)).trans bu,(gz _ (by decide)).trans su,
    (gz _ (by decide)).trans wu,tz,hg.trans gz (fun _ => id) (by simp [idxRegs]),
    mz.trans (mu.trans (mt.trans cv.mem))⟩

def stacked (s : MachineState) := digitFrameRun.res.st.toState s 0x25e8

theorem stack_steps (s : MachineState) (hp : s.pc = 0x252c) (hs : s.getReg .x2 = 16320336) :
    Steps verifyImage s 24 27 (stacked s) := by
  have ho : digitFrameRun.res.obligs s := by
    simp only [Result.obligs,digitFrameRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    repeat' apply And.intro
    all_goals decide
  exact symRun_reloc digitFrameRun rfl digitFrame_at s hp ho

def outsideStack (a : Word) := a.toNat < 16320272 ∨ 16320336 ≤ a.toNat

theorem stack_keeps (s : MachineState) (hs : s.getReg .x2 = 16320336) (a : Word)
    (ha : outsideStack a) : (stacked s).getMem a = s.getMem a := by
  rw [stacked,SymState.toState_getMem]
  apply memEval_eq_of_ne
  simp only [digitFrameRun.res,List.forall_mem_cons,Addr.eval,E.eval,hs]
  repeat' apply And.intro
  all_goals first | (intro he; subst a; exact absurd ha (by unfold outsideStack;decide)) | simp

structure Saved (s u : MachineState) : Prop where
  r1 : u.getMem 16320328 = s.getReg .x1
  r8 : u.getMem 16320320 = s.getReg .x8
  r9 : u.getMem 16320312 = s.getReg .x9
  r18 : u.getMem 16320304 = s.getReg .x18
  r19 : u.getMem 16320296 = s.getReg .x19
  r20 : u.getMem 16320288 = s.getReg .x20
  r21 : u.getMem 16320280 = s.getReg .x21

theorem Saved.keep {s u v : MachineState} (h : Saved s u)
    (hm : ∀ a : Word, 16320272 ≤ a.toNat → a.toNat < 16320336 → v.getMem a = u.getMem a) :
    Saved s v :=
  ⟨(hm _ (by decide) (by decide)).trans h.r1,
   (hm _ (by decide) (by decide)).trans h.r8,
   (hm _ (by decide) (by decide)).trans h.r9,
   (hm _ (by decide) (by decide)).trans h.r18,
   (hm _ (by decide) (by decide)).trans h.r19,
   (hm _ (by decide) (by decide)).trans h.r20,
   (hm _ (by decide) (by decide)).trans h.r21⟩

theorem stack_saved {s u : MachineState} (hs : u.getReg .x2 = 16320336)
    (hg : RegsPreserved idxRegs s u) : Saved s (stacked u) := by
  constructor
  all_goals
    rw [stacked,SymState.toState_getMem]
    simp only [digitFrameRun.res,memEval,Addr.eval,E.eval,hs]
  · exact hg .x1 (by decide)
  · exact hg .x8 (by decide)
  · exact hg .x9 (by decide)
  · exact hg .x18 (by decide)
  · exact hg .x19 (by decide)
  · exact hg .x20 (by decide)
  · exact hg .x21 (by decide)

structure EndRegs (s : MachineState) (l : ℕ) : Prop where
  sp : s.getReg .x2 = 16320272
  addr : s.getReg .x7 = digsBase
  first : s.getReg .x5 = BitVec.ofNat 64 (L l-3)
  second : s.getReg .x15 = BitVec.ofNat 64 (L l-2)
  third : s.getReg .x14 = BitVec.ofNat 64 (L l-1)
  m : s.getReg .x16 = BitVec.ofNat 64 (fM l)

def stackRegs : List Reg := [.x2,.x5,.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x16,.x17,
  .x28,.x29,.x30,.x31]

theorem stack_preserved {s v : MachineState} {l : ℕ} (h : Prepared s v l) :
    RegsPreserved stackRegs s (stacked v) :=
  h.regs.trans (SymState.regsPreserved (clob := stackRegs) rfl v _) (by simp [idxRegs,stackRegs])
    (fun _ => id)

theorem init_end {s v : MachineState} {l : ℕ} (h : Prepared s v l)
    (hl : l < 4) (hs : v.getReg .x2 = 16320336) : EndRegs (stacked v) l := by
  constructor
  all_goals simp only [stacked,SymState.toState_getReg,digitFrameRun.res,
    RegFile.get,E.eval,BinOp.eval,h.len,h.prev,h.last,hs]
  all_goals interval_cases l <;> rfl

theorem init_counters {s v : MachineState} {l : ℕ} (h : Prepared s v l)
    (hl : l < 4) : Counters (stacked v) l 0 0 := by
  constructor
  all_goals simp only [stacked,SymState.toState_getReg,digitFrameRun.res,
    RegFile.get,E.eval,BinOp.eval,h.len,h.sum,h.width]
  all_goals interval_cases l <;> rfl

theorem init_position {s v : MachineState} {l r : ℕ} (h : Prepared s v l)
    (hl : l < 4) (hs : AtUnrank s l r) : Position (stacked v) l (L l) (V l) r := by
  have hg := stack_preserved h
  refine ⟨?_,?_,?_,(hg _ (by decide)).trans hs.lo,(hg _ (by decide)).trans hs.hi,?_⟩
  · rw [if_neg (by have := smallL hl;omega)]
    rfl
  · simp only [stacked,SymState.toState_getReg,digitFrameRun.res,
      RegFile.get,E.eval,BinOp.eval,h.sum,h.tab,h.last]
    interval_cases l <;> rfl
  · simp only [stacked,SymState.toState_getReg,digitFrameRun.res,RegFile.get,E.eval,h.sum]
  · have := smallL hl;omega

def insideRegs : List Reg := [.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,
  .x17,.x18,.x19,.x20,.x21,.x28,.x29,.x30,.x31]

structure Unpacked (s u : MachineState) (l : ℕ) (ds : List ℕ) : Prop where
  regs : RegsPreserved insideRegs s u
  saved : Saved s u
  mem : ∀ a, outsideStack a → (a.toNat < 74792 ∨ 74968 ≤ a.toNat) → u.getMem a = s.getMem a
  read : ∀ k < L l, (u.getMem (digs k)).toNat = ds.getD k 0 ∧ ds.getD k 0 < w l
  len : ds.length = L l
  valid : HT.validDigits l ds = (decide (ds.count (w l - 1) ≤ 2) && foldedOK l ds)

structure AtTests (s u : MachineState) (l : ℕ) (ds : List ℕ) : Prop extends Unpacked s u l ds where
  pc : u.pc = 0x2668
  done : u.getReg .x9 = 0
  full : u.getReg .x6 = BitVec.ofNat 64 (ds.count (w l - 1))
  endRegs : EndRegs u l

theorem to_tests {s : MachineState} {l r : ℕ} (h : AtUnrank s l r) (hl : l < 4)
    (hp : Parameters s l) (hsp : s.getReg .x2 = 16320336) (hr : r < NX l)
    (hs : HasRows s l) :
    ∃ u m k, Steps verifyImage s m k u ∧ m ≤ 2731 ∧ k ≤ 2734 ∧ AtTests s u l (wordDigits l r) := by
  obtain ⟨v,n,hv,hn,cv⟩ := prepare h hl hp
  have sp := (cv.regs _ (by decide : Reg.x2 ∉ idxRegs)).trans hsp
  have ht := stack_steps v cv.pc sp
  have ht' : HasRows (stacked v) l :=
    fun i hi => (hs i hi).keep hl hi (fun a ha =>
      (stack_keeps v sp a (Or.inr (by omega))).trans (congrFun cv.mem a))
  obtain ⟨u,k,hu,hk,cu⟩ := word_loop hl hr (init_position cv hl h) (init_counters cv hl) ht'
  have gu := cu.regs
  have sv := stack_saved sp cv.regs
  have hg : RegsPreserved insideRegs s u :=
    (stack_preserved cv).trans gu (by simp [insideRegs,stackRegs])
      (by simp [digitRegs,needRegs,insideRegs])
  have en := init_end cv hl sp
  have eu : EndRegs u l :=
    ⟨(gu _ (by decide)).trans en.sp,(gu _ (by decide)).trans en.addr,
      (gu _ (by decide)).trans en.first,(gu _ (by decide)).trans en.second,
      (gu _ (by decide)).trans en.third,(gu _ (by decide)).trans en.m⟩
  refine ⟨_,_,_,(hv.trans ht).trans hu,by omega,by omega,
    ⟨hg,sv.keep (fun a ha _ => cu.keep hl a (.inr (by omega))),?_,
      fun i hi => cu.get hl hi,cu.len,cu.valid⟩,cu.pc,cu.zero,?_,eu⟩
  · intro a ha hb
    exact (cu.keep hl a hb).trans ((stack_keeps v sp a ha).trans (congrFun cv.mem a))
  · rw [cu.full,Nat.zero_add]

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

/-- 2 instructions, 2 ordinary cycles. -/
def atZeroCode : List (BitVec 32) := [
  0x00000513#32, 0x04049c63#32]

shrincs_block atZeroRun := symRun {noAlias := true} atZeroCode 0x1000#64 2

theorem atZero_at : CodeAt verifyImage 0x2668#64 atZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def atFullCode : List (BitVec 32) := [
  0x00300593#32, 0x04b37863#32]

shrincs_block atFullRun := symRun {noAlias := true} atFullCode 0x1000#64 2

theorem atFull_at : CodeAt verifyImage 0x2670#64 atFullCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def getTripleCode : List (BitVec 32) := [
  0x00329293#32, 0x005382b3#32, 0x0002b583#32, 0x00379793#32, 0x00f387b3#32,
  0x0007b603#32, 0x00371713#32, 0x00e38733#32, 0x00073683#32, 0x00200513#32,
  0xffd80713#32]

shrincs_block getTripleRun := symRun {noAlias := true} getTripleCode 0x1000#64 11

theorem getTriple_at : CodeAt verifyImage 0x2678#64 getTripleCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def foldNoCode : List (BitVec 32) := [
  0x00000513#32]

shrincs_block foldNoRun := symRun {noAlias := true} foldNoCode 0x1000#64 1

theorem foldNo_at : CodeAt verifyImage 0x26c0#64 foldNoCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def foldFiveCode : List (BitVec 32) := [
  0x00500513#32]

shrincs_block foldFiveRun := symRun {noAlias := true} foldFiveCode 0x1000#64 1

theorem foldFive_at : CodeAt verifyImage 0x26b4#64 foldFiveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def foldYesCode : List (BitVec 32) := [
  0xffa80793#32, 0x00100513#32]

shrincs_block foldYesRun := symRun {noAlias := true} foldYesCode 0x1000#64 2

theorem foldYes_at : CodeAt verifyImage 0x26e8#64 foldYesCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def foldBitCode : List (BitVec 32) := [
  0x0105b533#32, 0x00154513#32, 0xfc5ff06f#32]

shrincs_block foldBitRun := symRun {noAlias := true} foldBitCode 0x1000#64 3

theorem foldBit_at : CodeAt verifyImage 0x26f8#64 foldBitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 8 ordinary cycles. -/
def popDigitsCode : List (BitVec 32) := [
  0x03813083#32, 0x03013403#32, 0x02813483#32, 0x02013903#32, 0x01813983#32,
  0x01013a03#32, 0x00813a83#32, 0x04010113#32]

shrincs_block popDigitsRun := symRun {noAlias := true} popDigitsCode 0x1000#64 8

theorem popDigits_at : CodeAt verifyImage 0x26c4#64 popDigitsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem branch_only (s : MachineState) (pc : Word) (i : Instr)
    (hf : fetch verifyImage (initialMachine.setPC pc) = some (.base i))
    (ho : ordinaryStep (s.setPC pc) (.base i) = some (execInstrBr (s.setPC pc) i))
    (hc : instructionCycles (.base i) = 1) :
    Steps verifyImage (s.setPC pc) 1 1 (execInstrBr (s.setPC pc) i) :=
  (Steps.step (s := s.setPC pc) hf ho (.refl _)).of_eq rfl (by rw [hc])


structure Triple (s : MachineState) (m x y z : ℕ) : Prop where
  a : (s.getReg .x11).toNat = x
  b : (s.getReg .x12).toNat = y
  c : (s.getReg .x13).toNat = z
  bound : (s.getReg .x14).toNat = m-3
  dim : (s.getReg .x16).toNat = m
  min : 6 ≤ m

def resultWord (ok : Bool) : Word := if ok then 1 else 0
def foldRegs : List Reg := [.x10,.x15]

def TestRun (s : MachineState) (b : Bool) (limit : ℕ) : Prop :=
  ∃ u k, Steps verifyImage s k k u ∧ k ≤ limit ∧ u.pc = 0x26c4 ∧
    u.getReg .x10 = resultWord b ∧ RegsPreserved foldRegs s u ∧ u.mem = s.mem

theorem TestRun.pre {s u : MachineState} {b : Bool} {n k m : ℕ} (h : TestRun u b n)
    (hu : Steps verifyImage s k k u) (hk : k+n ≤ m) (hg : RegsPreserved foldRegs s u)
    (hm : u.mem = s.mem) : TestRun s b m := by
  obtain ⟨v,i,hv,hi,pv,rv,gv,mv⟩ := h
  exact ⟨v,_,hu.trans hv,by omega,pv,rv,hg.trans gv (fun _ => id) (fun _ => id),mv.trans hm⟩

theorem TestRun.jump {s : MachineState} {p q : Word} {b : Bool} {n k m : ℕ}
    (h : TestRun (s.setPC q) b n) (hu : Steps verifyImage (s.setPC p) k k (s.setPC q))
    (hk : k+n ≤ m) : TestRun (s.setPC p) b m :=
  h.pre hu hk (fun _ _ => rfl) rfl

theorem fold_no (s : MachineState) : TestRun (s.setPC 0x26c0) false 1 := by
  have hh := symRun_reloc foldNoRun rfl foldNo_at (s.setPC 0x26c0) rfl (by trivial)
  exact ⟨_,_,hh,by decide,rfl,rfl,SymState.regsPreserved rfl _ _,rfl⟩

theorem Triple.keep {s u : MachineState} {m x y z : ℕ} (h : Triple s m x y z)
    (g : RegsPreserved foldRegs s u) : Triple u m x y z := by
  refine ⟨?_,?_,?_,?_,?_,h.min⟩ <;> rw [g _ (by decide)]
  · exact h.a
  · exact h.b
  · exact h.c
  · exact h.bound
  · exact h.dim

theorem fold_bit {s : MachineState} {m x y z : ℕ} (h : Triple s m x y z) :
    TestRun (s.setPC 0x26f8) (decide (m ≤ x)) 3 := by
  have hh := symRun_reloc foldBitRun rfl foldBit_at (s.setPC 0x26f8) rfl (by trivial)
  refine ⟨_,_,hh,by decide,rfl,?_,SymState.regsPreserved rfl _ _,rfl⟩
  simp only [SymState.toState_getReg,foldBitRun.res,RegFile.get,E.eval,BinOp.eval,
    MachineState.getReg_setPC,BitVec.ult_iff_toNat_lt,h.a,h.dim,resultWord,decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

theorem at_one (s : MachineState) (h : s.getReg .x10 = 1) :
    TestRun (s.setPC 0x26c4) true 0 :=
  ⟨_,0,.refl _,le_rfl,rfl,h,.refl _ _,rfl⟩

theorem finish_fold {s : MachineState} {m x y z : ℕ} (h : Triple s m x y z)
    (ho : s.getReg .x10 = 1) (h₆ : (s.getReg .x15).toNat = m-6) :
    TestRun (s.setPC 0x26f0) (decide (m-6 ≤ z) || decide (m-3 ≤ y) || decide (m ≤ x)) 5 := by
  have h₀ := branch_only s 0x26f0 (.BGEU .x13 .x15 8148) rfl rfl rfl
  have h₁ := branch_only s 0x26f4 (.BGEU .x12 .x14 8144) rfl rfl rfl
  simp only [execInstrBr,MachineState.getReg_setPC,BitVec.ult_iff_toNat_lt,h.b,h.c,
    h.bound,h₆] at h₀ h₁
  by_cases hz : m-6 ≤ z
  · rw [if_pos (by omega)] at h₀
    rw [show (s.setPC 0x26f0).pc + signExtend13 8148 = 0x26c4 by change (0x26f0 : Word) + _ = _;decide] at h₀
    simp only [decide_eq_true hz,Bool.true_or]
    exact (at_one s ho).jump h₀ (by decide)
  rw [if_neg (by omega)] at h₀
  simp only [decide_eq_false hz,Bool.false_or]
  by_cases hy : m-3 ≤ y
  · rw [if_pos (by omega)] at h₁
    rw [show (s.setPC 0x26f4).pc + signExtend13 8144 = 0x26c4 by change (0x26f4 : Word) + _ = _;decide] at h₁
    simp only [decide_eq_true hy,Bool.true_or]
    exact (at_one s ho).jump (h₀.trans h₁) (by decide)
  rw [if_neg (by omega)] at h₁
  simp only [decide_eq_false hy,Bool.false_or]
  exact (fold_bit h).jump (h₀.trans h₁) (by decide)

theorem fold_third {s : MachineState} {m x y z : ℕ} (h : Triple s m x y z) :
    TestRun (s.setPC 0x26e8) (decide (m-6 ≤ z) || decide (m-3 ≤ y) || decide (m ≤ x)) 7 := by
  have hh := symRun_reloc foldYesRun rfl foldYes_at (s.setPC 0x26e8) rfl (by trivial)
  have hv : ∃ v, Steps verifyImage (s.setPC 0x26e8) 2 2 v ∧ v.pc = 0x26f0 ∧
      v.getReg .x10 = 1 ∧ v.getReg .x15 = s.getReg .x16 + 18446744073709551610#64 ∧
      RegsPreserved foldRegs (s.setPC 0x26e8) v ∧ v.mem = s.mem :=
    ⟨_,hh,rfl,rfl,rfl,SymState.regsPreserved rfl _ _,rfl⟩
  obtain ⟨u,hu,pu,ou,vu,gu,mu⟩ := hv
  have hm : (u.getReg .x15).toNat = m-6 := by
    have := h.min
    have hb := (s.getReg .x16).isLt
    rw [h.dim] at hb
    rw [vu,BitVec.toNat_add,h.dim,show (18446744073709551610#64).toNat = 18446744073709551610 by rfl]
    omega
  have he := finish_fold (h.keep (show RegsPreserved foldRegs s u from gu)) ou hm
  rw [← pu,show u.setPC u.pc = u by rfl] at he
  exact he.pre hu (by decide) gu mu

def lastOK (m x y z : ℕ) := decide (m-6 ≤ z) || decide (m-3 ≤ y) || decide (m ≤ x)
def twoOK (m x y z : ℕ) :=
  (decide (3 ≤ y) || decide (6 ≤ x) || decide (m ≤ z)) && lastOK m x y z

theorem fold_tail {s : MachineState} {m x y z : ℕ} (h : Triple s m x y z)
    (ha : s.getReg .x10 = 5) (hy : y < 3) :
    TestRun (s.setPC 0x26b8) (twoOK m x y z) 9 := by
  have h₀ := branch_only s 0x26b8 (.BLTU .x10 .x11 48) rfl rfl rfl
  have h₁ := branch_only s 0x26bc (.BGEU .x13 .x16 44) rfl rfl rfl
  simp only [execInstrBr,MachineState.getReg_setPC,BitVec.ult_iff_toNat_lt,h.a,h.c,ha,h.dim,
    show (5 : Word).toNat = 5 by rfl] at h₀ h₁
  simp only [twoOK,decide_eq_false (by omega : ¬3 ≤ y),Bool.false_or]
  by_cases hx : 6 ≤ x
  · rw [if_pos (by omega)] at h₀
    simp only [decide_eq_true hx,Bool.true_or,Bool.true_and]
    exact (fold_third h).jump h₀ (by decide)
  rw [if_neg (by omega)] at h₀
  simp only [decide_eq_false hx,Bool.false_or]
  by_cases hz : m ≤ z
  · rw [if_pos (by omega)] at h₁
    simp only [decide_eq_true hz,Bool.true_and]
    exact (fold_third h).jump (h₀.trans h₁) (by decide)
  rw [if_neg (by omega)] at h₁
  simp only [decide_eq_false hz,Bool.false_and]
  exact (fold_no s).jump (h₀.trans h₁) (by decide)

theorem fold_second {s : MachineState} {m x y z : ℕ} (h : Triple s m x y z)
    (ha : s.getReg .x10 = 2) :
    TestRun (s.setPC 0x26b0) (twoOK m x y z) 11 := by
  have h₀ := branch_only s 0x26b0 (.BLTU .x10 .x12 56) rfl rfl rfl
  simp only [execInstrBr,MachineState.getReg_setPC,BitVec.ult_iff_toNat_lt,h.b,ha,
    show (2 : Word).toNat = 2 by rfl] at h₀
  by_cases hy : 3 ≤ y
  · rw [if_pos (by omega)] at h₀
    simp only [twoOK,decide_eq_true hy,Bool.true_or,Bool.true_and]
    exact (fold_third h).jump h₀ (by decide)
  rw [if_neg (by omega)] at h₀
  have hh := symRun_reloc foldFiveRun rfl foldFive_at (s.setPC 0x26b4) rfl (by trivial)
  have hv : ∃ v, Steps verifyImage (s.setPC 0x26b4) 1 1 v ∧ v.pc = 0x26b8 ∧
      v.getReg .x10 = 5 ∧ RegsPreserved foldRegs (s.setPC 0x26b4) v ∧ v.mem = s.mem :=
    ⟨_,hh,rfl,rfl,SymState.regsPreserved rfl _ _,rfl⟩
  obtain ⟨u,hu,pu,ou,gu,mu⟩ := hv
  have he := fold_tail (h.keep (show RegsPreserved foldRegs s u from gu)) ou (by omega)
  rw [← pu,show u.setPC u.pc = u by rfl] at he
  exact he.pre (h₀.trans hu) (by decide) gu mu

theorem fold_all {s : MachineState} {m x y z : ℕ} (h : Triple s m x y z)
    (ha : s.getReg .x10 = 2) :
    TestRun (s.setPC 0x26a4) (!foldBad m x y z) 14 := by
  have h₀ := branch_only s 0x26a4 (.BLTU .x10 .x11 12) rfl rfl rfl
  have h₁ := branch_only s 0x26a8 (.BGEU .x13 .x14 8) rfl rfl rfl
  have h₂ := branch_only s 0x26ac (.BLTU .x12 .x16 20) rfl rfl rfl
  simp only [execInstrBr,MachineState.getReg_setPC,BitVec.ult_iff_toNat_lt,h.a,h.b,h.c,
    h.bound,h.dim,ha,show (2 : Word).toNat = 2 by rfl] at h₀ h₁ h₂
  simp only [foldBad,Bool.not_not,Bool.and_assoc]
  by_cases hx : 3 ≤ x
  · rw [if_pos (by omega)] at h₀
    simp only [decide_eq_true hx,Bool.true_or,Bool.true_and]
    exact (fold_second h ha).jump h₀ (by decide)
  rw [if_neg (by omega)] at h₀
  simp only [decide_eq_false hx,Bool.false_or]
  by_cases hz : m-3 ≤ z
  · rw [if_pos (by omega)] at h₁
    simp only [decide_eq_true hz,Bool.true_or,Bool.true_and]
    exact (fold_second h ha).jump (h₀.trans h₁) (by decide)
  rw [if_neg (by omega)] at h₁
  simp only [decide_eq_false hz,Bool.false_or]
  by_cases hy : m ≤ y
  · rw [if_neg (by omega)] at h₂
    simp only [decide_eq_true hy,Bool.true_and]
    exact (fold_second h ha).jump ((h₀.trans h₁).trans h₂) (by decide)
  rw [if_pos (by omega)] at h₂
  simp only [decide_eq_false hy,Bool.false_and]
  exact (fold_no s).jump ((h₀.trans h₁).trans h₂) (by decide)

def verdictRegs : List Reg := [.x5,.x10,.x11,.x12,.x13,.x14,.x15]

structure Tested (s u : MachineState) (b : Bool) : Prop where
  pc : u.pc = 0x26c4
  value : u.getReg .x10 = resultWord b
  regs : RegsPreserved verdictRegs s u
  mem : u.mem = s.mem

def countPC (ds : List ℕ) (l : ℕ) : Word :=
  if ds.count (w l-1) ≤ 2 then 0x2678 else 0x26c4

theorem test_count {s u : MachineState} {l : ℕ} {ds : List ℕ} (h : AtTests s u l ds)
    (hl : l < 4) :
    ∃ v, Steps verifyImage u 4 4 v ∧ v.pc = countPC ds l ∧ v.getReg .x10 = 0 ∧
      RegsPreserved [.x10,.x11] u v ∧ v.mem = u.mem := by
  have hh := symRun_reloc atZeroRun rfl atZero_at u h.pc (by trivial)
  obtain ⟨t,ht,pt,ot,gt,mt⟩ : ∃ t, Steps verifyImage u 2 2 t ∧ t.pc = 0x2670 ∧
      t.getReg .x10 = 0 ∧ RegsPreserved [.x10] u t ∧ t.mem = u.mem := by
    refine ⟨_,hh,?_,rfl,SymState.regsPreserved rfl _ _,rfl⟩
    simp only [SymState.toState_pc,atZeroRun.res,E.eval,CmpOp.eval,h.done]
    rfl
  have hf := symRun_reloc atFullRun rfl atFull_at t pt (by trivial)
  obtain ⟨v,hv,pv,gv,mv⟩ : ∃ v, Steps verifyImage t 2 2 v ∧ v.pc = countPC ds l ∧
      RegsPreserved [.x11] t v ∧ v.mem = t.mem := by
    refine ⟨_,hf,?_,SymState.regsPreserved rfl _ _,rfl⟩
    have hcnt : ds.count (w l-1) ≤ L l := h.len ▸ List.count_le_length
    have hh' := (gt _ (by decide : Reg.x6 ∉ [.x10])).trans h.full
    have := smallL hl
    simp only [SymState.toState_pc,atFullRun.res,E.eval,CmpOp.eval,hh',
      Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_toNat_lt,
      bv_ofNat_toNat_of_lt (by omega : ds.count (w l-1) < 2^64),
      show (3#64).toNat = 3 by rfl,countPC]
    split_ifs <;> first | rfl | omega
  exact ⟨_,ht.trans hv,pv,(gv _ (by decide)).trans ot,
    gt.trans gv (by simp) (by simp),mv.trans mt⟩

theorem read_triple {s u v : MachineState} {l : ℕ} {ds : List ℕ} (h : AtTests s u l ds)
    (hl : l < 4) (hp : v.pc = 0x2678) (hg : RegsPreserved [.x10,.x11] u v)
    (hm : v.mem = u.mem) :
    ∃ t, Steps verifyImage v 11 11 t ∧ t.pc = 0x26a4 ∧ t.getReg .x10 = 2 ∧
      Triple t (fM l) (ds.getD (L l-3) 0) (ds.getD (L l-3+1) 0) (ds.getD (L l-3+2) 0) ∧
      RegsPreserved verdictRegs v t ∧ t.mem = v.mem := by
  have en := h.endRegs
  have a := (hg _ (by decide : Reg.x5 ∉ [.x10,.x11])).trans en.first
  have b := (hg _ (by decide : Reg.x15 ∉ [.x10,.x11])).trans en.second
  have c := (hg _ (by decide : Reg.x14 ∉ [.x10,.x11])).trans en.third
  have d := (hg _ (by decide : Reg.x7 ∉ [.x10,.x11])).trans en.addr
  have m := (hg _ (by decide : Reg.x16 ∉ [.x10,.x11])).trans en.m
  have len := smallL hl
  have valid (i : ℕ) (hi : i < L l) : accessValid (digs i) 8 = true :=
    cell_valid digs_room (hi.trans_le len.2)
  have ho : getTripleRun.res.obligs v := by
    simp only [Result.obligs,getTripleRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,a,b,c,d,show (3#64).toNat % 64 = 3 by rfl,digs_address,
      show 0#64 = (0 : Word) by rfl,add_zero]
    repeat' first | constructor | exact valid _ (by omega)
  have hh := symRun_reloc getTripleRun rfl getTriple_at v hp ho
  have val (i : ℕ) (hi : i < L l) : (v.getMem (digs i)).toNat = ds.getD i 0 :=
    (congrArg BitVec.toNat (congrFun hm _)).trans (h.read i hi).1
  refine ⟨_,hh,rfl,rfl,⟨?_,?_,?_,?_,?_,?_⟩,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [SymState.toState_getReg,getTripleRun.res,RegFile.get,E.eval,BinOp.eval,
      a,d,show (3#64).toNat % 64 = 3 by rfl,digs_address]
    exact val _ (by omega)
  · simp only [SymState.toState_getReg,getTripleRun.res,RegFile.get,E.eval,BinOp.eval,
      b,d,show (3#64).toNat % 64 = 3 by rfl,digs_address]
    rw [show L l-3+1 = L l-2 by omega];exact val _ (by omega)
  · simp only [SymState.toState_getReg,getTripleRun.res,RegFile.get,E.eval,BinOp.eval,
      c,d,show (3#64).toNat % 64 = 3 by rfl,digs_address]
    rw [show L l-3+2 = L l-1 by omega];exact val _ (by omega)
  · simp only [SymState.toState_getReg,getTripleRun.res,RegFile.get,E.eval,BinOp.eval,m]
    interval_cases l <;> rfl
  · simp only [SymState.toState_getReg,getTripleRun.res,RegFile.get,E.eval,m]
    interval_cases l <;> rfl
  · interval_cases l <;> decide

theorem verdict {s u : MachineState} {l : ℕ} {ds : List ℕ} (h : AtTests s u l ds)
    (hl : l < 4) : ∃ v k, Steps verifyImage u k k v ∧ k ≤ 29 ∧ Tested u v (HT.validDigits l ds) := by
  obtain ⟨v,hv,pv,ov,gv,mv⟩ := test_count h hl
  have gr : RegsPreserved verdictRegs u v := gv.mono (by simp [verdictRegs])
  rw [h.valid]
  unfold countPC at pv
  split at pv
  · rename_i he
    simp only [decide_eq_true he,Bool.true_and]
    obtain ⟨t,ht,pt,ot,ct,gt,mt⟩ := read_triple h hl pv gv mv
    have hh := fold_all ct ot
    rw [← pt,show t.setPC t.pc = t by rfl] at hh
    obtain ⟨z,k,hz,hk,pz,oz,gz,mz⟩ := hh
    exact ⟨_,_,(hv.trans ht).trans hz,by omega,pz,oz,
      (gr.trans gt (fun _ => id) (fun _ => id)).trans gz (fun _ => id)
        (by simp [foldRegs,verdictRegs]),mz.trans (mt.trans mv)⟩
  · rename_i he
    simp only [decide_eq_false he,Bool.false_and]
    exact ⟨v,4,hv,by decide,pv,ov,gr,mv⟩

theorem retDigit_at : CodeAt verifyImage 0x26e4#64 [0x00008067#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def digitPopped (s : MachineState) := popDigitsRun.res.st.toState s 0x26e4

theorem unwind_regs {s u : MachineState} (h : Saved s u) (hu : u.getReg .x2 = 16320272)
    (hs : s.getReg .x2 = 16320336) (hg : RegsPreserved insideRegs s u)
    (r : Reg) (hr : r ∈ preserved) : (digitPopped u).getReg r = s.getReg r := by
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [digitPopped,SymState.toState_getReg,popDigitsRun.res,RegFile.get,E.eval,
    BinOp.eval,hu]
  · exact h.r1
  · rw [hs];rfl
  · exact h.r8
  · exact h.r9
  · exact h.r18
  · exact h.r19
  · exact h.r20
  · exact h.r21
  all_goals exact hg _ (by decide)

structure ReturnedWord (s v : MachineState) (l : ℕ) (ds : List ℕ) : Prop where
  pc : v.pc = 0x1740
  ok : v.getReg .x10 = resultWord (HT.validDigits l ds)
  regs : ∀ r ∈ preserved, v.getReg r = s.getReg r
  read : ∀ k < L l, (v.getMem (digs k)).toNat = ds.getD k 0 ∧ ds.getD k 0 < w l
  mem : ∀ a, outsideStack a → (a.toNat < 74792 ∨ 74968 ≤ a.toNat) → v.getMem a = s.getMem a

theorem unwind {s u v : MachineState} {l r : ℕ} {ds : List ℕ} (h : AtUnrank s l r)
    (hs : s.getReg .x2 = 16320336) (hu : AtTests s u l ds)
    (hv : Tested u v (HT.validDigits l ds)) :
    ∃ z, Steps verifyImage v 9 9 z ∧ ReturnedWord s z l ds := by
  have sp := (hv.regs _ (by decide : Reg.x2 ∉ verdictRegs)).trans hu.endRegs.sp
  have sv := hu.saved.keep (v:=v) (fun a _ _ => congrFun hv.mem a)
  have hg : RegsPreserved insideRegs s v := hu.regs.trans hv.regs (fun _ => id)
    (by simp [verdictRegs,insideRegs])
  have rg := unwind_regs sv sp hs hg
  have ho : popDigitsRun.res.obligs v := by
    simp only [Result.obligs,popDigitsRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
    decide
  have ht : Steps verifyImage v 8 8 (digitPopped v) :=
    symRun_reloc popDigitsRun rfl popDigits_at v hv.pc ho
  have hz := Steps.of_ret retDigit_at 0 rfl (digitPopped v) rfl
  refine ⟨_,ht.trans hz,?_,?_,?_,?_,?_⟩
  · change (digitPopped v).getReg .x1 &&& ~~~1#64 = _
    rw [rg _ (by decide),h.ret]
  · simp only [MachineState.getReg_setPC,digitPopped,SymState.toState_getReg,
      popDigitsRun.res,RegFile.get,E.eval,hv.value]
  · intro r hr;rw [MachineState.getReg_setPC,rg r hr]
  · intro k hk
    have he : v.getMem (digs k) = u.getMem (digs k) := congrFun hv.mem _
    change (v.getMem _).toNat = _ ∧ _
    rw [he]
    exact hu.read k hk
  · intro a ha hb
    exact (congrFun hv.mem a).trans (hu.mem a ha hb)

/-- Full verifier unranking, from entry through RET. The bound includes
the maximum-count rejection and every path through the folded digit tests. -/
theorem unrank_run {s : MachineState} {l r : ℕ} (h : AtUnrank s l r) (hl : l < 4)
    (hp : Parameters s l) (hsp : s.getReg .x2 = 16320336) (hr : r < NX l)
    (hs : HasRows s l) :
    ∃ u m k, Steps verifyImage s m k u ∧ m ≤ 2769 ∧ k ≤ 2772 ∧
      ReturnedWord s u l (wordDigits l r) := by
  obtain ⟨v,n,k,hv,hn,hk,cv⟩ := to_tests h hl hp hsp hr hs
  obtain ⟨t,i,ht,hi,ct⟩ := verdict cv hl
  obtain ⟨u,hu,cu⟩ := unwind h hsp cv ct
  exact ⟨_,_,_,(hv.trans ht).trans hu,by omega,by omega,cu⟩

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

/-- 14 instructions, 26 ordinary cycles. -/
def joinLimitCode : List (BitVec 32) := [
  0x000bb503#32, 0xff8bb583#32, 0x01b484b3#32, 0x0324f633#32, 0x03250533#32,
  0x0325b6b3#32, 0x00a68533#32, 0x032585b3#32, 0x00c586b3#32, 0x00b6b5b3#32,
  0x00b50533#32, 0x03855513#32, 0x08600593#32, 0x10a5e663#32]

shrincs_block joinLimitRun := symRun {noAlias := true} joinLimitCode 0x1000#64 14

theorem joinLimit_at : CodeAt verifyImage 0x1744#64 joinLimitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 8 ordinary cycles. -/
def toPathCode : List (BitVec 32) := [
  0x034cdcb3#32, 0xea840513#32, 0x00098593#32, 0xe4043683#32, 0xe3843703#32]

shrincs_block toPathRun := symRun {noAlias := true} toPathCode 0x1000#64 5

theorem toPath_at : CodeAt verifyImage 0x177c#64 toPathCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure Books (s : MachineState) (l : ℕ) : Prop where
  params : Parameters s l
  rows : HasRows s l

theorem loaded_books {l : ℕ} (hl : l < 4) : Books Caller.verifier.loaded l :=
  ⟨loaded_params hl,fun _ hn => loaded_row hl hn⟩

theorem Books.keep {s u : MachineState} {l : ℕ} (h : Books s l) (hl : l < 4)
    (hm : ∀ a : Word, 16320816 ≤ a.toNat → u.getMem a = s.getMem a) : Books u l := by
  refine ⟨⟨?_,?_,?_⟩,fun n hn =>
    (h.rows n hn).keep hl hn (fun a ha => hm a (by omega))⟩
  · rw [hm _ (by interval_cases l <;> decide)];exact h.params.len
  · rw [hm _ (by interval_cases l <;> decide)];exact h.params.width
  · rw [hm _ (by interval_cases l <;> decide)];exact h.params.sum

def away (a : Word) : Prop :=
  outsideStack a ∧ (a.toNat < 74792 ∨ 74968 ≤ a.toNat)

def leavesWord (l : ℕ) (a : Word) : Prop :=
  outsideWord a ∧ a ≠ nonceAddr l ∧ away a

structure AfterWord (s u : MachineState) (z : HTFields) (l : ℕ) (ds : List ℕ) (q : ℕ) : Prop where
  pc : u.pc = 0x1744
  frame : Frame .verify u
  regs : LayerRegs u l
  rest : (u.getReg .x25).toNat = salts z l
  rad : (u.getReg .x20).toNat = R_nonce l
  ct : u.getReg .x18 = BitVec.ofNat 64 (CT l)
  carry : (rv64_remu (u.getReg .x9 + u.getReg .x27) (u.getReg .x18)).toNat = q
  nonce : (u.getMem (nonceAddr l)).toNat = HT.nonce z l
  read : ∀ k < L l, (u.getMem (digs k)).toNat = ds.getD k 0 ∧ ds.getD k 0 < w l
  mem : ∀ a, leavesWord l a → u.getMem a = s.getMem a

def Decoded (s v : MachineState) (z : HTFields) (l : ℕ) :
    Option (List ℕ × ℕ) → Prop
  | none => Finished v false
  | some (ds,q) => AfterWord s v z l ds q

def goodPC (b : Bool) : Word := if b then 0x1744 else 0x1884

theorem check_digit {u : MachineState} {b : Bool} (hp : u.pc = 0x1740)
    (ho : u.getReg .x10 = resultWord b) :
    Steps verifyImage u 1 1 (u.setPC (goodPC b)) := by
  have he := branch_only u 0x1740 (.BEQ .x10 .x0 324) rfl rfl rfl
  simp only [execInstrBr,MachineState.getReg_setPC,ho] at he
  have hh : Steps verifyImage (u.setPC 0x1740) 1 1 (u.setPC (goodPC b)) := by
    cases b <;> exact he
  rw [show u.setPC 0x1740 = u by rw [← hp];rfl] at hh
  exact hh

theorem decoded_steps {s v : MachineState} {z : HTFields} {l : ℕ} {x : Answer}
    (h : Dispatched s v z l (some x)) (hf : Frame .verify s)
    (hl : l < 4) (hb : Books s l) :
    ∃ y n m, Steps verifyImage v n m y ∧ n ≤ 2771 ∧ m ≤ 2774 ∧
      Decoded s y z l (HT.decodeWord l x) := by
  obtain ⟨hv,a,t,⟨he,_,u,hu,cu⟩,ht,gv,mv⟩ := h
  have mvu := (mv.trans ht.mem).trans cu.mem
  have sp : v.getReg .x2 = 16320336 := by
    rw [gv _ (by decide),ht.regs _ (by decide),cu.regs _ (by decide),hu.regs.sp]
  have books : Books v l := by
    apply hb.keep hl
    intro p hp
    refine (congrFun mvu p).trans (hu.mem p (by unfold outsideWord;omega) ?_)
    intro e
    rw [e] at hp
    have := nonce_addr hl
    omega
  obtain ⟨w,n,k,hw,hn,hk,cw⟩ := unrank_run hv hl books.params sp
    (Nat.mod_lt _ (nx_bounds l hl).1) books.rows
  have hw₁ := check_digit cw.pc cw.ok
  let ds := wordDigits l (input x % NX l)
  let y := w.setPC (goodPC (HT.validDigits l ds))
  have hy : Steps verifyImage v (n+1) (k+1) y := hw.trans hw₁
  have hgy (p : Reg) (hp : p ∈ preserved) (hne : p ∉ [.x1]) : y.getReg p = t.getReg p :=
    (cw.regs p hp).trans (gv _ hne)
  have hgu (p : Reg) (hp : p ∈ preserved) (hne : p ∉ [.x1]) (hd : p ∉ divTemps)
      (hc : p ∉ testTemps) : y.getReg p = u.getReg p :=
    (hgy p hp hne).trans ((ht.regs p hd).trans (cu.regs p hc))
  have hyu (p : Word) (hp : away p) : y.getMem p = u.getMem p :=
    (cw.mem p hp.1 hp.2).trans (congrFun mvu p)
  have fr : Frame .verify y := by
    constructor
    · rw [hgu _ (by decide) (by decide) (by decide) (by decide)]; exact hu.regs.sp
    · exact (cw.mem _ (by unfold outsideStack;decide) (by decide)).trans
        ((congrFun (mv.trans ht.mem) _).trans (checked_frame hf hu hl cu).2)
  change x.toNat % 2^144 < KH * CT l * NX l at he
  rw [HT.decodeWord,if_pos he]
  change ∃ y n m, Steps verifyImage v n m y ∧ n ≤ 2771 ∧ m ≤ 2774 ∧
    Decoded s y z l (if HT.validDigits l ds then some (ds,input x / NX l % CT l) else none)
  have py : y.pc = goodPC (HT.validDigits l ds) := rfl
  unfold goodPC at py
  split at py
  · rename_i ok
    rw [if_pos ok]
    refine ⟨y,_,_,hy,by omega,by omega,py,fr,?_,?_,?_,?_,?_,?_,cw.read,?_⟩
    · have reg := hu.regs
      constructor <;> rw [hgu _ (by decide) (by decide) (by decide) (by decide)]
      · exact reg.sp
      · exact reg.fp
      · exact reg.layer
      · exact reg.tag
      · exact reg.off
      · exact reg.auth
      · exact reg.bound
      · exact reg.mul
    · rw [hgu _ (by decide) (by decide) (by decide) (by decide),hu.rest]
    · rw [hgu _ (by decide) (by decide) (by decide) (by decide),hu.rad]
    · rw [hgy _ (by decide) (by decide),ht.ct]
    · rw [hgy _ (by decide) (by decide),hgy _ (by decide) (by decide),hgy _ (by decide) (by decide)]
      exact ht.carry hl
    · have := nonce_addr hl
      rw [hyu _ (by unfold away outsideStack;omega),hu.nonce]
    · intro p hp
      exact (hyu _ hp.2.2).trans (hu.mem _ hp.1 hp.2.1)
  · rename_i bad
    rw [if_neg bad]
    obtain ⟨p,hp,cp⟩ := reject_steps py fr
    exact ⟨_,_,_,hy.trans hp,by omega,by omega,cp⟩

/-- One hash, the 144-bit cutoff, exact carry division, unranking,
and both forms of rejection before the sibling join. -/
theorem decode_word {s : MachineState} {z : HTFields} {l k : ℕ} {p : Pos} {pair : Node × Node}
    (h : AtLevel s z l pair) (hl : l < 4) (hk : k < 2^24) (hc : Coordinates s p l)
    (hr : (s.getMem (nonceRad l)).toNat = R_nonce l) (hc₀ : (s.getMem 70288).toNat = k)
    (hf : Frame .verify s) (hb : Bounds s l) (ht : Constants s l) (hs : Books s l) :
    SimRun verifyImage s (HT.decodeWord l <$> ask (HT.wordBlock p l k pair)) 2883
      (fun u result c => Decoded s u z l result ∧ c.calls = 1 ∧
        c.blocks = 1 ∧ c.cycles ≤ 3030) := by
  let f := fun a : Option Answer => a.bind (HT.decodeWord l)
  have hh := (to_unrank h hl hk hc hr hc₀ hf hb ht).then_steps_var (M := 2771)
    (Q := fun v x c => Decoded s v z l (f x) ∧
      c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles ≤ 3030) (by
      rintro u (_|x) fee ⟨hu,h₁,h₂,h₃⟩ _
      · refine ⟨0,0,u,by decide,.refl _,hu,?_,?_,?_⟩ <;> simp [ExecCost.add,h₁,h₂]
        omega
      · obtain ⟨v,n,m,hv,hn,hm,cv⟩ := decoded_steps hu hf hl hs
        refine ⟨n,m,v,hn,hv,cv,?_,?_,?_⟩ <;> simp [ExecCost.add,h₁,h₂]
        omega)
  have he : (fun a => f (screen l a)) = HT.decodeWord l := funext (screen_decode l)
  have hv := hh.map f
  rw [Functor.map_map,he] at hv
  refine hv.conseq le_rfl ?_
  rintro _ _ _ ⟨_,hu,rfl⟩ _
  exact hu

theorem auth_bound (z : HTFields) (l : ℕ) (hl : l < 4) : HT.rem0 z l < authRadix l := by
  interval_cases l
  · exact z.2.1.1.isLt
  · exact z.2.1.2.1.isLt
  · exact z.2.1.2.2.1.isLt
  · exact z.2.1.2.2.2.isLt

theorem join_bound (z : HTFields) (l : ℕ) (hl : l < 4) {q : ℕ} (hq : q < CT l) :
    HT.rem0 z l < 2^128 ∧ HT.rem0 z l * CT l + q < 2^128 := by
  have := auth_bound z l hl
  interval_cases l <;> norm_num [authRadix,CHI,CT] at * <;> omega

theorem AfterWord.carry_lt {s u : MachineState} {z : HTFields} {l q : ℕ} {ds : List ℕ}
    (h : AfterWord s u z l ds q) (hl : l < 4) : q < CT l := by
  obtain ⟨hp,ht⟩ := (nx_bounds l hl).2.2.2
  have hn : u.getReg .x18 ≠ 0#64 := by
    rw [Ne,BitVec.toNat_eq,h.ct,bv_ofNat_toNat_of_lt ht,show (0#64).toNat = 0 by rfl]
    omega
  rw [← h.carry,rv64_remu_toNat _ _ hn,h.ct,bv_ofNat_toNat_of_lt ht]
  exact Nat.mod_lt _ hp

theorem add_carry (x : ℕ) (q : Word) :
    hi64 x + borrow (lo64 x + q) (lo64 x) = hi64 (x + q.toNat) := by
  have := q.isLt
  rw [BitVec.toNat_eq,BitVec.toNat_add,hi_nat,hi_nat]
  simp only [borrow,BitVec.ult_iff_toNat_lt,BitVec.toNat_add,lo_nat]
  split
  · rw [show (1 : Word).toNat = 1 by rfl];omega
  · rw [show (0 : Word).toNat = 0 by rfl];omega

theorem mulhu_symm (a b : Word) : rv64_mulhu a b = rv64_mulhu b a := by
  rw [BitVec.toNat_eq,mulhu_toNat,mulhu_toNat,Nat.mul_comm]

def joinHi (x : ℕ) (w q : Word) : Word :=
  rv64_mulhu (lo64 x) w + hi64 x * w + borrow (lo64 x * w + q) (lo64 x * w)

theorem join_hi {x : ℕ} (hx : x < 2^128) (w q : Word) :
    joinHi x w q = hi64 (x*w.toNat+q.toNat) := by
  obtain ⟨lo,hi⟩ := mul128 w x hx
  rw [joinHi,mulhu_symm,mul_comm (hi64 x),hi,mul_comm (lo64 x),lo,add_carry,Nat.mul_comm x]

theorem limit_shift {x : ℕ} (hx : x < 2^128) :
    (134#64).ult (hi64 x >>> 56) = true ↔ ¬ x < merkleRadix := by
  rw [BitVec.ult_iff_toNat_lt]
  rw [BitVec.toNat_ushiftRight,hi_nat,Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show x / 2^64 < 2^64 by omega), Nat.div_div_eq_div_mul,← pow_add]
  change 134 < x / 2^120 ↔ ¬x < 135 * 2^120
  omega

def remData (s : MachineState) (z : HTFields) (l : ℕ) : Prop :=
  s.getMem (digit (52+l)) = lo64 (HT.rem0 z l) ∧
    s.getMem (digit (52+l) + 8#64) = hi64 (HT.rem0 z l)

theorem AfterWord.rem {s u : MachineState} {z : HTFields} {l q : ℕ} {ds : List ℕ}
    (h : AfterWord s u z l ds q) (hl : l < 4) (hr : remData s z l) :
    remData u z l := by
  unfold remData
  rw [h.mem _ (by interval_cases l <;> unfold leavesWord outsideWord away outsideStack <;> decide),
      h.mem _ (by interval_cases l <;> unfold leavesWord outsideWord away outsideStack <;> decide)]
  exact hr

def joinPC (x : ℕ) : Word := if x < merkleRadix then 0x177c else 0x1884

def joinRegs : List Reg := [.x9,.x10,.x11,.x12,.x13]

structure Joined (u v : MachineState) (z : HTFields) (l q : ℕ) : Prop where
  pc : v.pc = joinPC (HT.rem0 z l * CT l + q)
  q : (v.getReg .x12).toNat = q
  regs : RegsPreserved joinRegs u v
  mem : v.mem = u.mem

def remCarry (s : MachineState) := rv64_remu (s.getReg .x9 + s.getReg .x27) (s.getReg .x18)

theorem value_check {s u : MachineState} {z : HTFields} {l q : ℕ} {ds : List ℕ}
    (h : AfterWord s u z l ds q) (hl : l < 4) :
    (134#64).ult (joinHi (HT.rem0 z l) (u.getReg .x18) (remCarry u) >>> 56) = true ↔
      ¬ HT.rem0 z l * CT l + q < merkleRadix := by
  obtain ⟨hx,hy⟩ := join_bound z l hl (h.carry_lt hl)
  have he : (remCarry u).toNat = q := h.carry
  rw [join_hi hx,he,h.ct,bv_ofNat_toNat_of_lt (nx_bounds l hl).2.2.2.2]
  exact limit_shift hy

theorem join_steps {s u : MachineState} {z : HTFields} {l q : ℕ} {ds : List ℕ}
    (h : AfterWord s u z l ds q) (hl : l < 4) (hd : remData s z l) :
    ∃ v, Steps verifyImage u 14 26 v ∧ Joined u v z l q := by
  have ha := h.regs.auth
  have ho : joinLimitRun.res.obligs u := by
    simp only [Result.obligs,joinLimitRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ha]
    interval_cases l <;> decide
  have hh := symRun_reloc joinLimitRun rfl joinLimit_at u h.pc ho
  have hb : u.getReg .x23 + 18446744073709551608#64 = digit (52+l) := by
    rw [ha,add_assoc,show 8#64 + 18446744073709551608#64 = (0:Word) by rfl,add_zero]
  have he := value_check h hl
  obtain ⟨lo,hi⟩ := h.rem hl hd
  have hi' : u.getMem (u.getReg .x23) = hi64 (HT.rem0 z l) := by rw [ha,hi]
  unfold joinHi borrow remCarry at he
  refine ⟨_,hh,?_,?_,SymState.regsPreserved rfl u _,rfl⟩
  · simp only [SymState.toState_pc,joinLimitRun.res,E.eval,BinOp.eval,CmpOp.eval,
      hb,lo,hi',show (56#64).toNat % 64 = 56 by rfl,he,joinPC]
    split_ifs <;> rfl
  · simp only [SymState.toState_getReg,joinLimitRun.res,RegFile.get,E.eval,BinOp.eval]
    exact h.carry

theorem path_jump (s : MachineState) (hp : s.pc = 0x1790) :
    ∃ u, Steps verifyImage s 2 2 u ∧ u.pc = 0x2704 ∧
      u.getReg .x1 &&& ~~~1#64 = 0x1798 ∧ RegsPreserved [.x1] s u ∧ u.mem = s.mem := by
  let v := execInstrBr s (.AUIPC .x1 1)
  have hf : fetch verifyImage s = some (.base (.AUIPC .x1 1)) := by unfold fetch;rw [hp];rfl
  have h : Steps verifyImage s 1 1 v := Steps.step hf rfl (.refl _)
  have pv : v.pc = 0x1794 := by change s.pc + 4 = _; rw [hp]; rfl
  have hv : fetch verifyImage v = some (.base (.JALR .x1 .x1 0xf74)) := by unfold fetch;rw [pv];rfl
  have h2 : Steps verifyImage v 1 1 (execInstrBr v (.JALR .x1 .x1 0xf74)) :=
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


structure TopData (s : MachineState) (x : ℕ) : Prop where
  lo : s.getMem 16320352 = lo64 x
  hi : s.getMem 16320344 = hi64 x

theorem AfterWord.topData {s u : MachineState} {z : HTFields} {l q x : ℕ} {ds : List ℕ}
    (h : AfterWord s u z l ds q) (hl : l < 4) (hd : TopData s x) :
    TopData u x := by
  constructor
  · rw [h.mem _ (by interval_cases l <;> unfold leavesWord outsideWord away outsideStack <;> decide)]
    exact hd.lo
  · rw [h.mem _ (by interval_cases l <;> unfold leavesWord outsideWord away outsideStack <;> decide)]
    exact hd.hi

def passRegs : List Reg := [.x10,.x11,.x13,.x14,.x25]

structure Passing (u v : MachineState) (z : HTFields) (l x : ℕ) : Prop where
  pc : v.pc = 0x1790
  out : v.getReg .x10 = firstOut
  layer : (v.getReg .x11).toNat = l
  low : v.getReg .x13 = lo64 x
  high : v.getReg .x14 = hi64 x
  saltsNext : (v.getReg .x25).toNat = salts z (l+1)
  regs : RegsPreserved passRegs u v
  mem : v.mem = u.mem

theorem pass_steps {s u v : MachineState} {z : HTFields} {l q x : ℕ} {ds : List ℕ}
    (h : AfterWord s u z l ds q) (hl : l < 4) (hd : TopData s x)
    (hv : Joined u v z l q) (hp : v.pc = 0x177c) :
    ∃ t, Steps verifyImage v 5 8 t ∧ Passing v t z l x := by
  have ht := h.topData hl hd
  have fp := (hv.regs _ (by decide : Reg.x8 ∉ joinRegs)).trans h.regs.fp
  have ho : toPathRun.res.obligs v := by
    simp only [Result.obligs,toPathRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,fp]
    decide
  have hh := symRun_reloc toPathRun rfl toPath_at v hp ho
  have hr : (v.getReg .x20).toNat = R_nonce l := by rw [hv.regs _ (by decide),h.rad]
  have hn : v.getReg .x20 ≠ 0#64 := by
    rw [Ne,BitVec.toNat_eq,hr];interval_cases l <;> decide
  refine ⟨_,hh,rfl,?_,?_,?_,?_,?_,SymState.regsPreserved rfl v _,rfl⟩
  all_goals simp only [SymState.toState_getReg,toPathRun.res,RegFile.get,E.eval,BinOp.eval,fp]
  · rfl
  · rw [hv.regs _ (by decide),h.regs.layer]
  · exact (congrFun hv.mem _).trans ht.lo
  · exact (congrFun hv.mem _).trans ht.hi
  · rw [rv64_divu_toNat _ _ hn,hr,hv.regs _ (by decide),h.rest,(split_salts z l hl).2]

structure AtPath (s u : MachineState) (z : HTFields) (l x : ℕ) (ds : List ℕ) (sib : Node) : Prop where
  pc : u.pc = 0x2704
  ret : u.getReg .x1 &&& ~~~1#64 = 0x1798
  frame : Frame .verify u
  regs : LayerRegs u l
  out : u.getReg .x10 = firstOut
  layer : (u.getReg .x11).toNat = l
  low : u.getReg .x13 = lo64 x
  high : u.getReg .x14 = hi64 x
  join : HT.joinLeaf z l (u.getReg .x12).toNat = some sib
  bound : (u.getReg .x12).toNat < CT l
  auth : remData u z l
  rest : (u.getReg .x25).toNat = salts z (l+1)
  nonce : (u.getMem (nonceAddr l)).toNat = HT.nonce z l
  read : ∀ k < L l, (u.getMem (digs k)).toNat = ds.getD k 0 ∧ ds.getD k 0 < w l
  mem : ∀ a, leavesWord l a → u.getMem a = s.getMem a

def PathStart (s u : MachineState) (z : HTFields) (l x : ℕ) : Option (List ℕ × Node) → Prop
  | none => Finished u false
  | some (ds,sib) => AtPath s u z l x ds sib

def connect (z : HTFields) (l : ℕ) : Option (List ℕ × ℕ) → Option (List ℕ × Node)
  | none => none
  | some (ds,q) => (HT.joinLeaf z l q).map (fun sib => (ds,sib))

theorem call_path {s u : MachineState} {z : HTFields} {l q x : ℕ} {ds : List ℕ}
    (h : AfterWord s u z l ds q) (hl : l < 4) (hd : remData s z l) (hx : TopData s x) :
    ∃ v n m, Steps verifyImage u n m v ∧ n ≤ 21 ∧ m ≤ 36 ∧
      PathStart s v z l x (connect z l (some (ds,q))) := by
  obtain ⟨v,hv,cv⟩ := join_steps h hl hd
  have hp := cv.pc
  rw [joinPC] at hp
  rw [connect,HT.joinLeaf]
  split at hp
  · rename_i he
    simp only [if_pos he,Option.map_some,PathStart]
    obtain ⟨t,ht,ct⟩ := pass_steps h hl hx cv hp
    obtain ⟨w,hw,pw,rw',gw,mw⟩ := path_jump t ct.pc
    have mem := mw.trans (ct.mem.trans cv.mem)
    have hm (a : Word) : w.getMem a = u.getMem a := congrFun mem a
    have hg (r : Reg) (ha : r ∉ [.x1]) (hb : r ∉ passRegs) (hc : r ∉ joinRegs) :
        w.getReg r = u.getReg r := (gw r ha).trans ((ct.regs r hb).trans (cv.regs r hc))
    have hc : (w.getReg .x12).toNat = q := by
      rw [gw _ (by decide),ct.regs _ (by decide),cv.q]
    refine ⟨_,_,_,(hv.trans ht).trans hw,by decide,by decide,pw,rw',?_,?_,
      (gw _ (by decide)).trans ct.out,?_,(gw _ (by decide)).trans ct.low,
      (gw _ (by decide)).trans ct.high,?_,?_,?_,?_,?_,?_,?_⟩
    · exact ⟨(hg _ (by decide) (by decide) (by decide)).trans h.frame.1,
        (hm _).trans h.frame.2⟩
    · constructor <;> rw [hg _ (by decide) (by decide) (by decide)]
      · exact h.regs.sp
      · exact h.regs.fp
      · exact h.regs.layer
      · exact h.regs.tag
      · exact h.regs.off
      · exact h.regs.auth
      · exact h.regs.bound
      · exact h.regs.mul
    · rw [gw _ (by decide),ct.layer]
    · rw [hc,HT.joinLeaf,if_pos he]
    · rw [hc];exact h.carry_lt hl
    · rw [remData,hm,hm];exact h.rem hl hd
    · rw [gw _ (by decide),ct.saltsNext]
    · rw [hm,h.nonce]
    · intro i hi;rw [hm];exact h.read i hi
    · intro a ha;exact (hm a).trans (h.mem _ ha)
  · rename_i he
    rw [if_neg he]
    have hf : Frame .verify v :=
      ⟨(cv.regs _ (by decide)).trans h.frame.1,(congrFun cv.mem _).trans h.frame.2⟩
    obtain ⟨t,ht,ct⟩ := reject_steps hp hf
    exact ⟨_,_,_,hv.trans ht,by decide,by decide,ct⟩

def readLayer (p : Pos) (z : HTFields) (l k : ℕ) (pair : Node × Node) :=
  (fun x => connect z l (HT.decodeWord l x)) <$> ask (HT.wordBlock p l k pair)

def finishLayer (p : Pos) (z : HTFields) (l x : ℕ) :
    Option (List ℕ × Node) → OracleComp HashSpec (Option (Node × Node))
  | none => pure none
  | some (ds,sib) => do
    let pair ← HT.pathM ask p z l x ds sib
    pure (some pair)

theorem layer_split (p : Pos) (z : HTFields) (l x k : ℕ) (pair : Node × Node) :
    HT.layerM ask p z k x l pair =
      (readLayer p z l k pair >>= finishLayer p z l x) := by
  rw [HT.layerM,readLayer,map_eq_bind_pure_comp,bind_assoc]
  simp only [Function.comp_apply,pure_bind]
  congr 1
  funext a
  cases HT.decodeWord l a with
  | none => rfl
  | some val =>
    rcases val with ⟨ds,q⟩
    simp only [connect]
    cases HT.joinLeaf z l q <;> rfl

/-- From the layer header through the call to path, or the common
rejection return. Includes the word oracle, rank and sibling checks. -/
theorem read_layer {s : MachineState} {z : HTFields} {l k x : ℕ} {p : Pos} {pair : Node × Node}
    (h : AtLevel s z l pair) (hl : l < 4) (hk : k < 2^24) (hc : Coordinates s p l)
    (hr : (s.getMem (nonceRad l)).toNat = R_nonce l) (hc₀ : (s.getMem 70288).toNat = k)
    (hf : Frame .verify s) (hb : Bounds s l) (ht : Constants s l) (hs : Books s l)
    (hd : remData s z l) (hx : TopData s x) :
    SimRun verifyImage s (readLayer p z l k pair) 2904
      (fun u a c => PathStart s u z l x a ∧ c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles ≤ 3066) := by
  have hh := (decode_word h hl hk hc hr hc₀ hf hb ht hs).then_steps_var (M := 21)
    (Q := fun v a c => PathStart s v z l x (connect z l a) ∧
      c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles ≤ 3066) (by
      rintro u (_|⟨ds,q⟩) fee ⟨hu,h₁,h₂,h₃⟩ _
      · refine ⟨0,0,u,by decide,.refl _,hu,?_,?_,?_⟩ <;> simp [ExecCost.add,h₁,h₂]
        omega
      · obtain ⟨v,n,m,hv,hn,hm,cv⟩ := call_path hu hl hd hx
        refine ⟨n,m,v,hn,hv,cv,?_,?_,?_⟩ <;> simp [ExecCost.add,h₁,h₂]
        omega)
  have hv := hh.map (connect z l)
  rw [Functor.map_map] at hv
  refine hv.conseq le_rfl ?_
  rintro _ _ _ ⟨_,hu,rfl⟩ _
  exact hu

end CarryWord
end ShrincsGolfCandidate.Match.Tapered.Native
