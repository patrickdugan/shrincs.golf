import ShrincsGolfCandidate.Match.Machine.UOffer
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.WotsDp

/-! # 2,762: one offer (`u_offer`, `u_word`, `u_const`) is proved: `oneSpec_SG` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine

set_option maxRecDepth 8000

/-! ### Division of a 144-bit answer, as values -/

private theorem mulhu_toNat (a b : Word) :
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

private theorem sub128_eq {X P R : Nat} (hPR : P + R = X) (hR : R < 2 ^ 128) :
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
    bv_omega
  rw [hcancel, bv_ofNat_toNat_of_lt hRhi]

/-- Quotient estimate and first remainder, as the code computes them. -/
theorem div_est (ly : Nat) (w0 w1 w2 : Word) :
    let X : Nat := w0.toNat + w1.toNat * 2 ^ 64 + (w2.toNat % 2 ^ 16) * 2 ^ 128
    let N : Nat := N_HTX ly
    let Q : Word := rv64_mulhu (((w2 <<< 48) >>> 31) ||| (w1 >>> 47)) (BitVec.ofNat 64 (htBarrettM ly))
    let p0 : Word := Q * BitVec.ofNat 64 (N % 2 ^ 64)
    let b : Word := if w0.ult p0 = true then 1 else 0
    ∃ q R : Nat, q < 2 ^ 33 ∧ q * N + R = X ∧ R < 2 * N ∧ 2 * N < 2 ^ 128 ∧ Q = BitVec.ofNat 64 q ∧ w0 - p0 = BitVec.ofNat 64 (R % 2 ^ 64) ∧
      w1 - (rv64_mulhu Q (BitVec.ofNat 64 (N % 2 ^ 64)) + Q * BitVec.ofNat 64 (N / 2 ^ 64)) - b = BitVec.ofNat 64 (R / 2 ^ 64) := by
  intro X N Q p0 b
  have hXlt : X < 2 ^ 144 := by
    have h0 := w0.isLt; have h1 := w1.isLt
    have h2 : w2.toNat % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    have h144 : (2 : Nat) ^ 144 = 2 ^ 16 * 2 ^ 128 := by rw [← pow_add]
    have hlo128 : w0.toNat + w1.toNat * 2 ^ 64 < 2 ^ 128 := by
      have : (w1.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ h1
      linarith [h0, h128]
    have : (w2.toNat % 2 ^ 16 + 1) * 2 ^ 128 ≤ 2 ^ 16 * 2 ^ 128 := Nat.mul_le_mul_right _ h2
    dsimp only [X]; linarith [hlo128, h144]
  obtain ⟨hqlo, hqhi, hqlt, h2N⟩ := barrett144_bounds ly X hXlt
  set M := htBarrettM ly
  set q := ((X / 2 ^ 111) * M) / 2 ^ 64
  set R := X - q * N
  have hNpos : 0 < N := nHtx_pos ly
  have hN128 : N < 2 ^ 128 := by omega
  have hRlt : R < 2 * N := by
    have hmul : (q + 2) * N = q * N + 2 * N := by ring
    rw [hmul] at hqhi
    dsimp only [R]; omega
  have hR128 : R < 2 ^ 128 := lt_trans hRlt h2N
  -- Evaluate t0 = X / 2^111
  have ht0_eq : (((w2 <<< 48) >>> 31) ||| (w1 >>> 47)).toNat = X / 2 ^ 111 := by
    have hpart1 : ((w2 <<< 48) >>> 31).toNat = (w2.toNat % 2 ^ 16) * 2 ^ 17 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      have h64 : (2 : Nat) ^ 64 = 2 ^ 16 * 2 ^ 48 := by rw [← pow_add]
      have h48 : (2 : Nat) ^ 48 = 2 ^ 17 * 2 ^ 31 := by rw [← pow_add]
      rw [h64, Nat.mul_mod_mul_right, h48, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
    have hpart2 : (w1 >>> 47).toNat = w1.toNat / 2 ^ 47 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hpart2_lt : w1.toNat / 2 ^ 47 < 2 ^ 17 := by
      have h64 : (2 : Nat) ^ 64 = 2 ^ 17 * 2 ^ 47 := by rw [← pow_add]
      exact Nat.div_lt_of_lt_mul (by linarith [w1.isLt])
    rw [BitVec.toNat_or, hpart1, hpart2, Nat.or_comm]
    have hlor : (w1.toNat / 2 ^ 47) ||| ((w2.toNat % 2 ^ 16) * 2 ^ 17) =
        w1.toNat / 2 ^ 47 + (w2.toNat % 2 ^ 16) * 2 ^ 17 := by
      simpa only [Nat.shiftLeft_eq] using nat_lor_eq_add_of_shift (b := w2.toNat % 2 ^ 16) hpart2_lt
    rw [hlor]
    have h111 : (2 : Nat) ^ 111 = 2 ^ 64 * 2 ^ 47 := by rw [← pow_add]
    have h128 : (2 : Nat) ^ 128 = 2 ^ 17 * 2 ^ 111 := by rw [← pow_add]
    have hXsplit : X = (w0.toNat + w1.toNat * 2 ^ 64) + (w2.toNat % 2 ^ 16) * 2 ^ 17 * 2 ^ 111 := by
      simp only [X]; rw [h128]; ring
    rw [hXsplit, Nat.add_mul_div_right _ _ (by positivity), h111, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt w0.isLt, Nat.zero_add]
  have hM_lt : M < 2 ^ 64 := by
    exact htBarrettM_lt ly
  have hq_bv : rv64_mulhu (((w2 <<< 48) >>> 31) ||| (w1 >>> 47)) (BitVec.ofNat 64 M) = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    rw [mulhu_toNat, ht0_eq, bv_ofNat_toNat_of_lt hM_lt, bv_ofNat_toNat_of_lt (by omega : q < 2 ^ 64)]
  -- Low 128 bits of q * N match (q * N_lo, mulhu(q, N_lo) + q * N_hi)
  have hN_lo : (BitVec.ofNat 64 (N % 2 ^ 64)).toNat = N % 2 ^ 64 :=
    bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hN_hi : (BitVec.ofNat 64 (N / 2 ^ 64)).toNat = N / 2 ^ 64 :=
    bv_ofNat_toNat_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))
  have hP_lo : BitVec.ofNat 64 q * BitVec.ofNat 64 (N % 2 ^ 64) = BitVec.ofNat 64 ((q * N) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), hN_lo, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hP_hi : rv64_mulhu (BitVec.ofNat 64 q) (BitVec.ofNat 64 (N % 2 ^ 64)) +
      BitVec.ofNat 64 q * BitVec.ofNat 64 (N / 2 ^ 64) = BitVec.ofNat 64 (((q * N) / 2 ^ 64) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, mulhu_toNat, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega),
      hN_lo, hN_hi, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
    have hNsp : N = N % 2 ^ 64 + (N / 2 ^ 64) * 2 ^ 64 := by linarith [Nat.div_add_mod N (2 ^ 64)]
    have hqN : q * N = q * (N % 2 ^ 64) + (q * (N / 2 ^ 64)) * 2 ^ 64 := by
      conv_lhs => rw [hNsp]
      ring
    rw [hqN, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hXlo : BitVec.ofNat 64 (X % 2 ^ 64) = w0 := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    have hX1 : X = w0.toNat + (w1.toNat + (w2.toNat % 2 ^ 16) * 2 ^ 64) * 2 ^ 64 := by
      simp only [X]; rw [h128]; ring
    rw [hX1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w0.isLt]
  have hXhi : BitVec.ofNat 64 ((X / 2 ^ 64) % 2 ^ 64) = w1 := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    have hX1 : X = w0.toNat + (w1.toNat + (w2.toNat % 2 ^ 16) * 2 ^ 64) * 2 ^ 64 := by
      simp only [X]; rw [h128]; ring
    rw [hX1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt w0.isLt, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w1.isLt]
  have hPR : q * N + R = X := Nat.add_sub_of_le hqlo
  obtain ⟨hR_lo, hR_hi⟩ := sub128_eq hPR hR128
  rw [hXlo] at hR_lo hR_hi
  rw [hXhi] at hR_hi
  have eQ : Q = BitVec.ofNat 64 q := hq_bv
  have ep : p0 = BitVec.ofNat 64 (q * N % 2 ^ 64) := by simp only [p0, eQ]; exact hP_lo
  refine ⟨q, R, hqlt, hPR, hRlt, h2N, eQ, by rw [ep]; exact hR_lo, ?_⟩
  simp only [b]
  rw [ep, eQ, hP_hi]; exact hR_hi

/-- One more subtraction. -/
theorem div_sub {N R : Nat} (h : N ≤ R) (hR : R < 2 ^ 128) :
    let r0 := BitVec.ofNat 64 (R % 2 ^ 64)
    let n0 := BitVec.ofNat 64 (N % 2 ^ 64)
    let b : Word := if r0.ult n0 = true then 1 else 0
    r0 - n0 = BitVec.ofNat 64 ((R - N) % 2 ^ 64) ∧ BitVec.ofNat 64 (R / 2 ^ 64) - BitVec.ofNat 64 (N / 2 ^ 64) - b = BitVec.ofNat 64 ((R - N) / 2 ^ 64) := by
  have h1 := sub128_eq (X := R) (P := N) (R := R - N) (by omega) (by omega)
  rwa [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]) : R / 2 ^ 64 < 2 ^ 64),
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_add]; omega) : N / 2 ^ 64 < 2 ^ 64)] at h1

/-! ### Blocks -/

open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Scheme

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev uoP (i : Nat) : Word := SG_PC_u_offer + BitVec.ofNat 64 (4 * i)
abbrev uoC (i n : Nat) : List (BitVec 32) := (CODE_u_offer.drop i).take n
abbrev uwP (i : Nat) : Word := SG_PC_u_word + BitVec.ofNat 64 (4 * i)
abbrev uwC (i n : Nat) : List (BitVec 32) := (CODE_u_word.drop i).take n
/-- `u_fail`. -/
abbrev ufP : Word := SG_PC_u_stop + BitVec.ofNat 64 (4 * 6)

theorem uo_steps (i n : Nat) {r : Result} (h : symRun {} (uoC i n) (uoP i) 60 = some r) (hin : i + n ≤ CODE_u_offer.length) (s : MachineState)
    (hpc : s.pc = uoP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub codeAt_SG_u_offer i n hin) s hpc ho
theorem uw_steps (i n : Nat) {r : Result} (h : symRun {} (uwC i n) (uwP i) 60 = some r) (hin : i + n ≤ CODE_u_word.length) (s : MachineState)
    (hpc : s.pc = uwP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub codeAt_SG_u_word i n hin) s hpc ho

shrincs_block oA := symRun {} (uoC 0 5) (uoP 0) 60
shrincs_block oB := symRun {} (uoC 6 16) (uoP 6) 60
shrincs_block oC := symRun {} (uoC 22 1) (uoP 22) 60
shrincs_block oD := symRun {} (uoC 23 1) (uoP 23) 60
shrincs_block oE := symRun {} (uoC 24 5) (uoP 24) 60
shrincs_block oG := symRun {} (uoC 29 1) (uoP 29) 60
shrincs_block oH := symRun {} (uoC 30 2) (uoP 30) 60
shrincs_block wA := symRun {} (uwC 0 1) (uwP 0) 60
shrincs_block wB := symRun {} (uwC 1 4) (uwP 1) 60
shrincs_block wC := symRun {} (uwC 5 3) (uwP 5) 60
shrincs_block wD := symRun {} (uwC 8 5) (uwP 8) 60
shrincs_block wE := symRun {} (uwC 13 2) (uwP 13) 60
shrincs_block wF := symRun {} (uwC 15 1) (uwP 15) 60
shrincs_block wG := symRun {} (uwC 16 3) (uwP 16) 60
shrincs_block wH := symRun {} (uwC 19 1) (uwP 19) 60
shrincs_block wI := symRun {} (uwC 20 2) (uwP 20) 60
shrincs_block wJ := symRun {} (uwC 22 2) (uwP 22) 60
shrincs_block wK := symRun {} (uwC 24 2) (uwP 24) 60
shrincs_block kA := symRun {} (CODE_u_const.take 12) SG_PC_u_const 60

/-! ### Tools -/

theorem av {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 n) 8 = true :=
  accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hn) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)

private theorem av2 {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 n) 2 = true := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  exact accessValid_of_nat _ 2 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem hu0_shl17 (w : Word) : (UnOp.ld .hu 0).eval w <<< ((17#64 : Word).toNat % 64) = (w <<< 48) >>> 31 := by
  unfold UnOp.eval LoadKind.fromWord extractHalfword
  apply BitVec.eq_of_toNat_eq
  simp only [show (17#64 : Word).toNat % 64 = 17 from rfl, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hx := w.isLt; omega

theorem ofN_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

theorem ofN_dec {n : Nat} : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]

theorem tabE : 0x200000 ≤ MS_TAB_END := by decide
theorem roLo : RODATA_LO % 8 = 0 ∧ RODATA_LO + 512 ≤ 2 ^ 24 := by decide

/-- The words of a metadata row that the offers use. -/
structure MetaU (s : MachineState) (m l : Nat) : Prop where
  L : s.getMem (BitVec.ofNat 64 (m + 24)) = BitVec.ofNat 64 (htL l)
  w : s.getMem (BitVec.ofNat 64 (m + 32)) = BitVec.ofNat 64 (htW l)
  T : s.getMem (BitVec.ofNat 64 (m + 48)) = BitVec.ofNat 64 (htCarryT l)
  lim : s.getMem (BitVec.ofNat 64 (m + 64)) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l)
  N0 : s.getMem (BitVec.ofNat 64 (m + 72)) = BitVec.ofNat 64 (N_HTX l % 2 ^ 64)
  N1 : s.getMem (BitVec.ofNat 64 (m + 80)) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64)
  ba : s.getMem (BitVec.ofNat 64 (m + 88)) = BitVec.ofNat 64 (htBarrettM l)

theorem metaU {s : MachineState} {m l : Nat} (hl : l < 4) (h : MetaAt s (BitVec.ofNat 64 m) l) : MetaU s m l := by
  have g : ∀ i < 16, s.getMem (BitVec.ofNat 64 (m + 8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by rw [BitVec.ofNat_add]; exact h.get hl hi
  exact ⟨g 3 (by decide), g 4 (by decide), g 6 (by decide), g 8 (by decide), g 9 (by decide), g 10 (by decide), g 11 (by decide)⟩

theorem numU {l : Nat} (hl : l < 4) : 1 ≤ htL l ∧ htL l ≤ 22 ∧ 2 ≤ htW l ∧ htW l ≤ 64 ∧ 0 < htCarryT l ∧ htCarryT l < 2 ^ 64 ∧
    K_HIT_144 * htCarryT l < 2 ^ 64 ∧ 0 < N_HTX l ∧ htV l ≤ 1000 := by
  interval_cases l <;> decide +kernel

theorem UFix.frame {U : Up} {F pt : Nat} {s t : MachineState} (hU : UpOK U) (h : UFix U s) (hp : pt = UB + 16 ∨ pt = UB + 32) (hF : MS_TAB_END + 48 ≤ F) (hF2 : F + 144 ≤ U.m)
    (hm : MemEqOutside (offR F pt) s t) : UFix U t := by
  have hB : UB = 0x4900 := rfl
  have hE := tabE; have hR := roLo; have hy := hU.y; have hmm := hU.m
  have g : ∀ n, (n < 0x1260 ∨ UB ≤ n ∧ n < UB + 16 ∨ UB + 48 ≤ n ∧ n < UB + 64 ∨ UB + 96 ≤ n ∧ n < UB + 120 ∨ 0x10000 ≤ n ∧ n < 0x200000 ∨ U.m ≤ n ∧ n < 2 ^ 64) →
      t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n hn => hm _ (by
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  refine ⟨(g _ (by omega)).trans h.hd, (g _ (by omega)).trans h.tree, (g _ (by omega)).trans h.z6, (g _ (by omega)).trans h.z7, (g _ (by omega)).trans h.cr, (g _ (by omega)).trans h.m, ?_, ?_⟩
  · intro i hi; rw [← h.mt i hi, ← BitVec.ofNat_add]; exact g _ (by omega)
  · intro k hk x hx
    have h1 : dpA U.y ≤ 0x40000 ∧ 0x10000 ≤ dpA U.y := by unfold dpA; split <;> decide
    have h2 := (numU hy.2).2.2.2.2.2.2.2.2
    rw [← h.dp k hk x hx]; exact g _ (by omega)

/-- A hash call between steps. -/
theorem Amt.hashS {image : Image} {s u : MachineState} {q : Query} {k cyc K : Nat} {Q : MachineState → BitVec 256 → Nat → Nat → Prop} (st : Steps image s k cyc u)
    (hf : fetch image u = some (.base .ECALL)) (h5 : u.getReg .x5 = 0#64) (hv : hashArgumentsValid u = true) (hq : hashInput u = q) (hb : q.blocks = 1)
    (h : ∀ a, ∃ t j c κ, Steps image (writeHash u a) j c t ∧ k + 1 + j ≤ κ ∧ cyc + c ≤ κ ∧ κ ≤ K ∧ Q t a κ 1) : Amt image s (hQuery q) K Q := by
  have hk : k + 1 ≤ K := by obtain ⟨_, _, _, _, _, h1, _, h3, _⟩ := h 0; omega
  refine (SimRun.steps_then st ((SimRun.of_hash hf h5 hv hq).then_steps_var (M := K - k - 1) (Q := fun t a c => ∃ κ ≤ K, k + c.steps ≤ κ ∧
    cyc + c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + κ ∧ c.blocks = 1 ∧ Q t a κ 1) ?_)).conseq (by omega) ?_
  · rintro _ a _ ⟨rfl, rfl⟩ _
    obtain ⟨t, j, c, κ, h0, h1, h2, h3, h4⟩ := h a
    exact ⟨j, c, t, by omega, h0, κ, h3, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, hb, Nat.add_zero]; omega, by simp only [ExecCost.add, hb], h4⟩
  · rintro t a _ ⟨c, ⟨κ, h1, h2, h3, h4, h5⟩, _, rfl⟩ _
    refine ⟨κ, h1, h2, ?_, ?_⟩
    · simpa only [ExecCost.add, Nat.zero_add] using h3
    · simpa only [ExecCost.add, Nat.zero_add, h4] using h5

/-! ### The offer -/

theorem oA_run (s : MachineState) (hpc : s.pc = uoP 0) (pt e : Nat) (h16 : s.getReg .x16 = BitVec.ofNat 64 pt) (h21 : s.getReg .x21 = BitVec.ofNat 64 e)
    (hp : pt % 8 = 0 ∧ pt + 16 ≤ 2 ^ 24) (he : e % 8 = 0 ∧ e + 16 ≤ 2 ^ 24) : ∃ t, Steps signImage s 5 5 t ∧ t.pc = uoP 5 ∧
    t.getReg .x26 = s.getReg .x26 + 18446744073709551615#64 ∧ RegsPreserved [.x26, .x28, .x29] s t ∧
    ∀ a, t.getMem a = if a = BitVec.ofNat 64 (pt + 8) then s.getMem (BitVec.ofNat 64 (e + 8)) else if a = BitVec.ofNat 64 pt then s.getMem (BitVec.ofNat 64 e) else s.getMem a := by
  have e1 : BitVec.ofNat 64 pt + 8#64 = BitVec.ofNat 64 (pt + 8) := (BitVec.ofNat_add ..).symm
  have e2 : BitVec.ofNat 64 e + 8#64 = BitVec.ofNat 64 (e + 8) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uo_steps 0 5 oA (by decide) s hpc ?_, by simp only [Result.toState_pc, oA.res, E.eval]; decide, rfl, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [Result.obligs, oA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16, h21, e1, e2, BitVec.add_zero, av hp.1 (by omega), av he.1 (by omega),
      av (n := pt + 8) (by omega) (by omega), av (n := e + 8) (by omega) (by omega), and_true]
  · rw [← e1, ← e2, ← h16, ← h21, ← BitVec.add_zero (s.getReg .x16), BitVec.add_zero (s.getReg .x16)]
    have : (oA.res.toState s).getMem a = if a = s.getReg .x16 + 8#64 then s.getMem (s.getReg .x21 + 8#64) else if a = s.getReg .x16 + 0#64 then s.getMem (s.getReg .x21) else s.getMem a := rfl
    rwa [BitVec.add_zero] at this

theorem div_run (s : MachineState) (hpc : s.pc = uoP 6) (ly A : Nat) (w0 w1 w2 : Word) (h12 : s.getReg .x12 = BitVec.ofNat 64 A) (hA : A % 8 = 0 ∧ A + 24 ≤ 2 ^ 24)
    (m0 : s.getMem (BitVec.ofNat 64 A) = w0) (m1 : s.getMem (BitVec.ofNat 64 (A + 8)) = w1) (m2 : s.getMem (BitVec.ofNat 64 (A + 16)) = w2)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64)) (h14 : s.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly)) :
    let X : Nat := w0.toNat + w1.toNat * 2 ^ 64 + (w2.toNat % 2 ^ 16) * 2 ^ 128
    ∃ t k c, k ≤ 24 ∧ c ≤ 36 ∧ Steps signImage s k c t ∧ t.pc = uoP 29 ∧ X / N_HTX ly < 2 ^ 64 ∧ t.getReg .x30 = BitVec.ofNat 64 (X / N_HTX ly) ∧
      t.getReg .x28 = BitVec.ofNat 64 (X % N_HTX ly % 2 ^ 64) ∧ t.getReg .x29 = BitVec.ofNat 64 (X % N_HTX ly / 2 ^ 64) ∧
      RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro X
  obtain ⟨q, R, hq, hX, hR, hN, eQ, er0, er1⟩ := div_est ly w0 w1 w2
  have hX : q * N_HTX ly + R = X := hX
  have e8 : BitVec.ofNat 64 A + 8#64 = BitVec.ofNat 64 (A + 8) := (BitVec.ofNat_add ..).symm
  have e16 : BitVec.ofNat 64 A + 16#64 = BitVec.ofNat 64 (A + 16) := (BitVec.ofNat_add ..).symm
  have hNp := nHtx_pos ly
  set N := N_HTX ly
  have sB := uo_steps 6 16 oB (by decide) s hpc (by
    simp only [Result.obligs, oB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12, e8, e16, BitVec.add_zero, av hA.1 (by omega),
      av (n := A + 8) (by omega) (by omega), av2 (n := A + 16) (by omega) (by omega), and_true, true_and]
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have u30 : (oB.res.toState s).getReg .x30 = BitVec.ofNat 64 q := by
    simp only [Result.toState_getReg, oB.res, RegFile.get, E.eval, BinOp.eval, h12, h15, e8, e16, m1, m2, hu0_shl17]; exact eQ
  have u28 : (oB.res.toState s).getReg .x28 = BitVec.ofNat 64 (R % 2 ^ 64) := by
    simp only [Result.toState_getReg, oB.res, RegFile.get, E.eval, BinOp.eval, h12, h13, h15, e8, e16, m0, m1, m2, hu0_shl17]; exact er0
  have u29 : (oB.res.toState s).getReg .x29 = BitVec.ofNat 64 (R / 2 ^ 64) := by
    simp only [Result.toState_getReg, oB.res, RegFile.get, E.eval, BinOp.eval, h12, h13, h14, h15, e8, e16, m0, m1, m2, hu0_shl17]; exact er1
  have up : (oB.res.toState s).pc = if (BitVec.ofNat 64 (R / 2 ^ 64)).ult (BitVec.ofNat 64 (N / 2 ^ 64)) = true then uoP 29 else uoP 22 := by
    rw [← u29, ← h14]; exact congrArg₂ (ite _) (by simp only [E.eval]; decide) (by simp only [E.eval]; decide)
  have ur : RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s (oB.res.toState s) := SymState.regsPreserved rfl s _
  have um : ∀ a, (oB.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sB : Steps signImage s 16 28 (oB.res.toState s) := sB
  generalize oB.res.toState s = u at *
  have hRh : R / 2 ^ 64 < 2 ^ 64 := by omega
  have hNh : N / 2 ^ 64 < 2 ^ 64 := by omega
  have hRl : R % 2 ^ 64 < 2 ^ 64 := by omega
  have hNl : N % 2 ^ 64 < 2 ^ 64 := by omega
  simp only [BitVec.ult, bv_ofNat_toNat_of_lt hRh, bv_ofNat_toNat_of_lt hNh, decide_eq_true_eq] at up
  have fin : ∀ (qF RF : Nat), RF < N → qF * N + RF = X → X / N = qF ∧ X % N = RF := fun qF RF h h' => by
    have : X = N * qF + RF := by rw [← h', Nat.mul_comm]
    exact ⟨by rw [this, Nat.mul_add_div hNp, Nat.div_eq_of_lt h, Nat.add_zero], by rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
  -- no subtraction
  have small : ∀ (v : MachineState) (k c : Nat), R < N → k ≤ 24 → c ≤ 36 → Steps signImage s k c v → v.pc = uoP 29 → (∀ r, v.getReg r = u.getReg r) → (∀ a, v.getMem a = u.getMem a) →
      ∃ t k c, k ≤ 24 ∧ c ≤ 36 ∧ Steps signImage s k c t ∧ t.pc = uoP 29 ∧ X / N < 2 ^ 64 ∧ t.getReg .x30 = BitVec.ofNat 64 (X / N) ∧
        t.getReg .x28 = BitVec.ofNat 64 (X % N % 2 ^ 64) ∧ t.getReg .x29 = BitVec.ofNat 64 (X % N / 2 ^ 64) ∧
        RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a :=
    fun v k c h hk hc sv pv rv mv => by
      obtain ⟨f1, f2⟩ := fin q R h hX
      exact ⟨v, k, c, hk, hc, sv, pv, by omega, by rw [rv, u30, f1], by rw [rv, u28, f2], by rw [rv, u29, f2], fun r hr => (rv r).trans (ur r hr), fun a => (mv a).trans (um a)⟩
  have big : ∀ (v : MachineState) (k c : Nat), N ≤ R → k ≤ 19 → c ≤ 31 → Steps signImage s k c v → v.pc = uoP 24 → (∀ r, v.getReg r = u.getReg r) → (∀ a, v.getMem a = u.getMem a) →
      ∃ t k c, k ≤ 24 ∧ c ≤ 36 ∧ Steps signImage s k c t ∧ t.pc = uoP 29 ∧ X / N < 2 ^ 64 ∧ t.getReg .x30 = BitVec.ofNat 64 (X / N) ∧
        t.getReg .x28 = BitVec.ofNat 64 (X % N % 2 ^ 64) ∧ t.getReg .x29 = BitVec.ofNat 64 (X % N / 2 ^ 64) ∧
        RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := fun v k c h hk hc sv pv rv mv => by
    obtain ⟨f1, f2⟩ := fin (q + 1) (R - N) (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    obtain ⟨d0, d1⟩ := div_sub h (by omega)
    have v28 := (rv .x28).trans u28
    have v29 := (rv .x29).trans u29
    have v30 := (rv .x30).trans u30
    have v13 := ((rv .x13).trans (ur _ (by decide))).trans h13
    have v14 := ((rv .x14).trans (ur _ (by decide))).trans h14
    have sE : Steps signImage v 5 5 _ := uo_steps 24 5 oE (by decide) v pv (by simp [Result.obligs, oE.res, Oblig.all])
    have rE : RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] v (oE.res.toState v) := SymState.regsPreserved rfl v _
    refine ⟨_, _, _, by omega, by omega, sv.trans sE, by simp only [Result.toState_pc, oE.res, E.eval]; decide, by omega, ?_, ?_, ?_,
      fun r hr => (rE r hr).trans ((rv r).trans (ur r hr)), fun a => (SymState.memEq_of_nil rfl v _ a).trans ((mv a).trans (um a))⟩
    · simp only [Result.toState_getReg, oE.res, RegFile.get, E.eval, BinOp.eval, v30, f1]; exact (BitVec.ofNat_add ..).symm
    · simp only [Result.toState_getReg, oE.res, RegFile.get, E.eval, BinOp.eval, v28, v13, f2]; exact d0
    · simp only [Result.toState_getReg, oE.res, RegFile.get, E.eval, BinOp.eval, v28, v29, v13, v14, f2]; exact d1
  by_cases c1 : R / 2 ^ 64 < N / 2 ^ 64
  · rw [if_pos c1] at up
    exact small u 16 28 (by omega) (by decide) (by decide) sB up (fun _ => rfl) fun _ => rfl
  rw [if_neg c1] at up
  have sC : Steps signImage u 1 1 _ := uo_steps 22 1 oC (by decide) u up (by simp [Result.obligs, oC.res, Oblig.all])
  have pC : (oC.res.toState u).pc = if R / 2 ^ 64 = N / 2 ^ 64 then uoP 23 else uoP 24 := by
    have h14' := (ur .x14 (by decide)).trans h14
    simp only [Result.toState_pc, oC.res, E.eval, CmpOp.eval, u29, h14', bne_iff_ne]
    by_cases c2 : R / 2 ^ 64 = N / 2 ^ 64
    · rw [if_pos c2, if_neg (by rw [c2]; exact fun h => h rfl)]; decide
    · rw [if_neg c2, if_pos (ofN_ne hRh hNh c2)]; decide
  have rC : ∀ r, (oC.res.toState u).getReg r = u.getReg r := fun r => SymState.regsPreserved (clob := []) rfl u _ r (by simp)
  have mC : ∀ a, (oC.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  generalize oC.res.toState u = v at *
  by_cases c2 : R / 2 ^ 64 = N / 2 ^ 64
  · rw [if_pos c2] at pC
    have sD : Steps signImage v 1 1 _ := uo_steps 23 1 oD (by decide) v pC (by simp [Result.obligs, oD.res, Oblig.all])
    have pD : (oD.res.toState v).pc = if R % 2 ^ 64 < N % 2 ^ 64 then uoP 29 else uoP 24 := by
      have h13' := ((rC .x13).trans (ur .x13 (by decide))).trans h13
      simp only [Result.toState_pc, oD.res, E.eval, CmpOp.eval, (rC .x28).trans u28, h13', BitVec.ult, bv_ofNat_toNat_of_lt hRl, bv_ofNat_toNat_of_lt hNl, decide_eq_true_eq]
      by_cases c3 : R % 2 ^ 64 < N % 2 ^ 64
      · rw [if_pos c3, if_pos c3]; decide
      · rw [if_neg c3, if_neg c3]; decide
    have rD : ∀ r, (oD.res.toState v).getReg r = v.getReg r := fun r => SymState.regsPreserved (clob := []) rfl v _ r (by simp)
    have mD : ∀ a, (oD.res.toState v).getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
    generalize oD.res.toState v = w at *
    by_cases c3 : R % 2 ^ 64 < N % 2 ^ 64
    · rw [if_pos c3] at pD
      exact small w 18 30 (by omega) (by decide) (by decide) ((sB.trans sC).trans sD) pD (fun r => (rD r).trans (rC r)) fun a => (mD a).trans (mC a)
    · rw [if_neg c3] at pD
      exact big w 18 30 (by omega) (by decide) (by decide) ((sB.trans sC).trans sD) pD (fun r => (rD r).trans (rC r)) fun a => (mD a).trans (mC a)
  · rw [if_neg c2] at pC
    exact big v 17 29 (by omega) (by decide) (by decide) (sB.trans sC) pC rC mC

/-- The two tests of the quotient `Q`. -/
theorem test_run (s : MachineState) (hpc : s.pc = uoP 29) (Q lim T cr : Nat) (hQ : Q < 2 ^ 64) (hl : lim < 2 ^ 64) (hT : 0 < T ∧ T < 2 ^ 64) (hc : cr < 2 ^ 64)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 Q) (h9 : s.getReg .x9 = BitVec.ofNat 64 lim) (h23 : s.getReg .x23 = BitVec.ofNat 64 T) (h17 : s.getReg .x17 = BitVec.ofNat 64 cr) :
    ∃ t k c, k ≤ 3 ∧ c ≤ 6 ∧ Steps signImage s k c t ∧ t.pc = (if Q < lim ∧ Q % T = cr then uwP 0 else uoP 32) ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have sG : Steps signImage s 1 1 _ := uo_steps 29 1 oG (by decide) s hpc (by simp [Result.obligs, oG.res, Oblig.all])
  have pG : (oG.res.toState s).pc = if Q < lim then uoP 30 else uoP 32 := by
    simp only [Result.toState_pc, oG.res, E.eval, CmpOp.eval, h30, h9, BitVec.ult, bv_ofNat_toNat_of_lt hQ, bv_ofNat_toNat_of_lt hl]
    by_cases c : Q < lim
    · rw [if_pos c, if_neg (by simp [c])]; decide
    · rw [if_neg c, if_pos (by simp [c])]; decide
  have rG : ∀ r, (oG.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have mG : ∀ a, (oG.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize oG.res.toState s = u at *
  by_cases c : Q < lim
  · rw [if_pos c] at pG
    have sH : Steps signImage u 2 5 _ := uo_steps 30 2 oH (by decide) u pG (by simp [Result.obligs, oH.res, Oblig.all])
    refine ⟨_, 3, 6, le_rfl, le_rfl, sG.trans sH, ?_, fun r hr => (SymState.regsPreserved (clob := [.x6]) rfl u _ r hr).trans (rG r), fun a => (SymState.memEq_of_nil rfl u _ a).trans (mG a)⟩
    have hr : rv64_remu (BitVec.ofNat 64 Q) (BitVec.ofNat 64 T) = BitVec.ofNat 64 (Q % T) := by
      unfold rv64_remu
      rw [if_neg (by simpa using ofN_ne hT.2 (by decide) (by omega : T ≠ 0))]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hQ, bv_ofNat_toNat_of_lt hT.2, bv_ofNat_toNat_of_lt ((Nat.mod_le _ _).trans_lt hQ)]
    simp only [Result.toState_pc, oH.res, E.eval, BinOp.eval, CmpOp.eval, rG, h30, h23, h17, hr, beq_iff_eq]
    by_cases d : Q % T = cr
    · rw [if_pos (by rw [d]), if_pos ⟨c, d⟩]; decide
    · rw [if_neg (ofN_ne ((Nat.mod_le _ _).trans_lt hQ) hc d), if_neg (fun h => d h.2)]; decide
  · rw [if_neg c] at pG
    exact ⟨u, 1, 1, by decide, by decide, sG, by rw [pG, if_neg fun h => c h.1], fun r _ => rG r, mG⟩

/-! ### The word -/

/-- The end of a round. -/
theorem ucnt_tail (u : MachineState) (hu : u.pc = uwP 16) (c n : Nat) (hn : n + 1 < 100)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c)) (h6 : u.getReg .x6 = BitVec.ofNat 64 (n + 1)) : ∃ t, Steps signImage u 3 3 t ∧
      t.pc = (if n = 0 then uwP 19 else uwP 13) ∧ t.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * (c + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 n ∧
      RegsPreserved [.x5, .x6] u t ∧ ∀ a, t.getMem a = u.getMem a := by
  refine ⟨_, uw_steps 16 3 wG (by decide) u hu (by simp [Result.obligs, wG.res, Oblig.all]), ?_, ?_, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
  · simp only [Result.toState_pc, wG.res, E.eval, BinOp.eval, CmpOp.eval, h6, ofN_dec, bne_iff_ne]
    by_cases h0 : n = 0
    · rw [if_pos h0, if_neg (by rw [h0]; exact fun h => h rfl)]; decide
    · rw [if_neg h0, if_pos (ofN_ne (by omega) (by decide) h0)]; decide
  · change u.getReg .x5 + 8#64 = _
    rw [h5]; exact (BitVec.ofNat_add ..).symm
  · change u.getReg .x6 + 18446744073709551615#64 = _
    rw [h6, ofN_dec]

/-- The comparison. -/
theorem ucnt_cmp (s : MachineState) (hpc : s.pc = uwP 13) (c d w1 : Nat) (hc : c < 22) (hd : d < 2 ^ 64) (hw : w1 < 2 ^ 64)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c)) (h7 : s.getReg .x7 = BitVec.ofNat 64 w1) (hm : s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 d) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = (if d = w1 then uwP 15 else uwP 16) ∧ RegsPreserved [.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e5 : s.getReg .x5 + 608#64 = BitVec.ofNat 64 (0x1260 + 8 * c) := by
    rw [h5, ← BitVec.ofNat_add, show 0x1000 + 8 * c + 608 = 0x1260 + 8 * c by omega]
  have hv : accessValid (s.getReg .x5 + 608#64) 8 = true := by
    rw [e5]; exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  refine ⟨_, uw_steps 13 2 wE (by decide) s hpc (by simpa [Result.obligs, wE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, wE.res, E.eval, BinOp.eval, CmpOp.eval, e5, h7, hm, bne_iff_ne]
  by_cases h : d = w1
  · rw [if_pos h, if_neg (by rw [h]; exact fun h => h rfl)]; decide
  · rw [if_neg h, if_pos (ofN_ne hd hw h)]; decide

theorem ucnt_inc (s : MachineState) (hpc : s.pc = uwP 15) : ∃ t, Steps signImage s 1 1 t ∧ t.pc = uwP 16 ∧ t.getReg .x28 = s.getReg .x28 + 1#64 ∧
    RegsPreserved [.x28] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, uw_steps 15 1 wF (by decide) s hpc (by simp [Result.obligs, wF.res, Oblig.all]), by simp only [Result.toState_pc, wF.res, E.eval]; decide, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- One round of the count. -/
theorem ucnt_step (s : MachineState) (hpc : s.pc = uwP 13) (c d w1 n k : Nat) (hc : c < 22) (hd : d < 2 ^ 64) (hw : w1 < 2 ^ 64) (hn : n + 1 < 100)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c)) (h6 : s.getReg .x6 = BitVec.ofNat 64 (n + 1)) (h7 : s.getReg .x7 = BitVec.ofNat 64 w1)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 k) (hm : s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 d) :
    ∃ t j, j ≤ 6 ∧ Steps signImage s j j t ∧ t.pc = (if n = 0 then uwP 19 else uwP 13) ∧ t.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * (c + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 n ∧ t.getReg .x28 = BitVec.ofNat 64 (k + if d = w1 then 1 else 0) ∧
      RegsPreserved [.x5, .x6, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t1, s1, p1, r1, m1⟩ := ucnt_cmp s hpc c d w1 hc hd hw h5 h7 hm
  by_cases h : d = w1
  · rw [if_pos h] at p1
    obtain ⟨t2, s2, p2, v2, r2, m2⟩ := ucnt_inc t1 p1
    obtain ⟨t, s3, p3, v5, v6, r3, m3⟩ := ucnt_tail t2 p2 c n hn (by rw [r2 _ (by decide), r1 _ (by decide), h5]) (by rw [r2 _ (by decide), r1 _ (by decide), h6])
    refine ⟨t, 6, le_rfl, (s1.trans s2).trans s3, p3, v5, v6, ?_, ?_, fun a => by rw [m3, m2, m1]⟩
    · rw [r3 _ (by decide), v2, r1 _ (by decide), h28, if_pos h]; exact (BitVec.ofNat_add ..).symm
    · exact (r1.trans r2 (c := [.x5, .x6, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide)
  · rw [if_neg h] at p1
    obtain ⟨t, s3, p3, v5, v6, r3, m3⟩ := ucnt_tail t1 p1 c n hn (by rw [r1 _ (by decide), h5]) (by rw [r1 _ (by decide), h6])
    exact ⟨t, 5, by decide, s1.trans s3, p3, v5, v6, by rw [r3 _ (by decide), r1 _ (by decide), h28, if_neg h, Nat.add_zero],
      r1.trans r3 (by decide) (by decide), fun a => by rw [m3, m1]⟩

theorem ucnt_loop (w1 : Nat) (hw : w1 < 2 ^ 64) (v : List Nat) (hv : v.length ≤ 22) (hd : ∀ d ∈ v, d < 2 ^ 64) : ∀ (n c k : Nat) (s : MachineState), c + (n + 1) = v.length → k ≤ c →
    s.pc = uwP 13 → (∀ c < v.length, s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 (v.getD c 0)) →
    s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c) → s.getReg .x6 = BitVec.ofNat 64 (n + 1) → s.getReg .x7 = BitVec.ofNat 64 w1 →
    s.getReg .x28 = BitVec.ofNat 64 k →
    ∃ t j, j ≤ 6 * (n + 1) ∧ Steps signImage s j j t ∧ t.pc = uwP 19 ∧ t.getReg .x28 = BitVec.ofNat 64 (k + (v.drop c).count w1) ∧
      RegsPreserved [.x5, .x6, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro n
  induction n with
  | zero =>
    intro c k s hc hk hpc hm h5 h6 h7 h28
    have hcl : c < v.length := by omega
    obtain ⟨t, j, hj, st, p, v5, v6, v28, r, m⟩ := ucnt_step s hpc c _ w1 0 k (by omega) (by rw [← List.getElem_eq_getD (h := hcl)]; exact hd _ (List.getElem_mem _)) hw (by omega) h5 h6 h7 h28 (hm c hcl)
    refine ⟨t, j, hj, st, p, ?_, r, m⟩
    rw [v28, List.drop_eq_getElem_cons hcl, List.drop_eq_nil_of_le (by omega), ← List.getElem_eq_getD (h := hcl)]
    simp [List.count_cons]
  | succ n ih =>
    intro c k s hc hk hpc hm h5 h6 h7 h28
    have hcl : c < v.length := by omega
    obtain ⟨t, j, hj, st, p, v5, v6, v28, r, m⟩ := ucnt_step s hpc c _ w1 (n + 1) k (by omega) (by rw [← List.getElem_eq_getD (h := hcl)]; exact hd _ (List.getElem_mem _)) hw (by omega) h5 h6 h7 h28 (hm c hcl)
    obtain ⟨t', j', hj', st', p', w28, r', m'⟩ := ih (c + 1) _ t (by omega) (by split <;> omega) p (fun c h => (m _).trans (hm c h)) v5 v6 ((r _ (by decide)).trans h7) v28
    refine ⟨t', j + j', by omega, st.trans st', p', ?_, r.trans r' (fun _ h => h) (fun _ h => h), fun a => (m' a).trans (m a)⟩
    rw [w28, List.drop_eq_getElem_cons hcl, List.count_cons, ← List.getElem_eq_getD (h := hcl)]
    simp only [beq_iff_eq]; congr 1; omega

/-- What `unrank_wots` does in the sign program (`unrankWots_spec` at `wotsAt_SG`). -/
def UnrankSG : Prop := ∀ (s : MachineState), s.pc = SG_PC_divmod_128_64 + WOTS_unrank_wots → ∀ (l rk : Nat) (m : Word),
    l < 4 → rk < N_HTX l → MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES → DpInMem s (dpA l) (htW l) (htV l) → StackOK s 48 →
    s.getReg .x3 = 0x1000#64 → s.getReg .x10 = m → s.getReg .x11 = BitVec.ofNat 64 rk → s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) →
    ∃ t k cyc, k ≤ 13000 ∧ cyc ≤ 13500 ∧ Steps signImage s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧ WDigs t (unrankWots l rk) (htL l)

/-- Metadata address and stack pointer of the word part. -/
structure WI (U : Up) (F : Nat) (s : MachineState) : Prop where
  sp : s.getReg .x2 = BitVec.ofNat 64 F
  s11 : s.getReg .x27 = BitVec.ofNat 64 UB
  fix : UFix U s

theorem ubA (k : Nat) : BitVec.ofNat 64 UB + BitVec.ofNat 64 k = BitVec.ofNat 64 (UB + k) := (BitVec.ofNat_add ..).symm

theorem wA_run (s : MachineState) (hpc : s.pc = uwP 0) (F : Nat) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hF : F + 144 ≤ 2 ^ 24) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = uwP 1 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 (F + 136) then s.getReg .x1 else s.getMem a := by
  have e : BitVec.ofNat 64 F + 136#64 = BitVec.ofNat 64 (F + 136) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_steps 0 1 wA (by decide) s hpc ?_, by simp only [Result.toState_pc, wA.res, E.eval]; decide, fun r => SymState.regsPreserved (clob := []) rfl s _ r (List.not_mem_nil), fun a => ?_⟩
  · simp only [Result.obligs, wA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2, e, av (n := F + 136) (by omega) (by omega), and_true]
  · rw [← e, ← h2]; rfl

theorem wB_run (s : MachineState) (hpc : s.pc = uwP 1) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) : ∃ t, Steps signImage s 4 4 t ∧ t.pc = SG_PC_divmod_128_64 + WOTS_unrank_wots ∧
    t.getReg .x1 = uwP 5 ∧ t.getReg .x10 = ub s 104 ∧ t.getReg .x11 = s.getReg .x28 ∧ t.getReg .x12 = s.getReg .x29 ∧ RegsPreserved [.x1, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, uw_steps 1 4 wB (by decide) s hpc ?_, by simp only [Result.toState_pc, wB.res, E.eval]; decide, by simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval]; decide, ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, wB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide
  · simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval, BinOp.eval, h27, ubA]
  all_goals simp only [Result.toState_getReg, wB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]

theorem wC_run (s : MachineState) (hpc : s.pc = uwP 5) (m : Nat) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hm : ub s 104 = BitVec.ofNat 64 m) (hm8 : m % 8 = 0) (hmm : m + 128 ≤ 2 ^ 24) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = SG_PC_fold_ok ∧ t.getReg .x1 = uwP 8 ∧ t.getReg .x10 = s.getMem (BitVec.ofNat 64 (m + 24)) ∧
      t.getReg .x31 = BitVec.ofNat 64 m ∧ RegsPreserved [.x1, .x10, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hm' : s.getMem (BitVec.ofNat 64 UB + 104#64) = BitVec.ofNat 64 m := by rw [ubA]; exact hm
  have e : BitVec.ofNat 64 m + 24#64 = BitVec.ofNat 64 (m + 24) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_steps 5 3 wC (by decide) s hpc ?_, by simp only [Result.toState_pc, wC.res, E.eval] <;> decide, by simp only [Result.toState_getReg, wC.res, RegFile.get, E.eval]; decide, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, wC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h27, hm', e, av (n := m + 24) (by omega) (by omega), true_and, and_true]; decide
  · simp only [Result.toState_getReg, wC.res, RegFile.get, E.eval, BinOp.eval, h27, hm', e]
  · simp only [Result.toState_getReg, wC.res, RegFile.get, E.eval, BinOp.eval, h27, hm']

theorem wD_run (s : MachineState) (hpc : s.pc = uwP 8) (m : Nat) (h31 : s.getReg .x31 = BitVec.ofNat 64 m) (hm8 : m % 8 = 0) (hmm : m + 128 ≤ 2 ^ 24) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = uwP 13 ∧ t.getReg .x5 = 0x1000#64 ∧ t.getReg .x6 = s.getMem (BitVec.ofNat 64 (m + 24)) ∧
      t.getReg .x7 = s.getMem (BitVec.ofNat 64 (m + 32)) + 18446744073709551615#64 ∧ t.getReg .x28 = 0#64 ∧ RegsPreserved [.x5, .x6, .x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : BitVec.ofNat 64 m + 24#64 = BitVec.ofNat 64 (m + 24) := (BitVec.ofNat_add ..).symm
  have e' : BitVec.ofNat 64 m + 32#64 = BitVec.ofNat 64 (m + 32) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_steps 8 5 wD (by decide) s hpc ?_, by simp only [Result.toState_pc, wD.res, E.eval]; decide, rfl, ?_, ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, wD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h31, e, e', av (n := m + 24) (by omega) (by omega), av (n := m + 32) (by omega) (by omega), true_and, and_true]
  all_goals simp only [Result.toState_getReg, wD.res, RegFile.get, E.eval, BinOp.eval, h31, e, e']

theorem wH_run (s : MachineState) (hpc : s.pc = uwP 19) (k : Nat) (hk : k < 2 ^ 64) (P : Prop) [Decidable P] (h28 : s.getReg .x28 = BitVec.ofNat 64 k)
    (h10 : s.getReg .x10 = if P then 3#64 else 0#64) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = (if k < 3 ∧ P then SG_PC_u_hit else uwP 20) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, uw_steps 19 1 wH (by decide) s hpc (by simp [Result.obligs, wH.res, Oblig.all]), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, wH.res, E.eval, CmpOp.eval, h28, h10, BitVec.ult, bv_ofNat_toNat_of_lt hk, decide_eq_true_eq]
  by_cases hP : P
  · by_cases h : k < 3
    · rw [if_pos hP, if_pos (show k < (3#64 : Word).toNat from h), if_pos ⟨h, hP⟩] <;> decide
    · rw [if_pos hP, if_neg (show ¬ k < (3#64 : Word).toNat from h), if_neg (fun q => h q.1)]; decide
  · rw [if_neg hP, if_neg (show ¬ k < (0#64 : Word).toNat from Nat.not_lt_zero k), if_neg (fun q => hP q.2)]; decide

theorem wI_run (s : MachineState) (hpc : s.pc = uwP 20) (j : Nat) (hj : j < 2 ^ 64) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (h : ub s 120 = BitVec.ofNat 64 j) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = (if j = 0 then ufP else uwP 22) ∧ t.getReg .x5 = BitVec.ofNat 64 j ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h' : s.getMem (BitVec.ofNat 64 UB + 120#64) = BitVec.ofNat 64 j := by rw [ubA]; exact h
  refine ⟨_, uw_steps 20 2 wI (by decide) s hpc ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, wI.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide
  · simp only [Result.toState_pc, wI.res, E.eval, BinOp.eval, CmpOp.eval, h27, h', beq_iff_eq]
    by_cases c : j = 0
    · rw [if_pos c, if_pos (by rw [c])]; decide
    · rw [if_neg c, if_neg (ofN_ne hj (by decide) c)]; decide
  · simp only [Result.toState_getReg, wI.res, RegFile.get, E.eval, BinOp.eval, h27, h']

theorem wJ_run (s : MachineState) (hpc : s.pc = uwP 22) (j : Nat) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (h5 : s.getReg .x5 = BitVec.ofNat 64 (j + 1)) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = uwP 24 ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 120) then BitVec.ofNat 64 j else s.getMem a := by
  refine ⟨_, uw_steps 22 2 wJ (by decide) s hpc ?_, by simp only [Result.toState_pc, wJ.res, E.eval]; decide, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [Result.obligs, wJ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide
  · rw [← ofN_dec (n := j), ← h5, ← ubA, ← h27]; rfl

theorem wK_run (s : MachineState) (hpc : s.pc = uwP 24) (F : Nat) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hF : F + 144 ≤ 2 ^ 24) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = SG_PC_u_const ∧ t.getReg .x1 = s.getMem (BitVec.ofNat 64 (F + 136)) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : BitVec.ofNat 64 F + 136#64 = BitVec.ofNat 64 (F + 136) := (BitVec.ofNat_add ..).symm
  refine ⟨_, uw_steps 24 2 wK (by decide) s hpc ?_, by simp only [Result.toState_pc, wK.res, E.eval] <;> decide, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, wK.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h2, e, av (n := F + 136) (by omega) (by omega), and_true]
  · simp only [Result.toState_getReg, wK.res, RegFile.get, E.eval, BinOp.eval, h2, e]

/-- Registers of `u_const`. -/
def ucClob : List Reg := [.x5, .x6, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23]

/-- `u_const`. -/
theorem const_run (s : MachineState) (hpc : s.pc = SG_PC_u_const) (U : Up) (pt : Nat) (hU : UpOK U) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (fx : UFix U s) (hp : ub s 136 = BitVec.ofNat 64 pt) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ OC U pt t ∧ RegsPreserved ucClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR := roLo; have hmm := hU.m; have hy := hU.y
  have mv := metaU hy.2 fx.mt
  have a1 : s.getMem (BitVec.ofNat 64 UB + 104#64) = BitVec.ofNat 64 U.m := by rw [ubA]; exact fx.m
  have a2 : s.getMem (BitVec.ofNat 64 UB + 136#64) = BitVec.ofNat 64 pt := by rw [ubA]; exact hp
  have a3 : s.getMem (BitVec.ofNat 64 UB + 96#64) = BitVec.ofNat 64 U.cr := by rw [ubA]; exact fx.cr
  have eA : ∀ k, BitVec.ofNat 64 U.m + BitVec.ofNat 64 k = BitVec.ofNat 64 (U.m + k) := fun k => (BitVec.ofNat_add ..).symm
  have b : ∀ k, k % 8 = 0 → k ≤ 120 → accessValid (BitVec.ofNat 64 (U.m + k)) 8 = true := fun k h h' => av (by omega) (by omega)
  have sK := symRun_sound kA (CodeAt.sub codeAt_SG_u_const 0 12 (by decide)) s (hpc.trans (by decide)) (by
    simp only [Result.obligs, kA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h27, a1, eA, b 72 (by decide) (by decide), b 80 (by decide) (by decide), b 88 (by decide) (by decide),
      b 64 (by decide) (by decide), b 48 (by decide) (by decide), true_and, and_true]
    decide)
  have pK : (kA.res.toState s).pc = SG_PC_u_const + BitVec.ofNat 64 (4 * 12) := by simp only [Result.toState_pc, kA.res, E.eval]; decide
  have rK : RegsPreserved ucClob s (kA.res.toState s) := SymState.regsPreserved rfl s _
  refine ⟨_, Steps.trans (k₁ := 12) (c₁ := 12) sK (Steps.of_ret codeAt_SG_u_const 12 rfl _ pK), ?_, ?_, fun r hr => by rw [MachineState.getReg_setPC]; exact rK r hr,
    fun a => by rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a⟩
  · rw [← rK .x1 (by decide)]; rfl
  · constructor <;> simp only [MachineState.getReg_setPC, Result.toState_getReg, kA.res, RegFile.get, E.eval, BinOp.eval, h27, a1, a2, a3, eA, mv.T, mv.lim, mv.N0, mv.N1, mv.ba, BitVec.add_zero]; rfl

theorem skip_eq {l W : Nat} (hW : htW l = W + 1) (ds : List Nat) : skipOK l ds = decide (ds.count W < 3 ∧ Fold.FoldOK l ds) := by
  unfold skipOK startsOf START_MAX; rw [hW, Nat.add_sub_cancel]; exact decide_eq_decide.mpr (and_congr_left' Nat.lt_succ_iff.symm)

theorem uc_sub (r : Reg) : r ∉ callerClob → r ≠ .x9 → r ≠ .x23 → r ∉ ucClob := by cases r <;> decide

/-- `u_word`: from an answer that decodes to the decision, and back through `u_const` if the word is refused. -/
theorem word_run (hun : UnrankSG) (s : MachineState) (hpc : s.pc = uwP 0) (U : Up) (F pt rk j : Nat) (hU : UpOK U) (fx : UFix U s) (hp : pt = UB + 16 ∨ pt = UB + 32)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hF : MS_TAB_END + 48 ≤ F) (hF2 : F + 144 ≤ U.m) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hrk : rk < N_HTX U.y)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 rk) (h29 : s.getReg .x29 = BitVec.ofNat 64 (rk / 2 ^ 64)) (h136 : ub s 136 = BitVec.ofNat 64 pt) (h120 : ub s 120 = BitVec.ofNat 64 j) (hj : j < 2 ^ 32)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (K_HIT_144 * htCarryT U.y)) (h23 : s.getReg .x23 = BitVec.ofNat 64 (htCarryT U.y)) (hgp : s.getReg .x3 = 0x1000#64) :
    ∃ t k c, k ≤ 13710 ∧ c ≤ 13710 ∧ Steps signImage s k c t ∧ RegsPreserved callerClob s t ∧ MemEqOutside (offR F pt) s t ∧
      if skipOK U.y (unrankWots U.y rk) = true then t.pc = SG_PC_u_hit ∧ WDigs t (unrankWots U.y rk) (htL U.y) ∧ ∀ y, UB ≤ y → y < UB + 64 → t.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y)
      else if j = 0 then t.pc = ufP else t.pc = s.getReg .x1 &&& ~~~1#64 ∧ OC U pt t ∧ ub t 120 = BitVec.ofNat 64 (j - 1) := by
  have hB : UB = 0x4900 := rfl
  have hE := tabE; have hR := roLo; have hy := hU.y; have hmm := hU.m
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨hn1, hn2, hn3, hn4, -⟩ := numU hy.2
  have eF : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  have em : (BitVec.ofNat 64 U.m).toNat = U.m := bv_ofNat_toNat_of_lt (by omega)
  -- save `ra`, call `unrank_wots`
  obtain ⟨a, sa, pa, ra, ma⟩ := wA_run s hpc F h2 h8 (by omega)
  have ma' : MemEqOutside (offR F pt) s a := fun x hx => by
    simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rw [ma, if_neg]; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; omega
  have fa := fx.frame hU hp hF hF2 ma'
  obtain ⟨b, sb, pb, b1, b10, b11, b12, rb, mb⟩ := wB_run a pa ((ra _).trans h27)
  have b2 : b.getReg .x2 = BitVec.ofNat 64 F := ((rb _ (by decide)).trans (ra _)).trans h2
  have mb' : MemEqOutside (offR F pt) s b := fun x hx => (mb x).trans (ma' x hx)
  have fb := fx.frame hU hp hF hF2 mb'
  obtain ⟨c, kc, cc, hkc, hcc, sc, ⟨pc, rc, mc⟩, dc⟩ := hun b pb U.y rk (BitVec.ofNat 64 U.m) hy.2 hrk fb.mt (by omega) (by rw [b2]; omega) (by omega) fb.dp
    (by unfold StackOK; rw [b2]; omega) (((rb _ (by decide)).trans (ra _)).trans hgp) (b10.trans fa.m) (by rw [b11, ra, h28]) (by rw [b12, ra, h29])
  rw [b1, show uwP 5 &&& ~~~1#64 = uwP 5 by decide] at pc
  have mc' : MemEqOutside (offR F pt) b c := fun x hx => mc x (by
    simp only [offR, stk, b2, eF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx ⊢; omega)
  have msc : MemEqOutside (offR F pt) s c := fun x hx => (mc' x hx).trans (mb' x hx)
  have rsc : RegsPreserved callerClob s c := fun r hr => (rc r hr).trans ((rb.mono (c₂ := callerClob) (by decide) r hr).trans (ra r))
  have keep : ∀ n, n < 2 ^ 64 → (n < 0x1260 ∨ 0x1310 ≤ n) → (n < F - 48 ∨ F ≤ n) → c.getMem (BitVec.ofNat 64 n) = a.getMem (BitVec.ofNat 64 n) := fun n h0 h1 h2 => (mc _ (by
    rw [bv_ofNat_toNat_of_lt h0]; simp only [stk, b2, eF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans (mb _)
  have fc := fx.frame hU hp hF hF2 msc
  obtain ⟨hlen, hlt, _⟩ := Bud.unrankWots_ok hy.2 hrk
  -- `fold_ok`
  obtain ⟨d, sd, pd, d1, d10, d31, rd, md⟩ := wC_run c pc U.m ((rsc _ (by decide)).trans h27) fc.m (by omega) (by omega)
  obtain ⟨e, ke, hke, se, e10, pe, re, me⟩ := foldOk_SG d U.y (unrankWots U.y rk) pd ((rd _ (by decide)).trans ((rsc _ (by decide)).trans hgp)) hy.2 (by rw [d10, (metaU hy.2 fc.mt).L]) (fun i hi => (md _).trans (dc i hi))
    (fun i hi => by rw [← List.getElem_eq_getD (h := by omega)]; have := hlt _ (List.getElem_mem (l := unrankWots U.y rk) (n := i) (by omega)); omega)
  rw [d1, show uwP 8 &&& ~~~1#64 = uwP 8 by decide] at pe
  have rse : RegsPreserved callerClob s e := fun r hr => (re.mono (c₂ := callerClob) (by decide) r hr).trans ((rd.mono (c₂ := callerClob) (by decide) r hr).trans (rsc r hr))
  have mce : ∀ x, e.getMem x = c.getMem x := fun x => (me x).trans (md x)
  have fe := fx.frame hU hp hF hF2 (fun x hx => (mce x).trans (msc x hx))
  -- digits `w - 1`
  obtain ⟨f, sf, pf, f5, f6, f7, f28, rf, mf⟩ := wD_run e pe U.m ((re _ (by decide)).trans d31) (by omega) (by omega)
  have mv := metaU hy.2 fe.mt
  obtain ⟨L, hL⟩ : ∃ L, htL U.y = L + 1 := ⟨htL U.y - 1, by omega⟩
  obtain ⟨W, hW⟩ : ∃ W, htW U.y = W + 1 := ⟨htW U.y - 1, by omega⟩
  obtain ⟨g, kg, hkg, sg, pg, g28, rg, mg⟩ := ucnt_loop W (by omega) (unrankWots U.y rk) (by omega) (fun x hx => by have := hlt x hx; omega) L 0 0 f (by omega) le_rfl pf
    (fun i hi => by
      rw [mf, mce]; have := dc i (by omega)
      rwa [show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1260 + 8 * i) from (BitVec.ofNat_add ..).symm] at this)
    f5 (by rw [f6, mv.L, hL]) (by rw [f7, mv.w, hW, ofN_dec]) f28
  rw [List.drop_zero, Nat.zero_add] at g28
  obtain ⟨h, sh, ph, rh, mh⟩ := wH_run g pg _ (lt_of_le_of_lt List.count_le_length (by omega)) (Fold.FoldOK U.y (unrankWots U.y rk)) g28 (by rw [rg _ (by decide), rf _ (by decide), e10])
  have rsh : RegsPreserved callerClob s h := fun r hr => by
    rw [rh.mono (c₂ := callerClob) (by decide) r hr, rg.mono (c₂ := callerClob) (by decide) r hr, rf.mono (c₂ := callerClob) (by decide) r hr, rse r hr]
  have mch : ∀ x, h.getMem x = c.getMem x := fun x => by rw [mh, mg, mf, mce]
  have msh : MemEqOutside (offR F pt) s h := fun x hx => (mch x).trans (msc x hx)
  have S := ((((((sa.trans sb).trans sc).trans sd).trans se).trans sf).trans sg).trans sh
  simp only [skip_eq hW, decide_eq_true_eq]
  by_cases ok : (unrankWots U.y rk).count W < 3 ∧ Fold.FoldOK U.y (unrankWots U.y rk)
  · rw [if_pos ok] at ph
    exact ⟨h, _, _, by omega, by omega, S, rsh, msh, by rw [if_pos ok]; exact ⟨ph, fun i hi => (mch _).trans (dc i hi), fun y y1 y2 => by
      rw [mch, keep y (by omega) (by omega) (by omega), ma, if_neg (ofN_ne (by omega) (by omega) (by omega))]⟩⟩
  rw [if_neg ok] at ph
  simp only [if_neg ok]
  have k1 : ∀ n, n < 2 ^ 64 → (n < 0x1260 ∨ 0x1310 ≤ n) → (n < F - 48 ∨ F ≤ n) → n ≠ F + 136 → h.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n a1 a2 a3 a4 => by
    rw [mch, keep n a1 a2 a3, ma, if_neg (ofN_ne a1 (by omega) a4)]
  -- one refused word more
  obtain ⟨i, si, pi, i5, ri, mi⟩ := wI_run h ph j (by omega) ((rsh _ (by decide)).trans h27) ((k1 _ (by omega) (by omega) (by omega) (by omega)).trans h120)
  have rsi : RegsPreserved callerClob s i := fun r hr => (ri.mono (c₂ := callerClob) (by decide) r hr).trans (rsh r hr)
  by_cases j0 : j = 0
  · rw [if_pos j0] at pi
    exact ⟨i, _, _, by omega, by omega, S.trans si, rsi, fun x hx => (mi x).trans (msh x hx), by rw [if_pos j0]; exact pi⟩
  rw [if_neg j0] at pi
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨l, sl, pl, rl, ml⟩ := wJ_run i pi j' ((rsi _ (by decide)).trans h27) i5
  have rsl : RegsPreserved callerClob s l := fun r hr => (rl.mono (c₂ := callerClob) (by decide) r hr).trans (rsi r hr)
  have msl : MemEqOutside (offR F pt) s l := fun x hx => by
    rw [ml, if_neg, mi, msh x hx]
    simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; omega
  obtain ⟨n, sn, pn, n1, rn, mn⟩ := wK_run l pl F ((rsl _ (by decide)).trans h2) h8 (by omega)
  have n1' : n.getReg .x1 = s.getReg .x1 := by
    rw [n1, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), mi, mch, keep _ (by omega) (by omega) (by omega), ma, if_pos rfl]
  have rsn : RegsPreserved callerClob s n := fun r hr => (rn.mono (c₂ := callerClob) (by decide) r hr).trans (rsl r hr)
  have msn : MemEqOutside (offR F pt) s n := fun x hx => (mn x).trans (msl x hx)
  obtain ⟨t, st, pt', ot, rt, mt⟩ := const_run n pn U pt hU ((rsn _ (by decide)).trans h27) (fx.frame hU hp hF hF2 msn)
    (by rw [ub, mn, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), mi, k1 _ (by omega) (by omega) (by omega) (by omega)]; exact h136)
  refine ⟨t, _, _, ?_, ?_, (((S.trans si).trans sl).trans sn).trans st, fun r hr => ?_, fun x hx => (mt x).trans (msn x hx), ?_⟩
  · omega
  · omega
  · by_cases r9 : r = .x9
    · rw [r9, ot.s1, h9]
    by_cases r23 : r = .x23
    · rw [r23, ot.s7, h23]
    exact (rt r (uc_sub r hr r9 r23)).trans (rsn r hr)
  · rw [if_neg j0]
    exact ⟨by rw [pt', n1'], ot, by rw [ub, mt, mn, ml, if_pos rfl, Nat.add_sub_cancel]⟩

/-! ### All together -/

theorem xWords (ans : BitVec 256) : hWotsX ans =
    (ans.extractLsb' 0 64).toNat + (ans.extractLsb' 64 64).toNat * 2 ^ 64 + ((ans.extractLsb' 128 64).toNat % 2 ^ 16) * 2 ^ 128 := by
  unfold hWotsX
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem decodeU (l tgt : Nat) (ans : BitVec 256) : decodeHWotsTarget l tgt ans =
    if hWotsX ans / N_HTX l < K_HIT_144 * htCarryT l ∧ hWotsX ans / N_HTX l % htCarryT l = tgt then some (unrankWots l (hWotsX ans % N_HTX l)) else none := by
  have hN := nHtx_pos l
  unfold decodeHWotsTarget decodeHWots
  by_cases h : hWotsX ans / N_HTX l < K_HIT_144 * htCarryT l
  · simp only [if_pos ((Nat.div_lt_iff_lt_mul hN).mp h), h, true_and]
  · simp only [if_neg (fun h' => h ((Nat.div_lt_iff_lt_mul hN).mpr h')), h, false_and, if_false]

/-- The message block after the partner's value is written. -/
theorem msg_input (u : MachineState) (U : Up) (pt : Nat) (v w : Node) (hU : UpOK U) (fx : UFix U u) (hp : pt = UB + 16 ∨ pt = UB + 32)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 UB) (h11 : u.getReg .x11 = 64#64) (hw : Val u pt w) (hv : Val u (fixA pt) v) : hashInput u = msgQ U pt v w := by
  have hy := hU.y; have hlf := hU.lf
  have key : ∀ a b : Node, Val u (UB + 16) a → Val u (UB + 32) b → hashInput u = wireHWots U.y U.tree U.lf 0 a b := fun a b ha hb => by
    unfold wireHWots
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ h10 h11 (by decide) (by decide)
    intro j hj
    rw [ubA]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine fx.hd.trans ?_
      rw [if_pos rfl, ha.2.2, hb.2.2, Nat.mod_eq_of_lt (by omega : U.y < 16), Nat.mod_eq_of_lt hlf]
      simp
    exacts [fx.tree, ha.1, ha.2.1, hb.1, hb.2.1, fx.z6, fx.z7]
  rcases hp with rfl | rfl
  · exact key w v hw hv
  · exact key v w hv hw

theorem oneSpec_of (hun : UnrankSG) : OneSpec signImage SG_PC_u_offer SG_PC_u_hit ufP := by
  intro s U F pt e n j v w hpc hU fx oc hp h136 h2 h8 hF hF2 h1 h21 he8 he1 he2 hw hv h26 hn h120 hj hgp
  have hB : UB = 0x4900 := rfl
  have hE := tabE; have hR := roLo; have hy := hU.y; have hmm := hU.m
  have hc1 : cW1 = 13800 := rfl
  have hlast : MS_TAB_END ≤ 2 ^ 24 := by decide
  obtain ⟨-, -, -, -, hT0, hT, hlim, hN, -⟩ := numU hy.2
  obtain ⟨u, su, pu, u26, ru, mu⟩ := oA_run s (hpc.trans (by decide)) pt e oc.a6 h21 (by omega) (by omega)
  have mu' : MemEqOutside (offR F pt) s u := fun x hx => by
    simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rw [mu, if_neg, if_neg] <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; omega)
  have ku : ∀ x, x < 2 ^ 64 → x ≠ pt → x ≠ pt + 8 → u.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x h0 h1 h2 => by
    rw [mu, if_neg (ofN_ne h0 (by omega) h2), if_neg (ofN_ne h0 (by omega) h1)]
  have hfa : fixA pt = UB + 16 ∧ pt = UB + 32 ∨ fixA pt = UB + 32 ∧ pt = UB + 16 := by
    rcases hp with rfl | rfl
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  have wu : Val u pt w := ⟨by rw [mu, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl, hw.1], by rw [mu, if_pos rfl, hw.2.1], hw.2.2⟩
  have vu : Val u (fixA pt) v := ⟨(ku _ (by omega) (by omega) (by omega)).trans hv.1, (ku _ (by omega) (by omega) (by omega)).trans hv.2.1, hv.2.2⟩
  have u12 := (ru .x12 (by decide)).trans oc.a2
  have u10 := (ru .x10 (by decide)).trans oc.a0
  have u11 := (ru .x11 (by decide)).trans oc.a1
  have hq := msg_input u U pt v w hU (fx.frame hU hp hF hF2 mu') hp u10 u11 wu vu
  have hbl : (msgQ U pt v w).blocks = 1 := by unfold msgQ; split <;> exact mkQuery_blocks _ _ _
  have hf : fetch signImage u = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_u_offer 5 0x00000073#32 rfl u pu, decode_ecall]
  have hva : hashArgumentsValid u = true := hashArgumentsValid_of u _ _ 1 u10 u11 u12 le_rfl (by decide) (by decide) (by decide) (by decide)
  refine Amt.hashS su hf ((ru .x5 (by decide)).trans oc.t0) hva hq hbl fun a => ?_
  -- the answer
  have hwo := writeHash_getMem_words u a
  rw [u12] at hwo
  have mz : ∀ x, x < 2 ^ 64 → (x < UB + 64 ∨ UB + 96 ≤ x) → (writeHash u a).getMem (BitVec.ofNat 64 x) = u.getMem (BitVec.ofNat 64 x) := fun x h0 h1 => by
    apply writeHash_getMem_ne <;> rw [u12] <;> (try rw [← BitVec.ofNat_add]) <;> exact ofN_ne h0 (by omega) (by omega)
  have mz' : MemEqOutside (offR F pt) u (writeHash u a) := fun x hx => by
    simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    have := mz x.toNat x.isLt (by omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have pz : (writeHash u a).pc = uoP 6 := by rw [writeHash_pc, pu]; decide
  have rz := writeHash_getReg u a
  generalize writeHash u a = z at *
  have rsz : RegsPreserved [.x26, .x28, .x29] s z := fun r hr => (rz r).trans (ru r hr)
  obtain ⟨d, kd, cd, hkd, hcd, sd, pd, hQ, d30, d28, d29, rd, md⟩ := div_run z pz U.y (UB + 64) _ _ _ ((rz _).trans u12) (by omega) hwo.1 hwo.2.1 hwo.2.2.1
    ((rsz _ (by decide)).trans oc.a3) ((rsz _ (by decide)).trans oc.a4) ((rsz _ (by decide)).trans oc.a5)
  rw [← xWords] at hQ d30 d28 d29
  have rsd : RegsPreserved [.x6, .x7, .x26, .x28, .x29, .x30, .x31] s d := fun r hr => by
    rw [rd.mono (c₂ := [.x6, .x7, .x26, .x28, .x29, .x30, .x31]) (by decide) r hr, rsz.mono (c₂ := [.x6, .x7, .x26, .x28, .x29, .x30, .x31]) (by decide) r hr]
  obtain ⟨t, kt, ct, hkt, hct, st, pt', rt, mt⟩ := test_run d pd _ _ _ _ hQ hlim ⟨hT0, hT⟩ hU.cr d30 ((rsd _ (by decide)).trans oc.s1) ((rsd _ (by decide)).trans oc.s7) ((rsd _ (by decide)).trans oc.a7)
  have rst : RegsPreserved [.x6, .x7, .x26, .x28, .x29, .x30, .x31] s t := fun r hr => (rt.mono (c₂ := [.x6, .x7, .x26, .x28, .x29, .x30, .x31]) (by decide) r hr).trans (rsd r hr)
  have mst : MemEqOutside (offR F pt) s t := fun x hx => by rw [mt, md, mz' x hx, mu' x hx]
  have t26 : t.getReg .x26 = BitVec.ofNat 64 n := by rw [rt _ (by decide), rd _ (by decide), rz, u26, h26, ofN_dec]
  have kt' : ∀ x, x < 2 ^ 64 → (x < UB ∨ UB + 96 ≤ x) → t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x h0 h1 => by
    rw [mt, md, mz x h0 (by omega), ku x h0 (by omega) (by omega)]
  have t120 := (kt' (UB + 120) (by omega) (by omega)).trans h120
  have S := sd.trans st
  rw [decodeU]
  by_cases hit : hWotsX a / N_HTX U.y < K_HIT_144 * htCarryT U.y ∧ hWotsX a / N_HTX U.y % htCarryT U.y = U.cr
  · rw [if_pos hit] at pt'
    obtain ⟨x, kx, cx, hkx, hcx, sx, rx, mx, Hx⟩ := word_run hun t pt' U F pt (hWotsX a % N_HTX U.y) j hU (fx.frame hU hp hF hF2 mst) hp ((rst _ (by decide)).trans h2) h8 hF hF2
      ((rst _ (by decide)).trans oc.s11) (Nat.mod_lt _ hN) (by rw [rt _ (by decide), d28]; apply BitVec.eq_of_toNat_eq; simp) (by rw [rt _ (by decide), d29])
      ((kt' (UB + 136) (by omega) (by omega)).trans h136) t120 hj ((rst _ (by decide)).trans oc.s1) ((rst _ (by decide)).trans oc.s7) ((rst _ (by decide)).trans hgp)
    refine ⟨x, _, _, 48 + cW1, S.trans sx, by omega, by omega, le_rfl, rfl, fun r hr => ?_, fun y hy => (mx y hy).trans (mst y hy), ?_⟩
    · rw [rx.mono (c₂ := offClob) (by decide) r hr, rst.mono (c₂ := offClob) (by decide) r hr]
    have x26 : x.getReg .x26 = BitVec.ofNat 64 n := (rx _ (by decide)).trans t26
    simp only [if_pos hit]
    split at Hx
    · next ok =>
      rw [if_pos ok]
      have kx : ∀ y, pt ≤ y → y < pt + 16 → x.getMem (BitVec.ofNat 64 y) = u.getMem (BitVec.ofNat 64 y) := fun y y1 y2 => by
        rw [Hx.2.2 y (by omega) (by omega), mt, md, mz y (by omega) (by omega)]
      exact ⟨Hx.1, Hx.2.1, x26, (kx _ (by omega) (by omega)).trans wu.1, (kx _ (by omega) (by omega)).trans wu.2.1, wu.2.2⟩
    · next ok =>
      rw [if_neg ok]
      split at Hx
      · next j0 => rw [if_pos j0]; exact Hx
      · next j0 => rw [if_neg j0]; exact ⟨by rw [Hx.1, rst _ (by decide), h1], Hx.2.1, x26, Hx.2.2⟩
  · rw [if_neg hit] at pt'
    have sr := Steps.of_ret codeAt_SG_u_offer 32 rfl t pt'
    have ro : ∀ r, r ∉ [Reg.x6, .x7, .x26, .x28, .x29, .x30, .x31] → (t.setPC (t.getReg .x1 &&& ~~~1#64)).getReg r = s.getReg r := fun r hr => by rw [MachineState.getReg_setPC, rst r hr]
    refine ⟨_, _, _, 48, S.trans sr, by omega, by omega, by omega, rfl, fun r hr => ?_, fun y hy => by rw [MachineState.getMem_setPC]; exact mst y hy, ?_⟩
    · rw [MachineState.getReg_setPC, rst.mono (c₂ := offClob) (by decide) r hr]
    simp only [if_neg hit]
    refine ⟨le_rfl, ?_, ?_, by rw [MachineState.getReg_setPC, t26], by unfold ub; rw [MachineState.getMem_setPC]; exact t120⟩
    · change t.getReg .x1 &&& ~~~1#64 = _; rw [rst _ (by decide), h1]
    · exact ⟨(ro _ (by decide)).trans oc.t0, (ro _ (by decide)).trans oc.a0, (ro _ (by decide)).trans oc.a1, (ro _ (by decide)).trans oc.a2, (ro _ (by decide)).trans oc.a3,
        (ro _ (by decide)).trans oc.a4, (ro _ (by decide)).trans oc.a5, (ro _ (by decide)).trans oc.a6, (ro _ (by decide)).trans oc.a7, (ro _ (by decide)).trans oc.s1,
        (ro _ (by decide)).trans oc.s7, (ro _ (by decide)).trans oc.s11⟩

/-- **One offer** in the sign program. -/
theorem oneSpec_SG : OneSpec signImage SG_PC_u_offer SG_PC_u_hit ufP :=
  oneSpec_of fun s hpc l rk m hl hrk hm hm8 hlo hhi hdp hsp hgp a0 a1 a2 => by
    obtain ⟨t, k, cyc, hk, hc, st, r, w⟩ := unrankWots_spec wotsAt_SG s hpc l rk m hl hrk hm hm8 hlo hhi hdp hsp hgp a0 a1 a2
    exact ⟨t, k, cyc, by omega, by omega, st, r, w⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
