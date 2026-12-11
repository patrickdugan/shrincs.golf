import ShrincsGolfCandidate.Match.CodeWDigBud
import ShrincsGolfCandidate.Match.Machine.DigCw

/-! # `check_hmsg` with weighted middle words and the numbers of 2,760 (`CodeWDigA.lean`), from `DigCheck` -/

namespace ShrincsGolfCandidate.CodeW.Dig.M

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)

set_option maxRecDepth 8000

/-! ### The words of the two routines: same places and lengths as at 2,762 -/

def CODE_check_hmsg : List (BitVec 32) := [
  0x00000513#32, 0x0481b703#32, 0x00e75713#32, 0xc7023383#32, 0x08777c63#32, 0x0501b783#32, 0x0027d793#32, 0xc7823383#32, 0x0877f463#32, 0x0581b803#32,
  0x00185813#32, 0xca823383#32, 0x06787c63#32, 0xc8023383#32, 0x02775e33#32, 0xc9023383#32, 0x027e0e33#32, 0xc8823383#32, 0x02785eb3#32, 0x01de0e33#32,
  0xc9823383#32, 0x047e7a63#32, 0xca023383#32, 0x027e75b3#32, 0x0401bf03#32, 0x009f5693#32, 0x1ff6f693#32, 0x02700393#32, 0x02775e33#32, 0x08700393#32,
  0x027e7e33#32, 0x004e1e13#32, 0x019f5e93#32, 0x00fefe93#32, 0x01de0e33#32, 0x61800e93#32, 0x00500393#32, 0x01de6663#32, 0x138e0e13#32, 0x00600393#32,
  0x027e5633#32, 0x00100513#32, 0x00008067#32]
def CODE_decode_hmsg_fields : List (BitVec 32) := [
  0x0401b703#32, 0x0481b783#32, 0x00e7d513#32, 0x02700393#32, 0x02757e33#32, 0x007e1e13#32, 0x01275e93#32, 0x07fefe93#32, 0x01de0e33#32, 0x2c018e93#32,
  0x00500393#32, 0x01de6663#32, 0x3c0e0e13#32, 0x00600393#32, 0x027e5833#32, 0x1ff77e13#32, 0x0fc1b423#32, 0x0f01b823#32, 0x0ed1bc23#32, 0x10c1b023#32,
  0x00981e93#32, 0x01de6e33#32, 0x01369e93#32, 0x01de6e33#32, 0x01c61e93#32, 0x01de6e33#32, 0x0fc1b023#32, 0x13863e13#32, 0x41c383b3#32, 0x1071bc23#32,
  0x01d75e13#32, 0xfff00e93#32, 0x007e9eb3#32, 0xfffece93#32, 0x01de7e33#32, 0x11c1b823#32, 0x02375313#32, 0x03279e93#32, 0x015ede93#32, 0x01d36333#32,
  0x0501b703#32, 0x00377e93#32, 0x02be9e93#32, 0x01d36333#32, 0x0581b783#32, 0x0017fe93#32, 0x02de9e93#32, 0x01d36333#32, 0x40018813#32, 0x07080893#32,
  0x01080f13#32, 0x00400393#32, 0x00f00f93#32, 0x01f37eb3#32, 0x00735333#32, 0x01d83023#32, 0x09c83023#32, 0x007e1e33#32, 0x01de6e33#32, 0x1ffe7e13#32,
  0x00880813#32, 0x01e81663#32, 0xfff38393#32, 0x001fdf93#32, 0xfd186ae3#32, 0x00683023#32, 0x09c83023#32, 0x49118393#32, 0x02755333#32, 0x0ff00393#32,
  0x00ffeeb7#32, 0x02737e33#32, 0x02735333#32, 0x01de0e33#32, 0x4f0e4e03#32, 0x09c83823#32, 0x02737e33#32, 0x02735333#32, 0x01de0e33#32, 0x5f0e4e03#32,
  0x09c83c23#32, 0x02737e33#32, 0x01de0e33#32, 0x6f0e4e03#32, 0x11c83023#32, 0x0a080813#32, 0x00275313#32, 0x03080f13#32, 0x06080f93#32, 0x02737e33#32,
  0x02735333#32, 0x004e0e33#32, 0x970e4e03#32, 0x01c83023#32, 0x00880813#32, 0xffe864e3#32, 0x0017d313#32, 0x030f0f13#32, 0xfdf86ee3#32, 0x00008067#32]

/-! ### The decoder with literals -/

abbrev HMSG_BASE : Nat := 39 * 135 * 255 * 255 * 255
abbrev HMSG_MID : Nat := 255 ^ 6
abbrev HMSG_Q1 : Nat := 2 ^ 50 / HMSG_BASE
abbrev HMSG_Q2 : Nat := 2 ^ 62 / HMSG_MID
abbrev HMSG_Q3 : Nat := 2 ^ 63 / HMSG_MID
abbrev HMSG_T : Nat := 108200
abbrev HMSG_K : Nat := HMSG_Q1 * HMSG_Q3 / HMSG_T
def dgRaw (a : BitVec 256) : Nat := raw p60 a
def dgF1 (a : BitVec 256) : Nat := f1 p60 a
def dgF2 (a : BitVec 256) : Nat := f2 p60 a
def dgF3 (a : BitVec 256) : Nat := f3 p60 a
def dgGate (a : BitVec 256) : Nat := dgF1 a / HMSG_BASE * HMSG_Q3 + dgF3 a / HMSG_MID
def dgOK (a : BitVec 256) : Prop := dgF1 a < HMSG_Q1 * HMSG_BASE ∧ dgF2 a < HMSG_Q2 * HMSG_MID ∧ dgF3 a < HMSG_Q3 * HMSG_MID ∧ dgGate a < HMSG_K * HMSG_T
def dgV1 (a : BitVec 256) : Nat := dgRaw a / 2 ^ 18 % 2 ^ 7 + 2 ^ 7 * (dgF1 a % 39)
def dgV3 (a : BitVec 256) : Nat := dgRaw a / 2 ^ 25 % 2 ^ 4 + 2 ^ 4 * (dgF1 a / 39 % 135)
theorem nums : p60.BASE = HMSG_BASE ∧ p60.Q1 = HMSG_Q1 ∧ p60.Q2 = HMSG_Q2 ∧ p60.Q3 = HMSG_Q3 ∧ p60.K = HMSG_K ∧ p60.T = HMSG_T := by decide +kernel
theorem gate_eq (a : BitVec 256) : gate p60 a = dgGate a := by rw [gate, nums.1, nums.2.2.2.1]; rfl
theorem ok_iff (a : BitVec 256) : ok p60 a ↔ dgOK a := by
  rw [ok, gate_eq, nums.1, nums.2.1, nums.2.2.1, nums.2.2.2.1, nums.2.2.2.2.1, nums.2.2.2.2.2]; exact Iff.rfl
theorem v1_eq (a : BitVec 256) : v1 p60 a = dgV1 a := rfl
theorem v3_eq (a : BitVec 256) : v3 p60 a = dgV3 a := rfl
theorem dgV1_lt (a : BitVec 256) : dgV1 a < 4992 := by unfold dgV1; omega
theorem dgV3_lt (a : BitVec 256) : dgV3 a < 2160 := by unfold dgV3; omega

/-- What `check_hmsg` reads from the data section. -/
def ConstAt (s : MachineState) : Prop := s.getMem 0xfffc70#64 = BitVec.ofNat 64 (HMSG_Q1 * HMSG_BASE) ∧ s.getMem 0xfffc78#64 = BitVec.ofNat 64 (HMSG_Q2 * HMSG_MID) ∧
    s.getMem 0xfffc80#64 = BitVec.ofNat 64 HMSG_BASE ∧ s.getMem 0xfffc88#64 = BitVec.ofNat 64 HMSG_MID ∧ s.getMem 0xfffc90#64 = BitVec.ofNat 64 HMSG_Q3 ∧
    s.getMem 0xfffc98#64 = BitVec.ofNat 64 (HMSG_K * HMSG_T) ∧ s.getMem 0xfffca0#64 = BitVec.ofNat 64 HMSG_T ∧ s.getMem 0xfffca8#64 = BitVec.ofNat 64 (HMSG_Q3 * HMSG_MID)

/-! ### The digest as four words -/

/-- Word `i` of a hash answer. -/
def dw (a : BitVec 256) (i : Nat) : Nat := (a.extractLsb' (64 * i) 64).toNat

theorem dw_lt (a : BitVec 256) (i : Nat) : dw a i < 2 ^ 64 := (a.extractLsb' (64 * i) 64).isLt

theorem hout_dw {s : MachineState} {a : BitVec 256} (h : HoutAt s a) (i : Nat) (hi : i < 4) : s.getMem (BitVec.ofNat 64 (0x1040 + 8 * i)) = BitVec.ofNat 64 (dw a i) := by
  rw [dw, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← h i hi, ← bv_ofNat_add]

theorem dg_fields (a : BitVec 256) : dgF1 a = dw a 1 / 2 ^ 14 ∧ dgF2 a = dw a 2 / 2 ^ 2 ∧ dgF3 a = dw a 3 / 2 ^ 1 ∧
    dgRaw a = dw a 0 + dw a 1 % 2 ^ 14 * 2 ^ 64 + dw a 2 % 2 ^ 2 * 2 ^ 78 + dw a 3 % 2 ^ 1 * 2 ^ 80 := by
  have := a.isLt
  simp only [dgF1, dgF2, dgF3, dgRaw, raw, f1, f2, f3, Par.W1, Par.W2, Par.W3, p60, dw, Nat.reduceSub, Nat.reduceAdd, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  generalize a.toNat = x at *
  have k14 : ∀ y, y % 18446744073709551616 % 16384 = y % 16384 := fun y => by omega
  have k2 : ∀ y, y % 18446744073709551616 % 4 = y % 4 := fun y => by omega
  have k1 : ∀ y, y % 18446744073709551616 % 2 = y % 2 := fun y => by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reducePow, Nat.div_one, k14, k2, k1] <;> omega

/-! ### Arithmetic on register values -/

theorem shr_nat {n : Nat} (k : Nat) (h : n < 2 ^ 64) : BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := bv_shr_ofNat_eq n k h
theorem shl_nat {n : Nat} (k : Nat) (hk : k < 64) (h : n * 2 ^ k < 2 ^ 64) : BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := bv_shl_ofNat_eq n k hk h
theorem and_nat {n : Nat} (k : Nat) (hk : k < 64) (h : n < 2 ^ 64) : BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (n % 2 ^ k) := by
  rw [bv_and_mask_eq _ k hk, bv_ofNat_toNat_of_lt h]

/-- A block that only reads memory. -/
theorem read_block {image : Image} {p : Word} {code sub : List (BitVec 32)} {res : Result} {fuel : Nat} (hc : CodeAt image p code) (idx len : Nat) (hs : (code.drop idx).take len = sub)
    (hlen : idx + len ≤ code.length) (hrun : symRun {} sub 0x1000#64 fuel = some res) (hind : allPcIndep sub = true) (hmem : res.st.mem = [])
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) (hobl : res.obligs s) :
    ∃ t, Steps image s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧ t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧ ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen) s hpc hobl, fun r => SymState.toState_getReg .., rfl,
    fun _ h => SymState.regsPreserved h s _, SymState.memEq_of_nil hmem s _⟩

private def ckA : List (BitVec 32) := CODE_check_hmsg.take 5
private def ckB : List (BitVec 32) := (CODE_check_hmsg.drop 5).take 4
private def ckC : List (BitVec 32) := (CODE_check_hmsg.drop 9).take 4
private def ckD : List (BitVec 32) := (CODE_check_hmsg.drop 13).take 9
private def ckE : List (BitVec 32) := (CODE_check_hmsg.drop 22).take 16
private def ckF : List (BitVec 32) := (CODE_check_hmsg.drop 38).take 2
private def ckG : List (BitVec 32) := (CODE_check_hmsg.drop 40).take 2
shrincs_block ckSymA := symRun {} ckA 0x1000#64 30
shrincs_block ckSymB := symRun {} ckB 0x1000#64 30
shrincs_block ckSymC := symRun {} ckC 0x1000#64 30
shrincs_block ckSymD := symRun {} ckD 0x1000#64 30
shrincs_block ckSymE := symRun {} ckE 0x1000#64 30
shrincs_block ckSymF := symRun {} ckF 0x1000#64 30
shrincs_block ckSymG := symRun {} ckG 0x1000#64 30
private theorem ckIndA : allPcIndep ckA = true := rfl
private theorem ckIndB : allPcIndep ckB = true := rfl
private theorem ckIndC : allPcIndep ckC = true := rfl
private theorem ckIndD : allPcIndep ckD = true := rfl
private theorem ckIndE : allPcIndep ckE = true := rfl
private theorem ckIndF : allPcIndep ckF = true := rfl
private theorem ckIndG : allPcIndep ckG = true := rfl

/-- Rejection. -/
theorem ck_fail {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg) (s t : MachineState) (hpc : t.pc = p + BitVec.ofNat 64 (4 * 42)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) (h10 : t.getReg .x10 = 0#64) : ∃ u, Steps image t 1 1 u ∧ Ret s u leafClob [] ∧ u.getReg .x10 = 0#64 := by
  refine ⟨_, Steps.of_ret hc 42 rfl t hpc, ⟨?_, fun r h => MachineState.getReg_setPC.trans (hr r h), fun m _ => hm m⟩, ?_⟩
  · change t.getReg .x1 &&& ~~~1#64 = _
    rw [hr _ (by decide)]
  · exact MachineState.getReg_setPC.trans h10

/-- Acceptance: entered at the last check, which holds. -/
theorem ck_good {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg) (s t : MachineState) (hpc : t.pc = p + BitVec.ofNat 64 (4 * 22)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) (a : BitVec 256) (G : Nat) (hG : G < 2 ^ 64) (hro : ConstAt s) (hout : HoutAt s a) (hgp : t.getReg .x3 = 0x1000#64) (htp : t.getReg .x4 = 0x1000000#64)
    (h14 : t.getReg .x14 = BitVec.ofNat 64 (dgF1 a)) (h28 : t.getReg .x28 = BitVec.ofNat 64 G) :
    ∃ u k cyc, k ≤ 22 ∧ cyc ≤ 34 ∧ Steps image t k cyc u ∧ Ret s u leafClob [] ∧ u.getReg .x10 = 1#64 ∧ u.getReg .x11 = BitVec.ofNat 64 (G % HMSG_T) ∧
      u.getReg .x12 = BitVec.ofNat 64 (pick 312 (dgV3 a)) ∧ u.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := id hro
  obtain ⟨f1, f2, f3, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := (hm _).trans (hout_dw hout 0 (by decide))
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 22 16 rfl (by decide) ckSymE ckIndE rfl t hpc (by
    simp only [Result.obligs, ckSymE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, htp]; decide)
  replace r1 : RegsPreserved leafClob t t1 := r1 _ rfl
  have e11 : t1.getReg .x11 = BitVec.ofNat 64 (G % HMSG_T) := by
    rw [v1]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, htp, h28, BitVec.reduceAdd]
    rw [hm, c6, rv64_remu_ofNat _ _ hG (by decide) (by decide)]
  have e13 : t1.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
    rw [v1]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, hgp, BitVec.reduceAdd]
    rw [w0, show (9#64 : Word).toNat % 64 = 9 from rfl, shr_nat 9 l0]
    refine (and_nat 9 (by decide) (by omega)).trans (congrArg _ ?_)
    omega
  have hV : dgV3 a = dgF1 a / 39 % 135 * 2 ^ 4 + dw a 0 / 2 ^ 25 % 2 ^ 4 := by unfold dgV3; omega
  have hV3 := dgV3_lt a
  have e28 : rv64_remu (rv64_divu (t.getReg .x14) 39#64) 135#64 <<< 4 + (t.getMem (t.getReg .x3 + 64#64) >>> 25 &&& 15#64) = BitVec.ofNat 64 (dgV3 a) := by
    rw [h14, hgp, show (0x1000#64 : Word) + 64#64 = 0x1040#64 from rfl, w0, shr_nat 25 l0, rv64_divu_ofNat _ 39 (by omega) (by decide) (by decide), rv64_remu_ofNat _ 135 (by omega) (by decide) (by decide), shl_nat 4 (by decide) (by omega)]
    rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, and_nat 4 (by decide) (by omega), bv_ofNat_add, hV]
  have f28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV3 a) := (v1 _).trans e28
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV3 a < 1560 then 40 else 38) := by
    have e : (rv64_remu (rv64_divu (t.getReg .x14) 39#64) 135#64 <<< 4 + (t.getMem (t.getReg .x3 + 64#64) >>> 25 &&& 15#64)).ult 1560#64 = decide (dgV3 a < 1560) := by
      rw [e28]; exact bv_ult_nat (by omega) (by decide)
    rw [p1]
    simp only [ckSymE.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.reduceToNat, Nat.reduceMod, e, decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  have hm1 : ∀ m, t1.getMem m = s.getMem m := fun m => (m1 m).trans (hm m)
  have r01 : RegsPreserved leafClob s t1 := hr.trans r1 (fun _ h => h) (fun _ h => h)
  -- deep or shallow leaf
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, B, e7, e28', hB0, hB, hval⟩ : ∃ t2 n2, n2 ≤ 2 ∧ Steps image t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 40) ∧ RegsPreserved [.x7, .x28] t1 t2 ∧
      (∀ m, t2.getMem m = t1.getMem m) ∧ ∃ B, t2.getReg .x7 = BitVec.ofNat 64 B ∧
        t2.getReg .x28 = BitVec.ofNat 64 (dgV3 a + if dgV3 a < 1560 then 0 else 312) ∧ 0 < B ∧ B < 7 ∧ pick 312 (dgV3 a) = (dgV3 a + if dgV3 a < 1560 then 0 else 312) / B := by
    have hpk : pick 312 (dgV3 a) = if dgV3 a < 1560 then dgV3 a / 5 else 312 + (dgV3 a - 1560) / 6 := rfl
    rw [hpk]
    by_cases h : dgV3 a < 1560
    · rw [if_pos h] at p1'
      simp only [if_pos h, Nat.add_zero]
      exact ⟨t1, 0, by omega, Steps.refl _, p1', fun _ _ => rfl, fun _ => rfl, 5, v1 _, f28, by decide, by decide, rfl⟩
    · rw [if_neg h] at p1'
      simp only [if_neg h]
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := plain_block hc 38 2 rfl (by decide) ckSymF ckIndF rfl rfl t1 p1'
      refine ⟨t2, 2, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [ckSymF.res, E.eval])), r2 _ rfl, m2, 6, v2 _, ?_, by decide, by decide, by omega⟩
      rw [v2]; simp only [ckSymF.res, RegFile.get, E.eval, BinOp.eval, f28, bv_ofNat_add]
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 40 2 rfl (by decide) ckSymG ckIndG rfl rfl t2 p2
  replace r3 : RegsPreserved [.x10, .x12] t2 t3 := r3 _ rfl
  replace p3 : t3.pc = p + BitVec.ofNat 64 (4 * 42) := p3.trans (bv_reloc_off p _ _ _ (by simp [ckSymG.res, E.eval]))
  have r03 : RegsPreserved leafClob s t3 := (r01.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  refine ⟨_, _, _, ?_, ?_, ((s1.trans s2).trans s3).trans (Steps.of_ret hc 42 rfl t3 p3), ⟨?_, fun r h => MachineState.getReg_setPC.trans (r03 r h), fun m _ => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [ckSymE.res, ckSymG.res]; omega
  · simp only [ckSymE.res, ckSymG.res]; omega
  · change t3.getReg .x1 &&& ~~~1#64 = _
    rw [r03 _ (by decide)]
  · exact (m3 m).trans ((m2 m).trans (hm1 m))
  · exact MachineState.getReg_setPC.trans (v3 _)
  · rw [MachineState.getReg_setPC, r3 _ (by decide), r2 _ (by decide), e11]
  · rw [MachineState.getReg_setPC, v3, hval]; simp only [ckSymG.res, RegFile.get, E.eval, BinOp.eval]
    rw [e7, e28', rv64_divu_ofNat _ _ (by split_ifs <;> omega) hB0 (by omega)]
  · rw [MachineState.getReg_setPC, r3 _ (by decide), r2 _ (by decide), e13]

theorem checkHmsg_run {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg) (s : MachineState) (hpc : s.pc = p)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (a : BitVec 256) (hro : ConstAt s) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 73 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
      match dec ok60 a with
      | none => t.getReg .x10 = 0#64
      | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := id hro
  obtain ⟨f1, f2, f3, -⟩ := dg_fields a
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  have hbad : ∀ t k cyc, k ≤ 26 → cyc ≤ 35 → Steps image s k cyc t → t.pc = p + BitVec.ofNat 64 (4 * 42) → RegsPreserved leafClob s t → (∀ m, t.getMem m = s.getMem m) → t.getReg .x10 = 0#64 → ¬ dgOK a →
      ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 73 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
        match dec ok60 a with
        | none => t.getReg .x10 = 0#64
        | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
    intro t k cyc hk hcyc st pt rt mt h10 hno
    obtain ⟨u, su, ru, vu⟩ := ck_fail hc s t pt rt mt h10
    refine ⟨u, _, _, by omega, by omega, st.trans su, ru, ?_⟩
    rw [dec, if_neg fun h => hno ((ok_iff a).1 h)]; exact vu
  -- first field
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 0 5 rfl (by decide) ckSymA ckIndA rfl s (hpc.trans (BitVec.add_zero p).symm) (by
    simp only [Result.obligs, ckSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, htp]; decide)
  replace r1 : RegsPreserved leafClob s t1 := r1 _ rfl
  have e10 : t1.getReg .x10 = 0#64 := v1 _
  have e14 : t1.getReg .x14 = BitVec.ofNat 64 (dgF1 a) := by
    rw [v1, f1, ← shr_nat 14 l1, ← hout_dw hout 1 (by decide)]; simp only [ckSymA.res, RegFile.get, E.eval, BinOp.eval, hgp, BitVec.reduceAdd]; rfl
  have g3 : t1.getReg .x3 = 0x1000#64 := (r1 .x3 (by decide)).trans hgp
  have g4 : t1.getReg .x4 = 0x1000000#64 := (r1 .x4 (by decide)).trans htp
  have g7 : t1.getReg .x7 = BitVec.ofNat 64 (HMSG_Q1 * HMSG_BASE) := by
    rw [v1]; simp only [ckSymA.res, RegFile.get, E.eval, BinOp.eval, htp, BitVec.reduceAdd]; exact c0
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgF1 a < HMSG_Q1 * HMSG_BASE then 5 else 42) := by
    have e : (t1.getReg .x14).ult (t1.getReg .x7) = decide (dgF1 a < HMSG_Q1 * HMSG_BASE) := by rw [e14, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (!(t1.getReg .x14).ult (t1.getReg .x7)) = true then 0x10a8#64 else 0x1014#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    by_cases h : dgF1 a < HMSG_Q1 * HMSG_BASE
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  by_cases h1 : dgF1 a < HMSG_Q1 * HMSG_BASE
  swap
  · rw [if_neg h1] at p1'
    exact hbad t1 _ _ (by decide) (by decide) s1 p1' r1 m1 e10 fun h => h1 h.1
  rw [if_pos h1] at p1'
  -- second field
  obtain ⟨t2, s2, v2, p2, r2, m2⟩ := read_block hc 5 4 rfl (by decide) ckSymB ckIndB rfl t1 p1' (by
    simp only [Result.obligs, ckSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g3, g4]; decide)
  replace r2 : RegsPreserved [.x7, .x15] t1 t2 := r2 _ rfl
  have e15 : t2.getReg .x15 = BitVec.ofNat 64 (dgF2 a) := by
    rw [v2, f2, ← shr_nat 2 l2, ← hout_dw hout 2 (by decide), ← m1]; simp only [ckSymB.res, RegFile.get, E.eval, BinOp.eval, g3, BitVec.reduceAdd]; rfl
  have g7 : t2.getReg .x7 = BitVec.ofNat 64 (HMSG_Q2 * HMSG_MID) := by
    rw [v2, ← c1, ← m1]; simp only [ckSymB.res, RegFile.get, E.eval, BinOp.eval, g4, BitVec.reduceAdd]
  have p2' : t2.pc = p + BitVec.ofNat 64 (4 * if dgF2 a < HMSG_Q2 * HMSG_MID then 9 else 42) := by
    have e : (t2.getReg .x15).ult (t2.getReg .x7) = decide (dgF2 a < HMSG_Q2 * HMSG_MID) := by rw [e15, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t2.pc = (if (!(t2.getReg .x15).ult (t2.getReg .x7)) = true then 0x1094#64 else 0x1010#64) + (p + BitVec.ofNat 64 (4 * 5) - 0x1000#64) := by rw [p2, v2, v2]; rfl
    rw [e', e]
    by_cases h : dgF2 a < HMSG_Q2 * HMSG_MID
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r02 : RegsPreserved leafClob s t2 := r1.trans r2 (fun _ h => h) (by decide)
  have m02 : ∀ m, t2.getMem m = s.getMem m := fun m => (m2 m).trans (m1 m)
  replace e10 : t2.getReg .x10 = 0#64 := (r2 .x10 (by decide)).trans e10
  by_cases h2 : dgF2 a < HMSG_Q2 * HMSG_MID
  swap
  · rw [if_neg h2] at p2'
    exact hbad t2 _ _ (by decide) (by decide) (s1.trans s2) p2' r02 m02 e10 fun h => h2 h.2.1
  rw [if_pos h2] at p2'
  -- third field
  replace g3 := (r2 .x3 (by decide)).trans g3
  replace g4 := (r2 .x4 (by decide)).trans g4
  replace e14 := (r2 .x14 (by decide)).trans e14
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := read_block hc 9 4 rfl (by decide) ckSymC ckIndC rfl t2 p2' (by
    simp only [Result.obligs, ckSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g3, g4]; decide)
  replace r3 : RegsPreserved [.x7, .x16] t2 t3 := r3 _ rfl
  have e16 : t3.getReg .x16 = BitVec.ofNat 64 (dgF3 a) := by
    rw [v3, f3, ← shr_nat 1 l3, ← hout_dw hout 3 (by decide), ← m02]; simp only [ckSymC.res, RegFile.get, E.eval, BinOp.eval, g3, BitVec.reduceAdd]; rfl
  have g7 : t3.getReg .x7 = BitVec.ofNat 64 (HMSG_Q3 * HMSG_MID) := by
    rw [v3, ← c7, ← m02]; simp only [ckSymC.res, RegFile.get, E.eval, BinOp.eval, g4, BitVec.reduceAdd]
  have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if dgF3 a < HMSG_Q3 * HMSG_MID then 13 else 42) := by
    have e : (t3.getReg .x16).ult (t3.getReg .x7) = decide (dgF3 a < HMSG_Q3 * HMSG_MID) := by rw [e16, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t3.pc = (if (!(t3.getReg .x16).ult (t3.getReg .x7)) = true then 0x1084#64 else 0x1010#64) + (p + BitVec.ofNat 64 (4 * 9) - 0x1000#64) := by rw [p3, v3, v3]; rfl
    rw [e', e]
    by_cases h : dgF3 a < HMSG_Q3 * HMSG_MID
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r03 : RegsPreserved leafClob s t3 := r02.trans r3 (fun _ h => h) (by decide)
  have m03 : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (m02 m)
  replace e10 : t3.getReg .x10 = 0#64 := (r3 .x10 (by decide)).trans e10
  by_cases h3 : dgF3 a < HMSG_Q3 * HMSG_MID
  swap
  · rw [if_neg h3] at p3'
    exact hbad t3 _ _ (by decide) (by decide) ((s1.trans s2).trans s3) p3' r03 m03 e10 fun h => h3 h.2.2.1
  rw [if_pos h3] at p3'
  -- the gate
  replace g3 := (r3 .x3 (by decide)).trans g3
  replace g4 := (r3 .x4 (by decide)).trans g4
  replace e14 := (r3 .x14 (by decide)).trans e14
  have hG : dgGate a < 2 ^ 64 := by
    have a1 : dgF1 a / HMSG_BASE < 2 ^ 30 := (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (by decide))))
    have a2 : dgF3 a / HMSG_MID < 2 ^ 63 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have a3 : HMSG_Q3 < 2 ^ 30 := by decide
    have a4 := Nat.mul_le_mul a1.le a3.le
    unfold dgGate; omega
  obtain ⟨t4, s4, v4, p4, r4, m4⟩ := read_block hc 13 9 rfl (by decide) ckSymD ckIndD rfl t3 p3' (by
    simp only [Result.obligs, ckSymD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g4]; decide)
  replace r4 : RegsPreserved [.x7, .x28, .x29] t3 t4 := r4 _ rfl
  have e28 : t4.getReg .x28 = BitVec.ofNat 64 (dgGate a) := by
    rw [v4]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g4, BitVec.reduceAdd, m03, c2, c3, c4, e14, e16]
    rw [rv64_divu_ofNat _ HMSG_BASE (by omega) (by decide) (by decide), rv64_divu_ofNat _ HMSG_MID (by omega) (by decide) (by decide), bv_ofNat_mul, bv_ofNat_add]; rfl
  have g7 : t4.getReg .x7 = BitVec.ofNat 64 (HMSG_K * HMSG_T) := by
    rw [v4, ← c5, ← m03]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g4, BitVec.reduceAdd]
  have p4' : t4.pc = p + BitVec.ofNat 64 (4 * if dgGate a < HMSG_K * HMSG_T then 22 else 42) := by
    have e : (t4.getReg .x28).ult (t4.getReg .x7) = decide (dgGate a < HMSG_K * HMSG_T) := by rw [e28, g7]; exact bv_ult_nat hG (by decide)
    have e' : t4.pc = (if (!(t4.getReg .x28).ult (t4.getReg .x7)) = true then 0x1074#64 else 0x1024#64) + (p + BitVec.ofNat 64 (4 * 13) - 0x1000#64) := by rw [p4, v4, v4]; rfl
    rw [e', e]
    by_cases h : dgGate a < HMSG_K * HMSG_T
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r04 : RegsPreserved leafClob s t4 := r03.trans r4 (fun _ h => h) (by decide)
  have m04 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (m03 m)
  have s04 := ((s1.trans s2).trans s3).trans s4
  replace e10 : t4.getReg .x10 = 0#64 := (r4 .x10 (by decide)).trans e10
  by_cases h4 : dgGate a < HMSG_K * HMSG_T
  swap
  · rw [if_neg h4] at p4'
    exact hbad t4 _ _ (by decide) (by decide) s04 p4' r04 m04 e10 fun h => h4 h.2.2.2
  rw [if_pos h4] at p4'
  obtain ⟨u, k, cyc, hk, hcyc, su, ru, e10, e11, e12, e13⟩ := ck_good hc s t4 p4' r04 m04 a (dgGate a) hG hro hout ((r4 _ (by decide)).trans g3) ((r4 _ (by decide)).trans g4)
    ((r4 _ (by decide)).trans e14) e28
  refine ⟨u, _, _, ?_, ?_, s04.trans su, ru, ?_⟩
  · simp only [ckSymA.res, ckSymB.res, ckSymC.res, ckSymD.res]; omega
  · simp only [ckSymA.res, ckSymB.res, ckSymC.res, ckSymD.res]; omega
  · rw [dec, if_pos ((ok_iff a).2 ⟨h1, h2, h3, h4⟩), gate_eq]; exact ⟨e10, e11, e12, e13⟩

end ShrincsGolfCandidate.CodeW.Dig.M
