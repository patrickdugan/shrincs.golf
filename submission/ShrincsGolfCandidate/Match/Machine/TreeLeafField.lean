import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.Match.Machine.VmSafe

/-! # `mulmod`: multiplication modulo `P_F = 135 * 2 ^ 121 - 7` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### Arithmetic -/

theorem sltu_toNat (x y : Word) : (if BitVec.ult x y = true then (1 : Word) else 0).toNat = if x.toNat < y.toNat then 1 else 0 := by
  simp only [BitVec.ult, decide_eq_true_eq]; split <;> rfl

/-- `(u << 7) | (h >> 57)`. -/
theorem or57 (u h : Word) (hu : u.toNat < 2 ^ 33) : (u <<< 7 ||| h >>> 57).toNat = u.toNat * 2 ^ 7 + h.toNat / 2 ^ 57 := by
  have hh : h.toNat / 2 ^ 57 < 2 ^ 7 := by have := h.isLt; omega
  have h1 := nat_lor_eq_add_of_shift (b := u.toNat) hh
  rw [Nat.shiftLeft_eq] at h1
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : u.toNat * 2 ^ 7 < 2 ^ 64), Nat.or_comm, h1, Nat.add_comm]

/-- `h | (u << 57)` for `h < 2 ^ 57`. -/
theorem or57' (u h : Word) (hh : h.toNat < 2 ^ 57) : (h ||| u <<< 57).toNat = h.toNat + u.toNat % 128 * 2 ^ 57 := by
  have h1 := nat_lor_eq_add_of_shift (b := u.toNat % 128) hh
  rw [Nat.shiftLeft_eq] at h1
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← h1]
  congr 1; omega

/-- Quotient and remainder from the estimate `q = H / 135 + 1`, where `H = V / 2 ^ 121` and `S = (H % 135) 2 ^ 121 + V % 2 ^ 121 + 7 * q`. -/
theorem mm_math (V : Nat) (hV : V < P_F * 2 ^ 32) :
    let H := V / 2 ^ 121
    let S := H % 135 * 2 ^ 121 + V % 2 ^ 121 + 7 * (H / 135 + 1)
    H < 2 ^ 40 ∧ S / 2 ^ 121 ≤ 135 ∧
    (S / 2 ^ 121 < 135 → V / P_F = H / 135 ∧ V % P_F = S - 7) ∧
    (¬ S / 2 ^ 121 < 135 → V / P_F = H / 135 + 1 ∧ V % P_F = S - 135 * 2 ^ 121) := by
  intro H S
  have key : ∀ q r, r < P_F → V = P_F * q + r → V / P_F = q ∧ V % P_F = r := fun q r hr h =>
    (Nat.div_mod_unique (by norm_num [P_F])).mpr ⟨by rw [h]; ring, hr⟩
  have hH : H < 2 ^ 40 := by simp only [H]; simp only [P_F] at hV; omega
  refine ⟨hH, by simp only [S, H] at *; omega, fun h => key _ _ ?_ ?_, fun h => key _ _ ?_ ?_⟩ <;> clear key <;>
    simp only [S, H, P_F] at * <;> omega

/-! ### The four blocks -/

private def mmA : List (BitVec 32) := mulmodC.take 16
private def mmB : List (BitVec 32) := (mulmodC.drop 16).take 7
private def mmC : List (BitVec 32) := (mulmodC.drop 23).take 11
private def mmD : List (BitVec 32) := (mulmodC.drop 34).take 15
shrincs_block mmSymA := symRun {} mmA 0x1000#64 30
shrincs_block mmSymB := symRun {} mmB 0x1000#64 30
shrincs_block mmSymC := symRun {} mmC 0x1000#64 30
shrincs_block mmSymD := symRun {} mmD 0x1000#64 30

def mulmodClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x17, .x28, .x29, .x30, .x31]

theorem mmA_val (a b c x d e f : Word) (hc : c.toNat ≤ 1) (hf : f.toNat ≤ 1) (hx : x.toNat ≤ 2 ^ 32) (s : MachineState)
    (h10 : s.getReg .x10 = a) (h11 : s.getReg .x11 = b) (h12 : s.getReg .x12 = c) (h13 : s.getReg .x13 = x)
    (h14 : s.getReg .x14 = d) (h15 : s.getReg .x15 = e) (h16 : s.getReg .x16 = f) (pc : Word) :
    let V := (a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat) * x.toNat + (d.toNat + 2 ^ 64 * e.toNat + 2 ^ 128 * f.toNat)
    let t := mmSymA.res.st.toState s pc
    (t.getReg .x5).toNat = V % 2 ^ 64 ∧ (t.getReg .x6).toNat = V / 2 ^ 64 % 2 ^ 64 ∧ (t.getReg .x28).toNat = V / 2 ^ 128 := by
  intro V t
  simp only [t, SymState.toState_getReg, mmSymA.res, RegFile.get, E.eval, BinOp.eval, h10, h11, h12, h13, h14, h15, h16]
  have hV : V = a.toNat * x.toNat + 2 ^ 64 * (b.toNat * x.toNat) + 2 ^ 128 * (c.toNat * x.toNat) + (d.toNat + 2 ^ 64 * e.toNat + 2 ^ 128 * f.toNat) := by
    simp only [V]; ring
  have hp0 : a.toNat * x.toNat ≤ (2 ^ 64 - 1) * 2 ^ 32 := Nat.mul_le_mul (by have := a.isLt; omega) hx
  have hp1 : b.toNat * x.toNat ≤ (2 ^ 64 - 1) * 2 ^ 32 := Nat.mul_le_mul (by have := b.isLt; omega) hx
  have hp2 : c.toNat * x.toNat ≤ 1 * 2 ^ 32 := Nat.mul_le_mul hc hx
  have e1 : (a * x).toNat = a.toNat * x.toNat % 2 ^ 64 := BitVec.toNat_mul a x
  have e2 : (b * x).toNat = b.toNat * x.toNat % 2 ^ 64 := BitVec.toNat_mul b x
  have e3 : (c * x).toNat = c.toNat * x.toNat % 2 ^ 64 := BitVec.toNat_mul c x
  have e4 := rv64_mulhu_toNat a x
  have e5 := rv64_mulhu_toNat b x
  clear_value V
  generalize a.toNat * x.toNat = p0 at *
  generalize b.toNat * x.toNat = p1 at *
  generalize c.toNat * x.toNat = p2 at *
  generalize a * x = A at *
  generalize b * x = B at *
  generalize c * x = C at *
  generalize rv64_mulhu a x = Ah at *
  generalize rv64_mulhu b x = Bh at *
  have g1 := BitVec.toNat_add A d
  generalize A + d = u1 at *
  have g2 := sltu_toNat u1 d
  generalize (if u1.ult d = true then (1 : Word) else 0) = k1 at *
  have g3 := BitVec.toNat_add Ah k1
  generalize Ah + k1 = u2 at *
  have g4 := BitVec.toNat_add u2 B
  generalize u2 + B = u3 at *
  have g5 := sltu_toNat u3 B
  generalize (if u3.ult B = true then (1 : Word) else 0) = k2 at *
  have g6 := BitVec.toNat_add u3 e
  generalize u3 + e = u4 at *
  have g7 := sltu_toNat u4 e
  generalize (if u4.ult e = true then (1 : Word) else 0) = k3 at *
  simp only [BitVec.toNat_add]
  have := d.isLt; have := e.isLt
  clear h10 h11 h12 h13 h14 h15 h16
  split_ifs at g2 g5 g7 <;> omega

theorem mmB_val (u h : Word) (hu : u.toNat < 2 ^ 33) (s : MachineState) (h6 : s.getReg .x6 = h) (h28 : s.getReg .x28 = u) (pc : Word) :
    let H := u.toNat * 2 ^ 7 + h.toNat / 2 ^ 57
    let t := mmSymB.res.st.toState s pc
    (t.getReg .x28).toNat = H % 135 ∧ (t.getReg .x17).toNat = H / 135 + 1 ∧ t.getReg .x30 = 135#64 := by
  intro H t
  simp only [t, SymState.toState_getReg, mmSymB.res, RegFile.get, E.eval, BinOp.eval, h6, h28]
  have hs : ((7#64 : Word).toNat % 64) = 7 ∧ ((57#64 : Word).toNat % 64) = 57 := by decide
  rw [hs.1, hs.2]
  have hO : (u <<< 7 ||| h >>> 57).toNat = H := or57 u h hu
  have hH : H < 2 ^ 40 := by simp only [H]; omega
  rw [BitVec.toNat_add, rv64_remu_toNat _ _ (by decide), rv64_divu_toNat _ _ (by decide), hO]
  refine ⟨rfl, ?_, trivial⟩
  change (H / 135 + 1) % 2 ^ 64 = _
  omega

theorem mmC_val (u h w q : Word) (hu : u.toNat < 135) (hq : q.toNat ≤ 2 ^ 40) (s : MachineState) (h5 : s.getReg .x5 = w) (h6 : s.getReg .x6 = h)
    (h28 : s.getReg .x28 = u) (h17 : s.getReg .x17 = q) (pc : Word) :
    let S := u.toNat * 2 ^ 121 + (w.toNat + 2 ^ 64 * (h.toNat % 2 ^ 57)) + 7 * q.toNat
    let t := mmSymC.res.st.toState s pc
    (t.getReg .x5).toNat = S % 2 ^ 64 ∧ (t.getReg .x6).toNat = S / 2 ^ 64 % 2 ^ 57 ∧ (t.getReg .x28).toNat = S / 2 ^ 121 := by
  intro S t
  simp only [t, SymState.toState_getReg, mmSymC.res, RegFile.get, E.eval, BinOp.eval, h5, h6, h28, h17]
  have hs : ((7#64 : Word).toNat % 64) = 7 ∧ ((57#64 : Word).toNat % 64) = 57 := by decide
  rw [hs.1, hs.2]
  have hm : (q * 7#64).toNat = 7 * q.toNat := by
    rw [BitVec.toNat_mul, show (7#64 : Word).toNat = 7 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  generalize q * 7#64 = Q at *
  have g1 := BitVec.toNat_add w Q
  generalize w + Q = w1 at *
  have g2 := sltu_toNat w1 Q
  generalize (if w1.ult Q = true then (1 : Word) else 0) = k at *
  have g3 : (h <<< 7 >>> 7).toNat = h.toNat % 2 ^ 57 := bv_shl_shr_toNat h 7 (by decide)
  generalize h <<< 7 >>> 7 = h1 at *
  have g4 := BitVec.toNat_add h1 k
  generalize h1 + k = h2 at *
  have g5 : (h2 <<< 7 >>> 7).toNat = h2.toNat % 2 ^ 57 := bv_shl_shr_toNat h2 7 (by decide)
  rw [g5, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hSv : S = u.toNat * 2 ^ 121 + (w.toNat + 2 ^ 64 * (h.toNat % 2 ^ 57)) + 7 * q.toNat := rfl
  clear_value S
  have := w.isLt
  clear h5 h6 h28 h17 g5 hs
  have hw1 := w1.isLt
  have k1 : h2.toNat ≤ 2 ^ 57 := by split_ifs at g2 <;> omega
  have k2 : S = u.toNat * 2 ^ 121 + h2.toNat * 2 ^ 64 + w1.toNat := by split_ifs at g2 <;> omega
  have k3 : S / 2 ^ 64 = u.toNat * 2 ^ 57 + h2.toNat := by omega
  have k4 : S / 2 ^ 121 = S / 2 ^ 64 / 2 ^ 57 := by clear * -; omega
  clear g1 g2 g3 g4 hSv
  rw [k4, k3]
  refine ⟨by omega, by omega, by omega⟩

theorem mmD_val (S : Nat) (u h w q : Word) (hS : S / 2 ^ 121 ≤ 135) (hS2 : 7 ≤ S) (hq : 1 ≤ q.toNat) (hu : u.toNat = S / 2 ^ 121)
    (hh : h.toNat = S / 2 ^ 64 % 2 ^ 57) (hw : w.toNat = S % 2 ^ 64) (s : MachineState) (h5 : s.getReg .x5 = w) (h6 : s.getReg .x6 = h)
    (h28 : s.getReg .x28 = u) (h17 : s.getReg .x17 = q) (h30 : s.getReg .x30 = 135#64) (pc : Word) :
    let T := if S / 2 ^ 121 < 135 then S - 7 else S - 135 * 2 ^ 121
    let t := mmSymD.res.st.toState s pc
    NatRegs t .x10 .x11 .x12 T ∧ (t.getReg .x17).toNat = if S / 2 ^ 121 < 135 then q.toNat - 1 else q.toNat := by
  intro T t
  simp only [NatRegs, t, SymState.toState_getReg, mmSymD.res, RegFile.get, E.eval, BinOp.eval, h5, h6, h28, h17, h30]
  have hs : ((7#64 : Word).toNat % 64) = 7 ∧ ((57#64 : Word).toNat % 64) = 57 := by decide
  rw [hs.1, hs.2]
  have hlt : u.ult 135#64 = decide (S / 2 ^ 121 < 135) := by rw [BitVec.ult, hu]; rfl
  have hSw := w.isLt
  clear h5 h6 h28 h17 h30
  have hcl : S = w.toNat + 2 ^ 64 * h.toNat + 2 ^ 121 * u.toNat := by omega
  by_cases hc : S / 2 ^ 121 < 135
  · have hT : T = S - 7 := if_pos hc
    simp only [hlt, hc, decide_true, if_true]
    rw [show ((1 : Word) + 18446744073709551615#64 &&& 135#64) = 0#64 from rfl, show ((0#64 - 1 : Word) &&& 7#64) = 7#64 from rfl, BitVec.sub_zero]
    have g1 := sltu_toNat w 7#64
    generalize (if w.ult 7#64 = true then (1 : Word) else 0) = k at *
    have g2 : (h ||| u <<< 57).toNat = h.toNat + u.toNat % 128 * 2 ^ 57 := or57' u h (by omega)
    generalize h ||| u <<< 57 = X at *
    have g3 := sltu_toNat X k
    generalize (if X.ult k = true then (1 : Word) else 0) = k2 at *
    clear_value T; clear hlt
    rw [show (7#64 : Word).toNat = 7 from rfl] at g1
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, show (7#64 : Word).toNat = 7 from rfl, BitVec.toNat_ofNat]; omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; split_ifs at g1 <;> omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      split_ifs at g1 g3 <;> omega
    · rw [BitVec.toNat_sub, show (1 : Word).toNat = 1 from rfl]; have := q.isLt; omega
  · have hT : T = S - 135 * 2 ^ 121 := if_neg hc
    have hu140 : u = 135#64 := BitVec.eq_of_toNat_eq (by rw [hu]; change _ = 135; omega)
    have hun : u.toNat = 135 := by rw [hu140]; rfl
    simp only [hlt, hc, decide_false, if_false, Bool.false_eq_true]
    rw [show ((0 : Word) + 18446744073709551615#64 &&& 135#64) = 135#64 from rfl, show ((0#64 - 0 : Word) &&& 7#64) = 0#64 from rfl, hu140,
      show (135#64 - 135#64 : Word) = 0#64 from rfl, show (0#64 : Word) <<< 57 = 0#64 from rfl, show (0#64 : Word) >>> 7 = 0#64 from rfl,
      BitVec.or_zero, BitVec.sub_zero]
    have k0 : ∀ y : Word, (if y.ult 0#64 = true then (1 : Word) else 0) = 0#64 := fun y => if_neg (by simp [BitVec.ult])
    rw [k0, k0, BitVec.sub_zero]
    clear_value T
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; change 0 = _; omega
    · exact congrArg BitVec.toNat (BitVec.sub_zero q)

private theorem mmIndA : allPcIndep mmA = true := rfl
private theorem mmIndB : allPcIndep mmB = true := rfl
private theorem mmIndC : allPcIndep mmC = true := rfl
private theorem mmIndD : allPcIndep mmD = true := rfl

/-- `mulmod`: `acc * x + c` modulo `P_F`, and the quotient. 50 instructions, 74 cycles. With `x = 2 ^ 32` it is one step of a long division. -/
theorem mulmod_spec_safe {image : Image} {b : Word} (hc : CodeAt image b mulmodC) (s : MachineState) (hpc : s.pc = b) (acc x c : Nat)
    (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs s .x14 .x15 .x16 c) :
    ∃ t, SafeSteps image s 50 74 t ∧ Ret s t mulmodClob [] ∧ NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) ∧
      t.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) := by
  have hP : P_F < 2 ^ 129 := by norm_num [P_F]
  have hV : acc * x + c < P_F * 2 ^ 32 := by
    rcases Nat.lt_or_ge x (2 ^ 32) with h | h
    · have := Nat.mul_le_mul (show acc ≤ P_F - 1 by omega) (show x ≤ 2 ^ 32 - 1 by omega)
      simp only [P_F] at *; omega
    · obtain rfl : x = 2 ^ 32 := le_antisymm hx h
      have := hcx rfl; simp only [P_F] at *; omega
  obtain ⟨hH, hS, hm1, hm2⟩ := mm_math _ hV
  have n3 : ∀ y < 2 ^ 129, (BitVec.ofNat 64 y).toNat + 2 ^ 64 * (BitVec.ofNat 64 (y / 2 ^ 64)).toNat + 2 ^ 128 * (BitVec.ofNat 64 (y / 2 ^ 128)).toNat = y ∧
      (BitVec.ofNat 64 (y / 2 ^ 128)).toNat ≤ 1 := fun y hy => by simp only [BitVec.toNat_ofNat]; omega
  have na := n3 acc (by omega)
  have nc := n3 c (by omega)
  have nx : (BitVec.ofNat 64 x).toNat = x := bv_ofNat_toNat_of_lt (by omega)
  -- A: the product
  have s1 := symRun_safe_reloc mmSymA mmIndA (by have h := CodeAt.sub hc 0 16 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc (by simp [Result.obligsSafe, mmSymA.res, Oblig.allSafe])
  have v1 := mmA_val _ _ _ _ _ _ _ na.2 nc.2 (by rw [nx]; exact hx) s ha.1 ha.2.1 ha.2.2 h13 hcr.1 hcr.2.1 hcr.2.2 (mmSymA.res.pc.eval s + (b - 0x1000#64))
  simp only [na.1, nc.1, nx] at v1
  have r1 : RegsPreserved mulmodClob s (mmSymA.res.st.toState s (mmSymA.res.pc.eval s + (b - 0x1000#64))) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := mmSymA.res.st) rfl s (mmSymA.res.pc.eval s + (b - 0x1000#64))
  have p1 : (mmSymA.res.st.toState s (mmSymA.res.pc.eval s + (b - 0x1000#64))).pc = b + BitVec.ofNat 64 (4 * 16) := bv_reloc_eq b _ _ rfl
  generalize mmSymA.res.st.toState s (mmSymA.res.pc.eval s + (b - 0x1000#64)) = t1 at *
  generalize hVd : acc * x + c = V at *
  -- B: the quotient estimate
  have s2 := symRun_safe_reloc mmSymB mmIndB (CodeAt.sub hc 16 7 (by decide)) t1 p1 (by simp [Result.obligsSafe, mmSymB.res, Oblig.allSafe])
  generalize hq2 : mmSymB.res.pc.eval t1 + (b + BitVec.ofNat 64 (4 * 16) - 0x1000#64) = q2 at *
  have v2 := mmB_val _ _ (by rw [v1.2.2]; simp only [P_F] at hV; omega) t1 rfl rfl q2
  have r2 : RegsPreserved mulmodClob t1 (mmSymB.res.st.toState t1 q2) := SymState.regsPreserved rfl t1 _
  have w2 : (mmSymB.res.st.toState t1 q2).getReg .x5 = t1.getReg .x5 ∧ (mmSymB.res.st.toState t1 q2).getReg .x6 = t1.getReg .x6 := ⟨rfl, rfl⟩
  have m2 := SymState.memEq_of_nil (st := mmSymB.res.st) rfl t1 q2
  have p2 : (mmSymB.res.st.toState t1 q2).pc = b + BitVec.ofNat 64 (4 * 23) := hq2.symm.trans (bv_reloc_off b _ _ _ (by simp [mmSymB.res, E.eval]))
  generalize mmSymB.res.st.toState t1 q2 = t2 at *
  have hHv : (t1.getReg .x28).toNat * 2 ^ 7 + (t1.getReg .x6).toNat / 2 ^ 57 = V / 2 ^ 121 := by rw [v1.2.2, v1.2.1]; clear * -; omega
  simp only [hHv] at v2
  -- C: the correction sum
  have s3 := symRun_safe_reloc mmSymC mmIndC (CodeAt.sub hc 23 11 (by decide)) t2 p2 (by simp [Result.obligsSafe, mmSymC.res, Oblig.allSafe])
  generalize hq3 : mmSymC.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64) = q3 at *
  have v3 := mmC_val _ _ _ _ (by rw [v2.1]; exact Nat.mod_lt _ (by decide)) (by rw [v2.2.1]; omega) t2 rfl rfl rfl rfl q3
  have r3 : RegsPreserved mulmodClob t2 (mmSymC.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have w3 : (mmSymC.res.st.toState t2 q3).getReg .x17 = t2.getReg .x17 ∧ (mmSymC.res.st.toState t2 q3).getReg .x30 = t2.getReg .x30 := ⟨rfl, rfl⟩
  have m3 := SymState.memEq_of_nil (st := mmSymC.res.st) rfl t2 q3
  have p3 : (mmSymC.res.st.toState t2 q3).pc = b + BitVec.ofNat 64 (4 * 34) := hq3.symm.trans (bv_reloc_off b _ _ _ (by simp [mmSymC.res, E.eval]))
  generalize mmSymC.res.st.toState t2 q3 = t3 at *
  have hSv : (t2.getReg .x28).toNat * 2 ^ 121 + ((t2.getReg .x5).toNat + 2 ^ 64 * ((t2.getReg .x6).toNat % 2 ^ 57)) + 7 * (t2.getReg .x17).toNat =
      V / 2 ^ 121 % 135 * 2 ^ 121 + V % 2 ^ 121 + 7 * (V / 2 ^ 121 / 135 + 1) := by
    rw [w2.1, w2.2, v2.1, v2.2.1, v1.1, v1.2.1, show V % 2 ^ 121 = V % 2 ^ 64 + 2 ^ 64 * (V / 2 ^ 64 % 2 ^ 64 % 2 ^ 57) by clear * -; omega]
  obtain ⟨S, hSd⟩ : ∃ S, V / 2 ^ 121 % 135 * 2 ^ 121 + V % 2 ^ 121 + 7 * (V / 2 ^ 121 / 135 + 1) = S := ⟨_, rfl⟩
  rw [hSd] at hS hm1 hm2 hSv
  simp only [hSv] at v3
  -- D: the final subtraction
  have s4 := symRun_safe_reloc mmSymD mmIndD (CodeAt.sub hc 34 15 (by decide)) t3 p3 (by simp [Result.obligsSafe, mmSymD.res, Oblig.allSafe])
  generalize hq4 : mmSymD.res.pc.eval t3 + (b + BitVec.ofNat 64 (4 * 34) - 0x1000#64) = q4 at *
  have v4 := mmD_val S _ _ _ _ hS (by rw [← hSd]; clear * -; omega) (by rw [w3.1, v2.2.1]; clear * -; omega) v3.2.2 v3.2.1 v3.1 t3 rfl rfl rfl rfl
    (w3.2.trans v2.2.2) q4
  have r4 : RegsPreserved mulmodClob t3 (mmSymD.res.st.toState t3 q4) := SymState.regsPreserved rfl t3 _
  have m4 := SymState.memEq_of_nil (st := mmSymD.res.st) rfl t3 q4
  have p4 : (mmSymD.res.st.toState t3 q4).pc = b + BitVec.ofNat 64 (4 * 49) := hq4.symm.trans (bv_reloc_off b _ _ _ (by simp [mmSymD.res, E.eval]))
  generalize mmSymD.res.st.toState t3 q4 = t4 at *
  have s5 := SafeSteps.of_ret hc 49 rfl t4 p4
  have hid : ∀ r ∈ mulmodClob, r ∈ mulmodClob := fun _ h => h
  have hr := ((r1.trans r2 hid hid).trans r3 hid hid).trans r4 hid hid
  refine ⟨_, (((s1.trans s2).trans s3).trans s4).trans s5 |>.of_eq rfl rfl, ⟨?_, fun r h => MachineState.getReg_setPC.trans (hr r h), fun a _ => ?_⟩, ?_, ?_⟩
  · change t4.getReg .x1 &&& ~~~1#64 = _
    rw [hr .x1 (by decide)]
  · exact (((m4 a).trans (m3 a)).trans (m2 a)).trans (m1 a)
  · have hT : (if S / 2 ^ 121 < 135 then S - 7 else S - 135 * 2 ^ 121) = V % P_F := by
      split_ifs with h
      · exact (hm1 h).2.symm
      · exact (hm2 h).2.symm
    have h4 := v4.1
    simp only [hT] at h4
    simpa only [NatRegs, MachineState.getReg_setPC] using h4
  · have hlt : V / P_F < 2 ^ 64 := lt_of_lt_of_le (Nat.div_lt_of_lt_mul hV) (by decide)
    rw [MachineState.getReg_setPC]
    apply BitVec.eq_of_toNat_eq
    rw [v4.2, w3.1, v2.2.1, bv_ofNat_toNat_of_lt hlt]
    split_ifs with h
    · rw [(hm1 h).1]; rfl
    · exact (hm2 h).1.symm

theorem mulmod_spec {image : Image} {b : Word} (hc : CodeAt image b mulmodC) (s : MachineState) (hpc : s.pc = b) (acc x c : Nat)
    (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs s .x14 .x15 .x16 c) :
    ∃ t, Steps image s 50 74 t ∧ Ret s t mulmodClob [] ∧ NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) ∧
      t.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) := by
  obtain ⟨t, hs, h⟩ := mulmod_spec_safe hc s hpc acc x c hacc hx hcP hcx ha h13 hcr
  exact ⟨t, hs.toSteps, h⟩

end ShrincsGolfCandidate.S2769.Machine
