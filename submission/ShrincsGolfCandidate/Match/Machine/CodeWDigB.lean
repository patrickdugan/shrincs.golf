import ShrincsGolfCandidate.Match.Machine.CodeWDigA

/-! # `decode_hmsg_fields` with weighted middle words and the numbers of 2,760 (`CodeWDigB.lean`), from `DigHead`, `DigLoops`, `DigFields` -/

namespace ShrincsGolfCandidate.CodeW.Dig
variable {p : Par}
def Pos.leafAt (x : Pos p) : Nat → Nat | 0 => x.lf0.val | 1 => x.lf1.val | 2 => x.lf2.val | _ => x.lf3.val
def Pos.nat (x : Pos p) : Nat := x.lf0.val + x.lf1.val * 2 ^ 9 + x.lf2.val * 2 ^ 19 + x.lf3.val * 2 ^ 28
def Pos.uLog (x : Pos p) : Nat := 4 + x.sh
def Pos.U (x : Pos p) : Nat := 2 ^ x.uLog
def Good.owner (g : Good p) (r : Nat) : Nat := CodeW.owner g.pos.U g.ch r
end ShrincsGolfCandidate.CodeW.Dig

namespace ShrincsGolfCandidate.CodeW.Dig.M

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)

set_option maxRecDepth 8000

/-- Eight bytes of a 255-byte table (zero-padded to 256 bytes). -/
def tabWordAt (tab : List Nat) (i : Nat) : Nat := (List.range 8).foldr (fun j x => tab.getD (8 * i + j) 0 + 256 * x) 0
def tabWord (i : Nat) : Nat := tabWordAt midTab i
def r0TabWord (i : Nat) : Nat := tabWordAt r0Tab i
def r1TabWord (i : Nat) : Nat := tabWordAt r1Tab i
def r14TabWord (i : Nat) : Nat := tabWordAt r14Tab i
/-- **The four 256-byte lookup tables** (`r0Tab`, `r1Tab`, `r14Tab` at `0xffe4f0..0xffe7f0` and `midTab` at `0xfff970..0xfffa70`). -/
structure MidTabAt (s : MachineState) : Prop where
  r0 : ∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * i)) = BitVec.ofNat 64 (r0TabWord i)
  r1 : ∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * i)) = BitVec.ofNat 64 (r1TabWord i)
  r14 : ∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * i)) = BitVec.ofNat 64 (r14TabWord i)
  mid : ∀ i < 32, s.getMem (BitVec.ofNat 64 (0xfff970 + 8 * i)) = BitVec.ofNat 64 (tabWord i)

/-- The digest in memory (`Defs.DigestInMem`); the middle rounds hold numbers of plain words, so `unrank_cw` stays as it is. -/
structure DigestInMem (s : MachineState) (g : Good p60) : Prop where
  pos : s.getMem 0x10e0#64 = BitVec.ofNat 64 g.pos.nat
  leaf : ∀ l < 4, s.getMem (BitVec.ofNat 64 (0x10e8 + 8 * l)) = BitVec.ofNat 64 (g.pos.leafAt l)
  own0 : s.getMem 0x1110#64 = BitVec.ofNat 64 (g.owner 0)
  uLog : s.getMem 0x1118#64 = BitVec.ofNat 64 g.pos.uLog
  leaves : ∀ r < 15, s.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (g.ch.leaf r)
  owners : ∀ r < 15, s.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 (g.owner r)
  words : ∀ r : Fin 15, s.getMem (BitVec.ofNat 64 (0x1500 + 8 * r.val)) = BitVec.ofNat 64 (plainNo r.val (g.ch.wd r).val)
def digestRange : List (Nat × Nat) := [(0x10e0, 0x1120), (0x1400, 0x1578)]

abbrev dgPos (a : BitVec 256) : Pos p60 := Dig.pos ok60 a
abbrev dgChoice (a : BitVec 256) : Choice := choice p60 a
/-- Place of the leaf of round `r` in the raw bits. -/
def leafBit (r : Nat) : Nat := if r < 2 then 35 + 4 * r else 43 + 3 * (r - 2)
theorem leaf_val (a : BitVec 256) {r : Nat} (hr : r < 15) : (dgChoice a).leaf r = dgRaw a / 2 ^ leafBit r % 2 ^ roundL r := by
  rw [Choice.leaf, dif_pos hr]
  change dgRaw a / 2 ^ 29 / 2 ^ Dig.leafBit r % 2 ^ roundL r = _
  rw [Nat.div_div_eq_div_mul, ← pow_add, show 29 + Dig.leafBit r = leafBit r by unfold Dig.leafBit leafBit; split_ifs <;> omega]

/-- The shift pair that moves the low 14 bits to bit 29. -/
theorem hi_bits (x : Word) : x <<< 50 >>> 21 = (x &&& BitVec.ofNat 64 (2 ^ 14 - 1)) <<< 29 := by
  have h := x.isLt
  have e : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have m := and_nat 14 (by decide) h
  rw [← e] at m
  rw [m, shl_nat 29 (by decide) (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (by omega), BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private def dhA : List (BitVec 32) := CODE_decode_hmsg_fields.take 12
private def dhA2 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 12).take 2
private def dhA3 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 14).take 1
private def dhB : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 15).take 25
private def dhC : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 40).take 11
shrincs_block dhSymA := symRun {} dhA 0x1000#64 50
shrincs_block dhSymA2 := symRun {} dhA2 0x1000#64 50
shrincs_block dhSymA3 := symRun {} dhA3 0x1000#64 50
shrincs_block dhSymB := symRun {} dhB 0x1000#64 50
shrincs_block dhSymC := symRun {} dhC 0x1000#64 50
private theorem dhIndA : allPcIndep dhA = true := rfl
private theorem dhIndA2 : allPcIndep dhA2 = true := rfl
private theorem dhIndA3 : allPcIndep dhA3 = true := rfl
private theorem dhIndB : allPcIndep dhB = true := rfl
private theorem dhIndC : allPcIndep dhC = true := rfl

/-! ### Values -/

theorem pos_lt (x : Pos p60) : x.lf0.val < 512 ∧ x.lf1.val < 992 ∧ x.lf2.val < 512 ∧ x.lf3.val < 412 := ⟨x.lf0.2, x.lf1.2, x.lf2.2, x.lf3.2⟩

theorem or_nat {A B : Nat} (k : Nat) (hk : k < 64) (hB : B < 2 ^ k) (h : A * 2 ^ k + B < 2 ^ 64) :
    BitVec.ofNat 64 B ||| BitVec.ofNat 64 A <<< k = BitVec.ofNat 64 (B + A * 2 ^ k) := by
  have h1 := nat_lor_eq_add_of_shift (b := A) hB
  rw [Nat.shiftLeft_eq] at h1
  rw [shl_nat k hk (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), h1]

theorem pos_val (a b c d : Nat) (ha : a < 512) (hb : b < 992) (hc : c < 512) (hd : d < 412) :
    ((BitVec.ofNat 64 a ||| BitVec.ofNat 64 b <<< 9) ||| BitVec.ofNat 64 c <<< 19) ||| BitVec.ofNat 64 d <<< 28 =
      BitVec.ofNat 64 (a + b * 2 ^ 9 + c * 2 ^ 19 + d * 2 ^ 28) := by
  rw [or_nat 9 (by decide) (by omega) (by omega), or_nat 19 (by decide) (by omega) (by omega), or_nat 28 (by decide) (by omega) (by omega)]

/-- The number of round-0 owners, as a logarithm. -/
theorem uLog_val (b d : Nat) (hb : b < 992) (hd : d < 412) :
    BitVec.ofNat 64 (5 + shallow 960 b) - (if (BitVec.ofNat 64 d).ult 312#64 = true then (1 : Word) else 0) =
      BitVec.ofNat 64 (4 + (shallow 960 b + shallow 312 d)) := by
  rw [show (BitVec.ofNat 64 d).ult 312#64 = decide (d < 312) from bv_ult_nat (by omega) (by decide),
    show shallow 960 b = if 960 ≤ b then 1 else 0 from rfl, show shallow 312 d = if 312 ≤ d then 1 else 0 from rfl]
  by_cases h1 : 960 ≤ b <;> by_cases h2 : d < 312
  · rw [if_pos h1, decide_eq_true h2, if_pos rfl, if_neg (by omega)]; rfl
  · rw [if_pos h1, decide_eq_false h2, if_neg Bool.false_ne_true, if_pos (by omega)]; rfl
  · rw [if_neg h1, decide_eq_true h2, if_pos rfl, if_neg (by omega)]; rfl
  · rw [if_neg h1, decide_eq_false h2, if_neg Bool.false_ne_true, if_pos (by omega)]; rfl

/-- The first owner. -/
theorem own0_val (w u : Nat) (hw : w < 2 ^ 64) (h4 : 4 ≤ u) (h6 : u ≤ 6) :
    BitVec.ofNat 64 w >>> 29 &&& (18446744073709551615#64 <<< ((BitVec.ofNat 64 u).toNat % 64) ^^^ 18446744073709551615#64) = BitVec.ofNat 64 (w / 2 ^ 29 % 2 ^ u) := by
  rw [shr_nat 29 hw]
  have e : 18446744073709551615#64 <<< ((BitVec.ofNat 64 u).toNat % 64) ^^^ 18446744073709551615#64 = BitVec.ofNat 64 (2 ^ u - 1) := by
    interval_cases u <;> decide
  rw [e, and_nat u (by omega) (by omega)]

/-! ### Blocks -/

/-- Registers with digest words, and the leaf of layer 1. -/
theorem dh_lf1 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p) (hgp : s.getReg .x3 = 0x1000#64) (a : BitVec 256) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 22 ∧ cyc ≤ 28 ∧ Steps image s k cyc t ∧ t.pc = p + BitVec.ofNat 64 (4 * 15) ∧ RegsPreserved [.x7, .x10, .x14, .x15, .x16, .x28, .x29] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ t.getReg .x14 = BitVec.ofNat 64 (dw a 0) ∧ t.getReg .x15 = BitVec.ofNat 64 (dw a 1) ∧
      t.getReg .x10 = BitVec.ofNat 64 (dgF1 a) ∧ t.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (5 + shallow 960 (pick 960 (dgV1 a))) := by
  obtain ⟨f1, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := hout_dw hout 0 (by decide)
  have w1 := hout_dw hout 1 (by decide)
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 0 12 rfl (by decide) dhSymA dhIndA rfl s (hpc.trans (BitVec.add_zero p).symm) (by simp [Result.obligs, dhSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)
  replace r1 : RegsPreserved [.x7, .x10, .x14, .x15, .x28, .x29] s t1 := r1 _ rfl
  have hV : dgV1 a = dgF1 a % 39 * 2 ^ 7 + dw a 0 / 2 ^ 18 % 2 ^ 7 := by unfold dgV1; omega
  have hV1 := dgV1_lt a
  have e10 : t1.getReg .x10 = BitVec.ofNat 64 (dgF1 a) := by
    have e : t1.getReg .x10 = s.getMem 0x1048#64 >>> 14 := by rw [v1 .x10]; simp [dhSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]
    rw [e, show s.getMem 0x1048#64 = _ from w1, shr_nat 14 l1, f1]
  have e28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV1 a) := by
    have e : t1.getReg .x28 = rv64_remu (s.getMem 0x1048#64 >>> 14) 39#64 <<< 7 + (s.getMem 0x1040#64 >>> 18 &&& 127#64) := by rw [v1 .x28]; simp [dhSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]
    rw [e, show s.getMem 0x1048#64 = _ from w1, show s.getMem 0x1040#64 = _ from w0, shr_nat 14 l1, ← f1, shr_nat 18 l0, rv64_remu_ofNat _ 39 (by omega) (by decide) (by decide),
      shl_nat 7 (by decide) (by omega), show (127#64 : Word) = BitVec.ofNat 64 (2 ^ 7 - 1) from rfl, and_nat 7 (by decide) (by omega), bv_ofNat_add, hV]
  have e29 : t1.getReg .x29 = 4800#64 := by rw [v1 .x29]; simp [dhSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV1 a < 4800 then 14 else 12) := by
    have e : (t1.getReg .x28).ult (t1.getReg .x29) = decide (dgV1 a < 4800) := by rw [e28, e29]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (t1.getReg .x28).ult (t1.getReg .x29) = true then 0x1038#64 else 0x1030#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    simp only [decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, B, e7, e28', hB0, hB, hval, hsh⟩ : ∃ t2 n2, n2 ≤ 2 ∧ Steps image t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 14) ∧ RegsPreserved [.x7, .x28] t1 t2 ∧
      (∀ m, t2.getMem m = t1.getMem m) ∧ ∃ B, t2.getReg .x7 = BitVec.ofNat 64 B ∧
        t2.getReg .x28 = BitVec.ofNat 64 (dgV1 a + if dgV1 a < 4800 then 0 else 960) ∧ 0 < B ∧ B < 7 ∧
        pick 960 (dgV1 a) = (dgV1 a + if dgV1 a < 4800 then 0 else 960) / B ∧ B = 5 + shallow 960 (pick 960 (dgV1 a)) := by
    have hpk : pick 960 (dgV1 a) = if dgV1 a < 4800 then dgV1 a / 5 else 960 + (dgV1 a - 4800) / 6 := rfl
    rw [hpk]
    by_cases h : dgV1 a < 4800
    · rw [if_pos h] at p1'
      simp only [if_pos h, Nat.add_zero]
      exact ⟨t1, 0, by omega, Steps.refl _, p1', fun _ _ => rfl, fun _ => rfl, 5, v1 _, e28, by decide, by decide, rfl, by unfold shallow; split_ifs <;> omega⟩
    · rw [if_neg h] at p1'
      simp only [if_neg h]
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := plain_block hc 12 2 rfl (by decide) dhSymA2 dhIndA2 rfl rfl t1 p1'
      refine ⟨t2, 2, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [dhSymA2.res, E.eval])), r2 _ rfl, m2, 6, v2 _, ?_, by decide, by decide, by omega, by unfold shallow; split_ifs <;> omega⟩
      rw [v2]; simp only [dhSymA2.res, RegFile.get, E.eval, BinOp.eval, e28, bv_ofNat_add]
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 14 1 rfl (by decide) dhSymA3 dhIndA3 rfl rfl t2 p2
  replace r3 : RegsPreserved [.x16] t2 t3 := r3 _ rfl
  refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, p3.trans (bv_reloc_off p _ _ _ (by simp [dhSymA3.res, E.eval])),
    (r1.trans r2 (by decide) (by decide)).trans r3 (fun _ h => h) (by decide), fun m => (m3 m).trans ((m2 m).trans (m1 m)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dhSymA.res, dhSymA3.res]; omega
  · simp only [dhSymA.res, dhSymA3.res]; omega
  · rw [r3 _ (by decide), r2 _ (by decide), v1 .x14]; simp [dhSymA.res, RegFile.get, E.eval, Addr.eval, hgp]; exact w0
  · rw [r3 _ (by decide), r2 _ (by decide), v1 .x15]; simp [dhSymA.res, RegFile.get, E.eval, Addr.eval, hgp]; exact w1
  · rw [r3 _ (by decide), r2 _ (by decide), e10]
  · have e : t3.getReg .x16 = rv64_divu (t2.getReg .x28) (t2.getReg .x7) := v3 _
    rw [e, e7, e28', rv64_divu_ofNat _ _ (by split_ifs <;> omega) hB0 (by omega), hval]
  · rw [r3 _ (by decide), e7, hsh]

/-- What the first part stores. -/
structure HeadAt (t : MachineState) (P : Pos p60) (o : Nat) : Prop where
  pos : t.getMem 0x10e0#64 = BitVec.ofNat 64 P.nat
  leaf : ∀ l < 4, t.getMem (BitVec.ofNat 64 (0x10e8 + 8 * l)) = BitVec.ofNat 64 (P.leafAt l)
  own0 : t.getMem 0x1110#64 = BitVec.ofNat 64 o
  uLog : t.getMem 0x1118#64 = BitVec.ofNat 64 P.uLog

theorem leafAt_eq (P : Pos p60) : P.leafAt 0 = P.lf0.val ∧ P.leafAt 1 = P.lf1.val ∧ P.leafAt 2 = P.lf2.val ∧ P.leafAt 3 = P.lf3.val := ⟨rfl, rfl, rfl, rfl⟩

/-- The stores of the first part, and the leaf bits. -/
theorem dh_store {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 15)) (a : BitVec 256) (hout : HoutAt s a)
    (hgp : s.getReg .x3 = 0x1000#64) (h14 : s.getReg .x14 = BitVec.ofNat 64 (dw a 0)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 1))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a))) (h7 : s.getReg .x7 = BitVec.ofNat 64 (5 + shallow 960 (pick 960 (dgV1 a))))
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (dgPos a).lf2.val) (h12 : s.getReg .x12 = BitVec.ofNat 64 (dgPos a).lf3.val) :
    ∃ t, Steps image s 36 36 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 51) ∧ RegsPreserved [.x6, .x7, .x14, .x15, .x16, .x17, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x10e0, 0x1120)] s t ∧ HeadAt t (dgPos a) (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) ∧
      t.getReg .x6 = BitVec.ofNat 64 (dgRaw a / 2 ^ 35) ∧ t.getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) ∧
      t.getReg .x14 = BitVec.ofNat 64 (dw a 2) ∧ t.getReg .x15 = BitVec.ofNat 64 (dw a 3) ∧
      t.getReg .x16 = 0x1400#64 ∧ t.getReg .x17 = 0x1470#64 ∧ t.getReg .x30 = 0x1410#64 := by
  obtain ⟨-, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  have hL := pos_lt (dgPos a)
  have hu : 4 ≤ (dgPos a).uLog ∧ (dgPos a).uLog ≤ 6 := by
    simp only [Pos.uLog, Pos.sh, shallow]; split_ifs <;> omega
  have h16' : s.getReg .x16 = BitVec.ofNat 64 (dgPos a).lf1.val := h16
  have h7' : s.getReg .x7 = BitVec.ofNat 64 (5 + shallow 960 (dgPos a).lf1.val) := h7
  have s1 := symRun_reloc dhSymB dhIndB (CodeAt.sub hc 15 25 (by decide)) s hpc (by
    simp only [Result.obligs, dhSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)
  generalize hq1 : dhSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 15) - 0x1000#64) = q1 at *
  have eU := uLog_val _ _ hL.2.1 hL.2.2.2
  rw [← h7', ← h12] at eU
  have e511 : s.getReg .x14 &&& 511#64 = BitVec.ofNat 64 (dgPos a).lf0.val := by
    rw [h14]; refine (and_nat 9 (by decide) l0).trans (congrArg _ ?_)
    change _ = dgRaw a % 512; omega
  have e7 : (dhSymB.res.st.toState s q1).getReg .x7 = BitVec.ofNat 64 (dgPos a).uLog := eU
  have e28 : (dhSymB.res.st.toState s q1).getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) := by
    rw [← own0_val _ _ l0 hu.1 hu.2, ← h14, ← e7]; rfl
  have e6 : (dhSymB.res.st.toState s q1).getReg .x6 = BitVec.ofNat 64 (dw a 0 / 2 ^ 35 + dw a 1 % 2 ^ 14 * 2 ^ 29) := by
    rw [← or_nat 29 (by decide) (by omega) (by omega), ← shr_nat 35 l0, ← and_nat 14 (by decide) l1, ← h14, ← h15, ← hi_bits]; rfl
  have rd : ∀ (off : Nat) {v : E}, readMem {} ⟨some (.reg .x3), BitVec.ofNat 64 (224 + off)⟩ dhSymB.res.st.mem = some (v, []) →
      (dhSymB.res.st.toState s q1).getMem (BitVec.ofNat 64 (0x10e0 + off)) = v.eval s := fun off v h => by
    rw [← read_reg _ s q1 .x3 _ h, hgp, show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add]; congr 2; omega
  have H : HeadAt (dhSymB.res.st.toState s q1) (dgPos a) (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) := by
    refine ⟨(rd 0 rfl).trans ?_, fun l hl => ?_, (rd 48 rfl).trans e28, (rd 56 rfl).trans e7⟩
    · have e := pos_val _ _ _ _ hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
      rw [← e511, ← h16', ← h13, ← h12] at e
      rw [Pos.nat, ← e]
      simp only [E.eval, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod]
    · interval_cases l
      · rw [show 0x10e8 + 8 * 0 = 0x10e0 + 8 from rfl, rd 8 rfl, (leafAt_eq _).1]; exact e511
      · rw [show 0x10e8 + 8 * 1 = 0x10e0 + 16 from rfl, rd 16 rfl, (leafAt_eq _).2.1]; exact h16'
      · rw [show 0x10e8 + 8 * 2 = 0x10e0 + 24 from rfl, rd 24 rfl, (leafAt_eq _).2.2.1]; exact h13
      · rw [show 0x10e8 + 8 * 3 = 0x10e0 + 32 from rfl, rd 32 rfl, (leafAt_eq _).2.2.2]; exact h12
  have m1 : MemEqOutside [(0x10e0, 0x1120)] s (dhSymB.res.st.toState s q1) := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    simp only at h1
    simp only [dhSymB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hgp] <;> lane_ne
  have r1 : RegsPreserved [.x6, .x7, .x28, .x29] s (dhSymB.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have p1 : (dhSymB.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 40) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dhSymB.res, E.eval]))
  generalize dhSymB.res.st.toState s q1 = t1 at *
  have g5 := (r1 .x3 (by decide)).trans hgp
  obtain ⟨t2, s2, v2, p2, r2, m2⟩ := read_block hc 40 11 rfl (by decide) dhSymC dhIndC rfl t1 p1 (by
    simp only [Result.obligs, dhSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5]; decide)
  replace r2 : RegsPreserved [.x6, .x14, .x15, .x16, .x17, .x29, .x30] t1 t2 := r2 _ rfl
  have w2 : t1.getMem 0x1050#64 = BitVec.ofNat 64 (dw a 2) := (m1 _ (by decide)).trans (hout_dw hout 2 (by decide))
  have w3 : t1.getMem 0x1058#64 = BitVec.ofNat 64 (dw a 3) := (m1 _ (by decide)).trans (hout_dw hout 3 (by decide))
  refine ⟨t2, s1.trans s2, p2.trans (bv_reloc_off p _ _ _ (by simp [dhSymC.res, E.eval])), r1.trans r2 (by decide) (by decide), fun m hm => (m2 m).trans (m1 m hm),
    ⟨(m2 _).trans H.pos, fun l hl => (m2 _).trans (H.leaf l hl), (m2 _).trans H.own0, (m2 _).trans H.uLog⟩, ?_, (r2 _ (by decide)).trans e28, ?_, ?_, ?_, ?_, ?_⟩
  · have e : t2.getReg .x6 = t1.getReg .x6 ||| (t1.getMem (t1.getReg .x3 + 80#64) &&& 3#64) <<< 43 ||| (t1.getMem (t1.getReg .x3 + 88#64) &&& 1#64) <<< 45 := v2 _
    rw [e, g5, show t1.getMem (0x1000#64 + 88#64) = _ from w3, show t1.getMem (0x1000#64 + 80#64) = _ from w2, e6, show (3#64 : Word) = BitVec.ofNat 64 (2 ^ 2 - 1) from rfl,
      and_nat 2 (by decide) l2, or_nat 43 (by decide) (by omega) (by omega), show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, and_nat 1 (by decide) l3,
      or_nat 45 (by decide) (by omega) (by omega)]
    congr 1; omega
  · rw [v2 .x14]; simp [dhSymC.res, RegFile.get, E.eval, Addr.eval, g5]; exact w2
  · rw [v2 .x15]; simp [dhSymC.res, RegFile.get, E.eval, Addr.eval, g5]; exact w3
  · rw [v2]; simp [dhSymC.res, RegFile.get, E.eval, BinOp.eval, g5]
  · rw [v2]; simp [dhSymC.res, RegFile.get, E.eval, BinOp.eval, g5]
  · rw [v2]; simp [dhSymC.res, RegFile.get, E.eval, BinOp.eval, g5]

private def dlInit : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 51).take 2
private def dlBody : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 53).take 9
private def dlFix  : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 62).take 2
private def dlBack : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 64).take 1
shrincs_block dlSymInit := symRun {} dlInit 0x1000#64 10
shrincs_block dlSymBody := symRun {} dlBody 0x1000#64 50
shrincs_block dlSymFix  := symRun {} dlFix  0x1000#64 10
shrincs_block dlSymBack := symRun {} dlBack 0x1000#64 10
private theorem dlIndInit : allPcIndep dlInit = true := rfl
private theorem dlIndBody : allPcIndep dlBody = true := rfl
private theorem dlIndFix  : allPcIndep dlFix  = true := rfl
private theorem dlIndBack : allPcIndep dlBack = true := rfl

/-! ### Leaves and owners -/

/-- One turn of the unified 4-bit/3-bit leaf loop (`53..64`). -/
theorem leaf_turn {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (r T o : Nat) (hr : r < 14) (hT : T < 2 ^ 64) (ho : o < 512)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 53))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (0x1400 + 8 * 2))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 (0x1400 + 8 * 14))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 T) (h28 : s.getReg .x28 = BitVec.ofNat 64 o)
    (h7 : s.getReg .x7 = if r < 2 then 4#64 else 3#64)
    (h31 : s.getReg .x31 = if r < 2 then 15#64 else 7#64) :
    ∃ t k, k ≤ 12 ∧ Steps image s k k t ∧ t.pc = p + BitVec.ofNat 64 (4 * if r + 1 < 14 then 53 else 65) ∧
      RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x31] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ roundL r) ∧
      t.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ roundL r + T % 2 ^ roundL r) % 512) ∧
      t.getReg .x7 = (if r + 1 < 2 then 4#64 else 3#64) ∧
      t.getReg .x31 = (if r + 1 < 2 then 15#64 else 7#64) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ roundL r) ∧
      t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have e128 : BitVec.ofNat 64 (0x1400 + 8 * r) + 128#64 = BitVec.ofNat 64 (0x1480 + 8 * r) := (bv_ofNat_add _ 128).trans (congrArg _ (by omega))
  have s1 := symRun_reloc dlSymBody dlIndBody (CodeAt.sub hc 53 9 (by decide)) s hpc (by
    simp only [Result.obligs, dlSymBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]
    refine ⟨?_, ?_⟩ <;> lane_acc)
  set t1 := dlSymBody.res.st.toState s (dlSymBody.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 53) - 0x1000#64)) with ht1
  have e16 : s.getReg .x16 + 8#64 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) := by rw [h16]; exact bv_ofNat_add _ 8
  have eT : s.getReg .x6 &&& s.getReg .x31 = BitVec.ofNat 64 (T % 2 ^ roundL r) := by
    rw [h6, h31]; by_cases h2 : r < 2
    · rw [if_pos h2, roundL, if_pos h2]; exact and_nat 4 (by decide) hT
    · rw [if_neg h2, roundL, if_neg h2, if_pos hr]; exact and_nat 3 (by decide) hT
  have hm1 : ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t1.getMem m = s.getMem m := fun m h1 h2 => by
    rw [ht1, SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [dlSymBody.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16, e128, BitVec.add_zero]
    · exact h2
    · exact h1
  have hreg1 : RegsPreserved [.x6, .x16, .x28, .x29] s t1 := SymState.regsPreserved rfl s _
  have ht1_16 : t1.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) := by
    rw [ht1, SymState.toState_getReg]; simp [dlSymBody.res, RegFile.get, E.eval, BinOp.eval, e16]
  have ht1_6 : t1.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ roundL r) := by
    rw [ht1, SymState.toState_getReg]; simp only [dlSymBody.res, RegFile.get, E.eval, BinOp.eval, h6, h7]
    by_cases h2 : r < 2
    · rw [if_pos h2, roundL, if_pos h2, show (4#64 : Word).toNat % 64 = 4 from rfl]; exact shr_nat 4 hT
    · rw [if_neg h2, roundL, if_neg h2, if_pos hr, show (3#64 : Word).toNat % 64 = 3 from rfl]; exact shr_nat 3 hT
  have ht1_28 : t1.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ roundL r + T % 2 ^ roundL r) % 512) := by
    rw [ht1, SymState.toState_getReg]; simp only [dlSymBody.res, RegFile.get, E.eval, BinOp.eval, eT, h28, h7]
    by_cases h2 : r < 2
    · rw [if_pos h2, roundL, if_pos h2, show 512 = 2 ^ 9 from rfl, ← and_nat 9 (by decide) (by omega),
          Nat.add_comm, ← or_nat 4 (by decide) (Nat.mod_lt _ (by decide)) (by omega), BitVec.or_comm]; rfl
    · rw [if_neg h2, roundL, if_neg h2, if_pos hr, show 512 = 2 ^ 9 from rfl, ← and_nat 9 (by decide) (by omega),
          Nat.add_comm, ← or_nat 3 (by decide) (Nat.mod_lt _ (by decide)) (by omega), BitVec.or_comm]; rfl
  have hm1_l : t1.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ roundL r) := by
    have h := read_reg dlSymBody.res.st s (dlSymBody.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 53) - 0x1000#64)) .x16 0#64 rfl
    rw [BitVec.add_zero, h16] at h; exact h.trans eT
  have hm1_o : t1.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o := by
    have h := read_reg dlSymBody.res.st s (dlSymBody.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 53) - 0x1000#64)) .x16 128#64 rfl
    rw [h16, e128] at h; exact h.trans h28
  have hmid : ∃ t2 k2, k2 ≤ 11 ∧ Steps image s k2 k2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 64) ∧
      RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x31] s t2 ∧
      t2.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧
      t2.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ roundL r) ∧
      t2.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ roundL r + T % 2 ^ roundL r) % 512) ∧
      t2.getReg .x7 = (if r + 1 < 2 then 4#64 else 3#64) ∧
      t2.getReg .x31 = (if r + 1 < 2 then 15#64 else 7#64) ∧
      (∀ m, t2.getMem m = t1.getMem m) := by
    by_cases h1 : r = 1
    · have hp1 : t1.pc = p + BitVec.ofNat 64 (4 * 62) := by
        rw [ht1, SymState.toState_pc]; simp only [dlSymBody.res, E.eval, BinOp.eval, CmpOp.eval, e16, h30, h1]
        exact bv_reloc_off p _ _ _ (by decide)
      have s2 := symRun_reloc dlSymFix dlIndFix (CodeAt.sub hc 62 2 (by decide)) t1 hp1 (by simp [Result.obligs, dlSymFix.res, Oblig.all])
      set t2 := dlSymFix.res.st.toState t1 (dlSymFix.res.pc.eval t1 + (p + BitVec.ofNat 64 (4 * 62) - 0x1000#64)) with ht2
      have hreg2 : RegsPreserved [.x7, .x31] t1 t2 := SymState.regsPreserved rfl t1 _
      have ht1_7 : t1.getReg .x7 = 4#64 := (hreg1 .x7 (by decide)).trans (by rw [h7, if_pos (by omega)])
      have ht1_31 : t1.getReg .x31 = 15#64 := (hreg1 .x31 (by decide)).trans (by rw [h31, if_pos (by omega)])
      refine ⟨t2, 11, le_rfl, s1.trans s2, ?_, hreg1.trans hreg2 (by decide) (by decide),
        (hreg2 .x16 (by decide)).trans ht1_16, (hreg2 .x6 (by decide)).trans ht1_6, (hreg2 .x28 (by decide)).trans ht1_28,
        ?_, ?_, SymState.memEq_of_nil rfl t1 _⟩
      · rw [ht2, SymState.toState_pc]; simp only [dlSymFix.res, E.eval]; exact bv_reloc_off p _ _ _ (by decide)
      · rw [if_neg (by omega), ht2, SymState.toState_getReg]; simp [dlSymFix.res, RegFile.get, E.eval, BinOp.eval, ht1_7]
      · rw [if_neg (by omega), ht2, SymState.toState_getReg]; simp [dlSymFix.res, RegFile.get, E.eval, BinOp.eval, ht1_31]
    · have hne : BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ≠ BitVec.ofNat 64 (0x1400 + 8 * 2) := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      have hp1 : t1.pc = p + BitVec.ofNat 64 (4 * 64) := by
        rw [ht1, SymState.toState_pc]; simp only [dlSymBody.res, E.eval, BinOp.eval, CmpOp.eval, e16, h30, bne_iff_ne, if_pos hne]
        exact bv_reloc_off p _ _ _ (by decide)
      have hiff : (r + 1 < 2) ↔ (r < 2) := by omega
      refine ⟨t1, 9, by omega, s1, hp1, hreg1.mono (by decide), ht1_16, ht1_6, ht1_28,
        (hreg1 .x7 (by decide)).trans (by rw [h7]; simp [hiff]),
        (hreg1 .x31 (by decide)).trans (by rw [h31]; simp [hiff]), fun _ => rfl⟩
  obtain ⟨t2, k2, hk2, st2, pt2, r2, t2_16, t2_6, t2_28, t2_7, t2_31, m2⟩ := hmid
  have s3 := symRun_reloc dlSymBack dlIndBack (CodeAt.sub hc 64 1 (by decide)) t2 pt2 (by simp [Result.obligs, dlSymBack.res, Oblig.all])
  set t3 := dlSymBack.res.st.toState t2 (dlSymBack.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 64) - 0x1000#64)) with ht3
  have hreg3 : RegsPreserved [] t2 t3 := SymState.regsPreserved rfl t2 _
  have hm3 : ∀ m, t3.getMem m = t2.getMem m := SymState.memEq_of_nil rfl t2 _
  have t2_17 : t2.getReg .x17 = BitVec.ofNat 64 (0x1400 + 8 * 14) := (r2 .x17 (by decide)).trans h17
  refine ⟨t3, k2 + 1, by omega, st2.trans s3, ?_, r2.trans hreg3 (fun _ h => h) (by decide),
    (hreg3 .x16 (by simp)).trans t2_16, (hreg3 .x6 (by simp)).trans t2_6, (hreg3 .x28 (by simp)).trans t2_28,
    (hreg3 .x7 (by simp)).trans t2_7, (hreg3 .x31 (by simp)).trans t2_31,
    (hm3 _).trans ((m2 _).trans hm1_l), (hm3 _).trans ((m2 _).trans hm1_o),
    fun m h1 h2 => (hm3 m).trans ((m2 m).trans (hm1 m h1 h2))⟩
  rw [ht3, SymState.toState_pc]
  simp only [dlSymBack.res, E.eval, CmpOp.eval, t2_16, t2_17,
    bv_ult_nat (by omega : 0x1400 + 8 * (r + 1) < 2 ^ 64) (by omega : 0x1400 + 8 * 14 < 2 ^ 64), decide_eq_true_eq]
  by_cases h : r + 1 < 14
  · rw [if_pos h, if_pos (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
  · rw [if_neg h, if_neg (by omega)]; exact bv_reloc_off p _ _ _ (by decide)

/-- Loop state: the rounds below `r` are stored. `X` is the raw part of the digest and `O` the owners. -/
structure LeafInv (t : MachineState) (X : Nat) (O : Nat → Nat) (r : Nat) : Prop where
  x16 : t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r)
  x6 : t.getReg .x6 = BitVec.ofNat 64 (X / 2 ^ leafBit r)
  x28 : t.getReg .x28 = BitVec.ofNat 64 (O r)
  x17 : t.getReg .x17 = 0x1470#64
  x30 : t.getReg .x30 = 0x1410#64
  x7 : t.getReg .x7 = if r < 2 then 4#64 else 3#64
  x31 : t.getReg .x31 = if r < 2 then 15#64 else 7#64
  leaf : ∀ j < r, t.getMem (BitVec.ofNat 64 (0x1400 + 8 * j)) = BitVec.ofNat 64 (X / 2 ^ leafBit j % 2 ^ roundL j)
  own : ∀ j < r, t.getMem (BitVec.ofNat 64 (0x1480 + 8 * j)) = BitVec.ofNat 64 (O j)

/-- Where the loop for round `r` starts. -/
def leafPc (r : Nat) : Nat := if r < 14 then 53 else 65

theorem leaf_step {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (X : Nat) (hX : X < 2 ^ 81) (O : Nat → Nat) (hO : ∀ r, O r < 512)
    (hOs : ∀ r < 14, O (r + 1) = (O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512) (r : Nat) (hr : r < 14) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * leafPc r)) (hI : LeafInv s X O r) :
    ∃ t k, k ≤ 12 ∧ Steps image s k k t ∧ t.pc = p + BitVec.ofNat 64 (4 * leafPc (r + 1)) ∧ RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x31] s t ∧ LeafInv t X O (r + 1) ∧
      MemEqOutside [(0x1400, 0x1500)] s t := by
  have hB : 35 ≤ leafBit r := by unfold leafBit; split_ifs <;> omega
  have hT : X / 2 ^ leafBit r < 2 ^ 64 := by
    refine lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hB) (by decide)) ?_; omega
  have hbs : leafBit (r + 1) = leafBit r + roundL r := by unfold leafBit roundL; split_ifs <;> omega
  rw [leafPc, if_pos hr] at hpc
  obtain ⟨t, k, hk, st, pt, rt, e16, e6, e28, e7, e31, w1, w2, mt⟩ :=
    leaf_turn hc r _ (O r) hr hT (hO r) s hpc hI.x16 hI.x30 hI.x17 hI.x6 hI.x28 hI.x7 hI.x31
  refine ⟨t, k, hk, st, by rw [pt, leafPc], rt,
    ⟨e16, ?_, by rw [e28, hOs r hr], (rt _ (by decide)).trans hI.x17, (rt _ (by decide)).trans hI.x30, e7, e31, fun j hj => ?_, fun j hj => ?_⟩, fun m hm => ?_⟩
  · rw [e6, Nat.div_div_eq_div_mul, ← pow_add, hbs]
  · by_cases h : j = r
    · rw [h, w1]
    · rw [mt _ (adr_ne (by omega) (by omega) (by omega)) (adr_ne (by omega) (by omega) (by omega)), hI.leaf j (by omega)]
  · by_cases h : j = r
    · rw [h, w2]
    · rw [mt _ (adr_ne (by omega) (by omega) (by omega)) (adr_ne (by omega) (by omega) (by omega)), hI.own j (by omega)]
  · have h0 := hm _ (List.mem_singleton_self _)
    simp only at h0
    apply mt
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega

theorem leaf_loop {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (X : Nat) (hX : X < 2 ^ 81) (O : Nat → Nat) (hO : ∀ r, O r < 512)
    (hOs : ∀ r < 14, O (r + 1) = (O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512) :
    ∀ n r, r + n = 14 → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * leafPc r) → LeafInv s X O r →
      ∃ t k, k ≤ 12 * n ∧ Steps image s k k t ∧ t.pc = p + BitVec.ofNat 64 (4 * 65) ∧ RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x31] s t ∧ LeafInv t X O 14 ∧
        MemEqOutside [(0x1400, 0x1500)] s t := by
  intro n
  induction n with
  | zero =>
    rintro r hr s hpc hI
    obtain rfl : r = 14 := hr
    exact ⟨s, 0, by omega, Steps.refl _, hpc, fun _ _ => rfl, hI, fun _ _ => rfl⟩
  | succ n ih =>
    intro r hr s hpc hI
    obtain ⟨t, k1, hk1, st, pt, rt, It, mt⟩ := leaf_step hc X hX O hO hOs r (by omega) s hpc hI
    obtain ⟨u, k2, hk2, su, pu, ru, Iu, mu⟩ := ih (r + 1) (by omega) t pt It
    exact ⟨u, k1 + k2, by omega, st.trans su, pu, rt.trans ru (fun _ h => h) (fun _ h => h), Iu, mt.trans mu⟩

theorem leaf_loop_all {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (X : Nat) (hX : X < 2 ^ 81) (O : Nat → Nat) (hO : ∀ r, O r < 512)
    (hOs : ∀ r < 14, O (r + 1) = (O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 51))
    (h16 : s.getReg .x16 = 0x1400#64) (h6 : s.getReg .x6 = BitVec.ofNat 64 (X / 2 ^ leafBit 0))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (O 0)) (h17 : s.getReg .x17 = 0x1470#64) (h30 : s.getReg .x30 = 0x1410#64) :
    ∃ t k, k ≤ 170 ∧ Steps image s k k t ∧ t.pc = p + BitVec.ofNat 64 (4 * 65) ∧ RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x31] s t ∧ LeafInv t X O 14 ∧
      MemEqOutside [(0x1400, 0x1500)] s t := by
  have si := symRun_reloc dlSymInit dlIndInit (CodeAt.sub hc 51 2 (by decide)) s hpc (by simp [Result.obligs, dlSymInit.res, Oblig.all])
  set s1 := dlSymInit.res.st.toState s (dlSymInit.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 51) - 0x1000#64)) with hs1
  have hp1 : s1.pc = p + BitVec.ofNat 64 (4 * 53) := by
    rw [hs1, SymState.toState_pc]; simp only [dlSymInit.res, E.eval]; exact bv_reloc_off p _ _ _ (by decide)
  have hri : RegsPreserved [.x7, .x31] s s1 := SymState.regsPreserved rfl s _
  have hmi : ∀ m, s1.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  obtain ⟨t, k, hk, st, pt, rt, It, mt⟩ := leaf_loop hc X hX O hO hOs 14 0 rfl s1 hp1
    ⟨(hri .x16 (by decide)).trans h16, (hri .x6 (by decide)).trans h6, (hri .x28 (by decide)).trans h28,
     (hri .x17 (by decide)).trans h17, (hri .x30 (by decide)).trans h30,
     by rw [hs1, SymState.toState_getReg]; simp [dlSymInit.res, RegFile.get, E.eval],
     by rw [hs1, SymState.toState_getReg]; simp [dlSymInit.res, RegFile.get, E.eval],
     fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  exact ⟨t, 2 + k, by omega, si.trans st, pt, hri.trans rt (by decide) (fun _ h => h), It, fun m hm => (mt m hm).trans (hmi m)⟩

/-! ### Word numbers of the weighted rounds -/

private def dlK1 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 89).take 3
private def dlK2 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 93).take 3
shrincs_block dlSymK1 := symRun {} dlK1 0x1000#64 50
shrincs_block dlSymK2 := symRun {} dlK2 0x1000#64 50
private theorem dlIndK1 : allPcIndep dlK1 = true := rfl
private theorem dlIndK2 : allPcIndep dlK2 = true := rfl

theorem tab_byte : ∀ k < 255, tabWord (k / 8) / 2 ^ (8 * (k % 8)) % 256 = midTab.getD k 0 ∧ tabWord (k / 8) < 2 ^ 64 := by decide +kernel
theorem r0_tab_byte : ∀ k < 255, r0TabWord (k / 8) / 2 ^ (8 * (k % 8)) % 256 = r0Tab.getD k 0 ∧ r0TabWord (k / 8) < 2 ^ 64 := by decide +kernel
theorem r1_tab_byte : ∀ k < 255, r1TabWord (k / 8) / 2 ^ (8 * (k % 8)) % 256 = r1Tab.getD k 0 ∧ r1TabWord (k / 8) < 2 ^ 64 := by decide +kernel
theorem r14_tab_byte : ∀ k < 255, r14TabWord (k / 8) / 2 ^ (8 * (k % 8)) % 256 = r14Tab.getD k 0 ∧ r14TabWord (k / 8) < 2 ^ 64 := by decide +kernel

theorem tab_byte_mem {s : MachineState} {base : Nat} {tab : List Nat} {tw : Nat → Nat} (hb8 : base % 8 = 0) (hb : base + 256 < 2 ^ 64)
    (hmem : ∀ i < 32, s.getMem (BitVec.ofNat 64 (base + 8 * i)) = BitVec.ofNat 64 (tw i))
    (htb : ∀ k < 255, tw (k / 8) / 2 ^ (8 * (k % 8)) % 256 = tab.getD k 0 ∧ tw (k / 8) < 2 ^ 64) {k : Nat} (hk : k < 255) :
    (s.getByte (BitVec.ofNat 64 (base + k))).zeroExtend 64 = BitVec.ofNat 64 (tab.getD k 0) := by
  have e1 : (BitVec.ofNat 64 base).toNat = base := bv_ofNat_toNat_of_lt (by omega)
  have h1 := getByte_aligned_eq s (BitVec.ofNat 64 base) (by omega) (k / 8) (k % 8) (Nat.mod_lt _ (by decide)) (by omega)
  obtain ⟨t1, t2⟩ := htb k hk
  have t3 : tab.getD k 0 < 256 := t1 ▸ Nat.mod_lt _ (by decide)
  rw [e1, Nat.div_add_mod, bv_ofNat_add, hmem _ (by omega)] at h1
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (lt_trans t3 (by decide)), BitVec.zeroExtend, BitVec.toNat_setWidth, extractByte, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt t2, Nat.mul_comm (k % 8) 8]
  generalize 8 * (k % 8) = z at *
  generalize tw (k / 8) / 2 ^ z = y at *
  omega

theorem mt_byte {s : MachineState} (h : MidTabAt s) {k : Nat} (hk : k < 255) : (s.getByte (BitVec.ofNat 64 (0xfff970 + k))).zeroExtend 64 = BitVec.ofNat 64 (midTab.getD k 0) :=
  tab_byte_mem (by decide) (by decide) h.mid tab_byte hk
theorem r0_byte {s : MachineState} (h : MidTabAt s) {k : Nat} (hk : k < 255) : (s.getByte (BitVec.ofNat 64 (0xffe4f0 + k))).zeroExtend 64 = BitVec.ofNat 64 (r0Tab.getD k 0) :=
  tab_byte_mem (by decide) (by decide) h.r0 r0_tab_byte hk
theorem r1_byte {s : MachineState} (h : MidTabAt s) {k : Nat} (hk : k < 255) : (s.getByte (BitVec.ofNat 64 (0xffe5f0 + k))).zeroExtend 64 = BitVec.ofNat 64 (r1Tab.getD k 0) :=
  tab_byte_mem (by decide) (by decide) h.r1 r1_tab_byte hk
theorem r14_byte {s : MachineState} (h : MidTabAt s) {k : Nat} (hk : k < 255) : (s.getByte (BitVec.ofNat 64 (0xffe6f0 + k))).zeroExtend 64 = BitVec.ofNat 64 (r14Tab.getD k 0) :=
  tab_byte_mem (by decide) (by decide) h.r14 r14_tab_byte hk

/-- The `lbu` of the middle-round loop: from a rank to a plain word number. -/
theorem lbu_mt {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 92)) (hro : MidTabAt s) {k : Nat} (hk : k < 255)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0x1000000)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 93) ∧ RegsPreserved [.x28] s t ∧ t.getReg .x28 = BitVec.ofNat 64 (midTab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x970#12 = BitVec.ofNat 64 (0xfff970 + k) := by
    rw [h28, show signExtend12 0x970#12 = BitVec.ofNat 64 (2 ^ 64 - 1680) from by decide, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have st := Steps.of_lbu (rd := .x28) (rs1 := .x28) (off := 0x970#12) ((CodeAt.fetch_at hc 92 _ rfl s hpc).trans rfl) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
  rw [hA, mt_byte hro hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

theorem MidTabAt.keep {s t : MachineState} (h : MidTabAt s) (hm : ∀ n, 0x2000 ≤ n → n < 2 ^ 64 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n)) : MidTabAt t :=
  ⟨fun i hi => (hm _ (by omega) (by omega)).trans (h.r0 i hi),
   fun i hi => (hm _ (by omega) (by omega)).trans (h.r1 i hi),
   fun i hi => (hm _ (by omega) (by omega)).trans (h.r14 i hi),
   fun i hi => (hm _ (by omega) (by omega)).trans (h.mid i hi)⟩

theorem rk_turn {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (A Q T : Nat) (hA8 : A % 8 = 0) (hA : A < 0x2000) (hE : Q < 0x2000) (hT : T < 2 ^ 64) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * 89)) (hro : MidTabAt s)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 A) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q) (h7 : s.getReg .x7 = 255#64) (htp : s.getReg .x4 = 0x1000000#64) (h6 : s.getReg .x6 = BitVec.ofNat 64 T) :
    ∃ t, Steps image s 7 13 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if A + 8 < Q then 89 else 96) ∧ RegsPreserved [.x6, .x16, .x28] s t ∧ t.getReg .x16 = BitVec.ofNat 64 (A + 8) ∧
      t.getReg .x6 = BitVec.ofNat 64 (T / 255) ∧ t.getMem (BitVec.ofNat 64 A) = BitVec.ofNat 64 (midTab.getD (T % 255) 0) ∧ ∀ m, m ≠ BitVec.ofNat 64 A → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block hc 89 3 rfl (by decide) dlSymK1 dlIndK1 rfl rfl s hpc
  replace r1 : RegsPreserved [.x6, .x28] s t1 := r1 _ rfl
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (T / 255) := by
    rw [← rv64_divu_ofNat T 255 hT (by decide) (by decide), ← h6, ← h7]; exact v1 _
  have e28 : t1.getReg .x28 = BitVec.ofNat 64 (T % 255 + 0x1000000) := by
    rw [← bv_ofNat_add, ← rv64_remu_ofNat T 255 hT (by decide) (by decide), ← h6, ← h7, ← htp]; exact v1 _
  obtain ⟨t2, s2, p2, r2, f28, m2⟩ := lbu_mt hc t1 (p1.trans (bv_reloc_off p _ _ _ (by simp [dlSymK1.res, E.eval]))) (hro.keep fun n _ _ => m1 _) (Nat.mod_lt _ (by decide)) e28
  have r02 : RegsPreserved [.x6, .x28] s t2 := r1.trans r2 (fun _ h => h) (by decide)
  have g16 := (r02 .x16 (by decide)).trans h16
  have g30 := (r02 .x30 (by decide)).trans h30
  have s3 := symRun_reloc dlSymK2 dlIndK2 (CodeAt.sub hc 93 3 (by decide)) t2 p2 (by
    simp only [Result.obligs, dlSymK2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g16]
    lane_acc)
  generalize hq1 : dlSymK2.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 93) - 0x1000#64) = q1 at *
  have e16 : t2.getReg .x16 + 8#64 = BitVec.ofNat 64 (A + 8) := by rw [g16]; exact bv_ofNat_add _ 8
  have r3 : RegsPreserved [.x16] t2 (dlSymK2.res.st.toState t2 q1) := SymState.regsPreserved rfl t2 _
  refine ⟨_, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_, (r02.mono (by decide)).trans r3 (c := [.x6, .x16, .x28]) (fun _ h => h) (by decide), e16, (r3 _ (by decide)).trans ((r2 _ (by decide)).trans e6), ?_, fun m h => ?_⟩
  · rw [SymState.toState_pc, ← hq1]
    simp only [dlSymK2.res, E.eval, BinOp.eval, CmpOp.eval, e16, g30, bv_ult_nat (by omega : A + 8 < 2 ^ 64) (by omega : Q < 2 ^ 64), decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  · have h := read_reg dlSymK2.res.st t2 q1 .x16 0#64 rfl
    rw [BitVec.add_zero, g16] at h
    exact h.trans f28
  · rw [SymState.toState_getMem, memEval_eq_of_ne, m2, m1]
    intro kv hkv
    simp only [dlSymK2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simpa only [Addr.eval, E.eval, g16, BitVec.add_zero] using h

theorem rk_loop {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (Q : Nat) (hE : Q < 0x2000) :
    ∀ n A T, A + 8 * (n + 1) = Q → A % 8 = 0 → T < 2 ^ 64 → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 89) → MidTabAt s → s.getReg .x16 = BitVec.ofNat 64 A → s.getReg .x30 = BitVec.ofNat 64 Q →
      s.getReg .x7 = 255#64 → s.getReg .x4 = 0x1000000#64 → s.getReg .x6 = BitVec.ofNat 64 T →
      ∃ t, Steps image s (7 * (n + 1)) (13 * (n + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 96) ∧ RegsPreserved [.x6, .x16, .x28] s t ∧ t.getReg .x16 = BitVec.ofNat 64 Q ∧
        (∀ j ≤ n, t.getMem (BitVec.ofNat 64 (A + 8 * j)) = BitVec.ofNat 64 (midTab.getD (T / 255 ^ j % 255) 0)) ∧ MemEqOutside [(A, Q)] s t := by
  intro n
  induction n with
  | zero =>
    intro A T hA h8 hT s hpc hro h16 h30 h7 htp h6
    obtain ⟨t, st, pt, rt, e16, e6, w, mt⟩ := rk_turn hc A Q T h8 (by omega) hE hT s hpc hro h16 h30 h7 htp h6
    rw [if_neg (by omega)] at pt
    refine ⟨t, st, pt, rt, by rw [e16, ← hA], fun j hj => ?_, fun m hm => mt m ?_⟩
    · obtain rfl : j = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, w, pow_zero, Nat.div_one]
    · rintro rfl
      have h0 := hm _ (List.mem_singleton_self _)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
  | succ n ih =>
    intro A T hA h8 hT s hpc hro h16 h30 h7 htp h6
    obtain ⟨t, st, pt, rt, e16, e6, w, mt⟩ := rk_turn hc A Q T h8 (by omega) hE hT s hpc hro h16 h30 h7 htp h6
    rw [if_pos (by omega)] at pt
    obtain ⟨u, su, pu, ru, f16, wu, mu⟩ := ih (A + 8) (T / 255) (by omega) (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hT) t pt (hro.keep fun n h1 h2 => mt _ (adr_ne (by omega) (by omega) (by omega))) e16
      ((rt _ (by decide)).trans h30) ((rt _ (by decide)).trans h7) ((rt _ (by decide)).trans htp) e6
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), f16, fun j hj => ?_, fun m hm => ?_⟩
    · cases j with
      | zero =>
        rw [mu, Nat.mul_zero, Nat.add_zero, w, pow_zero, Nat.div_one]
        intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
      | succ j =>
        have h := wu j (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show A + 8 + 8 * j = A + 8 * (j + 1) by omega] at h
        exact h
    · have h0 := hm _ (List.mem_singleton_self _)
      simp only at h0
      rw [mu, mt]
      · rintro rfl
        rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
      · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega

private def dfA0 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 65).take 9
private def dfA1 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 75).take 4
private def dfA2 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 80).take 3
private def dfA3 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 84).take 1
private def dfB : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 85).take 4
private def dfC : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 96).take 3
shrincs_block dfSymA0 := symRun {} dfA0 0x1000#64 50
shrincs_block dfSymA1 := symRun {} dfA1 0x1000#64 50
shrincs_block dfSymA2 := symRun {} dfA2 0x1000#64 50
shrincs_block dfSymA3 := symRun {} dfA3 0x1000#64 50
shrincs_block dfSymB := symRun {} dfB 0x1000#64 50
shrincs_block dfSymC := symRun {} dfC 0x1000#64 50
private theorem dfIndA0 : allPcIndep dfA0 = true := rfl
private theorem dfIndA1 : allPcIndep dfA1 = true := rfl
private theorem dfIndA2 : allPcIndep dfA2 = true := rfl
private theorem dfIndA3 : allPcIndep dfA3 = true := rfl
private theorem dfIndB : allPcIndep dfB = true := rfl
private theorem dfIndC : allPcIndep dfC = true := rfl

private theorem lbu_r0 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 74)) (hro : MidTabAt s) {k : Nat} (hk : k < 255)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0xffe000)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 75) ∧ RegsPreserved [.x28] s t ∧ t.getReg .x28 = BitVec.ofNat 64 (r0Tab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x4f0#12 = BitVec.ofNat 64 (0xffe4f0 + k) := by
    rw [h28, show signExtend12 0x4f0#12 = BitVec.ofNat 64 0x4f0 from by decide, bv_ofNat_add]; congr 1; omega
  have st := Steps.of_lbu (rd := .x28) (rs1 := .x28) (off := 0x4f0#12) ((CodeAt.fetch_at hc 74 _ rfl s hpc).trans rfl) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
  rw [hA, r0_byte hro hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

private theorem lbu_r1 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 79)) (hro : MidTabAt s) {k : Nat} (hk : k < 255)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0xffe000)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 80) ∧ RegsPreserved [.x28] s t ∧ t.getReg .x28 = BitVec.ofNat 64 (r1Tab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x5f0#12 = BitVec.ofNat 64 (0xffe5f0 + k) := by
    rw [h28, show signExtend12 0x5f0#12 = BitVec.ofNat 64 0x5f0 from by decide, bv_ofNat_add]; congr 1; omega
  have st := Steps.of_lbu (rd := .x28) (rs1 := .x28) (off := 0x5f0#12) ((CodeAt.fetch_at hc 79 _ rfl s hpc).trans rfl) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
  rw [hA, r1_byte hro hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

private theorem lbu_r14 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 83)) (hro : MidTabAt s) {k : Nat} (hk : k < 255)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0xffe000)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 84) ∧ RegsPreserved [.x28] s t ∧ t.getReg .x28 = BitVec.ofNat 64 (r14Tab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x6f0#12 = BitVec.ofNat 64 (0xffe6f0 + k) := by
    rw [h28, show signExtend12 0x6f0#12 = BitVec.ofNat 64 0x6f0 from by decide, bv_ofNat_add]; congr 1; omega
  have st := Steps.of_lbu (rd := .x28) (rs1 := .x28) (off := 0x6f0#12) ((CodeAt.fetch_at hc 83 _ rfl s hpc).trans rfl) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
  rw [hA, r14_byte hro hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

/-- Last leaf and owner, and the weighted word numbers of rounds 0, 1 and 14. -/
theorem df_mid {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 65)) (hgp : s.getReg .x3 = 0x1000#64) (hro : MidTabAt s) (F : Nat) (hF : F < 2 ^ 64)
    (h16 : s.getReg .x16 = 0x1470#64) (h10 : s.getReg .x10 = BitVec.ofNat 64 F) :
    ∃ t, Steps image s 20 38 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 85) ∧ RegsPreserved [.x6, .x7, .x28, .x29] s t ∧ t.getReg .x7 = 255#64 ∧
      t.getMem 0x1470#64 = s.getReg .x6 ∧ t.getMem 0x14f0#64 = s.getReg .x28 ∧ t.getMem 0x1500#64 = BitVec.ofNat 64 (r0Tab.getD (F / 5265 % 255) 0) ∧
      t.getMem 0x1508#64 = BitVec.ofNat 64 (r1Tab.getD (F / 5265 / 255 % 255) 0) ∧ t.getMem 0x1570#64 = BitVec.ofNat 64 (r14Tab.getD (F / 5265 / 255 / 255 % 255) 0) ∧
      MemEqOutside [(0x1470, 0x1478), (0x14f0, 0x1510), (0x1570, 0x1578)] s t := by
  have s1 := symRun_reloc dfSymA0 dfIndA0 (CodeAt.sub hc 65 9 (by decide)) s hpc (by
    simp only [Result.obligs, dfSymA0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]; decide)
  generalize hq1 : dfSymA0.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 65) - 0x1000#64) = q1 at *
  have p1 : (dfSymA0.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 74) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymA0.res, E.eval]))
  have r1 : RegsPreserved [.x6, .x7, .x28, .x29] s (dfSymA0.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1470, 0x1478), (0x14f0, 0x1510), (0x1570, 0x1578)] s (dfSymA0.res.st.toState s q1) := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [dfSymA0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16] <;> lane_ne
  have w14 : (dfSymA0.res.st.toState s q1).getMem 0x1470#64 = s.getReg .x6 := by
    have h := read_reg dfSymA0.res.st s q1 .x16 0#64 rfl; rw [h16, BitVec.add_zero] at h; exact h
  have o14 : (dfSymA0.res.st.toState s q1).getMem 0x14f0#64 = s.getReg .x28 := by
    have h := read_reg dfSymA0.res.st s q1 .x16 128#64 rfl; rw [h16] at h; exact h
  have e1 : rv64_divu (s.getReg .x10) 5265#64 = BitVec.ofNat 64 (F / 5265) := by rw [h10]; exact rv64_divu_ofNat _ _ hF (by decide) (by decide)
  have e2 : rv64_divu (rv64_divu (s.getReg .x10) 5265#64) 255#64 = BitVec.ofNat 64 (F / 5265 / 255) := by rw [e1]; exact rv64_divu_ofNat _ _ (by omega) (by decide) (by decide)
  have g1 : rv64_remu (rv64_divu (s.getReg .x10) 5265#64) 255#64 = BitVec.ofNat 64 (F / 5265 % 255) := by rw [e1]; exact rv64_remu_ofNat _ _ (by omega) (by decide) (by decide)
  have t1_6 : (dfSymA0.res.st.toState s q1).getReg .x6 = BitVec.ofNat 64 (F / 5265 / 255) := by
    simpa only [SymState.toState_getReg, dfSymA0.res, RegFile.get, E.eval, BinOp.eval, hgp, show (0x1000#64 + 1169#64 : Word) = 5265#64 from rfl] using e2
  have t1_7 : (dfSymA0.res.st.toState s q1).getReg .x7 = 255#64 := rfl
  have t1_29 : (dfSymA0.res.st.toState s q1).getReg .x29 = 0xffe000#64 := rfl
  have t1_28 : (dfSymA0.res.st.toState s q1).getReg .x28 = BitVec.ofNat 64 (F / 5265 % 255 + 0xffe000) := by
    have : (dfSymA0.res.st.toState s q1).getReg .x28 = rv64_remu (rv64_divu (s.getReg .x10) 5265#64) 255#64 + 0xffe000#64 := by simp only [SymState.toState_getReg, dfSymA0.res, RegFile.get, E.eval, BinOp.eval, hgp, show (0x1000#64 + 1169#64 : Word) = 5265#64 from rfl]
    rw [this, g1, bv_ofNat_add]
  generalize dfSymA0.res.st.toState s q1 = t1 at *
  have hro1 : MidTabAt t1 := hro.keep fun n h1 h2 => m1 _ fun r hr => by
    rw [bv_ofNat_toNat_of_lt h2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp only <;> omega
  obtain ⟨t2, s2, p2, r2, t2_28, m2⟩ := lbu_r0 hc t1 p1 hro1 (Nat.mod_lt _ (by decide)) t1_28
  have t2_16 : t2.getReg .x16 = 0x1470#64 := (r2 .x16 (by decide)).trans ((r1 .x16 (by decide)).trans h16)
  have t2_6 : t2.getReg .x6 = BitVec.ofNat 64 (F / 5265 / 255) := (r2 .x6 (by decide)).trans t1_6
  have t2_7 : t2.getReg .x7 = 255#64 := (r2 .x7 (by decide)).trans t1_7
  have t2_29 : t2.getReg .x29 = 0xffe000#64 := (r2 .x29 (by decide)).trans t1_29
  have s3 := symRun_reloc dfSymA1 dfIndA1 (CodeAt.sub hc 75 4 (by decide)) t2 p2 (by
    simp only [Result.obligs, dfSymA1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t2_16]; decide)
  generalize hq3 : dfSymA1.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 75) - 0x1000#64) = q3 at *
  have p3 : (dfSymA1.res.st.toState t2 q3).pc = p + BitVec.ofNat 64 (4 * 79) := hq3.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymA1.res, E.eval]))
  have r3 : RegsPreserved [.x6, .x28] t2 (dfSymA1.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 : ∀ m, m ≠ 0x1500#64 → (dfSymA1.res.st.toState t2 q3).getMem m = t2.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [dfSymA1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    simpa only [Addr.eval, E.eval, t2_16, show (5232#64 + 144#64 : Word) = 5376#64 from rfl] using hm
  have k0 : (dfSymA1.res.st.toState t2 q3).getMem 0x1500#64 = BitVec.ofNat 64 (r0Tab.getD (F / 5265 % 255) 0) := by
    have h := read_reg dfSymA1.res.st t2 q3 .x16 144#64 rfl; rw [t2_16] at h; exact h.trans t2_28
  have t3_6 : (dfSymA1.res.st.toState t2 q3).getReg .x6 = BitVec.ofNat 64 (F / 5265 / 255 / 255) := by
    have : (dfSymA1.res.st.toState t2 q3).getReg .x6 = rv64_divu (t2.getReg .x6) (t2.getReg .x7) := rfl
    rw [this, t2_6, t2_7]; exact rv64_divu_ofNat _ _ (by omega) (by decide) (by decide)
  have t3_28 : (dfSymA1.res.st.toState t2 q3).getReg .x28 = BitVec.ofNat 64 (F / 5265 / 255 % 255 + 0xffe000) := by
    have : (dfSymA1.res.st.toState t2 q3).getReg .x28 = rv64_remu (t2.getReg .x6) (t2.getReg .x7) + t2.getReg .x29 := rfl
    rw [this, t2_6, t2_7, t2_29, rv64_remu_ofNat _ _ (by omega) (by decide) (by decide), bv_ofNat_add]
  generalize dfSymA1.res.st.toState t2 q3 = t3 at *
  have hro3 : MidTabAt t3 := hro1.keep fun n h1 h2 => (m3 _ (adr_ne (by omega) (by decide) (by omega))).trans (m2 _)
  obtain ⟨t4, s4, p4, r4, t4_28, m4⟩ := lbu_r1 hc t3 p3 hro3 (Nat.mod_lt _ (by decide)) t3_28
  have t4_16 : t4.getReg .x16 = 0x1470#64 := (r4 .x16 (by decide)).trans ((r3 .x16 (by decide)).trans t2_16)
  have t4_6 : t4.getReg .x6 = BitVec.ofNat 64 (F / 5265 / 255 / 255) := (r4 .x6 (by decide)).trans t3_6
  have t4_7 : t4.getReg .x7 = 255#64 := (r4 .x7 (by decide)).trans ((r3 .x7 (by decide)).trans t2_7)
  have t4_29 : t4.getReg .x29 = 0xffe000#64 := (r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans t2_29)
  have s5 := symRun_reloc dfSymA2 dfIndA2 (CodeAt.sub hc 80 3 (by decide)) t4 p4 (by
    simp only [Result.obligs, dfSymA2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t4_16]; decide)
  generalize hq5 : dfSymA2.res.pc.eval t4 + (p + BitVec.ofNat 64 (4 * 80) - 0x1000#64) = q5 at *
  have p5 : (dfSymA2.res.st.toState t4 q5).pc = p + BitVec.ofNat 64 (4 * 83) := hq5.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymA2.res, E.eval]))
  have r5 : RegsPreserved [.x28] t4 (dfSymA2.res.st.toState t4 q5) := SymState.regsPreserved rfl t4 _
  have m5 : ∀ m, m ≠ 0x1508#64 → (dfSymA2.res.st.toState t4 q5).getMem m = t4.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [dfSymA2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    simpa only [Addr.eval, E.eval, t4_16, show (5232#64 + 152#64 : Word) = 5384#64 from rfl] using hm
  have k1 : (dfSymA2.res.st.toState t4 q5).getMem 0x1508#64 = BitVec.ofNat 64 (r1Tab.getD (F / 5265 / 255 % 255) 0) := by
    have h := read_reg dfSymA2.res.st t4 q5 .x16 152#64 rfl; rw [t4_16] at h; exact h.trans t4_28
  have t5_28 : (dfSymA2.res.st.toState t4 q5).getReg .x28 = BitVec.ofNat 64 (F / 5265 / 255 / 255 % 255 + 0xffe000) := by
    have : (dfSymA2.res.st.toState t4 q5).getReg .x28 = rv64_remu (t4.getReg .x6) (t4.getReg .x7) + t4.getReg .x29 := rfl
    rw [this, t4_6, t4_7, t4_29, rv64_remu_ofNat _ _ (by omega) (by decide) (by decide), bv_ofNat_add]
  generalize dfSymA2.res.st.toState t4 q5 = t5 at *
  have hro5 : MidTabAt t5 := hro3.keep fun n h1 h2 => (m5 _ (adr_ne (by omega) (by decide) (by omega))).trans (m4 _)
  obtain ⟨t6, s6, p6, r6, t6_28, m6⟩ := lbu_r14 hc t5 p5 hro5 (Nat.mod_lt _ (by decide)) t5_28
  have t6_16 : t6.getReg .x16 = 0x1470#64 := (r6 .x16 (by decide)).trans ((r5 .x16 (by decide)).trans t4_16)
  have s7 := symRun_reloc dfSymA3 dfIndA3 (CodeAt.sub hc 84 1 (by decide)) t6 p6 (by
    simp only [Result.obligs, dfSymA3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t6_16]; decide)
  generalize hq7 : dfSymA3.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 84) - 0x1000#64) = q7 at *
  have p7 : (dfSymA3.res.st.toState t6 q7).pc = p + BitVec.ofNat 64 (4 * 85) := hq7.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymA3.res, E.eval]))
  have r7 : RegsPreserved [] t6 (dfSymA3.res.st.toState t6 q7) := SymState.regsPreserved rfl t6 _
  have m7 : ∀ m, m ≠ 0x1570#64 → (dfSymA3.res.st.toState t6 q7).getMem m = t6.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [dfSymA3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    simpa only [Addr.eval, E.eval, t6_16, show (5232#64 + 256#64 : Word) = 5488#64 from rfl] using hm
  have k14 : (dfSymA3.res.st.toState t6 q7).getMem 0x1570#64 = BitVec.ofNat 64 (r14Tab.getD (F / 5265 / 255 / 255 % 255) 0) := by
    have h := read_reg dfSymA3.res.st t6 q7 .x16 256#64 rfl; rw [t6_16] at h; exact h.trans t6_28
  generalize dfSymA3.res.st.toState t6 q7 = t7 at *
  have r07 : RegsPreserved [.x6, .x7, .x28, .x29] s t7 :=
    (((((r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)).trans r6 (fun _ h => h) (by decide)).trans r7 (fun _ h => h) (by decide)
  refine ⟨t7, ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).of_eq rfl rfl, p7, r07,
    (r7 .x7 (by decide)).trans ((r6 .x7 (by decide)).trans ((r5 .x7 (by decide)).trans t4_7)),
    (m7 _ (by decide)).trans ((m6 _).trans ((m5 _ (by decide)).trans ((m4 _).trans ((m3 _ (by decide)).trans ((m2 _).trans w14))))),
    (m7 _ (by decide)).trans ((m6 _).trans ((m5 _ (by decide)).trans ((m4 _).trans ((m3 _ (by decide)).trans ((m2 _).trans o14))))),
    (m7 _ (by decide)).trans ((m6 _).trans ((m5 _ (by decide)).trans ((m4 _).trans k0))),
    (m7 _ (by decide)).trans ((m6 _).trans k1), k14, fun m hm => ?_⟩
  have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only at h2 h3
  rw [m7 m (by rintro rfl; simp at h3), m6 m, m5 m (by rintro rfl; simp at h2), m4 m, m3 m (by rintro rfl; simp at h2), m2 m, m1 m hm]

/-- The word numbers of rounds 2 to 13, and the return. One loop runs twice. -/
theorem df_words {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 85)) (a : BitVec 256) (hro : MidTabAt s)
    (htp : s.getReg .x4 = 0x1000000#64) (h7 : s.getReg .x7 = 255#64) (h16 : s.getReg .x16 = 0x1470#64)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (dw a 2)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 3)) :
    ∃ t, Steps image s 95 167 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x16, .x28, .x30, .x31] s t ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1510 + 8 * j)) = BitVec.ofNat 64 (midTab.getD (dgF2 a / 255 ^ j % 255) 0)) ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1540 + 8 * j)) = BitVec.ofNat 64 (midTab.getD (dgF3 a / 255 ^ j % 255) 0)) ∧ MemEqOutside [(0x1510, 0x1570)] s t := by
  obtain ⟨-, f2, f3, -⟩ := dg_fields a
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block hc 85 4 rfl (by decide) dfSymB dfIndB rfl rfl s hpc
  replace r1 : RegsPreserved [.x6, .x16, .x30, .x31] s t1 := r1 _ rfl
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (dgF2 a) := by
    have e : t1.getReg .x6 = s.getReg .x14 >>> 2 := v1 _
    rw [e, h14, shr_nat 2 l2, f2]
  have e16a : t1.getReg .x16 = 0x1510#64 := by
    have e : t1.getReg .x16 = s.getReg .x16 + 160#64 := v1 _
    rw [e, h16]; rfl
  have e30 : t1.getReg .x30 = 0x1540#64 := by
    rw [v1 .x30]; simp only [dfSymB.res, RegFile.get, E.eval, BinOp.eval, h16]; decide
  have e31 : t1.getReg .x31 = 0x1570#64 := by
    rw [v1 .x31]; simp only [dfSymB.res, RegFile.get, E.eval, BinOp.eval, h16]; decide
  have e7 : t1.getReg .x7 = 255#64 := (r1 .x7 (by decide)).trans h7
  have e29 : t1.getReg .x4 = 0x1000000#64 := (r1 .x4 (by decide)).trans htp
  have o1 : MidTabAt t1 := hro.keep fun n _ _ => m1 _
  obtain ⟨t2, s2, p2, r2, e16, w2, m2⟩ := rk_loop hc 0x1540 (by decide) 5 0x1510 _ rfl rfl (by rw [f2]; omega) t1 (p1.trans (bv_reloc_off p _ _ _ (by simp [dfSymB.res, E.eval]))) o1
    e16a e30 e7 e29 e6
  have e15 : t2.getReg .x15 = BitVec.ofNat 64 (dw a 3) := (r2 .x15 (by decide)).trans ((r1 .x15 (by decide)).trans h15)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 96 3 rfl (by decide) dfSymC dfIndC rfl rfl t2 p2
  replace r3 : RegsPreserved [.x6, .x30] t2 t3 := r3 _ rfl
  have f6 : t3.getReg .x6 = BitVec.ofNat 64 (dgF3 a) := by
    have e : t3.getReg .x6 = t2.getReg .x15 >>> 1 := v3 _
    rw [e, e15, shr_nat 1 l3, f3]
  have f30 : t3.getReg .x30 = 0x1570#64 := by
    have e : t3.getReg .x30 = t2.getReg .x30 + 48#64 := v3 _
    rw [e, r2 _ (by decide), e30]; rfl
  have q3 : t3.pc = p + BitVec.ofNat 64 (4 * 89) := by
    rw [p3]; simp only [dfSymC.res, E.eval, CmpOp.eval, e16, (r2 .x31 (by decide)).trans e31]
    exact bv_reloc_off p _ _ _ (by decide)
  have o3 : MidTabAt t3 := o1.keep fun n h1 h2 => (m3 _).trans (m2 _ fun r hr => by rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt h2]; right; simp only; omega)
  obtain ⟨t4, s4, p4, r4, f16, w4, m4⟩ := rk_loop hc 0x1570 (by decide) 5 0x1540 _ rfl rfl (by rw [f3]; omega) t3 q3 o3
    ((r3 _ (by decide)).trans e16) f30 ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans e7)) ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans e29)) f6
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := plain_block hc 96 3 rfl (by decide) dfSymC dfIndC rfl rfl t4 p4
  replace r5 : RegsPreserved [.x6, .x30] t4 t5 := r5 _ rfl
  have q5 : t5.pc = p + BitVec.ofNat 64 (4 * 99) := by
    rw [p5]; simp only [dfSymC.res, E.eval, CmpOp.eval, f16, (r4 .x31 (by decide)).trans ((r3 .x31 (by decide)).trans ((r2 .x31 (by decide)).trans e31))]
    exact bv_reloc_off p _ _ _ (by decide)
  have r15 : RegsPreserved [.x6, .x16, .x28, .x30, .x31] s t5 := (((r1.trans r2 (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)
  refine ⟨_, (((((s1.trans s2).trans s3).trans s4).trans s5).trans (Steps.of_ret hc 99 rfl t5 q5)).of_eq rfl rfl, ?_, fun r h => MachineState.getReg_setPC.trans (r15 r h), fun j hj => ?_, fun j hj => (m5 _).trans (w4 j (by omega)), fun m hm => ?_⟩
  · change t5.getReg .x1 &&& ~~~1#64 = _
    rw [r15 _ (by decide)]
  · refine Eq.trans ?_ (w2 j (by omega))
    refine (m5 _).trans ((m4 _ fun r hr => ?_).trans (m3 _))
    rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
  · have h0 := hm _ (List.mem_singleton_self _)
    simp only at h0
    refine (m5 m).trans (((m4 m fun r hr => ?_).trans (m3 m)).trans ((m2 m fun r hr => ?_).trans (m1 m))) <;> (rw [List.mem_singleton.1 hr]; simp only; omega)

theorem owner_lt (U : Nat) (hU : U ≤ 512) (hU0 : 0 < U) (c : Choice) : ∀ r, owner U c r < 512
  | 0 => lt_of_lt_of_le (Nat.mod_lt _ hU0) hU
  | r + 1 => by rw [owner]; split_ifs; exacts [Nat.mod_lt _ (by decide), by decide]

/-- Word numbers of a digest. -/
theorem wd_val (a : BitVec 256) : word p60 a 0 = dgF1 a / 5265 ∧ word p60 a 1 = dgF1 a / 5265 / 255 ∧ word p60 a 14 = dgF1 a / 5265 / 255 / 255 ∧
    (∀ j < 6, word p60 a (2 + j) = dgF2 a / 255 ^ j) ∧ ∀ j < 6, word p60 a (8 + j) = dgF3 a / 255 ^ j := by
  refine ⟨rfl, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [Nat.div_div_eq_div_mul]; rfl
  · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; rfl
  · rw [word, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; rfl
  · rw [word, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; rfl

theorem decodeHmsgFields_run {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (a : BitVec 256) (gd : Good p60) (carry : Nat) (hout : HoutAt s a) (hro : MidTabAt s) (hgd : dec ok60 a = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 500 ∧ cyc ≤ 600 ∧ Steps image s k cyc t ∧ Ret s t leafClob digestRange ∧ DigestInMem t gd := by
  obtain rfl : gd = ⟨dgPos a, dgChoice a⟩ := by
    rw [dec] at hgd
    split_ifs at hgd
    exact (Prod.mk.inj (Option.some.inj hgd)).1.symm
  obtain ⟨f1, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have hX : dgRaw a < 2 ^ 81 := by omega
  have hu : (dgPos a).uLog ≤ 6 := by simp only [Pos.uLog, Pos.sh, shallow]; split_ifs <;> omega
  have hU : (dgPos a).U ≤ 512 ∧ 0 < (dgPos a).U := ⟨le_trans (Nat.pow_le_pow_right (by decide) hu) (by decide), by unfold Pos.U; positivity⟩
  -- owners
  have hO := owner_lt (dgPos a).U hU.1 hU.2 (dgChoice a)
  have hO0 : owner (dgPos a).U (dgChoice a) 0 = dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog := by
    have e : dgRaw a / 2 ^ 29 = dw a 0 / 2 ^ 29 + 64 * (dgRaw a / 2 ^ 64 * 2 ^ 29) := by omega
    change dgRaw a / 2 ^ 29 % 64 % 2 ^ (dgPos a).uLog = _
    rw [e, Nat.add_mul_mod_self_left]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hu)
  have hOs : ∀ r < 14, owner (dgPos a).U (dgChoice a) (r + 1) = (owner (dgPos a).U (dgChoice a) r * 2 ^ roundL r + dgRaw a / 2 ^ leafBit r % 2 ^ roundL r) % 512 := fun r hr => by
    rw [owner, dif_pos (by omega), ← leaf_val a (by omega : r < 15), Choice.leaf, dif_pos (by omega)]; rfl
  obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, r1, m1, g14, g15, g10, g16, g7⟩ := dh_lf1 hc s hpc hgp a hout
  have gp1 : t1.getReg .x3 = 0x1000#64 := (r1 .x3 (by decide)).trans hgp
  have hout1 : HoutAt t1 a := fun i hi => (m1 _).trans (hout i hi)
  obtain ⟨t2, s2, p2, r2, m2, H2, e6, e28, w2_14, w3_15, e16, e17, e30⟩ := dh_store hc t1 p1 a hout1 gp1 g14 g15 g16 g7 ((r1 _ (by decide)).trans ha3) ((r1 _ (by decide)).trans ha2)
  obtain ⟨t3, k3, hk3, s3, p3, r3, I3, m3⟩ := leaf_loop_all hc (dgRaw a) hX _ hO hOs t2 p2 e16 e6 (by rw [e28, hO0]) e17 e30
  have hro3 : MidTabAt t3 := hro.keep fun n h1 h2 => by
    rw [m3, m2, m1] <;> intro r hr <;> rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt h2] <;> simp only <;> omega
  obtain ⟨t4, s4, p4, r4, h7, w14, o14, k0, k1', k14, m4⟩ := df_mid hc t3 p3 ((r3 .x3 (by decide)).trans ((r2 .x3 (by decide)).trans gp1)) hro3 (dgF1 a) (by rw [f1]; omega) I3.x16 (by rw [r3 _ (by decide), r2 _ (by decide), g10])
  have M4 : MemEqOutside [(0x10e0, 0x1120), (0x1400, 0x1578)] s t4 := fun m hm => by
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [m4 m, m3 m, m2 m, m1 m] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
  obtain ⟨t5, s5, p5, r5, w5, w6, m5⟩ := df_words hc t4 p4 a (hro.keep fun n h1 h2 => M4 _ fun r hr => by
    rw [bv_ofNat_toNat_of_lt h2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only <;> omega) ((r4 .x4 (by decide)).trans ((r3 .x4 (by decide)).trans ((r2 .x4 (by decide)).trans ((r1 .x4 (by decide)).trans htp)))) h7 ((r4 _ (by decide)).trans I3.x16) ((r4 .x14 (by decide)).trans ((r3 .x14 (by decide)).trans w2_14)) ((r4 .x15 (by decide)).trans ((r3 .x15 (by decide)).trans w3_15))
  have r04 : RegsPreserved leafClob s t4 := ((r1.trans r2 (c := leafClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have r05 : RegsPreserved leafClob s t5 := r04.trans r5 (fun _ h => h) (by decide)
  -- words below the loops are kept to the end
  have low : ∀ n < 0x1400, t5.getMem (BitVec.ofNat 64 n) = t2.getMem (BitVec.ofNat 64 n) := fun n hn => by
    rw [m5, m4, m3] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have mid : ∀ n, 0x1400 ≤ n → n < 0x1510 → n < 0x1470 ∨ 0x1478 ≤ n ∧ n < 0x14f0 → t5.getMem (BitVec.ofNat 64 n) = t3.getMem (BitVec.ofNat 64 n) := fun n h1 h2 h3 => by
    rw [m5, m4] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have hi : ∀ m : Word, m.toNat < 0x1510 ∨ 0x1570 ≤ m.toNat → t5.getMem m = t4.getMem m := fun m h => m5 m fun r hr => by rw [List.mem_singleton.1 hr]; exact h
  obtain ⟨q0, q1, q14, q2, q3⟩ := wd_val a
  refine ⟨t5, _, _, ?_, ?_, (((s1.trans s2).trans s3).trans s4).trans s5, ⟨by rw [p5, r04 _ (by decide)], r05, fun m hm => ?_⟩, ?_⟩
  · omega
  · omega
  · exact (hi m (by have h := hm (0x1400, 0x1578) (by simp [digestRange]); simp only at h; omega)).trans (M4 m hm)
  refine ⟨(low 0x10e0 (by decide)).trans H2.pos, fun l hl => ?_, ?_, (low 0x1118 (by decide)).trans H2.uLog, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [low _ (by omega)]
    exact H2.leaf l hl
  · exact ((low 0x1110 (by decide)).trans H2.own0).trans (by rw [← hO0]; rfl)
  · rw [leaf_val a hr]
    by_cases h : r = 14
    · subst h
      refine ((hi 0x1470#64 (by decide)).trans w14).trans (I3.x6.trans (congrArg _ ?_))
      rw [show leafBit 14 = 79 from rfl, show roundL 14 = 2 from rfl]; omega
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.leaf r (by omega)
  · rw [Good.owner]
    by_cases h : r = 14
    · subst h
      exact ((hi 0x14f0#64 (by decide)).trans o14).trans I3.x28
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.own r (by omega)
  · obtain ⟨r, hr⟩ := r
    change t5.getMem (BitVec.ofNat 64 (0x1500 + 8 * r)) = BitVec.ofNat 64 (plainNo r (word p60 a r % roundN r))
    rcases (show r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r < 8) ∨ (8 ≤ r ∧ r < 14) ∨ r = 14 by omega) with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
    · rw [plainNo, if_pos rfl, q0, show roundN 0 = 255 from rfl]; exact (hi 0x1500#64 (by decide)).trans k0
    · rw [plainNo, if_neg (by decide), if_pos rfl, q1, show roundN 1 = 255 from rfl]; exact (hi 0x1508#64 (by decide)).trans k1'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [plainNo, if_neg (by omega), if_neg (by omega), if_pos (by omega), q2 j (by omega), show roundN (2 + j) = 255 from rfl, ← w5 j (by omega)]; congr 2; omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [plainNo, if_neg (by omega), if_neg (by omega), if_pos (by omega), q3 j (by omega), show roundN (8 + j) = 255 from rfl, ← w6 j (by omega)]; congr 2; omega
    · rw [plainNo, if_neg (by decide), if_neg (by decide), if_neg (by decide), q14, show roundN 14 = 255 from rfl]; exact (hi 0x1570#64 (by decide)).trans k14

end ShrincsGolfCandidate.CodeW.Dig.M
