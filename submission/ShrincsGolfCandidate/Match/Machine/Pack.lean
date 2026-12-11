import ShrincsGolfCandidate.Match.Machine.PackBody
import ShrincsGolfCandidate.Match.Machine.SgSave

/-! # `pack_sig`: bit string, remainders, salt, limbs to bytes, prologue and return (`CODE_pack_sig[137..244]`) -/

namespace ShrincsGolfCandidate.S2769.Machine.PackP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bind2
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Machine.PathP (sh_lt)

/-! ### Bits of the encoding -/

theorem ofNat_bit (x : Nat) {k : Nat} (h : k < 64) : (BitVec.ofNat 64 x).getLsbD k = x.testBit k := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true h, Bool.true_and]
theorem enc_rem (p : ParsedSig) {c k : Nat} (hc : c < 4) (hk : k < 104) : (encodeSig p).getLsbD (8 * (2510 + 13 * c) + k) = (p.carried c).testBit k := by
  obtain ⟨o1, o2, o3, o4, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show (8 * (2510 + 13 * c) + k - OFF_CARRY) / 104 = c by omega,
    show (8 * (2510 + 13 * c) + k - OFF_CARRY) % 104 = k by omega]
theorem enc_topbit (p : ParsedSig) {k : Nat} (hk : k < 80) : (encodeSig p).getLsbD (8 * 2562 + k) = p.authTopRem.testBit k := by
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 8 * 2562 + k - OFF_TOP = k by omega]
theorem enc_saltbit (p : ParsedSig) {k : Nat} (hk : k < 88) : (encodeSig p).getLsbD (8 * 2572 + k) = p.r.getLsbD k := by
  obtain ⟨o1, o2, o3, o4, o5, o6, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 8 * 2572 + k - OFF_SALT = k by omega]
theorem enc_midbit (p : ParsedSig) {k : Nat} (hk : k < 128) : (encodeSig p).getLsbD (8 * 2583 + k) = (p.chainLike k).getLsbD 120 := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 8 * 2583 + k - OFF_MID = k by omega]

/-- A block of `1` instruction (`ld a1, ...`) then `jal ra, store8`. Only the first `m'` bytes count. -/
theorem store1_8' (p : ParsedSig) {idx fuel : Nat} {r : Result} (hrun : symRun {} (cut idx 1) (PK idx) fuel = some r) (hlen : idx + 1 ≤ 174) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx + 1]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = PK idx) (ho : r.obligs s) (hst : r.steps = 1 ∧ r.cycles = 1) (hp : (r.toState s).pc = PK (idx + 1))
    (hrg : regFilePreserved [.x11] r.st.regs = true) (hm0 : ∀ a, (r.toState s).getMem a = s.getMem a) (n m' : Nat) (hm' : m' ≤ 8) (val : Word)
    (hx8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 n) (h11 : (r.toState s).getReg .x11 = val)
    (hn : n + 8 ≤ 2762) (hsig : SigBytesAt s p n) (hbits : ∀ k < 8 * m', (encodeSig p).getLsbD (8 * n + k) = val.getLsbD k) :
    ∃ t, Steps signImage s 37 37 t ∧ t.pc = PK (idx + 2) ∧ t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (n + 8) ∧
      RegsPreserved (.x8 :: callerClob) s t ∧ MemEqOutside [(0x50, 0xb28)] s t ∧ SigBytesAt t p (n + m') := by
  have r1 := blk hrun hlen s hpc ho
  have g1 : RegsPreserved [.x11] s (r.toState s) := SymState.regsPreserved hrg s _
  obtain ⟨t, r2, p2, t8, g2, m2, b2⟩ := ps_store8' p (idx + 1) w imm hw hdec htgt _ hp n m' hm' val hn ((g1 .x8 (by decide)).trans hx8) h11 (hsig.memEq hm0) hbits
  exact ⟨t, Steps.of_eq (r1.trans r2) (by omega) (by omega), p2, t8, (g1.pcWeaken (by decide)).pcComp g2, fun a ha => (m2 a ha).trans (hm0 a), b2⟩

theorem store1_8 (p : ParsedSig) {idx fuel : Nat} {r : Result} (hrun : symRun {} (cut idx 1) (PK idx) fuel = some r) (hlen : idx + 1 ≤ 174) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx + 1]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = PK idx) (ho : r.obligs s) (hst : r.steps = 1 ∧ r.cycles = 1) (hp : (r.toState s).pc = PK (idx + 1))
    (hrg : regFilePreserved [.x11] r.st.regs = true) (hm0 : ∀ a, (r.toState s).getMem a = s.getMem a) (n : Nat) (val : Word)
    (hx8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 n) (h11 : (r.toState s).getReg .x11 = val)
    (hn : n + 8 ≤ 2758) (hsig : SigBytesAt s p n) (hbits : ∀ k < 64, (encodeSig p).getLsbD (8 * n + k) = val.getLsbD k) :
    ∃ t, Steps signImage s 37 37 t ∧ t.pc = PK (idx + 2) ∧ t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (n + 8) ∧
      RegsPreserved (.x8 :: callerClob) s t ∧ MemEqOutside [(0x50, 0xb28)] s t ∧ SigBytesAt t p (n + 8) :=
  store1_8' p hrun hlen w imm hw hdec htgt s hpc ho hst hp hrg hm0 n 8 le_rfl val hx8 h11 (by omega) hsig hbits

/-- Two instructions (`ld a1, ...; li a2, m`) then `jal ra, store_le`. -/
theorem store2 (p : ParsedSig) {idx fuel : Nat} {r : Result} (hrun : symRun {} (cut idx 2) (PK idx) fuel = some r) (hlen : idx + 2 ≤ 174) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx + 2]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 2)) + signExtend21 imm = SG_PC_store_le_bytes + 4#64)
    (s : MachineState) (hpc : s.pc = PK idx) (ho : r.obligs s) (hst : r.steps = 2 ∧ r.cycles = 2) (hp : (r.toState s).pc = PK (idx + 2))
    (hrg : regFilePreserved [.x11, .x12] r.st.regs = true) (hm0 : ∀ a, (r.toState s).getMem a = s.getMem a) (n m : Nat) (val : Word)
    (hx8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 n) (h11 : (r.toState s).getReg .x11 = val) (h12 : (r.toState s).getReg .x12 = BitVec.ofNat 64 m)
    (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (hn : n + m ≤ 2758) (hsig : SigBytesAt s p n) (hbits : ∀ k < 8 * m, (encodeSig p).getLsbD (8 * n + k) = val.getLsbD k) :
    ∃ t, Steps signImage s (5 + 4 * m) (5 + 4 * m) t ∧ t.pc = PK (idx + 3) ∧ t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (n + m) ∧
      RegsPreserved (.x8 :: callerClob) s t ∧ MemEqOutside [(0x50, 0xb28)] s t ∧ SigBytesAt t p (n + m) := by
  have r1 := blk hrun hlen s hpc ho
  have g1 : RegsPreserved [.x11, .x12] s (r.toState s) := SymState.regsPreserved hrg s _
  obtain ⟨t, r2, p2, t8, g2, m2, b2⟩ := ps_store p (idx + 2) w imm hw hdec htgt _ hp n m val hm1 hm8 hn ((g1 .x8 (by decide)).trans hx8) h11 h12 (hsig.memEq hm0) hbits
  exact ⟨t, Steps.of_eq (r1.trans r2) (by omega) (by omega), p2, t8, (g1.pcWeaken (by decide)).pcComp g2, fun a ha => (m2 a ha).trans (hm0 a), b2⟩

shrincs_block b137 := symRun {} (cut 102 6) (PK 102) 60
shrincs_block b144 := symRun {} (cut 108 1) (PK 108) 60
shrincs_block b148 := symRun {} (cut 110 2) (PK 110) 60
shrincs_block b151 := symRun {} (cut 112 3) (PK 112) 60
shrincs_block b163 := symRun {} (cut 120 2) (PK 120) 60
shrincs_block b167 := symRun {} (cut 122 1) (PK 122) 60
shrincs_block b171 := symRun {} (cut 124 2) (PK 124) 60
shrincs_block b175 := symRun {} (cut 127 3) (PK 127) 60
shrincs_block b179 := symRun {} (cut 130 1) (PK 130) 60
shrincs_block b183 := symRun {} (cut 132 2) (PK 132) 60
shrincs_block b187 := symRun {} (cut 135 1) (PK 135) 60
shrincs_block b191 := symRun {} (cut 137 1) (PK 137) 60

theorem Digs.buf {s t : MachineState} {p : ParsedSig} {a b : Nat} (h : Digs s p a b) (hb : b ≤ 185) (hm : MemEqOutside [(0x50, 0xb28)] s t) : Digs t p a b :=
  h.keep hb hm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)

/-! ### The bit string to bytes -/

/-- The last of the 65 stores writes four bytes behind the stream; the first remainder replaces them. -/
structure InvB (p : ParsedSig) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = PK (if i < 65 then 108 else 112)
  sig : PkIn s p
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (1995 + 8 * i)
  x18 : s.getReg .x18 = 0x3808#64
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  x20 : s.getReg .x20 = BitVec.ofNat 64 (0x3600 + 8 * i)
  mid : Mid s p 133
  out : SigBytesAt s p (min (1995 + 8 * i) 2510)
  d0 : Digs s p 0 15
  d1 : Digs s p 16 185
  wds : ∀ i < 65, ∀ k < 64, 64 * i + k < 4120 → (encodeSig p).getLsbD (15960 + (64 * i + k)) = (s.getMem (BitVec.ofNat 64 (0x3600 + 8 * i))).getLsbD k
  limbs : LimbsAt s (List.replicate 40 0)

theorem wds_keep {s t : MachineState} (hm : MemEqOutside [(0x50, 0xb28)] s t) {i : Nat} (hi : i ≤ 64) :
    t.getMem (BitVec.ofNat 64 (0x3600 + 8 * i)) = s.getMem (BitVec.ofNat 64 (0x3600 + 8 * i)) :=
  hm _ fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [strA (by omega)]; dsimp only; omega

theorem bits_start {p : ParsedSig} {nds : List Node} {q : HTPos} (hstr : p.stream = streamOf q nds) (s : MachineState)
    (h : InvS p nds q (shallow 1 q.lf1.val) (shallow 3 q.lf3.val) 36 s) : ∃ t, Steps signImage s 6 6 t ∧ InvB p 0 t ∧ Fr s t := by
  have ha := sh_lt 1 q.lf1.val
  have hb := sh_lt 3 q.lf3.val
  rw [streamOf_eq] at hstr
  have hS := h.str
  have hN := strN_lt ha hb nds 36 le_rfl
  rw [(offs_ok _ ha _ hb).2] at hS hN
  generalize shallow 1 q.lf1.val = a at *
  generalize shallow 3 q.lf3.val = b at *
  generalize strN a b nds 36 = N at *
  have e64 : (0x3600#64 : Word) + 512#64 = BitVec.ofNat 64 (0x3600 + 8 * 64) := by decide
  have st1 := blk b137 (by decide) s h.pc (by simp only [Result.obligs, b137.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.x10]; decide)
  set t := b137.res.toState s with ht
  have tr : RegsPreserved [.x5, .x6, .x18, .x20] s t := SymState.regsPreserved (by decide) s _
  have tm' : ∀ x, x ≠ BitVec.ofNat 64 (0x3600 + 8 * 64) → t.getMem x = s.getMem x := fun x hx => by
    rw [ht, Result.toState_getMem]; dsimp only [b137.res]
    rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h.x10, e64]; exact hx)]; rfl
  have t64 : t.getMem (BitVec.ofNat 64 (0x3600 + 8 * 64)) = PathP.wd N (64 * 64) ||| s.getReg .x21 <<< 24 := by
    rw [ht, Result.toState_getMem]; dsimp only [b137.res]
    rw [pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h.x10, e64])]
    dsimp only [E.eval, BinOp.eval, Addr.eval]
    rw [h.x10, e64, hS 64 (by decide)]; rfl
  have tm : MemEqOutside [(0x3600, 0x3810)] s t := fun x hx => tm' x (by
    have hx := hx _ (List.mem_singleton.2 rfl); dsimp only at hx
    rintro rfl; rw [strA (by omega)] at hx; omega)
  have tF : Fr s t := ⟨tr.pcWeaken (by decide), tm.pcWeaken (by decide)⟩
  have sw : ∀ {c d}, d ≤ 185 → Digs s p c d → Digs t p c d := fun hb hd =>
    hd.keep hb tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)
  refine ⟨_, st1, ⟨rfl, tF.sig h.sig, (tr .x8 (by decide)).trans h.x8, ?_, tF.x19.trans h.x19, ?_, h.mid.keep tm (by decide),
    h.out.of_memEqOutside (by decide) tm (by decide), sw (by decide) h.d0, sw (by decide) h.d1, fun i hi k hk hik => ?_, h.limbs.keep tm (by decide)⟩, tF⟩
  · simp only [ht, Result.toState_getReg, b137.res, RegFile.get, E.eval, BinOp.eval, h.x10]; rfl
  · simp only [ht, Result.toState_getReg, b137.res, RegFile.get, E.eval, BinOp.eval, h.x10]
  · have str : 64 * i + k < 4120 → (encodeSig p).getLsbD (15960 + (64 * i + k)) = N.testBit (64 * i + k) := fun h1 => by
      rw [enc_str p h1, hstr, BitVec.getLsbD_ofNat, decide_eq_true (show 64 * i + k < STREAM_BITS from h1), Bool.true_and]
    by_cases h6 : i = 64
    · subst h6
      have h1 : k < 24 := by omega
      rw [t64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, PathP.wd_bit, decide_eq_true hk, Bool.true_and, Bool.true_and,
        str (by omega), decide_eq_true h1, Bool.not_true, Bool.false_and, Bool.or_false]
    · rw [str (by omega), tm' _ (fun e => h6 (by
        have e := congrArg BitVec.toNat e
        rw [strA (by omega), strA (by omega)] at e; omega)), hS i (by omega), PathP.wd_bit, decide_eq_true hk, Bool.true_and]

theorem bits_step (p : ParsedSig) : ∀ i < 65, ∀ s, InvB p i s → ∃ t k, k ≤ 41 ∧ Steps signImage s k k t ∧ InvB p (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hpc := h.pc; rw [if_pos hi] at hpc
  obtain ⟨u, st1, up, u8, ur, um, ub⟩ := store1_8' p b144 (by decide) (jw 109) (ji 109 SG_PC_store_le_bytes) rfl rfl (by decide) s hpc
    (by simp only [Result.obligs, b144.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.x20, BitVec.add_zero, and_true]
        exact pkAcc (by rw [strA (by omega)]; omega) (by rw [strA (by omega)]; omega)) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) (1995 + 8 * i) (min 8 (515 - 8 * i)) (by omega)
    (s.getMem (BitVec.ofNat 64 (0x3600 + 8 * i))) h.x8
    (by simp only [Result.toState_getReg, b144.res, RegFile.get, E.eval, Addr.eval, h.x20, BitVec.add_zero]) (by omega) (by rw [← Nat.min_eq_left (show 1995 + 8 * i ≤ 2510 by omega)]; exact h.out)
    (fun k hk => by rw [← h.wds i (by omega) k (by omega) (by omega)]; congr 1; omega)
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have u20 := (ur .x20 (by decide)).trans h.x20
  have u18 := (ur .x18 (by decide)).trans h.x18
  have st2 := blk b148 (by decide) u up (by simp [Result.obligs, b148.res, Oblig.all])
  set t := b148.res.toState u with ht
  have tr : RegsPreserved [.x20] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun _ => rfl
  have tF : Fr s t := uF.trans (Fr.mk' tr (by decide) tm)
  refine ⟨t, _, ?_, st1.trans st2, ⟨?_, tF.sig h.sig, ?_, (tr _ (by decide)).trans u18, tF.x19.trans h.x19, ?_,
    (h.mid.keep um (by decide)).memEq tm,
    (by rw [show min (1995 + 8 * (i + 1)) 2510 = 1995 + 8 * i + min 8 (515 - 8 * i) by omega]; exact ub.memEq tm), (h.d0.buf (by decide) um).memEq tm,
    (h.d1.buf (by decide) um).memEq tm, fun j hj k hk hjk => ?_, (h.limbs.keep um (by decide)).of_memEq tm⟩, tF⟩
  · dsimp only [b148.res]; omega
  · simp only [ht, Result.toState_pc, b148.res, E.eval, BinOp.eval, CmpOp.eval, u20, u18]
    clear * - hi; revert i; decide
  · rw [tr .x8 (by decide), u8]; exact congrArg (0x50#64 + ·) (congrArg (BitVec.ofNat 64) (by omega))
  · simp only [ht, Result.toState_getReg, b148.res, RegFile.get, E.eval, BinOp.eval, u20]; exact bv_ofNat_add _ 8
  · rw [tm, wds_keep um (by omega)]; exact h.wds j hj k hk hjk

/-! ### Carried remainders -/

structure InvR (p : ParsedSig) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = PK (if i < 4 then 115 else 122)
  sig : PkIn s p
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2510 + 13 * i)
  x18 : s.getReg .x18 = 0x10e0#64
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  x20 : s.getReg .x20 = BitVec.ofNat 64 (0x10a0 + 16 * i)
  mid : Mid s p 133
  out : SigBytesAt s p (2510 + 13 * i)
  d0 : Digs s p 0 15
  d1 : Digs s p 16 185
  limbs : LimbsAt s (List.replicate 40 0)

/-- `CODE_pack_sig[102..114]`. -/
theorem ps_bits {p : ParsedSig} {nds : List Node} {q : HTPos} (hstr : p.stream = streamOf q nds) (s : MachineState)
    (hgp : s.getReg .x3 = 0x1000#64) (h : InvS p nds q (shallow 1 q.lf1.val) (shallow 3 q.lf3.val) 36 s) : ∃ t k, k ≤ 2698 ∧ Steps signImage s k k t ∧ InvR p 0 t ∧ Fr s t := by
  obtain ⟨u, st1, ui, uF⟩ := bits_start hstr s h
  obtain ⟨v, k, hk, st2, vi, vF⟩ := loop_run (Inv := InvB p) 65 41 (bits_step p) u ui
  have v8 := vi.x8
  have v3 : v.getReg .x3 = 0x1000#64 := (vF.1 .x3 (by decide)).trans ((uF.1 .x3 (by decide)).trans hgp)
  have st4 := blk b151 (by decide) v vi.pc (by simp [Result.obligs, b151.res, Oblig.all])
  set t := b151.res.toState v with ht
  have tr : RegsPreserved [.x8, .x18, .x20] v t := SymState.regsPreserved (by decide) v _
  have tm : ∀ a, t.getMem a = v.getMem a := fun _ => rfl
  have tF : Fr v t := Fr.mk' tr (by decide) tm
  refine ⟨t, _, ?_, (st1.trans st2).trans st4, ⟨rfl, tF.sig vi.sig, ?_, ?_, tF.x19.trans vi.x19, ?_,
    vi.mid.memEq tm, vi.out.memEq tm, vi.d0.memEq tm, vi.d1.memEq tm, vi.limbs.of_memEq tm⟩, (uF.trans vF).trans tF⟩
  · dsimp only [b151.res]; omega
  · simp only [ht, Result.toState_getReg, b151.res, RegFile.get, E.eval, BinOp.eval, v8]; rfl
  · simp only [ht, Result.toState_getReg, b151.res, RegFile.get, E.eval, BinOp.eval, v3]; rfl
  · simp only [ht, Result.toState_getReg, b151.res, RegFile.get, E.eval, BinOp.eval, v3]; rfl

theorem rem_step (p : ParsedSig) : ∀ i < 4, ∀ s, InvR p i s → ∃ t k, k ≤ 68 ∧ Steps signImage s k k t ∧ InvR p (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hpc := h.pc; rw [if_pos hi] at hpc
  have hnd := h.sig.carried i hi
  have hA : ADDR_CARRY + BitVec.ofNat 64 (16 * (i + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * i) := (bv_ofNat_add 0x1090 (16 * (i + 1))).trans (congrArg _ (by omega))
  rw [hA] at hnd
  obtain ⟨u, r1, up, u8, ur, um, ub⟩ := ps_pair p 115 5 (by decide) rfl rfl rfl (jw 116) (jw 119) (ji 116 SG_PC_store_le_bytes) (ji 119 (SG_PC_store_le_bytes + 4#64)) rfl rfl (by decide) rfl rfl (by decide)
    (by decide) s hpc (2510 + 13 * i) (by omega) (0x10a0 + 16 * i) (by omega) (by omega) (by omega) h.x8 h.x20 h.out
    (fun k hk => by rw [enc_rem p hi (by omega), hnd.1, ofNat_bit _ hk])
    (fun k hk => by rw [Nat.add_assoc, enc_rem p hi (by omega), hnd.2, ofNat_bit _ (by omega), Nat.testBit_div_two_pow, Nat.add_comm])
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have u18 := (ur .x18 (by decide)).trans h.x18
  have u20 := (ur .x20 (by decide)).trans h.x20
  have r4 := blk b163 (by decide) u up (by simp [Result.obligs, b163.res, Oblig.all])
  set t := b163.res.toState u with ht
  have tr : RegsPreserved [.x20] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun _ => rfl
  have tF : Fr s t := uF.trans (Fr.mk' tr (by decide) tm)
  refine ⟨t, _, ?_, r1.trans r4, ⟨?_, tF.sig h.sig, ?_, (tr _ (by decide)).trans u18, tF.x19.trans h.x19, ?_,
    (h.mid.keep um (by decide)).memEq tm, ub.memEq tm, (h.d0.buf (by decide) um).memEq tm,
    (h.d1.buf (by decide) um).memEq tm, (h.limbs.keep um (by decide)).of_memEq tm⟩, tF⟩
  · dsimp only [b163.res]; omega
  · simp only [ht, Result.toState_pc, b163.res, E.eval, BinOp.eval, CmpOp.eval, u20, u18]
    clear * - hi; revert i; decide
  · rw [tr .x8 (by decide), u8]; exact congrArg (0x50#64 + ·) (congrArg (BitVec.ofNat 64) (by omega))
  · simp only [ht, Result.toState_getReg, b163.res, RegFile.get, E.eval, BinOp.eval, u20]; exact bv_ofNat_add _ 16

/-! ### Top remainder, salt, middle bits, zeroed limbs -/

/-- Digit 15: nine salt bits. -/
theorem salt_digit (p : ParsedSig) : ((p.r.extractLsb' 64 33).setWidth 64 : Word) >>> 24 = BitVec.ofNat 64 ((smallDigits p).getD 15 0) := by
  have e : (smallDigits p).getD 15 0 = p.r.toNat / 2 ^ 88 := by rw [dig_head p (by decide)]; rfl
  have hr : p.r.toNat < 2 ^ 97 := p.r.isLt
  rw [e]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

/-- State before the mixed-radix number is computed. -/
structure Ready (p : ParsedSig) (s : MachineState) : Prop where
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 139)
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2599
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  out : SigBytesAt s p 2599
  digs : SmallDigsAt s p
  limbs : LimbsAt s (List.replicate 40 0)

/-- `CODE_pack_sig[115..138]`. -/
theorem ps_salt (p : ParsedSig) (s0 : MachineState) (hgp : s0.getReg .x3 = 0x1000#64) (h0 : InvR p 0 s0) : ∃ t k, k ≤ 700 ∧ Steps signImage s0 k k t ∧ Ready p t ∧ Fr s0 t := by
  obtain ⟨s, k0, hk0, r0, h, sF⟩ := loop_run (Inv := InvR p) 4 68 (rem_step p) s0 h0
  have s3 : s.getReg .x3 = 0x1000#64 := (sF.1 .x3 (by decide)).trans hgp
  -- top remainder
  obtain ⟨u, r1, up, u8, ur, um, ub⟩ := store1_8 p b167 (by decide) (jw 123) (ji 123 SG_PC_store_le_bytes) rfl rfl (by decide) s h.pc
    (by simp only [Result.obligs, b167.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.x20]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2562
    (s.getMem 0x1090#64) h.x8
    (by simp only [Result.toState_getReg, b167.res, RegFile.get, E.eval, Addr.eval, h.x20]; rfl) (by decide) h.out
    (fun k hk => by rw [enc_topbit p (by omega), h.sig.top.1, ofNat_bit _ (by omega)])
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have uS := uF.sig h.sig
  have u20 := (ur .x20 (by decide)).trans h.x20
  obtain ⟨v, r2, vp, v8, vr, vm, vb⟩ := store2 p b171 (by decide) (jw 126) (ji 126 (SG_PC_store_le_bytes + 4#64)) rfl rfl (by decide) u up
    (by simp only [Result.obligs, b171.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u20]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2570 2
    (u.getMem 0x1098#64) u8
    (by simp only [Result.toState_getReg, b171.res, RegFile.get, E.eval, Addr.eval, u20]; rfl) rfl (by decide) (by decide) (by decide) ub
    (fun k hk => by rw [show 8 * 2570 + k = 8 * 2562 + (64 + k) by omega, enc_topbit p (by omega), show u.getMem 0x1098#64 = _ from uS.top.2, ofNat_bit _ (by omega),
      Nat.testBit_div_two_pow, Nat.add_comm])
  have vF : Fr s v := uF.trans (fr_of_buf vr (by decide) vm)
  have vS := vF.sig h.sig
  have v3 : v.getReg .x3 = 0x1000#64 := (vF.1 .x3 (by decide)).trans s3
  have v19 := vF.x19.trans h.x19
  -- digit 15
  have r3 := blk b175 (by decide) v vp (by simp only [Result.obligs, b175.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v19, v3]; decide)
  set w := b175.res.toState v with hw
  have wr : RegsPreserved [.x6] v w := SymState.regsPreserved (by decide) v _
  have ea : Addr.eval v { base := some (E.reg Reg.x19), off := 120#64 } = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 15) := by dsimp only [Addr.eval, E.eval]; rw [v19]
  have wm := memEq_of_dig (s := v) (t := w) (k := 15) (by decide) rfl fun x hx => by
    rw [hw, Result.toState_getMem]; dsimp only [b175.res]; rw [pkMem_cons_ne (by rw [ea]; exact hx)]; rfl
  have wd15 : w.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 15)) = BitVec.ofNat 64 ((smallDigits p).getD 15 0) := by
    rw [hw, Result.toState_getMem]; dsimp only [b175.res]; rw [pkMem_cons_eq ea.symm, ← salt_digit, ← vS.r1]
    simp only [E.eval, BinOp.eval, Addr.eval, v3]; rfl
  have wF : Fr s w := vF.trans (fr_of_dig wr (by decide) (by decide) wm)
  have wS := wF.sig h.sig
  have w3 : w.getReg .x3 = 0x1000#64 := (wr .x3 (by decide)).trans v3
  have w8 := (wr .x8 (by decide)).trans v8
  have w19 := (wr .x19 (by decide)).trans v19
  have wM := ((h.mid.keep um (by decide)).keep vm (by decide)).keep wm (by decide)
  have wL := ((h.limbs.keep um (by decide)).keep vm (by decide)).keep wm (by decide)
  have wD : Digs w p 0 185 := by
    have d0 := (((h.d0.buf (by decide) um).buf (by decide) vm).keep (by decide) wm (by decide)).snoc wd15
    have d1 := ((h.d1.buf (by decide) um).buf (by decide) vm).keep (by decide) wm (by decide)
    intro k _ hk
    by_cases h16 : k < 16
    · exact d0 k (by omega) h16
    · exact d1 k (by omega) hk
  have wp : w.pc = PK 130 := rfl
  have wb := vb.of_memEqOutside (by decide) wm (by decide)
  clear_value w
  -- salt
  obtain ⟨x, r4, xp, x8, xr, xm, xb⟩ := store1_8 p b179 (by decide) (jw 131) (ji 131 SG_PC_store_le_bytes) rfl rfl (by decide) w wp
    (by simp only [Result.obligs, b179.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w3]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2572
    (w.getMem ADDR_R97) w8
    (by simp only [Result.toState_getReg, b179.res, RegFile.get, E.eval, Addr.eval, w3]; rfl) (by decide) wb
    (fun k hk => by rw [enc_saltbit p (by omega), wS.r0, BitVec.getLsbD_extractLsb', decide_eq_true (show k < 64 by omega), Bool.true_and, Nat.zero_add])
  have xS := (fr_of_buf xr (by decide) xm).sig wS
  have x3 : x.getReg .x3 = 0x1000#64 := (xr .x3 (by decide)).trans w3
  obtain ⟨y, r5, yp, y8, yr, ym, yb⟩ := store2 p b183 (by decide) (jw 134) (ji 134 (SG_PC_store_le_bytes + 4#64)) rfl rfl (by decide) x xp
    (by simp only [Result.obligs, b183.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x3]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2580 3
    (x.getMem (ADDR_R97 + 8#64)) x8
    (by simp only [Result.toState_getReg, b183.res, RegFile.get, E.eval, Addr.eval, x3]; rfl) rfl (by decide) (by decide) (by decide) xb
    (fun k hk => by
      rw [show 8 * 2580 + k = 8 * 2572 + (64 + k) by omega, enc_saltbit p (by omega), xS.r1, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
        decide_eq_true (show k < 64 by omega), decide_eq_true (show k < 33 by omega), Bool.true_and, Bool.true_and])
  -- middle bits
  have yM := (wM.keep xm (by decide)).keep ym (by decide)
  have y19 := (yr .x19 (by decide)).trans ((xr .x19 (by decide)).trans w19)
  obtain ⟨z, r6, zp, z8, zr, zm, zb⟩ := store1_8 p b187 (by decide) (jw 136) (ji 136 SG_PC_store_le_bytes) rfl rfl (by decide) y yp
    (by simp only [Result.obligs, b187.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, y19]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl)
    2583 (y.getMem 0x19e0#64) y8
    (by simp only [Result.toState_getReg, b187.res, RegFile.get, E.eval, Addr.eval, y19]; rfl) (by decide) yb
    (fun k hk => by rw [enc_midbit p (by omega), show (0x19e0#64 : Word) = BitVec.ofNat 64 (0x19e0 + 8 * 0) from rfl, yM 0 (by decide) k (by omega),
      Nat.mul_zero, Nat.zero_add, decide_eq_true (by omega), Bool.true_and])
  have zM := yM.keep zm (by decide)
  have z19 := (zr .x19 (by decide)).trans y19
  obtain ⟨c, r7, cp, c8, cr, cm, cb⟩ := store1_8 p b191 (by decide) (jw 138) (ji 138 SG_PC_store_le_bytes) rfl rfl (by decide) z zp
    (by simp only [Result.obligs, b191.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, z19]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl)
    2591 (z.getMem 0x19e8#64) z8
    (by simp only [Result.toState_getReg, b191.res, RegFile.get, E.eval, Addr.eval, z19]; rfl) (by decide) zb
    (fun k hk => by rw [show 8 * 2591 + k = 8 * 2583 + (64 + k) by omega, enc_midbit p (by omega), show (0x19e8#64 : Word) = BitVec.ofNat 64 (0x19e0 + 8 * 1) from rfl,
      zM 1 (by decide) k (by omega), decide_eq_true (by omega), Bool.true_and])
  have cR : RegsPreserved (.x8 :: callerClob) w c := ((xr.pcComp yr).pcComp zr).pcComp cr
  have cm' : MemEqOutside [(0x50, 0xb28)] w c := ((xm.trans ym).trans zm).trans cm
  have cF : Fr s c := wF.trans (fr_of_buf cR (by decide) cm')
  refine ⟨c, _, ?_, ((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans r6).trans r7, ⟨cp, c8, cF.x19.trans h.x19, cb, ?_, wL.keep cm' (by decide)⟩, sF.trans cF⟩
  · dsimp only [b175.res]; omega
  · intro k hk; exact (wD.buf le_rfl cm') k (by omega) hk


private def eZ0 : List (BitVec 32) := (CODE_pack_sig.drop 2).take 4
private def eD0 : List (BitVec 32) := (CODE_pack_sig.drop 9).take 6
private def eDL : List (BitVec 32) := (CODE_pack_sig.drop 15).take 6
private def eI : List (BitVec 32) := (CODE_pack_sig.drop 162).take 2
private def eA : List (BitVec 32) := (CODE_pack_sig.drop 164).take 2
private def eN : List (BitVec 32) := (CODE_pack_sig.drop 167).take 2
private def eL : List (BitVec 32) := (CODE_pack_sig.drop 169).take 2
private def eJ : List (BitVec 32) := (CODE_pack_sig.drop 172).take 2
private def eR : List (BitVec 32) := (CODE_restore.drop 4).take 10
shrincs_block eZ0Sym := symRun {} eZ0 0x1000#64 10
shrincs_block eD0Sym := symRun { noAlias := true } eD0 0x1000#64 20
shrincs_block eDLSym := symRun { noAlias := true } eDL 0x1000#64 10
shrincs_block eISym := symRun {} eI 0x1000#64 10
shrincs_block eASym := symRun {} eA 0x1000#64 10
shrincs_block eNSym := symRun {} eN 0x1000#64 10
shrincs_block eLSym := symRun {} eL 0x1000#64 10
shrincs_block eJSym := symRun {} eJ 0x1000#64 2
shrincs_block eRSym := symRun {} eR 0x1000#64 20
private theorem eZ0i : allPcIndep eZ0 = true := rfl
private theorem eD0i : allPcIndep eD0 = true := rfl
private theorem eDLi : allPcIndep eDL = true := rfl
private theorem eIi : allPcIndep eI = true := rfl
private theorem eAi : allPcIndep eA = true := rfl
private theorem eNi : allPcIndep eN = true := rfl
private theorem eLi : allPcIndep eL = true := rfl
private theorem eJi : allPcIndep eJ = true := rfl
private theorem eRi : allPcIndep eR = true := rfl

/-! ### Digits 0 to 13 -/

private theorem memC_eq {s : MachineState} {a o : Word} {v : E} {m : SymMem} (h : a = o) : memEval s (({ base := none, off := o }, v) :: m) a = v.eval s :=
  pkMem_cons_eq h
private theorem memC_ne {s : MachineState} {a o : Word} {v : E} {m : SymMem} (h : a ≠ o) :
    memEval s (({ base := none, off := o }, v) :: m) a = memEval s m a := pkMem_cons_ne h

private theorem eDL_step (c : Nat) (hc : c < 4) (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 15))
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x10a8 + 16 * c)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (0x1a50 + 8 * c)) (h28 : s.getReg .x28 = 0x1a70#64) :
    ∃ t, Steps signImage s 6 6 t ∧
      t.pc = (if c + 1 < 4 then SG_PC_pack_sig + BitVec.ofNat 64 (4 * 15) else SG_PC_pack_sig + BitVec.ofNat 64 (4 * 21)) ∧
      t.getReg .x5 = BitVec.ofNat 64 (0x10a8 + 16 * (c + 1)) ∧ t.getReg .x7 = BitVec.ofNat 64 (0x1a50 + 8 * (c + 1)) ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧ MemEqOutside [(0x1800, 0x1fd0)] s t ∧
      t.getMem (BitVec.ofNat 64 (0x1a50 + 8 * c)) = s.getMem (BitVec.ofNat 64 (0x10a8 + 16 * c)) >>> 40 ∧
      ∀ a, a ≠ BitVec.ofNat 64 (0x1a50 + 8 * c) → t.getMem a = s.getMem a := by
  have r1 := symRun_reloc eDLSym eDLi (CodeAt.sub codeAt_SG_pack_sig 15 6 (by decide)) s hpc
    (by simp only [Result.obligs, eDLSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h5, h7]; interval_cases c <;> decide)
  refine ⟨_, r1, ?_, ?_, ?_, regsPreserved_of_sym rfl s _, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]; simp only [eDLSym.res, E.eval, BinOp.eval, CmpOp.eval, h7, h28]
    interval_cases c <;> decide
  · simp only [SymState.toState_getReg, eDLSym.res, RegFile.get, E.eval, BinOp.eval, h5]; interval_cases c <;> decide
  · simp only [SymState.toState_getReg, eDLSym.res, RegFile.get, E.eval, BinOp.eval, h7]; interval_cases c <;> decide
  · apply SymState.memEqOutside; intro kv hkv a ha
    have ha := ha _ (List.mem_singleton.2 rfl); dsimp only at ha
    dsimp only [eDLSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; dsimp only [Addr.eval, E.eval]; rw [h7]; intro e; subst e; interval_cases c <;> (revert ha; decide)
  · simp only [SymState.toState_getMem, memEval, eDLSym.res, Addr.eval, E.eval, BinOp.eval, h5, h7, BitVec.add_zero, ite_true]; rfl
  · intro a ha; simp only [SymState.toState_getMem, memEval, eDLSym.res, Addr.eval, E.eval, h7, BitVec.add_zero, if_neg ha]

theorem ps_digs (p : ParsedSig) (hp : Encodable p) (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 2))
    (hgp : s.getReg .x3 = 0x1000#64) (hs : PkIn s p) (hn : Digs s p 4 9) :
    ∃ t, Steps signImage s 238 238 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 21) ∧ t.getReg .x19 = ADDR_SMALL_DIGS ∧
      t.getReg .x20 = 0x2000#64 ∧ RegsPreserved [.x5, .x6, .x7, .x19, .x20, .x28] s t ∧ MemEqOutside [(0x1800, 0x1fd0)] s t ∧
      Digs t p 0 14 ∧ Mid t p 0 ∧ LimbsAt t (List.replicate 40 0) := by
  have rz0 := symRun_reloc eZ0Sym eZ0i (CodeAt.sub codeAt_SG_pack_sig 2 4 (by decide)) s hpc (by trivial)
  set sz0 := eZ0Sym.res.st.toState s (E.eval s eZ0Sym.res.pc + (SG_PC_pack_sig + BitVec.ofNat 64 (4 * 2) - 0x1000#64)) with hsz0
  have pz0 : sz0.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 6) := by
    rw [hsz0, SymState.toState_pc]; dsimp only [eZ0Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have regz0 : RegsPreserved [.x5, .x6, .x19, .x20] s sz0 := regsPreserved_of_sym rfl s _
  have memz0 : ∀ a, sz0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sz0_5 : sz0.getReg .x5 = 0x1800#64 := rfl
  have sz0_6 : sz0.getReg .x6 = 0x1a20#64 := rfl
  have sz0_19 : sz0.getReg .x19 = ADDR_SMALL_DIGS := rfl
  have sz0_20 : sz0.getReg .x20 = 0x2000#64 := rfl
  obtain ⟨sz1, rzl, pzl, regzl, hzl, memzl⟩ := zeroLoop_spec (CodeAt.sub codeAt_SG_pack_sig 6 3 (by decide)) 0x1800 0x1a20 (by decide) (by decide) (by decide) (by decide) 67 0x1800
    (by decide) le_rfl (by decide) sz0 pz0 sz0_5 sz0_6
  have pzl' : sz1.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 9) := by rw [pzl]; decide
  have sz1_3 : sz1.getReg .x3 = 0x1000#64 := (regzl .x3 (by decide)).trans ((regz0 .x3 (by decide)).trans hgp)
  have sz1_19 : sz1.getReg .x19 = ADDR_SMALL_DIGS := (regzl .x19 (by decide)).trans sz0_19
  have sz1_20 : sz1.getReg .x20 = 0x2000#64 := (regzl .x20 (by decide)).trans sz0_20
  have r0 := symRun_reloc eD0Sym eD0i (CodeAt.sub codeAt_SG_pack_sig 9 6 (by decide)) sz1 pzl'
    (by simp only [Result.obligs, eD0Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, sz1_3, sz1_19]; decide)
  set s0 := eD0Sym.res.st.toState sz1 (E.eval sz1 eD0Sym.res.pc + (SG_PC_pack_sig + BitVec.ofNat 64 (4 * 9) - 0x1000#64)) with hs0
  have p0 : s0.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 15) := by
    rw [hs0, SymState.toState_pc]; dsimp only [eD0Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have x5_0 : s0.getReg .x5 = BitVec.ofNat 64 (0x10a8 + 16 * 0) := by
    simp only [hs0, SymState.toState_getReg, eD0Sym.res, RegFile.get, E.eval, BinOp.eval, sz1_3]; rfl
  have x7_0 : s0.getReg .x7 = BitVec.ofNat 64 (0x1a50 + 8 * 0) := by
    simp only [hs0, SymState.toState_getReg, eD0Sym.res, RegFile.get, E.eval, BinOp.eval, sz1_19]; rfl
  have x19_0 : s0.getReg .x19 = ADDR_SMALL_DIGS := (regsPreserved_of_sym (clob := [.x5, .x6, .x7, .x28]) rfl sz1 _ .x19 (by decide)).trans sz1_19
  have x20_0 : s0.getReg .x20 = 0x2000#64 := (regsPreserved_of_sym (clob := [.x5, .x6, .x7, .x28]) rfl sz1 _ .x20 (by decide)).trans sz1_20
  have x28_0 : s0.getReg .x28 = 0x1a70#64 := by
    simp only [hs0, SymState.toState_getReg, eD0Sym.res, RegFile.get, E.eval, BinOp.eval, sz1_19]; rfl
  have reg0 : RegsPreserved [.x5, .x6, .x7, .x28] sz1 s0 := regsPreserved_of_sym rfl sz1 _
  have mem0' : ∀ a, a ≠ 0x1a48#64 → s0.getMem a = sz1.getMem a := fun a ha => by
    rw [hs0, SymState.toState_getMem]; dsimp only [eD0Sym.res]
    rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [sz1_19]; exact ha)]; rfl
  have mem0 : MemEqOutside [(0x1800, 0x1fd0)] sz1 s0 := fun a ha => mem0' a (by
    have ha := ha _ (List.mem_singleton.2 rfl); dsimp only at ha; rintro rfl; revert ha; decide)
  obtain ⟨s1, st1, p1, x5_1, x7_1, reg1, mem1, w0, o0⟩ := eDL_step 0 (by decide) s0 p0 x5_0 x7_0 x28_0
  rw [if_pos (by decide)] at p1
  obtain ⟨s2, st2, p2, x5_2, x7_2, reg2, mem2, w1, o1⟩ := eDL_step 1 (by decide) s1 p1 x5_1 x7_1 ((reg1 .x28 (by decide)).trans x28_0)
  rw [if_pos (by decide)] at p2
  obtain ⟨s3, st3, p3, x5_3, x7_3, reg3, mem3, w2, o2⟩ := eDL_step 2 (by decide) s2 p2 x5_2 x7_2 ((reg2 .x28 (by decide)).trans ((reg1 .x28 (by decide)).trans x28_0))
  rw [if_pos (by decide)] at p3
  obtain ⟨s4, st4, p4, _, _, reg4, mem4, w3, o3⟩ := eDL_step 3 (by decide) s3 p3 x5_3 x7_3 ((reg3 .x28 (by decide)).trans ((reg2 .x28 (by decide)).trans ((reg1 .x28 (by decide)).trans x28_0)))
  rw [if_neg (by decide)] at p4
  have rL : RegsPreserved [.x5, .x6, .x7] s0 s4 :=
    ((reg1.trans reg2 (c := [.x5, .x6, .x7]) (by decide) (by decide)).trans reg3 (c := [.x5, .x6, .x7]) (by decide) (by decide)).trans reg4 (c := [.x5, .x6, .x7]) (by decide) (by decide)
  have mL : MemEqOutside [(0x1800, 0x1fd0)] s0 s4 := ((mem1.trans mem2).trans mem3).trans mem4
  have memZ : MemEqOutside [(0x1800, 0x1fd0)] s sz1 := fun a ha =>
    (memzl a fun r hr => by simp only [List.mem_singleton] at hr; subst hr; have := ha (0x1800, 0x1fd0) (by simp); dsimp only at this ⊢; omega).trans (memz0 a)
  have keep0 : ∀ a, a ≠ 0x1a50#64 → a ≠ 0x1a58#64 → a ≠ 0x1a60#64 → a ≠ 0x1a68#64 → s4.getMem a = s0.getMem a := fun a h0 h1 h2 h3 => by
    rw [o3 a h3, o2 a h2, o1 a h1, o0 a h0]
  have keepZ : ∀ a : Word, a.toNat < 0x1a48 → s4.getMem a = sz1.getMem a := fun a ha => by
    rw [keep0 a (by rintro rfl; revert ha; decide) (by rintro rfl; revert ha; decide) (by rintro rfl; revert ha; decide) (by rintro rfl; revert ha; decide),
      mem0' a (by rintro rfl; revert ha; decide)]
  refine ⟨s4, Steps.of_eq ((((((rz0.trans rzl).trans r0).trans st1).trans st2).trans st3).trans st4) (by simp only [eZ0Sym.res, eD0Sym.res]) (by simp only [eZ0Sym.res, eD0Sym.res]),
    p4, (rL .x19 (by decide)).trans x19_0, (rL .x20 (by decide)).trans x20_0,
    ((regz0.trans regzl (c := [.x5, .x6, .x19, .x20]) (by decide) (by decide)).trans reg0 (c := [.x5, .x6, .x7, .x19, .x20, .x28]) (by decide) (by decide)).trans rL (by decide) (by decide),
    (memZ.trans mem0).trans mL, ?_, ?_, ?_⟩
  · have hctr0 : ∀ l : Fin 4, p.ctr l = 0 := fun l => by
      have := hp.1 l; have hm : htMaxCtr l.val = 1 := by fin_cases l <;> rfl
      omega
    have ht : sz1.getMem 0x1098#64 >>> 16 = BitVec.ofNat 64 (p.authTopRem / 2 ^ 80) := by
      have h1 := lt_of_lt_of_le hp.2.2.1 (show AUTH_TOP_HI * 2 ^ 80 ≤ 2 ^ 128 by decide)
      rw [memZ _ (by decide), show s.getMem 0x1098#64 = _ from hs.top.2, bv_srli_toNat, bv_ofNat_toNat_of_lt (by omega), Nat.div_div_eq_div_mul]; rfl
    have hd : ∀ c (h : c < 4), s.getMem (BitVec.ofNat 64 (0x10a8 + 16 * c)) >>> 40 = BitVec.ofNat 64 (p.auth0Rem ⟨c, h⟩ / 2 ^ 104) := fun c h => by
      have b : ∀ l : Fin 4, htAuth0HiRadix l.val * 2 ^ 104 ≤ 2 ^ 128 := by decide
      have h1 := lt_of_lt_of_le (hp.2.2.2.1 ⟨c, h⟩) (b _)
      have e : ADDR_CARRY + BitVec.ofNat 64 (16 * (c + 1)) + 8#64 = BitVec.ofNat 64 (0x10a8 + 16 * c) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY]; omega
      have e2 : p.carried c = p.auth0Rem ⟨c, h⟩ := dif_pos h
      rw [← e, (hs.carried c h).2, e2, bv_srli_toNat, bv_ofNat_toNat_of_lt (by omega), Nat.div_div_eq_div_mul]; rfl
    have rdc : ∀ c < 4, s0.getMem (BitVec.ofNat 64 (0x10a8 + 16 * c)) = s.getMem (BitVec.ofNat 64 (0x10a8 + 16 * c)) := fun c hc =>
      (mem0 _ (by interval_cases c <;> decide)).trans (memZ _ (by interval_cases c <;> decide))
    intro k _ hk
    rw [dig_head p (show k < 17 by omega)]
    interval_cases k
    · rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 0) = 0x1a00#64 from rfl, keepZ _ (by decide), hzl 0x1a00 (by decide) (by decide) (by decide)]
      simp only [headDig, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, hctr0]
    · rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 1) = 0x1a08#64 from rfl, keepZ _ (by decide), hzl 0x1a08 (by decide) (by decide) (by decide)]
      simp only [headDig, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hctr0]
    · rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 2) = 0x1a10#64 from rfl, keepZ _ (by decide), hzl 0x1a10 (by decide) (by decide) (by decide)]
      simp only [headDig, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hctr0]
    · rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 3) = 0x1a18#64 from rfl, keepZ _ (by decide), hzl 0x1a18 (by decide) (by decide) (by decide)]
      simp only [headDig, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hctr0]
    · rw [keepZ _ (by decide), memzl _ (by decide), memz0]; exact (hn 4 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [keepZ _ (by decide), memzl _ (by decide), memz0]; exact (hn 5 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [keepZ _ (by decide), memzl _ (by decide), memz0]; exact (hn 6 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [keepZ _ (by decide), memzl _ (by decide), memz0]; exact (hn 7 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [keepZ _ (by decide), memzl _ (by decide), memz0]; exact (hn 8 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [keep0 _ (by decide) (by decide) (by decide) (by decide), hs0, SymState.toState_getMem]; dsimp only [eD0Sym.res]
      rw [pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [sz1_19])]; simp only [E.eval, BinOp.eval, Addr.eval, sz1_3]; exact ht
    · rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 10) = 0x1a50#64 from rfl, o3 _ (by decide), o2 _ (by decide), o1 _ (by decide), w0, rdc 0 (by decide)]; exact hd 0 (by decide)
    · rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 11) = 0x1a58#64 from rfl, o3 _ (by decide), o2 _ (by decide), w1, o0 _ (by decide), rdc 1 (by decide)]; exact hd 1 (by decide)
    · rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 12) = 0x1a60#64 from rfl, o3 _ (by decide), w2, o1 _ (by decide), o0 _ (by decide), rdc 2 (by decide)]; exact hd 2 (by decide)
    · rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 13) = 0x1a68#64 from rfl, w3, o2 _ (by decide), o1 _ (by decide), o0 _ (by decide), rdc 3 (by decide)]; exact hd 3 (by decide)
  · intro w hw k hk
    rw [keepZ _ (by rw [midA hw]; omega), hzl (0x19e0 + 8 * w) (by omega) (by omega) (by omega)]; simp
  · refine ⟨rfl, fun l hl => by rw [List.eq_of_mem_replicate hl]; decide, fun i hi => ?_⟩
    have e : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1800 + 8 * i) := bv_ofNat_add 0x1800 (8 * i)
    rw [e, keepZ _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hzl _ (by omega) (by omega) (by omega), List.getD_replicate _ hi]

/-! ### Limbs to bytes -/

private theorem ofLimbs_testBit (ls : List Nat) (hok : FracCodec.LimbsOK ls) :
    ∀ (k b : Nat), k < ls.length → b < 32 →
      (FracCodec.ofLimbs ls).testBit (32 * k + b) = (ls.getD k 0).testBit b := by
  induction ls with
  | nil => intro _ _ hk; simp at hk
  | cons l rest ih =>
    intro k b hk hb
    have hl : l < 2 ^ 32 := hok l (List.mem_cons_self ..)
    have hrest : FracCodec.LimbsOK rest := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    rw [FracCodec.ofLimbs_cons, Nat.mul_comm (2 ^ 32)]
    have hsplit : ∀ m, (l + FracCodec.ofLimbs rest * 2 ^ 32).testBit m =
        if m < 32 then l.testBit m else (FracCodec.ofLimbs rest).testBit (m - 32) := by
      intro m
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases hm : m < 32
      · rw [if_pos hm]
        have hdiv : (l + FracCodec.ofLimbs rest * 2 ^ 32) / 2 ^ m =
            l / 2 ^ m + FracCodec.ofLimbs rest * 2 ^ (32 - m) := by
          have hpow : (2 : Nat) ^ 32 = 2 ^ (32 - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
        rw [hdiv]
        have hev : (FracCodec.ofLimbs rest * 2 ^ (32 - m)) % 2 = 0 := by
          have : 2 ∣ 2 ^ (32 - m) := dvd_pow_self 2 (by omega)
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right this _)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_comm 1,
          Nat.and_one_is_mod, Nat.and_one_is_mod,
          show (l / 2 ^ m + FracCodec.ofLimbs rest * 2 ^ (32 - m)) % 2 = (l / 2 ^ m) % 2 by omega]
      · rw [if_neg hm]
        have hpow : (2 : Nat) ^ m = 2 ^ 32 * 2 ^ (m - 32) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt hl, Nat.zero_add, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hsplit]
    cases k with
    | zero => simp [hb]
    | succ k' =>
      rw [if_neg (by omega), show 32 * (k' + 1) + b - 32 = 32 * k' + b by omega]
      exact ih hrest k' b (by simpa using hk) hb

theorem enc_limb {p : ParsedSig} {ls : List Nat} (hl : ls.length = 40) (hok : FracCodec.LimbsOK ls)
    (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) {i k : Nat} (hk : k < 32) (h : 32 * i + k < 1272) :
    (encodeSig p).getLsbD (8 * (2599 + 4 * i) + k) = (BitVec.ofNat 64 (ls.getD i 0)).getLsbD k := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show 8 * (2599 + 4 * i) + k - OFF_SMALL = 32 * i + k by omega, ← hv, ofLimbs_testBit ls hok i k (by omega) hk, ofNat_bit _ (by omega)]

structure InvL (p : ParsedSig) (ls : List Nat) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if i < 39 then 164 else 169))
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2599 + 4 * i)
  x9 : s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)
  x18 : s.getReg .x18 = 0x1938#64
  out : SigBytesAt s p (2599 + 4 * i)
  limbs : LimbsAt s ls

theorem limbA {i : Nat} (h : i < 40) : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega

theorem LimbsAt.buf {s t : MachineState} {ls : List Nat} (h : LimbsAt s ls) (hm : MemEqOutside [(0x50, 0xb28)] s t) : LimbsAt t ls :=
  ⟨h.1, h.2.1, fun i hi => (hm _ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; right; rw [limbA hi]; dsimp only; omega).trans (h.2.2 i hi)⟩

private theorem limb_step (p : ParsedSig) (ls : List Nat) (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) :
    ∀ i < 39, ∀ s, InvL p ls i s → ∃ t k, k ≤ 25 ∧ Steps signImage s k k t ∧ InvL p ls (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hpc := h.pc; rw [if_pos hi] at hpc
  have r1 := symRun_reloc eASym eAi (CodeAt.sub codeAt_SG_pack_sig 164 2 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, eASym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h.x9, BitVec.add_zero]; exact pkAcc (by rw [limbA (by omega)]; omega) (by rw [limbA (by omega)]; omega))
  set u := eASym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x11, .x12] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨v, r2, vp, v8, vr, vm, vb⟩ := ps_store p 166 (jw 166) (ji 166 (SG_PC_store_le_bytes + 4#64)) rfl rfl (by decide) u
    (by rw [hu, SymState.toState_pc]; dsimp only [eASym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) (2599 + 4 * i) 4 (BitVec.ofNat 64 (ls.getD i 0))
    (by decide) (by decide) (by omega) ((ur .x8 (by decide)).trans h.x8)
    (by rw [hu, SymState.toState_getReg]; dsimp only [eASym.res, RegFile.get, E.eval]; rw [h.x9]; exact h.limbs.2.2 i (by omega)) rfl (h.out.memEq um)
    (fun k hk => enc_limb h.limbs.1 h.limbs.2.1 hv hk (by omega))
  have vr' : RegsPreserved (.x8 :: callerClob) s v := (ur.pcWeaken (by decide)).pcComp vr
  have v9 := (vr' .x9 (by decide)).trans h.x9
  have r3 := symRun_reloc eNSym eNi (CodeAt.sub codeAt_SG_pack_sig 167 2 (by decide)) v vp (by trivial)
  set t := eNSym.res.st.toState v _ with ht
  have tr : RegsPreserved [.x9] v t := regsPreserved_of_sym rfl v _
  have tm : ∀ a, t.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have h9 : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) + 8#64 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [BitVec.add_assoc]; exact congrArg (ADDR_SMALL_LIMBS + ·) (bv_ofNat_add (8 * i) 8)
  refine ⟨t, _, by decide, (r1.trans r2).trans r3, ⟨?_, ?_, ?_, ?_, vb.memEq tm, ((h.limbs.of_memEq um).buf vm).of_memEq tm⟩,
    (Fr.mk' ur (by decide) um).trans ((fr_of_buf vr (by decide) vm).trans (Fr.mk' tr (by decide) tm))⟩
  · rw [ht, SymState.toState_pc]; dsimp only [eNSym.res]
    have hc : CmpOp.eval .ltu (v.getReg .x9 + 8#64) (v.getReg .x18) = decide (i + 1 < 39) := by
      dsimp only [CmpOp.eval]; rw [v9, vr' .x18 (by decide), h.x18, h9, BitVec.ult, limbA (by omega)]
      exact decide_eq_decide.2 (by show _ < 0x1938 ↔ _; omega)
    by_cases h6 : i + 1 < 39
    · rw [pkIte_true (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_true h6), if_pos h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    · rw [pkIte_false (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_false h6), if_neg h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [tr .x8 (by decide), v8]; exact congrArg (0x50#64 + ·) (congrArg (BitVec.ofNat 64) (by omega))
  · rw [ht, SymState.toState_getReg]; dsimp only [eNSym.res, RegFile.get, E.eval, BinOp.eval]; rw [v9, h9]
  · rw [tr .x18 (by decide), vr' .x18 (by decide), h.x18]

/-- `CODE_pack_sig[162..171]`. -/
theorem ps_limbs (p : ParsedSig) (ls : List Nat) (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 162)) (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2599)
    (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) (hb : SigBytesAt s p 2599) (hl : LimbsAt s ls) :
    ∃ t k, k ≤ 1080 ∧ Steps signImage s k k t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 172) ∧ SigBytesAt t p 2758 ∧ Fr s t := by
  have r1 := symRun_reloc eISym eIi (CodeAt.sub codeAt_SG_pack_sig 162 2 (by decide)) s hpc (by trivial)
  set u := eISym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x9, .x18] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨v, k, hk, r2, h, vF⟩ := loop_run (Inv := InvL p ls) 39 25 (limb_step p ls hv) u
    ⟨by rw [hu, SymState.toState_pc]; dsimp only [eISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, (ur .x8 (by decide)).trans h8,
     by rw [hu, SymState.toState_getReg]; dsimp only [eISym.res, RegFile.get, E.eval, BinOp.eval]; rw [h19]; rfl,
     by rw [hu, SymState.toState_getReg]; dsimp only [eISym.res, RegFile.get, E.eval, BinOp.eval]; rw [h19]; rfl, hb.memEq um, hl.of_memEq um⟩
  have r3 := symRun_reloc eLSym eLi (CodeAt.sub codeAt_SG_pack_sig 169 2 (by decide)) v h.pc
    (by dsimp only [Result.obligs, Oblig.all, eLSym.res, Oblig.holds, Addr.eval, E.eval]; rw [h.x9]; decide)
  set w := eLSym.res.st.toState v _ with hw
  have wr : RegsPreserved [.x11, .x12] v w := regsPreserved_of_sym rfl v _
  have wm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  obtain ⟨t, r4, tp, -, tr, tm, tb⟩ := ps_store p 171 (jw 171) (ji 171 (SG_PC_store_le_bytes + 4#64)) rfl rfl (by decide) w
    (by rw [hw, SymState.toState_pc]; dsimp only [eLSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) (2599 + 4 * 39) 3 (BitVec.ofNat 64 (ls.getD 39 0))
    (by decide) (by decide) (by omega) ((wr .x8 (by decide)).trans h.x8)
    (by rw [hw, SymState.toState_getReg]; dsimp only [eLSym.res, RegFile.get, E.eval]; rw [h.x9]; exact h.limbs.2.2 39 (by omega)) rfl (h.out.memEq wm)
    (fun k hk => enc_limb h.limbs.1 h.limbs.2.1 hv (by omega) (by omega))
  exact ⟨t, _, by dsimp only [eISym.res, eLSym.res]; omega, ((r1.trans r2).trans r3).trans r4, tp, tb,
    ((Fr.mk' ur (by decide) um).trans vF).trans ((Fr.mk' wr (by decide) wm).trans (fr_of_buf tr (by decide) tm))⟩

/-! ### Prologue and return -/

/-- Registers saved at `N`. -/
def Saved (s t : MachineState) (N : Nat) : Prop :=
  t.getMem (BitVec.ofNat 64 (N + 0)) = s.getReg .x1 ∧
  t.getMem (BitVec.ofNat 64 (N + 8)) = s.getReg .x8 ∧
  t.getMem (BitVec.ofNat 64 (N + 16)) = s.getReg .x9 ∧
  t.getMem (BitVec.ofNat 64 (N + 24)) = s.getReg .x18 ∧
  t.getMem (BitVec.ofNat 64 (N + 32)) = s.getReg .x19 ∧
  t.getMem (BitVec.ofNat 64 (N + 40)) = s.getReg .x20 ∧
  t.getMem (BitVec.ofNat 64 (N + 48)) = s.getReg .x21 ∧
  t.getMem (BitVec.ofNat 64 (N + 56)) = s.getReg .x22 ∧
  t.getMem (BitVec.ofNat 64 (N + 64)) = s.getReg .x23

theorem sp_adr {x : Word} {N : Nat} (hx : x = BitVec.ofNat 64 (N + 80)) (o : Nat) (c : Word) (hc : BitVec.ofNat 64 80 + c = BitVec.ofNat 64 o) :
    x + c = BitVec.ofNat 64 (N + o) := by rw [hx, ← bv_ofNat_add, BitVec.add_assoc, hc, bv_ofNat_add]

theorem ps_prologue (s : MachineState) (hpc : s.pc = SG_PC_pack_sig) (N : Nat) (hN8 : N % 8 = 0) (hN : N + 80 ≤ 0x1000000)
    (hx : s.getReg .x2 = BitVec.ofNat 64 (N + 80)) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 2) ∧ t.getReg .x2 = BitVec.ofNat 64 N ∧
      RegsPreserved [.x2, .x29] s t ∧ MemEqOutside [(N, N + 80)] s t ∧ Saved s t N := by
  -- `addi sp, sp, -80; jal t4, save + 16` (`SgSave`): the shared save block stores `s7 .. s0, ra`.
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨t, st, tp, t2, tr, ts, tm⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_pack_sig 0 2 (by decide +kernel)) 4 (by decide)
    0xfb0#12 2176#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) N
    (SgSave.sp_sub 80 _ hx (by decide) (by decide) (by omega)) hN8 (by rw [hms]; omega)
  refine ⟨t, st, tp.trans (by decide), t2, fun r hr => tr r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide)),
    SgSave.save_out (by omega) tm 80 (by decide), ?_⟩
  exact ⟨SgSave.slot_at ts 12 0 (by decide) (by decide) rfl, SgSave.slot_at ts 11 8 (by decide) (by decide) rfl,
    SgSave.slot_at ts 10 16 (by decide) (by decide) rfl, SgSave.slot_at ts 9 24 (by decide) (by decide) rfl,
    SgSave.slot_at ts 8 32 (by decide) (by decide) rfl, SgSave.slot_at ts 7 40 (by decide) (by decide) rfl,
    SgSave.slot_at ts 6 48 (by decide) (by decide) rfl, SgSave.slot_at ts 5 56 (by decide) (by decide) rfl,
    SgSave.slot_at ts 4 64 (by decide) (by decide) rfl⟩

/-- `restore_s7`. -/
theorem ps_restore (s0 s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 172)) (N : Nat) (hN8 : N % 8 = 0) (hN : N + 80 ≤ 0x1000000)
    (hx : s.getReg .x2 = BitVec.ofNat 64 N) (hs : Saved s0 s N) (h0 : s0.getReg .x2 = BitVec.ofNat 64 (N + 80))
    (hr : RegsPreserved (.x2 :: .x19 :: bodyClob) s0 s) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hA : ∀ o ≤ 64, o % 8 = 0 → accessValid (BitVec.ofNat 64 (N + o)) 8 = true := fun o ho h8 => by
    have : (BitVec.ofNat 64 (N + o)).toNat = N + o := bv_ofNat_toNat_of_lt (by omega)
    exact pkAcc (by rw [this]; omega) (by rw [this]; omega)
  have r1 := symRun_reloc eJSym eJi (CodeAt.sub codeAt_SG_pack_sig 172 2 (by decide)) s hpc (by trivial)
  set u := eJSym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u2 := (ur .x2 (by decide)).trans hx
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (N + 80) := by
    rw [hu, SymState.toState_getReg]; dsimp only [eJSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hx]; exact bv_ofNat_add N 80
  have up : u.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 4) := by rw [hu, SymState.toState_pc]; dsimp only [eJSym.res, E.eval]; rfl
  have b0 : u.getReg .x2 + 0#64 = BitVec.ofNat 64 (N + 0) := by rw [u2]; exact bv_ofNat_add N 0
  have b8 : u.getReg .x2 + 8#64 = BitVec.ofNat 64 (N + 8) := by rw [u2]; exact bv_ofNat_add N 8
  have b16 : u.getReg .x2 + 16#64 = BitVec.ofNat 64 (N + 16) := by rw [u2]; exact bv_ofNat_add N 16
  have b24 : u.getReg .x2 + 24#64 = BitVec.ofNat 64 (N + 24) := by rw [u2]; exact bv_ofNat_add N 24
  have b32 : u.getReg .x2 + 32#64 = BitVec.ofNat 64 (N + 32) := by rw [u2]; exact bv_ofNat_add N 32
  have b40 : u.getReg .x2 + 40#64 = BitVec.ofNat 64 (N + 40) := by rw [u2]; exact bv_ofNat_add N 40
  have b48 : u.getReg .x2 + 48#64 = BitVec.ofNat 64 (N + 48) := by rw [u2]; exact bv_ofNat_add N 48
  have b56 : u.getReg .x2 + 56#64 = BitVec.ofNat 64 (N + 56) := by rw [u2]; exact bv_ofNat_add N 56
  have b64 : u.getReg .x2 + 64#64 = BitVec.ofNat 64 (N + 64) := by rw [u2]; exact bv_ofNat_add N 64
  have r2 := symRun_reloc eRSym eRi (CodeAt.sub codeAt_SG_restore 4 10 (by decide)) u up
    (by dsimp only [Result.obligs, Oblig.all, eRSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [b0, b8, b16, b24, b32, b40, b48, b56, b64]
        exact ⟨hA 0 (by decide) rfl, hA 8 (by decide) rfl, hA 16 (by decide) rfl, hA 24 (by decide) rfl, hA 32 (by decide) rfl, hA 40 (by decide) rfl,
          hA 48 (by decide) rfl, hA 56 (by decide) rfl, hA 64 (by decide) rfl⟩)
  set v := eRSym.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] u v := regsPreserved_of_sym rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; dsimp only [eRSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  obtain ⟨m0, m8, m16, m24, m32, m40, m48, m56, m64⟩ := hs
  have v0 : v.getReg .x1 = s0.getReg .x1 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval]; rw [u2, um]; exact m0
  have v8 : v.getReg .x8 = s0.getReg .x8 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b8, um]; exact m8
  have v16 : v.getReg .x9 = s0.getReg .x9 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b16, um]; exact m16
  have v24 : v.getReg .x18 = s0.getReg .x18 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b24, um]; exact m24
  have v32 : v.getReg .x19 = s0.getReg .x19 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b32, um]; exact m32
  have v40 : v.getReg .x20 = s0.getReg .x20 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b40, um]; exact m40
  have v48 : v.getReg .x21 = s0.getReg .x21 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b48, um]; exact m48
  have v56 : v.getReg .x22 = s0.getReg .x22 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b56, um]; exact m56
  have v64 : v.getReg .x23 = s0.getReg .x23 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b64, um]; exact m64
  have v2 : v.getReg .x2 = s0.getReg .x2 := by rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval]; rw [u5, h0]
  have r3 := Steps.of_ret codeAt_SG_restore 14 rfl v vp
  refine ⟨_, (r1.trans r2).trans r3, by rw [← v0]; rfl, fun r h => ?_, fun a => by rw [MachineState.getMem_setPC, vm, um]⟩
  rw [MachineState.getReg_setPC]
  by_cases h1 : r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [vr r (by revert h h1; cases r <;> decide), ur r (by revert h h1; cases r <;> decide), hr r (by revert h h1; cases r <;> decide)]

theorem readBuffer_of_sigBytesAt {t : MachineState} {p : ParsedSig} (hsig : SigBytesAt t p 2758) : readBuffer t 80 S_BYTES = encodeSig p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' : i < 8 * 2758 := hi
  rw [readBuffer_getLsbD t 80 S_BYTES i hi, ← bv_ofNat_add, show BitVec.ofNat 64 80 + BitVec.ofNat 64 (i / 8) = 0x50#64 + BitVec.ofNat 64 (i / 8) from rfl,
    hsig (i / 8) (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt i (by decide)), Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega]

/-! ### The whole routine -/

/-- **`pack_sig` writes `encodeSig p`.** -/
theorem packSig : PackSpec := by
  intro s p nds gd hpc hgp htp hp hmk hhi hstr hro hsig hdg hsp hhs
  have hin : ∀ j < 36, InMerkle (nds.getD j 0) := fun j _ => by
    by_cases h : j < nds.length
    · rw [List.getD_eq_getElem _ _ h]; exact hmk _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ (by omega)]; show (0 : Node).toNat < MERKLE_RADIX; decide
  have hhN : ∀ j < 36, hiN p j = (nds.getD j 0).toNat / 2 ^ 120 := fun j hj => (dif_pos hj).trans (hhi ⟨j, hj⟩)
  have sS : PkIn s p := ⟨hsig.r0, hsig.r1, fun l => (hsig.ctr l.val l.isLt).trans (congrArg _ (dif_pos l.isLt)), hsig.top, hsig.carried, hsig.chains⟩
  have sN : NdIn s nds gd.pos := ⟨hsig.nodes, hdg.leaf 1 (by decide), hdg.leaf 3 (by decide)⟩
  have sD : Digs s p 4 9 := fun k h1 h2 => by
    obtain ⟨t, rfl⟩ : ∃ t, k = 4 + t := ⟨k - 4, by omega⟩
    rw [dig_head p (by omega)]
    refine (hsig.nonce t (by omega)).trans (congrArg _ ?_)
    have ht : t < 5 := by omega
    interval_cases t <;> rfl
  obtain ⟨h8, hlo, -⟩ := hsp
  have hhi' : (s.getReg .x2).toNat ≤ 0xffe7f0 := by unfold RO_R0 at hhs; omega
  have hlo' : 0x118000 + 80 ≤ (s.getReg .x2).toNat := le_trans (by decide) hlo
  obtain ⟨N, hN⟩ : ∃ N, (s.getReg .x2).toNat = N + 80 := ⟨(s.getReg .x2).toNat - 80, by omega⟩
  have hx : s.getReg .x2 = BitVec.ofNat 64 (N + 80) := by rw [← hN, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hstk : stk s 80 = (N, N + 80) := by unfold stk; rw [hN, Nat.add_sub_cancel]
  obtain ⟨a, r1, ap, a2, ar, am, as⟩ := ps_prologue s hpc N (by omega) (by omega) hx
  have aS : PkIn a p := pkIn_of_memEqOutside sS am (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
  have aO : RodataAt a := rodataAt_of_memEqOutside hro am (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; show N + 80 ≤ 0xfffa70; omega)
  have aN : NdIn a nds gd.pos := ndIn_of_memEqOutside sN am (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
  have aD : Digs a p 4 9 := sD.keep (by decide) am (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)
  have a3 : a.getReg .x3 = 0x1000#64 := (ar .x3 (by decide)).trans hgp
  have a4 : a.getReg .x4 = 0x1000000#64 := (ar .x4 (by decide)).trans htp
  obtain ⟨b, r2, bp, b19, b20, br, bm, bd, bmid, blimbs⟩ := ps_digs p hp a ap a3 aS aD
  have b3 : b.getReg .x3 = 0x1000#64 := (br .x3 (by decide)).trans a3
  have b4 : b.getReg .x4 = 0x1000000#64 := (br .x4 (by decide)).trans a4
  obtain ⟨c, kc, hkc, r3, cI, cF⟩ := ps_chains p b bp (pkIn_of_memEqOutside aS bm (by decide) (by decide)) b19 b20 bd bmid blimbs
  obtain ⟨d, kd, hkd, r4, dI, dF⟩ := ps_nodes hin hhN c cI ((cF.1 .x3 (by decide)).trans b3) ((cF.1 .x4 (by decide)).trans b4) (cF.nd (ndIn_of_memEqOutside aN bm (by decide) (by decide))) (cF.ro (rodataAt_of_memEqOutside aO bm (by decide)))
  obtain ⟨e, ke, hke, r5, eI, eF⟩ := ps_bits hstr d ((dF.1 .x3 (by decide)).trans ((cF.1 .x3 (by decide)).trans b3)) dI
  obtain ⟨f, kf, hkf, r6, fI, fF⟩ := ps_salt p e ((eF.1 .x3 (by decide)).trans ((dF.1 .x3 (by decide)).trans ((cF.1 .x3 (by decide)).trans b3))) eI
  have bf : Fr b f := ((cF.trans dF).trans eF).trans fF
  obtain ⟨ls, g, kg, cg, hkg, hcg, r7, gp, gr, gm, gl, gv⟩ := ps_horner_spec p hp f fI.pc ((bf.1 .x4 (by decide)).trans b4) (bf.ro (rodataAt_of_memEqOutside aO bm (by decide))) fI.digs fI.limbs fI.x19
  have gF : Fr f g := ⟨gr.pcWeaken (by decide), gm.pcWeaken (by decide)⟩
  obtain ⟨h, kh, hkh, r8, hp', hb, hF⟩ := ps_limbs p ls gv g gp ((gr .x8 (by decide)).trans fI.x8) ((gr .x19 (by decide)).trans fI.x19) (fI.out.of_memEqOutside (by decide) gm (by decide)) gl
  have bh : Fr b h := (bf.trans gF).trans hF
  have ah : MemEqOutside bodyRange a h := (bm.pcWeaken (by decide)).trans bh.2
  have far : ∀ o ≤ 64, h.getMem (BitVec.ofNat 64 (N + o)) = a.getMem (BitVec.ofNat 64 (N + o)) := fun o ho => ah _ fun r hr => by
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [bodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> (right; dsimp only; omega)
  have hS : Saved s h N := by
    obtain ⟨m0, m8, m16, m24, m32, m40, m48, m56, m64⟩ := as
    exact ⟨(far 0 (by decide)).trans m0, (far 8 (by decide)).trans m8, (far 16 (by decide)).trans m16, (far 24 (by decide)).trans m24, (far 32 (by decide)).trans m32,
      (far 40 (by decide)).trans m40, (far 48 (by decide)).trans m48, (far 56 (by decide)).trans m56, (far 64 (by decide)).trans m64⟩
  obtain ⟨t, r9, tp, tr, tm⟩ := ps_restore s h hp' N (by omega) (by omega) ((bh.1 .x2 (by decide)).trans ((br .x2 (by decide)).trans a2)) hS hx
    (((ar.pcWeaken (by decide)).pcComp (br.pcWeaken (by decide))).pcComp (bh.1.pcWeaken (by decide)))
  refine ⟨t, _, _, ?_, ?_, (((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans r9, ⟨tp, tr, ?_⟩,
    readBuffer_of_sigBytesAt (hb.memEq tm)⟩
  · omega
  · omega
  · rw [hstk]; intro x hx
    rw [tm, ah x fun r hr => hx r (by revert hr; simp only [bodyRange, List.mem_cons, List.not_mem_nil, or_false]; tauto), am x fun r hr => hx r (by
      simp only [List.mem_singleton] at hr; subst hr; simp)]

end ShrincsGolfCandidate.S2769.Machine.PackP
