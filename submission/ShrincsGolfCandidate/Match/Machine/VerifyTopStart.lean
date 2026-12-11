import ShrincsGolfCandidate.Match.Machine.VfBoot
import ShrincsGolfCandidate.Match.Machine.VerifyTopRun

/-! # The verify program, from its start to the counting tables -/

namespace ShrincsGolfCandidate.S2769.Machine.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {pk : PublicKey}

/-- Writes of a block at constant addresses. -/
theorem writes {st : SymState} {ws : List (Nat × Nat)} (s : MachineState) (pc : Word)
    (h : (st.mem.all fun kv => kv.1.base.isNone && ws.any fun w => decide (w.1 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < w.2)) = true) :
    MemEqOutside ws s (st.toState s pc) := by
  refine SymState.memEqOutside s pc fun kv hkv a ha he => ?_
  have h1 := List.all_eq_true.mp h kv hkv
  obtain ⟨⟨b, off⟩, v⟩ := kv
  cases b with
  | some b => simp at h1
  | none =>
    simp only [Option.isNone_none, Bool.true_and, List.any_eq_true, decide_eq_true_eq] at h1
    obtain ⟨w, hw, h2⟩ := h1
    have := ha w hw
    rw [he] at this
    simp only [Addr.eval] at this
    omega

/-- Verification after the top sibling. A function of `o`: the kernel must not evaluate `authTopJoin`. -/
def afterJoin (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (o : Option Nat) : OracleComp HashSpec Bool :=
  match o with
  | none => pure false
  | some top =>
    if !padOK gd.pos p then pure false
    else ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)
/-- Verification after a good digest. -/
def afterDigest (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry : Nat) : OracleComp HashSpec Bool := afterJoin pk p gd (authTopJoin p.authTopRem carry)

/-- The received signature. -/
structure Raw (s : MachineState) (p : ParsedSig) : Prop where
  ex : ∃ sig, readBuffer s 80 S_BYTES = sig ∧ decodeSig sig = some p
theorem Raw.keep {s t : MachineState} {p : ParsedSig} (h : Raw s p) (e : EqOn rawR s t) : Raw t p := by
  obtain ⟨sig, h1, h2⟩ := h.ex
  exact ⟨sig, (raw_keep e).trans h1, h2⟩

/-- Storing the top sibling, then `path_slots`, whose `padOK` always holds. -/
theorem slots_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 35) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s) (hr : Raw s p)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (t0 : s.getReg .x29 = BitVec.ofNat 64 (top * 2 ^ mBit 3 1)) (t1 : s.getReg .x30 = BitVec.ofNat 64 (top * 2 ^ mBit 3 1 / 2 ^ 64)) :
    Sim s (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 180297 178297 Done := by
  refine Sim.steps (blk v50 (by decide) s hpc trivial) 10 (by decide) (by decide) (n := 180287) (K := 178287) ?_
  have hw : MemEqOutside [(0x3520, 0x3540)] s (v50.res.toState s) := writes s _ (by decide)
  set u := v50.res.toState s
  have fu : Fr pk u := hf.next rfl rfl rfl hw (by decide) (by decide)
  have su := sig_keep hsig (eqOn hw (by decide))
  have du := dg_keep hgd (eqOn hw (by decide))
  have au : TopSlot u top := ⟨t0, t1, rfl⟩
  have zu1 : Zero u 0x10000 := zero_keep z1 (eqOn hw (by decide))
  have zu2 : Zero u 0x28000 := zero_keep z2 (eqOn hw (by decide))
  obtain ⟨sig, r1, r2⟩ := (hr.keep (eqOn hw (by decide))).ex
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, hpad, h4⟩ := PS u sig p gd rfl fu.x3 fu.x4 fu.ro r1 r2 su du
  refine Sim.steps hst 1340 hk hc (n := 178947) (K := 176947) ?_
  rw [if_neg (by simp [hpad])]
  exact (dp_run HT _ (rpc 42 h1 rfl (by decide)) gd p top (fu.next (h2 .x2 (by decide)) (h2 .x3 (by decide)) (h2 .x4 (by decide)) h3 (by decide) (by decide)) hp
    (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide))) hb h4 (top_keep au (eqOn h3 (by decide)))
    (zero_keep zu1 (eqOn h3 (by decide))) (zero_keep zu2 (eqOn h3 (by decide)))).mono (by decide) (by decide)

/-- A number below `2 ^ 109`, shifted by 19 bits in two words. -/
theorem shl19 {V : Nat} (hV : V < 2 ^ 109) : BitVec.ofNat 64 (V % 2 ^ 64) <<< 19 = BitVec.ofNat 64 (V * 2 ^ 19) ∧
    (BitVec.ofNat 64 (V / 2 ^ 64) <<< 19 ||| BitVec.ofNat 64 (V % 2 ^ 64) >>> 45) = BitVec.ofNat 64 (V * 2 ^ 19 / 2 ^ 64) := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      show V / 2 ^ 64 % 2 ^ 64 * 2 ^ 19 % 2 ^ 64 = 2 ^ 19 * (V / 2 ^ 64) by omega, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega

/-- The joined number `r * T + c`, shifted, as the program computes it. -/
theorem join_math {r T c : Nat} (hT : T = 108200) (hr : r < AUTH_TOP_HI * 2 ^ 80) (hc : c < T) {a0 a1 wT w8 : Word} (h0 : a0 = BitVec.ofNat 64 (r % 2 ^ 64))
    (h1 : a1 = BitVec.ofNat 64 (r / 2 ^ 64)) (h2 : wT = BitVec.ofNat 64 T) (h3 : w8 = BitVec.ofNat 64 c) :
    r * T + c < 2 ^ 109 ∧ (a0 * wT + w8) <<< 19 = BitVec.ofNat 64 ((r * T + c) * 2 ^ 19) ∧
    ((rv64_mulhu a0 wT + a1 * wT + if (a0 * wT + w8).ult w8 = true then 1 else 0) <<< 19 ||| (a0 * wT + w8) >>> 45) = BitVec.ofNat 64 ((r * T + c) * 2 ^ 19 / 2 ^ 64) := by
  have hV : r * T + c < 2 ^ 109 := by subst hT; unfold AUTH_TOP_HI at hr; omega
  obtain ⟨m1, m2, -, -⟩ := u128_mul_add_merkle (rem := r) (T := T) (carry := c) (by omega) (by omega) (by omega)
  rw [← h0, ← h1, ← h2, ← h3] at m2
  rw [← h0, ← h2, ← h3] at m1
  obtain ⟨q1, q2⟩ := shl19 hV
  rw [← m1] at q1
  rw [← m1, ← m2] at q2
  exact ⟨hV, q1, q2⟩

theorem afterDigest_eq (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry V : Nat) (hV : p.authTopRem * HMSG_T + carry = V) :
    afterDigest pk p gd carry = if V * 2 ^ mBit 3 1 < MERKLE_RADIX then
      (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p V 3 0 m >>= fun o => pure (final pk o)) else pure false := by
  have e : authTopJoin p.authTopRem carry = if V * 2 ^ mBit 3 1 < MERKLE_RADIX then some V else none := by rw [← hV]; rfl
  unfold afterDigest
  rewrite [e]
  by_cases h : V * 2 ^ mBit 3 1 < MERKLE_RADIX
  · rewrite [if_pos h, if_pos h]; rfl
  · rewrite [if_neg h, if_neg h]; rfl

/-- The modulus in the data section. -/
theorem ro_T : roWords.getD 70 0 = BitVec.ofNat 64 HMSG_T := by decide +kernel

/-- The carried part of the top sibling. -/
theorem join_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 18) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (hc : carry < HMSG_T) (hf : Fr pk s)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 carry) : Sim s (afterDigest pk p gd carry) 180327 178327 Done := by
  have hgp := hf.x3; have htp := hf.x4
  refine Sim.steps (blk v29 (by decide) s hpc (by
    simp only [Result.obligs, v29.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, htp]; decide)) 30 (by decide) (by decide) (n := 180297) (K := 178297) ?_
  have hr : p.authTopRem < AUTH_TOP_HI * 2 ^ 80 := hp.2.2.1
  have hT : s.getMem 16776352#64 = BitVec.ofNat 64 HMSG_T := (hf.ro 70 (by decide)).trans ro_T
  have c0 : s.getMem 4240#64 = BitVec.ofNat 64 (p.authTopRem % 2 ^ 64) := hsig.top.1.trans (by
    apply BitVec.eq_of_toNat_eq; simp)
  have c1 : s.getMem 4248#64 = BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) := hsig.top.2
  obtain ⟨hV', q1, q2⟩ := join_math (T := HMSG_T) rfl hr hc c0 c1 hT h8
  generalize hV : p.authTopRem * HMSG_T + carry = V at hV' q1 q2
  have x29 : (v29.res.toState s).getReg .x29 = BitVec.ofNat 64 (V * 2 ^ mBit 3 1) := by
    simp only [Result.toState_getReg, v29.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hgp, htp]; exact q1
  have x30 : (v29.res.toState s).getReg .x30 = BitVec.ofNat 64 (V * 2 ^ mBit 3 1 / 2 ^ 64) := by
    simp only [Result.toState_getReg, v29.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hgp, htp]; exact q2
  have pc1 : (v29.res.toState s).pc = if (!((v29.res.toState s).getReg .x30 >>> 56).ult 135#64) then PV 60 else PV 35 := by
    simp only [Result.toState_pc, Result.toState_getReg, v29.res, RegFile.get, E.eval, CmpOp.eval, BinOp.eval, Addr.eval, hgp, htp]; rfl
  have ft : Fr pk (v29.res.toState s) := hf.same rfl rfl rfl fun _ => rfl
  have wt : Raw (v29.res.toState s) p := hraw.keep fun _ _ => rfl
  have gt : SigInMem (v29.res.toState s) p := sig_keep hsig fun _ _ => rfl
  have dt : DigMem (v29.res.toState s) gd := dg_keep hgd fun _ _ => rfl
  have y1 : Zero (v29.res.toState s) 0x10000 := z1
  have y2 : Zero (v29.res.toState s) 0x28000 := z2
  clear q1 q2 hT c0 c1
  generalize v29.res.toState s = t at *
  have hcmp : (t.getReg .x30 >>> 56).ult 135#64 = decide (V * 2 ^ mBit 3 1 < MERKLE_RADIX) := by
    have e19 : 2 ^ mBit 3 1 = 2 ^ 19 := rfl
    rw [x30, e19, BitVec.ult, bv_shr_ofNat_toNat _ 56 (by omega), show (135#64 : Word).toNat = 135 from rfl, show MERKLE_RADIX = 135 * 2 ^ 120 from rfl]
    congr 1; rw [eq_iff_iff]; omega
  rw [afterDigest_eq pk p gd carry V hV]
  by_cases h : V * 2 ^ mBit 3 1 < MERKLE_RADIX
  · rw [hcmp, decide_eq_true h, if_neg (by decide)] at pc1
    rw [if_pos h]
    exact slots_run HT PS _ pc1 gd p V ft wt hp gt dt h y1 y2 x29 x30
  · rw [hcmp, decide_eq_false h, if_pos (by decide)] at pc1
    rw [if_neg h]
    exact (fail_run _ pc1).mono (by decide) (by decide)

/-- Verification after the decoded digest. -/
def afterDecode (pk : PublicKey) (p : ParsedSig) (d : Option (GoodDigest × Nat)) : OracleComp HashSpec Bool :=
  match d with
  | none => pure false
  | some (gd, carry) => afterDigest pk p gd carry
/-- Verification after the first hash call. -/
def afterHash (pk : PublicKey) (p : ParsedSig) (a : BitVec 256) : OracleComp HashSpec Bool := afterDecode pk p (decodeHMsg a)

theorem carry_lt {a : BitVec 256} {gd : GoodDigest} {carry : Nat} (h : decodeHMsg a = some (gd, carry)) : carry < HMSG_T := by
  unfold decodeHMsg at h
  split at h
  · have := congrArg Prod.snd (Option.some.inj h)
    simp only at this
    rw [← this]; exact Nat.mod_lt _ (by decide)
  · cases h

/-- `check_hmsg` and `decode_hmsg_fields`. -/
theorem dig_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 14) (p : ParsedSig) (a : BitVec 256) (hf : Fr pk s) (hh : HoutAt s a)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) : Sim s (afterHash pk p a) 181004 179004 Done := by
  refine Sim.steps (blk v25 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 181003) (K := 179003) ?_
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4⟩ := checkHmsg_spec codeAt_VF_check_hmsg (v25.res.toState s) rfl hf.x3 hf.x4 a hf.ro hh
  refine Sim.steps hst 73 (by omega) hc (n := 180930) (K := 178930) ?_
  replace h3 : ∀ b, t.getMem b = s.getMem b := fun b => h3 b (by simp)
  have pt := rpc 15 h1 rfl (by decide)
  have p1 : (v26.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 60 else PV 16 := rfl
  refine Sim.steps (blk v26 (by decide) t pt trivial) 1 (by decide) (by decide) (n := 180929) (K := 178929) ?_
  unfold afterHash
  cases hd : decodeHMsg a with
  | none =>
    rw [hd] at h4
    rw [h4, if_pos (by decide)] at p1
    exact (fail_run _ p1).mono (by decide) (by decide)
  | some q =>
    obtain ⟨gd, carry⟩ := q
    rw [hd] at h4
    obtain ⟨r0, r1, r2, r3⟩ := h4
    rw [r0, if_neg (by decide)] at p1
    refine Sim.steps (blk v27 (by decide) _ p1 trivial) 2 (by decide) (by decide) (n := 180927) (K := 178927) ?_
    set u := v27.res.toState (v26.res.toState t)
    have hu : ∀ b, u.getMem b = s.getMem b := h3
    have fu : Fr pk u := hf.same (h2 .x2 (by decide)) (h2 .x3 (by decide)) (h2 .x4 (by decide)) hu
    obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := decodeHmsgFields_spec codeAt_VF_decode_hmsg_fields u rfl fu.x3 fu.x4 a gd carry
      (hout_keep hh fun b _ => hu b) fu.mt hd r2 r3
    refine Sim.steps hst' 600 (by omega) hc' (n := 180327) (K := 178327) ?_
    exact join_run HT PS w (rpc 18 g1 rfl (by decide)) gd p carry (carry_lt hd) (fu.next (g2 .x2 (by decide)) (g2 .x3 (by decide)) (g2 .x4 (by decide)) g3 (by decide) (by decide))
      ((hraw.keep fun b _ => hu b).keep (eqOn g3 (by decide))) hp
      (sig_keep (sig_keep hsig fun b _ => hu b) (eqOn g3 (by decide))) (digMem_of g4) (zero_keep (zero_keep z1 fun b _ => hu b) (eqOn g3 (by decide)))
      (zero_keep (zero_keep z2 fun b _ => hu b) (eqOn g3 (by decide))) ((g2 .x8 (by decide)).trans r1)

private theorem msg_copy_step (s : MachineState) (k : Nat) (hk : k < 4)
    (hpc : s.pc = PV 8) (hgp : s.getReg .x3 = 0x1000#64) (h5 : s.getReg .x5 = BitVec.ofNat 64 (8 * k)) :
    ∃ t, Steps verifyImage s 5 5 t ∧ t.pc = (if k = 0 then PV 13 else PV 8) ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = s.getReg .x4 ∧
      (k > 0 → t.getReg .x5 = BitVec.ofNat 64 (8 * (k - 1))) ∧
      (∀ a, t.getMem a = if a = BitVec.ofNat 64 (0x1018 + 8 * k) then s.getMem (BitVec.ofNat 64 (48 + 8 * k)) else s.getMem a) := by
  have hobl : vLoop.res.obligs s := by
    simp only [Result.obligs, vLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hgp, h5]
    interval_cases k <;> decide
  have hst := blk vLoop (by decide) s hpc hobl
  refine ⟨vLoop.res.toState s, hst, ?_, rfl, hgp, rfl, ?_, ?_⟩
  · simp only [Result.toState_pc, vLoop.res, E.eval, BinOp.eval, CmpOp.eval, h5]
    interval_cases k <;> decide
  · intro hk0
    simp only [Result.toState_getReg, vLoop.res, RegFile.get, E.eval, BinOp.eval, h5]
    interval_cases k <;> first | omega | rfl
  · intro a
    simp only [Result.toState_getMem, vLoop.res, memEval, Addr.eval, E.eval, BinOp.eval, hgp, h5]
    interval_cases k <;> rfl

/-- The message hash (R4: 6-word copy loop, `0x1038` already 0). -/
theorem hash_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 1) (p : ParsedSig) (msg : Message) (hf : Fr pk s) (hmsg : MsgInMem s msg)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) (hz56 : s.getMem 0x1038#64 = 0#64) :
    Sim s (hQuery (wireHMsg p.r msg) >>= afterHash pk p) 181038 179037 Done := by
  have hgp := hf.x3
  have st1 := blk v1 (by decide) s hpc (by
    simp only [Result.obligs, v1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)
  set s1 := v1.res.toState s with hs1
  have m1 : ∀ a, s1.getMem a = if a = 0x1010#64 then (p.r.extractLsb' 64 33).setWidth 64
      else if a = 0x1008#64 then p.r.extractLsb' 0 64
      else if a = 0x1000#64 then BitVec.ofNat 64 TAG_H_MSG else s.getMem a := fun a => by
    simp only [hs1, Result.toState_getMem, v1.res, memEval, Addr.eval, E.eval, hgp]
    change (if a = 0x1010#64 then s.getMem (0x1060#64 + 8#64) else if a = 0x1008#64 then s.getMem 0x1060#64 else if a = 0x1000#64 then BitVec.ofNat 64 TAG_H_MSG else s.getMem a) = _
    rw [hsig.r0, hsig.r1]
  obtain ⟨s2, st2, p2, s2_2, s2_3, s2_4, s2_5, m2⟩ := msg_copy_step s1 3 (by decide) rfl hgp rfl
  obtain ⟨s3, st3, p3, s3_2, s3_3, s3_4, s3_5, m3⟩ := msg_copy_step s2 2 (by decide) p2 s2_3 (s2_5 (by decide))
  obtain ⟨s4, st4, p4, s4_2, s4_3, s4_4, s4_5, m4⟩ := msg_copy_step s3 1 (by decide) p3 s3_3 (s3_5 (by decide))
  obtain ⟨s5, st5, p5, s5_2, s5_3, s5_4, -, m5⟩ := msg_copy_step s4 0 (by decide) p4 s4_3 (s4_5 (by decide))
  have st6 := blk v13 (by decide) s5 p5 trivial
  set u := v13.res.toState s5 with hu
  have mu : ∀ a, u.getMem a = s5.getMem a := fun a => by simp [hu, Result.toState_getMem, v13.res, memEval]
  have stAll : Steps verifyImage s 28 28 u := ((((st1.trans st2).trans st3).trans st4).trans st5).trans st6
  refine Sim.steps stAll 28 le_rfl le_rfl (n := 181010) (K := 179009) ?_
  have hw : MemEqOutside [(0x1000, 0x1040)] s u := fun a ha => by
    have h' := ha (0x1000, 0x1040) (by simp)
    rw [mu, m5, if_neg (by rintro rfl; revert h'; decide), m4, if_neg (by rintro rfl; revert h'; decide),
      m3, if_neg (by rintro rfl; revert h'; decide), m2, if_neg (by rintro rfl; revert h'; decide),
      m1, if_neg (by rintro rfl; revert h'; decide), if_neg (by rintro rfl; revert h'; decide),
      if_neg (by rintro rfl; revert h'; decide)]
  have u2 : u.getReg .x2 = s.getReg .x2 := s5_2.trans (s4_2.trans (s3_2.trans s2_2))
  have u3 : u.getReg .x3 = 0x1000#64 := s5_3
  have u4 : u.getReg .x4 = s.getReg .x4 := s5_4.trans (s4_4.trans (s3_4.trans s2_4))
  have upc : u.pc = VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) := rfl
  have ura : u.getReg .x1 = PV 14 := rfl
  have hbuf : ∀ j < 8, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) =
      (fun j => match j with
        | 0 => BitVec.ofNat 64 TAG_H_MSG
        | 1 => p.r.extractLsb' 0 64
        | 2 => (p.r.extractLsb' 64 33).setWidth 64
        | 3 => msg.extractLsb' 0 64
        | 4 => msg.extractLsb' 64 64
        | 5 => msg.extractLsb' 128 64
        | 6 => msg.extractLsb' 192 64
        | _ => 0#64) j := fun j hj => by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; rfl
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; rfl
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; rfl
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; exact hmsg 0 (by decide)
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; exact hmsg 1 (by decide)
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; exact hmsg 2 (by decide)
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; exact hmsg 3 (by decide)
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; exact hz56
  have hh := hash64Go_spec codeAt_VF_hash_merge_m u upc u3 _ hbuf
  have hqeq : mkQuery 1 le_rfl (fun j => match j with
        | 0 => BitVec.ofNat 64 TAG_H_MSG
        | 1 => p.r.extractLsb' 0 64
        | 2 => (p.r.extractLsb' 64 33).setWidth 64
        | 3 => msg.extractLsb' 0 64
        | 4 => msg.extractLsb' 64 64
        | 5 => msg.extractLsb' 128 64
        | 6 => msg.extractLsb' 192 64
        | _ => 0#64) = wireHMsg p.r msg := rfl
  rw [hqeq] at hh
  refine Sim.bind (n := 6) (K := 5) (n' := 181004) (K' := 179004)
    (P := fun t a => t.pc = PV 14 ∧ t.getReg .x2 = u.getReg .x2 ∧ t.getReg .x3 = u.getReg .x3 ∧ t.getReg .x4 = u.getReg .x4 ∧
      HoutAt t a ∧ MemEqOutside [(0x1040, 0x1060)] u t) (SimRun.conseq hh le_rfl ?_) ?_
  · rintro t a c ⟨h1, -, -, -, -, ha0, ha1, ha2, ha3, hr, hm, rfl⟩ _
    refine ⟨⟨by rw [h1, ura]; decide, hr .x2 (by decide), hr .x3 (by decide), hr .x4 (by decide), fun i hi => ?_, hm⟩, by dsimp only; omega⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [by simpa using ha0, ha1, ha2, ha3]
  · rintro t a ⟨tpc, t2, t3, t4, ha, hm'⟩
    have hm : MemEqOutside [(0x1000, 0x1060)] s t := fun b hb => by
      have hb' := hb _ (List.mem_singleton.mpr rfl)
      rw [hm' b (by simp only [List.mem_singleton, forall_eq]; omega)]
      exact hw b (by simp only [List.mem_singleton, forall_eq]; omega)
    exact dig_run HT PS t tpc p a (hf.next (t2.trans u2) (t3.trans (u3.trans hgp.symm)) (t4.trans u4) hm (by decide) (by decide)) ha (hraw.keep (eqOn hm (by decide))) hp (sig_keep hsig (eqOn hm (by decide)))
      (zero_keep z1 (eqOn hm (by decide))) (zero_keep z2 (eqOn hm (by decide)))

theorem parsed_eq (msg : Message) (p : ParsedSig) : verifyParsedM pk msg p = hQuery (wireHMsg p.r msg) >>= afterHash pk p := by
  unfold verifyParsedM
  refine bind_congr fun a => ?_
  unfold afterHash
  rcases decodeHMsg a with _ | ⟨gd, carry⟩
  · rfl
  · unfold afterDecode afterDigest
    generalize authTopJoin = J
    simp only
    cases J p.authTopRem carry <;> rfl

/-- The whole program. -/
theorem all_run (UN : UnpackSpec) (HT : HtSpec) (PS : PathSpec) (msg : Message) (sig : Sig) : Sim (initialState vfSub .verify (msg, pk, sig)) (verifyIdeal pk msg sig) 257974 255973 Done := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := verify_init msg pk sig
  set s := initialState vfSub .verify (msg, pk, sig)
  obtain ⟨u, hst0, hu1, hux1, hux2, hux3, hux4, ⟨hr0, hr1, hr14, hmt, hro⟩, hlo, -⟩ := Rodec.vf_rodec s h1 h2 h6
  refine Sim.steps hst0 14935 le_rfl le_rfl (n := 243039) (K := 241038) ?_
  have eqlo : ∀ rs : List (Nat × Nat), (rs.all fun r => decide (r.2 ≤ RO_R0)) = true → EqOn rs s u := fun rs hrs a ⟨r, hr, _, h2'⟩ =>
    hlo a (by have := of_decide_eq_true (List.all_eq_true.mp hrs r hr); omega)
  have fu : Fr pk u := ⟨hux2, hux3, hux4, hro, ⟨(hlo _ (by decide)).trans h3.1, (hlo _ (by decide)).trans h3.2⟩,
    ⟨fun i hi => (hr0 i hi).trans (r0_words i hi), fun i hi => (hr1 i hi).trans (r1_words i hi),
     fun i hi => (hr14 i hi).trans (r14_words i hi), fun i hi => (hmt i hi).trans (mt_words i hi)⟩⟩
  have h4' : MsgInMem u msg := msg_keep h4 (eqlo ioR (by decide))
  have h5' : readBuffer u 80 S_BYTES = sig := (raw_keep (eqlo rawR (by decide))).trans h5
  have h7' : ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_R0 → u.getMem a = 0 := fun a h h' => (hlo a h').trans (h7 a h h')
  have hctr0 : ∀ l < 4, u.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = 0#64 := fun l hl =>
    h7' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold RO_R0; omega)
  obtain ⟨t, k, c, hk, hc, hst, g4⟩ := UN u sig hu1 fu.x3 fu.x4 fu.ro h5' hctr0 (fu.ok (by decide)) fu.hi
  refine Sim.steps hst 62000 hk hc (n := 181039) (K := 179038) ?_
  rw [verifyIdeal_eq]
  cases hd : decodeSig sig with
  | none =>
    rw [hd] at g4
    exact (fail_run _ (Eq.trans g4 (by decide))).mono (by decide) (by decide)
  | some p =>
    rw [hd] at g4
    obtain ⟨⟨g1, g2, g3⟩, g5⟩ := g4
    rw [fu.stk] at g3
    simp only
    rw [parsed_eq]
    have z : ∀ b, 2856 ≤ b → b + 0x18000 ≤ RO_R0 → Zero u b := fun b h h' a ha ha' => h7' a (by omega) (by omega)
    have hz56 : t.getMem 0x1038#64 = 0#64 :=
      (g3 0x1038#64 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide)).trans
        (h7' 0x1038#64 (by decide) (by decide))
    exact (hash_run HT PS _ (g1.trans (by decide)) p msg (fu.next (g2 .x2 (by decide)) (g2 .x3 (by decide)) (g2 .x4 (by decide)) g3 (by decide) (by decide))
      (msg_keep (s := u) h4' (eqOn g3 (by decide))) ⟨sig, (raw_keep (s := u) (eqOn g3 (by decide))).trans h5', hd⟩ (Bind2.encode_decode hd).1 g5
      (zero_keep (s := u) (z 0x10000 (by decide) (by decide)) (eqOn g3 (by decide)))
      (zero_keep (s := u) (z 0x28000 (by decide) (by decide)) (eqOn g3 (by decide))) hz56).mono (by decide) (by decide)

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP
