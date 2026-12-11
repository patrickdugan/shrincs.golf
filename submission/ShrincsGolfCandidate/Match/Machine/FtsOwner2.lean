import ShrincsGolfCandidate.Match.Machine.FtsOwner1
import ShrincsGolfCandidate.Match.Machine.SgSave

/-! # `bgs_build_owner`, second part: round 14, the climb, entry and return, `buildOwner_spec` (`FtsOwner2.lean`)

New against 2,790: level 0 has no parent, so every owner writes its two top nodes. -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {s t : MachineState}

/-! ### PRF calls -/

bbo_block gA 18 17
bbo_block gB 36 4
bbo_block gC 41 1

/-- PRF packet number `k` in the hash buffer. -/
structure PrfBuf (s : MachineState) (w k : Nat) (seed : BitVec 128) : Prop where
  w0 : s.getMem 0x1000#64 = packHdr0 TAG_PRF 1 14 k 0 0 0
  w1 : s.getMem 0x1008#64 = BitVec.ofNat 64 w
  w2 : s.getMem 0x1010#64 = seed.extractLsb' 0 64
  w3 : s.getMem 0x1018#64 = seed.extractLsb' 64 64
  z : s.getMem 0x1020#64 = 0#64 ∧ s.getMem 0x1028#64 = 0#64 ∧ s.getMem 0x1030#64 = 0#64 ∧ s.getMem 0x1038#64 = 0#64

theorem prf_hash {i k pos ow : Nat} {seed : BitVec 128} {D : BitVec 64} (hpc : s.pc = pcO i) (hi : CODE_bgs_build_owner[boIdx i]? = some 0x00000073#32)
    (hb : PrfBuf s (bgsWord1 pos 0 ow) k seed) (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = 0x1000#64) (h11 : s.getReg .x11 = 64#64)
    (h12 : s.getReg .x12 = D) (hD : D.toNat % 8 = 0 ∧ D.toNat + 32 ≤ MEMORY_BYTES) :
    Run s (hQuery (wireBgsPrf pos 14 ow k seed)) 1 1 fun t a => t = writeHash s a := by
  have hf : fetch signImage s = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner (boIdx i) _ hi s hpc, decode_ecall]
  have hq : hashInput s = wireBgsPrf pos 14 ow k seed := by
    apply hashInput_eq_mkQuery s 0x1000#64 1 le_rfl _ h10 h11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hb.w0, hb.w1, hb.w2, hb.w3, hb.z.1, hb.z.2.1, hb.z.2.2.1, hb.z.2.2.2]
  refine (SimRun.of_hash hf h5 (hashArgumentsValid_of s 0x1000#64 D 1 h10 h11 h12 le_rfl (by decide) (by decide) hD.1 hD.2) hq).conseq le_rfl ?_
  rintro t a c ⟨rfl, rfl⟩ _
  have hbl : (wireBgsPrf pos 14 ow k seed).blocks = 1 := mkQuery_blocks 1 le_rfl _
  exact ⟨rfl, by simp only [hbl]; omega, by simp only [hbl]; exact le_rfl⟩

/-- Chain starts in memory. -/
def Seeds (s : MachineState) (sd : List (BitVec 128)) : Prop :=
  ∀ x < 4, s.getMem (BitVec.ofNat 64 (0x4500 + 16 * x)) = nodeLo0 (seedNode (sd.getD x 0)) ∧ s.getMem (BitVec.ofNat 64 (0x4508 + 16 * x)) = nodeLo1 (seedNode (sd.getD x 0))

abbrev prfR : Nat × Nat := (0x4500, 0x4540)

theorem hash_frame (a : BitVec 256) {D : Nat} (h12 : s.getReg .x12 = BitVec.ofNat 64 D) (hD : D + 32 < 2 ^ 64) : Fr [] [(D, D + 32)] s (writeHash s a) :=
  ⟨writeHash_regsPreserved _ _ _, fun x hx => by
    have hx := hx _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 32 → x ≠ BitVec.ofNat 64 (D + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega
    exact writeHash_getMem_ne s a x (by rw [h12]; exact hn 0 (by decide)) (by rw [h12, bv_ofNat_add]; exact hn 8 (by decide))
      (by rw [h12, bv_ofNat_add]; exact hn 16 (by decide)) (by rw [h12, bv_ofNat_add]; exact hn 24 (by decide))⟩

theorem prf_run {o : Own} {seed : BitVec 128} {β : Type} {k : List (BitVec 128) → OracleComp HashSpec β} {K B : Nat} {Q : MachineState → β → Prop}
    (hpc : s.pc = pcO 18) (c : Ctx o s) (hseed : SkSeedInMem s seed)
    (h : ∀ t sd, t.pc = pcO 42 → Fr (.x24 :: callerClob) [hbR, prfR] s t → t.getReg .x24 = BitVec.ofNat 64 0 → Seeds t sd → Run t (k sd) K B Q) :
    Run s (do
      let a0 ← hQuery (wireBgsPrf o.pos 14 o.ow 0 seed)
      let a1 ← hQuery (wireBgsPrf o.pos 14 o.ow 1 seed)
      k [a0.extractLsb' 0 128, a0.extractLsb' 128 128, a1.extractLsb' 0 128, a1.extractLsb' 128 128]) (25 + K) (2 + B) Q := by
  have s1 := blk gA (by decide) hpc (by ev [gA.res, c.x3]; decide)
  have m1 : ∀ x, (gA.res.toState s).getMem x = memEval s gA.res.st.mem x := fun _ => rfl
  have b1 : PrfBuf (gA.res.toState s) (bgsWord1 o.pos 0 o.ow) 0 seed := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [m1] <;> simp [gA.res, memEval, Addr.eval, E.eval, c.x3, c.x20, hseed.1, hseed.2]
    decide
  have f1 : Fr (.x24 :: callerClob) [hbR, prfR] s (gA.res.toState s) := by
    refine ⟨SymState.regsPreserved rfl s _, SymState.memEqOutside s _ fun kv hkv a ha => ?_⟩
    have h0 := ha hbR (by simp)
    simp only [gA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Addr.eval, E.eval, c.x3]; rintro rfl; revert h0; decide)
  have p1 : (gA.res.toState s).pc = pcO 35 := rfl
  have r5 : (gA.res.toState s).getReg .x5 = 0#64 := rfl
  have r6 : (gA.res.toState s).getReg .x6 = 57601#64 := rfl
  have r10 : (gA.res.toState s).getReg .x10 = 0x1000#64 := by ev [gA.res, c.x3]
  have r11 : (gA.res.toState s).getReg .x11 = 64#64 := rfl
  have r12 : (gA.res.toState s).getReg .x12 = 0x4500#64 := rfl
  refine (Run.steps s1 (by decide) (K := 1 + (4 + (1 + (1 + K)))) ?_).mono (by simp only [gA.res]; omega) le_rfl fun _ _ h => h
  generalize gA.res.toState s = t1 at *
  refine (Run.bind (prf_hash p1 rfl b1 r5 r10 r11 r12 (by decide)) (K' := 4 + (1 + (1 + K))) (B' := 1 + B) fun t2 a0 h2 => ?_).mono le_rfl (by omega) fun _ _ h => h
  have f2 : Fr [] [(0x4500, 0x4500 + 32)] t1 t2 := h2 ▸ hash_frame a0 r12 (by decide)
  have w2 := writeHash_getMem_words t1 a0
  rw [← h2, r12] at w2
  have p2 : t2.pc = pcO 36 := by rw [h2, writeHash_pc, p1]; rfl
  clear h2
  -- second packet
  have q6 : t2.getReg .x6 = 57601#64 := (f2.1 _ (by decide)).trans r6
  have q10 : t2.getReg .x10 = 0x1000#64 := (f2.1 _ (by decide)).trans r10
  have q12 : t2.getReg .x12 = 0x4500#64 := (f2.1 _ (by decide)).trans r12
  have s3 := blk gB (by decide) p2 (by ev [gB.res, q10]; decide)
  have m3 : ∀ x, (gB.res.toState t2).getMem x = if x = 0x1000#64 then packHdr0 TAG_PRF 1 14 1 0 0 0 else t2.getMem x := fun x => by
    rw [Result.toState_getMem]; simp only [gB.res, memEval, Addr.eval, E.eval, BinOp.eval, q10, q6]; rfl
  have hz : ∀ x : BitVec 64, x ≠ 0x1000#64 → (x.toNat < 0x4500) → (gB.res.toState t2).getMem x = t1.getMem x := fun x hx h => by
    rw [m3, if_neg hx]; exact f2.2 _ (by simp; left; exact h)
  have b3 : PrfBuf (gB.res.toState t2) (bgsWord1 o.pos 0 o.ow) 1 seed :=
    ⟨by rw [m3, if_pos rfl], (hz _ (by decide) (by decide)).trans b1.w1, (hz _ (by decide) (by decide)).trans b1.w2, (hz _ (by decide) (by decide)).trans b1.w3,
      (hz _ (by decide) (by decide)).trans b1.z.1, (hz _ (by decide) (by decide)).trans b1.z.2.1, (hz _ (by decide) (by decide)).trans b1.z.2.2.1,
      (hz _ (by decide) (by decide)).trans b1.z.2.2.2⟩
  have f3 : Fr (.x24 :: callerClob) [hbR, prfR] t2 (gB.res.toState t2) := ⟨SymState.regsPreserved rfl t2 _, fun x hx => by
    rw [m3, if_neg]; rintro rfl; have := hx hbR (by simp); revert this; decide⟩
  have u12 : (gB.res.toState t2).getReg .x12 = 0x4520#64 := by ev [gB.res, q12]; decide
  have u5 : (gB.res.toState t2).getReg .x5 = 0#64 := (f2.1 _ (by decide)).trans r5
  have u10 : (gB.res.toState t2).getReg .x10 = 0x1000#64 := q10
  have u11 : (gB.res.toState t2).getReg .x11 = 64#64 := (f2.1 _ (by decide)).trans r11
  have p3 : (gB.res.toState t2).pc = pcO 40 := rfl
  have w3 : ∀ x : BitVec 64, 0x4500 ≤ x.toNat → (gB.res.toState t2).getMem x = t2.getMem x := fun x hx => by
    rw [m3, if_neg]; rintro rfl; revert hx; decide
  refine Run.steps s3 (by decide) ?_
  generalize gB.res.toState t2 = t3 at *
  refine Run.bind (prf_hash p3 rfl b3 u5 u10 u11 u12 (by decide)) fun t4 a1 h4 => ?_
  have f4 : Fr [] [(0x4520, 0x4520 + 32)] t3 t4 := h4 ▸ hash_frame a1 u12 (by decide)
  have w4 := writeHash_getMem_words t3 a1
  rw [← h4, u12] at w4
  have p4 : t4.pc = pcO 41 := by rw [h4, writeHash_pc, p3]; rfl
  clear h4
  refine Run.steps (blk gC (by decide) p4 trivial) (by decide) (h _ _ rfl ?_ rfl ?_)
  · refine (((f1.trans (f2.weaken (by simp) ?_)).trans f3).trans (f4.weaken (by simp) ?_)).trans (frR rfl rfl _) <;> simp [Sub]
  · have hlow : ∀ x : BitVec 64, 0x4500 ≤ x.toNat → x.toNat < 0x4520 → t4.getMem x = t2.getMem x := fun x h1 h2 =>
      (f4.2 _ (by simp; left; exact h2)).trans (w3 x h1)
    have l0 := seedNode_extract256_lo a0; have l1 := seedNode_extract256_hi a0
    have l2 := seedNode_extract256_lo a1; have l3 := seedNode_extract256_hi a1
    intro x hx
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨(hlow _ (by decide) (by decide)).trans (w2.1.trans l0.1.symm), (hlow _ (by decide) (by decide)).trans (w2.2.1.trans l0.2.1.symm)⟩
    · exact ⟨(hlow _ (by decide) (by decide)).trans (w2.2.2.1.trans l1.1.symm), (hlow _ (by decide) (by decide)).trans (w2.2.2.2.trans l1.2.1.symm)⟩
    · exact ⟨w4.1.trans l2.1.symm, w4.2.1.trans l2.2.1.symm⟩
    · exact ⟨w4.2.2.1.trans l3.1.symm, w4.2.2.2.trans l3.2.1.symm⟩

/-! ### Guard chains -/

bbo_block gD 42 11
bbo_block gE 53 6
bbo_block gF 62 7
bbo_block gTail 71 1
bbo_block gH 69 3
bbo_block gI1 75 2
bbo_block gI2 77 3
bbo_block gJ 80 2

theorem seed_hi (x : BitVec 128) : BitVec.ofNat 64 (nodeHiBit (seedNode x)) = 0#64 := by rw [(seedNode_parts x).2.2]

theorem gD_run {j : Nat} {sd : List (BitVec 128)} (hpc : s.pc = pcO 42) (hj : j < 4) (h24 : s.getReg .x24 = BitVec.ofNat 64 j) (hs : Seeds s sd) :
    ∃ t, Steps signImage s 11 11 t ∧ t.pc = (if BitVec.ofNat 64 j = s.getReg .x19 then pcO 53 else pcO 69) ∧ NodeRegs t .x10 .x11 .x12 (seedNode (sd.getD j 0)) ∧
      t.getReg .x25 = packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0 ∧ Fr (.x25 :: callerClob) [] s t := by
  have hh : ∀ j < 4, 536929024#64 ||| BitVec.ofNat 64 j <<< 16 = packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0 := by decide
  refine ⟨gD.res.toState s, blk gD (by decide) hpc ?_, ?_, ⟨?_, ?_, (seed_hi _).symm⟩, ?_, frR rfl rfl _⟩
  · ev [gD.res, h24, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [gD.res, h24]
    by_cases h : BitVec.ofNat 64 j = s.getReg .x19 <;> simp [h] <;> rfl
  · ev [gD.res, h24, shl_nat, bv_ofNat_add]; rw [← (hs j hj).1]; congr 2; omega
  · ev [gD.res, h24, shl_nat, bv_ofNat_add]; rw [← (hs j hj).2]; congr 2; omega
  · ev [gD.res, h24]; exact hh j hj

theorem gE_run {o : Own} {e : Nat} {h0 : BitVec 64} (hpc : s.pc = pcO 53) (c : Ctx o s) (he : e ≤ 19) (hd : s.getMem 0x1250#64 = BitVec.ofNat 64 e) (h25 : s.getReg .x25 = h0) :
    ∃ t, Steps signImage s 11 11 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 62 ∧ t.getReg .x13 = h0 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (19 - e) ∧ t.getReg .x17 = 1#64 ∧ t.getReg .x26 = BitVec.ofNat 64 e ∧
      t.getReg .x27 = BitVec.ofNat 64 (19 - e) ∧ Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17, .x26, .x27] [] s t := by
  have hgp : (0x1000#64 : BitVec 64) + 592#64 = 0x1250#64 := rfl
  have hsub : 19#64 - BitVec.ofNat 64 e = BitVec.ofNat 64 (19 - e) := bv_ofNat_sub he (by omega)
  have s1 := blk gE (by decide) hpc (by ev [gE.res, c.x3]; decide)
  have f1 : Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17, .x26, .x27] [] s (gE.res.toState s) := frR rfl rfl _
  obtain ⟨t2, s2, p2, v13, v14, v17, f2⟩ := rc1_run (s := gE.res.toState s) (by ev [gE.res]; decide)
  refine ⟨t2, (s1.trans s2).of_eq rfl rfl, p2, (f2.1 _ (by decide)).trans (by ev [gE.res]; decide),
    v13.trans ((f1.1 _ (by decide)).trans h25), v14.trans ((f1.1 _ (by decide)).trans c.x20),
    (f2.1 _ (by decide)).trans rfl, (f2.1 _ (by decide)).trans (by ev [gE.res, c.x3, hgp, hd, hsub]), v17,
    (f2.1 _ (by decide)).trans (by ev [gE.res, c.x3, hgp, hd]), (f2.1 _ (by decide)).trans (by ev [gE.res, c.x3, hgp, hd, hsub]),
    f1.trans (f2.weaken (by decide) (by simp [Sub]))⟩

theorem gF_run {o : Own} {a b : Nat} {h0 : BitVec 64} {nd : Node} (hpc : s.pc = pcO 62) (c : Ctx o s) (h25 : s.getReg .x25 = h0) (h26 : s.getReg .x26 = BitVec.ofNat 64 a)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 b) (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 75 ∧ t.getReg .x13 = h0 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 b ∧ t.getReg .x16 = BitVec.ofNat 64 a ∧ t.getReg .x17 = 1#64 ∧ Nd t 0x2000 nd ∧
      Fr [.x1, .x5, .x13, .x14, .x15, .x16, .x17] [(0x2000, 0x2000 + 24)] s t := by
  have hm := store3 (s := s) (t := gF.res.toState s) (a := 0x2000) (nd := nd) (fun _ => rfl) (by decide) rfl rfl rfl h.1 h.2.1 h.2.2
  have s1 := blk gF (by decide) hpc trivial
  have f1 : Fr [.x1, .x5, .x13, .x14, .x15, .x16, .x17] [(0x2000, 0x2000 + 24)] s (gF.res.toState s) := ⟨SymState.regsPreserved rfl s _, hm.2⟩
  have s2 := blk gTail (by decide) (s := gF.res.toState s) (by ev [gF.res]; decide) trivial
  have f2 : Fr [.x1] [] (gF.res.toState s) (gTail.res.toState (gF.res.toState s)) := frR rfl rfl []
  obtain ⟨t3, s3, p3, v13, v14, v17, f3⟩ := rc1_run (s := gTail.res.toState (gF.res.toState s)) (by ev [gTail.res]; decide)
  have f23 : Fr [.x1, .x13, .x14, .x17] [] (gF.res.toState s) t3 :=
    (f2.weaken (by decide) (by simp [Sub])).trans (f3.weaken (by decide) (by simp [Sub]))
  refine ⟨t3, ((s1.trans s2).trans s3).of_eq rfl rfl, p3, (f3.1 _ (by decide)).trans (by ev [gTail.res]; decide),
    v13.trans ((f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans h25)),
    v14.trans ((f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans c.x20)),
    (f23.1 _ (by decide)).trans h27, (f23.1 _ (by decide)).trans h26, v17,
    hm.1.frame f23.2 (by decide) (by simp), f1.trans (f23.weaken (by decide) (by simp [Sub]))⟩

theorem gH_run {o : Own} {h0 : BitVec 64} (hpc : s.pc = pcO 69) (c : Ctx o s) (h25 : s.getReg .x25 = h0) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 75 ∧ t.getReg .x13 = h0 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 19 ∧ t.getReg .x17 = 1#64 ∧ Fr [.x1, .x13, .x14, .x15, .x16, .x17] [] s t := by
  have s1 := blk gH (by decide) hpc trivial
  have f1 : Fr [.x1, .x13, .x14, .x15, .x16, .x17] [] s (gH.res.toState s) := frR rfl rfl _
  obtain ⟨t2, s2, p2, v13, v14, v17, f2⟩ := rc1_run (s := gH.res.toState s) (by ev [gH.res]; decide)
  exact ⟨t2, (s1.trans s2).of_eq rfl rfl, p2, (f2.1 _ (by decide)).trans (by ev [gH.res]; decide),
    v13.trans ((f1.1 _ (by decide)).trans h25), v14.trans ((f1.1 _ (by decide)).trans c.x20),
    (f2.1 _ (by decide)).trans rfl, (f2.1 _ (by decide)).trans rfl, v17, f1.trans (f2.weaken (by decide) (by simp [Sub]))⟩

theorem gI_run {j : Nat} {nd : Node} (hpc : s.pc = pcO 75) (hj : j < 4) (h : NodeRegs s .x10 .x11 .x12 nd) (h24 : s.getReg .x24 = BitVec.ofNat 64 j) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = (if j + 1 < 4 then pcO 42 else pcO 80) ∧ t.getReg .x24 = BitVec.ofNat 64 (j + 1) ∧
      Nd t (0x5c200 + 32 * j) nd ∧ Fr (.x24 :: callerClob) [(0x5c200 + 32 * j, 0x5c200 + 32 * j + 24)] s t := by
  have s1 := blk gI1 (by decide) hpc trivial
  have f1 : Fr [.x6, .x29] [] s (gI1.res.toState s) := frR rfl rfl _
  have h6 : (gI1.res.toState s).getReg .x6 = BitVec.ofNat 64 j := by ev [gI1.res, h24]
  have h29 : (gI1.res.toState s).getReg .x29 &&& ~~~1#64 = pcO 77 := by ev [gI1.res]; decide
  obtain ⟨t2, s2, p2, N2, f2⟩ := st5c_run (s := gI1.res.toState s) (idx := j) rfl (by omega) h6 h29
    ⟨(f1.1 _ (by decide)).trans h.1, (f1.1 _ (by decide)).trans h.2.1, (f1.1 _ (by decide)).trans h.2.2⟩
  have s3 := blk gI2 (by decide) p2 trivial
  have f3 : Fr [.x5, .x24] [] t2 (gI2.res.toState t2) := frR rfl rfl _
  have t2_24 : t2.getReg .x24 = BitVec.ofNat 64 j := (f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans h24)
  refine ⟨gI2.res.toState t2, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_, ?_, N2.frame f3.2 (by omega) (by simp),
    ((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (Sub.refl _))).trans (f3.weaken (by decide) (by simp [Sub]))⟩
  · ev [gI2.res, t2_24, bv_ofNat_add, ult_nat (show j + 1 < 2 ^ 64 by omega) (show 4 < 2 ^ 64 by omega), decide_eq_true_eq]
    by_cases h : j + 1 < 4 <;> simp [h] <;> decide
  · ev [gI2.res, t2_24, bv_ofNat_add]

/-- Registers of the guard loop, and what one guard chain may write besides its end. -/
def gClob : List Reg := callerClob ++ [.x24, .x25, .x26, .x27]
def guR (o : Own) : List (Nat × Nat) := [hbR, if o.act then (0x2000, 0x2000 + 24) else hbR]

theorem guard_one {o : Own} (ok : o.Ok) (hr : o.r = 14) {j : Nat} {sd : List (BitVec 128)} (hpc : s.pc = pcO 42) (c : Ctx o s) (hj : j < 4)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 j) (hs : Seeds s sd) :
    Run s (ftsChainSaveM o.pos 14 o.ow 2 j (o.ds.getD 2 0) (seedNode (sd.getD j 0))) (523 + 1) 19 fun t b =>
      t.pc = pcO 75 ∧ NodeRegs t .x10 .x11 .x12 b.1 ∧ t.getReg .x24 = BitVec.ofNat 64 j ∧ Fr gClob (if o.act ∧ j = o.lf then guR o else [hbR]) s t ∧
        (o.act → j = o.lf → Nd t 0x2000 b.2) := by
  obtain ⟨t1, s1, p1, n1, a1, f1⟩ := gD_run hpc hj h24 hs
  have hlf : o.lf < 4 := by have h := ok.lf; rwa [hr] at h
  have he : o.ds.getD 2 0 ≤ 19 := by have h := ok.ds 2; rwa [hr] at h
  have hiff : BitVec.ofNat 64 j = s.getReg .x19 ↔ o.act = true ∧ j = o.lf := by
    rw [c.x19]
    cases o.act
    · simp only [Bool.false_eq_true, if_false, false_and, iff_false]
      rw [show (-1 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, ofNat_inj (by omega) (by omega)]; omega
    · simp only [if_true, true_and]; exact ofNat_inj (by omega) (by omega)
  have c1 : Ctx o t1 := c.frame ok f1 (by decide) (by simp [Sub])
  have sbh : Sub [hbR] (cWr o) := by simp [Sub, cWr]
  have a24 := (f1.1 .x24 (by decide)).trans h24
  by_cases hopen : o.act = true ∧ j = o.lf
  · rw [if_pos (hiff.mpr hopen)] at p1
    have hdig : t1.getMem 0x1250#64 = BitVec.ofNat 64 (o.ds.getD 2 0) := c1.dig 2 (by rw [hr]; decide)
    obtain ⟨t2, s2, p2, ra2, x13, x14, x15, x16, x17, x26, x27, f2⟩ := gE_run p1 c1 he hdig a1
    have n2 : NodeRegs t2 .x10 .x11 .x12 (seedNode (sd.getD j 0)) := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    have c2 : Ctx o t2 := c1.frame ok f2 (by decide) (by simp [Sub])
    rw [if_pos hopen]
    unfold ftsChainSaveM
    rw [show cap 14 2 = 19 from rfl]
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.bind (chainCall p2 c2.x3 (R := pcO 62) (by rw [ra2]; decide) o.pos 14 o.ow 2 j 0 _ _ (by omega) n2 x13 x14 x15 x16 x17)
      (K' := 13 + (26 + 23 * o.ds.getD 2 0 + 0)) (B' := o.ds.getD 2 0 + 0) fun t3 mid h3 => ?_))).mono (by omega) (by omega) fun _ _ h => h
    obtain ⟨p3, n3, f3⟩ := h3
    have c3 : Ctx o t3 := c2.frame ok f3 (by decide) sbh
    obtain ⟨t4, s4, p4, ra4, y13, y14, y15, y16, y17, N4, f4⟩ := gF_run (h0 := packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0) p3 c3 (by rw [f3.1 _ (by decide), f2.1 _ (by decide)]; exact a1)
      ((f3.1 _ (by decide)).trans x26) ((f3.1 _ (by decide)).trans x27) n3
    have n4 : NodeRegs t4 .x10 .x11 .x12 mid := ⟨(f4.1 _ (by decide)).trans n3.1, (f4.1 _ (by decide)).trans n3.2.1, (f4.1 _ (by decide)).trans n3.2.2⟩
    refine Run.steps s4 le_rfl (Run.bind (chainCall p4 ((f4.1 _ (by decide)).trans c3.x3) (R := pcO 75) (by rw [ra4]; decide) o.pos 14 o.ow 2 j _ _ mid (by omega) n4 y13 y14 y15 y16 y17) fun t5 fin h5 => ?_)
    obtain ⟨p5, n5, f5⟩ := h5
    have hb : Sub [hbR] (guR o) := by simp [Sub, guR]
    have hcl : ∀ r ∈ callerClob, r ∈ gClob := by decide
    refine Run.ret ⟨p5, n5, ?_, ((((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans
      (f3.weaken hcl hb)).trans (f4.weaken (by decide) (by simp [Sub, guR, hopen.1]))).trans (f5.weaken hcl hb), fun _ _ => ?_⟩
    · rw [f5.1 _ (by decide), f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide)]; exact a24
    · exact N4.frame f5.2 (by decide) (by simp)
  · rw [if_neg (fun h => hopen (hiff.mp h))] at p1
    obtain ⟨t2, s2, p2, ra2, x13, x14, x15, x16, x17, f2⟩ := gH_run p1 c1 a1
    have n2 : NodeRegs t2 .x10 .x11 .x12 (seedNode (sd.getD j 0)) := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    rw [if_neg hopen]
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (chain_full he (chainCall p2 ((f2.1 _ (by decide)).trans c1.x3) (R := pcO 75) (by rw [ra2]; decide) o.pos 14 o.ow 2 j 0 19 _ (by omega) n2
      x13 x14 x15 x16 x17)))).mono (by omega) le_rfl ?_
    rintro t ⟨b, m⟩ ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h3.1 _ (by decide), f2.1 _ (by decide)]; exact a24,
      ((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans (h3.weaken (by decide) (Sub.refl _)), fun h h' => absurd ⟨h, h'⟩ hopen⟩

/-- What the last round writes before the climb. -/
def g14R (o : Own) : List (Nat × Nat) := [hbR, (0x5c200, 0x5c400), if o.act then (0x2000, 0x2000 + 24) else hbR]

theorem guards_run {o : Own} (ok : o.Ok) (hr : o.r = 14) {sd : List (BitVec 128)} (hpc : s.pc = pcO 42) (c : Ctx o s) (h24 : s.getReg .x24 = BitVec.ofNat 64 0) (hs : Seeds s sd) :
    Run s (seqM (fun x => ftsChainSaveM o.pos 14 o.ow 2 x (o.ds.getD 2 0) (seedNode (sd.getD x 0))) 4 0) (4 * 536) (4 * 19) fun t as =>
      as.length = 4 ∧ t.pc = pcO 80 ∧ Fr gClob (g14R o) s t ∧ (Arr t 0x5c200 4 fun j => (as.getD j 0).1) ∧ (o.act → Nd t 0x2000 (as.getD o.lf 0).2) := by
  have hlf : o.lf < 4 := by have h := ok.lf; rwa [hr] at h
  have hF0 := ok.F0
  have hsub : Sub (g14R o) (cWr o) := by
    cases h : o.act <;> simp [Sub, g14R, cWr, h]
  have hsub1 : ∀ j, Sub (if o.act ∧ j = o.lf then guR o else [hbR]) (g14R o) := fun j => by split <;> simp [Sub, g14R, guR]
  refine (Run.seq (fun i as u => u.pc = (if i < 4 then pcO 42 else pcO 80) ∧ u.getReg .x24 = BitVec.ofNat 64 i ∧ Fr gClob (g14R o) s u ∧
    (Arr u 0x5c200 i fun j => (as.getD j 0).1) ∧ (o.act → o.lf < i → Nd u 0x2000 (as.getD o.lf 0).2)) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu24, hf, harr, hed⟩
    rw [if_pos hi] at hupc
    have hs' : Seeds u sd := fun x hx => by
      have key : ∀ a, 0x4500 ≤ a → a < 0x4540 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a h1 h2 => mem_nat hf.2 (by omega) (by
        cases h : o.act <;> simp [g14R, h] <;> omega)
      exact ⟨(key _ (by omega) (by omega)).trans (hs x hx).1, (key _ (by omega) (by omega)).trans (hs x hx).2⟩
    refine (Run.andThen (c := 12) (guard_one ok hr hupc (c.frame ok hf (by decide) hsub) hi hu24 hs') ?_).mono (by omega) le_rfl fun _ _ h => h
    rintro t1 b ⟨p1, n1, q1, f1, e1⟩
    obtain ⟨t2, s2, p2, q2, N2, f2⟩ := gI_run p1 hi n1 q1
    refine ⟨t2, 12, le_rfl, s2, p2, q2, hf.trans ((f1.weaken (fun _ h => h) (hsub1 i)).trans (f2.weaken (by decide) ?_)), ?_, fun ha hs => ?_⟩
    · simp [Sub, g14R]; omega
    · have harr1 : Arr t1 0x5c200 i fun j => (as.getD j 0).1 := harr.frame f1.2 (by omega) (by
        cases h : o.act
        · simp
        · by_cases h' : i = o.lf <;> simp [guR, h, h'])
      exact harr1.push hl (by omega) N2 f2.2 (by simp)
    · have hend : ∀ r ∈ [(0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)], 0x2000 + 24 ≤ r.1 ∨ r.2 ≤ 0x2000 := by simp; omega
      rw [getD_push]
      rcases (show o.lf < i ∨ i = o.lf by omega) with h | h
      · rw [if_pos (by omega)]
        refine ((hed ha h).frame f1.2 (by omega) ?_).frame f2.2 (by omega) hend
        rw [if_neg (by omega)]; simp
      · rw [if_neg (by omega), if_pos (by omega)]
        exact (e1 ha h).frame f2.2 (by omega) hend
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h24, Fr.refl _ _ _, fun j hj => absurd hj (by omega), fun _ h => absurd h (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4, h5⟩
    exact ⟨hl, by simpa using h1, h3, h4, fun h => h5 h hlf⟩

/-! ### Start of a level -/

bbo_block kA 110 4
bbo_block kC 115 2
bbo_block kD 117 3
bbo_block kE 119 1

theorem getByte_nat {A d : Nat} (hA : A % 8 = 0) (hd : d < 8) (h : A + d < 2 ^ 64) : s.getByte (BitVec.ofNat 64 (A + d)) = extractByte (s.getMem (BitVec.ofNat 64 A)) d := by
  have h1 : alignToDword (BitVec.ofNat 64 (A + d)) = BitVec.ofNat 64 A := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt h, bv_ofNat_toNat_of_lt (by omega)]; omega
  have h2 : byteOffset (BitVec.ofNat 64 (A + d)) = d := by rw [byteOffset_eq, bv_ofNat_toNat_of_lt h]; omega
  rw [MachineState.getByte, h1, h2]

theorem xor1_nat {a : Nat} (ha : a < 2 ^ 63) : BitVec.ofNat 64 a ^^^ 1#64 = BitVec.ofNat 64 (a ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (lt_trans (Nat.xor_lt_two_pow ha (by decide)) (by decide))]; rfl

theorem level_start {o : Own} (ok : o.Ok) {d : Nat} (hpc : s.pc = pcO 110) (c : Ctx o s) (hd : d < roundL o.r)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d)) :
    ∃ t k c, k ≤ c ∧ c ≤ 10 ∧ Steps signImage s k c t ∧ t.pc = pcO 120 ∧ t.getReg .x24 = BitVec.ofNat 64 d ∧ t.getReg .x25 = BitVec.ofNat 64 (cap o.r d) ∧
      t.getReg .x26 = (if o.act then BitVec.ofNat 64 (o.sib d) else -1) ∧ t.getReg .x27 = BitVec.ofNat 64 0 ∧ Fr [.x5, .x24, .x25, .x26, .x27] [] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1; have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8; have h6 := ok.lf
  have h16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) h2
  have hx24 : BitVec.ofNat 64 (roundL o.r) - BitVec.ofNat 64 (roundL o.r - 1 - d) + 18446744073709551615#64 = BitVec.ofNat 64 d := by
    rw [bv_ofNat_sub (by omega) (by omega), show roundL o.r - (roundL o.r - 1 - d) = d + 1 by omega]; exact bv_add_neg_one (by omega)
  -- row address
  have s1 := blk kA (by decide) hpc (by ev [kA.res, c.x2, bv_ofNat_add]; exact av8 (by omega) (by omega))
  have f1 : Fr [.x5, .x24, .x25, .x26, .x27] [] s (kA.res.toState s) := frR rfl rfl _
  have a5 : (kA.res.toState s).getReg .x5 = BitVec.ofNat 64 (0xfffd38 + 8 * o.r + d) := by
    ev [kA.res, c.x2, c.x21, h23, bv_ofNat_add, c.rowP]
    rw [BitVec.add_assoc, hx24, bv_ofNat_add]
  have a24 : (kA.res.toState s).getReg .x24 = BitVec.ofNat 64 d := by ev [kA.res, c.x21, h23, hx24]
  have p1 : (kA.res.toState s).pc = pcO 114 := rfl
  generalize kA.res.toState s = t1 at *
  -- the cap
  have ha5 : t1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffd38 + 8 * o.r + d) := by rw [a5]; exact BitVec.add_zero _
  have s2 := Steps.of_lbu (image := signImage) (s := t1) (rd := .x25) (rs1 := .x5) (off := 0#12)
    (by rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner (boIdx 114) 0x0002cc83#32 rfl t1 p1]; rfl) (by rw [ha5]; exact av1 (by omega))
  have hcap : (t1.getByte (t1.getReg .x5 + signExtend12 0#12)).zeroExtend 64 = BitVec.ofNat 64 (cap o.r d) := by
    rw [ha5, getByte_nat (by omega) (by omega) (by omega), f1.2 _ (by simp), c.row]; exact (row_facts o.r ok.r).1 d hd
  rw [hcap] at s2
  have f2 : Fr [.x5, .x24, .x25, .x26, .x27] [] t1 ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)) :=
    ⟨fun r hr => MachineState.getReg_setPC.trans (setReg_regsPreserved (by decide) _ _ r hr), fun _ _ => rfl⟩
  have b24 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).getReg .x24 = BitVec.ofNat 64 d := a24
  have b25 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).getReg .x25 = BitVec.ofNat 64 (cap o.r d) := rfl
  have p2 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).pc = pcO 115 := by change t1.pc + 4#64 = _; rw [p1]; rfl
  generalize ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)) = t2 at *
  -- the sibling
  have f12 := f1.trans f2
  have s3 := blk kC (by decide) p2 trivial
  have f3 : Fr [.x5, .x24, .x25, .x26, .x27] [] t2 (kC.res.toState t2) := frR rfl rfl _
  have h19 : t2.getReg .x19 = if o.act then BitVec.ofNat 64 o.lf else -1 := (f12.1 _ (by decide)).trans c.x19
  have p3 : (kC.res.toState t2).pc = if o.act then pcO 117 else pcO 119 := by
    ev [kC.res, h19]
    cases o.act
    · rfl
    · have : ∀ n < 16, (BitVec.ofNat 64 n).slt 0#64 = false := by decide
      simp only [if_true]; rw [this _ (by omega)]; rfl
  cases hact : o.act
  · simp only [hact, Bool.false_eq_true, if_false] at p3 ⊢
    have s4 := blk kE (by decide) p3 trivial
    exact ⟨kE.res.toState (kC.res.toState t2), 8, 8, le_rfl, by decide, (((s1.trans s2).trans s3).trans s4).of_eq rfl rfl, rfl, b24, b25, rfl, rfl,
      (f12.trans f3).trans (frR rfl rfl _)⟩
  · simp only [hact, if_true] at p3 h19 ⊢
    have s4 := blk kD (by decide) p3 trivial
    have b23 : t2.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) := (f12.1 _ (by decide)).trans h23
    refine ⟨kD.res.toState (kC.res.toState t2), 10, 10, le_rfl, le_rfl, (((s1.trans s2).trans s3).trans s4).of_eq rfl rfl, rfl, b24, b25, ?_, rfl,
      (f12.trans f3).trans (frR rfl rfl _)⟩
    have e1 : (kC.res.toState t2).getReg .x19 = BitVec.ofNat 64 o.lf := h19
    have e2 : (kC.res.toState t2).getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) := b23
    rw [Result.toState_getReg]
    simp only [kD.res, RegFile.get, E.eval, BinOp.eval, e1, e2]
    have hdv : o.lf / 2 ^ (roundL o.r - 1 - d) ≤ o.lf := Nat.div_le_self _ _
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), shr_nat _ (by omega), xor1_nat (by omega)]; rfl

/-! ### End of a level -/

bbo_block mA 167 3
bbo_block mC 170 5
bbo_block qA 198 2

theorem mid_run {o : Own} (ok : o.Ok) {d : Nat} (hpc : s.pc = pcO 167) (hd : d < roundL o.r) (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1)))
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = (if d = 0 then pcO 170 else pcO 175) ∧ t.getReg .x22 = BitVec.ofNat 64 (2 ^ d) ∧
      t.getReg .x27 = BitVec.ofNat 64 0 ∧ Fr [.x22, .x27] [] s t := by
  have h2 := (shape o.r ok.r).1
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨mA.res.toState s, blk mA (by decide) hpc trivial, ?_, ?_, rfl, frR rfl rfl _⟩
  · ev [mA.res, h24]
    by_cases h : d = 0
    · subst h; rfl
    · rw [if_neg h, if_pos (by simpa using fun e => h ((ofNat_inj (a := d) (b := 0) (by omega) (by omega)).mp e))]; rfl
  · ev [mA.res, h22]; rw [shr_nat _ (by omega), pow_succ]; simp

/-- Set up the 2-node copy loop `(0x5c400..0x5c440) -> dst`. -/
theorem mC_run {o : Own} (ok : o.Ok) (hpc : s.pc = pcO 170) (c : Ctx o s) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = pcO 200 ∧ t.getReg .x5 = BitVec.ofNat 64 0x5c400 ∧
      t.getReg .x6 = BitVec.ofNat 64 0x5c440 ∧ t.getReg .x29 = BitVec.ofNat 64 o.dst ∧ Fr cClob [] s t := by
  have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8
  refine ⟨mC.res.toState s, blk mC (by decide) hpc ?_, rfl, rfl, rfl, ?_, frR rfl rfl _⟩
  · ev [mC.res, c.x2, bv_ofNat_add]; exact av8 (by omega) (by omega)
  · ev [mC.res, c.x2, c.out, bv_ofNat_add]

/-- Next level. -/
theorem qA_run {n : Nat} (hpc : s.pc = pcO 198) (h23 : s.getReg .x23 = BitVec.ofNat 64 n) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = pcO 110 ∧ t.getReg .x23 = BitVec.ofNat 64 (n + 1) ∧ Fr [.x23] [] s t :=
  ⟨qA.res.toState s, blk qA (by decide) hpc trivial, rfl, by ev [qA.res, h23, bv_ofNat_add], frR rfl rfl _⟩

/-! ### The climb -/

/-- Cost of `d` levels. -/
def climbK (r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 10 + (2 ^ (d + 1) * (108 + 23 * cap r d) + (4 + (2 ^ d * 72 + (12 + climbK r d))))
def climbB (r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 2 ^ (d + 1) * cap r d + ((if d = 0 then 0 else 2 ^ d) + climbB r d)

/-- What `d` levels may write. -/
def climbW (o : Own) (d : Nat) : List (Nat × Nat) :=
  [hbR, (0x5c200, 0x5c600), (o.F + 120, o.F + 144), if o.act then (o.slot 0, o.slot 0 + 32 * d) else hbR, (o.dst + 32, o.dst + 56)]

/-- State before the 2-node copy loop. -/
structure TopAt (o : Own) (s t : MachineState) (d : Nat) (x : List Node × List Node) : Prop where
  pc : t.pc = pcO 200
  fr : Fr cClob (climbW o d) s t
  x29 : t.getReg .x29 = BitVec.ofNat 64 o.dst
  x5 : t.getReg .x5 = BitVec.ofNat 64 0x5c400
  x6 : t.getReg .x6 = BitVec.ofNat 64 0x5c440
  left : Nd t 0x5c400 (x.1.getD 0 0)
  right : Nd t 0x5c420 (x.1.getD 1 0)
  len : x.2.length = d
  eds : o.act → ∀ e < d, Nd t (o.slot e) (x.2.getD e 0)

theorem slot_eq (o : Own) (d : Nat) : o.slot d = o.slot 0 + 32 * d := by unfold Own.slot slotA; omega

/-- The list of chain ends is the list of first components. -/
theorem getD_fst (ch : List (Node × Node)) (j : Nat) : (ch.map Prod.fst).getD j 0 = (ch.getD j 0).1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases ch[j]? <;> rfl

theorem subW1 (o : Own) (d : Nat) : Sub (endR :: edR o d) (climbW o (d + 1)) := by
  intro r hr
  simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨(0x5c200, 0x5c600), by simp [climbW], by simp, by simp⟩
  · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
  · exact ⟨(o.F + 120, o.F + 144), by simp [climbW], le_rfl, le_rfl⟩
  · have := slot_eq o d
    cases h : o.act
    · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
    · exact ⟨(o.slot 0, o.slot 0 + 32 * (d + 1)), by simp [climbW, h], by simp only [if_true]; omega, by simp only [if_true]; omega⟩

theorem subW2 (o : Own) (d : Nat) : Sub (climbW o d) (climbW o (d + 1)) := by
  intro r hr
  simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
  · exact ⟨_, by simp [climbW], le_rfl, le_rfl⟩
  · exact ⟨(o.F + 120, o.F + 144), by simp [climbW], le_rfl, le_rfl⟩
  · cases h : o.act
    · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
    · exact ⟨(o.slot 0, o.slot 0 + 32 * (d + 1)), by simp [climbW, h], by simp, by simp only [if_true]; omega⟩
  · exact ⟨_, by simp only [climbW, List.mem_cons]; simp, le_rfl, le_rfl⟩

/-- The edge of level `d` stays while the levels below run. -/
theorem slot_out {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : ∀ r ∈ climbW o d, o.slot d + 24 ≤ r.1 ∨ r.2 ≤ o.slot d := by
  have h1 := ok.slot_le hd; have h2 := slot_eq o d; have h3 := ok.F0; have h4 := ok.d0
  intro r hr
  simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · right; simp only; omega
  · left; simp only; omega
  · left; simp only; omega
  · right; split <;> simp only <;> omega
  · left; simp only; omega

theorem climb_step {o : Own} (ok : o.Ok) (d : Nat)
    (ih : ∀ e, d = e + 1 → ∀ (cur : List Node) (s : MachineState), s.pc = pcO 110 → Ctx o s →
      s.getReg .x22 = BitVec.ofNat 64 (2 ^ d) → s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - d) → (Arr s 0x5c200 (2 ^ d) fun j => cur.getD j 0) →
      Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds d cur) (climbK o.r d) (climbB o.r d) fun t x => TopAt o s t d x)
    (cur : List Node) (hd : d < roundL o.r) (hpc : s.pc = pcO 110) (c : Ctx o s)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1))) (h23 : s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d)) (hcur : Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) :
    Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds (d + 1) cur) (climbK o.r (d + 1)) (climbB o.r (d + 1)) fun t x => TopAt o s t (d + 1) x := by
  have hsm := ok.slot_le hd; have hF0 := ok.F0; have hF1 := ok.F1; have hd0 := ok.d0; have hd1 := ok.d1
  have hL := (shape o.r ok.r).1
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
  have hW1 := subW1 o d
  have hW0 : Sub [] (climbW o (d + 1)) := by simp [Sub]
  have hW3 : Sub [hbR, (o.F + 120, o.F + 136), (0x5c200, 0x5c400)] (climbW o (d + 1)) := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
    · exact ⟨(o.F + 120, o.F + 144), by simp [climbW], le_rfl, by simp⟩
    · exact ⟨(0x5c200, 0x5c600), by simp [climbW], le_rfl, by simp⟩
  have hcw : Sub (endR :: edR o d) (cWr o) := by
    intro r hr
    simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(0x5c200, 0x5c600), by simp [cWr], by simp, by simp⟩
    · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
    · exact ⟨(o.F + 120, o.F + 144), by simp [cWr], le_rfl, le_rfl⟩
    · split
      · exact ⟨(0x2000, 0x2600), by simp [cWr], by simp only; omega, by simp only; omega⟩
      · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
  obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a24, a25, a26, a27, f1⟩ := level_start ok hpc c hd h23
  have C1 : Ctx o t1 := c.frame ok f1 (by decide) (by simp [Sub])
  rw [ftsClimbM]
  refine (Run.steps s1 hk1 (Run.bind (chains_run ok p1 C1 hd ((f1.1 _ (by decide)).trans h22) a24 a25 a26 a27 (hcur.frame f1.2 (by omega) (by simp)))
    (K' := 4 + (2 ^ d * 72 + (12 + climbK o.r d))) (B' := (if d = 0 then 0 else 2 ^ d) + climbB o.r d) fun t2 ch h2 => ?_)).mono (by rw [climbK]; omega) le_rfl fun _ _ h => h
  obtain ⟨_, p2, f2, e2, ed2⟩ := h2
  have C2 : Ctx o t2 := C1.frame ok f2 (by decide) hcw
  obtain ⟨t3, s3, p3, b22, b27, f3⟩ := mid_run ok p2 hd (by rw [f2.1 _ (by decide), f1.1 _ (by decide)]; exact h22) ((f2.1 _ (by decide)).trans a24)
  have C3 : Ctx o t3 := C2.frame ok f3 (by decide) (by simp [Sub])
  have F3 : Fr cClob (climbW o (d + 1)) s t3 := ((f1.weaken (by decide) hW0).trans (f2.weaken (by decide) hW1)).trans (f3.weaken (by decide) hW0)
  have ed3 : o.act → Nd t3 (o.slot d) (ch.getD (o.sib d) 0).2 := fun h => (ed2 h).frame f3.2 (by omega) (by simp)
  have e3 : Arr t3 0x5c400 (2 ^ (d + 1)) fun j => (ch.map Prod.fst).getD j 0 := fun j hj => by
    simp only [getD_fst]; exact (e2.frame f3.2 (by omega) (by simp)) j hj
  refine (Run.steps s3 le_rfl ?_).mono (K := 3 + (2 ^ d * 72 + (12 + climbK o.r d))) (by omega) le_rfl fun _ _ h => h
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · -- two chain ends
    rw [if_pos rfl] at p3
    obtain ⟨t4, s4, p4, a5, a6, a29, f4⟩ := mC_run ok p3 C3
    simp only [if_true, pure_bind, ftsClimbM, List.nil_append]
    refine (Run.steps s4 le_rfl (Run.ret ⟨p4, F3.trans (f4.weaken (fun _ h => h) hW0), a29, a5, a6, ?_, ?_, rfl, fun ha e he => ?_⟩)).mono
      (by omega) (Nat.zero_le _) fun _ _ h => h
    · exact (e3 0 (by decide)).frame f4.2 (by omega) (by simp)
    · exact (e3 1 (by decide)).frame f4.2 (by omega) (by simp)
    · obtain rfl : e = 0 := by omega
      exact (ed3 ha).frame f4.2 (by omega) (by simp)
  · -- parents
    have h0 : d ≠ 0 := by omega
    rw [if_neg h0] at p3
    simp only [if_neg h0]
    refine (Run.bind (nodes_run ok p3 C3 hd b22 (by rw [f3.1 _ (by decide), f2.1 _ (by decide)]; exact a24) b27 e3) (K' := 12 + climbK o.r d) (B' := climbB o.r d)
      fun t4 nxt h4 => ?_).mono le_rfl (by omega) fun _ _ h => h
    obtain ⟨_, p4, f4, e4⟩ := h4
    have C4 : Ctx o t4 := C3.frame ok f4 (by decide) (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
      · exact ⟨(o.F + 120, o.F + 144), by simp [cWr], le_rfl, by simp⟩
      · exact ⟨(0x5c200, 0x5c600), by simp [cWr], le_rfl, by simp⟩)
    obtain ⟨t5, s5, p5, a23, f5⟩ := qA_run p4 (by rw [f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h23)
    rw [show roundL o.r - 1 - d + 1 = roundL o.r - d by omega] at a23
    have C5 : Ctx o t5 := C4.frame ok f5 (by decide) (by simp [Sub])
    have F5 : Fr cClob (climbW o (d + 1)) s t5 := (F3.trans (f4.weaken (by decide) hW3)).trans (f5.weaken (by decide) hW0)
    have ed5 : o.act → Nd t5 (o.slot d) (ch.getD (o.sib d) 0).2 := fun h => ((ed3 h).frame f4.2 (by omega) (by simp; omega)).frame f5.2 (by omega) (by simp)
    have e5 := e4.frame f5.2 (by omega) (by simp)
    refine (Run.steps s5 le_rfl (Run.bind (ih (d - 1) (by omega) nxt t5 p5 C5 (by rw [f5.1 _ (by decide), f4.1 _ (by decide)]; exact b22) a23 e5) (K' := 0) (B' := 0)
      fun t6 x h6 => Run.ret ?_)).mono (by omega) le_rfl fun _ _ h => h
    refine ⟨h6.pc, F5.trans (h6.fr.weaken (fun _ h => h) (subW2 o d)), h6.x29, h6.x5, h6.x6, h6.left, h6.right, by simp [h6.len], fun ha e he => ?_⟩
    simp only [getD_push, h6.len]
    rcases (show e < d ∨ e = d by omega) with h | rfl
    · rw [if_pos h]; exact h6.eds ha e h
    · rw [if_neg (by omega), if_pos rfl]
      exact (ed5 ha).frame h6.fr.2 (by omega) (slot_out ok hd)

theorem climb_run {o : Own} (ok : o.Ok) : ∀ (d : Nat) (cur : List Node) (s : MachineState), d < roundL o.r → s.pc = pcO 110 → Ctx o s →
    s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1)) → s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) → (Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) →
    Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds (d + 1) cur) (climbK o.r (d + 1)) (climbB o.r (d + 1)) fun t x => TopAt o s t (d + 1) x
  | 0, cur, _, hd, hpc, c, h22, h23, hcur => climb_step ok 0 (fun e he => by omega) cur hd hpc c h22 h23 hcur
  | d + 1, cur, _, hd, hpc, c, h22, h23, hcur => climb_step ok (d + 1) (fun e he cur s hpc c h22 h23 hcur => by
      refine climb_run ok d cur s (by omega) hpc c h22 ?_ hcur
      rw [h23]; congr 1; omega) cur hd hpc c h22 h23 hcur

/-- Stack slots of the saved registers. -/
def savedL : List (Nat × Reg) := [(0, .x1), (8, .x8), (16, .x9), (24, .x18), (32, .x19), (40, .x20), (48, .x21), (56, .x22), (64, .x23), (72, .x24), (80, .x25),
  (88, .x26), (96, .x27)]

/-- The registers of `s` are saved at `F`. -/
def Saved (s : MachineState) (F : Nat) (t : MachineState) : Prop := ∀ q ∈ savedL, t.getMem (BitVec.ofNat 64 (F + q.1)) = s.getReg q.2

theorem wrap144 {F n : Nat} (h : 18446744073709551472 ≤ n) (h' : n < 18446744073709551616) :
    BitVec.ofNat 64 (F + 144) + BitVec.ofNat 64 n = BitVec.ofNat 64 (F + (n - 18446744073709551472)) := by
  apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem off_inj {F a b : Nat} (hF : F + 144 ≤ 2 ^ 63) (ha : a < 144) (hb : b < 144) : BitVec.ofNat 64 (F + a) = BitVec.ofNat 64 (F + b) ↔ a = b := by
  rw [ofNat_inj (by omega) (by omega)]; omega

bbo_block eA 2 5
bbo_block eB 7 10
bbo_block eLoop 200 5
bbo_block eTail 209 2
shrincs_block eD := symRun {} CODE_restore SG_PC_restore 40

/-- Entry: `addi sp, sp, -144; jal t4, save` (the shared stores of `s11 .. s0, ra`, `SgSave`), then words 2 to 6. -/
theorem eA_run {F dst : Nat} (hpc : s.pc = pcO 0) (hF8 : F % 8 = 0) (hF1 : F + 144 ≤ 0x1000000) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 144))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 dst) :
    ∃ t, Steps signImage s 21 21 t ∧ t.pc = pcO 7 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x8 = s.getReg .x10 ∧ t.getReg .x9 = s.getReg .x11 ∧
      t.getReg .x18 = s.getReg .x12 ∧ t.getReg .x19 = s.getReg .x13 ∧ t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x4 = s.getReg .x4 ∧ Saved s F t ∧
      t.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 dst ∧ MemEqOutside [(F, F + 112)] s t := by
  have hF : F + 144 ≤ 2 ^ 63 := by omega
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨u, su, pu, u2, ur, us, um⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_bgs_build_owner 0 2 (by decide +kernel)) 0 (by decide)
    0xf70#12 4164#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) F
    (SgSave.sp_sub 144 _ h2 (by decide) (by decide) (by omega)) hF8 (by rw [hms]; omega)
  have sl : ∀ i < 13, u.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (SgSave.saveReg i) := fun i hi => us i (Nat.zero_le _) hi
  have mo : MemEqOutside [(F, F + 112)] s u := SgSave.save_out (by omega) um 112 (by decide)
  have u14 : u.getReg .x14 = BitVec.ofNat 64 dst := (ur .x14 (by decide) (by decide)).trans h14
  have hm : ∀ x, (eA.res.toState u).getMem x = memEval u eA.res.st.mem x := fun _ => rfl
  have mt : MemEqOutside [(F, F + 112)] u (eA.res.toState u) := SymState.memEqOutside u _ fun kv hkv a ha => by
    have h0 := ha _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 112 → a ≠ BitVec.ofNat 64 (F + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
    simp only [eA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simp only [Addr.eval, E.eval, u2, bv_ofNat_add]; exact hn _ (by decide)
  refine ⟨eA.res.toState u, Steps.of_eq (su.trans (blk eA (by decide) (pu.trans (by decide)) ?_)) rfl rfl, rfl, ?_,
    (ur .x10 (by decide) (by decide) : u.getReg .x10 = _), (ur .x11 (by decide) (by decide) : u.getReg .x11 = _),
    (ur .x12 (by decide) (by decide) : u.getReg .x12 = _), (ur .x13 (by decide) (by decide) : u.getReg .x13 = _),
    (ur .x3 (by decide) (by decide) : u.getReg .x3 = _), (ur .x4 (by decide) (by decide) : u.getReg .x4 = _), ?_, ?_, fun a ha => (mt a ha).trans (mo a ha)⟩
  · ev [eA.res, u2, bv_ofNat_add]
    exact av8 (by omega) (by omega)
  · ev [eA.res, u2]
  · intro q hq
    simp only [savedL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hm]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [eA.res, memEval, Addr.eval, E.eval, u2, bv_ofNat_add, off_inj hF, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, if_true, if_false] <;>
      first | exact sl 0 (by decide) | exact sl 1 (by decide) | exact sl 2 (by decide) | exact sl 3 (by decide) | exact sl 4 (by decide) | exact sl 5 (by decide) | exact sl 6 (by decide) | exact sl 7 (by decide) | exact sl 8 (by decide) | exact sl 9 (by decide) | exact sl 10 (by decide) | exact sl 11 (by decide) | (have h := sl 12 (by decide); rw [show 96 - 8 * 12 = 0 from rfl] at h; exact h)
  · rw [hm]
    simp only [eA.res, memEval, Addr.eval, E.eval, u2, u14, bv_ofNat_add, ↓reduceIte]

theorem eB_run {F r ow pos : Nat} (hpc : s.pc = pcO 7) (hF8 : F % 8 = 0) (hF0 : 0x200000 ≤ F) (hF1 : F + 144 ≤ 0xfffa70) (hr : r < 15) (how : ow < 2 ^ 16) (hp : pos < 2 ^ 40)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h3 : s.getReg .x3 = 0x1000#64) (h4 : s.getReg .x4 = 0x1000000#64) (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h9 : s.getReg .x9 = BitVec.ofNat 64 ow)
    (hpos : s.getMem 0x10e0#64 = BitVec.ofNat 64 pos) (hrow : s.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * r)) = rowW r) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = (if r = 14 then pcO 17 else pcO 82) ∧ t.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) ∧
      (r ≠ 14 → t.getReg .x21 = BitVec.ofNat 64 (roundL r)) ∧ t.getMem (BitVec.ofNat 64 (F + 112)) = BitVec.ofNat 64 (0xfffd38 + 8 * r) ∧
      Fr [.x5, .x6, .x7, .x20, .x21] [(F + 112, F + 120)] s t := by
  have hA : 0xfffd38 + r * 8 = 0xfffd38 + 8 * r := by omega
  have htp : (0x1000000#64 : BitVec 64) + 18446744073709550904#64 = BitVec.ofNat 64 0xfffd38 := rfl
  have hgp : (0x1000#64 : BitVec 64) + 224#64 = 0x10e0#64 := rfl
  have hw : BitVec.ofNat 64 pos ||| BitVec.ofNat 64 ow <<< 48 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) := by
    rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; unfold bgsWord1; omega
  have hm : ∀ x, (eB.res.toState s).getMem x = if x = BitVec.ofNat 64 (F + 112) then BitVec.ofNat 64 (0xfffd38 + 8 * r) else s.getMem x := fun x => by
    rw [Result.toState_getMem]; ev [eB.res, memEval, h2, h3, h4, h8, htp, hgp, shl_nat, bv_ofNat_add, hA]
  refine ⟨eB.res.toState s, blk eB (by decide) hpc ?_, ?_, ?_, fun h14 => ?_, by rw [hm, if_pos rfl], SymState.regsPreserved rfl s _, fun x hx => ?_⟩
  · ev [eB.res, h2, h3, h4, h8, htp, hgp, shl_nat, bv_ofNat_add]
    repeat' apply And.intro
    all_goals first | omega | (rw [Ne, ofNat_inj (by omega) (by omega)]; omega) | exact av1 (by omega) | exact av8 (by omega) (by omega) | decide
  · ev [eB.res, h8]
    by_cases h : r = 14
    · subst h; rfl
    · rw [if_neg h, if_pos (by simpa using fun e => h ((ofNat_inj (a := r) (b := 14) (by omega) (by omega)).mp e))]; rfl
  · ev [eB.res, h3, h9, hgp, hpos]; exact hw
  · ev [eB.res, h4, h8, htp, shl_nat, bv_ofNat_add, hA, hrow]; exact (row_facts r hr).2.1 h14
  · have hx := hx _ (List.mem_singleton.mpr rfl)
    rw [hm, if_neg]
    rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega

theorem eLoop_step {u : MachineState} {p dst : Nat} (hpc : u.pc = pcO 200) (h5 : u.getReg .x5 = BitVec.ofNat 64 p)
    (h6 : u.getReg .x6 = BitVec.ofNat 64 0x5c440) (h29 : u.getReg .x29 = BitVec.ofNat 64 dst)
    (hp8 : p % 8 = 0) (hp0 : 0x5c400 ≤ p) (hp1 : p + 8 ≤ 0x5c440) (hd8 : dst % 8 = 0) (hd0 : 0xa0000 ≤ dst) (hd1 : dst + 8 ≤ 0xb0000) :
    ∃ t, Steps signImage u 5 5 t ∧ t.pc = (if p + 8 < 0x5c440 then pcO 200 else pcO 209) ∧
      t.getReg .x5 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x6 = BitVec.ofNat 64 0x5c440 ∧
      t.getReg .x29 = BitVec.ofNat 64 (dst + 8) ∧ t.getMem (BitVec.ofNat 64 dst) = u.getMem (BitVec.ofNat 64 p) ∧
      Fr [.x5, .x7, .x29] [(dst, dst + 8)] u t := by
  have hm : ∀ x, (eLoop.res.toState u).getMem x = if x = BitVec.ofNat 64 dst then u.getMem (BitVec.ofNat 64 p) else u.getMem x := fun x => by
    rw [Result.toState_getMem]; ev [eLoop.res, memEval, h5, h29, BitVec.add_zero]
  refine ⟨eLoop.res.toState u, blk eLoop (by decide) hpc ?_, ?_, ?_, h6, ?_, by rw [hm, if_pos rfl], SymState.regsPreserved rfl u _, fun x hx => ?_⟩
  · ev [eLoop.res, h5, h29, BitVec.add_zero]
    exact ⟨av8 (by omega) (by omega), av8 (by omega) (by omega)⟩
  · ev [eLoop.res, h5, h6, bv_ofNat_add, ult_nat (show p + 8 < 2 ^ 64 by omega) (show 0x5c440 < 2 ^ 64 by omega), decide_eq_true_eq]
    by_cases h : p + 8 < 0x5c440 <;> simp [h] <;> decide
  · ev [eLoop.res, h5, bv_ofNat_add]
  · ev [eLoop.res, h29, bv_ofNat_add]
  · have hx := hx _ (List.mem_singleton.mpr rfl)
    rw [hm, if_neg]
    rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega

theorem eLoop_run {u : MachineState} {dst : Nat} (hpc : u.pc = pcO 200) (h5 : u.getReg .x5 = BitVec.ofNat 64 0x5c400)
    (h6 : u.getReg .x6 = BitVec.ofNat 64 0x5c440) (h29 : u.getReg .x29 = BitVec.ofNat 64 dst)
    (hd8 : dst % 8 = 0) (hd0 : 0xa0000 ≤ dst) (hd1 : dst + 64 ≤ 0xb0000) :
    ∃ t, Steps signImage u 40 40 t ∧ t.pc = pcO 209 ∧
      (∀ k < 8, t.getMem (BitVec.ofNat 64 (dst + 8 * k)) = u.getMem (BitVec.ofNat 64 (0x5c400 + 8 * k))) ∧
      Fr [.x5, .x7, .x29] [(dst, dst + 64)] u t := by
  have haux : ∀ n, n ≤ 8 → ∃ t, Steps signImage u (5 * n) (5 * n) t ∧
      t.pc = (if n < 8 then pcO 200 else pcO 209) ∧
      t.getReg .x5 = BitVec.ofNat 64 (0x5c400 + 8 * n) ∧ t.getReg .x6 = BitVec.ofNat 64 0x5c440 ∧
      t.getReg .x29 = BitVec.ofNat 64 (dst + 8 * n) ∧
      (∀ k < n, t.getMem (BitVec.ofNat 64 (dst + 8 * k)) = u.getMem (BitVec.ofNat 64 (0x5c400 + 8 * k))) ∧
      Fr [.x5, .x7, .x29] [(dst, dst + 8 * n)] u t := by
    intro n
    induction n with
    | zero =>
      intro _; refine ⟨u, Steps.refl u, by simp [hpc], h5, h6, h29, fun _ hk => absurd hk (by omega), Fr.refl _ _ _⟩
    | succ n ih =>
      intro hn
      obtain ⟨t1, s1, p1, a5, a6, a29, hm1, f1⟩ := ih (by omega)
      rw [if_pos (by omega)] at p1
      obtain ⟨t2, s2, p2, b5, b6, b29, hm2, f2⟩ := eLoop_step p1 a5 a6 a29 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨t2, (s1.trans s2).of_eq (by omega) (by omega), ?_, ?_, b6, ?_, fun k hk => ?_, ?_⟩
      · by_cases h : n + 1 < 8
        · rw [if_pos (by omega)] at p2; rw [if_pos h]; exact p2
        · rw [if_neg (by omega)] at p2; rw [if_neg h]; exact p2
      · rw [b5]; congr 1
      · rw [b29]; congr 1
      · by_cases hk' : k < n
        · exact (mem_nat f2.2 (by omega) (by simp; omega)).trans (hm1 k hk')
        · obtain rfl : k = n := by omega
          exact hm2.trans (mem_nat f1.2 (by omega) (by simp; omega))
      · exact (f1.weaken (fun _ h => h) (by simp [Sub])).trans (f2.weaken (fun _ h => h) (by simp [Sub]; omega))
  obtain ⟨t, st, pt, _, _, _, hm, fr⟩ := haux 8 le_rfl
  exact ⟨t, st, by simpa using pt, hm, fr⟩

theorem end_run {u : MachineState} {F dst : Nat} {nd0 nd1 : Node} (hpc : u.pc = pcO 200) (hF8 : F % 8 = 0) (hF1 : F + 144 ≤ 0x1000000) (hF0 : 0x200000 ≤ F)
    (h2 : u.getReg .x2 = BitVec.ofNat 64 F) (h5 : u.getReg .x5 = BitVec.ofNat 64 0x5c400) (h6 : u.getReg .x6 = BitVec.ofNat 64 0x5c440)
    (h29 : u.getReg .x29 = BitVec.ofNat 64 dst) (hd8 : dst % 8 = 0) (hd0 : 0xa0000 ≤ dst) (hd1 : dst + 64 ≤ 0xb0000)
    (hn0 : Nd u 0x5c400 nd0) (hn1 : Nd u 0x5c420 nd1) (hs : Saved s F u) :
    ∃ t, Steps signImage u 57 57 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 144) ∧ t.getReg .x3 = u.getReg .x3 ∧
      t.getReg .x4 = u.getReg .x4 ∧ (∀ q ∈ savedL, t.getReg q.2 = s.getReg q.2) ∧ Nd t dst nd0 ∧ Nd t (dst + 32) nd1 ∧ MemEqOutside [(dst, dst + 64)] u t := by
  obtain ⟨t2, s12, p2, hcp, f12⟩ := eLoop_run hpc h5 h6 h29 hd8 hd0 hd1
  have N0' : Nd t2 dst nd0 := ⟨(hcp 0 (by decide)).trans hn0.1, (hcp 1 (by decide)).trans hn0.2.1, (hcp 2 (by decide)).trans hn0.2.2⟩
  have N1 : Nd t2 (dst + 32) nd1 := ⟨(hcp 4 (by decide)).trans hn1.1, (hcp 5 (by decide)).trans hn1.2.1, (hcp 6 (by decide)).trans hn1.2.2⟩
  have m12 : MemEqOutside [(dst, dst + 64)] u t2 := f12.2
  have t2_2 : t2.getReg .x2 = BitVec.ofNat 64 F := (f12.1 _ (by decide)).trans h2
  have t2_3 : t2.getReg .x3 = u.getReg .x3 := f12.1 _ (by decide)
  have t2_4 : t2.getReg .x4 = u.getReg .x4 := f12.1 _ (by decide)
  have s3 := blk eTail (by decide) p2 trivial
  have t3_2 : (eTail.res.toState t2).getReg .x2 = BitVec.ofNat 64 F := t2_2
  have t3_5 : (eTail.res.toState t2).getReg .x5 = BitVec.ofNat 64 (F + 144) := by ev [eTail.res, t2_2, bv_ofNat_add]
  have p3 : (eTail.res.toState t2).pc = SG_PC_restore := rfl
  have sv : Saved s F (eTail.res.toState t2) := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (mem_nat m12 (by omega) (by simp; omega)).trans (hs q hq)
  have t3_3 : (eTail.res.toState t2).getReg .x3 = u.getReg .x3 := t2_3
  have t3_4 : (eTail.res.toState t2).getReg .x4 = u.getReg .x4 := t2_4
  have N0'' : Nd (eTail.res.toState t2) dst nd0 := N0'
  have N1'' : Nd (eTail.res.toState t2) (dst + 32) nd1 := N1
  have m13 : MemEqOutside [(dst, dst + 64)] u (eTail.res.toState t2) := m12
  generalize eTail.res.toState t2 = t3 at *
  have s4 := symRun_sound eD codeAt_SG_restore t3 p3 (by
    ev [eD.res, t3_2, bv_ofNat_add, BitVec.add_zero]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega))
  refine ⟨eD.res.toState t3, ((s12.trans s3).trans s4).of_eq rfl rfl, ?_, t3_5, t3_3, t3_4, fun q hq => ?_, N0'', N1'', m13⟩
  · ev [eD.res, t3_2]
    have h := sv (0, .x1) (by decide)
    simp only [Nat.add_zero] at h
    rw [h]; rfl
  · have h := sv q hq
    simp only [savedL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      ev [eD.res, t3_2, bv_ofNat_add] <;> exact h

bbo_block iA 82 5
bbo_block iB 108 2
bbo_block iC 109 1
bbo_block iZ 17 1

/-- Registers that the leaves change, and what they may write. -/
def lClob : List Reg := .x21 :: cClob
def leafW (o : Own) : List (Nat × Nat) := [hbR, prfR, (o.F + 120, o.F + 136), (0x5c200, 0x5c400), if o.act ∧ o.r = 14 then (0x2000, 0x2000 + 24) else hbR]

/-- State between the leaves and the climb. -/
structure LeavesAt (o : Own) (s t : MachineState) (lv : List (Node × Node)) : Prop where
  pc : t.pc = pcO 110
  ctx : Ctx o t
  x22 : t.getReg .x22 = BitVec.ofNat 64 (2 ^ roundL o.r)
  x23 : t.getReg .x23 = BitVec.ofNat 64 0
  fr : Fr lClob (leafW o) s t
  arr : Arr t 0x5c200 (2 ^ roundL o.r) fun j => (lv.getD j 0).1
  guard : o.act → o.r = 14 → Nd t 0x2000 (lv.getD o.lf 0).2

def leafB (r : Nat) : Nat := if r = 14 then 78 else 2 ^ roundL r

theorem child_eq {r ow x : Nat} (hr : r < 14) (hx : x < 2 ^ roundL r) : child r ow x = ow * 2 ^ roundL r % 512 + x := by
  unfold child
  rcases (show roundL r = 4 ∨ roundL r = 3 by unfold roundL; split_ifs <;> simp) with h | h <;> rw [h] at hx ⊢ <;> omega

/-- Rounds 0 to 13. -/
theorem leavesA {o : Own} (ok : o.Ok) (hr : o.r ≠ 14) {src : Nat} {tops : List (Node × Node)} (seed : BitVec 128) (hpc : s.pc = pcO 82) (c : Ctx o s)
    (how : o.ow < 512) (h9 : s.getReg .x9 = BitVec.ofNat 64 o.ow) (h18 : s.getReg .x18 = BitVec.ofNat 64 src) (hs8 : src % 8 = 0) (hlo : 0xa0000 ≤ src) (hhi : src + 0x8000 ≤ 0xb0000)
    (ht : ∀ x < 2 ^ roundL o.r, Nd s (src + 64 * child o.r o.ow x) (tops.getD (child o.r o.ow x) 0).1 ∧ Nd s (src + 64 * child o.r o.ow x + 32) (tops.getD (child o.r o.ow x) 0).2) :
    Run s (ftsLeavesM seed o.pos o.r o.ow tops (o.ds.getD 2 0)) 2176 (leafB o.r) (LeavesAt o s) := by
  have hr14 : o.r < 14 := by have := ok.r; omega
  have hL := (shape o.r ok.r).1
  have hL16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hL
  have hbc : ∀ x < 2 ^ roundL o.r, child o.r o.ow x = o.ow * 2 ^ roundL o.r % 512 + x := fun x hx => child_eq hr14 hx
  have hbm : o.ow * 2 ^ roundL o.r % 512 + 16 ≤ 512 + 16 := by omega
  have s1 := blk iA (by decide) hpc trivial
  have f1 : Fr [.x23, .x24, .x25] [] s (iA.res.toState s) := frR rfl rfl _
  have hsh : (BitVec.ofNat 64 (roundL o.r)).toNat % 64 = roundL o.r := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have a23 : (iA.res.toState s).getReg .x23 = BitVec.ofNat 64 (o.ow * 2 ^ roundL o.r % 512) := by
    rw [Result.toState_getReg]; simp only [iA.res, RegFile.get, E.eval, BinOp.eval, h9, c.x21, hsh, shl_nat]
    have hmul : o.ow * 2 ^ roundL o.r ≤ 512 * 2 ^ 4 := Nat.mul_le_mul how.le hL16
    have h := VfCommonHelpers.bv_and_mask_eq (BitVec.ofNat 64 (o.ow * 2 ^ roundL o.r)) 9 (by decide)
    rw [bv_ofNat_toNat_of_lt (by omega)] at h
    exact h
  have a25 : (iA.res.toState s).getReg .x25 = BitVec.ofNat 64 (2 ^ roundL o.r) := by
    rw [Result.toState_getReg]; simp only [iA.res, RegFile.get, E.eval, BinOp.eval, c.x21, hsh, shl_nat, Nat.one_mul]
  have a24 : (iA.res.toState s).getReg .x24 = BitVec.ofNat 64 0 := rfl
  have p1 : (iA.res.toState s).pc = pcO 87 := rfl
  unfold ftsLeavesM
  rw [if_neg hr]
  refine (Run.steps s1 (by decide) (K := 2 ^ roundL o.r * 70 + 2) ?_).mono (by simp only [iA.res]; omega) (B := 2 ^ roundL o.r * 1) (by rw [leafB, if_neg hr]; omega) fun _ _ h => h
  generalize iA.res.toState s = t1 at *
  have hT : ∀ x < 2 ^ roundL o.r, Nd t1 (src + 64 * (o.ow * 2 ^ roundL o.r % 512 + x)) (tops.getD (o.ow * 2 ^ roundL o.r % 512 + x) 0).1 ∧
      Nd t1 (src + 64 * (o.ow * 2 ^ roundL o.r % 512 + x) + 32) (tops.getD (o.ow * 2 ^ roundL o.r % 512 + x) 0).2 := fun x hx => by
    have h := ht x hx
    rw [hbc x hx] at h
    exact ⟨h.1.frame f1.2 (by omega) (by simp), h.2.frame f1.2 (by omega) (by simp)⟩
  have hF0 := ok.F0; have hF1 := ok.F1; have hF8 := ok.F8
  refine Run.andThen (gl_loop (F := o.F) (r := o.r) (ow := o.ow) (pos := o.pos) (tops := tops) p1 ((f1.1 _ (by decide)).trans c.x2) hF8 hF0 (by omega)
    ((f1.1 _ (by decide)).trans c.x3) hr14 hL ((f1.1 _ (by decide)).trans c.x8) ((f1.1 _ (by decide)).trans h18)
    ((f1.1 _ (by decide)).trans c.x20) a23 a24 a25 hs8 (by omega) (by omega) hbc hT) ?_
  rintro t2 lv ⟨_, p2, f2, e2⟩
  have f3 : Fr lClob (leafW o) t2 (iB.res.toState t2) := frR rfl rfl _
  have F2 : Fr lClob (leafW o) s t2 := (f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub, leafW]))
  have hcw : Sub [hbR, (o.F + 120, o.F + 136), curR] (cWr o) := by
    intro r hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
    · exact ⟨(o.F + 120, o.F + 144), by simp [cWr], le_rfl, by simp⟩
    · exact ⟨(0x5c200, 0x5c600), by simp [cWr], le_rfl, by simp [curR]⟩
  have C2 : Ctx o t2 := (c.frame ok f1 (by decide) (by simp [Sub])).frame ok f2 (by decide) hcw
  have f3' : Fr cClob [] t2 (iB.res.toState t2) := frR rfl rfl _
  exact ⟨iB.res.toState t2, 2, le_rfl, blk iB (by decide) p2 trivial, rfl, C2.frame ok f3' (fun _ h => h) (by simp [Sub]), (f2.1 .x25 (by decide)).trans a25, rfl, F2.trans f3,
    e2.frame f3'.2 (by omega) (by simp), fun _ h => absurd h hr⟩

/-- Round 14. -/
theorem leavesB {o : Own} (ok : o.Ok) (hr : o.r = 14) (tops : List (Node × Node)) {seed : BitVec 128} (hpc : s.pc = pcO 18) (c : Ctx o s) (hseed : SkSeedInMem s seed) :
    Run s (ftsLeavesM seed o.pos o.r o.ow tops (o.ds.getD 2 0)) 2175 (leafB o.r) (LeavesAt o s) := by
  have hL : roundL o.r = 2 := (shape o.r ok.r).2.2.1 hr
  unfold ftsLeavesM
  rw [if_pos hr]
  refine (prf_run (k := fun sd => seqM (fun x => ftsChainSaveM o.pos 14 o.ow 2 x (o.ds.getD 2 0) (seedNode (sd.getD x 0))) 4 0) (K := 4 * 536 + 3) (B := 4 * 19)
    hpc c hseed fun t1 sd p1 f1 a24 hs => Run.andThen (guards_run ok hr p1 (c.frame ok f1 (by decide) (by simp [Sub, cWr])) a24 hs) ?_).mono
    (by omega) (by rw [leafB, if_pos hr]) fun _ _ h => h
  rintro t2 lv ⟨_, p2, f2, e2, g2⟩
  have hsub : Sub (g14R o) (cWr o) := by cases h : o.act <;> simp [Sub, g14R, cWr, h]
  have C2 : Ctx o t2 := (c.frame ok f1 (by decide) (by simp [Sub, cWr])).frame ok f2 (by decide) hsub
  have s3 := blk gJ (by decide) p2 trivial
  have p3 : (gJ.res.toState t2).pc = pcO 109 := rfl
  have s4 := blk iC (by decide) p3 trivial
  have f3 : Fr cClob [] t2 (iC.res.toState (gJ.res.toState t2)) := (frR rfl rfl [] : Fr cClob [] t2 (gJ.res.toState t2)).trans (frR rfl rfl _)
  have F2 : Fr lClob (leafW o) s t2 := (f1.weaken (by decide) (by simp [Sub, leafW])).trans (f2.weaken (by decide) (by
    cases h : o.act <;> simp [Sub, g14R, leafW, h, hr]))
  refine ⟨iC.res.toState (gJ.res.toState t2), 3, le_rfl, (s3.trans s4).of_eq rfl rfl, rfl, C2.frame ok f3 (fun _ h => h) (by simp [Sub]), by rw [hL]; rfl, rfl,
    F2.trans (f3.weaken (by decide) (by simp [Sub])), by rw [hL]; exact e2.frame f3.2 (by decide) (by simp), fun ha _ => (g2 ha).frame f3.2 (by decide) (by simp)⟩

/-! ### The whole routine -/

theorem cost_all : ∀ r < 15, 34 + (2176 + (climbK r (roundL r) + 57)) ≤ 12000 ∧ leafB r + climbB r (roundL r) ≤ ownB r := by decide +kernel

/-- Everything that the routine writes. -/
def ownW (o : Own) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (o.dst, o.dst + 64), (o.F, o.F + 144)] ++
    if o.act then [(o.slot 0, o.slot 0 + 32 * roundL o.r), if o.r = 14 then (0x2000, 0x2020) else (0, 0)] else []

/-- Result of the routine. -/
structure Done (o : Own) (s t : MachineState) (x : (Node × Node) × Node × List Node) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  regs : RegsPreserved callerClob s t
  mem : MemEqOutside (ownW o) s t
  left : Nd t o.dst x.1.1
  right : Nd t (o.dst + 32) x.1.2
  guard : o.act → o.r = 14 → Nd t 0x2000 x.2.1
  eds : o.act → ∀ d < roundL o.r, Nd t (o.slot d) (x.2.2.getD d 0)

theorem subL (o : Own) : Sub (leafW o) (ownW o) := by
  intro r hr
  simp only [leafW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨hbR, by simp [ownW], le_rfl, le_rfl⟩
  · exact ⟨prfR, by simp [ownW], le_rfl, le_rfl⟩
  · exact ⟨(o.F, o.F + 144), by simp [ownW], by simp, by simp⟩
  · exact ⟨(0x5c200, 0x5c600), by simp [ownW], le_rfl, by simp⟩
  · split
    · rename_i h; exact ⟨(0x2000, 0x2020), by simp [ownW, h.1, h.2], le_rfl, by simp⟩
    · exact ⟨hbR, by simp [ownW], le_rfl, le_rfl⟩

theorem subC (o : Own) : Sub (climbW o (roundL o.r)) (ownW o) := by
  intro r hr
  simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨hbR, by simp [ownW], le_rfl, le_rfl⟩
  · exact ⟨(0x5c200, 0x5c600), by simp [ownW], le_rfl, le_rfl⟩
  · exact ⟨(o.F, o.F + 144), by simp [ownW], by simp, le_rfl⟩
  · split
    · rename_i h; exact ⟨(o.slot 0, o.slot 0 + 32 * roundL o.r), by simp [ownW, h], le_rfl, le_rfl⟩
    · exact ⟨hbR, by simp [ownW], le_rfl, le_rfl⟩
  · exact ⟨(o.dst, o.dst + 64), by simp [ownW], by simp, by simp only; omega⟩

theorem memW {rs : List (Nat × Nat)} {o : Own} (h : MemEqOutside rs s t) (hs : Sub rs (ownW o)) : MemEqOutside (ownW o) s t :=
  h.mono fun a ha r hr => by obtain ⟨r', h1, h2, h3⟩ := hs r hr; have := ha r' h1; omega

theorem owner_run {o : Own} (ok : o.Ok) {src : Nat} {tops : List (Node × Node)} {seed : BitVec 128} (hpc : s.pc = SG_PC_bgs_build_owner) (h3 : s.getReg .x3 = 0x1000#64) (h4 : s.getReg .x4 = 0x1000000#64) (how : o.ow < 512) (hp : o.pos < 2 ^ 40)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (o.F + 144)) (h10 : s.getReg .x10 = BitVec.ofNat 64 o.r) (h11 : s.getReg .x11 = BitVec.ofNat 64 o.ow)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 src) (h13 : s.getReg .x13 = if o.act then BitVec.ofNat 64 o.lf else -1) (h14 : s.getReg .x14 = BitVec.ofNat 64 o.dst)
    (hpos : s.getMem 0x10e0#64 = BitVec.ofNat 64 o.pos) (hrow : s.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * o.r)) = rowW o.r)
    (hdig : ∀ d < (caps o.r).length, s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0)) (hseed : SkSeedInMem s seed)
    (hs8 : src % 8 = 0) (hlo : 0xa0000 ≤ src) (hhi : src + 0x8000 ≤ 0xb0000) (_ : o.dst + 64 ≤ src ∨ src + 0x8000 ≤ o.dst)
    (ht : o.r ≠ 14 → ∀ x < 2 ^ roundL o.r, Nd s (src + 64 * child o.r o.ow x) (tops.getD (child o.r o.ow x) 0).1 ∧
      Nd s (src + 64 * child o.r o.ow x + 32) (tops.getD (child o.r o.ow x) 0).2) :
    Run s (ftsOwnerM seed o.pos o.r tops o.lf o.ds o.ow) 12000 (ownB o.r) (Done o s) := by
  have h1 := ok.r; have hF8 := ok.F8; have hF0 := ok.F0; have hF1 := ok.F1; have hd8 := ok.d8; have hd0 := ok.d0; have hd1 := ok.d1
  have hc4 : (caps o.r).length ≤ 4 := by unfold caps; split_ifs <;> decide
  have hL := shape o.r ok.r
  have hL16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hL.1
  -- entry
  obtain ⟨t1, s1, p1, a2, a8, a9, a18, a19, a3, a4, sv1, o1, m1⟩ := eA_run hpc hF8 (by omega) h2 h14
  have key1 : ∀ a, a + 8 ≤ 0x1000000 → (a < 0x200000 ∨ 0xfffa70 ≤ a) → t1.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => mem_nat m1 (by omega) (by simp; omega)
  obtain ⟨t2, s2, p2, b20, b21, r2, f2⟩ := eB_run (r := o.r) (ow := o.ow) (pos := o.pos) p1 hF8 hF0 hF1 h1 (by omega) hp a2 (a3.trans h3) (a4.trans h4) (a8.trans h10) (a9.trans h11)
    ((key1 0x10e0 (by decide) (by decide)).trans hpos) ((key1 _ (by omega) (by omega)).trans hrow)
  have m2 : MemEqOutside [(o.F, o.F + 144)] s t2 := fun a ha => by
    have ha := ha _ (List.mem_singleton.mpr rfl)
    simp only at ha
    exact (f2.2 a (by simp; omega)).trans (m1 a (by simp; omega))
  have key2 : ∀ a, a + 8 ≤ 0x1000000 → (a < 0x200000 ∨ 0xfffa70 ≤ a) → t2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => mem_nat m2 (by omega) (by simp; omega)
  have sv2 : Saved s o.F t2 := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (mem_nat f2.2 (by omega) (by simp; omega)).trans (sv1 q hq)
  have mk : ∀ u, Fr [.x21] [] t2 u → u.getReg .x21 = BitVec.ofNat 64 (roundL o.r) → Ctx o u := fun u hu h21 => by
    have hm : ∀ a, u.getMem a = t2.getMem a := fun a => hu.2 a (by simp)
    refine ⟨?_, ?_, ?_, ?_, (hu.1 _ (by decide)).trans b20, h21, ?_, (hm _).trans r2, ?_, fun d hd => ?_⟩
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a2
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a3.trans h3
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a8.trans h10
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a19.trans h13
    · rw [hm]; exact (mem_nat f2.2 (by omega) (by simp)).trans o1
    · rw [hm]; exact (key2 _ (by omega) (by omega)).trans hrow
    · rw [hm]; exact (key2 _ (by omega) (by omega)).trans (hdig d hd)
  have leaves : Run t2 (ftsLeavesM seed o.pos o.r o.ow tops (o.ds.getD 2 0)) 2176 (leafB o.r) (LeavesAt o t2) := by
    by_cases hr : o.r = 14
    · rw [if_pos hr] at p2
      have f3 : Fr [.x21] [] t2 (iZ.res.toState t2) := frR rfl rfl _
      refine (Run.steps (blk iZ (by decide) p2 trivial) (by decide) (leavesB (s := iZ.res.toState t2) (seed := seed) ok hr tops rfl (mk _ f3 (by rw [hL.2.2.1 hr]; rfl)) ?_)).mono (by decide) le_rfl
        fun t lv h => ⟨h.pc, h.ctx, h.x22, h.x23, (f3.weaken (by decide) (by simp [Sub])).trans h.fr, h.arr, h.guard⟩
      exact ⟨(f3.2 _ (by simp)).trans ((key2 0x10 (by decide) (by decide)).trans hseed.1), (f3.2 _ (by simp)).trans ((key2 0x18 (by decide) (by decide)).trans hseed.2)⟩
    · rw [if_neg hr] at p2
      refine leavesA ok hr seed p2 (mk _ (Fr.refl _ _ _) (b21 hr)) how ((f2.1 _ (by decide)).trans (a9.trans h11)) ((f2.1 _ (by decide)).trans (a18.trans h12)) hs8 hlo hhi fun x hx => ?_
      have hch : child o.r o.ow x < 512 := Nat.mod_lt _ (by decide)
      exact ⟨(ht hr x hx).1.frame m2 (by omega) (by simp; omega), (ht hr x hx).2.frame m2 (by omega) (by simp; omega)⟩
  -- leaves, climb, return
  obtain ⟨d, hd⟩ : ∃ d, roundL o.r = d + 1 := ⟨roundL o.r - 1, by omega⟩
  have hcost := cost_all o.r h1
  unfold ftsOwnerM
  refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.bind leaves (K' := climbK o.r (roundL o.r) + 57) (B' := climbB o.r (roundL o.r)) fun t3 lv h3 => ?_))).mono (by omega) hcost.2 fun _ _ h => h
  have hcl := climb_run ok d (lv.map Prod.fst) t3 (by omega) h3.pc h3.ctx (by rw [← hd]; exact h3.x22) (by rw [h3.x23]; congr 1; omega)
    (by rw [← hd]; intro j hj; simp only [getD_fst]; exact h3.arr j hj)
  rw [← hd] at hcl
  refine Run.bind hcl (K' := 57) (B' := 0) fun t4 x h4 => ?_
  have hslot : ∀ d < roundL o.r, 0x2020 ≤ o.slot d ∧ o.slot d + 32 ≤ 0x2600 := fun d hd => by have := (ok.slot_le hd).2.2; refine ⟨?_, this⟩; unfold Own.slot slotA; omega
  have hs0 := hslot 0 (by omega)
  have sl : slotA 0 = 0x2000 := rfl
  -- the saved registers are still there
  have key4 : ∀ a, o.F ≤ a → a < o.F + 120 → t4.getMem (BitVec.ofNat 64 a) = t2.getMem (BitVec.ofNat 64 a) := fun a ha ha' => by
    refine (mem_nat h4.fr.2 (by omega) fun r hr => ?_).trans (mem_nat h3.fr.2 (by omega) fun r hr => ?_)
    · simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · right; simp only; omega
      · right; simp only; omega
      · left; simp only; omega
      · right; split <;> simp only <;> omega
      · right; simp only; omega
    · simp only [leafW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · right; simp only; omega
      · right; simp only; omega
      · left; simp only; omega
      · right; simp only; omega
      · right; split <;> simp only <;> omega
  have sv4 : Saved s o.F t4 := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (key4 _ (by omega) (by omega)).trans (sv2 q hq)
  obtain ⟨t5, s5, p5, c2, c3, c4, cs, n60, n61, m6⟩ := end_run h4.pc hF8 (by omega) hF0 (by rw [h4.fr.1 _ (by decide)]; exact h3.ctx.x2) h4.x5 h4.x6 h4.x29 hd8 hd0 hd1
    h4.left h4.right sv4
  have keep : ∀ a nd, a + 24 ≤ 2 ^ 63 → (a + 24 ≤ o.dst ∨ o.dst + 64 ≤ a) → Nd t4 a nd → Nd t5 a nd := fun a nd h1 h2 h => h.frame m6 (by omega) (by simp; omega)
  refine Run.steps s5 le_rfl (Run.ret ⟨p5, fun r hr => ?_, ?_, n60, n61, fun ha h => ?_, fun ha d hd => ?_⟩)
  · have e3 : t5.getReg .x3 = s.getReg .x3 := by rw [c3, h4.fr.1 _ (by decide), h3.fr.1 _ (by decide), f2.1 _ (by decide), a3]
    have e4 : t5.getReg .x4 = s.getReg .x4 := by rw [c4, h4.fr.1 _ (by decide), h3.fr.1 _ (by decide), f2.1 _ (by decide), a4]
    have hsv : ∀ r, r ∈ savedL.map Prod.snd → t5.getReg r = s.getReg r := fun r h => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h; exact cs q hq
    cases r <;> first | exact e3 | exact e4 | exact c2.trans h2.symm | exact hsv _ (by decide) | exact absurd (by decide) hr | rfl
  · refine (memW m2 ?_).trans ((memW h3.fr.2 (subL o)).trans ((memW h4.fr.2 (subC o)).trans (memW m6 ?_)))
    · simp [Sub, ownW]
    · simp only [Sub, List.mem_singleton, forall_eq]; exact ⟨(o.dst, o.dst + 64), by simp [ownW], le_rfl, le_rfl⟩
  · refine keep _ _ (by omega) (by omega) ((h3.guard ha h).frame h4.fr.2 (by omega) fun r hr => ?_)
    simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · right; simp
    · left; simp
    · left; simp only; omega
    · rw [if_pos ha]; left; simp only; omega
    · left; simp only; omega
  · have := hslot d hd
    exact keep _ _ (by omega) (by omega) (h4.eds ha d hd)

/-- **`bgs_build_owner`**, as `FtsOwnerSpec.lean` states it. -/
theorem buildOwner_spec : OwnerSpec 12000 ownB := by
  intro s hpc hgp htp seed gd r ow src dst tops act hr how hro hgd hseed hds hbuf htops hsp hhi ha0 ha1 ha2 ha3 ha4
  have hposl : gd.pos.nat < 2 ^ 40 := by
    have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt; have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
    have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt; have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
    unfold HTPos.nat; omega
  have hr2 : RODATA_LO = 0xfffa70 := rfl
  obtain ⟨hs8, hs0, -⟩ := hsp
  have hU : gd.pos.U ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide)
  have hU0 : 1 ≤ gd.pos.U := Nat.one_le_two_pow
  have hn : nOwners gd.pos.U r ≤ 512 ∧ (r = 0 → nOwners gd.pos.U r ≤ 64) := by unfold nOwners; split_ifs <;> omega
  have hw : r < 15 → ∀ d, (gd.ch.digits r).getD d 0 ≤ cap r d := fun hr d => by
    rw [CodeW.Choice.digits, dif_pos hr]
    have hk : (gd.ch.wd ⟨r, hr⟩).val < (CodeW.words r).length := by rw [CodeW.words_length r hr]; exact (gd.ch.wd ⟨r, hr⟩).isLt
    obtain ⟨_, _, h⟩ := CodeW.words_spec r hr (CodeW.digitsOf r (gd.ch.wd ⟨r, hr⟩).val) (by rw [CodeW.digitsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)
    by_cases hd : d < (CodeW.digitsOf r (gd.ch.wd ⟨r, hr⟩).val).length
    · exact h d hd
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
  have hd1 : 64 * ow + 64 ≤ 0x8000 ∧ 64 * ow % 8 = 0 := by omega
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 144 := ⟨(s.getReg .x2).toNat - 144, by omega⟩
  have h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 144) := by rw [← hF]; simp
  let o : Own := ⟨r, ow, gd.pos.nat, F, dst + 64 * ow, gd.ch.leaf r, act, gd.ch.digits r⟩
  have ok : o.Ok := {
    r := hr, F8 := by change F % 8 = 0; omega, F0 := by change _ ≤ F; omega, F1 := by change F + 144 ≤ _; omega
    d8 := by change (dst + _) % 8 = 0; omega, d0 := by change _ ≤ dst + _; omega, d1 := by change dst + _ + 64 ≤ _; omega
    lf := by change gd.ch.leaf r < 2 ^ roundL r; rw [CodeW.Choice.leaf, dif_pos hr]; exact (gd.ch.lf ⟨r, hr⟩).isLt, ds := hw hr }
  have hrun := owner_run (o := o) (src := src) (tops := tops) (seed := seed) ok hpc hgp htp (lt_of_lt_of_le how hn.1) hposl h2 ha0 ha1 ha2 ha3 ha4
    hgd.pos (by have h := hro (89 + r) (by omega); rw [show RODATA_LO + 8 * (89 + r) = 0xfffd38 + 8 * r by omega] at h; exact h)
    (fun d hd => by have h := hds d hd; rw [bv_ofNat_add] at h; exact h) hseed (by omega) (by omega) (by omega) (by change dst + _ + 64 ≤ _ ∨ _ ≤ dst + _; omega) (by
      intro hr14 x hx
      change r ≠ 14 at hr14; change x < 2 ^ roundL r at hx
      obtain ⟨hl, ht⟩ := htops.resolve_left hr14
      have hc : child r ow x < tops.length := by
        rw [hl, nOwners, if_neg (by omega)]
        have h5 : child r ow x < 512 := Nat.mod_lt _ (by decide)
        split_ifs with h
        · obtain rfl : r = 0 := by omega
          rw [nOwners, if_pos rfl] at how
          have hx : x < 16 := hx
          have h6 : child 0 ow x ≤ ow * 16 + x := Nat.mod_le _ _
          omega
        · exact h5
      exact ⟨nd_iff.mp (ht _ hc).1, nd_iff.mp (ht _ hc).2⟩)
  refine SimRun.conseq hrun (by decide) ?_
  rintro t x c ⟨h, hcy, hbl⟩ _
  refine ⟨⟨h.pc, h.regs, h.mem.mono fun a ha => ?_⟩, nd_iff.mpr h.left, ?_, fun ha => ⟨fun h14 => nd_iff.mpr (h.guard ha h14), fun d hd => nd_iff.mpr (h.eds ha d hd)⟩, hcy, hbl⟩
  · have hE : ownW o = [(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (dst + 64 * ow, dst + 64 * (ow + 1)), stk s 144] ++
        if act then edgeRange r else [] := by
      have e1 : stk s 144 = (F, F + 144) := by rw [stk, hF, Nat.add_sub_cancel]
      have e2 : dst + 64 * (ow + 1) = dst + 64 * ow + 64 := by rw [Nat.mul_succ, Nat.add_assoc]
      have e3 : slotA (1 + ftsEdgeOff r + roundL r) = slotA (1 + ftsEdgeOff r + 0) + 32 * roundL r := by unfold slotA; omega
      rw [e1, e2, edgeRange, e3]; rfl
    rw [hE]; exact ha
  · exact nd_iff.mpr h.right

end ShrincsGolfCandidate.S2769.Machine.FtsOwn
