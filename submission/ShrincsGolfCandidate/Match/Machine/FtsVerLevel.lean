import ShrincsGolfCandidate.Match.Machine.FtsVerClimb

/-! # `bgs_verify`: end of a level, and the climb through one owner tree -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {gd : GoodDigest} {p : ParsedSig}

/-- Put the two chain ends in order (via `vf_lr_ord`). -/
theorem lvlC {e : Env gd p} {r d idx : Nat} {a b : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1998#64)
    (hb : NodeRegs s .x10 .x11 .x12 b) (ha : NodeAt s (e.sp + 112#64) a) (hi : idx < 4096) :
    ∃ t k, k ≤ 20 ∧ Steps verifyImage s k k t ∧ Mid e r d idx t ∧ t.pc = 0x19b8#64 ∧ NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx a b).2 := by
  have a1 := ha.1
  have a2 : s.getMem (e.sp + 120#64) = nodeLo1 a := by have := ha.2.1; rwa [BitVec.add_assoc] at this
  have a3 : s.getMem (e.sp + 128#64) = BitVec.ofNat 64 (nodeHiBit a) := by have := ha.2.2; rwa [BitVec.add_assoc] at this
  have hob : ∀ k, k + 8 ≤ 144 → k % 8 = 0 → accessValid (e.sp + BitVec.ofNat 64 k) 8 = true := fun k => e.slotOk
  have st1 := blk 81 8 c5 rfl (by decide) s hpc (by
    simp only [Result.obligs, c5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.lv.x2, and_true]
    exact ⟨hob 128 (by omega) (by omega), hob 120 (by omega) (by omega), hob 112 (by omega) (by omega)⟩)
  set u := c5.res.toState s with hu
  have ur : RegsPreserved [.x5, .x12, .x13, .x14, .x15, .x16, .x17, .x29] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll um) (by decide)
  have upc : u.pc = VF_PC_vf_lr_ord := rfl
  have u29 : u.getReg .x29 = 0x19b8#64 := rfl
  have u5 : u.getReg .x5 = BitVec.ofNat 64 idx := h.x23
  have ua : NodeRegs u .x12 .x13 .x14 a := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hu, Result.toState_getReg, c5.res, RegFile.get, E.eval, BinOp.eval, h.lv.x2, a1, a2, a3]
  have ub : NodeRegs u .x15 .x16 .x17 b := ⟨hb.1, hb.2.1, hb.2.2⟩
  clear_value u
  obtain ⟨t, n, hn, st2, tpc, o1, o2, tr, tm⟩ := vf_lr_ord_spec u upc idx (by omega) a b u5 ua ub
  exact ⟨t, 8 + n, by omega, st1.trans st2, hMu.step tr (memAll tm) (by decide), by rw [tpc, u29]; rfl, o1, o2⟩

/-- End of a round: the top pair. -/
structure Top (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  pc : s.pc = 0x1a34#64
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  fst : NodeRegs s .x18 .x19 .x20 q.1
  snd : NodeRegs s .x25 .x26 .x27 q.2

/-- End of a climb. In round 0 the pair stays in the argument registers for the hash with the nonce. -/
structure Root (e : Env gd p) (q : Node × Node) (s : MachineState) : Prop where
  md : Mid e 0 0 0 s
  pc : s.pc = 0x19e0#64
  fst : NodeRegs s .x12 .x13 .x14 q.1
  snd : NodeRegs s .x15 .x16 .x17 q.2
def TopQ (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop := if r = 0 then Root e q s else Top e r q s

/-- At `bv_do_merge`: halve the index; either the round ends or the parent is hashed. -/
theorem lvlD {e : Env gd p} {r d idx : Nat} {q : Node × Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x19b8#64)
    (h1 : NodeRegs s .x12 .x13 .x14 q.1) (h2 : NodeRegs s .x15 .x16 .x17 q.2) (hr : r < 15) (hd : d < 4) (hi : idx < 4096) :
    ∃ t k, k ≤ 10 ∧ Steps verifyImage s k k t ∧
      if r ≠ 0 ∧ d = 0 then Top e r q t
      else Mid e r d (idx / 2) t ∧ t.pc = 0x19e0#64 ∧ NodeRegs t .x12 .x13 .x14 q.1 ∧ NodeRegs t .x15 .x16 .x17 q.2 := by
  have st1 := blk 89 2 c7 rfl (by decide) s hpc (by simp [Result.obligs, c7.res, Oblig.all])
  set u := c7.res.toState s with hu
  have ur : RegsPreserved [.x23] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu, Result.toState_getReg, c7.res, RegFile.get, E.eval, BinOp.eval, h.x23, BitVec.reduceToNat, Nat.reduceMod]
    exact shr1 idx (by omega)
  have hMu : Mid e r d (idx / 2) u :=
    ⟨h.lv.step ur (memAll um) (by decide), (ur _ (by decide)).trans h.x25, u23, (ur _ (by decide)).trans h.x26, (ur _ (by decide)).trans h.x27⟩
  have upc : u.pc = if d = 0 then 0x19c0#64 else 0x19e0#64 := by
    simp only [hu, Result.toState_pc, c7.res, E.eval, CmpOp.eval, h.x26]
    clear * - hd; revert d; decide
  have u1 : NodeRegs u .x12 .x13 .x14 q.1 := ⟨(ur _ (by decide)).trans h1.1, (ur _ (by decide)).trans h1.2.1, (ur _ (by decide)).trans h1.2.2⟩
  have u2 : NodeRegs u .x15 .x16 .x17 q.2 := ⟨(ur _ (by decide)).trans h2.1, (ur _ (by decide)).trans h2.2.1, (ur _ (by decide)).trans h2.2.2⟩
  clear_value u
  by_cases hd0 : d = 0
  swap
  · rw [if_neg hd0] at upc
    exact ⟨u, 2, by decide, st1, by rw [if_neg (by tauto)]; exact ⟨hMu, upc, u1, u2⟩⟩
  rw [if_pos hd0] at upc
  have st2 := blk 91 1 c8 rfl (by decide) u upc (by simp [Result.obligs, c8.res, Oblig.all])
  set v := c8.res.toState u with hv
  have vr : RegsPreserved [] u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vpc : v.pc = if r = 0 then 0x19e0#64 else 0x19c4#64 := by
    simp only [hv, Result.toState_pc, c8.res, E.eval, CmpOp.eval, hMu.lv.x9]
    clear * - hr; revert r; decide
  have hMv : Mid e r d (idx / 2) v := hMu.step vr (memAll vm) (by decide)
  have v1 : NodeRegs v .x12 .x13 .x14 q.1 := ⟨(vr _ (by decide)).trans u1.1, (vr _ (by decide)).trans u1.2.1, (vr _ (by decide)).trans u1.2.2⟩
  have v2 : NodeRegs v .x15 .x16 .x17 q.2 := ⟨(vr _ (by decide)).trans u2.1, (vr _ (by decide)).trans u2.2.1, (vr _ (by decide)).trans u2.2.2⟩
  clear_value v
  by_cases hr0 : r = 0
  · rw [if_pos hr0] at vpc
    exact ⟨v, 3, by decide, Steps.of_eq (st1.trans st2) rfl rfl, by rw [if_neg (by tauto)]; exact ⟨hMv, vpc, v1, v2⟩⟩
  rw [if_neg hr0] at vpc
  have st3 := blk 92 7 c9 rfl (by decide) v vpc (by simp [Result.obligs, c9.res, Oblig.all])
  set w := c9.res.toState v with hw
  have wr : RegsPreserved [.x18, .x19, .x20, .x25, .x26, .x27] v w := resRegs rfl v
  refine ⟨w, 10, le_rfl, Steps.of_eq ((st1.trans st2).trans st3) rfl rfl, ?_⟩
  rw [if_pos ⟨hr0, hd0⟩]
  refine ⟨hMv.lv.toFr.step wr (memAll (resMem rfl v)) (by decide), rfl, (wr _ (by decide)).trans hMv.lv.x9, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, c9.res, RegFile.get, E.eval, v1.1, v1.2.1, v1.2.2]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, c9.res, RegFile.get, E.eval, v2.1, v2.2.1, v2.2.2]

/-- Reduction of the hash of a node at level `d` (reusing `x28 = r ||| d`). -/
theorem nodeRed {e : Env gd p} {r d idx : Nat} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1a18#64) (hr : r < 15) (hd : d < 4)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 r ||| BitVec.ofNat 64 d)
    (ans : BitVec 256) (hm : s.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t k c, k ≤ 20 ∧ c ≤ 20 ∧ Steps verifyImage s k c t ∧ Mid e r d idx t ∧ t.pc = 0x1a28#64 ∧
      NodeRegs t .x10 .x11 .x12 (if r = 0 ∧ d = 0 then merkleNodeOf ans else chainNodeOf ans) := by
  have st1 := blk 113 1 c11 rfl (by decide) s hpc (by simp [Result.obligs, c11.res, Oblig.all])
  set u := c11.res.toState s with hu
  have ur : RegsPreserved [] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll um) (by decide)
  have upc : u.pc = if r = 0 ∧ d = 0 then 0x1a1c#64 else 0x1a24#64 := by
    simp only [hu, Result.toState_pc, c11.res, E.eval, BinOp.eval, CmpOp.eval, h28]
    exact (by decide : ∀ r < 15, ∀ d < 4, (if (BitVec.ofNat 64 r ||| BitVec.ofNat 64 d != 0#64) = true then 0x1a24#64 else 0x1a1c#64) =
      if r = 0 ∧ d = 0 then 0x1a1c#64 else 0x1a24#64) r hr d hd
  simp only [← um] at hm
  clear_value u
  split_ifs at upc ⊢ with h0
  · have st2 := blk 114 1 c12 rfl (by decide) u upc (by simp [Result.obligs, c12.res, Oblig.all])
    set v := c12.res.toState u with hv
    have vr : RegsPreserved [.x1] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have v1 : v.getReg .x1 = 0x1a20#64 := by simp only [hv, Result.toState_getReg, c12.res, RegFile.get, E.eval]
    have vpc : v.pc = VF_PC_hout_nodem := rfl
    have hMv : Mid e r d idx v := hMu.step vr (memAll vm) (by decide)
    simp only [← vm] at hm
    clear_value v
    obtain ⟨t, st3, tpc, t1, t2, t3, tr, tm⟩ := houtNodeM_spec codeAt_VF_hout_nodem v vpc ((hMv.lv.gp .x3 (by decide)).trans e.hgp) ans hm.1 hm.2.1 hm.2.2
    have hMt : Mid e r d idx t := hMv.step tr (memAll tm) (by decide)
    have st4 := blk 115 1 c13 rfl (by decide) t (by rw [tpc, v1]; rfl) (by simp [Result.obligs, c13.res, Oblig.all])
    have wr : RegsPreserved [] t (c13.res.toState t) := resRegs rfl t
    exact ⟨_, _, _, by decide, by decide, ((st1.trans st2).trans st3).trans st4, hMt.step wr (memAll (resMem rfl t)) (by decide), rfl,
      (wr _ (by decide)).trans t1, (wr _ (by decide)).trans t2, (wr _ (by decide)).trans t3⟩
  · have st2 := blk 116 1 c14 rfl (by decide) u upc (by simp [Result.obligs, c14.res, Oblig.all])
    set v := c14.res.toState u with hv
    have vr : RegsPreserved [.x1] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have v1 : v.getReg .x1 = 0x1a28#64 := by simp only [hv, Result.toState_getReg, c14.res, RegFile.get, E.eval]
    have vpc : v.pc = VF_PC_hout_node_c1 := rfl
    have hMv : Mid e r d idx v := hMu.step vr (memAll vm) (by decide)
    simp only [← vm] at hm
    clear_value v
    obtain ⟨t, st3, tpc, t1, t2, t3, tr, tm⟩ := houtNodeChain_spec codeAt_VF_hout_node_c1 codeAt_VF_hout_nodem v vpc ((hMv.lv.gp .x3 (by decide)).trans e.hgp) ans hm.1 hm.2.1 hm.2.2
    exact ⟨t, _, _, by decide, by decide, (st1.trans st2).trans st3, hMv.step tr (memAll tm) (by decide), by rw [tpc, v1]; rfl, t1, t2, t3⟩

/-- The header of a node, and the test for the nonce (sets `x28 = r ||| d`). -/
theorem nodeH {e : Env gd p} {r d idx : Nat} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x19e0#64) (hr : r < 15) (hd : d < 4) (hi : idx < 4096) :
    ∃ t, Steps verifyImage s 9 9 t ∧ RegsPreserved [.x5, .x10, .x11, .x28] s t ∧ Mid e r d idx t ∧ t.pc = (if r = 0 ∧ d = 0 then 0x1a04#64 else 0x1a14#64) ∧
      t.getReg .x10 = packHdr0 0 KIND_BGS_NODE r idx d 0 0 ∧ t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)) ∧
      t.getReg .x28 = BitVec.ofNat 64 r ||| BitVec.ofNat 64 d := by
  have st1 := blk 99 9 c10 rfl (by decide) s hpc (by simp [Result.obligs, c10.res, Oblig.all])
  have ur : RegsPreserved [.x5, .x10, .x11, .x28] s (c10.res.toState s) := resRegs rfl s
  refine ⟨_, st1, ur, h.step ur (memAll (resMem rfl s)) (by decide), ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, c10.res, E.eval, BinOp.eval, CmpOp.eval, h.lv.x9, h.x26]
    exact (by decide : ∀ r < 15, ∀ d < 4, (if (BitVec.ofNat 64 r ||| BitVec.ofNat 64 d != 0#64) = true then 0x1a14#64 else 0x1a04#64) =
      if r = 0 ∧ d = 0 then 0x1a04#64 else 0x1a14#64) r hr d hd
  · simp only [Result.toState_getReg, c10.res, RegFile.get, E.eval, BinOp.eval, h.lv.x9, h.x23, h.x26, BitVec.reduceToNat, Nat.reduceMod]
    exact hdrNode r idx d (by omega) hi (by omega)
  · exact (show (c10.res.toState s).getReg .x11 = s.getReg .x24 by simp only [Result.toState_getReg, c10.res, RegFile.get, E.eval]).trans h.lv.x24
  · simp only [Result.toState_getReg, c10.res, RegFile.get, E.eval, BinOp.eval, h.lv.x9, h.x26]

/-- The hash of a node, from the call to the end of the level. -/
theorem nodeT {e : Env gd p} {r d idx n : Nat} {l r' : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x1a14#64)
    (h10 : s.getReg .x10 = packHdr0 0 KIND_BGS_NODE r idx d n 0) (h11 : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 r ||| BitVec.ofNat 64 d)
    (h1 : NodeRegs s .x12 .x13 .x14 l) (h2 : NodeRegs s .x15 .x16 .x17 r') (hr : r < 15) (hd : d < roundL r) :
    Sim s (do let ans ← hQuery (wireCircuit 1 le_rfl KIND_BGS_NODE r (bgsWord1 gd.pos.nat 0 (gd.owner r)) idx d n [l, r'])
              pure (if r = 0 ∧ d = 0 then merkleNodeOf ans else chainNodeOf ans)) (1 + (20 + (20 + (7 + 0)))) (1 + 0) (fun t nd =>
      Lv e r t ∧ t.getReg .x23 = BitVec.ofNat 64 idx ∧ t.getReg .x25 = BitVec.ofNat 64 (roundL r - d) ∧ NodeRegs t .x18 .x19 .x20 nd ∧
        t.pc = if d = 0 then 0x1a34#64 else 0x1920#64) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have st1 := blk 112 1 c10j rfl (by decide) s hpc (by simp [Result.obligs, c10j.res, Oblig.all])
  set u := c10j.res.toState s with hu
  have ur : RegsPreserved [.x1] s u := resRegs rfl s
  have hMu : Mid e r d idx u := h.step ur (memAll (resMem rfl s)) (by decide)
  have upc : u.pc = VF_PC_hash_merge_m := rfl
  have u1 : u.getReg .x1 = 0x1a18#64 := by simp only [hu, Result.toState_getReg, c10j.res, RegFile.get, E.eval]
  have u10 := (ur .x10 (by decide)).trans h10
  have u11 := (ur .x11 (by decide)).trans h11
  have u28 := (ur .x28 (by decide)).trans h28
  have ul : NodeRegs u .x12 .x13 .x14 l := ⟨(ur _ (by decide)).trans h1.1, (ur _ (by decide)).trans h1.2.1, (ur _ (by decide)).trans h1.2.2⟩
  have u2 : NodeRegs u .x15 .x16 .x17 r' := ⟨(ur _ (by decide)).trans h2.1, (ur _ (by decide)).trans h2.2.1, (ur _ (by decide)).trans h2.2.2⟩
  clear_value u
  refine Sim.steps st1 1 (by decide) (by decide) (Sim.bind (mergeCall u upc ((hMu.lv.gp .x3 (by decide)).trans e.hgp) KIND_BGS_NODE r _ idx d n l r' u10 u11 ul u2) ?_)
  rintro v ans ⟨vpc, vm, vr, vme⟩
  rw [u1] at vpc
  obtain ⟨w, k, c, hk, hc, st2, hMw, wpc, wn⟩ := nodeRed (hMu.step vr vme (by decide)) (vpc.trans rfl) hr (by omega) ((vr .x28 (by decide)).trans u28) ans vm
  refine Sim.steps st2 20 hk hc ?_
  have st3a := blk 117 1 c15a rfl (by decide) w wpc (by simp [Result.obligs, c15a.res, Oblig.all])
  set w1 := c15a.res.toState w with hw1
  have rw1 : RegsPreserved [.x29] w w1 := resRegs rfl w
  have mw1 : ∀ a, w1.getMem a = w.getMem a := resMem rfl w
  have w1_29 : w1.getReg .x29 = 0x1a2c#64 := rfl
  have w1_pc : w1.pc = VF_PC_vf_mv18 := rfl
  have w1n : NodeRegs w1 .x10 .x11 .x12 _ := ⟨(rw1 _ (by decide)).trans wn.1, (rw1 _ (by decide)).trans wn.2.1, (rw1 _ (by decide)).trans wn.2.2⟩
  have hMw1 : Mid e r d idx w1 := hMw.step rw1 (memAll mw1) (by decide)
  clear_value w1
  obtain ⟨w2, st3b, w2pc, w2n, rw2, mw2⟩ := vf_mv18_spec w1 w1_pc _ w1n
  have hMw2 : Mid e r d idx w2 := hMw1.step rw2 (memAll mw2) (by decide)
  have st3c := blk 118 2 c15b rfl (by decide) w2 (by rw [w2pc, w1_29]; rfl) (by simp [Result.obligs, c15b.res, Oblig.all])
  refine Sim.steps ((st3a.trans st3b).trans st3c) 7 (by decide) (by decide) (Sim.pure ?_)
  have tr : RegsPreserved [.x25] w2 (c15b.res.toState w2) := resRegs rfl w2
  have h25 : BitVec.ofNat 64 (roundL r - 1 - d) + 1#64 = BitVec.ofNat 64 (roundL r - d) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1; omega
  refine ⟨hMw2.lv.step tr (memAll (resMem rfl w2)) (by decide), (tr _ (by decide)).trans hMw2.x23, ?_,
    ⟨(tr _ (by decide)).trans w2n.1, (tr _ (by decide)).trans w2n.2.1, (tr _ (by decide)).trans w2n.2.2⟩, ?_⟩
  · simp only [Result.toState_getReg, c15b.res, RegFile.get, E.eval, BinOp.eval, hMw2.x25]; exact h25
  · simp only [Result.toState_pc, c15b.res, E.eval, BinOp.eval, CmpOp.eval, hMw2.x25, hMw2.lv.x21, h25, bv_ult_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hd0 : d = 0
    · rw [if_pos hd0, decide_eq_false (by omega)]; rfl
    · rw [if_neg hd0, decide_eq_true (by omega)]; rfl

/-- Parent node below the root, and the end of the level. -/
theorem lvlN {e : Env gd p} {r d idx : Nat} {l r' : Node} {s : MachineState} (h : Mid e r d idx s) (hpc : s.pc = 0x19e0#64)
    (h1 : NodeRegs s .x12 .x13 .x14 l) (h2 : NodeRegs s .x15 .x16 .x17 r') (hr : r < 15) (hd : d < roundL r) (hi : idx < 4096) (hd0 : d ≠ 0) :
    Sim s (ftsNodeM gd.pos.nat r (gd.owner r) d idx l r') (10 + (1 + (20 + (20 + (7 + 0))))) (1 + 0) (fun t nd =>
      Lv e r t ∧ t.getReg .x23 = BitVec.ofNat 64 idx ∧ t.getReg .x25 = BitVec.ofNat 64 (roundL r - d) ∧ NodeRegs t .x18 .x19 .x20 nd ∧ t.pc = 0x1920#64) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  obtain ⟨t, st, tr, hM, tpc, t10, t11, t28⟩ := nodeH h hpc hr (by omega) hi
  rw [if_neg (by tauto)] at tpc
  have g := nodeT hM tpc t10 t11 t28 ⟨(tr _ (by decide)).trans h1.1, (tr _ (by decide)).trans h1.2.1, (tr _ (by decide)).trans h1.2.2⟩
    ⟨(tr _ (by decide)).trans h2.1, (tr _ (by decide)).trans h2.2.1, (tr _ (by decide)).trans h2.2.2⟩ hr hd
  simp only [if_neg hd0, if_neg (show ¬ (r = 0 ∧ d = 0) by tauto)] at g
  exact Sim.steps st 10 (by decide) (by decide) g

/-- The owner root of round 0: its hash takes the nonce. -/
theorem rootN {e : Env gd p} {q : Node × Node} {s : MachineState} (h : Root e q s) :
    Sim s (do let ans ← hQuery (wireRootN gd.pos.nat (gd.owner 0) (p.non 4) q.1 q.2); pure (merkleNodeOf ans)) (10 + (4 + (1 + (20 + (20 + (7 + 0)))))) (1 + 0)
      (fun t nd => Lv e 0 t ∧ NodeRegs t .x18 .x19 .x20 nd ∧ t.pc = 0x1a34#64) := by
  obtain ⟨t, st, tr, hM, tpc, t10, t11, t28⟩ := nodeH h.md h.pc (by decide) (by decide) (by decide)
  rw [if_pos ⟨rfl, rfl⟩] at tpc
  have hn : t.getMem 0x1a40#64 = BitVec.ofNat 64 (p.non 4) := (hM.lv.toFr.get 0x1a40 (by omega)).trans (e.sig.nonce 4 (by decide))
  have st2 := blk 108 4 c10n rfl (by decide) t tpc (by simp [Result.obligs, c10n.res, Oblig.all])
  have ur : RegsPreserved [.x5, .x10] t (c10n.res.toState t) := resRegs rfl t
  have u10 : (c10n.res.toState t).getReg .x10 = packHdr0 0 KIND_BGS_NODE 0 0 0 (p.non 4) 0 := by
    simp only [Result.toState_getReg, c10n.res, RegFile.get, E.eval, BinOp.eval, t10, hn, BitVec.reduceToNat, Nat.reduceMod]
    exact hdr_nonce _ _ _ _ _ e.non
  have r2 := tr.trans ur (c := [.x5, .x10, .x11, .x28]) (by decide) (by decide)
  have g := nodeT (hM.step ur (memAll (resMem rfl t)) (by decide)) rfl u10 ((ur _ (by decide)).trans t11) ((ur _ (by decide)).trans t28)
    ⟨(r2 _ (by decide)).trans h.fst.1, (r2 _ (by decide)).trans h.fst.2.1, (r2 _ (by decide)).trans h.fst.2.2⟩
    ⟨(r2 _ (by decide)).trans h.snd.1, (r2 _ (by decide)).trans h.snd.2.1, (r2 _ (by decide)).trans h.snd.2.2⟩ (by decide) (by decide)
  exact Sim.steps st 10 (by decide) (by decide) (Sim.steps st2 4 (by decide) (by decide) (g.mono le_rfl le_rfl fun _ _ h => ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩))

/-- Chain steps of the levels below `n`. -/
def wk (r : Nat) (ds : List Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => wk r ds d + (S2795.cap r d + ds.getD d 0)

/-- One level, then the rest of the climb. -/
theorem level {e : Env gd p} {r d idx K B : Nat} {cur : Node} {s : MachineState} (h : Hd e r d idx cur s) (hr : r < 15) (hd : d < roundL r)
    (hi : idx < 2 ^ (d + 1))
    (hrec : ∀ nd t, d ≠ 0 → Lv e r t → t.getReg .x23 = BitVec.ofNat 64 (idx / 2) → t.getReg .x25 = BitVec.ofNat 64 (roundL r - d) →
      NodeRegs t .x18 .x19 .x20 nd → t.pc = 0x1920#64 →
      Sim t (ftsVerifyClimbM gd.pos.nat r (gd.owner r) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) d (idx / 2) nd) K B (fun t q => TopQ e r q t)) :
    Sim s (ftsVerifyClimbM gd.pos.nat r (gd.owner r) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (d + 1) idx cur)
      (195 + 23 * (S2795.cap r d + (gd.ch.digits r).getD d 0) + K) ((if d = 0 then 0 else 1) + (S2795.cap r d + (gd.ch.digits r).getD d 0) + B) (fun t q => TopQ e r q t) := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  have hi' : idx < 4096 := lt_of_lt_of_le hi ((Nat.pow_le_pow_right (by decide) (show d + 1 ≤ 4 by omega)).trans (by decide))
  rw [ftsVerifyClimbM]
  refine (Sim.bind (lvlA h hr hd hi') (K' := (3 + (18 + (35 + 23 * (gd.ch.digits r).getD d 0))) + (20 + (10 + (58 + K))))
    (B' := (gd.ch.digits r).getD d 0 + ((if d = 0 then 0 else 1) + B)) ?_).mono (by omega) (by omega) (fun _ _ h => h)
  rintro t1 a ⟨hM1, hpc1, hn1⟩
  refine Sim.bind (lvlB hM1 hpc1 hn1 hr hd hi') ?_
  rintro t2 b ⟨hM2, hpc2, hn2, hs2⟩
  obtain ⟨t3, k3, hk3, st3, hM3, hpc3, hl3, hr3⟩ := lvlC hM2 hpc2 hn2 hs2 hi'
  refine Sim.steps st3 20 hk3 hk3 ?_
  obtain ⟨t4, k4, hk4, st4, h4⟩ := lvlD hM3 hpc3 hl3 hr3 hr (by omega) hi'
  refine Sim.steps st4 10 hk4 hk4 ?_
  by_cases hd0 : d = 0
  · subst hd0
    simp only [if_true]
    refine (Sim.pure (?_ : TopQ e r _ t4)).mono (Nat.zero_le _) (Nat.zero_le _) (fun _ _ h => h)
    unfold TopQ
    by_cases hr0 : r = 0
    · subst hr0
      rw [if_neg (by tauto), show idx / 2 = 0 by omega] at h4
      exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2⟩
    · rw [if_pos ⟨hr0, rfl⟩] at h4
      rwa [if_neg hr0]
  · rw [if_neg (by tauto)] at h4
    simp only [if_neg hd0]
    obtain ⟨hM4, hpc4, hl4, hr4⟩ := h4
    refine Sim.bind (lvlN hM4 hpc4 hl4 hr4 hr hd (by omega) hd0) ?_
    rintro t5 nd ⟨h1, h2, h3, h5, h6⟩
    exact hrec nd t5 hd0 h1 h2 h3 h5 h6

/-- The climb from level `d` to the top of the owner tree. -/
theorem climb {e : Env gd p} {r : Nat} (hr : r < 15) : ∀ (d idx : Nat) (cur : Node) (s : MachineState), d < roundL r → idx < 2 ^ (d + 1) → Hd e r d idx cur s →
    Sim s (ftsVerifyClimbM gd.pos.nat r (gd.owner r) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (d + 1) idx cur)
      (195 * (d + 1) + 23 * wk r (gd.ch.digits r) (d + 1)) (d + wk r (gd.ch.digits r) (d + 1)) (fun t q => TopQ e r q t)
  | 0, idx, cur, s, hd, hi, h =>
    (level (K := 0) (B := 0) h hr hd hi fun nd t hc => absurd rfl hc).mono (by simp only [wk]; omega) (by simp only [wk]; simp) (fun _ _ h => h)
  | d + 1, idx, cur, s, hd, hi, h => by
    refine (level h hr hd hi fun nd t hc h1 h2 h3 h4 h5 => climb hr d (idx / 2) nd t (by omega) (by rw [pow_succ] at hi; omega)
      ⟨h1, h5, h3.trans (by congr 1; omega), h2, h4⟩).mono ?_ ?_ (fun _ _ h => h)
    · simp only [wk]; omega
    · simp only [wk, if_neg (Nat.succ_ne_zero d)]; omega

end ShrincsGolfCandidate.S2769.Machine.FtsVerP
