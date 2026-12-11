import ShrincsGolfCandidate.Match.Machine.FtsVerLevel

/-! # `bgs_verify`: the 15 rounds -/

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

shrincs_block d1 := symRun {} (cut 3 5) 0x1860#64 40
shrincs_block d2 := symRun {} (cut 8 7) 0x1874#64 40
shrincs_block d3 := symRun {} (cut 15 4) 0x1890#64 40
shrincs_block d4 := symRun {} (cut 19 15) 0x18a0#64 40
shrincs_block d5a := symRun {} (cut 34 1) 0x18dc#64 40
shrincs_block d5b := symRun {} (cut 35 1) 0x18e0#64 40
shrincs_block d6 := symRun {} (cut 36 12) 0x18e4#64 40
shrincs_block d7 := symRun {} (cut 48 1) 0x1914#64 40
shrincs_block d8 := symRun {} (cut 49 1) 0x1918#64 40
shrincs_block d9 := symRun {} (cut 50 1) 0x191c#64 40
shrincs_block d10 := symRun {} (cut 120 2) 0x1a34#64 40

/-- Head of `bv_round_loop`: round `r`, top pair `t` of round `r + 1`. -/
structure Rh (e : Env gd p) (r : Nat) (t : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  pc : s.pc = 0x1860#64
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  fst : r ≠ 14 → NodeRegs s .x18 .x19 .x20 t.1
  snd : r ≠ 14 → NodeRegs s .x25 .x26 .x27 t.2

/-- After `unrank_cw`. -/
structure Ru (e : Env gd p) (r : Nat) (t : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  x21 : r ≠ 14 → s.getReg .x21 = BitVec.ofNat 64 (roundL r)
  x23 : s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r)
  rnd : s.getMem (e.sp + 104#64) = BitVec.ofNat 64 (RO_RND + 8 * r)
  digs : FDigs s r (gd.ch.digits r)
  fst : r ≠ 14 → NodeRegs s .x18 .x19 .x20 t.1
  snd : r ≠ 14 → NodeRegs s .x25 .x26 .x27 t.2

theorem nodeKeep {s t : MachineState} {c : List Reg} (hr : RegsPreserved c s t) {a b d : Reg} {nd : Node} (h : NodeRegs s a b d nd)
    (hc : ∀ r ∈ [a, b, d], r ∉ c) : NodeRegs t a b d nd :=
  ⟨(hr _ (hc _ (by simp))).trans h.1, (hr _ (hc _ (by simp))).trans h.2.1, (hr _ (hc _ (by simp))).trans h.2.2⟩

theorem roundA {e : Env gd p} {r : Nat} {q : Node × Node} {s : MachineState} (h : Rh e r q s) (hr : r < 15) :
    ∃ t k c, k ≤ 316 ∧ c ≤ 316 ∧ Steps verifyImage s k c t ∧ Ru e r q t ∧ t.pc = 0x1890#64 ∧ t.getReg .x22 = BitVec.ofNat 64 (gd.owner r) := by
  have hlo := e.lo
  have ear : ∀ k, (BitVec.ofNat 64 r) <<< 3 + BitVec.ofNat 64 k = BitVec.ofNat 64 (k + 8 * r) := fun k => by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
  -- address of the table row
  have st1 := blk 3 5 d1 rfl (by decide) s h.pc (by
    simp only [Result.obligs, d1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.fr.x2, and_true]; exact e.slotOk (k := 104) (by omega) (by omega))
  set u := d1.res.toState s with hu
  have ur : RegsPreserved [.x5, .x6, .x10] s u := resRegs rfl s
  have s4 : s.getReg .x4 = 0x1000000#64 := (h.fr.gp .x4 (by decide)).trans e.htp
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (RO_RND + 8 * r) := by
    simp only [hu, Result.toState_getReg, d1.res, RegFile.get, E.eval, BinOp.eval, h.x9, s4, BitVec.reduceToNat, Nat.reduceMod]
    rw [BitVec.add_comm]; exact ear RO_RND
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (8 * r) := by
    simp only [hu, Result.toState_getReg, d1.res, RegFile.get, E.eval, BinOp.eval, h.x9, BitVec.reduceToNat, Nat.reduceMod]
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega)]; congr 1; omega
  have u10 : u.getReg .x10 = BitVec.ofNat 64 r := by simp only [hu, Result.toState_getReg, d1.res, RegFile.get, E.eval, h.x9]
  have s104 : (e.sp + 104#64).toNat = e.sp.toNat + 104 := e.slot (k := 104) (by omega)
  have uo : ∀ b : Word, (b.toNat < e.sp.toNat + 104 ∨ e.sp.toNat + 112 ≤ b.toNat) → u.getMem b = s.getMem b := fun b hb => by
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [d1.res, List.mem_singleton] at hkv
    subst hkv
    simp only [Addr.eval, E.eval, h.fr.x2]
    intro hh
    have hh := congrArg BitVec.toNat hh
    omega
  have urnd : u.getMem (e.sp + 104#64) = BitVec.ofNat 64 (RO_RND + 8 * r) := by
    rw [← u5]
    simp only [hu, Result.toState_getMem, Result.toState_getReg, d1.res, memEval, Addr.eval, E.eval, RegFile.get, h.fr.x2, if_true]
  have hFu : Fr e u := by
    refine ⟨(ur _ (by decide)).trans h.fr.x2, (ur _ (by decide)).trans h.fr.x8, ?_, ?_, h.fr.gp.trans ur (fun _ h => h) (by decide)⟩
    · intro b hb
      have := hb (e.sp.toNat, e.sp.toNat + 144) (by simp [Env.rg])
      rw [uo b (by simp only at this; omega)]; exact h.fr.mem b hb
    · rw [uo _ (by omega)]; exact h.fr.ra
  have upc : u.pc = 0x1874#64 := rfl
  clear_value u
  -- leaf, owner, word number
  have g : ∀ a, 0x1400 ≤ a → a < 0x1578 → u.getMem (BitVec.ofNat 64 a) = e.s0.getMem (BitVec.ofNat 64 a) := fun a h1 h2 => hFu.get a (by omega)
  have w1 := hFu.rndW hr
  have u3 : u.getReg .x3 = 0x1000#64 := (hFu.gp .x3 (by decide)).trans e.hgp
  have e5120 : 0x1000#64 + BitVec.ofNat 64 (8 * r) + 1024#64 = BitVec.ofNat 64 (8 * r + 5120) := by
    rw [show (0x1000#64 : Word) = BitVec.ofNat 64 4096 from rfl, bv_ofNat_add, show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl, bv_ofNat_add]; congr 1; omega
  have e5248 : 0x1000#64 + BitVec.ofNat 64 (8 * r) + 1152#64 = BitVec.ofNat 64 (8 * r + 5248) := by
    rw [show (0x1000#64 : Word) = BitVec.ofNat 64 4096 from rfl, bv_ofNat_add, show (1152#64 : Word) = BitVec.ofNat 64 1152 from rfl, bv_ofNat_add]; congr 1; omega
  have e5376 : 0x1000#64 + BitVec.ofNat 64 (8 * r) + 1280#64 = BitVec.ofNat 64 (8 * r + 5376) := by
    rw [show (0x1000#64 : Word) = BitVec.ofNat 64 4096 from rfl, bv_ofNat_add, show (1280#64 : Word) = BitVec.ofNat 64 1280 from rfl, bv_ofNat_add]; congr 1; omega
  have l1 : u.getMem (BitVec.ofNat 64 (8 * r + 5120)) = BitVec.ofNat 64 (gd.ch.leaf r) := by
    rw [← e.dg.leaves r hr, g _ (by omega) (by omega), bv_ofNat_add]; congr 2; omega
  have l2 : u.getMem (BitVec.ofNat 64 (8 * r + 5248)) = BitVec.ofNat 64 (gd.owner r) := by
    rw [← e.dg.owners r hr, g _ (by omega) (by omega), bv_ofNat_add]; congr 2; omega
  have l3 : u.getMem (BitVec.ofNat 64 (8 * r + 5376)) = BitVec.ofNat 64 (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, hr⟩).val) := by
    rw [← e.dg.words ⟨r, hr⟩, g _ (by omega) (by omega), bv_ofNat_add]
    congr 2; simp only; omega
  have hob2 : d2.res.obligs u := by
    simp only [Result.obligs, d2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u3, u5, u6, e5376, e5248, e5120, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND; omega
    · rw [bv_ofNat_add]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND MEMORY_BYTES; omega) (Nat.mod_one _)
  have st2 := blk 8 7 d2 rfl (by decide) u upc hob2
  set v := d2.res.toState u with hv
  have vr : RegsPreserved [.x1, .x5, .x11, .x12, .x21, .x22, .x23] u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vpc : v.pc = VF_PC_unrank_cw := rfl
  have v1 : v.getReg .x1 = 0x1890#64 := by simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval]
  have v11 : v.getReg .x11 = BitVec.ofNat 64 (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, hr⟩).val) := by
    simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval, BinOp.eval, u3, u6, e5376, l3]
  have v12 : v.getReg .x12 = ADDR_BGS_DIGS := by simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval, BinOp.eval, u3]; rfl
  have v22 : v.getReg .x22 = BitVec.ofNat 64 (gd.owner r) := by simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval, BinOp.eval, u3, u6, e5248, l2]
  have v23 : v.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r) := by simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval, BinOp.eval, u3, u6, e5120, l1]
  have v21 : r ≠ 14 → v.getReg .x21 = BitVec.ofNat 64 (roundL r) := fun hr14 => by
    simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, BitVec.add_zero, u5, w1]
    exact rnd_lvl r (by omega)
  have hFv : Fr e v := hFu.step vr (memAll vm) (by decide)
  have vrnd := (vm _).trans urnd
  have v10 := (vr .x10 (by decide)).trans u10
  have v9 := ((vr .x9 (by decide)).trans (ur .x9 (by decide))).trans h.x9
  have vf : r ≠ 14 → NodeRegs v .x18 .x19 .x20 q.1 := fun h14 => nodeKeep vr (nodeKeep ur (h.fst h14) (by decide)) (by decide)
  have vs : r ≠ 14 → NodeRegs v .x25 .x26 .x27 q.2 := fun h14 => nodeKeep vr (nodeKeep ur (h.snd h14) (by decide)) (by decide)
  clear_value v
  -- digits
  have hro : RodataAt v := fun i hi => (hFv.get _ (by unfold RODATA_LO RO_R0; omega)).trans (e.ro i hi)
  obtain ⟨t, n, cyc, hn, hc, st3, ⟨tpc, tr, tm⟩, td⟩ :=
    unrankCw_spec codeAt_VF_unrank_cw v vpc ((hFv.gp .x4 (by decide)).trans e.htp) r _ hr (CodeW.Dig.digits_plain hr (gd.ch.wd ⟨r, hr⟩).isLt).1 hro v10 v11 v12
  have hds : gd.ch.digits r = S2795.digitsOf r (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, hr⟩).val) := by
    rw [Choice.digits, dif_pos hr]; exact (CodeW.Dig.digits_plain hr (gd.ch.wd ⟨r, hr⟩).isLt).2
  refine ⟨t, _, _, ?_, ?_, (st1.trans st2).trans st3, ⟨hFv.step tr (digs_callRg tm) (by decide), (tr _ (by decide)).trans v9,
    fun h14 => (tr _ (by decide)).trans (v21 h14), (tr _ (by decide)).trans v23,
    ((digs_callRg tm) _ (callRg_slot e (k := 104) (by omega))).trans vrnd, hds ▸ td, fun h14 => nodeKeep tr (vf h14) (by decide),
    fun h14 => nodeKeep tr (vs h14) (by decide)⟩, by rw [tpc, v1]; rfl, (tr _ (by decide)).trans v22⟩
  · simp only [d1.res, d2.res]; omega
  · simp only [d1.res, d2.res]; omega

/-- What `ftsVerifyRoundsM` does at the bottom of round `r`. -/
def botM (gd : GoodDigest) (p : ParsedSig) (r : Nat) (t : Node × Node) : OracleComp HashSpec Node :=
  if r = 14 then ftsChainM gd.pos.nat 14 (gd.owner 14) 2 (gd.ch.leaf r) (CodeW.cap 14 2 - (gd.ch.digits r).getD 2 0) ((gd.ch.digits r).getD 2 0) p.guard
  else do
    let ans ← hQuery (wireBgsMerge gd.pos.nat r (gd.owner r) (gd.ch.leaf r) t.1 t.2)
    pure (chainNodeOf ans)

theorem rounds_succ (r : Nat) (t : Node × Node) : ftsVerifyRoundsM gd p (r + 1) t = (botM gd p r t >>= fun nd =>
    ftsVerifyClimbM gd.pos.nat r (gd.owner r) (gd.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (roundL r) (gd.ch.leaf r) nd >>=
      ftsVerifyRoundsM gd p r) := by
  rw [ftsVerifyRoundsM, botM]
  by_cases h : r = 14
  · simp only [if_pos h]
  · simp only [if_neg h, bind_assoc, pure_bind]

/-- Hash calls at the bottom of round `r`. -/
def botN (r : Nat) (ds : List Nat) : Nat := if r = 14 then ds.getD 2 0 else 1

/-- After the last register moves: to the head of the climb. -/
theorem roundC {e : Env gd p} {r : Nat} {nd : Node} {s : MachineState} (h : Lv e r s) (hpc : s.pc = 0x191c#64)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r)) (hn : NodeRegs s .x18 .x19 .x20 nd) :
    ∃ t, Steps verifyImage s 1 1 t ∧ Hd e r (roundL r - 1) (gd.ch.leaf r) nd t := by
  have st := blk 50 1 d9 rfl (by decide) s hpc (by simp [Result.obligs, d9.res, Oblig.all])
  have tr : RegsPreserved [.x25] s (d9.res.toState s) := resRegs rfl s
  refine ⟨_, st, h.step tr (memAll (resMem rfl s)) (by decide), rfl, ?_, (tr _ (by decide)).trans h23, nodeKeep tr hn (by decide)⟩
  rw [Nat.sub_self]
  simp only [Result.toState_getReg, d9.res, RegFile.get, E.eval]

theorem roundB {e : Env gd p} {r : Nat} {q : Node × Node} {s : MachineState} (h : Ru e r q s) (hr : r < 15) (hpc : s.pc = 0x1890#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)) :
    Sim s (botM gd p r q) (64 + 23 * botN r (gd.ch.digits r)) (botN r (gd.ch.digits r)) (fun t nd => Hd e r (roundL r - 1) (gd.ch.leaf r) nd t) := by
  have hlf : gd.ch.leaf r < 4096 := lt_of_lt_of_le (leaf_lt gd hr) ((Nat.pow_le_pow_right (by decide) (roundL_le r).2).trans (by decide))
  have st1 := blk 15 4 d3 rfl (by decide) s hpc (by simp [Result.obligs, d3.res, Oblig.all])
  set u := d3.res.toState s with hu
  have ur : RegsPreserved [.x5, .x7, .x24] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have u24 : u.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)) := by
    simp only [hu, Result.toState_getReg, d3.res, RegFile.get, E.eval, BinOp.eval, h.fr.x8, h22, BitVec.reduceToNat, Nat.reduceMod]
    exact word1 _ _ (lt_trans (posNat_lt gd.pos) (by decide)) (lt_trans (owner_lt gd r) (by decide))
  have upc : u.pc = if r = 14 then 0x18a0#64 else 0x18e4#64 := by
    simp only [hu, Result.toState_pc, d3.res, E.eval, CmpOp.eval, h.x9]
    clear * - hr; revert r; decide
  have hFu : Fr e u := h.fr.step ur (memAll um) (by decide)
  have u9 := (ur .x9 (by decide)).trans h.x9
  have u23 := (ur .x23 (by decide)).trans h.x23
  have u21 := fun h14 => (ur .x21 (by decide)).trans (h.x21 h14)
  have uf := fun h14 => nodeKeep ur (h.fst h14) (by decide)
  have us := fun h14 => nodeKeep ur (h.snd h14) (by decide)
  have urnd := (um _).trans h.rnd
  have ud : FDigs u r (gd.ch.digits r) := fun d hd => (um _).trans (h.digs d hd)
  clear_value u
  by_cases h14 : r = 14
  · subst h14
    rw [if_pos rfl] at upc
    simp only [botM, botN, if_true]
    have hdg := digit_le gd (r := 14) (d := 2) (by decide) (by decide)
    have hc2 : CodeW.cap 14 2 = 19 := rfl
    have hc2s : S2795.cap 14 2 = 19 := rfl
    have hm2 := ud 2 (by decide)
    set dg := (gd.ch.digits 14).getD 2 0 with hdgd
    have hg := e.sig.chains 0 (by decide)
    have g0 : u.getMem 8192#64 = nodeLo0 p.guard := (hFu.get 8192 (by omega)).trans hg.1
    have g1 : u.getMem 8200#64 = nodeLo1 p.guard := (hFu.get 8200 (by omega)).trans hg.2.1
    have g2 : u.getMem 8208#64 = BitVec.ofNat 64 (nodeHiBit p.guard) := (hFu.get 8208 (by omega)).trans hg.2.2
    have hm2' : u.getMem 4688#64 = BitVec.ofNat 64 dg := hm2
    have u3 : u.getReg .x3 = 0x1000#64 := (hFu.gp .x3 (by decide)).trans e.hgp
    have st2 := blk 19 15 d4 rfl (by decide) u upc (by simp [Result.obligs, d4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u3]; decide)
    set v := d4.res.toState u with hv
    have vr : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have vpc : v.pc = VF_PC_run_chain := rfl
    have v1 : v.getReg .x1 = 0x18dc#64 := by simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval]
    have v21 : v.getReg .x21 = BitVec.ofNat 64 (roundL 14) := by simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval]; rfl
    have vn : NodeRegs v .x10 .x11 .x12 p.guard := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval, g0, g1, g2]
    have v13 : v.getReg .x13 = packHdr0 0 KIND_BGS_GUARD 14 (gd.ch.leaf 14) 2 0 0 := by
      simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval, BinOp.eval, u23, BitVec.reduceToNat, Nat.reduceMod]; exact hdrLast _ hlf
    have v14 := (show v.getReg .x14 = u.getReg .x24 by simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval]).trans u24
    have v15 : v.getReg .x15 = BitVec.ofNat 64 (CodeW.cap 14 2 - dg) := by
      simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval, BinOp.eval, u3]; change BitVec.ofNat 64 19 - u.getMem 4688#64 = _; rw [hm2']; exact bv_ofNat_sub (a := 19) (by omega) (by omega)
    have v16 : v.getReg .x16 = BitVec.ofNat 64 dg := by
      simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval, BinOp.eval, u3]; exact hm2'
    have v17 : v.getReg .x17 = if decide (14 = 14 ∧ 2 = 2) then 1#64 else 0#64 := by
      simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval]; rfl
    have hLv : Lv e 14 v := ⟨hFu.step vr (memAll vm) (by decide), (vr _ (by decide)).trans u9, (vr _ (by decide)).trans u24, v21, (vm _).trans urnd,
      fun d hd => (vm _).trans (ud d hd)⟩
    have v23 := (vr .x23 (by decide)).trans u23
    clear_value v
    refine Sim.mono (K := 4 + (17 + ((26 + 23 * dg) + (6 + (1 + 0))))) (B := dg + 0) ?_ (by omega) (by omega) (fun _ _ h => h)
    refine Sim.steps st1 4 (by decide) (by decide) (Sim.steps st2 17 (by decide) (by decide) ?_)
    rw [← bind_pure (ftsChainM _ _ _ _ _ _ _ _)]
    refine Sim.bind (chainCall v vpc ((hLv.gp .x3 (by decide)).trans e.hgp) gd.pos.nat 14 (gd.owner 14) 2 _ (CodeW.cap 14 2 - dg) dg p.guard (by omega) vn v13 v14 v15 v16 v17) ?_
    rintro w nd ⟨wpc, wn, wr, wm⟩
    rw [v1] at wpc
    have hLw := hLv.step wr wm (by decide)
    have w23 := (wr .x23 (by decide)).trans v23
    have st3a := blk 34 1 d5a rfl (by decide) w (wpc.trans rfl) (by simp [Result.obligs, d5a.res, Oblig.all])
    set w1 := d5a.res.toState w with hw1
    have rw1 : RegsPreserved [.x29] w w1 := resRegs rfl w
    have mw1 : ∀ a, w1.getMem a = w.getMem a := resMem rfl w
    have w1_29 : w1.getReg .x29 = 0x18e0#64 := rfl
    have w1_pc : w1.pc = VF_PC_vf_mv18 := rfl
    have w1n : NodeRegs w1 .x10 .x11 .x12 nd := nodeKeep rw1 wn (by decide)
    have hLw1 := hLw.step rw1 (memAll mw1) (by decide)
    clear_value w1
    obtain ⟨w2, st3b, w2pc, w2n, rw2, mw2⟩ := vf_mv18_spec w1 w1_pc nd w1n
    have hLw2 := hLw1.step rw2 (memAll mw2) (by decide)
    have st3c := blk 35 1 d5b rfl (by decide) w2 (by rw [w2pc, w1_29]; rfl) (by simp [Result.obligs, d5b.res, Oblig.all])
    have rw3 : RegsPreserved [] w2 (d5b.res.toState w2) := resRegs rfl w2
    obtain ⟨y, st4, hy⟩ := roundC (hLw2.step rw3 (memAll (resMem rfl w2)) (by decide)) rfl
      ((rw3 _ (by decide)).trans ((rw2 _ (by decide)).trans ((rw1 _ (by decide)).trans w23))) (nodeKeep rw3 w2n (by decide))
    exact Sim.steps ((st3a.trans st3b).trans st3c) 6 (by decide) (by decide) (Sim.steps st4 1 le_rfl le_rfl (Sim.pure hy))
  · rw [if_neg h14] at upc
    simp only [botM, botN, if_neg h14]
    have uf := uf h14
    have us := us h14
    have st2 := blk 36 12 d6 rfl (by decide) u upc (by simp [Result.obligs, d6.res, Oblig.all])
    set v := d6.res.toState u with hv
    have vr : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have vpc : v.pc = VF_PC_hash_merge_m := rfl
    have v1 : v.getReg .x1 = 0x1914#64 := by simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval]
    have v10 : v.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (gd.ch.leaf r) 0 0 0 := by
      simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval, BinOp.eval, u9, u23, BitVec.reduceToNat, Nat.reduceMod]
      exact hdrLeaf r _ (by omega) hlf
    have v11 := (show v.getReg .x11 = u.getReg .x24 by simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval]).trans u24
    have vl : NodeRegs v .x12 .x13 .x14 q.1 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval, uf.1, uf.2.1, uf.2.2]
    have vr' : NodeRegs v .x15 .x16 .x17 q.2 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval, us.1, us.2.1, us.2.2]
    have hLv : Lv e r v := ⟨hFu.step vr (memAll vm) (by decide), (vr _ (by decide)).trans u9, (vr _ (by decide)).trans u24,
      (vr _ (by decide)).trans (u21 h14), (vm _).trans urnd, fun d hd => (vm _).trans (ud d hd)⟩
    have v23 := (vr .x23 (by decide)).trans u23
    clear_value v
    refine Sim.mono (K := 4 + (13 + (20 + (2 + (17 + (5 + (1 + 0))))))) (B := 1 + 0) ?_ (by omega) (by omega) (fun _ _ h => h)
    refine Sim.steps st1 4 (by decide) (by decide) (Sim.steps st2 13 (by decide) (by decide) ?_)
    refine Sim.bind (mergeCall v vpc ((hLv.gp .x3 (by decide)).trans e.hgp) KIND_BGS_LEAF r _ _ 0 0 q.1 q.2 v10 v11 vl vr') ?_
    rintro w ans ⟨wpc, wh, wr, wm⟩
    rw [v1] at wpc
    have hLw := hLv.step wr wm (by decide)
    have w23 := (wr .x23 (by decide)).trans v23
    have st3 := blk 48 1 d7 rfl (by decide) w (wpc.trans rfl) (by simp [Result.obligs, d7.res, Oblig.all])
    refine Sim.steps st3 2 (by decide) (by decide) ?_
    set x := d7.res.toState w with hx
    have xr : RegsPreserved [.x1] w x := resRegs rfl w
    have xm : ∀ a, x.getMem a = w.getMem a := resMem rfl w
    have x1 : x.getReg .x1 = 0x1918#64 := by simp only [hx, Result.toState_getReg, d7.res, RegFile.get, E.eval]
    have xpc : x.pc = VF_PC_hout_node_c1 := rfl
    have hLx := hLw.step xr (memAll xm) (by decide)
    have x23 := (xr .x23 (by decide)).trans w23
    simp only [← xm] at wh
    clear_value x
    obtain ⟨y, st4, ypc, y1, y2, y3, yr, ym⟩ := houtNodeChain_spec codeAt_VF_hout_node_c1 codeAt_VF_hout_nodem x xpc ((hLx.gp .x3 (by decide)).trans e.hgp) ans wh.1 wh.2.1 wh.2.2
    refine Sim.steps st4 17 (by decide) (by decide) ?_
    rw [x1] at ypc
    have hLy := hLx.step yr (memAll ym) (by decide)
    have st5a := blk 49 1 d8 rfl (by decide) y (ypc.trans rfl) (by simp [Result.obligs, d8.res, Oblig.all])
    set z := d8.res.toState y with hz
    have zr : RegsPreserved [.x29] y z := resRegs rfl y
    have zm : ∀ a, z.getMem a = y.getMem a := resMem rfl y
    have z29 : z.getReg .x29 = 0x191c#64 := rfl
    have zpc : z.pc = VF_PC_vf_mv18 := rfl
    have hLz := hLy.step zr (memAll zm) (by decide)
    have zn : NodeRegs z .x10 .x11 .x12 (chainNodeOf ans) := nodeKeep zr ⟨y1, y2, y3⟩ (by decide)
    clear_value z
    obtain ⟨z2, st5b, z2pc, z2n, rz2, mz2⟩ := vf_mv18_spec z zpc (chainNodeOf ans) zn
    obtain ⟨t, st6, ht⟩ := roundC (hLz.step rz2 (memAll mz2) (by decide)) (by rw [z2pc, z29]; rfl)
      ((rz2 _ (by decide)).trans ((zr _ (by decide)).trans ((yr _ (by decide)).trans x23))) z2n
    exact Sim.steps (st5a.trans st5b) 5 (by decide) (by decide) (Sim.steps st6 1 le_rfl le_rfl (Sim.pure ht))

/-- Cost of one round, and of rounds `n - 1` down to 0. -/
def rK (r : Nat) : Nat := if r < 2 then 2024 else 1820
def rB (r : Nat) : Nat := if r = 0 then 40 else if r < 14 then 38 else 45
def sumK : Nat → Nat | 0 => 0 | r + 1 => rK r + sumK r
def sumB : Nat → Nat | 0 => 0 | r + 1 => rB r + sumB r

theorem cost_ok : ∀ r < 15, ∀ w ∈ CodeW.words r, 382 + 195 * roundL r + 23 * (botN r w + wk r w (roundL r)) ≤ rK r ∧
    botN r w + (roundL r + wk r w (roundL r)) ≤ rB r := by decide +kernel

/-- One round without the rest. -/
theorem round {e : Env gd p} {r : Nat} {q : Node × Node} {s : MachineState} (h : Rh e r q s) (hr : r < 15) {K B : Nat}
    {Q : MachineState → Node × Node → Prop} (hrec : ∀ t q', TopQ e r q' t → Sim t (ftsVerifyRoundsM gd p r q') (2 + K) B Q) :
    Sim s (ftsVerifyRoundsM gd p (r + 1) q) (rK r + K) (rB r + B) Q := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  obtain ⟨c1, c2⟩ := cost_ok r hr _ (digits_mem gd hr)
  have hlf := leaf_lt gd hr
  obtain ⟨t, k, c, hk, hc, st, hu, tpc, t22⟩ := roundA h hr
  rw [rounds_succ]
  obtain ⟨L, hL⟩ : ∃ L, roundL r = L + 1 := ⟨roundL r - 1, by omega⟩
  refine Sim.mono (K := 316 + ((64 + 23 * botN r (gd.ch.digits r)) + ((195 * (L + 1) + 23 * wk r (gd.ch.digits r) (L + 1)) + (2 + K))))
    (B := botN r (gd.ch.digits r) + ((L + wk r (gd.ch.digits r) (L + 1)) + B)) ?_ (by rw [hL] at c1; omega) (by rw [hL] at c2; omega) (fun _ _ h => h)
  refine Sim.steps st 316 hk hc (Sim.bind (roundB hu hr tpc t22) fun u nd hH => ?_)
  rw [hL] at hlf ⊢
  rw [hL, Nat.add_sub_cancel] at hH
  exact Sim.bind (climb hr L _ nd u (by omega) hlf hH) hrec

/-- Rounds `n` down to 0. -/
theorem rounds {e : Env gd p} : ∀ (n : Nat) (q : Node × Node) (s : MachineState), n < 15 → Rh e n q s →
    Sim s (ftsVerifyRoundsM gd p (n + 1) q) (sumK (n + 1)) (sumB (n + 1)) (fun t q => Root e q t) := by
  intro n
  induction n with
  | zero =>
    intro q s _ h
    refine round h (by decide) (K := 0) (B := 0) fun t q' ht => ?_
    rw [ftsVerifyRoundsM]
    exact (Sim.pure (Q := fun t q => Root e q t) (by simpa only [TopQ, if_true] using ht)).mono (Nat.zero_le _) le_rfl (fun _ _ h => h)
  | succ r ih =>
    intro q s hr h
    refine round h hr (K := sumK (r + 1)) (B := sumB (r + 1)) fun t q' ht => ?_
    rw [TopQ, if_neg (Nat.succ_ne_zero r)] at ht
    have st := blk 120 2 d10 rfl (by decide) t ht.pc (by simp [Result.obligs, d10.res, Oblig.all])
    have ur : RegsPreserved [.x9] t (d10.res.toState t) := resRegs rfl t
    refine Sim.steps st 2 le_rfl le_rfl (ih q' _ (by omega) ⟨ht.fr.step ur (memAll (resMem rfl t)) (by decide), ?_, ?_, fun _ => nodeKeep ur ht.fst (by decide),
      fun _ => nodeKeep ur ht.snd (by decide)⟩)
    · simp only [Result.toState_pc, d10.res, E.eval, BinOp.eval, CmpOp.eval, ht.x9]
      have h14 : r < 14 := by omega
      clear * - h14; revert r; decide
    · simp only [Result.toState_getReg, d10.res, RegFile.get, E.eval, BinOp.eval, ht.x9]
      clear * - hr
      rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        bv_ofNat_toNat_of_lt (by omega)]; rfl

end ShrincsGolfCandidate.S2769.Machine.FtsVerP
