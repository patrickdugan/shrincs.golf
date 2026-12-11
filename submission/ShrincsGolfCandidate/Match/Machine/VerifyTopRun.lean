import ShrincsGolfCandidate.Match.Machine.VerifyTopBase
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Bind2Codec

/-!
# The verify program, from its end to its start

Each lemma runs the program from one block to the exit, with the rest of the ideal verifier.
-/

namespace ShrincsGolfCandidate.S2769.Machine.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-- The program stands at an exit call with answer `ok`. -/
def Done (t : MachineState) (ok : Bool) : Prop :=
  fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = if ok then 0#64 else 1#64

theorem ecall_at (k : Nat) (h : CODE_vf_start[k]? = some 0x00000073#32) (t : MachineState) (hpc : t.pc = PV k) :
    fetch verifyImage t = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_VF_vf_start k _ h t hpc, decode_ecall]

theorem fail_run (s : MachineState) (hpc : s.pc = PV 60) : Sim s (pure false) 2 2 Done :=
  Sim.steps (blk v97 (by decide) s hpc trivial) 2 (by decide) (by decide) (Sim.pure ⟨ecall_at 62 rfl _ rfl, rfl, rfl⟩)

theorem beq_two {k pk : PublicKey} : (k == pk) =
    (decide (k.extractLsb' 0 64 = pk.extractLsb' 0 64) && decide (k.extractLsb' 64 64 = pk.extractLsb' 64 64)) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h : i < 64
    · have := congrArg (fun x => x.getLsbD i) h1
      simpa [hi, h] using this
    · have := congrArg (fun x => x.getLsbD (i - 64)) h2
      simpa [hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this

/-- The public key that the last hash gives, where the program reads it. -/
def KeyAt (s : MachineState) (k : PublicKey) : Prop := s.getMem 0x1040#64 = k.extractLsb' 0 64 ∧ s.getMem 0x1048#64 = k.extractLsb' 64 64

theorem cmp_run (s : MachineState) (hpc : s.pc = PV 52) (hgp : s.getReg .x3 = 0x1000#64) (raw : PublicKey) (pk : PublicKey) (hh : KeyAt s raw) (hk : PkInMem s pk) :
    Sim s (pure (raw == pk)) 11 11 Done := by
  have e0 : s.getMem 4160#64 = raw.extractLsb' 0 64 := hh.1
  have e1 : s.getMem 4168#64 = raw.extractLsb' 64 64 := hh.2
  have p1 : (v86.res.toState s).pc = if (s.getMem 4160#64 != s.getMem 32#64) then PV 60 else PV 55 := by
    simp only [Result.toState_pc, v86.res, E.eval, CmpOp.eval, Addr.eval, hgp]; rfl
  rw [e0, hk.1] at p1
  rw [beq_two]
  refine Sim.steps (blk v86 (by decide) s hpc (by
    simp only [Result.obligs, v86.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)) 5 (by decide) (by decide) (n := 6) (K := 6) ?_
  by_cases h0 : raw.extractLsb' 0 64 = pk.extractLsb' 0 64
  · rw [if_neg (by simp [h0])] at p1
    have gp1 : (v86.res.toState s).getReg .x3 = 0x1000#64 := hgp
    have p2 : (v91.res.toState (v86.res.toState s)).pc = if (s.getMem 4168#64 != s.getMem 40#64) then PV 60 else PV 58 := by
      simp only [Result.toState_pc, v91.res, E.eval, CmpOp.eval, Addr.eval, gp1]; rfl
    rw [e1, hk.2] at p2
    refine Sim.steps (blk v91 (by decide) _ p1 (by
      simp only [Result.obligs, v91.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, gp1]; decide)) 3 (by decide) (by decide) (n := 3) (K := 3) ?_
    by_cases h1 : raw.extractLsb' 64 64 = pk.extractLsb' 64 64
    · rw [if_neg (by simp [h1])] at p2
      refine (Sim.steps ((blk v94 (by decide) _ p2 trivial).trans (blk v98 (by decide) _ rfl trivial)) 3 (by decide) (by decide)
        (Sim.pure ⟨ecall_at 62 rfl _ rfl, rfl, ?_⟩)).mono (by decide) (by decide)
      rw [decide_eq_true h0, decide_eq_true h1]; rfl
    · rw [if_pos (by simp [h1])] at p2
      rw [decide_eq_false h1, Bool.and_false]
      exact (fail_run _ p2).mono (by decide) (by decide)
  · rw [if_pos (by simp [h0])] at p1
    rw [decide_eq_false h0, Bool.false_and]
    exact (fail_run _ p1).mono (by decide) (by decide)

/-- Return address. -/
theorem rpc {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PV k) (d : PV k &&& ~~~1#64 = PV k) : t.pc = PV k := by
  rw [h, hx, d]

/-- What stays true all the way. -/
structure Fr (pk : PublicKey) (s : MachineState) : Prop where
  x2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0
  x3 : s.getReg .x3 = 0x1000#64
  x4 : s.getReg .x4 = 0x1000000#64
  ro : RodataAt s
  pk : PkInMem s pk
  mt : CodeW.Dig.M.MidTabAt s

variable {pk : PublicKey}

theorem Fr.next {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) (h3 : t.getReg .x3 = s.getReg .x3) (h4 : t.getReg .x4 = s.getReg .x4)
    {ws : List (Nat × Nat)} (hm : MemEqOutside ws s t)
    (d : disj roR ws = true) (d' : disj ioR ws = true) : Fr pk t :=
  ⟨h2.trans h.x2, h3.trans h.x3, h4.trans h.x4, ro_keep h.ro (eqOn hm d), pk_keep h.pk (eqOn hm d'), mt_keep h.mt (eqOn hm d)⟩
theorem Fr.same {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) (h3 : t.getReg .x3 = s.getReg .x3) (h4 : t.getReg .x4 = s.getReg .x4)
    (hm : ∀ a, t.getMem a = s.getMem a) : Fr pk t :=
  h.next h2 h3 h4 (ws := []) (fun a _ => hm a) rfl rfl
theorem Fr.stk {s : MachineState} (h : Fr pk s) (n : Nat) : stk s n = (RO_R0 - n, RO_R0) := by
  unfold S2795.Machine.Specs.stk; rw [h.x2]; rfl
theorem Fr.ok {s : MachineState} (h : Fr pk s) {n : Nat} (hn : n ≤ 300) : StackOK s n := by
  unfold StackOK; rw [h.x2, bv_ofNat_toNat_of_lt (by decide)]
  refine ⟨by decide, ?_, by decide⟩
  unfold RO_R0; omega
theorem Fr.hi {s : MachineState} (h : Fr pk s) : (s.getReg .x2).toNat ≤ RO_R0 := by rw [h.x2]; decide

/-- Answer after the four layers. -/
def final (pk : PublicKey) (o : Option PublicKey) : Bool := match o with | none => false | some k => k == pk

/-- `ht_verify` and the comparison with the public key. `bgs_verify` falls directly into it with `sp = RO_R0 - 144` and `(L, R)` in `x12..x17`. -/
theorem ht_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = VF_PC_ht_verify) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (m : Node × Node)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (RO_R0 - 144)) (hx3 : s.getReg .x3 = 0x1000#64) (hx4 : s.getReg .x4 = 0x1000000#64)
    (hro : RodataAt s) (hpk : PkInMem s pk)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s top) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l))
    (hL : NodeRegs s .x12 .x13 .x14 m.1) (hR : NodeRegs s .x15 .x16 .x17 m.2)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog)) (hhi1 : nodeHiBit m.1 = 0) (hhi2 : nodeHiBit m.2 = 0) :
    Sim s (layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 108129 106129 Done := by
  have hsp : StackOK s 208 := by unfold StackOK; rw [hx2]; decide
  have hhi : (s.getReg .x2).toNat + 144 ≤ RO_R0 := by rw [hx2]; decide
  have hstk : stk s 208 = (RO_R0 - 144 - 208, RO_R0 - 144) := by unfold S2795.Machine.Specs.stk; rw [hx2]; rfl
  have hspn : ((s.getReg .x2).toNat, (s.getReg .x2).toNat + 144) = (RO_R0 - 144, RO_R0) := by rw [hx2]; decide
  have h := HT s gd p top m hpc hx3 hx4 hp hb hro hsig hgd hsl hat hdp hsp hhi hL hR hx22 hhi1 hhi2
  refine Sim.mono (n := 108121) (K := 106121) ?_ (by decide) (by decide)
  refine Sim.bind (n := 108110) (K := 106110) (n' := 11) (K' := 11)
    (P := fun t r => match r with | none => t.pc = PV 60 | some raw => t.pc = PV 52 ∧ t.getReg .x3 = 0x1000#64 ∧ PkInMem t pk ∧ KeyAt t raw)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨hr, h3⟩, h4, h5⟩ _
    rw [hstk, hspn] at h3
    refine ⟨?_, h4.1⟩
    cases r with
    | none => exact Eq.trans h5 (by decide)
    | some raw => exact ⟨Eq.trans h5.1 (by decide), (hr .x3 (by decide)).trans hx3, pk_keep hpk (eqOn h3 (by decide)), h5.2⟩
  · rintro t r h3
    cases r with
    | none => exact (fail_run _ h3).mono (by decide) (by decide)
    | some raw => exact cmp_run _ h3.1 h3.2.1 raw pk h3.2.2.2 h3.2.2.1

/-- Memory where the counting tables go. -/
def Zero (s : MachineState) (b : Nat) : Prop := ∀ a : Word, b ≤ a.toNat → a.toNat < b + 0x18000 → s.getMem a = 0

/-- `bgs_verify`, with the two tables already built: it leaves them alone and falls into `ht_verify` with `sp = RO_R0 - 144` and `(L, R)` in `x12..x17`. -/
theorem bgs_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 51) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s top)
    (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 136530 134530 Done := by
  refine Sim.steps (blk v61 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 136529) (K := 134529) ?_
  set u := v61.res.toState s
  have fu : Fr pk u := hf.same rfl rfl rfl fun _ => rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigMem u gd := dg_keep hgd fun _ _ => rfl
  have lu : SlotsInMem u gd.pos p := slots_keep hsl fun _ _ => rfl
  have au : TopSlot u top := top_keep hat fun _ _ => rfl
  have hdu : ∀ l < 4, DpInMem u (dpA l) (htW l) (htV l) := hdp
  have hn : p.non 4 < 128 := by
    rw [ParsedSig.non, dif_pos (by decide)]; exact lt_trans (hp.2.1 4) (by decide)
  have h := bgsVerify_spec u rfl fu.x3 fu.x4 gd p fu.ro su du lu hp.2.2.2.2.2.2 hn (fu.ok (by decide)) fu.hi
  refine Sim.bind (n := 28400) (K := 28400) (n' := 108129) (K' := 106129)
    (P := fun t r => t.pc = VF_PC_ht_verify ∧ t.getReg .x2 = BitVec.ofNat 64 (RO_R0 - 144) ∧ t.getReg .x3 = u.getReg .x3 ∧ t.getReg .x4 = u.getReg .x4 ∧
      MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (RO_R0 - 144, RO_R0)] u t ∧
      NodeRegs t .x12 .x13 .x14 r.1 ∧ NodeRegs t .x15 .x16 .x17 r.2 ∧
      t.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog) ∧ nodeHiBit r.1 = 0 ∧ nodeHiBit r.2 = 0)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, hx2, h2, h3⟩, h4, h5, hx22, hhi1, hhi2, h6⟩ _
    rw [fu.stk] at h3
    rw [fu.x2] at hx2
    exact ⟨⟨h1, hx2.trans rfl, h2 .x3 (by decide), h2 .x4 (by decide), h3, h4, h5, hx22, hhi1, hhi2⟩, h6.1⟩
  · rintro t r ⟨h1, h2, h3g, h4g, h3, h4, h5, hx22, hhi1, hhi2⟩
    have d0 : DpInMem t 0x28000 54 444 := dp_keep (s := u) (hdu 0 (by decide)) (eqOn h3 (by decide)) (by decide) (by decide)
    have d1 : DpInMem t 0x10000 43 400 := dp_keep (s := u) (hdu 1 (by decide)) (eqOn h3 (by decide)) (by decide) (by decide)
    refine ht_run HT t h1 gd p top r h2 (h3g.trans fu.x3) (h4g.trans fu.x4) (ro_keep fu.ro (eqOn h3 (by decide))) (pk_keep fu.pk (eqOn h3 (by decide)))
      hp (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide)))
      hb (slots_keep lu (eqOn h3 (by decide))) (top_keep au (eqOn h3 (by decide))) (fun l hl => ?_) h4 h5 hx22 hhi1 hhi2
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [d0, d1, d0, dpInMem_mono d1 (by decide)]

/-- The two tables, then `bgs_verify`. -/
theorem dp_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 42) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s top)
    (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 178946 176946 Done := by
  refine Sim.steps (blk v62 (by decide) s hpc trivial) 11 (by decide) (by decide) (n := 178935) (K := 176935) ?_
  set u := v62.res.toState s
  have fu : Fr pk u := hf.same rfl rfl rfl fun _ => rfl
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4, hx11⟩ := WDp.build_run codeAt_VF_build_dp0_only u rfl 1 (by decide) z1 rfl rfl rfl rfl 19300 (by decide)
  refine Sim.steps hst 19300 hk hc (n := 159635) (K := 157635) ?_
  replace h3 : MemEqOutside [(0x10000, 0x28000)] u t := h3
  have ft := fu.next (h2 .x2 (by decide)) (h2 .x3 (by decide)) (h2 .x4 (by decide)) h3 (by decide) (by decide)
  refine Sim.steps (blk v73 (by decide) t (rpc 47 h1 rfl (by decide)) trivial) 5 (by decide) (by decide) (n := 159630) (K := 157630) ?_
  set v := v73.res.toState t
  have fv : Fr pk v := ft.same rfl rfl rfl fun _ => rfl
  have z2' : Zero v 0x28000 := zero_keep z2 (eqOn (t := t) (s := u) h3 (by decide))
  obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := buildDp_spec codeAt_VF_build_dp0_only v rfl 0 (by decide) z2' rfl hx11 rfl rfl
  refine Sim.steps hst' 23100 hk' hc' (n := 136530) (K := 134530) ?_
  replace g3 : MemEqOutside [(0x28000, 0x40000)] v w := g3
  have e1 : MemEqOutside [(0x10000, 0x40000)] u w := fun a ha => by
    have := ha _ (List.mem_singleton.mpr rfl)
    exact (g3 a (by simp only [List.mem_singleton, forall_eq]; omega)).trans (h3 a (by simp only [List.mem_singleton, forall_eq]; omega))
  have d1 : DpInMem w 0x10000 43 400 := dp_keep (s := v) h4 (eqOn g3 (by decide)) (by decide) (by decide)
  refine bgs_run HT w (rpc 51 g1 rfl (by decide)) gd p top (fv.next (g2 .x2 (by decide)) (g2 .x3 (by decide)) (g2 .x4 (by decide)) g3 (by decide) (by decide)) hp (sig_keep (s := u) (sig_keep hsig fun _ _ => rfl) (eqOn e1 (by decide)))
    (dg_keep (s := u) (dg_keep hgd fun _ _ => rfl) (eqOn e1 (by decide))) hb (slots_keep (s := u) (slots_keep hsl fun _ _ => rfl) (eqOn e1 (by decide))) (top_keep (s := u) (top_keep hat fun _ _ => rfl) (eqOn e1 (by decide)))
    (fun l hl => ?_)
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
  exacts [g4, d1, g4, dpInMem_mono d1 (by decide)]

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP
