import ShrincsGolfCandidate.Match.Machine.USearch

/-!
# 2,760: `ms_search` for the few-time top offers its pairs to the message hash of layer 0 (`UFts.lean`)

`msUF_of`: `MsUFSpec` from `U2Spec`, as `msU_of` (`USearch.lean`) with the context of the few-time top and layer 0 above it.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z ShrincsGolfCandidate.S2769.Machine.Sr.Top

set_option maxRecDepth 8000

/-- The program in the sign image. -/
local notation "bS" => SG_B_ms_search

theorem cyc_fts {u : Nat} (h4 : 4 ≤ u) (h6 : u ≤ 6) : msCyc u = msCyc 4 := by interval_cases u <;> rfl
theorem root_fts {u : Nat} (h4 : 4 ≤ u) (h6 : u ≤ 6) :
    (rootN (ftsShape u)).1 = mTop 4 ∧ (rootN (ftsShape u)).2 ≤ 8704 ∧ mTop 4 < 2 ^ 32 ∧ 1 ≤ mTop 4 ∧ Wk.msSum u (ftsShape u) + 2550000 ≤ msCyc u := by
  interval_cases u <;> decide +kernel

theorem msUF_of (h2 : U2Spec signImage SG_B_ms_search SG_PC_u2_root ufP) : MsUFSpec := by
  intro s pos tn lf cr l tops m tab heap hpc hgp hu4 hu6 hp _ hlf hcr hub hup htab t8 sp1 t1 h32 h5 h6 hin hst a0 a1 a2
  rw [show msCyc 4 = msCyc l from (cyc_fts hu4 hu6).symm]
  obtain ⟨st8, st0, st1⟩ := hst
  have hcase : MsCase (ftsCtx pos tops) (ftsShape l) l l pos := .fts pos tops l hu4 hu6 hp
  have q1 : MS_TAB_END = srTabHi := rfl
  have q2 : MS_STATE = 0x110000 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hB : UB = 0x4900 := rfl
  have hk : l < 7 := by omega
  obtain ⟨rN, rC, rL, rP, rF⟩ := root_fts hu4 hu6
  obtain ⟨y1, y2⟩ := lay_ok 0 (by omega)
  have u1 := hup.al; have u2 := hup.lo; have u3 := hup.hi
  set sp := (s.getReg .x2).toNat with hsp
  have sm : 3224093 + 126 + Wk.wAll 212 (ftsShape l) + Top.twC (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 pos) (msLv (ftsCtx pos tops) l)) (2 * (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 pos) (msLv (ftsCtx pos tops) l)).tip0 - 2) 2 + 74 * (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 pos) (msLv (ftsCtx pos tops) l)).tip0 + frC (ftsShape l) + 2550000 ≤ msCyc l := by
    rwa [Wk.msSum, ← Wk.twC_eq l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 pos) (msLv (ftsCtx pos tops) l)] at rF
  have f0 := TopE.fits_tab hcase (fun _ => hp) (sp - 144) tab.toNat heap.toNat
  have hT : TabOK (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 pos) (msLv (ftsCtx pos tops) l)) := msT_ok hk (by omega) (by omega) (by omega) t8 (by omega) t1 (by omega) (by omega) h6
  have et : BitVec.ofNat 64 tab.toNat = tab := by simp
  have eh : BitVec.ofNat 64 heap.toNat = heap := by simp
  have em : BitVec.ofNat 64 m.toNat = m := by simp
  have htab' : MsTabAt s (BitVec.ofNat 64 tab.toNat) l := by rw [et]; exact htab
  have P : Pre (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 pos) (msLv (ftsCtx pos tops) l)) s := {
    sp := by
      change s.getReg .x2 = BitVec.ofNat 64 (sp - 144 + 144)
      rw [Nat.sub_add_cancel (by omega), hsp]; simp
    gp := hgp
    a0 := a0.trans et.symm
    a1 := a1.trans eh.symm
    a2 := a2
    tab := msT_w htab'
    inp := fun i h1 h2 => by
      have := hin i h1 h2
      rw [← eh, ad8, ad8] at this
      exact this
    w0 := msT_head hk
    hi := by change sp - 144 + 144 ≤ tab.toNat; omega }
  have h4 : 4 ≤ tip0 l := (by decide : ∀ k < 7, 4 ≤ tip0 k) l hk
  have hH : 1 ≤ l := by omega
  have hLim := msT_lim (F := sp - 144) (tb := tab.toNat) (hp := heap.toNat) (x2 := BitVec.ofNat 64 pos) (inp := msLv (ftsCtx pos tops) l) hk
  have hfl : (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 pos) (msLv (ftsCtx pos tops) l)).w 0 3 = 1#64 := (flag_tab l hk).trans (if_neg (by omega))
  have F0 : (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 pos) (msLv (ftsCtx pos tops) l)).F = sp - 144 := rfl
  have F1 : (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 pos) (msLv (ftsCtx pos tops) l)).tb = tab.toNat := rfl
  have F2 : (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 pos) (msLv (ftsCtx pos tops) l)).hp = heap.toNat := rfl
  have F3 : (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 pos) (msLv (ftsCtx pos tops) l)).tip0 = tip0 l := rfl
  generalize msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 pos) (msLv (ftsCtx pos tops) l) = T at *
  generalize ftsShape l = t at *
  cases t with
  | tip r => have := f0.1; omega
  | join β N tl tr =>
  obtain rfl : N = mTop 4 := rN
  have rC : tl.cap ≤ 8704 := rC
  have fc : tl.cap = tr.cap := f0.2.2.2.2.1
  have f : Fits T (upCtx (ftsCtx pos tops) l 0 tn lf) (.join β (mTop 4) tl tr) 1 l 0 :=
    ⟨f0.1, f0.2.1, fun h => absurd rfl h, f0.2.2.2.1, fc, fits_up (by omega) f0.2.2.2.2.2.1, fits_up (by omega) f0.2.2.2.2.2.2⟩
  have J : GJ T ⟨0, tn, lf, cr, m.toNat⟩ (upCtx (ftsCtx pos tops) l 0 tn lf) β (mTop 4) l tl tr :=
    ⟨⟨hT, ⟨P.w0.2.1, P.w0.2.2⟩, ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, by omega, by dsimp only; omega, by omega, by omega⟩,
      hLim, by omega, f, fun v w => by simp only [upCtx, if_true], hfl⟩
  have e := Wk.wAll_eq hT 212 f
  obtain ⟨s1, k1, hk1, b1, E1, a8, a9, a24, S1, z1, z2, o1⟩ := frameIn_sg T s hT hpc P
  have kp : ∀ x, (x < 0x110000 ∨ T.F + 112 ≤ x ∧ x < 2 ^ 24) → gm s1 x = gm s x := fun x hx => out_at o1 (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
  have fx : UFix ⟨0, tn, lf, cr, m.toNat⟩ s := ⟨hub.hdr.trans (by simp [TAG_H_WOTS]), hub.tree, hub.z0, hub.z1, hub.carry, hub.row.trans em.symm, by dsimp only; rw [em]; exact hup.row, hup.dp⟩
  have u0 : UAt T ⟨0, tn, lf, cr, m.toNat⟩ (mTop 4) SKIP_K s1 := ⟨fixK J (fun x hx => kp x (by omega)) fx, (kp _ (by omega)).trans hub.offers, (kp _ (by omega)).trans hub.refused, (kp _ (by omega)).trans hub.state, S1.1⟩
  have la1 : LazyAt T s1 (.join β (mTop 4) tl tr) 1 0 (PSt.init (.join β (mTop 4) tl tr)) := lazy_init hT z1 z2 f le_rfl
  have H1 : HalfOK T β (mTop 4) tl tr 1 0 [] ⟨PSt.init tl, PSt.init tr, 0, []⟩ s1 := ⟨la1, by simp [Z.init_es], by simp [Z.init_es], even_init tl, even_init tr⟩
  have mz : MarkZ s1 := fun i hi => z1 _ (by simp only [aMK]; omega) (by simp only [aMK]; omega) (by simp only [aMK]; omega)
  have S := tryS J h2 (tl.cap + tr.cap + 1) (mTop 4) SKIP_K ⟨PSt.init tl, PSt.init tr, 0, []⟩ s1 b1.pc E1 ⟨(s1.getReg .x25).toNat, ⟨⟨a8, a9⟩, a24, by simp⟩, fun h => absurd rfl h⟩ H1 rfl u0 mz (wf_init tl) (wf_init tr)
    (pd_init tl) (pd_init tr) rP rL (by decide) (by dsimp only; omega)
  have i0 : ∀ t : Tr, tot (PSt.init t) = 0 := fun t => (have_tot _).symm.trans (have_init t)
  have m0 : mH β ⟨PSt.init tl, PSt.init tr, 0, []⟩ = 0 := by simp [mH, mN]
  simp only [i0, m0, tryC, Nat.mul_zero, Nat.sub_zero, Nat.add_zero] at S
  have kS : cWd * (SKIP_K + 1) ≤ 200000 := by decide
  have top : Amt signImage s (fullUP (upCtx (ftsCtx pos tops) l 0 tn lf) (accU (skipOK 0) 0 cr) (.join β (mTop 4) tl tr) l) (msCyc l + PC * mTop 4) fun u y _ m' =>
      m' ≤ mTop 4 + (tl.hardAt + tr.hardAt) ∧ Ret s u callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk s 192]) ∧
      match y with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u heap (.join β (mTop 4) tl tr) p ∧ WDigs u ((decodeHWotsTarget 0 cr a).getD []) (htL 0) := by
    rw [fullUP, ← bind_pure (tryP ..)]
    simp only [frC] at sm
    unfold PC
    refine Amt.go (k1 := 3224095) b1.run.toSteps hk1 hk1 (by omega) (Amt.bind S (by omega) ?_)
    rintro v y κ m1 hκ ⟨fin, c1⟩
    have S3 : Sav T s v := S1.out hT fin.mem (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
    obtain ⟨w, r1, r2, r3, r4, r5⟩ := retS srAtU leaveU hT P.sp S3 fin.sp (b1.regs.trans fin.regs (fun _ h => h) (fun r hr => List.mem_cons_of_mem _ hr)) fin.pc
    refine (Amt.steps (k1 := 17) (K := 0) r1.toSteps le_rfl le_rfl (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨by omega, ⟨r2, r3, fun a ha => ?_⟩, ?_⟩
    · simp only [uMem, stk, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      have hA : ADDR_UB = 0x4900 := rfl
      rw [r5, fin.mem a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
        o1 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
    · have vt : ∀ {x : VT} {i : Nat}, VTAt v (BitVec.ofNat 64 T.hp) x i → VTAt w heap x i := fun {x} => by
        rw [F2, eh]
        induction x with
        | low a n => intro i h; simpa only [VTAt, NodeAt, r5] using h
        | up a x y hx hy => intro i h; exact ⟨by simpa only [NodeAt, r5] using h.1, hx h.2.1, hy h.2.2⟩
      have res := fin.res
      rcases y with _ | ⟨p, a⟩
      · exact r4.trans res
      · obtain ⟨d1, d2, d3, d4, ds, d5, d6⟩ := res
        exact ⟨r4.trans d1, ⟨d2, vt d3, vt d4⟩, fun i hi => by
          have d5 : decodeHWotsTarget 0 cr a = some ds := d5
          rw [d5, r5]; exact d6 i hi⟩
  refine (top.run (B := mTop 4 + (tl.hardAt + tr.hardAt)) fun _ _ _ _ h => h.1).conseq (by omega) fun u y cst ⟨⟨_, _, _, _, h1, h2⟩, c⟩ _ => ⟨h1, c, h2⟩

/-- **`MsUFSpec`**, without hypotheses. -/
theorem msUF : MsUFSpec := msUF_of u2Spec

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
