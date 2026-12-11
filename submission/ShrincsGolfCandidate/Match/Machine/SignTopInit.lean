import ShrincsGolfCandidate.Match.Machine.SignTopLoop
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.WotsDp

/-! # Lane S0: the start of sign, up to the loop -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block t0 := symRun {} (mC 1 9) (mP 1) 60
shrincs_block t10 := symRun {} (mC 10 1) (mP 10) 60
shrincs_block t11 := symRun {} (mC 11 5) (mP 11) 60
shrincs_block tSh19 := symRun {} (rawMC 146 6) (rawMP 146) 60
shrincs_block t25 := symRun {} (mC 21 3) (mP 21) 60
shrincs_block t28 := symRun {} (mC 24 3) (mP 24) 60
shrincs_block t36 := symRun {} (mC 32 8) (mP 32) 60
shrincs_block t44 := symRun {} (mC 40 4) (mP 40) 60
shrincs_block t49 := symRun { noAlias := true } (mC 44 8) (mP 44) 60
shrincs_block t52 := symRun {} (mC 52 1) (mP 52) 60
shrincs_block t70 := symRun {} (mC 53 10) (mP 53) 60

/-- A node without its 19 low bits, in two registers. -/
theorem shr19 {nd : Node} (h : InMerkle nd) : nodeLo0 nd >>> 19 ||| nodeLo1 nd <<< 45 = BitVec.ofNat 64 (nd.toNat / 2 ^ 19) ∧
    nodeLo1 nd >>> 19 = BitVec.ofNat 64 (nd.toNat / 2 ^ 19 / 2 ^ 64) := by
  have h : nd.toNat < 135 * 2 ^ 120 := h
  have e0 : (nodeLo0 nd).toNat = nd.toNat % 2 ^ 64 := by simp [nodeLo0, BitVec.extractLsb'_toNat]
  have e1 : (nodeLo1 nd).toNat = nd.toNat / 2 ^ 64 := by
    simp only [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, e0, e1, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      show nd.toNat / 2 ^ 64 * 2 ^ 45 % 2 ^ 64 = 2 ^ 45 * (nd.toNat / 2 ^ 64 % 2 ^ 19) by omega, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  · rw [BitVec.toNat_ushiftRight, e1, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega

/-- Division by `HMSG_T`. -/
theorem div_run (s : MachineState) (hpc : s.pc = SG_PC_divmod_128_64) {x : Nat} (hx : x < 2 ^ 128) (h0 : s.getReg .x10 = BitVec.ofNat 64 x)
    (h1 : s.getReg .x11 = BitVec.ofNat 64 (x / 2 ^ 64)) (h2 : s.getReg .x12 = BitVec.ofNat 64 HMSG_T) :
    ∃ t k cyc, k ≤ 648 ∧ cyc ≤ 654 ∧ Steps signImage s k cyc t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (x / HMSG_T) ∧
      t.getReg .x11 = BitVec.ofNat 64 (x / HMSG_T / 2 ^ 64) ∧ t.getReg .x12 = BitVec.ofNat 64 (x % HMSG_T) ∧ RegsPreserved leafClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, k, cyc, hk, hc, st, p, q0, q1, q2, r, m⟩ := S2769.Machine.divmod128_64_spec codeAt_SG_divmod_128_64 s hpc _ _ HMSG_T (by decide) (by decide) h0 h1 h2
  rw [show (BitVec.ofNat 64 x).toNat + (BitVec.ofNat 64 (x / 2 ^ 64)).toNat * 2 ^ 64 = x by simp only [BitVec.toNat_ofNat]; omega] at q0 q1 q2
  exact ⟨t, k, cyc, hk, hc, st, p, q0.trans (BitVec.eq_of_toNat_eq (by simp)), q1, q2, r.mono (by decide), m⟩

theorem VTAt.val {s : MachineState} {heap : Word} {x : VT} {i : Nat} (h : VTAt s heap x i) : NodeAt s (heap + BitVec.ofNat 64 (32 * i)) x.val := by
  cases x <;> exact h.1
theorem pair_val {t : Tr} {p : VT × VT} (h : FitPair t p) : InMerkle p.1.val ∧ InMerkle p.2.val := by
  have vl : ∀ (t : Tr) (x : VT), Fit t x → InMerkle x.val := fun t x h => by cases t <;> cases x <;> first | exact h.1 | exact h.elim
  cases t with
  | tip r => exact h.elim
  | join b n t1 t2 => exact ⟨vl _ _ h.1, vl _ _ h.2⟩
theorem TA_lt {t3 : Scheme.Top} {i : Nat} (h : FitPair (htShape 3) t3.pair) : TA t3 i < 2 ^ 128 := by
  have hb : ∀ x : Node, InMerkle x → x.toNat / 2 ^ mBit 3 1 < 2 ^ 128 := fun x hx => lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hx (by decide))
  unfold TA; split
  exacts [hb _ (pair_val h).1, hb _ (pair_val h).2]

/-- Words of `wirePrfMsg prf msg`. -/
def prfMsgW (prf : BitVec 128) (msg : Message) : Nat → Word
  | 0 => 2#64
  | 1 => prf.extractLsb' 0 64
  | 2 => prf.extractLsb' 64 64
  | 3 => msg.extractLsb' 0 64
  | 4 => msg.extractLsb' 64 64
  | 5 => msg.extractLsb' 128 64
  | 6 => msg.extractLsb' 192 64
  | _ => 0#64

theorem mkQuery_prfMsgW (prf : BitVec 128) (msg : Message) : mkQuery 1 le_rfl (prfMsgW prf msg) = wirePrfMsg prf msg := by
  unfold wirePrfMsg; congr 1; funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | _ + 7 => rfl

/-- Everything between the top tree and the salt. -/
theorem mid_run (s : MachineState) (hpc : s.pc = mP 11) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) {seed prf : BitVec 128} {msg : Message} {t3 : Scheme.Top} (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf)
    (hms : MsgInMem s msg) (hro : RodataAt s) (htb : MsTabs s) (hlv : TopTreeAt s t3) (hmt : CodeW.Dig.M.MidTabAt s) (hz : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s.getMem a = 0) :
    ∃ t k cyc, k ≤ 47700 ∧ cyc ≤ 47700 ∧ Steps signImage s k cyc t ∧ t.pc = SG_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) ∧ t.getReg .x1 = mP 53 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x1000000#64 ∧
      (∀ j < 8, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = prfMsgW prf msg j) ∧ Fixed t seed msg t3 ∧
      ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_R0 = 0xffe4f0 := rfl
  have n0 : NodeAt s 0x50040#64 t3.pair.1.val := VTAt.val hlv.pair.left
  have n1 : NodeAt s 0x50060#64 t3.pair.2.val := VTAt.val hlv.pair.right
  obtain ⟨b0, b1⟩ := pair_val hlv.pair.fit
  -- first division
  have s1a : Steps signImage s 5 5 (t11.res.toState s) := m_steps 11 5 t11 (by decide) s hpc (by
    simp only [Result.obligs, t11.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, htp]; decide)
  have s1b : Steps signImage (t11.res.toState s) 6 6 (tSh19.res.toState (t11.res.toState s)) :=
    raw_m_steps 146 6 tSh19 (by decide) _ (by simp [Result.toState_pc, t11.res, E.eval]; decide) trivial
  have s1 : Steps signImage s 11 11 (tSh19.res.toState (t11.res.toState s)) := s1a.trans s1b
  have hH : s.getMem (s.getReg .x4 + 0xfffffffffffffca0#64) = BitVec.ofNat 64 HMSG_T := by
    rw [htp]; exact (hro 70 (by decide)).trans (by decide)
  have g0 : (tSh19.res.toState (t11.res.toState s)).getReg .x10 = BitVec.ofNat 64 (TA t3 0) := by
    change s.getMem 0x50040#64 >>> 19 ||| s.getMem (0x50040#64 + 8#64) <<< 45 = _
    rw [n0.1, n0.2.1]; exact (shr19 b0).1
  have g1' : (tSh19.res.toState (t11.res.toState s)).getReg .x11 = BitVec.ofNat 64 (TA t3 0 / 2 ^ 64) := by
    change s.getMem (0x50040#64 + 8#64) >>> 19 = _
    rw [n0.2.1]; exact (shr19 b0).2
  have g2' : (tSh19.res.toState (t11.res.toState s)).getReg .x12 = BitVec.ofNat 64 HMSG_T := hH
  obtain ⟨u1, k1, y1, hk1, hy1, g1, p1, a1, a2, a3, r1, m1⟩ := div_run (tSh19.res.toState (t11.res.toState s)) rfl (x := TA t3 0) (TA_lt hlv.pair.fit) g0 g1' g2'
  have x18 : u1.getReg .x18 = BitVec.ofNat 64 HMSG_T := (r1 _ (by decide)).trans hH
  have x3_1 : u1.getReg .x3 = 0x1000#64 := (r1 _ (by decide)).trans hgp
  have x4_1 : u1.getReg .x4 = 0x1000000#64 := (r1 _ (by decide)).trans htp
  have x8 : u1.getReg .x8 = 0x50000#64 := r1 _ (by decide)
  have x2 : u1.getReg .x2 = s.getReg .x2 := r1 _ (by decide)
  replace m1 : ∀ a, u1.getMem a = s.getMem a := m1
  replace p1 : u1.pc = mP 21 := p1.trans (by simp [Result.toState_getReg, tSh19.res, t11.res, RegFile.get, E.eval]; decide)
  generalize tSh19.res.toState (t11.res.toState s) = v1 at *
  -- its results
  have s2 : Steps signImage u1 3 3 (t25.res.toState u1) := m_steps 21 3 t25 (by decide) u1 p1 (by
    simp only [Result.obligs, t25.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x3_1]; decide)
  have m2 : ∀ a, (t25.res.toState u1).getMem a = if a = u1.getReg .x3 + 920#64 then u1.getReg .x11 else if a = u1.getReg .x3 + 912#64 then u1.getReg .x10 else
      if a = u1.getReg .x3 + 896#64 then u1.getReg .x12 else u1.getMem a := fun a => rfl
  have r2 : RegsPreserved [] u1 (t25.res.toState u1) := SymState.regsPreserved rfl u1 _
  have p2 : (t25.res.toState u1).pc = mP 24 := rfl
  rw [x3_1] at m2
  generalize t25.res.toState u1 = u2 at *
  have o2 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat → u2.getMem a = s.getMem a := fun a ha => by
    rw [m2, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m1]
  -- second division
  have s3a : Steps signImage u2 3 3 (t28.res.toState u2) := m_steps 24 3 t28 (by decide) u2 p2 (by
    simp only [Result.obligs, t28.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r2 .x8 (by decide), x8]; decide)
  have s3b : Steps signImage (t28.res.toState u2) 6 6 (tSh19.res.toState (t28.res.toState u2)) :=
    raw_m_steps 146 6 tSh19 (by decide) _ (by simp [Result.toState_pc, t28.res, E.eval]; decide) trivial
  have s3 : Steps signImage u2 9 9 (tSh19.res.toState (t28.res.toState u2)) := s3a.trans s3b
  have c0 : (tSh19.res.toState (t28.res.toState u2)).getReg .x10 = BitVec.ofNat 64 (TA t3 1) := by
    change u2.getMem (u2.getReg .x8 + 96#64) >>> 19 ||| u2.getMem (u2.getReg .x8 + 104#64) <<< 45 = _
    rw [r2 _ (by decide), x8, o2 _ (by decide), o2 _ (by decide), show s.getMem (0x50000#64 + 96#64) = _ from n1.1, show s.getMem (0x50000#64 + 104#64) = _ from n1.2.1]
    exact (shr19 b1).1
  have c1 : (tSh19.res.toState (t28.res.toState u2)).getReg .x11 = BitVec.ofNat 64 (TA t3 1 / 2 ^ 64) := by
    change u2.getMem (u2.getReg .x8 + 104#64) >>> 19 = _
    rw [r2 _ (by decide), x8, o2 _ (by decide), show s.getMem (0x50000#64 + 104#64) = _ from n1.2.1]
    exact (shr19 b1).2
  have c2 : (tSh19.res.toState (t28.res.toState u2)).getReg .x12 = BitVec.ofNat 64 HMSG_T := by
    change u2.getReg .x18 = _
    rw [r2 _ (by decide), x18]
  obtain ⟨u3, k3, y3, hk3, hy3, g3, p3, d1, d2, d3, r3, m3⟩ := div_run (tSh19.res.toState (t28.res.toState u2)) rfl (x := TA t3 1) (TA_lt hlv.pair.fit) c0 c1 c2
  have z3 : u3.getReg .x3 = 0x1000#64 := (r3 _ (by decide)).trans ((r2 .x3 (by decide)).trans x3_1)
  have z4 : u3.getReg .x4 = 0x1000000#64 := (r3 _ (by decide)).trans ((r2 .x4 (by decide)).trans x4_1)
  have z2 : u3.getReg .x2 = s.getReg .x2 := (r3 _ (by decide)).trans ((r2 .x2 (by decide)).trans x2)
  replace m3 : ∀ a, u3.getMem a = u2.getMem a := m3
  replace p3 : u3.pc = mP 32 := p3.trans (by simp [Result.toState_getReg, tSh19.res, t28.res, RegFile.get, E.eval]; decide)
  generalize tSh19.res.toState (t28.res.toState u2) = v3 at *
  -- its results, first table
  have s4 : Steps signImage u3 8 8 (t36.res.toState u3) := m_steps 32 8 t36 (by decide) u3 p3 (by
    simp only [Result.obligs, t36.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, z3]; decide)
  have m4 : ∀ a, (t36.res.toState u3).getMem a = if a = u3.getReg .x3 + 936#64 then u3.getReg .x11 else if a = u3.getReg .x3 + 928#64 then u3.getReg .x10 else
      if a = u3.getReg .x3 + 904#64 then u3.getReg .x12 else u3.getMem a := fun a => rfl
  rw [z3] at m4
  have e4 : (t36.res.toState u3).getReg .x2 = s.getReg .x2 := z2
  have e43 : (t36.res.toState u3).getReg .x3 = 0x1000#64 := z3
  have e44 : (t36.res.toState u3).getReg .x4 = 0x1000000#64 := z4
  have o4 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat → (t36.res.toState u3).getMem a = s.getMem a := fun a ha => by
    rw [m4, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m3, o2 a ha]
  have top4 : TopAt (t36.res.toState u3) t3 := by
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [m4]
    · exact (m3 _).trans ((m2 _).trans a3)
    · exact d3
    · exact (m3 _).trans ((m2 _).trans a1)
    · exact (m3 _).trans ((m2 _).trans a2)
    · exact d1
    · exact d2
  obtain ⟨u5, k5, y5, hk5, hy5, g5, ⟨p5, r5, m5⟩, dp1, a5⟩ := buildDp_spec11 codeAt_SG_build_dp0_only (t36.res.toState u3) rfl 1 (by decide)
    (fun a h1 h2 => by rw [show dpA 1 = 0x10000 from rfl] at h1 h2; rw [o4 a (by omega), hz a (by omega) (by omega)]) rfl rfl rfl rfl
  replace p5 : u5.pc = mP 40 := p5.trans (by simp [Result.toState_getReg, t36.res, RegFile.get, E.eval]; decide)
  generalize t36.res.toState u3 = v4 at *
  simp only [MemEqOutside, show dpA 1 = 0x10000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m5
  -- second table
  have s6 : Steps signImage u5 4 4 (t44.res.toState u5) := m_steps 40 4 t44 (by decide) u5 p5 trivial
  have m6 : ∀ a, (t44.res.toState u5).getMem a = u5.getMem a := fun a => rfl
  have e6 : (t44.res.toState u5).getReg .x2 = s.getReg .x2 := (r5 .x2 (by decide)).trans e4
  have e63 : (t44.res.toState u5).getReg .x3 = 0x1000#64 := (r5 .x3 (by decide)).trans e43
  have e64 : (t44.res.toState u5).getReg .x4 = 0x1000000#64 := (r5 .x4 (by decide)).trans e44
  obtain ⟨u7, k7, y7, hk7, hy7, g7, ⟨p7, r7, m7⟩, dp0⟩ := buildDp_spec codeAt_SG_build_dp0_only (t44.res.toState u5) rfl 0 (by decide)
    (fun a h1 h2 => by rw [show dpA 0 = 0x28000 from rfl] at h1 h2; rw [m6, m5 a (by omega), o4 a (by omega), hz a (by omega) (by omega)]) rfl a5 rfl rfl
  replace p7 : u7.pc = mP 44 := p7.trans (by simp [Result.toState_getReg, t44.res, RegFile.get, E.eval]; decide)
  have e7 : u7.getReg .x2 = s.getReg .x2 := (r7 .x2 (by decide)).trans e6
  have e73 : u7.getReg .x3 = 0x1000#64 := (r7 .x3 (by decide)).trans e63
  have e74 : u7.getReg .x4 = 0x1000000#64 := (r7 .x4 (by decide)).trans e64
  generalize t44.res.toState u5 = v6 at *
  simp only [MemEqOutside, show dpA 0 = 0x28000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m7
  have o7 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat ∧ a.toNat < 0x10000 ∨ 0x40000 ≤ a.toNat → u7.getMem a = s.getMem a := fun a ha => by
    rw [m7 a (by omega), m6, m5 a (by omega), o4 a (by omega)]
  have q7 : ∀ a : Word, a.toNat < 0x10000 → u7.getMem a = v4.getMem a := fun a ha => by rw [m7 a (by omega), m6, m5 a (by omega)]
  have hMS : RO_MS = 0xffe7f0 := rfl
  have fx7 : Fixed u7 seed msg t3 := by
    refine ⟨⟨(o7 _ (by decide)).trans hsd.1, (o7 _ (by decide)).trans hsd.2⟩, fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi),
      fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi), fun k hk i hi => ?_, hlv.frame fun a ha => o7 a (by omega), fun l hl => ?_, ?_,
      ⟨fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r0 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r1 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r14 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.mid i hi)⟩⟩
    · have := htb k hk i hi
      rw [bv_ofNat_add] at this ⊢
      exact (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans this
    · have dp1' : DpInMem u7 (dpA 1) (htW 1) (htV 1) := fun k hk x hx => by
        have hx' : x ≤ 400 := hx
        rw [m7 _ (by rw [show dpA 1 = 0x10000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega), m6]; exact dp1 k hk x hx
      interval_cases l
      exacts [dp0, dp1', dp0, dpInMem_mono dp1' (by decide)]
    · exact ⟨(q7 _ (by decide)).trans top4.1, (q7 _ (by decide)).trans top4.2.1, ⟨(q7 _ (by decide)).trans top4.2.2.1.1, (q7 _ (by decide)).trans top4.2.2.1.2⟩,
        ⟨(q7 _ (by decide)).trans top4.2.2.2.1, (q7 _ (by decide)).trans top4.2.2.2.2⟩⟩
  have pr7 : SkPrfInMem u7 prf := ⟨(o7 _ (by decide)).trans hpr.1, (o7 _ (by decide)).trans hpr.2⟩
  -- the salt query setup (`44..51` + `copy_msg` + `52`)
  have s8 : Steps signImage u7 8 8 (t49.res.toState u7) := m_steps_na 44 8 t49 (by decide) u7 p7 (by
    simp [Result.obligs, t49.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e73, accessValid, rangeValid, MEMORY_BYTES])
  set u8 := t49.res.toState u7 with hu8
  have p8 : u8.pc = mP 164 := rfl
  have x1_8 : u8.getReg .x1 = mP 52 := rfl
  have r8 : RegsPreserved [.x1, .x5, .x6, .x7] u7 u8 := SymState.regsPreserved rfl u7 _
  have m8 : MemEqOutside [(0x1000, 0x1040)] u7 u8 := SymState.memEqOutside u7 _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t49.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval, E.eval, e73] at h0
  have u8_0 : u8.getMem 0x1000#64 = 2#64 := by simp [hu8, Result.toState_getMem, memEval, t49.res, Addr.eval, E.eval, e73]
  have u8_8 : u8.getMem 0x1008#64 = prf.extractLsb' 0 64 := by simp [hu8, Result.toState_getMem, memEval, t49.res, Addr.eval, E.eval, e73]; exact pr7.1
  have u8_16 : u8.getMem 0x1010#64 = prf.extractLsb' 64 64 := by simp [hu8, Result.toState_getMem, memEval, t49.res, Addr.eval, E.eval, e73]; exact pr7.2
  have u8_56 : u8.getMem 0x1038#64 = 0#64 := by simp [hu8, Result.toState_getMem, memEval, t49.res, Addr.eval, E.eval, e73]
  have ms8 : MsgInMem u8 msg := fun i hi => (m8 _ (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (fx7.ms i hi)
  obtain ⟨u9, s9, p9, hm9, r9, m9⟩ := copy_msg_run u8 p8 ((r8 .x3 (by decide)).trans e73) msg ms8
  have p9' : u9.pc = mP 52 := p9.trans (by rw [x1_8]; decide)
  have s10 : Steps signImage u9 1 1 (t52.res.toState u9) := m_steps 52 1 t52 (by decide) u9 p9' trivial
  set u10 := t52.res.toState u9 with hu10
  have r10 : RegsPreserved [.x1] u9 u10 := SymState.regsPreserved rfl u9 _
  have m10 : ∀ a, u10.getMem a = u9.getMem a := fun _ => rfl
  have mAll : MemEqOutside [(0x1000, 0x1040)] u7 u10 := fun a ha => by
    rw [m10, m9 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; omega), m8 a ha]
  refine ⟨u10, _, _, ?_, ?_, ((((((((((s1.trans g1).trans s2).trans s3).trans g3).trans s4).trans g5).trans s6).trans g7).trans s8).trans s9).trans s10,
    rfl, rfl, (r10 .x2 (by decide)).trans ((r9 .x2 (by decide)).trans ((r8 .x2 (by decide)).trans e7)),
    (r10 .x3 (by decide)).trans ((r9 .x3 (by decide)).trans ((r8 .x3 (by decide)).trans e73)),
    (r10 .x4 (by decide)).trans ((r9 .x4 (by decide)).trans ((r8 .x4 (by decide)).trans e74)),
    ?_, fx7.frame fun a ha => mAll a ?_, fun a h1 h2 => (mAll a ?_).trans (o7 a (by omega))⟩
  · omega
  · omega
  · intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [m10, m9 _ (by decide)]; exact u8_0
    · rw [m10, m9 _ (by decide)]; exact u8_8
    · rw [m10, m9 _ (by decide)]; exact u8_16
    · rw [m10]; exact hm9 0 (by decide)
    · rw [m10]; exact hm9 1 (by decide)
    · rw [m10]; exact hm9 2 (by decide)
    · rw [m10]; exact hm9 3 (by decide)
    · rw [m10, m9 _ (by decide)]; exact u8_56
  · unfold Prot at ha; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

/-- **Salt**: from the `hash64_go` call to the first digest. -/
theorem salt0_run (s : MachineState) (hpc : s.pc = SG_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12)) (hx1 : s.getReg .x1 = mP 53)
    {seed prf : BitVec 128} {msg : Message} {t3 : Scheme.Top}
    (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (h3 : s.getReg .x3 = 0x1000#64) (h4 : s.getReg .x4 = 0x1000000#64)
    (hw : ∀ j < 8, s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = prfMsgW prf msg j)
    (hf : Fixed s seed msg t3) (hz : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → s.getMem a = 0) :
    SimRun signImage s (hQuery (wirePrfMsg prf msg)) 29 (fun t a c => c.cycles ≤ 158 ∧ Head t seed msg t3 (rOfAns a) M_FTS 0 0 [] []) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_R0 = 0xffe4f0 := rfl
  have hgo := hash64Go_spec codeAt_SG_hash_merge_m s hpc h3 (prfMsgW prf msg) hw
  rw [mkQuery_prfMsgW] at hgo
  refine hgo.then_steps_var (M := 23) ?_
  rintro z ans c1 ⟨hzp, _, _, _, z12, hw0, hw1, _, _, hzr, hwo, rfl⟩ _
  rw [hx1] at hzp
  replace hzp : z.pc = mP 53 := hzp.trans (by decide)
  have z2 : z.getReg .x2 = BitVec.ofNat 64 RO_R0 := (hzr .x2 (by decide)).trans h2
  have z3 : z.getReg .x3 = 0x1000#64 := (hzr .x3 (by decide)).trans h3
  have z4 : z.getReg .x4 = 0x1000000#64 := (hzr .x4 (by decide)).trans h4
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hwo
  have fz := hf.frame (t := z) fun a ha => hwo a (by unfold Prot at ha; omega)
  have s1 : Steps signImage z 10 10 (t70.res.toState z) := m_steps 53 10 t70 (by decide) z hzp (by
    simp only [Result.obligs, t70.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, z12]; decide)
  have e0 : (rOfAns ans).toNat = ans.toNat % 2 ^ 97 := by simp [rOfAns, R_BITS, BitVec.extractLsb'_toNat]
  have g8 : (t70.res.toState z).getReg .x8 = BitVec.ofNat 64 ((rOfAns ans).toNat % 2 ^ 64) := by
    change z.getMem (z.getReg .x12) = _
    rw [z12]; refine hw0.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]; omega
  have g9 : (t70.res.toState z).getReg .x9 = BitVec.ofNat 64 ((rOfAns ans).toNat / 2 ^ 64) := by
    change (z.getMem (z.getReg .x12 + 8#64) <<< 31) >>> 31 = _
    rw [z12, hw1]; refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  have g21 : (t70.res.toState z).getReg .x21 = 0x1380#64 := by
    show z.getReg .x12 + 832#64 = _
    rw [z12]; rfl
  have g22 : (t70.res.toState z).getReg .x22 = z.getMem 4992#64 := by
    show z.getMem (z.getReg .x12 + 832#64) = _
    rw [z12]; rfl
  have g23 : (t70.res.toState z).getReg .x23 = z.getMem 5000#64 := by
    show z.getMem (z.getReg .x12 + 840#64) = _
    rw [z12]; rfl
  have rg1 : ∀ t, (∀ r, r ∉ [Reg.x1, Reg.x5, Reg.x6] → t.getReg r = (t70.res.toState z).getReg r) → Regs t t3 (rOfAns ans) 0 0 := fun t ht =>
    ⟨(ht _ (by decide)).trans z2, (ht _ (by decide)).trans z3, (ht _ (by decide)).trans z4, (ht _ (by decide)).trans g8, (ht _ (by decide)).trans g9, ht _ (by decide), ht _ (by decide), ht _ (by decide), (ht _ (by decide)).trans g21,
      ((ht _ (by decide)).trans g22).trans fz.top.1, ((ht _ (by decide)).trans g23).trans fz.top.2.1⟩
  obtain ⟨t, s2, p2, b2, r2, m2⟩ := prep_run (t70.res.toState z) rfl z3 msg fz.ms
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  have m2' : ∀ a : Word, a.toNat < 0x1000 ∨ 0x1040 ≤ a.toNat → t.getMem a = z.getMem a := m2
  have hz' : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = 0 := fun a h1 h2 => by rw [m2' a (by omega), hwo a (by omega), hz a h1 h2]
  refine ⟨_, _, t, ?_, s1.trans s2, ?_, ?_⟩
  · decide
  · change 5 + ORACLE_QUERY_RISCV_CYCLES + (10 + 13) ≤ 158
    unfold ORACLE_QUERY_RISCV_CYCLES; decide
  · rw [Head, if_neg (by decide)]
    refine ⟨p2, ⟨fz.frame fun a ha => m2' a (by unfold Prot at ha; omega), fun i hi => ?_, fun i hi => ?_, rg1 t r2⟩, b2⟩
    · rw [hz' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; simp [f3]
    · rw [hz' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; simp [f2]

end ShrincsGolfCandidate.S2769.Machine.SgTop
