import ShrincsGolfCandidate.Match.Machine.HtSignBlk
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeLeaf

/-! # the sibling leaf of a layer, words 28 to 87 of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Registers that a part of a round may change while `LR` holds. -/
def pClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19, .x26]

theorem LR.keep {s t : MachineState} {F l i H : Nat} {p : HTPos} (h : LR s F l i H p) (hr : RegsPreserved pClob s t) : LR t F l i H p :=
  ⟨(hr _ (by decide)).trans h.x2, (hr _ (by decide)).trans h.x20, (hr _ (by decide)).trans h.x21, (hr _ (by decide)).trans h.x22, (hr _ (by decide)).trans h.x23,
    (hr _ (by decide)).trans h.x25, (hr _ (by decide)).trans h.x27⟩

theorem leaf_lt (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < 1024 := lt_of_lt_of_le (pos_nums p hl).1 (by interval_cases l <;> decide)

theorem Env.same {s t : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} (h : Env s seed t3 gd) (hm : ∀ a, t.getMem a = s.getMem a) : Env t seed t3 gd :=
  h.frame (rs := []) (fun a _ => hm a) (by simp)

theorem Env.mt {s : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} (h : Env s seed t3 gd) {l : Nat} (hl : l < 4) :
    MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := metaV hl (meta_of_ro h.ro hl)

section
variable {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {F l H : Nat}

/-- Words 28 to 53, with `leaf_pos`. -/
theorem start_run {s : MachineState} (hl : l < 4) (hpc : s.pc = hsP 15) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (henv : Env s seed t3 gd) :
    ∃ t, Steps signImage s 30 30 t ∧ t.pc = (if l = 3 then hsP 38 else hsP 131) ∧ LR t F l l 0x100000 gd.pos ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨hlf, hsh, _⟩ := pos_nums gd.pos hl
  obtain ⟨t1, s1, p1, v1, v10, v11, v21, v22, v27, r1, m1⟩ := b1_run hl hpc hgp htp h20 (henv.mt hl) henv.gd
  obtain ⟨t2, s2, v10', v11', p2, r2, m2⟩ := leafPos_spec codeAt_SG_leaf_pos t1 p1 l _ hl hlf v10 v11
  rw [v1, ret_hsP (by decide)] at p2
  have m2' : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a (by simp)).trans (m1 a)
  obtain ⟨t3, s3, p3, v23, v24, v25, r3, m3⟩ := b2_run hl p2 (by rw [r2 _ (by decide), r1 _ (by decide), h20]) ((r2 _ (by decide)).trans v27) ((henv.same m2').mt hl) hsh v10' v11'
  refine ⟨t3, (s1.trans s2).trans s3, p3, ⟨?_, ?_, ?_, ?_, v23, v25, ?_⟩, (r1.trans r2 (c := allClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide), fun a => (m3 a).trans (m2' a)⟩
  · rw [r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), h2]
  · rw [r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), h20]
  · rw [r3 _ (by decide), r2 _ (by decide), v21]
  · rw [r3 _ (by decide), r2 _ (by decide), v22]
  · rw [r3 _ (by decide), r2 _ (by decide), v27]

/-- `hs_coefs`: the coefficients of the group of the leaf, to `dst`. -/
def coR (F d : Nat) : List (Nat × Nat) := [(0x1000, 0x1040), (0x4000, 0x40a0), (d, d + 296), (F - 80, F)]

theorem coef_run {t : MachineState} {i : Nat} {dst : Word} (hi : i < 1000) (hF : Fr F) (hl : l < 4) (hd : CBuf dst) (h : LR t F l l H gd.pos) (henv : Env t seed t3 gd) (hpc : t.pc = SG_PC_hs_coefs)
    (hgp : t.getReg .x3 = 0x1000#64) (h1 : t.getReg .x1 = hsP i) (h14 : t.getReg .x14 = dst) :
    SimRun signImage t (coefsM seed l (htTree l gd.pos.nat) (gd.pos.leafAt l / 4)) 32005 (fun u cs c =>
      u.pc = hsP i ∧ RegsPreserved callerClob t u ∧ MemEqOutside (coR F dst.toNat) t u ∧ CoefAt u dst cs ∧ Cost c 32005 5) := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hlfN := (pos_nums gd.pos hl).1
  obtain ⟨t1, s1, p1, v10, v11, v12, v13, r1, m1⟩ := b8_run hpc hl (leaf_lt gd.pos hl) h.x20 h.x21 h.x22 h.x27 (henv.mt hl)
  have x2 : (t1.getReg .x2).toNat = F := by rw [r1 _ (by decide), h.x2, bv_ofNat_toNat_of_lt (by omega)]
  refine srun s1 ((coefs_spec fieldSG t1 p1 seed l _ _ dst hl (by unfold nGrps; omega) hd (by unfold StackOK MEMORY_BYTES; rw [x2]; omega) ((r1 .x3 (by decide)).trans hgp) (henv.same m1).seed
    v10 v11 v12 v13 ((r1 _ (by decide)).trans h14)).conseq le_rfl ?_) (by omega)
  rintro u cs c ⟨⟨pu, ru, mu⟩, hcs, _, hc⟩ _
  rw [r1 _ (by decide), h1, ret_hsP hi] at pu
  rw [stk, x2] at mu
  exact ⟨pu, r1.trans ru (by decide) (fun _ h => h), fun a ha => (mu a ha).trans (m1 a), hcs, cost_mono (cost_pre hc) (by omega) le_rfl⟩

/-- `hs_leaf` part 2 (`SG_PC_hs_leaf + 20`), with `ht_leaf`. -/
theorem leaf_run {t : MachineState} {co : List Nat} (hF : Fr F) (hl3 : l < 3) (h2 : t.getReg .x2 = BitVec.ofNat 64 (F - 16))
    (h20 : t.getReg .x20 = BitVec.ofNat 64 l) (h21 : t.getReg .x21 = BitVec.ofNat 64 (htTree l gd.pos.nat))
    (h22 : t.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt l)) (h27 : t.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (henv : Env t seed t3 gd) (hpc : t.pc = SG_PC_hs_leaf + 20#64) (hgp : t.getReg .x3 = 0x1000#64)
    (hra : t.getMem (BitVec.ofNat 64 (F - 16)) = hsP 59) (hcs : CoefAt t 0x4700#64 co) :
    SimRun signImage t (htLeafM l (htTree l gd.pos.nat) (gd.pos.leafAt l ^^^ 1) co []) 41112 (fun u r c =>
      u.pc = hsP 59 ∧ u.getReg .x2 = BitVec.ofNat 64 F ∧ RegsPreserved (.x2 :: callerClob) t u ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (F - 160, F)] t u ∧ NodeRegs u .x10 .x11 .x12 r.1 ∧ InMerkle r.1 ∧
        Cost c 48512 (htL l * (htW l - 1) + 2)) := by
  have hl : l < 4 := by omega
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hxN : gd.pos.leafAt l ^^^ 1 < htN l := (sib_ok l (by omega) _ (pos_nums gd.pos hl).1).2.1
  obtain ⟨t1, s1, p1, v1, v2, v10, v11, v12, v13, v14, v15, v16, r1, m1⟩ :=
    hl2_run hpc hl (leaf_lt gd.pos hl) hf8 (by omega) (by omega) h2 h20 h21 h22 h27 (henv.mt hl) hra
  have x2 : (t1.getReg .x2).toNat = F := by rw [v2, bv_ofNat_toNat_of_lt (by omega)]
  refine srun s1 ((htLeaf_spec treeAt_SG t1 p1 l _ _ co [] 0x4700#64 0 hl hxN (Or.inr (Or.inr rfl)) (coef_frame (a := 0x4700) (rs := []) (fun a _ => m1 a) hcs (by decide) (by simp))
    (fun c => by simp; interval_cases l <;> decide) (Or.inl rfl) (by unfold StackOK MEMORY_BYTES; rw [x2]; omega) ((r1 .x3 (by decide)).trans hgp) v10 v11 v12 v13 v14 v15 v16).conseq le_rfl ?_) (by omega)
  rintro u r c ⟨⟨pu, ru, mu⟩, hn, hr, _, hc⟩ _
  rw [v1, ret_hsP (by decide)] at pu
  simp only [if_true, stk, x2] at mu
  exact ⟨pu, (ru _ (by decide)).trans v2, r1.trans ru (by decide) (by decide), fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [mu a (by rng; omega), m1], hn, hr, cost_mono (cost_pre hc) (by omega) (by omega)⟩

theorem node_val {nd : Node} (h : InMerkle nd) : (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := by
  simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  simp only [InMerkle, MERKLE_RADIX, HI_A] at h
  omega

theorem cT_bd (hl : l < 4) : 0 < htCarryT l ∧ htCarryT l < 2 ^ 63 := by interval_cases l <;> decide

/-- Words 75 to 87, with the division. -/
theorem carry_run {t : MachineState} {up : Pre} (hF : Fr F) (hl : l < 4) (h : LR t F l l (topH l) gd.pos) (henv : Env t seed t3 gd) (hpc : t.pc = hsP 59) (hgp : t.getReg .x3 = 0x1000#64) (hn : NodeRegs t .x10 .x11 .x12 up.nd)
    (hr : InMerkle up.nd) (hlf : up.lf = gd.pos.leafAt l ^^^ 1) (hco : l < 3 → CoefAt t 0x4700#64 up.coefs) :
    ∃ u k c, k ≤ 700 ∧ c ≤ 700 ∧ Steps signImage t k c u ∧ u.pc = (if l = 0 then hsP 110 else hsP 70) ∧ Sib u gd.pos F l up ∧ u.getReg .x8 = BitVec.ofNat 64 (auth0Strip l up.nd).2 ∧
      RegsPreserved pClob t u ∧ MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (F + 168, F + 192)] t u := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  obtain ⟨cT0, cT1⟩ := cT_bd hl
  obtain ⟨t1, s1, p1, n1, r1, m1⟩ := b6_run hpc hF.f8 (by omega) h.x2 hn
  have mv : MetaV t1 (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := (henv.frame m1 (by
    have hR : RO_R0 = 0xffe4f0 ∨ True := Or.inr trivial
    rng; unfold Free; simp only; omega)).mt hl
  obtain ⟨t2, s2, p2, v1, v12, r2, m2⟩ := b6a_run p1 hl ((r1 _ (by decide)).trans h.x27) mv
  obtain ⟨t3, k, c, hk, hc, s3, p3, v10, v11, w12, r3, m3⟩ := S2769.Machine.divmod128_64_spec codeAt_SG_divmod_128_64 t2 p2 (nodeLo0 up.nd) (nodeLo1 up.nd) (htCarryT l) cT0 cT1
    (by rw [r2 _ (by decide), r1 _ (by decide), hn.1]) (by rw [r2 _ (by decide), r1 _ (by decide), hn.2.1]) v12
  rw [v1, ret_hsP (by decide)] at p3
  rw [node_val hr] at v10 v11 w12
  have R3 : RegsPreserved pClob t t3 := (r1.trans r2 (c := pClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  obtain ⟨t4, s4, p4, v8, c0, c1, r4, m4⟩ := b7_run p3 ((R3 .x3 (by decide)).trans hgp) hl (h.keep R3).x20
  have R : RegsPreserved pClob t t4 := R3.trans r4 (fun _ h => h) (by decide)
  have M : MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (F + 168, F + 192)] t t4 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m4 a (by rng; omega), m3, m2, m1 a (by rng; omega)]
  have e16 : ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * l) := by
    rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
  refine ⟨t4, _, _, ?_, ?_, ((s1.trans s2).trans s3).trans s4, p4, ⟨h.keep R, hlf, hr, ?_, fun h3 => coef_frame (a := 0x4700) M (hco h3) (by decide) (by rng; omega), ⟨?_, ?_⟩⟩, ?_, R, M⟩
  · omega
  · omega
  · exact node_frame m4 (node_frame (rs := []) (fun a _ => (m3 a).trans (m2 a)) n1 (by omega) (by simp)) (by omega) (by rng; omega)
  · rw [e16, c0, v10]
    apply BitVec.eq_of_toNat_eq; simp [auth0Strip]
  · rw [e16, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, c1, v11]; rfl
  · rw [v8, w12]; rfl
end

theorem sib_spec : SibSpec := by
  intro s seed t3 gd F l hF hl0 hl hpc hgp htp h2 h20 henv
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hlfN := (pos_nums gd.pos hl).1
  obtain ⟨hsb, hxN, hsx⟩ := sib_ok l hl _ hlfN
  obtain ⟨t1, s1, p1, lr1, r1, m1⟩ := start_run hl hpc hgp htp h2 h20 henv
  have E1 := henv.same m1
  have idp : ∀ r ∈ pClob, r ∈ allClob := by decide
  unfold sibM sibBl sibR
  by_cases h3 : l = 3
  · subst h3
    rw [if_pos rfl] at p1
    simp only [if_true]
    have hL := E1.top.leaves
    have n1 : NodeAt t1 (BitVec.ofNat 64 (0x50000 + 32 * (lfN 3 (gd.pos.leafAt 3) ^^^ 1))) (t3.nds.getD (gd.pos.leafAt 3 ^^^ 1) 0) := by
      have := hL.mem _ hxN
      rw [← hsx, BitVec.ofNat_add]; exact this
    have n2 : InMerkle (t3.nds.getD (gd.pos.leafAt 3 ^^^ 1) 0) := by
      rw [List.getD_eq_getElem _ _ (by rw [hL.len]; exact hxN)]; exact hL.lt _ (List.getElem_mem _)
    have n3 : lfN 3 (gd.pos.leafAt 3) < 2048 := lt_of_lt_of_le (lfN_lt 3 hl _ hlfN).1 (by decide)
    have ha : (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0 = t3.nds.getD (gd.pos.leafAt 3 ^^^ 1) 0 := by rw [authPath, hsb]; rfl
    rw [← ha] at n1 n2
    generalize (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0 = nd at *
    obtain ⟨t2, s2, p2, nr, v25, r2, m2⟩ := b3_run p1 n3 lr1.x23 n1
    have lr2 : LR t2 F 3 3 (topH 3) gd.pos := ⟨(r2 _ (by decide)).trans lr1.x2, (r2 _ (by decide)).trans lr1.x20, (r2 _ (by decide)).trans lr1.x21, (r2 _ (by decide)).trans lr1.x22,
      (r2 _ (by decide)).trans lr1.x23, v25, (r2 _ (by decide)).trans lr1.x27⟩
    obtain ⟨u, k, c, hk, hc, s3, p3, sb, v8, r3, m3⟩ := carry_run (up := ⟨gd.pos.leafAt 3 ^^^ 1, [], nd⟩) hF hl lr2 (E1.same m2) p2 ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)) nr n2 rfl (fun h => absurd h (by decide))
    refine sdone ((s1.trans s2).trans s3) ⟨p3, sb, v8, fun _ => rfl, (r1.trans r2 (c := allClob) (fun _ h => h) (by decide)).trans r3 (fun _ h => h) idp, fun a ha => ?_, cost_mono (cost_st _ _) (by omega) le_rfl⟩ (by omega)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m3 a (by rng; omega), m2, m1]
  · have hl3 : l < 3 := by omega
    rw [if_neg h3] at p1
    simp only [if_neg h3]
    have eH : topH l = 0x100000 := if_neg h3
    obtain ⟨ta, sa, pa, rA, ma⟩ := bL_run p1 hl lr1.x20
    rw [if_neg (by omega)] at pa
    obtain ⟨tb, sb, pb, rJ, mb⟩ := bJ_run pa
    obtain ⟨t2a, s2a, p2a, v1a, r2a, m2a⟩ := b4_run pb
    obtain ⟨t2, s2b, p2, v1, v2, v14, hra2, r2b, m2b⟩ := hl1_run p2a hF.f8 (by omega) (by omega)
      ((r2a _ (by decide)).trans ((rJ _ (by simp)).trans ((rA _ (by simp)).trans lr1.x2)))
    rw [v1a] at hra2
    have r2 : RegsPreserved [.x1, .x2, .x14] t1 t2 := fun r hr =>
      (r2b r hr).trans ((r2a r (by revert hr; cases r <;> decide)).trans ((rJ r (by simp)).trans (rA r (by simp))))
    have m2 : MemEqOutside [(F - 16, F - 8)] t1 t2 := fun a ha => by
      rw [m2b a ha, m2a, mb, ma]
    have E2 := E1.frame m2 (by rng; unfold Free; simp only; omega)
    have gp2 : t2.getReg .x3 = 0x1000#64 := (r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)
    have t2_20 : t2.getReg .x20 = BitVec.ofNat 64 l := (r2 _ (by decide)).trans lr1.x20
    have t2_21 : t2.getReg .x21 = BitVec.ofNat 64 (htTree l gd.pos.nat) := (r2 _ (by decide)).trans lr1.x21
    have t2_22 : t2.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt l) := (r2 _ (by decide)).trans lr1.x22
    have t2_27 : t2.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l) := (r2 _ (by decide)).trans lr1.x27
    obtain ⟨t3, s3, p3, c10, c11, c12, c13, r3, m3⟩ := b8_run p2 hl (leaf_lt gd.pos hl) t2_20 t2_21 t2_22 t2_27 (E2.mt hl)
    have hf8 := hF.f8
    have x2t3 : (t3.getReg .x2).toNat = F - 16 := by rw [r3 _ (by decide), v2, bv_ofNat_toNat_of_lt (by omega)]
    have C := coefs_spec fieldSG t3 p3 seed l _ _ 0x4700#64 hl (by unfold nGrps; omega) (Or.inr (Or.inr rfl))
      (by unfold StackOK MEMORY_BYTES; rw [x2t3]; omega) ((r3 .x3 (by decide)).trans gp2) (E2.same m3).seed c10 c11 c12 c13 ((r3 _ (by decide)).trans v14)
    refine srun ((((s1.trans sa).trans sb).trans (s2a.trans s2b)).trans s3) (m := 82000) (sbind (m₂ := 49000) C ?_ (by decide)) (by decide)
    rintro t4 co c4 ⟨⟨p4, r4, m4⟩, hco, -, k4⟩
    rw [r3 _ (by decide), v1, show (SG_PC_hs_leaf + 20#64) &&& ~~~1#64 = SG_PC_hs_leaf + 20#64 by decide] at p4
    rw [stk, x2t3, show (0x4700#64 : Word).toNat = 0x4700 from rfl] at m4
    have E4 := (E2.same m3).frame m4 (by rng; unfold Free; simp only; omega)
    have r34 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (fun _ h => h)
    have hra4 : t4.getMem (BitVec.ofNat 64 (F - 16)) = hsP 59 := by
      rw [m4 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; rng; omega), m3, hra2]
    refine sbind (m₂ := 1000) (leaf_run hF hl3 ((r34 _ (by decide)).trans v2) ((r34 _ (by decide)).trans t2_20)
      ((r34 _ (by decide)).trans t2_21) ((r34 _ (by decide)).trans t2_22) ((r34 _ (by decide)).trans t2_27) E4 p4
      ((r34 .x3 (by decide)).trans gp2) hra4 hco) ?_ (by decide)
    rintro t5 ⟨nd, mid⟩ c5 ⟨p5, t5_2, r5, m5, n5, q5, k5⟩
    have E5 := E4.frame m5 (by rng; unfold Free; simp only; omega)
    have lr5 : LR t5 F l l (topH l) gd.pos := by
      rw [eH]
      exact ⟨t5_2, (r5 _ (by decide)).trans ((r34 _ (by decide)).trans t2_20),
        (r5 _ (by decide)).trans ((r34 _ (by decide)).trans t2_21),
        (r5 _ (by decide)).trans ((r34 _ (by decide)).trans t2_22),
        (r5 _ (by decide)).trans ((r34 _ (by decide)).trans ((r2 _ (by decide)).trans lr1.x23)),
        (r5 _ (by decide)).trans ((r34 _ (by decide)).trans ((r2 _ (by decide)).trans lr1.x25)),
        (r5 _ (by decide)).trans ((r34 _ (by decide)).trans t2_27)⟩
    obtain ⟨u, k, c, hk, hc, s6, p6, sb, v8, r6, m6⟩ := carry_run (up := ⟨gd.pos.leafAt l ^^^ 1, co, nd⟩) hF hl lr5 E5 p5 ((r5 .x3 (by decide)).trans ((r34 .x3 (by decide)).trans gp2)) n5 q5 rfl
      (fun _ => coef_frame (a := 0x4700) m5 hco (by decide) (by rng; omega))
    have R : RegsPreserved allClob s u := by
      intro r hr
      by_cases h2r : r = .x2
      · subst h2r; rw [r6 .x2 (by decide), t5_2, h2.symm]
      · rw [r6 r (by revert hr; cases r <;> decide), r5 r (by revert hr h2r; cases r <;> decide),
          r34 r (by revert hr; cases r <;> decide), r2 r (by revert hr h2r; cases r <;> decide), r1 r hr]
    refine sdone s6 ⟨p6, sb, v8, fun h => absurd h h3, R, fun a ha => ?_, cost_mono (cost_add (cost_st _ _) (cost_add k4 (cost_add k5 (cost_st _ _)))) (by omega) (by omega)⟩ (by omega)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m6 a (by rng; omega), m5 a (by rng; omega), m4 a (by rng; omega), m3, m2 a (by rng; omega), m1]

/-- **Round 0**: the sibling leaf of layer 0 is read from `ADDR_AUTH0`, where `hs_pre0` put it. -/
theorem sib0_spec : Sib0Spec := by
  intro s seed t3 gd F up hF hpc hgp htp h2 h20 henv hlf hmer hnd hco
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  obtain ⟨t1, s1, p1, lr1, r1, m1⟩ := start_run (l := 0) (by decide) hpc hgp htp h2 h20 henv
  rw [if_neg (by decide)] at p1
  obtain ⟨ta, sa, pa, ra, ma⟩ := bL_run p1 (by decide) lr1.x20
  rw [if_pos rfl] at pa
  have mA : ∀ a, ta.getMem a = s.getMem a := fun a => (ma a).trans (m1 a)
  obtain ⟨t2, s2, p2, nr, r2, m2⟩ := bA_run (nd := up.nd) pa ((ra .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)) (node_frame (a := 0x1360) (rs := []) (fun a _ => mA a) hnd (by decide) (by simp))
  have mB : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (mA a)
  have rB : RegsPreserved pClob t1 t2 := ra.trans r2 (by decide) (by decide)
  have lr2 : LR t2 F 0 0 (topH 0) gd.pos := lr1.keep rB
  obtain ⟨u, k, c, hk, hc, s3, p3, sb, v8, r3, m3⟩ := carry_run hF (by decide) lr2 (henv.same mB) p2 ((rB .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)) nr hmer hlf
    (fun _ => coef_frame (a := 0x4700) (rs := []) (fun a _ => mB a) hco (by decide) (by simp))
  rw [if_pos rfl] at p3
  refine ⟨u, 30 + (1 + (4 + k)), 30 + (1 + (4 + c)), by omega, by omega, s1.trans (sa.trans (s2.trans s3)), p3, sb, v8,
    r1.trans (rB.trans r3 (c := pClob) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (by decide), fun a ha => ?_⟩
  unfold sib0R at ha
  rw [m3 a (by rngat ha; omega), mB]

end ShrincsGolfCandidate.S2769.Machine.HtS
