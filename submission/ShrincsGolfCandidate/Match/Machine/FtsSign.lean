import ShrincsGolfCandidate.Match.Machine.FtsSignTop

/-! # `bgs_sign`: the whole routine

`bgsSign_spec`: `BgsSpec` from the specs of `ms_search` (`MsUFSpec`: the few-time top offers its pairs to layer 0) and `bgs_build_owner`.
 -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

theorem eEnd15 : eEnd 15 = 46 := by decide
theorem sums : rF 12000 15 + 1000 ≤ 90000000 ∧ rK 15 + 1000 ≤ 90000000 ∧ rB ownB 15 + (mTop 4 + 74680) + 200 ≤ BG_BL := by decide +kernel
theorem hard_le : (ftsShape 4).hard ≤ 74680 ∧ (ftsShape 5).hard ≤ 74680 ∧ (ftsShape 6).hard ≤ 74680 := by decide +kernel
theorem log2_tab : ∀ u < 7, ∀ i < 128, 2 ^ u ≤ i → i < 2 * 2 ^ u → Nat.log2 i = u := by decide +kernel

theorem route_add {n o : Nat} : route n (2 ^ n + o) = route n o := by
  unfold route
  refine List.map_congr_left fun i hi => ?_
  have hi : i < n := by simpa using hi
  exact Nat.testBit_two_pow_add_gt hi o

/-- All that the routine writes. -/
abbrev outR (s : MachineState) (gd : GoodDigest) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1240, 0x1310), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.uLog), (0x4500, 0x4540),
    (ADDR_UB, ADDR_UB + 0xb8), (0x5c200, 0x5c600), (0xa0000, 0xb0000), (MS_STATE, MS_TAB_END), stk s 272]
/-- What it returns. -/
abbrev outV (t : MachineState) (gd : GoodDigest) (r : Option (FtsOut × List Nat)) : Prop :=
  match r with
  | none => t.getReg .x16 = 0#64
  | some (f, d0) => t.getReg .x16 = 1#64 ∧ NodeRegs t .x10 .x11 .x12 f.top.1 ∧ NodeRegs t .x13 .x14 .x15 f.top.2 ∧ FtsInMem t gd f ∧ WDigs t d0 (htL 0) ∧
      InMerkle f.top.1 ∧ InMerkle f.top.2

/-! ### What the search of the top reads besides its table and heap -/

theorem up0_frame {rs : List (Nat × Nat)} {s t : MachineState} {m : Word} (h : Up0At s m) (hm : MemEqOutside rs s t) (h2 : (t.getReg .x2).toNat ≤ m.toNat)
    (hd : ∀ n, m.toNat ≤ n ∨ 0x28000 ≤ n ∧ n < 0x40000 → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : Up0At t m := by
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  have hi := h.hi
  refine ⟨fun i hi' => ?_, h.al, h2, h.hi, fun k hk x hx => ?_⟩
  · have e : (m + BitVec.ofNat 64 (8 * i)).toNat = m.toNat + 8 * i := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    rw [← h.row i hi']
    exact hm _ (by rw [e]; exact hd _ (Or.inl (by omega)))
  · have hV : htV 0 = 444 := rfl
    have hA : dpA 0 = 0x28000 := rfl
    rw [← h.dp k hk x hx]
    rw [hA] at *
    exact getMem_frame hm (by omega) (hd _ (Or.inr ⟨by omega, by omega⟩))

theorem ubf_frame {rs : List (Nat × Nat)} {s t : MachineState} {tr lf cr : Nat} {m : Word} (h : UBFAt s tr lf cr m) (hm : MemEqOutside rs s t)
    (hd : ∀ n, 0x4900 ≤ n → n < 0x49b8 → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : UBFAt t tr lf cr m := by
  have hA : ADDR_UB = 0x4900 := rfl
  have q : ∀ k, k < 0xb8 → t.getMem (ubA k) = s.getMem (ubA k) := fun k hk => getMem_frame hm (by omega) (hd _ (by omega) (by omega))
  exact ⟨(q 0 (by decide)).trans h.hdr, (q 8 (by decide)).trans h.tree, (q 48 (by decide)).trans h.z0, (q 56 (by decide)).trans h.z1,
    (q 96 (by decide)).trans h.carry, (q 104 (by decide)).trans h.row, (q 112 (by decide)).trans h.offers, (q 120 (by decide)).trans h.refused,
    (q 144 (by decide)).trans h.state⟩

theorem wdigs_frame {rs : List (Nat × Nat)} {s t : MachineState} {ds : List Nat} (h : WDigs s ds (htL 0)) (hm : MemEqOutside rs s t)
    (hd : ∀ n, 0x1260 ≤ n → n < 0x1310 → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : WDigs t ds (htL 0) := fun c hc => by
  have hL : htL 0 ≤ 22 := by decide
  rw [← h c hc, show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add]
  exact getMem_frame hm (by omega) (hd _ (by omega) (by omega))

/-- Arguments of the search, from the state after the rounds. -/
theorem runI (u : MachineState) (hpc : u.pc = 0x28bc#64) (hgp : u.getReg .x3 = 0x1000#64) (gd : GoodDigest) (h8 : u.getReg .x8 = BitVec.ofNat 64 0xa8000) (h18 : u.getReg .x18 = BitVec.ofNat 64 (gd.owner 0))
    (h21 : u.getReg .x21 = BitVec.ofNat 64 gd.pos.U) (hL : u.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 gd.pos.uLog)
    (hp : u.getMem (BitVec.ofNat 64 0x10e0) = BitVec.ofNat 64 gd.pos.nat) :
    ∃ w, Steps signImage u 13 16 w ∧ w.pc = SG_PC_ms_search ∧ w.getReg .x1 = 0x28f0#64 ∧ w.getReg .x10 = BitVec.ofNat 64 (RO_MS + 640 * gd.pos.uLog) ∧
      w.getReg .x11 = BitVec.ofNat 64 (0xa8000 - 64 * 2 ^ gd.pos.uLog) ∧ w.getReg .x23 = BitVec.ofNat 64 (0xa8000 - 64 * 2 ^ gd.pos.uLog) ∧
      w.getReg .x12 = BitVec.ofNat 64 gd.pos.nat ∧ w.getReg .x18 = BitVec.ofNat 64 (2 ^ gd.pos.uLog + gd.owner 0) ∧
      RegsPreserved (.x18 :: .x23 :: .x24 :: callerClob) u w ∧ ∀ a, w.getMem a = u.getMem a := by
  have hU := uLog_mem gd.pos
  have eh : u.getReg .x8 - u.getReg .x21 <<< 6 = BitVec.ofNat 64 (0xa8000 - 64 * 2 ^ gd.pos.uLog) := by
    rw [h8, h21, HTPos.U]; rcases hU with h | h | h <;> rw [h] <;> decide
  have e1118 : (0x1000#64 : Word) + 280#64 = BitVec.ofNat 64 0x1118 := rfl
  have e10e0 : (0x1000#64 : Word) + 224#64 = BitVec.ofNat 64 0x10e0 := rfl
  refine ⟨_, symRun_sound bI (bsAt 42 13 (by decide)) u hpc (by simp only [Result.obligs, bI.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide), rfl, rfl, ?_, eh, eh, ?_, ?_, SymState.regsPreserved rfl u _, fun _ => rfl⟩
  · simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, bI.res, Addr.eval, memEval, hgp, e1118]
    rw [hL]; rcases hU with h | h | h <;> rw [h] <;> decide
  · simp only [Result.toState_getReg, RegFile.get, E.eval, bI.res, Addr.eval, memEval, hgp, e10e0]; exact hp
  · change u.getReg .x18 + u.getReg .x21 = _
    rw [h18, h21, bv_ofNat_add, Nat.add_comm]; rfl

theorem fitPair_val {t : Tr} {p : VT × VT} (h : FitPair t p) : InMerkle p.1.val ∧ InMerkle p.2.val := by
  cases t with
  | tip _ => exact h.elim
  | join _ _ a b => exact ⟨fit_val h.1, fit_val h.2⟩

theorem pos_nat_lt (p : HTPos) : p.nat < 2 ^ 40 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 992 := p.lf1.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 412 := p.lf3.isLt
  unfold HTPos.nat; omega
theorem cyc_eq {L : Nat} (h : L = 4 ∨ L = 5 ∨ L = 6) : msCyc L = msCyc 4 := by rcases h with rfl | rfl | rfl <;> rfl

theorem sum_fuel {A M1 M2 X : Nat} (h : A + 1000 ≤ 90000000) (hx : X + 200 ≤ BG_BL) : 16 + A + (16 + (M1 + M2 + X) + 120) ≤ 90000000 + M1 + M2 + BG_BL := by omega
theorem sum_cyc {A M1 M2 : Nat} (h : A + 1000 ≤ 90000000) : 16 + A + (M1 + M2 + 200) ≤ 90000000 + M1 + M2 := by omega
theorem sum_bl {A X : Nat} (h : A + X + 200 ≤ BG_BL) : 0 + A + X ≤ BG_BL := by omega

attribute [local irreducible] rF rK rB msCyc

theorem bgsSign_spec (hM : MsUFSpec) (hO : OwnerSpec 12000 ownB) : BgsSpec := by
  intro s seed gd sib m hpc hgp htp hro htab hgd hseed hub hup hsp hhi
  have hB : MS_TAB_END = 14495744 := rfl
  obtain ⟨e1, e2, e3⟩ : StackOK s 224 := ⟨hsp.1, by have := hsp.2.1; omega, hsp.2.2⟩
  have e4 : 0xe10000 + 272 ≤ (s.getReg .x2).toNat := by have := hsp.2.1; omega
  have e5 : (s.getReg .x2).toNat ≤ 0xffe7f0 := by unfold RO_R0 at hhi; omega
  have hM64 : MEMORY_BYTES < 2 ^ 64 := by decide
  have hMB : 0xfffa70 ≤ MEMORY_BYTES := by decide
  have hmlo := hup.lo
  have hmhi := hup.hi
  obtain ⟨t1, s1, p1, a2, a8, a9, a22, r1, m1, v1⟩ := runP s hpc ⟨e1, e2, e3⟩
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eqq : (s.getReg .x2).toNat - 80 = q := by omega
  rw [eqq] at a2 m1 v1
  rw [← hq] at m1
  have a2n : (t1.getReg .x2).toNat = q := by rw [a2]; exact bv_ofNat_toNat_of_lt (by omega)
  have near : ∀ n w, n + w < q ∨ q + 80 ≤ n → ∀ x ∈ [(q, q + 80)], n + w < x.1 ∨ x.2 ≤ n := fun n w h => by simpa using h
  have hlo : (0xffe7f0 : Nat) ≤ RODATA_LO := by decide
  have h2 := SimRun.steps_then s1 (allRounds hO (seed := seed) (gd := gd) 14 (by decide) t1 0xa0000 0xa8000 [] ⟨p1,
    ro_frame m1 (fun n hn => near n 0 (by omega)) hro, dig_frame m1 (fun n a b c => near n 0 (by omega)) hgd, seed_frame m1 (near 0x10 8 (by omega)) hseed, Or.inl rfl,
    ⟨by rw [a2n]; omega, by rw [a2n]; omega, by rw [a2n]; omega⟩, by rw [a2n]; omega, (r1 .x3 (by decide)).trans hgp, (r1 .x4 (by decide)).trans htp, a8, a9, a22⟩ (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨cr, hcr⟩ : ∃ cr, cr = (auth0Strip 0 sib).2 := ⟨_, rfl⟩
  rw [← hcr] at hub
  let fin := fun (x : List (Node × Node) × Node × List Node) (y : Option ((VT × VT) × BitVec 256)) =>
    y.map fun z => let o := openPair z.1 (route gd.pos.uLog (gd.owner 0)); ((⟨nodesOf z.1, x.2.1, x.2.2, o.1, o.2⟩ : FtsOut), (decodeHWotsTarget 0 cr z.2).getD [])
  have e : ftsOfferU fullUP seed gd sib = ftsRoundsM seed gd 15 [] >>= fun x => fin x <$> fullUP (upCtx (ftsCtx gd.pos.nat x.1) gd.pos.uLog 0 (htTree 0 gd.pos.nat)
      (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) gd.pos.uLog := by
    subst hcr
    rw [ftsOfferU]
    refine bind_congr fun x => ?_
    rcases x with ⟨tops, g, eds⟩
    rw [map_eq_bind_pure_comp]; rfl
  rw [e]
  have hown : gd.owner 0 < 2 ^ gd.pos.uLog := owner_lt gd (r := 0) (by decide)
  have hU := uLog_mem gd.pos
  have hpos : gd.pos.nat < 2 ^ 40 := pos_nat_lt gd.pos
  have htr : htTree 0 gd.pos.nat < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hlf : gd.pos.leafAt 0 < htN 0 := gd.pos.lf0.isLt
  have hcrT : cr < htCarryT 0 := by rw [hcr]; exact Nat.mod_lt _ (by decide)
  obtain ⟨L, hL⟩ : ∃ L, L = gd.pos.uLog := ⟨_, rfl⟩
  have hfull : full (ftsShape L) L = true := by rcases hU with h | h | h <;> rw [hL, h] <;> first | exact full_fts.1 | exact full_fts.2.1 | exact full_fts.2.2
  have hhard : (ftsShape L).hard ≤ 74680 := by rcases hU with h | h | h <;> rw [hL, h] <;> first | exact hard_le.1 | exact hard_le.2.1 | exact hard_le.2.2
  have htip : tip0 L = 2 ^ L := if_neg (by omega)
  have h64 : 16 ≤ 2 ^ L ∧ 2 ^ L ≤ 64 ∧ 2 ^ L % 16 = 0 := by rcases hU with h | h | h <;> rw [hL, h] <;> decide
  rw [← hL] at hown hU
  have h3 := h2.bind (ideal₂ := fun x => fin x <$> fullUP (upCtx (ftsCtx gd.pos.nat x.1) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr)
      (ftsShape gd.pos.uLog) gd.pos.uLog) (m₂ := 16 + (msCyc 4 + PC * mTop 4 + (mTop 4 + 74680)) + 120)
    (P₂ := fun _ _ _ t o c => Ret s t callerClob (outR s gd) ∧ Cost c (msCyc 4 + PC * mTop 4 + 200) (mTop 4 + 74680) ∧ outV t gd o) (by
    rintro u x c ⟨c, ⟨⟨pu, u8, nu, lu, u18, u21, ru, mu, gu, _, du⟩, _⟩, _, rfl⟩ _
    rw [if_pos (by decide)] at u8 nu
    rw [a2n, eEnd15, show gSlot (14 + 1 - 1) = 1 from rfl] at mu
    have hsa : slotA 0 = 0x2000 ∧ slotA 47 = 0x25e0 ∧ slotA (1 + 0) = 0x2020 ∧ slotA (1 + 46) = 0x25e0 ∧ slotA 1 = 0x2020 := by decide
    have mm : ∀ n, n < 2 ^ 64 → n + 0 < 0x1000 ∨ 0x1060 ≤ n → n + 0 < 0x1240 ∨ 0x1260 ≤ n → n < 0x2000 ∨ q + 80 ≤ n →
        u.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h a b c =>
      (getMem_frame mu h (rdR_out (w := 0) a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).trans (getMem_frame m1 h (near n 0 (by omega)))
    -- what the rounds keep: the block `UB`, row 0 and the counting table of layer 0
    have mU : MemEqOutside (rdR 0 46 1 q ++ [(q, q + 80)]) s u := fun a ha => by
      simp only [List.forall_mem_append, List.forall_mem_singleton] at ha
      exact (mu a ha.1).trans (m1 a (by simpa using ha.2))
    have ubU : UBFAt u (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) cr m := ubf_frame hub mU fun n h1 h2 => by
      simp only [List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold slotA; omega) (by unfold slotA; omega), by omega⟩
    have upU : Up0At u m := up0_frame hup mU (by rw [ru _ (by decide), a2n]; omega) fun n hn => by
      simp only [List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold slotA; omega) (by unfold slotA; omega), by omega⟩
    have u3 : u.getReg .x3 = 0x1000#64 := (ru .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)
    obtain ⟨w, s2, pw, w1, w10, w11, w23, w12, w18, r2, m2⟩ := runI u pu u3 gd u8 u18 u21 ((mm 0x1118 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hgd.uLog)
      ((mm 0x10e0 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hgd.pos)
    rw [← hL] at w10 w11 w23 w18 ⊢
    obtain ⟨hp, ehp⟩ : ∃ hp, hp = 0xa8000 - 64 * 2 ^ L := ⟨_, rfl⟩
    rw [← ehp] at w11 w23
    have w2 : w.getReg .x2 = BitVec.ofNat 64 q := by rw [r2 _ (by decide), ru _ (by decide)]; exact a2
    have w2n : (w.getReg .x2).toNat = q := by rw [w2]; exact bv_ofNat_toNat_of_lt (by omega)
    have hpn : (BitVec.ofNat 64 hp).toNat = hp := bv_ofNat_toNat_of_lt (by omega)
    have tbn : (BitVec.ofNat 64 (RO_MS + 640 * L)).toNat = 0xffe7f0 + 640 * L := bv_ofNat_toNat_of_lt (by simp only [RO_MS]; omega)
    have hMS : MS_STATE = 0x110000 := rfl
    have ubW : UBFAt w (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) cr m := ubf_frame (rs := []) ubU (fun a _ => m2 a) fun _ _ _ => by simp
    have upW : Up0At w m := up0_frame (rs := []) upU (fun a _ => m2 a) (by rw [w2n]; omega) fun _ _ => by simp
    have h4 := hM w gd.pos.nat (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) cr L x.1 m (BitVec.ofNat 64 (RO_MS + 640 * L)) (BitVec.ofNat 64 hp) pw ((r2 .x3 (by decide)).trans u3)
      (by omega) (by omega) hpos htr hlf hcrT ubW upW
      (fun i hi => by
        rw [m2, ← htab L (by omega) i hi, bv_ofNat_add]
        exact mm _ (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega))
      (by rw [tbn]; omega) (by rw [tbn, w2n]; omega) (by rw [tbn]; omega) (by rw [hpn]; omega) (by rw [hpn]; omega) (by rw [hpn, htip, hMS]; omega)
      (fun i h1 h2 => by
        rw [htip] at h1 h2
        have hl : msLv (ftsCtx gd.pos.nat x.1) L i = x.1.getD (i - 2 ^ L) 0 := by
          change x.1.getD (i - 2 ^ Nat.log2 i) 0 = _
          rw [log2_tab L (by omega) i (by omega) h1 h2]
        have hlen : x.1.length = 2 ^ L := by rw [lu, hL]; rfl
        have := nu (i - 2 ^ L) (by rw [hlen]; omega)
        rw [hl, bv_ofNat_add, bv_ofNat_add, show hp + 64 * i = 0xa8000 + 64 * (i - 2 ^ L) by omega, show hp + (64 * i + 32) = 0xa8000 + 64 * (i - 2 ^ L) + 32 by omega]
        exact ⟨NodeAt.same m2 this.1, NodeAt.same m2 this.2⟩)
      ⟨by rw [w2n]; omega, by rw [w2n]; omega, by rw [w2n]; omega⟩ w10 w11 w12
    refine (SimRun.then_steps_var (M := 120) ((SimRun.steps_then s2 h4).map (fin x)) ?_).conseq (by omega) fun _ _ _ h _ => h
    rintro v o c ⟨y, ⟨c, ⟨⟨pv, rv, mv⟩, kv, hy⟩, _, rfl⟩, rfl⟩ _
    rw [hpn, htip] at mv
    simp only [uMem, stk, w2n, MS_STATE, MS_TAB_END, List.cons_append, List.nil_append] at mv
    rw [w1] at pv
    have pv : v.pc = 0x28f0#64 := pv
    have out : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0x1260 ∨ 0x1310 ≤ n → n + w < 0x4900 ∨ 0x49b8 ≤ n → n + w < 0xa0000 ∨ 0xb0000 ≤ n →
        n + w < 0x110000 ∨ 14495744 ≤ n → n + w < q - 192 ∨ q ≤ n →
        ∀ x ∈ [((0x1000 : Nat), (0x1060 : Nat)), (0x1260, 0x1310), (ADDR_UB, ADDR_UB + 0xb8), (hp + 64, hp + 64 * 2 ^ L), (0x110000, 14495744), (q - 192, q)],
          n + w < x.1 ∨ x.2 ≤ n := fun n w a b c d e f => by
      simp only [List.forall_mem_cons, ADDR_UB]
      exact ⟨a, b, c, by omega, e, f, fun _ h => absurd h List.not_mem_nil⟩
    have mwv : MemEqOutside _ u v := fun a ha => (mv a ha).trans (m2 a)
    have s3 := symRun_sound bQ (bsAt 55 2 (by decide)) v pv trivial
    have r3 : RegsPreserved callerClob v (bQ.res.toState v) := SymState.regsPreserved rfl v _
    have m3 : ∀ a, (bQ.res.toState v).getMem a = v.getMem a := fun _ => rfl
    have p3 : (bQ.res.toState v).pc = if v.getReg .x10 == 0#64 then 0x2928#64 else 0x28f8#64 := rfl
    have a16 : (bQ.res.toState v).getReg .x16 = v.getReg .x10 := rfl
    generalize bQ.res.toState v = v' at *
    have rsw : RegsPreserved (.x2 :: rdClob ++ [.x24]) s v' := (((r1.trans ru (c := .x2 :: rdClob ++ [.x24]) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)).trans rv
      (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
    have muv : MemEqOutside _ u v' := fun a ha => (m3 a).trans (mwv a ha)
    have v2 : v'.getReg .x2 = BitVec.ofNat 64 q := by rw [r3 _ (by decide), rv _ (by decide)]; exact w2
    -- the saved registers
    have keep : ∀ x ∈ saves q s, v'.getMem (BitVec.ofNat 64 x.1) = x.2 ∧ q ≤ x.1 ∧ x.1 < q + 80 := fun x hx => by
      have hx' : q ≤ x.1 ∧ x.1 < q + 80 := by
        simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
      refine ⟨Eq.trans ?_ (v1 x hx), hx'⟩
      exact (getMem_frame muv (by omega) (out x.1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).trans
        (getMem_frame mu (by omega) (rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
    -- the frame
    have frame : ∀ {z : MachineState}, MemEqOutside [(0x1a40, 0x1a48), (mnodeA 0, mnodeA gd.pos.uLog)] v' z → MemEqOutside (outR s gd) s z := fun {z} hz a ha => by
      simp only [List.forall_mem_cons, stk, MS_STATE, MS_TAB_END, ADDR_UB] at ha
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, _⟩ := ha
      rw [hz a (by simp only [List.forall_mem_cons]; exact ⟨b3, b5, fun _ h => absurd h List.not_mem_nil⟩), muv a (out a.toNat 0 b1 (by omega) b7 b9 b10 (by omega)), mu a,
        m1 a (near a.toNat 0 (by omega))]
      exact rdR_out (n := a.toNat) (w := 0) b1 (by omega) b6 b8 b9 (by omega) (by unfold slotA at *; omega) (by unfold slotA at *; omega)
    cases y with
    | none =>
      have hy : v.getReg .x10 = 0#64 := hy
      rw [hy] at p3 a16
      have s4 := symRun_sound bF (bsAt 69 2 (by decide)) v' p3 trivial
      have r4 : RegsPreserved callerClob v' (bF.res.toState v') := SymState.regsPreserved rfl v' _
      have m4 : ∀ a, (bF.res.toState v').getMem a = v'.getMem a := fun _ => rfl
      have a5 : (bF.res.toState v').getReg .x5 = BitVec.ofNat 64 (q + 80) := (congrArg (· + 80#64) v2).trans (bv_ofNat_add q 80)
      have p4 : (bF.res.toState v').pc = 0x293c#64 := rfl
      have b16 : (bF.res.toState v').getReg .x16 = 0#64 := a16
      generalize bF.res.toState v' = z at *
      obtain ⟨z', s5, p5, r5, m5, k5⟩ := runX z p4 q s hq (by omega) (by omega) ((r4 _ (by decide)).trans v2) a5 (fun x hx => (m4 _).trans (keep x hx).1)
        (rsw.trans r4 (fun _ h => h) (by decide))
      exact ⟨2 + 2 + 12, 2 + 2 + 12, z', by decide, (s3.trans s4).trans s5, ⟨p5, r5, frame fun a _ => (m5 a).trans (m4 a)⟩,
        cost_mono (cost_add (cost_add (cost_steps (K := 16) (by decide)) kv) (cost_steps (K := 16) (by decide))) (by omega) (by omega), (k5 _ (by decide)).trans b16⟩
    | some pa =>
      obtain ⟨p, a⟩ := pa
      obtain ⟨hy, hP, hW⟩ : v.getReg .x10 = 1#64 ∧ PairAt v (BitVec.ofNat 64 hp) (ftsShape L) p ∧ WDigs v ((decodeHWotsTarget 0 cr a).getD []) (htL 0) := hy
      rw [hy] at p3 a16
      obtain ⟨n, hn⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
      have hj : (2 ^ L + gd.owner 0) / 2 ^ (n + 1) = 1 := by
        rw [← hn, Nat.add_div_left _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hown]
      have hvt : ∀ (x : VT) (i : Nat), VTAt v (BitVec.ofNat 64 hp) x i → VTAt v' (BitVec.ofNat 64 hp) x i := by
        intro x
        induction x with
        | low _ _ => exact fun i h => ⟨NodeAt.same m3 h.1, (m3 _).trans h.2⟩
        | up _ _ _ ih1 ih2 => exact fun i h => ⟨NodeAt.same m3 h.1, ih1 _ h.2.1, ih2 _ h.2.2⟩
      obtain ⟨z, s4, p4, a5, b16, n1, n2, r4, m4, nc, np⟩ := runFound v' p3 (hp := hp) (j := 2 ^ L + gd.owner 0) (n := n) (q := q) (t := ftsShape L) (p := p) (by omega)
        (by rw [← hn]; exact hfull) hj (by omega) (by omega) (by omega) ⟨hP.fit, hvt _ _ hP.left, hvt _ _ hP.right⟩ v2 a16
        (by rw [r3 _ (by decide), rv _ (by decide)]; exact w18) (by rw [r3 _ (by decide), rv _ (by decide)]; exact w23)
      rw [← hn, route_add] at nc np
      rw [← hn] at m4
      have hmn : mnodeA 0 = 0x30a0 ∧ mnodeA L ≤ 0x3160 := by unfold mnodeA; omega
      have far : ∀ n w, n + w < 0x1a40 ∨ 0x1a48 ≤ n → n + w < 0x30a0 ∨ 0x3160 ≤ n → ∀ x ∈ [((0x1a40 : Nat), (0x1a48 : Nat)), (mnodeA 0, mnodeA L)], n + w < x.1 ∨ x.2 ≤ n :=
        fun n w a b => by
          simp only [List.forall_mem_cons]
          exact ⟨a, by omega, fun _ h => absurd h List.not_mem_nil⟩
      obtain ⟨z', s5, p5, r5, m5, k5⟩ := runX z p4 q s hq (by omega) (by omega) ((r4 _ (by decide)).trans v2) a5
        (fun x hx => by
          obtain ⟨g1, g2, g3⟩ := keep x hx
          exact (getMem_frame m4 (by omega) (far x.1 0 (by omega) (by omega))).trans g1)
        (rsw.trans r4 (fun _ h => h) (by decide))
      have sl : ∀ i < 47, ∀ nd, NodeAt u (BitVec.ofNat 64 (slotA i)) nd → NodeAt z' (BitVec.ofNat 64 (slotA i)) nd := fun i hi nd h => by
        have hs : slotA i = 0x2000 + 32 * i := rfl
        exact NodeAt.same m5 (node_frame m4 (by omega) (far _ 16 (by omega) (by omega))
          (node_frame muv (by omega) (out _ 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) h))
      have wz : WDigs z' ((decodeHWotsTarget 0 cr a).getD []) (htL 0) :=
        wdigs_frame (rs := []) (wdigs_frame (wdigs_frame (rs := []) hW (fun a _ => m3 a) fun _ _ _ => by simp) m4 fun n h1 h2 => far n 0 (by omega) (by omega))
          (fun a _ => m5 a) fun _ _ _ => by simp
      refine ⟨2 + (6 + (8 + 12 * (n + 1)) + 8) + 12, 2 + (6 + (8 + 12 * (n + 1)) + 8) + 12, z', by omega, (s3.trans s4).trans s5, ⟨p5, r5, frame fun a ha => (m5 a).trans (m4 a (hL ▸ ha))⟩,
        cost_mono (cost_add (cost_add (cost_steps (K := 16) (by decide)) kv) (cost_steps (K := 120) (by omega))) (by omega) (by omega), (k5 _ (by decide)).trans b16,
        ⟨(k5 _ (by decide)).trans n1.1, (k5 _ (by decide)).trans n1.2.1, (k5 _ (by decide)).trans n1.2.2⟩,
        ⟨(k5 _ (by decide)).trans n2.1, (k5 _ (by decide)).trans n2.2.1, (k5 _ (by decide)).trans n2.2.2⟩, ?_, wz, (fitPair_val hP.fit).1, (fitPair_val hP.fit).2⟩
      refine ⟨sl 0 (by decide) _ (gu rfl), fun i hi => sl (1 + i) (by omega) _ (du i (by rw [eEnd15]; exact hi)), fun k hk => ?_, ?_⟩
      · rw [← hL] at hk
        have := np k hk
        rw [hL] at this
        exact NodeAt.same m5 this
      · rw [hL] at nc
        exact (m5 _).trans nc)
  refine h3.conseq (sum_fuel sums.1 (X := mTop 4 + 74680) ((Nat.add_le_add_right (Nat.le_add_left (mTop 4 + 74680) (rB ownB 15)) 200).trans sums.2.2)) ?_
  rintro t o c ⟨u, x, c1, c2, ⟨c', ⟨_, k1⟩, _, rfl⟩, _, ⟨g1, k2, g2⟩, _, rfl⟩ _
  exact ⟨g1, cost_mono (cost_add (cost_add (cost_steps (K := 16) (by decide)) k1) k2) (sum_cyc sums.2.1) (sum_bl sums.2.2), g2⟩

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
