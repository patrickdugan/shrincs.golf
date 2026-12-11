import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.HtVerHead
import ShrincsGolfCandidate.Match.Machine.HtVerLeaf
import ShrincsGolfCandidate.Match.Machine.HtVerTail

/-! # `ht_verify`: one layer, four layers, the whole routine -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

shrincs_block b0 := symRun { noAlias := true } (sl 0 2) (pcv 0) 60
shrincs_block b241 := symRun { noAlias := true } (sl 145 1) (pcv 145) 60

/-! ### One layer -/

theorem verifyLayerM_eq (q : HTPos) (sg : ParsedSig) (authTop l : Nat) (msg : Node × Node) :
    verifyLayerM q sg authTop l msg = (hQuery (wireHWots l (htTree l q.nat) (q.leafAt l) (ctrAt sg l) msg.1 msg.2) >>= fun a => match headO sg l a with
      | none => pure none
      | some (ds, auth0) => leafO l (htTree l q.nat) (q.leafAt l) ds (fun c => sg.chainLike (1 + htChainOff l + c)) >>= fun o => match o with
          | none => pure none
          | some la => tailM q sg authTop auth0 l la) := by
  unfold verifyLayerM
  refine bind_congr fun a => ?_
  unfold headO leafO
  rcases decodeHWots l a with _ | ⟨ds, c⟩
  · rfl
  simp only
  by_cases h : FoldOK l ds
  · rw [if_neg (not_not.2 h)]
    cases auth0Join l (sg.carried l) c with
    | none => rfl
    | some nd => simp only [if_pos h, bind_map_left]; rfl
  · rw [if_pos h]
    cases auth0Join l (sg.carried l) c with
    | none => rfl
    | some nd => simp only [if_neg h, pure_bind]

/-- Memory that a layer changes: neither the saved return address nor anything that the next layer reads. -/
abbrev lyRng (s0 : MachineState) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), (spn s0 - 48, spn s0), (spn s0 + 136, spn s0 + 144)]

/-- The same before the climb: the slot address stays. -/
abbrev hlRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), (spn s0 - 48, spn s0)]

theorem layer_spec (V : Env s0 gd p authTop) (X : FoldV) {s : MachineState} {l : Nat} {msg : Node × Node} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 2)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0)) (hx3 : s.getReg .x3 = 0x1000#64) (hx4 : s.getReg .x4 = 0x1000000#64) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l)
    (hm : MsgAt s msg) (hP : PtrAt s0 s (laySlot gd.pos l)) :
    SimRun verifyImage s (verifyLayerM gd.pos p authTop l msg) (14126 + 28 * htV l) (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside (lyRng s0) s t ∧ Cost c (14699 + 28 * htV l) (htV l + 11) ∧
      match o with
      | none => t.pc = 0x10f0#64
      | some r => Done gd.pos s0 t l r) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hsp := V.spn_spec
  have hlf : gd.pos.leafAt l < 1024 := lt_of_lt_of_le (leafAt_lt gd.pos l hl) (by have := (htL_le l hl).2.2.2.2.2.1; omega)
  have sub : ∀ rs : List (Nat × Nat), (∀ r ∈ rs, r ∈ lyRng s0) → ∀ {x y : MachineState}, MemEqOutside rs x y → MemEqOutside (lyRng s0) x y :=
    fun rs h x y hxy a ha => hxy a fun r hr => ha r (h r hr)
  have sub' : ∀ rs : List (Nat × Nat), (∀ r ∈ rs, r ∈ hlRng s0) → ∀ {x y : MachineState}, MemEqOutside rs x y → MemEqOutside (hlRng s0) x y :=
    fun rs h x y hxy a ha => hxy a fun r hr => ha r (h r hr)
  have big : ∀ {t : MachineState}, MemEqOutside (lyRng s0) s t → Fr s0 t := fun h => hF.step h (by
    simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    omega)
  rw [verifyLayerM_eq]
  have h1 := SimRun.then_steps_var (M := 11556) (head_hash V hl hF hpc hx2 hx3 hx4 hx8 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2)
    (Q := fun t a c => LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧ RegsPreserved allClob s t ∧ MemEqOutside (hlRng s0) s t ∧ Cost c 12167 1 ∧
      match headO p l a with
      | none => t.pc = 0x10f0#64
      | some (ds, nd) => t.pc = pcv 52 ∧ WotsOK l ds ∧ WDigs t ds (htL l) ∧ A0 t nd) (by
    rintro u a c ⟨u1, u2, u3, u4, u5, u6, u7⟩ _
    obtain ⟨t, n, cyc, hn, hcyc, st, tr, tm, hT⟩ := head_ans V hl (hF.step u6 (by simp)) u1 u2 u3 u4
    exact ⟨n, cyc, t, hn, st, u3.keep tr (by decide), (u5.mono (by decide)).trans tr hid (by decide), (sub' _ (by simp) u6).trans (sub' _ (by simp) tm),
      costMono (costAdd u7 (costSteps _ _)) (by omega) (by decide), hT⟩)
  refine (SimRun.bind_flat h1 (m₂ := (1726 + 28 * htV l) + 800) (fun t a c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3h, t4, t5⟩ := ht
  have t3 : MemEqOutside (lyRng s0) s t := sub _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto) t3h
  cases hO : headO p l a with
  | none =>
    rw [hO] at t5
    exact (simPure _ (Steps.refl t) ⟨t2, t3, costMono (costAdd t4 (costSteps 0 0)) (by omega) (by omega), t5⟩).conseq (by omega) (fun _ _ _ h _ => h)
  | some x =>
    obtain ⟨ds, nd⟩ := x
    rw [hO] at t5
    obtain ⟨q1, q2, q3, q4⟩ := t5
    refine SimRun.bind_flat (leaf_spec V X hl hlf q2 (big t3) t1 q3 q1) (fun u o c' hu _ => ?_)
    obtain ⟨u3, u4, u5, u1⟩ := hu
    have mu := t3.trans (sub _ (by simp) u4)
    rcases o with _ | la
    · exact (simPure _ (Steps.refl u) ⟨t2.trans u3 hid (by decide), mu, costMono (costAdd t4 (costAdd u5 (costSteps 0 0))) (by omega) (by omega), u1⟩).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨u1, raw, rfl, u2⟩ := u1
    have n0 : A0 u nd := by
      have mq : ∀ n, 0x1360 ≤ n → n < 0x1380 → u.getMem (BitVec.ofNat 64 n) = t.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
        u4 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl <;> simp only <;> omega)
      exact ⟨(mq _ (by omega) (by omega)).trans q4.1, (mq _ (by omega) (by omega)).trans q4.2.1, (mq _ (by omega) (by omega)).trans q4.2.2.1, q4.2.2.2⟩
    have hPu : PtrAt s0 u (laySlot gd.pos l) := ((t3h.trans (sub' _ (by simp) u4)) _ (by
      intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega)).trans hP
    refine (tail_spec V (big mu) hl (t1.keep u3 (by decide)) u1 u2 n0 hPu).conseq le_rfl ?_
    rintro v o k ⟨r, rfl, v1, v2, v3, v4⟩ _
    exact ⟨(t2.trans u3 hid (by decide)).trans v2 hid hid, mu.trans (sub _ (by simp) v3), costMono (costAdd t4 (costAdd u5 v4)) (by omega) (by omega), v1⟩

/-! ### All layers -/

/-- Compressions, steps, and own cycles of layers `l` to `l + n`. -/
def blks : Nat → Nat → Nat
  | 0, l => htV l + 11
  | n + 1, l => htV l + 11 + blks n (l + 1)

def layStp : Nat → Nat → Nat
  | 0, l => 14126 + 28 * htV l
  | n + 1, l => 14126 + 28 * htV l + layStp n (l + 1)

def layCyc : Nat → Nat → Nat
  | 0, l => 14699 + 28 * htV l
  | n + 1, l => 14699 + 28 * htV l + layCyc n (l + 1)

theorem layers_spec (V : Env s0 gd p authTop) (X : FoldV) : ∀ (n l : Nat) (msg : Node × Node) (s : MachineState), l + n = 3 → Fr s0 s → s.pc = pcv 2 →
    s.getReg .x2 = BitVec.ofNat 64 (spn s0) → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 → s.getReg .x8 = BitVec.ofNat 64 l → MsgAt s msg → PtrAt s0 s (laySlot gd.pos l) →
    SimRun verifyImage s (layersM gd.pos p authTop n l msg) (layStp n l) (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside (lyRng s0) s t ∧
      Cost c (layCyc n l) (blks n l) ∧ match o with
      | none => t.pc = 0x10f0#64
      | some pk => t.pc = pcv 145 ∧ ∃ raw, HoutAt t raw ∧ pk = pkRootOf raw) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hsp := V.spn_spec
  intro n
  induction n with
  | zero =>
    intro l msg s hn hF hpc hx2 hx3 hx4 hx8 hm hP
    rw [layersM]
    refine (SimRun.bind_flat (layer_spec V X (by omega) hF hpc hx2 hx3 hx4 hx8 hm hP) (m₂ := 0) (fun t o c ht _ => ?_)).conseq (by unfold layStp; omega) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | ⟨m, pk⟩
    · exact simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by unfold layCyc; omega) le_rfl, t4⟩
    · rcases t4 with ⟨h, _⟩ | ⟨_, q1, raw, q2, rfl⟩
      · omega
      · exact simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by unfold layCyc; omega) le_rfl, q1, raw, q2, rfl⟩
  | succ n ih =>
    intro l msg s hn hF hpc hx2 hx3 hx4 hx8 hm hP
    rw [layersM]
    refine (SimRun.bind_flat (layer_spec V X (by omega) hF hpc hx2 hx3 hx4 hx8 hm hP) (m₂ := layStp n (l + 1)) (fun t o c ht _ => ?_)).conseq (by rw [layStp]) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | ⟨m, pk⟩
    · exact (simPure _ (Steps.refl t) ⟨t1, t2, costMono (costAdd t3 (costSteps 0 0)) (by unfold layCyc; omega) (by unfold blks; omega), t4⟩).conseq (by omega) (fun _ _ _ h _ => h)
    · rcases t4 with ⟨_, q1, q2, q3, q5⟩ | ⟨h, _⟩
      swap
      · omega
      have hFt : Fr s0 t := hF.step t2 (by
        simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
        omega)
      refine (ih (l + 1) m t (by omega) hFt q1 ((t1 .x2 (by decide)).trans hx2) ((t1 .x3 (by decide)).trans hx3) ((t1 .x4 (by decide)).trans hx4) q2 q3 q5).conseq le_rfl ?_
      rintro u o c' ⟨u1, u2, u3, u4⟩ _
      exact ⟨t1.trans u1 hid hid, t2.trans u2, costMono (costAdd t3 u3) (by rw [layCyc]) le_rfl, u4⟩

/-! ### Entry and exit -/

theorem entry (V : Env s0 gd p authTop) {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify)
    (hL : NodeRegs s0 .x12 .x13 .x14 msg.1) (hR : NodeRegs s0 .x15 .x16 .x17 msg.2)
    (hx22 : s0.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog)) (hhi1 : nodeHiBit msg.1 = 0) (hhi2 : nodeHiBit msg.2 = 0) :
    ∃ t, Steps verifyImage s0 2 2 t ∧ t.pc = pcv 2 ∧ t.getReg .x2 = BitVec.ofNat 64 (spn s0) ∧ t.getReg .x8 = BitVec.ofNat 64 0 ∧
      MsgAt t msg ∧ PtrAt s0 t (laySlot gd.pos 0) ∧
      RegsPreserved [.x8] s0 t ∧ Fr s0 t := by
  have hsp := V.spn_spec
  have e2 : s0.getReg .x2 = BitVec.ofNat 64 (spn s0) := by rw [← hsp.2.2.2]; simp
  have o136 : s0.getReg .x2 + 136#64 = BitVec.ofNat 64 (spn s0 + 136) := by rw [e2]; exact bv_ofNat_add _ _
  have s1 := stp b0 (by decide) s0 hpc (by
    simp only [Result.obligs, b0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, o136, and_true]
    exact sp_valid V 136 (by decide) (by decide))
  have r1 : RegsPreserved [.x8] s0 (b0.res.toState s0) := SymState.regsPreserved rfl s0 _
  have hF : Fr s0 (b0.res.toState s0) := fun a ha => by
    have h := ha (spn s0, spn s0 + 144) (by simp [rng, hsp.2.2.2])
    apply memEval_eq_of_ne
    simp only [b0.res, List.forall_mem_cons, Addr.eval, E.eval, o136]
    exact ⟨by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; simp only at h; omega, by simp⟩
  have hP : PtrAt s0 (b0.res.toState s0) (laySlot gd.pos 0) := by
    have hslot : mnodeA (laySlot gd.pos 0) = 0x30a0 + 32 * gd.pos.uLog := by simp only [laySlot, mnodeA]
    rw [PtrAt, hslot]
    simp only [Result.toState, SymState.toState_getMem, b0.res, memEval, Addr.eval, E.eval, o136, if_true, hx22]
  refine ⟨_, s1, rfl, (r1 .x2 (by decide)).trans e2, rfl, ⟨nrKeep hL r1 (by decide), nrKeep hR r1 (by decide), hhi1, hhi2⟩, hP, r1, hF⟩

/-- The whole routine. A failed layer has already left for the failing exit of `vf_start`; after the last layer one jump goes to
the comparison with the public key. The stack pointer stays where `bgs_verify` put it. -/
theorem run_spec (V : Env s0 gd p authTop) {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify) (hgp : s0.getReg .x3 = 0x1000#64) (htp : s0.getReg .x4 = 0x1000000#64)
    (hL : NodeRegs s0 .x12 .x13 .x14 msg.1) (hR : NodeRegs s0 .x15 .x16 .x17 msg.2)
    (hx22 : s0.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog)) (hhi1 : nodeHiBit msg.1 = 0) (hhi2 : nodeHiBit msg.2 = 0) :
    SimRun verifyImage s0 (layersM gd.pos p authTop 3 0 msg) 108110 (fun t r c =>
      (RegsPreserved (.x2 :: allClob) s0 t ∧ MemEqOutside (rng s0) s0 t) ∧ Cost c 106110 1731 ∧
      match r with
      | none => t.pc = 0x10f0#64
      | some pk => t.pc = 0x10d0#64 ∧ ∃ raw, HoutAt t raw ∧ pk = pkRootOf raw) := by
  have X : FoldV := ⟨runFoldLow_VF, runFoldHigh_VF, foldBuf_VF, foldOk_VF⟩
  have hsp := V.spn_spec
  obtain ⟨u, s1, u1, u2, u3, u4, uP, u6, u7⟩ := entry V hpc hL hR hx22 hhi1 hhi2
  have h := simPre s1 (layers_spec V X 3 0 msg u rfl u7 u1 u2 ((u6 .x3 (by decide)).trans hgp) ((u6 .x4 (by decide)).trans htp) u3 u4 uP) (Q := fun t o c => RegsPreserved allClob u t ∧ MemEqOutside (lyRng s0) u t ∧ Cost c 106100 1731 ∧
      match o with
      | none => t.pc = 0x10f0#64
      | some pk => t.pc = pcv 145 ∧ ∃ raw, HoutAt t raw ∧ pk = pkRootOf raw) (fun t o c ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, costMono (costAdd (costSteps _ _) h3) (by decide) (by decide), h4⟩)
  refine (SimRun.then_steps_var (M := 5) h (Q := _) (fun t o c ht _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3, t4⟩ := ht
  -- registers and memory at either exit
  have fin : ∀ w : MachineState, RegsPreserved [.x1, .x2] t w → (∀ a, w.getMem a = t.getMem a) →
      RegsPreserved (.x2 :: allClob) s0 w ∧ MemEqOutside (rng s0) s0 w := by
    intro w wr wm
    refine ⟨fun r hr => ?_, ?_⟩
    · have e1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
      have e2 : r ≠ .x2 := fun h => hr (by subst h; decide)
      have e8 : r ≠ .x8 := fun h => hr (h ▸ by decide)
      rw [wr r (by simp [e1, e2]), t1 r (fun h => hr (List.mem_cons_of_mem _ h)), u6 r (by simp [e8])]
    · refine Fr.step u7 (rs := lyRng s0) (fun a ha => (wm a).trans (t2 a ha)) ?_
      simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
      omega
  rcases o with _ | pk
  · obtain ⟨w1, w2⟩ := fin t (fun _ _ => rfl) (fun _ => rfl)
    exact ⟨_, _, t, by decide, Steps.refl t, ⟨w1, w2⟩, costMono (costAdd t3 (costSteps _ _)) (by decide) (by decide), t4⟩
  · obtain ⟨hp4, raw, hraw, hpk⟩ := t4
    have sw := stp b241 (by decide) t hp4 (by simp [Result.obligs, b241.res, Oblig.all])
    have wm : ∀ a, (b241.res.toState t).getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    obtain ⟨w1, w2⟩ := fin (b241.res.toState t) (SymState.regsPreserved rfl t _) wm
    exact ⟨_, _, _, by decide, sw, ⟨w1, w2⟩, costMono (costAdd t3 (costSteps _ _)) (by decide) (by decide), rfl, raw, fun i hi => (wm _).trans (hraw i hi), hpk⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer
