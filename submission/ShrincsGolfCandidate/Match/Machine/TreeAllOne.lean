import ShrincsGolfCandidate.Match.Machine.TreeAllFrame
import ShrincsGolfCandidate.Match.Machine.TreeLeaf

/-! # Lane T2: one leaf of `ht_tree` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000


/-- `∀ rng ∈ [..], ..` as a conjunction. -/
macro "rngs" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] $(loc)?)

/-- Where the opened leaf goes. -/
def opR (l : Nat) (opn : Option Nat) : Nat × Nat := if opn = none then (0, 0) else (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1)))

/-- What holds at the entry of `ht_tree`; `s` is the state there, `F` the new frame. -/
structure TreeCtx (s : MachineState) (F l tree H M : Nat) (pr op : Word) (seed : BitVec 128) (pre : Option Pre) (opn : Option Nat) (ds : List Nat) : Prop where
  hl : l < 4
  F8 : F % 8 = 0
  Flo : 0xe100a0 ≤ F
  Fhi : F + 112 ≤ MEMORY_BYTES
  M8 : M % 8 = 0
  Mlo : F + 112 ≤ M
  Mhi : M + 128 ≤ MEMORY_BYTES
  hH : H = 0x50000 ∨ H = 0x100000
  row : MetaR s M l
  seedm : SkSeedInMem s seed
  hpre : ∀ p, pre = some p → p.lf < htN l ∧ p.nd.toNat < MERKLE_RADIX ∧ NodeAt s ADDR_AUTH0 p.nd ∧ CoefAt s ADDR_COEF_B p.coefs
  hopn : ∀ lf, opn = some lf → lf < htN l ∧ (∀ p, pre = some p → p.lf ≠ lf) ∧ WDigs s ds (htL l)
  hds : ∀ c, ds.getD c 0 < htW l
  hpr : ∀ i < 1000, BitVec.ofNat 64 i = pr ↔ ∃ p, pre = some p ∧ p.lf = i
  hprg : ∀ g < 1000, BitVec.ofNat 64 g = pr >>> 2 ↔ ∃ p, pre = some p ∧ p.lf / 4 = g
  hop : ∀ i < 1000, BitVec.ofNat 64 i = op ↔ opn = some i

/-- Memory that the leaf loop may change. -/
def treeW (F l H : Nat) (opn : Option Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), opR l opn, (H + 64, H + 64 * 2 ^ htHeight l), (F - 160, F + 112)]

/-- Before leaf `i`; `xs` are the leaves that are done. -/
structure LeavesInv (F l tree H M : Nat) (pr op : Word) (opn : Option Nat) (s : MachineState) (i : Nat) (xs : List (Node × List Node)) (t : MachineState) : Prop where
  regs : TreeRegs t F l tree H M pr op i
  keep : RegsPreserved treeAll s t
  mem : MemEqOutside (treeW F l H opn) s t
  saved : Saved treeSave F s t
  tab : t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16
  len : xs.length = i
  lt : ∀ x ∈ xs, x.1.toNat < MERKLE_RADIX
  nodes : ∀ j < i, NodeAt t (BitVec.ofNat 64 (H + 32 * leafSlot l j)) (xs.getD j (0, [])).1
  opened : ∀ lf, opn = some lf → lf < i → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((xs.getD lf (0, [])).2.getD c 0)

theorem opR_bd {l : Nat} (hl : l < 4) (opn : Option Nat) : opn = none ∧ opR l opn = (0, 0) ∨
    0x2000 ≤ (opR l opn).1 ∧ (opR l opn).2 ≤ 0x30a0 ∧ opR l opn = (slotA (1 + htChainOff l), slotA (1 + htChainOff l) + 32 * htL l) ∧ opn ≠ none := by
  by_cases h : opn = none
  · left; exact ⟨h, if_pos h⟩
  · right
    simp only [opR, h, if_false]
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> simp [slotA, htChainOff, htL, h]

theorem leafSlot_bd {l i : Nat} (hl : l < 4) (hi : i < htN l) : 2 ≤ leafSlot l i ∧ leafSlot l i < 2 * 2 ^ htHeight l ∧ leafSlot l i < 2048 ∧ shallow l i ≤ htHeight l := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> simp only [htN, leafSlot, leafIdx, shallow, htHeight, htDeep] at * <;> split_ifs <;> norm_num <;> omega

theorem leafSlot_inj {l i j : Nat} (hl : l < 4) (hi : i < htN l) (hj : j < htN l) (h : i ≠ j) : leafSlot l i ≠ leafSlot l j := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> simp only [htN, leafSlot, leafIdx, shallow, htHeight, htDeep] at * <;> split_ifs <;> norm_num <;> omega

section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T) {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
  {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds)
include C

/-- What the context says stays true in the loop. -/
theorem TreeCtx.still {t : MachineState} (hm : MemEqOutside (treeW F l H opn) s t) : MetaR t M l ∧ SkSeedInMem t seed ∧
    (∀ p, pre = some p → NodeAt t ADDR_AUTH0 p.nd ∧ CoefAt t ADDR_COEF_B p.coefs) ∧ (opn ≠ none → WDigs t ds (htL l)) := by
  have h1 := opR_bd C.hl opn
  have hL := (htL_bd C.hl).2.1
  have h2 : 2 ^ htHeight l ≤ 1024 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  have hF := C.Flo; have hMl := C.Mlo; have hMh := C.Mhi; have hH := C.hH
  unfold MEMORY_BYTES at hMh
  have K : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat ∧ a.toNat < 0x1600 ∨ 0x4300 ≤ a.toNat ∧ a.toNat < 0x50000 ∨ F + 112 ≤ a.toNat) →
      t.getMem a = s.getMem a := fun a ha => hm a (by
    simp only [treeW]; rngs
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega⟩
    rcases h1 with ⟨_, e⟩ | ⟨e1, e2, _⟩
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · omega)
  refine ⟨?_, ⟨?_, ?_⟩, fun p hp => ⟨?_, ?_⟩, fun h => ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := C.row
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · rw [K _ (by natw; omega)]; exact C.seedm.1
  · rw [K _ (by natw; omega)]; exact C.seedm.2
  · obtain ⟨g1, g2, g3⟩ := (C.hpre p hp).2.2.1
    refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · have hc := (C.hpre p hp).2.2.2
    have hl9 := hc.len
    refine ⟨hc.pos, hc.len, hc.lt, fun i hi => ?_, (K _ (by natw; omega)).trans hc.last⟩
    obtain ⟨g1, g2, g3⟩ := hc.mem i hi
    refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · obtain ⟨lf, hlf⟩ := Option.ne_none_iff_exists'.mp h
    intro c hc
    rw [K _ (by natw; omega)]
    exact (C.hopn lf hlf).2.2 c hc

/-- Leaf `i` of the ideal tree. -/
def leaf1M (l tree : Nat) (pre : Option Pre) (ds co : List Nat) (i : Nat) : OracleComp HashSpec (Node × List Node) :=
  match pre with
  | some p => if p.lf = i then pure (p.nd, []) else htLeafM l tree i co ds
  | none => htLeafM l tree i co ds

include hT

/-- Node of leaf `i` in registers: the known one, or a call of `ht_leaf`. -/
theorem getLeaf_spec (co : List Nat) (cb : Word) (hcb : cb = ADDR_COEF_A ∨ cb = ADDR_COEF_B) (i : Nat) (xs : List (Node × List Node)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M pr op opn s i xs t) (hpc : t.pc = T.ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    SimRun image t (leaf1M l tree pre ds co i) 41112 (fun u a c => u.pc = T.ht_tree + 0xc4#64 ∧ NodeRegs u .x10 .x11 .x12 a.1 ∧ RegsPreserved callerClob t u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), if opn = some i then opR l opn else (0, 0), (F - 160, F)] t u ∧ a.1.toNat < MERKLE_RADIX ∧
      (opn = some i → ∀ c < htL l, NodeAt u (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) (a.2.getD c 0)) ∧ Cost c 48512 (htL l * (htW l - 1) + 2)) := by
  obtain ⟨S1, S2, S3, S4⟩ := C.still I.mem
  have hN := htN_bd C.hl
  obtain ⟨t1, a1, p1, r1, m1⟩ := trD_spec hT t hpc I.regs
  by_cases hp : ∃ p, pre = some p ∧ p.lf = i
  · rw [if_pos ((C.hpr i (by omega)).mpr hp)] at p1
    obtain ⟨p, hp, hpi⟩ := hp
    obtain ⟨t2, a2, p2, r2, m2, v0, v1, v2⟩ := trE_spec hT t1 p1 ((r1 .x3 (by decide)).trans I.regs.r3)
    rw [show leaf1M l tree pre ds co i = pure (p.nd, []) by rw [hp]; exact if_pos hpi]
    refine (SimRun.of_steps_val _ (a1.trans a2)).conseq (by decide) ?_
    rintro u a c ⟨rfl, rfl, rfl⟩ _
    obtain ⟨g1, g2, g3⟩ := (S3 p hp).1
    exact ⟨p2, ⟨v0.trans ((m1 _).trans g1), v1.trans ((m1 _).trans g2), v2.trans ((m1 _).trans g3)⟩, r1.trans r2 (by decide) (by decide),
      fun a _ => (m2 a).trans (m1 a), (C.hpre p hp).2.1, fun h => absurd hpi ((C.hopn i h).2.1 p hp), cost_mono (cost_steps _ _) (by decide) (Nat.zero_le _)⟩
  · rw [if_neg (fun h => hp ((C.hpr i (by omega)).mp h))] at p1
    have hM : leaf1M l tree pre ds co i = htLeafM l tree i co ds := by
      unfold leaf1M
      cases pre with
      | none => rfl
      | some p => exact if_neg fun h => hp ⟨p, rfl, h⟩
    rw [hM]
    have R1 := I.regs.keep r1 (by decide)
    obtain ⟨t2, a2, p2, r2, m2, x13⟩ := trF_spec hT t1 p1 R1
    have mk : ∀ {v : MachineState}, (∀ a, v.getMem a = t.getMem a) → MetaR v M l := fun hv =>
      ⟨(hv _).trans S1.m0, (hv _).trans S1.m8, (hv _).trans S1.m24, (hv _).trans S1.m32, (hv _).trans S1.m104, (hv _).trans S1.m112⟩
    -- where to save
    obtain ⟨t3, kk, sv, hkk, a3, p3, r3, m3, y13, hsv⟩ : ∃ t3 kk sv, kk ≤ 1 ∧ Steps image t2 kk kk t3 ∧ t3.pc = T.ht_tree + 0xa4#64 ∧ RegsPreserved [.x13] t2 t3 ∧
        (∀ a, t3.getMem a = t2.getMem a) ∧ t3.getReg .x13 = BitVec.ofNat 64 sv ∧ sv = if opn = some i then slotA (1 + htChainOff l) else 0 := by
      by_cases ho : opn = some i
      · rw [if_pos ((C.hop i (by omega)).mpr ho)] at p2
        obtain ⟨t3, h1, h2, h3, h4, h5⟩ := trG_spec hT t2 p2 (R1.keep r2 (by decide)) (mk fun a => (m2 a).trans (m1 a)) C.M8 C.Mhi
        exact ⟨t3, 1, _, le_rfl, h1, h2, h3, h4, h5, (if_pos ho).symm⟩
      · rw [if_neg (fun h => ho ((C.hop i (by omega)).mp h))] at p2
        exact ⟨t2, 0, 0, by decide, Steps.refl _, p2, RegsPreserved.refl _ _, fun _ => rfl, x13, (if_neg ho).symm⟩
    have M3 : ∀ a, t3.getMem a = t.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
    have R3 : RegsPreserved [.x13] t t3 := (r1.trans r2 (by decide) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)
    obtain ⟨t4, a4, p4, r4, m4, x10, x11, x12, x14, x15, x16⟩ := trH_spec hT t3 p3 (I.regs.keep R3 (by decide)) (mk M3) C.hl C.M8 C.Mhi
    obtain ⟨t5, a5, p5, ra5, r5, m5⟩ := call_step hT.ht_tree_c1 t4 p4
    have M5 : ∀ a, t5.getMem a = t.getMem a := fun a => (m5 a).trans ((m4 a).trans (M3 a))
    have R5 : RegsPreserved callerClob t t5 := (R3.trans r4 (c := callerClob) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
    have k5 : ∀ r ≠ Reg.x1, t5.getReg r = t4.getReg r := fun r hr => r5 r (by simpa using hr)
    have hF := C.Flo; have hFh := C.Fhi; have hF8 := C.F8
    have hmb : MEMORY_BYTES = 16777216 := rfl
    have sp5 : (t5.getReg .x2).toNat = F := by rw [(I.regs.keep R5 (by decide)).r2, BitVec.toNat_ofNat]; omega
    have hs0 : slotA (1 + htChainOff l) ≠ 0 := by simp [slotA]
    have run := htLeaf_spec hT t5 p5 l tree i co ds cb sv C.hl hi (cbuf hcb) (coef_keep (rs := []) (fun a _ => M5 a) hco (cbuf hcb) (by simp)) C.hds
      (by
        rw [hsv]
        by_cases ho : opn = some i
        · right
          exact ⟨if_pos ho, fun c hc => (M5 _).trans (S4 (by rw [ho]; simp) c hc)⟩
        · left; exact if_neg ho)
      ⟨by rw [sp5]; exact hF8, by rw [sp5]; omega, by rw [sp5]; omega⟩ ((I.regs.keep R5 (by decide)).r3) ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
      ((k5 _ (by decide)).trans ((r4 _ (by decide)).trans y13)) ((k5 _ (by decide)).trans x14) ((k5 _ (by decide)).trans x15)
      ((k5 _ (by decide)).trans (x16.trans ((R3 _ (by decide)).trans h23)))
    refine steps_run ((((a1.trans a2).trans a3).trans a4).trans a5) (run.conseq (m₂ := 41100) le_rfl ?_) (by omega)
    rintro u a c ⟨⟨q1, q2, q3⟩, q4, q5, q6, q7⟩ _
    refine ⟨by rw [q1, ra5, BitVec.add_assoc]; rfl, q4, R5.trans q2 (fun _ h => h) (fun _ h => h), fun b hb => ?_, q5, fun ho c hc => ?_,
      cost_mono (cost_add (cost_steps _ _) q7) (by omega) (by omega)⟩
    · rw [q3 b, M5]
      rngs at hb ⊢
      refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, by rw [stk, sp5]; exact hb.2.2.2.2⟩
      have hb3 := hb.2.2.2.1
      by_cases ho : opn = some i
      · rw [if_pos ho] at hb3 hsv
        rcases opR_bd C.hl opn with ⟨e, _⟩ | ⟨_, _, e, _⟩
        · rw [ho] at e; exact absurd e (by simp)
        · rw [e] at hb3; rw [hsv, if_neg hs0]; exact hb3
      · rw [if_neg ho] at hb3 hsv
        rw [if_pos hsv]; exact hb3
    · rw [if_pos ho] at hsv
      have := q6 (by rw [hsv]; exact hs0) c hc
      rwa [hsv, show slotA (1 + htChainOff l) + 32 * c = slotA (1 + htChainOff l + c) by simp only [slotA]; omega] at this

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
