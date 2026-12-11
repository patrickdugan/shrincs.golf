import ShrincsGolfCandidate.Match.Machine.TreeAllLeaves
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.MsSpecC

/-! # All of `ht_tree`: the leaves, then the search, which is taken as `MsSpecC cl`: the routine reloads its own registers after it -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

theorem VTAt.congr {s t : MachineState} {heap : Word} (hm : ∀ a, t.getMem a = s.getMem a) : ∀ (x : VT) (i : Nat), VTAt s heap x i → VTAt t heap x i
  | .low _ _, _, h => ⟨⟨(hm _).trans h.1.1, (hm _).trans h.1.2.1, (hm _).trans h.1.2.2⟩, (hm _).trans h.2⟩
  | .up _ x y, _, h => ⟨⟨(hm _).trans h.1.1, (hm _).trans h.1.2.1, (hm _).trans h.1.2.2⟩, VTAt.congr hm x _ h.2.1, VTAt.congr hm y _ h.2.2⟩
theorem PairAt.congr {s t : MachineState} {heap : Word} {T : Tr} {p : VT × VT} (hm : ∀ a, t.getMem a = s.getMem a) (h : PairAt s heap T p) : PairAt t heap T p :=
  ⟨h.fit, VTAt.congr hm _ _ h.left, VTAt.congr hm _ _ h.right⟩

namespace TreeT

/-- Numbers of the four trees. -/
theorem tree_nums {l : Nat} (hl : l < 4) : 2 * tip0 l ≤ 2 ^ htHeight l ∧ 128 * tip0 l ≤ 0x10000 ∧ 1 ≤ tip0 l := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
theorem leafSlot_tip {l i : Nat} (hl : l < 4) (hi : i < htN l) : 2 * tip0 l ≤ leafSlot l i := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> simp only [htN, leafSlot, leafIdx, shallow, htHeight, htDeep, tip0] at * <;> split_ifs <;> norm_num <;> omega

/-- The leaf below input `j` of the nonce node `i`. -/
def tipLeaf (l i j : Nat) : Nat := leafAtIdx l (htHeight l - Nat.log2 i - 1) (2 * (i - 2 ^ Nat.log2 i) + j)
def tipChk (l : Nat) : Bool := (List.range 1024).all fun i => if tip0 l ≤ i ∧ i < 2 * tip0 l then
  decide (tipLeaf l i 0 < htN l) && leafSlot l (tipLeaf l i 0) == 2 * i && decide (tipLeaf l i 1 < htN l) && leafSlot l (tipLeaf l i 1) == 2 * i + 1 else true
theorem tipChk_ok : ∀ l < 4, tipChk l = true := by decide +kernel
theorem tipLeaf_slot {l i : Nat} (hl : l < 4) (h1 : tip0 l ≤ i) (h2 : i < 2 * tip0 l) :
    (tipLeaf l i 0 < htN l ∧ leafSlot l (tipLeaf l i 0) = 2 * i) ∧ tipLeaf l i 1 < htN l ∧ leafSlot l (tipLeaf l i 1) = 2 * i + 1 := by
  have h := List.all_eq_true.mp (tipChk_ok l hl) i (List.mem_range.mpr (by have := tree_nums hl; omega))
  rw [if_pos ⟨h1, h2⟩] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem fst_getD (xs : List (Node × List Node)) (i : Nat) : (xs.map Prod.fst).getD i 0 = (xs.getD i (0, [])).1 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases xs[i]? <;> rfl
theorem snd_getD (xs : List (Node × List Node)) (i : Nat) : (xs.map Prod.snd).getD i [] = (xs.getD i (0, [])).2 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases xs[i]? <;> rfl

theorem tree_run {image : Image} {T : TreeEnt} (hT : TreeAt image T) (hP : TreePro image T) (hX : TreeEpi image T) {cl : List Reg} (hcl : ∀ r ∈ cl, r ∈ treeAll) (hx2c : Reg.x2 ∉ cl) (hMs : MsSpecC cl image T.ms_search) {s : MachineState} {F l tree H M : Nat} {pr op tab : Word}
    {seed : BitVec 128} {pre : Option Pre} {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds) (hl3 : 3 ≤ l) (htr : tree < 2 ^ 64)
    (hpc : s.pc = T.tree_in) (hgp : s.getReg .x3 = 0x1000#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112)) (htab : MsTabAt s tab l) (ht8 : tab.toNat % 8 = 0) (htlo : F + 112 ≤ tab.toNat)
    (hthi : tab.toNat + 640 ≤ MEMORY_BYTES) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 H) (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) (ha6 : s.getReg .x16 = tab) :
    SimRun image s (htTreeS searchP seed l tree pre ds) (trCyc l + msCyc l + trBl l) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), opR l opn, (H + 64, H + 64 * 2 ^ htHeight l),
        (MS_STATE, MS_TAB_END), (F - 160, F + 112)] ∧
      Cost c (trCyc l + msCyc l) (trBl l) ∧ LeavesAt t (BitVec.ofNat 64 H) l r.nds ∧
      (∀ lf, opn = some lf → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD lf []).getD c 0)) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 H) (htShape l) p) := by
  obtain ⟨n1, n2, n3⟩ := tree_nums C.hl
  have hF := C.Flo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hoR := opR_bd C.hl opn
  obtain ⟨t1, k1, hk1, a1, p1, r1, m1, R1, S1, z1⟩ := trP_spec hT hP s hpc hgp hsp C.F8 (by omega) C.Fhi ha0 ha1 ha2 ha3 ha4 ha5
  have I1 : LeavesInv F l tree H M pr op opn s 0 [] t1 := ⟨R1, r1, fun b hb => m1 b (by
      simp only [treeW] at hb; rngs at hb ⊢; omega), S1, z1, rfl, by simp, fun j hj => absurd hj (by omega), fun _ _ h => absurd h (by omega)⟩
  unfold htTreeS
  refine steps_run (m := nGrps l * 196573 + (4 + (msCyc l + (htShape l).hard + 15))) a1 ?_ (by unfold trCyc trBl; omega)
  refine VfCommonHelpers.SimRun.bind_flat (leaves_run hT C t1 I1 p1) ?_
  rintro t2 xs c2 ⟨p2, I2, hc2⟩ _
  obtain ⟨t3, a3, p3, r3, m3, x10, x11, x12⟩ := trT_spec hT t2 p2 I2.regs C.F8 C.Fhi
  obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step hT.ht_tree_c3 t3 p3
  have M4 : ∀ b, t4.getMem b = t2.getMem b := fun b => (m4 b).trans (m3 b)
  have R4 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (by decide)
  have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
  have sp4 : t4.getReg .x2 = BitVec.ofNat 64 F := (R4 _ (by decide)).trans I2.regs.r2
  have sp4n : (t4.getReg .x2).toNat = F := by rw [sp4, BitVec.toNat_ofNat]; omega
  have hlen := I2.len
  obtain ⟨nds, hnds⟩ : ∃ nds, xs.map Prod.fst = nds := ⟨_, rfl⟩
  have hnl : nds.length = htN l := by rw [← hnds, List.length_map, hlen]
  have hnt : ∀ x ∈ nds, InMerkle x := by
    rw [← hnds]; intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact I2.lt y hy
  have hnd : ∀ i < htN l, NodeAt t4 (BitVec.ofNat 64 (H + 32 * leafSlot l i)) (nds.getD i 0) := fun i hi => by
    have h := I2.nodes i hi
    rw [← fst_getD, hnds] at h
    exact ⟨(M4 _).trans h.1, (M4 _).trans h.2.1, (M4 _).trans h.2.2⟩
  have hHn : (BitVec.ofNat 64 H).toNat = H := by rw [BitVec.toNat_ofNat]; omega
  have htab4 : MsTabAt t4 tab l := fun i hi => by
    have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [M4, I2.mem _ (by
      simp only [treeW]; rngs; rw [hn]
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩
      · rcases hoR with ⟨_, e⟩ | ⟨e1, e2, _⟩
        · rw [e]; exact Or.inr (Nat.zero_le _)
        · omega
      · have : 2 ^ htHeight l ≤ 1024 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
        omega)]
    exact htab i hi
  have run := hMs t4 (htCtx l tree nds) (htShape l) (htHeight l) l tree tab (BitVec.ofNat 64 H) p4 ((R4 _ (by decide)).trans I2.regs.r3) (.ht l tree nds C.hl htr) (by have := C.hl; omega) htab4 ht8 (by rw [sp4n]; omega) hthi
    (by rw [hHn]; omega) (by rw [hHn]; omega) (by rw [hHn]; simp only [MS_STATE]; omega)
    (fun i h1 h2 => by
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := tipLeaf_slot C.hl h1 h2
      have g1 := hnd _ b1
      have g2 := hnd _ b3
      rw [b2, show 32 * (2 * i) = 64 * i by omega, BitVec.ofNat_add] at g1
      rw [b4, show 32 * (2 * i + 1) = 64 * i + 32 by omega, BitVec.ofNat_add] at g2
      exact ⟨g1, g2⟩)
    ⟨by rw [sp4n]; exact hF8, by rw [sp4n]; omega, by rw [sp4n]; omega⟩
    ((k4 _ (by decide)).trans (x10.trans (I2.tab.trans ha6))) ((k4 _ (by decide)).trans x11) ((k4 _ (by decide)).trans x12)
  simp only [hnds]
  refine steps_run (m := msCyc l + (htShape l).hard + 15) (a3.trans a4) ?_ (by omega)
  have run' := run.map (fun t => (⟨nds, xs.map Prod.snd, t⟩ : TreeOut))
  rw [map_eq_bind_pure_comp] at run'
  refine (SimRun.then_steps_var (M := 15) run' ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t5 r c5 ⟨top, ⟨⟨p5, r5, m5⟩, hc5, q5⟩, rfl⟩ _
  rw [hHn, stk, sp4n] at m5
  obtain ⟨t6, k6, hk6, a6, p6, r6, m6, z2, zs⟩ := trX_spec hT hX t5 (by rw [p5, ra4, BitVec.add_assoc]; rfl) ((r5 _ hx2c).trans sp4) C.F8 C.Fhi
  -- memory since the end of the leaf loop
  have M6 : MemEqOutside [(0x1000, 0x1060), (H + 64, H + 64 * tip0 l), (MS_STATE, MS_TAB_END), (F - 144, F)] t2 t6 := fun b hb => by rw [m6, m5 b hb, M4]
  simp only [MS_STATE, MS_TAB_END] at M6 ⊢
  have sv : ∀ p ∈ treeSave, t6.getReg p.1 = s.getReg p.1 := fun p hp => by
    have h104 : p.2 ≤ 80 := by revert p; decide
    rw [zs p hp, ← m6, M6 _ (by rngs; natw; omega)]
    exact I2.saved p hp
  refine ⟨k6, k6, t6, hk6, a6, ⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ?_, ⟨hnl, hnt, fun i hi => ?_⟩, fun lf hlf c hc => ?_, ?_⟩
  · rw [p6, sv (.x1, 0) (by decide)]
  · by_cases h2 : r = .x2
    · rw [h2, z2, hsp]
    by_cases hs : r ∈ treeSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      exact sv p hp
    · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
      have hA : r ∉ treeAll := fun h => (h1 r h).elim hr (fun h => h.elim h2 hs)
      rw [r6 r (by simp only [List.mem_cons, not_or]; exact ⟨h2, fun h => hr (h ▸ by decide), hs⟩), r5 r (fun h => hA (hcl r h)), R4 r hr, I2.keep r hA]
  · have hb' := hb
    rngs at hb'
    rw [M6 b (by rngs; omega), I2.mem b (by simp only [treeW]; rngs; exact ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2.1, hb'.2.2.2.2.1, hb'.2.2.2.2.2.1, hb'.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2.2⟩)]
  · refine cost_mono (cost_add (cost_steps _ _) (cost_add hc2 (cost_add (cost_steps _ _) (cost_add hc5 (cost_steps _ _))))) ?_ ?_ <;> (try unfold trCyc) <;> (try unfold trBl) <;> omega
  · have hb := leafSlot_bd C.hl hi
    have hb2 := leafSlot_tip C.hl hi
    have h := I2.nodes i hi
    rw [← fst_getD, hnds] at h
    rw [← BitVec.ofNat_add, show 2 ^ (htHeight l - shallow l i) + leafIdx l i = leafSlot l i from rfl]
    refine h.of_memEqOutside M6 ?_ ?_ ?_ <;> rngs <;> natw <;> omega
  · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
    have hsA : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
    have h := I2.opened lf hlf (C.hopn lf hlf).1 c hc
    rw [snd_getD]
    refine h.of_memEqOutside M6 ?_ ?_ ?_ <;> rw [hsA] <;> rngs <;> natw <;> omega
  · have x6 : t6.getReg .x10 = t5.getReg .x10 := r6 _ (by decide)
    cases top with
    | none => exact x6.trans q5
    | some p => exact ⟨x6.trans q5.1, q5.2.congr m6⟩

/-- `tree_run` for the keygen routine, which saves and restores `ra` only: the registers `x8, x9, x18 … x25` and `sp` are not restored. -/
theorem tree_runK {image : Image} {T : TreeEnt} (hT : TreeAt image T) (hP : TreeProK image T) (hX : TreeEpiK image T) {cl : List Reg} (hcl : ∀ r ∈ cl, r ∈ callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]) (hx2c : Reg.x2 ∉ cl) (hMs : MsSpecC cl image T.ms_search) {s : MachineState} {F l tree H M : Nat} {pr op tab : Word}
    {seed : BitVec 128} {pre : Option Pre} {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds) (hl3 : 3 ≤ l) (htr : tree < 2 ^ 64)
    (hpc : s.pc = T.tree_in) (hgp : s.getReg .x3 = 0x1000#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112)) (htab : MsTabAt s tab l) (ht8 : tab.toNat % 8 = 0) (htlo : F + 112 ≤ tab.toNat)
    (hthi : tab.toNat + 640 ≤ MEMORY_BYTES) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 H) (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) (ha6 : s.getReg .x16 = tab) :
    SimRun image s (htTreeS searchP seed l tree pre ds) (trCyc l + msCyc l + trBl l) (fun t r c =>
      Ret s t (callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]) [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), opR l opn, (H + 64, H + 64 * 2 ^ htHeight l),
        (MS_STATE, MS_TAB_END), (F - 160, F + 112)] ∧
      Cost c (trCyc l + msCyc l) (trBl l) ∧ LeavesAt t (BitVec.ofNat 64 H) l r.nds ∧
      (∀ lf, opn = some lf → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD lf []).getD c 0)) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 H) (htShape l) p) := by
  obtain ⟨n1, n2, n3⟩ := tree_nums C.hl
  have hF := C.Flo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hoR := opR_bd C.hl opn
  obtain ⟨t1, k1, hk1, a1, p1, r1, m1, R1, z0, z1⟩ := trPK_spec hT hP s hpc hgp hsp C.F8 (by omega) C.Fhi ha0 ha1 ha2 ha3 ha4 ha5
  -- the leaf loop and the search run against `s'`, for which the frame holds all the registers of `treeSave`
  obtain ⟨s', w1, w2, w3, w4, S1⟩ := fakeSaved s t1 F z0
  obtain ⟨d1, d2, d3, d4⟩ := C.still (t := s') (fun a _ => w1 a)
  have C' : TreeCtx s' F l tree H M pr op seed pre opn ds := ⟨C.hl, C.F8, C.Flo, C.Fhi, C.M8, C.Mlo, C.Mhi, C.hH, d1, d2,
    fun p hp => ⟨(C.hpre p hp).1, (C.hpre p hp).2.1, d3 p hp⟩,
    fun lf h => ⟨(C.hopn lf h).1, (C.hopn lf h).2.1, d4 (by rw [h]; exact Option.some_ne_none lf)⟩, C.hds, C.hpr, C.hprg, C.hop⟩
  have I1 : LeavesInv F l tree H M pr op opn s' 0 [] t1 := ⟨R1, fun r hr => (r1 r hr).trans (w2 r hr).symm, fun b hb => (m1 b (by
      simp only [treeW] at hb; rngs at hb ⊢; omega)).trans (w1 b).symm, S1, z1.trans w4.symm, rfl, by simp, fun j hj => absurd hj (by omega), fun _ _ h => absurd h (by omega)⟩
  unfold htTreeS
  refine steps_run (m := nGrps l * 196573 + (4 + (msCyc l + (htShape l).hard + 15))) a1 ?_ (by unfold trCyc trBl; omega)
  refine VfCommonHelpers.SimRun.bind_flat (leaves_run hT C' t1 I1 p1) ?_
  rintro t2 xs c2 ⟨p2, I2, hc2⟩ _
  obtain ⟨t3, a3, p3, r3, m3, x10, x11, x12⟩ := trT_spec hT t2 p2 I2.regs C.F8 C.Fhi
  obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step hT.ht_tree_c3 t3 p3
  have M4 : ∀ b, t4.getMem b = t2.getMem b := fun b => (m4 b).trans (m3 b)
  have R4 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (by decide)
  have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
  have sp4 : t4.getReg .x2 = BitVec.ofNat 64 F := (R4 _ (by decide)).trans I2.regs.r2
  have sp4n : (t4.getReg .x2).toNat = F := by rw [sp4, BitVec.toNat_ofNat]; omega
  have hlen := I2.len
  obtain ⟨nds, hnds⟩ : ∃ nds, xs.map Prod.fst = nds := ⟨_, rfl⟩
  have hnl : nds.length = htN l := by rw [← hnds, List.length_map, hlen]
  have hnt : ∀ x ∈ nds, InMerkle x := by
    rw [← hnds]; intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact I2.lt y hy
  have hnd : ∀ i < htN l, NodeAt t4 (BitVec.ofNat 64 (H + 32 * leafSlot l i)) (nds.getD i 0) := fun i hi => by
    have h := I2.nodes i hi
    rw [← fst_getD, hnds] at h
    exact ⟨(M4 _).trans h.1, (M4 _).trans h.2.1, (M4 _).trans h.2.2⟩
  have hHn : (BitVec.ofNat 64 H).toNat = H := by rw [BitVec.toNat_ofNat]; omega
  have htab4 : MsTabAt t4 tab l := fun i hi => by
    have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [M4, I2.mem _ (by
      simp only [treeW]; rngs; rw [hn]
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩
      · rcases hoR with ⟨_, e⟩ | ⟨e1, e2, _⟩
        · rw [e]; exact Or.inr (Nat.zero_le _)
        · omega
      · have : 2 ^ htHeight l ≤ 1024 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
        omega), w1]
    exact htab i hi
  have run := hMs t4 (htCtx l tree nds) (htShape l) (htHeight l) l tree tab (BitVec.ofNat 64 H) p4 ((R4 _ (by decide)).trans I2.regs.r3) (.ht l tree nds C.hl htr) (by have := C.hl; omega) htab4 ht8 (by rw [sp4n]; omega) hthi
    (by rw [hHn]; omega) (by rw [hHn]; omega) (by rw [hHn]; simp only [MS_STATE]; omega)
    (fun i h1 h2 => by
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := tipLeaf_slot C.hl h1 h2
      have g1 := hnd _ b1
      have g2 := hnd _ b3
      rw [b2, show 32 * (2 * i) = 64 * i by omega, BitVec.ofNat_add] at g1
      rw [b4, show 32 * (2 * i + 1) = 64 * i + 32 by omega, BitVec.ofNat_add] at g2
      exact ⟨g1, g2⟩)
    ⟨by rw [sp4n]; exact hF8, by rw [sp4n]; omega, by rw [sp4n]; omega⟩
    ((k4 _ (by decide)).trans (x10.trans ((I2.tab.trans w4).trans ha6))) ((k4 _ (by decide)).trans x11) ((k4 _ (by decide)).trans x12)
  simp only [hnds]
  refine steps_run (m := msCyc l + (htShape l).hard + 15) (a3.trans a4) ?_ (by omega)
  have run' := run.map (fun t => (⟨nds, xs.map Prod.snd, t⟩ : TreeOut))
  rw [map_eq_bind_pure_comp] at run'
  refine (SimRun.then_steps_var (M := 15) run' ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t5 r c5 ⟨top, ⟨⟨p5, r5, m5⟩, hc5, q5⟩, rfl⟩ _
  rw [hHn, stk, sp4n] at m5
  obtain ⟨t6, k6, hk6, a6, p6, r6, m6, zs⟩ := hX t5 F (by rw [p5, ra4, BitVec.add_assoc]; rfl) ((r5 _ hx2c).trans sp4) C.F8 C.Fhi
  -- memory since the end of the leaf loop
  have M6 : MemEqOutside [(0x1000, 0x1060), (H + 64, H + 64 * tip0 l), (MS_STATE, MS_TAB_END), (F - 144, F)] t2 t6 := fun b hb => by rw [m6, m5 b hb, M4]
  simp only [MS_STATE, MS_TAB_END] at M6 ⊢
  have sv : ∀ p ∈ treeSaveK, t6.getReg p.1 = s'.getReg p.1 := fun p hp => by
    have h104 : p.2 ≤ 80 := by revert p; decide
    have hp' : p ∈ treeSave := by revert p; decide
    rw [zs p hp, ← m6, M6 _ (by rngs; natw; omega)]
    exact I2.saved p hp'
  refine ⟨k6, k6, t6, hk6, a6, ⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ?_, ⟨hnl, hnt, fun i hi => ?_⟩, fun lf hlf c hc => ?_, ?_⟩
  · rw [p6]
    exact congrArg (fun x : Word => x &&& ~~~1#64) ((sv (.x1, 0) (by decide)).trans w3)
  · have h1 : ∀ r ∈ callerClob, r ∈ callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] := by decide
    have h2 : ∀ r ∈ treeAll, r ∈ callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] := by decide
    have hcc : r ∉ callerClob := fun h => hr (h1 r h)
    have hta : r ∉ treeAll := fun h => hr (h2 r h)
    have hx : r ∉ [Reg.x1] := by
      intro h
      rw [List.mem_singleton] at h
      subst h
      exact hr (by decide)
    rw [r6 r hx, r5 r (fun h => hr (hcl r h)), R4 r hcc, I2.keep r hta]
    exact w2 r hta
  · have hb' := hb
    rngs at hb'
    rw [M6 b (by rngs; omega), I2.mem b (by simp only [treeW]; rngs; exact ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2.1, hb'.2.2.2.2.1, hb'.2.2.2.2.2.1, hb'.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2.2⟩), w1]
  · refine cost_mono (cost_add (cost_steps _ _) (cost_add hc2 (cost_add (cost_steps _ _) (cost_add hc5 (cost_steps _ _))))) ?_ ?_ <;> (try unfold trCyc) <;> (try unfold trBl) <;> omega
  · have hb := leafSlot_bd C.hl hi
    have hb2 := leafSlot_tip C.hl hi
    have h := I2.nodes i hi
    rw [← fst_getD, hnds] at h
    rw [← BitVec.ofNat_add, show 2 ^ (htHeight l - shallow l i) + leafIdx l i = leafSlot l i from rfl]
    refine h.of_memEqOutside M6 ?_ ?_ ?_ <;> rngs <;> natw <;> omega
  · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
    have hsA : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
    have h := I2.opened lf hlf (C.hopn lf hlf).1 c hc
    rw [snd_getD]
    refine h.of_memEqOutside M6 ?_ ?_ ?_ <;> rw [hsA] <;> rngs <;> natw <;> omega
  · have x6 : t6.getReg .x10 = t5.getReg .x10 := r6 _ (by decide)
    cases top with
    | none => exact x6.trans q5
    | some p => exact ⟨x6.trans q5.1, q5.2.congr m6⟩

end TreeT

end ShrincsGolfCandidate.S2769.Machine
