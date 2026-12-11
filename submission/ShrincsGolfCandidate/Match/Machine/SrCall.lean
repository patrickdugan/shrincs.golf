import ShrincsGolfCandidate.Match.Machine.SrShared
import ShrincsGolfCandidate.Match.Machine.SrTwins

/-!
# Tree search: calls between the routines, `ms_base`, `ms_twins`, and the statements of part 2

Proved here: `callS`, `base_spec`, `twins_spec`. The other small routines are stated at the end, as propositions about one image, base and table: `KidsSpec`, `AppendSpec`,
`LinkSpec`, `PairSpec`, `NextSpec`, `NextEnd`, `ReadSpec`. **Use them as hypotheses until `SrChain*.lean` proves them** (`kids_spec : KidsSpec image b T` and so on).
`ms_mark` is in `SrBatchLoop.lean` (part 5), `ms_hjoin` and `ms_htip` in `SrLazyHash.lean` (part 3).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

theorem adAdd (b : Word) (i j : Nat) : ad (ad b i) j = ad b (i + j) := by
  unfold ad; rw [BitVec.add_assoc, bv_ofNat_add, Nat.mul_add]

/-- A return address inside the code is even. -/
theorem adEven {code : List (BitVec 32)} (hc : CodeAt image b code) (i : Nat) : ad b i &&& ~~~1#64 = ad b i :=
  S2795.Machine.MemPreds.bv_and_not_one_of_even (by
    have h4 : b.toNat % 4 = 0 := hc.2.1
    rw [ad, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-- `jal ra` at instruction `i` of a routine at `b`. -/
theorem callS {code : List (BitVec 32)} {off : BitVec 21} {w : BitVec 32} {i : Nat} (hc : CodeAt image b code) (hw : code[i]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = ad b i) :
    ∃ t, SafeSteps image s 1 1 t ∧ t.pc = ad b i + signExtend21 off ∧ t.getReg .x1 = ad b (i + 1) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, SafeSteps.of_jal_ra (off := off) ((CodeAt.fetch_at hc i w hw s hpc).trans hd), by rw [← hpc]; rfl, ?_, fun r hr => ?_, fun a => rfl⟩
  · rw [← adAdd b i 1, ← hpc]; rfl
  · rw [MachineState.getReg_setPC]
    have : r ≠ .x1 := by simpa using hr
    cases r <;> first | rfl | exact absurd rfl this

/-- `callS` for a call in the body of `ms_search`. -/
theorem _root_.ShrincsGolfCandidate.S2769.Machine.Sr.SearchAt.callS {off : BitVec 21} {w : BitVec 32} {i : Nat} (hc : SearchAt image b) (hw : CODE_ms_search[i]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x1 off))) (s : MachineState) (hpc : s.pc = ad b i) (hi : 39 ≤ i ∧ i + 1 ≤ 321 := by decide) :
    ∃ t, SafeSteps image s 1 1 t ∧ t.pc = ad b i + signExtend21 off ∧ t.getReg .x1 = ad b (i + 1) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 : ((CODE_ms_search.drop i).take 1)[0]? = some w := by
    rw [List.getElem?_take, if_pos (by decide), List.getElem?_drop]; exact hw
  obtain ⟨t, h1, h2, h3, h4⟩ := _root_.ShrincsGolfCandidate.S2769.Machine.Sr.callS (b := ad b i) (i := 0) (hc.sub i 1 hi) h0 hd s (hpc.trans (BitVec.add_zero _).symm)
  refine ⟨t, h1, ?_, ?_, h4⟩
  · rw [h2]; exact congrArg (· + signExtend21 off) (BitVec.add_zero _)
  · rw [h3]; exact adAdd b i 1

/-- `adEven` from the body of `ms_search`. -/
theorem _root_.ShrincsGolfCandidate.S2769.Machine.Sr.SearchAt.even (hc : SearchAt image b) (i : Nat) : ad b i &&& ~~~1#64 = ad b i :=
  S2795.Machine.MemPreds.bv_and_not_one_of_even (by
    have h4 : (ad b 39).toNat % 4 = 0 := hc.body.2.1
    rw [ad, BitVec.toNat_add, BitVec.toNat_ofNat] at h4
    rw [ad, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-! ### `ms_base` -/

theorem log2_lt {T : Tab} (h : TabOK T) {i : Nat} (hi : T.Nd i) : i.log2 < 10 := by
  have := h.tip0.2
  have := hi.2
  have := hi.1
  exact (Nat.log2_lt (by omega)).mpr (by omega)

/-- Word `k` of the row of node `i`. -/
theorem rowW {T : Tab} (h : TabOK T) {s : MachineState} (e : Env T s) {i k : Nat} (hi : T.Nd i) (hk : k < 8) : s.getMem (BitVec.ofNat 64 (T.row i + 8 * k)) = T.w i.log2 k :=
  e.tab _ (log2_lt h hi) k hk

theorem rowOk {T : Tab} (h : TabOK T) {i k : Nat} (hi : T.Nd i) (hk : k < 8) : Ok (BitVec.ofNat 64 (T.row i + 8 * k)) := by
  have h1 := log2_lt h hi
  obtain ⟨h2a, h2b, h2c⟩ := h.tb
  exact ok (by unfold Tab.row; omega) (by unfold Tab.row; omega) (by unfold Tab.row; rcases h2c with h2c | h2c <;> omega)

shrincs_block baS := symRun {} (CODE_ms_base.take 4) 0x1000#64 4

/-- `ms_base`, from the two table words that it reads. -/
theorem base_core (hc : SrAt image b) {T : Tab} (h : TabOK T) {s : MachineState} {i : Nat} (hi : T.Nd i) (w0 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 0)) = T.w i.log2 0)
    (w1 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 1)) = T.w i.log2 1) (hA : AtN T s i) (hpc : s.pc = ad b 342) :
    ∃ t, SafeSteps image s 5 8 t ∧ t.getReg .x13 = BitVec.ofNat 64 (T.eb i) ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have v0 := rowOk h hi (k := 0) (by omega)
  have v1 := rowOk h hi (k := 1) (by omega)
  rw [Nat.mul_zero, Nat.add_zero] at v0 w0
  rw [Nat.mul_one, ← ad8] at v1 w1
  rw [← hA.2] at v0 w0 v1 w1
  have r := symRun_safe_reloc baS rfl (CodeAt.sub hc.base 0 4 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligsSafe, baS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨v0, v1⟩)
  have p : baS.res.pc.eval s + (ad b 342 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 342) 4 := by dsimp only [baS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  refine ⟨_, r.trans (SafeSteps.of_ret hc.base 4 rfl _ p), ?_, rfl, SymState.regsPreserved (clob := [.x5, .x6, .x13]) rfl s _, fun a => rfl⟩
  rw [← (h.eb i hi).1, ← w0, ← w1, ← hA.1]; rfl

/-- **`ms_base`.** -/
theorem base_spec (hc : SrAt image b) {T : Tab} (h : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 342) :
    ∃ t, SafeSteps image s 5 8 t ∧ t.getReg .x13 = BitVec.ofNat 64 (T.eb i) ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  base_core hc h hi (rowW h e hi (by omega)) (rowW h e hi (by omega)) hA hpc

/-! ### `ms_twins` -/

shrincs_block tw0 := symRun {} (CODE_ms_twins.take 1) 0x1000#64 1
shrincs_block tw1 := symRun {} ((CODE_ms_twins.drop 2).take 4) 0x1000#64 4

theorem code_twins : CODE_ms_twins.drop 6 = CODE_sort := by decide +kernel

open Classical in
/-- **`ms_twins`.** The first `m` entries of node `i`: the twin bit is set exactly where a value occurs twice, and a7 tells if there is such an entry. -/
theorem twins_spec (hc : SrAt image b) {T : Tab} (h : TabOK T) {s : MachineState} {i m : Nat} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 458)
    (r25 : s.getReg .x25 = BitVec.ofNat 64 m) (hm : m ≤ T.room i) (hm' : m ≤ 17408) :
    ∃ t n k, n ≤ k ∧ k ≤ Nat.clog 2 m * (16 * m + 21) + 36 * m + 17 ∧ SafeSteps image s n k t ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s (T.eb i)) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16)) = if Dup (keyAt s (T.eb i)) m j then setTbit (s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16))) else s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16))) ∧
      Ret s t leafClob [(T.F + 120, T.F + 128), (MS_SA, MS_HN), (T.eb i, T.eb i + 24 * m)] := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hSA : MS_SA = 0x13a000 := rfl
  have hSB : MS_SB = 0x15c000 := rfl
  have hHN : MS_HN = 0x17e000 := rfl
  obtain ⟨F8, F0, F1⟩ := h.F
  obtain ⟨-, e8, e0, e1⟩ := h.eb i hi
  -- save ra
  have r0 := symRun_safe_reloc tw0 rfl (CodeAt.sub hc.twins 0 1 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligsSafe, tw0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; rw [e.sp]; exact (ad8 T.F 120).symm ▸ ok (by omega) (by omega))
  have p0 : tw0.res.pc.eval s + (ad b 458 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 458) 1 := by dsimp only [tw0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p0] at r0
  have g0 : RegsPreserved [] s (tw0.res.st.toState s (ad (ad b 458) 1)) := SymState.regsPreserved rfl s _
  have m0 : ∀ a, (tw0.res.st.toState s (ad (ad b 458) 1)).getMem a = if a = BitVec.ofNat 64 (T.F + 120) then s.getReg .x1 else s.getMem a := fun a => by
    rw [← ad8, ← e.sp]; rfl
  have q0 : (tw0.res.st.toState s (ad (ad b 458) 1)).pc = ad (ad b 458) 1 := rfl
  generalize tw0.res.st.toState s (ad (ad b 458) 1) = s0 at *
  have o0 : MemEqOutside [(T.F + 120, T.F + 128)] s s0 := memOut m0 (by omega) (by omega)
  -- ms_base
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callS (i := 1) hc.twins rfl rfl s0 q0
  have k1 : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => (g1 r (by simpa using hr)).trans (g0 r (by simp))
  have o1 : MemEqOutside [(T.F + 120, T.F + 128)] s s1 := fun a ha => (m1 a).trans (o0 a ha)
  have e1' : ∀ k < 8, s1.getMem (BitVec.ofNat 64 (T.row i + 8 * k)) = T.w i.log2 k := fun k hk => by
    have h1 := log2_lt h hi
    have h2 := h.tb
    have h3 := (h.tbo (T.row i + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
    unfold Scr at h3
    rw [o1 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by unfold Tab.row; omega)]; dsimp only; omega)]
    exact rowW h e hi hk
  have q1' : s1.pc = ad b 342 := by
    rw [q1]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  obtain ⟨s2, r2, x13, q2, g2, m2⟩ := base_core hc h hi (e1' 0 (by omega)) (e1' 1 (by omega)) ⟨(k1 _ (by decide)).trans hA.1, (k1 _ (by decide)).trans hA.2⟩ q1'
  rw [ra1, adEven hc.twins] at q2
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x6, .x13], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g2 r (by simp [hr])).trans (k1 r hr.1)
  have o2 : MemEqOutside [(T.F + 120, T.F + 128)] s s2 := fun a ha => (m2 a).trans (o1 a ha)
  have l2 : s2.getMem (s2.getReg .x2 + 120#64) = s.getReg .x1 := by rw [k2 _ (by decide), e.sp]; exact (congrArg s2.getMem (ad8 T.F 120)).trans (by rw [m2, m1, m0, if_pos rfl])
  -- restore ra, set the registers of the sort
  have r3 := symRun_safe_reloc tw1 rfl (CodeAt.sub hc.twins 2 4 (by decide)) s2 q2
    (by simp only [Result.obligsSafe, tw1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; rw [k2 _ (by decide), e.sp]; exact (ad8 T.F 120).symm ▸ ok (by omega) (by omega))
  have p3 : tw1.res.pc.eval s2 + (ad b 458 + BitVec.ofNat 64 (4 * 2) - 0x1000#64) = ad (ad b 458) 6 := by dsimp only [tw1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p3] at r3
  have g3 : RegsPreserved [.x1, .x10, .x11, .x17] s2 (tw1.res.st.toState s2 (ad (ad b 458) 6)) := SymState.regsPreserved rfl s2 _
  have m3 : ∀ a, (tw1.res.st.toState s2 (ad (ad b 458) 6)).getMem a = s2.getMem a := fun a => rfl
  have x1 : (tw1.res.st.toState s2 (ad (ad b 458) 6)).getReg .x1 = s.getReg .x1 := Eq.trans rfl l2
  have x10 : (tw1.res.st.toState s2 (ad (ad b 458) 6)).getReg .x10 = BitVec.ofNat 64 MS_SA := rfl
  have x11 : (tw1.res.st.toState s2 (ad (ad b 458) 6)).getReg .x11 = BitVec.ofNat 64 MS_SB := rfl
  have x17 : (tw1.res.st.toState s2 (ad (ad b 458) 6)).getReg .x17 = 0#64 := rfl
  have q3 : (tw1.res.st.toState s2 (ad (ad b 458) 6)).pc = ad (ad b 458) 6 := rfl
  generalize tw1.res.st.toState s2 (ad (ad b 458) 6) = s3 at *
  have o3 : MemEqOutside [(T.F + 120, T.F + 128)] s s3 := fun a ha => (m3 a).trans (o2 a ha)
  have cs : CodeAt image (ad (ad b 458) 6) CODE_sort := by
    have := CodeAt.sub hc.twins 6 66 (by decide)
    rwa [show (CODE_ms_twins.drop 6).take 66 = CODE_sort by rw [code_twins]; rfl] at this
  have hE : ∀ y, T.eb i ≤ y → y < T.eb i + 24 * m → s3.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y h1 h2 =>
    o3 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)
  have hK : ∀ j < m, keyAt s3 (T.eb i) j = keyAt s (T.eb i) j := fun j hj => by unfold keyAt; rw [hE _ (by omega) (by omega), hE _ (by omega) (by omega)]
  have hD : ∀ j < m, (Dup (keyAt s3 (T.eb i)) m j ↔ Dup (keyAt s (T.eb i)) m j) := fun j hj =>
    exists_congr fun y => and_congr_right fun hy => by rw [hK y hy, hK j hj]
  obtain ⟨t, k, hk, r4, t17, tE, tp, tr, tm⟩ := sort_spec cs (s := s3) (a := MS_SA) (c := MS_SB) (eb := T.eb i) (m := m)
    ⟨by decide, by decide, e8, by omega, by omega, by omega, by omega, by omega, by omega⟩ q3 (by rw [g3 _ (by decide), k2 _ (by decide), r25]) x10 x11
    (by rw [g3 _ (by decide), x13]) x17
  refine ⟨t, _, _, ?_, ?_, (((r0.trans r1).trans r2).trans r3).trans r4, ?_, fun j hj => ?_, by rw [tp, x1], fun r hr => ?_, fun a ha => ?_⟩
  · simp only [tw0.res, tw1.res]; omega
  · simp only [tw0.res, tw1.res]; omega
  · rw [t17]
    have : (∃ j < m, Dup (keyAt s3 (T.eb i)) m j) ↔ ∃ j < m, Dup (keyAt s (T.eb i)) m j := exists_congr fun j => and_congr_right fun hj => hD j hj
    by_cases c : ∃ j < m, Dup (keyAt s (T.eb i)) m j
    · rw [if_pos c, if_pos (this.mpr c)]
    · rw [if_neg c, if_neg (fun h => c (this.mp h))]
  · obtain ⟨t0, t1, t2⟩ := tE j hj
    refine ⟨t0.trans (hE _ (by omega) (by omega)), t1.trans (hE _ (by omega) (by omega)), ?_⟩
    rw [t2, hE _ (by omega) (by omega)]
    by_cases c : Dup (keyAt s (T.eb i)) m j
    · rw [if_pos c, if_pos ((hD j hj).mpr c)]
    · rw [if_neg c, if_neg (fun h => c ((hD j hj).mp h))]
  · rw [tr r hr]
    by_cases c : r = .x1
    · rw [c, x1]
    · simp only [leafClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [g3 r (by simp [hr, c]), k2 r (by simp [hr, c])]
  · have a1 := ha (T.F + 120, T.F + 128) (by simp)
    have a2 := ha (MS_SA, MS_HN) (by simp)
    have a3 := ha (T.eb i, T.eb i + 24 * m) (by simp)
    dsimp only at a1 a2 a3
    rw [tm a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega), o3 a (fun r hr => by rw [List.mem_singleton.mp hr]; exact a1)]

/-! ### Statements of part 2 -/

/-- The run from `s` to `t` takes at most `K` cycles. -/
def Run (image : Image) (s t : MachineState) (K : Nat) : Prop := ∃ n k, n ≤ k ∧ k ≤ K ∧ SafeSteps image s n k t

/-- What a list of entries keeps while chains change: values and indices. `g` names the field that stays. -/
def SameF (g : Nat) (s t : MachineState) (eb n : Nat) : Prop := ∀ k < n, fld g t eb k = fld g s eb k

section
variable (image : Image) (b : Word) (T : Tab)

/-- **`ms_kids`** at a join node, the root included: addresses of entry `x` of the left child and entry `y` of the right child. -/
def KidsSpec : Prop := ∀ (s : MachineState) (i x y : Nat), s.pc = ad b 347 → Env T s → 1 ≤ i → i < T.tip0 → AtN T s i → s.getReg .x10 = BitVec.ofNat 64 x → s.getReg .x11 = BitVec.ofNat 64 y →
  ∃ t, Run image s t 21 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * x) ∧ t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * y) ∧
    t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x10, .x11, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a

/-- **`ms_append`**: one more entry. `rd` entries are linked, as before. -/
def AppendSpec : Prop := ∀ (s : MachineState) (i rd : Nat) (es : List PEnt) (e : PEnt), s.pc = ad b 395 → Env T s → T.Nd i → AtS T s i es.length → NodeL T s i rd es → es.length < T.room i →
  s.getReg .x10 = nodeLo0 e.v → s.getReg .x11 = nodeLo1 e.v → nodeHiBit e.v = 0 → s.getReg .x12 = BitVec.ofNat 64 (e.li + 2 ^ 16 * e.ri) → e.li < 2 ^ 16 → e.ri < 2 ^ 16 →
  ∃ t, Run image s t 19 ∧ AtS T t i (es.length + 1) ∧ t.getReg .x13 = BitVec.ofNat 64 (T.eb i) ∧ NodeL T t i rd (es ++ [e]) ∧
    Ret s t [.x5, .x6, .x13, .x25] [(T.eb i + 24 * es.length, T.eb i + 24 * es.length + 24), (Tab.sa i, Tab.sa i + 8)]

/-- **`ms_link`**: entry `j` goes to the end of its bucket. `f = 32`: lazy buckets. `f = 48`: usable buckets. `L`: the entries that are linked, in order. -/
def LinkSpec : Prop := ∀ (s : MachineState) (i j f B : Nat) (es : List PEnt) (L : List Nat), s.pc = ad b 408 → Env T s → T.Nd i → AtN T s i →
  (f = 32 ∧ B = T.lb i ∧ s.getReg .x15 = T.w i.log2 4 ∨ f = 48 ∧ B = T.ub i ∧ s.getReg .x15 = T.w i.log2 7) → s.getReg .x14 = BitVec.ofNat 64 f →
  s.getReg .x13 = BitVec.ofNat 64 (T.eb i) → s.getReg .x31 = BitVec.ofNat 64 (2 ^ T.bt i - 1) → s.getReg .x10 = BitVec.ofNat 64 j →
  EntsAt s (T.eb i) es → es.length ≤ T.room i → j < es.length → (∀ k ∈ L, k < es.length) → L.Nodup → j ∉ L → fld f s (T.eb i) j = 0 → Bkts f s B (T.eb i) (T.bt i) es L →
  ∃ t, Run image s t 30 ∧ t.getReg .x30 = BitVec.ofNat 64 (8 * ((es.getD j default).v.toNat % 2 ^ T.bt i)) ∧ EntsAt t (T.eb i) es ∧ Bkts f t B (T.eb i) (T.bt i) es (L ++ [j]) ∧
    (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t (T.eb i) es.length) ∧ (∀ k < es.length, k ∉ L → fld f t (T.eb i) k = fld f s (T.eb i) k) ∧
    Ret s t [.x5, .x6, .x7, .x10, .x28, .x29, .x30] [(B, B + 8 * 2 ^ T.bt i), (T.eb i, T.eb i + 24 * es.length)]

/-- **`ms_pair`**: the first waiting pair. -/
def PairSpec : Prop := ∀ (s : MachineState) (i st : Nat) (p : Nat × Nat) (q : List (Nat × Nat)), s.pc = ad b 530 → 1 ≤ i → i < T.tip0 → s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) →
  s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st (p :: q) →
  ∃ t, Run image s t 10 ∧ t.getReg .x10 = BitVec.ofNat 64 p.1 ∧ t.getReg .x11 = BitVec.ofNat 64 p.2 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x10, .x11] s t ∧
    ∀ a, t.getMem a = s.getMem a

/-- **`ms_next_pair`, first part**, up to the first instruction of `ms_hjoin`: the pair is taken from the queue; a0, a1 = addresses of its entries. The return address and the indices
wait in the frame for `NextEnd`. -/
def NextSpec : Prop := ∀ (s : MachineState) (i st : Nat) (p : Nat × Nat) (q : List (Nat × Nat)), s.pc = ad b 540 → Env T s → 1 ≤ i → i < T.tip0 → AtN T s i →
  s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st (p :: q) →
  (∀ r ∈ p :: q, r.1 < T.room (2 * i) ∧ r.2 < T.room (2 * i + 1)) →
  s.getReg .x10 = BitVec.ofNat 64 p.1 → s.getReg .x11 = BitVec.ofNat 64 p.2 →
  ∃ t, Run image s t 36 ∧ t.pc = ad b 359 ∧ t.getReg .x1 = ad b 553 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * p.1) ∧
    t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * p.2) ∧ WaitAt T t i st q ∧ t.getMem (BitVec.ofNat 64 (T.F + 128)) = BitVec.ofNat 64 (p.1 + 2 ^ 16 * p.2) ∧
    t.getMem (BitVec.ofNat 64 (T.F + 136)) = s.getReg .x1 ∧ RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x28, .x29] s t ∧
    MemEqOutside [(T.F + 128, T.F + 144), (Tab.sa i + 24, Tab.sa i + 32)] s t

/-- **`ms_next_pair`, last part**, after the return of `ms_hjoin`. -/
def NextEnd : Prop := ∀ (s : MachineState) (ra : Word), s.pc = ad b 553 → s.getReg .x2 = BitVec.ofNat 64 T.F → s.getMem (BitVec.ofNat 64 (T.F + 136)) = ra →
  ∃ t, Run image s t 3 ∧ t.pc = ra &&& ~~~1#64 ∧ t.getReg .x1 = ra ∧ t.getReg .x12 = s.getMem (BitVec.ofNat 64 (T.F + 128)) ∧ RegsPreserved [.x1, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a

/-- **`ms_read`**: node `i` reads entry `j` of its child `c`, left child after an even number `st` of half-steps. The program goes on at `i`; its partners are the linked entries of
the sibling with the same bits, oldest first (`newP_eq` turns them into `newP`). -/
def ReadSpec : Prop := ∀ (s : MachineState) (i c d st j rd n : Nat) (es es' : List PEnt), s.pc = ad b 556 → Env T s → 1 ≤ i → i < T.tip0 → c = 2 * i + st % 2 → d = 2 * i + (st + 1) % 2 →
  AtN T s c → s.getReg .x10 = BitVec.ofNat 64 j → s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st →
  NodeL T s c j es → j < es.length → NodeL T s d rd es' →
  ∃ t, Run image s t 68 ∧ AtS T t i n ∧ NodeL T t c (j + 1) es ∧ NodeL T t d rd es' ∧ t.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n ∧
    t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 (st + 1) ∧
    WaitAt T t i (st + 1) ((inB (T.bt c) es' (List.range rd) ((es.getD j default).v.toNat % 2 ^ T.bt c)).map fun k => if st % 2 = 0 then (j, k) else (k, j)) ∧
    Ret s t [.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x14, .x15, .x24, .x25, .x28, .x29, .x30, .x31]
      [(T.F + 112, T.F + 120), (T.F + 136, T.F + 144), (T.eb c, T.eb c + 24 * es.length), (T.lb c, T.lb c + 8 * 2 ^ T.bt c), (Tab.sa i + 8, Tab.sa i + 32)]

end

/-- The partners of `ReadSpec` are the pairs of `newP`. `X`, `Y`: lists of the left and the right child; `rd` of them are linked on the other side. -/
theorem newP_eq (bt : Nat) (X Y : List PEnt) (st : Nat) (h : st / 2 < (if st % 2 = 0 then X else Y).length) :
    newP bt X Y st = (inB bt (if st % 2 = 0 then Y else X) (List.range (if st % 2 = 0 then min (st / 2) Y.length else min (st / 2 + 1) X.length))
      (((if st % 2 = 0 then X else Y).getD (st / 2) default).v.toNat % 2 ^ bt)).map fun k => if st % 2 = 0 then (st / 2, k) else (k, st / 2) := by
  unfold newP inB agree
  by_cases c : st % 2 = 0
  · simp only [if_pos c] at h ⊢
    rw [List.getElem?_eq_getElem h]
    simp only [List.getD_eq_getElem _ _ h]
    congr 1
    exact List.filter_congr fun k _ => by rw [Bool.beq_comm]
  · simp only [if_neg c] at h ⊢
    rw [List.getElem?_eq_getElem h]
    simp only [List.getD_eq_getElem _ _ h]

end ShrincsGolfCandidate.S2769.Machine.Sr
