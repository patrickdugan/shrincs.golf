import ShrincsGolfCandidate.Match.Machine.SrBatchTool

/-! # Tree search, second phase: `m2_y`, the partners of one left entry

`UV s0 s es out`: state during `m2_x` and `m2_y`. `s0` is the state at `m2_go`; since then only the ranges `UR` changed, so the children, `MS_HL` and `MS_HN` are as in `s0`. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### A budget without the cycles in the result -/

section
variable {α β : Type} {s t : MachineState}

def AmtP (image : Image) (s : MachineState) {α : Type} (i : OracleComp HashSpec α) (K : Nat) (P : MachineState → α → Nat → Prop) : Prop := Amt image s i K fun t a _ m => P t a m

theorem AmtP.mono {i : OracleComp HashSpec α} {K K' : Nat} {P P' : MachineState → α → Nat → Prop} (h : AmtP image s i K P) (hK : K ≤ K') (hP : ∀ t a m, P t a m → P' t a m) : AmtP image s i K' P' :=
  Amt.mono h hK fun t a _ m _ => hP t a m
theorem AmtP.pure {a : α} {K : Nat} {P : MachineState → α → Nat → Prop} (h : P s a 0) : AmtP image s (pure a) K P := Amt.pure h
theorem AmtP.run {i : OracleComp HashSpec α} {K1 K : Nat} {P : MachineState → α → Nat → Prop} (h : Run image s t K1) (h' : AmtP image t i K P) : AmtP image s i (K1 + K) P := by
  obtain ⟨n, k, h1, h2, h3⟩ := h
  exact Amt.steps h3 (h1.trans h2) h2 h'
theorem AmtP.bind {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β} {K1 K2 : Nat} {P : MachineState → α → Nat → Prop} {Q : MachineState → β → Nat → Prop} (h : AmtP image s i K1 P)
    (h' : ∀ t a m, P t a m → AmtP image t (j a) K2 fun u y m' => Q u y (m + m')) : AmtP image s (i >>= j) (K1 + K2) Q :=
  Amt.bind (M := K1 + K2) h (by omega) fun t a k m hk hp => Amt.mono (h' t a m hp) (by omega) fun _ _ _ _ _ h => h

theorem Run.of {n k K : Nat} (h : SafeSteps image s n k t) (h1 : n ≤ k) (h2 : k ≤ K) : Run image s t K := ⟨n, k, h1, h2, h⟩
theorem Run.seq {u : MachineState} {K K' : Nat} (h : Run image s t K) (h' : Run image t u K') : Run image s u (K + K') := by
  obtain ⟨n, k, h1, h2, h3⟩ := h
  obtain ⟨n', k', h1', h2', h3'⟩ := h'
  exact ⟨n + n', k + k', by omega, by omega, h3.trans h3'⟩
theorem Run.up {K K' : Nat} (h : Run image s t K) (hK : K ≤ K') : Run image s t K' := by
  obtain ⟨n, k, h1, h2, h3⟩ := h
  exact ⟨n, k, h1, h2.trans hK, h3⟩
theorem Stp.r {n p : Nat} {cl : List Reg} (h : Stp image b n p cl s t) : Run image s t n := Run.of h.run le_rfl le_rfl
end

/-! ### The state -/

/-- Ranges that `m2_x` and `m2_y` write at node `i`. -/
abbrev UR (T : Tab) (i : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (T.F + 112, T.F + 144), (Tab.sa i, Tab.sa i + 8), (aMK, aMK + 8 * 4096), (aES, aES + 8 * 8704), (T.eb i, T.eb i + 24 * T.room i)]

/-- Smaller ranges. -/
theorem outSub {rs rs' : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t) (hr : ∀ r ∈ rs, ∃ r' ∈ rs', r'.1 ≤ r.1 ∧ r.2 ≤ r'.2) : MemEqOutside rs' s t := fun a ha =>
  h a fun r hm => by obtain ⟨r', h1, h2, h3⟩ := hr r hm; have := ha r' h1; omega

/-- Registers that stay during `m2_y`, but for s9 and s10. -/
abbrev KR : List Reg := [.x2, .x3, .x4, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]

structure UV (T : Tab) (i rd : Nat) (s0 s : MachineState) (es : List PEnt) (out : List Nat) : Prop where
  chg : MemEqOutside (UR T i) s0 s
  env : Env T s
  at_ : AtS T s i es.length
  node : NodeL T s i rd es
  s10 : s.getReg .x26 = BitVec.ofNat 64 out.length
  arr : Arr s aES out
  reg : ∀ r ∈ [Reg.x3, .x4], s.getReg r = s0.getReg r

theorem Env.ur (hT : TabOK T) {i : Nat} (hi : T.Nd i) {s t : MachineState} (h : Env T s) (hr : ∀ r ∈ KR, t.getReg r = s.getReg r) (hm : MemEqOutside (UR T i) s t) : Env T t := by
  have e := hT.eb i hi
  have t0 := hT.tip0.2
  have i2 := hi.2
  have q1 : aMK = 0x120000 := rfl
  have q2 : aES = 0x128000 := rfl
  refine Env.frameB hT h (fun r hr' => hr r (by revert r; decide)) fun a ha h1 h2 => outB hm ha ?_
  unfold Scr at h1
  simp only [List.forall_mem_cons, Tab.sa]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩

/-- Scratch memory and `MS_MARK`. -/
abbrev SR (T : Tab) : List (Nat × Nat) := [(0x1000, 0x1060), (T.F + 112, T.F + 144), (aMK, aMK + 8 * 4096)]

/-- A step that writes only scratch memory and `MS_MARK`. -/
theorem UV.scr (hT : TabOK T) {i rd : Nat} (hi : T.Nd i) {s0 s t : MachineState} {es : List PEnt} {out : List Nat} (h : UV T i rd s0 s es out) (ho : out.length ≤ 8704)
    (hr : ∀ r ∈ Reg.x25 :: .x26 :: KR, t.getReg r = s.getReg r) (hm : MemEqOutside (SR T) s t) : UV T i rd s0 t es out := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have e := hT.eb i hi
  have F0 := hT.F
  have q1 : aMK = 0x120000 := rfl
  have q2 : aES = 0x128000 := rfl
  have hu : MemEqOutside (UR T i) s t := outSub hm fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨(0x1000, 0x1060), by simp, le_rfl, le_rfl⟩
    · exact ⟨(T.F + 112, T.F + 144), by simp, le_rfl, le_rfl⟩
    · exact ⟨(aMK, aMK + 8 * 4096), by simp, le_rfl, le_rfl⟩
  have far : ∀ a < srTabHi, (0x110000 ≤ a ∧ a < 0x120000 ∨ 0x128000 ≤ a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h1 =>
    outB hm (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  refine ⟨h.chg.trans hu, h.env.ur hT hi (fun r h => hr r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) hu, ⟨⟨(hr _ (by decide)).trans h.at_.1.1, (hr _ (by decide)).trans h.at_.1.2⟩, (hr _ (by decide)).trans h.at_.2.1,
    (hr _ (by decide)).trans h.at_.2.2⟩, h.node.frameB hi fun a ha => ?_, (hr _ (by decide)).trans h.s10, fun j hj => (far _ (by omega) (by omega)).trans (h.arr j hj),
    fun r h' => (hr r (by revert r; decide)).trans (h.reg r h')⟩
  have := Own.rangeB hT hi.2 ha
  have t0 := hT.tip0.2
  have i2 := hi.2
  refine far a this.2 ?_
  rcases ha with ha | ⟨_, ha | ha | ha⟩
  · unfold Tab.sa at ha; omega
  · omega
  · have := hT.lb i hi; omega
  · have := hT.ub i hi; omega

/-- The memory of another node is as in `s0`. -/
theorem UV.kid (hT : TabOK T) {i rd j : Nat} (hi : T.Nd i) (hj : T.Nd j) (hij : i ≠ j) {s0 s : MachineState} {es : List PEnt} {out : List Nat} (h : UV T i rd s0 s es out) {a : Nat} (ha : Own T j a) :
    s.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have F0 := hT.F
  have t0 := hT.tip0.2
  have r := Own.rangeB hT hj.2 ha
  have no : ¬ Own T i a := fun h' => hij (hT.sep i j a (by have := hi.1; omega) hi.2 (by have := hj.1; omega) hj.2 h' ha)
  have n1 : ¬ (Tab.sa i ≤ a ∧ a < Tab.sa i + 32) := fun h => no (Or.inl h)
  have n2 : ¬ (T.eb i ≤ a ∧ a < T.eb i + 24 * T.room i) := fun h => no (Or.inr ⟨hi, Or.inl h⟩)
  have q1 : aMK = 0x120000 := rfl
  have q2 : aES = 0x128000 := rfl
  have w : a < 0x118000 ∨ 0x190000 ≤ a := by
    have j2 := hj.2
    rcases ha with ha | ⟨_, ha | ha | ha⟩
    · unfold Tab.sa at ha; omega
    · have := hT.eb j hj; omega
    · have := hT.lb j hj; omega
    · have := hT.ub j hj; omega
  exact outB h.chg (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)

/-- What does not change during `m2_x` and `m2_y`: `F` the complete list, `X`, `Y` the lists of the children. -/
structure KS (T : Tab) (i : Nat) (s0 : MachineState) (F X Y : List PEnt) : Prop where
  nd : T.Nd i
  jn : i < T.tip0
  x : EntsAt s0 (T.eb (2 * i)) X
  y : EntsAt s0 (T.eb (2 * i + 1)) Y
  rx : X.length ≤ T.room (2 * i)
  ry : Y.length ≤ T.room (2 * i + 1)
  x4 : X.length ≤ 4096
  y4 : Y.length ≤ 4096
  cap : F.length ≤ T.cap i
  cp : T.cap i ≤ 8704
  nodup : (F.map ixs).Nodup
  li : ∀ e ∈ F, e.li < X.length
  ri : ∀ e ∈ F, e.ri < Y.length

theorem KS.ndx {i : Nat} {s0 : MachineState} {F X Y : List PEnt} (h : KS T i s0 F X Y) : T.Nd (2 * i) := ⟨by have := h.nd.1; omega, by have := h.jn; omega⟩
theorem KS.ndy {i : Nat} {s0 : MachineState} {F X Y : List PEnt} (h : KS T i s0 F X Y) : T.Nd (2 * i + 1) := ⟨by have := h.nd.1; omega, by have := h.jn; omega⟩

/-- A value of a child. -/
theorem valKid {s0 s : MachineState} {eb j : Nat} {X : List PEnt} (h : EntsAt s0 eb X) (hj : j < X.length)
    (hm : ∀ z < 24, s.getMem (BitVec.ofNat 64 (eb + 24 * j + z)) = s0.getMem (BitVec.ofNat 64 (eb + 24 * j + z))) : Val s (eb + 24 * j) (X.getD j default).v := by
  obtain ⟨⟨z1, z2, z3⟩, _⟩ := h j hj
  exact ⟨(hm 0 (by omega)).trans z1, (hm 8 (by omega)).trans z2, z3⟩

theorem us_word {s : MachineState} {eb j : Nat} : s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) >>> 48 = BitVec.ofNat 64 (fld 48 s eb j) := by
  apply BitVec.eq_of_toNat_eq
  have := (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))).isLt
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, fld, lw]; omega

theorem wz {x : Nat} (hx : x < 2 ^ 64) : BitVec.ofNat 64 x = 0#64 ↔ x = 0 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt hx] at this
  · rintro rfl; rfl
theorem weq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy] at this
  · rintro rfl; rfl

/-! ### One entry of `MS_ES` -/

/-- `m2_known` (255): the index `j` goes to `MS_ES`. -/
theorem putES (hc : SrAt image b) (hT : TabOK T) {i rd j : Nat} (hi : T.Nd i) {s0 s : MachineState} {es : List PEnt} {out : List Nat} (h : UV T i rd s0 s es out) (ho : out.length < 8704)
    (hpc : s.pc = ad b 236) (h6 : s.getReg .x6 = BitVec.ofNat 64 j) :
    ∃ t, Run image s t 6 ∧ t.pc = ad b 214 ∧ UV T i rd s0 t es (out ++ [j]) ∧ t.getReg .x27 = s.getReg .x27 ∧ t.getMem (BitVec.ofNat 64 (T.F + 112)) = s.getMem (BitVec.ofNat 64 (T.F + 112)) ∧
      ∀ f, Wds s aMK 4096 f → Wds t aMK 4096 f := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aMK = 0x120000 := rfl
  have q2 : aES = 0x128000 := rfl
  have e := hT.eb i hi
  have F0 := hT.F
  have ea : s.getReg .x26 <<< 3 + 1212416#64 = BitVec.ofNat 64 (aES + 8 * out.length) := by
    rw [h.s10, bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (1212416#64 : Word) = BitVec.ofNat 64 1212416 from rfl, ad8]; congr 1; omega
  obtain ⟨t, r, -, -, t26, m⟩ := u255 hc.search s hpc (by rw [ea]; exact ok (by omega) (by omega) (Or.inl (by omega)))
  rw [ea, h6] at m
  have o1 : MemEqOutside [(aES + 8 * out.length, aES + 8 * out.length + 8)] s t := out1 m (by omega) le_rfl le_rfl
  have far : ∀ a < MEMORY_BYTES, (a < aES ∨ aES + 8 * 8704 ≤ a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h1 =>
    outB o1 ha (by simp only [List.forall_mem_cons]; exact ⟨by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have hu : MemEqOutside (UR T i) s t := outSub o1 fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ⟨(aES, aES + 8 * 8704), by simp, by dsimp only; omega, by dsimp only; omega⟩
  refine ⟨t, r.r, r.pc, ⟨h.chg.trans hu, h.env.ur hT hi (fun r' hr => r.regs r' (by revert r'; decide)) hu,
    ⟨⟨(r.keep _).trans h.at_.1.1, (r.keep _).trans h.at_.1.2⟩, (r.keep _).trans h.at_.2.1, (r.keep _).trans h.at_.2.2⟩, h.node.frameB hi fun a ha => ?_, ?_, ?_, fun r' h' => (r.regs r' (by revert r'; decide)).trans (h.reg r' h')⟩, r.keep _, far _ (by omega) (by omega),
    fun f hf k hk => (far _ (by omega) (by omega)).trans (hf k hk)⟩
  · have := Own.rangeB hT hi.2 ha
    have t0 := hT.tip0.2
    have i2 := hi.2
    refine far a (by omega) ?_
    rcases ha with ha | ⟨_, ha | ha | ha⟩
    · unfold Tab.sa at ha; omega
    · omega
    · have := hT.lb i hi; omega
    · have := hT.ub i hi; omega
  · rw [t26, h.s10, List.length_append]; exact ad8 _ 1
  · refine arr_append.2 ⟨fun k hk => ?_, arr_cons.2 ⟨?_, Arr.nil _ _⟩⟩
    · rw [m, if_neg (ne' (by omega) (by omega) (by omega))]; exact h.arr k hk
    · rw [m, if_pos rfl]

end ShrincsGolfCandidate.S2769.Machine.Sr
