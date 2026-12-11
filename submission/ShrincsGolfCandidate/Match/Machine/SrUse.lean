import ShrincsGolfCandidate.Match.Machine.SrBatchUBlk
import ShrincsGolfCandidate.Match.Machine.SrLazyPut

/-!
# Tree search, second phase at one node: the usable entries, and the nonce node

* **`TailStmt`** (`m2_lists` 271 to `m2_next` 304): twins, clearing the usable buckets, linking the usable entries (`loneP`). For `JoinStmt`: use `TailStmt image b` with the state
  after `useP`; `tail_spec : SrAt image b → (∀ T, TabOK T → LinkSpecB image b T) → TailStmt image b` proves it.
* `tip_stmt`, from the same hypotheses: `TipStmt`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- `m2_lists` to `m2_next`: node `i` has the entries `es` in memory (`s9` of them), the first `nF` are its complete list, the parent has read `rd`; `MS_ES` holds the `s10` used entries `out`.
Only the frame words 112 to 143, the work arrays from `MS_SA` on, the entries and the usable buckets of `i` change. -/
def TailStmt (image : Image) (b : Word) : Prop :=
  ∀ (T : Tab) (i rd nF : Nat) (es : List PEnt) (out : List Nat) (s : MachineState), TabOK T → Env T s → T.Nd i → s.pc = ad b 251 → AtN T s i → MarkZ s →
    s.getReg .x25 = BitVec.ofNat 64 es.length → s.getReg .x26 = BitVec.ofNat 64 out.length → NodeL T s i rd es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF →
    rd ≤ nF → nF ≤ es.length → es.length ≤ 17408 → Arr s aES out → out.length ≤ 9216 → (∀ j ∈ out, j < es.length) → out.Nodup →
    ∃ t, Run image s t (tailC es.length out.length + 3 * zW T i) ∧ PostB T b i (fun j => j = i) s t rd es nF (loneP es out) ∧
      MemEqOutside [(T.F + 112, T.F + 144), (0x13a000, 0x17e000), (T.eb i, T.eb i + 24 * T.room i), (T.ub i, T.ub i + 8 * 2 ^ T.bt i)] s t

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Runs and frames -/

theorem Run.tr {s t u : MachineState} {K K' : Nat} (h : Run image s t K) (h' : Run image t u K') : Run image s u (K + K') := by
  obtain ⟨n, k, a1, a2, a3⟩ := h
  obtain ⟨n', k', b1, b2, b3⟩ := h'
  exact ⟨_, _, by omega, by omega, a3.trans b3⟩
theorem Run.mn {s t : MachineState} {K K' : Nat} (h : Run image s t K) (hK : K ≤ K') : Run image s t K' := by
  obtain ⟨n, k, a1, a2, a3⟩ := h
  exact ⟨n, k, a1, by omega, a3⟩
theorem Stp.toRun {n p : Nat} {cl : List Reg} {s t : MachineState} (h : Stp image b n p cl s t) : Run image s t n := ⟨n, n, le_rfl, le_rfl, h.run⟩
theorem Run.one {s t : MachineState} (h : SafeSteps image s 1 1 t) : Run image s t 1 := ⟨1, 1, le_rfl, le_rfl, h⟩

/-- All that the second phase at a nonce node writes. -/
abbrev FrN (T : Tab) (i : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (T.F + 112, T.F + 144), (0x128000, 0x190000), (T.eb i, T.eb i + 24 * T.room i), (T.ub i, T.ub i + 8 * 2 ^ T.bt i), (Tab.sa i, Tab.sa i + 32)]

/-- Smaller ranges. -/
theorem out_mono {rs rs' : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t) (hr : ∀ r ∈ rs, r.2 ≤ r.1 ∨ ∃ r' ∈ rs', r'.1 ≤ r.1 ∧ r.2 ≤ r'.2) : MemEqOutside rs' s t := fun a ha =>
  h a fun r hm => by
    rcases hr r hm with h | ⟨r', h1, h2⟩
    · omega
    · have := ha r' h1; omega

theorem env_frN (hT : TabOK T) {i : Nat} (hi : T.Nd i) {s t : MachineState} (h : MemEqOutside (FrN T i) s t) (e : Env T s)
    (hr : ∀ r ∈ [Reg.x2, .x3, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r) : Env T t :=
  Z.Env.frameP hT e hr fun a ha h1 h2 => Z.outN h ha (by
    have h3 := hT.eb i hi
    have h4 := hT.ub i hi
    have h5 := hT.tip0.2
    have h6 := hi.2
    have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x118000 := by unfold Tab.sa; omega
    unfold Scr at h1
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)

theorem post_frN (hT : TabOK T) {i : Nat} (hi : T.Nd i) {s t : MachineState} (h : MemEqOutside (FrN T i) s t) :
    MemEqOutside (WrB T) s t ∧ ChgB T (fun j => j = i) s t ∧ (MarkZ s → MarkZ t) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hES : aES = 0x128000 := rfl
  have h3 := hT.eb i hi
  have h4 := hT.ub i hi
  have h5 := hT.tip0.2
  have h6 := hi.2
  have h7 := hT.F
  have hmk : aMK = 0x120000 := rfl
  have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x118000 := by unfold Tab.sa; omega
  refine ⟨fun a ha => h a ?_, fun a ha h1 h2 h8 => Z.outN h ha ?_, fun hm j hj => (Z.outN h (by omega) ?_).trans (hm j hj)⟩
  · have a0 := ha (0x1000, 0x1060) (by simp)
    have a1 := ha (0x110000, srTabHi) (by simp)
    have a2 := ha (T.F + 112, T.F + 144) (by simp)
    dsimp only at a0 a1 a2
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩
  · have o := h8 i (le_trans (by decide) hi.1) h6 rfl
    have o1 : ¬ (T.eb i ≤ a ∧ a < T.eb i + 24 * T.room i) := fun x => o (Or.inr ⟨hi, Or.inl x⟩)
    have o2 : ¬ (T.ub i ≤ a ∧ a < T.ub i + 8 * 2 ^ T.bt i) := fun x => o (Or.inr ⟨hi, Or.inr (Or.inr x)⟩)
    have o3 : ¬ (Tab.sa i ≤ a ∧ a < Tab.sa i + 32) := fun x => o (Or.inl x)
    unfold Scr at h1
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩
  · simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩

/-! ### Twins -/

theorem or48' {m : Nat} (h : m < 2 ^ 48) : 2 ^ 48 ||| m = 2 ^ 48 + m := by
  have := Nat.two_pow_add_eq_or_of_lt h 1
  rw [Nat.mul_one] at this; exact this.symm
theorem or48 {w : Nat} (h : w < 2 ^ 49) : w ||| 2 ^ 48 = 2 ^ 48 + w % 2 ^ 48 := by
  have h0 : w % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
  by_cases c : w < 2 ^ 48
  · rw [Nat.mod_eq_of_lt c, Nat.or_comm, or48' c]
  · have e : w = 2 ^ 48 ||| w % 2 ^ 48 := by rw [or48' h0]; omega
    conv_lhs => rw [e]
    rw [Nat.or_comm, ← Nat.or_assoc, Nat.or_self, or48' h0]

/-- Equal keys are equal values. -/
theorem key_iff {s : MachineState} {eb : Nat} {es : List PEnt} (h : EntsAt s eb es) {x y : Nat} (hx : x < es.length) (hy : y < es.length) :
    keyAt s eb x = keyAt s eb y ↔ (es.getD x default).v = (es.getD y default).v := by
  obtain ⟨⟨a0, a1, a2⟩, _⟩ := h x hx
  obtain ⟨⟨b0, b1, b2⟩, _⟩ := h y hy
  unfold keyAt
  rw [a0, a1, b0, b1]
  constructor
  · intro e
    have l1 := (nodeLo1 (es.getD x default).v).isLt
    have l2 := (nodeLo1 (es.getD y default).v).isLt
    exact node_eq_of_parts (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega)) (a2.trans b2.symm)
  · intro e; rw [e]

theorem dup_iff {s : MachineState} {eb : Nat} {es : List PEnt} (h : EntsAt s eb es) {j : Nat} (hj : j < es.length) : Dup (keyAt s eb) es.length j ↔ Twin es j := by
  have g : ∀ x (hx : x < es.length), (es.map PEnt.v)[x]'(by simpa using hx) = (es.getD x default).v := fun x hx => by
    rw [List.getElem_map, List.getD_eq_getElem _ _ hx]
  unfold Twin
  rw [show (1 < (es.map PEnt.v).count (es.getD j default).v) ↔ 2 ≤ (es.map PEnt.v).count (es.getD j default).v from Iff.rfl, ← List.duplicate_iff_two_le_count,
    List.duplicate_iff_exists_distinct_get]
  constructor
  · rintro ⟨y, hy, hne, hk⟩
    have hk := (key_iff h hy hj).mp hk
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · exact ⟨⟨y, by simpa using hy⟩, ⟨j, by simpa using hj⟩, hl, by rw [List.get_eq_getElem, g y hy]; exact hk.symm, by rw [List.get_eq_getElem, g j hj]⟩
    · exact ⟨⟨j, by simpa using hj⟩, ⟨y, by simpa using hy⟩, hl, by rw [List.get_eq_getElem, g j hj], by rw [List.get_eq_getElem, g y hy]; exact hk.symm⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, hl, e1, e2⟩
    have hx : x < es.length := by simpa using hx
    have hy : y < es.length := by simpa using hy
    have hl : x < y := hl
    rw [List.get_eq_getElem, g x hx] at e1
    rw [List.get_eq_getElem, g y hy] at e2
    by_cases c : x = j
    · exact ⟨y, hy, by omega, (key_iff h hy hj).mpr e2.symm⟩
    · exact ⟨x, hx, c, (key_iff h hx hj).mpr e1.symm⟩

theorem count_pos {es : List PEnt} {j : Nat} (hj : j < es.length) : 0 < (es.map PEnt.v).count (es.getD j default).v :=
  List.count_pos_iff.mpr (List.mem_map.mpr ⟨es.getD j default, by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj, rfl⟩)

theorem lone_snoc {es : List PEnt} (d : List Nat) {j : Nat} (hj : j < es.length) [Decidable (Twin es j)] : loneP es (d ++ [j]) = if Twin es j then loneP es d else loneP es d ++ [j] := by
  have h0 := count_pos hj
  unfold loneP
  rw [List.filter_append]
  by_cases h : Twin es j
  · have h' : 1 < (es.map PEnt.v).count (es.getD j default).v := h
    rw [if_pos h, List.filter_singleton, show ((es.map PEnt.v).count (es.getD j default).v == 1) = false from beq_false_of_ne (by omega), cond_false, List.append_nil]
  · have h' : ¬ 1 < (es.map PEnt.v).count (es.getD j default).v := h
    rw [if_neg h, List.filter_singleton, show ((es.map PEnt.v).count (es.getD j default).v == 1) = true from beq_iff_eq.mpr (by omega), cond_true]

/-! ### `m2_use` -/

/-- Before the next used entry; `d`: entries done. `s0`: the state before the loop. -/
structure UI (T : Tab) (b : Word) (i β : Nat) (es : List PEnt) (out : List Nat) (s0 s : MachineState) (d : List Nat) : Prop where
  pc : s.pc = ad b 272
  x11 : s.getReg .x11 = BitVec.ofNat 64 (aES + 8 * d.length)
  regs : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] s0 s
  ents : EntsAt s (T.eb i) es
  us : ∀ j < es.length, j ∉ d → (fld 48 s (T.eb i) j = 0 ↔ ¬ Twin es j)
  bk : Bkts 48 s (T.ub i) (T.eb i) β es (loneP es d)
  f32 : SameF 32 s0 s (T.eb i) es.length
  fr : MemEqOutside [(T.ub i, T.ub i + 8 * 2 ^ T.bt i), (T.eb i, T.eb i + 24 * T.room i)] s0 s

/-- What the loop does not change. -/
structure UC (T : Tab) (i β : Nat) (es : List PEnt) (out : List Nat) (s : MachineState) : Prop where
  env : Env T s
  nd : T.Nd i
  at_ : AtN T s i
  le : β ≤ T.bt i
  room : es.length ≤ T.room i
  arr : Arr s aES out
  len : out.length ≤ 9216
  lt : ∀ j ∈ out, j < es.length
  nodup : out.Nodup
  x12 : s.getReg .x12 = BitVec.ofNat 64 (aES + 8 * out.length)
  x13 : s.getReg .x13 = BitVec.ofNat 64 (T.eb i)
  x14 : s.getReg .x14 = BitVec.ofNat 64 48
  x15 : s.getReg .x15 = T.w i.log2 7
  x31 : s.getReg .x31 = BitVec.ofNat 64 (2 ^ β - 1)

theorem shr48 (w : Word) : w >>> 48 = 0#64 ↔ w.toNat / 2 ^ 48 % 2 ^ 16 = 0 := by
  have := w.isLt
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change _ = 0 ↔ _
  omega

open Classical in
theorem use_step (hc : SrAt image b) (hT : TabOK T) (hL : LinkSpecB image b T) {i β : Nat} {es : List PEnt} {out : List Nat} {s0 s : MachineState} {d r : List Nat} {j : Nat}
    (C : UC T i β es out s0) (h : UI T b i β es out s0 s d) (ho : out = d ++ j :: r) : ∃ t, Run image s t 43 ∧ UI T b i β es out s0 t (d ++ [j]) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hES : aES = 0x128000 := rfl
  have e0 := hT.eb i C.nd
  have u0 := hT.ub i C.nd
  have F0 := hT.F
  have hlen : d.length < out.length := by rw [ho]; simp
  have hl9 := C.len
  have hrm := C.room
  have hj : j < es.length := C.lt j (by rw [ho]; simp)
  have hnd : j ∉ d := fun hd => by
    have := C.nodup
    rw [ho, List.nodup_append] at this
    exact this.2.2 j hd j List.mem_cons_self rfl
  have far : ∀ x, x < MEMORY_BYTES → (x < 0x190000 ∨ srTabHi ≤ x) → s.getMem (BitVec.ofNat 64 x) = s0.getMem (BitVec.ofNat 64 x) := fun x hx h' => Z.outN h.fr hx (by
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have w10 : s.getMem (s.getReg .x11) = BitVec.ofNat 64 j := by
    rw [h.x11, far _ (by omega) (Or.inl (by omega)), C.arr d.length hlen]
    congr 1
    simp only [ho]; rw [List.getElem_append_right le_rfl]; simp
  have k : ∀ r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30], s.getReg r = s0.getReg r := h.regs
  have ew : s.getReg .x13 + s.getMem (s.getReg .x11) * 24#64 + 16#64 = BitVec.ofNat 64 (T.eb i + 24 * j + 16) := by
    rw [w10, k _ (by decide), C.x13, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_mul, ad8, ad8]; congr 1; ring
  obtain ⟨s1, t1, m1⟩ := u292 hc.search s h.pc
  rw [h.x11, k .x12 (by decide), C.x12, tn (by omega), tn (by omega), if_pos (by omega)] at t1
  have k1 : ∀ r, s1.getReg r = s.getReg r := fun r => t1.regs r (by simp)
  obtain ⟨s2, t2_st, t2_pc, t2_rg, -, a10, a11, m2⟩ := u293 hc.search s1 t1.pc (by simp only [k1, m1, ew]; exact ok (by omega) (by omega)) (by rw [k1, h.x11]; exact ok (by omega) (by omega) (Or.inl (by have : aES = 0x128000 := rfl; omega)))
  simp only [k1, m1, ew] at t2_pc a10 a11
  rw [w10] at a10
  rw [h.x11, ad8] at a11
  have K2 : RegsPreserved [.x5, .x10, .x11] s s2 := fun r hr => (t2_rg r hr).trans (k1 r)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have X11 : s2.getReg .x11 = BitVec.ofNat 64 (aES + 8 * (d ++ [j]).length) := by rw [a11]; congr 1; simp; ring
  have ef : ∀ f x, fld f s2 (T.eb i) x = fld f s (T.eb i) x := fun f x => by unfold fld lw; rw [M2]
  have ents2 : EntsAt s2 (T.eb i) es := EntsAt.congr (fun a _ _ => M2 _) h.ents
  have bk2 : Bkts 48 s2 (T.ub i) (T.eb i) β es (loneP es d) := fun x hx => ⟨(M2 _).trans (h.bk x hx).1, Chain.congr (fun k _ => ef 48 k) (h.bk x hx).2⟩
  have regs2 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] s0 s2 := h.regs.trans K2 (fun _ h => h) (by decide)
  have tw := h.us j hj hnd
  unfold fld lw at tw
  rw [if_congr (shr48 _) rfl rfl, if_congr tw rfl rfl] at t2_pc
  have R2 : Run image s1 s2 10 := ⟨7, 10, by omega, le_rfl, t2_st⟩
  by_cases c : Twin es j
  · -- a twin
    rw [if_neg (not_not.mpr c)] at t2_pc
    refine ⟨s2, (t1.toRun.tr R2).mn (by omega), t2_pc, X11, regs2, ents2, fun x hx hn => ?_, ?_, fun x hx => (ef 32 x).trans (h.f32 x hx), fun a ha => (M2 a).trans (h.fr a ha)⟩
    · rw [ef]; exact h.us x hx fun h' => hn (List.mem_append_left _ h')
    · rw [lone_snoc d hj, if_pos c]; exact bk2
  · -- ms_link
    rw [if_pos c] at t2_pc
    obtain ⟨s3, r3, q3, ra3, g3, m3⟩ := Z.callM hc 280 408 _ _ rfl rfl (by decide) s2 t2_pc
    have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans (M2 a)
    have k3 : ∀ r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30], s3.getReg r = s0.getReg r :=
      (regs2.trans g3 (fun _ h => h) (by decide) : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] s0 s3)
    have ef3 : ∀ f x, fld f s3 (T.eb i) x = fld f s (T.eb i) x := fun f x => by unfold fld lw; rw [M3]
    have E3 : Env T s3 := Z.Env.frameP hT C.env (fun r hr => k3 r (by revert r; decide)) fun a ha _ h' => (M3 _).trans (far a ha (by omega))
    have ld : ∀ x ∈ loneP es d, x ∈ d := fun x hx => List.mem_of_mem_filter hx
    have hp : 2 ^ β ≤ 2 ^ T.bt i := Nat.pow_le_pow_right (by decide) C.le
    obtain ⟨s4, r4, -, en4, bk4, f4, f4', q4, g4, o4⟩ := hL s3 i j 48 (T.ub i) β es (loneP es d) q3 E3 C.nd ⟨(k3 _ (by decide)).trans C.at_.1, (k3 _ (by decide)).trans C.at_.2⟩ C.le
      (Or.inr ⟨rfl, rfl, (k3 _ (by decide)).trans C.x15⟩) ((k3 _ (by decide)).trans C.x14) ((k3 _ (by decide)).trans C.x13) ((k3 _ (by decide)).trans C.x31)
      ((g3 _ (by decide)).trans a10) (EntsAt.congr (fun a _ _ => M3 _) h.ents) C.room hj (fun x hx => C.lt x (by rw [ho]; exact List.mem_append_left _ (ld x hx)))
      ((C.nodup.sublist (by rw [ho]; exact List.sublist_append_left _ _)).filter _) (fun hx => hnd (ld j hx)) ((ef3 48 j).trans ((h.us j hj hnd).mpr c))
      (fun x hx => ⟨(M3 _).trans (h.bk x hx).1, Chain.congr (fun k _ => ef3 48 k) (h.bk x hx).2⟩)
    rw [ra3, hc.search.even] at q4
    obtain ⟨s5, t5, m5⟩ := u303 hc.search s4 q4
    have k5 : ∀ r, s5.getReg r = s4.getReg r := fun r => t5.regs r (by simp)
    have ef5 : ∀ f x, fld f s5 (T.eb i) x = fld f s4 (T.eb i) x := fun f x => by unfold fld lw; rw [m5]
    refine ⟨s5, ((((t1.toRun.tr R2).tr (Run.one r3)).tr r4).tr t5.toRun).mn (by omega), t5.pc, ?_, fun r hr => ?_, EntsAt.congr (fun a _ _ => m5 _) en4, fun x hx hn => ?_, ?_,
      fun x hx => ?_, fun a ha => ?_⟩
    · rw [k5, g4 _ (by decide), g3 _ (by decide)]; exact X11
    · rw [k5, g4 r (fun h => hr ((by decide : ∀ x ∈ [Reg.x5, .x6, .x7, .x10, .x28, .x29, .x30], x ∈ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30]) r h)), k3 r hr]
    · rw [ef5, f4' x hx (fun h' => hn (List.mem_append_left _ (ld x h'))), ef3]; exact h.us x hx fun h' => hn (List.mem_append_left _ h')
    · rw [lone_snoc d hj, if_neg c]
      exact fun x hx => ⟨(m5 _).trans (bk4 x hx).1, Chain.congr (fun k _ => ef5 48 k) (bk4 x hx).2⟩
    · rw [ef5, f4 32 (Or.inl rfl) (by decide) x hx, ef3]; exact h.f32 x hx
    · have a1 := ha _ List.mem_cons_self
      have a2 := ha (T.eb i, T.eb i + 24 * T.room i) (by simp)
      dsimp only at a1 a2
      rw [m5, o4 a (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩), M3]
      exact h.fr a ha

theorem use_loop (hc : SrAt image b) (hT : TabOK T) (hL : LinkSpecB image b T) {i β : Nat} {es : List PEnt} {out : List Nat} {s0 : MachineState} (C : UC T i β es out s0) :
    ∀ (r d : List Nat) (s : MachineState), UI T b i β es out s0 s d → out = d ++ r → ∃ t, Run image s t (43 * r.length) ∧ UI T b i β es out s0 t out
  | [], d, s, h, ho => ⟨s, ⟨0, 0, le_rfl, Nat.zero_le _, SafeSteps.refl s⟩, by rw [List.append_nil] at ho; rw [ho] at h ⊢; exact h⟩
  | j :: r, d, s, h, ho => by
    obtain ⟨t, r1, h1⟩ := use_step hc hT hL C h ho
    obtain ⟨u, r2, h2⟩ := use_loop hc hT hL C r (d ++ [j]) t h1 (by rw [ho]; simp)
    exact ⟨u, (r1.tr r2).mn (by rw [List.length_cons]; omega), h2⟩

/-! ### `m2_lists` to `m2_next` -/

/-- The mask of the usable buckets: one bucket for a left child. -/
theorem mask_spec (hc : SrAt image b) (hT : TabOK T) {i : Nat} (hi : T.Nd i) (s : MachineState) (e : Env T s) (hA : AtN T s i) (hpc : s.pc = ad b 253) :
    ∃ t β, Run image s t 8 ∧ t.pc = ad b 258 ∧ β ≤ T.bt i ∧ β = (if i % 2 = 0 then 0 else T.bt i) ∧ t.getReg .x31 = BitVec.ofNat 64 (2 ^ β - 1) ∧ RegsPreserved [.x5, .x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hES : aES = 0x128000 := rfl
  have i2 := hi.2
  have t2 := hT.tip0.2
  obtain ⟨s2, r2, p2, y31, g2, m2⟩ : ∃ s2, Run image s s2 3 ∧ s2.pc = ad b 256 ∧ s2.getReg .x31 = BitVec.ofNat 64 (2 ^ T.bt i - 1) ∧ RegsPreserved [.x31] s s2 ∧ ∀ a, s2.getMem a = s.getMem a := by
    obtain ⟨s1, t1, x31, m1⟩ := u273 hc.search s hpc
    rw [hA.1, e.s4, tn (by omega), tn (by omega)] at t1
    have hb := (hT.bt i hi).2.2
    by_cases c' : i < T.tip0
    · rw [if_pos c'] at t1 hb
      have w3 := rowW hT e hi (k := 3) (by omega)
      have v3 := rowOk hT hi (k := 3) (by omega)
      rw [← ad8, ← hA.2, ← t1.keep .x9] at w3 v3
      obtain ⟨s2, t2', y31, m2⟩ := u275 hc.search s1 t1.pc v3
      exact ⟨s2, t1.toRun.tr t2'.toRun, t2'.pc, by rw [y31, m1, ← hb]; exact w3,
        t1.regs.trans t2'.regs (fun _ h => h) (fun _ h => h), fun a => (m2 a).trans (m1 a)⟩
    · rw [if_neg c'] at t1 hb
      exact ⟨s1, t1.toRun.mn (by omega), t1.pc, by rw [x31, e.s7, hb]; cases T.few <;> rfl, t1.regs, m1⟩
  obtain ⟨s3, r3, p3, g3, -, z31, m3⟩ := u276 hc.search s2 p2
  have hx8 : s2.getReg .x8 = BitVec.ofNat 64 i := (g2 .x8 (by decide)).trans hA.1
  rw [y31, hx8, and1] at z31
  have g23 : RegsPreserved [.x5, .x31] s s3 := g2.trans g3 (by decide) (fun _ h => h)
  have m23 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans (m2 a)
  by_cases c : i % 2 = 0
  · refine ⟨s3, 0, r2.tr r3, p3, Nat.zero_le _, (if_pos c).symm, ?_, g23, m23⟩
    rw [z31, c]; simp
  · refine ⟨s3, T.bt i, r2.tr r3, p3, le_rfl, (if_neg c).symm, ?_, g23, m23⟩
    have h1 : i % 2 = 1 := by omega
    rw [z31, h1]; simp

theorem inB_zero {es : List PEnt} (L : List Nat) : inB 0 es L 0 = L := by unfold inB; simp [Nat.mod_one]

open Classical in
theorem tail_spec (hc : SrAt image b) (hL : ∀ T, TabOK T → LinkSpecB image b T) : TailStmt image b := by
  intro T i rd nF es out s hT hE hi hpc hA hmk r25 r26 hN hnF h1 h2 h17 harr h92 hlt hnd
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hES : aES = 0x128000 := rfl
  have i2 := hi.2
  have tp := hT.tip0.2
  have F0 := hT.F
  have e0 := hT.eb i hi
  have u0 := hT.ub i hi
  have l0 := hT.lb i hi
  have hr := hN.room
  have hp0 : 0 < 2 ^ T.bt i := by positivity
  have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x118000 := by unfold Tab.sa; omega
  -- ms_twins
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := Z.callM hc 251 458 _ _ rfl rfl (by decide) s hpc
  have E1 : Env T s1 := Z.Env.frameP hT hE (fun r hr => g1 r (by revert r; decide)) fun a _ _ _ => m1 _
  obtain ⟨s2, n2, k2, l2, l2', r2, -, w2, q2, g2, o2⟩ := twins_spec hc hT E1 hi ⟨(g1 _ (by decide)).trans hA.1, (g1 _ (by decide)).trans hA.2⟩ q1 ((g1 _ (by decide)).trans r25) hr h17
  rw [ra1, hc.search.even] at q2
  simp only [m1] at w2
  have O2 : MemEqOutside [(T.F + 112, T.F + 144), (0x13a000, 0x17e000), (T.eb i, T.eb i + 24 * es.length)] s s2 := fun a ha => by
    have a1 := ha _ List.mem_cons_self
    have a2 := ha (0x13a000, 0x17e000) (by simp)
    have a3 := ha (T.eb i, T.eb i + 24 * es.length) (by simp)
    dsimp only at a1 a2 a3
    rw [o2 a (by simp only [List.forall_mem_cons, MS_SA, MS_HN]; exact ⟨by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩), m1]
  have far2 : ∀ x, x < MEMORY_BYTES → (x < 0x13a000 ∨ srTabLo ≤ x ∧ x < srTabHi) → s2.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x hx h => Z.outN O2 hx (by
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have G2 : RegsPreserved (.x1 :: leafClob) s s2 := fun r hr => (g2 r (fun h => hr (List.mem_cons_of_mem _ h))).trans (g1 r (fun h => hr (by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)))
  have E2 : Env T s2 := Z.Env.frameP hT hE (fun r hr => G2 r (by revert r; decide)) fun a ha h h' => Z.outN O2 ha (by
    unfold Scr at h
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  -- the last words of the entries
  have lws : ∀ j < es.length, lw s2 (T.eb i) j % 2 ^ 48 = lw s (T.eb i) j % 2 ^ 48 ∧ (fld 48 s2 (T.eb i) j = 0 ↔ ¬ Twin es j) := fun j hj => by
    have h3 := (w2 j hj).2.2
    have hu := hN.us j hj
    have hlt := (s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16))).isLt
    have hd : Dup (keyAt s1 (T.eb i)) es.length j ↔ Twin es j := dup_iff (EntsAt.congr (fun a _ _ => m1 _) hN.ents) hj
    unfold fld lw at hu ⊢
    rw [h3]
    by_cases c : Twin es j
    · rw [if_pos (hd.mpr c), setTbit_eq_or_tbit _ (by rcases hu with h | h <;> omega), BitVec.toNat_or, show tbit.toNat = 2 ^ 48 from rfl, or48 (by rcases hu with h | h <;> omega)]
      refine ⟨by omega, ⟨fun h => by omega, fun h => absurd c h⟩⟩
    · rw [if_neg (fun h => c (hd.mp h))]
      refine ⟨rfl, fun _ => c, fun _ => ?_⟩
      rcases hu with h | h
      · exact h
      · exact absurd h.2 c
  have f32 : ∀ j < es.length, fld 32 s2 (T.eb i) j = fld 32 s (T.eb i) j := fun j hj => by have := (lws j hj).1; unfold fld; omega
  have ents2 : EntsAt s2 (T.eb i) es := fun j hj => by
    obtain ⟨⟨a0, a1, a2⟩, a3, a4⟩ := hN.ents j hj
    exact ⟨⟨(w2 j hj).1.trans a0, (w2 j hj).2.1.trans a1, a2⟩, by have := (lws j hj).1; omega, a4⟩
  -- ms_base
  obtain ⟨s3, r3, q3, ra3, g3, m3⟩ := Z.callM hc 252 342 _ _ rfl rfl (by decide) s2 q2
  have G3 : RegsPreserved (.x1 :: leafClob) s s3 := G2.trans g3 (fun _ h => h) (by decide)
  have E3 : Env T s3 := Z.Env.frameP hT E2 (fun r hr => g3 r (by revert r; decide)) fun a _ _ _ => m3 _
  obtain ⟨s4, r4, x13, q4, g4, m4⟩ := base_spec hc hT E3 hi ⟨(G3 _ (by decide)).trans hA.1, (G3 _ (by decide)).trans hA.2⟩ q3
  rw [ra3, hc.search.even] at q4
  have G4 : RegsPreserved (.x1 :: leafClob) s s4 := G3.trans g4 (fun _ h => h) (by decide)
  have M4 : ∀ a, s4.getMem a = s2.getMem a := fun a => (m4 a).trans (m3 a)
  have E4 : Env T s4 := Z.Env.frameP hT E2 (fun r hr => (g4 r (by revert r; decide)).trans (g3 r (by revert r; decide))) fun a _ _ _ => M4 _
  -- the mask
  obtain ⟨s5, β, r5, q5, hβ, eβ, x31, g5, m5⟩ := mask_spec hc hT hi s4 E4 ⟨(G4 _ (by decide)).trans hA.1, (G4 _ (by decide)).trans hA.2⟩ q4
  have G5 : RegsPreserved (.x1 :: leafClob) s s5 := G4.trans g5 (fun _ h => h) (by decide)
  have M5 : ∀ a, s5.getMem a = s2.getMem a := fun a => (m5 a).trans (M4 a)
  have E5 : Env T s5 := Z.Env.frameP hT E2 (fun r hr => by rw [G5 r (by revert r; decide), G2 r (by revert r; decide)]) fun a _ _ _ => M5 _
  have y9 : s5.getReg .x9 = BitVec.ofNat 64 (T.row i) := (G5 _ (by decide)).trans hA.2
  have hp : 2 ^ β ≤ 2 ^ T.bt i := Nat.pow_le_pow_right (by decide) hβ
  have hp1 : 0 < 2 ^ β := by positivity
  have hb20 : 2 ^ T.bt i ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (hT.bt i hi).1
  -- clear the buckets
  have w5 := rowW hT E5 hi (k := 5) (by omega)
  have v5 := rowOk hT hi (k := 5) (by omega)
  have w7 := rowW hT E5 hi (k := 7) (by omega)
  have v7 := rowOk hT hi (k := 7) (by omega)
  rw [← ad8, ← y9] at w5 v5 w7 v7
  obtain ⟨s6, t6, y5, y6, m6⟩ := u278 hc.search s5 q5 v7 v5
  have eub : (s5.getReg .x8) <<< ((s5.getMem (s5.getReg .x9 + 40#64)).toNat % 64) + s5.getMem (s5.getReg .x9 + 56#64) = BitVec.ofNat 64 (T.ub i) := by
    rw [show s5.getMem (s5.getReg .x9 + 40#64) = _ from w5, show s5.getMem (s5.getReg .x9 + 56#64) = _ from w7, G5 _ (by decide), hA.1, Nat.mod_eq_of_lt (hT.sh i hi)]; exact u0.1
  rw [eub] at y5 y6
  rw [x31, bv_shl_ofNat_eq _ 3 (by decide) (by omega), ad8, Nat.mul_comm] at y6
  obtain ⟨s7, t7, z7, o7⟩ := ztS hc.search (2 ^ β - 1) t6.pc y5 y6 u0.2.1 (by omega)
  rw [show 2 ^ β - 1 + 1 = 2 ^ β by omega] at t7 z7 o7
  have O7 : MemEqOutside [(T.ub i, T.ub i + 8 * 2 ^ T.bt i)] s2 s7 := fun a ha => by rw [outMono o7 le_rfl (by omega) a ha, m6, M5]
  -- registers of ms_link
  have G7 : RegsPreserved (.x1 :: leafClob) s s7 := (G5.trans t6.regs (fun _ h => h) (by decide)).trans t7.regs (fun _ h => h) (by decide)
  have E7 : Env T s7 := Z.Env.frameP hT E2 (fun r hr => by rw [G7 r (by revert r; decide), G2 r (by revert r; decide)]) fun a ha _ h => Z.outN O7 ha (by
    simp only [List.forall_mem_cons]; exact ⟨by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have w7' := rowW hT E7 hi (k := 7) (by omega)
  have v7' := rowOk hT hi (k := 7) (by omega)
  rw [← ad8, ← hA.2, ← G7 .x9 (by decide)] at w7' v7'
  obtain ⟨s8, t8, b11, b12, b14, b15, m8⟩ := u287 hc.search s7 t7.pc v7'
  have G8 : RegsPreserved (.x1 :: leafClob) s s8 := G7.trans t8.regs (fun _ h => h) (by decide)
  have O8 : MemEqOutside [(T.ub i, T.ub i + 8 * 2 ^ T.bt i)] s2 s8 := fun a ha => (m8 a).trans (O7 a ha)
  have E8 : Env T s8 := Z.Env.frameP hT E7 (fun r hr => t8.regs r (by revert r; decide)) fun a _ _ _ => m8 _
  have eb8 : Eqr s2 s8 (T.eb i) (T.eb i + 24 * es.length) := Eqr.of_out O8 (by omega) (by simp; omega)
  have C : UC T i β es out s8 := by
    refine ⟨E8, hi, ⟨(G8 _ (by decide)).trans hA.1, (G8 _ (by decide)).trans hA.2⟩, hβ, hr, fun j hj => ?_, h92, hlt, hnd, ?_, ?_, b14, b15.trans w7', ?_⟩
    · rw [Z.outN O8 (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, fun _ h => absurd h List.not_mem_nil⟩), far2 _ (by omega) (Or.inl (by omega))]
      exact harr j hj
    · rw [b12, G7 _ (by decide), r26, bv_shl_ofNat_eq _ 3 (by decide) (by omega)]
      exact (ad8 _ 0x128000).trans (congrArg _ (by omega))
    · rw [t8.regs _ (by decide), t7.regs _ (by decide), t6.regs _ (by decide), g5 _ (by decide)]; exact x13
    · rw [t8.regs _ (by decide), t7.regs _ (by decide), t6.regs _ (by decide)]; exact x31
  have I0 : UI T b i β es out s8 s8 [] := by
    refine ⟨t8.pc, b11, fun _ _ => rfl, EntsAt.congr eb8 ents2, fun j hj _ => by rw [fld_congr eb8 hj]; exact (lws j hj).2, fun x hx => ⟨?_, trivial⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [m8]; exact z7 x hx
  obtain ⟨s9, r9, I9⟩ := use_loop hc hT (hL T hT) C out [] s8 I0 rfl
  obtain ⟨t, t10, m10⟩ := u292 hc.search s9 I9.pc
  rw [I9.x11, I9.regs _ (by decide), C.x12, if_neg (lt_irrefl _)] at t10
  have k10 : ∀ r, t.getReg r = s9.getReg r := fun r => t10.regs r (by simp)
  have GT : RegsPreserved (.x1 :: leafClob) s t := fun r hr => by
    rw [k10, I9.regs r (fun h => hr ((by decide : ∀ x ∈ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30], x ∈ Reg.x1 :: leafClob) r h)), G8 r hr]
  have OT : MemEqOutside [(T.F + 112, T.F + 144), (0x13a000, 0x17e000), (T.eb i, T.eb i + 24 * T.room i), (T.ub i, T.ub i + 8 * 2 ^ T.bt i)] s t := fun a ha => by
    have a1 := ha _ List.mem_cons_self
    have a2 := ha (0x13a000, 0x17e000) (by simp)
    have a3 := ha (T.eb i, T.eb i + 24 * T.room i) (by simp)
    have a4 := ha (T.ub i, T.ub i + 8 * 2 ^ T.bt i) (by simp)
    dsimp only at a1 a2 a3 a4
    rw [m10, I9.fr a (by simp only [List.forall_mem_cons]; exact ⟨a4, a3, fun _ h => absurd h List.not_mem_nil⟩),
      O8 a (by simp only [List.forall_mem_cons]; exact ⟨a4, fun _ h => absurd h List.not_mem_nil⟩),
      O2 a (by simp only [List.forall_mem_cons]; exact ⟨a1, a2, by omega, fun _ h => absurd h List.not_mem_nil⟩)]
  have ON : MemEqOutside (FrN T i) s t := out_mono OT (by
    simp only [List.forall_mem_cons]
    exact ⟨Or.inr ⟨(T.F + 112, T.F + 144), by simp, le_rfl, le_rfl⟩, Or.inr ⟨(0x128000, 0x190000), by simp, by simp, by simp⟩, Or.inr ⟨(T.eb i, T.eb i + 24 * T.room i), by simp, le_rfl, le_rfl⟩,
      Or.inr ⟨(T.ub i, T.ub i + 8 * 2 ^ T.bt i), by simp, le_rfl, le_rfl⟩, fun _ h => absurd h List.not_mem_nil⟩)
  obtain ⟨p1, p2, p3⟩ := post_frN hT hi ON
  have f32T : ∀ j < es.length, fld 32 t (T.eb i) j = fld 32 s (T.eb i) j := fun j hj => by
    have : fld 32 t (T.eb i) j = fld 32 s9 (T.eb i) j := by unfold fld lw; rw [m10]
    rw [this, I9.f32 j hj, fld_congr eb8 hj, f32 j hj]
  have bkT : Bkts 48 t (T.ub i) (T.eb i) β es (loneP es out) := fun x hx =>
    ⟨(m10 _).trans (I9.bk x hx).1, Chain.congr (fun k _ => by unfold fld lw; rw [m10]) (I9.bk x hx).2⟩
  have saT : ∀ x < 32, t.getMem (BitVec.ofNat 64 (Tab.sa i + x)) = s.getMem (BitVec.ofNat 64 (Tab.sa i + x)) := fun x hx => Z.outN OT (by omega) (by
    simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  refine ⟨t, ?_, ⟨env_frN hT hi ON hE fun r hr => GT r (by revert r; decide), fun r hr => GT r fun h => hr ((by decide : ∀ x ∈ Reg.x1 :: leafClob, x ∈ allClob) r h), p1, p2, t10.pc,
    ⟨(GT _ (by decide)).trans hA.1, (GT _ (by decide)).trans hA.2⟩, p3 hmk, ?_⟩, OT⟩
  · have hz : 2 ^ β = zW T i := by rw [eβ, zW]; split_ifs <;> rfl
    have R2 : Run image s1 s2 (Nat.clog 2 es.length * (16 * es.length + 21) + 36 * es.length + 17) := ⟨n2, k2, l2, l2', r2⟩
    have R4 : Run image s3 s4 8 := ⟨5, 8, by omega, le_rfl, r4⟩
    refine ((((((((((Run.one r1).tr R2).tr (Run.one r3)).tr R4).tr r5).tr t6.toRun).tr t7.toRun).tr t8.toRun).tr r9).tr t10.toRun).mn ?_
    rw [hz, tailC]; omega
  · refine ⟨(saT 0 (by omega)).trans hN.cnt, (saT 8 (by omega)).trans hnF, hr, h1, h2, EntsAt.congr (fun a _ _ => m10 _) I9.ents, fun j hj => hlt j (List.mem_of_mem_filter hj), hnd.filter _, ?_,
      fun _ j hj hj' => (f32T j hj).trans (hN.nx j hj hj'), fun h4 x hx => ⟨?_, ?_⟩⟩
    · unfold UseB
      by_cases ce : i % 2 = 0
      · rw [if_pos ce] at eβ ⊢
        subst eβ
        have := bkT 0 (by decide)
        rw [inB_zero] at this; exact this
      · rw [if_neg ce] at eβ ⊢
        rw [← eβ]; exact bkT
    · have hlu := hT.lu i hi h4
      rw [Z.outN OT (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)]
      exact (hN.bk x hx).1
    · exact Chain.congr (fun k hk => f32T k (lt_of_lt_of_le (List.mem_range.mp (List.mem_of_mem_filter hk)) hN.le)) (hN.bk x hx).2

/-! ### A nonce node -/

/-- `m2_nonce`: the nonces that are left. -/
theorem nonce_loop (hc : SrAt image b) (hT : TabOK T) {i k x rd : Nat} (hi : T.Nd i) (hF : Fits T c (.tip T.R) i k x) :
    ∀ (m : Nat) (s : MachineState) (es : List PEnt), es.length + m = T.R → s.pc = ad b 121 → Env T s → AtS T s i es.length → NodeL T s i rd es →
    Amt image s (tipsP c k x m es) (79 * m + 1) fun u es' _ n => n = m ∧ es'.length = T.R ∧ u.pc = ad b 125 ∧ Env T u ∧ AtS T u i T.R ∧ NodeL T u i rd es' ∧ RegsPreserved allClob s u ∧
      MemEqOutside (FrN T i) s u
  | 0, s, es, hm, hpc, hE, hA, hN => by
    have hR := hT.R
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    obtain ⟨t, t1, m1⟩ := u125 hc.search s hpc
    rw [hA.2.2, hE.s5, tn (by omega), tn (by omega), if_neg (by omega)] at t1
    have k1 : ∀ r, t.getReg r = s.getReg r := fun r => t1.regs r (by simp)
    refine Amt.steps (k1 := 1) (K := 0) t1.run le_rfl le_rfl (Amt.pure ?_)
    exact ⟨rfl, by omega, t1.pc, Z.Env.frameP hT hE (fun r _ => k1 r) fun a _ _ _ => m1 _, ⟨⟨(k1 _).trans hA.1.1, (k1 _).trans hA.1.2⟩, (k1 _).trans hA.2.1, by rw [k1, hA.2.2]; congr 1⟩,
      hN.congr (m1 _) (fun _ _ _ => m1 _) (fun _ _ _ => m1 _), fun r _ => k1 r, fun a _ => m1 a⟩
  | m + 1, s, es, hm, hpc, hE, hA, hN => by
    have hR := hT.R
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    have F0 := hT.F
    have e0 := hT.eb i hi
    have l0 := hT.lb i hi
    have i2 := hi.2
    have tp := hT.tip0.2
    obtain ⟨f1, f2, -, f4, f5⟩ := hF
    have hroom : T.room i = T.R := if_neg (by omega)
    have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x118000 := by unfold Tab.sa; omega
    obtain ⟨s1, t1, m1⟩ := u125 hc.search s hpc
    rw [hA.2.2, hE.s5, tn (by omega), tn (by omega), if_pos (by omega)] at t1
    obtain ⟨s2, r2, q2, ra2, g2, m2⟩ := Z.callM hc 122 374 _ _ rfl rfl (by decide) s1 t1.pc
    have G2 : RegsPreserved [.x1] s s2 := t1.regs.trans g2 (by decide) (fun _ h => h)
    have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
    have E2 : Env T s2 := Z.Env.frameP hT hE (fun r hr => G2 r (by revert r; decide)) fun a _ _ _ => M2 _
    have H := Z.htip_spec hc hT s2 q2 E2 f1 f2 (log2_lt hT hi) ⟨(G2 _ (by decide)).trans hA.1.1, (G2 _ (by decide)).trans hA.1.2⟩ ((G2 _ (by decide)).trans hA.2.2) (f5 es.length (by omega))
    have et : tipsP c k x (m + 1) es = hQuery (c.ask k x es.length (T.inp i).1 (T.inp i).2) >>= fun a => tipsP c k x m (es ++ [⟨merkleNodeOf a, 0, 0⟩]) := by
      rw [tipsP, tipP, f4, bind_assoc]; simp only [pure_bind]
    rw [et]
    refine (Amt.steps (k1 := 2) (K := 79 * m + 78) (t1.run.trans r2) le_rfl le_rfl (Amt.bind H (by omega) ?_)).mono (by omega) fun _ _ _ _ _ h => h
    rintro s3 a k3 n3 hk3 ⟨hn3, q3, v10, v11, v12, g3, o3⟩
    rw [ra2, hc.search.even] at q3
    have far3 : ∀ y, y < MEMORY_BYTES → (0x1060 ≤ y ∧ y < T.F + 112) → s3.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y hy h => (Z.outN o3 hy (by
      simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans (M2 _)
    obtain ⟨s4, r4, q4, ra4, g4, m4⟩ := Z.callM hc 123 395 _ _ rfl rfl (by decide) s3 q3
    have G4 : RegsPreserved (.x1 :: Z.hCl) s s4 := (G2.trans g3 (by decide) (by decide) : RegsPreserved (.x1 :: Z.hCl) s s3).trans g4 (fun _ h => h) (by decide)
    have E4 : Env T s4 := Z.Env.frameP hT E2 (fun r hr => by rw [G4 r (by revert r; decide), G2 r (by revert r; decide)]) fun y hy h _ => (m4 _).trans (Z.outN o3 hy (by
      unfold Scr at h; simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩))
    have N4 : NodeL T s4 i rd es := hN.congr ((m4 _).trans (far3 _ (by omega) (by omega))) (fun y h1 h2 => (m4 _).trans (far3 _ (by omega) (by omega))) fun y h1 h2 =>
      (m4 _).trans (far3 _ (by omega) (by omega))
    obtain ⟨s5, ⟨n5, k5, l5, l5', r5⟩, A5, -, N5, q5, g5, o5⟩ := append_spec hc hT s4 i rd es ⟨merkleNodeOf a, 0, 0⟩ q4 E4 hi
      ⟨⟨(G4 _ (by decide)).trans hA.1.1, (G4 _ (by decide)).trans hA.1.2⟩, (G4 _ (by decide)).trans hA.2.1, (G4 _ (by decide)).trans hA.2.2⟩ N4 (by omega)
      ((g4 _ (by decide)).trans v10) ((g4 _ (by decide)).trans v11) (merkle_hiBit_zero (inMerkle_merkleNodeOf a)) ((g4 _ (by decide)).trans v12) (by dsimp only; omega) (by dsimp only; omega)
    rw [ra4, hc.search.even] at q5
    obtain ⟨s6, t6, m6⟩ := u128 hc.search s5 q5
    have k6 : ∀ r, s6.getReg r = s5.getReg r := fun r => t6.regs r (by simp)
    have G6 : RegsPreserved allClob s s6 := fun r hr => by
      have key : ∀ x ∈ [Reg.x5, .x6, .x13, .x25] ++ (.x1 :: Z.hCl), x ∈ allClob := by decide
      rw [k6, g5 r (fun h => hr (key r (List.mem_append_left _ h))), G4 r (fun h => hr (key r (List.mem_append_right _ h)))]
    have O6 : MemEqOutside (FrN T i) s s6 := fun y hy => by
      have a1 := hy _ List.mem_cons_self
      have a2 := hy (T.F + 112, T.F + 144) (by simp)
      have a3 := hy (T.eb i, T.eb i + 24 * T.room i) (by simp)
      have a4 := hy (Tab.sa i, Tab.sa i + 32) (by simp)
      dsimp only at a1 a2 a3 a4
      rw [m6, o5 y (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩), m4,
        o3 y (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩), M2]
    have E6 : Env T s6 := env_frN hT hi O6 hE fun r hr => by
      rw [k6, g5 r (by revert r; decide), G4 r (by revert r; decide)]
    have ll : (es ++ [(⟨merkleNodeOf a, 0, 0⟩ : PEnt)]).length = es.length + 1 := by simp
    have IH := nonce_loop hc hT hi ⟨f1, f2, rfl, f4, f5⟩ m s6 (es ++ [⟨merkleNodeOf a, 0, 0⟩]) (by omega) t6.pc E6
      ⟨⟨(k6 _).trans A5.1.1, (k6 _).trans A5.1.2⟩, (k6 _).trans A5.2.1, by rw [k6, A5.2.2, ll]⟩ (N5.congr (m6 _) (fun _ _ _ => m6 _) (fun _ _ _ => m6 _))
    refine (Amt.steps (k1 := 21) (K := 79 * m + 1) (Q := fun u es' _ n => n = m ∧ es'.length = T.R ∧ u.pc = ad b 125 ∧ Env T u ∧ AtS T u i T.R ∧ NodeL T u i rd es' ∧ RegsPreserved allClob s6 u ∧
      MemEqOutside (FrN T i) s6 u) ((SafeSteps.trans r4 r5).trans t6.run) (by omega) (by omega) IH).mono (by omega) ?_
    rintro u es' ku n _ ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
    exact ⟨by omega, b2, b3, b4, b5, b6, G6.trans b7 (fun _ h => h) (fun _ h => h), fun y hy => (b8 y hy).trans (O6 y hy)⟩

/-- **`TipStmt`.** -/
theorem tip_stmt (hc : SrAt image b) (hL : ∀ T, TabOK T → LinkSpecB image b T) : TipStmt image b := by
  intro T c i k x es s hT hLim hE hi hF hpc hA hmk hN hle
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hES : aES = 0x128000 := rfl
  have hR := hT.R
  have F0 := hT.F
  have e0 := hT.eb i hi
  have l0 := hT.lb i hi
  have i2 := hi.2
  have tp := hT.tip0.2
  have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x118000 := by unfold Tab.sa; omega
  have esa : s.getReg .x22 + (s.getReg .x8) <<< 5 = BitVec.ofNat 64 (Tab.sa i) := by
    rw [hE.s6, hA.1, bv_shl_ofNat_eq _ 5 (by decide) (by omega), ad8]; unfold Tab.sa; congr 1; omega
  obtain ⟨s1, t1, -, x24, x25, m1⟩ := u122 hc.search s hpc (by rw [esa]; exact ok (by unfold Tab.sa; omega) (by omega))
  rw [esa] at x24 x25
  rw [hN.cnt] at x25
  have E1 : Env T s1 := Z.Env.frameP hT hE (fun r hr => t1.regs r (by revert r; decide)) fun a _ _ _ => m1 _
  have H := nonce_loop (rd := es.length) hc hT hi hF (T.R - es.length) s1 es (by omega) t1.pc E1 ⟨⟨(t1.keep .x8).trans hA.1, (t1.keep .x9).trans hA.2⟩, x24, x25⟩
    (hN.congr (m1 _) (fun _ _ _ => m1 _) (fun _ _ _ => m1 _))
  rw [← bind_pure (tipsP c k x (T.R - es.length) es)]
  refine (Amt.steps (k1 := 3) (K := 79 * (T.R - es.length) + 1 + (4 * T.R + 4 + (tailC T.R T.R + 3 * zW T i))) t1.run le_rfl le_rfl (Amt.bind H (by omega) ?_)).mono
    (by unfold wTip cEnt; omega) fun _ _ _ _ _ h => h
  rintro s2 es' k2 n2 hk2 ⟨hn2, hlen, q2, E2, A2, N2, g2, o2⟩
  -- the length of the complete list, and MS_ES
  have esa8 : s2.getReg .x24 + 8#64 = BitVec.ofNat 64 (Tab.sa i + 8) := by rw [A2.2.1, ad8]
  obtain ⟨s3, t3, y5, y26, m3⟩ := u129 hc.search s2 q2 (by rw [esa8]; exact ok (by unfold Tab.sa; omega) (by omega))
  rw [esa8, A2.2.2] at m3
  obtain ⟨s4, t4, z26, w4, o4⟩ := fillES hc.search (T.R - 1) (a := aES) (i := 0) (n := T.R) t3.pc y5 y26 ((t3.keep .x25).trans A2.2.2) (by omega) (by decide) (by omega) (by omega)
  rw [show T.R - 1 + 1 = T.R by omega] at t4 w4 o4
  obtain ⟨s5, t5, m5⟩ := u136 hc.search s4 t4.pc
  have k5 : RegsPreserved [.x5, .x26] s2 s5 := fun r hr => by rw [t5.regs r (by simp), t4.regs r hr, t3.regs r hr]
  have o3 : MemEqOutside [(Tab.sa i + 8, Tab.sa i + 16)] s2 s3 := out1 m3 (by omega) le_rfl (by omega)
  have O5 : MemEqOutside [(Tab.sa i + 8, Tab.sa i + 16), (aES, aES + 8 * T.R)] s2 s5 := fun a ha => by
    rw [m5, o4 a (by simp only [List.forall_mem_cons]; exact ⟨ha (aES, aES + 8 * T.R) (by simp), fun _ h => absurd h List.not_mem_nil⟩),
      o3 a (by simp only [List.forall_mem_cons]; exact ⟨ha _ List.mem_cons_self, fun _ h => absurd h List.not_mem_nil⟩)]
  have far5 : ∀ y, y < MEMORY_BYTES → (y < Tab.sa i + 8 ∨ 0x190000 ≤ y) → s5.getMem (BitVec.ofNat 64 y) = s2.getMem (BitVec.ofNat 64 y) := fun y hy h => Z.outN O5 hy (by
    simp only [List.forall_mem_cons, aES]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have O5' : MemEqOutside (FrN T i) s s5 := fun a ha => by
    have a1 := ha (0x128000, 0x190000) (by simp)
    have a2 := ha (Tab.sa i, Tab.sa i + 32) (by simp)
    dsimp only at a1 a2
    rw [O5 a (by simp only [List.forall_mem_cons, aES]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩), o2 a ha, m1]
  have G5 : RegsPreserved allClob s s5 := (t1.regs.trans g2 (by decide) (fun _ h => h)).trans k5 (fun _ h => h) (by decide)
  have E5 : Env T s5 := Z.Env.frameP hT E2 (fun r hr => k5 r (by revert r; decide)) fun a ha _ h => Z.outN O5 ha (by
    simp only [List.forall_mem_cons, aES]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have hroom := N2.room
  obtain ⟨u, ru, P, _⟩ := tail_spec hc hL T i es.length T.R es' (List.range es'.length) s5 hT E5 hi t5.pc ⟨(k5 _ (by decide)).trans A2.1.1, (k5 _ (by decide)).trans A2.1.2⟩
    ((post_frN hT hi O5').2.2 hmk) (by rw [k5 _ (by decide), A2.2.2, hlen]) (by rw [t5.regs _ (by simp), z26, List.length_range, hlen])
    (N2.congr (far5 _ (by omega) (by omega)) (fun y h1 h2 => far5 _ (by omega) (by omega)) fun y h1 h2 => far5 _ (by omega) (by omega))
    (by rw [m5, o4 _ (by simp only [List.forall_mem_cons, aES]; exact ⟨by rw [tn (by omega)]; omega, fun _ h => absurd h List.not_mem_nil⟩), m3, if_pos rfl]) hle (by omega) (by omega)
    (fun j hj => by
      rw [List.length_range, hlen] at hj
      rw [m5, w4 j hj, List.getElem_range]; exact congrArg _ (Nat.zero_add j))
    (by rw [List.length_range]; omega) (fun j hj => List.mem_range.mp hj) List.nodup_range
  obtain ⟨nu, ku, lu, lu', ru⟩ := ru
  rw [List.length_range, hlen] at lu'
  refine (Amt.steps (k1 := 4 * T.R + 4 + (tailC T.R T.R + 3 * zW T i)) (K := 0) (((t3.run.trans t4.run).trans t5.run).trans ru) (by omega) (by omega) (Amt.pure ?_)).mono (by omega)
    fun _ _ _ _ _ h => h
  exact ⟨by omega, hlen, P.env, G5.trans P.regs (fun _ h => h) (fun _ h => h), fun a ha => (P.mem a ha).trans ((post_frN hT hi O5').1 a ha),
    fun a a1 a2 a3 a4 => (P.chg a a1 a2 a3 a4).trans ((post_frN hT hi O5').2.1 a a1 a2 a3 a4), P.pc, P.at_, P.mark, P.node⟩

end ShrincsGolfCandidate.S2769.Machine.Sr
