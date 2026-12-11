import ShrincsGolfCandidate.Match.Machine.SrBatchNode
import ShrincsGolfCandidate.Match.Machine.SrLazy
import ShrincsGolfCandidate.Match.Machine.SrTopBlk

/-!
# Tree search, second phase: the walk over the tree (`SrWalk.lean`)

`walk_spec`: from `m2_down` (118) at node `i` to `m2_next` (304) at `i`, the program is `batchP`. By induction on the tree, from `TipStmt` and `JoinStmt` (SrBatchNode).

* Budget: `wW T t i`, less `cr st` for what the lazy phase has done: `cEnt` for an entry, `cHlf` for a half-step.
* The waiting pairs of a node are a chain of `nx` fields in a child list. The second phase of the child keeps them: the lazy buckets hold the same entries before and
  after, and a bucket fixes the fields of its entries (`fld_keep`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Wk

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Entries are only added -/

theorem tips_pre (k i : Nat) : ∀ m es, PathInv (fun y => es <+: y) (tipsP c k i m es)
  | 0, es => List.prefix_refl es
  | m + 1, es => fun v => (tips_pre k i m _).mono fun _ h => (List.prefix_append _ _).trans h

theorem more_pre (β n k i : Nat) (l r : PSt) (X Y : List PEnt) : ∀ f es s q, PathInv (fun y => es <+: y) (moreP c β n k i l r X Y f es s q)
  | 0, es, _, _ => List.prefix_refl es
  | f + 1, es, s, [] => by
    rw [moreP]; split_ifs
    · exact List.prefix_refl es
    · exact more_pre β n k i l r X Y f es _ _
    · exact List.prefix_refl es
  | f + 1, es, s, p :: q => by
    rw [moreP]; split_ifs
    · exact List.prefix_refl es
    · exact fun v => (more_pre β n k i l r X Y f _ _ _).mono fun _ h => (List.prefix_append _ _).trans h

theorem use_pre (k i : Nat) (l r : PSt) (F : List PEnt) : ∀ ps es out, PathInv (fun y => es <+: y.1) (useP c k i l r F ps es out)
  | [], es, _ => List.prefix_refl es
  | p :: ps, es, out => by
    rw [useP]; split
    · exact use_pre k i l r F ps es _
    · exact fun v => (use_pre k i l r F ps _ _).mono fun _ h => (List.prefix_append _ _).trans h

theorem batch_pre : ∀ t k i st, PathInv (fun y : PSt × Nat × List Nat => st.es <+: y.1.es) (batchP c t k i st)
  | .tip _, k, i, .tip es => (tips_pre k i _ es).bind fun _ h => h
  | .join β n tl tr, k, i, .join es l r s q => by
    rw [batchP_join]
    refine (batch_pre tl _ _ l).bind fun L _ => (batch_pre tr _ _ r).bind fun R _ => PathInv.bind (P := fun y : List PEnt × Nat × List Nat => es <+: y.1) ?_ fun y (h : es <+: y.1) => (show es <+: y.1 from h)
    exact (more_pre β n k i _ _ _ _ _ es s q).bind fun F hF => (use_pre k i _ _ F _ F []).bind fun _ h => hF.trans h
  | .tip _, _, _, .join es _ _ _ _ => List.prefix_refl es
  | .join .., _, _, .tip es => List.prefix_refl es

theorem Amt.inv {α : Type} {s : MachineState} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} {P : α → Prop} (h : Amt image s i K Q)
    (hP : PathInv P i) : Amt image s i K fun u a k m => Q u a k m ∧ P a :=
  (SafeSimRun.inv h hP).conseq le_rfl fun _ _ _ ⟨⟨k, h0, h1, h2, h3⟩, hp⟩ _ => ⟨k, h0, h1, h2, h3, hp⟩

/-! ### Frames -/

theorem own_wrk (hT : TabOK T) {j a : Nat} (hj : j < 2 * T.tip0) (h : Own T j a) : ¬ (0x118000 ≤ a ∧ a < 0x190000) := by
  have h0 := hT.tip0.2
  rcases h with h | ⟨h, h1 | h1 | h1⟩
  · unfold Tab.sa at h; omega
  · have := hT.eb j h; omega
  · have := hT.lb j h; omega
  · have := hT.ub j h; omega

theorem chg_own (hT : TabOK T) {S : Nat → Prop} {s u : MachineState} (h : ChgB T S s u) {j : Nat} (h1 : 1 ≤ j) (h2 : j < 2 * T.tip0) (hS : ¬ S j) (a : Nat) (ha : Own T j a) :
    u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
  h a (own_scrZ hT h2 ha).2 (own_scrZ hT h2 ha).1 (own_wrk hT h2 ha) fun j' a1 a2 a3 a4 => hS (hT.sep j' j a a1 a2 h1 h2 a4 ha ▸ a3)

theorem ChgB.trans' {S S' R : Nat → Prop} {s t u : MachineState} (h : ChgB T S s t) (h' : ChgB T S' t u) (h1 : ∀ j, S j → R j) (h2 : ∀ j, S' j → R j) : ChgB T R s u :=
  fun a a1 a2 a3 a4 => (h' a a1 a2 a3 fun j b1 b2 b3 => a4 j b1 b2 (h2 j b3)).trans (h a a1 a2 a3 fun j b1 b2 b3 => a4 j b1 b2 (h1 j b3))

/-- Same memory on the entries of a node. -/
theorem ents_frame {s u : MachineState} {eb : Nat} {es : List PEnt} (he : ∀ j < es.length, ∀ z < 24, u.getMem (BitVec.ofNat 64 (eb + 24 * j + z)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + z)))
    (h : EntsAt s eb es) : EntsAt u eb es := fun j hj => by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h j hj
  exact ⟨⟨(he j hj 0 (by omega)).trans h1, (he j hj 8 (by omega)).trans h2, h3⟩, by unfold lw at h4 ⊢; rw [he j hj 16 (by omega)]; exact h4, h5⟩

theorem NodeD.frame {s u : MachineState} {i rd nF : Nat} {es : List PEnt} {us : List Nat} (hi : T.Nd i) (hm : ∀ a, Own T i a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : NodeD T s i rd es nF us) : NodeD T u i rd es nF us := by
  have hr := h.room
  have he : ∀ j < es.length, ∀ z < 24, u.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩)
  have hb : ∀ x < 2 ^ T.bt i, u.getMem (BitVec.ofNat 64 (T.ub i + 8 * x)) = s.getMem (BitVec.ofNat 64 (T.ub i + 8 * x)) := fun x hx => hm _ (Or.inr ⟨hi, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩)
  have hb' : ∀ x < 2 ^ T.bt i, u.getMem (BitVec.ofNat 64 (T.lb i + 8 * x)) = s.getMem (BitVec.ofNat 64 (T.lb i + 8 * x)) := fun x hx => hm _ (Or.inr ⟨hi, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
  have hc : ∀ f (l : List Nat), (∀ j ∈ l, j < es.length) → Chain f s (T.eb i) l → Chain f u (T.eb i) l := fun f => Chain.frameZ fun j hj => he j hj 16 (by omega)
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩)).trans h.cnt, (hm _ (Or.inl ⟨by omega, by omega⟩)).trans h.full, hr, h.rdl, h.le, ents_frame he h.ents, h.lt, h.nodup, ?_, fun h4 j hj hr' => ?_, fun h4 x hx => ?_⟩
  · have hu := h.use
    unfold UseB at hu ⊢
    split_ifs at hu ⊢
    · have := hb 0 (by positivity)
      exact ⟨this.trans hu.1, hc _ _ h.lt hu.2⟩
    · exact fun x hx => ⟨(hb x hx).trans (hu x hx).1, hc _ _ (fun j hj => h.lt j (List.mem_of_mem_filter hj)) (hu x hx).2⟩
  · have := h.nx h4 j hj hr'
    unfold fld lw at this ⊢; rw [he j hj 16 (by omega)]; exact this
  · refine ⟨(hb' x hx).trans (h.bk h4 x hx).1, hc _ _ (fun j hj => ?_) (h.bk h4 x hx).2⟩
    have := List.mem_range.mp (List.mem_of_mem_filter hj)
    have := h.rdl; have := h.le; omega

/-- A chain fixes the fields of its entries. -/
theorem chain_fld {f eb : Nat} {s u : MachineState} : ∀ {l : List Nat}, Chain f s eb l → Chain f u eb l → ∀ j ∈ l, fld f u eb j = fld f s eb j
  | _ :: _, h, h', j, hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · exact h'.1.trans h.1.symm
    · exact chain_fld h.2 h'.2 j hj

theorem fld_keep {s u : MachineState} {lb eb β rd : Nat} {es es' : List PEnt} (h : Bkts 32 s lb eb β es (List.range rd)) (h' : Bkts 32 u lb eb β es' (List.range rd)) (hp : es <+: es')
    (hr : rd ≤ es.length) : ∀ j < rd, fld 32 u eb j = fld 32 s eb j := fun j hj => by
  have hx : (es.getD j default).v.toNat % 2 ^ β < 2 ^ β := Nat.mod_lt _ (by positivity)
  have e : inB β es' (List.range rd) = inB β es (List.range rd) := funext fun x => List.filter_congr fun a ha => by
    have ha := List.mem_range.1 ha
    obtain ⟨z, rfl⟩ := hp
    rw [List.getD_append _ _ _ _ (by omega)]
  have h2 := (h' _ hx).2
  rw [e] at h2
  exact chain_fld (h _ hx).2 h2 j (List.mem_filter.2 ⟨List.mem_range.2 hj, by simp⟩)

theorem chain_to {f eb n : Nat} {s u : MachineState} (h : ∀ j < n, fld f u eb j = fld f s eb j) : ∀ l : List Nat, (∀ j ∈ l, j < n) → Chain f s eb l → Chain f u eb l
  | [], _, _ => trivial
  | j :: l, hl, ⟨a, b⟩ => ⟨(h j (hl j List.mem_cons_self)).trans a, chain_to h l (fun k hk => hl k (List.mem_cons_of_mem _ hk)) b⟩

/-- `EntT` below the root, with the range of the nodes. -/
def EntN (T : Tab) (s : MachineState) : Nat → PSt → Prop
  | i, .tip es => i < 2 * T.tip0 ∧ EntsAt s (T.eb i) es ∧ es.length ≤ T.room i
  | i, .join es l r _ _ => i < 2 * T.tip0 ∧ (EntsAt s (T.eb i) es ∧ es.length ≤ T.room i) ∧ EntN T s (2 * i) l ∧ EntN T s (2 * i + 1) r
theorem EntN.t {s : MachineState} : ∀ {i : Nat} {st : PSt}, EntN T s i st → EntT T s i st
  | _, .tip _, h => h.2
  | _, .join .., h => ⟨fun _ => h.2.1, h.2.2.1.t, h.2.2.2.t⟩
theorem ents_own {s u : MachineState} {i : Nat} {es : List PEnt} (hi : T.Nd i) (hr : es.length ≤ T.room i) (hm : ∀ a, Own T i a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : EntsAt s (T.eb i) es) : EntsAt u (T.eb i) es := ents_frame (fun _ _ _ _ => hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩)) h
theorem EntN.frame {s u : MachineState} : ∀ {i : Nat} {st : PSt}, 2 ≤ i → (∀ j, Sub i j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) →
    EntN T s i st → EntN T u i st
  | i, .tip _, hi, hm, ⟨h1, h2, h3⟩ => ⟨h1, ents_own ⟨hi, h1⟩ h3 (hm i (Sub.reflZ i) h1) h2, h3⟩
  | i, .join .., hi, hm, ⟨h1, ⟨h2, h3⟩, h4, h5⟩ => ⟨h1, ⟨ents_own ⟨hi, h1⟩ h3 (hm i (Sub.reflZ i) h1) h2, h3⟩,
      EntN.frame (by omega) (fun j hj => hm j (Sub.upZ (e := 0) (by omega) hj)) h4, EntN.frame (by omega) (fun j hj => hm j (Sub.upZ (e := 1) (by omega) hj)) h5⟩
/-- The entries of the top node are given. -/
theorem EntN.kid {s u : MachineState} {i : Nat} {st : PSt} (hi : 2 ≤ i) (h : EntN T s i st) (he : EntsAt u (T.eb i) st.es)
    (hm : ∀ j, 2 * i ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) : EntN T u i st := by
  cases st with
  | tip es => exact ⟨h.1, he, h.2.2⟩
  | join es l r a q =>
    exact ⟨h.1, ⟨he, h.2.1.2⟩, h.2.2.1.frame (by omega) fun j hj => hm j hj.geZ, h.2.2.2.frame (by omega) fun j hj => hm j (by have := Sub.geZ hj; omega)⟩

/-! ### Budget -/

/-- Half-steps that the lazy phase has made. -/
def hs : PSt → Nat
  | .tip _ => 0
  | .join _ l r s _ => s + hs l + hs r
/-- What the lazy phase has already done. -/
def cr (st : PSt) : Nat := cEnt * tot st + cHlf * hs st
/-- **Own cycles of the second phase** in the subtree `t` at node `i`. -/
def wW (T : Tab) : Tr → Nat → Nat
  | .tip r, i => cEnt * r + wTip r + 3 * zW T i + 1
  | .join _ n l r, i => cEnt * (2 * n) + cHlf * (2 * l.cap) + wJoin n l.cap + 3 * zW T i + 15 + wW T l (2 * i) + wW T r (2 * i + 1)

theorem cr_le : ∀ {t : Tr} {st : PSt} {i k x : Nat}, Fits T c t i k x → Even t st → st.es.length ≤ t.cap ∧ cr st + 1 ≤ wW T t i ∧ tot st ≤ t.hardAt
  | .tip r, .tip es, i, k, x, _, e => by
    have e : es.length ≤ r := e
    refine ⟨e, ?_, e⟩
    simp only [cr, tot, hs, wW, cEnt, cHlf]; omega
  | .join _ n l r, .join es a b' s q, i, k, x, f, e => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    obtain ⟨-, -, -, -, f5, f6, f7⟩ := f
    obtain ⟨a1, a2, a3⟩ := cr_le f6 e4
    obtain ⟨b1, b2, b3⟩ := cr_le f7 e5
    refine ⟨e1, ?_, ?_⟩
    · simp only [cr, tot, hs, wW, cEnt, cHlf] at a2 b2 ⊢; omega
    · simp only [tot, Tr.hardAt]; omega
  | .tip _, .join .., _, _, _, _, e => e.elim
  | .join .., .tip _, _, _, _, _, e => e.elim

/-! ### Down and up -/

theorem log2_kid {i e : Nat} (hi : 1 ≤ i) (he : e < 2) : (2 * i + e).log2 = i.log2 + 1 := by
  rw [Nat.log2_def, if_pos (by omega)]; congr 2; omega

theorem env_mem {s t : MachineState} (e : Env T s) {cl : List Reg} (hr : RegsPreserved cl s t) (hcl : ∀ r ∈ [Reg.x2, .x3, .x18, .x19, .x20, .x21, .x22, .x23], r ∉ cl) (hm : ∀ a, t.getMem a = s.getMem a) :
    Env T t := by
  have h : ∀ r ∈ [Reg.x2, .x3, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r := fun r h => hr r (hcl r h)
  refine ⟨(h _ (by simp)).trans e.sp, (h _ (by simp)).trans e.gp, (h _ (by simp)).trans e.s2, (h _ (by simp)).trans e.s3, (h _ (by simp)).trans e.s4, (h _ (by simp)).trans e.s5, (h _ (by simp)).trans e.s6,
    (h _ (by simp)).trans e.s7, fun d hd k hk => (hm _).trans (e.tab d hd k hk), fun i h1 h2 => ?_⟩
  have := e.inp i h1 h2
  unfold NodeAt at this ⊢
  simpa only [hm] using this

/-- SafeSteps that only move between nodes. -/
structure Mv (image : Image) (b : Word) (T : Tab) (n p j : Nat) (s t : MachineState) : Prop where
  run : SafeSteps image s n n t
  pc : t.pc = ad b p
  at_ : AtN T t j
  env : Env T t
  regs : RegsPreserved [.x5, .x8, .x9] s t
  mem : ∀ a, t.getMem a = s.getMem a

theorem mv_tip (hc : SrAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s i) (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0) (hpc : s.pc = ad b 114) : ∃ t, Mv image b T 1 118 i s t := by
  have h0 := hT.tip0
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t, h, m⟩ := Top.tD hc.search s hpc
  rw [hA.1, e.s4, tn (by omega), tn (by omega), if_neg (by omega)] at h
  exact ⟨t, h.run, h.pc, ⟨(h.keep .x8).trans hA.1, (h.keep .x9).trans hA.2⟩, env_mem e h.regs (by decide) m, h.regs.mono (by decide), m⟩

theorem mv_down (hc : SrAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s i) (h1 : 1 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 114) : ∃ t, Mv image b T 4 114 (2 * i) s t := by
  have h0 := hT.tip0
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t, h, m⟩ := Top.tD hc.search s hpc
  rw [hA.1, e.s4, tn (by omega), tn (by omega), if_pos (by omega)] at h
  obtain ⟨u, h', e8, e9, m'⟩ := Top.tD2 hc.search t h.pc
  have hh := h.trans h' [.x8, .x9]
  have mm : ∀ a, u.getMem a = s.getMem a := fun a => (m' a).trans (m a)
  refine ⟨u, hh.run, hh.pc, ⟨?_, ?_⟩, env_mem e hh.regs (by decide) mm, hh.regs.mono (by decide), mm⟩
  · rw [e8, h.keep .x8, hA.1, bv_shl_ofNat_eq _ 1 (by omega) (by omega)]; congr 1; ring
  · rw [e9, h.keep .x9, hA.2, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, ad8, Tab.row, Tab.row, show (2 * i).log2 = i.log2 + 1 from log2_kid (e := 0) h1 (by omega)]; congr 1

theorem mv_right (hc : SrAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s (2 * i)) (h1 : 1 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 282) : ∃ t, Mv image b T 3 114 (2 * i + 1) s t := by
  have h0 := hT.tip0
  obtain ⟨t, h, e8, m⟩ := Top.tM hc.search s hpc
  have hz : s.getReg .x8 &&& 1#64 = 0#64 := by
    rw [hA.1]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]; simp
  rw [if_pos hz] at h
  refine ⟨t, h.run, h.pc, ⟨by rw [e8, hA.1]; exact ad8 _ 1, ?_⟩, env_mem e h.regs (by decide) m, h.regs.mono (by decide), m⟩
  rw [h.keep .x9, hA.2, Tab.row, Tab.row, log2_kid (e := 1) h1 (by omega), show (2 * i).log2 = i.log2 + 1 from log2_kid (e := 0) h1 (by omega)]

theorem wk_sub_one (n : Nat) : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [show (18446744073709551615#64 : Word) = -BitVec.ofNat 64 1 by decide +kernel, ← ad8, add_neg_cancel_right]
theorem wk_sub_row (n : Nat) : BitVec.ofNat 64 (n + 64) + 18446744073709551552#64 = BitVec.ofNat 64 n := by
  rw [show (18446744073709551552#64 : Word) = -BitVec.ofNat 64 64 by decide +kernel, ← ad8, add_neg_cancel_right]

theorem mv_up (hc : SrAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s (2 * i + 1)) (h1 : 2 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 282) : ∃ t, Mv image b T 8 133 i s t := by
  have h0 := hT.tip0
  obtain ⟨t, h, e8, m⟩ := Top.tM hc.search s hpc
  have hz : ¬ s.getReg .x8 &&& 1#64 = 0#64 := by
    rw [hA.1]; intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod, show (0#64 : Word).toNat = 0 from rfl] at this
    omega
  rw [if_neg hz] at h
  obtain ⟨u, h', f8, f9, m'⟩ := Top.tM2 hc.search t h.pc
  have hv : (t.getReg .x8 + 18446744073709551615#64) >>> 1 = BitVec.ofNat 64 i := by
    rw [e8, hA.1, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ad8, wk_sub_one]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]; omega
  have hn : ¬ (t.getReg .x8 + 18446744073709551615#64) >>> 1 = 1#64 := by
    rw [hv]; intro h
    have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl] at this; omega
  rw [if_neg hn] at h'
  have hh := h.trans h' [.x5, .x8, .x9]
  have mm : ∀ a, u.getMem a = s.getMem a := fun a => (m' a).trans (m a)
  refine ⟨u, hh.run, hh.pc, ⟨f8.trans hv, ?_⟩, env_mem e hh.regs (by decide) mm, hh.regs, mm⟩
  rw [f9, h.keep .x9, hA.2, Tab.row, Tab.row, log2_kid (e := 1) (by omega) (by omega), show T.tb + 64 * (i.log2 + 1) = T.tb + 64 * i.log2 + 64 by ring, wk_sub_row]

end ShrincsGolfCandidate.S2769.Machine.Sr.Wk
