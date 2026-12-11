import ShrincsGolfCandidate.Match.Machine.SrLazyBlk
import ShrincsGolfCandidate.Match.Machine.SrBatch

/-!
# Tree search, part 4: the induction over the tree

`NextOK`: from `m1_ask` at a node, `nextP` ends at `m1_put` with the new entry in registers, or at `m2_start`. `FillOK`: from `m1_look` at a join, `fillP` ends at `m1_pair`
or at `m2_start`. An entry costs at most `cJ` own cycles; `cP` of them are spent by the parent. A failed way down costs at most `fz`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Pure part -/

/-- Entries that a subtree has, and that it can have in the lazy phase. -/
def have' : PSt → Nat
  | .tip es => es.length
  | .join es l r _ _ => es.length + have' l + have' r
def most : Tr → Nat
  | .tip r => r
  | .join _ n l r => n + most l + most r
def push (e : PEnt) : PSt → PSt
  | .tip es => .tip (es ++ [e])
  | .join es l r s q => .join (es ++ [e]) l r s q
/-- The indices of a new entry. -/
def EOk (e : PEnt) : PSt → Prop
  | .tip _ => e.li = 0 ∧ e.ri = 0
  | .join _ l r _ _ => e.li < l.es.length ∧ e.ri < r.es.length

theorem push_es (e : PEnt) (st : PSt) : (push e st).es = st.es ++ [e] := by cases st <;> rfl
theorem push_have (e : PEnt) (st : PSt) : have' (push e st) = have' st + 1 := by cases st <;> simp [push, have']; omega

theorem Even.capZ {t : Tr} {st : PSt} (h : Even t st) : st.es.length ≤ t.cap := by cases t <;> cases st <;> first | exact h.elim | exact h | exact h.1
theorem Even.mostZ : ∀ {t : Tr} {st : PSt}, Even t st → have' st ≤ most t
  | .tip _, .tip _, h => h
  | .join .., .join .., h => by
      have h1 := Even.mostZ h.2.2.2.1
      have h2 := Even.mostZ h.2.2.2.2
      have := h.1
      simp only [have', most]; omega
  | .tip _, .join .., h => h.elim
  | .join .., .tip _, h => h.elim

/-- A full list makes no entry. -/
theorem next_full {t : Tr} {k x : Nat} {st : PSt} (h : Even t st) (hf : t.cap ≤ st.es.length) : nextP c t k x st = pure (false, st) := by
  cases t <;> cases st
  · rw [nextP, if_neg (by simpa [Tr.cap, PSt.es] using hf)]
  · exact h.elim
  · exact h.elim
  · rw [nextP, if_neg (by simpa [Tr.cap, PSt.es] using hf)]

/-! ### Memory -/

/-- The memory of the subtree of `i`. -/
def SubO (T : Tab) (i a : Nat) : Prop := ∃ j, Sub i j ∧ j < 2 * T.tip0 ∧ Own T j a

theorem Same.trans {A : Nat → Prop} {s t u : MachineState} (h : Same T A s t) (h' : Same T A t u) : Same T A s u := fun a ha h1 h2 => (h' a ha h1 h2).trans (h a ha h1 h2)
theorem Same.mono {A B : Nat → Prop} {s t : MachineState} (h : Same T A s t) (hA : ∀ a, A a → B a) : Same T B s t := fun a ha h1 h2 => h a ha h1 fun h3 => h2 (hA a h3)
theorem Same.of_eq {A : Nat → Prop} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) : Same T A s t := fun _ _ _ _ => h _
theorem Same.own (hT : TabOK T) {A : Nat → Prop} {s t : MachineState} (h : Same T A s t) {j : Nat} (hj : j < 2 * T.tip0) {a : Nat} (ho : Own T j a) (hA : ¬ A a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := h a (own_scrZ hT hj ho).2 (own_scrZ hT hj ho).1 hA

theorem Keep.trans {s t u : MachineState} (h : Keep T s t) (h' : Keep T t u) : Keep T s u :=
  ⟨h.1.trans h'.1 (fun _ h => h) (fun _ h => h), fun a ha => (h'.2 a ha).trans (h.2 a ha)⟩
theorem Keep.of_eq {s t : MachineState} (h : RegsPreserved allClob s t) (h' : ∀ a, t.getMem a = s.getMem a) : Keep T s t := ⟨h, fun a _ => h' a⟩

/-- A node that is not in the subtree of `i` has no address there. -/
theorem SubO.not (hT : TabOK T) {i j a : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j) (hj' : j < 2 * T.tip0) (ho : Own T j a) (h : ¬ Sub i j) : ¬ SubO T i a := fun ⟨k, h1, h2, h3⟩ =>
  h (hT.sep k j a (hi.trans h1.geZ) h2 hj hj' h3 ho ▸ h1)

/-! ### The statements -/

structure Inv (T : Tab) (i : Nat) (s u : MachineState) : Prop where
  env : Env T u
  keep : Keep T s u
  same : Same T (SubO T i) s u

def NextPost (b : Word) (T : Tab) (t : Tr) (i : Nat) (st : PSt) (s u : MachineState) (y : Bool × PSt) (κ m : Nat) : Prop :=
  Inv T i s u ∧ Even t y.2 ∧ m + have' st = have' y.2 ∧
  if y.1 = true then κ + cP ≤ cJ * m ∧ ∃ st0 e, y.2 = push e st0 ∧ st0.es.length = st.es.length ∧ st.es.length < t.cap ∧ u.pc = ad b 63 ∧ AtS T u i st.es.length ∧ ERegs u e ∧
    EOk e st0 ∧ LazyAt T u t i st.es.length st0
  else κ ≤ cJ * m + fz t ∧ u.pc = ad b 112 ∧ y.2.es.length = st.es.length ∧ LazyAt T u t i st.es.length y.2

def NextOK (image : Image) (b : Word) (T : Tab) (c : Ctx) (t : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (st : PSt), s.pc = ad b 42 → Env T s → AtN T s i → LazyAt T s t i st.es.length st → Even t st →
    Amt image s (nextP c t k x st) (cJ * (most t - have' st) + fz t) (NextPost b T t i st s)

/-- The program is at the join `i`; s9 is the number of its entries, but not at the root. -/
def AtJ (T : Tab) (s : MachineState) (i n : Nat) : Prop := ∃ n', AtS T s i n' ∧ (i ≠ 1 → n' = n)

/-- State of the loop of `fillP`. -/
structure HalfOK (T : Tab) (β n : Nat) (tl tr : Tr) (i rd : Nat) (es : List PEnt) (h : HalfP) (s : MachineState) : Prop where
  lazy : LazyAt T s (.join β n tl tr) i rd (.join es h.l h.r h.s h.q)
  ll : h.l.es.length = (h.s + 1) / 2
  lr : h.r.es.length = h.s / 2
  el : Even tl h.l
  er : Even tr h.r

def FillPost (b : Word) (T : Tab) (β n : Nat) (tl tr : Tr) (i rd : Nat) (es : List PEnt) (h : HalfP) (s u : MachineState) (y : Bool × HalfP) (κ m : Nat) : Prop :=
  Inv T i s u ∧ HalfOK T β n tl tr i rd es y.2 u ∧ m + have' h.l + have' h.r = have' y.2.l + have' y.2.r ∧
  if y.1 = true then κ ≤ cJ * m + 2 ∧ u.pc = ad b 56 ∧ y.2.q ≠ [] ∧ AtJ T u i es.length
  else κ ≤ cJ * m + 8 + max (fz tl) (fz tr) ∧ u.pc = ad b 112 ∧ y.2.q = []

def FillOK (image : Image) (b : Word) (T : Tab) (c : Ctx) (β n : Nat) (tl tr : Tr) (i k x rd : Nat) (es : List PEnt) (fuel : Nat) (h : HalfP) : Prop :=
  ∀ s : MachineState, s.pc = ad b 48 → Env T s → AtJ T s i es.length → HalfOK T β n tl tr i rd es h s →
    Amt image s (fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) fuel h)
      (cJ * (most tl + most tr - (have' h.l + have' h.r)) + 8 + max (fz tl) (fz tr)) (FillPost b T β n tl tr i rd es h s)

/-! ### One entry goes to the parent -/

/-- The child after `m1_put`. -/
theorem lazy_push (hT : TabOK T) {u v : MachineState} {t : Tr} {i k x : Nat} {st0 : PSt} {e : PEnt} (hF : Fits T c t i k x) (hi : 2 ≤ i)
    (h : LazyAt T u t i st0.es.length st0) (he : EOk e st0) (hc : st0.es.length < t.cap) (hN : NodeL T v i (st0.es.length + 1) (st0.es ++ [e]))
    (hw : ∀ a, Tab.sa i + 8 ≤ a → a < Tab.sa i + 32 → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a))
    (hm : ∀ j, Sub i j → j ≠ i → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a)) :
    LazyAt T v t i (st0.es.length + 1) (push e st0) := by
  cases t with
  | tip r =>
    cases st0 with
    | join => exact h.elim
    | tip es =>
      refine ⟨hN, by simpa [PSt.es, Tr.cap] using hc, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact h.2.2 y hy
      · rw [List.mem_singleton.mp hy]; exact he
  | join β n tl tr =>
    cases st0 with
    | tip => exact h.elim
    | join es l r st q =>
      obtain ⟨_, h2, h3, h4, h5, h6, h7⟩ := h
      obtain ⟨_, f2, _, _, _, f6, f7⟩ := hF
      have sl : ∀ j, Sub (2 * i) j → Sub i j ∧ j ≠ i := fun j hj => ⟨Sub.upZ (e := 0) (by omega) hj, by have := hj.geZ; omega⟩
      have sr : ∀ j, Sub (2 * i + 1) j → Sub i j ∧ j ≠ i := fun j hj => ⟨Sub.upZ (e := 1) (by omega) hj, by have := hj.geZ; omega⟩
      have n6 := h6.nodeZ (by omega)
      have n7 := h7.nodeZ (by omega)
      refine ⟨fun _ => hN, (hw _ (by omega) (by omega)).trans h2, h3.frameZ h5 hw ?_ ?_, fun y hy => ?_, h5, ?_, ?_⟩
      · exact fun j hj => hm (2 * i) (sl _ (Sub.reflZ _)).1 (by omega) f6.ltZ _ (Or.inr ⟨⟨by omega, f6.ltZ⟩, Or.inl ⟨by omega, by have := n6.room; omega⟩⟩)
      · exact fun j hj => hm (2 * i + 1) (sr _ (Sub.reflZ _)).1 (by omega) f7.ltZ _ (Or.inr ⟨⟨by omega, f7.ltZ⟩, Or.inl ⟨by omega, by have := n7.room; omega⟩⟩)
      · rcases List.mem_append.mp hy with hy | hy
        · exact h4 y hy
        · rw [List.mem_singleton.mp hy]; exact he
      · exact LazyAt.frameZ hT f6 (by omega) (fun j hj => hm j (sl j hj).1 (sl j hj).2) h6
      · exact LazyAt.frameZ hT f7 (by omega) (fun j hj => hm j (sr j hj).1 (sr j hj).2) h7

theorem cap_room (hT : TabOK T) {t : Tr} {i k x : Nat} (hF : Fits T c t i k x) (hi : 2 ≤ i) : t.cap ≤ T.room i := by
  cases t with
  | tip r => rw [Tab.room, if_neg (by have := hF.1; omega)]; exact hF.2.2.1.le
  | join β n l r => rw [Tab.room, if_pos hF.2.1]; have := (hF.2.2.1 (by omega)).1; simp only [Tr.cap]; omega

/-! ### The loop -/

/-- `NodeL` does not depend on the state words 1 to 3. -/
theorem _root_.ShrincsGolfCandidate.S2769.Machine.Sr.NodeL.frameW (hT : TabOK T) {s t : MachineState} {i rd : Nat} {es : List PEnt} (hi : T.Nd i)
    (hm : ∀ a, Own T i a → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) (h : NodeL T s i rd es) : NodeL T t i rd es := by
  have hr := h.room
  have h0 := hT.tip0.2
  have hi2 := hi.2
  have g1 := hT.eb i hi
  have g2 := hT.lb i hi
  have he : ∀ j < es.length, ∀ z < 24, t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩) (by unfold Tab.sa; omega)
  have hl : ∀ j < es.length, lw t (T.eb i) j = lw s (T.eb i) j := fun j hj => by unfold lw; rw [he j hj 16 (by omega)]
  have hf : ∀ f, ∀ j < es.length, fld f t (T.eb i) j = fld f s (T.eb i) j := fun f j hj => by unfold fld; rw [hl j hj]
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩) (by omega)).trans h.cnt, hr, h.le, fun j hj => ?_, fun j hj h' => (hf _ j hj).trans (h.nx j hj h'), fun j hj => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h.ents j hj
    exact ⟨⟨(he j hj 0 (by omega)).trans h1, (he j hj 8 (by omega)).trans h2, h3⟩, by rw [hl j hj]; exact h4, h5⟩
  · rw [hf _ j hj]; exact h.us j hj
  · obtain ⟨h1, h2⟩ := h.bk x hx
    exact ⟨(hm _ (Or.inr ⟨hi, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩) (by unfold Tab.sa; omega)).trans h1, Chain.frameZ (fun j hj => he j hj 16 (by omega)) _
      (fun j hj => lt_of_lt_of_le (List.mem_range.mp (List.mem_of_mem_filter hj)) h.le) h2⟩

/-- One turn of `fillP`. -/
theorem fill_step (hb : SrAt image b) (hT : TabOK T) (hPut : PutS image b T) {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt} (hF : Fits T c (.join β n tl tr) i k x)
    (hL : NextOK image b T c tl (2 * i) (k - 1) (2 * x)) (hR : NextOK image b T c tr (2 * i + 1) (k - 1) (2 * x + 1)) (fuel : Nat) (h : HalfP)
    (hIH : ∀ h' : HalfP, h'.s = h.s + 1 → FillOK image b T c β n tl tr i k x rd es fuel h') : FillOK image b T c β n tl tr i k x rd es (fuel + 1) h := by
  intro s hpc hE ⟨n', hA, hn'⟩ H
  obtain ⟨z1, z2, ⟨e0', ps, w0, w1, w2, w3⟩, z4, z5, z6, z7⟩ := H.lazy
  obtain ⟨i1, i2, _, f4, _, fl, fr⟩ := hF
  have hll := H.ll
  have hlr := H.lr
  have ml := Even.mostZ H.el
  have mr := Even.mostZ H.er
  have il := fl.ltZ
  have ir := fr.ltZ
  have zl : LazyAt T s tl (2 * i) h.l.es.length h.l := by rwa [show min ((h.s + 1) / 2) h.l.es.length = h.l.es.length by omega] at z6
  have zr : LazyAt T s tr (2 * i + 1) h.r.es.length h.r := by rwa [show min (h.s / 2) h.r.es.length = h.r.es.length by omega] at z7
  have rl := (zl.nodeZ (by omega)).room
  have rr := (zr.nodeZ (by omega)).room
  have cl := (hT.cap (2 * i) ⟨by omega, il⟩).2.2
  have cr := (hT.cap (2 * i + 1) ⟨by omega, ir⟩).2.2
  set B := cJ * (most tl + most tr - (have' h.l + have' h.r)) with hB
  have hh : hd1 ps < 2 ^ 64 := by
    cases ps with
    | nil => decide
    | cons j ps =>
      have := z5 _ (by rw [w0]; exact List.mem_cons_self)
      simp only [hd1]
      split_ifs at this <;> dsimp only at this <;> omega
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := look_blk hb hT hpc hE (by omega) hA w2 hh
  cases ps with
  | cons j ps =>
    have hq : h.q ≠ [] := by rw [w0]; simp
    rw [fillP, if_pos (by simpa using hq)]
    refine (Amt.steps (k1 := 2) (K := 0) a1 le_rfl le_rfl (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨⟨E1, Keep.of_eq K1 M1, Same.of_eq M1⟩, ⟨LazyAt.frameZ hT (c := c) (k := k) (x := x) ⟨i1, i2, by assumption, f4, by assumption, fl, fr⟩ i1 (fun _ _ _ _ _ => M1 _) H.lazy, hll, hlr, H.el, H.er⟩, by dsimp only; omega, ?_⟩
    simp only [if_true]
    exact ⟨by omega, by rw [p1, if_neg (by simp [hd1])], hq, n', A1, hn'⟩
  | nil =>
    have hq : h.q = [] := w0
    obtain ⟨t2, a2, p2, E2, A2, K2', M2'⟩ := down_blk hb hT (by rw [p1]; rfl) E1 i1 i2 A1 ((M1 _).trans z2)
    have M2 : ∀ a, t2.getMem a = s.getMem a := fun a => (M2' a).trans (M1 a)
    have K2 : Keep T s t2 := (Keep.of_eq K1 M1).trans (Keep.of_eq K2' M2')
    rw [fillP, if_neg (by simp [hq])]
    rcases Nat.mod_two_eq_zero_or_one h.s with hs | hs
    · -- left child
      have e0 : h.s % 2 = 0 := by omega
      have e1 : (h.s + 1) % 2 = 1 := by omega
      rw [e0] at A2
      simp only [e0, if_true]
      have F2 : LazyAt T t2 tl (2 * i) h.l.es.length h.l := LazyAt.frameZ hT fl (by omega) (fun j _ _ a _ => M2 _) zl
      have G := hL t2 h.l p2 E2 A2 F2 H.el
      refine (Amt.steps (k1 := 8) (K := B + max (fz tl) (fz tr)) (a1.trans a2) (by omega) (by omega) (Amt.bind G (by dsimp only [B, cJ]; omega) ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
      rintro u ⟨ok, l'⟩ κ m hκ ⟨I, v1, v2, v3⟩
      dsimp only at v1 v2 v3 ⊢
      have nS : ∀ j, ¬ Sub (2 * i) j → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 a ho =>
        (I.same.own hT h3 ho (SubO.not hT (by omega) h2 h3 ho h1)).trans (M2 _)
      have nI := nS i (fun h => by have := h.geZ; omega) i1 (by omega)
      have nO : ∀ j, Sub (2 * i + 1) j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hj =>
        nS j (fun h => Sub.neZ i1 h hj) ((by omega : 1 ≤ 2 * i + 1).trans hj.geZ)
      have Yu : LazyAt T u tr (2 * i + 1) h.r.es.length h.r := LazyAt.frameZ hT fr (by omega) nO zr
      have Iu : Inv T i s u := ⟨I.env, K2.trans I.keep, (Same.of_eq M2).trans (I.same.mono fun a ⟨j, h1, h2⟩ => ⟨j, Sub.upZ (e := 0) (by omega) h1, h2⟩)⟩
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at v3 ⊢
        obtain ⟨v3, v4, v5, v6⟩ := v3
        refine Amt.pure ⟨Iu, ⟨⟨fun h1 => (z1 h1).frameZ ⟨by omega, by omega⟩ nI, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2, ?_, fun y hy => ?_, fun y hy => ?_, by rw [show min ((h.s + 1) / 2) l'.es.length = h.l.es.length by omega]; exact v6, by rw [show min (h.s / 2) h.r.es.length = h.r.es.length by omega]; exact Yu⟩, v5.trans H.ll, H.lr, v1, H.er⟩,
          by dsimp only; omega, ?_⟩
        · rw [hq]
          exact ⟨e0', [], rfl, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w1, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w2, trivial⟩
        · have := z4 y hy; dsimp only; rw [v5]; exact this
        · rw [hq] at hy; exact absurd hy List.not_mem_nil
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨by dsimp only [cJ] at v3 ⊢; omega, v4, hq⟩
      | true =>
        simp only [if_true] at v3 ⊢
        obtain ⟨v3, st0, e, rfl, v5, v6, v7, v8, v9, v10, v11⟩ := v3
        rw [← v5] at v8 v11 v6
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (z1 h1).cnt, fun _ => rfl⟩
        have P := hPut u i h.s n2 e st0.es h.r.es v7 I.env i1 i2
        rw [e0, e1] at P
        simp only [Nat.add_zero, if_true] at P
        obtain ⟨v, m', k', b1, b2, a3, p3, E3, A3, N3, W3, Q3, S3, K3⟩ := P v8 v9 (lt_of_lt_of_le v6 (cap_room hT fl (by omega))) (by omega) (by omega) (v11.nodeZ (by omega)) (Yu.nodeZ (by omega)) hn2
          ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2)
        have sP : ∀ j, j ≠ i → j ≠ 2 * i → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 h4 a ho =>
          S3.own hT h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (hT.sep j (2 * i) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (hT.sep j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩)))
        have Lv : LazyAt T v tl (2 * i) (st0.es.length + 1) (push e st0) := lazy_push hT fl (by omega) v11 v10 v6 N3 (fun a h1 h2 =>
            S3.own hT (j := 2 * i) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5)
              · exact h5 ⟨h1, h2⟩
              · unfold Tab.sa at h1 h2 h5; omega))
          (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i).trans h1.geZ) h3)
        have Yv : LazyAt T v tr (2 * i + 1) h.r.es.length h.r := LazyAt.frameZ hT fr (by omega) (fun j h1 h2 => sP j (by have := h1.geZ; omega) (fun h3 => by
          subst h3; have h4 := h1; exact absurd h4.geZ (by omega)) ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h2) Yu
        have Nv : i ≠ 1 → NodeL T v i rd es := fun h1 => NodeL.frameW hT ⟨by omega, by omega⟩ (fun a ho hs => (S3.own hT (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := hT.sep i (2 * i) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs h5)).trans (nI a ho)) (z1 h1)
        have lp : (push e st0).es.length = st0.es.length + 1 := by rw [push_es, List.length_append]; rfl
        have hp := push_have e st0
        have mst := Even.mostZ v1
        have Iv : Inv T i s v := ⟨E3, Iu.keep.trans K3, Iu.same.trans (S3.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact ⟨2 * i, Sub.upZ (e := 0) (by omega) (Sub.reflZ _), by omega, h5⟩
          · exact ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩))⟩
        have J := hIH ⟨push e st0, h.r, h.s + 1, newP β (push e st0).es h.r.es h.s⟩ rfl v p3 E3 ⟨n2, A3, hn2'⟩
          ⟨⟨Nv, W3, by rw [push_es, ← f4]; exact Q3, fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega, fun y hy => (mem_newP hy).2, by rw [show min ((h.s + 1 + 1) / 2) (push e st0).es.length = st0.es.length + 1 by omega]; exact Lv, by rw [show min ((h.s + 1) / 2) h.r.es.length = h.r.es.length by omega]; exact Yv⟩, by dsimp only; omega, by dsimp only; omega, v1, H.er⟩
        refine (Amt.steps a3 b1 b2 (J.mono le_rfl ?_)).mono (by dsimp only [cJ, cP, B] at v3 ⊢; omega) (fun _ _ _ _ _ h => h)
        rintro w ⟨ok, h'⟩ κ' m2 _ ⟨j1, j2, j3, j4⟩
        dsimp only at j2 j3 j4
        refine ⟨⟨j1.env, Iv.keep.trans j1.keep, Iv.same.trans j1.same⟩, j2, by dsimp only; omega, ?_⟩
        cases ok
        · simp only [Bool.false_eq_true, if_false] at j4 ⊢
          exact ⟨by dsimp only [cJ, cP] at v3 j4 ⊢; omega, j4.2⟩
        · simp only [if_true] at j4 ⊢
          exact ⟨by dsimp only [cJ, cP] at v3 j4 ⊢; omega, j4.2⟩
    · -- right child
      have e0 : h.s % 2 = 1 := by omega
      have e1 : (h.s + 1) % 2 = 0 := by omega
      rw [e0] at A2
      simp only [e0, one_ne_zero, if_false]
      have F2 : LazyAt T t2 tr (2 * i + 1) h.r.es.length h.r := LazyAt.frameZ hT fr (by omega) (fun j _ _ a _ => M2 _) zr
      have G := hR t2 h.r p2 E2 A2 F2 H.er
      refine (Amt.steps (k1 := 8) (K := B + max (fz tl) (fz tr)) (a1.trans a2) (by omega) (by omega) (Amt.bind G (by dsimp only [B, cJ]; omega) ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
      rintro u ⟨ok, l'⟩ κ m hκ ⟨I, v1, v2, v3⟩
      dsimp only at v1 v2 v3 ⊢
      have nS : ∀ j, ¬ Sub (2 * i + 1) j → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 a ho =>
        (I.same.own hT h3 ho (SubO.not hT (by omega) h2 h3 ho h1)).trans (M2 _)
      have nI := nS i (fun h => by have := h.geZ; omega) i1 (by omega)
      have nO : ∀ j, Sub (2 * i) j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hj =>
        nS j (fun h => Sub.neZ i1 hj h) ((by omega : 1 ≤ 2 * i).trans hj.geZ)
      have Yu : LazyAt T u tl (2 * i) h.l.es.length h.l := LazyAt.frameZ hT fl (by omega) nO zl
      have Iu : Inv T i s u := ⟨I.env, K2.trans I.keep, (Same.of_eq M2).trans (I.same.mono fun a ⟨j, h1, h2⟩ => ⟨j, Sub.upZ (e := 1) (by omega) h1, h2⟩)⟩
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at v3 ⊢
        obtain ⟨v3, v4, v5, v6⟩ := v3
        refine Amt.pure ⟨Iu, ⟨⟨fun h1 => (z1 h1).frameZ ⟨by omega, by omega⟩ nI, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2, ?_, fun y hy => ?_, fun y hy => ?_, by rw [show min ((h.s + 1) / 2) h.l.es.length = h.l.es.length by omega]; exact Yu, by rw [show min (h.s / 2) l'.es.length = h.r.es.length by omega]; exact v6⟩, H.ll, v5.trans H.lr, H.el, v1⟩,
          by dsimp only; omega, ?_⟩
        · rw [hq]
          exact ⟨e0', [], rfl, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w1, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w2, trivial⟩
        · have := z4 y hy; dsimp only; rw [v5]; exact this
        · rw [hq] at hy; exact absurd hy List.not_mem_nil
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨by dsimp only [cJ] at v3 ⊢; omega, v4, hq⟩
      | true =>
        simp only [if_true] at v3 ⊢
        obtain ⟨v3, st0, e, rfl, v5, v6, v7, v8, v9, v10, v11⟩ := v3
        rw [← v5] at v8 v11 v6
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (z1 h1).cnt, fun _ => rfl⟩
        have P := hPut u i h.s n2 e st0.es h.l.es v7 I.env i1 i2
        rw [e0, e1] at P
        simp only [Nat.add_zero, one_ne_zero, if_false] at P
        obtain ⟨v, m', k', b1, b2, a3, p3, E3, A3, N3, W3, Q3, S3, K3⟩ := P v8 v9 (lt_of_lt_of_le v6 (cap_room hT fr (by omega))) (by omega) (by omega) (v11.nodeZ (by omega)) (Yu.nodeZ (by omega)) hn2
          ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2)
        have sP : ∀ j, j ≠ i → j ≠ 2 * i + 1 → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 h4 a ho =>
          S3.own hT h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (hT.sep j (2 * i + 1) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (hT.sep j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩)))
        have Lv : LazyAt T v tr (2 * i + 1) (st0.es.length + 1) (push e st0) := lazy_push hT fr (by omega) v11 v10 v6 N3 (fun a h1 h2 =>
            S3.own hT (j := 2 * i + 1) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5)
              · exact h5 ⟨h1, h2⟩
              · unfold Tab.sa at h1 h2 h5; omega))
          (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h3)
        have Yv : LazyAt T v tl (2 * i) h.l.es.length h.l := LazyAt.frameZ hT fl (by omega) (fun j h1 h2 => sP j (by have := h1.geZ; omega) (fun h3 => by
          subst h3; have h4 := h1; exact Sub.neZ i1 h4 (Sub.reflZ _)) ((by omega : 1 ≤ 2 * i).trans h1.geZ) h2) Yu
        have Nv : i ≠ 1 → NodeL T v i rd es := fun h1 => NodeL.frameW hT ⟨by omega, by omega⟩ (fun a ho hs => (S3.own hT (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := hT.sep i (2 * i + 1) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs h5)).trans (nI a ho)) (z1 h1)
        have lp : (push e st0).es.length = st0.es.length + 1 := by rw [push_es, List.length_append]; rfl
        have hp := push_have e st0
        have mst := Even.mostZ v1
        have Iv : Inv T i s v := ⟨E3, Iu.keep.trans K3, Iu.same.trans (S3.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact ⟨2 * i + 1, Sub.upZ (e := 1) (by omega) (Sub.reflZ _), by omega, h5⟩
          · exact ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩))⟩
        have J := hIH ⟨h.l, push e st0, h.s + 1, newP β h.l.es (push e st0).es h.s⟩ rfl v p3 E3 ⟨n2, A3, hn2'⟩
          ⟨⟨Nv, W3, by rw [push_es, ← f4]; exact Q3, fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega, fun y hy => (mem_newP hy).2, by rw [show min ((h.s + 1 + 1) / 2) h.l.es.length = h.l.es.length by omega]; exact Yv, by rw [show min ((h.s + 1) / 2) (push e st0).es.length = st0.es.length + 1 by omega]; exact Lv⟩, by dsimp only; omega, by dsimp only; omega, H.el, v1⟩
        refine (Amt.steps a3 b1 b2 (J.mono le_rfl ?_)).mono (by dsimp only [cJ, cP, B] at v3 ⊢; omega) (fun _ _ _ _ _ h => h)
        rintro w ⟨ok, h'⟩ κ' m2 _ ⟨j1, j2, j3, j4⟩
        dsimp only at j2 j3 j4
        refine ⟨⟨j1.env, Iv.keep.trans j1.keep, Iv.same.trans j1.same⟩, j2, by dsimp only; omega, ?_⟩
        cases ok
        · simp only [Bool.false_eq_true, if_false] at j4 ⊢
          exact ⟨by dsimp only [cJ, cP] at v3 j4 ⊢; omega, j4.2⟩
        · simp only [if_true] at j4 ⊢
          exact ⟨by dsimp only [cJ, cP] at v3 j4 ⊢; omega, j4.2⟩

theorem fill_ok (hb : SrAt image b) (hT : TabOK T) (hPut : PutS image b T) {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt} (hF : Fits T c (.join β n tl tr) i k x)
    (hL : NextOK image b T c tl (2 * i) (k - 1) (2 * x)) (hR : NextOK image b T c tr (2 * i + 1) (k - 1) (2 * x + 1)) :
    ∀ (fuel : Nat) (h : HalfP), tl.cap + tr.cap ≤ fuel + h.s → FillOK image b T c β n tl tr i k x rd es fuel h
  | 0, h, hs => by
      intro s hpc hE hA H
      have hcap : tl.cap = tr.cap := hF.2.2.2.2.1
      have h1 := Even.capZ H.el
      have h2 := Even.capZ H.er
      have h3 := H.ll
      have h4 := H.lr
      have e : fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) 0 h = fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) 1 h := by
        rw [fillP, fillP]
        cases hq : h.q with
        | cons p q => simp
        | nil =>
          rw [if_neg (by simp), if_pos (by omega), next_full H.el (by omega)]
          simp [← hq]
      rw [e]
      refine fill_step hb hT hPut hF hL hR 0 h (fun h' hs' s' _ _ _ H' => ?_) s hpc hE hA H
      have h1 := Even.capZ H'.el
      have h2 := Even.capZ H'.er
      have h3 := H'.ll
      have h4 := H'.lr
      omega
  | fuel + 1, h, hs => fill_step hb hT hPut hF hL hR fuel h fun h' hs' => fill_ok hb hT hPut hF hL hR fuel h' (by omega)

/-! ### A nonce node -/

theorem env_same (hT : TabOK T) {A : Nat → Prop} {s t : MachineState} (hm : Same T A s t) (hA : ∀ a, A a → 0x110000 ≤ a ∧ a < srTabHi) (h : Env T s)
    (hr : ∀ r ∈ [Reg.x2, .x3, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r) : Env T t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.gp, (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
    (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun d hd k hk => ?_, fun i h1 h2 => ?_⟩
  · have h0 := hT.tb
    have h3 := hT.tbo (T.tb + 64 * d + 8 * k) (by omega) (by omega)
    exact (hm _ (by omega) h3.1 (fun h => by have := hA _ h; omega)).trans (h.tab d hd k hk)
  · have g1 := hT.hp
    have g2 := hT.hpo
    have g3 := hT.F
    have key : ∀ x < 64, t.getMem (BitVec.ofNat 64 (T.hp + 64 * i + x)) = s.getMem (BitVec.ofNat 64 (T.hp + 64 * i + x)) := fun x hx =>
      hm _ (by omega) (by unfold Scr; omega) (fun h => by have := hA _ h; omega)
    obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := h.inp i h1 h2
    have e8 : ∀ x, BitVec.ofNat 64 x + 8#64 = BitVec.ofNat 64 (x + 8) := fun x => ad8 x 8
    have e16 : ∀ x, BitVec.ofNat 64 x + 16#64 = BitVec.ofNat 64 (x + 16) := fun x => ad8 x 16
    rw [e8] at a1 b1; rw [e16] at a2 b2
    refine ⟨⟨(key 0 (by omega)).trans a0, ?_, ?_⟩, (key 32 (by omega)).trans b0, ?_, ?_⟩
    · rw [e8]; exact (key 8 (by omega)).trans a1
    · rw [e16]; exact (key 16 (by omega)).trans a2
    · rw [e8]; exact (key 40 (by omega)).trans b1
    · rw [e16]; exact (key 48 (by omega)).trans b2

theorem next_tip (hb : SrAt image b) (hT : TabOK T) {r i k x : Nat} (hF : Fits T c (.tip r) i k x) : NextOK image b T c (.tip r) i k x := by
  intro s st hpc hE hA hZ hV
  cases st with
  | join => exact hZ.elim
  | tip es =>
  obtain ⟨f1, f2, rfl, f4, f5⟩ := hF
  have g0 := hT.tip0
  have hN := hZ.1
  have hl : es.length ≤ T.R := hV
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := ask_blk hb hT hpc hE f2 hA hN.cnt
  rw [if_pos f1] at p1
  obtain ⟨t2, a2, p2, E2, A2, K2, M2⟩ := tip_blk hb hT p1 E1 A1 hl
  have I2 : Inv T i s t2 := ⟨E2, (Keep.of_eq K1 M1).trans (Keep.of_eq K2 M2), Same.of_eq fun a => (M2 a).trans (M1 a)⟩
  have Z2 : LazyAt T t2 (.tip T.R) i es.length (.tip es) := LazyAt.frameZ hT (c := c) (k := k) (x := x) ⟨f1, f2, rfl, f4, f5⟩ (by omega) (fun _ _ _ _ _ => (M2 _).trans (M1 _)) hZ
  rw [nextP]
  by_cases hlt : es.length < T.R
  · rw [if_pos hlt]
    rw [if_neg (by omega)] at p2
    simp only [tipP, bind_assoc, pure_bind, f4]
    have hs0 := hb.search.body
    obtain ⟨t3, a3, p3, r3, K3, M3⟩ := call_step_safe (callAt (i := 39) hs0 23 374 _ _ rfl rfl (by decide) (by decide)) t2 (by rw [p2])
    have k3 : ∀ r, r ≠ .x1 → t3.getReg r = t2.getReg r := fun r hr => K3 r (by simpa using hr)
    have E3 : Env T t3 := Env.keepZ E2 (K3.mono (by decide)) M3
    have H := htip_spec hb hT t3 p3 E3 f1 f2 ((Nat.log2_lt (by omega)).mpr (by omega)) ⟨(k3 _ (by decide)).trans A2.1.1, (k3 _ (by decide)).trans A2.1.2⟩ ((k3 _ (by decide)).trans A2.2.2) (f5 _ hlt)
    refine (Amt.steps (k1 := 6) (K := 56) ((a1.trans a2).trans a3) (by omega) (by omega) (Amt.bind H le_rfl ?_)).mono (by simp only [most, have', cJ]; omega) (fun _ _ _ _ _ h => h)
    rintro u a κ m hκ ⟨rfl, h1, h2, h3, h4, h5, h6⟩
    have kr : ∀ r, r ∉ hCl → r ≠ .x1 → u.getReg r = t2.getReg r := fun r hr h1 => (h5 r hr).trans (k3 r h1)
    have hF' := hT.F
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    have S : Same T (fun _ => False) t2 u := fun a ha hs _ => by
      rw [h6 _ (fun r hr => by
        rw [tn (by omega)]; unfold Scr at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> dsimp only <;> omega), M3]
    have Eu : Env T u := env_same hT S (fun _ h => h.elim) E2 (fun r hr => kr r ((by decide : ∀ r ∈ [Reg.x2, .x3, .x18, .x19, .x20, .x21, .x22, .x23], r ∉ hCl) r hr)
      ((by decide : ∀ r ∈ [Reg.x2, .x3, .x18, .x19, .x20, .x21, .x22, .x23], r ≠ .x1) r hr))
    have Ku : Keep T t2 u := ⟨K3.trans h5 (by decide) (by decide), fun a ha => by
      rw [h6 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        have q1 := ha (0x1000, 0x1060) (by simp)
        have q2 := ha (T.F + 112, T.F + 144) (by simp)
        rcases hr with rfl | rfl <;> dsimp only at q1 q2 ⊢ <;> omega), M3]⟩
    refine Amt.pure ⟨⟨Eu, I2.keep.trans Ku, I2.same.trans (S.mono fun _ h => h.elim)⟩, by simpa [Even] using hlt, by simp [have']; omega, ?_⟩
    simp only [if_true]
    refine ⟨by dsimp only [cP, cJ]; omega, .tip es, ⟨merkleNodeOf a, 0, 0⟩, rfl, rfl, hlt, ?_, ?_, ?_, ⟨rfl, rfl⟩, ?_⟩
    · rw [h1, r3]; exact adad b 62 1
    · exact ⟨⟨(kr _ (by decide) (by decide)).trans A2.1.1, (kr _ (by decide) (by decide)).trans A2.1.2⟩, (kr _ (by decide) (by decide)).trans A2.2.1, (kr _ (by decide) (by decide)).trans A2.2.2⟩
    · exact ⟨h2, h3, merkle_hiBit_zero (inMerkle_merkleNodeOf a), h4, Nat.two_pow_pos 16, Nat.two_pow_pos 16⟩
    · exact LazyAt.frameZ hT (c := c) (k := k) (x := x) ⟨f1, f2, rfl, f4, f5⟩ (by omega) (fun j _ h2 a ho => S.own hT h2 ho id) Z2
  · rw [if_neg hlt]
    rw [if_pos (by omega)] at p2
    refine (Amt.steps (k1 := 5) (K := 0) (a1.trans a2) (by omega) (by omega) (Amt.pure ?_)).mono (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    refine ⟨I2, hV, by simp, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by simp only [fz]; omega, p2, trivial, Z2⟩

/-! ### A join, and the induction -/

theorem next_join (hb : SrAt image b) (hT : TabOK T) (hPut : PutS image b T) (hPair : PairS image b T c) {β n : Nat} {tl tr : Tr} {i k x : Nat} (hF : Fits T c (.join β n tl tr) i k x) (hi : 2 ≤ i)
    (hL : NextOK image b T c tl (2 * i) (k - 1) (2 * x)) (hR : NextOK image b T c tr (2 * i + 1) (k - 1) (2 * x + 1)) : NextOK image b T c (.join β n tl tr) i k x := by
  intro s st hpc hE hA hZ hV
  cases st with
  | tip => exact hZ.elim
  | join es l r hs q =>
  have hF' := hF
  obtain ⟨_, f2, f3, _, _, fl, fr⟩ := hF
  obtain ⟨f3, f3'⟩ := f3 (by omega)
  obtain ⟨v1, v2, v3, v4, v5⟩ := hV
  have hN := hZ.1 (by omega)
  have ml := Even.mostZ v4
  have mr := Even.mostZ v5
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := ask_blk hb hT hpc hE (by omega) hA hN.cnt
  rw [if_neg (by omega)] at p1
  obtain ⟨t2, a2, p2, E2, A2, K2, M2⟩ := cap_blk hb hT p1 E1 ⟨hi, by omega⟩ f2 A1 hN.room
  have I2 : Inv T i s t2 := ⟨E2, (Keep.of_eq K1 M1).trans (Keep.of_eq K2 M2), Same.of_eq fun a => (M2 a).trans (M1 a)⟩
  have Z2 : LazyAt T t2 (.join β n tl tr) i es.length (.join es l r hs q) := LazyAt.frameZ hT hF' (by omega) (fun _ _ _ _ _ => (M2 _).trans (M1 _)) hZ
  rw [nextP]
  by_cases hlt : es.length < n
  · rw [if_pos hlt]
    rw [if_neg (by omega)] at p2
    have G := fill_ok hb hT hPut hF' hL hR (rd := es.length) (es := es) (tl.cap + tr.cap) ⟨l, r, hs, q⟩ (by omega) t2 p2 E2 ⟨_, A2, fun _ => rfl⟩ ⟨Z2, v2, v3, v4, v5⟩
    dsimp only at G
    refine (Amt.steps (k1 := 6) (K := cJ * (most (.join β n tl tr) - have' (.join es l r hs q)) + 8 + max (fz tl) (fz tr)) (a1.trans a2) (by omega) (by omega)
      (Amt.bind G (by simp only [most, have', cJ]; omega) ?_)).mono (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    rintro u ⟨ok, h⟩ κ m hκ ⟨I, H, u1, u2⟩
    dsimp only at H u1 u2 ⊢
    have Iu : Inv T i s u := ⟨I.env, I2.keep.trans I.keep, I2.same.trans I.same⟩
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, if_false] at u2 ⊢
      refine Amt.pure ⟨Iu, ⟨v1, H.ll, H.lr, H.el, H.er⟩, by simp only [have']; omega, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      exact ⟨by simp only [fz, cJ] at u2 ⊢; omega, u2.2.1, rfl, H.lazy⟩
    | true =>
      simp only [if_true] at u2
      obtain ⟨u2, u3, u4, n', u5, u6⟩ := u2
      obtain rfl := u6 (by omega)
      obtain ⟨hl, hr, hs', hq⟩ := h
      cases hq with
      | nil => exact absurd rfl u4
      | cons p q' =>
      dsimp only at H u1 ⊢
      obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := H.lazy
      have n6 := z6.nodeZ (by omega)
      have n7 := z7.nodeZ (by omega)
      have zp := z5 p List.mem_cons_self
      have P := hPair u i hs' es.length k x p q' hl hr u3 I.env ⟨hi, by omega⟩ f2 u5 f3' z2 z3 n6.ents n7.ents n6.room n7.room zp.1 zp.2
      have ml' := Even.mostZ H.el
      have mr' := Even.mostZ H.er
      dsimp only at ml' mr'
      refine Amt.bind P (by simp only [most, have', cJ] at u2 ⊢; omega) ?_
      rintro w e κ' m' hκ' ⟨rfl, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩
      have oth : ∀ j, j ≠ i → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → w.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 a ho =>
        w8.own hT h3 ho fun h4 => h1 (hT.sep j i a h2 h3 (by omega) (by omega) ho (Or.inl ⟨by omega, by omega⟩))
      refine Amt.pure ⟨⟨w2, Iu.keep.trans w9, Iu.same.trans (w8.mono fun a h => ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩)⟩,
        ⟨by simpa using hlt, H.ll, H.lr, H.el, H.er⟩, by simp only [have', List.length_append, List.length_singleton]; omega, ?_⟩
      simp only [if_true]
      refine ⟨by simp only [cJ, cP] at u2 ⊢; omega, .join es hl hr hs' q', e, rfl, rfl, hlt, w1, w3, w4, ⟨by rw [w5]; exact zp.1, by rw [w6]; exact zp.2⟩, ?_⟩
      refine ⟨fun h1 => NodeL.frameW hT ⟨hi, by omega⟩ (fun a ho h2 => w8.own hT (by omega) ho fun h3 => h2 ⟨by omega, h3.2⟩) (z1 h1), ?_, w7, z4,
        fun y hy => z5 y (List.mem_cons_of_mem _ hy), ?_, ?_⟩
      · exact (w8.own hT (j := i) (by omega) (Or.inl ⟨by omega, by omega⟩) (by omega)).trans z2
      · exact LazyAt.frameZ hT fl (by omega) (fun j h1 h2 => oth j (by have := h1.geZ; omega) (by have := h1.geZ; omega) h2) z6
      · exact LazyAt.frameZ hT fr (by omega) (fun j h1 h2 => oth j (by have := h1.geZ; omega) (by have := h1.geZ; omega) h2) z7
  · rw [if_neg hlt]
    rw [if_pos (by omega)] at p2
    refine (Amt.steps (k1 := 6) (K := 0) (a1.trans a2) (by omega) (by omega) (Amt.pure ?_)).mono (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    refine ⟨I2, ⟨v1, v2, v3, v4, v5⟩, by simp, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by simp only [fz]; omega, p2, trivial, Z2⟩

/-- **The lazy phase below the root.** -/
theorem next_spec (hb : SrAt image b) (hT : TabOK T) (hPut : PutS image b T) (hPair : PairS image b T c) : ∀ (t : Tr) (i k x : Nat), Fits T c t i k x → 2 ≤ i → NextOK image b T c t i k x
  | .tip _, _, _, _, hF, _ => next_tip hb hT hF
  | .join _ _ tl tr, i, k, x, hF, hi => next_join hb hT hPut hPair hF hi (next_spec hb hT hPut hPair tl _ _ _ hF.2.2.2.2.2.1 (by omega))
      (next_spec hb hT hPut hPair tr _ _ _ hF.2.2.2.2.2.2 (by omega))

end ShrincsGolfCandidate.S2769.Machine.Sr.Z
