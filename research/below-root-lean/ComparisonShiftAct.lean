import ComparisonShiftCore

/-!
# Stream Action & Tree Simulation for `searchM` / `fullU` (`ComparisonShiftAct.lean`)

Lightweight module (imports ONLY `ComparisonShiftCore`, RSS ~3.25 GiB under `-M3750`).
Proves `searchM_act`, `fullU_act`, `treeShiftOk_of_check`, and `qRel_preserves_isNodeTag7`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Match (newp disc)
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2769
  (Tr VT Ctx St Half Judge agree merkleNodeOf fillM nextM forL pairs lone dl addM batchM
   searchM tryM searchU lastM newPair restU fullU)
open ShrincsGolfCandidate.S2795 (SKIP_K)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

attribute [local irreducible] treeShape leafList srchCap encode packHT packFts

section

def runS' {α : Type} (f : Nat → Answer) : OracleComp HashSpec α → Nat → α × List Query
  | .pure a, _ => (a, [])
  | .queryBind q k, i =>
    let r := runS' f (k (f i)) (i + 1)
    (r.1, q :: r.2)

@[simp] theorem runS'_pure {α : Type} (f : Nat → Answer) (a : α) (i : Nat) :
    runS' f (pure a) i = (a, []) := rfl

@[simp] theorem runS'_hQuery (f : Nat → Answer) (q : Query) (i : Nat) :
    runS' f (hQuery q) i = (f i, [q]) := rfl

theorem runS'_bind {α β : Type} (f : Nat → Answer) (p : OracleComp HashSpec α)
    (g : α → OracleComp HashSpec β) : ∀ i,
    runS' f (p >>= g) i =
      ((runS' f (g (runS' f p i).1) (i + (runS' f p i).2.length)).1,
       (runS' f p i).2 ++ (runS' f (g (runS' f p i).1) (i + (runS' f p i).2.length)).2) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i; simp
  | query_bind q k ih =>
    intro i
    rw [bind_assoc]
    change ((runS' f (k (f i) >>= g) (i + 1)).1, q :: (runS' f (k (f i) >>= g) (i + 1)).2) = _
    rw [ih (f i) (i + 1)]
    change (_, q :: ((runS' f (k (f i)) (i + 1)).2 ++ _)) =
      ((runS' f (g (runS' f (k (f i)) (i + 1)).1) (i + ((runS' f (k (f i)) (i + 1)).2.length + 1))).1,
       q :: (runS' f (k (f i)) (i + 1)).2 ++
         (runS' f (g (runS' f (k (f i)) (i + 1)).1) (i + ((runS' f (k (f i)) (i + 1)).2.length + 1))).2)
    rw [show i + ((runS' f (k (f i)) (i + 1)).2.length + 1) =
        i + 1 + (runS' f (k (f i)) (i + 1)).2.length by omega]
    simp only [List.cons_append]

theorem runS'_congr {α : Type} (p : OracleComp HashSpec α) {f g : Nat → Answer} :
    ∀ {i : Nat}, (∀ j, i ≤ j → j < i + (runS' f p i).2.length → f j = g j) →
      runS' f p i = runS' g p i := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i _; rfl
  | query_bind q k ih =>
    intro i h
    have h0 : f i = g i := h i le_rfl (by change i < i + ((runS' f (k (f i)) (i + 1)).2.length + 1); omega)
    have htail : runS' f (k (f i)) (i + 1) = runS' g (k (f i)) (i + 1) :=
      ih (f i) fun j hj1 hj2 => h j (by omega) (by change j < i + ((runS' f (k (f i)) (i + 1)).2.length + 1); omega)
    change ((runS' f (k (f i)) (i + 1)).1, q :: (runS' f (k (f i)) (i + 1)).2) =
      ((runS' g (k (g i)) (i + 1)).1, q :: (runS' g (k (g i)) (i + 1)).2)
    rw [← h0, htail]

/-! ### 2. Stream Action `mapStream` and `ActLike` Combinators -/

def mapStream (act : Query → Answer → Answer) (qs : List Query) (f : Nat → Answer) (i : Nat) :
    Nat → Answer :=
  fun j => if h : i ≤ j ∧ j - i < qs.length then act (qs[j - i]'h.2) (f j) else f j

def ActLike {α β : Type} (act : Query → Answer → Answer)
    (R : Query → Query → Prop) (V : α → β → Prop)
    (p : OracleComp HashSpec α) (p' : OracleComp HashSpec β) : Prop :=
  ∀ (f : Nat → Answer) (i : Nat),
    let r := runS' f p i
    let r' := runS' (mapStream act r.2 f i) p' i
    V r.1 r'.1 ∧ List.Forall₂ R r.2 r'.2

theorem ActLike.pure {α β : Type} {act : Query → Answer → Answer}
    {R : Query → Query → Prop} {V : α → β → Prop} {a : α} {b : β} (h : V a b) :
    ActLike act R V (Pure.pure a) (Pure.pure b) :=
  fun _ _ => ⟨h, .nil⟩

theorem ActLike.query {act : Query → Answer → Answer}
    {R : Query → Query → Prop} {V : Answer → Answer → Prop} {q q' : Query}
    (hq : R q q') (hv : ∀ a, V a (act q a)) :
    ActLike act R V (hQuery q) (hQuery q') := by
  intro f i
  simp only [runS'_hQuery, mapStream, le_refl, Nat.sub_self, List.length_singleton, Nat.zero_lt_one,
    and_self, ↓reduceDIte, List.getElem_cons_zero]
  exact ⟨hv (f i), .cons hq .nil⟩

theorem ActLike.bind {α β γ δ : Type} {act : Query → Answer → Answer}
    {R : Query → Query → Prop} {V : α → β → Prop} {W : γ → δ → Prop}
    {p : OracleComp HashSpec α} {p' : OracleComp HashSpec β}
    {k : α → OracleComp HashSpec γ} {k' : β → OracleComp HashSpec δ}
    (hp : ActLike act R V p p') (hk : ∀ a b, V a b → ActLike act R W (k a) (k' b)) :
    ActLike act R W (p >>= k) (p' >>= k') := by
  intro f i
  dsimp only
  rw [runS'_bind, runS'_bind]
  set r1 := runS' f p i
  set r2 := runS' f (k r1.1) (i + r1.2.length)
  -- `mapStream act (r1.2 ++ r2.2) f i` agrees with `mapStream act r1.2 f i` on `[i, i + r1.2.length)`
  obtain ⟨hv1, hq1⟩ := hp f i
  have hlen1 : (runS' (mapStream act r1.2 f i) p' i).2.length = r1.2.length := hq1.length_eq.symm
  have hp'_eq : runS' (mapStream act (r1.2 ++ r2.2) f i) p' i = runS' (mapStream act r1.2 f i) p' i := by
    refine (runS'_congr p' (fun j hj1 hj2 => ?_)).symm
    have hj_lt : j - i < r1.2.length := by omega
    simp only [mapStream, hj1, List.length_append, show j - i < r1.2.length + r2.2.length by omega,
      hj_lt, and_self, ↓reduceDIte, List.getElem_append_left hj_lt]
  rw [hp'_eq, hlen1]
  obtain ⟨hv2, hq2⟩ := hk r1.1 (runS' (mapStream act r1.2 f i) p' i).1 hv1 f (i + r1.2.length)
  have hlen2 : (runS' (mapStream act r2.2 f (i + r1.2.length)) (k' (runS' (mapStream act r1.2 f i) p' i).1)
      (i + r1.2.length)).2.length = r2.2.length := hq2.length_eq.symm
  have hk'_eq : runS' (mapStream act (r1.2 ++ r2.2) f i) (k' (runS' (mapStream act r1.2 f i) p' i).1) (i + r1.2.length) =
      runS' (mapStream act r2.2 f (i + r1.2.length)) (k' (runS' (mapStream act r1.2 f i) p' i).1) (i + r1.2.length) := by
    refine (runS'_congr _ (fun j hj1 hj2 => ?_)).symm
    have hj_ge : i ≤ j := by omega
    have hj_lt2 : j - (i + r1.2.length) < r2.2.length := by omega
    have hj_lt : j - i < (r1.2 ++ r2.2).length := by rw [List.length_append]; omega
    simp only [mapStream, hj_ge, hj1, hj_lt, hj_lt2, and_self, ↓reduceDIte]
    have hge : r1.2.length ≤ j - i := by omega
    rw [List.getElem_append_right hge]
    congr 2; omega
  rw [hk'_eq]
  exact ⟨hv2, forall2_append hq1 hq2⟩

/-! ### 4. Core Tree Simulation for Two-Child Node Shift -/

/-- Node-level shift selector: applies `SL` at `(k0 - 1, 2 * i0)`, `SR` at `(k0 - 1, 2 * i0 + 1)`,
and identity everywhere else. -/
def nodeFn (k0 i0 : Nat) (SL SR : NodeShift) (k i : Nat) : Node → Node :=
  if k = k0 - 1 ∧ i = 2 * i0 then SL.ψ
  else if k = k0 - 1 ∧ i = 2 * i0 + 1 then SR.ψ
  else id

theorem nodeFn_inj (k0 i0 : Nat) (SL SR : NodeShift) (k i : Nat) :
    Function.Injective (nodeFn k0 i0 SL SR k i) := by
  unfold nodeFn; split_ifs
  · exact SL.ψ.injective
  · exact SR.ψ.injective
  · exact Function.injective_id

def ansFn (k0 i0 : Nat) (SL SR : NodeShift) (k i : Nat) : Answer → Answer :=
  if k = k0 - 1 ∧ i = 2 * i0 then SL.φ
  else if k = k0 - 1 ∧ i = 2 * i0 + 1 then SR.φ
  else id

theorem nodeFn_comm (k0 i0 : Nat) (SL SR : NodeShift) (k i : Nat) (a : Answer) :
    merkleNodeOf (ansFn k0 i0 SL SR k i a) = nodeFn k0 i0 SL SR k i (merkleNodeOf a) := by
  unfold ansFn nodeFn; split_ifs
  · exact SL.comm a
  · exact SR.comm a
  · rfl

theorem nodeFn_child_left {k0 i0 k i : Nat} (hk0 : 2 ≤ k0) (hk : 1 ≤ k) (SL SR : NodeShift) :
    nodeFn k0 i0 SL SR (k - 1) (2 * i) = if k = k0 ∧ i = i0 then (SL.ψ : Node → Node) else id := by
  funext x; unfold nodeFn
  by_cases h : k = k0 ∧ i = i0
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [if_neg h, if_neg (by omega), if_neg (by omega)]

theorem nodeFn_child_right {k0 i0 k i : Nat} (hk0 : 2 ≤ k0) (hk : 1 ≤ k) (SL SR : NodeShift) :
    nodeFn k0 i0 SL SR (k - 1) (2 * i + 1) = if k = k0 ∧ i = i0 then (SR.ψ : Node → Node) else id := by
  funext x; unfold nodeFn
  by_cases h : k = k0 ∧ i = i0
  · rcases h with ⟨rfl, rfl⟩; rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
  · rw [if_neg h, if_neg (by omega), if_neg (by omega)]

/-- Pair input map at node `(k, i)`: `(SL.ψ, SR.ψ)` at `(k0, i0)`, `(id, id)` elsewhere. -/
def pairFn (k0 i0 : Nat) (SL SR : NodeShift) (k i : Nat) (p : Node × Node) : Node × Node :=
  if k = k0 ∧ i = i0 then (SL.ψ p.1, SR.ψ p.2) else p

theorem pairFn_inj (k0 i0 : Nat) (SL SR : NodeShift) (k i : Nat) :
    Function.Injective (pairFn k0 i0 SL SR k i) := by
  intro p1 p2 heq
  unfold pairFn at heq; split_ifs at heq
  · exact Prod.ext (SL.ψ.injective (congrArg Prod.fst heq)) (SR.ψ.injective (congrArg Prod.snd heq))
  · exact heq

/-- Query relation induced by shifting `(k0 - 1, 2*i0)` by `SL` and `(k0 - 1, 2*i0 + 1)` by `SR`. -/
def QRel (c : Ctx) (k0 i0 : Nat) (SL SR : NodeShift) (q q' : Query) : Prop :=
  (q' = q ∧ ∀ a b, q ≠ c.ask k0 i0 0 a b) ∨
  (∃ a b, q = c.ask k0 i0 0 a b ∧ q' = c.ask k0 i0 0 (SL.ψ a) (SR.ψ b))

/-- State invariant `StRel` at node `(t, k, i)`. -/
def StRel (k0 i0 : Nat) (SL SR : NodeShift) : Tr → Nat → Nat → St → St → Prop
  | .tip _, k, i, .tip s1, .tip s2 =>
      s2 = s1.map (nodeFn k0 i0 SL SR k i)
  | .join _ _ tl tr, k, i, .join s1 l1 r1 xs1 ys1 q1, .join s2 l2 r2 xs2 ys2 q2 =>
      s2 = s1.map (fun e => (pairFn k0 i0 SL SR k i e.1, nodeFn k0 i0 SL SR k i e.2)) ∧
      StRel k0 i0 SL SR tl (k - 1) (2 * i) l1 l2 ∧
      StRel k0 i0 SL SR tr (k - 1) (2 * i + 1) r1 r2 ∧
      List.Forall₂ (fun x y => y.val = nodeFn k0 i0 SL SR (k - 1) (2 * i) x.val) xs1 xs2 ∧
      List.Forall₂ (fun x y => y.val = nodeFn k0 i0 SL SR (k - 1) (2 * i + 1) x.val) ys1 ys2 ∧
      List.Forall₂ (fun p q =>
        q.1.val = nodeFn k0 i0 SL SR (k - 1) (2 * i) p.1.val ∧
        q.2.val = nodeFn k0 i0 SL SR (k - 1) (2 * i + 1) p.2.val) q1 q2
  | _, _, _, _, _ => False

theorem stRel_init (k0 i0 : Nat) (SL SR : NodeShift) (t : Tr) (k i : Nat) :
    StRel k0 i0 SL SR t k i (St.init t) (St.init t) := by
  induction t generalizing k i with
  | tip _ => rfl
  | join _ _ tl tr ihl ihr =>
    exact ⟨rfl, ihl _ _, ihr _ _, .nil, .nil, .nil⟩

theorem stRel_clean {k0 i0 : Nat} {SL SR : NodeShift} {t : Tr} {k i : Nat} {s1 s2 : St}
    (h : StRel k0 i0 SL SR t k i s1 s2) : s2.clean = s1.clean := by
  induction t generalizing k i s1 s2 with
  | tip _ =>
    cases s1 <;> cases s2 <;> try exact False.elim h
    rename_i seen1 seen2
    change seen2 = seen1.map (nodeFn k0 i0 SL SR k i) at h; subst h
    simp only [St.clean]
    exact decide_eq_decide.mpr (list_nodup_map_inj _ (nodeFn_inj k0 i0 SL SR k i) _)
  | join _ _ tl tr ihl ihr =>
    cases s1 <;> cases s2 <;> try exact False.elim h
    rcases h with ⟨hs, hl, hr, _, _, _⟩
    simp only [St.clean, ihl hl, ihr hr, hs, List.map_map]
    congr 2
    have hcomp : (Prod.snd ∘ fun e : (Node × Node) × Node =>
        (pairFn k0 i0 SL SR k i e.1, nodeFn k0 i0 SL SR k i e.2)) =
        (nodeFn k0 i0 SL SR k i ∘ Prod.snd) := rfl
    rw [hcomp, ← List.map_map]
    exact decide_eq_decide.mpr (list_nodup_map_inj _ (nodeFn_inj k0 i0 SL SR k i) _)

/-- Tree-level condition on `(t, k, i)` for `ActLike` to hold with `(act, SL, SR)` at `(k0, i0)`. -/
def TreeShiftOk (c : Ctx) (act : Query → Answer → Answer) (k0 i0 : Nat) (SL SR : NodeShift) :
    Tr → Nat → Nat → Prop
  | .tip r, k, i =>
      1 ≤ k ∧ ¬ (k = k0 ∧ i = i0) ∧
      ∀ n < r, ∀ a b,
        act (c.ask k i n a b) = ansFn k0 i0 SL SR k i ∧
        ∀ x y, c.ask k i n a b ≠ c.ask k0 i0 0 x y
  | .join b _ tl tr, k, i =>
      2 ≤ k ∧
      ((k = k0 ∧ i = i0) → ∀ x y, agree b (SL.ψ x) (SR.ψ y) = agree b x y) ∧
      (∀ a b,
        act (c.ask k i 0 a b) = ansFn k0 i0 SL SR k i ∧
        (¬ (k = k0 ∧ i = i0) → ∀ x y, c.ask k i 0 a b ≠ c.ask k0 i0 0 x y)) ∧
      TreeShiftOk c act k0 i0 SL SR tl (k - 1) (2 * i) ∧
      TreeShiftOk c act k0 i0 SL SR tr (k - 1) (2 * i + 1)

private theorem agree_nodeFn {c : Ctx} {act : Query → Answer → Answer} {k0 i0 : Nat} {SL SR : NodeShift}
    {b n : Nat} {tl tr : Tr} {k i : Nat} (hk0 : 2 ≤ k0)
    (hok : TreeShiftOk c act k0 i0 SL SR (.join b n tl tr) k i) (x y : Node) :
    agree b (nodeFn k0 i0 SL SR (k - 1) (2 * i) x) (nodeFn k0 i0 SL SR (k - 1) (2 * i + 1) y) =
      agree b x y := by
  have hk1 : 1 ≤ k := by have := hok.1; omega
  rw [nodeFn_child_left hk0 hk1, nodeFn_child_right hk0 hk1]
  by_cases h : k = k0 ∧ i = i0
  · rw [if_pos h, if_pos h]; exact hok.2.1 h x y
  · rw [if_neg h, if_neg h]; rfl

private theorem fillM_act {act : Query → Answer → Answer} {R : Query → Query → Prop}
    {b : Nat} {fL fR : Node → Node}
    (hagree : ∀ x y, agree b (fL x) (fR y) = agree b x y)
    {SLR SRR : St → St → Prop}
    {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (hnl : ∀ l1 l2, SLR l1 l2 → ActLike act R
      (fun a b => Option.Rel (fun x y => y.val = fL x.val) a.1 b.1 ∧ SLR a.2 b.2) (nl l1) (nl l2))
    (hnr : ∀ r1 r2, SRR r1 r2 → ActLike act R
      (fun a b => Option.Rel (fun x y => y.val = fR x.val) a.1 b.1 ∧ SRR a.2 b.2) (nr r1) (nr r2))
    (fuel : Nat) :
    ∀ h1 h2 : Half,
      (SLR h1.l h2.l ∧ SRR h1.r h2.r ∧
       List.Forall₂ (fun x y => y.val = fL x.val) h1.xs h2.xs ∧
       List.Forall₂ (fun x y => y.val = fR x.val) h1.ys h2.ys ∧
       List.Forall₂ (fun p q => q.1.val = fL p.1.val ∧ q.2.val = fR p.2.val) h1.q h2.q) →
      ActLike act R (fun a b =>
        a.1 = b.1 ∧ SLR a.2.l b.2.l ∧ SRR a.2.r b.2.r ∧
        List.Forall₂ (fun x y => y.val = fL x.val) a.2.xs b.2.xs ∧
        List.Forall₂ (fun x y => y.val = fR x.val) a.2.ys b.2.ys ∧
        List.Forall₂ (fun p q => q.1.val = fL p.1.val ∧ q.2.val = fR p.2.val) a.2.q b.2.q)
        (fillM b nl nr fuel h1) (fillM b nl nr fuel h2) := by
  induction fuel with
  | zero =>
    rintro ⟨l1, r1, xs1, ys1, q1⟩ ⟨l2, r2, xs2, ys2, q2⟩ ⟨hl, hr, hxs, hys, hq⟩
    simp only [fillM]
    have hemp : q1.isEmpty = q2.isEmpty := by cases hq <;> rfl
    exact ActLike.pure ⟨congrArg (! ·) hemp, hl, hr, hxs, hys, hq⟩
  | succ fuel ih =>
    rintro ⟨l1, r1, xs1, ys1, q1⟩ ⟨l2, r2, xs2, ys2, q2⟩ ⟨hl, hr, hxs, hys, hq⟩
    simp only [fillM]
    have hemp : q1.isEmpty = q2.isEmpty := by cases hq <;> rfl
    rw [hemp]
    by_cases hne : (!q2.isEmpty) = true
    · rw [if_pos hne, if_pos hne]
      exact ActLike.pure ⟨rfl, hl, hr, hxs, hys, hq⟩
    · rw [if_neg hne, if_neg hne]
      by_cases hlen : xs1.length = ys1.length
      · have hlen2 : xs2.length = ys2.length := by rwa [← hxs.length_eq, ← hys.length_eq]
        rw [if_pos hlen, if_pos hlen2]
        refine ActLike.bind (hnl l1 l2 hl) fun ⟨o1, l1'⟩ ⟨o2, l2'⟩ ⟨ho, hl'⟩ => ?_
        cases ho with
        | none => exact ActLike.pure ⟨rfl, hl', hr, hxs, hys, hq⟩
        | some hx =>
          exact ih _ _ ⟨hl', hr, forall2_append hxs (.cons hx .nil), hys,
            forall2_filter_map hys (fun y1 y2 hy => by rw [hx, hy, hagree]) (fun y1 y2 hy => ⟨hx, hy⟩)⟩
      · have hlen2 : ¬ xs2.length = ys2.length := by rwa [← hxs.length_eq, ← hys.length_eq]
        rw [if_neg hlen, if_neg hlen2]
        refine ActLike.bind (hnr r1 r2 hr) fun ⟨o1, r1'⟩ ⟨o2, r2'⟩ ⟨ho, hr'⟩ => ?_
        cases ho with
        | none => exact ActLike.pure ⟨rfl, hl, hr', hxs, hys, hq⟩
        | some hy =>
          exact ih _ _ ⟨hl, hr', hxs, forall2_append hys (.cons hy .nil),
            forall2_filter_map hxs (fun x1 x2 hx => by rw [hx, hy, hagree]) (fun x1 x2 hx => ⟨hx, hy⟩)⟩

private theorem nextM_act {c : Ctx} {act : Query → Answer → Answer} {k0 i0 : Nat} (hk0 : 2 ≤ k0)
    {SL SR : NodeShift} (t : Tr) :
    ∀ k i, TreeShiftOk c act k0 i0 SL SR t k i →
    ∀ s1 s2, StRel k0 i0 SL SR t k i s1 s2 →
      ActLike act (QRel c k0 i0 SL SR)
        (fun a b => Option.Rel (fun x y => y.val = nodeFn k0 i0 SL SR k i x.val) a.1 b.1 ∧
          StRel k0 i0 SL SR t k i a.2 b.2)
        (nextM c t k i s1) (nextM c t k i s2) := by
  induction t with
  | tip r =>
    intro k i hok s1 s2 hst
    cases s1 <;> cases s2 <;> try exact False.elim hst
    rename_i seen1 seen2
    change seen2 = seen1.map (nodeFn k0 i0 SL SR k i) at hst; subst hst
    simp only [nextM, List.length_map]
    split_ifs with hlt
    · have hq_ok := hok.2.2 seen1.length hlt (c.lv k i).1 (c.lv k i).2
      refine ActLike.bind (ActLike.query (V := fun a1 a2 =>
        merkleNodeOf a2 = nodeFn k0 i0 SL SR k i (merkleNodeOf a1))
        (Or.inl ⟨rfl, hq_ok.2⟩) (fun a => by rw [hq_ok.1, nodeFn_comm])) fun a1 a2 hv => ?_
      apply ActLike.pure
      dsimp only
      rw [hv, list_contains_map_inj _ (nodeFn_inj k0 i0 SL SR k i)]
      refine ⟨?_, by simp [StRel, List.map_append]⟩
      split_ifs
      · exact .none
      · exact .some rfl
    · exact ActLike.pure ⟨.none, rfl⟩
  | join b n tl tr ihl ihr =>
    intro k i hok s1 s2 hst
    cases s1 <;> cases s2 <;> try exact False.elim hst
    rename_i seen1 l1 r1 xs1 ys1 q1 seen2 l2 r2 xs2 ys2 q2
    rcases hst with ⟨hseen, hl, hr, hxs, hys, hq⟩
    subst hseen
    simp only [nextM, List.length_map]
    split_ifs with hlt
    · have hfill := fillM_act (agree_nodeFn hk0 hok)
        (ihl (k - 1) (2 * i) hok.2.2.2.1) (ihr (k - 1) (2 * i + 1) hok.2.2.2.2)
        (tl.cap + tr.cap) ⟨l1, r1, xs1, ys1, q1⟩ ⟨l2, r2, xs2, ys2, q2⟩
        ⟨hl, hr, hxs, hys, hq⟩
      refine ActLike.bind hfill fun ⟨ok1, ⟨l1', r1', xs1', ys1', q1'⟩⟩ ⟨ok2, ⟨l2', r2', xs2', ys2', q2'⟩⟩
        ⟨hok_f, hl', hr', hxs', hys', hq'⟩ => ?_
      dsimp only at hok_f hl' hr' hxs' hys' hq' ⊢
      rw [← hok_f]
      cases hq' with
      | nil =>
        cases ok1 <;> exact ActLike.pure ⟨.none, rfl, hl', hr', hxs', hys', .nil⟩
      | @cons p1 p2 q1'' q2'' hp hqtl =>
        cases ok1 with
        | false => exact ActLike.pure ⟨.none, rfl, hl', hr', hxs', hys', .cons hp hqtl⟩
        | true =>
          have hpair_eq : (p2.1.val, p2.2.val) = pairFn k0 i0 SL SR k i (p1.1.val, p1.2.val) := by
            have hk1 : 1 ≤ k := by have := hok.1; omega
            rw [nodeFn_child_left hk0 hk1, nodeFn_child_right hk0 hk1] at hp
            unfold pairFn
            by_cases hki : k = k0 ∧ i = i0
            · simp only [if_pos hki] at hp ⊢; exact Prod.ext hp.1 hp.2
            · simp only [if_neg hki, id_eq] at hp ⊢; exact Prod.ext hp.1 hp.2
          have hqrel : QRel c k0 i0 SL SR (c.ask k i 0 p1.1.val p1.2.val) (c.ask k i 0 p2.1.val p2.2.val) := by
            by_cases hki : k = k0 ∧ i = i0
            · rcases hki with ⟨rfl, rfl⟩
              rw [pairFn, if_pos ⟨rfl, rfl⟩] at hpair_eq
              have h1 : p2.1.val = SL.ψ p1.1.val := congrArg Prod.fst hpair_eq
              have h2 : p2.2.val = SR.ψ p1.2.val := congrArg Prod.snd hpair_eq
              exact Or.inr ⟨p1.1.val, p1.2.val, rfl, by rw [h1, h2]⟩
            · rw [pairFn, if_neg hki] at hpair_eq
              have h1 : p2.1.val = p1.1.val := congrArg Prod.fst hpair_eq
              have h2 : p2.2.val = p1.2.val := congrArg Prod.snd hpair_eq
              exact Or.inl ⟨by rw [h1, h2], (hok.2.2.1 p1.1.val p1.2.val).2 hki⟩
          refine ActLike.bind (ActLike.query (V := fun a1 a2 =>
            merkleNodeOf a2 = nodeFn k0 i0 SL SR k i (merkleNodeOf a1))
            hqrel (fun a => by rw [(hok.2.2.1 _ _).1, nodeFn_comm]))
            fun a1 a2 hv => ?_
          apply ActLike.pure
          dsimp only
          have hsnd : (seen1.map fun e => (pairFn k0 i0 SL SR k i e.1, nodeFn k0 i0 SL SR k i e.2)).map Prod.snd =
              (seen1.map Prod.snd).map (nodeFn k0 i0 SL SR k i) := by
            simp [List.map_map, Function.comp_def]
          rw [hsnd, hv, list_contains_map_inj _ (nodeFn_inj k0 i0 SL SR k i)]
          refine ⟨?_, ?_, hl', hr', hxs', hys', hqtl⟩
          · split_ifs
            · exact .none
            · exact .some rfl
          · simp only [List.map_append, List.map_singleton, hpair_eq]
    · exact ActLike.pure ⟨.none, rfl, hl, hr, hxs, hys, hq⟩

private theorem forL_act {α β : Type} {act : Query → Answer → Answer} {R : Query → Query → Prop}
    {V : α → β → Prop} {f : Nat → OracleComp HashSpec α} {g : Nat → OracleComp HashSpec β}
    (hfg : ∀ n, ActLike act R V (f n) (g n)) :
    ∀ ns : List Nat, ActLike act R (List.Forall₂ V) (forL f ns) (forL g ns)
  | [] => ActLike.pure .nil
  | n :: ns =>
    ActLike.bind (hfg n) fun _ _ hab =>
      ActLike.bind (forL_act hfg ns) fun _ _ has =>
        ActLike.pure (.cons hab has)

private theorem addM_act {c : Ctx} {act : Query → Answer → Answer} {k0 i0 : Nat} {SL SR : NodeShift}
    {k i : Nat}
    (hask : ∀ a b, act (c.ask k i 0 a b) = ansFn k0 i0 SL SR k i ∧
      (¬ (k = k0 ∧ i = i0) → ∀ x y, c.ask k i 0 a b ≠ c.ask k0 i0 0 x y)) :
    ∀ (ps : List (Node × Node)) (m : List ((Node × Node) × Node)),
      ActLike act (QRel c k0 i0 SL SR)
        (fun m1 m2 =>
          (∀ p ∈ ps, (m1.lookup p).isSome = true) ∧
          (∀ p, (m.lookup p).isSome = true → (m1.lookup p).isSome = true) ∧
          m2 = m1.map (fun e => (pairFn k0 i0 SL SR k i e.1, nodeFn k0 i0 SL SR k i e.2)))
        (addM c k i ps m)
        (addM c k i (ps.map (pairFn k0 i0 SL SR k i))
          (m.map (fun e => (pairFn k0 i0 SL SR k i e.1, nodeFn k0 i0 SL SR k i e.2)))) := by
  intro ps
  induction ps with
  | nil => intro m; exact ActLike.pure ⟨(fun _ hp => nomatch hp), (fun _ h => h), rfl⟩
  | cons p ps ih =>
    intro m
    simp only [List.map_cons, addM]
    rw [list_lookup_map_bi (pairFn k0 i0 SL SR k i) (nodeFn k0 i0 SL SR k i) (pairFn_inj k0 i0 SL SR k i)]
    simp only [Option.isSome_map]
    split_ifs with hlk
    · intro f idx
      obtain ⟨⟨hps, hpres, hmap⟩, hqs⟩ := ih m f idx
      refine ⟨⟨fun q hq => ?_, hpres, hmap⟩, hqs⟩
      rcases List.mem_cons.mp hq with rfl | htl
      · exact hpres _ hlk
      · exact hps q htl
    · have hqrel : QRel c k0 i0 SL SR (c.ask k i 0 p.1 p.2)
          (c.ask k i 0 (pairFn k0 i0 SL SR k i p).1 (pairFn k0 i0 SL SR k i p).2) := by
        unfold pairFn
        by_cases hki : k = k0 ∧ i = i0
        · rcases hki with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩]; exact Or.inr ⟨p.1, p.2, rfl, rfl⟩
        · rw [if_neg hki]; exact Or.inl ⟨rfl, (hask p.1 p.2).2 hki⟩
      refine ActLike.bind (ActLike.query (V := fun a1 a2 =>
        merkleNodeOf a2 = nodeFn k0 i0 SL SR k i (merkleNodeOf a1))
        hqrel (fun a => by rw [(hask p.1 p.2).1, nodeFn_comm]))
        fun a1 a2 hv => ?_
      intro f idx
      have hstep := ih (m ++ [(p, merkleNodeOf a1)]) f idx
      rw [List.map_append, List.map_singleton] at hstep
      dsimp only at hstep
      rw [← hv] at hstep
      obtain ⟨⟨hps, hpres, hmap⟩, hqs⟩ := hstep
      have hlk_app : ∀ (ms : List ((Node × Node) × Node)) q,
          (ms.lookup q).isSome = true → ((ms ++ [(p, merkleNodeOf a1)]).lookup q).isSome = true := by
        intro ms
        induction ms with
        | nil => intro _ hq; simp [List.lookup] at hq
        | cons e es ih_m =>
          intro q hq
          simp only [List.cons_append, List.lookup] at hq ⊢
          cases hqe : (q == e.1) <;> simp only [hqe] at hq ⊢
          · exact ih_m q hq
          · exact hq
      have hlk_p : ∀ (ms : List ((Node × Node) × Node)),
          ((ms ++ [(p, merkleNodeOf a1)]).lookup p).isSome = true := by
        intro ms
        induction ms with
        | nil => simp
        | cons e es ih_m =>
          simp only [List.cons_append, List.lookup]
          cases (p == e.1)
          · exact ih_m
          · rfl
      refine ⟨⟨fun q hq => ?_, fun q hq => hpres q (hlk_app m q hq), hmap⟩, hqs⟩
      rcases List.mem_cons.mp hq with rfl | htl
      · exact hpres _ (hlk_p m)
      · exact hps q htl

private theorem batchM_act {c : Ctx} {act : Query → Answer → Answer} {k0 i0 : Nat} (hk0 : 2 ≤ k0)
    {SL SR : NodeShift} (t : Tr) :
    ∀ k i, TreeShiftOk c act k0 i0 SL SR t k i →
    ∀ s1 s2, StRel k0 i0 SL SR t k i s1 s2 →
      ActLike act (QRel c k0 i0 SL SR)
        (fun a b => b.1 = a.1.map (nodeFn k0 i0 SL SR k i) ∧
          List.Forall₂ (fun x y => y.val = nodeFn k0 i0 SL SR k i x.val) a.2 b.2)
        (batchM c t k i s1) (batchM c t k i s2) := by
  induction t with
  | tip r =>
    intro k i hok s1 s2 hst
    cases s1 <;> cases s2 <;> try exact False.elim hst
    rename_i seen1 seen2
    change seen2 = seen1.map (nodeFn k0 i0 SL SR k i) at hst; subst hst
    simp only [batchM, List.length_map]
    have hfor : ∀ ns : List Nat, (∀ n ∈ ns, n < r) →
        ActLike act (QRel c k0 i0 SL SR)
          (fun vs1 vs2 => vs1.length = ns.length ∧ vs2 = vs1.map (nodeFn k0 i0 SL SR k i))
          (forL (fun n => do let a ← hQuery (c.ask k i n (c.lv k i).1 (c.lv k i).2); pure (merkleNodeOf a)) ns)
          (forL (fun n => do let a ← hQuery (c.ask k i n (c.lv k i).1 (c.lv k i).2); pure (merkleNodeOf a)) ns) := by
      intro ns hns
      induction ns with
      | nil => exact ActLike.pure ⟨rfl, rfl⟩
      | cons n ns ih =>
        have hq_ok := hok.2.2 n (hns n List.mem_cons_self) (c.lv k i).1 (c.lv k i).2
        refine ActLike.bind (V := fun v1 v2 => v2 = nodeFn k0 i0 SL SR k i v1)
          (ActLike.bind (ActLike.query (V := fun a1 a2 =>
            merkleNodeOf a2 = nodeFn k0 i0 SL SR k i (merkleNodeOf a1))
            (Or.inl ⟨rfl, hq_ok.2⟩) (fun a => by rw [hq_ok.1, nodeFn_comm])) fun _ _ hv =>
            ActLike.pure hv)
          fun v1 v2 hv => ActLike.bind (ih fun m hm => hns m (List.mem_cons_of_mem _ hm)) fun vs1 vs2 ⟨hlen, hvs⟩ =>
            ActLike.pure ⟨by simp [hlen], by rw [hv, hvs]; rfl⟩
    refine ActLike.bind (hfor _ fun n hn => List.mem_range.mp (List.mem_of_mem_drop hn)) fun new1 new2 ⟨hlen_new, hnew⟩ => ?_
    apply ActLike.pure
    have hvs : seen1.map (nodeFn k0 i0 SL SR k i) ++ new2 = (seen1 ++ new1).map (nodeFn k0 i0 SL SR k i) := by
      rw [hnew, List.map_append]
    have hr_le : r ≤ (seen1 ++ new1).length := by
      rw [List.length_append, hlen_new, List.length_drop, List.length_range]; omega
    refine ⟨hvs, ?_⟩
    rw [hvs]
    unfold lone
    have hraw : List.Forall₂ (fun x y => y.val = nodeFn k0 i0 SL SR k i x.val)
        ((List.range r).map fun n => VT.low ((seen1 ++ new1).getD n 0) n)
        ((List.range r).map fun n => VT.low (((seen1 ++ new1).map (nodeFn k0 i0 SL SR k i)).getD n 0) n) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr fun n hn => ?_
      have hn_lt : n < (seen1 ++ new1).length := lt_of_lt_of_le (List.mem_range.mp hn) hr_le
      simp only [VT.val, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hn_lt, Option.map_some, Option.getD_some]
    have hfilt := forall2_filter_map (f := id) (g := id)
      (p := fun v : VT => (seen1 ++ new1).count v.val == 1)
      (q := fun v : VT => ((seen1 ++ new1).map (nodeFn k0 i0 SL SR k i)).count v.val == 1)
      (Q := fun x y : VT => y.val = nodeFn k0 i0 SL SR k i x.val) hraw
      (fun x y hxy => by rw [hxy, list_count_map_inj _ (nodeFn_inj k0 i0 SL SR k i)])
      (fun _ _ hxy => hxy)
    simpa only [List.map_id] using hfilt
  | join b n tl tr ihl ihr =>
    intro k i hok s1 s2 hst
    cases s1 <;> cases s2 <;> try exact False.elim hst
    rename_i seen1 l1 r1 _ _ _ seen2 l2 r2 _ _ _
    rcases hst with ⟨hseen, hl, hr, _, _, _⟩
    simp only [batchM, hseen]
    refine ActLike.bind (ihl (k - 1) (2 * i) hok.2.2.2.1 l1 l2 hl) fun L1 L2 ⟨hL1, hL2⟩ => ?_
    refine ActLike.bind (ihr (k - 1) (2 * i + 1) hok.2.2.2.2 r1 r2 hr) fun R1 R2 ⟨hR1, hR2⟩ => ?_
    have hF : dl b n L2.1 R2.1 = (dl b n L1.1 R1.1).map (pairFn k0 i0 SL SR k i) := by
      rw [hL1, hR1, dl_map b n _ _ (agree_nodeFn hk0 hok)]
      refine List.map_congr_left fun p _ => ?_
      have hk1 : 1 ≤ k := by have := hok.1; omega
      rw [nodeFn_child_left hk0 hk1, nodeFn_child_right hk0 hk1]
      unfold pairFn; split_ifs <;> rfl
    have hC : List.Forall₂ (fun p q =>
        q.1.val = nodeFn k0 i0 SL SR (k - 1) (2 * i) p.1.val ∧
        q.2.val = nodeFn k0 i0 SL SR (k - 1) (2 * i + 1) p.2.val)
        ((pairs b L1.2 R1.2).take n) ((pairs b L2.2 R2.2).take n) :=
      forall2_take (forall2_pairs (agree_nodeFn hk0 hok) hL2 hR2) n
    have hpair_C : ∀ p1 p2 : VT × VT,
        (p2.1.val = nodeFn k0 i0 SL SR (k - 1) (2 * i) p1.1.val ∧
         p2.2.val = nodeFn k0 i0 SL SR (k - 1) (2 * i + 1) p1.2.val) →
        (p2.1.val, p2.2.val) = pairFn k0 i0 SL SR k i (p1.1.val, p1.2.val) := by
      intro p1 p2 hp
      have hk1 : 1 ≤ k := by have := hok.1; omega
      rw [nodeFn_child_left hk0 hk1, nodeFn_child_right hk0 hk1] at hp
      unfold pairFn; split_ifs at hp ⊢
      · exact Prod.ext hp.1 hp.2
      · exact Prod.ext hp.1 hp.2
    have hC_map : ((pairs b L2.2 R2.2).take n).map (fun p => (p.1.val, p.2.val)) =
        (((pairs b L1.2 R1.2).take n).map (fun p => (p.1.val, p.2.val))).map (pairFn k0 i0 SL SR k i) := by
      rw [List.map_map]
      have haux : ∀ (xs ys : List (VT × VT)),
          List.Forall₂ (fun p q =>
            q.1.val = nodeFn k0 i0 SL SR (k - 1) (2 * i) p.1.val ∧
            q.2.val = nodeFn k0 i0 SL SR (k - 1) (2 * i + 1) p.2.val) xs ys →
          ys.map (fun p => (p.1.val, p.2.val)) = xs.map (pairFn k0 i0 SL SR k i ∘ fun p => (p.1.val, p.2.val)) := by
        intro xs ys hxy
        induction hxy with
        | nil => rfl
        | cons hp _ ih => simp only [List.map_cons, Function.comp_def, ih, hpair_C _ _ hp]
      exact haux _ _ hC
    rw [hF, hC_map, ← List.map_append]
    refine ActLike.bind (addM_act hok.2.2.1 _ seen1) fun m1 m2 ⟨hm_mem, _, hm_map⟩ => ?_
    apply ActLike.pure
    have hg : ∀ p, p ∈ dl b n L1.1 R1.1 ++ ((pairs b L1.2 R1.2).take n).map (fun p => (p.1.val, p.2.val)) →
        (m2.lookup (pairFn k0 i0 SL SR k i p)).getD 0 = nodeFn k0 i0 SL SR k i ((m1.lookup p).getD 0) := by
      intro p hp
      rw [hm_map, list_lookup_map_bi (pairFn k0 i0 SL SR k i) (nodeFn k0 i0 SL SR k i) (pairFn_inj k0 i0 SL SR k i)]
      have his := hm_mem p hp
      cases hlk : m1.lookup p with
      | none => simp [hlk] at his
      | some v => rfl
    refine ⟨?_, ?_⟩
    · rw [List.map_map, List.map_map]
      refine List.map_congr_left fun p hp => hg p (List.mem_append_left _ hp)
    · unfold lone
      have hm_snd : m2.map Prod.snd = (m1.map Prod.snd).map (nodeFn k0 i0 SL SR k i) := by
        rw [hm_map, List.map_map, List.map_map]; rfl
      rw [hm_snd]
      have hC_up : List.Forall₂ (fun x y => y.val = nodeFn k0 i0 SL SR k i x.val)
          (((pairs b L1.2 R1.2).take n).map fun p => VT.up ((m1.lookup (p.1.val, p.2.val)).getD 0) p.1 p.2)
          (((pairs b L2.2 R2.2).take n).map fun p => VT.up ((m2.lookup (p.1.val, p.2.val)).getD 0) p.1 p.2) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        have hmem_C : ∀ p ∈ (pairs b L1.2 R1.2).take n,
            (p.1.val, p.2.val) ∈ dl b n L1.1 R1.1 ++ ((pairs b L1.2 R1.2).take n).map (fun p => (p.1.val, p.2.val)) :=
          fun p hp => List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        clear hF hC_map hm_snd hm_mem hm_map hL1 hR1 hL2 hR2
        have hgo : ∀ (xs ys : List (VT × VT)),
            List.Forall₂ (fun p q =>
              q.1.val = nodeFn k0 i0 SL SR (k - 1) (2 * i) p.1.val ∧
              q.2.val = nodeFn k0 i0 SL SR (k - 1) (2 * i + 1) p.2.val) xs ys →
            (∀ p ∈ xs, (m2.lookup (pairFn k0 i0 SL SR k i (p.1.val, p.2.val))).getD 0 =
              nodeFn k0 i0 SL SR k i ((m1.lookup (p.1.val, p.2.val)).getD 0)) →
            List.Forall₂ (fun p q =>
              (VT.up ((m2.lookup (q.1.val, q.2.val)).getD 0) q.1 q.2).val =
              nodeFn k0 i0 SL SR k i (VT.up ((m1.lookup (p.1.val, p.2.val)).getD 0) p.1 p.2).val) xs ys := by
          intro xs ys hxy hxs
          induction hxy with
          | nil => exact .nil
          | @cons a b _ _ hp htl ih =>
            refine .cons ?_ (ih fun p hpm => hxs p (List.mem_cons_of_mem _ hpm))
            change (m2.lookup (b.1.val, b.2.val)).getD 0 = nodeFn k0 i0 SL SR k i ((m1.lookup (a.1.val, a.2.val)).getD 0)
            rw [hpair_C _ _ hp]
            exact hxs _ List.mem_cons_self
        exact hgo _ _ hC fun p hp => hg _ (hmem_C p hp)
      have hfilt := forall2_filter_map (f := id) (g := id)
        (p := fun v : VT => (m1.map Prod.snd).count v.val == 1)
        (q := fun v : VT => (m2.map Prod.snd).count v.val == 1)
        (Q := fun x y : VT => y.val = nodeFn k0 i0 SL SR k i x.val) hC_up
        (fun x y hxy => by rw [hm_snd, hxy, list_count_map_inj _ (nodeFn_inj k0 i0 SL SR k i)])
        (fun _ _ hxy => hxy)
      simpa only [List.map_id, hm_snd] using hfilt

/-! ### 5. Top-Level `searchM_act` and `fullU_act` -/

theorem searchM_act {c : Ctx} {act : Query → Answer → Answer} {k0 i0 : Nat} (hk0 : 2 ≤ k0)
    {SL SR : NodeShift} {b n : Nat} {tl tr : Tr} {k : Nat}
    (hok : TreeShiftOk c act k0 i0 SL SR (.join b n tl tr) k 0) :
    ActLike act (QRel c k0 i0 SL SR)
      (Option.Rel fun p q =>
        q.1.val = nodeFn k0 i0 SL SR (k - 1) 0 p.1.val ∧
        q.2.val = nodeFn k0 i0 SL SR (k - 1) 1 p.2.val)
      (searchM c (.join b n tl tr) k) (searchM c (.join b n tl tr) k) := by
  simp only [searchM]
  have hfill := fillM_act (agree_nodeFn hk0 hok)
    (nextM_act hk0 tl (k - 1) 0 hok.2.2.2.1)
    (nextM_act hk0 tr (k - 1) 1 hok.2.2.2.2)
    (tl.cap + tr.cap) ⟨St.init tl, St.init tr, [], [], []⟩ ⟨St.init tl, St.init tr, [], [], []⟩
    ⟨stRel_init .., stRel_init .., .nil, .nil, .nil⟩
  refine ActLike.bind hfill fun ⟨_, ⟨l1, r1, xs1, ys1, q1⟩⟩ ⟨_, ⟨l2, r2, xs2, ys2, q2⟩⟩ ⟨_, hl, hr, _, _, hq⟩ => ?_
  dsimp only at hl hr hq ⊢
  cases hq with
  | cons hp _ => exact ActLike.pure (.some hp)
  | nil =>
    refine ActLike.bind (batchM_act hk0 tl (k - 1) 0 hok.2.2.2.1 l1 l2 hl) fun L1 L2 ⟨_, hL2⟩ => ?_
    refine ActLike.bind (batchM_act hk0 tr (k - 1) 1 hok.2.2.2.2 r1 r2 hr) fun R1 R2 ⟨_, hR2⟩ => ?_
    apply ActLike.pure
    have hps := forall2_pairs (agree_nodeFn hk0 hok) hL2 hR2
    generalize pairs b L1.2 R1.2 = ps1 at hps ⊢
    generalize pairs b L2.2 R2.2 = ps2 at hps ⊢
    cases hps with
    | nil => exact .none
    | cons hp _ => exact .some hp

private theorem lastM_act {c : Ctx} {act : Query → Answer → Answer} {k0 i0 : Nat} (hk0 : 2 ≤ k0)
    {SL SR : NodeShift} {A : Judge} {k : Nat} (hk1 : 1 ≤ k)
    (hask : ∀ a b, act (c.ask k 0 0 a b) = id ∧
      (¬ (k = k0 ∧ 0 = i0) → ∀ x y, c.ask k 0 0 a b ≠ c.ask k0 i0 0 x y)) :
    ∀ (ps1 ps2 : List (VT × VT)),
      List.Forall₂ (fun p q =>
        q.1.val = nodeFn k0 i0 SL SR (k - 1) 0 p.1.val ∧
        q.2.val = nodeFn k0 i0 SL SR (k - 1) 1 p.2.val) ps1 ps2 →
      ∀ j : Nat,
        ActLike act (QRel c k0 i0 SL SR)
          (Option.Rel fun p q =>
            q.1.val = nodeFn k0 i0 SL SR (k - 1) 0 p.1.val ∧
            q.2.val = nodeFn k0 i0 SL SR (k - 1) 1 p.2.val)
          (lastM c A k j ps1) (lastM c A k j ps2)
  | [], [], .nil, _ => ActLike.pure .none
  | p1 :: ps1, p2 :: ps2, .cons hp htl, j => by
    simp only [lastM]
    have hqrel : QRel c k0 i0 SL SR (c.ask k 0 0 p1.1.val p1.2.val) (c.ask k 0 0 p2.1.val p2.2.val) := by
      have hL := nodeFn_child_left hk0 hk1 (i0 := i0) (i := 0) SL SR
      have hR := nodeFn_child_right hk0 hk1 (i0 := i0) (i := 0) SL SR
      simp only [Nat.mul_zero, Nat.zero_add] at hL hR
      rw [hL, hR] at hp
      by_cases hki : k = k0 ∧ 0 = i0
      · rcases hki with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte] at hp
        exact Or.inr ⟨p1.1.val, p1.2.val, rfl, by rw [hp.1, hp.2]⟩
      · simp only [if_neg hki, id_eq] at hp
        exact Or.inl ⟨by rw [hp.1, hp.2], (hask p1.1.val p1.2.val).2 hki⟩
    refine ActLike.bind (ActLike.query (V := Eq) hqrel (fun a => by rw [(hask _ _).1]; rfl)) fun a1 a2 ha => ?_
    rw [← ha]
    split_ifs
    · exact ActLike.pure (.some hp)
    · exact ActLike.pure .none
    · exact lastM_act hk0 hk1 hask ps1 ps2 htl (A.left j a1)

theorem fullU_act {c : Ctx} {act : Query → Answer → Answer} {k0 i0 : Nat} (hk0 : 2 ≤ k0)
    {SL SR : NodeShift} {A : Judge} {b n : Nat} {tl tr : Tr} {k : Nat}
    (hok : TreeShiftOk c act k0 i0 SL SR (.join b n tl tr) k 0)
    (hact_top : ∀ a b, act (c.ask k 0 0 a b) = id) :
    ActLike act (QRel c k0 i0 SL SR)
      (Option.Rel fun p q =>
        q.1.val = nodeFn k0 i0 SL SR (k - 1) 0 p.1.val ∧
        q.2.val = nodeFn k0 i0 SL SR (k - 1) 1 p.2.val)
      (fullU c A (.join b n tl tr) k) (fullU c A (.join b n tl tr) k) := by
  have hk1 : 1 ≤ k := by have := hok.1; omega
  have hask_top : ∀ a b, act (c.ask k 0 0 a b) = id ∧
      (¬ (k = k0 ∧ 0 = i0) → ∀ x y, c.ask k 0 0 a b ≠ c.ask k0 i0 0 x y) :=
    fun a b => ⟨hact_top a b, (hok.2.2.1 a b).2⟩
  have hrest : ∀ (j : Nat) (h1 h2 : Half),
      (StRel k0 i0 SL SR tl (k - 1) 0 h1.l h2.l ∧
       StRel k0 i0 SL SR tr (k - 1) 1 h1.r h2.r ∧
       List.Forall₂ (fun x y => y.val = nodeFn k0 i0 SL SR (k - 1) 0 x.val) h1.xs h2.xs ∧
       List.Forall₂ (fun x y => y.val = nodeFn k0 i0 SL SR (k - 1) 1 x.val) h1.ys h2.ys) →
      ActLike act (QRel c k0 i0 SL SR)
        (Option.Rel fun p q =>
          q.1.val = nodeFn k0 i0 SL SR (k - 1) 0 p.1.val ∧
          q.2.val = nodeFn k0 i0 SL SR (k - 1) 1 p.2.val)
        (restU c A b n tl tr k j h1) (restU c A b n tl tr k j h2) := by
    intro j h1 h2 ⟨hl, hr, hxs, hys⟩
    simp only [restU, stRel_clean hl, stRel_clean hr]
    split_ifs with hcl
    · refine ActLike.bind (batchM_act hk0 tl (k - 1) 0 hok.2.2.2.1 h1.l h2.l hl) fun L1 L2 ⟨_, hL2⟩ => ?_
      refine ActLike.bind (batchM_act hk0 tr (k - 1) 1 hok.2.2.2.2 h1.r h2.r hr) fun R1 R2 ⟨_, hR2⟩ => ?_
      have hps_all := forall2_pairs (agree_nodeFn hk0 hok) hL2 hR2
      have hps_h := forall2_pairs (agree_nodeFn hk0 hok) hxs hys
      have hlen_h : (pairs b h2.xs h2.ys).length = (pairs b h1.xs h1.ys).length := hps_h.length_eq.symm
      rw [hlen_h]
      have hmap_aux : ∀ (f : Node → Node) (xs ys : List VT),
          List.Forall₂ (fun x y => y.val = f x.val) xs ys → ys.map VT.val = (xs.map VT.val).map f := by
        intro f xs ys hxy
        induction hxy with
        | nil => rfl
        | cons hx _ ih => simp [hx, ih]
      have hxs_map := hmap_aux _ _ _ hxs
      have hys_map := hmap_aux _ _ _ hys
      have hnew_eq : ∀ p1 p2 : VT × VT,
          (p2.1.val = nodeFn k0 i0 SL SR (k - 1) 0 p1.1.val ∧
           p2.2.val = nodeFn k0 i0 SL SR (k - 1) 1 p1.2.val) →
          newPair h1 p1 = newPair h2 p2 := by
        intro p1 p2 ⟨hp1, hp2⟩
        simp only [newPair, hxs_map, hys_map, hp1, hp2,
          List.mem_map_of_injective (nodeFn_inj k0 i0 SL SR (k - 1) 0),
          List.mem_map_of_injective (nodeFn_inj k0 i0 SL SR (k - 1) 1)]
      have hfilt := forall2_filter_map (f := id) (g := id)
        (p := newPair h1) (q := newPair h2)
        (Q := fun p q => q.1.val = nodeFn k0 i0 SL SR (k - 1) 0 p.1.val ∧ q.2.val = nodeFn k0 i0 SL SR (k - 1) 1 p.2.val)
        hps_all hnew_eq (fun _ _ h => h)
      have hfilt' : List.Forall₂ (fun p q =>
          q.1.val = nodeFn k0 i0 SL SR (k - 1) 0 p.1.val ∧
          q.2.val = nodeFn k0 i0 SL SR (k - 1) 1 p.2.val)
          ((pairs b L1.2 R1.2).filter (newPair h1)) ((pairs b L2.2 R2.2).filter (newPair h2)) := by
        simpa only [List.map_id] using hfilt
      exact lastM_act hk0 hk1 hask_top _ _ (forall2_take hfilt' _) j
    · exact ActLike.pure .none
  have htry : ∀ (m j : Nat) (h1 h2 : Half),
      (StRel k0 i0 SL SR tl (k - 1) 0 h1.l h2.l ∧
       StRel k0 i0 SL SR tr (k - 1) 1 h1.r h2.r ∧
       List.Forall₂ (fun x y => y.val = nodeFn k0 i0 SL SR (k - 1) 0 x.val) h1.xs h2.xs ∧
       List.Forall₂ (fun x y => y.val = nodeFn k0 i0 SL SR (k - 1) 1 x.val) h1.ys h2.ys ∧
       List.Forall₂ (fun p q =>
         q.1.val = nodeFn k0 i0 SL SR (k - 1) 0 p.1.val ∧
         q.2.val = nodeFn k0 i0 SL SR (k - 1) 1 p.2.val) h1.q h2.q) →
      ActLike act (QRel c k0 i0 SL SR)
        (Option.Rel fun p q =>
          q.1.val = nodeFn k0 i0 SL SR (k - 1) 0 p.1.val ∧
          q.2.val = nodeFn k0 i0 SL SR (k - 1) 1 p.2.val)
        (tryM c A (restU c A b n tl tr k) b tl tr k m j h1)
        (tryM c A (restU c A b n tl tr k) b tl tr k m j h2) := by
    intro m
    induction m with
    | zero => intro _ _ _ _; exact ActLike.pure .none
    | succ m ih =>
      intro j h1 h2 ⟨hl, hr, hxs, hys, hq⟩
      simp only [S2769.tryM, Nat.mul_zero, Nat.zero_add]
      have hfill := fillM_act (agree_nodeFn hk0 hok)
        (nextM_act hk0 tl (k - 1) 0 hok.2.2.2.1)
        (nextM_act hk0 tr (k - 1) 1 hok.2.2.2.2)
        (tl.cap + tr.cap) h1 h2 ⟨hl, hr, hxs, hys, hq⟩
      refine ActLike.bind hfill fun ⟨_, ⟨l1', r1', xs1', ys1', q1'⟩⟩ ⟨_, ⟨l2', r2', xs2', ys2', q2'⟩⟩
        ⟨_, hl', hr', hxs', hys', hq'⟩ => ?_
      dsimp only at hl' hr' hxs' hys' hq' ⊢
      cases hq' with
      | nil => exact hrest j ⟨l1', r1', xs1', ys1', []⟩ ⟨l2', r2', xs2', ys2', []⟩ ⟨hl', hr', hxs', hys'⟩
      | @cons p1 p2 q1'' q2'' hp hqtl =>
        have hqrel : QRel c k0 i0 SL SR (c.ask k 0 0 p1.1.val p1.2.val) (c.ask k 0 0 p2.1.val p2.2.val) := by
          have hL := nodeFn_child_left hk0 hk1 (i0 := i0) (i := 0) SL SR
          have hR := nodeFn_child_right hk0 hk1 (i0 := i0) (i := 0) SL SR
          simp only [Nat.mul_zero, Nat.zero_add] at hL hR
          rw [hL, hR] at hp
          by_cases hki : k = k0 ∧ 0 = i0
          · rcases hki with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte] at hp
            exact Or.inr ⟨p1.1.val, p1.2.val, rfl, by rw [hp.1, hp.2]⟩
          · simp only [if_neg hki, id_eq] at hp
            exact Or.inl ⟨by rw [hp.1, hp.2], (hask_top p1.1.val p1.2.val).2 hki⟩
        refine ActLike.bind (ActLike.query (V := Eq) hqrel (fun a => by rw [hact_top]; rfl)) fun a1 a2 ha => ?_
        rw [← ha]
        split_ifs
        · exact ActLike.pure (.some hp)
        · exact ActLike.pure .none
        · exact ih (A.left j a1) _ _ ⟨hl', hr', hxs', hys', hqtl⟩
  unfold fullU searchU
  exact htry n SKIP_K _ _ ⟨stRel_init .., stRel_init .., .nil, .nil, .nil⟩

theorem treeShiftOk_of_check {l : Fin 4} {tr : Fin (treeCount l.val)}
    {leaves : List Node} {k0 i0 : Nat} (hk0 : 2 ≤ k0) (hk0_le : k0 ≤ ht l.val)
    (hi0_lt : i0 < 1024) (hi0_top : k0 = ht l.val → i0 = 0)
    (hnot_tip : k0 < ht l.val → ¬ (k0 - 1 = 0 ∨ (k0 - 1 = 1 ∧ deep l.val / 2 ≤ 2 * i0)))
    {SL SR : NodeShift}
    (hagree : ∀ b, (k0 < ht l.val ∨ l.val < 3 → b ≤ 9) → b ≤ 19 →
      ∀ x y, agree b (SL.ψ x) (SR.ψ y) = agree b x y)
    (t : Tr) (k i : Nat) (hchk : checkTree l.val t k i = true) :
    let p0 := posOf l tr ⟨0, N_pos l⟩
    let c := if l.val < 3 then up (context p0 l.val leaves) p0 l.val else context p0 l.val leaves
    TreeShiftOk c (mkAct l tr k0 i0 SL SR) k0 i0 SL SR t k i := by
  intro p0 c
  have htr_p0 : HT.tree p0 l.val = tr.val := tree_posOf l tr ⟨0, N_pos l⟩
  have hht_le : ht l.val ≤ 32 := by fin_cases l <;> decide
  have hask_lt : ∀ k' i' n a b, 1 ≤ k' → k' < ht l.val →
      c.ask k' i' n a b = asQuery (HT.parent l.val tr.val i' (k' - 1) n (a, b)) := by
    intro k' i' n a b _ hlt
    dsimp only [c]; split_ifs
    · simp only [up, if_neg (Nat.ne_of_lt hlt), context, htr_p0]
    · simp only [context, htr_p0]
  have hask_top : ∀ a b,
      c.ask (ht l.val) 0 0 a b =
        if l.val < 3 then asQuery (HT.wordBlock p0 (l.val + 1) 0 (a, b))
        else asQuery (HT.parent l.val tr.val 0 (ht l.val - 1) 0 (a, b)) := by
    intro a b; dsimp only [c]; split_ifs <;> simp [up, context, htr_p0]
  have hpar_ne : ∀ k1 i1 s1 a1 b1 k2 i2 s2 a2 b2,
      1 ≤ k1 → k1 ≤ 32 → i1 < 1024 → s1 < 128 →
      1 ≤ k2 → k2 ≤ 32 → i2 < 1024 → s2 < 128 →
      ¬ (k1 = k2 ∧ i1 = i2) →
      asQuery (HT.parent l.val tr.val i1 (k1 - 1) s1 (a1, b1)) ≠
      asQuery (HT.parent l.val tr.val i2 (k2 - 1) s2 (a2, b2)) := by
    intro k1 i1 s1 a1 b1 k2 i2 s2 a2 b2 hk1 hk1m hi1 hs1 hk2 hk2m hi2 hs2 hne heq
    have h1 := isNodeTag7_parent l tr (k := k1) (i := i1) (salt := s1) (k' := k1) (i' := i1) (a := a1) (b := b1)
      hk1 hk1m hi1 hs1
    have h2 := isNodeTag7_parent l tr (k := k2) (i := i2) (salt := s2) (k' := k1) (i' := i1) (a := a2) (b := b2)
      hk2 hk2m hi2 hs2
    rw [heq] at h1
    have := h1.symm.trans h2
    have hdec : k2 - 1 = k1 - 1 ∧ i2 = i1 := of_decide_eq_true (by simpa using this.symm)
    omega
  have hpar_ne_k0 : ∀ k1 i1 s1 a1 b1 x y,
      1 ≤ k1 → k1 < ht l.val → i1 < 1024 → s1 < 128 → ¬ (k1 = k0 ∧ i1 = i0) →
      asQuery (HT.parent l.val tr.val i1 (k1 - 1) s1 (a1, b1)) ≠ c.ask k0 i0 0 x y := by
    intro k1 i1 s1 a1 b1 x y hk1 hk1lt hi1 hs1 hne
    by_cases hk0t : k0 = ht l.val
    · have hi00 : i0 = 0 := hi0_top hk0t
      rw [hk0t, hi00, hask_top]
      split_ifs
      · intro heq
        have := congrArg (isNodeTag7 l tr k1 i1) heq
        rw [isNodeTag7_parent l tr hk1 (by omega) hi1 hs1, isNodeTag7_wordBlock] at this
        simp at this
      · exact hpar_ne k1 i1 s1 a1 b1 (ht l.val) 0 0 x y hk1 (by omega) hi1 hs1 (by omega) hht_le
          (by decide) (by decide) (by rwa [← hk0t, ← hi00])
    · rw [hask_lt k0 i0 0 x y (by omega) (by omega)]
      exact hpar_ne k1 i1 s1 a1 b1 k0 i0 0 x y hk1 (by omega) hi1 hs1 (by omega) (by omega) hi0_lt (by decide) hne
  induction t generalizing k i with
  | tip r =>
    simp only [checkTree, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hk1, hklt, hi_lt, hr_le, htip⟩
    have hne : ¬ (k = k0 ∧ i = i0) := by rintro ⟨rfl, rfl⟩; exact hnot_tip hklt htip
    refine ⟨hk1, hne, fun n hn a b => ?_⟩
    rw [hask_lt k i n a b hk1 hklt]
    have hn128 : n < 128 := lt_of_lt_of_le hn hr_le
    refine ⟨?_, fun x y => hpar_ne_k0 k i n a b x y hk1 hklt hi_lt hn128 hne⟩
    funext y; unfold mkAct ansFn
    rw [isNodeTag7_parent l tr hk1 (by omega) hi_lt hn128,
        isNodeTag7_parent l tr hk1 (by omega) hi_lt hn128]
    have h1 : (k - 1 = k0 - 1 - 1 ∧ i = 2 * i0) ↔ (k = k0 - 1 ∧ i = 2 * i0) := by omega
    have h2 : (k - 1 = k0 - 1 - 1 ∧ i = 2 * i0 + 1) ↔ (k = k0 - 1 ∧ i = 2 * i0 + 1) := by omega
    simp only [h1, h2, decide_eq_true_eq]; split_ifs <;> rfl
  | join b n tl tr' ihl ihr =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hk2, hkle, hi_lt, hitop, hb9, hb19⟩, hcl⟩, hcr⟩
    refine ⟨hk2, fun hki => hagree b (fun h => hb9 (by rcases hki with ⟨rfl, rfl⟩; exact h)) hb19, fun a b' => ?_,
      ihl (k - 1) (2 * i) hcl, ihr (k - 1) (2 * i + 1) hcr⟩
    by_cases hktop : k = ht l.val
    · have hi0' : i = 0 := hitop hktop
      subst hktop; subst hi0'
      rw [hask_top]
      refine ⟨?_, ?_⟩
      · funext y; unfold mkAct ansFn
        have hne1 : ¬ (ht l.val = k0 - 1 ∧ (0 : Nat) = 2 * i0) := by omega
        have hne2 : ¬ (ht l.val = k0 - 1 ∧ (0 : Nat) = 2 * i0 + 1) := by omega
        rw [if_neg hne1, if_neg hne2]
        by_cases hl3 : l.val < 3
        · rw [if_pos hl3, isNodeTag7_wordBlock, isNodeTag7_wordBlock]; rfl
        · rw [if_neg hl3,
              isNodeTag7_parent l tr (k := ht l.val) (i := 0) (salt := 0) (by omega) hht_le (by decide) (by decide),
              isNodeTag7_parent l tr (k := ht l.val) (i := 0) (salt := 0) (by omega) hht_le (by decide) (by decide)]
          have h1 : ¬ (ht l.val - 1 = k0 - 1 - 1 ∧ (0 : Nat) = 2 * i0) := by omega
          have h2 : ¬ (ht l.val - 1 = k0 - 1 - 1 ∧ (0 : Nat) = 2 * i0 + 1) := by omega
          simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
      · intro hne x y
        have hk0lt : k0 < ht l.val := by
          by_contra hge
          have heq : k0 = ht l.val := by omega
          exact hne ⟨heq.symm, (hi0_top heq).symm⟩
        rw [hask_lt k0 i0 0 x y (by omega) hk0lt]
        split_ifs
        · intro heq
          have := congrArg (isNodeTag7 l tr k0 i0) heq
          rw [isNodeTag7_wordBlock, isNodeTag7_parent l tr (by omega) (by omega) hi0_lt (by decide)] at this
          simp at this
        · exact hpar_ne (ht l.val) 0 0 a b' k0 i0 0 x y (by omega) hht_le (by decide) (by decide)
            (by omega) (by omega) hi0_lt (by decide) hne
    · have hklt : k < ht l.val := by omega
      rw [hask_lt k i 0 a b' (by omega) hklt]
      refine ⟨?_, fun hne x y => hpar_ne_k0 k i 0 a b' x y (by omega) hklt hi_lt (by decide) hne⟩
      funext y; unfold mkAct ansFn
      rw [isNodeTag7_parent l tr (by omega) (by omega) hi_lt (by decide),
          isNodeTag7_parent l tr (by omega) (by omega) hi_lt (by decide)]
      have h1 : (k - 1 = k0 - 1 - 1 ∧ i = 2 * i0) ↔ (k = k0 - 1 ∧ i = 2 * i0) := by omega
      have h2 : (k - 1 = k0 - 1 - 1 ∧ i = 2 * i0 + 1) ↔ (k = k0 - 1 ∧ i = 2 * i0 + 1) := by omega
      simp only [h1, h2, decide_eq_true_eq]; split_ifs <;> rfl

theorem qRel_preserves_isNodeTag7 {l : Fin 4} {tr : Fin (treeCount l.val)}
    {leaves : List Node} {k0 i0 k' i' : Nat} (hk0 : 2 ≤ k0) (hk0_le : k0 ≤ ht l.val)
    (hi0_lt : i0 < 1024) (hi0_top : k0 = ht l.val → i0 = 0)
    (_hk'_ne : ¬ (k' = k0 ∧ i' = i0)) {SL SR : NodeShift} {q q' : Query} :
    let p0 := posOf l tr ⟨0, N_pos l⟩
    let c := if l.val < 3 then up (context p0 l.val leaves) p0 l.val else context p0 l.val leaves
    QRel c k0 i0 SL SR q q' → isNodeTag7 l tr k' i' q' = isNodeTag7 l tr k' i' q := by
  intro p0 c hrel
  have htr_p0 : HT.tree p0 l.val = tr.val := tree_posOf l tr ⟨0, N_pos l⟩
  have hht_le : ht l.val ≤ 32 := by fin_cases l <;> decide
  rcases hrel with ⟨rfl, _⟩ | ⟨a, b, rfl, rfl⟩
  · rfl
  · by_cases hk0t : k0 = ht l.val
    · have hi00 : i0 = 0 := hi0_top hk0t
      rw [hk0t, hi00]
      dsimp only [c]; split_ifs
      · simp only [up, if_true, isNodeTag7_wordBlock]
      · simp only [context, htr_p0]
        rw [isNodeTag7_parent l tr (by omega) hht_le (by decide) (by decide),
            isNodeTag7_parent l tr (by omega) hht_le (by decide) (by decide)]
    · have hlt : k0 < ht l.val := by omega
      have hc : ∀ x y, c.ask k0 i0 0 x y = asQuery (HT.parent l.val tr.val i0 (k0 - 1) 0 (x, y)) := by
        intro x y; dsimp only [c]; split_ifs
        · simp only [up, if_neg (Nat.ne_of_lt hlt), context, htr_p0]
        · simp only [context, htr_p0]
      rw [hc, hc,
          isNodeTag7_parent l tr (by omega) (by omega) hi0_lt (by decide),
          isNodeTag7_parent l tr (by omega) (by omega) hi0_lt (by decide)]


end

#print axioms searchM_act
#print axioms fullU_act
#print axioms treeShiftOk_of_check
#print axioms qRel_preserves_isNodeTag7

end ShrincsGolfCandidate.Match.Tapered.Comparison
