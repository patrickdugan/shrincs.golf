import ComparisonPlanDef

/-!
# Pure FTS evaluation under `AgreesFts` (`ComparisonEvalFts.lean`)

Lightweight module (imports only `ComparisonPlanDef`, keeping RSS ~3.08 GiB under `-M3750`).
Proves that for ANY hash `h` agreeing with the planted FTS table `(seed, c)`:
  `evalWithAnswerFn h (ftsSignM ask r seed) = ftsSignOf c r`
completely independent of `seed` and of all queries outside the planted FTS keys.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

attribute [local irreducible] wire

def AgreesFts (seed : Seed) (c : HTab) (h : Hash) : Prop :=
  ∀ k : FtsKey, h (asQuery (wire k.site (ftsArgs seed c k).1 (ftsArgs seed c k).2)) = c (.fts k)

theorem eval_ask (h : Hash) (b : Block) :
    evalWithAnswerFn h (ask b) = h (asQuery b) :=
  evalWithAnswerFn_hQuery h (asQuery b)

theorem wire_congr {s1 s2 : Site} {a1 a2 b1 b2 : Node}
    (hs : s1 = s2) (ha : a1 = a2) (hb : b1 = b2) :
    wire s1 a1 b1 = wire s2 a2 b2 := by
  subst hs ha hb; rfl

private theorem ftsNode_congr (c : HTab) {k1 k2 : FtsKey} (h : k1 = k2) :
    ftsNode c k1 = ftsNode c k2 :=
  congrArg (ftsNode c) h

private theorem reduce_congr {r1 r2 : Nat} {a1 a2 : Answer} (hr : r1 = r2) (ha : a1 = a2) :
    reduce r1 a1 = reduce r2 a2 := by
  subst hr ha; rfl

def ftsTermVal (c : HTab) (p : Pos) (i : Fin RING_M) : Nat → Node
  | 0 => ftsSeedNode c p i
  | s + 1 => if h : s < 6 then ftsNode c (.term p i ⟨s, h⟩) else 0

def ftsIncVal (c : HTab) (p : Pos) (n : Fin 49) (i : Fin (width (49 - n.val))) : Nat → Node
  | 0 =>
    match n, i with
    | ⟨0, _⟩, i => ftsNode c (.bot p ⟨i.val, lt_of_lt_of_le i.isLt (width_le_ring _)⟩)
    | ⟨m + 1, hm⟩, i =>
      have hi : i.val < width (48 - m) := by
        have h1 := i.isLt
        have h2 : 49 - (m + 1) = 48 - m := by omega
        exact h2 ▸ h1
      ftsNode c (.mrg p ⟨m, by omega⟩ ⟨i.val, hi⟩)
  | s + 1 => if h : s < 6 then ftsNode c (.inc p n i ⟨s, h⟩) else 0

private theorem ftsIncVal_congr (c : HTab) (p : Pos) {n1 n2 : Fin 49} (hn : n1 = n2)
    {i1 : Fin (width (49 - n1.val))} {i2 : Fin (width (49 - n2.val))} (hi : i1.val = i2.val) (s : Nat) :
    ftsIncVal c p n1 i1 s = ftsIncVal c p n2 i2 s := by
  subst hn; rw [Fin.ext hi]

theorem eval_walk_term {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesFts seed c h)
    (r : Route) (i : Fin RING_M) (k : Nat) :
    ∀ st, st + k ≤ 6 →
      evalWithAnswerFn h (walk ask (terminal r i.val) k st (ftsTermVal c r.pos i st)) =
      ftsTermVal c r.pos i (st + k) := by
  induction k with
  | zero => intro st _; exact evalWithAnswerFn_pure _ _
  | succ k ih =>
    intro st hsk
    have hst : st < 6 := by omega
    rw [walk, evalWithAnswerFn_bind, eval_ask]
    have hwire : wire { terminal r i.val with step := st } (ftsTermVal c r.pos i st) 0 =
        wire (FtsKey.term r.pos i ⟨st, hst⟩).site
          (ftsArgs seed c (.term r.pos i ⟨st, hst⟩)).1
          (ftsArgs seed c (.term r.pos i ⟨st, hst⟩)).2 := by
      refine wire_congr rfl ?_ ?_
      · cases st with
        | zero => rfl
        | succ s => simp only [ftsTermVal, dif_pos (show s < 6 by omega), ftsArgs]
      · cases st <;> rfl
    change evalWithAnswerFn h
      (walk ask (terminal r i.val) k (st + 1)
        (reduce (if (terminal r i.val).op = 2 ∧ st = 0 then guardRadix else chainRadix)
          (h (asQuery (wire { terminal r i.val with step := st } (ftsTermVal c r.pos i st) 0))))) = _
    rw [hwire, hh (.term r.pos i ⟨st, hst⟩)]
    have hred : reduce (if (terminal r i.val).op = 2 ∧ st = 0 then guardRadix else chainRadix)
        (c (.fts (.term r.pos i ⟨st, hst⟩))) = ftsTermVal c r.pos i (st + 1) := by
      simp only [ftsTermVal, dif_pos hst, ftsNode, ftsRadix, terminal, true_and]
    rw [hred, show st + (k + 1) = (st + 1) + k by omega]
    exact ih (st + 1) (by omega)

theorem eval_walk_inc {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesFts seed c h)
    (r : Route) (n : Fin 49) (i : Fin (width (49 - n.val))) (k : Nat) :
    ∀ st, st + k ≤ 6 →
      evalWithAnswerFn h (walk ask (incoming r (49 - n.val) i.val) k st (ftsIncVal c r.pos n i st)) =
      ftsIncVal c r.pos n i (st + k) := by
  induction k with
  | zero => intro st _; exact evalWithAnswerFn_pure _ _
  | succ k ih =>
    intro st hsk
    have hst : st < 6 := by omega
    rw [walk, evalWithAnswerFn_bind, eval_ask]
    have hwire : wire { incoming r (49 - n.val) i.val with step := st } (ftsIncVal c r.pos n i st) 0 =
        wire (FtsKey.inc r.pos n i ⟨st, hst⟩).site
          (ftsArgs seed c (.inc r.pos n i ⟨st, hst⟩)).1
          (ftsArgs seed c (.inc r.pos n i ⟨st, hst⟩)).2 := by
      refine wire_congr rfl ?_ ?_
      · cases st with
        | zero => rcases n with ⟨nv, hnv⟩; cases nv <;> rfl
        | succ s => simp only [ftsIncVal, dif_pos (show s < 6 by omega), ftsArgs]
      · cases st with
        | zero => rcases n with ⟨nv, hnv⟩; cases nv <;> rfl
        | succ s => simp only [ftsArgs]
    change evalWithAnswerFn h
      (walk ask (incoming r (49 - n.val) i.val) k (st + 1)
        (reduce (if (incoming r (49 - n.val) i.val).op = 2 ∧ st = 0 then guardRadix else chainRadix)
          (h (asQuery (wire { incoming r (49 - n.val) i.val with step := st } (ftsIncVal c r.pos n i st) 0))))) = _
    rw [hwire, hh (.inc r.pos n i ⟨st, hst⟩)]
    have hred : reduce (if (incoming r (49 - n.val) i.val).op = 2 ∧ st = 0 then guardRadix else chainRadix)
        (c (.fts (.inc r.pos n i ⟨st, hst⟩))) = ftsIncVal c r.pos n i (st + 1) := by
      rw [if_neg (by simp [incoming])]
      simp only [ftsIncVal, dif_pos hst, ftsNode, ftsRadix]
    rw [hred, show st + (k + 1) = (st + 1) + k by omega]
    exact ih (st + 1) (by omega)

theorem eval_save_term {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesFts seed c h)
    (r : Route) (i : Fin RING_M) (e : Fin 7) :
    evalWithAnswerFn h (save ask (terminal r i.val) e (ftsSeedNode c r.pos i)) =
    ⟨ftsNode c (.term r.pos i ⟨5, by decide⟩), ftsTermVal c r.pos i (6 - e.val)⟩ := by
  have he := e.isLt
  rw [save, evalWithAnswerFn_bind]
  have h1 := eval_walk_term hh r i (6 - e.val) 0 (by omega)
  simp only [Nat.zero_add] at h1
  rw [show ftsSeedNode c r.pos i = ftsTermVal c r.pos i 0 from rfl, h1, evalWithAnswerFn_bind]
  have h2 := eval_walk_term hh r i e.val (6 - e.val) (by omega)
  rw [show 6 - e.val + e.val = 6 by omega] at h2
  rw [h2, evalWithAnswerFn_pure]
  rfl

theorem eval_save_inc {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesFts seed c h)
    (r : Route) (n : Fin 49) (i : Fin (width (49 - n.val))) (e : Fin 7) :
    evalWithAnswerFn h (save ask (incoming r (49 - n.val) i.val) e (ftsIncVal c r.pos n i 0)) =
    ⟨ftsNode c (.inc r.pos n i ⟨5, by decide⟩), ftsIncVal c r.pos n i (6 - e.val)⟩ := by
  have he := e.isLt
  rw [save, evalWithAnswerFn_bind]
  have h1 := eval_walk_inc hh r n i (6 - e.val) 0 (by omega)
  simp only [Nat.zero_add] at h1
  rw [h1, evalWithAnswerFn_bind]
  have h2 := eval_walk_inc hh r n i e.val (6 - e.val) (by omega)
  rw [show 6 - e.val + e.val = 6 by omega] at h2
  rw [h2, evalWithAnswerFn_pure]
  rfl

def ftsCellVal (c : HTab) (p : Pos) : (n : Nat) → (hn : n ≤ 49) → (i : Nat) → (hi : i < width (49 - n)) → Node
  | 0, _, i, hi => ftsNode c (.bot p ⟨i, lt_of_lt_of_le hi (width_le_ring _)⟩)
  | m + 1, hn, i, hi =>
    have hi' : i < width (48 - m) := by
      have : 49 - (m + 1) = 48 - m := by omega
      exact this ▸ hi
    ftsNode c (.mrg p ⟨m, by omega⟩ ⟨i, hi'⟩)

def ftsOpeningOf (c : HTab) (r : Route) (n : Nat) : Opening where
  privateCut := ftsTermVal c r.pos ⟨r.index 49, lt_of_lt_of_le (r.index_lt 49) (width_le_ring _)⟩ (6 - (r.depth 49).val)
  edge := fun l =>
    if hl : 49 - n ≤ l ∧ l < 49 then
      have hs : r.sibling l < width (49 - (48 - l)) := by
        have h0 := r.sibling_lt l
        have h1 : 49 - (48 - l) = l + 1 := by omega
        exact h1 ▸ h0
      ftsIncVal c r.pos ⟨48 - l, by omega⟩ ⟨r.sibling l, hs⟩ (6 - (r.depth l).val)
    else 0

def ftsSignOf (c : HTab) (r : Route) : Signed where
  roots := ftsRoots c r.pos
  other := ftsNode c (.mrg r.pos ⟨48, by decide⟩ ⟨(!r.root).toNat, by cases r.root <;> decide⟩)
  proof := ftsOpeningOf c r 49

private theorem eval_table_at {α : Type} [Inhabited α] (h : Hash) (f : Nat → OracleComp HashSpec α)
    {n i : Nat} (hi : i < n) :
    evalWithAnswerFn h (table f n) i = evalWithAnswerFn h (f i) :=
  (run h).table_at f hi

private theorem eval_pairSeed_of {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesFts seed c h)
    (r : Route) (j : Nat) (hj : j < (RING_M + 1) / 2) :
    evalWithAnswerFn h (pairSeed ask r seed j) = c (.fts (.seed r.pos ⟨j, hj⟩)) := by
  rw [pairSeed, eval_ask]
  have hw : wire (seeds r j) (seed.setWidth 129) 0 =
      wire (FtsKey.seed r.pos ⟨j, hj⟩).site
        (ftsArgs seed c (.seed r.pos ⟨j, hj⟩)).1
        (ftsArgs seed c (.seed r.pos ⟨j, hj⟩)).2 :=
    wire_congr rfl rfl rfl
  rw [hw]
  exact hh (.seed r.pos ⟨j, hj⟩)

private theorem eval_bottomCell_of {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesFts seed c h)
    (r : Route) (prf : Nat → Answer)
    (hprf : ∀ j (hj : j < (RING_M + 1) / 2), prf j = c (.fts (.seed r.pos ⟨j, hj⟩)))
    (i : Nat) (hi : i < RING_M) :
    evalWithAnswerFn h (bottomCell ask r prf i) =
    ⟨ftsNode c (.bot r.pos ⟨i, hi⟩), ftsTermVal c r.pos ⟨i, hi⟩ (6 - (r.depth 49).val)⟩ := by
  rw [bottomCell, evalWithAnswerFn_bind]
  have hdiv : i / 2 < (RING_M + 1) / 2 := by unfold RING_M at *; omega
  have hseed : (((prf (i / 2)).extractLsb' (128 * (i % 2)) 128).setWidth 129) = ftsSeedNode c r.pos ⟨i, hi⟩ := by
    rw [hprf (i / 2) hdiv]
    unfold ftsSeedNode
    refine congrArg (fun x : Answer => (x.extractLsb' (128 * (i % 2)) 128).setWidth 129) ?_
    congr 3
  rw [hseed]
  have hsv := eval_save_term hh r ⟨i, hi⟩ (r.depth 49)
  dsimp only at hsv
  rw [hsv, evalWithAnswerFn_bind, eval_ask, evalWithAnswerFn_pure]
  have hw : wire (bottom r i) (ftsNode c (.term r.pos ⟨i, hi⟩ ⟨5, by decide⟩)) 0 =
      wire (FtsKey.bot r.pos ⟨i, hi⟩).site
        (ftsArgs seed c (.bot r.pos ⟨i, hi⟩)).1
        (ftsArgs seed c (.bot r.pos ⟨i, hi⟩)).2 :=
    wire_congr rfl (ftsNode_congr c (by congr 1)) rfl
  rw [hw, hh (.bot r.pos ⟨i, hi⟩)]; rfl

private theorem eval_ftsRoundsM_zero {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesFts seed c h)
    (r : Route) :
    let row := evalWithAnswerFn h (ftsRoundsM ask r seed 0)
    (∀ i (hi : i < width (49 - 0)), (row.cells i).endpoint = ftsCellVal c r.pos 0 (by decide) i hi) ∧
    row.proof = ftsOpeningOf c r 0 := by
  have hprf : ∀ j (hj : j < (RING_M + 1) / 2),
      evalWithAnswerFn h (table (pairSeed ask r seed) ((RING_M + 1) / 2)) j =
      c (.fts (.seed r.pos ⟨j, hj⟩)) := fun j hj =>
    (eval_table_at h _ hj).trans (eval_pairSeed_of hh r j hj)
  have hbot : ∀ i (hi : i < RING_M),
      evalWithAnswerFn h (table (bottomCell ask r (evalWithAnswerFn h (table (pairSeed ask r seed) ((RING_M + 1) / 2)))) RING_M) i =
      ⟨ftsNode c (.bot r.pos ⟨i, hi⟩), ftsTermVal c r.pos ⟨i, hi⟩ (6 - (r.depth 49).val)⟩ := fun i hi =>
    (eval_table_at h _ hi).trans (eval_bottomCell_of hh r _ hprf i hi)
  constructor
  · intro i hi
    have hir : i < RING_M := lt_of_lt_of_le hi (width_le_ring _)
    simp only [ftsRoundsM, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hbot i hir]
    exact ftsNode_congr c (by congr 1)
  · have hir : r.index 49 < RING_M := lt_of_lt_of_le (r.index_lt 49) (width_le_ring _)
    simp only [ftsRoundsM, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hbot _ hir]
    refine congrArg₂ Opening.mk (congrArg (fun x => ftsTermVal c r.pos x _) (Fin.ext rfl)) ?_
    funext l
    rw [dif_neg (by omega)]

private theorem eval_ftsRoundsM_succ {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesFts seed c h)
    (r : Route) (m : Nat) (hn : m + 1 ≤ 49)
    (ihc : ∀ i (hi : i < width (49 - m)),
      ((evalWithAnswerFn h (ftsRoundsM ask r seed m)).cells i).endpoint = ftsCellVal c r.pos m (by omega) i hi)
    (ihp : (evalWithAnswerFn h (ftsRoundsM ask r seed m)).proof = ftsOpeningOf c r m) :
    let row := evalWithAnswerFn h (ftsRoundsM ask r seed (m + 1))
    (∀ i (hi : i < width (49 - (m + 1))), (row.cells i).endpoint = ftsCellVal c r.pos (m + 1) hn i hi) ∧
    row.proof = ftsOpeningOf c r (m + 1) := by
  rw [ftsRoundsM, evalWithAnswerFn_bind]
  generalize hrow_def : evalWithAnswerFn h (ftsRoundsM ask r seed m) = row at ihc ihp ⊢
  rw [evalWithAnswerFn_bind]
  generalize hends_def : evalWithAnswerFn h
    (table (fun i => save ask (incoming r (48 - m + 1) i) (r.depth (48 - m)) (row.cells i).endpoint)
      (width (48 - m + 1))) = ends
  rw [evalWithAnswerFn_bind]
  generalize habove_def : evalWithAnswerFn h (table (parentCell ask r (48 - m) ends) (width (48 - m))) = above
  rw [evalWithAnswerFn_pure]
  have h49 : 48 - m + 1 = 49 - m := by omega
  have hrow_end : ∀ i (hi : i < width (48 - m + 1)),
      (row.cells i).endpoint = ftsIncVal c r.pos ⟨m, by omega⟩ ⟨i, h49 ▸ hi⟩ 0 := by
    intro i hi
    rw [ihc i (h49 ▸ hi)]
    cases m with
    | zero => exact ftsNode_congr c (by congr 1)
    | succ k => exact ftsNode_congr c (by congr 1)
  have hends : ∀ i (hi : i < width (48 - m + 1)),
      ends i = ⟨ftsNode c (.inc r.pos ⟨m, by omega⟩ ⟨i, h49 ▸ hi⟩ ⟨5, by decide⟩),
                ftsIncVal c r.pos ⟨m, by omega⟩ ⟨i, h49 ▸ hi⟩ (6 - (r.depth (48 - m)).val)⟩ := by
    intro i hi
    rw [← hends_def, eval_table_at _ _ hi, hrow_end i hi]
    have hsv := eval_save_inc hh r ⟨m, by omega⟩ ⟨i, h49 ▸ hi⟩ (r.depth (48 - m))
    dsimp only at hsv
    rw [show incoming r (48 - m + 1) i = incoming r (49 - m) i from congrArg (fun x => incoming r x i) h49]
    exact hsv.trans (congrArg₂ Saved.mk (ftsNode_congr c (by congr 1)) rfl)
  constructor
  · intro i hi
    dsimp only
    have hi' : i < width (48 - m) := by rwa [show 49 - (m + 1) = 48 - m by omega] at hi
    rw [← habove_def, eval_table_at _ _ hi', parentCell, evalWithAnswerFn_bind, eval_ask, evalWithAnswerFn_pure]
    have hfl : child (48 - m) i false < width (48 - m + 1) := child_lt hi' false
    have htr : child (48 - m) i true < width (48 - m + 1) := child_lt hi' true
    rw [hends _ hfl, hends _ htr]
    have hw : wire (merge r (48 - m) i)
        (ftsNode c (.inc r.pos ⟨m, by omega⟩ ⟨_, h49 ▸ hfl⟩ ⟨5, by decide⟩))
        (ftsNode c (.inc r.pos ⟨m, by omega⟩ ⟨_, h49 ▸ htr⟩ ⟨5, by decide⟩)) =
        wire (FtsKey.mrg r.pos ⟨m, by omega⟩ ⟨i, hi'⟩).site
          (ftsArgs seed c (.mrg r.pos ⟨m, by omega⟩ ⟨i, hi'⟩)).1
          (ftsArgs seed c (.mrg r.pos ⟨m, by omega⟩ ⟨i, hi'⟩)).2 :=
      wire_congr rfl (ftsNode_congr c (by congr 1)) (ftsNode_congr c (by congr 1))
    rw [hw, hh (.mrg r.pos ⟨m, by omega⟩ ⟨i, hi'⟩)]
    dsimp only [ftsCellVal, ftsNode]
    refine reduce_congr ?_ (congrArg (fun k => c (.fts k)) (by congr 1))
    simp only [ftsRadix]
    have hiff : (48 - m = 0) ↔ (m = 48) := by omega
    by_cases hm48 : m = 48
    · rw [if_pos (hiff.2 hm48), if_pos hm48]
    · rw [if_neg (fun h => hm48 (hiff.1 h)), if_neg hm48]
  · dsimp only
    rw [ihp]
    congr 1
    funext j
    unfold ftsOpeningOf
    dsimp only
    by_cases hje : j = 48 - m
    · subst hje
      rw [if_pos rfl, dif_pos (by omega)]
      rw [hends (r.sibling (48 - m)) (r.sibling_lt (48 - m))]
      dsimp only
      exact ftsIncVal_congr c r.pos (n1 := ⟨m, by omega⟩) (n2 := ⟨48 - (48 - m), by omega⟩)
        (Fin.ext (by dsimp only; omega)) rfl _
    · rw [if_neg hje]
      by_cases hj1 : 49 - m ≤ j ∧ j < 49
      · rw [dif_pos hj1, dif_pos (by omega)]
      · rw [dif_neg hj1, dif_neg (by omega)]

theorem eval_ftsRoundsM_of {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesFts seed c h)
    (r : Route) (n : Nat) :
    ∀ (hn : n ≤ 49),
      let row := evalWithAnswerFn h (ftsRoundsM ask r seed n)
      (∀ i (hi : i < width (49 - n)), (row.cells i).endpoint = ftsCellVal c r.pos n hn i hi) ∧
      row.proof = ftsOpeningOf c r n := by
  induction n with
  | zero => intro _; exact eval_ftsRoundsM_zero hh r
  | succ m ih =>
    intro hn
    obtain ⟨ihc, ihp⟩ := ih (by omega)
    exact eval_ftsRoundsM_succ hh r m hn ihc ihp

theorem eval_ftsSignM_of {seed : Seed} {c : HTab} {h : Hash} (hh : AgreesFts seed c h) (r : Route) :
    evalWithAnswerFn h (ftsSignM ask r seed) = ftsSignOf c r := by
  rw [ftsSignM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  obtain ⟨hc, hp⟩ := eval_ftsRoundsM_of hh r 49 le_rfl
  have h0 : ((evalWithAnswerFn h (ftsRoundsM ask r seed 49)).cells 0).endpoint =
      ftsNode c (.mrg r.pos ⟨48, by decide⟩ ⟨0, by decide⟩) :=
    (hc 0 (by decide)).trans (ftsNode_congr c (by congr 1))
  have h1 : ((evalWithAnswerFn h (ftsRoundsM ask r seed 49)).cells 1).endpoint =
      ftsNode c (.mrg r.pos ⟨48, by decide⟩ ⟨1, by decide⟩) :=
    (hc 1 (by decide)).trans (ftsNode_congr c (by congr 1))
  have hoth : ((evalWithAnswerFn h (ftsRoundsM ask r seed 49)).cells (!r.root).toNat).endpoint =
      ftsNode c (.mrg r.pos ⟨48, by decide⟩ ⟨(!r.root).toNat, by cases r.root <;> decide⟩) :=
    (hc (!r.root).toNat (by cases r.root <;> decide)).trans (ftsNode_congr c (by congr 1))
  unfold ftsSignOf ftsRoots
  rw [h0, h1, hoth, hp]

#print axioms eval_ftsRoundsM_of
#print axioms eval_ftsSignM_of

end ShrincsGolfCandidate.Match.Tapered.Comparison
