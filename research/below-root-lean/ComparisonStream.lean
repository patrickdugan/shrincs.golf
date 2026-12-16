import ShrincsGolfCandidate.Match.Tapered.UnsentBud60Gen
import ShrincsGolfCandidate.S2795.RedOverGen

/-!
# Stream semantics, multi-stream equivalence, and search logs (`ComparisonStream.lean`)

Provides `runS`, two-stream `runS2`, `Sim`/`Like` invariance for `searchM`, `fullU`,
and `counterM`, `fullU_log` / `fullU_calls` / `fullU_nodup` / `fullU_twin` /
`fullU_rejected`, and `searchSkipM` call characterization.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2769
  (Tr Ctx Half St VT PairGood Judge agree merkleNodeOf fillM nextM batchM addM
   pairs lone forL searchM searchU lastM newPair restU fullU)
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795 (SKIP_K)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery searchSkipM)
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_hQuery asked_pure)
open ShrincsGolfCandidate.S2795.Red.Gen (ev_uniform ev_equiv ev_prod ev_swap)
open ShrincsGolfCandidate.Match (disc prs lon mem_disc mem_prs disc_prefix disc_nodup prs_nodup)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### Single-stream execution `runS` -/

def runS {α : Type} (f : Nat → Answer) : OracleComp HashSpec α → Nat → α × List Query
  | .pure a, _ => (a, [])
  | .queryBind q k, i =>
    let r := runS f (k (f i)) (i + 1)
    (r.1, q :: r.2)

@[simp] theorem runS_pure {α : Type} (f : Nat → Answer) (a : α) (i : Nat) :
    runS f (pure a) i = (a, []) := rfl

theorem runS_query {α : Type} (f : Nat → Answer) (q : Query)
    (k : Answer → OracleComp HashSpec α) (i : Nat) :
    runS f ((liftM (HashSpec.query q) : OracleComp HashSpec Answer) >>= k) i =
      ((runS f (k (f i)) (i + 1)).1, q :: (runS f (k (f i)) (i + 1)).2) := rfl

theorem runS_bind {α β : Type} (f : Nat → Answer) (p : OracleComp HashSpec α)
    (g : α → OracleComp HashSpec β) : ∀ i,
    runS f (p >>= g) i =
      ((runS f (g (runS f p i).1) (i + (runS f p i).2.length)).1,
       (runS f p i).2 ++ (runS f (g (runS f p i).1) (i + (runS f p i).2.length)).2) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i; simp
  | query_bind q k ih =>
    intro i
    rw [bind_assoc]
    have e1 := runS_query f q (fun x => k x >>= g) i
    have e2 := runS_query f q k i
    rw [e1, ih (f i) (i + 1), e2]
    simp only [List.length_cons, List.cons_append]
    rw [show i + ((runS f (k (f i)) (i + 1)).2.length + 1) =
        i + 1 + (runS f (k (f i)) (i + 1)).2.length by omega]

@[simp] theorem runS_hQuery (f : Nat → Answer) (q : Query) (i : Nat) :
    runS f (hQuery q) i = (f i, [q]) := rfl

@[simp] theorem runS_ask (f : Nat → Answer) (b : Block) (i : Nat) :
    runS f (Contest.ask b) i = (f i, [asQuery b]) := rfl

theorem runS_shift {α : Type} (f : Nat → Answer) (p : OracleComp HashSpec α) :
    ∀ i d, runS f p (i + d) = runS (fun j => f (j + d)) p i := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i d; rfl
  | query_bind q k ih =>
    intro i d
    have e1 := runS_query f q k (i + d)
    have e2 := runS_query (fun j => f (j + d)) q k i
    rw [e1, e2, show i + d + 1 = i + 1 + d by omega, ih (f (i + d)) (i + 1) d]

theorem runS_dep_aux {α : Type} (p : OracleComp HashSpec α) {f g : Nat → Answer} :
    ∀ i n, (∀ j, i ≤ j → j < i + n → f j = g j) →
      (runS f p i).2[n]? = (runS g p i).2[n]? := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i n _; rfl
  | query_bind q k ih =>
    intro i n h
    erw [runS_query, runS_query]
    rcases n with _ | n
    · rfl
    · simp only [List.getElem?_cons_succ]
      rw [h i le_rfl (by omega)]
      exact ih _ (i + 1) n fun j h1 h2 => h j (by omega) (by omega)

theorem runS_dep {α : Type} (p : OracleComp HashSpec α) {f g : Nat → Answer} {n : Nat}
    (h : ∀ i < n, f i = g i) : (runS f p 0).2[n]? = (runS g p 0).2[n]? :=
  runS_dep_aux p 0 n fun j _ h2 => h j (by omega)

theorem runS_congr_len {α : Type} (p : OracleComp HashSpec α) {f g : Nat → Answer} :
    ∀ i, (∀ j, i ≤ j → j < i + (runS f p i).2.length → f j = g j) →
      runS f p i = runS g p i := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i _; rfl
  | query_bind q k ih =>
    intro i h
    erw [runS_query, runS_query]
    have h0 : f i = g i := h i le_rfl (by simp [runS_query])
    rw [h0]
    have ht := ih (g i) (i + 1) fun j hj1 hj2 => by
      apply h j (by omega)
      erw [runS_query]; simp only [List.length_cons]; rw [h0]; omega
    rw [ht]

theorem eval_runS_aux {α : Type} (p : OracleComp HashSpec α) {f : Nat → Answer} {h : Hash} :
    ∀ i, (∀ (j : Nat) (q : Query), (runS f p i).2[j]? = some q → h q = f (i + j)) →
      evalWithAnswerFn h p = (runS f p i).1 ∧ asked h p = (runS f p i).2 := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i _; exact ⟨rfl, rfl⟩
  | query_bind q k ih =>
    intro i hh
    have e := runS_query f q k i
    have h0 : h q = f i := by simpa using hh 0 q (by rw [e]; rfl)
    have ht := ih (f i) (i + 1) fun j q' hj => by
      have := hh (j + 1) q' (by rw [e]; exact hj)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
    constructor
    · change evalWithAnswerFn h (k (h q)) = (runS f _ i).1
      rw [h0, e]; exact ht.1
    · change q :: asked h (k (h q)) = (runS f _ i).2
      rw [h0, e, ht.2]

theorem eval_runS {α : Type} (p : OracleComp HashSpec α) {f : Nat → Answer} {h : Hash}
    (hh : ∀ (i : Nat) (q : Query), (runS f p 0).2[i]? = some q → h q = f i) :
    evalWithAnswerFn h p = (runS f p 0).1 :=
  (eval_runS_aux p 0 fun j q hj => by simpa using hh j q hj).1

theorem asked_runS {α : Type} (p : OracleComp HashSpec α) {f : Nat → Answer} {h : Hash}
    (hh : ∀ (i : Nat) (q : Query), (runS f p 0).2[i]? = some q → h q = f i) :
    asked h p = (runS f p 0).2 :=
  (eval_runS_aux p 0 fun j q hj => by simpa using hh j q hj).2

theorem hash_of_stream {α : Type} {f : Nat → Answer} (p : OracleComp HashSpec α) :
    ∀ (i : Nat) (S : Query → Option Answer),
      (∀ h : Hash, (∀ q a, S q = some a → h q = a) →
        (asked h p).Nodup ∧ ∀ q ∈ asked h p, S q = none) →
      ∃ h : Hash, (∀ q a, S q = some a → h q = a) ∧
        evalWithAnswerFn h p = (runS f p i).1 ∧ asked h p = (runS f p i).2 ∧
        (∀ j q, (runS f p i).2[j]? = some q → h q = f (i + j)) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i S _
    exact ⟨fun q => (S q).getD 0, fun q a h => by change (S q).getD 0 = a; rw [h]; rfl, rfl, rfl, fun _ _ h => by cases h⟩
  | query_bind q k ih =>
    intro i S hS
    have step : ∀ h : Hash,
        asked h ((liftM (HashSpec.query q) : OracleComp HashSpec Answer) >>= k) =
          q :: asked h (k (h q)) := fun h => asked_bind h (hQuery q) k
    have h0 : S q = none := by
      let h0 : Hash := fun q => (S q).getD 0
      exact (hS h0 fun q a e => by change (S q).getD 0 = a; rw [e]; rfl).2 q (by erw [step]; exact List.mem_cons_self)
    classical
    obtain ⟨h, h1, h2, h3, h4⟩ := ih (f i) (i + 1) (fun x => if x = q then some (f i) else S x)
      fun h hh => by
        have e : h q = f i := hh q (f i) (if_pos rfl)
        have h' := hS h fun x a hx => hh x a (by
          rw [if_neg fun ex => by rw [ex, h0] at hx; cases hx]; exact hx)
        erw [step] at h'
        rw [e, List.nodup_cons] at h'
        exact ⟨h'.1.2, fun x hx => by
          rw [if_neg fun ex : x = q => h'.1.1 (ex ▸ hx)]
          exact h'.2 x (List.mem_cons_of_mem _ hx)⟩
    have ehq : h q = f i := h1 q (f i) (if_pos rfl)
    refine ⟨h, fun x a hx => h1 x a (by
      rw [if_neg fun ex => by rw [ex, h0] at hx; cases hx]; exact hx), ?_, ?_, ?_⟩
    · change evalWithAnswerFn h (k (h q)) = _
      rw [ehq, runS_query]; exact h2
    · erw [step, runS_query]
      rw [ehq, h3]
    · intro j q' hj
      rw [runS_query] at hj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj; simpa using ehq
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        have := h4 j q' hj
        rwa [show i + (j + 1) = i + 1 + j by omega]

theorem stream_from_nodup {α : Type} (p : OracleComp HashSpec α) (f : Nat → Answer)
    (hnd : ∀ h : Hash, (asked h p).Nodup) :
    ∃ h : Hash, evalWithAnswerFn h p = (runS f p 0).1 ∧ asked h p = (runS f p 0).2 ∧
      ∀ j q, (runS f p 0).2[j]? = some q → h q = f j := by
  obtain ⟨h, _, h1, h2, h3⟩ := hash_of_stream (f := f) p 0 (fun _ => none) fun h _ => ⟨hnd h, fun _ _ => rfl⟩
  exact ⟨h, h1, h2, fun j q hj => by simpa using h3 j q hj⟩

/-! ### `Sim` and `Like` on `runS` -/

def Sim {α : Type} (p p' : OracleComp HashSpec α) : Prop :=
  ∀ f i, (runS f p i).1 = (runS f p' i).1 ∧ (runS f p i).2.length = (runS f p' i).2.length

theorem Sim.rfl' {α : Type} (p : OracleComp HashSpec α) : Sim p p := fun _ _ => ⟨rfl, rfl⟩

theorem Sim.bind {α β : Type} {p p' : OracleComp HashSpec α} {g g' : α → OracleComp HashSpec β}
    (h : Sim p p') (hg : ∀ a, Sim (g a) (g' a)) : Sim (p >>= g) (p' >>= g') := fun f i => by
  obtain ⟨h1, h2⟩ := h f i
  simp only [runS_bind, h1, h2, List.length_append]
  obtain ⟨h3, h4⟩ := hg (runS f p' i).1 f (i + (runS f p' i).2.length)
  exact ⟨h3, by rw [h4]⟩

theorem Sim.query (q q' : Query) : Sim (hQuery q) (hQuery q') := fun _ _ => ⟨rfl, rfl⟩

def Like {α : Type} (R : Query → Query → Prop) (p p' : OracleComp HashSpec α) : Prop :=
  ∀ f i, (runS f p i).1 = (runS f p' i).1 ∧ List.Forall₂ R (runS f p i).2 (runS f p' i).2

theorem Like.sim {α : Type} {R : Query → Query → Prop} {p p' : OracleComp HashSpec α}
    (h : Like R p p') : Sim p p' := fun f i => ⟨(h f i).1, (h f i).2.length_eq⟩

theorem Like.pure {α : Type} {R : Query → Query → Prop} (a : α) :
    Like R (pure a : OracleComp HashSpec α) (pure a) := fun _ _ => ⟨rfl, .nil⟩

theorem Like.bind {α β : Type} {R : Query → Query → Prop} {p p' : OracleComp HashSpec α}
    {g g' : α → OracleComp HashSpec β} (h : Like R p p') (hg : ∀ a, Like R (g a) (g' a)) :
    Like R (p >>= g) (p' >>= g') := fun f i => by
  obtain ⟨h1, h2⟩ := h f i
  rw [runS_bind, runS_bind, ← h1, ← h2.length_eq]
  exact ⟨(hg _ f _).1, List.rel_append h2 (hg _ f _).2⟩

theorem Like.query {R : Query → Query → Prop} {q q' : Query} (h : R q q') :
    Like R (hQuery q) (hQuery q') := fun _ _ => ⟨rfl, .cons h .nil⟩

theorem fill_like {R : Query → Query → Prop} (b : Nat)
    {nl nl' nr nr' : St → OracleComp HashSpec (Option VT × St)}
    (hl : ∀ s, Like R (nl s) (nl' s)) (hr : ∀ s, Like R (nr s) (nr' s)) :
    ∀ fuel h, Like R (fillM b nl nr fuel h) (fillM b nl' nr' fuel h)
  | 0, h => .pure _
  | fuel + 1, h => by
    unfold fillM
    split_ifs
    · exact .pure _
    · refine (hl _).bind fun ⟨x, l'⟩ => ?_
      cases x
      exacts [.pure _, fill_like b hl hr fuel _]
    · refine (hr _).bind fun ⟨x, r'⟩ => ?_
      cases x
      exacts [.pure _, fill_like b hl hr fuel _]

theorem forL_like {α β : Type} {R : Query → Query → Prop}
    {f f' : α → OracleComp HashSpec β} (hf : ∀ a, Like R (f a) (f' a)) :
    ∀ xs, Like R (forL f xs) (forL f' xs)
  | [] => .pure []
  | a :: as => (hf a).bind fun b => (forL_like hf as).bind fun bs => .pure (b :: bs)

/-- Relation for changing only the leaf inputs `lv` while keeping `ask` fixed. -/
def LvRel (ask : Nat → Nat → Nat → Node → Node → Query) (lv lv' : Nat → Nat → Node × Node)
    (q q' : Query) : Prop :=
  (∃ k i n, q = ask k i n (lv k i).1 (lv k i).2 ∧ q' = ask k i n (lv' k i).1 (lv' k i).2) ∨
  q = q'

theorem next_like (ask : Nat → Nat → Nat → Node → Node → Query) (lv lv' : Nat → Nat → Node × Node) :
    ∀ (t : Tr) (k i : Nat) (s : St),
      Like (LvRel ask lv lv') (nextM ⟨ask, lv⟩ t k i s) (nextM ⟨ask, lv'⟩ t k i s)
  | .tip r, k, i, .tip seen => by
    unfold nextM
    split_ifs
    · exact (Like.query (.inl ⟨k, i, seen.length, rfl, rfl⟩)).bind fun _ => .pure _
    · exact .pure _
  | .join b n tl tr, k, i, .join seen l r xs ys q => by
    unfold nextM
    split_ifs
    · refine (fill_like b (next_like ask lv lv' tl _ _) (next_like ask lv lv' tr _ _) _ _).bind fun ⟨ok, h⟩ => ?_
      dsimp only
      split
      · exact (Like.query (.inr rfl)).bind fun _ => .pure _
      · exact .pure _
    · exact .pure _
  | .tip _, _, _, .join .. => .pure _
  | .join .., _, _, .tip _ => .pure _

theorem add_like (ask : Nat → Nat → Nat → Node → Node → Query) (lv lv' : Nat → Nat → Node × Node)
    (k i : Nat) : ∀ ps m, Like (LvRel ask lv lv') (addM ⟨ask, lv⟩ k i ps m) (addM ⟨ask, lv'⟩ k i ps m)
  | [], _ => .pure _
  | p :: ps, m => by
    unfold addM
    split_ifs
    · exact add_like ask lv lv' k i ps m
    · exact (Like.query (.inr rfl)).bind fun _ => add_like ask lv lv' k i ps _

theorem batch_like (ask : Nat → Nat → Nat → Node → Node → Query) (lv lv' : Nat → Nat → Node × Node) :
    ∀ (t : Tr) (k i : Nat) (s : St),
      Like (LvRel ask lv lv') (batchM ⟨ask, lv⟩ t k i s) (batchM ⟨ask, lv'⟩ t k i s)
  | .tip r, k, i, .tip seen => by
    unfold batchM
    refine (forL_like (fun n => (Like.query (.inl ⟨k, i, n, rfl, rfl⟩)).bind fun _ => .pure _) _).bind fun _ => .pure _
  | .join b n tl tr, k, i, .join seen l r _ _ _ => by
    unfold batchM
    exact (batch_like ask lv lv' tl _ _ l).bind fun _ =>
      (batch_like ask lv lv' tr _ _ r).bind fun _ =>
      (add_like ask lv lv' k i _ seen).bind fun _ => .pure _
  | .tip _, _, _, .join .. => .pure _
  | .join .., _, _, .tip _ => .pure _

theorem searchM_like (ask : Nat → Nat → Nat → Node → Node → Query)
    (lv lv' : Nat → Nat → Node × Node) (t : Tr) (k : Nat) :
    Like (LvRel ask lv lv') (searchM ⟨ask, lv⟩ t k) (searchM ⟨ask, lv'⟩ t k) := by
  cases t with
  | tip _ => exact .pure none
  | join b n tl tr =>
    unfold searchM
    refine (fill_like b (next_like ask lv lv' tl _ _) (next_like ask lv lv' tr _ _) _ _).bind fun ⟨_, h⟩ => ?_
    dsimp only
    cases h.q with
    | cons p _ => exact .pure (some p)
    | nil =>
      exact (batch_like ask lv lv' tl _ _ h.l).bind fun _ =>
        (batch_like ask lv lv' tr _ _ h.r).bind fun _ => .pure _

theorem lastM_like (ask : Nat → Nat → Nat → Node → Node → Query)
    (lv lv' : Nat → Nat → Node × Node) (A : Judge) (k : Nat) :
    ∀ j ps, Like (LvRel ask lv lv') (lastM ⟨ask, lv⟩ A k j ps) (lastM ⟨ask, lv'⟩ A k j ps)
  | _, [] => .pure none
  | j, p :: ps => by
    unfold lastM
    refine (Like.query (.inr rfl)).bind fun a => ?_
    split_ifs
    · exact .pure (some p)
    · exact .pure none
    · exact lastM_like ask lv lv' A k _ ps

theorem restU_like (ask : Nat → Nat → Nat → Node → Node → Query)
    (lv lv' : Nat → Nat → Node × Node) (A : Judge) (b n : Nat) (tl tr : Tr) (k j : Nat) (h : Half) :
    Like (LvRel ask lv lv') (restU ⟨ask, lv⟩ A b n tl tr k j h) (restU ⟨ask, lv'⟩ A b n tl tr k j h) := by
  unfold restU
  split_ifs
  · exact (batch_like ask lv lv' tl _ _ h.l).bind fun _ =>
      (batch_like ask lv lv' tr _ _ h.r).bind fun _ => lastM_like ask lv lv' A k j _
  · exact .pure none

theorem tryM_like (ask : Nat → Nat → Nat → Node → Node → Query)
    (lv lv' : Nat → Nat → Node × Node) (A : Judge) (b N : Nat) (tl tr : Tr) (k : Nat) :
    ∀ n j H, Like (LvRel ask lv lv')
      (S2769.tryM ⟨ask, lv⟩ A (restU ⟨ask, lv⟩ A b N tl tr k) b tl tr k n j H)
      (S2769.tryM ⟨ask, lv'⟩ A (restU ⟨ask, lv'⟩ A b N tl tr k) b tl tr k n j H)
  | 0, _, _ => .pure none
  | n + 1, j, H => by
    unfold S2769.tryM
    refine (fill_like b (next_like ask lv lv' tl _ _) (next_like ask lv lv' tr _ _) _ _).bind fun x => ?_
    dsimp only
    cases x.2.q with
    | nil => exact restU_like ask lv lv' A b N tl tr k j x.2
    | cons p q =>
      refine (Like.query (.inr rfl)).bind fun a => ?_
      split_ifs
      · exact .pure (some p)
      · exact .pure none
      · exact tryM_like ask lv lv' A b N tl tr k n _ _

theorem fullU_like (ask : Nat → Nat → Nat → Node → Node → Query)
    (lv lv' : Nat → Nat → Node × Node) (A : Judge) (t : Tr) (k : Nat) :
    Like (LvRel ask lv lv') (fullU ⟨ask, lv⟩ A t k) (fullU ⟨ask, lv'⟩ A t k) := by
  cases t with
  | tip _ => exact .pure none
  | join b n tl tr => exact tryM_like ask lv lv' A b n tl tr k n _ _

theorem searchSkipM_sim {β : Type} (inp inp' : Nat → Query) (dec : Answer → Option β) (ok : β → Bool) :
    ∀ fuel ctr k, Sim (searchSkipM inp dec ok fuel ctr k) (searchSkipM inp' dec ok fuel ctr k)
  | 0, _, _ => Sim.rfl' _
  | fuel + 1, ctr, k => by
    unfold searchSkipM
    refine (Sim.query _ _).bind fun ans => ?_
    cases dec ans with
    | none => exact searchSkipM_sim inp inp' dec ok fuel (ctr + 1) k
    | some v =>
      dsimp only
      split_ifs
      · exact Sim.rfl' _
      · cases k with
        | zero => exact Sim.rfl' _
        | succ k' => exact searchSkipM_sim inp inp' dec ok fuel (ctr + 1) k'

theorem searchSkipM_runS {β : Type} (f : Nat → Answer) (inp : Nat → Query)
    (dec : Answer → Option β) (ok : β → Bool) :
    ∀ fuel ctr k i,
      (runS f (searchSkipM inp dec ok fuel ctr k) i).2.length ≤ fuel ∧
      ∀ j, j < (runS f (searchSkipM inp dec ok fuel ctr k) i).2.length →
        (runS f (searchSkipM inp dec ok fuel ctr k) i).2[j]? = some (inp (ctr + j)) := by
  intro fuel
  induction fuel with
  | zero => intro ctr k i; simp [searchSkipM]
  | succ fuel ih =>
    intro ctr k i
    unfold searchSkipM
    rw [runS_bind, runS_hQuery]
    dsimp only [List.length_singleton, List.singleton_append]
    cases hdec : dec (f i) with
    | none =>
      obtain ⟨hl, hg⟩ := ih (ctr + 1) k (i + 1)
      refine ⟨Nat.succ_le_succ hl, fun j hj => ?_⟩
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.getElem?_cons_succ]
        rw [hg j (by simp only [List.length_cons] at hj; omega)]
        congr 2; omega
    | some v =>
      dsimp only
      split_ifs
      · refine ⟨Nat.succ_le_succ (Nat.zero_le _), fun j hj => ?_⟩
        rw [runS_pure] at hj ⊢
        cases j with
        | zero => simp
        | succ j => simp at hj
      · cases k with
        | zero =>
          refine ⟨Nat.succ_le_succ (Nat.zero_le _), fun j hj => ?_⟩
          rw [runS_pure] at hj ⊢
          cases j with
          | zero => simp
          | succ j => simp at hj
        | succ k' =>
          obtain ⟨hl, hg⟩ := ih (ctr + 1) k' (i + 1)
          refine ⟨Nat.succ_le_succ hl, fun j hj => ?_⟩
          cases j with
          | zero => simp
          | succ j =>
            simp only [List.getElem?_cons_succ]
            rw [hg j (by simp only [List.length_cons] at hj; omega)]
            congr 2; omega

theorem searchSkipM_rejected {β : Type} (h : Hash) (inp : Nat → Query)
    (dec : Answer → Option β) (ok : β → Bool) :
    ∀ fuel ctr k,
      ∀ j, j < (asked h (searchSkipM inp dec ok fuel ctr k)).length →
        (∀ c v, evalWithAnswerFn h (searchSkipM inp dec ok fuel ctr k) = some (c, v) →
          ctr + j ≠ c) →
        ∀ v, dec (h (inp (ctr + j))) = some v → ok v = false := by
  intro fuel
  induction fuel with
  | zero => intro ctr k j hj; simp [searchSkipM, asked_pure] at hj
  | succ fuel ih =>
    intro ctr k j hj hne v hv
    unfold searchSkipM at hj hne
    rw [asked_bind, asked_hQuery, evalWithAnswerFn_hQuery, List.singleton_append] at hj
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hne
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hv hne
      rw [hv] at hne; dsimp only at hne
      by_cases hok : ok v = true
      · exfalso
        rw [if_pos hok, evalWithAnswerFn_pure] at hne
        exact hne ctr v rfl rfl
      · exact Bool.eq_false_iff.2 hok
    | succ j =>
      cases hdec : dec (h (inp ctr)) with
      | none =>
        rw [hdec] at hj hne; dsimp only at hj hne
        simp only [List.length_cons] at hj
        exact ih (ctr + 1) k j (by omega)
          (fun c v' he => by rw [show ctr + 1 + j = ctr + (j + 1) by omega]; exact hne c v' he)
          v (by rwa [show ctr + 1 + j = ctr + (j + 1) by omega])
      | some w =>
        rw [hdec] at hj hne; dsimp only at hj hne
        by_cases hok : ok w = true
        · rw [if_pos hok, asked_pure] at hj; simp at hj
        · rw [if_neg hok] at hj hne
          cases k with
          | zero => rw [asked_pure] at hj; simp at hj
          | succ k' =>
            simp only [List.length_cons] at hj
            exact ih (ctr + 1) k' j (by omega)
              (fun c v' he => by rw [show ctr + 1 + j = ctr + (j + 1) by omega]; exact hne c v' he)
              v (by rwa [show ctr + 1 + j = ctr + (j + 1) by omega])

/-! ### Multi-stream execution `runS2` and `runS_eq_runS2` -/

def runS2 {α : Type} (pred : Query → Bool) (fT fF : Nat → Answer) :
    OracleComp HashSpec α → Nat → Nat → α × List Query
  | .pure a, _, _ => (a, [])
  | .queryBind q k, i, j =>
    if pred q then
      let r := runS2 pred fT fF (k (fT i)) (i + 1) j
      (r.1, q :: r.2)
    else
      let r := runS2 pred fT fF (k (fF j)) i (j + 1)
      (r.1, q :: r.2)

@[simp] theorem runS2_pure {α : Type} (pred : Query → Bool) (fT fF : Nat → Answer)
    (a : α) (i j : Nat) : runS2 pred fT fF (pure a) i j = (a, []) := rfl

theorem runS2_query {α : Type} (pred : Query → Bool) (fT fF : Nat → Answer) (q : Query)
    (k : Answer → OracleComp HashSpec α) (i j : Nat) :
    runS2 pred fT fF ((liftM (HashSpec.query q) : OracleComp HashSpec Answer) >>= k) i j =
      if pred q then
        ((runS2 pred fT fF (k (fT i)) (i + 1) j).1, q :: (runS2 pred fT fF (k (fT i)) (i + 1) j).2)
      else
        ((runS2 pred fT fF (k (fF j)) i (j + 1)).1, q :: (runS2 pred fT fF (k (fF j)) i (j + 1)).2) := rfl

inductive Fits2 (pred : Query → Bool) : ∀ {α : Type}, OracleComp HashSpec α → Nat → Nat → Prop
  | pure {α : Type} (a : α) (n1 n2 : Nat) : Fits2 pred (pure a) n1 n2
  | queryT {α : Type} {q : Query} {k : Answer → OracleComp HashSpec α} {n1 n2 : Nat}
      (hq : pred q = true) (hk : ∀ a, Fits2 pred (k a) n1 n2) :
      Fits2 pred ((liftM (HashSpec.query q) : OracleComp HashSpec Answer) >>= k) (n1 + 1) n2
  | queryF {α : Type} {q : Query} {k : Answer → OracleComp HashSpec α} {n1 n2 : Nat}
      (hq : pred q = false) (hk : ∀ a, Fits2 pred (k a) n1 n2) :
      Fits2 pred ((liftM (HashSpec.query q) : OracleComp HashSpec Answer) >>= k) n1 (n2 + 1)

theorem fits2_of_counts {α : Type} (pred : Query → Bool) (p : OracleComp HashSpec α) :
    ∀ n1 n2,
      (∀ f, ((runS f p 0).2.filter pred).length ≤ n1 ∧
            ((runS f p 0).2.filter (fun q => !pred q)).length ≤ n2) →
      Fits2 pred p n1 n2 := by
  induction p using OracleComp.inductionOn with
  | pure a => intro n1 n2 _; exact .pure a n1 n2
  | query_bind q k ih =>
    intro n1 n2 hc
    cases hq : pred q with
    | true =>
      have h1 : 1 ≤ n1 := by
        have := (hc (fun _ => 0)).1
        rw [runS_query, List.filter_cons] at this
        simp only [hq, ↓reduceIte, List.length_cons] at this; omega
      obtain ⟨n1', rfl⟩ : ∃ m, n1 = m + 1 := ⟨n1 - 1, by omega⟩
      refine .queryT hq fun a => ih a n1' n2 fun f => ?_
      let f' : Nat → Answer := fun i => match i with | 0 => a | j + 1 => f j
      have h' := hc f'
      have hs : runS f' (k a) 1 = runS f (k a) 0 := by
        simpa [f'] using runS_shift f' (k a) 0 1
      rw [runS_query, show f' 0 = a from rfl, hs] at h'
      simp only [List.filter_cons, hq, Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.length_cons] at h'
      exact ⟨by omega, h'.2⟩
    | false =>
      have h2 : 1 ≤ n2 := by
        have := (hc (fun _ => 0)).2
        rw [runS_query, List.filter_cons] at this
        simp only [hq, Bool.not_false, ↓reduceIte, List.length_cons] at this; omega
      obtain ⟨n2', rfl⟩ : ∃ m, n2 = m + 1 := ⟨n2 - 1, by omega⟩
      refine .queryF hq fun a => ih a n1 n2' fun f => ?_
      let f' : Nat → Answer := fun i => match i with | 0 => a | j + 1 => f j
      have h' := hc f'
      have hs : runS f' (k a) 1 = runS f (k a) 0 := by
        simpa [f'] using runS_shift f' (k a) 0 1
      rw [runS_query, show f' 0 = a from rfl, hs] at h'
      simp only [List.filter_cons, hq, Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.length_cons] at h'
      exact ⟨h'.1, by omega⟩

def extFin {n : Nat} (f : Fin n → Answer) (i : Nat) : Answer :=
  if h : i < n then f ⟨i, h⟩ else 0

def consFinEquiv (n : Nat) : (Answer × (Fin n → Answer)) ≃ (Fin (n + 1) → Answer) where
  toFun x i := Fin.cases x.1 x.2 i
  invFun f := (f 0, fun j => f j.succ)
  left_inv _ := Prod.ext rfl (funext fun _ => rfl)
  right_inv _ := funext fun i => Fin.cases rfl (fun _ => rfl) i

theorem extFin_cons_zero {n : Nat} (a : Answer) (f : Fin n → Answer) :
    extFin (consFinEquiv n (a, f)) 0 = a := by
  simp [extFin, consFinEquiv]

theorem extFin_cons_succ {n : Nat} (a : Answer) (f : Fin n → Answer) (j : Nat) :
    extFin (consFinEquiv n (a, f)) (j + 1) = extFin f j := by
  unfold extFin
  by_cases hj : j < n
  · rw [dif_pos (Nat.succ_lt_succ hj), dif_pos hj]; rfl
  · rw [dif_neg (by omega), dif_neg hj]

theorem runS_cons {α : Type} {n : Nat} (a : Answer) (f : Fin n → Answer)
    (p : OracleComp HashSpec α) :
    runS (extFin (consFinEquiv n (a, f))) p 1 = runS (extFin f) p 0 := by
  have h := runS_shift (extFin (consFinEquiv n (a, f))) p 0 1
  rw [Nat.zero_add] at h
  rw [h]
  congr 1; funext j; exact extFin_cons_succ a f j

theorem runS2_shift_left {α : Type} (pred : Query → Bool) (fT fF : Nat → Answer)
    (p : OracleComp HashSpec α) :
    ∀ i j d, runS2 pred fT fF p (i + d) j = runS2 pred (fun m => fT (m + d)) fF p i j := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i j d; rfl
  | query_bind q k ih =>
    intro i j d
    rw [runS2_query, runS2_query]
    cases hq : pred q with
    | true =>
      simp only [↓reduceIte, show i + d + 1 = i + 1 + d by omega]
      rw [ih (fT (i + d)) (i + 1) j d]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (fF j) i (j + 1) d]

theorem runS2_shift_right {α : Type} (pred : Query → Bool) (fT fF : Nat → Answer)
    (p : OracleComp HashSpec α) :
    ∀ i j d, runS2 pred fT fF p i (j + d) = runS2 pred fT (fun m => fF (m + d)) p i j := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i j d; rfl
  | query_bind q k ih =>
    intro i j d
    rw [runS2_query, runS2_query]
    cases hq : pred q with
    | true =>
      simp only [↓reduceIte]
      rw [ih (fT i) (i + 1) j d]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, show j + d + 1 = j + 1 + d by omega]
      rw [ih (fF (j + d)) i (j + 1) d]

noncomputable local instance finArrSampler (n : Nat) : SampleableType (Fin n → Answer) :=
  SampleableType.ofFintype (Fin n → Answer)

theorem runS_eq_runS2 {α : Type} (pred : Query → Bool) {p : OracleComp HashSpec α} {n1 n2 : Nat}
    (hf : Fits2 pred p n1 n2) (F : α × List Query → ℝ≥0∞) :
    expectedValue ($ᵗ (Fin (n1 + n2) → Answer)) (fun f => F (runS (extFin f) p 0)) =
    expectedValue ($ᵗ (Fin n1 → Answer)) fun f1 =>
      expectedValue ($ᵗ (Fin n2 → Answer)) fun f2 =>
        F (runS2 pred (extFin f1) (extFin f2) p 0 0) := by
  induction hf generalizing F with
  | pure a n1 n2 =>
    simp only [runS_pure, runS2_pure]
    rw [Bgs4.Ext2899.R97.ev_const, Bgs4.Ext2899.R97.ev_const, Bgs4.Ext2899.R97.ev_const]
  | @queryT q k n1 n2 hq _ ih =>
    let ecast : Fin (n1 + 1 + n2) ≃ Fin ((n1 + n2) + 1) :=
      finCongr (by omega)
    let eqv : (Fin ((n1 + n2) + 1) → Answer) ≃ (Fin (n1 + 1 + n2) → Answer) :=
      Equiv.arrowCongr ecast.symm (Equiv.refl Answer)
    have hL : expectedValue ($ᵗ (Fin (n1 + 1 + n2) → Answer))
        (fun f => F (runS (extFin f) ((liftM (HashSpec.query q) : OracleComp HashSpec Answer) >>= k) 0)) =
      expectedValue ($ᵗ Answer) fun a =>
        expectedValue ($ᵗ (Fin (n1 + n2) → Answer)) fun f =>
          F ((runS (extFin f) (k a) 0).1, q :: (runS (extFin f) (k a) 0).2) := by
      rw [← ev_equiv eqv, ← ev_equiv (consFinEquiv (n1 + n2)), ev_prod]
      refine expectedValue_congr_of_support fun a _ =>
        expectedValue_congr_of_support fun f _ => ?_
      have hext : extFin (eqv (consFinEquiv (n1 + n2) (a, f))) = extFin (consFinEquiv (n1 + n2) (a, f)) := by
        funext i; unfold extFin eqv ecast
        by_cases hi : i < n1 + 1 + n2
        · rw [dif_pos hi, dif_pos (by omega)]; rfl
        · rw [dif_neg hi, dif_neg (by omega)]
      rw [hext, runS_query, extFin_cons_zero, runS_cons]
    have hR : expectedValue ($ᵗ (Fin (n1 + 1) → Answer)) (fun f1 =>
        expectedValue ($ᵗ (Fin n2 → Answer)) fun f2 =>
          F (runS2 pred (extFin f1) (extFin f2) ((liftM (HashSpec.query q) : OracleComp HashSpec Answer) >>= k) 0 0)) =
      expectedValue ($ᵗ Answer) fun a =>
        expectedValue ($ᵗ (Fin n1 → Answer)) fun f1 =>
          expectedValue ($ᵗ (Fin n2 → Answer)) fun f2 =>
            F ((runS2 pred (extFin f1) (extFin f2) (k a) 0 0).1, q :: (runS2 pred (extFin f1) (extFin f2) (k a) 0 0).2) := by
      rw [← ev_equiv (consFinEquiv n1), ev_prod]
      refine expectedValue_congr_of_support fun a _ =>
        expectedValue_congr_of_support fun f1 _ =>
        expectedValue_congr_of_support fun f2 _ => ?_
      rw [runS2_query, if_pos hq, extFin_cons_zero]
      have hsh := runS2_shift_left pred (extFin (consFinEquiv n1 (a, f1))) (extFin f2) (k a) 0 0 1
      rw [Nat.zero_add] at hsh
      rw [hsh, show (fun m => extFin (consFinEquiv n1 (a, f1)) (m + 1)) = extFin f1 from funext (extFin_cons_succ a f1)]
    rw [hL, hR]
    exact expectedValue_congr_of_support fun a _ =>
      ih a (fun r => F (r.1, q :: r.2))
  | @queryF q k n1 n2 hq _ ih =>
    let ecast : Fin (n1 + (n2 + 1)) ≃ Fin ((n1 + n2) + 1) :=
      finCongr (by omega)
    let eqv : (Fin ((n1 + n2) + 1) → Answer) ≃ (Fin (n1 + (n2 + 1)) → Answer) :=
      Equiv.arrowCongr ecast.symm (Equiv.refl Answer)
    have hL : expectedValue ($ᵗ (Fin (n1 + (n2 + 1)) → Answer))
        (fun f => F (runS (extFin f) ((liftM (HashSpec.query q) : OracleComp HashSpec Answer) >>= k) 0)) =
      expectedValue ($ᵗ Answer) fun a =>
        expectedValue ($ᵗ (Fin (n1 + n2) → Answer)) fun f =>
          F ((runS (extFin f) (k a) 0).1, q :: (runS (extFin f) (k a) 0).2) := by
      rw [← ev_equiv eqv, ← ev_equiv (consFinEquiv (n1 + n2)), ev_prod]
      refine expectedValue_congr_of_support fun a _ =>
        expectedValue_congr_of_support fun f _ => ?_
      have hext : extFin (eqv (consFinEquiv (n1 + n2) (a, f))) = extFin (consFinEquiv (n1 + n2) (a, f)) := by
        funext i; unfold extFin eqv ecast
        by_cases hi : i < n1 + (n2 + 1)
        · rw [dif_pos hi, dif_pos (by omega)]; rfl
        · rw [dif_neg hi, dif_neg (by omega)]
      rw [hext, runS_query, extFin_cons_zero, runS_cons]
    have hR : expectedValue ($ᵗ (Fin n1 → Answer)) (fun f1 =>
        expectedValue ($ᵗ (Fin (n2 + 1) → Answer)) fun f2 =>
          F (runS2 pred (extFin f1) (extFin f2) ((liftM (HashSpec.query q) : OracleComp HashSpec Answer) >>= k) 0 0)) =
      expectedValue ($ᵗ Answer) fun a =>
        expectedValue ($ᵗ (Fin n1 → Answer)) fun f1 =>
          expectedValue ($ᵗ (Fin n2 → Answer)) fun f2 =>
            F ((runS2 pred (extFin f1) (extFin f2) (k a) 0 0).1, q :: (runS2 pred (extFin f1) (extFin f2) (k a) 0 0).2) := by
      have s1 : ∀ f1 : Fin n1 → Answer,
          expectedValue ($ᵗ (Fin (n2 + 1) → Answer)) (fun f2 =>
            F (runS2 pred (extFin f1) (extFin f2) ((liftM (HashSpec.query q) : OracleComp HashSpec Answer) >>= k) 0 0)) =
          expectedValue ($ᵗ Answer) fun a =>
            expectedValue ($ᵗ (Fin n2 → Answer)) fun f2 =>
              F ((runS2 pred (extFin f1) (extFin f2) (k a) 0 0).1, q :: (runS2 pred (extFin f1) (extFin f2) (k a) 0 0).2) := fun f1 => by
        rw [← ev_equiv (consFinEquiv n2), ev_prod]
        refine expectedValue_congr_of_support fun a _ =>
          expectedValue_congr_of_support fun f2 _ => ?_
        rw [runS2_query, if_neg (by simp [hq]), extFin_cons_zero]
        have hsh := runS2_shift_right pred (extFin f1) (extFin (consFinEquiv n2 (a, f2))) (k a) 0 0 1
        rw [Nat.zero_add] at hsh
        rw [hsh, show (fun m => extFin (consFinEquiv n2 (a, f2)) (m + 1)) = extFin f2 from funext (extFin_cons_succ a f2)]
      simp_rw [s1]
      rw [ev_swap]
    rw [hL, hR]
    exact expectedValue_congr_of_support fun a _ =>
      ih a (fun r => F (r.1, q :: r.2))

/-! ### `fullU` log, cap, nodup, twin, and rejected root offers -/

section FullU
variable (h : Hash) (c : Ctx) (A : Judge)

theorem lastM_log (k : Nat) : ∀ (ps : List (VT × VT)) (j : Nat),
    ∃ qs : List (VT × VT), qs <+: ps ∧
      asked h (lastM c A k j ps) = qs.map (fun p => c.ask k 0 0 p.1.val p.2.val) ∧
      (∀ p, evalWithAnswerFn h (lastM c A k j ps) = some p → p ∈ qs ∧ A.ok (h (c.ask k 0 0 p.1.val p.2.val)) = true) ∧
      (∀ p ∈ qs, evalWithAnswerFn h (lastM c A k j ps) ≠ some p → A.ok (h (c.ask k 0 0 p.1.val p.2.val)) = false)
  | [], _ => ⟨[], List.nil_prefix, rfl, (fun _ e => by cases e), (fun _ h => by cases h)⟩
  | p :: ps, j => by
    rw [lastM, asked_bind, asked_hQuery, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, List.singleton_append]
    by_cases ha : A.ok (h (c.ask k 0 0 p.1.val p.2.val)) = true
    · rw [if_pos ha, asked_pure, evalWithAnswerFn_pure]
      refine ⟨[p], List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩, rfl, ?_, ?_⟩
      · intro p' he; cases Option.some.inj he; exact ⟨List.mem_cons_self, ha⟩
      · intro p' hp' hne; rcases List.mem_singleton.1 hp' with rfl; exact absurd rfl hne
    · have haf : A.ok (h (c.ask k 0 0 p.1.val p.2.val)) = false := Bool.eq_false_iff.2 ha
      rw [if_neg ha]
      by_cases hs : A.stop j (h (c.ask k 0 0 p.1.val p.2.val)) = true
      · rw [if_pos hs, asked_pure, evalWithAnswerFn_pure]
        refine ⟨[p], List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩, rfl, (fun _ e => by cases e), ?_⟩
        intro p' hp' _; rcases List.mem_singleton.1 hp' with rfl; exact haf
      · rw [if_neg hs]
        obtain ⟨qs, hpre, hask, hsome, hrej⟩ := lastM_log k ps (A.left j (h (c.ask k 0 0 p.1.val p.2.val)))
        refine ⟨p :: qs, List.cons_prefix_cons.2 ⟨rfl, hpre⟩, by rw [hask]; rfl, ?_, ?_⟩
        · intro p' he
          obtain ⟨hm, hok⟩ := hsome p' he
          exact ⟨List.mem_cons_of_mem _ hm, hok⟩
        · intro p' hp' hne
          rcases List.mem_cons.1 hp' with rfl | hp'
          · exact haf
          · exact hrej p' hp' hne

private theorem lt_init_qs : ∀ t k i, (lt (St.init t)).qs c k i = []
  | .tip _, _, _ => rfl
  | .join _ _ l r, k, i => by simp [St.init, lt, Lt.qs, lt_init_qs l, lt_init_qs r]

private theorem pre_qs_sub {t : Tr} {k i : Nat} {s : St} (hp : Pre h c t k i s) :
    (∀ q ∈ (lt s).qs c k i, q ∈ (Lx h c t k i).qs c k i) ∧
    ((lt s).qs c k i).length ≤ t.hardAt ∧
    (AskInjAt c t k i → Fits t k → ((lt s).qs c k i).Nodup) := by
  have hperm := (batch_spec h c t k i s hp).2.2.2
  have hfit := fit_Lx h c t k i
  refine ⟨fun q hq => hperm.mem_iff.1 (List.mem_append_right _ hq), ?_, fun hi hf => ?_⟩
  · have hl := hperm.length_eq
    simp only [List.length_append, Lt.length_qs] at hl
    have := hfit.sz
    have hlen : ((lt s).qs c k i).length = (lt s).sz := Lt.length_qs ..
    omega
  · exact (List.nodup_append.1 (hperm.nodup_iff.2 (hfit.nodup _ _ hi hf))).2.1

private theorem uv_nodup : ∀ (t : Tr) (k i : Nat), (UV h c t k i).Nodup
  | .tip r, k, i => by
    unfold UV lon
    rw [List.nodup_iff_count_le_one]
    intro a
    by_cases ha : a ∈ (E h c (.tip r) k i).filter fun v => (E h c (.tip r) k i).count v == 1
    · have h1 := beq_iff_eq.1 (List.mem_filter.1 ha).2
      exact (List.filter_sublist.count_le a).trans h1.le
    · rw [List.count_eq_zero.2 ha]; exact Nat.zero_le _
  | .join b n tl tr, k, i => by
    unfold UV lon
    rw [List.nodup_iff_count_le_one]
    intro a
    set ex := (((D h c b tl tr k i).take n ++ (prs (agree b) (UV h c tl (k - 1) (2 * i)) (UV h c tr (k - 1) (2 * i + 1))).take n).dedup).map (jv h c k i)
    set l := ((prs (agree b) (UV h c tl (k - 1) (2 * i)) (UV h c tr (k - 1) (2 * i + 1))).take n).map (jv h c k i)
    by_cases ha : a ∈ l.filter fun v => ex.count v == 1
    · have h1 : ex.count a = 1 := beq_iff_eq.1 (List.mem_filter.1 ha).2
      have hnd_prs : ((prs (agree b) (UV h c tl (k - 1) (2 * i)) (UV h c tr (k - 1) (2 * i + 1))).take n).Nodup :=
        (prs_nodup _ _ _ (uv_nodup tl _ _) (uv_nodup tr _ _)).sublist (List.take_sublist _ _)
      have hsub : ∀ p ∈ (prs (agree b) (UV h c tl (k - 1) (2 * i)) (UV h c tr (k - 1) (2 * i + 1))).take n,
          p ∈ ((D h c b tl tr k i).take n ++ (prs (agree b) (UV h c tl (k - 1) (2 * i)) (UV h c tr (k - 1) (2 * i + 1))).take n).dedup :=
        fun p hp => List.mem_dedup.2 (List.mem_append_right _ hp)
      have hle : l.count a ≤ ex.count a := by
        rw [List.count_eq_countP, List.countP_map, List.count_eq_countP, List.countP_map]
        rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
        exact (hnd_prs.filter _).length_le_of_subset fun p hp => by
          obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
          exact List.mem_filter.2 ⟨hsub p hp1, hp2⟩
      exact ((List.filter_sublist.count_le a).trans hle).trans h1.le
    · rw [List.count_eq_zero.2 ha]; exact Nat.zero_le _

/-- Weakened log property covering both `Inv`/`Lx` and early twin-stop `Pre` states. -/
def SubLog (t : Tr) (k i : Nat) (qs : List Query) : Prop :=
  (∀ q ∈ qs, q ∈ (Lx h c t k i).qs c k i) ∧
  qs.length ≤ t.hardAt ∧
  (AskInjAt c t k i → Fits t k → qs.Nodup)

theorem fit_subLog {t : Tr} {k i : Nat} {L : Lt} (hf : Fit h c t k i L)
    (hsub : ∀ q ∈ L.qs c k i, q ∈ (Lx h c t k i).qs c k i) :
    SubLog h c t k i (L.qs c k i) :=
  ⟨hsub, by rw [Lt.length_qs]; exact hf.sz, fun hi hfit => hf.nodup _ _ hi hfit⟩

private theorem fillM_mono (b : Nat) (nl nr : St → OracleComp HashSpec (Option VT × St)) :
    ∀ fuel H,
      H.xs <+: (evalWithAnswerFn h (fillM b nl nr fuel H)).2.xs ∧
      H.ys <+: (evalWithAnswerFn h (fillM b nl nr fuel H)).2.ys
  | 0, H => ⟨List.prefix_refl _, List.prefix_refl _⟩
  | fuel + 1, H => by
    unfold fillM
    split_ifs
    · exact ⟨List.prefix_refl _, List.prefix_refl _⟩
    · rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (nl H.l) = r
      rcases r with ⟨_ | x, l'⟩
      · exact ⟨List.prefix_refl _, List.prefix_refl _⟩
      · have ih := fillM_mono b nl nr fuel
          { H with l := l', xs := H.xs ++ [x], q := (H.ys.filter fun y => agree b x.val y.val).map fun y => (x, y) }
        exact ⟨(List.prefix_append H.xs [x]).trans ih.1, ih.2⟩
    · rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (nr H.r) = r
      rcases r with ⟨_ | y, r'⟩
      · exact ⟨List.prefix_refl _, List.prefix_refl _⟩
      · have ih := fillM_mono b nl nr fuel
          { H with r := r', ys := H.ys ++ [y], q := (H.xs.filter fun x => agree b x.val y.val).map fun x => (x, y) }
        exact ⟨ih.1, (List.prefix_append H.ys [y]).trans ih.2⟩

theorem tryM_log {b N : Nat} {tl tr : Tr} {k : Nat} :
    ∀ (n j m s : Nat) (H : Half),
      m + n = N →
      Flt h c b tl tr k 0 m s H →
      (∀ s' < s, (disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s').length ≤ m) →
      ∃ (qsL qsR : List Query) (offs : List (Node × Node)),
        SubLog h c tl (k - 1) 0 qsL ∧ SubLog h c tr (k - 1) 1 qsR ∧
        (asked h (S2769.tryM c A (restU c A b N tl tr k) b tl tr k n j H) ++
            ((lt H.l).qs c (k - 1) 0 ++ (lt H.r).qs c (k - 1) 1)).Perm
          (qsL ++ qsR ++ offs.map (fun p => c.ask k 0 0 p.1 p.2)) ∧
        offs.length ≤ n ∧ offs.Nodup ∧
        (∀ x ∈ offs, x ∉ (disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s).take m) ∧
        (∀ p, evalWithAnswerFn h (S2769.tryM c A (restU c A b N tl tr k) b tl tr k n j H) = some p →
          ∃ La Lb, Fit h c tl (k - 1) 0 La ∧ Fit h c tr (k - 1) 1 Lb ∧
            qsL.Perm (La.qs c (k - 1) 0) ∧ qsR.Perm (Lb.qs c (k - 1) 1) ∧
            agree b p.1.val p.2.val = true ∧ Alone h c tl (k - 1) 0 La p.1 ∧ Alone h c tr (k - 1) 1 Lb p.2 ∧
            (p.1.val, p.2.val) ∈ offs ∧ A.ok (h (c.ask k 0 0 p.1.val p.2.val)) = true) ∧
        (∀ x ∈ offs,
          (∀ p, evalWithAnswerFn h (S2769.tryM c A (restU c A b N tl tr k) b tl tr k n j H) = some p → (p.1.val, p.2.val) ≠ x) →
          A.ok (h (c.ask k 0 0 x.1 x.2)) = false)
  | 0, j, m, s, H, _, f, _ => by
    refine ⟨(lt H.l).qs c (k - 1) 0, (lt H.r).qs c (k - 1) 1, [],
      pre_qs_sub h c f.l.pre, pre_qs_sub h c f.r.pre,
      by simp [S2769.tryM], Nat.zero_le _, List.nodup_nil,
      by simp, (fun _ e => by cases e), by simp⟩
  | n + 1, j, m, s, H, hmn, f, hs => by
    have hfill := fill_spec h c (b := b) (next_spec h c tl (k - 1) 0) (next_spec h c tr (k - 1) 1)
      m (tl.cap + tr.cap) H s f hs (Nat.le_add_right _ _)
    rw [S2769.tryM, asked_bind, evalWithAnswerFn_bind]
    generalize hy : evalWithAnswerFn h (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) H) = y at hfill ⊢
    obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
    obtain ⟨hperm0, hcases⟩ := hfill
    simp only [Nat.mul_zero, Nat.zero_add] at hperm0 hcases
    rcases hcases with ⟨_, hqne, s', f1, hs'⟩ | ⟨_, hqnil, pl', pr', _⟩
    · dsimp only at hqne f1 hs' ⊢
      obtain ⟨p', q'', rfl⟩ := List.exists_cons_of_ne_nil hqne
      have hq := f1.q
      simp only [Nat.mul_zero, Nat.zero_add] at hq
      have hm : m < (disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s').length := by
        by_contra hm'
        rw [List.drop_eq_nil_of_le (by omega)] at hq; cases hq
      have hle_s : s ≤ s' := by
        by_contra hlt
        have h1 := hs s' (Nat.lt_of_not_ge hlt)
        omega
      have hpre_disc : (disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s).take m =
          (disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s').take m := by
        have hp := disc_prefix (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) hle_s
        obtain ⟨tail, ht⟩ := hp
        rw [← ht, List.take_append_of_le_length f.lm]
      have hdisc_nd : (disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s').Nodup := by
        have hd_eq : disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s' =
            disc (agree b) ((E h c tl (k - 1) 0).take ((s' + 1) / 2)) ((E h c tr (k - 1) 1).take (s' / 2)) s' :=
          (disc_trunc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) ((s' + 1) / 2) (s' / 2) s' le_rfl le_rfl).symm
        rw [hd_eq]
        exact disc_nodup _ _ _ f1.l.nodup f1.r.nodup _
      rw [List.drop_eq_getElem_cons hm, List.map_cons] at hq
      have hp'_eq : (p'.1.val, p'.2.val) = (disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s')[m] :=
        (List.cons.inj hq).1
      have hp'_not_in : (p'.1.val, p'.2.val) ∉ (disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s').take m := by
        intro hmem
        obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.1 hmem
        have hidx_lt : idx < m := by
          rw [List.length_take] at hidx; omega
        rw [List.getElem_take] at hval
        rw [hp'_eq] at hval
        have heq := (List.nodup_iff_injective_getElem.1 hdisc_nd) (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨m, hm⟩) hval
        simp at heq; omega
      rw [asked_bind, asked_hQuery, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, List.singleton_append]
      by_cases ha : A.ok (h (c.ask k 0 0 p'.1.val p'.2.val)) = true
      · rw [if_pos ha, asked_pure, evalWithAnswerFn_pure]
        refine ⟨(lt l').qs c (k - 1) 0, (lt r').qs c (k - 1) 1, [(p'.1.val, p'.2.val)],
          pre_qs_sub h c f1.l.pre, pre_qs_sub h c f1.r.pre, ?_, Nat.succ_le_succ (Nat.zero_le _),
          List.nodup_singleton _, ?_, ?_, ?_⟩
        · have hmid : ((asked h (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) H) ++
              [c.ask k 0 0 p'.1.val p'.2.val]) ++
              ((lt H.l).qs c (k - 1) 0 ++ (lt H.r).qs c (k - 1) 1)).Perm
            ((asked h (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) H) ++
              ((lt H.l).qs c (k - 1) 0 ++ (lt H.r).qs c (k - 1) 1)) ++ [c.ask k 0 0 p'.1.val p'.2.val]) := by
            rw [List.perm_iff_count]; intro q; simp only [List.count_append]; omega
          exact hmid.trans (hperm0.append_right _)
        · intro x hx; rcases List.mem_singleton.1 hx with rfl
          rw [hpre_disc]; exact hp'_not_in
        · intro p he; cases Option.some.inj he
          have pm := f1.gq p' List.mem_cons_self
          have hd : (p'.1.val, p'.2.val) ∈ disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s' := by
            rw [hp'_eq]; exact List.getElem_mem hm
          refine ⟨Lz h c tl (k - 1) 0 ((s' + 1) / 2), Lz h c tr (k - 1) 1 (s' / 2),
            fit_Lz h c f1.l, fit_Lz h c f1.r, by rw [f1.l.lt], by rw [f1.r.lt],
            (mem_disc _ _ _ _ _ hd).1, Inv.alone h c f1.l (f1.gx _ pm.1), Inv.alone h c f1.r (f1.gy _ pm.2),
            List.mem_singleton_self _, ha⟩
        · intro x hx hne; rcases List.mem_singleton.1 hx with rfl
          exact absurd rfl (hne p' rfl)
      · have haf : A.ok (h (c.ask k 0 0 p'.1.val p'.2.val)) = false := Bool.eq_false_iff.2 ha
        rw [if_neg ha]
        by_cases hst : A.stop j (h (c.ask k 0 0 p'.1.val p'.2.val)) = true
        · rw [if_pos hst, asked_pure, evalWithAnswerFn_pure]
          refine ⟨(lt l').qs c (k - 1) 0, (lt r').qs c (k - 1) 1, [(p'.1.val, p'.2.val)],
            pre_qs_sub h c f1.l.pre, pre_qs_sub h c f1.r.pre, ?_, Nat.succ_le_succ (Nat.zero_le _),
            List.nodup_singleton _, ?_, (fun _ e => by cases e), ?_⟩
          · have hmid : ((asked h (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) H) ++
                [c.ask k 0 0 p'.1.val p'.2.val]) ++
                ((lt H.l).qs c (k - 1) 0 ++ (lt H.r).qs c (k - 1) 1)).Perm
              ((asked h (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) H) ++
                ((lt H.l).qs c (k - 1) 0 ++ (lt H.r).qs c (k - 1) 1)) ++ [c.ask k 0 0 p'.1.val p'.2.val]) := by
              rw [List.perm_iff_count]; intro q; simp only [List.count_append]; omega
            exact hmid.trans (hperm0.append_right _)
          · intro x hx; rcases List.mem_singleton.1 hx with rfl
            rw [hpre_disc]; exact hp'_not_in
          · intro x hx _; rcases List.mem_singleton.1 hx with rfl; exact haf
        · rw [if_neg hst]
          have f2 : Flt h c b tl tr k 0 (m + 1) s' ⟨l', r', xs', ys', q''⟩ :=
            ⟨f1.l, f1.r, f1.xs, f1.ys, (List.cons.inj hq).2, f1.gx, f1.gy,
             fun p hp => f1.gq p (List.mem_cons_of_mem _ hp), f1.lx, f1.ly, hm⟩
          obtain ⟨qsL, qsR, offs, hL, hR, hperm1, hlen1, hnd1, hnot1, hsome1, hrej1⟩ :=
            tryM_log n (A.left j (h (c.ask k 0 0 p'.1.val p'.2.val))) (m + 1) s'
              ⟨l', r', xs', ys', q''⟩ (show (m + 1) + n = N by omega) f2
              (fun s'' h'' => (hs' s'' h'').trans (Nat.le_succ m))
          have hp'_not_offs : (p'.1.val, p'.2.val) ∉ offs := fun hmem =>
            hnot1 _ hmem (by rw [hp'_eq, List.take_succ_eq_append_getElem hm]; exact List.mem_append_right _ List.mem_cons_self)
          refine ⟨qsL, qsR, (p'.1.val, p'.2.val) :: offs, hL, hR, ?_, Nat.succ_le_succ hlen1,
            List.nodup_cons.2 ⟨hp'_not_offs, hnd1⟩, ?_, ?_, ?_⟩
          · have hstep :
              (asked h (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) H) ++
                c.ask k 0 0 p'.1.val p'.2.val :: asked h (S2769.tryM c A (restU c A b N tl tr k) b tl tr k n (A.left j (h (c.ask k 0 0 p'.1.val p'.2.val))) ⟨l', r', xs', ys', q''⟩)) ++
                ((lt H.l).qs c (k - 1) 0 ++ (lt H.r).qs c (k - 1) 1) |>.Perm
              (qsL ++ qsR ++ ((p'.1.val, p'.2.val) :: offs).map (fun p => c.ask k 0 0 p.1 p.2)) := by
              rw [List.map_cons]
              have pA : (asked h (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) H) ++
                  c.ask k 0 0 p'.1.val p'.2.val :: asked h (S2769.tryM c A (restU c A b N tl tr k) b tl tr k n (A.left j (h (c.ask k 0 0 p'.1.val p'.2.val))) ⟨l', r', xs', ys', q''⟩)) ++
                  ((lt H.l).qs c (k - 1) 0 ++ (lt H.r).qs c (k - 1) 1) |>.Perm
                (c.ask k 0 0 p'.1.val p'.2.val ::
                  (asked h (S2769.tryM c A (restU c A b N tl tr k) b tl tr k n (A.left j (h (c.ask k 0 0 p'.1.val p'.2.val))) ⟨l', r', xs', ys', q''⟩) ++
                    (asked h (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) H) ++
                      ((lt H.l).qs c (k - 1) 0 ++ (lt H.r).qs c (k - 1) 1)))) := by
                rw [List.perm_iff_count]; intro q; simp only [List.count_append, List.count_cons]; omega
              have pB := List.Perm.cons (c.ask k 0 0 p'.1.val p'.2.val)
                ((List.Perm.append_left _ hperm0).trans hperm1)
              have pC : (c.ask k 0 0 p'.1.val p'.2.val :: (qsL ++ qsR ++ offs.map (fun p => c.ask k 0 0 p.1 p.2))).Perm
                  (qsL ++ qsR ++ c.ask k 0 0 p'.1.val p'.2.val :: offs.map (fun p => c.ask k 0 0 p.1 p.2)) := by
                rw [List.perm_iff_count]; intro q; simp only [List.count_append, List.count_cons]; omega
              exact pA.trans (pB.trans pC)
            exact hstep
          · intro x hx
            rw [hpre_disc]
            rcases List.mem_cons.1 hx with rfl | hx
            · exact hp'_not_in
            · exact fun hm' => hnot1 x hx (List.take_prefix_take_left (Nat.le_succ m) |>.subset hm')
          · intro p he
            obtain ⟨La, Lb, fLa, fLb, pL, pR, hag, aL, aR, hmem, hok⟩ := hsome1 p he
            exact ⟨La, Lb, fLa, fLb, pL, pR, hag, aL, aR, List.mem_cons_of_mem _ hmem, hok⟩
          · intro x hx hne
            rcases List.mem_cons.1 hx with rfl | hx
            · exact haf
            · exact hrej1 x hx hne
    · dsimp only at hqnil pl' pr' ⊢
      subst hqnil
      unfold restU
      dsimp only
      by_cases hcl : (l'.clean && r'.clean) = true
      · rw [if_pos hcl]
        have hbl := batch_spec h c tl (k - 1) 0 l' pl'
        have hbr := batch_spec h c tr (k - 1) 1 r' pr'
        rw [asked_bind, evalWithAnswerFn_bind, asked_bind, evalWithAnswerFn_bind]
        set L := evalWithAnswerFn h (batchM c tl (k - 1) 0 l')
        set R := evalWithAnswerFn h (batchM c tr (k - 1) 1 r')
        set cand := ((pairs b L.2 R.2).filter (newPair ⟨l', r', xs', ys', []⟩)).take
            (N - (pairs b xs' ys').length)
        obtain ⟨qs, hpre_qs, hask_qs, hsome_qs, hrej_qs⟩ := lastM_log h c A k cand j
        have hcand_nd : (cand.map (fun p : VT × VT => (p.1.val, p.2.val))).Nodup := by
          have h1 : ((pairs b L.2 R.2).map (fun p : VT × VT => (p.1.val, p.2.val))).Nodup := by
            change ((pairs b L.2 R.2).map (Prod.map VT.val VT.val)).Nodup
            rw [map_pairs, hbl.2.1, hbr.2.1]
            exact prs_nodup _ _ _ (uv_nodup h c tl _ _) (uv_nodup h c tr _ _)
          have hsub : cand.Sublist (pairs b L.2 R.2) :=
            (List.take_sublist _ _).trans (List.filter_sublist)
          exact h1.sublist (hsub.map _)
        have hqs_nd : (qs.map (fun p : VT × VT => (p.1.val, p.2.val))).Nodup :=
          hcand_nd.sublist (hpre_qs.sublist.map _)
        have hmono := fillM_mono h b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) H
        rw [hy] at hmono
        have hxs_sub : ∀ a ∈ (E h c tl (k - 1) 0).take ((s + 1) / 2), a ∈ xs'.map VT.val := by
          intro a ha
          rw [← f.xs] at ha
          exact (hmono.1.sublist.map VT.val).subset ha
        have hys_sub : ∀ a ∈ (E h c tr (k - 1) 1).take (s / 2), a ∈ ys'.map VT.val := by
          intro a ha
          rw [← f.ys] at ha
          exact (hmono.2.sublist.map VT.val).subset ha
        have hdisc_nd0 : (disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s).Nodup := by
          have hd_eq : disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s =
              disc (agree b) ((E h c tl (k - 1) 0).take ((s + 1) / 2)) ((E h c tr (k - 1) 1).take (s / 2)) s :=
            (disc_trunc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) ((s + 1) / 2) (s / 2) s le_rfl le_rfl).symm
          rw [hd_eq]
          exact disc_nodup _ _ _ f.l.nodup f.r.nodup _
        have hdisc_sub_prs : ∀ x ∈ disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s,
            x ∈ (pairs b xs' ys').map (Prod.map VT.val VT.val) := by
          intro x hx
          rw [map_pairs, mem_prs]
          obtain ⟨hag, hx1, hx2⟩ := mem_disc _ _ _ _ _ hx
          exact ⟨hxs_sub _ hx1, hys_sub _ hx2, hag⟩
        have hm_le_pairs : m ≤ (pairs b xs' ys').length := by
          have h1 := hdisc_nd0.length_le_of_subset hdisc_sub_prs
          rw [List.length_map] at h1
          exact f.lm.trans h1
        have hoffs_len : (qs.map (fun p : VT × VT => (p.1.val, p.2.val))).length ≤ n + 1 := by
          rw [List.length_map]
          have h1 := hpre_qs.length_le
          have h2 : cand.length ≤ N - (pairs b xs' ys').length := List.length_take_le _ _
          omega
        have hnot_in : ∀ x ∈ qs.map (fun p : VT × VT => (p.1.val, p.2.val)),
            x ∉ (disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s).take m := by
          intro x hx hmem
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
          have hp_cand := hpre_qs.subset hp
          have hp_flt := (List.mem_filter.1 (List.mem_of_mem_take hp_cand)).2
          unfold newPair at hp_flt
          obtain ⟨_, hx1, hx2⟩ := mem_disc _ _ _ _ _ (List.mem_of_mem_take hmem)
          have h1 : p.1.val ∈ xs'.map VT.val := hxs_sub _ hx1
          have h2 : p.2.val ∈ ys'.map VT.val := hys_sub _ hx2
          simp [h1, h2] at hp_flt
        have hperm_final :
            ((asked h (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) H) ++
              (asked h (batchM c tl (k - 1) 0 l') ++
                (asked h (batchM c tr (k - 1) 1 r') ++ asked h (lastM c A k j cand)))) ++
              ((lt H.l).qs c (k - 1) 0 ++ (lt H.r).qs c (k - 1) 1)).Perm
            ((Lx h c tl (k - 1) 0).qs c (k - 1) 0 ++ (Lx h c tr (k - 1) 1).qs c (k - 1) 1 ++
              (qs.map (fun p : VT × VT => (p.1.val, p.2.val))).map (fun p => c.ask k 0 0 p.1 p.2)) := by
          rw [hask_qs, List.map_map]
          have p1 := hbl.2.2.2
          have p2 := hbr.2.2.2
          have pMid : ((asked h (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) H) ++
                (asked h (batchM c tl (k - 1) 0 l') ++
                  (asked h (batchM c tr (k - 1) 1 r') ++ qs.map (fun p => c.ask k 0 0 p.1.val p.2.val)))) ++
                ((lt H.l).qs c (k - 1) 0 ++ (lt H.r).qs c (k - 1) 1)).Perm
              ((asked h (batchM c tl (k - 1) 0 l') ++ asked h (batchM c tr (k - 1) 1 r')) ++
                (asked h (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) H) ++
                  ((lt H.l).qs c (k - 1) 0 ++ (lt H.r).qs c (k - 1) 1)) ++
                qs.map (fun p => c.ask k 0 0 p.1.val p.2.val)) := by
            rw [List.perm_iff_count]; intro q; simp only [List.count_append]; omega
          have pStep : ((asked h (batchM c tl (k - 1) 0 l') ++ asked h (batchM c tr (k - 1) 1 r')) ++
                ((lt l').qs c (k - 1) 0 ++ (lt r').qs c (k - 1) 1)).Perm
              ((Lx h c tl (k - 1) 0).qs c (k - 1) 0 ++ (Lx h c tr (k - 1) 1).qs c (k - 1) 1) := by
            have pSwap : ((asked h (batchM c tl (k - 1) 0 l') ++ asked h (batchM c tr (k - 1) 1 r')) ++
                  ((lt l').qs c (k - 1) 0 ++ (lt r').qs c (k - 1) 1)).Perm
                ((asked h (batchM c tl (k - 1) 0 l') ++ (lt l').qs c (k - 1) 0) ++
                  (asked h (batchM c tr (k - 1) 1 r') ++ (lt r').qs c (k - 1) 1)) := by
              rw [List.perm_iff_count]; intro q; simp only [List.count_append]; omega
            exact pSwap.trans (p1.append p2)
          exact pMid.trans (((List.Perm.append_left _ hperm0).trans pStep).append_right _)
        refine ⟨(Lx h c tl (k - 1) 0).qs c (k - 1) 0, (Lx h c tr (k - 1) 1).qs c (k - 1) 1,
          qs.map (fun p : VT × VT => (p.1.val, p.2.val)),
          fit_subLog h c (fit_Lx h c tl (k - 1) 0) (fun _ hx => hx),
          fit_subLog h c (fit_Lx h c tr (k - 1) 1) (fun _ hx => hx),
          hperm_final, hoffs_len, hqs_nd, hnot_in, ?_, ?_⟩
        · intro p he
          obtain ⟨hp_qs, hok⟩ := hsome_qs p he
          have hp_pairs := (List.mem_filter.1 (List.mem_of_mem_take (hpre_qs.subset hp_qs))).1
          obtain ⟨m1, m2, m3⟩ := mem_pairs hp_pairs
          exact ⟨Lx h c tl (k - 1) 0, Lx h c tr (k - 1) 1,
            fit_Lx h c tl (k - 1) 0, fit_Lx h c tr (k - 1) 1,
            List.Perm.refl _, List.Perm.refl _,
            m3, hbl.2.2.1 _ m1, hbr.2.2.1 _ m2, List.mem_map_of_mem hp_qs, hok⟩
        · intro x hx hne
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
          exact hrej_qs p hp (fun he => hne p he rfl)
      · rw [if_neg hcl, asked_pure, evalWithAnswerFn_pure]
        refine ⟨(lt l').qs c (k - 1) 0, (lt r').qs c (k - 1) 1, [],
          pre_qs_sub h c pl', pre_qs_sub h c pr',
          by simpa only [List.append_nil, List.map_nil] using hperm0,
          Nat.zero_le _, List.nodup_nil, by simp, (fun _ e => by cases e), by simp⟩

theorem fullU_log (b n : Nat) (tl tr : Tr) (k : Nat) :
    ∃ (qsL qsR : List Query) (offs : List (Node × Node)),
      SubLog h c tl (k - 1) 0 qsL ∧ SubLog h c tr (k - 1) 1 qsR ∧
      (asked h (fullU c A (.join b n tl tr) k)).Perm
        (qsL ++ qsR ++ offs.map (fun p => c.ask k 0 0 p.1 p.2)) ∧
      offs.length ≤ n ∧ offs.Nodup ∧
      (∀ p, evalWithAnswerFn h (fullU c A (.join b n tl tr) k) = some p →
        ∃ La Lb, Fit h c tl (k - 1) 0 La ∧ Fit h c tr (k - 1) 1 Lb ∧
          qsL.Perm (La.qs c (k - 1) 0) ∧ qsR.Perm (Lb.qs c (k - 1) 1) ∧
          agree b p.1.val p.2.val = true ∧ Alone h c tl (k - 1) 0 La p.1 ∧ Alone h c tr (k - 1) 1 Lb p.2 ∧
          (p.1.val, p.2.val) ∈ offs ∧ A.ok (h (c.ask k 0 0 p.1.val p.2.val)) = true) ∧
      (∀ x ∈ offs,
        (∀ p, evalWithAnswerFn h (fullU c A (.join b n tl tr) k) = some p → (p.1.val, p.2.val) ≠ x) →
        A.ok (h (c.ask k 0 0 x.1 x.2)) = false) := by
  have i0 := inv_init h c (.join b n tl tr) k 0
  have e0 : ta h c b tl tr k 0 0 = 0 :=
    tauH_eq _ _ _ (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
  obtain ⟨_, _, _, _, i0⟩ := i0
  rw [e0] at i0
  obtain ⟨qsL, qsR, offs, hL, hR, hperm, hlen, hnd, _, hsome, hrej⟩ :=
    tryM_log h c A (b := b) (N := n) (tl := tl) (tr := tr) (k := k)
      n SKIP_K 0 0 ⟨St.init tl, St.init tr, [], [], []⟩ (Nat.zero_add n) i0
      (fun _ h => absurd h (Nat.not_lt_zero _))
  rw [lt_init_qs c tl, lt_init_qs c tr, List.append_nil, List.append_nil] at hperm
  exact ⟨qsL, qsR, offs, hL, hR, hperm, hlen, hnd, hsome, hrej⟩

theorem fullU_calls (b n : Nat) (tl tr : Tr) (k : Nat) :
    (asked h (fullU c A (.join b n tl tr) k)).length ≤ (Tr.join b n tl tr).hard + n := by
  obtain ⟨qsL, qsR, offs, hL, hR, hperm, hlen, _⟩ := fullU_log h c A b n tl tr k
  rw [hperm.length_eq, List.length_append, List.length_append, List.length_map]
  have h1 := hL.2.1; have h2 := hR.2.1
  simp only [Tr.hard]
  omega

theorem fullU_nodup (b n : Nat) (tl tr : Tr) (k : Nat)
    (hi : AskInjAt c (.join b n tl tr) k 0) (hf : Fits (.join b n tl tr) k) :
    (asked h (fullU c A (.join b n tl tr) k)).Nodup := by
  obtain ⟨qsL, qsR, offs, hL, hR, hperm, _, hnd, _⟩ := fullU_log h c A b n tl tr k
  rw [hperm.nodup_iff]
  have hdLR : qsL.Disjoint qsR := fun q q1 q2 =>
    kids_disjoint h c hi hf (fit_Lx h c tl (k - 1) 0) (fit_Lx h c tr (k - 1) 1) (hL.1 q q1) (hR.1 q q2)
  have hndOffs : (offs.map (fun p => c.ask k 0 0 p.1 p.2)).Nodup :=
    hnd.map_on fun p _ p' _ e =>
      Prod.ext_iff.2 (hi _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) (.inl ⟨rfl, rfl, rfl⟩) e).2.2.2
  have hdOffs : (qsL ++ qsR).Disjoint (offs.map (fun p => c.ask k 0 0 p.1 p.2)) := by
    intro q q1 q2
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 q2
    have h0 := hf.1
    rcases List.mem_append.1 q1 with q1 | q1
    · obtain ⟨j, i1, n1, a, b', g1, e'⟩ := (fit_Lx h c tl (k - 1) 0).at _ _ _ (hL.1 _ q1)
      have := (hi _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) (.inr (.inl g1)) e').1
      have := (g1.anc hf.2.1).1
      omega
    · obtain ⟨j, i1, n1, a, b', g1, e'⟩ := (fit_Lx h c tr (k - 1) 1).at _ _ _ (hR.1 _ q1)
      have := (hi _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) (.inr (.inr g1)) e').1
      have := (g1.anc hf.2.2).1
      omega
  exact List.nodup_append'.2 ⟨List.nodup_append'.2 ⟨hL.2.2 hi.left hf.2.1, hR.2.2 hi.right hf.2.2, hdLR⟩, hndOffs, hdOffs⟩

theorem fullU_twin (b n : Nat) (tl tr : Tr) (k : Nat)
    (hi : AskInjAt c (.join b n tl tr) k 0) (hf : Fits (.join b n tl tr) k)
    (p : VT × VT) (e : evalWithAnswerFn h (fullU c A (.join b n tl tr) k) = some p)
    (j i n1 n2 : Nat) (a1 a2 b1 b2 : Node) (hj : j < k)
    (hn1 : At (.join b n tl tr) k 0 j i n1) (hn2 : At (.join b n tl tr) k 0 j i n2)
    (h1 : c.ask j i n1 a1 b1 ∈ asked h (fullU c A (.join b n tl tr) k))
    (h2 : c.ask j i n2 a2 b2 ∈ asked h (fullU c A (.join b n tl tr) k))
    (e1 : merkleNodeOf (h (c.ask j i n1 a1 b1)) = (dnAt (if i / 2 ^ (k - 1 - j) % 2 = 1 then p.2 else p.1) (k - 1 - j) i).val)
    (e2 : merkleNodeOf (h (c.ask j i n2 a2 b2)) = (dnAt (if i / 2 ^ (k - 1 - j) % 2 = 1 then p.2 else p.1) (k - 1 - j) i).val) :
    n1 = n2 ∧ a1 = a2 ∧ b1 = b2 := by
  obtain ⟨qsL, qsR, offs, _, _, hperm, _, _, hsome, _⟩ := fullU_log h c A b n tl tr k
  obtain ⟨La, Lb, f1, f2, pL, pR, _, g1, g2, _, _⟩ := hsome p e
  have down : ∀ {n0 a0 b0}, At (.join b n tl tr) k 0 j i n0 →
      c.ask j i n0 a0 b0 ∈ asked h (fullU c A (.join b n tl tr) k) →
      (At tl (k - 1) 0 j i n0 ∧ c.ask j i n0 a0 b0 ∈ La.qs c (k - 1) 0) ∨
      (At tr (k - 1) 1 j i n0 ∧ c.ask j i n0 a0 b0 ∈ Lb.qs c (k - 1) 1) := by
    intro n0 a0 b0 g m
    rcases List.mem_append.1 (hperm.mem_iff.1 m) with m | m
    · rcases List.mem_append.1 m with m | m
      · have m' := pL.mem_iff.1 m
        obtain ⟨j1, i1, n', a', b', g1', e'⟩ := f1.at _ _ _ m'
        obtain ⟨rfl, rfl, rfl, _⟩ := hi _ _ _ _ _ _ _ _ _ _ g (.inr (.inl g1')) e'
        exact .inl ⟨g1', m'⟩
      · have m' := pR.mem_iff.1 m
        obtain ⟨j1, i1, n', a', b', g1', e'⟩ := f2.at _ _ _ m'
        obtain ⟨rfl, rfl, rfl, _⟩ := hi _ _ _ _ _ _ _ _ _ _ g (.inr (.inr g1')) e'
        exact .inr ⟨g1', m'⟩
    · obtain ⟨pr, _, e'⟩ := List.mem_map.1 m
      have := (hi _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) g e').1
      omega
  rcases down hn1 h1 with ⟨t1, q1⟩ | ⟨t1, q1⟩ <;> rcases down hn2 h2 with ⟨t2, q2⟩ | ⟨t2, q2⟩
  · rw [if_neg (by rw [(t1.anc hf.2.1).2]; omega)] at e1 e2
    exact Alone.twin h c hi.left hf.2.1 f1 g1 t1 t2 q1 q2 e1 e2
  · have := (t1.anc hf.2.1).2; have := (t2.anc hf.2.2).2; omega
  · have := (t1.anc hf.2.2).2; have := (t2.anc hf.2.1).2; omega
  · rw [if_pos (by rw [(t1.anc hf.2.2).2])] at e1 e2
    exact Alone.twin h c hi.right hf.2.2 f2 g2 t1 t2 q1 q2 e1 e2

theorem fullU_rejected (b n : Nat) (tl tr : Tr) (k : Nat)
    (hi : AskInjAt c (.join b n tl tr) k 0) (hf : Fits (.join b n tl tr) k)
    (a1 a2 : Node) (hmem : c.ask k 0 0 a1 a2 ∈ asked h (fullU c A (.join b n tl tr) k))
    (hne : ∀ p, evalWithAnswerFn h (fullU c A (.join b n tl tr) k) = some p → (p.1.val, p.2.val) ≠ (a1, a2)) :
    A.ok (h (c.ask k 0 0 a1 a2)) = false := by
  obtain ⟨qsL, qsR, offs, hL, hR, hperm, _, _, _, hrej⟩ := fullU_log h c A b n tl tr k
  rcases List.mem_append.1 (hperm.mem_iff.1 hmem) with m | m
  · exfalso
    have h0 := hf.1
    rcases List.mem_append.1 m with m | m
    · obtain ⟨j1, i1, n1, _, _, g1, e'⟩ := (fit_Lx h c tl (k - 1) 0).at _ _ _ (hL.1 _ m)
      have := (hi _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) (.inr (.inl g1)) e').1
      have := (g1.anc hf.2.1).1
      omega
    · obtain ⟨j1, i1, n1, _, _, g1, e'⟩ := (fit_Lx h c tr (k - 1) 1).at _ _ _ (hR.1 _ m)
      have := (hi _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) (.inr (.inr g1)) e').1
      have := (g1.anc hf.2.2).1
      omega
  · obtain ⟨x, hx, e'⟩ := List.mem_map.1 m
    obtain ⟨_, _, _, ha1, ha2⟩ := hi _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) (.inl ⟨rfl, rfl, rfl⟩) e'
    have hx_eq : x = (a1, a2) := Prod.ext ha1 ha2
    subst hx_eq
    exact hrej _ hx hne

end FullU

end ShrincsGolfCandidate.Match.Tapered.Comparison

