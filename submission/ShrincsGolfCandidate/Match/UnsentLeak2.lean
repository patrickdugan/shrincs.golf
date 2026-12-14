import ShrincsGolfCandidate.Match.SignerUnsent
import ShrincsGolfCandidate.Match.RedPkC
import ShrincsGolfCandidate.Match.SignerRand
import ShrincsGolfCandidate.Match.RedPkI1
import ShrincsGolfCandidate.Match.Unsent4

section
/-!
# The search of an unsent counter, for every hash (`UnsentLeak1.lean`)
`try_log`: the search makes at most `n` message calls and at most `n + hard` calls (`fullU_len`); it fails exactly if every message answer is rejected; and on a good hash (`Gd`: long
lists, no twin) a failed search has made exactly `n` message calls, or has met `SKIP_K + 1` refused words.
-/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_hQuery asked_pure)
open ShrincsGolfCandidate.S2769.Red (PkACD.Asks)
open ShrincsGolfCandidate.Match (prs)

variable (h : Hash) (c : Ctx) (A : Judge) (M : Query → Bool)

/-- Message calls of a program. -/
def cnt {α : Type} (p : OracleComp HashSpec α) : Nat := (asked h p).countP M

theorem cnt_bind {α β : Type} (p : OracleComp HashSpec α) (g : α → OracleComp HashSpec β) : cnt h M (p >>= g) = cnt h M p + cnt h M (g (evalWithAnswerFn h p)) := by
  unfold cnt; rw [asked_bind, List.countP_append]

/-- Refused words in the message answers of a program. -/
def cntB {α : Type} (p : OracleComp HashSpec α) : Nat := (asked h p).countP fun q => M q && A.bad (h q)
theorem cntB_bind {α β : Type} (p : OracleComp HashSpec α) (g : α → OracleComp HashSpec β) : cntB h A M (p >>= g) = cntB h A M p + cntB h A M (g (evalWithAnswerFn h p)) := by
  unfold cntB; rw [asked_bind, List.countP_append]
theorem left_lt {j m : Nat} {a : BitVec 256} (hs : ¬ A.stop j a = true) (h : A.left j a < m) : j < (if A.bad a = true then 1 else 0) + m := by
  unfold Judge.stop at hs
  unfold Judge.left at h
  by_cases hb : A.bad a = true
  · simp [hb] at hs h ⊢; omega
  · simp [hb] at h ⊢; omega

/-- A program without message calls. -/
def Quiet {α : Type} (p : OracleComp HashSpec α) : Prop := ∀ q ∈ asked h p, M q = false
theorem Quiet.cnt {α : Type} {p : OracleComp HashSpec α} (e : Quiet h M p) : cnt h M p = 0 := List.countP_eq_zero.2 fun q hq => by rw [e q hq]; decide
theorem Quiet.cntB {α : Type} {p : OracleComp HashSpec α} (e : Quiet h M p) : cntB h A M p = 0 := List.countP_eq_zero.2 fun q hq => by rw [e q hq]; simp
theorem quiet_of {α : Type} {p : OracleComp HashSpec α} (e : PkACD.Asks (fun q => M q = false) p) : Quiet h M p := by
  induction p using OracleComp.inductionOn with
  | pure a => intro q hq; cases hq
  | query_bind q k ih =>
    intro r hr
    change r ∈ q :: asked h (k (h q)) at hr
    rcases List.mem_cons.1 hr with rfl | hr
    exacts [e.1, ih _ (e.2 _) r hr]

/-- The result tells whether an answer was accepted. -/
def Tells {α : Type} (p : OracleComp HashSpec (Option α)) : Prop := evalWithAnswerFn h p = none ↔ ∀ q ∈ asked h p, M q = true → A (h q) = false

theorem tells_bind {α β : Type} {p : OracleComp HashSpec β} {g : β → OracleComp HashSpec (Option α)} (hp : Quiet h M p) (hg : Tells h A M (g (evalWithAnswerFn h p))) :
    Tells h A M (p >>= g) := by
  unfold Tells at hg ⊢
  rw [evalWithAnswerFn_bind, hg, asked_bind]
  refine ⟨fun e q hq hM => ?_, fun e q hq => e q (List.mem_append_right _ hq)⟩
  rcases List.mem_append.1 hq with hq | hq
  · rw [hp q hq] at hM; cases hM
  · exact e q hq hM

theorem tells_ask {α : Type} {q : Query} (hq : M q = true) {x : α} {p : BitVec 256 → OracleComp HashSpec (Option α)} (hp : Tells h A M (p (h q))) :
    ∀ j, Tells h A M (do let a ← hQuery q; if A a then pure (some x) else if A.stop j a then pure none else p a) := by
  intro j
  unfold Tells at hp ⊢
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, asked_bind, asked_hQuery, evalWithAnswerFn_hQuery]
  by_cases ha : A (h q) = true
  · rw [if_pos ha]
    exact ⟨fun e => (by cases e), fun e => absurd (e q (by simp) hq) (by rw [ha]; decide)⟩
  by_cases hs : A.stop j (h q) = true
  · rw [if_neg ha, if_pos hs]
    exact ⟨fun _ r hr _ => (by
      have hr : r ∈ [q] := by simpa [asked_pure] using hr
      rw [List.mem_singleton.1 hr]; simpa using ha), fun _ => rfl⟩
  · rw [if_neg ha, if_neg hs, hp]
    refine ⟨fun e r hr hM => ?_, fun e r hr => e r (List.mem_append_right _ hr)⟩
    rcases List.mem_append.1 hr with hr | hr
    · rw [List.mem_singleton.1 hr]; simpa using ha
    · exact e r hr hM

variable {k : Nat} (hM : ∀ a b, M (c.ask k 0 0 a b) = true)
include hM

theorem last_log : ∀ (ps : List (VT × VT)) (j : Nat), Tells h A M (lastM c A k j ps) ∧ (asked h (lastM c A k j ps)).length ≤ ps.length
  | [], _ => ⟨⟨fun _ q hq => (by cases hq), fun _ => rfl⟩, le_rfl⟩
  | p :: ps, j => by
    obtain ⟨h1, h2⟩ := last_log ps (A.left j (h (c.ask k 0 0 p.1.val p.2.val)))
    unfold lastM
    refine ⟨tells_ask h A M (p := fun a => lastM c A k (A.left j a) ps) (hM _ _) h1 j, ?_⟩
    rw [asked_bind, asked_hQuery, List.length_append, evalWithAnswerFn_hQuery]
    split_ifs
    · simp [asked_pure]
    · simp [asked_pure]
    · simp only [List.length_cons, List.length_nil]; omega
omit hM

/-! ### Pairs of two lists -/

theorem pairs_left (b : Nat) (xs : List VT) (x : VT) (ys : List VT) : (pairs b (xs ++ [x]) ys).length = (pairs b xs ys).length + (ys.filter fun y => agree b x.val y.val).length := by
  simp [pairs]
theorem pairs_right (b : Nat) (xs ys : List VT) (y : VT) : (pairs b xs (ys ++ [y])).length = (pairs b xs ys).length + (xs.filter fun x => agree b x.val y.val).length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    have e : ∀ zs, (pairs b (x :: xs) zs).length = (zs.filter fun z => agree b x.val z.val).length + (pairs b xs zs).length := fun zs => by simp [pairs]
    rw [e, e, ih, List.filter_append, List.length_append, List.filter_cons]
    by_cases hb : agree b x.val y.val = true <;> simp [hb] <;> omega

/-- `m` pairs are used and the others wait in `q`: together they are all pairs. -/
def All (b m : Nat) (H : Half) : Prop := m + H.q.length = (pairs b H.xs H.ys).length

theorem fill_all {b m : Nat} {nl nr : St → OracleComp HashSpec (Option VT × St)} : ∀ n H, All b m H → All b m (evalWithAnswerFn h (fillM b nl nr n H)).2
  | 0, H, e => e
  | n + 1, H, e => by
    unfold fillM
    split_ifs with h1 h2
    · exact e
    · have hq : H.q = [] := by simpa using h1
      rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (nl H.l) = y
      obtain ⟨_ | x, l'⟩ := y
      · exact e
      · refine fill_all n _ ?_
        unfold All at e ⊢
        rw [hq] at e
        simp only [List.length_nil, Nat.add_zero] at e
        simp only [List.length_map, pairs_left, e]
    · have hq : H.q = [] := by simpa using h1
      rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (nr H.r) = y
      obtain ⟨_ | x, l'⟩ := y
      · exact e
      · refine fill_all n _ ?_
        unfold All at e ⊢
        rw [hq] at e
        simp only [List.length_nil, Nat.add_zero] at e
        simp only [List.length_map, pairs_right, e]

/-- A pair is named by its two values. -/
abbrev kv (p : VT × VT) : Node × Node := Prod.map VT.val VT.val p

/-! ### The search -/

/-- Nodes below the root. -/
theorem low_fits {k : Nat} (hk : 0 < k) : ∀ (t : Tr) (j i : Nat), j < k → Red.PkACD.Fits (fun j _ _ => j < k) t j i
  | .tip _, _, _, hj => fun _ _ => hj
  | .join _ _ l r, j, i, hj => ⟨hj, low_fits hk l _ _ (by omega), low_fits hk r _ _ (by omega)⟩

include hM in
theorem try_log {b N : Nat} {tl tr : Tr} (hk : 0 < k) (hN : ∀ j < k, ∀ i n a b, M (c.ask j i n a b) = false) : ∀ (n j m s : Nat) (H : Half), Flt h c b tl tr k 0 m s H →
    (∀ s' < s, (ShrincsGolfCandidate.Match.disc (agree b) (E h c tl (k - 1) (2 * 0)) (E h c tr (k - 1) (2 * 0 + 1)) s').length ≤ m) → All b m H → m + n = N →
    Tells h A M (tryM c A (restU c A b N tl tr k) b tl tr k n j H) ∧
    (asked h (tryM c A (restU c A b N tl tr k) b tl tr k n j H)).length + ((lt H.l).sz + (lt H.r).sz) ≤ n + (tl.hardAt + tr.hardAt) ∧
    cnt h M (tryM c A (restU c A b N tl tr k) b tl tr k n j H) ≤ n ∧
    (evalWithAnswerFn h (tryM c A (restU c A b N tl tr k) b tl tr k n j H) = none → WFt (.join b N tl tr) → Gd h c (.join b N tl tr) k 0 → cnt h M (tryM c A (restU c A b N tl tr k) b tl tr k n j H) = n ∨ j < cntB h A M (tryM c A (restU c A b N tl tr k) b tl tr k n j H))
  | 0, j, m, s, H, f, _, _, _ => by
    refine ⟨⟨fun _ q hq => (by cases hq), fun _ => rfl⟩, ?_, le_rfl, fun _ _ _ => .inl rfl⟩
    have a1 : lt H.l = _ := Inv.lt h c f.l
    have a2 : lt H.r = _ := Inv.lt h c f.r
    rw [a1, a2]
    have := (fit_Lz h c f.l).sz; have := (fit_Lz h c f.r).sz
    change 0 + _ ≤ _; omega
  | n + 1, j, m, s, H, f, hs, al, hm => by
    have low : ∀ q, Red.PkACD.At (fun j _ _ => j < k) c q → M q = false := by rintro q ⟨j, i, n, a, b, hj, rfl⟩; exact hN j hj ..
    have mono : ∀ {α : Type} {p : OracleComp HashSpec α}, PkACD.Asks (Red.PkACD.At (fun j _ _ => j < k) c) p → Quiet h M p := fun {α p} e => by
      refine quiet_of h M ?_
      induction p using OracleComp.inductionOn with
      | pure a => trivial
      | query_bind q k ih => exact ⟨low q e.1, fun a => ih a (e.2 a)⟩
    have qF := mono (Red.PkACD.asks_fillM (b := b) (Red.PkACD.asks_nextM tl (k - 1) (2 * 0) (low_fits hk tl _ _ (by omega))) (Red.PkACD.asks_nextM tr (k - 1) (2 * 0 + 1) (low_fits hk tr _ _ (by omega))) (tl.cap + tr.cap) H)
    obtain ⟨p1, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * 0)) (next_spec h c tr (k - 1) (2 * 0 + 1)) m (tl.cap + tr.cap) H s f hs (Nat.le_add_right _ _)
    have al' := fill_all h (nl := nextM c tl (k - 1) (2 * 0)) (nr := nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H al
    have p1 := p1.length_eq
    rw [List.length_append, List.length_append, List.length_append, Lt.length_qs, Lt.length_qs, Lt.length_qs, Lt.length_qs] at p1
    unfold tryM
    rw [asked_bind, List.length_append, cnt_bind, cntB_bind, qF.cnt, qF.cntB, Nat.zero_add, Nat.zero_add, evalWithAnswerFn_bind]
    generalize (asked h (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H)).length = LF at p1 ⊢
    refine (fun (key : Tells h A M _ ∧ _) => ⟨tells_bind h A M qF key.1, key.2⟩) ?_
    generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H) = y at p1 p2 al' ⊢
    obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
    rcases p2 with ⟨-, o2, s', f1, f2⟩ | ⟨-, o2, f1, f2, f3⟩
    · dsimp only at o2 f1 p1 ⊢
      obtain ⟨p, q', rfl⟩ := List.exists_cons_of_ne_nil o2
      have hq := f1.q
      have hm' : m < (ShrincsGolfCandidate.Match.disc (agree b) (E h c tl (k - 1) (2 * 0)) (E h c tr (k - 1) (2 * 0 + 1)) s').length := by
        by_contra hm
        rw [List.drop_eq_nil_of_le (by omega)] at hq; cases hq
      rw [List.drop_eq_getElem_cons hm', List.map_cons] at hq
      obtain ⟨i1, i2, i3, i4⟩ := try_log (N := N) hk hN n (A.left j (h (c.ask k 0 0 p.1.val p.2.val))) (m + 1) s' ⟨l', r', xs', ys', q'⟩ ⟨f1.l, f1.r, f1.xs, f1.ys, (List.cons.inj hq).2, f1.gx, f1.gy, fun p hp => f1.gq p (List.mem_cons_of_mem _ hp), f1.lx, f1.ly, hm'⟩
        (fun s'' h'' => (f2 s'' h'').trans (Nat.le_succ m)) (by unfold All at al' ⊢; simp only [List.length_cons] at al' ⊢; omega) (by omega)
      dsimp only at i1 i2 i3 i4 ⊢
      refine ⟨tells_ask h A M (p := fun a => tryM c A (restU c A b N tl tr k) b tl tr k n (A.left j a) ⟨l', r', xs', ys', q'⟩) (hM _ _) i1 j, ?_⟩
      rw [asked_bind, cnt_bind, cntB_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have c2 : cntB h A M (hQuery (c.ask k 0 0 p.1.val p.2.val)) = if A.bad (h (c.ask k 0 0 p.1.val p.2.val)) = true then 1 else 0 := by simp [cntB, asked_hQuery, hM, List.countP_cons]
      have c1 : cnt h M (hQuery (c.ask k 0 0 p.1.val p.2.val)) = 1 := by simp [cnt, asked_hQuery, hM]
      rw [c1, c2, asked_hQuery]
      have a1 : lt l' = _ := Inv.lt h c f1.l
      have a2 : lt r' = _ := Inv.lt h c f1.r
      have b1 := (fit_Lz h c f1.l).sz; have b2 := (fit_Lz h c f1.r).sz
      rw [← a1] at b1; rw [← a2] at b2
      by_cases ha : A (h (c.ask k 0 0 p.1.val p.2.val)) = true
      · simp only [if_pos ha, asked_pure, List.length_append, List.length_cons, List.length_nil]
        refine ⟨by omega, ?_, fun e => by cases e⟩
        change 1 + 0 ≤ _; omega
      by_cases hst : A.stop j (h (c.ask k 0 0 p.1.val p.2.val)) = true
      · simp only [if_neg ha, if_pos hst, asked_pure, List.length_append, List.length_cons, List.length_nil]
        refine ⟨by omega, ?_, fun _ _ _ => .inr ?_⟩
        · change 1 + 0 ≤ _; omega
        · unfold Judge.stop at hst
          simp only [Bool.and_eq_true, beq_iff_eq] at hst
          rw [if_pos hst.1, hst.2]; omega
      · simp only [if_neg ha, if_neg hst, List.length_append, List.length_cons, List.length_nil]
        refine ⟨by omega, by omega, fun e hw hg => ?_⟩
        rcases i4 e hw hg with i | i
        · exact .inl (by rw [i]; omega)
        · exact .inr (by have := left_lt A hst i; omega)
    · dsimp only at o2 f1 f2 p1 ⊢
      subst o2
      dsimp only
      obtain ⟨-, a2, -, a4⟩ := batch_spec h c tl (k - 1) 0 l' f1
      obtain ⟨-, b2, -, b4⟩ := batch_spec h c tr (k - 1) 1 r' f2
      have qL := mono (Red.PkACD.asks_batchM tl (k - 1) 0 (low_fits hk tl _ _ (by omega)) l')
      have qR := mono (Red.PkACD.asks_batchM tr (k - 1) 1 (low_fits hk tr _ _ (by omega)) r')
      have a4 := a4.length_eq; have b4 := b4.length_eq
      simp only [List.length_append, Lt.length_qs] at a4 b4
      have s1 := (fit_Lx h c tl (k - 1) 0).sz; have s2 := (fit_Lx h c tr (k - 1) 1).sz
      unfold All at al'
      simp only [List.length_nil, Nat.add_zero] at al'
      have bad : WFt (.join b N tl tr) → Gd h c (.join b N tl tr) k 0 → False := fun hw hg => by
        have := f3 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hg.1.1 hg.1.2 hg.2.1 hg.2.2.1
        have := hg.2.2.2
        omega
      refine (fun (key : _ ∧ _ ∧ _) => ⟨key.1, key.2.1, key.2.2, fun _ hw hg => (bad hw hg).elim⟩) ?_
      unfold restU
      split_ifs
      swap
      · refine ⟨⟨fun _ q hq => (by cases hq), fun _ => rfl⟩, ?_, Nat.zero_le _⟩
        rw [asked_pure, List.length_nil]; omega
      dsimp only
      rw [asked_bind, asked_bind, cnt_bind, cnt_bind, qL.cnt, qR.cnt, ← al']
      generalize hps : ((pairs b (evalWithAnswerFn h (batchM c tl (k - 1) 0 l')).2 (evalWithAnswerFn h (batchM c tr (k - 1) 1 r')).2).filter (newPair ⟨l', r', xs', ys', []⟩)).take (N - m) = ps
      obtain ⟨e1, e2⟩ := last_log h c A M hM ps j
      have hl : ps.length ≤ n + 1 := by rw [← hps]; exact (List.length_take_le _ _).trans (by omega)
      refine ⟨tells_bind h A M qL (tells_bind h A M qR (by rw [← hps] at e1; exact e1)), ?_, ?_⟩
      · simp only [List.length_append]; omega
      · have : cnt h M (lastM c A k j ps) ≤ _ := List.countP_le_length; omega

include hM in
/-- **The whole search**: the result tells whether an answer was accepted; at most `n + hard` calls, at most `n` message calls; exactly `n` if it fails on a good hash,
unless it has met `SKIP_K + 1` refused words. -/
theorem full_log {b n : Nat} {tl tr : Tr} (hk : 0 < k) (hN : ∀ j < k, ∀ i n a b, M (c.ask j i n a b) = false) :
    Tells h A M (fullU c A (.join b n tl tr) k) ∧ (asked h (fullU c A (.join b n tl tr) k)).length ≤ n + (Tr.join b n tl tr).hard ∧ cnt h M (fullU c A (.join b n tl tr) k) ≤ n ∧
    (evalWithAnswerFn h (fullU c A (.join b n tl tr) k) = none → WFt (.join b n tl tr) → Gd h c (.join b n tl tr) k 0 →
      cnt h M (fullU c A (.join b n tl tr) k) = n ∨ SKIP_K < cntB h A M (fullU c A (.join b n tl tr) k)) := by
  have i0 := inv_init h c (.join b n tl tr) k 0
  have e0 : ta h c b tl tr k 0 0 = 0 := tauH_eq _ _ _ (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
  obtain ⟨_, _, _, _, i0⟩ := i0
  rw [e0] at i0
  obtain ⟨h1, h2, h3, h4⟩ := try_log h c A M hM (N := n) hk hN n SKIP_K 0 0 _ i0 (fun _ h => absurd h (Nat.not_lt_zero _)) rfl (Nat.zero_add n)
  exact ⟨h1, le_trans (Nat.le_add_right _ _) h2, h3, h4⟩

end ShrincsGolfCandidate.S2769.Signer

end

/-!
# Failure law of a search that offers pairs until one is accepted (`UnsentLeak2.lean`)
`rej_le`, `rej_ge`: on a uniform stream, the chance that all `M` calls of a program are rejected is at most `ρ ^ m` if there are `m` of them, and at least `ρ ^ m` if there are at
most `m`, also when later calls depend on earlier answers. `law`: an event of result and log has the same chance on a stream and on a uniform table.
`bad_le`: the chance of `j` refused words among at most `n` calls is at most `(1 + σ s) ^ n / s ^ j`.
`fail_le`, `fail_ge`: the search fails with a chance between `ρ ^ n` and `errG + ρ ^ n + many`.
-/

namespace ShrincsGolfCandidate.S2769.Red.Leak

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.PkI (New Agr run_hash run_congr stream_law)
open ShrincsGolfCandidate.S2769.Red.Unsent4 (lr lr_nv)
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Budgets
open scoped ENNReal

abbrev Rs : Type := BitVec 256
abbrev Lg : Type := List (Query × Rs)

/-! ### Rejected calls on a stream -/

section
variable {α : Type} (A : Rs → Bool) (M : Query → Bool)

/-- Every `M` call is rejected. -/
def Rej (L : Lg) : Prop := ∀ x ∈ L, M x.1 = true → A x.2 = false
theorem rej_map (h : Hash) (L : List Query) : Rej A M (L.map fun q => (q, h q)) ↔ ∀ q ∈ L, M q = true → A (h q) = false := List.forall_mem_map
/-- Number of `M` calls. -/
def num (L : Lg) : Nat := L.countP fun x => M x.1

/-- Log of a run. -/
noncomputable def lo (g : Nat → Rs) (p : OracleComp HashSpec α) (i : Nat) : Lg := lr g i (runS g p i).2

theorem lr_congr {f g : Nat → Rs} : ∀ (L : List Query) (i : Nat), (∀ j, i ≤ j → j < i + L.length → f j = g j) → lr f i L = lr g i L
  | [], _, _ => rfl
  | q :: L, i, h => by
    rw [lr, lr, h i le_rfl (by simp), lr_congr L (i + 1) fun j h1 h2 => h j (by omega) (by simp only [List.length_cons]; omega)]

theorem lo_query (g : Nat → Rs) (q : Query) (k : Rs → OracleComp HashSpec α) (i : Nat) : lo g (hQuery q >>= k) i = (q, g i) :: lo g (k (g i)) (i + 1) := rfl

/-- The run from time `i` ends before `TIMES`, on every stream. -/
def Short (p : OracleComp HashSpec α) (i : Nat) : Prop := ∀ g : Nat → Rs, i + (runS g p i).2.length ≤ TIMES

theorem Short.lt {q : Query} {k : Rs → OracleComp HashSpec α} {i : Nat} (h : Short (hQuery q >>= k) i) : i < TIMES := by
  have := h fun _ => 0
  rw [PkI.run_query] at this
  simp only [List.length_cons] at this; omega
theorem run_set (g : Nat → Rs) (p : OracleComp HashSpec α) (i : Nat) (v : Rs) : runS (Function.update g i v) p (i + 1) = runS g p (i + 1) :=
  run_congr p _ fun j h1 _ => Function.update_of_ne (by omega) _ _
theorem Short.next {q : Query} {k : Rs → OracleComp HashSpec α} {i : Nat} (h : Short (hQuery q >>= k) i) (v : Rs) : Short (k v) (i + 1) := fun g => by
  have := h (Function.update g i v)
  rw [PkI.run_query, Function.update_self, run_set] at this
  simp only [List.length_cons] at this; omega

/-- One step of a run on a stream whose entry `i` is replaced. -/
theorem lo_step {q : Query} {k : Rs → OracleComp HashSpec α} {i : Nat} (h : Short (hQuery q >>= k) i) (f : TimeN → Rs) (v : Rs) :
    lo (stream (Function.update f ⟨i, h.lt⟩ v)) (hQuery q >>= k) i = (q, v) :: lo (stream f) (k v) (i + 1) := by
  have h0 : stream (Function.update f ⟨i, h.lt⟩ v) i = v := by simp [stream, Nat.mod_eq_of_lt h.lt]
  have hs : ∀ j, i + 1 ≤ j → j < i + 1 + (runS (stream f) (k v) (i + 1)).2.length → stream (Function.update f ⟨i, h.lt⟩ v) j = stream f j := fun j j1 j2 => by
    have hj : j < TIMES := lt_of_lt_of_le j2 (h.next v (stream f))
    have hne : (⟨j % TIMES, Nat.mod_lt _ (by decide)⟩ : TimeN) ≠ ⟨i, h.lt⟩ := fun e => by
      have := congrArg Fin.val e
      simp only [Nat.mod_eq_of_lt hj] at this
      omega
    simp only [stream, Function.update_of_ne hne]
  rw [lo_query, h0, lo, lo, run_congr (k v) _ hs, lr_congr _ _ hs]

/-- Draw entry `i` first. -/
theorem split (i : TimeN) (E : (TimeN → Rs) → Prop) :
    Pr[E | $ᵗ (TimeN → Rs)] = ∑' v, Pr[= v | $ᵗ Rs] * Pr[fun f => E (Function.update f i v) | $ᵗ (TimeN → Rs)] := by
  have e := absorb i (fun f : TimeN → Rs => (pure f : ProbComp (TimeN → Rs)))
  have e1 : Pr[E | do let v ← $ᵗ Rs; let f ← $ᵗ (TimeN → Rs); pure (Function.update f i v)] = Pr[E | ($ᵗ (TimeN → Rs)) >>= fun f => (pure f : ProbComp (TimeN → Rs))] :=
    probEvent_congr' (fun _ _ => Iff.rfl) e
  rw [bind_pure] at e1
  rw [← e1, probEvent_bind_eq_tsum]
  refine tsum_congr fun v => congrArg (Pr[= v | $ᵗ Rs] * ·) ?_
  have : (do let f ← $ᵗ (TimeN → Rs); pure (Function.update f i v)) = (fun f => Function.update f i v) <$> ($ᵗ (TimeN → Rs)) := (map_eq_bind_pure_comp ..).symm
  rw [this, probEvent_map]; rfl

/-- Chance of a rejected answer. -/
noncomputable def rho : ℝ≥0∞ := Pr[fun a => A a = false | $ᵗ Rs]

theorem rho_sum (x : ℝ≥0∞) : ∑' v, Pr[= v | $ᵗ Rs] * (if A v = false then x else 0) = rho A * x := by
  rw [rho, probEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun v => by split_ifs <;> simp
theorem one_sum (x : ℝ≥0∞) : ∑' v, Pr[= v | $ᵗ Rs] * x = x := by
  rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_one' (by simp), one_mul]

theorem rej_cons {q : Query} {v : Rs} {L : Lg} : Rej A M ((q, v) :: L) ↔ (M q = true → A v = false) ∧ Rej A M L := by simp [Rej]
theorem num_cons {q : Query} {v : Rs} {L : Lg} : num M ((q, v) :: L) = num M L + if M q = true then 1 else 0 := by simp [num, List.countP_cons]

/-- **`m` rejected calls.** -/
theorem rej_le (p : OracleComp HashSpec α) : ∀ i m, Short p i → Pr[fun f => Rej A M (lo (stream f) p i) ∧ num M (lo (stream f) p i) = m | $ᵗ (TimeN → Rs)] ≤ rho A ^ m := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i m _
    rcases m with _ | m
    · rw [pow_zero]; exact probEvent_le_one
    · refine le_of_eq_of_le (probEvent_eq_zero fun f _ h => ?_) bot_le
      exact absurd h.2 (Nat.succ_ne_zero m).symm
  | query_bind q k ih =>
    intro i m h
    have h : Short (hQuery q >>= k) i := h
    change Pr[fun f => Rej A M (lo (stream f) (hQuery q >>= k) i) ∧ num M (lo (stream f) (hQuery q >>= k) i) = m | $ᵗ (TimeN → Rs)] ≤ _
    rw [split ⟨i, h.lt⟩]
    simp only [lo_step h, rej_cons, num_cons]
    by_cases hM : M q = true
    · simp only [hM, if_true, true_imp_iff]
      rcases m with _ | m
      · refine le_of_eq_of_le ?_ bot_le
        refine ENNReal.tsum_eq_zero.2 fun v => ?_
        rw [probEvent_eq_zero fun f _ h => absurd h.2 (Nat.succ_ne_zero _), mul_zero]
      · rw [pow_succ', ← rho_sum]
        refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
        split_ifs with ha
        · refine le_trans (probEvent_mono fun f _ e => ?_) (ih v (i + 1) m (h.next v))
          exact ⟨e.1.2, Nat.succ.inj e.2⟩
        · exact le_of_eq (probEvent_eq_zero fun f _ e => ha e.1.1)
    · simp only [hM, if_false, false_imp_iff, true_and, Nat.add_zero, Bool.false_eq_true]
      refine le_of_le_of_eq (ENNReal.tsum_le_tsum fun v => mul_le_mul_right (ih v (i + 1) m (h.next v)) _) (one_sum _)

/-- **At most `m` calls.** -/
theorem rej_ge (p : OracleComp HashSpec α) : ∀ i m, Short p i → (∀ g, num M (lo g p i) ≤ m) → rho A ^ m ≤ Pr[fun f => Rej A M (lo (stream f) p i) | $ᵗ (TimeN → Rs)] := by
  have r1 : rho A ≤ 1 := probEvent_le_one
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i m _ _
    refine (pow_le_one₀ bot_le r1).trans (le_of_eq ?_)
    rw [eq_comm, probEvent_eq_one_iff]
    exact ⟨by simp, fun f _ x hx => by cases hx⟩
  | query_bind q k ih =>
    intro i m h hn
    have h : Short (hQuery q >>= k) i := h
    change _ ≤ Pr[fun f => Rej A M (lo (stream f) (hQuery q >>= k) i) | $ᵗ (TimeN → Rs)]
    have hn : ∀ v g, num M (lo g (k v) (i + 1)) + (if M q = true then 1 else 0) ≤ m := fun v g => by
      have e := hn (Function.update g i v)
      have e1 : lo (Function.update g i v) (hQuery q >>= k) i = (q, v) :: lo g (k v) (i + 1) := by
        rw [lo_query, Function.update_self, lo, run_set, lr_congr (f := Function.update g i v) (g := g) _ _ fun j h1 _ => Function.update_of_ne (by omega) _ _]; rfl
      change num M (lo (Function.update g i v) (hQuery q >>= k) i) ≤ m at e
      rwa [e1, num_cons] at e
    rw [split ⟨i, h.lt⟩]
    simp only [lo_step h, rej_cons]
    by_cases hM : M q = true
    · simp only [hM, if_true, true_imp_iff] at hn ⊢
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hn 0 fun _ => 0; omega⟩
      rw [pow_succ', ← rho_sum]
      refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
      split_ifs with ha
      · exact (ih v (i + 1) m (h.next v) fun g => by have := hn v g; omega).trans (probEvent_mono fun f _ e => ⟨ha, e⟩)
      · exact bot_le
    · simp only [hM, if_false, false_imp_iff, true_and, Nat.add_zero, Bool.false_eq_true] at hn ⊢
      exact (one_sum _).symm.le.trans (ENNReal.tsum_le_tsum fun v => mul_le_mul_right (ih v (i + 1) m (h.next v) (hn v)) _)

/-- Number of `M` calls whose answer is in `B`. -/
def nb (B : Rs → Bool) (L : Lg) : Nat := L.countP fun x => M x.1 && B x.2
theorem nb_cons (B : Rs → Bool) {q : Query} {v : Rs} {L : Lg} : nb M B ((q, v) :: L) = nb M B L + if (M q && B v) = true then 1 else 0 := by simp [nb, List.countP_cons]
/-- Chance of an answer in `B`. -/
noncomputable def sig (B : Rs → Bool) : ℝ≥0∞ := Pr[fun a => B a = true | $ᵗ Rs]
theorem sig_sum (B : Rs → Bool) (x : ℝ≥0∞) : ∑' v, Pr[= v | $ᵗ Rs] * (if B v = true then x else 0) = sig B * x := by
  rw [sig, probEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun v => by split_ifs <;> simp

/-- **`j` answers in `B`** among at most `n` calls. -/
theorem bad_le (B : Rs → Bool) {s : ℝ≥0∞} (hs : 1 ≤ s) (p : OracleComp HashSpec α) : ∀ i j n, Short p i → (∀ g, num M (lo g p i) ≤ n) →
    s ^ j * Pr[fun f => j ≤ nb M B (lo (stream f) p i) | $ᵗ (TimeN → Rs)] ≤ (1 + sig B * s) ^ n := by
  have one : ∀ n, 1 ≤ (1 + sig B * s) ^ n := fun n => one_le_pow₀ le_self_add
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i j n _ _
    rcases j with _ | j
    · rw [pow_zero, one_mul]; exact probEvent_le_one.trans (one n)
    · have e : Pr[fun f => j + 1 ≤ nb M B (lo (stream f) (pure a : OracleComp HashSpec α) i) | $ᵗ (TimeN → Rs)] = 0 := probEvent_eq_zero fun f _ h => Nat.not_succ_le_zero j h
      rw [e, mul_zero]; exact bot_le
  | query_bind q k ih =>
    intro i j n h hn
    have h : Short (hQuery q >>= k) i := h
    change s ^ j * Pr[fun f => j ≤ nb M B (lo (stream f) (hQuery q >>= k) i) | $ᵗ (TimeN → Rs)] ≤ _
    have hn : ∀ v g, num M (lo g (k v) (i + 1)) + (if M q = true then 1 else 0) ≤ n := fun v g => by
      have e := hn (Function.update g i v)
      have e1 : lo (Function.update g i v) (hQuery q >>= k) i = (q, v) :: lo g (k v) (i + 1) := by
        rw [lo_query, Function.update_self, lo, run_set, lr_congr (f := Function.update g i v) (g := g) _ _ fun j h1 _ => Function.update_of_ne (by omega) _ _]; rfl
      change num M (lo (Function.update g i v) (hQuery q >>= k) i) ≤ n at e
      rwa [e1, num_cons] at e
    rw [split ⟨i, h.lt⟩, ← ENNReal.tsum_mul_left]
    simp only [lo_step h, nb_cons]
    by_cases hM : M q = true
    · simp only [hM, if_true, Bool.true_and] at hn ⊢
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hn 0 fun _ => 0; omega⟩
      have hn : ∀ v g, num M (lo g (k v) (i + 1)) ≤ n := fun v g => by have := hn v g; omega
      have e : (1 + sig B * s) ^ (n + 1) = ∑' v, Pr[= v | $ᵗ Rs] * ((1 + sig B * s) ^ n + if B v = true then s * (1 + sig B * s) ^ n else 0) := by
        simp only [mul_add]
        rw [ENNReal.tsum_add, one_sum, sig_sum, pow_succ]; ring
      rw [e]
      refine ENNReal.tsum_le_tsum fun v => ?_
      rw [mul_left_comm]
      refine mul_le_mul_right ?_ _
      by_cases hb : B v = true
      · simp only [hb, if_true]
        refine le_trans ?_ le_add_self
        rcases j with _ | j
        · rw [pow_zero, one_mul]
          exact probEvent_le_one.trans (hs.trans (le_mul_of_one_le_right' (one n)))
        · rw [pow_succ', mul_assoc]
          simp only [Nat.add_le_add_iff_right]
          exact mul_le_mul_right (ih v (i + 1) j n (h.next v) (hn v)) _
      · simp only [hb, if_false, Nat.add_zero, add_zero, Bool.false_eq_true]
        exact ih v (i + 1) j n (h.next v) (hn v)
    · simp only [hM, if_false, Nat.add_zero, Bool.false_eq_true, Bool.false_and] at hn ⊢
      refine le_of_le_of_eq (ENNReal.tsum_le_tsum fun v => ?_) (one_sum _)
      rw [mul_left_comm]
      exact mul_le_mul_right (ih v (i + 1) j n (h.next v) (hn v)) _
end

/-! ### Streams and tables -/

section
variable {α : Type}

/-- The program with its log. -/
def lgP : OracleComp HashSpec α → OracleComp HashSpec (α × Lg) :=
  OracleComp.construct (fun a => pure (a, [])) fun q _ next => do let a ← hQuery q; let r ← next a; pure (r.1, (q, a) :: r.2)

theorem lgP_query (q : Query) (k : Rs → OracleComp HashSpec α) : lgP (hQuery q >>= k) = (do
    let a ← hQuery q
    let r ← lgP (k a)
    pure (r.1, (q, a) :: r.2)) := rfl

theorem asked_lgP (h : Hash) (p : OracleComp HashSpec α) : asked h (lgP p) = asked h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change asked h (lgP (hQuery q >>= k)) = q :: asked h (k (h q))
    rw [lgP_query, S2795.Red.asked_bind, S2795.Red.asked_bind, ← ih]; simp
theorem eval_lgP (h : Hash) (p : OracleComp HashSpec α) : evalWithAnswerFn h (lgP p) = (evalWithAnswerFn h p, (asked h p).map fun q => (q, h q)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change evalWithAnswerFn h (lgP (hQuery q >>= k)) = (evalWithAnswerFn h (k (h q)), (q :: asked h (k (h q))).map fun q => (q, h q))
    rw [lgP_query, evalWithAnswerFn_bind, evalWithAnswerFn_bind, S2795.Scheme.evalWithAnswerFn_hQuery, ih]; rfl
theorem run_lgP (g : Nat → Rs) (p : OracleComp HashSpec α) : ∀ i, (runS g (lgP p) i).1 = ((runS g p i).1, lo g p i) := by
  induction p using OracleComp.inductionOn with
  | pure a => exact fun _ => rfl
  | query_bind q k ih =>
    intro i
    change (runS g (lgP (hQuery q >>= k)) i).1 = ((runS g (hQuery q >>= k) i).1, lo g (hQuery q >>= k) i)
    rw [lgP_query, PkI.run_query, PkB.runS_bind]
    change ((runS g (lgP (k (g i))) (i + 1)).1.1, (q, g i) :: (runS g (lgP (k (g i))) (i + 1)).1.2) = _
    rw [ih]; rfl

theorem new_lgP {p : OracleComp HashSpec α} (h : ∀ h, (asked h p).Nodup) : New ∅ (lgP p) := fun g _ => ⟨by rw [asked_lgP]; exact h g, fun _ _ => rfl⟩

/-- A run on a stream is a run on a hash, with the same log. -/
theorem hash_of {p : OracleComp HashSpec α} (hN : ∀ h, (asked h p).Nodup) (g : Nat → Rs) :
    ∃ h : Hash, evalWithAnswerFn h p = (runS g p 0).1 ∧ asked h p = (runS g p 0).2 ∧ (asked h p).map (fun q => (q, h q)) = lo g p 0 := by
  obtain ⟨h, -, -, h3⟩ := run_hash g (lgP p) ∅ 0 (new_lgP hN)
  rw [eval_lgP, run_lgP] at h3
  obtain ⟨e1, e2⟩ := Prod.mk.inj h3
  refine ⟨h, e1, ?_, e2⟩
  have := congrArg (List.map Prod.fst) e2
  rwa [lo, Unsent4.lr_fst, List.map_map, show Prod.fst ∘ (fun q => (q, h q)) = id from rfl, List.map_id] at this

theorem short_of {p : OracleComp HashSpec α} (hN : ∀ h, (asked h p).Nodup) (hl : ∀ h, (asked h p).length ≤ TIMES) : Short p 0 := fun g => by
  obtain ⟨h, -, e, -⟩ := hash_of hN g
  rw [← e, Nat.zero_add]; exact hl h

open Classical in
/-- **Streams and tables give every event of result and log the same chance.** -/
theorem law {p : OracleComp HashSpec α} (hN : ∀ h, (asked h p).Nodup) (hl : ∀ h, (asked h p).length ≤ TIMES) (E : α × Lg → Prop) (Q : Finset Query) (hQ : footprint (lgP p) ⊆ Q) :
    Pr[fun f => E ((runS (stream f) p 0).1, lo (stream f) p 0) | $ᵗ (TimeN → Rs)] =
      expectedValue (tableDraw Q) fun g => if E (evalWithAnswerFn (extend Q ∅ g) (lgP p)) then 1 else 0 := by
  have l := stream_law (lgP p) ∅ 0 (new_lgP hN) fun h _ => by rw [Nat.zero_add, asked_lgP]; exact hl h
  have e2 : Pr[fun f => E ((runS (stream f) p 0).1, lo (stream f) p 0) | $ᵗ (TimeN → Rs)] = Pr[E | (fun f => (runS (stream f) (lgP p) 0).1) <$> ($ᵗ (TimeN → Rs))] := by
    rw [probEvent_map]; exact congrArg (fun P => Pr[P | $ᵗ (TimeN → Rs)]) (funext fun f => by simp only [Function.comp, run_lgP])
  have e3 : Pr[E | (fun f => (runS (stream f) (lgP p) 0).1) <$> ($ᵗ (TimeN → Rs))] = Pr[E | (simulateQ HashSpec.randomOracle (lgP p)).run' ∅] :=
    probEvent_congr' (fun _ _ => Iff.rfl) (by rw [l, map_eq_bind_pure_comp]; rfl)
  have e4 : Pr[E | (simulateQ HashSpec.randomOracle (lgP p)).run' ∅] = Pr[fun x => E x.1 | roRun (lgP p) ∅] := by
    rw [StateT.run'_eq, probEvent_map]; rfl
  have e5 : Pr[fun x => E x.1 | roRun (lgP p) ∅] = expectedValue (roRun (lgP p) ∅) (fun x => if E x.1 then 1 else 0) := by
    rw [probEvent_eq_tsum_ite]; unfold expectedValue
    exact tsum_congr fun x => by by_cases hx : E x.1 <;> simp only [hx, if_true, if_false, mul_one, mul_zero]
  rw [e2, e3, e4, e5, ev_run (lgP p) Q hQ ∅ fun r => if E r then 1 else 0]
end

/-! ### The search -/

/-- Bound for `SKIP_K + 1` refused words among `n` offers. -/
noncomputable def many (A : Judge) (n : Nat) : ℝ≥0∞ := (1 + sig A.bad * 48) ^ n / 48 ^ (SKIP_K + 1)
/-- What a failed search shows on a good hash. -/
def Lost (A : Judge) (M : Query → Bool) (n : Nat) (L : Lg) : Prop := (Rej A M L ∧ num M L = n) ∨ SKIP_K + 1 ≤ nb M A.bad L

section
variable {c : Ctx} {A : Judge} {M : Query → Bool} {b n : Nat} {tl tr : Tr} {k : Nat} (hk : 0 < k) (hM : ∀ a b, M (c.ask k 0 0 a b) = true)
  (hN : ∀ j < k, ∀ i n a b, M (c.ask j i n a b) = false) (nd : ∀ h, (asked h (fullU c A (.join b n tl tr) k)).Nodup) (hT : n + (Tr.join b n tl tr).hard ≤ TIMES)
include hk hM hN nd hT

/-- The search fails exactly if every offer is rejected. -/
theorem none_iff (g : Nat → Rs) : (runS g (fullU c A (.join b n tl tr) k) 0).1 = none ↔ Rej A M (lo g (fullU c A (.join b n tl tr) k) 0) := by
  obtain ⟨h, e1, e2, e3⟩ := hash_of nd g
  rw [← e1, ← e3, rej_map]
  exact (full_log h c A M hM hk hN).1

/-- **Lower bound**: the search fails with chance at least `ρ ^ n`. -/
theorem fail_ge : rho A ^ n ≤ Pr[fun f => (runS (stream f) (fullU c A (.join b n tl tr) k) 0).1 = none | $ᵗ (TimeN → Rs)] := by
  simp only [none_iff hk hM hN nd hT]
  refine rej_ge A M _ 0 n (short_of nd fun h => (full_log h c A M hM hk hN).2.1.trans hT) fun g => ?_
  obtain ⟨h, -, -, e3⟩ := hash_of nd g
  rw [← e3, num, List.countP_map]
  exact (full_log h c A M hM hk hN).2.2.1

/-- `n` rejected offers, or `SKIP_K + 1` refused words. -/
theorem lost_le : Pr[fun f => Lost A M n (lo (stream f) (fullU c A (.join b n tl tr) k) 0) | $ᵗ (TimeN → Rs)] ≤ rho A ^ n + many A n := by
  have hs := short_of nd fun h => (full_log h c A M hM hk hN).2.1.trans hT
  refine (probEvent_or_le _ _ _).trans (add_le_add (rej_le A M _ 0 n hs) ?_)
  rw [many, ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)), mul_comm]
  refine bad_le M A.bad (by norm_num) _ 0 (SKIP_K + 1) n hs fun g => ?_
  obtain ⟨h, -, -, e3⟩ := hash_of nd g
  rw [← e3, num, List.countP_map]
  exact (full_log h c A M hM hk hN).2.2.1

omit nd hT in
theorem lost_of (h : Hash) (hw : WFt (.join b n tl tr)) (hg : Gd h c (.join b n tl tr) k 0) (e : evalWithAnswerFn h (fullU c A (.join b n tl tr) k) = none) :
    Lost A M n ((asked h (fullU c A (.join b n tl tr) k)).map fun q => (q, h q)) := by
  obtain ⟨f1, -, -, f4⟩ := full_log h c A M (b := b) (n := n) (tl := tl) (tr := tr) hM hk hN
  rcases f4 e hw hg with f | f
  · exact .inl ⟨(rej_map A M h _).2 (f1.1 e), by rw [num, List.countP_map]; exact f⟩
  · exact .inr (by rw [nb, List.countP_map]; exact f)

open Classical in
/-- **Failure law**: a twin or a short list, `n` rejected offers, or `SKIP_K + 1` refused words. -/
theorem fail_le (hc : AskInjAt c (.join b n tl tr) k 0) (hf : Signer.Fits (.join b n tl tr) k) (hw : WFt (.join b n tl tr)) (hb : Bits (.join b n tl tr)) :
    Pr[fun f => (runS (stream f) (fullU c A (.join b n tl tr) k) 0).1 = none | $ᵗ (TimeN → Rs)] ≤
      ENNReal.ofReal (Match.errG (1 / 2 ^ 126) (shp (.join b n tl tr))) + (rho A ^ n + many A n) := by
  set p := fullU c A (.join b n tl tr) k with hp
  set t := Tr.join b n tl tr with ht
  have hl : ∀ h, (asked h p).length ≤ TIMES := fun h => (full_log h c A M hM hk hN).2.1.trans hT
  set Q := footprint (lgP p) ∪ Finset.univ.image (cq c t k 0)
  have hQ : footprint (lgP p) ⊆ Q := Finset.subset_union_left
  have l1 := law nd hl (fun x => x.1 = none) Q hQ
  have l2 := law nd hl (fun x => Lost A M n x.2) Q hQ
  have b2 := lost_le hk hM hN nd hT
  rw [l2] at b2
  have b1 := (ev_orc c hc hf (c0 := ∅) (fun _ => rfl) Q (fun x => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      (fun o => if ¬ Match.Goodn merkleNodeOf rsd (shp t) o then (1 : ℝ) else 0) fun o => by split_ifs <;> norm_num).le.trans
      (ENNReal.ofReal_le_ofReal ((le_of_eq (Finset.expect_congr rfl fun o _ => by congr)).trans (Match.good_fail merkleNodeOf rsd (1 / 2 ^ 126) share_merkle (shp t) hw.shp hb.bal)))
  refine l1.le.trans (le_trans ?_ (add_le_add b1 b2))
  rw [← expectedValue_add]
  refine expectedValue_mono _ fun g => ?_
  set h := extend Q ∅ g
  simp only [eval_lgP]
  by_cases e : evalWithAnswerFn h p = none
  swap
  · rw [if_neg e]; exact bot_le
  rw [if_pos e]
  by_cases hF : Match.Goodn merkleNodeOf rsd (shp t) (orcT h c t k 0).1
  · rw [if_neg (not_not.2 hF), if_pos (lost_of hk hM hN h hw ((Gd_iff h c t k 0).2 hF) e)]; simp
  · rw [if_pos hF]; simp
end

end ShrincsGolfCandidate.S2769.Red.Leak
