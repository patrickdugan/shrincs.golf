import ShrincsGolfCandidate.Match.Tapered.CodeWCovFrontier
import ShrincsGolfCandidate.S2795.RedProjGen

/-! The live positions of a fixed oracle. The separate leaf tests run the
same searches as the signer. Their inputs come from that oracle, including
the actual FTS endpoints, cached sibling, and hypertree leaves. -/
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open S2795 (skSeedOf skPrfOf REJ_CAP)
open S2795.Scheme (evalWithAnswerFn_hQuery)
open S2795.Budgets (RCache roRun roRun_bind roRun_pure roRun_map OnlyQueries
  onlyQueries_bind onlyQueries_pure onlyQueries_mono roRun_preserves_fresh)
open Contest
open Contest.Retry (FreshAt Own key eq_leaf key_mono key_here)
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000

attribute [local irreducible] attemptM cachedTreeM saveM signTreeM ftsSignM openTopM
  counterM siblingM HT.rootM encode signLoopM leavesM makeTopM

variable (h : Hash) (seed : Seed) (t : Contest.Top) (p : Pos)

def probeM : ℕ → OracleComp HashSpec Bool
  | 0 => do
    let x ← saveM seed p 0
    let f ← ftsSignM ask (Digest.route (p,⟨0,by decide⟩)) seed
    let r ← counterM p x.leaf.node f.roots
    pure r.isNone
  | l+1 => do
    let x ← saveM seed p l
    let b ← siblingM seed t p (l+1)
    let r ← cachedTreeM seed p l x [] b
    pure r.isNone

def failed (l : ℕ) := evalWithAnswerFn h (probeM seed t p l)

theorem bottom_eq (d : Digest) :
    failed h seed t d.1 0 =
      (evalWithAnswerFn h (counterM d.1 (evalWithAnswerFn h (siblingM seed t d.1 0))
        (evalWithAnswerFn h (ftsSignM ask d.route seed)).roots)).isNone := by
  rw [failed,probeM,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_bind,
    evalWithAnswerFn_pure,saved_node _ _ _ _ t (by decide),
    roots_eq h (Digest.route (d.1,⟨0,by decide⟩)) d.route rfl seed]

theorem upper_eq (l : ℕ) (hl : l < 3) (ds : List ℕ) (hd : DigitsLt l ds) :
    failed h seed t p (l+1) =
      (evalWithAnswerFn h (signTreeM seed p l ds
        (evalWithAnswerFn h (siblingM seed t p (l+1))))).isNone := by
  rw [failed,probeM,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_bind,
    evalWithAnswerFn_pure,cached_eval]
  simp only [signTreeM,evalWithAnswerFn_bind,
    Wots.grouped_nodes h seed p l (by omega) [] (empty_digits _),
    Wots.grouped_nodes h seed p l (by omega) ds hd]
  generalize evalWithAnswerFn h (S2769.fullU ..) = v
  cases v <;> simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,Option.isNone_some]

theorem next_valid (l : ℕ) (ds : List ℕ) (above : Node)
    {o : OpenLayer} {ys : List ℕ}
    (e : evalWithAnswerFn h (signTreeM seed p l ds above) = some (o,ys)) :
    HT.validDigits (l+1) ys = true := by
  rw [signTreeM,evalWithAnswerFn_bind,evalWithAnswerFn_bind] at e
  generalize eq : evalWithAnswerFn h (S2769.fullU ..) = out at e
  cases out with
  | none => cases e
  | some q =>
    obtain ⟨-,zs,hy,hok⟩ := SearchProof.up_good h _ p l _ q eq
    dsimp only at e
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure,ask,evalWithAnswerFn_hQuery,hy,
      Option.getD_some,Option.some.injEq,Prod.mk.injEq] at e
    exact e.2 ▸ hok

/-- The word-search target and address only see the suffix starting
at the next hypertree leaf. -/
theorem upper_search (l : ℕ) (hl : l < 3) :
    failed h seed t p (l+1) =
      (evalWithAnswerFn h (S2769.fullU
        (up (context p l (Wots.treeNodes h seed p l)) p l)
        (judge (l+1) ((evalWithAnswerFn h (siblingM seed t p (l+1))).toNat % CT (l+1)))
        (treeShape l) (ht l))).isNone := by
  rw [upper_eq _ _ _ _ _ hl [] (empty_digits _)]
  simp only [signTreeM,evalWithAnswerFn_bind,
    Wots.grouped_nodes h seed p l (by omega) [] (empty_digits _)]
  generalize evalWithAnswerFn h (S2769.fullU ..) = v
  cases v <;> simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,Option.isNone_some,Option.isNone_none]

theorem probe_congr (q : Pos) (l : ℕ) (hl : l < 4) (e : key p l = key q l) :
    failed h seed t p l = failed h seed t q l := by
  cases l with
  | zero =>
    have he : p = q := Fin.ext (by simpa only [key,HT.span,Nat.div_one] using e)
    rw [he]
  | succ l =>
    have ht : HT.tree p l = HT.tree q l := e
    have hn : HT.tree p (l+1) = HT.tree q (l+1) := key_mono (Nat.le_succ _) e
    have hf := eq_leaf e
    have hs : siblingM seed t p (l+1) = siblingM seed t q (l+1) := by
      simp only [siblingM,coeffsM,atLeaf,hn,hf]
    have hh : Wots.treeNodes h seed p l = Wots.treeNodes h seed q l := by
      unfold Wots.treeNodes
      refine List.map_congr_left fun i _ => ?_
      simp only [Wots.node,Wots.coeff,atLeaf,coeffsM,ht]
    rw [upper_search h seed t p l (by omega),upper_search h seed t q l (by omega),hs,hh]
    simp only [up,context,HT.wordBlock,ht,hn,hf]

def rep (k : KeyLeaf) : Pos :=
  ⟨k.2 * HT.span k.1.val % positions,Nat.mod_lt _ (by decide)⟩

theorem rep_key (l : Fin 4) :
    key (rep (owner l p)) l.val = key p l.val := by
  have hlt := (Nat.div_mul_le_self p.val (HT.span l.val)).trans_lt p.isLt
  simp only [rep,owner,key,Nat.mod_eq_of_lt hlt,Nat.mul_div_cancel _ (HT.span_mul _ l.isLt).1]

def validKeys : Finset KeyLeaf :=
  Finset.univ.image fun x : Fin 4 × Pos => owner x.1 x.2

theorem own_mem (l : Fin 4) : owner l p ∈ validKeys :=
  Finset.mem_image.mpr ⟨(l,p),Finset.mem_univ _,rfl⟩

theorem rep_owner {k : KeyLeaf} (hk : k ∈ validKeys) : owner k.1 (rep k) = k := by
  obtain ⟨⟨l,p⟩,_,rfl⟩ := Finset.mem_image.mp hk
  exact Prod.ext rfl (rep_key p l)

def dead : Set KeyLeaf :=
  {k | k ∈ validKeys ∧ failed h seed t (rep k) k.1.val = true}

theorem dead_iff (l : Fin 4) :
    owner l p ∈ dead h seed t ↔ failed h seed t p l.val = true := by
  change (owner l p ∈ validKeys ∧ failed h seed t (rep (owner l p)) l.val = true) ↔ _
  rw [probe_congr _ _ _ _ p l.val l.isLt (rep_key p l),and_iff_right (own_mem p l)]

noncomputable def pool := usable (dead h seed t)

theorem mem_pool : p ∈ pool h seed t ↔ ∀ l : Fin 4, failed h seed t p l.val = false := by
  classical
  simp only [pool,usable,Finset.mem_filter,Finset.mem_univ,true_and,dead_iff,Bool.not_eq_true]

/-- A successful response opens exactly the nonce and the FTS proof for
the decoded rank. A rejection identifies an actual failed owner. -/
def outcome (n : Nonce) (d : Digest) : ℕ ⊕ Sig → Prop
  | .inl l => l < 4 ∧ failed h seed t d.1 l = true
  | .inr s => d.1 ∈ pool h seed t ∧ ∃ ctr ht,
    s = encode ((n.1,n.2,ctr),packFts (evalWithAnswerFn h (ftsSignM ask d.route seed)),ht)

theorem attempt_outcome (n : Nonce) (d : Digest) :
    outcome h seed t n d (evalWithAnswerFn h (attemptM seed t n d)) := by
  rw [attemptM,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_bind,
    saved_node h seed d.1 0 t (by decide)]
  have h0 := bottom_eq h seed t d
  generalize hx : evalWithAnswerFn h (counterM ..) = x at h0 ⊢
  rcases x with _|⟨ctr,ds⟩
  · exact ⟨by decide,h0⟩
  have h1 := upper_eq h seed t d.1 0 (by decide) ds
    (valid_digits_lt (counter_spec h _ _ _ hx).2.1)
  dsimp only
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,cached_eval,
    saved_node h seed d.1 1 t (by decide)]
  generalize ha : evalWithAnswerFn h (signTreeM ..) = x at h1 ⊢
  rcases x with _|⟨a,u⟩
  · exact ⟨by decide,h1⟩
  have h2 := upper_eq h seed t d.1 1 (by decide) u
    (valid_digits_lt (next_valid h seed d.1 0 ds _ ha))
  dsimp only
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,cached_eval,
    saved_node h seed d.1 2 t (by decide)]
  generalize hb : evalWithAnswerFn h (signTreeM ..) = x at h2 ⊢
  rcases x with _|⟨b,v⟩
  · exact ⟨by decide,h2⟩
  have h3 := upper_eq h seed t d.1 2 (by decide) v
    (valid_digits_lt (next_valid h seed d.1 1 u _ hb))
  dsimp only
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,cached_eval]
  generalize hc : evalWithAnswerFn h (signTreeM ..) = x at h3 ⊢
  rcases x with _|⟨c,z⟩
  · exact ⟨by decide,h3⟩
  dsimp only
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure,outcome]
  refine ⟨(mem_pool ..).mpr ?_,_,_,rfl⟩
  intro l
  fin_cases l
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem rejected {n : Nonce} {d : Digest} {l : ℕ}
    (e : evalWithAnswerFn h (attemptM seed t n d) = .inl l) :
    failed h seed t d.1 l = true ∧ d.1 ∉ pool h seed t := by
  have hv := attempt_outcome h seed t n d
  rw [e,outcome] at hv
  exact ⟨hv.2,fun a => Bool.false_ne_true (((mem_pool ..).mp a ⟨l,hv.1⟩).symm.trans hv.2)⟩

/-- Every skipped suffix is disjoint from the live pool. -/
def Safe (b3 : List ℕ) (b2 : List (ℕ × ℕ)) :=
  ∀ q ∈ pool h seed t, Retry.usablePos b3 b2 q

theorem safe_reject {b3 : List ℕ} {b2 : List (ℕ × ℕ)}
    (hs : Safe h seed t b3 b2) {l : ℕ} (hf : failed h seed t p l = true) :
    Safe h seed t (if l = 3 then HT.leaf p 3 :: b3 else b3)
      (if l = 2 then (HT.leaf p 3,HT.leaf p 2) :: b2 else b2) := by
  intro q hq
  have ne (k : Fin 4) (hk : l = k.val) : key p k.val ≠ key q k.val := by
    intro e
    rw [hk,probe_congr h seed t p q _ k.isLt e,(mem_pool ..).mp hq k] at hf
    exact Bool.false_ne_true hf
  have eq4 : key p 4 = key q 4 := by
    rw [key,key,HT.span_top,Nat.div_eq_of_lt p.isLt,Nat.div_eq_of_lt q.isLt]
  have eq3 (e : HT.leaf q 3 = HT.leaf p 3) : key p 3 = key q 3 := by
    rw [key_here p 3,key_here q 3,e,eq4]
  have hv := hs q hq
  constructor
  · split
    · rename_i e
      rw [List.mem_cons,not_or]
      exact ⟨fun he => ne 3 e (eq3 he),hv.1⟩
    · exact hv.1
  · split
    · rename_i e
      rw [List.mem_cons,not_or]
      refine ⟨fun he => ne 2 e ?_,hv.2⟩
      obtain ⟨h3,h2⟩ := Prod.mk.inj he
      change key p 2 = key q 2
      rw [key_here p 2,key_here q 2,eq3 h3,h2]
    · exact hv.2

variable (msg : Message) (r : Salt)
def readAt (i : Trial) := h (Scan.scanQuery msg r i)

def accepted (i : Trial) :=
  decodedLive (pool h seed t) (topTarget t) (fun _ => True) (readAt h msg r i)

def prefixFree (j : ℕ) := ∀ i : Trial, i.val < j → ¬ accepted h seed t msg r i

def first (i : Trial) (d : Digest) :=
  decodeHMsgTarget (topTarget t) (readAt h msg r i) = some d ∧
    d.1 ∈ pool h seed t ∧ prefixFree h seed t msg r i.val

theorem first_unique {i j : Trial} {d e : Digest}
    (hi : first h seed t msg r i d) (hj : first h seed t msg r j e) :
    i = j ∧ d = e := by
  have he : i = j := by
    rcases lt_trichotomy i.val j.val with hl|hl|hl
    · exact False.elim (hj.2.2 i hl ⟨d,hi.1,hi.2.1,trivial⟩)
    · exact Fin.ext hl
    · exact False.elim (hi.2.2 j hl ⟨e,hj.1,hj.2.1,trivial⟩)
  subst j
  exact ⟨rfl,Option.some.inj (hi.1.symm.trans hj.1)⟩

theorem prefix_next {i : Trial} (hp : prefixFree h seed t msg r i.val)
    (hs : ∀ d, decodeHMsgTarget (topTarget t) (readAt h msg r i) = some d →
      d.1 ∉ pool h seed t) : prefixFree h seed t msg r (i.val+1) := by
  rintro j hj ⟨d,hd,ha,-⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|he
  · exact hp _ hlt ⟨d,hd,ha,trivial⟩
  · cases Fin.ext he
    exact hs d hd ha

theorem first_live (fuel left : ℕ) (b3 : List ℕ) (b2 : List (ℕ × ℕ))
    (hf : fuel ≤ 2^CAP_POW) (hs : Safe h seed t b3 b2)
    (hp : prefixFree h seed t msg r (2^CAP_POW-fuel)) {s : Sig}
    (e : evalWithAnswerFn h (signLoopM seed msg t r fuel left b3 b2) = some s) :
    ∃ i d, first h seed t msg r i d ∧
      evalWithAnswerFn h (attemptM seed t (trialNonce r i) d) = .inr s := by
  induction fuel generalizing left b3 b2 with
  | zero => rw [signLoopM,evalWithAnswerFn_pure] at e; cases e
  | succ fuel ih =>
    let i := Retry.step fuel
    have hi : i.val+1 = 2^CAP_POW - fuel := Retry.next_step fuel hf
    have he : 2^CAP_POW - (fuel+1) = i.val := by omega
    rw [he] at hp
    have step (hh : ∀ d, decodeHMsgTarget (topTarget t) (readAt h msg r i) = some d →
        d.1 ∉ pool h seed t) : prefixFree h seed t msg r (2^CAP_POW-fuel) :=
      hi ▸ prefix_next h seed t msg r hp hh
    rw [signLoopM.eq_def] at e
    dsimp only at e
    rw [evalWithAnswerFn_bind,ask,evalWithAnswerFn_hQuery] at e
    split at e
    · rename_i hm
      refine ih _ _ _ (by omega) hs (step ?_) e
      intro d hd
      cases hm.symm.trans hd
    · rename_i d hm
      have miss (hd : d.1 ∉ pool h seed t) : prefixFree h seed t msg r (2^CAP_POW-fuel) := by
        refine step fun d' hx => ?_
        rw [← Option.some.inj (hm.symm.trans hx)]
        exact hd
      split at e
      · rename_i skip
        refine ih _ _ _ (by omega) hs (miss ?_) e
        intro hv
        obtain ⟨h3,h2⟩ := hs d.1 hv
        simp only [Bool.or_eq_true,List.contains_iff_mem] at skip
        exact skip.elim h3 h2
      · rw [evalWithAnswerFn_bind] at e
        split at e
        · rename_i sig hx
          rw [evalWithAnswerFn_pure,Option.some.injEq] at e
          subst sig
          have hy := attempt_outcome h seed t (trialNonce r i) d
          change evalWithAnswerFn h (attemptM seed t (trialNonce r i) d) = _ at hx
          rw [hx,outcome] at hy
          exact ⟨i,d,⟨hm,hy.1,hp⟩,hx⟩
        · rename_i l hx
          obtain ⟨hl,hn⟩ := rejected h seed t hx
          split at e
          · rw [evalWithAnswerFn_pure] at e; cases e
          · exact ih _ _ _ (by omega) (safe_reject h seed t _ hs hl) (miss hn) e

def saltAnswer (sk : SecretKey) (m : Message) := h (asQuery (saltBlock (skPrfOf sk) m))

/-- This predicate uses the line of the detached game, including the
cyclic wrap. Earlier positions must all fail the same live decoder. -/
def onLine (sk : SecretKey) (m : Message) (i : Trial) (d : Digest) : Prop :=
  let x := startCounter (saltAnswer h sk m)
  let a := fun j : ℕ => h (asQuery (msgBlock (counterNonce (x+j)) m))
  decodeHMsgTarget (topTarget t) (a i.val) = some d ∧ d.1 ∈ pool h (skSeedOf sk) t ∧
    ∀ j < i.val, ¬ decodedLive (pool h (skSeedOf sk) t) (topTarget t) (fun _ => True) (a j)

theorem line_iff (sk : SecretKey) (i : Trial) (d : Digest) :
    onLine h t sk msg i d ↔ first h (skSeedOf sk) t msg
      (Contest.low (2^SALT_BITS) (saltAnswer h sk msg).toNat) i d := by
  simp only [onLine,first,accepted,readAt,Scan.scanQuery,prefixFree]
  rw [counter_search _ i]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro hh j hj
    specialize hh j.val hj
    rwa [counter_search _ j] at hh
  · intro hh j hj
    let k : Trial := ⟨j,hj.trans i.isLt⟩
    change ¬ decodedLive _ _ _ (h (asQuery (msgBlock
      (counterNonce (startCounter (saltAnswer h sk msg)+k.val)) msg)))
    rw [counter_search _ k]
    exact hh k hj

theorem signed_line (sk : SecretKey) {s : Sig}
    (ht : evalWithAnswerFn h (makeTopM (skSeedOf sk)) = some t)
    (e : evalWithAnswerFn h (signIdeal sk msg) = some s) :
    ∃ i d, onLine h t sk msg i d ∧
      evalWithAnswerFn h (attemptM (skSeedOf sk) t
        (counterNonce (startCounter (saltAnswer h sk msg)+i.val)) d) = .inr s := by
  rw [signIdeal,evalWithAnswerFn_bind,ht] at e
  dsimp only at e
  rw [evalWithAnswerFn_bind,ask,evalWithAnswerFn_hQuery] at e
  obtain ⟨i,d,hf,ha⟩ := first_live h (skSeedOf sk) t msg _ _ _ _ _ le_rfl
    (by simp [Safe,Retry.usablePos]) (by simp [prefixFree]) e
  exact ⟨i,d,(line_iff h t msg sk i d).mpr hf,by rw [counter_search]; exact ha⟩

theorem line_unique (sk : SecretKey) {i j : Trial} {d e : Digest}
    (hi : onLine h t sk msg i d) (hj : onLine h t sk msg j e) :
    i = j ∧ d = e :=
  first_unique h _ t msg _ ((line_iff ..).mp hi) ((line_iff ..).mp hj)

theorem sibling_plain (l : ℕ) : OnlyQueries Budget.Plain (siblingM seed t p l) := by
  rw [siblingM]
  split
  · exact onlyQueries_pure _ _
  · exact onlyQueries_bind (Budget.coeffs_plain ..) fun _ =>
      onlyQueries_bind (Budget.build_plain ..) fun _ => onlyQueries_pure _ _

theorem probe_only {l : ℕ} (hl : l < 4) :
    OnlyQueries (fun q => Budget.Plain q ∨ Own p l q) (probeM seed t p l) := by
  cases l with
  | zero =>
    rw [probeM]
    exact onlyQueries_bind (onlyQueries_mono (fun _ => Or.inl) (Budget.save_plain ..)) fun _ =>
      onlyQueries_bind (onlyQueries_mono (fun _ => Or.inl) (Retry.fts_plain ..)) fun _ =>
      onlyQueries_bind (onlyQueries_mono (fun _ => Or.inr) (Retry.counter_only ..)) fun _ =>
        onlyQueries_pure _ _
  | succ l =>
    rw [probeM]
    exact onlyQueries_bind (onlyQueries_mono (fun _ => Or.inl) (Budget.save_plain ..)) fun _ =>
      onlyQueries_bind (onlyQueries_mono (fun _ => Or.inl) (sibling_plain ..)) fun _ =>
      onlyQueries_bind (Retry.cached_only _ _ (l := l) (by omega) ..) fun _ => onlyQueries_pure _ _

theorem preserve {l : ℕ} {c : RCache} {α : Type} {a : OracleComp HashSpec α}
    (hf : FreshAt p l c) (ha : OnlyQueries Budget.Plain a)
    {x : α × RCache} (hx : x ∈ support (roRun a c)) : FreshAt p l x.2 :=
  fun q hq => roRun_preserves_fresh ha hq.not_plain _ (hf q hq) x hx

theorem flag {α : Type} (a : OracleComp HashSpec (Option α)) (c : RCache) :
    Pr[fun x => x.1 = true | roRun (a >>= fun r => pure r.isNone) c] =
      Pr[fun x => x.1 = none | roRun a c] := by
  rw [roRun_bind]
  simp only [roRun_pure,← map_eq_pure_bind,probEvent_map,Function.comp_def,
    Option.isNone_iff_eq_none]

theorem probe_rate (l : Fin 4) (c : RCache) (hf : FreshAt p l.val c) :
    Pr[fun x => x.1 = true | roRun (probeM seed t p l.val) c] ≤
      ENNReal.ofReal (failureRate l) := by
  rcases l with ⟨_|l,hl⟩
  · rw [show (⟨0,hl⟩ : Fin 4) = 0 from rfl,rate_bottom]
    change Pr[fun x => x.1 = true | roRun (probeM seed t p 0) c] ≤ _
    rw [probeM,roRun_bind]
    refine probEvent_bind_le_of_forall_le fun y hy => ?_
    have fy := preserve p hf (Budget.save_plain ..) hy
    rw [roRun_bind]
    refine probEvent_bind_le_of_forall_le fun z hz => ?_
    have fz := preserve p fy (Retry.fts_plain ..) hz
    rw [flag]
    exact Contest.Counter.counter_failure p _ _ _ (fun _ _ => fz _ (Own.word 0 _ _ _ (by decide)))
  · rw [rate_upper _ (show 0 < l+1 by omega)]
    change Pr[fun x => x.1 = true | roRun (probeM seed t p (l+1)) c] ≤ _
    rw [probeM,roRun_bind]
    refine probEvent_bind_le_of_forall_le fun y hy => ?_
    have fy := preserve p hf (Budget.save_plain ..) hy
    rw [roRun_bind]
    refine probEvent_bind_le_of_forall_le fun z hz => ?_
    have fz := preserve p fy (sibling_plain ..) hz
    rw [flag]
    exact Offers.cached_failure _ p (by omega) _ _ _ _ (Retry.FreshAt.layer (by omega) fz)

/-- Check the intersection of any finite list of failures by evaluating
only its named searches. A surviving search short-circuits the test. -/
def checkM : List KeyLeaf → OracleComp HashSpec Bool
  | [] => pure true
  | k :: ks => do
    let b ← probeM seed t (rep k) k.1.val
    if b then checkM ks else pure false

theorem check_iff (xs : List KeyLeaf) (hv : ∀ k ∈ xs, k ∈ validKeys) :
    evalWithAnswerFn h (checkM seed t xs) = true ↔ ∀ k ∈ xs, k ∈ dead h seed t := by
  induction xs with
  | nil => simp [checkM]
  | cons k xs ih =>
    rw [checkM,evalWithAnswerFn_bind,List.forall_mem_cons]
    specialize ih (fun i hi => hv i (List.mem_cons_of_mem _ hi))
    have he : k ∈ dead h seed t ↔ evalWithAnswerFn h (probeM seed t (rep k) k.1.val) = true :=
      and_iff_right (hv k List.mem_cons_self)
    rw [he,← ih]
    split
    · rename_i hb
      exact (and_iff_right hb).symm
    · rename_i hb
      simp only [evalWithAnswerFn_pure,hb,false_and,Bool.false_eq_true]

theorem next_fresh {j k : KeyLeaf} (hj : j ∈ validKeys) (hk : k ∈ validKeys) (hne : j ≠ k)
    {c : RCache} (hf : FreshAt (rep k) k.1.val c) {x : Bool × RCache}
    (hx : x ∈ support (roRun (probeM seed t (rep j) j.1.val) c)) :
    FreshAt (rep k) k.1.val x.2 := by
  intro q hq
  refine roRun_preserves_fresh (probe_only seed t (rep j) j.1.isLt) ?_ c (hf q hq) x hx
  rintro (ha|ha)
  · exact hq.not_plain ha
  · apply hne
    exact (rep_owner hj).symm.trans (Eq.trans
      (show owner j.1 (rep j) = owner k.1 (rep k) from
        Prod.ext (Fin.ext (ha.unique hq).1) (ha.unique hq).2) (rep_owner hk))

theorem check_bound (xs : List KeyLeaf) (hn : xs.Nodup) (hv : ∀ k ∈ xs, k ∈ validKeys)
    (c : RCache) (hf : ∀ k ∈ xs, FreshAt (rep k) k.1.val c) :
    Pr[fun x => x.1 = true | roRun (checkM seed t xs) c] ≤
      ∏ k ∈ xs.toFinset, ENNReal.ofReal (failureRate k.1) := by
  induction xs generalizing c with
  | nil =>
    rw [List.toFinset_nil,Finset.prod_empty]
    exact probEvent_le_one
  | cons j xs ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hn
    have hv' : ∀ k ∈ xs, k ∈ validKeys := fun k hk => hv k (List.mem_cons_of_mem _ hk)
    rw [List.toFinset_cons,Finset.prod_insert (by simpa using hne),checkM,roRun_bind]
    refine (probEvent_bind_le_probEvent_mul ?_ ?_).trans
      (mul_le_mul' (probe_rate seed t (rep j) j.1 c (hf j List.mem_cons_self)) le_rfl)
    · intro x hx hb
      rw [if_pos hb]
      refine ih hnd hv' _ fun k hk => next_fresh seed t (hv _ List.mem_cons_self)
        (hv' _ hk) (fun e => hne (e.symm ▸ hk)) (hf _ (List.mem_cons_of_mem _ hk)) hx
    · intro x _ hb
      rw [if_neg hb,roRun_pure]
      simp

def checkTop (xs : List KeyLeaf) : Option Contest.Top → OracleComp HashSpec Bool
  | none => pure false
  | some top => checkM seed top xs

def hasFailures (xs : List KeyLeaf) := makeTopM seed >>= checkTop seed xs

def badKeys : Option Contest.Top → Set KeyLeaf
  | none => ∅
  | some top => dead h seed top

def faults : Set KeyLeaf := badKeys h seed (evalWithAnswerFn h (makeTopM seed))

theorem check_top_iff (s : Finset KeyLeaf) (hv : s ⊆ validKeys) (hs : s.Nonempty)
    (a : Option Contest.Top) :
    evalWithAnswerFn h (checkTop seed s.toList a) = true ↔ ∀ k ∈ s, k ∈ badKeys h seed a := by
  cases a with
  | none =>
    obtain ⟨k,hk⟩ := hs
    rw [checkTop,badKeys,evalWithAnswerFn_pure]
    exact ⟨fun x => False.elim (Bool.false_ne_true x),fun a => False.elim (a k hk)⟩
  | some top =>
    have he : ∀ k ∈ s.toList, k ∈ validKeys := fun k hk => hv (Finset.mem_toList.mp hk)
    rw [checkTop,badKeys,check_iff h seed top _ he]
    simp only [Finset.mem_toList]

theorem failures_iff (s : Finset KeyLeaf) (hv : s ⊆ validKeys) (hs : s.Nonempty) :
    evalWithAnswerFn h (hasFailures seed s.toList) = true ↔ ∀ k ∈ s, k ∈ faults h seed := by
  rw [hasFailures,evalWithAnswerFn_bind]
  exact check_top_iff h seed s hv hs _

theorem failures_bound (s : Finset KeyLeaf) (hv : s ⊆ validKeys) :
    Pr[fun x => x.1 = true | roRun (hasFailures seed s.toList) ∅] ≤
      ∏ k ∈ s, ENNReal.ofReal (failureRate k.1) := by
  rw [hasFailures,roRun_bind]
  refine probEvent_bind_le_of_forall_le ?_
  rintro ⟨_|v,c⟩ hc
  · dsimp only
    rw [checkTop,roRun_pure]
    simp
  · have he : ∀ k ∈ s.toList, k ∈ validKeys := fun k hk => hv (Finset.mem_toList.mp hk)
    refine (check_bound seed v _ (Finset.nodup_toList _) he c ?_).trans (by simp)
    intro k _ q hq
    exact roRun_preserves_fresh (Retry.from_top seed _ _ k.1.isLt hq) (fun a => a rfl) ∅ rfl _ hc

open S2795.Budgets (footprint probEvent_eager tableDraw)

/-- The finite support is a mathematical union. No enumeration of keys
or of subsets is used in the kernel. A larger domain can include arbitrary
adversary and verification footprints. -/
noncomputable def probeDomain : Finset Query :=
  validKeys.powerset.biUnion fun s => footprint (hasFailures seed s.toList)

theorem valid_faults : faults h seed ⊆ (validKeys : Set KeyLeaf) := by
  unfold faults
  generalize evalWithAnswerFn h (makeTopM seed) = a
  cases a with
  | none => exact Set.empty_subset _
  | some v => exact fun _ hk => hk.1

theorem actual_law (D : Finset Query) (hd : probeDomain seed ⊆ D) :
    FailureLaw (tableDraw D) (fun g => faults (S2795.Budgets.extend D ∅ g) seed) := by
  intro s
  by_cases hs : s.Nonempty
  · by_cases hv : s ⊆ validKeys
    · have he : footprint (hasFailures seed s.toList) ⊆ D :=
        Finset.Subset.trans (Finset.subset_biUnion_of_mem
          (fun a => footprint (hasFailures seed a.toList)) (Finset.mem_powerset.mpr hv)) hd
      have hb : Pr[fun b => b = true | withRandomOracle (hasFailures seed s.toList)] ≤
          ∏ k ∈ s, ENNReal.ofReal (failureRate k.1) := by
        rw [withRandomOracle,StateT.run'_eq,probEvent_map]
        exact failures_bound seed s hv
      rw [probEvent_eager _ _ _ he] at hb
      exact (probEvent_mono fun _ _ hh => (failures_iff _ seed s hv hs).mpr hh).trans hb
    · refine (probEvent_eq_zero ?_).le.trans zero_le
      exact fun g _ hh => hv fun k hk => valid_faults _ seed (hh k hk)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.prod_empty]
    exact probEvent_le_one

theorem actual_pool_tail (D : Finset Query) (hd : probeDomain seed ⊆ D) (b : Bool) :
    Pr[fun g => (usable (faults (S2795.Budgets.extend D ∅ g) seed)).card < GateC.Renewal.poolSize b |
      tableDraw D] ≤ ENNReal.ofReal (1 / (2 : ℝ)^tailBits b) :=
  pool_tail _ _ (actual_law seed D hd) b

theorem actual_pool (ht : evalWithAnswerFn h (makeTopM seed) = some t) :
    usable (faults h seed) = pool h seed t := by
  rw [faults,ht,badKeys]
  rfl

/-- The cap charge is for all messages together. Failure to build the
top is handled separately, as it is common to the entire key. -/
noncomputable def signDomain (sk : SecretKey) : Finset Query :=
  Finset.univ.biUnion fun m : Message => footprint (Completeness.afterTop sk m)

def capEvent (sk : SecretKey) : Prop :=
  (evalWithAnswerFn h (makeTopM (skSeedOf sk))).isSome = true ∧
    ∃ m, evalWithAnswerFn h (signIdeal sk m) = none

theorem cap_bound (sk : SecretKey) (D : Finset Query) (hd : signDomain sk ⊆ D) :
    Pr[fun g => capEvent (S2795.Budgets.extend D ∅ g) sk | tableDraw D] ≤
      ENNReal.ofReal (1 / 2^146) := by
  classical
  let bad := fun (m : Message) (g : D → Answer) =>
    evalWithAnswerFn (S2795.Budgets.extend D ∅ g) (Completeness.afterTop sk m) = false
  have upper (m : Message) : Pr[bad m | tableDraw D] ≤ ENNReal.ofReal (1 / 2^402) := by
    have he : footprint (Completeness.afterTop sk m) ⊆ D :=
      Finset.Subset.trans (Finset.subset_biUnion_of_mem
        (fun j => footprint (Completeness.afterTop sk j)) (Finset.mem_univ m)) hd
    have hb : Pr[= false | withRandomOracle (Completeness.afterTop sk m)] ≤
        ENNReal.ofReal (1 / 2^402) := by
      refine Budget.after_bound sk m ?_
      intro top r c hs
      have hi := Retry.initial hs
      exact (Retry.loop_failure (skSeedOf sk) top m r _ _ _ _ [] c le_rfl (by simp)
        (by simp) (by rw [Nat.sub_self]; exact hi)).trans Retry.final_tail
    rw [← probEvent_eq_eq_probOutput,probEvent_eager _ _ _ he] at hb
    exact hb
  refine le_trans ?_ ((probEvent_exists_finset_le_sum Finset.univ (tableDraw D) bad).trans
    ((Finset.sum_le_sum (fun m _ => upper m)).trans ?_))
  · refine probEvent_mono ?_
    rintro g _ ⟨ht,m,hm⟩
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ht
    refine ⟨m,Finset.mem_univ _,?_⟩
    unfold bad
    rw [Completeness.afterTop,evalWithAnswerFn_bind,hv]
    dsimp only
    rw [evalWithAnswerFn_map,hm]
    rfl
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_bitVec,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- The tree and the response to an accepted pair never read the salt or
HMsg tables. Expose this separation explicitly for fixed-oracle replay. -/
def TreeTag (q : Query) := 5 ≤ q.2.toNat % 256

def treeHash : Hash := fun q => if 5 ≤ q.2.toNat % 256 then h q else 0

theorem restrict_tree {α : Type} {a : OracleComp HashSpec α} (ha : OnlyQueries TreeTag a) :
    evalWithAnswerFn (treeHash h) a = evalWithAnswerFn h a :=
  S2795.Budgets.evalWithAnswerFn_congr_of_onlyQueries ha fun _ hq => if_pos hq

theorem only_plain {α : Type} {a : OracleComp HashSpec α} (hp : OnlyQueries Budget.Plain a) :
    OnlyQueries TreeTag a := onlyQueries_mono (fun _ hq => hq.1) hp

theorem own_tree {q : Query} {l : ℕ} (ho : Own p l q) : TreeTag q := by
  have hh := ho.tag
  unfold TreeTag
  omega

theorem only_part {α : Type} {l : ℕ} {a : OracleComp HashSpec α}
    (hp : OnlyQueries (fun q => Budget.Plain q ∨ Own p l q) a) :
    OnlyQueries TreeTag a :=
  onlyQueries_mono (fun _ hq => hq.elim (fun hv => hv.1) (own_tree p)) hp

theorem tree_top :
    evalWithAnswerFn (treeHash h) (makeTopM seed) = evalWithAnswerFn h (makeTopM seed) :=
  restrict_tree h (Budget.top_tags seed)

theorem tree_live : pool (treeHash h) seed t = pool h seed t := by
  ext q
  rw [mem_pool,mem_pool]
  exact forall_congr' fun l => by
    rw [failed,failed,restrict_tree h (only_part q (probe_only seed t q l.isLt))]

theorem tree_faults : faults (treeHash h) seed = faults h seed := by
  rw [faults,faults,tree_top]
  generalize evalWithAnswerFn h (makeTopM seed) = a
  cases a with
  | none => rfl
  | some v =>
    ext k
    change (k ∈ validKeys ∧ failed (treeHash h) seed v (rep k) k.1.val = true) ↔
      (k ∈ validKeys ∧ failed h seed v (rep k) k.1.val = true)
    rw [failed,failed,restrict_tree h (only_part _ (probe_only seed v _ k.1.isLt))]

theorem attempt_tags (n : Nonce) (d : Digest) :
    OnlyQueries TreeTag (attemptM seed t n d) := by
  rw [attemptM]
  refine onlyQueries_bind (only_plain (Budget.save_plain ..)) fun _ =>
    onlyQueries_bind (only_plain (Retry.fts_plain ..)) fun _ =>
    onlyQueries_bind (onlyQueries_mono (fun _ => own_tree _) (Retry.counter_only ..)) ?_
  rintro (_|⟨ctr,ds⟩)
  · exact onlyQueries_pure _ _
  refine onlyQueries_bind (only_plain (Budget.save_plain ..)) fun _ =>
    onlyQueries_bind (only_part _ (Retry.cached_only _ _ (l := 0) (by decide) ..)) ?_
  rintro (_|⟨a,u⟩)
  · exact onlyQueries_pure _ _
  refine onlyQueries_bind (only_plain (Budget.save_plain ..)) fun _ =>
    onlyQueries_bind (only_part _ (Retry.cached_only _ _ (l := 1) (by decide) ..)) ?_
  rintro (_|⟨b,v⟩)
  · exact onlyQueries_pure _ _
  refine onlyQueries_bind (only_plain (sibling_plain ..)) fun _ =>
    onlyQueries_bind (only_part _ (Retry.cached_only _ _ (l := 2) (by decide) ..)) ?_
  rintro (_|⟨c,z⟩)
  · exact onlyQueries_pure _ _
  exact onlyQueries_bind (only_plain (Retry.opening_plain ..)) fun _ => onlyQueries_pure _ _

def reply (x : Counter) (d : Digest) : Option Sig :=
  match evalWithAnswerFn h (attemptM seed t (counterNonce x) d) with
  | .inl _ => none
  | .inr s => some s

theorem reply_live (x : Counter) (d : Digest) :
    (reply h seed t x d).isSome = true ↔ d.1 ∈ pool h seed t := by
  unfold reply
  have ho := attempt_outcome h seed t (counterNonce x) d
  generalize he : evalWithAnswerFn h (attemptM ..) = a at ho ⊢
  cases a with
  | inl l =>
    exact ⟨fun h => False.elim (Bool.false_ne_true h),
      fun hp => False.elim ((rejected h seed t he).2 hp)⟩
  | inr s => exact ⟨fun _ => ho.1,fun _ => rfl⟩

theorem reply_tree (x : Counter) (d : Digest) :
    reply (treeHash h) seed t x d = reply h seed t x d := by
  rw [reply,reply,restrict_tree h (attempt_tags ..)]

/-- A detached signing response consists of a single accepted counter
and digest. The picker sees the salt answer and the HMsg line, and is
independent of the rejection cache and of the transmitted cuts. -/
def selects (a : Answer) (z : Counter × Digest) : Prop :=
  ∃ i : Trial, z.1 = startCounter a + i.val ∧
    first h seed t msg (Contest.low (2^SALT_BITS) a.toNat) i z.2

noncomputable def pick (a : Answer) : Option (Counter × Digest) := by
  classical
  exact if hx : ∃ z, selects h seed t msg a z then some hx.choose else none

theorem pick_iff (a : Answer) (z : Counter × Digest) :
    pick h seed t msg a = some z ↔ selects h seed t msg a z := by
  classical
  unfold pick
  split
  · rename_i he
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact he.choose_spec
    · rintro ⟨i,hi,hf⟩
      obtain ⟨j,hj,hg⟩ := he.choose_spec
      obtain ⟨rfl,hd⟩ := first_unique h seed t msg _ hg hf
      exact Prod.ext (hj.trans hi.symm) hd
  · rename_i he
    exact ⟨(by intro hx; cases hx),fun hx => False.elim (he ⟨z,hx⟩)⟩

noncomputable def respond (a : Answer) : Option Sig :=
  (pick h seed t msg a).bind fun z => reply (treeHash h) seed t z.1 z.2

theorem respond_eq (sk : SecretKey) {s : Sig}
    (ht : evalWithAnswerFn h (makeTopM (skSeedOf sk)) = some t)
    (e : evalWithAnswerFn h (signIdeal sk msg) = some s) :
    respond h (skSeedOf sk) t msg (saltAnswer h sk msg) = some s := by
  obtain ⟨i,d,hf,ha⟩ := signed_line h t msg sk ht e
  let z : Counter × Digest := (startCounter (saltAnswer h sk msg)+i.val,d)
  have hp := (pick_iff h (skSeedOf sk) t msg (saltAnswer h sk msg) z).mpr
    ⟨i,rfl,(line_iff ..).mp hf⟩
  rw [respond,hp,Option.bind_some]
  dsimp only [z]
  rw [reply_tree,reply,ha]

noncomputable def signOnce (sk : SecretKey) : OracleComp HashSpec (Option Sig) := do
  let a ← ask (saltBlock (skPrfOf sk) msg)
  pure (respond h (skSeedOf sk) t msg a)

def GoodKey (sk : SecretKey) :=
  evalWithAnswerFn h (makeTopM (skSeedOf sk)) = some t ∧ ¬ capEvent h sk

theorem once_eq (sk : SecretKey) (hg : GoodKey h t sk) :
    evalWithAnswerFn h (signIdeal sk msg) = evalWithAnswerFn h (signOnce h t msg sk) := by
  rw [signOnce,evalWithAnswerFn_bind,evalWithAnswerFn_pure,ask,evalWithAnswerFn_hQuery]
  cases e : evalWithAnswerFn h (signIdeal sk msg) with
  | none => exact False.elim (hg.2 ⟨Option.isSome_iff_exists.mpr ⟨t,hg.1⟩,msg,e⟩)
  | some s => exact (respond_eq h t msg sk hg.1 e).symm

open S2795.Transfer (calls calls_bind calls_pure calls_hQuery runFixed Programs Entries
  Dominates raw_dom bind_dom pure_dom interaction_dom verify_dom budget_dom experiment)
open S2795.Red (gameSk)

theorem once_calls (sk : SecretKey) :
    calls h (signOnce h t msg sk) = 1 := by
  rw [signOnce,calls_bind,calls_pure,ask,calls_hQuery]

theorem once_le (sk : SecretKey) (hg : GoodKey h t sk) :
    calls h (signOnce h t msg sk) ≤ calls h (signIdeal sk msg) := by
  rw [once_calls,signIdeal,calls_bind,hg.1]
  dsimp only
  rw [calls_bind,ask,calls_hQuery]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)

/-- Replacing one key's signer leaves key generation, verification,
random coins, hash calls and the entire signed-message log in place. -/
noncomputable def single (sk : SecretKey) : Programs sizes
  | .sign, (k,m) => if k = sk then signOnce h t m k else signIdeal k m
  | .keygen, x => idealProgram .keygen x
  | .verify, x => idealProgram .verify x

theorem entries (sk : SecretKey) (hg : GoodKey h t sk) :
    Entries h idealProgram (single h t sk) := by
  intro prog input
  cases prog with
  | keygen => exact S2795.Transfer.refl_dom h _
  | verify => exact S2795.Transfer.refl_dom h _
  | sign =>
    rcases input with ⟨k,m⟩
    change Dominates h (liftM (signIdeal k m))
      (liftM (if k = sk then signOnce h t m k else signIdeal k m))
    by_cases he : k = sk
    · rw [if_pos he]
      subst k
      exact raw_dom h _ _ (once_eq h t m sk hg) (once_le h t m sk hg)
    · rw [if_neg he]
      exact S2795.Transfer.refl_dom h _

variable (adv : Adversary sizes) (n : ℕ)

theorem single_dom (sk : SecretKey) (hg : GoodKey h t sk) :
    Dominates h (gameSk idealProgram adv sk) (gameSk (single h t sk) adv sk) := by
  have en := entries h t sk hg
  unfold gameSk
  apply bind_dom h (en .keygen sk)
  rintro (_|pk)
  · exact pure_dom h false
  · apply bind_dom h (interaction_dom h _ _ en sk (adv pk))
    rintro ⟨(_|forgery),log⟩
    · exact pure_dom h false
    · exact bind_dom h (verify_dom h _ _ en pk log forgery) (fun _ => pure_dom h _)

def won (r : Bool × ℕ) := r.1 = true ∧ r.2 ≤ n

noncomputable def replayGame (sk : SecretKey) : ProbComp (Bool × ℕ) :=
  (evalWithAnswerFn h (makeTopM (skSeedOf sk))).elim (pure (false,0))
    (fun top => runFixed h (gameSk (single h top sk) adv sk) 0)

def exceptional (sk : SecretKey) :=
  evalWithAnswerFn h (makeTopM (skSeedOf sk)) = none ∨ capEvent h sk

theorem single_le (sk : SecretKey) (he : ¬ exceptional h sk) :
    Pr[won n | runFixed h (gameSk idealProgram adv sk) 0] ≤
      Pr[won n | replayGame h adv sk] := by
  obtain ⟨ht,hc⟩ := not_or.mp he
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp ht
  unfold replayGame
  rw [hv,Option.elim_some]
  exact budget_dom h _ _ (single_dom h v adv sk ⟨hv,hc⟩) (fun b => b = true) n

noncomputable def domain (sk : SecretKey) :=
  S2795.Transfer.footprint (S2795.Transfer.count (gameSk idealProgram adv sk) 0) ∪
    ((footprint (makeTopM (skSeedOf sk)) ∪ signDomain sk) ∪ probeDomain (skSeedOf sk))

theorem exceptional_bound (sk : SecretKey) (D : Finset Query) (hd : domain adv sk ⊆ D) :
    Pr[fun g => exceptional (S2795.Budgets.extend D ∅ g) sk | tableDraw D] ≤
      ENNReal.ofReal (1 / 2^132) + ENNReal.ofReal (1 / 2^146) := by
  have hs := (Finset.union_subset_iff.mp (Finset.union_subset_iff.mp
    (Finset.union_subset_iff.mp hd).2).1)
  have ht := Budget.top_failure (skSeedOf sk)
  rw [← probEvent_eq_eq_probOutput,probEvent_eager _ _ _ hs.1] at ht
  exact (probEvent_or_le _ _ _).trans (add_le_add ht (cap_bound sk D hs.2))

abbrev Environment := SecretKey × Hash

noncomputable def draw (D : Finset Query) : ProbComp Environment := do
  let sk ← $ᵗ SecretKey
  (fun g => (sk,S2795.Budgets.extend D ∅ g)) <$> tableDraw D

def losses (e : Environment) := faults e.2 (skSeedOf e.1)

def Covers (D : Finset Query) := ∀ sk, domain adv sk ⊆ D

theorem covers_exists : ∃ D, Covers adv D := by
  classical
  have : Finite SecretKey := S2795.Red.finite_bitVec256
  let _ := Fintype.ofFinite SecretKey
  exact ⟨Finset.univ.biUnion (domain adv),
    fun sk => Finset.subset_biUnion_of_mem _ (Finset.mem_univ sk)⟩

theorem draw_law {D : Finset Query} (hd : Covers adv D) :
    FailureLaw (draw D) losses := by
  intro s
  rw [draw]
  refine probEvent_bind_le_of_forall_le fun sk _ => ?_
  rw [probEvent_map]
  exact actual_law (skSeedOf sk) D (Finset.union_subset_iff.mp
    (Finset.union_subset_iff.mp (hd sk)).2).2 s

noncomputable def penalty := ENNReal.ofReal (1 / 2^132) + ENNReal.ofReal (1 / 2^146)

theorem draw_exception {D : Finset Query} (hd : Covers adv D) :
    Pr[fun e => exceptional e.2 e.1 | draw D] ≤ penalty := by
  rw [draw]
  refine probEvent_bind_le_of_forall_le fun sk _ => ?_
  rw [probEvent_map]
  exact exceptional_bound adv sk D (hd sk)

noncomputable def costed (e : Environment) :=
  runFixed e.2 (gameSk idealProgram adv e.1) 0

noncomputable def costedOnce (e : Environment) := replayGame e.2 adv e.1

theorem draw_eq {D : Finset Query} (hd : Covers adv D) :
    Pr[won n | experiment idealProgram adv] = Pr[won n | draw D >>= costed adv] := by
  let body := fun sk => S2795.Transfer.count (gameSk idealProgram adv sk) 0
  have e : experiment idealProgram adv =
      (simulateQ S2795.Transfer.shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= body)).run' ∅ := by
    unfold body
    rw [← S2795.Red.count_lift]
    exact (S2795.Transfer.shared_count_eq_counted (S2795.Transfer.game idealProgram adv) ∅).symm
  have sub : S2795.Transfer.footprint (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= body) ⊆ D :=
    S2795.Red.footprint_lift_subset _ _ fun sk => (Finset.union_subset_iff.mp (hd sk)).1
  rw [e,← probEvent_evalSPMF,S2795.Transfer.shared_eager _ _ sub,probEvent_evalSPMF,
    probEvent_bind_eq_expectedValue,probEvent_bind_eq_expectedValue,draw,expectedValue_bind]
  simp only [S2795.Red.simulateQ_fixed_lift,probEvent_bind_eq_expectedValue,expectedValue_map]
  rw [S2795.Red.Gen.ev_swap]
  rfl

/-- Budgeted adaptive comparison on exactly the same draw used by the
failure law. This accounts for the top search and the all-message cap
before any upper bound on the detached game. -/
theorem experiment_le {D : Finset Query} (hd : Covers adv D) :
    Pr[won n | experiment idealProgram adv] ≤
      Pr[won n | draw D >>= costedOnce adv] + penalty := by
  classical
  rw [draw_eq adv n hd,probEvent_bind_eq_expectedValue,probEvent_bind_eq_expectedValue]
  refine le_trans ?_ (add_le_add le_rfl (draw_exception adv hd))
  rw [← expectedValue_ite_one,← expectedValue_add]
  refine expectedValue_mono _ fun e => ?_
  by_cases he : exceptional e.2 e.1
  · rw [if_pos he]
    exact probEvent_le_one.trans (le_add_self)
  · rw [if_neg he,add_zero]
    exact single_le _ adv n _ he

open Bgs4.Ext2899.R97 (Prm Adv)

def actualTarget (e : Environment) : Pos → Carry :=
  (evalWithAnswerFn (treeHash e.2) (makeTopM (skSeedOf e.1))).elim
    (fun _ => ⟨0,by decide⟩) topTarget

noncomputable def params (e : Environment) (other : ProbComp Bool) : Prm Counter Digest :=
  forKey (losses e) (actualTarget e) other

theorem actual_params (sk : SecretKey) (ht : evalWithAnswerFn h (makeTopM (skSeedOf sk)) = some t)
    (ha : (pool h (skSeedOf sk) t).Nonempty) (other : ProbComp Bool) :
    params (sk,h) other = det ha (topTarget t) other := by
  have he : actualTarget (sk,h) = topTarget t := by
    unfold actualTarget
    dsimp only
    rw [tree_top,ht,Option.elim_some]
  rw [params,he]
  unfold forKey
  simp only [losses,actual_pool h _ t ht,dif_pos ha]

noncomputable def residual (v : ENNReal) :=
  ENNReal.ofReal (1 + 1 / 2^80) *
    (v + ENNReal.ofReal ((n : ℝ) / (20000 * 2^127)))

theorem charge_exceptions (hn : 381547 ≤ n) (v : ENNReal) :
    residual n v + penalty ≤ reductionPrice n v := by
  have hl : (381547 : ℝ) ≤ n := by exact_mod_cast hn
  rw [residual,reductionPrice,mul_add,mul_add,add_assoc,add_assoc]
  refine add_le_add le_rfl ?_
  rw [penalty,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The remaining comparison is between the one-query signer game and
the detached game. Both use the actual live positions and top carry.
Extra simulator randomness may depend on the sampled environment. -/
def Comparison : Prop :=
  ∀ (a : Adversary sizes) (q : ℕ), 381547 ≤ q → q ≤ 2^127 →
    ∃ (D : Finset Query) (_ : Covers a D) (R : Type) (coins : Environment → ProbComp R)
      (other : Environment × R → ProbComp Bool)
      (sim : Environment × R → Adv Counter Message Digest),
      Pr[won q | draw D >>= costedOnce a] ≤ residual q
        (expectedValue (draw D >>= fun e => (fun r => (e,r)) <$> coins e)
          (fun er => keyExpense (params er.1 (other er)) (sim er) q))

theorem reduction_of_comparison (hs : Comparison) : PlantedReduction := by
  intro a q hlo hhi
  obtain ⟨D,hd,R,coins,other,sim,hb⟩ := hs a q hlo hhi
  let extra := fun e => (fun r => (e,r)) <$> coins e
  refine ⟨Environment × R,draw D >>= extra,fun er => losses er.1,
    fun er => params er.1 (other er),sim,?_,fun _ => forKey_live _ _ _,
    (experiment_le a q hd).trans ((add_le_add hb le_rfl).trans (charge_exceptions q hlo _))⟩
  refine extend_failures (draw_law a hd) ?_
  intro e er her
  unfold extra at her
  rw [support_map,Set.mem_image] at her
  obtain ⟨r,_,rfl⟩ := her
  exact Set.Subset.rfl

theorem secure_of_comparison (hs : Comparison) (hr : MeanTable)
    (hh : PathRest 1 waterCut) (hp : PairRest 1 waterCut) :
    S2795.Transfer.IdealSecure idealProgram :=
  secure_of_reduction (reduction_of_comparison hs) _ _ Nat.one_pos hr
    (extend_path hh) (extend_pair hp)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open S2795 (skSeedOf skPrfOf)
open Contest
open Bgs4.Ext2899.R97 (Prm Adv Core emptyCore ev_congr_S)
open S2795.Eager (Tabs accDist Absorbs ewalk etouch esignLookup ehqLookup TInv erun
  etouch_props esignLookup_props ehqLookup_props runO_eager ext_empty)
open S2795.Security.Proj (tab tab_absorb swap2 mem_support_tab unifFiber mem_support_unifFiber)
open S2795.Cost (detGameO)
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000

abbrev Point := Counter × Message
abbrev Values := Point → Option Digest
abbrev Ledger := Point → Option (Option Digest)

variable (P : Prm Counter Digest) (m : Message) (x : Counter) (V : Values)

def readWalk (n i : ℕ) (c : Ledger) :=
  (ewalk P m x V n i c).1.bind fun r => (V (r,m)).map fun d => (r,d)

def unseen (c : Ledger) := ∀ y a, c y = some a → V y = none

def earliest (i b : ℕ) (z : Counter × Digest) :=
  ∃ j, i ≤ j ∧ j < b ∧ z.1 = P.line x j ∧ V (z.1,m) = some z.2 ∧
    ∀ k, i ≤ k → k < j → V (P.line x k,m) = none

theorem walk_spec (n i : ℕ) (c : Ledger) (hc : unseen V c) (z : Counter × Digest) :
    readWalk P m x V n i c = some z ↔ earliest P m x V i (i+n) z := by
  induction n generalizing i c with
  | zero =>
    simp only [readWalk,ewalk,Option.bind_none,reduceCtorEq,earliest,Nat.add_zero]
    exact iff_of_false id fun ⟨j,hl,hu,_⟩ => (Nat.not_lt.mpr hl) hu
  | succ n ih =>
    have skip (hh : V (P.line x i,m) = none) :
        earliest P m x V i (i+n.succ) z ↔ earliest P m x V (i+1) (i+1+n) z := by
      constructor
      · rintro ⟨j,hl,hu,hx,hd,hk⟩
        have hne : i ≠ j := by
          rintro rfl
          rw [hx,hh] at hd
          cases hd
        exact ⟨j,by omega,by omega,hx,hd,fun k h => hk k (by omega)⟩
      · rintro ⟨j,hl,hu,hx,hd,hk⟩
        refine ⟨j,by omega,by omega,hx,hd,fun k hlo hhi => ?_⟩
        rcases Nat.eq_or_lt_of_le hlo with rfl|hle
        · exact hh
        · exact hk k hle hhi
    rw [readWalk,ewalk]
    cases he : c (P.line x i,m) with
    | some a =>
      rw [skip (hc _ _ he)]
      exact ih _ _ hc
    | none =>
      cases hv : V (P.line x i,m) with
      | none =>
        rw [skip hv]
        apply ih
        intro y a ha
        by_cases h : y = (P.line x i,m)
        · rwa [h]
        · rw [Function.update_of_ne h] at ha
          exact hc _ _ ha
      | some d =>
        simp only [Option.bind_some,hv,Option.map_some,Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨i,le_rfl,by omega,rfl,hv,fun k h1 h2 => by omega⟩
        · rintro ⟨j,hl,hu,hx,hd,hk⟩
          have he : i = j := by
            by_contra hn
            have hn' := hk i le_rfl (by omega)
            rw [hv] at hn'
            cases hn'
          subst j
          rw [hx,hv] at hd
          exact Prod.ext hx.symm (Option.some.inj hd)

variable {A : Finset Pos} (ha : A.Nonempty) (target : Pos → Carry) (other : ProbComp Bool)

/-- Exactly the digest observed at an HMsg coordinate, including failure
of the carry check and rejection of a position outside the live pool. -/
def filtered (A : Finset Pos) (target : Pos → Carry) (a : Answer) :=
  (decodeHMsgTarget target a).filter (fun d => decide (d.1 ∈ A))

theorem filter_some (a : Answer) (d : Digest) :
    filtered A target a = some d ↔ decodeHMsgTarget target a = some d ∧ d.1 ∈ A := by
  simp [filtered,Option.filter_eq_some_iff]

theorem filter_none (a : Answer) :
    filtered A target a = none ↔ ¬ decodedLive A target (fun _ => True) a := by
  rw [← Option.not_isSome_iff_eq_none,Option.isSome_iff_exists]
  simp only [filter_some,decodedLive,and_true]

theorem answer_law :
    𝒮[accDist (det ha target other)] =
      𝒮[filtered A target <$> ($ᵗ Answer : ProbComp Answer)] := by
  classical
  apply evalSPMF_ext
  intro g
  rw [accDist,probOutput_bind_eq_tsum,tsum_fintype,Fintype.sum_bool,probOutput_map]
  cases g with
  | none =>
    have zero : Pr[= none | (det ha target other).dist >>= fun d => pure (some d)] = 0 := by
      rw [probOutput_bind_eq_tsum]
      simp
    simp only [Bool.false_eq_true,ite_false,ite_true,zero,mul_zero,zero_add,
      probOutput_pure,mul_one,filter_none]
    simp only [det,probOutput_map,decide_eq_false_iff_not]
  | some d =>
    have out : Pr[= some d | (det ha target other).dist >>= fun g => pure (some g)] =
        Pr[fun g => g = d | liveDraw ha] := by
      rw [show ((det ha target other).dist >>= fun g => pure (some g)) =
        some <$> liveDraw ha from (map_eq_pure_bind ..).symm,probOutput_map]
      simp only [Option.some.injEq]
    simp only [Bool.false_eq_true,ite_false,ite_true,out,probOutput_pure,reduceCtorEq,
      mul_zero,add_zero]
    rw [← Bgs4.Ext2899.R97.Prm.accProb,det_accept,← live_probability ha]
    refine probEvent_congr' (fun a _ => ?_) rfl
    simp only [decodedLive,filter_some,← and_assoc,exists_eq_right]

local instance : Inhabited Digest := ⟨(origin,⟨0,by decide⟩)⟩

noncomputable def valueDraw (A : Finset Pos) (target : Pos → Carry) :=
  tab (fun _ : Point => filtered A target <$> ($ᵗ Answer : ProbComp Answer))

noncomputable def salts := tab (fun _ : Message => ($ᵗ Answer : ProbComp Answer))

noncomputable def startDraw := (fun a => startCounter ∘ a) <$> salts

noncomputable def tables : ProbComp (Tabs Counter Message Digest) := do
  let r ← startDraw
  let v ← valueDraw A target
  let a ← tab (fun _ : Point => (det ha target other).dist)
  pure ⟨r,v,a⟩

theorem table_absorbs : Absorbs (det ha target other) (tables ha target other) where
  r0 := by
    intro m γ k
    have upd (u : Message → Answer) (b : Answer) :
        Function.update (startCounter ∘ u) m (startCounter b) =
          startCounter ∘ Function.update u m b := by
      funext j
      by_cases he : j = m
      · subst j
        simp
      · simp [Function.update_of_ne he]
    unfold tables startDraw
    have eq : (det ha target other).r0Dist = startCounter <$> ($ᵗ Answer : ProbComp Answer) := rfl
    simp only [eq,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_apply,upd]
    exact tab_absorb (fun _ : Message => ($ᵗ Answer : ProbComp Answer)) m fun r =>
      valueDraw A target >>= fun v => tab (fun _ : Point => (det ha target other).dist) >>=
        fun a => k ⟨startCounter ∘ r,v,a⟩
  T := by
    intro p γ k
    unfold tables valueDraw
    simp only [bind_assoc,pure_bind]
    rw [Bgs4.Ext2899.R97ProbBase.evalSPMF_bind_left (answer_law ha target other),swap2]
    apply evalSPMF_bind_congr'
    intro r
    exact tab_absorb (fun _ : Point => filtered A target <$> ($ᵗ Answer : ProbComp Answer)) p
      fun v => tab (fun _ : Point => (det ha target other).dist) >>= fun a => k ⟨r,v,a⟩
  Gd := by
    intro p γ k
    unfold tables
    simp only [bind_assoc,pure_bind]
    rw [swap2]
    apply evalSPMF_bind_congr'
    intro r
    rw [swap2]
    apply evalSPMF_bind_congr'
    intro v
    exact tab_absorb (fun _ : Point => (det ha target other).dist) p fun a => k ⟨r,v,a⟩

/-- This is an identity for every adaptive detached adversary. Both
message lookups and signing requests use one table, with the counted
non-message queries preserved by the projection. -/
theorem adaptive_law (a : Adv Counter Message Digest) (q l : ℕ)
    (F : Core Counter Message Digest × ℕ → ENNReal)
    (hf : ∀ c b n, F ({c with otherBad := b},n) = F (c,n)) :
    expectedValue (detGameO (det ha target other) a q l) F =
      expectedValue (startDraw) fun r =>
        expectedValue (valueDraw A target) fun v =>
          F (erun (det ha target other) r v a q l emptyCore) := by
  have h := ev_congr_S (runO_eager (table_absorbs ha target other) a q l emptyCore F hf) id
  simp only [expectedValue_bind,expectedValue_pure,ext_empty,id] at h
  unfold detGameO
  simp only [expectedValue_bind,expectedValue_pure]
  refine h.trans ?_
  unfold tables
  simp only [expectedValue_bind,expectedValue_pure,Bgs4.Ext2899.R97.ev_const]

variable (h : Hash) (seed : Seed) (t : Contest.Top)

noncomputable def view (y : Point) := filtered (pool h seed t) (topTarget t)
  (h (asQuery (msgBlock (counterNonce y.1) y.2)))

theorem view_trial (a : Answer) (i : Trial) :
    view h seed t (startCounter a+i.val,m) =
      filtered (pool h seed t) (topTarget t)
        (readAt h m (Contest.low (2^SALT_BITS) a.toNat) i) := by
  unfold view
  dsimp only
  rw [counter_search]
  rfl

theorem walk_pick (a : Answer) (hp : (pool h seed t).Nonempty) :
    readWalk (det hp (topTarget t) other) m (startCounter a) (view h seed t)
      (2^CAP_POW) 0 (fun _ => none) = pick h seed t m a := by
  apply Option.ext
  intro z
  rw [walk_spec _ _ _ _ _ _ _ (by intro _ _ he; cases he),pick_iff,Nat.zero_add]
  constructor
  · rintro ⟨j,_,hj,hx,hd,hk⟩
    let i : Trial := ⟨j,hj⟩
    have he : z.1 = startCounter a + i.val := hx
    rw [he,view_trial,filter_some] at hd
    refine ⟨i,he,hd.1,hd.2,fun k hki => ?_⟩
    have hu : view h seed t (startCounter a + k.val,m) = none := hk k.val (Nat.zero_le _) hki
    rwa [view_trial,filter_none] at hu
  · rintro ⟨i,hi,hd,hp,hb⟩
    refine ⟨i.val,Nat.zero_le _,i.isLt,hi,?_,?_⟩
    · rw [hi,view_trial,filter_some]
      exact ⟨hd,hp⟩
    · intro j _ hj
      let k : Trial := ⟨j,hj.trans i.isLt⟩
      change view h seed t (startCounter a+k.val,m) = none
      rw [view_trial,filter_none]
      exact hb k hj

/-- The first accepted pair stays the same across adaptive HMsg lookups,
early hits, and repeated signing requests. -/
theorem sign_lookup (hp : (pool h seed t).Nonempty) (a : Message → Answer)
    (c : Core Counter Message Digest)
    (hc : TInv (det hp (topTarget t) other) (startCounter ∘ a) (view h seed t) c) :
    (esignLookup (view h seed t) m (etouch (det hp (topTarget t) other) m
      (startCounter ∘ a) (view h seed t) c)).1 = pick h seed t m (a m) := by
  obtain ⟨hi,ht,-⟩ := etouch_props _ m _ _ c hc
  rw [(esignLookup_props hi m ht).1,hi.hon m ht]
  exact walk_pick _ other h seed t (a m) hp

theorem adaptive_reply (hp : (pool h seed t).Nonempty) (a : Message → Answer)
    (c : Core Counter Message Digest)
    (hc : TInv (det hp (topTarget t) other) (startCounter ∘ a) (view h seed t) c) :
    ((esignLookup (view h seed t) m (etouch (det hp (topTarget t) other) m
      (startCounter ∘ a) (view h seed t) c)).1.bind fun z =>
        reply (treeHash h) seed t z.1 z.2) = respond h seed t m (a m) := by
  rw [sign_lookup _ _ _ _ _ _ _ _ hc]
  rfl

/-! Restoring raw answers. The auxiliary samples are indexed by both
the query and the decoder output. In particular a rejected point can
be queried repeatedly and still returns the identical 256-bit answer. -/
abbrev Fibers := Point × Option Digest → Answer

noncomputable def fiberDraw (A : Finset Pos) (target : Pos → Carry) :=
  tab fun y : Point × Option Digest => unifFiber (filtered A target) y.2

def restore (f : Fibers) (v : Values) (p : Point) := f (p,v p)

theorem restore_valid {v : Values} {f : Fibers}
    (hv : v ∈ support (valueDraw A target)) (hf : f ∈ support (fiberDraw A target))
    (p : Point) : filtered A target (restore f v p) = v p := by
  have hx := mem_support_tab hv p
  rw [support_map,Set.mem_image] at hx
  obtain ⟨w,_,hw⟩ := hx
  exact mem_support_unifFiber _ ⟨w,hw⟩ (mem_support_tab hf (p,v p))

theorem restore_update (f : Fibers) (v : Values) (p : Point) (d : Option Digest) (b : Answer) :
    Function.update (restore f v) p b =
      restore (Function.update f (p,d) b) (Function.update v p d) := by
  funext y
  by_cases he : y = p
  · subst y
    simp only [Function.update_self,restore]
  · simp only [restore,Function.update_of_ne he,
      Function.update_of_ne (show (y,v y) ≠ (p,d) from fun e => he (Prod.mk.inj e).1)]

noncomputable def restored (A : Finset Pos) (target : Pos → Carry) : ProbComp (Point → Answer) :=
  fiberDraw A target >>= fun f => valueDraw A target >>= fun v => pure (restore f v)

theorem restore_absorbs (A : Finset Pos) (p : Point) {γ : Type}
    (k : (Point → Answer) → ProbComp γ) :
    𝒮[($ᵗ Answer : ProbComp Answer) >>= fun b => restored A target >>= fun w =>
      k (Function.update w p b)] = 𝒮[restored A target >>= k] := by
  unfold restored
  simp only [bind_assoc,pure_bind]
  rw [S2795.Security.Proj.unif_fiber_split_bind (filtered A target)]
  trans 𝒮[(filtered A target <$> ($ᵗ Answer : ProbComp Answer)) >>= fun d =>
    fiberDraw A target >>= fun f => valueDraw A target >>= fun v =>
      k (restore f (Function.update v p d))]
  · apply evalSPMF_bind_congr'
    intro d
    trans 𝒮[unifFiber (filtered A target) d >>= fun b =>
      fiberDraw A target >>= fun f => valueDraw A target >>= fun v =>
        k (restore (Function.update f (p,d) b) (Function.update v p d))]
    · apply evalSPMF_bind_congr'
      intro b
      apply evalSPMF_bind_congr'
      intro f
      apply evalSPMF_bind_congr'
      intro v
      rw [restore_update f v p d b]
    exact tab_absorb (fun y : Point × Option Digest => unifFiber (filtered A target) y.2)
      (p,d) fun f => valueDraw A target >>= fun v => k (restore f (Function.update v p d))
  · rw [swap2]
    apply evalSPMF_bind_congr'
    intro f
    exact tab_absorb (fun _ : Point => filtered A target <$> ($ᵗ Answer : ProbComp Answer))
      p fun v => k (restore f v)

/-- Pointwise correctness of the raw-message projection in any reachable
eager state, including an early hit or an already signed message. -/
theorem raw_lookup {c : Core Counter Message Digest} {r : Message → Counter}
    (hc : TInv P r V c) (f : Fibers) :
    f ((x,m),(ehqLookup V x m (etouch P m r V c)).1) = restore f V (x,m) := by
  obtain ⟨hi,ht,-⟩ := etouch_props _ m _ _ _ hc
  rw [(ehqLookup_props hi x m ht).1]
  rfl

/-! Replace each coordinate by an independent draw while retaining all
other entries of the same finite random oracle. The sampling law may
depend on the tree, which is disjoint from the replaced coordinates. -/
open S2795.Budgets (tableDraw)
open S2795.Security.Proj (extend_empty_update)

section Replace
variable {I : Type} [DecidableEq I] (addr : I → Query)

noncomputable def overwrite (s : Finset I) (b : Hash) (u : I → Answer) : Hash := by
  classical
  exact fun q => if hq : ∃ i ∈ s, addr i = q then u hq.choose else b q

omit [DecidableEq I] in
theorem overwrite_at (hi : Function.Injective addr) {i : I} {s : Finset I} (hs : i ∈ s)
    (b : Hash) (u : I → Answer) : overwrite addr s b u (addr i) = u i := by
  have he : ∃ j ∈ s, addr j = addr i := ⟨i,hs,rfl⟩
  rw [overwrite,dif_pos he,hi he.choose_spec.2]

omit [DecidableEq I] in
theorem overwrite_off {s : Finset I} {q : Query} (hne : ∀ i ∈ s, addr i ≠ q)
    (b : Hash) (u : I → Answer) : overwrite addr s b u q = b q := by
  rw [overwrite,dif_neg (by simpa only [not_exists,not_and] using hne)]

theorem overwrite_insert (hi : Function.Injective addr) {i : I} {s : Finset I} (hs : i ∉ s)
    (b : Hash) (u : I → Answer) (a : Answer) :
    overwrite addr (insert i s) b (Function.update u i a) =
      overwrite addr s (Function.update b (addr i) a) u := by
  funext q
  by_cases h : q = addr i
  · subst q
    rw [overwrite_at addr hi (Finset.mem_insert_self ..),Function.update_self,
      overwrite_off addr (q := addr i) (s := s) (fun j hj e => hs (hi e ▸ hj)),Function.update_self]
  · by_cases he : ∃ j ∈ s, addr j = q
    · obtain ⟨j,hj,rfl⟩ := he
      rw [overwrite_at addr hi (Finset.mem_insert_of_mem hj),overwrite_at addr hi hj,
        Function.update_of_ne (show j ≠ i from fun e => hs (e ▸ hj))]
    · have hn : ∀ j ∈ s, addr j ≠ q := fun j hj e => he ⟨j,hj,e⟩
      have hn' : ∀ j ∈ insert i s, addr j ≠ q := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hv
        · exact Ne.symm h
        · exact hn j hv
      rw [overwrite_off addr hn',overwrite_off addr hn,Function.update_of_ne h]

omit [DecidableEq I] in
theorem overwrite_tree (ht : ∀ i, ¬ TreeTag (addr i)) (s : Finset I)
    (b : Hash) (u : I → Answer) :
    treeHash (overwrite addr s b u) = treeHash b := by
  funext q
  unfold treeHash
  split
  · rename_i he
    exact overwrite_off addr (fun i _ e => ht i (e.symm ▸ he)) b u
  · rfl

def AbsorbsAt (sampler : Hash → ProbComp (I → Answer)) :=
  ∀ b i (γ : Type) (k : (I → Answer) → ProbComp γ),
    𝒮[($ᵗ Answer : ProbComp Answer) >>= fun a => sampler b >>= fun u =>
      k (Function.update u i a)] = 𝒮[sampler b >>= k]

theorem replace_law (hi : Function.Injective addr) (ht : ∀ i, ¬ TreeTag (addr i))
    (sampler : Hash → ProbComp (I → Answer)) (hs : AbsorbsAt sampler)
    (D : Finset Query) (s : Finset I) (hd : ∀ i ∈ s, addr i ∈ D)
    {γ : Type} (k : Hash → ProbComp γ) :
    𝒮[tableDraw D >>= fun g => k (S2795.Budgets.extend D ∅ g)] =
      𝒮[tableDraw D >>= fun g =>
        let b := S2795.Budgets.extend D ∅ g
        sampler (treeHash b) >>= fun u => k (overwrite addr s b u)] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply evalSPMF_bind_congr'
    intro g
    have he (b : Hash) (u : I → Answer) : overwrite addr ∅ b u = b :=
      funext fun _ => overwrite_off addr (by simp) b u
    simp only [he]
    exact (S2795.Eager.const_bind _ _).symm
  | @insert i s hn ih =>
    have hiD := hd i (Finset.mem_insert_self ..)
    let p : D := ⟨addr i,hiD⟩
    let F := fun g : D → Answer =>
      let b := S2795.Budgets.extend D ∅ g
      sampler (treeHash b) >>= fun u => k (overwrite addr s b u)
    refine (ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))).trans ?_
    have hres : 𝒮[($ᵗ Answer : ProbComp Answer) >>= fun a =>
        tableDraw D >>= fun g => F (Function.update g p a)] = 𝒮[tableDraw D >>= F] := by
      let _ := S2795.Budgets.tableSampler D
      exact S2795.Budgets.absorb p F
    refine hres.symm.trans ?_
    rw [swap2]
    apply evalSPMF_bind_congr'
    intro g
    let b := S2795.Budgets.extend D ∅ g
    refine Eq.trans ?_ (hs (treeHash b) i γ (fun u => k (overwrite addr (insert i s) b u)))
    apply evalSPMF_bind_congr'
    intro a
    have he : treeHash (Function.update b (addr i) a) = treeHash b := by
      funext q
      unfold treeHash
      split
      · rename_i hq
        exact Function.update_of_ne (show q ≠ addr i from fun e => ht i (e ▸ hq)) _ _
      · rfl
    unfold F
    dsimp only
    rw [← extend_empty_update D g (addr i) hiD a]
    simp only [overwrite_insert addr hi hn,he,b]

end Replace

def saltAddr (sk : SecretKey) (j : Message) := asQuery (saltBlock (skPrfOf sk) j)
def messageAddr (p : Point) := asQuery (msgBlock (counterNonce p.1) p.2)

theorem salt_inj (sk : SecretKey) : Function.Injective (saltAddr sk) := by
  intro i j e
  have he := congrArg (fun q : Query => q.2.toNat) e
  change (saltBlock (skPrfOf sk) i).toNat = (saltBlock (skPrfOf sk) j).toNat at he
  have low (m : Message) : (saltBlock (skPrfOf sk) m).toNat =
      2 + 2^64 * ((skPrfOf sk).toNat + 2^128 * m.toNat) := by
    rw [saltBlock,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    have := (skPrfOf sk).isLt
    have := m.isLt
    omega
  rw [low,low] at he
  exact BitVec.eq_of_toNat_eq (by omega)

theorem query_inj : Function.Injective asQuery := by
  intro i j he
  have hq := congrArg (fun q : Query => q.2.toNat) he
  exact BitVec.eq_of_toNat_eq hq

theorem message_inj : Function.Injective messageAddr := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  have hb : msgBlock (counterNonce x) i = msgBlock (counterNonce y) j :=
    query_inj he
  obtain ⟨hx,hj⟩ := msgBlock_inj hb
  have hxy := congrArg nonceNum hx
  rw [counter_number,counter_number] at hxy
  exact Prod.ext (ZMod.val_injective _ hxy) hj

theorem salt_low (sk : SecretKey) (i : Message) : ¬ TreeTag (saltAddr sk i) := by
  rw [TreeTag,saltAddr,Budget.salt_tag]
  decide

theorem message_low (p : Point) : ¬ TreeTag (messageAddr p) := by
  rw [TreeTag,messageAddr,Budget.msg_tag]
  decide

theorem separate (sk : SecretKey) (j : Message) (p : Point) :
    saltAddr sk j ≠ messageAddr p := by
  intro e
  have hq := congrArg (fun q : Query => q.2.toNat % 256) e
  simp only [saltAddr,messageAddr,Budget.salt_tag,Budget.msg_tag] at hq
  cases hq

noncomputable def install (sk : SecretKey) (b : Hash)
    (a : Message → Answer) (w : Point → Answer) :=
  overwrite (saltAddr sk) Finset.univ (overwrite messageAddr Finset.univ b w) a

theorem install_salt (sk : SecretKey) (a : Message → Answer) (w : Point → Answer) :
    saltAnswer (install sk h a w) sk m = a m :=
  overwrite_at (saltAddr sk) (salt_inj sk) (Finset.mem_univ m)
    (overwrite messageAddr Finset.univ h w) a

theorem install_msg (sk : SecretKey) (a : Message → Answer) (w : Point → Answer) (p : Point) :
    install sk h a w (messageAddr p) = w p := by
  rw [install,overwrite_off _ (fun j _ => separate sk j p),
    overwrite_at _ message_inj (Finset.mem_univ _)]

theorem install_tree (sk : SecretKey) (a : Message → Answer) (w : Point → Answer) :
    treeHash (install sk h a w) = treeHash h := by
  rw [install,overwrite_tree _ (salt_low sk),overwrite_tree _ message_low]

theorem actual_loss_tree (sk : SecretKey) :
    losses (sk,treeHash h) = losses (sk,h) := tree_faults h _

theorem actual_target_tree (sk : SecretKey) :
    actualTarget (sk,treeHash h) = actualTarget (sk,h) := by
  unfold actualTarget
  dsimp only
  rw [tree_top (treeHash h)]

def Full (D : Finset Query) := ∀ b, asQuery b ∈ D

theorem full_domain (adv : Adversary sizes) : ∃ D, Covers adv D ∧ Full D := by
  classical
  obtain ⟨D,hd⟩ := covers_exists adv
  exact ⟨D ∪ Finset.univ.image asQuery,fun sk => (hd sk).trans Finset.subset_union_left,
    fun b => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩)⟩

/-- Exact full-table resampling for an arbitrary continuation. The decoder
is determined by the tree of this key, even when the pool is empty. -/
theorem resample (sk : SecretKey) (D : Finset Query) (hd : Full D)
    {γ : Type} (k : Hash → ProbComp γ) :
    𝒮[tableDraw D >>= fun g => k (S2795.Budgets.extend D ∅ g)] =
      𝒮[tableDraw D >>= fun g =>
        let b := S2795.Budgets.extend D ∅ g
        restored (usable (losses (sk,b))) (actualTarget (sk,b)) >>= fun w =>
          salts >>= fun a => k (install sk b a w)] := by
  have hs : AbsorbsAt (I := Message) (fun _ => salts) :=
    fun _ i _ f => tab_absorb (fun _ : Message => ($ᵗ Answer : ProbComp Answer)) i f
  let S := fun b : Hash => restored (usable (losses (sk,b))) (actualTarget (sk,b))
  have hr : AbsorbsAt S := fun _ p _ f => restore_absorbs _ _ p f
  refine (replace_law _ (salt_inj sk) (salt_low sk) _ hs D Finset.univ (fun _ _ => hd _) k).trans ?_
  have he := replace_law _ message_inj message_low S hr D Finset.univ (fun _ _ => hd _)
    (fun b => salts >>= fun a => k (overwrite (saltAddr sk) Finset.univ b a))
  simpa only [S,actual_loss_tree,actual_target_tree,install] using he

noncomputable def projected (adv : Adversary sizes) (e : Environment) : ProbComp (Bool × ℕ) := do
  let f ← fiberDraw (usable (losses e)) (actualTarget e)
  let v ← valueDraw (usable (losses e)) (actualTarget e)
  let a ← salts
  replayGame (install e.1 e.2 a (restore f v)) adv e.1

theorem projection_eq (adv : Adversary sizes) (D : Finset Query) (hd : Full D) :
    𝒮[draw D >>= costedOnce adv] = 𝒮[draw D >>= projected adv] := by
  unfold draw
  rw [bind_assoc,bind_assoc]
  apply evalSPMF_bind_congr'
  intro sk
  have he := resample sk D hd (fun b => replayGame b adv sk)
  simpa only [costedOnce,projected,map_eq_bind_pure_comp,Function.comp_apply,bind_assoc,
    pure_bind,restored] using he

/-- An unconditional comparison of the real budgeted experiment with
a game on three sampled tables. All adversary queries, randomness,
signature logs and the verification check remain inside the game. -/
theorem experiment_projected (adv : Adversary sizes) (n : ℕ)
    (D : Finset Query) (hd : Covers adv D) (hf : Full D) :
    Pr[won n | S2795.Transfer.experiment idealProgram adv] ≤ Pr[won n | draw D >>= projected adv] + penalty := by
  have he := experiment_le adv n hd
  rw [← probEvent_evalSPMF (p := won n) (mx := draw D >>= costedOnce adv),
    projection_eq adv D hf,probEvent_evalSPMF] at he
  exact he

open Bgs4.Ext2899.R97 (detGame)
open S2795.Cost (detBadH detGame_eq_detGameO r97Cost)

open Classical in
noncomputable def bill (y : Core Counter Message Digest × ℕ) :=
  (if detBadH covL y.1 then (1 : ENNReal) else 0) + ENNReal.ofReal queryCharge * y.2

theorem bill_eq (a : Adv Counter Message Digest) (q : ℕ) :
    keyExpense P a q = expectedValue (detGameO P a q LIFETIME) bill := by
  classical
  rw [keyExpense,r97Cost,detGame_eq_detGameO,probEvent_bind_eq_expectedValue]
  unfold bill
  rw [expectedValue_add,Bgs4.Ext2899.R97.ev_const_mul]
  congr 1
  apply expectedValue_congr_of_support
  intro y _
  by_cases hy : detBadH covL y.1 <;> simp [hy]

theorem bill_law (a : Adv Counter Message Digest) (q : ℕ) :
    keyExpense (det ha target other) a q =
      expectedValue salts fun r => expectedValue (valueDraw A target) fun v =>
        bill (erun (det ha target other) (startCounter ∘ r) v a q LIFETIME emptyCore) := by
  rw [bill_eq,adaptive_law ha target other a q LIFETIME bill (by intros; rfl),
    startDraw,expectedValue_map]

theorem install_pool (sk : SecretKey) (a : Message → Answer) (w : Point → Answer) :
    pool (install sk h a w) seed t = pool h seed t := by
  rw [← tree_live (install sk h a w) seed t,install_tree,tree_live]

theorem install_view (sk : SecretKey) (a : Message → Answer) {f : Fibers}
    (hv : V ∈ support (valueDraw (pool h seed t) (topTarget t)))
    (hf : f ∈ support (fiberDraw (pool h seed t) (topTarget t))) :
    view (install sk h a (restore f V)) seed t = V := by
  funext p
  unfold view
  rw [install_pool]
  change filtered _ _ (install sk h a (restore f V) (messageAddr p)) = _
  rw [install_msg]
  exact restore_valid _ hv hf p

/-- Signing in the counted game on the restored oracle agrees at every
state satisfying the detached invariant. The auxiliary raw answers do
not enter the computation of the signature from the accepted pair. -/
theorem install_sign (sk : SecretKey) (a : Message → Answer) {f : Fibers}
    (hp : (pool h (skSeedOf sk) t).Nonempty)
    (hv : V ∈ support (valueDraw (pool h (skSeedOf sk) t) (topTarget t)))
    (hf : f ∈ support (fiberDraw (pool h (skSeedOf sk) t) (topTarget t)))
    (c : Core Counter Message Digest)
    (hc : TInv (det hp (topTarget t) other) (startCounter ∘ a) V c) :
    let b := install sk h a (restore f V)
    evalWithAnswerFn b (signOnce b t m sk) =
      (esignLookup V m (etouch (det hp (topTarget t) other) m (startCounter ∘ a) V c)).1.bind
        fun z => reply (treeHash h) (skSeedOf sk) t z.1 z.2 := by
  let b := install sk h a (restore f V)
  have he : pool b (skSeedOf sk) t = pool h (skSeedOf sk) t := install_pool ..
  have hv' : view b (skSeedOf sk) t = V := install_view V h _ t sk a hv hf
  have hs : saltAnswer b sk m = a m := install_salt ..
  have ht : treeHash b = treeHash h := install_tree ..
  have hgame : ∀ (A B : Finset Pos) (eq : A = B) (hA : A.Nonempty) (hB : B.Nonempty),
      det hA (topTarget t) other = det hB (topTarget t) other := by
    intro A B eq hA hB
    subst B
    rfl
  have hb : (pool b (skSeedOf sk) t).Nonempty := he.symm ▸ hp
  have hg := hgame _ _ he hb hp
  have hi : TInv (det hb (topTarget t) other) (startCounter ∘ a) (view b (skSeedOf sk) t) c := by
    rw [hv',hg]
    exact hc
  have hx := adaptive_reply m other b _ t hb a c hi
  rw [hg,hv',ht] at hx
  change evalWithAnswerFn b (signOnce b t m sk) = _
  rw [signOnce,evalWithAnswerFn_bind,evalWithAnswerFn_pure,ask,S2795.Scheme.evalWithAnswerFn_hQuery]
  change respond b _ _ _ (saltAnswer b sk m) = _
  rw [hs]
  exact hx.symm

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open S2795 (skSeedOf skPrfOf)
open S2795.Transfer (calls runFixed runFixed_bind runFixed_query runFixed_pure runFixed_liftM
  interaction_dom signingOracle signingOracle_run fixed checkForgery interact)
open S2795.Security.Proj (tab tab_absorb)
open S2795.Red (gameSk)
open Bgs4.Ext2899.R97 (Adv Core emptyCore)
open S2795.Eager (TInv etouch_props esignLookup_props ehqLookup_props etouch ehqLookup esignLookup erun Grow IsSignedAt)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 650000
set_option exponentiation.threshold 1000000
set_option backward.isDefEq.respectTransparency false

abbrev PlayerSpec := World + SigningSpec sizes
abbrev OutputF := Option (Forgery sizes)
abbrev Log := SigningLog sizes
abbrev Result := Bool × ℕ

/-- An adversary with its coins fixed. Each continuation may depend on
the entire raw answer, including every bit of a failed digest query. -/
inductive Script where
  | finish (out : OutputF)
  | hash (q : Query) (next : Answer → Script)
  | sign (m : Message) (next : Option Sig → Script)
  deriving Inhabited

theorem marginal {I : Type} [DecidableEq I] [Finite I] {B : Type} [Inhabited B]
    {γ : Type} (f : I → ProbComp B) (i : I) (k : B → ProbComp γ) :
    𝒮[tab f >>= fun a => k (a i)] = 𝒮[f i >>= k] := by
  rw [← tab_absorb f i]
  apply evalSPMF_bind_congr'
  intro b
  simp only [Function.update_self]
  exact S2795.Eager.const_bind _ _

noncomputable def scripts : OracleComp PlayerSpec OutputF → ProbComp Script :=
  OracleComp.construct (fun out => pure (.finish out)) fun q _ next =>
    match q, next with
    | .inl (.inl n), next =>
      (query (spec := unifSpec) n : ProbComp (Fin (n+1))) >>= next
    | .inl (.inr q), next => Script.hash q <$> tab next
    | .inr m, next => Script.sign m <$> tab (fun a : Option Sig => next a)

abbrev Signer := Message → Option Sig

structure History where
  out : OutputF
  log : Log
  used : ℕ

def trace (h : Hash) (s : Signer) : Script → Log → ℕ → History
  | .finish v, l, u => ⟨v,l,u⟩
  | .hash q k, l, u => trace h s (k (h q)) l (u+1)
  | .sign m k, l, u => trace h s (k (s m)) (l ++ [⟨m,s m⟩]) (u+1)

noncomputable def handles (h : Hash) (t : Contest.Top) (sk : SecretKey) :=
  QueryImpl.ofLift World (WriterT Log (OracleComp World)) + signingOracle (single h t sk) sk

variable (h : Hash) (t : Contest.Top) (sk : SecretKey)

noncomputable def oracleSign (m : Message) :=
  evalWithAnswerFn h (signOnce h t m sk)

noncomputable def interaction (p : OracleComp PlayerSpec OutputF) (l : Log) (u : ℕ) :=
  runFixed h (simulateQ (handles h t sk) p).run u >>= fun r =>
    pure (History.mk r.1.1 (l ++ r.1.2) r.2)

theorem interaction_pure (l : Log) (u : ℕ) (v : OutputF) :
    interaction h t sk (pure v) l u = pure ⟨v,l,u⟩ := by
  rw [interaction,simulateQ_pure,WriterT.run_pure,runFixed_pure,pure_bind]
  change pure (History.mk v (l ++ []) u) = _
  rw [List.append_nil]

theorem interaction_query (l : Log) (u : ℕ) (q : PlayerSpec.Domain)
    (k : PlayerSpec.Range q → OracleComp PlayerSpec OutputF) :
    interaction h t sk ((liftM (PlayerSpec.query q) : OracleComp PlayerSpec _) >>= k) l u =
      runFixed h (handles h t sk q).run u >>= fun r =>
        interaction h t sk (k r.1.1) (l ++ r.1.2) r.2 := by
  unfold interaction
  rw [simulateQ_bind,simulateQ_spec_query,WriterT.run_bind,runFixed_bind,bind_assoc]
  refine bind_congr fun r => ?_
  obtain ⟨⟨a,b⟩,n⟩ := r
  change runFixed h ((fun x : OutputF × Log => (x.1,b ++ x.2)) <$>
    (simulateQ (handles h t sk) (k a)).run) n >>= _ = _
  rw [map_eq_bind_pure_comp,runFixed_bind,bind_assoc]
  refine bind_congr fun x => (pure_bind _ _).trans ?_
  change pure (History.mk x.1.1 (l ++ (b ++ x.1.2)) x.2) =
    pure (History.mk x.1.1 (l ++ b ++ x.1.2) x.2)
  rw [List.append_assoc]

theorem interaction_world (l : Log) (u : ℕ) (q : World.Domain)
    (k : World.Range q → OracleComp PlayerSpec OutputF) :
    interaction h t sk ((liftM (PlayerSpec.query (.inl q)) : OracleComp PlayerSpec _) >>= k) l u =
      fixed h q >>= fun x => interaction h t sk (k x) l (u + hashCost q) := by
  rw [interaction_query]
  change runFixed h ((liftM (World.query q) : OracleComp World _) >>=
    fun x => pure (x,([] : Log))) u >>= _ = _
  rw [runFixed_query,bind_assoc]
  refine bind_congr fun x => (pure_bind _ _).trans ?_
  change interaction h t sk (k x) (l ++ []) _ = _
  rw [List.append_nil]

theorem interaction_sign (l : Log) (u : ℕ) (m : Message)
    (k : Option Sig → OracleComp PlayerSpec OutputF) :
    interaction h t sk ((liftM (PlayerSpec.query (.inr m)) : OracleComp PlayerSpec _) >>= k) l u =
      interaction h t sk (k (oracleSign h t sk m)) (l ++ [⟨m,oracleSign h t sk m⟩]) (u+1) := by
  rw [interaction_query]
  change runFixed h (signingOracle (single h t sk) sk m).run u >>= _ = _
  rw [signingOracle_run,runFixed_bind,bind_assoc]
  have e : single h t sk .sign (sk,m) = signOnce h t m sk := if_pos rfl
  rw [e,runFixed_liftM,once_calls]
  unfold oracleSign
  generalize evalWithAnswerFn h (signOnce h t m sk) = r
  exact (pure_bind _ _).trans (pure_bind _ _)

theorem coin_law (p : OracleComp PlayerSpec OutputF) (l : Log) (u : ℕ) :
    𝒮[interaction h t sk p l u] =
      𝒮[scripts p >>= fun a => pure (trace h (oracleSign h t sk) a l u)] := by
  induction p using OracleComp.inductionOn generalizing l u with
  | pure v => rw [interaction_pure]; rfl
  | query_bind q k ih =>
    rcases q with (n|q)|m
    · rw [interaction_world]
      change 𝒮[((query (spec := unifSpec) n : ProbComp (Fin (n+1))) >>= fun x =>
        interaction h t sk (k x) l u)] =
        𝒮[((query (spec := unifSpec) n : ProbComp (Fin (n+1))) >>= fun x => scripts (k x)) >>= _]
      rw [bind_assoc]
      exact evalSPMF_bind_congr' _ fun x => ih x _ _
    · rw [interaction_world]
      change 𝒮[(pure (h q) : ProbComp Answer) >>= fun x => interaction h t sk (k x) l (u+1)] =
        𝒮[(Script.hash q <$> tab (fun x : Answer => scripts (k x))) >>= _]
      rw [pure_bind,ih,bind_map_left]
      exact (marginal (fun x : Answer => scripts (k x)) (h q)
        (fun a => pure (trace h (oracleSign h t sk) a l (u+1)))).symm
    · rw [interaction_sign]
      change _ = 𝒮[(Script.sign m <$> tab (fun x : Option Sig => scripts (k x))) >>=
        fun a => pure (trace h (oracleSign h t sk) a l u)]
      rw [ih,bind_map_left]
      exact (marginal (fun x : Option Sig => scripts (k x)) (oracleSign h t sk m)
        (fun a => pure (trace h (oracleSign h t sk) a (l ++ [⟨m,oracleSign h t sk m⟩]) (u+1)))).symm

def finishCheck (f : Forgery sizes) : OracleComp HashSpec (Option Unit) → Script :=
  OracleComp.construct (fun v => .finish (if v.isSome then some f else none))
    (fun q _ next => .hash q next)

theorem trace_check (s : Signer) (f : Forgery sizes) (l : Log) (u : ℕ)
    (p : OracleComp HashSpec (Option Unit)) :
    trace h s (finishCheck f p) l u =
      ⟨if (evalWithAnswerFn h p).isSome then some f else none,l,u + calls h p⟩ := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure _ => rfl
  | query_bind q k ih =>
    change trace h s (.hash q (fun a => finishCheck f (k a))) l u =
      ⟨if (evalWithAnswerFn h (k (h q))).isSome then some f else none,l,
        u + (1 + calls h (k (h q)))⟩
    rw [trace,ih,Nat.add_assoc]

def verifyF (pk : PublicKey) (f : Forgery sizes) : OracleComp HashSpec (Option Unit) :=
  idealProgram .verify (f.message,pk,f.signature)

def endCheck (pk : PublicKey) : OutputF → Script
  | none => .finish none
  | some f => finishCheck f (verifyF pk f)

def appendCheck (pk : PublicKey) : Script → Script
  | .finish v => endCheck pk v
  | .hash q k => .hash q (fun a => appendCheck pk (k a))
  | .sign m k => .sign m (fun a => appendCheck pk (k a))

def finalAnswer (z : History) : Result :=
  match z.out with
  | none => (false,z.used)
  | some f => (decide z.log.WithinLifetime && decide (¬ z.log.Contains f.message f.signature),z.used)

theorem trace_append (s : Signer) (pk : PublicKey) (a : Script) (l : Log) (u : ℕ) :
    trace h s (appendCheck pk a) l u =
      let z := trace h s a l u
      trace h s (endCheck pk z.out) z.log z.used := by
  induction a generalizing l u with
  | finish => rfl
  | hash q k ih => rw [appendCheck,trace,trace]; exact ih _ _ _
  | sign m k ih => rw [appendCheck,trace,trace]; exact ih _ _ _

noncomputable def checkEnd (pk : PublicKey) (z : History) : ProbComp Result :=
  runFixed h (do
    let some f := z.out | return false
    let forged ← liftM (checkForgery (single h t sk) pk z.log f)
    return decide z.log.WithinLifetime && forged) z.used

theorem end_eq (pk : PublicKey) (s : Signer) (z : History) :
    checkEnd h t sk pk z = pure (finalAnswer (trace h s (endCheck pk z.out) z.log z.used)) := by
  obtain ⟨_|f,l,u⟩ := z
  · rfl
  · dsimp only [checkEnd,endCheck]
    rw [runFixed_bind,runFixed_liftM,pure_bind,runFixed_pure,trace_check]
    have he : checkForgery (single h t sk) pk l f =
        (verifyF pk f >>= fun a => pure (a.isSome && decide (¬ l.Contains f.message f.signature))) :=
      rfl
    rw [he,evalWithAnswerFn_bind,evalWithAnswerFn_pure,S2795.Transfer.calls_bind,
      S2795.Transfer.calls_pure,Nat.add_zero]
    unfold finalAnswer
    dsimp only
    cases (evalWithAnswerFn h (verifyF pk f)).isSome <;> simp

variable (adv : Adversary sizes)

def keyCalls := calls h (idealProgram .keygen sk)

def chosenPK := evalWithAnswerFn h (keygenIdeal sk)

theorem key_result :
    evalWithAnswerFn h (single h t sk .keygen sk) = some (chosenPK h sk) := by
  change evalWithAnswerFn h (some <$> keygenIdeal sk) = _
  rw [evalWithAnswerFn_map]
  rfl

theorem game_start :
    runFixed h (gameSk (single h t sk) adv sk) 0 =
      interaction h t sk (adv (chosenPK h sk)) [] (keyCalls h sk) >>=
        checkEnd h t sk (chosenPK h sk) := by
  rw [gameSk,runFixed_bind,runFixed_liftM,key_result,pure_bind,Nat.zero_add]
  dsimp only
  rw [runFixed_bind,interaction,bind_assoc]
  apply bind_congr
  rintro ⟨⟨o,l⟩,u⟩
  rw [pure_bind]
  cases o <;> rfl

noncomputable def strategies (pk : PublicKey) : ProbComp Script :=
  appendCheck pk <$> scripts (adv pk)

theorem game_script :
    𝒮[runFixed h (gameSk (single h t sk) adv sk) 0] =
      𝒮[strategies adv (chosenPK h sk) >>= fun a =>
        pure (finalAnswer (trace h (oracleSign h t sk) a [] (keyCalls h sk)))] := by
  rw [game_start,Bgs4.Ext2899.R97ProbBase.evalSPMF_bind_left (coin_law ..),
    bind_assoc,strategies,bind_map_left]
  apply evalSPMF_bind_congr'
  intro a
  rw [pure_bind,end_eq _ _ _ _ (oracleSign h t sk)]
  simp only [trace_append]

theorem chosen_eq (ht : evalWithAnswerFn h (makeTopM (skSeedOf sk)) = some t) :
    chosenPK h sk = rootPK h t := by
  rw [chosenPK,keygenIdeal,evalWithAnswerFn_bind,ht]
  rfl

theorem root_tree : rootPK (treeHash h) t = rootPK h t := by
  apply restrict_tree
  rw [HT.rootM]
  refine S2795.Budgets.onlyQueries_bind ?_ (fun _ => S2795.Budgets.onlyQueries_pure _ _)
  refine (S2795.Budgets.onlyQueries_hQuery ..).mpr ?_
  rw [TreeTag,HT.parent,Budget.tag _ _ _ _ _ _ _ _ _ _ (by decide)]
  decide

variable (a : Message → Answer) (f : Fibers) (v : Values)

theorem same_top :
    evalWithAnswerFn (install sk h a (restore f v)) (makeTopM (skSeedOf sk)) =
      evalWithAnswerFn h (makeTopM (skSeedOf sk)) := by
  rw [← tree_top (install sk h a (restore f v)),install_tree,tree_top]

theorem same_pk (ht : evalWithAnswerFn h (makeTopM (skSeedOf sk)) = some t) :
    chosenPK (install sk h a (restore f v)) sk = rootPK h t := by
  rw [chosen_eq _ t sk ((same_top ..).trans ht),← root_tree (install sk h a (restore f v)),install_tree,root_tree]

/-- The strategy distribution only needs the public key. Its random
choices can be placed outside the salt, fiber and digest samplers. -/
theorem installed_script (ht : evalWithAnswerFn h (makeTopM (skSeedOf sk)) = some t) :
    let b := install sk h a (restore f v)
    𝒮[replayGame b adv sk] =
      𝒮[strategies adv (rootPK h t) >>= fun p =>
        pure (finalAnswer (trace b (oracleSign b t sk) p [] (keyCalls b sk)))] := by
  dsimp only
  unfold replayGame
  rw [same_top,ht,Option.elim_some,game_script,same_pk h t sk _ _ _ ht]

abbrev Detached := Adv Counter Message Digest
abbrev CoreD := Core Counter Message Digest
abbrev RunD := CoreD × ℕ

noncomputable def address (q : Query) : Option Point := by
  classical
  exact if e : ∃ p, messageAddr p = q then some e.choose else none

theorem is_address (p : Point) : address (messageAddr p) = some p := by
  have e : ∃ y, messageAddr y = messageAddr p := ⟨p,rfl⟩
  rw [address,dif_pos e,message_inj e.choose_spec]

theorem address_iff (q : Query) (p : Point) : address q = some p ↔ messageAddr p = q := by
  refine ⟨fun e => ?_,fun e => e ▸ is_address p⟩
  unfold address at e
  split at e
  · rename_i he
    cases Option.some.inj e
    exact he.choose_spec
  · cases e

noncomputable def base := overwrite messageAddr Finset.univ h (restore f v)

theorem base_at (p : Point) : base h f v (messageAddr p) = restore f v p :=
  overwrite_at _ message_inj (Finset.mem_univ _) _ _

theorem base_none {q : Query} (he : address q = none) : base h f v q = h q := by
  apply overwrite_off
  intro i _ e
  rw [← e,is_address] at he
  cases he

theorem install_off (q : Query) (hq : ∀ m, saltAddr sk m ≠ q) :
    install sk h a (restore f v) q = base h f v q := by
  rw [base,install,overwrite_off _ (fun i _ => hq i)]

def nonceCounter (r : Nonce) : Counter := (nonceNum r : Counter)

theorem nonce_back (r : Nonce) : counterNonce (nonceCounter r) = r := by
  apply nonce_inj
  rw [counter_number,nonceCounter,ZMod.val_natCast,Nat.mod_eq_of_lt (nonce_lt r)]

def lastPoint (z : Forgery sizes) : Point :=
  match decode z.signature with
  | none => (0,z.message)
  | some d => (nonceCounter (d.1.1,d.1.2.1),z.message)

theorem last_message (z : Forgery sizes) : (lastPoint z).2 = z.message := by
  unfold lastPoint
  split <;> rfl

variable (seed : Seed)

def reconstitute (z : Option (Counter × Digest)) :=
  z.bind fun y => reply (treeHash h) seed t y.1 y.2

/-- One extra digest lookup at a completed forgery. The spare call is
paid by key generation. All verification calls remain in the script. -/
noncomputable def translate : Script → Detached
  | .finish none => .done
  | .finish (some z) => .hq (lastPoint z).1 (lastPoint z).2 fun _ => .done
  | .hash q k =>
    (address q).elim (.other (translate (k (h q)))) fun p =>
      .hq p.1 p.2 fun d => translate (k (f (p,d)))
  | .sign m k => .sign m fun y => translate (k (reconstitute h t seed y))

variable (P : Bgs4.Ext2899.R97.Prm Counter Digest)
def firstPair (m : Message) :=
  readWalk P m (startCounter (a m)) v P.T 0 (fun _ => none)

def tableSign (m : Message) := reconstitute h t seed (firstPair a v P m)

theorem read_sign {c : CoreD} (m : Message) (hc : TInv P (startCounter ∘ a) v c) :
    (esignLookup v m (etouch P m (startCounter ∘ a) v c)).1 = firstPair a v P m := by
  obtain ⟨hi,ht,-⟩ := etouch_props _ m _ _ c hc
  rw [(esignLookup_props hi m ht).1,hi.hon m ht]
  rfl

theorem installed_signer (hp : (pool h (skSeedOf sk) t).Nonempty)
    (hv : v ∈ support (valueDraw (pool h (skSeedOf sk) t) (topTarget t)))
    (hf : f ∈ support (fiberDraw (pool h (skSeedOf sk) t) (topTarget t))) :
    oracleSign (install sk h a (restore f v)) t sk =
      tableSign h t a v (skSeedOf sk) (det hp (topTarget t) (pure false)) := by
  funext m
  let prm := det hp (topTarget t) (pure false)
  have hi := S2795.Eager.tinv_empty prm (startCounter ∘ a) v
  have he := install_sign m v (pure false) h t sk a hp hv hf emptyCore hi
  rw [read_sign a v prm m hi] at he
  exact he


open S2795.Cost (detBadH)
open S2795.Eager (ewalk tinv_empty)
open Bgs4.Ext2899.R97 (isHonestSig)

def digests (l : Log) := l.filterMap fun e => (firstPair a v P e.1).map Prod.snd

/-- The detached game may store the digest of an exhausted tree opening.
Every successful table search is therefore recorded, irrespective of
whether the original signing request returned a signature. -/
structure Synced (l : Log) (c : CoreD) : Prop where
  inv : TInv P (startCounter ∘ a) v c
  seen : ∀ g ∈ digests a v P l, g ∈ c.sd
  prior : ∀ m x, IsSignedAt c m x → ∃ e ∈ l, e.1 = m

theorem synced_empty : Synced a v P [] emptyCore := by
  refine ⟨tinv_empty .., ?_, ?_⟩
  · simp [digests]
  · simp [IsSignedAt,emptyCore]

variable {a v P}

theorem Synced.extend {l : Log} {c c' : CoreD} (hc : Synced a v P l c)
    (hi : TInv P (startCounter ∘ a) v c') (hg : Grow c c')
    (hb : ∀ m x, IsSignedAt c' m x → IsSignedAt c m x) : Synced a v P l c' :=
  ⟨hi,fun g h => hg.sd g (hc.seen g h),fun m x h => hc.prior m x (hb m x h)⟩

theorem Synced.query {l : Log} {c : CoreD} (hc : Synced a v P l c)
    (x : Counter) (m : Message) :
    let r := ehqLookup v x m (etouch P m (startCounter ∘ a) v c)
    r.1 = v (x,m) ∧ Synced a v P l r.2 ∧
      (∀ g, v (x,m) = some g →
        (x,m,g) ∈ Bgs4.Ext2899.R97.advSeen r.2 ∨ IsSignedAt r.2 m x) := by
  obtain ⟨hi,ht,hg,hb⟩ := etouch_props _ m _ _ c hc.inv
  obtain ⟨he,hj,hd,hk,hs⟩ := ehqLookup_props hi x m ht
  exact ⟨he,(hc.extend hi hg hb).extend hj hd hk,hs⟩

theorem Synced.sign {l : Log} {c : CoreD} (hc : Synced a v P l c)
    (m : Message) (y : Option Sig) :
    Synced a v P (l ++ [⟨m,y⟩]) (esignLookup v m (etouch P m (startCounter ∘ a) v c)).2 := by
  obtain ⟨hi,ht,hg,hb⟩ := etouch_props _ m _ _ c hc.inv
  obtain ⟨_,hj,hd,hk,hs⟩ := esignLookup_props hi m ht
  rw [read_sign a v P m hc.inv] at hs
  refine ⟨hj,?_,?_⟩
  · intro g hm
    obtain ⟨e,he,hval⟩ := List.mem_filterMap.mp hm
    rcases List.mem_append.mp he with he | he
    · exact hd.sd _ (hg.sd _ (hc.seen _ (List.mem_filterMap.mpr ⟨e,he,hval⟩)))
    · obtain rfl := List.mem_singleton.mp he
      obtain ⟨⟨x,d⟩,hx,rfl⟩ := Option.map_eq_some_iff.mp hval
      exact (hs x d hx).2
  · intro m' x hm
    rcases hk m' x hm with hold | ⟨rfl,_⟩
    · obtain ⟨e,he,hme⟩ := hc.prior _ _ (hb _ _ hold)
      exact ⟨e,List.mem_append_left _ he,hme⟩
    · exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),rfl⟩

theorem Synced.locate {l : Log} {c : CoreD} (hc : Synced a v P l c)
    {m : Message} {x : Counter} {g : Digest} (hs : IsSignedAt c m x) (hv : v (x,m) = some g) :
    (∃ e ∈ l, e.1 = m) ∧ firstPair a v P m = some (x,g) := by
  refine ⟨hc.prior m x hs,?_⟩
  have ht : c.mst m ≠ .untouched := by
    rintro he
    simp [IsSignedAt,he] at hs
  have hx : (c.mst m).hon = some x := by
    obtain ⟨d,hd|⟨k,hd⟩⟩ := hs <;> rw [hd] <;> rfl
  unfold firstPair readWalk
  rw [← Function.comp_apply (f := startCounter) (g := a),← hc.inv.hon m ht,hx]
  simp only [Option.bind_some,hv,Option.map_some]


variable (a v P)

/-- A covered output at a counter-message pair that no previous signing
request selected. Repeated messages at a different counter are allowed. -/
def CoveredOutput (z : History) : Prop :=
  ∃ w d, z.out = some w ∧ v (lastPoint w) = some d ∧ covL (digests a v P z.log) d ∧
    ∀ e ∈ z.log, e.1 = (lastPoint w).2 →
      firstPair a v P (lastPoint w).2 ≠ some ((lastPoint w).1,d)

theorem last_query {l : Log} {c : CoreD} (hc : Synced a v P l c) (w : Forgery sizes)
    (g : Digest) (hv : v (lastPoint w) = some g)
    (hcov : covL (digests a v P l) g)
    (hfresh : ∀ e ∈ l, e.1 = (lastPoint w).2 →
      firstPair a v P (lastPoint w).2 ≠ some ((lastPoint w).1,g)) :
    detBadH covL (ehqLookup v (lastPoint w).1 (lastPoint w).2
      (etouch P (lastPoint w).2 (startCounter ∘ a) v c)).2 := by
  obtain ⟨-,hi,hs⟩ := hc.query (lastPoint w).1 (lastPoint w).2
  have hnot : ¬ IsSignedAt (ehqLookup v (lastPoint w).1 (lastPoint w).2
      (etouch P (lastPoint w).2 (startCounter ∘ a) v c)).2 (lastPoint w).2 (lastPoint w).1 := by
    intro hs'
    obtain ⟨⟨e,he,hm⟩,hr⟩ := hi.locate hs' hv
    exact hfresh e he hm hr
  refine ⟨_,(hs g hv).resolve_right hnot,?_,covL_mono _ _ g hi.seen hcov⟩
  rintro ⟨k,hk|hk⟩
  · exact hnot ⟨g,Or.inr ⟨k,hk⟩⟩
  · exact hnot ⟨g,Or.inl hk⟩

variable (b : Hash) (s : Signer)

theorem trace_mono (p : Script) (l : Log) (u : ℕ) :
    u ≤ (trace b s p l u).used ∧ l.length ≤ (trace b s p l u).log.length := by
  induction p generalizing l u with
  | finish y => exact ⟨le_rfl,le_rfl⟩
  | hash q k ih =>
    obtain ⟨hu,hl⟩ := ih (b q) l (u+1)
    exact ⟨Nat.le_of_succ_le hu,hl⟩
  | sign m k ih =>
    obtain ⟨hu,hl⟩ := ih (s m) (l ++ [⟨m,s m⟩]) (u+1)
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    exact ⟨Nat.le_of_succ_le hu,Nat.le_of_succ_le hl⟩

theorem trace_add (p : Script) (l : Log) (u w : ℕ) :
    trace b s p l (u+w) = {trace b s p l u with used := (trace b s p l u).used + w} := by
  induction p generalizing l u with
  | finish => rfl
  | hash q k ih => rw [trace,Nat.add_right_comm,ih,trace]
  | sign m k ih => rw [trace,Nat.add_right_comm,ih,trace]

noncomputable def others : Script → ℕ → ℕ → List Query
  | .finish _, _, _ => []
  | .hash _ _, 0, _ => []
  | .hash q k, rem+1, sr =>
    let tail := others (k (b q)) rem sr
    (address q).elim (q :: tail) (fun _ => tail)
  | .sign m k, rem+1, sr+1 => others (k (s m)) rem sr
  | .sign _ _, _, _ => []

noncomputable def shadow := trace (base h f v) (tableSign h t a v seed P)
noncomputable def externalQueries := others (base h f v) (tableSign h t a v seed P)
noncomputable def runTable (p : Script) := erun P (startCounter ∘ a) v (translate h t f seed p)

theorem fin_none : translate h t f seed (.finish none) = .done := rfl
theorem fin_some (w : Forgery sizes) : translate h t f seed (.finish (some w)) =
    .hq (lastPoint w).1 (lastPoint w).2 (fun _ => .done) := rfl
theorem trans_sign (m : Message) (k : Option Sig → Script) :
    translate h t f seed (.sign m k) =
      .sign m (fun y => translate h t f seed (k (reconstitute h t seed y))) := rfl
theorem trans_hash (q : Query) (k : Answer → Script) :
    translate h t f seed (.hash q k) =
    (address q).elim (.other (translate h t f seed (k (h q)))) (fun p =>
      .hq p.1 p.2 fun d => translate h t f seed (k (f (p,d)))) := rfl
theorem other_fin (z : OutputF) (n r : ℕ) : others b s (.finish z) n r = [] := rfl
theorem other_hash (q : Query) (k : Answer → Script) (n r : ℕ) :
    others b s (.hash q k) (n+1) r =
    (address q).elim (q :: others b s (k (b q)) n r) (fun _ => others b s (k (b q)) n r) := rfl
theorem other_sign (m : Message) (k : Option Sig → Script) (n r : ℕ) :
    others b s (.sign m k) (n+1) (r+1) = others b s (k (s m)) n r := rfl


attribute [local irreducible] base address
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4000
/-- The equality is unconditional, including executions cut short by
either budget. The implication only needs enough space to submit the
last query. -/
theorem simulation (p : Script) (rem sr : ℕ) (c : CoreD) (l : Log) (u : ℕ)
    (hc : Synced a v P l c) :
    let y := runTable h t a f v seed P p rem sr c
    let z := shadow h t a f v seed P p l u
    y.2 = (externalQueries h t a f v seed P p rem sr).length ∧
      (z.used < u + rem → z.log.length ≤ l.length + sr →
       CoveredOutput a v P z → detBadH covL y.1) := by
  unfold runTable externalQueries shadow
  dsimp only
  induction p generalizing rem sr c l u with
  | finish out =>
    rw [trace,other_fin]
    cases out with
    | none =>
      rw [fin_none,erun]
      exact ⟨rfl,fun _ _ ⟨_,_,he,_⟩ => by cases he⟩
    | some w =>
      rw [fin_some]
      cases rem with
      | zero => exact ⟨rfl,fun hu => False.elim (Nat.lt_irrefl _ hu)⟩
      | succ rem =>
        rw [erun,erun]
        refine ⟨rfl,?_⟩
        rintro _ _ ⟨w',g,he,hv,hd,hfresh⟩
        cases Option.some.inj he
        exact last_query _ _ _ hc w g hv hd hfresh
  | hash q k ih =>
    rw [trace,trans_hash]
    cases rem with
    | zero =>
      have hu := (trace_mono (base h f v) (tableSign h t a v seed P)
        (k (base h f v q)) l (u+1)).1
      refine ⟨?_,fun hb => False.elim (by omega)⟩
      cases address q <;> rfl
    | succ rem =>
      rw [other_hash]
      cases he : address q with
      | none =>
        rw [Option.elim_none,Option.elim_none,erun,base_none h f v he,List.length_cons]
        have step := ih (h q) rem sr c l (u+1) hc
        rw [Nat.add_succ u rem,← Nat.succ_add u]
        exact ⟨congrArg Nat.succ step.1,step.2⟩
      | some j =>
        obtain ⟨hr,hi,-⟩ := hc.query j.1 j.2
        rw [Option.elim_some,Option.elim_some,erun,hr,← (address_iff ..).mp he,base_at,Nat.add_succ u rem,← Nat.succ_add u]
        exact ih (f (j,v j)) rem sr _ l (u+1) hi
  | sign m k ih =>
    rw [trace,trans_sign]
    let s := tableSign h t a v seed P
    have hm := trace_mono (base h f v) s (k (s m)) (l ++ [⟨m,s m⟩]) (u+1)
    cases rem with
    | zero =>
      exact ⟨rfl,fun hb => False.elim ((Nat.not_lt_of_ge (Nat.le_of_succ_le hm.1)) hb)⟩
    | succ rem =>
      cases sr with
      | zero =>
        have hl := hm.2
        rw [List.length_append,List.length_singleton] at hl
        exact ⟨rfl,fun _ hlog => False.elim ((Nat.not_succ_le_self _) (hl.trans hlog))⟩
      | succ sr =>
        rw [other_sign,erun,read_sign a v P m hc.inv]
        have step := ih (s m) rem sr _ _ (u+1) (hc.sign m (s m))
        rw [List.length_append,List.length_singleton] at step
        rw [Nat.add_succ u rem,Nat.add_succ l.length sr,← Nat.succ_add u,← Nat.succ_add l.length]
        exact step


def SaltHit (xs : List Query) (r : Seed) : Prop :=
  ∃ q ∈ xs, ∃ m, asQuery (saltBlock r m) = q

theorem SaltHit.cons {xs : List Query} {r : Seed} (q : Query)
    (hh : SaltHit xs r) : SaltHit (q :: xs) r := by
  obtain ⟨p,hp,hm⟩ := hh
  exact ⟨p,List.mem_cons_of_mem _ hp,hm⟩

/-- Until a query at the hidden salt key, random replacement of the
salt table has no effect on the observable transcript. Only the prefix
within both budgets is charged, even if the other branch is very long. -/
theorem coupled (p : Script) (rem sr : ℕ) (l : Log) (u : ℕ)
    (hu : (trace (install sk h a (restore f v)) s p l u).used < u + rem)
    (hl : (trace (install sk h a (restore f v)) s p l u).log.length ≤ l.length + sr)
    (hn : ¬ SaltHit (others (base h f v) s p rem sr) (skPrfOf sk)) :
    trace (install sk h a (restore f v)) s p l u = trace (base h f v) s p l u := by
  induction p generalizing rem sr l u with
  | finish => simp only [trace]
  | hash q k ih =>
    rw [trace] at hu hl
    rw [trace,trace]
    cases rem with
    | zero =>
      have hx := (trace_mono (install sk h a (restore f v)) s
        (k (install sk h a (restore f v) q)) l (u+1)).1
      omega
    | succ rem =>
      rw [other_hash] at hn
      have hsafe : ∀ m, saltAddr sk m ≠ q := by
        intro m he
        cases haddr : address q with
        | none =>
          rw [haddr,Option.elim_none] at hn
          exact hn ⟨q,List.mem_cons_self, m,he⟩
        | some p => exact separate sk m p (he.trans ((address_iff ..).mp haddr).symm)
      rw [install_off h sk a f v q hsafe] at hu hl ⊢
      rw [Nat.add_succ u rem,← Nat.succ_add u] at hu
      refine ih _ rem sr l (u+1) hu hl ?_
      cases haddr : address q with
      | some _ => rw [haddr,Option.elim_some] at hn; exact hn
      | none =>
        rw [haddr,Option.elim_none] at hn
        exact fun e => hn (e.cons q)
  | sign m k ih =>
    rw [trace] at hu hl
    rw [trace,trace]
    have hm := trace_mono (install sk h a (restore f v)) s (k (s m)) (l ++ [⟨m,s m⟩]) (u+1)
    rw [List.length_append,List.length_singleton] at hm
    cases rem with
    | zero => omega
    | succ rem =>
      cases sr with
      | zero => omega
      | succ sr =>
        rw [other_sign] at hn
        rw [Nat.add_succ u rem,← Nat.succ_add u] at hu
        refine ih _ rem sr _ (u+1) hu ?_ hn
        rw [List.length_append,List.length_singleton]
        omega


set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false

def joinKey (seed r : Seed) : SecretKey := seed ++ r

theorem left_key (r : Seed) : skSeedOf (joinKey seed r) = seed :=
  BitVec.extractLsb'_append_eq_left

theorem right_key (r : Seed) : skPrfOf (joinKey seed r) = r :=
  BitVec.extractLsb'_append_eq_right

def halves : Seed × Seed ≃ SecretKey where
  toFun y := joinKey y.1 y.2
  invFun k := (skSeedOf k,skPrfOf k)
  left_inv _ := Prod.ext (left_key ..) (right_key ..)
  right_inv _ := BitVec.extractLsb'_append_extractLsb' (len := 128) (w := 128)

def AtSalt (q : Query) (r : Seed) := ∃ m, asQuery (saltBlock r m) = q

theorem at_unique (q : Query) {r r' : Seed} (h1 : AtSalt q r) (h2 : AtSalt q r') : r = r' := by
  obtain ⟨m,hm⟩ := h1
  obtain ⟨n,hn⟩ := h2
  have he := congrArg BitVec.toNat (query_inj (hm.trans hn.symm))
  have low (x : Seed) (y : Message) : (saltBlock x y).toNat =
      2 + 2^64 * (x.toNat + 2^128 * y.toNat) := by
    rw [saltBlock,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    have := x.isLt
    have := y.isLt
    omega
  rw [low,low] at he
  have := r.isLt
  have := r'.isLt
  exact BitVec.eq_of_toNat_eq (by omega)

open scoped Classical in
noncomputable def probes (xs : List Query) := xs.toFinset.filter (fun q => ∃ r, AtSalt q r)

theorem probe_mem {xs : List Query} {q : Query} (hq : q ∈ xs)
    {r : Seed} (hr : AtSalt q r) : q ∈ probes xs := by
  classical
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq,r,hr⟩

theorem probe_count (xs : List Query) : (probes xs).card ≤ xs.length := by
  classical
  exact (Finset.card_filter_le ..).trans xs.toFinset_card_le

noncomputable def rate := ENNReal.ofReal queryCharge

theorem one_salt (q : Query) : Pr[AtSalt q | $ᵗ Seed] ≤ rate := by
  classical
  have hu : (Finset.univ.filter (AtSalt q)).card ≤ 1 :=
    Finset.card_le_one.mpr fun _ he _ hf =>
      at_unique q (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2
  have hu' : (↑(Finset.univ.filter (AtSalt q)).card : ENNReal) ≤ 1 := by exact_mod_cast hu
  rw [probEvent_uniformSample]
  apply le_trans (ENNReal.div_le_div_right hu' _)
  change (1 : ENNReal) / (Fintype.card (BitVec 128) : ENNReal) ≤ _
  rw [Fintype.card_bitVec,rate,queryCharge,ENNReal.le_ofReal_iff_toReal_le]
  · norm_num
  · finiteness
  · positivity

theorem price_salts (xs : List Query) :
    Pr[SaltHit xs | $ᵗ Seed] ≤ rate * (probes xs).card := by
  classical
  refine le_trans ?_ ((probEvent_exists_finset_le_sum (probes xs)
    ($ᵗ Seed : ProbComp Seed) AtSalt).trans ?_)
  · refine probEvent_mono ?_
    rintro r _ ⟨q,hq,hm⟩
    exact ⟨q,probe_mem hq (r := r) hm,hm⟩
  · refine (Finset.sum_le_sum (fun i _ => one_salt i)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

/-- All non-salt queries and repeats retain their full price. -/
noncomputable def credit (xs : List Query) := rate * (xs.length - (probes xs).card : ℕ)

theorem price_credit (xs : List Query) :
    Pr[SaltHit xs | $ᵗ Seed] + credit xs ≤ rate * xs.length := by
  refine (add_le_add_left (price_salts xs) _).trans ?_
  rw [credit,← mul_add,← Nat.cast_add,Nat.add_sub_of_le (probe_count xs)]


variable (n : ℕ)

def Succeeds (z : History) :=
  (finalAnswer z).1 = true ∧ z.used < n

theorem success_life (z : History) (hs : Succeeds n z) :
    z.log.length ≤ LIFETIME := by
  obtain ⟨htrue,-⟩ := hs
  unfold finalAnswer at htrue
  split at htrue
  · contradiction
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp htrue).1

theorem enough (p : Script)
    (hw : won n (finalAnswer (trace b s p [] (keyCalls b sk)))) :
    Succeeds n (trace b s p [] 0) := by
  have had := trace_add b s p [] 0 (keyCalls b sk)
  rw [Nat.zero_add] at had
  have hg : 381547 ≤ keyCalls b sk := key_floor b sk
  rw [had] at hw
  unfold won finalAnswer at hw
  unfold Succeeds finalAnswer
  cases he : (trace b s p [] 0).out <;> simp [he] at hw ⊢
  exact ⟨hw.1,by omega⟩

noncomputable def play (p : Script) (r : Seed) :=
  let sk := joinKey seed r
  let b := install sk h a (restore f v)
  finalAnswer (trace b (tableSign h t a v seed P) p [] (keyCalls b sk))

theorem shadow_win (p : Script) (r : Seed) (hw : won n (play h t a f v seed P p r))
    (hn : ¬ SaltHit (externalQueries h t a f v seed P p n LIFETIME) r) :
    Succeeds n (shadow h t a f v seed P p [] 0) := by
  have hs := enough (joinKey seed r) (install (joinKey seed r) h a (restore f v))
    (tableSign h t a v seed P) n p hw
  have hl := success_life n _ hs
  rw [← right_key seed r] at hn
  have he := coupled h (joinKey seed r) a f v (tableSign h t a v seed P)
    p n LIFETIME [] 0 (by rw [Nat.zero_add]; exact hs.2) (by simpa using hl) hn
  rw [he] at hs
  exact hs

def SiteEvent (p : Script) :=
  let z := shadow h t a f v seed P p [] 0
  Succeeds n z ∧ ¬ CoveredOutput a v P z

open Classical in
noncomputable def unitCost (E : Prop) := if E then (1 : ENNReal) else 0

theorem price_play (p : Script) :
    Pr[won n | play h t a f v seed P p <$> ($ᵗ Seed : ProbComp Seed)] +
      credit (externalQueries h t a f v seed P p n LIFETIME) ≤
    bill (runTable h t a f v seed P p n LIFETIME emptyCore) +
      unitCost (SiteEvent h t a f v seed P n p) := by
  classical
  let y := runTable h t a f v seed P p n LIFETIME emptyCore
  let xs := externalQueries h t a f v seed P p n LIFETIME
  let z := shadow h t a f v seed P p [] 0
  have hm := simulation h t a f v seed P p n LIFETIME emptyCore [] 0 (synced_empty ..)
  have hy : y.2 = xs.length := hm.1
  have hu : Pr[won n | play h t a f v seed P p <$> ($ᵗ Seed : ProbComp Seed)] ≤
      unitCost (detBadH covL y.1) + unitCost (SiteEvent h t a f v seed P n p) +
      Pr[SaltHit xs | $ᵗ Seed] := by
    by_cases hd : detBadH covL y.1
    · rw [unitCost,if_pos hd]
      exact probEvent_le_one.trans (le_self_add.trans le_self_add)
    by_cases he : SiteEvent h t a f v seed P n p
    · rw [unitCost,unitCost,if_pos he]
      exact probEvent_le_one.trans (le_add_self.trans le_self_add)
    refine le_trans ?_ le_add_self
    rw [probEvent_map]
    refine probEvent_mono ?_
    intro r _ hw
    by_contra hmiss
    have hs : Succeeds n z := shadow_win h t a f v seed P n p r hw hmiss
    have hcov : CoveredOutput a v P z := Classical.byContradiction fun e => he ⟨hs,e⟩
    apply hd
    exact hm.2 (by rw [Nat.zero_add]; exact hs.2) (by simpa using success_life n z hs) hcov
  change _ + credit xs ≤ bill y + _
  refine (add_le_add_left hu _).trans ?_
  rw [add_assoc,add_right_comm (unitCost (detBadH covL y.1))]
  refine add_le_add ?_ le_rfl
  unfold bill
  rw [hy]
  exact add_le_add le_rfl (price_credit xs)


open S2795.Red.Gen (ev_swap)
open Bgs4.Ext2899.R97 (ev_const)

/-- A uniform secret key is two independent uniform halves, even for an
observable depending jointly on the signing tree and the salt key. -/
theorem uniform_key (g : SecretKey → ENNReal) :
    expectedValue ($ᵗ SecretKey : ProbComp SecretKey) g =
      expectedValue ($ᵗ Seed : ProbComp Seed) fun i =>
        expectedValue ($ᵗ Seed : ProbComp Seed) fun j => g (joinKey i j) := by
  simp only [expectedValue_def,tsum_fintype,probOutput_uniformSample]
  rw [← Fintype.sum_equiv halves (fun x => (↑(Fintype.card SecretKey) : ENNReal)⁻¹ *
    g (joinKey x.1 x.2)) _ (by intro x; rfl),Fintype.sum_prod_type]
  have he : Fintype.card SecretKey = Fintype.card Seed * Fintype.card Seed :=
    (Fintype.card_congr halves).symm.trans (Fintype.card_prod ..)
  rw [he,Nat.cast_mul]
  simp only [Finset.mul_sum,← mul_assoc]
  have hk : ((↑(Fintype.card Seed) : ENNReal) * ↑(Fintype.card Seed))⁻¹ =
      (↑(Fintype.card Seed) : ENNReal)⁻¹ * (↑(Fintype.card Seed) : ENNReal)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inr (by finiteness)) (Or.inl (by finiteness))]
  rw [hk]


theorem shuffle {I W V A J : Type} (i : ProbComp I) (w : ProbComp W) (v : ProbComp V)
    (a : ProbComp A) (j : ProbComp J) (g : I → W → V → A → J → ENNReal) :
    (expectedValue i fun r => expectedValue w fun f => expectedValue v fun d =>
      expectedValue a fun x => expectedValue j fun p => g r f d x p) =
    (expectedValue w fun f => expectedValue j fun p => expectedValue a fun x =>
      expectedValue v fun d => expectedValue i fun r => g r f d x p) := by
  rw [ev_swap]
  apply expectedValue_congr_of_support
  intro f _
  rw [ev_swap]
  trans expectedValue v fun d => expectedValue a fun x => expectedValue j fun p =>
    expectedValue i fun r => g r f d x p
  · apply expectedValue_congr_of_support
    intro d _
    rw [ev_swap]
    apply expectedValue_congr_of_support
    intro x _
    rw [ev_swap]
  rw [ev_swap]
  trans expectedValue a fun x => expectedValue j fun p =>
    expectedValue v fun d => expectedValue i fun r => g r f d x p
  · apply expectedValue_congr_of_support
    intro x _
    rw [ev_swap]
  rw [ev_swap]

noncomputable def playing (p : Script) (r : Seed) :=
  Pr[won n | (pure (play h t a f v seed P p r) : ProbComp Result)]

theorem game_play (ht : evalWithAnswerFn h (makeTopM (skSeedOf sk)) = some t)
    (hp : (pool h (skSeedOf sk) t).Nonempty)
    (hv : v ∈ support (valueDraw (pool h (skSeedOf sk) t) (topTarget t)))
    (hf : f ∈ support (fiberDraw (pool h (skSeedOf sk) t) (topTarget t))) :
    Pr[won n | replayGame (install sk h a (restore f v)) adv sk] =
      expectedValue (strategies adv (rootPK h t)) fun p => playing h t a f v
        (skSeedOf sk) (det hp (topTarget t) (pure false)) n p (skPrfOf sk) := by
  rw [← probEvent_evalSPMF,installed_script h t sk adv a f v ht,probEvent_evalSPMF,
    probEvent_bind_eq_expectedValue,installed_signer h t sk a f v hp hv hf]
  have he : joinKey (skSeedOf sk) (skPrfOf sk) = sk := halves.right_inv sk
  unfold playing play
  simp only [he]

abbrev Factor := Fibers → Script → (Message → Answer) → Values → ENNReal

noncomputable def average (g : Factor) :=
  expectedValue (fiberDraw (pool h seed t) (topTarget t)) fun f =>
  expectedValue (strategies adv (rootPK h t)) fun p => expectedValue salts fun a =>
  expectedValue (valueDraw (pool h seed t) (topTarget t)) fun v => g f p a v

theorem average_add (g j : Factor) :
    average h t adv seed (fun f p a v => g f p a v + j f p a v) =
      average h t adv seed g + average h t adv seed j := by
  simp only [average,expectedValue_add]

theorem average_mono {g j : Factor} (hc : ∀ f p a v, g f p a v ≤ j f p a v) :
    average h t adv seed g ≤ average h t adv seed j := by
  unfold average
  apply expectedValue_mono_of_support
  intro f _
  apply expectedValue_mono_of_support
  intro p _
  apply expectedValue_mono_of_support
  intro a _
  apply expectedValue_mono_of_support
  exact fun v _ => hc f p a v

noncomputable def keyWin :=
  expectedValue ($ᵗ Seed : ProbComp Seed) fun r =>
    Pr[won n | projected adv (joinKey seed r,h)]

noncomputable def rawWin : Factor := fun f p a v =>
  Pr[won n | play h t a f v seed P p <$> ($ᵗ Seed : ProbComp Seed)]

theorem keywin_eq (ht : evalWithAnswerFn h (makeTopM seed) = some t)
    (hp : (pool h seed t).Nonempty) :
    keyWin h adv seed n =
      average h t adv seed (rawWin h t seed (det hp (topTarget t) (pure false)) n) := by
  let g := fun r f v a p => playing h t a f v seed (det hp (topTarget t) (pure false)) n p r
  refine Eq.trans ?_ ((shuffle ($ᵗ Seed : ProbComp Seed) (fiberDraw (pool h seed t) (topTarget t))
    (valueDraw (pool h seed t) (topTarget t)) salts (strategies adv (rootPK h t)) g).trans ?_)
  · unfold keyWin
    apply expectedValue_congr_of_support
    intro r _
    have hs : evalWithAnswerFn h (makeTopM (skSeedOf (joinKey seed r))) = some t := by
      rw [left_key,ht]
    unfold projected losses actualTarget
    simp only [tree_top,ht,Option.elim_some,actual_pool h seed t ht,left_key,
      probEvent_bind_eq_expectedValue]
    apply expectedValue_congr_of_support
    intro f hf
    apply expectedValue_congr_of_support
    intro v hv
    apply expectedValue_congr_of_support
    intro a _
    have he := game_play h t (joinKey seed r) adv a f v n hs
      (by rw [left_key]; exact hp) (by rw [left_key]; exact hv) (by rw [left_key]; exact hf)
    simpa only [g,left_key,right_key] using he
  · simp only [average,rawWin,map_eq_bind_pure_comp,Function.comp_apply,
      probEvent_bind_eq_expectedValue,g,playing]


noncomputable def unspent : Factor := fun f p a v =>
  credit (externalQueries h t a f v seed P p n LIFETIME)

noncomputable def siteCost : Factor := fun f p a v =>
  unitCost (SiteEvent h t a f v seed P n p)

noncomputable def tableCost : Factor := fun f p a v =>
  bill (runTable h t a f v seed P p n LIFETIME emptyCore)

theorem table_bound (ht : evalWithAnswerFn h (makeTopM seed) = some t)
    (hp : (pool h seed t).Nonempty) :
    let d := det hp (topTarget t) (pure false)
    keyWin h adv seed n + average h t adv seed (unspent h t seed d n) ≤
      average h t adv seed (tableCost h t seed d n) +
      average h t adv seed (siteCost h t seed d n) := by
  dsimp only
  rw [keywin_eq h t adv seed n ht hp,← average_add,← average_add]
  apply average_mono
  exact fun f p a v => price_play ..

/-- These are simulator coins. They have no access to the salt table or
the digest table used to run the detached game. -/
abbrev Coins := Option (Contest.Top × Fibers × Script)

noncomputable def sampler : ProbComp Coins :=
  (evalWithAnswerFn h (makeTopM seed)).elim (pure none) fun u =>
    fiberDraw (pool h seed u) (topTarget u) >>= fun f =>
    strategies adv (rootPK h u) >>= fun p => pure (some (u,f,p))

noncomputable def machine : Coins → Detached
  | none => .done
  | some (u,f,p) => translate h u f seed p

noncomputable def fixedParams :=
  forKey (faults h seed)
    ((evalWithAnswerFn h (makeTopM seed)).elim (fun _ => ⟨0,by decide⟩) topTarget) (pure false)

theorem fixed_eq : params (sk,h) (pure false) = fixedParams h (skSeedOf sk) := by
  unfold params actualTarget losses fixedParams
  dsimp only
  rw [tree_top]

noncomputable def fee :=
  expectedValue (sampler h adv seed) fun c =>
    keyExpense (fixedParams h seed) (machine h seed c) n

theorem fee_eq (ht : evalWithAnswerFn h (makeTopM seed) = some t)
    (hp : (pool h seed t).Nonempty) :
    fee h adv seed n =
      average h t adv seed (tableCost h t seed (det hp (topTarget t) (pure false)) n) := by
  have hd : fixedParams h seed = det hp (topTarget t) (pure false) := by
    rw [fixedParams,ht,Option.elim_some]
    unfold forKey
    simp only [actual_pool h seed t ht,dif_pos hp]
  unfold fee sampler average
  simp only [ht,Option.elim_some,expectedValue_bind,expectedValue_pure,hd]
  apply expectedValue_congr_of_support
  intro f _
  apply expectedValue_congr_of_support
  intro p _
  rw [bill_law]
  rfl

abbrev RateFn := Hash → Contest.Top → Seed → Bgs4.Ext2899.R97.Prm Counter Digest → ℕ → Factor

open Classical in
noncomputable def live (g : RateFn) : ENNReal :=
  (evalWithAnswerFn h (makeTopM seed)).elim 0 fun u =>
    if hp : (pool h seed u).Nonempty then
      average h u adv seed (g h u seed (det hp (topTarget u) (pure false)) n)
    else 0

theorem live_eq (ht : evalWithAnswerFn h (makeTopM seed) = some t)
    (hp : (pool h seed t).Nonempty) (g : RateFn) :
    live h adv seed n g =
      average h t adv seed (g h t seed (det hp (topTarget t) (pure false)) n) := by
  rw [live,ht,Option.elim_some,dif_pos hp]

theorem no_top (ht : evalWithAnswerFn h (makeTopM seed) = none) :
    keyWin h adv seed n = 0 := by
  classical
  unfold keyWin
  rw [← ev_const ($ᵗ Seed : ProbComp Seed) 0]
  apply expectedValue_congr_of_support
  intro r _
  unfold projected
  simp only [probEvent_bind_eq_expectedValue]
  have he (f : Fibers) (v : Values) (a : Message → Answer) :
      Pr[won n | replayGame (install (joinKey seed r) h a (restore f v)) adv (joinKey seed r)] = 0 := by
    unfold replayGame
    rw [same_top,left_key,ht,Option.elim_none]
    simp [won]
  simp only [he,ev_const]

noncomputable def tooSmall :=
  unitCost ((usable (faults h seed)).card < GateC.Renewal.poolSize true)

theorem by_key :
    keyWin h adv seed n + live h adv seed n unspent ≤
      fee h adv seed n + live h adv seed n siteCost + tooSmall h seed := by
  classical
  cases ht : evalWithAnswerFn h (makeTopM seed) with
  | none =>
    rw [no_top h adv seed n ht,live,ht,Option.elim_none,zero_add]
    exact zero_le
  | some u =>
    by_cases hp : (pool h seed u).Nonempty
    · rw [live_eq h u adv seed n ht hp,live_eq h u adv seed n ht hp,fee_eq h u adv seed n ht hp]
      exact (table_bound h u adv seed n ht hp).trans le_self_add
    have hl : tooSmall h seed = 1 := by
      rw [tooSmall,actual_pool h seed u ht,Finset.not_nonempty_iff_eq_empty.mp hp,
        Finset.card_empty,unitCost,if_pos (by decide)]
    rw [hl,live,ht,Option.elim_some,dif_neg hp,add_zero]
    refine le_trans ?_ le_add_self
    unfold keyWin
    rw [← ev_const ($ᵗ Seed : ProbComp Seed) 1]
    exact expectedValue_mono_of_support fun _ _ => probEvent_le_one


open S2795.Budgets (tableDraw)

variable (D : Finset Query)

noncomputable def onKeys (g : Hash → Seed → ENNReal) :=
  expectedValue (draw D) fun e => g e.2 (skSeedOf e.1)

theorem onKeys_add (g j : Hash → Seed → ENNReal) :
    onKeys D (fun h i => g h i + j h i) = onKeys D g + onKeys D j :=
  expectedValue_add ..

theorem onKeys_mono {g j : Hash → Seed → ENNReal} (hle : ∀ h i, g h i ≤ j h i) :
    onKeys D g ≤ onKeys D j :=
  expectedValue_mono_of_support fun _ _ => hle _ _

theorem projected_keys :
    Pr[won n | draw D >>= projected adv] = onKeys D (fun h i => keyWin h adv i n) := by
  rw [probEvent_bind_eq_expectedValue,onKeys,draw,expectedValue_bind,expectedValue_bind,
    uniform_key,uniform_key]
  apply expectedValue_congr_of_support
  intro i _
  simp only [expectedValue_map,left_key,ev_const]
  rw [ev_swap]
  rfl

noncomputable def coinsFor (e : Environment) := sampler e.2 adv (skSeedOf e.1)
noncomputable def simulator (y : Environment × Coins) :=
  machine y.1.2 (skSeedOf y.1.1) y.2

noncomputable def expense :=
  expectedValue (draw D >>= fun e => (fun r => (e,r)) <$> coinsFor adv e)
    (fun y => keyExpense (params y.1 (pure false)) (simulator y) n)

theorem fee_keys : onKeys D (fun h i => fee h adv i n) = expense adv n D := by
  unfold expense onKeys fee
  rw [expectedValue_bind]
  apply expectedValue_congr_of_support
  rintro ⟨k,b⟩ _
  rw [expectedValue_map]
  simp only [coinsFor,simulator,fixed_eq]

theorem small_keys (hd : Covers adv D) :
    onKeys D tooSmall ≤ ENNReal.ofReal (1 / (2 : ℝ)^160) := by
  classical
  let E := fun e => (usable (losses e)).card < GateC.Renewal.poolSize true
  apply le_trans _ (pool_tail (draw D) losses (draw_law adv hd) true)
  exact le_of_eq (@expectedValue_ite_one _ _ _ (draw D) E
    (fun x => Classical.propDecidable (E x)))

noncomputable def total (g : RateFn) :=
  onKeys D fun h i => live h adv i n g

/-- The sampler and the detached adversary are now explicit. The only
unpriced successful outputs in the projected experiment are those
outside the fresh coverage event. -/
theorem adaptive_bound (hd : Covers adv D) (hf : Full D) :
    Pr[won n | draw D >>= costedOnce adv] + total adv n D unspent ≤
      expense adv n D + total adv n D siteCost + ENNReal.ofReal (1 / (2 : ℝ)^160) := by
  rw [← probEvent_evalSPMF (p := won n) (mx := draw D >>= costedOnce adv),
    projection_eq adv D hf,probEvent_evalSPMF,projected_keys,← fee_keys]
  refine le_trans ?_ (add_le_add le_rfl (small_keys adv D hd))
  unfold total
  rw [← onKeys_add,← onKeys_add,← onKeys_add]
  exact onKeys_mono D (fun h i => by_key h adv i n)

theorem other_length (p : Script) (rem sr : ℕ) : (others b s p rem sr).length ≤ rem := by
  induction p generalizing rem sr with
  | finish out => rw [other_fin]; exact Nat.zero_le _
  | hash q k ih =>
    cases rem with
    | zero => exact le_rfl
    | succ rem =>
      rw [other_hash]
      cases address q with
      | some _ => exact (ih (b q) rem sr).trans (Nat.le_succ _)
      | none => exact Nat.succ_le_succ (ih (b q) rem sr)
  | sign m k ih =>
    cases rem with
    | zero => exact le_rfl
    | succ rem =>
      cases sr with
      | zero => exact Nat.zero_le _
      | succ sr =>
        rw [other_sign]
        exact (ih (s m) rem sr).trans (Nat.le_succ _)

theorem unspent_bound : live h adv seed n unspent ≤ rate * n := by
  unfold live
  cases evalWithAnswerFn h (makeTopM seed) with
  | none => exact zero_le
  | some u =>
    rw [Option.elim_some]
    split
    · rename_i hp
      have hc : average h u adv seed (fun _ _ _ _ => rate * n) = rate * n := by
        simp only [average,ev_const]
      refine le_trans (average_mono h u adv seed ?_) (le_of_eq hc)
      intro f p a v
      unfold unspent credit
      refine mul_le_mul_right ?_ _
      exact Nat.cast_le.mpr ((Nat.sub_le ..).trans (other_length ..))
    · exact zero_le

theorem unspent_finite : total adv n D unspent ≠ ∞ := by
  have hu : total adv n D unspent ≤ rate * n := by
    refine le_trans (onKeys_mono D (j := fun _ _ => rate * n) (fun _ _ =>
      unspent_bound ..)) ?_
    rw [onKeys,ev_const]
  exact ne_of_lt (hu.trans_lt (by unfold rate; finiteness))


/-- The remaining tree estimate uses the actual signer and the actual
verification script, averaged over one common oracle. Only unused calls
may be charged here. Salt guesses are already accounted for. -/
def SiteBound : Prop :=
  ∀ (b : Adversary sizes) (q : ℕ), 381547 ≤ q → q ≤ 2^127 →
    ∃ D, Covers b D ∧ Full D ∧
      expense b q D + total b q D siteCost + ENNReal.ofReal (1 / (2 : ℝ)^160) ≤
        total b q D unspent + residual q (expense b q D)

theorem compare_sites (hs : SiteBound) : Comparison := by
  intro b q hlo hhi
  obtain ⟨D,hd,hf,he⟩ := hs b q hlo hhi
  refine ⟨D,hd,Coins,coinsFor b,fun _ => pure false,simulator,?_⟩
  have hle := (adaptive_bound b q D hd hf).trans he
  rw [add_comm _ (total b q D unspent)] at hle
  exact ENNReal.le_of_add_le_add_left (unspent_finite b q D) hle

theorem secure_of_sites (hs : SiteBound) (hr : MeanTable)
    (hh : PathRest 1 waterCut) (hp : PairRest 1 waterCut) :
    S2795.Transfer.IdealSecure idealProgram :=
  secure_of_comparison (compare_sites hs) hr hh hp

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open S2795 (skSeedOf skPrfOf)
open S2795.Transfer (calls runFixed runFixed_bind runFixed_query runFixed_pure runFixed_liftM
  interaction_dom signingOracle signingOracle_run fixed checkForgery interact)
open S2795.Security.Proj (tab tab_absorb)
open S2795.Red (gameSk)
open Bgs4.Ext2899.R97 (Adv Core emptyCore)
open S2795.Eager (TInv etouch_props esignLookup_props ehqLookup_props etouch ehqLookup esignLookup erun Grow IsSignedAt)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 650000
set_option exponentiation.threshold 1000000
set_option backward.isDefEq.respectTransparency false


variable (h : Hash) (t : Contest.Top) (adv : Adversary sizes) (a : Message → Answer)
  (f : Fibers) (v : Values) (seed : Seed) (P : Bgs4.Ext2899.R97.Prm Counter Digest)
  (n : ℕ)
attribute [local irreducible] ftsSignM ftsVerifyM HT.verifyPath HT.levelsM
  attemptM layout encode decode reply tableSign base known available
  Route.ofRank Route.unrank Route.blocks


/-- The raw HMsg value for the forgery, before filtering for the top
carry and the live set. All four verification levels are retained. -/
def CheckedPath (b : Hash) (pk : PublicKey) (w : Forgery sizes) (x : ParsedSig)
    (c : Carry) (d : Digest) : Prop :=
  decode w.signature = some x ∧ decodeHMsg (b (messageAddr (lastPoint w))) = some (c,d) ∧
    ∃ u, HT.joinTop x.2.2 c = some u ∧ HT.padOK d.1 x.2.2 = true ∧
      evalWithAnswerFn b (HT.verifyPath ask pk x d.1 d.route u) = true

theorem point_of (w : Forgery sizes) (x : ParsedSig) (hx : decode w.signature = some x) :
    lastPoint w = (nonceCounter (x.1.1,x.1.2.1),w.message) := by
  unfold lastPoint
  rw [hx]

theorem point_addr (r : Nonce) (m : Message) :
    messageAddr (nonceCounter r,m) = asQuery (msgBlock r m) :=
  congrArg (fun y => asQuery (msgBlock y m)) (nonce_back r)

theorem read_check (pk : PublicKey) (w : Forgery sizes)
    (he : (evalWithAnswerFn h (verifyF pk w)).isSome = true) :
    evalWithAnswerFn h (verifyIdeal pk w.message w.signature) = true := by
  rw [verifyF,idealProgram,map_eq_bind_pure_comp,evalWithAnswerFn_bind,
    Function.comp_apply,evalWithAnswerFn_pure] at he
  split at he
  · assumption
  · cases he

theorem read_hmsg {M : Type → Type} [Monad M] {call : Block → M Answer}
    (u : Run call) (pk : PublicKey) (m : Message) (sig : Sig)
    (hv : u.out (HT.verifyIdeal call pk m sig) = true) :
    ∃ x, decode sig = some x ∧ u.out (HT.verifyDigest call pk x
      (u.out (call (msgBlock (x.1.1,x.1.2.1) m)))) = true := by
  unfold HT.verifyIdeal at hv
  cases hx : decode sig with
  | none =>
    rw [hx,u.out_pure] at hv
    cases hv
  | some x =>
    rw [hx,u.out_bind] at hv
    exact ⟨x,rfl,hv⟩

theorem check_cases {M : Type → Type} [Monad M] {call : Block → M Answer}
    (r : Run call) (raw : Option (Carry × Digest)) (join : Carry → Option ℕ)
    (valid : Pos → Bool) (k : Digest → ℕ → M Bool)
    (hv : r.out (HT.withDigest raw join valid k) = true) :
    ∃ c d, raw = some (c,d) ∧ ∃ u, join c = some u ∧ valid d.1 = true ∧
      r.out (k d u) = true := by
  rcases raw with _|⟨c,d⟩
  · rw [HT.withDigest,r.out_pure] at hv
    cases hv
  rw [HT.withDigest] at hv
  cases hu : join c with
  | none =>
    rw [hu,r.out_pure] at hv
    cases hv
  | some u =>
    simp only [hu] at hv
    split at hv
    · exact ⟨c,d,rfl,u,hu,by assumption,hv⟩
    · rw [r.out_pure] at hv
      cases hv

theorem read_path {M : Type → Type} [Monad M] {call : Block → M Answer}
    (r : Run call) (pk : PublicKey) (x : ParsedSig) (y : Answer)
    (hv : r.out (HT.verifyDigest call pk x y) = true) :
    ∃ c d, decodeHMsg y = some (c,d) ∧
    ∃ u, HT.joinTop x.2.2 c = some u ∧ HT.padOK d.1 x.2.2 = true ∧
      r.out (HT.verifyPath call pk x d.1 d.route u) = true := by
  unfold HT.verifyDigest at hv
  exact check_cases r _ _ _ _ hv

theorem verified_path (pk : PublicKey) (w : Forgery sizes)
    (he : (evalWithAnswerFn h (verifyF pk w)).isSome = true) :
    ∃ x c d, CheckedPath h pk w x c d := by
  obtain ⟨x,hx,hv⟩ := read_hmsg (Contest.run h) pk w.message w.signature (read_check h pk w he)
  obtain ⟨c,d,hd,hu⟩ := read_path (Contest.run h) _ _ _ hv
  refine ⟨x,c,d,hx,?_,hu⟩
  rw [point_of w x hx,point_addr]
  exact hd

def Consistent (s : Signer) (l : Log) := ∀ e ∈ l, e.2 = s e.1

theorem trace_consistent (s : Signer) (p : Script) (l : Log) (u : ℕ)
    (hc : Consistent s l) : Consistent s (trace h s p l u).log := by
  induction p generalizing l u with
  | finish => exact hc
  | hash q k ih => exact ih (h q) _ _ hc
  | sign m k ih =>
    rw [trace]
    refine ih _ _ _ ?_
    intro e he
    rcases List.mem_append.mp he with hy | hy
    · exact hc e hy
    · obtain rfl := List.mem_singleton.mp hy
      rfl

theorem checked_script (pk : PublicKey) (p : Script)
    (hp : p ∈ support (strategies adv pk)) (s : Signer) (w : Forgery sizes)
    (ho : (trace h s p [] 0).out = some w) :
    (evalWithAnswerFn h (verifyF pk w)).isSome = true := by
  rw [strategies,support_map,Set.mem_image] at hp
  obtain ⟨k,-,rfl⟩ := hp
  rw [trace_append] at ho
  dsimp only at ho
  cases he : (trace h s k [] 0).out with
  | none => rw [he,endCheck,trace] at ho; cases ho
  | some w' =>
    rw [he,endCheck,trace_check] at ho
    dsimp only at ho
    split at ho
    · cases Option.some.inj ho
      assumption
    · cases ho


def Authentic (w : Forgery sizes) (c : Carry) (d : Digest) : Prop :=
  c = topTarget t d.1 ∧ reply h seed t (lastPoint w).1 d = some w.signature

theorem auth_digest (w : Forgery sizes) (x : ParsedSig) (c : Carry) (d : Digest)
    (hv : v ∈ support (valueDraw (pool h seed t) (topTarget t)))
    (hf : f ∈ support (fiberDraw (pool h seed t) (topTarget t)))
    (hk : CheckedPath (base h f v) (rootPK h t) w x c d)
    (ha : Authentic h t seed w c d) : v (lastPoint w) = some d := by
  have he := hk.2.1
  rw [base_at] at he
  rw [← restore_valid (topTarget t) hv hf,filter_some]
  refine ⟨?_,(reply_live h seed t (lastPoint w).1 d).mp ?_⟩
  · rw [decodeHMsgTarget,he]
    change (if c = topTarget t d.1 then some d else none) = some d
    rw [if_pos ha.1]
  · rw [ha.2]; rfl

theorem no_replay (z : History) (w : Forgery sizes) (c : Carry) (d : Digest)
    (ho : z.out = some w) (hw : Succeeds n z)
    (hc : Consistent (tableSign h t a v seed P) z.log) (ha : Authentic h t seed w c d) :
    ∀ e ∈ z.log, e.1 = (lastPoint w).2 →
      firstPair a v P (lastPoint w).2 ≠ some ((lastPoint w).1,d) := by
  intro e he hm hp
  have htrue := hw.1
  rw [finalAnswer,ho] at htrue
  have hn := of_decide_eq_true (Bool.and_eq_true_iff.mp htrue).2
  refine hn ⟨e,he,hm.trans (last_message w),?_⟩
  rw [hc e he,hm,tableSign,hp,reconstitute,Option.bind_some,reply_tree]
  exact ha.2

theorem genuine_fts (w : Forgery sizes) (x : ParsedSig) (c : Carry) (d : Digest)
    (hx : decode w.signature = some x) (ha : Authentic h t seed w c d) :
    x.2.1 = packFts (evalWithAnswerFn h (ftsSignM ask d.route seed)) := by
  have hr := ha.2
  unfold reply at hr
  have ht := attempt_outcome h seed t (counterNonce (lastPoint w).1) d
  generalize evalWithAnswerFn h (attemptM ..) = y at hr ht
  cases y with
  | inl => cases hr
  | inr sig =>
    cases Option.some.inj hr
    obtain ⟨-,ctr,hts,hs⟩ := ht
    rw [hs,decode_encode] at hx
    cases Option.some.inj hx
    rfl


/-- The checked path contains a different carry or different opening
from the one the real signer would return for this counter and digest.
The latter includes acceptance at a dead position. -/
def BindingEvent (p : Script) : Prop :=
  let z := shadow h t a f v seed P p [] 0
  Succeeds n z ∧ ∃ w x c d, z.out = some w ∧
    CheckedPath (base h f v) (rootPK h t) w x c d ∧ ¬ Authentic h t seed w c d

/-- The opening is the actual packed FTS proof, but one of the fifty
required chain values was unavailable from the complete signing history. -/
def MissingCut (p : Script) : Prop :=
  let z := shadow h t a f v seed P p [] 0
  Succeeds n z ∧ ∃ w x c d, z.out = some w ∧
    CheckedPath (base h f v) (rootPK h t) w x c d ∧ Authentic h t seed w c d ∧
    v (lastPoint w) = some d ∧
    x.2.1 = packFts (evalWithAnswerFn h (ftsSignM ask d.route seed)) ∧
    ∃ i < 50, ¬ available (histAt (digests a v P z.log) d.1) d.route i (d.route.depth i)

theorem classify (p : Script) (hp : p ∈ support (strategies adv (rootPK h t)))
    (hv : v ∈ support (valueDraw (pool h seed t) (topTarget t)))
    (hf : f ∈ support (fiberDraw (pool h seed t) (topTarget t)))
    (he : SiteEvent h t a f v seed P n p) :
    BindingEvent h t a f v seed P n p ∨ MissingCut h t a f v seed P n p := by
  classical
  let z := shadow h t a f v seed P p [] 0
  let s := tableSign h t a v seed P
  have hw : Succeeds n z := he.1
  have ho : z.out ≠ none := by
    intro hx
    have hh := hw.1
    rw [finalAnswer,hx] at hh
    cases hh
  obtain ⟨w,hw'⟩ := Option.ne_none_iff_exists'.mp ho
  have hchk := checked_script (base h f v) adv _ p hp s w hw'
  obtain ⟨x,c,d,hk⟩ := verified_path _ _ _ hchk
  by_cases ha : Authentic h t seed w c d
  · have hval := auth_digest h t f v seed w x c d hv hf hk ha
    have hc : Consistent s z.log :=
      trace_consistent (base h f v) s p [] 0 (by simp [Consistent])
    have hnew := no_replay h t a v seed P n z w c d hw' hw hc ha
    refine Or.inr ⟨hw,w,x,c,d,hw',hk,ha,hval,genuine_fts h t seed _ _ _ _ hk.1 ha,?_⟩
    by_contra! hg
    exact he.2 ⟨w,d,hw',hval,covered_iff.mpr hg,hnew⟩
  · exact Or.inl ⟨hw,w,x,c,d,hw',hk,ha⟩


noncomputable def bindingCost : Factor := fun f p a v =>
  unitCost (BindingEvent h t a f v seed P n p)
noncomputable def missingCost : Factor := fun f p a v =>
  unitCost (MissingCut h t a f v seed P n p)

theorem classify_average :
    average h t adv seed (siteCost h t seed P n) ≤
      average h t adv seed (bindingCost h t seed P n) +
        average h t adv seed (missingCost h t seed P n) := by
  classical
  rw [← average_add]
  unfold average
  apply expectedValue_mono_of_support
  intro f hf
  apply expectedValue_mono_of_support
  intro p hp
  apply expectedValue_mono_of_support
  intro a _
  apply expectedValue_mono_of_support
  intro v hv
  unfold siteCost bindingCost missingCost unitCost
  dsimp only
  split
  · rename_i he
    rcases classify h t adv a f v seed P n p hp hv hf he with hb | hc
    · rw [if_pos hb]; exact le_self_add
    · rw [if_pos hc]; exact le_add_self
  · exact zero_le

theorem classify_live :
    live h adv seed n siteCost ≤ live h adv seed n bindingCost + live h adv seed n missingCost := by
  classical
  cases ht : evalWithAnswerFn h (makeTopM seed) with
  | none =>
    rw [live,ht,Option.elim_none]
    exact zero_le
  | some u =>
    by_cases hp : (pool h seed u).Nonempty
    · rw [live_eq h u adv seed n ht hp,live_eq h u adv seed n ht hp,live_eq h u adv seed n ht hp]
      exact classify_average ..
    · rw [live,ht,Option.elim_some,dif_neg hp]
      exact zero_le

variable (D : Finset Query)

theorem classify_total :
    total adv n D siteCost ≤ total adv n D bindingCost + total adv n D missingCost := by
  unfold total
  rw [← onKeys_add]
  exact onKeys_mono D (fun h i => classify_live h adv i n)

/-- A sufficient estimate involving only verified openings and the
non-salt query budget. It does not quantify over reductions or simulators. -/
def OpeningBound : Prop :=
  ∀ (b : Adversary sizes) (q : ℕ), 381547 ≤ q → q ≤ 2^127 →
    ∃ D, Covers b D ∧ Full D ∧
      total b q D bindingCost + total b q D missingCost + ENNReal.ofReal (1 / (2 : ℝ)^160) ≤
        total b q D unspent + ENNReal.ofReal ((q : ℝ) / (20000 * 2^127))

theorem sites_of_openings (ho : OpeningBound) : SiteBound := by
  intro b q hlo hhi
  obtain ⟨D,hd,hf,he⟩ := ho b q hlo hhi
  refine ⟨D,hd,hf,?_⟩
  rw [add_assoc]
  refine (add_le_add le_rfl ((add_le_add (classify_total b q D) le_rfl).trans he)).trans ?_
  rw [add_left_comm,residual]
  refine add_le_add le_rfl ?_
  exact le_mul_of_one_le_left' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))

theorem secure_of_openings (ho : OpeningBound) (hr : MeanTable)
    (hh : PathRest 1 waterCut) (hp : PairRest 1 waterCut) :
    S2795.Transfer.IdealSecure idealProgram :=
  secure_of_sites (sites_of_openings ho) hr hh hp


section Cuts
variable {M : Type → Type} [Monad M] {call : Block → M Answer} (u : Run call) (r : Route)

/-- The starting value on the terminal chain is a half of the
position-specific PRF answer. Other starting values are node endpoints
from the preceding row of the same ring. -/
def terminalStart :=
  let j := r.index 49
  ((u.out (pairSeed call r seed (j/2))).extractLsb' (128*(j%2)) 128).setWidth 129

def edgeStart (i : ℕ) :=
  ((u.out (ftsRoundsM call r seed (48-i))).cells (r.sibling i)).endpoint

def chainStart (i : ℕ) := if i = 49 then terminalStart seed u r else edgeStart seed u r i
def chainSite (r : Route) (i : ℕ) :=
  if i = 49 then terminal r (r.index 49) else incoming r (i+1) (r.sibling i)
def chainValue (i : ℕ) :=
  u.out (walk call (chainSite r i) (6 - (r.depth i).val) 0 (chainStart seed u r i))

def fieldValue (x : FtsFields) (i : ℕ) :=
  if i = 49 then x.opening.privateCut else x.opening.edge i

theorem terminal_value (k : ℕ) :
    (u.out (ftsRoundsM call r seed k)).proof.privateCut = chainValue seed u r 49 := by
  induction k with
  | zero =>
    have hl : r.index 49 < RING_M := r.index_lt 49
    have hi : r.index 49 / 2 < (RING_M+1)/2 := by omega
    simp only [ftsRoundsM,u.out_bind,u.out_pure,u.table_at _ hl,bottomCell,
      save,u.table_at _ hi,chainValue,chainStart,chainSite,if_true,terminalStart]
  | succ k ih =>
    rw [ftsRoundsM,u.out_bind,u.out_bind,u.out_bind,u.out_pure]
    exact ih

theorem edge_value (k i : ℕ) (hk : k ≤ 49) (hi : i < 49) (hr : 49-k ≤ i) :
    (u.out (ftsRoundsM call r seed k)).proof.edge i = chainValue seed u r i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [ftsRoundsM,u.out_bind,u.out_bind,u.out_bind,u.out_pure]
    dsimp only
    split
    · rename_i he
      subst i
      rw [u.table_at _ (r.sibling_lt _)]
      simp only [chainValue,chainStart,chainSite,edgeStart,if_neg (by omega : 48-k ≠ 49),
        show 48-(48-k) = k by omega,save,u.out_bind,u.out_pure]
    · exact ih (by omega) (by omega)

theorem field_value (i : ℕ) (hi : i < 50) :
    fieldValue (packFts (u.out (ftsSignM call r seed))) i = chainValue seed u r i := by
  have node_eq (x : Node) : BitVec.ofNat 129 x.toNat = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt x.isLt]
  rw [pack_fts_eq _ (u.sign_encodable r seed)]
  by_cases he : i = 49
  · subst i
    simp only [fieldValue,if_true,FtsFields.opening,Signed.toFields,node_eq,
      ftsSignM,u.out_bind,u.out_pure]
    exact terminal_value seed u r 49
  · have hl : i < 49 := by omega
    simp only [fieldValue,if_neg he,FtsFields.opening,dif_pos hl,Signed.toFields,node_eq,
      ftsSignM,u.out_bind,u.out_pure]
    exact edge_value seed u r 49 i (by decide) hl (by omega)

end Cuts


theorem site_eq (r s : Route) (i j : ℕ) (he : chainSite r i = chainSite s j) :
    i = j ∧ r.pos = s.pos ∧
      (if i = 49 then r.index 49 = s.index 49 else r.sibling i = s.sibling i) := by
  unfold chainSite at he
  split at he <;> split at he
  · rename_i hi hj
    subst i j
    exact ⟨rfl,congrArg Site.pos he,congrArg Site.idx he⟩
  · cases congrArg Site.op he
  · cases congrArg Site.op he
  · rename_i hi _
    have h : i+1 = j+1 := congrArg Site.layer he
    obtain rfl := Nat.succ.inj h
    rw [if_neg hi]
    exact ⟨rfl,congrArg Site.pos he,congrArg Site.idx he⟩

section Shared
variable {M : Type → Type} [Monad M] {call : Block → M Answer} (u : Run call)

theorem same_chain {r s : Route} {i j : ℕ} (hi : i < 50)
    (he : chainSite r i = chainSite s j) :
    chainStart seed u r i = chainStart seed u s j := by
  obtain ⟨rfl,hp,hx⟩ := site_eq _ _ _ _ he
  by_cases ht : i = 49
  · rw [if_pos ht] at hx
    simp only [chainStart,if_pos ht,terminalStart,pairSeed,seeds,hp,hx]
  · rw [if_neg ht] at hx
    simp only [chainStart,if_neg ht,edgeStart,hx]
    exact u.same_row r s hp seed _ (by omega) _
      (by rw [show 49 - (48-i) = i+1 by omega]; exact s.sibling_lt i)

/-- A larger depth is an earlier point on the same six-step chain. -/
theorem forward_chain {r s : Route} {i j : ℕ} (hi : i < 50)
    (he : chainSite r i = chainSite s j) (hd : r.depth i ≤ s.depth j) :
    u.out (walk call (chainSite r i) ((s.depth j).val - (r.depth i).val)
        (6 - (s.depth j).val) (chainValue seed u s j)) = chainValue seed u r i := by
  have hs := same_chain seed u hi he
  unfold chainValue
  rw [he,hs]
  have hw := u.walk_split (chainSite s j) (6 - (s.depth j).val)
    ((s.depth j).val - (r.depth i).val) 0 (chainStart seed u s j)
  rw [Nat.zero_add,show 6 - (s.depth j).val + ((s.depth j).val - (r.depth i).val) =
    6 - (r.depth i).val by omega] at hw
  exact hw
end Shared

theorem route_position (d : Digest) : d.route.pos = d.1 := by
  rw [Digest.route,Route.ofRank]

theorem missing_depth {d g : Digest} {sd : List Digest} {i j : ℕ}
    (hu : ¬ available (histAt sd d.1) d.route i (d.route.depth i))
    (hg : g ∈ sd) (he : chainSite d.route i = chainSite g.route j) :
    g.route.depth j < d.route.depth i := by
  obtain ⟨rfl,hp,hx⟩ := site_eq _ _ _ _ he
  rw [route_position,route_position] at hp
  have hh : g.route ∈ histAt sd d.1 := by
    rw [hp]
    exact ⟨g.2,hg,rfl⟩
  apply lt_of_not_ge
  intro hd
  apply hu
  unfold available
  split
  · rename_i hi
    rw [if_pos hi] at hx
    subst i
    exact ⟨g.route,hh,hx.symm,hd⟩
  · rename_i hi
    rw [if_neg hi] at hx
    exact Or.inr ⟨g.route,hh,hx.symm,hd⟩


/-- All successful entries, including repeated requests, expose precisely
the packed chain values for a digest in the detached history. -/
theorem signed_fields (l : Log) (hc : Consistent (tableSign h t a v seed P) l) :
    ∀ e ∈ l, ∀ sig, e.2 = some sig →
      ∃ g ∈ digests a v P l, ∃ x, decode sig = some x ∧
        ∀ j < 50, fieldValue x.2.1 j = chainValue seed (Contest.run h) g.route j := by
  intro e he sig hs
  rw [hc e he,tableSign,reconstitute] at hs
  cases hp : firstPair a v P e.1 with
  | none =>
    rw [hp,Option.bind_none] at hs
    cases hs
  | some pair =>
    obtain ⟨r,g⟩ := pair
    have hg : g ∈ digests a v P l := by
      exact List.mem_filterMap.mpr ⟨e,he,by rw [hp]; rfl⟩
    rw [hp,Option.bind_some,reply_tree,reply] at hs
    have ht := attempt_outcome h seed t (counterNonce r) g
    generalize evalWithAnswerFn h (attemptM ..) = y at hs ht
    cases y with
    | inl => cases hs
    | inr s =>
      cases Option.some.inj hs
      obtain ⟨-,ctr,fields,hx⟩ := ht
      rw [hx,decode_encode]
      exact ⟨g,hg,_,rfl,fun j hj => field_value seed (Contest.run h) g.route j hj⟩

/-- Each earlier disclosure on the same wire is strictly downstream
of the forged field. The direction and step count refer to the actual
walk in the signing program. -/
def Downstream (l : Log) (r : Route) (i : ℕ) (value : Node) : Prop :=
  ∀ e ∈ l, ∀ sig, e.2 = some sig →
    ∃ g ∈ digests a v P l, ∃ x, decode sig = some x ∧ ∀ j < 50,
      chainSite r i = chainSite g.route j →
      g.route.depth j < r.depth i ∧
      fieldValue x.2.1 j = evalWithAnswerFn h (walk ask (chainSite g.route j)
        ((r.depth i).val - (g.route.depth j).val) (6 - (r.depth i).val) value)

theorem strict_disclosure (p : Script) (he : MissingCut h t a f v seed P n p) :
    let z := shadow h t a f v seed P p [] 0
    ∃ w x c d, z.out = some w ∧ CheckedPath (base h f v) (rootPK h t) w x c d ∧
      v (lastPoint w) = some d ∧ ∃ i < 50,
        ¬ available (histAt (digests a v P z.log) d.1) d.route i (d.route.depth i) ∧
        fieldValue x.2.1 i = chainValue seed (Contest.run h) d.route i ∧
        Downstream h a v P z.log d.route i (fieldValue x.2.1 i) := by
  let z := shadow h t a f v seed P p [] 0
  obtain ⟨-,w,x,c,d,ho,hk,-,hv,hx,i,hi,hu⟩ := he
  have hfield : fieldValue x.2.1 i = chainValue seed (Contest.run h) d.route i := by
    rw [hx]
    exact field_value seed (Contest.run h) d.route i hi
  refine ⟨w,x,c,d,ho,hk,hv,i,hi,hu,hfield,?_⟩
  have hc : Consistent (tableSign h t a v seed P) z.log :=
    trace_consistent (base h f v) _ p [] 0 (by simp [Consistent])
  intro e he sig hs
  obtain ⟨g,hg,y,hy,hg'⟩ := signed_fields h t a v seed P z.log hc e he sig hs
  refine ⟨g,hg,y,hy,?_⟩
  intro j hj hsame
  have hlt := missing_depth hu hg hsame
  refine ⟨hlt,?_⟩
  rw [hg' j hj,hfield]
  exact (forward_chain seed (Contest.run h) hj hsame.symm hlt.le).symm

attribute [local irreducible] HT.layerM HT.rootM
/-- Successful layer computations ending at the two words which are
actually hashed by the verifier. -/
def Ascent (x : ParsedSig) (p : Pos) (top : ℕ) (last : Node × Node) :
    List ℕ → Node × Node → Prop
  | [], a => a = last
  | i :: is, a => ∃ b,
    evalWithAnswerFn h (HT.layerM ask p x.2.2 x.1.2.2.val top i a) = some b ∧
    Ascent x p top last is b

theorem ascend (pk : PublicKey) (x : ParsedSig) (p : Pos) (top : ℕ)
    (is : List ℕ) (a : Node × Node)
    (he : evalWithAnswerFn h (HT.levelsM ask pk p x.2.2 x.1.2.2.val top is a) = true) :
    ∃ last, Ascent h x p top last is a ∧ evalWithAnswerFn h (HT.rootM ask last) = pk := by
  induction is generalizing a with
  | nil =>
    rw [HT.levelsM,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at he
    exact ⟨a,rfl,eq_of_beq he⟩
  | cons i is ih =>
    rw [HT.levelsM,evalWithAnswerFn_bind] at he
    cases hl : evalWithAnswerFn h (HT.layerM ask p x.2.2 x.1.2.2.val top i a) with
    | none =>
      rw [hl,evalWithAnswerFn_pure] at he
      cases he
    | some b =>
      rw [hl] at he
      obtain ⟨last,hpath,hpk⟩ := ih b he
      exact ⟨last,⟨b,hl,hpath⟩,hpk⟩

def rootWire (b : Node × Node) := asQuery (HT.parent 3 0 0 8 0 b)

theorem rootWire_inj : Function.Injective rootWire := by
  intro a b he
  unfold rootWire HT.parent at he
  obtain ⟨-,-,-,-,-,-,-,hx,hy,-⟩ :=
    Address.injective (t := 7) (l := 3) (tr := 0) (i := 0) (c := 8) (s := 0) (n := 0)
      (t' := 7) (l' := 3) (tr' := 0) (i' := 0) (c' := 8) (s' := 0) (n' := 0)
      (by unfold Address.Fits; decide) (by unfold Address.Fits; decide) he
  exact Prod.ext hx hy

theorem rootWire_tag (b : Node × Node) : TreeTag (rootWire b) := by
  rw [TreeTag,rootWire,HT.parent,Budget.tag _ _ _ _ _ _ _ _ _ _ (by decide)]
  decide

theorem root_value (b : Node × Node) :
    evalWithAnswerFn h (HT.rootM ask b) = (h (rootWire b)).extractLsb' 0 128 := by
  rw [HT.rootM,evalWithAnswerFn_bind,evalWithAnswerFn_pure,ask,S2795.Scheme.evalWithAnswerFn_hQuery]
  rfl

theorem root_untouched (b : Node × Node) :
    base h f v (rootWire b) = h (rootWire b) := by
  apply base_none
  cases he : address (rootWire b) with
  | none => rfl
  | some p =>
    have ht := rootWire_tag b
    rw [← (address_iff ..).mp he] at ht
    exact False.elim (message_low _ ht)

/-- The planted pair is recovered exactly unless the checked path ends
at a distinct root query with the same 128-bit public-key value. This
comparison is against the original oracle before HMsg substitution. -/
theorem root_split {w : Forgery sizes} {x : ParsedSig} {c : Carry} {d : Digest}
    (hk : CheckedPath (base h f v) (rootPK h t) w x c d) :
    ∃ top last, HT.joinTop x.2.2 c = some top ∧
      Ascent (base h f v) x d.1 top last [0,1,2,3]
        (evalWithAnswerFn (base h f v) (ftsVerifyM ask d.route x.2.1.opening x.2.1.other)) ∧
      (last = nodes t.pair ∨
        (rootWire last ≠ rootWire (nodes t.pair) ∧
        (h (rootWire last)).extractLsb' 0 128 =
          (h (rootWire (nodes t.pair))).extractLsb' 0 128)) := by
  obtain ⟨-,-,top,hj,-,he⟩ := hk
  rw [HT.verifyPath,evalWithAnswerFn_bind] at he
  obtain ⟨last,hl,hpk⟩ := ascend (base h f v) (rootPK h t) x d.1 top [0,1,2,3] _ he
  refine ⟨top,last,hj,hl,?_⟩
  by_cases hq : rootWire last = rootWire (nodes t.pair)
  · exact Or.inl (rootWire_inj hq)
  · rw [root_value,root_untouched,rootPK,root_value] at hpk
    exact Or.inr ⟨hq,hpk⟩

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay

/-! Pricing a distinct root at the original adaptive query. -/
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open Contest.Retry (Own)
open S2769 (Tr Ctx searchM)
open S2769.Signer (At AskInjAt Fits search2_log okb_sound)
open S2795.Red (asked asked_bind asked_hQuery asked_pure)
open S2795.Budgets (OnlyQueries onlyQueries_bind onlyQueries_pure onlyQueries_mono
  tableDraw evalWithAnswerFn_congr_of_onlyQueries)
open S2795.Red.Gen (ev_swap)
open Bgs4.Ext2899.R97 (ev_const ev_const_mul)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 170000
set_option exponentiation.threshold 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] attemptM makeTopM searchM treeShape leavesM
  HT.verifyPath HT.verifyIdeal HT.layerM HT.rootM HT.levelsM ftsSignM ftsVerifyM
  encode decode base tableSign address

abbrev RootPair := Node × Node
variable (h : Hash) (seed : Seed) (t : Contest.Top) (b : RootPair)
  (adv : Adversary sizes) (n : ℕ)


theorem unused_update {α : Type} (p : OracleComp HashSpec α) (q : Query) (y : Answer)
    (hn : q ∉ asked h p) : evalWithAnswerFn (Function.update h q y) p = evalWithAnswerFn h p := by
  induction p using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind a k ih =>
    change q ∉ a :: asked h (k (h a)) at hn
    have hne : a ≠ q := fun e => hn (List.mem_cons.mpr (Or.inl e.symm))
    change evalWithAnswerFn (Function.update h q y) (k (Function.update h q y a)) = _
    rw [Function.update_of_ne hne]
    exact ih (h a) (fun hm => hn (List.mem_cons_of_mem _ hm))

/-- Both search phases visit only children of the root. The lazy and
batch phases may use different inputs and the search may fail. -/
theorem search_below (c : Ctx) (r : Tr) (k : ℕ) (hi : AskInjAt c r k 0)
    (hf : Fits r k) (a d : Node) : c.ask k 0 0 a d ∉ asked h (searchM c r k) := by
  cases r with
  | tip => rw [searchM,asked_pure]; exact List.not_mem_nil
  | join m l u v =>
    obtain ⟨la,lb,hperm, hu, hv, -⟩ := search2_log h c m l u v k
    intro he
    rcases List.mem_append.mp (hperm.mem_iff.mp he) with hq | hq
    · obtain ⟨j,i,w,x,y,hj,eq⟩ := hu.at h c _ hq
      have hj' : At (.join m l u v) k 0 j i w := Or.inr (Or.inl hj)
      have hh := (hi _ _ _ _ _ _ _ _ _ _ (Or.inl ⟨rfl,rfl,rfl⟩) hj' eq).1
      have hk := (At.anc hf.2.1 hj).1
      have := hf.1
      omega
    · obtain ⟨j,i,w,x,y,hj,eq⟩ := hv.at h c _ hq
      have hj' : At (.join m l u v) k 0 j i w := Or.inr (Or.inr hj)
      have hh := (hi _ _ _ _ _ _ _ _ _ _ (Or.inl ⟨rfl,rfl,rfl⟩) hj' eq).1
      have hk := (At.anc hf.2.2 hj).1
      have := hf.1
      omega

theorem top_fresh (xs : List Node) :
    rootWire b ∉ asked h (searchM (context ⟨0,by decide⟩ 3 xs) (treeShape 3) (ht 3)) :=
  by
    have he := search_below h (context ⟨0,by decide⟩ 3 xs) (treeShape 3) (ht 3)
      (Budget.context_inj _ _ (by decide) xs)
      (okb_sound (Budget.wellformed 3 (by decide)).1).1 b.1 b.2
    have ha : (context ⟨0,by decide⟩ 3 xs).ask (ht 3) 0 0 b.1 b.2 = rootWire b := by
      simp only [context,HT.tree,Nat.zero_div,rootWire]
      rfl
    rw [ha] at he
    exact he

theorem root_owner : Own origin 4 (rootWire b) :=
  Own.parent 3 0 8 0 b.1 b.2 (by decide)

theorem root_other {p : Pos} {d : ℕ} (hd : d < 4) {q : Query}
    (ho : Own p d q) : q ≠ rootWire b :=
  fun he => hd.ne (ho.unique (he.symm ▸ root_owner b)).1

theorem root_plain {q : Query} (hp : Budget.Plain q) : q ≠ rootWire b :=
  fun he => (root_owner b).not_plain (he ▸ hp)

variable (y : Answer)

theorem unchanged_plain {α : Type} {r : OracleComp HashSpec α} (hp : OnlyQueries Budget.Plain r) :
    evalWithAnswerFn (Function.update h (rootWire b) y) r = evalWithAnswerFn h r :=
  evalWithAnswerFn_congr_of_onlyQueries hp fun _ hq => Function.update_of_ne (root_plain b hq) _ _

theorem unchanged_top :
    evalWithAnswerFn (Function.update h (rootWire b) y) (makeTopM seed) =
      evalWithAnswerFn h (makeTopM seed) := by
  rw [makeTopM,evalWithAnswerFn_bind,evalWithAnswerFn_bind,unchanged_plain h b y
      (Budget.leaves_plain ..),evalWithAnswerFn_bind,evalWithAnswerFn_bind,
      unused_update h _ _ y (top_fresh h b _),evalWithAnswerFn_pure,evalWithAnswerFn_pure]

theorem away_from_root {α : Type} {r : OracleComp HashSpec α} {p : Pos} {d : ℕ}
    (hd : d < 4) (hp : OnlyQueries (fun q => Budget.Plain q ∨ Own p d q) r) :
    OnlyQueries (fun q => q ≠ rootWire b) r :=
  onlyQueries_mono (fun _ hq => hq.elim (root_plain b) (root_other b hd)) hp

theorem unchanged_pool :
    pool (Function.update h (rootWire b) y) seed t = pool h seed t := by
  ext p
  rw [mem_pool,mem_pool]
  refine forall_congr' fun l => ?_
  unfold failed
  rw [evalWithAnswerFn_congr_of_onlyQueries
    (away_from_root b l.isLt (probe_only seed t p l.isLt)) (h2 := h)
    (fun _ hq => Function.update_of_ne hq y h)]

theorem plain_away {α : Type} {r : OracleComp HashSpec α} (hp : OnlyQueries Budget.Plain r) :
    OnlyQueries (fun q => q ≠ rootWire b) r :=
  onlyQueries_mono (fun _ => root_plain b) hp

theorem attempt_away (n : Nonce) (d : Digest) :
    OnlyQueries (fun q => q ≠ rootWire b) (attemptM seed t n d) := by
  rw [attemptM]
  refine onlyQueries_bind (plain_away b (Budget.save_plain ..)) fun _ =>
    onlyQueries_bind (plain_away b (Retry.fts_plain ..)) fun _ =>
    onlyQueries_bind (onlyQueries_mono (fun _ => root_other b (by decide)) (Retry.counter_only ..)) ?_
  rintro (_|⟨ctr,ds⟩)
  · exact onlyQueries_pure _ _
  refine onlyQueries_bind (plain_away b (Budget.save_plain ..)) fun _ =>
    onlyQueries_bind (away_from_root b (by decide : 1 < 4) (Retry.cached_only _ _ (l := 0) (by decide) ..)) ?_
  rintro (_|⟨a,u⟩)
  · exact onlyQueries_pure _ _
  refine onlyQueries_bind (plain_away b (Budget.save_plain ..)) fun _ =>
    onlyQueries_bind (away_from_root b (by decide : 2 < 4) (Retry.cached_only _ _ (l := 1) (by decide) ..)) ?_
  rintro (_|⟨o2,v⟩)
  · exact onlyQueries_pure _ _
  refine onlyQueries_bind (plain_away b (sibling_plain ..)) fun _ =>
    onlyQueries_bind (away_from_root b (by decide : 3 < 4) (Retry.cached_only _ _ (l := 2) (by decide) ..)) ?_
  rintro (_|⟨c,z⟩)
  · exact onlyQueries_pure _ _
  exact onlyQueries_bind (plain_away b (Retry.opening_plain ..)) fun _ => onlyQueries_pure _ _


theorem unchanged_reply (r : Counter) (d : Digest) :
    reply (Function.update h (rootWire b) y) seed t r d = reply h seed t r d := by
  unfold reply
  rw [evalWithAnswerFn_congr_of_onlyQueries (attempt_away seed t b (counterNonce r) d)
    (h2 := h) (fun _ hq => Function.update_of_ne hq y h)]

variable (a : Message → Answer) (f : Fibers) (v : Values)
  (P : Bgs4.Ext2899.R97.Prm Counter Digest)

theorem unchanged_sign :
    tableSign (Function.update h (rootWire b) y) t a v seed P =
      tableSign h t a v seed P := by
  funext m
  simp only [tableSign,reconstitute,reply_tree,unchanged_reply]


theorem root_not_message : address (rootWire b) = none := by
  cases he : address (rootWire b) with
  | none => rfl
  | some p => exact False.elim (message_low p
      (by rw [(address_iff ..).mp he]; exact rootWire_tag b))

theorem base_away {q : Query} (hq : q ≠ rootWire b) :
    base (Function.update h (rootWire b) y) f v q = base h f v q := by
  cases hp : address q with
  | none => rw [base_none _ _ _ hp,base_none _ _ _ hp,Function.update_of_ne hq]
  | some p => rw [← (address_iff ..).mp hp,base_at,base_at]

/-- First-visit invariance holds for arbitrary scripts, even ones branching
on the entire answer. It is not an independence claim for later visits. -/
theorem same_visit (b0 b1 : Hash) (q0 : Query) (ha : address q0 = none)
    (hw : ∀ q, q ≠ q0 → b0 q = b1 q) (s : Signer) (p : Script) (rem sr : ℕ) :
    q0 ∈ others b0 s p rem sr ↔ q0 ∈ others b1 s p rem sr := by
  induction p generalizing rem sr with
  | finish z => rw [other_fin,other_fin]
  | sign m k ih =>
    cases rem with
    | zero => rfl
    | succ rem =>
      cases sr with
      | zero => rfl
      | succ sr => rw [other_sign,other_sign]; exact ih _ _ _
  | hash q k ih =>
    cases rem with
    | zero => rfl
    | succ rem =>
      rw [other_hash,other_hash]
      by_cases he : q = q0
      · subst q
        rw [ha,Option.elim_none,Option.elim_none]
        exact iff_of_true List.mem_cons_self List.mem_cons_self
      rw [hw q he]
      cases address q with
      | some p => exact ih _ _ _
      | none =>
        rw [Option.elim_none,Option.elim_none,List.mem_cons,List.mem_cons]
        exact or_congr_right (ih _ _ _)

def visits (p : Script) : Prop :=
  rootWire b ∈ externalQueries h t a f v seed P p n LIFETIME

theorem unchanged_visits (p : Script) :
    visits (Function.update h (rootWire b) y) seed t b n a f v P p ↔
      visits h seed t b n a f v P p := by
  unfold visits externalQueries
  rw [unchanged_sign]
  exact same_visit _ _ _ (root_not_message b) (fun _ he => base_away h b y f v he) _ _ _ _

noncomputable def rootProbe (r : RootPair) : RateFn := fun h t seed P n f p a v =>
  unitCost (r ≠ nodes t.pair ∧ visits h seed t r n a f v P p)

noncomputable def rootStrike (r : RootPair) : RateFn := fun h t seed P n f p a v =>
  unitCost (S2795.pkRootOf (h (rootWire r)) = rootPK h t) * rootProbe r h t seed P n f p a v

theorem pk_away (hne : b ≠ nodes t.pair) :
    rootPK (Function.update h (rootWire b) y) t = rootPK h t := by
  rw [rootPK,root_value,Function.update_of_ne (rootWire_inj.ne hne.symm),rootPK,root_value]


theorem root_exchange (hp : (pool h seed t).Nonempty) :
    let d := det hp (topTarget t) (pure false)
    average (Function.update h (rootWire b) y) t adv seed
      (rootStrike b (Function.update h (rootWire b) y) t seed d n) =
    unitCost (S2795.pkRootOf y = rootPK h t) *
      average h t adv seed (rootProbe b h t seed d n) := by
  classical
  dsimp only
  by_cases he : b = nodes t.pair
  · simp only [average,rootStrike,rootProbe,he,ne_eq,not_true_eq_false,false_and,
      unitCost,if_false,mul_zero,ev_const]
  · unfold average
    simp only [rootStrike,rootProbe,unchanged_pool,pk_away h t b y he,
      Function.update_self,unchanged_visits,ev_const_mul]

theorem ev_indicator_mul {I : Type} (p : ProbComp I) (E : I → Prop) (w : ENNReal) :
    (expectedValue p fun i => unitCost (E i) * w) = Pr[E | p] * w := by
  classical
  rw [mul_comm _ w]
  simp only [mul_comm _ w,ev_const_mul,unitCost,expectedValue_ite_one]

theorem one_root (pk : PublicKey) :
    Pr[fun z => S2795.pkRootOf z = pk | ($ᵗ Answer : ProbComp Answer)] ≤ rate := by
  refine (S2795.Red.probEvent_uniform_pkRootOf_le pk).trans ?_
  rw [Bgs4.Security.WaveD.Kernel.fr,rate,queryCharge,ENNReal.le_ofReal_iff_toReal_le]
  · norm_num
  · finiteness
  · positivity


theorem reroll_live (u : Option Contest.Top)
    (ht : evalWithAnswerFn h (makeTopM seed) = u) :
    live (Function.update h (rootWire b) y) adv seed n (rootStrike b) =
      unitCost (S2795.pkRootOf y = u.elim 0 (rootPK h)) * live h adv seed n (rootProbe b) := by
  classical
  have hs := (unchanged_top h seed b y).trans ht
  cases u with
  | none =>
    rw [live,hs,Option.elim_none,live,ht,Option.elim_none,Option.elim_none,mul_zero]
  | some u =>
    by_cases hp : (pool h seed u).Nonempty
    · rw [live,hs,Option.elim_some,unchanged_pool,dif_pos hp,live_eq h u adv seed n ht hp,
        Option.elim_some]
      exact root_exchange h seed u b adv n y hp
    · rw [live,hs,Option.elim_some,unchanged_pool,dif_neg hp,live,ht,Option.elim_some,Option.elim_some,dif_neg hp,mul_zero]

theorem reroll_bound :
    (expectedValue ($ᵗ Answer : ProbComp Answer) fun z =>
      live (Function.update h (rootWire b) z) adv seed n (rootStrike b)) ≤
      rate * live h adv seed n (rootProbe b) := by
  simp only [reroll_live h seed b adv n _ _ rfl]
  rw [ev_indicator_mul]
  exact mul_le_mul_left (one_root _) _


variable (D : Finset Query)

theorem ev_same {I : Type} {m m' : ProbComp I} (he : 𝒮[m] = 𝒮[m']) (g : I → ENNReal) :
    expectedValue m g = expectedValue m' g := by
  rw [expectedValue_def,expectedValue_def]
  apply tsum_congr
  intro i
  rw [← probOutput_evalSPMF m,he,probOutput_evalSPMF]

noncomputable def drawHash : ProbComp Hash :=
  tableDraw D >>= fun g => pure (S2795.Budgets.extend D ∅ g)

theorem refresh (q : Query) (hq : q ∈ D) (g : Hash → ENNReal) :
    expectedValue (drawHash D) g =
      expectedValue (drawHash D) fun h => expectedValue ($ᵗ Answer : ProbComp Answer)
        fun z => g (Function.update h q z) := by
  classical
  have he := S2795.Security.Proj.absorbs_tableDraw D q hq Hash (fun x => pure x)
  change 𝒮[($ᵗ Answer : ProbComp Answer) >>= fun z =>
      drawHash D >>= fun h => pure (Function.update h q z)] =
        𝒮[drawHash D >>= pure] at he
  rw [bind_pure] at he
  rw [← ev_same he g]
  simp only [expectedValue_bind,expectedValue_pure]
  rw [ev_swap]

theorem onKeys_hash (g : Hash → Seed → ENNReal) :
    onKeys D g = expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
      fun k => expectedValue (drawHash D) fun h => g h (S2795.skSeedOf k) := by
  simp only [onKeys,draw,drawHash,expectedValue_bind,expectedValue_map,expectedValue_pure]

/-- The full environment is sampled before the player's choices, but
each distinct off-target visit costs at most a single query. -/
theorem price_root (hd : Full D) :
    total adv n D (rootStrike b) ≤ rate * total adv n D (rootProbe b) := by
  rw [total,onKeys_hash,total,onKeys_hash,← ev_const_mul]
  apply expectedValue_mono_of_support
  intro k _
  rw [refresh D (rootWire b) (hd _) _,← ev_const_mul]
  exact expectedValue_mono_of_support fun h _ => reroll_bound h (S2795.skSeedOf k) b adv n


theorem ascent_query (pk : PublicKey) (x : ParsedSig) (p : Pos) (top : ℕ)
    (is : List ℕ) (r : RootPair) (ha : Ascent h x p top b is r) :
    rootWire b ∈ asked h (HT.levelsM ask pk p x.2.2 x.1.2.2.val top is r) := by
  induction is generalizing r with
  | nil =>
    rw [Ascent] at ha
    subst r
    rw [HT.levelsM,asked_bind]
    apply List.mem_append_left
    rw [HT.rootM,asked_bind]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  | cons i is ih =>
    obtain ⟨z,hz,ht⟩ := ha
    rw [HT.levelsM,asked_bind,hz]
    exact List.mem_append_right _ (ih z ht)

theorem chosen_digest {M : Type → Type} [Monad M] {raw : Option (Carry × Digest)}
    {join : Carry → Option ℕ} {valid : Pos → Bool} (k : Digest → ℕ → M Bool)
    {c : Carry} {d : Digest} {top : ℕ} (hd : raw = some (c,d))
    (hj : join c = some top) (hv : valid d.1 = true) :
    HT.withDigest raw join valid k = k d top := by
  rw [hd,HT.withDigest,hj]
  simp only [if_pos hv]

theorem digest_path (pk : PublicKey) (x : ParsedSig) (a : Answer)
    {c : Carry} {d : Digest} {top : ℕ} (hd : decodeHMsg a = some (c,d))
    (hj : HT.joinTop x.2.2 c = some top) (hv : HT.padOK d.1 x.2.2 = true) :
    HT.verifyDigest ask pk x a = HT.verifyPath ask pk x d.1 d.route top :=
  chosen_digest (valid := fun p => HT.padOK p x.2.2)
    (fun d => HT.verifyPath ask pk x d.1 d.route) hd hj hv

theorem checked_path_query (pk : PublicKey) {x : ParsedSig} {c : Carry} {d : Digest}
    {w : Forgery sizes} (hk : CheckedPath h pk w x c d) {top : ℕ}
    (hj : HT.joinTop x.2.2 c = some top)
    {q : Query} (ha : q ∈ asked h (HT.verifyPath ask pk x d.1 d.route top)) :
    q ∈ asked h (verifyF pk w) := by
  obtain ⟨hx,hd,_,_,hv,-⟩ := hk
  rw [verifyF,idealProgram,map_eq_bind_pure_comp,asked_bind]
  apply List.mem_append_left
  unfold verifyIdeal HT.verifyIdeal
  rw [hx,asked_bind]
  apply List.mem_append_right
  rw [point_of w x hx,point_addr] at hd
  rw [ask,S2795.Scheme.evalWithAnswerFn_hQuery,digest_path pk x _ hd hj hv]
  exact ha

theorem checked_query (pk : PublicKey) {x : ParsedSig} {c : Carry} {d : Digest}
    {w : Forgery sizes} (hk : CheckedPath h pk w x c d) {top : ℕ}
    (hj : HT.joinTop x.2.2 c = some top)
    (ha : Ascent h x d.1 top b [0,1,2,3]
      (evalWithAnswerFn h (ftsVerifyM ask d.route x.2.1.opening x.2.1.other))) :
    rootWire b ∈ asked h (verifyF pk w) := by
  apply checked_path_query h pk hk hj
  rw [HT.verifyPath,asked_bind]
  exact List.mem_append_right _ (ascent_query h b pk x d.1 top _ _ ha)

theorem finishing_visit (q0 : Query) (hn : address q0 = none) (s : Signer) (w : Forgery sizes)
    (r : OracleComp HashSpec (Option Unit)) (l : Log) (u rem sr : ℕ)
    (hb : (trace h s (finishCheck w r) l u).used < u + rem)
    (ha : q0 ∈ asked h r) :
    q0 ∈ others h s (finishCheck w r) rem sr := by
  induction r using OracleComp.inductionOn generalizing rem u with
  | pure x => rw [asked_pure] at ha; cases ha
  | query_bind q k ih =>
    change q0 ∈ q :: asked h (k (h q)) at ha
    change (trace h s (finishCheck w (k (h q))) l (u+1)).used < u + rem at hb
    change q0 ∈ others h s (.hash q (fun i => finishCheck w (k i))) rem sr
    cases rem with
    | zero =>
      have hx := (trace_mono h s (finishCheck w (k (h q))) l (u+1)).1
      omega
    | succ rem =>
      rw [other_hash]
      rcases List.mem_cons.mp ha with he | ha
      · subst q
        rw [hn,Option.elim_none]
        exact List.mem_cons_self
      · have hm := ih (h q) (u+1) rem (by omega) ha
        cases address q
        · exact List.mem_cons_of_mem _ hm
        · exact hm


theorem appended_visit (q0 : Query) (hn : address q0 = none) (s : Signer) (pk : PublicKey) (w : Forgery sizes)
    (p : Script) (l : Log) (u rem sr : ℕ)
    (hb : (trace h s (appendCheck pk p) l u).used < u + rem)
    (hl : (trace h s (appendCheck pk p) l u).log.length ≤ l.length + sr)
    (ho : (trace h s (appendCheck pk p) l u).out = some w)
    (ha : q0 ∈ asked h (verifyF pk w)) :
    q0 ∈ others h s (appendCheck pk p) rem sr := by
  induction p generalizing l u rem sr with
  | finish z =>
    cases z with
    | none => rw [appendCheck,endCheck,trace] at ho; cases ho
    | some w' =>
      rw [appendCheck,endCheck,trace_check] at ho
      dsimp only at ho
      split at ho
      · cases Option.some.inj ho
        rw [appendCheck,endCheck] at hb ⊢
        exact finishing_visit h q0 hn s _ _ _ _ _ _ hb ha
      · cases ho
  | hash q k ih =>
    rw [appendCheck,trace] at hb hl ho
    cases rem with
    | zero =>
      have hx := (trace_mono h s (appendCheck pk (k (h q))) l (u+1)).1
      omega
    | succ rem =>
      rw [appendCheck,other_hash]
      have hm := ih (h q) l (u+1) rem sr (by omega) hl ho
      cases address q
      · exact List.mem_cons_of_mem _ hm
      · exact hm
  | sign m k ih =>
    rw [appendCheck,trace] at hb hl ho
    have hx := trace_mono h s (appendCheck pk (k (s m))) (l ++ [⟨m,s m⟩]) (u+1)
    rw [List.length_append,List.length_singleton] at hx
    cases rem with
    | zero => omega
    | succ rem =>
      cases sr with
      | zero => omega
      | succ sr =>
        rw [appendCheck,other_sign]
        exact ih (s m) _ (u+1) rem sr (by omega)
          (by rw [List.length_append,List.length_singleton]; omega) ho

theorem visit_of_asked {p : Script} (hp : p ∈ support (strategies adv (rootPK h t)))
    {w : Forgery sizes} (hw : Succeeds n (shadow h t a f v seed P p [] 0))
    (ho : (shadow h t a f v seed P p [] 0).out = some w)
    {q : Query} (hn : address q = none)
    (ha : q ∈ asked (base h f v) (verifyF (rootPK h t) w)) :
    q ∈ externalQueries h t a f v seed P p n LIFETIME := by
  rw [strategies,support_map,Set.mem_image] at hp
  obtain ⟨k,-,rfl⟩ := hp
  have hl := success_life n _ hw
  unfold shadow at hw hl ho
  refine appended_visit (base h f v) q hn (tableSign h t a v seed P) (rootPK h t) w k [] 0 n LIFETIME
    ?_ ?_ ho ha
  · rw [Nat.zero_add]; exact hw.2
  · simpa using hl


theorem visit_of_checked {p : Script} (hp : p ∈ support (strategies adv (rootPK h t)))
    {w : Forgery sizes} (hw : Succeeds n (shadow h t a f v seed P p [] 0))
    (ho : (shadow h t a f v seed P p [] 0).out = some w)
    {x : ParsedSig} {c : Carry} {d : Digest}
    (hk : CheckedPath (base h f v) (rootPK h t) w x c d)
    {top : ℕ} (hj : HT.joinTop x.2.2 c = some top)
    (ha : Ascent (base h f v) x d.1 top b [0,1,2,3]
      (evalWithAnswerFn (base h f v) (ftsVerifyM ask d.route x.2.1.opening x.2.1.other))) :
    visits h seed t b n a f v P p := by
  exact visit_of_asked h seed t adv n a f v P hp hw ho (root_not_message b)
    (checked_query _ _ _ hk hj ha)

/-- Pointwise estimates at actual samples suffice, including for a
rate that charges a query only when its owner was visited. -/
theorem total_mono {g j : RateFn} (hle : ∀ h t seed P f p a v,
    f ∈ support (fiberDraw (pool h seed t) (topTarget t)) →
    p ∈ support (strategies adv (rootPK h t)) →
    v ∈ support (valueDraw (pool h seed t) (topTarget t)) →
    g h t seed P n f p a v ≤ j h t seed P n f p a v) :
    total adv n D g ≤ total adv n D j := by
  classical
  apply onKeys_mono
  intro h i
  cases ht : evalWithAnswerFn h (makeTopM i) with
  | none =>
    rw [live,ht,Option.elim_none]
    exact zero_le
  | some u =>
    by_cases hp : (pool h i u).Nonempty
    · rw [live_eq h u adv i n ht hp,live_eq h u adv i n ht hp]
      unfold average
      apply expectedValue_mono_of_support
      intro f hf
      apply expectedValue_mono_of_support
      intro p hp'
      apply expectedValue_mono_of_support
      intro a _
      apply expectedValue_mono_of_support
      intro v hv
      exact hle _ _ _ _ _ _ _ _ hf hp' hv
    · rw [live,ht,Option.elim_some,dif_neg hp]
      exact zero_le

theorem live_cases :
    (∀ g, live h adv seed n g = 0) ∨ ∃ t P, ∀ g, live h adv seed n g =
      average h t adv seed (g h t seed P n) := by
  classical
  cases ht : evalWithAnswerFn h (makeTopM seed) with
  | none =>
    left
    intro g
    rw [live,ht,Option.elim_none]
  | some u =>
    by_cases hp : (pool h seed u).Nonempty
    · exact Or.inr ⟨u,_,live_eq h u adv seed n ht hp⟩
    left
    intro g
    rw [live,ht,Option.elim_some,dif_neg hp]

noncomputable def combine (g j : RateFn) : RateFn :=
  fun h t i P n f p a v => g h t i P n f p a v + j h t i P n f p a v

theorem total_add (g j : RateFn) :
    total adv n D (combine g j) = total adv n D g + total adv n D j := by
  classical
  unfold total
  rw [← onKeys_add]
  apply congrArg (onKeys D)
  funext h i
  rcases live_cases h i adv n with hz | ⟨u,P,hw⟩
  · rw [hz,hz,hz,add_zero]
  · rw [hw,hw,hw]
    exact average_add ..

noncomputable def scaleFee (w : ENNReal) (g : RateFn) : RateFn :=
  fun h t i P n f p a v => w * g h t i P n f p a v

theorem total_mul (w : ENNReal) (g : RateFn) :
    total adv n D (scaleFee w g) = w * total adv n D g := by
  classical
  unfold total onKeys
  rw [← ev_const_mul]
  apply expectedValue_congr_of_support
  intro e _
  dsimp only
  rcases live_cases e.2 (S2795.skSeedOf e.1) adv n with hz | ⟨u,P,hw⟩
  · rw [hz,hz,mul_zero]
  · rw [hw,hw]
    simp only [average,scaleFee,ev_const_mul]

noncomputable def aggregate {I : Type} (s : Finset I) (g : I → RateFn) : RateFn :=
  fun h t i P n f p a v => ∑ j ∈ s, g j h t i P n f p a v

theorem total_sum {I : Type} (s : Finset I) (g : I → RateFn) :
    total adv n D (aggregate s g) = ∑ j ∈ s, total adv n D (g j) := by
  classical
  unfold total onKeys
  rw [← S2795.Cen.ev_sum]
  apply expectedValue_congr_of_support
  intro e _
  dsimp only
  rcases live_cases e.2 (S2795.skSeedOf e.1) adv n with hz | ⟨u,P,hw⟩
  · simp only [hz,Finset.sum_const_zero]
  · simp only [hw,average,aggregate,S2795.Cen.ev_sum]


open Classical in
noncomputable def rootPairs (xs : List Query) : Finset RootPair :=
  Finset.univ.filter fun r => r ≠ nodes t.pair ∧ rootWire r ∈ xs

theorem separate_card {I J : Type} [DecidableEq I] (xs : List I) (s : Finset I) (r : Finset J) (g : J → I)
    (hi : Function.Injective g) (hs : ∀ i ∈ s, i ∈ xs)
    (hr : ∀ j ∈ r, g j ∈ xs) (hd : ∀ j, g j ∉ s) :
    s.card + r.card ≤ xs.length := by
  classical
  have hu : Disjoint s (r.image g) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact hd j hx
  have hc : s ∪ r.image g ⊆ xs.toFinset := by
    intro i hm
    apply List.mem_toFinset.mpr
    rcases Finset.mem_union.mp hm with hm | hm
    · exact hs i hm
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    exact hr j hj
  have hle := (Finset.card_le_card hc).trans xs.toFinset_card_le
  rwa [Finset.card_union_of_disjoint hu,Finset.card_image_of_injective _ hi] at hle

theorem salt_separate (x : Seed) (m : Message) :
    asQuery (saltBlock x m) ≠ rootWire b := by
  intro he
  have eq := congrArg (fun q : Query => q.2.toNat % 256) he
  have ht := rootWire_tag b
  unfold TreeTag at ht
  have hx := (Budget.salt_tag x m).symm.trans eq
  exact (by decide : ¬5 ≤ 2) (ht.trans_eq hx.symm)

theorem paid_mem {I : Type} (s : Finset I) (q : I → Query) (z : I) (xs : List Query)
    [DecidablePred (fun r => r ≠ z ∧ q r ∈ xs)] :
    ∀ r ∈ s.filter (fun r => r ≠ z ∧ q r ∈ xs), q r ∈ xs :=
  fun _ hr => (Finset.mem_filter.mp hr).2.2

theorem roots_fit (xs : List Query) :
    (probes xs).card + (rootPairs t xs).card ≤ xs.length := by
  classical
  refine separate_card xs (probes xs) (rootPairs t xs) rootWire rootWire_inj ?_ ?_ ?_
  · intro i hi
    unfold probes at hi
    exact List.mem_toFinset.mp (Finset.mem_filter.mp hi).1
  · unfold rootPairs
    exact paid_mem _ rootWire (nodes t.pair) xs
  · intro r hr
    unfold probes at hr
    obtain ⟨_,k,m,he⟩ := Finset.mem_filter.mp hr
    exact salt_separate r k m he

noncomputable def rootRemainder : RateFn := fun h t seed P n f p a v =>
  let xs := externalQueries h t a f v seed P p n LIFETIME
  rate * (xs.length - (probes xs).card - (rootPairs t xs).card : ℕ)

theorem count_cost {I : Type} (s : Finset I) (E : I → Prop) [DecidablePred E] :
    (∑ j ∈ s, unitCost (E j)) = ↑(s.filter E).card := by
  calc
    _ = ∑ j ∈ s, if E j then (1 : ENNReal) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : E j <;> simp [unitCost,hj]
    _ = _ := by rw [← Finset.sum_filter E (fun _ => (1 : ENNReal)),Finset.sum_const,nsmul_eq_mul,mul_one]

theorem probes_sum (p : Script) :
    aggregate Finset.univ rootProbe h t seed P n f p a v =
    ↑(rootPairs t (externalQueries h t a f v seed P p n LIFETIME)).card := by
  classical
  unfold aggregate rootProbe visits rootPairs
  exact count_cost _ _

theorem debit (p : Script) :
    rate * aggregate Finset.univ rootProbe h t seed P n f p a v +
      rootRemainder h t seed P n f p a v ≤ unspent h t seed P n f p a v := by
  rw [probes_sum,unspent,credit,rootRemainder]
  rw [← mul_add,← Nat.cast_add,Nat.add_sub_of_le]
  have := roots_fit t (externalQueries h t a f v seed P p n LIFETIME)
  omega


/-- Binding still needs to be shown within the authenticated pair. -/
def Matched (p : Script) :=
  let z := shadow h t a f v seed P p [] 0
  Succeeds n z ∧ ∃ w x c d, z.out = some w ∧
    CheckedPath (base h f v) (rootPK h t) w x c d ∧ ¬ Authentic h t seed w c d ∧
    ∃ top, HT.joinTop x.2.2 c = some top ∧
      Ascent (base h f v) x d.1 top (nodes t.pair) [0,1,2,3]
        (evalWithAnswerFn (base h f v) (ftsVerifyM ask d.route x.2.1.opening x.2.1.other))

noncomputable def matchedCost : RateFn := fun h t seed P n f p a v =>
  unitCost (Matched h seed t n a f v P p)

theorem pay_single {I : Type} [Fintype I] (g : I → ENNReal) (i : I) (h : 1 ≤ g i) :
    1 ≤ ∑ j, g j :=
  h.trans (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))

theorem match_or_strike (p : Script) (hp : p ∈ support (strategies adv (rootPK h t))) :
    bindingCost h t seed P n f p a v ≤
      matchedCost h t seed P n f p a v + aggregate Finset.univ rootStrike h t seed P n f p a v := by
  classical
  unfold bindingCost unitCost
  split
  · rename_i he
    obtain ⟨hw,w,x,c,d,ho,hk,hbad⟩ := he
    obtain ⟨top,last,hj,ha,hpair|⟨hne,heq⟩⟩ := root_split h t f v hk
    · subst last
      have hm : Matched h seed t n a f v P p := ⟨hw,w,x,c,d,ho,hk,hbad,top,hj,ha⟩
      rw [matchedCost,unitCost,if_pos hm]
      exact le_self_add
    · have hv := visit_of_checked h seed t last adv n a f v P hp hw ho hk hj ha
      have hn : last ≠ nodes t.pair := fun e => hne (congrArg _ e)
      have hh : S2795.pkRootOf (h (rootWire last)) = rootPK h t := by
        rw [rootPK,root_value]
        exact heq
      refine le_trans ?_ le_add_self
      unfold aggregate
      refine pay_single (fun r => rootStrike r h t seed P n f p a v) last ?_
      rw [rootStrike,rootProbe,unitCost,if_pos hh,unitCost,if_pos (And.intro hn hv),one_mul]
  · exact zero_le


theorem roots_paid (hd : Full D) :
    total adv n D (aggregate Finset.univ rootStrike) + total adv n D rootRemainder ≤
      total adv n D unspent := by
  have hp : total adv n D (aggregate Finset.univ rootStrike) ≤
      total adv n D (scaleFee rate (aggregate Finset.univ rootProbe)) := by
    rw [total_sum,total_mul,total_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => price_root b adv n D hd
  refine (add_le_add_left hp _).trans ?_
  rw [← total_add]
  exact total_mono adv n D fun h t i P f p a v _ _ _ => debit h i t n a f v P p

/-- All controls here use the same script and live key, including the
cost of the verifier's final root check. -/
theorem binding_after_root (hd : Full D) :
    total adv n D bindingCost + total adv n D rootRemainder ≤
      total adv n D matchedCost + total adv n D unspent := by
  have he : total adv n D bindingCost ≤
      total adv n D matchedCost + total adv n D (aggregate Finset.univ rootStrike) := by
    rw [← total_add]
    exact total_mono adv n D fun h t i P f p a v _ hp _ => match_or_strike h i t adv n a f v P p hp
  refine (add_le_add_left he _).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (roots_paid adv n D hd)

def BelowRoot : Prop :=
  ∀ (a : Adversary sizes) (q : ℕ), 381547 ≤ q → q ≤ 2^127 →
    ∃ D, Covers a D ∧ Full D ∧
      total a q D matchedCost + total a q D missingCost + ENNReal.ofReal (1 / (2 : ℝ)^160) ≤
        total a q D rootRemainder + ENNReal.ofReal ((q : ℝ) / (20000 * 2^127))

theorem openings_of_lower (hs : BelowRoot) : OpeningBound := by
  intro a q hlo hhi
  obtain ⟨D,hd,hf,he⟩ := hs a q hlo hhi
  refine ⟨D,hd,hf,?_⟩
  have hr : total a q D rootRemainder ≠ ∞ := by
    exact ne_of_lt (lt_of_le_of_lt (le_add_self.trans (roots_paid a q D hf))
      (lt_top_iff_ne_top.mpr (unspent_finite a q D)))
  refine ENNReal.le_of_add_le_add_left hr ?_
  rw [← add_assoc,← add_assoc,add_comm (total a q D rootRemainder) (total a q D bindingCost)]
  refine (add_le_add (add_le_add (binding_after_root a q D hf) le_rfl) le_rfl).trans ?_
  rw [add_comm (total a q D matchedCost),add_assoc,add_assoc,add_left_comm (total a q D rootRemainder)]
  rw [add_assoc] at he
  exact add_le_add le_rfl he

theorem secure_of_lower (hs : BelowRoot) (hr : MeanTable)
    (hh : PathRest 1 waterCut) (hp : PairRest 1 waterCut) :
    S2795.Transfer.IdealSecure idealProgram :=
  secure_of_openings (openings_of_lower hs) hr hh hp

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
