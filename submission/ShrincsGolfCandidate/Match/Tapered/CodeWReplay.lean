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
