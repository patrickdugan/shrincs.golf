import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.RedBillDet7
import ShrincsGolfCandidate.Match.RedPkJRun
import ShrincsGolfCandidate.S2795.RedDetRun
import ShrincsGolfCandidate.S2795.RedDetMain

section
/-!
# Real game against detached game, for fixed secrets and hash (`PkJStep.lean`)

`S2795/RedDetRun.lean` and `RedDetStep.lean` at 2,769.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.SaltCore
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkG
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wireHMsg_inj)
open ShrincsGolfCandidate.S2795.Red (sim_hash sim_coin asked)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open scoped ENNReal

section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab) (base : Hash)

/-- Answer and state after one call. -/
noncomputable def callV (st : DetSt) (q : Query) : BitVec 256 × DetSt :=
  match openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
  | some a => (a, st)
  | none => (base q, st.record (wordsOf w.sr raw) q (base q))

theorem sim_call (st : DetSt) (q : Query) : simulateQ (fixed base) (detCall w raw st q) = pure (callV w raw base st q) := by
  unfold detCall callV
  rcases openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with _ | a
  · exact (sim_hash base q _).trans (simulateQ_pure _ _)
  · exact simulateQ_pure _ _

theorem sim_find (t3 : Nat → Nat) (W : CWords) (r0 : MRVal) (m : Message) : ∀ fuel i, ∃ o, simulateQ (fixed base) (findM t3 W r0 m fuel i) = pure o
  | 0, _ => ⟨none, simulateQ_pure _ _⟩
  | fuel + 1, i => by
    unfold findM
    rw [sim_hash]
    rcases decodeHMsgTarget t3 (base (wireHMsg (widen (rAtM r0 i)) m)) with _ | g
    · exact sim_find t3 W r0 m fuel (i + 1)
    · dsimp only
      split_ifs
      · exact ⟨_, simulateQ_pure _ _⟩
      · exact sim_find t3 W r0 m fuel (i + 1)

/-- The search returns the first good trial. -/
theorem sim_find_first {t3 : Nat → Nat} {W : CWords} {r0 : MRVal} {m : Message} {g : GoodDigest} {j : Nat}
    (hg : decodeHMsgTarget t3 (base (wireHMsg (widen (rAtM r0 j)) m)) = some g) (ha : AliveAt W g.pos) : ∀ fuel i, i ≤ j → j < i + fuel →
    (∀ k, i ≤ k → k < j → ∀ g, decodeHMsgTarget t3 (base (wireHMsg (widen (rAtM r0 k)) m)) = some g → ¬ AliveAt W g.pos) →
    simulateQ (fixed base) (findM t3 W r0 m fuel i) = pure (some (rAtM r0 j, g))
  | 0, i, h1, h2, _ => by omega
  | fuel + 1, i, h1, h2, h3 => by
    unfold findM
    rw [sim_hash]
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rw [hg]; dsimp only; rw [if_pos ha]; exact simulateQ_pure _ _
    · have ih := sim_find_first hg ha fuel (i + 1) h1 (by omega) fun k a b => h3 k (by omega) b
      rcases hd : decodeHMsgTarget t3 (base (wireHMsg (widen (rAtM r0 i)) m)) with _ | g'
      · exact ih
      · dsimp only; rw [if_neg (h3 i le_rfl h1 g' hd)]; exact ih

theorem sim_sign (st : DetSt) (m : Message) : ∃ o, simulateQ (fixed base) (detSign w pm raw st m) = pure (signDone w raw st m o) := by
  obtain ⟨o, e⟩ := sim_find base (l3CarryOf w.sr) (wordsOf w.sr raw) (rOfAnsM (pm m)) m M_FTS 0
  refine ⟨o, ?_⟩
  unfold detSign
  rw [simulateQ_bind, e, pure_bind, simulateQ_pure]

/-! ### A bad check stays -/

theorem record_checks (W : CWords) (st : DetSt) (q : Query) (y : BitVec 256) : ∀ ch ∈ st.checks, ch ∈ (st.record W q y).checks := by
  intro ch hc
  unfold DetSt.record
  rcases hMsgFrameM q with _ | ⟨r, m⟩
  · dsimp only; split_ifs
    exacts [hc, List.mem_cons_of_mem _ hc]
  · exact hc

theorem callV_checks (st : DetSt) (q : Query) : ∀ ch ∈ st.checks, ch ∈ (callV w raw base st q).2.checks := by
  intro ch hc
  unfold callV
  rcases openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with _ | a
  exacts [record_checks _ st q _ ch hc, hc]

theorem signDone_checks (st : DetSt) (m : Message) (o : Option (MRVal × GoodDigest)) : (signDone w raw st m o).2.checks = st.checks := by
  rcases o with _ | ⟨r, g⟩
  exacts [rfl, addSig_checks st _]

theorem det_stays {α : Type} (p : OracleComp (World + SigningSpec Sizes69) α) : ∀ rem srem st, ∀ x ∈ support (simulateQ (fixed base) (detRun w pm raw p rem srem st)),
    ∀ ch ∈ st.checks, ch ∈ x.2.checks := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem srem st x hx ch hc
    rw [detRun_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
    rw [hx]; exact hc
  | query_bind q k ih =>
    intro rem srem st x hx ch hc
    rcases q with (c | q) | m
    · rw [detRun_coin, sim_coin, mem_support_bind_iff] at hx
      obtain ⟨y, -, hx⟩ := hx
      exact ih y _ _ _ x hx ch hc
    · rcases rem with _ | rem
      · rw [detRun_hash_zero, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
        rw [hx]; exact hc
      · rw [detRun_hash, simulateQ_bind, sim_call, pure_bind] at hx
        exact ih _ _ _ _ x hx ch (callV_checks w raw base st q ch hc)
    · by_cases h0 : rem = 0 ∨ srem = 0
      · rw [detRun_sign_stop _ _ _ _ _ _ _ _ h0, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
        rw [hx]; exact hc
      · obtain ⟨rem, rfl⟩ : ∃ n, rem = n + 1 := ⟨rem - 1, by omega⟩
        obtain ⟨srem, rfl⟩ : ∃ n, srem = n + 1 := ⟨srem - 1, by omega⟩
        obtain ⟨o, e⟩ := sim_sign w pm raw base st m
        rw [detRun_sign, simulateQ_bind, e, pure_bind] at hx
        exact ih _ _ _ _ x hx ch (by rw [signDone_checks]; exact hc)

theorem detRun_bind {α β : Type} (p : OracleComp (World + SigningSpec Sizes69) α) (f : α → OracleComp (World + SigningSpec Sizes69) β) : ∀ rem srem st,
    detRun w pm raw (p >>= f) rem srem st = detRun w pm raw p rem srem st >>= fun o => match o with
      | (none, st) => pure (none, st)
      | (some (a, rem, srem), st) => detRun w pm raw (f a) rem srem st := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem st; rw [pure_bind, detRun_pure, pure_bind]
  | query_bind q k ih =>
    intro rem srem st
    rw [bind_assoc]
    rcases q with (c | q) | m
    · rw [detRun_coin, detRun_coin, bind_assoc]; exact bind_congr fun x => ih x _ _ _
    · rcases rem with _ | rem
      · rw [detRun_hash_zero, detRun_hash_zero, pure_bind]
      · rw [detRun_hash, detRun_hash, bind_assoc]; exact bind_congr fun x => ih x.1 _ _ _
    · by_cases h0 : rem = 0 ∨ srem = 0
      · rw [detRun_sign_stop _ _ _ _ _ _ _ _ h0, detRun_sign_stop _ _ _ _ _ _ _ _ h0, pure_bind]
      · obtain ⟨rem, rfl⟩ : ∃ n, rem = n + 1 := ⟨rem - 1, by omega⟩
        obtain ⟨srem, rfl⟩ : ∃ n, srem = n + 1 := ⟨srem - 1, by omega⟩
        rw [detRun_sign, detRun_sign, bind_assoc]; exact bind_congr fun x => ih x.1 _ _ _
end

/-! ### Real steps under a fixed hash -/

abbrev Log : Type := SigningLog Sizes69
noncomputable abbrev handlers (sk : SecretKey) := QueryImpl.ofLift World (WriterT Log (OracleComp World)) + signingOracle (sizes := Sizes69) idealProgram sk

/-- The real run of `p` after the requests `log` and `u` calls, and then `K`. -/
noncomputable def realK (h : Hash) (sk : SecretKey) {α : Type} (K : (α × Log) × Nat → ProbComp Bool) (p : OracleComp (World + SigningSpec Sizes69) α)
    (log : Log) (u : Nat) : ProbComp Bool := runFixed h (simulateQ (handlers sk) p).run u >>= fun r => K ((r.1.1, log ++ r.1.2), r.2)

section
variable (h : Hash) (sk : SecretKey) {α : Type} (K : (α × Log) × Nat → ProbComp Bool) (log : Log) (u : Nat)

theorem realK_pure (a : α) : realK h sk K (pure a) log u = K ((a, log), u) := by
  unfold realK
  rw [simulateQ_pure, WriterT.run_pure, runFixed_pure, pure_bind]
  change K ((a, log ++ []), u) = _
  rw [List.append_nil]

theorem realK_step (q : (World + SigningSpec Sizes69).Domain) (k : (World + SigningSpec Sizes69).Range q → OracleComp (World + SigningSpec Sizes69) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes69).query q) : OracleComp (World + SigningSpec Sizes69) _) >>= k) log u =
      runFixed h (handlers sk q).run u >>= fun r => realK h sk K (k r.1.1) (log ++ r.1.2) r.2 := by
  unfold realK
  rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, runFixed_bind, bind_assoc]
  refine bind_congr fun r => ?_
  obtain ⟨⟨a, l⟩, n⟩ := r
  change runFixed h ((fun x : α × Log => (x.1, l ++ x.2)) <$> (simulateQ (handlers sk) (k a)).run) n >>= _ = _
  rw [map_eq_bind_pure_comp, runFixed_bind, bind_assoc]
  refine bind_congr fun s => ?_
  refine (pure_bind _ _).trans ?_
  change K ((s.1.1, log ++ (l ++ s.1.2)), s.2) = K ((s.1.1, log ++ l ++ s.1.2), s.2)
  rw [List.append_assoc]

theorem realK_world (q : World.Domain) (k : World.Range q → OracleComp (World + SigningSpec Sizes69) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes69).query (.inl q)) : OracleComp (World + SigningSpec Sizes69) _) >>= k) log u =
      fixed h q >>= fun x => realK h sk K (k x) log (u + hashCost q) := by
  rw [realK_step]
  change runFixed h ((liftM (World.query q) : OracleComp World _) >>= fun x => pure (x, ([] : Log))) u >>= _ = _
  rw [runFixed_query, bind_assoc]
  refine bind_congr fun x => (pure_bind _ _).trans ?_
  change realK h sk K (k x) (log ++ []) _ = _
  rw [List.append_nil]

theorem realK_coin (c : unifSpec.Domain) (k : unifSpec.Range c → OracleComp (World + SigningSpec Sizes69) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes69).query (.inl (.inl c))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) log u =
      (query (spec := unifSpec) c : ProbComp _) >>= fun x => realK h sk K (k x) log u := by
  exact realK_world h sk K log u (.inl c) k

theorem realK_hash (q : Query) (k : BitVec 256 → OracleComp (World + SigningSpec Sizes69) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes69).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) log u =
      realK h sk K (k (h q)) log (u + 1) := by
  exact (realK_world h sk K log u (.inr q) k).trans (pure_bind _ _)

theorem realK_sign (m : Message) (k : Option Sig → OracleComp (World + SigningSpec Sizes69) α) :
    realK h sk K ((liftM ((World + SigningSpec Sizes69).query (.inr m)) : OracleComp (World + SigningSpec Sizes69) _) >>= k) log u =
      realK h sk K (k (evalWithAnswerFn h (signIdeal sk m))) (log ++ [⟨m, evalWithAnswerFn h (signIdeal sk m)⟩]) (u + calls h (signIdeal sk m)) := by
  rw [realK_step]
  change runFixed h (signingOracle (sizes := Sizes69) idealProgram sk m).run u >>= _ = _
  rw [signingOracle_run, runFixed_bind, bind_assoc]
  change runFixed h (liftM (signIdeal sk m)) u >>= _ = _
  rw [runFixed_liftM]
  generalize evalWithAnswerFn h (signIdeal sk m) = a
  generalize u + calls h (signIdeal sk m) = n
  exact (pure_bind _ _).trans (pure_bind _ _)

theorem realK_zero {Q : Nat} (hK : ∀ x, Q < x.2 ∨ LIFETIME < x.1.2.length → Pr[= true | K x] = 0) (hu : Q < u ∨ LIFETIME < log.length)
    (p : OracleComp (World + SigningSpec Sizes69) α) : Pr[= true | realK h sk K p log u] = 0 := by
  unfold realK
  rw [probOutput_bind_eq_tsum]
  refine ENNReal.tsum_eq_zero.2 fun r => ?_
  by_cases hr : r ∈ support (runFixed h (simulateQ (handlers sk) p).run u)
  · rw [hK ((r.1.1, log ++ r.1.2), r.2) (hu.imp (fun a => lt_of_lt_of_le a (runFixed_mono_cost h _ u (r := r) hr)) fun a => by
      change LIFETIME < (log ++ r.1.2).length
      rw [List.length_append]; omega), mul_zero]
  · rw [probOutput_eq_zero_of_not_mem_support hr, zero_mul]
end

attribute [local irreducible] signIdeal

/-- Detached state `st` against the real hash `h`, the hash `base` outside the planted places, and the real log. -/
structure DetInv (h base : Hash) (w : Plant) (raw : CtrTab) (log : Log) (st : DetSt) : Prop where
  sigs : ∀ x ∈ st.sigs, (AliveAt (wordsOf w.sr raw) x.2.2.pos ∧ decodeHMsgTarget (l3CarryOf w.sr) (h (wireHMsg (widen x.2.1) x.1)) = some x.2.2) ∧
    log.Contains x.1 (sigOf w (wordsOf w.sr raw) x.2.1 x.2.2)
  checks : ∀ ch ∈ st.checks, ch.2.2.2 = base ch.2.2.1 ∧ ch.2.2.2 = h ch.2.2.1 ∧ (∀ g ∈ ch.1, g ∈ st.sd) ∧ ch.2.1 = signedWords (wordsOf w.sr raw).words ch.1

/-- What the detached game knows about a call that was made. -/
def Known (h : Hash) (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) : Prop :=
  (openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q).isSome ∨ (∃ r m, q = wireHMsg (widen r) m ∧ (r, m, h q) ∈ st.msgs) ∨ hMsgFrameM q = none ∧ ∃ ch ∈ st.checks, ch.2.2.1 = q

/-- On the wrong pair both known calls are checks, with answers fixed by the invariant. -/
theorem DetInv.synHit {h base : Hash} {w : Plant} {raw : CtrTab} {log : Log} {st : DetSt}
    (hi : DetInv h base w raw log st) (s a b : Site) (hs : s.sources = some (a, b))
    (tp : Node × Node) (hne : [tp.1, tp.2] ≠ (parents s).map (labelNode w.vals))
    (hk : ∀ q ∈ mergeQueries s tp, Known h w raw st q)
    (he : mergeEval h s tp = labelNode w.vals (.inr s)) : SynHit w st.checks := by
  refine struck_syn w st.checks h s a b hs tp (syn_checked w raw st h s a b hs tp hne ?_) he
  intro q hq
  rcases hk q hq with ho | ⟨r, m, eq, _⟩ | ⟨_, ch, hm, eq⟩
  · exact .inl ho
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hq
    exact (UBind.not_hMsg (q := siteQuery u [tp.1, tp.2]) (by rw [UBind.tag_site]; decide)
      (by rw [eq, hMsgFrameM_wireHMsg]; rfl)).elim
  · exact .inr ⟨ch, hm, eq, by rw [(hi.checks ch hm).2.1, eq]⟩

theorem DetInv.consistent {h base : Hash} {w : Plant} {raw : CtrTab} {log : Log} {st : DetSt} (hi : DetInv h base w raw log st) :
    SignedConsistent st.sd (st.sw (wordsOf w.sr raw)) := consistent_signed fun g hg => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
  exact (hi.sigs x hx).1.1

/-- `st'` is `st` with more calls written down. -/
structure More (st st' : DetSt) : Prop where
  sigs : st'.sigs = st.sigs
  msgs : ∀ e ∈ st.msgs, e ∈ st'.msgs
  checks : ∀ ch ∈ st.checks, ch ∈ st'.checks

theorem More.refl (st : DetSt) : More st st := ⟨rfl, fun _ h => h, fun _ h => h⟩
theorem More.trans {a b c : DetSt} (h : More a b) (h' : More b c) : More a c :=
  ⟨h'.sigs.trans h.sigs, fun e he => h'.msgs e (h.msgs e he), fun e he => h'.checks e (h.checks e he)⟩
theorem _root_.ShrincsGolfCandidate.S2769.Red.Struck.more {w : Plant} {raw : CtrTab} {st st' : DetSt} (hc : ∀ ch ∈ st.checks, ch ∈ st'.checks) (h : Struck w raw st) : Struck w raw st' :=
  h.imp (fun ⟨ch, a, b⟩ => ⟨ch, hc ch a, b⟩) (RepHit.mono hc)
theorem Known.more {h : Hash} {w : Plant} {raw : CtrTab} {st st' : DetSt} {q : Query} (hm : More st st') (a : Known h w raw st q) : Known h w raw st' q := by
  unfold Known DetSt.sw DetSt.sd at *
  rw [hm.sigs]
  exact a.imp id fun a => a.imp (fun ⟨r, m, e, a⟩ => ⟨r, m, e, hm.msgs _ a⟩) fun ⟨n, ch, a, b⟩ => ⟨n, ch, hm.checks ch a, b⟩

section
variable {w : Plant} {pa : PrfTab} {pm : MsgTab} {raw : CtrTab} (hpa : pa ∈ support (prfGiven w)) {base : Hash}
include hpa

/-- **One call.** -/
theorem call_step {log : Log} {st : DetSt} (hi : DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st) (q : Query) :
    More st (callV w raw base st q).2 ∧ (Struck w raw (callV w raw base st q).2 ∨
      (callV w raw base st q).1 = planted w.key (w.tab pa pm raw) base q ∧
      DetInv (planted w.key (w.tab pa pm raw) base) base w raw log (callV w raw base st q).2 ∧
      Known (planted w.key (w.tab pa pm raw) base) w raw (callV w raw base st q).2 q) := by
  unfold callV
  rcases ho : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with _ | a
  swap
  · exact ⟨.refl st, .inr ⟨(PkG.open_ans hpa pm raw base ho).symm, hi, .inl (by change (openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q).isSome; rw [ho]; rfl)⟩⟩
  dsimp only
  rcases hm : hMsgFrameM q with _ | ⟨r, m⟩
  swap
  · have e : st.record (wordsOf w.sr raw) q (base q) = { st with msgs := (r, m, base q) :: st.msgs } := by unfold DetSt.record; rw [hm]
    obtain rfl := wireHMsg_of_hMsgFrameM hm
    rw [e]
    exact ⟨⟨rfl, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩, .inr ⟨(planted_hMsg _ _ _ _ _).symm, ⟨hi.sigs, hi.checks⟩,
      .inr (.inl ⟨r, m, rfl, by rw [planted_hMsg]; exact List.mem_cons_self⟩)⟩⟩
  by_cases hc : ∃ ch ∈ st.checks, ch.2.2.1 = q
  · have e : st.record (wordsOf w.sr raw) q (base q) = st := by unfold DetSt.record; rw [hm]; exact if_pos hc
    rw [e]
    refine ⟨.refl st, .inr ⟨?_, hi, .inr (.inr ⟨hm, hc⟩)⟩⟩
    obtain ⟨ch, h1, rfl⟩ := hc
    exact (hi.checks ch h1).1.symm.trans (hi.checks ch h1).2.1
  have e : st.record (wordsOf w.sr raw) q (base q) = { st with checks := (st.sd, st.sw (wordsOf w.sr raw), q, base q) :: st.checks } := by unfold DetSt.record; rw [hm]; exact if_neg hc
  rw [e]
  refine ⟨⟨rfl, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩, ?_⟩
  rcases PkG.closed_ans hpa pm raw base hi.consistent ho (wordsOf w.sr raw).words with h1 | h1
  · refine .inr ⟨h1.symm, ⟨hi.sigs, fun ch hch => ?_⟩, .inr (.inr ⟨hm, _, List.mem_cons_self, rfl⟩)⟩
    rcases List.mem_cons.1 hch with rfl | hch
    exacts [⟨rfl, h1.symm, fun _ h => h, rfl⟩, hi.checks ch hch]
  · exact .inl (.inl ⟨_, List.mem_cons_self, h1 _⟩)

omit hpa in
theorem DetInv.log_mono {h : Hash} {log log' : Log} {st : DetSt} (hi : DetInv h base w raw log st) (hl : ∀ e ∈ log, e ∈ log') :
    DetInv h base w raw log' st := ⟨fun x hx => ⟨(hi.sigs x hx).1, (hi.sigs x hx).2.imp fun e a => ⟨hl e a.1, a.2⟩⟩, hi.checks⟩

/-- **One signature**: the detached signer sends what the real one sends. -/
theorem sign_step (hT : TreesOk w.sr) {log : Log} {st : DetSt} (hi : DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st) (m : Message)
    (hs : (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)).isSome) :
    ∃ st', simulateQ (fixed base) (detSign w pm raw st m) = pure (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m), st') ∧
      DetInv (planted w.key (w.tab pa pm raw) base) base w raw (log ++ [⟨m, evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)⟩]) st' := by
  obtain ⟨sig, hsig⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨j, g, h2, hd, ha, hsg, hbad⟩ := eval_sign_planted hpa pm raw base hT hsig
  have hf := sim_find_first base hd ha M_FTS 0 (Nat.zero_le _) (by omega) fun k _ hk g' hg' => hbad k hk g' hg'
  rw [hsig]
  refine ⟨st.addSig (m, rAtM (rOfAnsM (pm m)) j, g), ?_, ?_⟩
  · unfold detSign
    rw [simulateQ_bind, hf, pure_bind, simulateQ_pure, hsg]; rfl
  have hi' := hi.log_mono (log' := log ++ [⟨m, some sig⟩]) fun e he => List.mem_append_left _ he
  unfold DetSt.addSig
  split_ifs with hmem
  · exact hi'
  refine ⟨fun x hx => ?_, fun ch hch => ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨⟨ha, ?_⟩, ⟨m, some sig⟩, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl, congrArg some hsg⟩
      dsimp only
      rw [planted_hMsg]; exact hd
    · exact hi'.sigs x hx
  · obtain ⟨c1, c2, c3, c4⟩ := hi.checks ch hch
    exact ⟨c1, c2, fun g hg => List.mem_cons_of_mem _ (c3 g hg), c4⟩

omit hpa in
/-- Signing starts with the PRF calls of the top tree. -/
theorem calls_sign_pos (h : Hash) (sk : SecretKey) (m : Message) : 1 ≤ calls h (signIdeal sk m) := by
  have hg : nGrps 3 = 34 + 1 := by decide
  have hs : ∃ q, ∃ k : BitVec 256 → OracleComp HashSpec (Option Sig), signIdeal sk m = hQuery q >>= k := by
    unfold signIdeal signWithFuel Sparse.treeM Sparse.leavesM
    rw [hg]
    unfold seqM coefsM
    rw [show grpCalls 3 0 = 12 + 1 from by decide]
    unfold seqM
    simp only [bind_assoc]
    exact ⟨_, _, rfl⟩
  obtain ⟨q, k, e⟩ := hs
  rw [e, calls_bind, calls_hQuery]; omega

omit hpa in
/-- After a bad check the detached game is won. -/
theorem bad_one {α : Type} {kD : DetOut α → ProbComp DetSt} {E : DetSt → Prop} (hbad : ∀ o st, Struck w raw st → Pr[E | kD (o, st)] = 1)
    (p : OracleComp (World + SigningSpec Sizes69) α) (rem srem : Nat) {st : DetSt} (hb : Struck w raw st) :
    Pr[E | simulateQ (fixed base) (detRun w pm raw p rem srem st) >>= kD] = 1 := by
  rw [probEvent_eq_one_iff]
  refine ⟨by simp, fun y hy => ?_⟩
  rw [mem_support_bind_iff] at hy
  obtain ⟨⟨o, st'⟩, hx, hy⟩ := hy
  exact (probEvent_eq_one_iff.1 (hbad o st' (hb.more (det_stays w pm raw base p rem srem st _ hx)))).2 y hy

/-- **A whole forger.** `K` is the rest of the real game, `kD` the rest of the detached game, `E` the detached win. -/
theorem interact_le {α : Type} {Q : Nat} {K : (α × Log) × Nat → ProbComp Bool} {kD : DetOut α → ProbComp DetSt} {E : DetSt → Prop}
    (hT : TreesOk w.sr) (hall : ∀ m, (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)).isSome)
    (hK : ∀ x, Q < x.2 ∨ LIFETIME < x.1.2.length → Pr[= true | K x] = 0) (hbad : ∀ o st, Struck w raw st → Pr[E | kD (o, st)] = 1)
    (hend : ∀ a log u rem srem st, DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st → Q ≤ u + rem →
      Pr[= true | K ((a, log), u)] ≤ Pr[E | kD (some (a, rem, srem), st)]) (p : OracleComp (World + SigningSpec Sizes69) α) :
    ∀ log u rem srem st, DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st → Q ≤ u + rem → LIFETIME ≤ log.length + srem →
      Pr[= true | realK (planted w.key (w.tab pa pm raw) base) w.key K p log u] ≤ Pr[E | simulateQ (fixed base) (detRun w pm raw p rem srem st) >>= kD] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro log u rem srem st hi hu hs
    rw [realK_pure, detRun_pure, simulateQ_pure, pure_bind]
    exact hend a log u rem srem st hi hu
  | query_bind q k ih =>
    intro log u rem srem st hi hu hs
    rcases q with (c | q) | m
    · rw [realK_coin, detRun_coin, sim_coin, bind_assoc, probOutput_bind_eq_tsum, probEvent_bind_eq_tsum]
      exact ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (ih x log u rem srem st hi hu hs)
    · rw [realK_hash]
      rcases rem with _ | rem
      · rw [realK_zero _ _ _ _ _ hK (.inl (by omega))]; exact bot_le
      rw [detRun_hash, simulateQ_bind, sim_call, pure_bind]
      obtain ⟨-, hb | ⟨h1, h2, -⟩⟩ := call_step hpa hi q
      · rw [bad_one hbad _ _ _ hb]; exact probOutput_le_one
      · rw [h1]; exact ih _ log (u + 1) rem srem _ h2 (by omega) hs
    · rw [realK_sign]
      have hc := calls_sign_pos (planted w.key (w.tab pa pm raw) base) w.key m
      by_cases h0 : rem = 0 ∨ srem = 0
      · rw [realK_zero _ _ _ _ _ hK]
        · exact bot_le
        · rw [List.length_append, List.length_singleton]; omega
      obtain ⟨rem, rfl⟩ : ∃ n, rem = n + 1 := ⟨rem - 1, by omega⟩
      obtain ⟨srem, rfl⟩ : ∃ n, srem = n + 1 := ⟨srem - 1, by omega⟩
      obtain ⟨st', e, hi'⟩ := sign_step hpa hT hi m (hall m)
      rw [detRun_sign, simulateQ_bind, e, pure_bind]
      refine ih _ _ _ rem srem st' hi' (by omega) ?_
      rw [List.length_append, List.length_singleton]; omega

omit hpa in
theorem callV_more (st : DetSt) (q : Query) : More st (callV w raw base st q).2 := by
  unfold callV
  rcases openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with _ | a
  swap
  · exact .refl st
  refine ⟨?_, fun e he => ?_, record_checks _ st q _⟩ <;> dsimp only <;> unfold DetSt.record <;> rcases hMsgFrameM q with _ | ⟨r, m⟩ <;> dsimp only
  · split_ifs <;> rfl
  · split_ifs <;> exact he
  · exact List.mem_cons_of_mem _ he

omit hpa in
theorem forger_hash {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) (rem srem : Nat) (st : DetSt) :
    simulateQ (fixed base) (detRun w pm raw (asForger ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) >>= fun _ => pure ()) (rem + 1) srem st) =
      simulateQ (fixed base) (detRun w pm raw (asForger (k (callV w raw base st q).1) >>= fun _ => pure ()) rem srem (callV w raw base st q).2) := by
  change simulateQ (fixed base) (detCall w raw st q >>= fun p => detRun w pm raw (asForger (k p.1) >>= fun _ => pure ()) rem srem p.2) = _
  rw [simulateQ_bind, sim_call, pure_bind]

omit hpa in
/-- A hash program has no coins: one result, with more calls written down. -/
theorem forger_more {α : Type} (V : OracleComp HashSpec α) : ∀ (rem srem : Nat) (st : DetSt), ∃ o st',
    simulateQ (fixed base) (detRun w pm raw (asForger V >>= fun _ => pure ()) rem srem st) = pure (o, st') ∧ More st st' := by
  induction V using OracleComp.inductionOn with
  | pure a => exact fun rem srem st => ⟨_, st, simulateQ_pure _ _, .refl st⟩
  | query_bind q k ih =>
    intro rem srem st
    rcases rem with _ | rem
    · exact ⟨none, st, simulateQ_pure _ _, .refl st⟩
    · rw [forger_hash]
      obtain ⟨o, st', e, hm⟩ := ih (callV w raw base st q).1 rem srem (callV w raw base st q).2
      exact ⟨o, st', e, (callV_more st q).trans hm⟩

/-- **The verifier**, within its budget. -/
theorem verify_step {α : Type} (V : OracleComp HashSpec α) : ∀ {log : Log} {st : DetSt} {rem : Nat} (srem : Nat),
    DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st → calls (planted w.key (w.tab pa pm raw) base) V ≤ rem →
    ∃ o st', simulateQ (fixed base) (detRun w pm raw (asForger V >>= fun _ => pure ()) rem srem st) = pure (o, st') ∧ More st st' ∧
      (Struck w raw st' ∨ DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st' ∧
        ∀ q ∈ asked (planted w.key (w.tab pa pm raw) base) V, Known (planted w.key (w.tab pa pm raw) base) w raw st' q) := by
  induction V using OracleComp.inductionOn with
  | pure a =>
    intro log st rem srem hi _
    exact ⟨_, st, simulateQ_pure _ _, .refl st, .inr ⟨hi, fun q hq => (nomatch hq)⟩⟩
  | query_bind q k ih =>
    intro log st rem srem hi hc
    change 1 + calls _ (k (planted w.key (w.tab pa pm raw) base q)) ≤ rem at hc
    obtain ⟨rem, rfl⟩ : ∃ n, rem = n + 1 := ⟨rem - 1, by omega⟩
    rw [forger_hash]
    obtain ⟨hm, hb | ⟨h1, h2, h3⟩⟩ := call_step hpa hi q
    · obtain ⟨o, st', e', hm'⟩ := forger_more (w := w) (pm := pm) (raw := raw) (base := base) (k (callV w raw base st q).1) rem srem (callV w raw base st q).2
      exact ⟨o, st', e', hm.trans hm', .inl (hb.more hm'.checks)⟩
    · rw [h1]
      obtain ⟨o, st', e', hm', hr⟩ := ih (planted w.key (w.tab pa pm raw) base q) (rem := rem) srem h2 (by omega)
      refine ⟨o, st', e', hm.trans hm', hr.imp id fun hr => ⟨hr.1, fun q' hq' => ?_⟩⟩
      rcases List.mem_cons.1 (show q' ∈ q :: asked _ (k (planted w.key (w.tab pa pm raw) base q)) from hq') with rfl | hq'
      exacts [h3.more hm', hr.2 q' hq']
end

end ShrincsGolfCandidate.S2769.Red.PkJ

end

/-!
# From the real game to the detached game (`PkJMain.lean`)

G1 (`real_le_det`) of `BillDet.lean`: `S2795/RedDetMain.lean` at 2,769. `RealLePlanted` is P4 for any game, as `S2795.Red.real_le_planted`: the game
here also asks whether every message gets a signature, so `experiment_le_planted` is not enough.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.SaltCore
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkG
open ShrincsGolfCandidate.S2769.Security (ofQ)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wireHMsg_inj)
open ShrincsGolfCandidate.S2795.Red (asked BIAS gameSk count_lift simulateQ_fixed_lift footprint_lift_subset finite_bitVec256 within within_prob exists_cover sim_liftM)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)
open scoped ENNReal

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal

def Won (w : Plant) (raw : CtrTab) (st : DetSt) : Prop := (Struck w raw st ∨ J8.RootHit w st.checks) ∨ HWin w raw st

def WonWithSyn (w : Plant) (raw : CtrTab) (st : DetSt) : Prop :=
  Won w raw st ∨ SynHit w st.checks

noncomputable def verifyAfter (pk : PublicKey) : Option (Forgery Sizes69) → OracleComp (World + SigningSpec Sizes69) Unit
  | none => pure ()
  | some f => asForger (verifyIdeal pk f.message f.signature) >>= fun _ => pure ()

theorem eval_signsAll (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (signsAll sk) = true ↔ ∀ msg : Message, (evalWithAnswerFn h (signIdeal sk msg)).isSome = true := by
  have key : ∀ ms : List Message,
      evalWithAnswerFn h (ms.foldrM (fun msg ok => (fun s => s.isSome && ok) <$> signIdeal sk msg) true) = true ↔
        ∀ msg ∈ ms, (evalWithAnswerFn h (signIdeal sk msg)).isSome = true := by
    intro ms
    induction ms with
    | nil => simp
    | cons m ms ih => rw [List.foldrM_cons, evalWithAnswerFn_bind, evalWithAnswerFn_map, Bool.and_eq_true, ih, List.forall_mem_cons]
  unfold signsAll; rw [key]; simp

/-! ### Fixed secrets, fixed hash -/

/-- The real game after the forger. -/
def gameEnd (pk : PublicKey) (x : Option (Forgery Sizes69) × Log) : OracleComp World Bool :=
  match x.1 with
  | none => pure false
  | some f => liftM (checkForgery (sizes := Sizes69) Red.idealProgram pk x.2 f) >>= fun b => pure (decide x.2.WithinLifetime && b)

/-- What the real game does after the forger, in closed form. -/
theorem end_eq (h : Hash) (pk : PublicKey) (Q : Nat) (f : Forgery Sizes69) (log : Log) (u : Nat) :
    runFixed h (gameEnd pk (some f, log)) u >>= within Q = pure (decide ((log.length ≤ LIFETIME ∧ evalWithAnswerFn h (verifyIdeal pk f.message f.signature) = true ∧
      ¬ log.Contains f.message f.signature) ∧ u + calls h (verifyIdeal pk f.message f.signature) ≤ Q)) := by
  have e1 : evalWithAnswerFn h (checkForgery (sizes := Sizes69) Red.idealProgram pk log f) =
      (evalWithAnswerFn h (verifyIdeal pk f.message f.signature) && decide (¬ log.Contains f.message f.signature)) := by
    change evalWithAnswerFn h (((fun ok => if ok then some () else none) <$> verifyIdeal pk f.message f.signature : OracleComp HashSpec (Option Unit)) >>=
      fun o : Option Unit => pure (o.isSome && decide (¬ log.Contains f.message f.signature))) = _
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_map, evalWithAnswerFn_pure]
    cases evalWithAnswerFn h (verifyIdeal pk f.message f.signature) <;> rfl
  have e2 : calls h (checkForgery (sizes := Sizes69) Red.idealProgram pk log f) = calls h (verifyIdeal pk f.message f.signature) := by
    change calls h (((fun ok => if ok then some () else none) <$> verifyIdeal pk f.message f.signature : OracleComp HashSpec (Option Unit)) >>=
      fun o : Option Unit => pure (o.isSome && decide (¬ log.Contains f.message f.signature))) = _
    rw [calls_bind, calls_map]; rfl
  unfold gameEnd
  dsimp only
  rw [runFixed_bind, runFixed_liftM, e1, e2]
  generalize evalWithAnswerFn h (verifyIdeal pk f.message f.signature) = b
  generalize u + calls h (verifyIdeal pk f.message f.signature) = n
  refine (congrArg (· >>= within Q) (pure_bind _ _)).trans ((pure_bind _ _).trans ?_)
  unfold within
  congr 1
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rfl

/-- Calls of the message hash are never open. -/
theorem openAns_hMsg {w : Plant} {raw : CtrTab} {sd : List GoodDigest} {sw : Words} {q : Query} {a : MRVal × Message} (h : hMsgFrameM q = some a) :
    openAns w raw sd sw q = none := by
  have ht := queryTag_of_hMsgFrameM h
  have n1 : frame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (S2795.Red.decodeBy_spec ha).2, tag_site] at ht; exact absurd ht (by decide)
  have n2 : nodeFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (S2795.Red.decodeBy_spec ha).2, tag_node] at ht; exact absurd ht (by decide)
  have n3 : rootFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (S2795.Red.decodeBy_spec ha).2, tag_root] at ht; exact absurd ht (by decide)
  have n4 : wotsFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [← (S2795.Red.decodeBy_spec ha).2, tag_wots] at ht; exact absurd ht (by decide)
  have n5 : leafFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    rw [PkACD.leafFrame_spec ha, PkACD.queryTag_wireLeaf2] at ht; exact absurd ht (by decide)
  have n6 : rootRepFrame q = none := Option.eq_none_iff_forall_ne_some.2 fun a ha => by
    obtain ⟨-, rfl⟩ := S2795.Red.decodeBy_spec ha
    rw [rootRepQuery, S2795.Wire.queryTag_wireHRep] at ht
    exact absurd ht (by decide)
  simp only [openAns, n1, n2, n3, n4, n5, n6]

section
variable {w : Plant} {pa : PrfTab} {pm : MsgTab} {raw : CtrTab} (hpa : pa ∈ support (prfGiven w)) {base : Hash}
include hpa

/-- The detached game after the forger. -/
noncomputable def detEnd (w : Plant) (pm : MsgTab) (raw : CtrTab) (base : Hash) (pk : PublicKey) : DetOut (Option (Forgery Sizes69)) → ProbComp DetSt
  | (none, st) => pure st
  | (some (f, rem, srem), st) => Prod.snd <$> simulateQ (fixed base) (detRun w pm raw (verifyAfter pk f) rem srem st)

omit hpa in
theorem detGame_eq (Q : Nat) (adv : Adversary Sizes69) : simulateQ (fixed base) (detGame w pm raw Q adv) =
    simulateQ (fixed base) (detRun w pm raw (adv w.pk) Q LIFETIME ⟨[], [], []⟩) >>= detEnd w pm raw base w.pk := by
  unfold detGame withVerify
  rw [detRun_bind, simulateQ_map, simulateQ_bind, map_bind]
  refine bind_congr fun o => ?_
  rcases o with ⟨_ | ⟨f, rem, srem⟩, st⟩
  · change Prod.snd <$> simulateQ (fixed base) (pure _) = _
    rw [simulateQ_pure, map_pure]; rfl
  · rfl

omit hpa in
theorem detEnd_bad (pk : PublicKey) (o : Option (Option (Forgery Sizes69) × Nat × Nat)) (st : DetSt) (hb : Struck w raw st) :
    Pr[WonWithSyn w raw | detEnd w pm raw base pk (o, st)] = 1 := by
  rw [probEvent_eq_one_iff]
  refine ⟨by simp, fun y hy => .inl (.inl (.inl ?_))⟩
  rcases o with _ | ⟨f, rem, srem⟩
  · change y ∈ support (pure st) at hy
    rw [support_pure, Set.mem_singleton_iff] at hy; rw [hy]; exact hb
  · change y ∈ support (Prod.snd <$> _) at hy
    rw [support_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hb.more (det_stays w pm raw base _ _ _ _ x hx)

/-- **The verifier accepts something new**: then the detached game is won. -/
theorem end_le (hT : TreesOk w.sr) (Q : Nat) (a : Option (Forgery Sizes69)) (log : Log) (u rem srem : Nat) (st : DetSt)
    (hi : DetInv (planted w.key (w.tab pa pm raw) base) base w raw log st) (hu : Q ≤ u + rem) :
    Pr[= true | runFixed (planted w.key (w.tab pa pm raw) base) (gameEnd w.pk (a, log)) u >>= within Q] ≤
      Pr[WonWithSyn w raw | detEnd w pm raw base w.pk (some (a, rem, srem), st)] := by
  rcases a with _ | f
  · change Pr[= true | pure (false, u) >>= within Q] ≤ _
    simp [within]
  rw [end_eq]
  by_cases hw : (log.length ≤ LIFETIME ∧ evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (verifyIdeal w.pk f.message f.signature) = true ∧
      ¬ log.Contains f.message f.signature) ∧ u + calls (planted w.key (w.tab pa pm raw) base) (verifyIdeal w.pk f.message f.signature) ≤ Q
  swap
  · rw [decide_eq_false hw]; simp
  obtain ⟨⟨-, hver, hnew⟩, hc⟩ := hw
  refine probOutput_le_one.trans (le_of_eq (Eq.symm ?_))
  obtain ⟨o, st', e, hm, hr⟩ := verify_step (α := Bool) hpa (verifyIdeal w.pk f.message f.signature) srem hi (rem := rem) (by omega)
  have e2 : detEnd w pm raw base w.pk (some (some f, rem, srem), st) = pure st' := by
    change Prod.snd <$> simulateQ (fixed base) (detRun w pm raw (asForger _ >>= fun _ => pure ()) rem srem st) = _
    rw [e, map_pure]
  have hwin : WonWithSyn w raw st' := by
    rcases hr with hb | ⟨hi', hk⟩
    · exact .inl (.inl (.inl hb))
    rcases extract hpa pm base hT st'.sigs st'.checks f.message f.signature (fun x hx => (hi'.sigs x hx).1) (fun ch hch => (hi'.checks ch hch).2) hver
      (fun x hx e => hnew (by rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2]; exact (hi'.sigs x hx).2))
      (fun q hq => (hk q hq).imp id fun a => a.imp (fun ⟨r, m, e, _⟩ => by rw [e, hMsgFrameM_wireHMsg]; rfl) fun a => a.2) with h1 | ⟨r, g, hq, hd, hcov, hal, hn⟩
    · exact h1.imp_left Or.inl
    · refine .inl (.inr ⟨(r, f.message, planted w.key (w.tab pa pm raw) base (wireHMsg (widen r) f.message)), ?_, g, hd, hal, hcov, hn⟩)
      rcases hk _ hq with a | ⟨r', m', e, a⟩ | ⟨a, -⟩
      · rw [openAns_hMsg (hMsgFrameM_wireHMsg _ _)] at a; cases a
      · obtain ⟨e1, rfl⟩ := wireHMsg_inj e; obtain rfl := widen_inj e1; exact a
      · rw [hMsgFrameM_wireHMsg] at a; cases a
  rw [e2]; simp [hwin]

/-- **Fixed secrets, fixed hash.** -/
theorem game_le (hT : TreesOk w.sr) (Q : Nat) (adv : Adversary Sizes69) (hall : ∀ m, (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m)).isSome) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | simulateQ (fixed (planted w.key (w.tab pa pm raw) base)) (count (gameSk (sizes := Sizes69) Red.idealProgram adv w.key) 0)] ≤
      Pr[WonWithSyn w raw | simulateQ (fixed base) (detGame w pm raw Q adv)] := by
  have hpk : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (Red.idealProgram .keygen w.key) = some w.pk := by
    change evalWithAnswerFn _ (some <$> keygenIdeal w.key) = _
    rw [evalWithAnswerFn_map, Red.eval_keygen_planted]; rfl
  have e : runFixed (planted w.key (w.tab pa pm raw) base) (gameSk (sizes := Sizes69) Red.idealProgram adv w.key) 0 >>= within Q =
      realK (planted w.key (w.tab pa pm raw) base) w.key (fun x => runFixed (planted w.key (w.tab pa pm raw) base) (gameEnd w.pk x.1) x.2 >>= within Q)
        (adv w.pk) [] (0 + calls (planted w.key (w.tab pa pm raw) base) (Red.idealProgram .keygen w.key)) := by
    unfold gameSk realK
    rw [runFixed_bind, runFixed_liftM, hpk, pure_bind]
    dsimp only
    rw [runFixed_bind, bind_assoc]
    refine bind_congr fun r => ?_
    obtain ⟨⟨_ | f, log⟩, n⟩ := r <;> rfl
  rw [← within_prob]
  change Pr[= true | runFixed _ _ 0 >>= within Q] ≤ _
  rw [e, detGame_eq]
  refine interact_le hpa hT hall (fun x hx => ?_) (detEnd_bad _) (fun a log u rem srem st hi hu => end_le hpa hT Q a log u rem srem st hi hu) _ _ _ _ _ _
    ⟨fun x hx => (nomatch hx), fun x hx => (nomatch hx)⟩ (by omega) (by simp)
  obtain ⟨⟨_ | f, log⟩, u⟩ := x
  · change Pr[= true | pure (false, u) >>= within Q] = 0
    simp [within]
  · rw [end_eq, decide_eq_false]
    · simp
    · dsimp only at hx; omega
end

/-! ### The average -/

/-- The real game, and then: does every message get a signature? -/
noncomputable def gameAll (adv : Adversary Sizes69) (sk : SecretKey) : OracleComp World ((Bool × Nat) × Bool) :=
  count (gameSk (sizes := Sizes69) Red.idealProgram adv sk) 0 >>= fun r => liftM (signsAll sk) >>= fun b => pure (r, b)

theorem sim_gameAll (h : Hash) (adv : Adversary Sizes69) (sk : SecretKey) : simulateQ (fixed h) (gameAll adv sk) =
    (fun r => (r, evalWithAnswerFn h (signsAll sk))) <$> simulateQ (fixed h) (count (gameSk (sizes := Sizes69) Red.idealProgram adv sk) 0) := by
  unfold gameAll
  rw [simulateQ_bind, map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  rw [simulateQ_bind, sim_liftM, pure_bind, simulateQ_pure]; rfl

/-- Lemma 9 inside the game. -/
theorem cap_in_game (adv : Adversary Sizes69) :
    Pr[fun x => x.2 = false | (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= gameAll adv)).run' ∅] ≤ ofQ (1 / 2 ^ 128) := by
  classical
  have : Finite SecretKey := finite_bitVec256
  obtain ⟨D1, h1⟩ := exists_cover fun sk => footprint (gameAll adv sk)
  obtain ⟨D2, h2⟩ := exists_cover fun sk => S2795.Budgets.footprint (signsAll sk)
  rw [← probEvent_evalSPMF, shared_eager _ (D1 ∪ D2) (footprint_lift_subset _ _ fun sk => (h1 sk).trans Finset.subset_union_left), probEvent_evalSPMF]
  simp only [simulateQ_fixed_lift, probEvent_bind_eq_expectedValue]
  rw [S2795.Red.Gen.ev_swap]
  refine le_trans (expectedValue_mono _ (h := fun _ => ofQ (1 / 2 ^ 128)) fun sk => ?_) (le_of_eq (expectedValue_const (probFailure_uniformSample _) _))
  refine le_trans (le_of_eq ?_) (signerCap sk)
  rw [← probEvent_eq_eq_probOutput, S2795.Budgets.probEvent_eager (signsAll sk) _ (D1 ∪ D2) ((h2 sk).trans Finset.subset_union_right), probEvent_eq_tsum_ite, expectedValue_def]
  refine tsum_congr fun g => ?_
  rw [sim_gameAll, probEvent_map]
  by_cases hb : evalWithAnswerFn (extend (D1 ∪ D2) ∅ g) (signsAll sk) = false
  · rw [if_pos hb]
    refine Eq.trans (congrArg _ (probEvent_eq_one_iff.2 ⟨by simp, fun _ _ => hb⟩)) (mul_one _)
  · rw [if_neg hb]
    exact Eq.trans (congrArg _ (probEvent_eq_zero_iff.2 fun _ _ => hb)) (mul_zero _)

/-- **P4 for any game**: `S2795.Red.real_le_planted` at 2,769. -/
def RealLePlanted : Prop := ∀ {α : Type} (p : SecretKey → OracleComp World α) (D : Finset Query) (_ : ∀ sk, footprint (p sk) ⊆ D) (E : α → Prop),
    Pr[E | (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= p)).run' ∅] ≤
      BIAS * Pr[E | do
        let w ← $ᵗ Plant
        let pa ← prfGiven w
        let pm ← $ᵗ MsgTab
        let raw ← $ᵗ CtrTab
        let g ← tableDraw D
        simulateQ (fixed (planted w.key (w.tab pa pm raw) (extend D ∅ g))) (p w.key)]

/-- G1. **The real game against the detached game.** -/
theorem real_le_det_of (hP : RealLePlanted) (adv : Adversary Sizes69) (Q : Nat) : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment Red.idealProgram adv] ≤
    BIAS * (Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] + ofQ (33 / 10 / 2 ^ 130)) + ofQ (1 / 2 ^ 128) := by
  classical
  have : Finite SecretKey := finite_bitVec256
  obtain ⟨D1, h1⟩ := exists_cover fun sk => footprint (gameAll adv sk)
  obtain ⟨D2, h2⟩ := exists_cover fun x : Plant × MsgTab × CtrTab => footprint (detGame x.1 x.2.1 x.2.2 Q adv)
  have e : experiment (sizes := Sizes69) Red.idealProgram adv =
      (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => count (gameSk (sizes := Sizes69) Red.idealProgram adv sk) 0)).run' ∅ := by
    rw [← count_lift]; exact (shared_count_eq_counted (game (sizes := Sizes69) Red.idealProgram adv) ∅).symm
  have s1 : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (sizes := Sizes69) Red.idealProgram adv] ≤
      Pr[fun x => x.1.1 = true ∧ x.1.2 ≤ Q | (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= gameAll adv)).run' ∅] := by
    rw [e]
    refine shared_event_le _ _ _ _ fun h => ?_
    simp only [simulateQ_fixed_lift, probEvent_bind_eq_expectedValue]
    refine expectedValue_mono _ fun sk => le_of_eq ?_
    rw [sim_gameAll, probEvent_map]; rfl
  have s2 := (probEvent_mono fun x _ hx => (by
      rcases hb : x.2 with _ | _
      exacts [.inr rfl, .inl ⟨hx, rfl⟩] : ((x.1.1 = true ∧ x.1.2 ≤ Q) ∧ x.2 = true) ∨ x.2 = false)).trans
    (probEvent_or_le ((simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= gameAll adv)).run' ∅) (fun x => (x.1.1 = true ∧ x.1.2 ≤ Q) ∧ x.2 = true) fun x => x.2 = false)
  refine (s1.trans s2).trans (add_le_add ?_ (cap_in_game adv))
  refine (hP (gameAll adv) (D1 ∪ D2) (fun sk => (h1 sk).trans Finset.subset_union_left) _).trans (mul_le_mul' le_rfl ?_)
  have hd : ∀ w pm raw, Pr[WonWithSyn w raw | (simulateQ shared (detGame w pm raw Q adv)).run' ∅] =
      expectedValue (tableDraw (D1 ∪ D2)) fun g => Pr[WonWithSyn w raw | simulateQ (fixed (extend (D1 ∪ D2) ∅ g)) (detGame w pm raw Q adv)] := fun w pm raw => by
    rw [← probEvent_evalSPMF, shared_eager _ (D1 ∪ D2) ((h2 (w, pm, raw)).trans Finset.subset_union_right), probEvent_evalSPMF, probEvent_bind_eq_expectedValue]
  have hx : Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] = expectedValue ($ᵗ Plant) fun w => expectedValue ($ᵗ MsgTab) fun pm =>
      expectedValue ($ᵗ CtrTab) fun raw => Pr[WonWithSyn w raw | (simulateQ shared (detGame w pm raw Q adv)).run' ∅] := by
    unfold detExp
    simp only [probEvent_bind_eq_expectedValue]
    congr 1; funext w; congr 1; funext pm; congr 1; funext raw
    rw [probEvent_eq_tsum_ite, expectedValue_def]
    refine tsum_congr fun st => ?_
    have e : (((Struck w raw st ∨ J8.RootHit w st.checks) ∨ SynHit w st.checks) ∨ HWin w raw st) =
        WonWithSyn w raw st := by
      unfold WonWithSyn Won
      apply propext
      tauto
    by_cases hs : WonWithSyn w raw st <;> simp [e, hs]
  have hf : expectedValue ($ᵗ Plant) (fun w => if TreesOk w.sr then 0 else 1) ≤ ofQ (33 / 10 / 2 ^ 130) := by
    refine le_trans (le_of_eq ?_) trees_fail
    rw [prob_eq_ev]; congr 1; funext w; split_ifs <;> rfl
  rw [hx]
  refine le_trans ?_ (add_le_add le_rfl hf)
  rw [← expectedValue_add]
  simp only [probEvent_bind_eq_expectedValue]
  refine expectedValue_mono _ fun w => ?_
  by_cases hT : TreesOk w.sr
  swap
  · rw [if_neg hT]
    refine le_trans ?_ le_add_self
    simp only [← probEvent_bind_eq_expectedValue]
    exact probEvent_le_one
  rw [if_pos hT, add_zero]
  refine le_trans (expectedValue_mono_of_support fun pa hpa => ?_) (le_of_eq (expectedValue_const (mx := prfGiven w) (by simp) _))
  refine expectedValue_mono _ fun pm => expectedValue_mono _ fun raw => ?_
  rw [hd]
  refine expectedValue_mono _ fun g => ?_
  rw [sim_gameAll, probEvent_map]
  by_cases hb : evalWithAnswerFn (planted w.key (w.tab pa pm raw) (extend (D1 ∪ D2) ∅ g)) (signsAll w.key) = true
  · refine le_trans (probEvent_mono fun r _ hr => hr.1) (game_le hpa hT Q adv ((eval_signsAll _ _).1 hb))
  · refine le_trans (le_of_eq (probEvent_eq_zero_iff.2 fun r _ hr => hb hr.2)) bot_le

end ShrincsGolfCandidate.S2769.Red.PkJ
