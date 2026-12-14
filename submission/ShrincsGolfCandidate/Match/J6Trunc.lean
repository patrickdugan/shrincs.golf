import ShrincsGolfCandidate.Match.RedBillDet1
import ShrincsGolfCandidate.Match.SparseProof
import ShrincsGolfCandidate.Match.RedPkKFloor

/-!
# Task J6, Deliverable 1: Signing hash-call floor (`J6Floor.lean`)

Every signing query (`signWithFuel fuel sk msg` for any `fuel`, hence `signIdeal sk msg`) starts by
computing the cached version of `htTreeM (skSeedOf sk) 3 0 none []`, the exact same top tree that `keygenIdeal sk`
builds. Therefore every signing call costs at least `Q_KEYGEN = 380,688` raw hash calls for every
hash oracle `h`, by the exact `RedPkKFloor` pattern (`calls_htLeavesM_ge`, `floor_num`).
-/

namespace ShrincsGolfCandidate.J6

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red (Sizes69 idealProgram)
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN)
open ShrincsGolfCandidate.S2795.Transfer

/-- Every `signWithFuel` call (for any `fuel`, secret key `sk`, message `msg`, and oracle `h`)
makes at least `Q_KEYGEN = 380,688` raw hash calls. -/
theorem calls_signWithFuel_ge (h : Hash) (fuel : Nat) (sk : SecretKey) (msg : Message) :
    Q_KEYGEN ≤ calls h (signWithFuel fuel sk msg) := by
  have he := congrArg (calls h) (Sparse.erase_tree (skSeedOf sk))
  rw [calls_map] at he
  rw [signWithFuel, calls_bind, he, htTreeM, calls_bind]
  exact floor_num.trans
    ((calls_htLeavesM_ge h _ 0).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

/-- `signIdeal` makes at least `Q_KEYGEN = 380,688` raw hash calls, for every hash oracle `h`. -/
theorem calls_signIdeal_ge (h : Hash) (sk : SecretKey) (msg : Message) :
    Q_KEYGEN ≤ calls h (signIdeal sk msg) :=
  calls_signWithFuel_ge h M_FTS sk msg

/-- Keygen in `idealProgram` makes at least `Q_KEYGEN` raw hash calls. -/
theorem calls_idealProgram_keygen_ge (h : Hash) (sk : SecretKey) :
    Q_KEYGEN ≤ calls h (idealProgram .keygen sk) := by
  change Q_KEYGEN ≤ calls h (some <$> keygenIdeal sk)
  rw [calls_map]
  exact calls_keygenIdeal_ge h sk

/-- Signing in `idealProgram` makes at least `Q_KEYGEN` raw hash calls. -/
theorem calls_idealProgram_sign_ge (h : Hash) (sk : SecretKey) (msg : Message) :
    Q_KEYGEN ≤ calls h (idealProgram .sign (sk, msg)) :=
  calls_signIdeal_ge h sk msg

end ShrincsGolfCandidate.J6

/-!
# Task J6, Deliverable 2: Truncation at the first signing query (`J6Trunc.lean`)

When both keygen and signing cost at least `K` raw hash calls (`K = Q_KEYGEN = 380,688` for
`idealProgram`), any run of the security experiment whose total hash-call count is strictly below
`2 * K` can never invoke the signing oracle (`interact_log_nil_of_cost_lt`). Consequently, on the
winning event `{r.1 = true ∧ r.2 ≤ Q}` for `Q < 2 * K`, the experiment with adversary `adv` has
the exact same probability as the experiment with `noSignAdv adv`, which stops and returns `none`
immediately at its first signing query (`experiment_eq_noSignAdv_of`, `experiment_eq_noSignAdv`).
-/

namespace ShrincsGolfCandidate.J6

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red (Sizes69 idealProgram asForger withVerify)
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN Q_MIN)
open ShrincsGolfCandidate.S2795.Transfer
open scoped ENNReal

/-! ### 1. Truncating an adversary at its first signing query -/

/-- Stop an adversary computation at its first signing query, giving up (`pure none`). -/
def cutAtSign {sizes : Sizes} :
    OracleComp (World + SigningSpec sizes) (Option (Forgery sizes)) →
      OracleComp (World + SigningSpec sizes) (Option (Forgery sizes)) :=
  OracleComp.construct
    (fun out => pure out)
    (fun q _ recur =>
      match q, recur with
      | .inl w, recur =>
          (liftM ((World + SigningSpec sizes).query (.inl w)) :
            OracleComp (World + SigningSpec sizes) _) >>= recur
      | .inr _, _ => pure none)

@[simp] theorem cutAtSign_pure {sizes : Sizes} (out : Option (Forgery sizes)) :
    cutAtSign (pure out) = pure out := rfl

theorem cutAtSign_world {sizes : Sizes} (w : World.Domain)
    (k : World.Range w → OracleComp (World + SigningSpec sizes) (Option (Forgery sizes))) :
    cutAtSign ((liftM ((World + SigningSpec sizes).query (.inl w)) :
        OracleComp (World + SigningSpec sizes) _) >>= k) =
      (liftM ((World + SigningSpec sizes).query (.inl w)) :
        OracleComp (World + SigningSpec sizes) _) >>= fun x => cutAtSign (k x) := rfl

theorem cutAtSign_sign {sizes : Sizes} (m : Message)
    (k : Option (Bytes sizes.signature) →
      OracleComp (World + SigningSpec sizes) (Option (Forgery sizes))) :
    cutAtSign ((liftM ((World + SigningSpec sizes).query (.inr m)) :
        OracleComp (World + SigningSpec sizes) _) >>= k) = pure none := rfl

/-- The adversary truncated at its first signing query. -/
def noSignAdv {sizes : Sizes} (adv : Adversary sizes) : Adversary sizes :=
  fun pk => cutAtSign (adv pk)

/-- Predicate stating that an `OracleComp (World + SigningSpec sizes) α` makes no signing queries. -/
def NoSign {sizes : Sizes} {α : Type} : OracleComp (World + SigningSpec sizes) α → Prop :=
  OracleComp.construct
    (fun _ => True)
    (fun q _ ih =>
      match q, ih with
      | .inl _, ih => ∀ x, ih x
      | .inr _, _ => False)

theorem noSign_pure {sizes : Sizes} {α : Type} (a : α) :
    NoSign (sizes := sizes) (pure a) := trivial

theorem noSign_world {sizes : Sizes} {α : Type} (w : World.Domain)
    (k : World.Range w → OracleComp (World + SigningSpec sizes) α) :
    NoSign ((liftM ((World + SigningSpec sizes).query (.inl w)) :
        OracleComp (World + SigningSpec sizes) _) >>= k) ↔ ∀ x, NoSign (k x) := Iff.rfl

theorem noSign_sign {sizes : Sizes} {α : Type} (m : Message)
    (k : Option (Bytes sizes.signature) → OracleComp (World + SigningSpec sizes) α) :
    NoSign ((liftM ((World + SigningSpec sizes).query (.inr m)) :
        OracleComp (World + SigningSpec sizes) _) >>= k) ↔ False := Iff.rfl

theorem noSign_bind {sizes : Sizes} {α β : Type}
    {p : OracleComp (World + SigningSpec sizes) α}
    {k : α → OracleComp (World + SigningSpec sizes) β}
    (hp : NoSign p) (hk : ∀ a, NoSign (k a)) : NoSign (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a => rw [pure_bind]; exact hk a
  | query_bind q f ih =>
      rw [bind_assoc]
      cases q with
      | inl w => intro x; exact ih x (hp x)
      | inr m => exact False.elim hp

theorem noSign_cutAtSign {sizes : Sizes}
    (p : OracleComp (World + SigningSpec sizes) (Option (Forgery sizes))) :
    NoSign (cutAtSign p) := by
  induction p using OracleComp.inductionOn with
  | pure a => exact noSign_pure a
  | query_bind q f ih =>
      cases q with
      | inl w => intro x; exact ih x
      | inr m => exact noSign_pure none

theorem noSign_noSignAdv {sizes : Sizes} (adv : Adversary sizes) (pk : PublicKey) :
    NoSign (noSignAdv adv pk) :=
  noSign_cutAtSign (adv pk)

theorem asForger_pure {α : Type} (a : α) : asForger (pure a) = pure a := rfl

theorem asForger_query {α : Type} (q : Query) (f : BitVec 256 → OracleComp HashSpec α) :
    asForger ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= f) =
      (liftM ((World + SigningSpec Sizes69).query (.inl (.inr q))) :
        OracleComp (World + SigningSpec Sizes69) _) >>= fun x => asForger (f x) := rfl

theorem noSign_asForger {α : Type} (p : OracleComp HashSpec α) : NoSign (asForger p) := by
  induction p using OracleComp.inductionOn with
  | pure a => rw [asForger_pure]; exact noSign_pure a
  | query_bind q f ih =>
      rw [asForger_query, noSign_world]
      exact ih

section
attribute [local irreducible] verifyIdeal

theorem noSign_withVerify (adv : Adversary Sizes69) (pk : PublicKey) :
    NoSign (withVerify (noSignAdv adv) pk) := by
  unfold withVerify
  refine noSign_bind (noSign_noSignAdv adv pk) fun o => ?_
  cases o with
  | none => exact noSign_pure ()
  | some f => exact noSign_bind (noSign_asForger (verifyIdeal pk f.message f.signature)) fun _ => noSign_pure ()

end

/-! ### 2. Fixed-oracle stepping through `interact` -/

private abbrev handlersGen {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey) :=
  QueryImpl.ofLift World (WriterT (SigningLog sizes) (OracleComp World)) +
    signingOracle programs sk

/-- Any supported run of `p` starting at hash-call count `u ≥ K` with final count `< 2 * K`
has an empty signing log whenever every signing query costs at least `K` calls. -/
theorem simulate_log_nil_of_cost_lt {sizes : Sizes} {α : Type} (programs : Programs sizes)
    (h : Hash) (sk : SecretKey) (K : Nat)
    (hsgn : ∀ msg, K ≤ calls h (programs .sign (sk, msg)))
    (p : OracleComp (World + SigningSpec sizes) α) :
    ∀ (u : Nat), K ≤ u →
      ∀ r ∈ support (runFixed h (simulateQ (handlersGen programs sk) p).run u),
        r.2 < 2 * K → r.1.2 = [] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro u _ r hr _
      rw [simulateQ_pure, WriterT.run_pure, runFixed_pure, support_pure, Set.mem_singleton_iff] at hr
      subst hr; rfl
  | query_bind q k ih =>
      intro u hu r hr hlt
      rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, runFixed_bind,
        mem_support_bind_iff] at hr
      obtain ⟨s, hs, hr'⟩ := hr
      cases q with
      | inl w =>
          change s ∈ support (runFixed h
            ((liftM (World.query w) : OracleComp World _) >>= fun x =>
              pure (x, ([] : SigningLog sizes))) u) at hs
          rw [runFixed_query, mem_support_bind_iff] at hs
          obtain ⟨x, _, hs'⟩ := hs
          rw [runFixed_pure, support_pure, Set.mem_singleton_iff] at hs'
          subst hs'
          change r ∈ support (runFixed h
            ((fun y : α × SigningLog sizes => (y.1, ([] : SigningLog sizes) ++ y.2)) <$>
              (simulateQ (handlersGen programs sk) (k x)).run) (u + hashCost w)) at hr'
          rw [map_eq_bind_pure_comp, runFixed_bind, mem_support_bind_iff] at hr'
          obtain ⟨t, ht, hr''⟩ := hr'
          dsimp only [Function.comp_apply] at hr''
          rw [runFixed_pure, support_pure, Set.mem_singleton_iff] at hr''
          subst hr''
          have hnil := ih x (u + hashCost w) (le_trans hu (Nat.le_add_right u _)) t ht hlt
          simpa using hnil
      | inr m =>
          change s ∈ support (runFixed h (signingOracle programs sk m).run u) at hs
          rw [signingOracle_run, runFixed_bind, runFixed_liftM, pure_bind,
            runFixed_pure, support_pure, Set.mem_singleton_iff] at hs
          subst hs
          have hmono := runFixed_mono_cost h _ (u + calls h (programs .sign (sk, m))) hr'
          have hcall := hsgn m
          omega

/-- On any supported run of `interact` starting from cost `u ≥ K` (for instance right after keygen),
if the final hash-call count is strictly below `2 * K`, the signing log is empty. -/
theorem interact_log_nil_of_cost_lt {sizes : Sizes} (programs : Programs sizes)
    (h : Hash) (sk : SecretKey) (pk : PublicKey) (adv : Adversary sizes) (K u : Nat)
    (hsgn : ∀ msg, K ≤ calls h (programs .sign (sk, msg))) (hu : K ≤ u)
    {r : (Option (Forgery sizes) × SigningLog sizes) × Nat}
    (hr : r ∈ support (runFixed h (interact programs sk adv pk) u)) (hlt : r.2 < 2 * K) :
    r.1.2 = [] :=
  simulate_log_nil_of_cost_lt programs h sk K hsgn (adv pk) u hu r hr hlt

/-! ### 3. Truncation equivalence for `experiment` below `2 * K` calls -/

/-- Run `p` against fixed oracle `h`, appending to signing transcript `log` from call count `u`,
and then pass the result and updated count to continuation `K`. -/
def realKGen {sizes : Sizes} (programs : Programs sizes) (h : Hash) (sk : SecretKey) {α : Type}
    (K : (α × SigningLog sizes) × Nat → ProbComp Bool)
    (p : OracleComp (World + SigningSpec sizes) α)
    (log : SigningLog sizes) (u : Nat) : ProbComp Bool :=
  runFixed h (simulateQ (handlersGen programs sk) p).run u >>= fun r =>
    K ((r.1.1, log ++ r.1.2), r.2)

section RealKGen

variable {sizes : Sizes} (programs : Programs sizes) (h : Hash) (sk : SecretKey)
variable {α : Type} (K : (α × SigningLog sizes) × Nat → ProbComp Bool)
variable (log : SigningLog sizes) (u : Nat)

theorem realKGen_pure (a : α) :
    realKGen programs h sk K (pure a) log u = K ((a, log), u) := by
  unfold realKGen
  rw [simulateQ_pure, WriterT.run_pure, runFixed_pure, pure_bind]
  change K ((a, log ++ []), u) = _
  rw [List.append_nil]

theorem realKGen_step (q : (World + SigningSpec sizes).Domain)
    (k : (World + SigningSpec sizes).Range q → OracleComp (World + SigningSpec sizes) α) :
    realKGen programs h sk K
        ((liftM ((World + SigningSpec sizes).query q) :
          OracleComp (World + SigningSpec sizes) _) >>= k) log u =
      runFixed h (handlersGen programs sk q).run u >>= fun r =>
        realKGen programs h sk K (k r.1.1) (log ++ r.1.2) r.2 := by
  unfold realKGen
  rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, runFixed_bind, bind_assoc]
  refine bind_congr fun r => ?_
  obtain ⟨⟨a, l⟩, n⟩ := r
  change runFixed h
      ((fun x : α × SigningLog sizes => (x.1, l ++ x.2)) <$>
        (simulateQ (handlersGen programs sk) (k a)).run) n >>= _ = _
  rw [map_eq_bind_pure_comp, runFixed_bind, bind_assoc]
  refine bind_congr fun s => ?_
  refine (pure_bind _ _).trans ?_
  change K ((s.1.1, log ++ (l ++ s.1.2)), s.2) = K ((s.1.1, log ++ l ++ s.1.2), s.2)
  rw [List.append_assoc]

theorem realKGen_world (w : World.Domain)
    (k : World.Range w → OracleComp (World + SigningSpec sizes) α) :
    realKGen programs h sk K
        ((liftM ((World + SigningSpec sizes).query (.inl w)) :
          OracleComp (World + SigningSpec sizes) _) >>= k) log u =
      fixed h w >>= fun x => realKGen programs h sk K (k x) log (u + hashCost w) := by
  rw [realKGen_step]
  change runFixed h
      ((liftM (World.query w) : OracleComp World _) >>= fun x =>
        pure (x, ([] : SigningLog sizes))) u >>= _ = _
  rw [runFixed_query, bind_assoc]
  refine bind_congr fun x => (pure_bind _ _).trans ?_
  change realKGen programs h sk K (k x) (log ++ []) _ = _
  rw [List.append_nil]

theorem realKGen_sign (m : Message)
    (k : Option (Bytes sizes.signature) → OracleComp (World + SigningSpec sizes) α) :
    realKGen programs h sk K
        ((liftM ((World + SigningSpec sizes).query (.inr m)) :
          OracleComp (World + SigningSpec sizes) _) >>= k) log u =
      realKGen programs h sk K (k (evalWithAnswerFn h (programs .sign (sk, m))))
        (log ++ [⟨m, evalWithAnswerFn h (programs .sign (sk, m))⟩])
        (u + calls h (programs .sign (sk, m))) := by
  rw [realKGen_step]
  change runFixed h (signingOracle programs sk m).run u >>= _ = _
  rw [signingOracle_run, runFixed_bind, bind_assoc, runFixed_liftM, pure_bind, runFixed_pure,
    pure_bind]
  rfl

theorem realKGen_zero_of_cost {Q : Nat} (hK : ∀ x, Q < x.2 → Pr[= true | K x] = 0)
    (hu : Q < u) (p : OracleComp (World + SigningSpec sizes) α) :
    Pr[= true | realKGen programs h sk K p log u] = 0 := by
  unfold realKGen
  rw [probOutput_bind_eq_tsum]
  refine ENNReal.tsum_eq_zero.2 fun r => ?_
  by_cases hr : r ∈ support (runFixed h (simulateQ (handlersGen programs sk) p).run u)
  · rw [hK ((r.1.1, log ++ r.1.2), r.2) (lt_of_lt_of_le hu (runFixed_mono_cost h _ u (r := r) hr)),
      mul_zero]
  · rw [probOutput_eq_zero_of_not_mem_support hr, zero_mul]

end RealKGen

theorem realKGen_cutAtSign_prob {sizes : Sizes} (programs : Programs sizes) (h : Hash)
    (sk : SecretKey) (K : (Option (Forgery sizes) × SigningLog sizes) × Nat → ProbComp Bool)
    (C Q : Nat)
    (hsgn : ∀ msg, C ≤ calls h (programs .sign (sk, msg)))
    (hQ : Q < 2 * C)
    (hK_over : ∀ x, Q < x.2 → Pr[= true | K x] = 0)
    (hK_none : ∀ log u, Pr[= true | K ((none, log), u)] = 0)
    (p : OracleComp (World + SigningSpec sizes) (Option (Forgery sizes))) :
    ∀ (log : SigningLog sizes) (u : Nat), C ≤ u →
      Pr[= true | realKGen programs h sk K p log u] =
        Pr[= true | realKGen programs h sk K (cutAtSign p) log u] := by
  induction p using OracleComp.inductionOn with
  | pure a => intro log u _; rfl
  | query_bind q k ih =>
      intro log u hu
      cases q with
      | inl w =>
          rw [cutAtSign_world, realKGen_world, realKGen_world,
            probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
          refine tsum_congr fun x => ?_
          rw [ih x log (u + hashCost w) (le_trans hu (Nat.le_add_right u _))]
      | inr m =>
          rw [cutAtSign_sign, realKGen_pure, hK_none, realKGen_sign]
          have hcall := hsgn m
          exact realKGen_zero_of_cost programs h sk K _ _ hK_over (by omega) _

/-- Tail of `game` after `interact` finishes. -/
private def gameTailGen {sizes : Sizes} (programs : Programs sizes) (pk : PublicKey)
    (res : Option (Forgery sizes) × SigningLog sizes) : OracleComp World Bool :=
  match res.1 with
  | none => pure false
  | some forgery =>
      liftM (checkForgery programs pk res.2 forgery) >>= fun forged =>
        pure (decide res.2.WithinLifetime && forged)

private def withinQ (Q : Nat) (r : Bool × Nat) : ProbComp Bool :=
  pure (decide (r.1 = true ∧ r.2 ≤ Q))

private theorem withinQ_prob (Q : Nat) (m : ProbComp (Bool × Nat)) :
    Pr[= true | m >>= withinQ Q] = Pr[fun r => r.1 = true ∧ r.2 ≤ Q | m] := by
  rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
  refine tsum_congr fun x => ?_
  by_cases hx : x.1 = true ∧ x.2 ≤ Q <;> simp [withinQ, hx]

/-- Fixed-oracle truncation equality for `game`: below `2 * K` total calls, `adv` and
`noSignAdv adv` have the exact same winning probability. -/
theorem runFixed_game_eq_noSignAdv_of {sizes : Sizes} (programs : Programs sizes) (K : Nat)
    (hkg : ∀ h sk, K ≤ calls h (programs .keygen sk))
    (hsgn : ∀ h sk msg, K ≤ calls h (programs .sign (sk, msg)))
    (adv : Adversary sizes) (Q : Nat) (hQ : Q < 2 * K) (h : Hash) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | runFixed h (game programs adv) 0] =
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | runFixed h (game programs (noSignAdv adv)) 0] := by
  rw [← withinQ_prob, ← withinQ_prob]
  unfold game
  rw [runFixed_bind, runFixed_bind, bind_assoc, bind_assoc,
    probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine tsum_congr fun rsk => ?_
  congr 1
  obtain ⟨sk, u0⟩ := rsk
  rw [runFixed_bind, runFixed_bind, runFixed_liftM, bind_assoc, bind_assoc, pure_bind, pure_bind]
  cases hpk : evalWithAnswerFn h (programs .keygen sk) with
  | none => rfl
  | some pk =>
      dsimp only
      rw [runFixed_bind, runFixed_bind, bind_assoc, bind_assoc]
      let K_pk : (Option (Forgery sizes) × SigningLog sizes) × Nat → ProbComp Bool :=
        fun x => runFixed h (gameTailGen programs pk x.1) x.2 >>= withinQ Q
      have hLHS :
          (runFixed h (interact programs sk adv pk) (u0 + calls h (programs .keygen sk)) >>= fun x =>
              runFixed h
                (match x.1.1 with
                | some forgery => do
                    let forged ← liftM (checkForgery programs pk x.1.2 forgery)
                    pure (decide x.1.2.WithinLifetime && forged)
                | _ => pure false)
                x.2 >>= withinQ Q) =
            realKGen programs h sk K_pk (adv pk) [] (u0 + calls h (programs .keygen sk)) := by
        unfold realKGen interact K_pk
        refine bind_congr fun r => ?_
        obtain ⟨⟨o, l⟩, n⟩ := r
        cases o <;> rfl
      have hRHS :
          (runFixed h (interact programs sk (noSignAdv adv) pk)
              (u0 + calls h (programs .keygen sk)) >>= fun x =>
              runFixed h
                (match x.1.1 with
                | some forgery => do
                    let forged ← liftM (checkForgery programs pk x.1.2 forgery)
                    pure (decide x.1.2.WithinLifetime && forged)
                | _ => pure false)
                x.2 >>= withinQ Q) =
            realKGen programs h sk K_pk (cutAtSign (adv pk)) []
              (u0 + calls h (programs .keygen sk)) := by
        unfold realKGen interact noSignAdv K_pk
        refine bind_congr fun r => ?_
        obtain ⟨⟨o, l⟩, n⟩ := r
        cases o <;> rfl
      refine (congrArg (fun m => Pr[= true | m]) hLHS).trans
        (Eq.trans ?_ (congrArg (fun m => Pr[= true | m]) hRHS).symm)
      refine realKGen_cutAtSign_prob programs h sk K_pk K Q (hsgn h sk) hQ ?_ ?_ (adv pk) [] _ ?_
      · intro x hx
        unfold K_pk
        rw [withinQ_prob, probEvent_eq_zero_iff]
        intro r hr hwin
        have hmono := runFixed_mono_cost h _ x.2 hr
        omega
      · intro log u
        unfold K_pk gameTailGen withinQ
        simp
      · exact le_trans (hkg h sk) (Nat.le_add_left _ u0)

/-- **Generic truncation theorem**: if both keygen and signing cost at least `K` hash calls, then
for any budget `Q < 2 * K`, the adversary's win probability within `Q` calls equals that of
`noSignAdv adv` (stopped at its first signing query). -/
theorem experiment_eq_noSignAdv_of {sizes : Sizes} (programs : Programs sizes) (K : Nat)
    (hkg : ∀ h sk, K ≤ calls h (programs .keygen sk))
    (hsgn : ∀ h sk msg, K ≤ calls h (programs .sign (sk, msg)))
    (adv : Adversary sizes) (Q : Nat) (hQ : Q < 2 * K) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment programs adv] =
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment programs (noSignAdv adv)] := by
  unfold experiment
  refine le_antisymm ?_ ?_
  · exact counted_event_le (game programs adv) (game programs (noSignAdv adv)) _ _ fun h =>
      (runFixed_game_eq_noSignAdv_of programs K hkg hsgn adv Q hQ h).le
  · exact counted_event_le (game programs (noSignAdv adv)) (game programs adv) _ _ fun h =>
      (runFixed_game_eq_noSignAdv_of programs K hkg hsgn adv Q hQ h).ge

/-- **Truncation theorem for `idealProgram`**: below `Q_MIN` hash calls, the winning event
probability of any adversary `adv` equals that of `noSignAdv adv`. -/
theorem experiment_eq_noSignAdv (adv : Adversary Sizes69) (Q : Nat) (hQ : Q < Q_MIN) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] =
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram (noSignAdv adv)] :=
  experiment_eq_noSignAdv_of idealProgram Q_KEYGEN
    calls_idealProgram_keygen_ge calls_idealProgram_sign_ge adv Q hQ

end ShrincsGolfCandidate.J6
