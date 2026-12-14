import ShrincsGolfCandidate.Match.RedBillDet1
import ShrincsGolfCandidate.Match.SparseProof
import ShrincsGolfCandidate.Match.RedPkKFloor
import ShrincsGolfCandidate.Match.RedBillDet10

section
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

end

/-!
# Task J6, Deliverables 3 & 4: Small-query security bound and drop-in `ideal_secure66_j6` (`J6Sec.lean`)

When an adversary makes no signing queries (`noSignAdv adv`), every state reached in the detached
game `detExp Q (noSignAdv adv)` has empty signed transcript (`st.sigs = []`, hence `st.sd = []`),
at most `Q` recorded checks (`st.checks.length ≤ Q`), and empty digest list `ch.1 = []` on every
recorded check `ch ∈ st.checks`.

From those invariants:
1. `HWin` is impossible (`not_hwin_of_sigs_nil`, via `CodeW.not_covered_empty`).
2. Every check's surcharge vanishes (`surcharge_nil : surcharge [] = 0`), so `J8.Shared.strikes_le` bounds
   `Pr[Struck ∨ HWin | detExp Q (noSignAdv adv)] ≤ Q * cE`.
3. Combining `experiment_eq_noSignAdv`, `real_le_det`, and a short rational inequality (since
   `cE * 2^127 = (2^59 + 135) / (135 * 2^52) ≈ 0.94815 < 1` and `Q ≥ Q_KEYGEN = 380,688`) yields
   `security_below_two_keygen` for `Q_KEYGEN ≤ Q < Q_MIN` without touching `det_bill`, `keyCost`,
   or any window tables.
4. `ideal_secure66_j6` (and `ideal_secure66_j6_of_bill` / `ideal_secure66_j6_winBill94`) drops into
   `RedBillDet10.ideal_secure66`, calling `security_below_keygen` for `Q < Q_KEYGEN`,
   `security_below_two_keygen` for `Q_KEYGEN ≤ Q < Q_MIN`, and `bill_wide` only for
   `Q_MIN ≤ Q ≤ 2 ^ 127`.
-/

namespace ShrincsGolfCandidate.J6

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.PkJ (detRun_pure detRun_coin detRun_hash_zero detRun_hash)
open ShrincsGolfCandidate.S2769.Security (cE covL keyCost FailLaw IsKey alive Q_KEYGEN Q_MIN ofQ
  ofQ_add ofQ_mul ofQ_mono ofQ_nat ofQ_pow_inv HalfBad RootBad histAt)
open ShrincsGolfCandidate.S2795.Red (BIAS)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)
open scoped ENNReal

/-! ### 1. Empty-signature lemmas (`covL`, `HalfBad`, `RootBad`, `surcharge`, `HWin`) -/

theorem histAt_nil (p : HTPos) : histAt [] p = ∅ := by
  ext c; simp [histAt]

theorem not_covL_nil (g : GoodDigest) : ¬ covL [] g := by
  unfold covL
  rw [histAt_nil]
  exact CodeW.not_covered_empty

theorem not_knownRev_empty (U : Nat) : ∀ k o, ¬ CodeW.knownRev U ∅ k o
  | 0, _, ⟨_, h, _⟩ => h
  | _ + 1, _, .inl ⟨_, h, _⟩ => h
  | k + 1, _, .inr h => not_knownRev_empty U k _ (h 0 (Nat.two_pow_pos _))

theorem not_halfKnown_empty (U o b : Nat) : ¬ CodeW.halfKnown U ∅ o b := by
  intro h
  have h0 := h 0 (by omega)
  have hemp : {c ∈ (∅ : Set CodeW.Choice) | CodeW.owner U c 0 ≠ o} = ∅ := by
    ext c; simp
  rw [hemp] at h0
  exact not_knownRev_empty U _ _ h0

theorem not_halfBad_nil : ¬ HalfBad [] := by
  rintro ⟨p, o, _, b, _, h⟩
  rw [histAt_nil] at h
  exact not_halfKnown_empty _ _ _ h

theorem not_rootBad_nil : ¬ RootBad [] := by
  rintro ⟨p, o, _, h⟩
  rw [histAt_nil] at h
  exact not_halfKnown_empty _ _ _ (h 0 (by omega))

theorem surcharge_nil : surcharge [] = 0 := by
  unfold surcharge
  rw [if_neg not_halfBad_nil, if_neg not_rootBad_nil, add_zero]

theorem not_hwin_of_sigs_nil {w : Plant} {raw : CtrTab} {st : DetSt} (hs : st.sigs = []) :
    ¬ HWin w raw st := by
  rintro ⟨_, _, g, _, _, hcov, _⟩
  have hsd : st.sd = [] := by simp [DetSt.sd, digests, hs]
  rw [hsd] at hcov
  exact not_covL_nil g hcov

/-! ### 2. Detached-game invariants when the adversary makes no signing queries -/

theorem record_noSign_inv (W : CWords) {st : DetSt} (hs : st.sigs = [])
    (hc : ∀ ch ∈ st.checks, ch.1 = []) (q : Query) (y : BitVec 256) :
    (st.record W q y).sigs = [] ∧
      (∀ ch ∈ (st.record W q y).checks, ch.1 = []) ∧
      (st.record W q y).checks.length ≤ st.checks.length + 1 := by
  unfold DetSt.record
  split
  · exact ⟨hs, hc, Nat.le_succ _⟩
  · split_ifs
    · exact ⟨hs, hc, Nat.le_succ _⟩
    · refine ⟨hs, fun ch hch => ?_, le_rfl⟩
      rcases List.mem_cons.1 hch with rfl | hmem
      · simp [DetSt.sd, digests, hs]
      · exact hc ch hmem

theorem detCall_noSign_inv (w : Plant) (raw : CtrTab) {st : DetSt} (hs : st.sigs = [])
    (hc : ∀ ch ∈ st.checks, ch.1 = []) (q : Query) (c : QueryCache HashSpec)
    {z : (BitVec 256 × DetSt) × QueryCache HashSpec}
    (hz : z ∈ support ((simulateQ shared (detCall w raw st q)).run c)) :
    z.1.2.sigs = [] ∧
      (∀ ch ∈ z.1.2.checks, ch.1 = []) ∧
      z.1.2.checks.length ≤ st.checks.length + 1 := by
  unfold detCall at hz
  split at hz
  · rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs, hc, Nat.le_succ _⟩
  · rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨u, _, hz'⟩ := hz
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    subst hz'
    exact record_noSign_inv (wordsOf w.sr raw) hs hc q u.1

theorem detRun_noSign_inv (w : Plant) (pm : MsgTab) (raw : CtrTab) {α : Type}
    (p : OracleComp (World + SigningSpec Sizes69) α) (hp : NoSign p) :
    ∀ (rem srem : Nat) (st : DetSt) (c : QueryCache HashSpec),
      st.sigs = [] → (∀ ch ∈ st.checks, ch.1 = []) →
      ∀ z ∈ support ((simulateQ shared (detRun w pm raw p rem srem st)).run c),
        z.1.2.sigs = [] ∧
          (∀ ch ∈ z.1.2.checks, ch.1 = []) ∧
          z.1.2.checks.length ≤ st.checks.length + rem := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro rem srem st c hs hc z hz
      rw [detRun_pure, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hs, hc, Nat.le_add_right _ _⟩
  | query_bind q k ih =>
      intro rem srem st c hs hc z hz
      rcases q with (coin | q) | m
      · rw [detRun_coin, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
        obtain ⟨u, _, hz'⟩ := hz
        exact ih u.1 (hp u.1) rem srem st u.2 hs hc z hz'
      · cases rem with
        | zero =>
            rw [detRun_hash_zero, simulateQ_pure, StateT.run_pure, support_pure,
              Set.mem_singleton_iff] at hz
            subst hz
            exact ⟨hs, hc, le_rfl⟩
        | succ rem =>
            rw [detRun_hash, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
            obtain ⟨u, hu, hz'⟩ := hz
            obtain ⟨hs1, hc1, hlen1⟩ := detCall_noSign_inv w raw hs hc q c hu
            obtain ⟨hs2, hc2, hlen2⟩ := ih u.1.1 (hp u.1.1) rem srem u.1.2 u.2 hs1 hc1 z hz'
            exact ⟨hs2, hc2, by omega⟩
      · exact False.elim hp

theorem detExp_noSign_inv (adv : Adversary Sizes69) (Q : Nat)
    {x : Plant × CtrTab × DetSt} (hx : x ∈ support (detExp Q (noSignAdv adv))) :
    x.2.2.sigs = [] ∧ (∀ ch ∈ x.2.2.checks, ch.1 = []) ∧ x.2.2.checks.length ≤ Q := by
  unfold detExp at hx
  rw [mem_support_bind_iff] at hx; obtain ⟨w, _, hx⟩ := hx
  rw [mem_support_bind_iff] at hx; obtain ⟨pm, _, hx⟩ := hx
  rw [mem_support_bind_iff] at hx; obtain ⟨raw, _, hx⟩ := hx
  rw [mem_support_bind_iff] at hx; obtain ⟨st, hst, hx⟩ := hx
  rw [support_pure, Set.mem_singleton_iff] at hx
  subst hx
  unfold detGame at hst
  rw [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, support_map] at hst
  obtain ⟨z, hz, rfl⟩ := hst
  have hinv := detRun_noSign_inv w pm raw (withVerify (noSignAdv adv) w.pk)
    (noSign_withVerify adv w.pk) Q ShrincsGolf.LIFETIME ⟨[], [], []⟩ ∅
    rfl (fun _ h => (List.not_mem_nil h).elim) z hz
  simpa using hinv

/-! ### 3. Deliverable 3: Small-query security bound (`Q_KEYGEN ≤ Q < Q_MIN`) -/

/-- For any adversary truncated at its first signing query, the full strike union with `HWin` in `detExp Q`
has probability at most `Q * cE`. -/
theorem prob_struck_or_hwin_noSign_le (adv : Adversary Sizes69) (Q : Nat) :
    Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ Red.SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | detExp Q (noSignAdv adv)] ≤
      (Q : ℝ≥0∞) * cE := by
  have hdrop :
      Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ Red.SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | detExp Q (noSignAdv adv)] ≤
        Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ Red.SynHit x.1 x.2.2.checks) | detExp Q (noSignAdv adv)] :=
    probEvent_mono fun x hx hor =>
      hor.elim id fun hh => False.elim (not_hwin_of_sigs_nil (detExp_noSign_inv adv Q hx).1 hh)
  refine hdrop.trans ((J8.Shared.strikes_le (noSignAdv adv) Q).trans ?_)
  have hpt :
      ∀ x ∈ support (detExp Q (noSignAdv adv)),
        (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum ≤ (Q : ℝ≥0∞) * cE := by
    intro x hx
    obtain ⟨_, hch, hlen⟩ := detExp_noSign_inv adv Q hx
    have hsum :
        (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum ≤
          (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).length • cE := by
      refine List.sum_le_card_nsmul _ cE fun y hy => ?_
      obtain ⟨ch, hmem, rfl⟩ := List.mem_map.1 hy
      rw [hch ch hmem, surcharge_nil, mul_zero, add_zero]
    refine hsum.trans ?_
    rw [List.length_map, nsmul_eq_mul]
    exact mul_le_mul' (by exact_mod_cast hlen) le_rfl
  refine (expectedValue_mono_of_support hpt).trans ?_
  rw [expectedValue_def, ENNReal.tsum_mul_right]
  exact (mul_le_mul' tsum_probOutput_le_one le_rfl).trans (one_mul _).le

set_option exponentiation.threshold 1000 in
/-- Rational numeric check for the no-signature regime: `BIAS * cE` leaves > 5% headroom below
`2^-127`, while the additive loss `BIAS * (33/10 * 2^-130) + 2^-128` is below `2^-127`, so
amortizing it over `Q ≥ Q_KEYGEN = 380,688` stays well below `2^-127`. -/
theorem noSign_num :
    (0 : ℚ) ≤ Match2769.c ∧
      (1 + 1 / 2 ^ 80 : ℚ) * Match2769.c +
        ((1 + 1 / 2 ^ 80 : ℚ) * (33 / 10 / 2 ^ 130) + 1 / 2 ^ 128) / (Q_KEYGEN : Nat) ≤
        1 / 2 ^ 127 := by
  norm_num [Match2769.c, Match2769.A, Q_KEYGEN]

private theorem rat_amort_le {q k b c a1 a2 r : ℚ}
    (hq : 0 ≤ q) (hk : 0 < k) (hkq : k ≤ q) (hb : 0 ≤ b) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hr : b * c + (b * a1 + a2) / k ≤ r) :
    b * (q * c + a1) + a2 ≤ q * r := by
  have he : 0 ≤ b * a1 + a2 := add_nonneg (mul_nonneg hb ha1) ha2
  have hamort : b * a1 + a2 ≤ q * ((b * a1 + a2) / k) := by
    rw [mul_div_assoc', le_div_iff₀ hk, mul_comm]
    exact mul_le_mul_of_nonneg_right hkq he
  have h1 : b * (q * c + a1) + a2 = q * (b * c) + (b * a1 + a2) := by
    rw [mul_add, add_assoc, mul_left_comm]
  have h2 : q * (b * c) + (b * a1 + a2) ≤ q * (b * c) + q * ((b * a1 + a2) / k) :=
    add_le_add le_rfl hamort
  have h3 : q * (b * c) + q * ((b * a1 + a2) / k) = q * (b * c + (b * a1 + a2) / k) :=
    (mul_add q _ _).symm
  have h4 : q * (b * c + (b * a1 + a2) / k) ≤ q * r :=
    mul_le_mul_of_nonneg_left hr hq
  rw [h1]
  exact h2.trans (h3.le.trans h4)

/-- Combining the `Q * cE` struck-check bill with the `real_le_det` multiplicative bias and
additive losses stays below `Q / 2^127` for all `Q ≥ Q_KEYGEN`. -/
theorem noSign_arith_le {Q : Nat} (h1 : Q_KEYGEN ≤ Q) :
    BIAS * ((Q : ℝ≥0∞) * cE + ofQ (33 / 10 / 2 ^ 130)) + ofQ (1 / 2 ^ 128) ≤
      (Q : ℝ≥0∞) / 2 ^ 127 := by
  obtain ⟨hc0, hrate⟩ := noSign_num
  have hB : BIAS = ofQ (1 + 1 / 2 ^ 80) := by
    change 1 + ofQ (1 / 2 ^ 80) = _
    rw [show (1 : ℝ≥0∞) = ofQ 1 by simp [ofQ], ← ofQ_add (by norm_num) (by positivity)]
  have hcE : cE = ofQ Match2769.c := rfl
  have hQ0 : (0 : ℚ) ≤ Q := Nat.cast_nonneg Q
  have hQmin_pos : (0 : ℚ) < (Q_KEYGEN : Nat) := Nat.cast_pos.mpr (Nat.zero_lt_succ _)
  have hQmin_le : ((Q_KEYGEN : Nat) : ℚ) ≤ Q := by exact_mod_cast h1
  have hb0 : (0 : ℚ) ≤ 1 + 1 / 2 ^ 80 := by positivity
  have hQc0 : (0 : ℚ) ≤ (Q : ℚ) * Match2769.c := mul_nonneg hQ0 hc0
  have h33 : (0 : ℚ) ≤ 33 / 10 / 2 ^ 130 := by positivity
  have h128 : (0 : ℚ) ≤ 1 / 2 ^ 128 := by positivity
  have hrat := rat_amort_le hQ0 hQmin_pos hQmin_le hb0 h33 h128 hrate
  rw [hB, hcE, ← ofQ_nat Q, ← ofQ_mul hQ0, ← ofQ_add hQc0 h33,
    ← ofQ_mul hb0, ← ofQ_add (mul_nonneg hb0 (add_nonneg hQc0 h33)) h128]
  refine (ofQ_mono hrat).trans (le_of_eq ?_)
  rw [ofQ_mul hQ0, ofQ_nat, ofQ_pow_inv 127, div_eq_mul_inv]

/-- Any adversary truncated at its first signing query has forgery probability at most
`Q / 2 ^ 127` for every budget `Q ≥ Q_KEYGEN`. -/
theorem security_noSignAdv (adv : Adversary Sizes69) (Q : Nat) (h1 : Q_KEYGEN ≤ Q) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram (noSignAdv adv)] ≤
      (Q : ℝ≥0∞) / 2 ^ 127 := by
  refine (real_le_det (noSignAdv adv) Q).trans ?_
  refine (add_le_add
    (mul_le_mul' le_rfl (add_le_add (prob_struck_or_hwin_noSign_le adv Q) le_rfl))
    le_rfl).trans ?_
  exact noSign_arith_le h1

/-- **Deliverable 3 (small-query theorem)**: for any adversary `adv` and any budget
`Q_KEYGEN ≤ Q < Q_MIN`, the adversary cannot complete any signing query within `Q` calls, so its
forgery probability is at most `Q / 2 ^ 127`. -/
theorem security_below_two_keygen (adv : Adversary Sizes69) (Q : Nat)
    (h1 : Q_KEYGEN ≤ Q) (h2 : Q < Q_MIN) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      (Q : ℝ≥0∞) / 2 ^ 127 := by
  rw [experiment_eq_noSignAdv adv Q h2]
  exact security_noSignAdv adv Q h1

/-! ### 4. Deliverable 4: Drop-in `ideal_secure66_j6` requiring the bill only for `Q ≥ Q_MIN` -/

/-- The window-bill hypothesis (`KeyW.Security.WinBill94`) weakened so that it is only required
for budgets `Q_MIN ≤ Q ≤ 2 ^ 127`. -/
def WinBill2Min : Prop :=
  ∀ (_H : KeyW.Security.TableFacts) {Env : Type} (σ : ProbComp Env)
    (fails : Env → Set (Fin 4 × Nat))
    (P : Env → Prm ShrincsGolfCandidate.S2769.Security.Salt GoodDigest)
    (A : Env → Adv ShrincsGolfCandidate.S2769.Security.Salt Message GoodDigest)
    (_hF : FailLaw σ fails) (_hP : ∀ e, IsKey (alive (fails e)) (P e))
    {Q : Nat} (_h1 : Q_MIN ≤ Q) (_h2 : Q ≤ 2 ^ 127),
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) +
      ofQ (1 / 2 ^ 127) ≤ (Q : ℝ≥0∞) / 2 ^ 127

/-- The exact `bill_wide` obligation restricted to budgets `Q_MIN ≤ Q ≤ 2 ^ 127`. -/
def BillWide2Min : Prop :=
  ∀ {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat))
    (P : Env → Prm ShrincsGolfCandidate.S2769.Security.Salt GoodDigest)
    (A : Env → Adv ShrincsGolfCandidate.S2769.Security.Salt Message GoodDigest)
    (_hF : FailLaw σ fails) (_hP : ∀ e, IsKey (alive (fails e)) (P e))
    {Q : Nat} (_h1 : Q_MIN ≤ Q) (_h2 : Q ≤ 2 ^ 127),
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) +
      ofQ LOSS ≤ (Q : ℝ≥0∞) / 2 ^ 127

theorem bill_wide_j6 (hW : WinBill2Min) : BillWide2Min :=
  fun {_Env} σ fails P A hF hP {_Q} h1 h2 =>
    hW S2769.Security.tableFacts σ fails P A hF hP h1 h2

theorem winBill2Min_of_winBill94 (hW : KeyW.Security.WinBill94) : WinBill2Min :=
  fun H {_Env} σ fails P A hF hP {_Q} h1 h2 => hW H σ fails P A hF hP ((by decide : Q_KEYGEN ≤ Q_MIN).trans h1) h2

theorem billWide2Min_of_winBill94 (hW : KeyW.Security.WinBill94) : BillWide2Min :=
  fun {_Env} σ fails P A hF hP {_Q} h1 h2 => bill_wide hW σ fails P A hF hP ((by decide : Q_KEYGEN ≤ Q_MIN).trans h1) h2

/-- Core drop-in variant of `RedBillDet10.ideal_secure66` parameterized directly by
`BillWide2Min`:
* `Q < Q_KEYGEN`: `security_below_keygen` (probability `0`),
* `Q_KEYGEN ≤ Q < Q_MIN`: `security_below_two_keygen` (no signing query possible),
* `Q_MIN ≤ Q ≤ 2 ^ 127`: `reduction69` + `BillWide2Min`,
* `Q > 2 ^ 127`: trivial (`Pr ≤ 1 ≤ Q / 2^127`). -/
theorem ideal_secure66_j6_of_bill (hB : BillWide2Min) :
    IdealSecure (sizes := Sizes69) idealProgram := by
  intro adv Q _
  by_cases h1 : Q < Q_KEYGEN
  · rw [security_below_keygen adv Q h1]; exact bot_le
  by_cases h2 : Q < Q_MIN
  · exact security_below_two_keygen adv Q (Nat.le_of_not_lt h1) h2
  by_cases h3 : Q ≤ 2 ^ 127
  · obtain ⟨Env, σ, fails, P, A, hF, hP, hle⟩ := reduction69 adv Q h3
    exact hle.trans (hB σ fails P A hF hP (Nat.le_of_not_lt h2) h3)
  · refine probEvent_le_one.trans ?_
    rw [show SECURITY_BITS = 127 from rfl,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast (Nat.lt_of_not_le h3).le

/-- **Deliverable 4 (drop-in variant of `ideal_secure66`)**: identical to
`RedBillDet10.ideal_secure66`, except the window-bill hypothesis `WinBill2Min` is only needed for
`Q_MIN ≤ Q ≤ 2 ^ 127`. -/
theorem ideal_secure66_j6 (hW : WinBill2Min) :
    IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure66_j6_of_bill (bill_wide_j6 hW)

/-- Backwards-compatible corollary taking the existing `KeyW.Security.WinBill94` and invoking
`bill_wide` only on `Q_MIN ≤ Q ≤ 2 ^ 127`. -/
theorem ideal_secure66_j6_winBill94 (hW : KeyW.Security.WinBill94) :
    IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure66_j6_of_bill (billWide2Min_of_winBill94 hW)

end ShrincsGolfCandidate.J6
