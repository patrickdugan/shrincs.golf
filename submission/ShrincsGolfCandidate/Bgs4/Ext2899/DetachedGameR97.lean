import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.QueryTracking.WriterCost
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.EvalDist.Expectation
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic

/-!
# EXT-10 · Scheme-independent `ProbComp` base for the abstract R97 chain (`R97ProbBase.lean`)

EXT-3's abstract chain `DetachedGameR97 → BlindGameR97 → BlindGameR97Inv → BlindBoundMaxForm`
imported `VariableTapeCore`, hence `BlindGameBase` (Wave D's blind game §1–§5a on the 2,925 B
`Scheme`, `Circuit`, `BgsOccupancy`). An audit of every identifier it uses shows that it needs
exactly two scheme-independent `ProbComp` lemmas from that file:
`evalSPMF_bind_left` and `evalSPMF_bind_const_of_probFailure_zero`.
They are copied here verbatim (proofs unchanged), in a fresh namespace, so that the abstract chain
compiles on the 2,899 B core (EXT-6) without the stale Wave D `Circuit`/`BgsOccupancy`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase

open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

theorem evalSPMF_bind_left {α β : Type} {m1 m2 : ProbComp α}
    (h : 𝒮[m1] = 𝒮[m2]) (k : α → ProbComp β) :
    𝒮[m1 >>= k] = 𝒮[m2 >>= k] := by
  simp only [evalSPMF_bind, h]

theorem evalSPMF_bind_const_of_probFailure_zero {α β : Type}
    (m : ProbComp α) (hm : Pr[⊥ | m] = 0) (k : ProbComp β) :
    𝒮[m >>= fun _ => k] = 𝒮[k] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, ENNReal.tsum_mul_right, tsum_probOutput_eq_sub, hm, tsub_zero, one_mul]

end ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase

/-!
# EXT-3 · The per-point 97-bit-`R` `H_msg` game (`DetachedGameR97.lean`)

An abstract, fully adaptive model of the `H_msg` part of the detached game at 97-bit `R`
(`REDTEAM_VERDICT.md` §RT3, Part C), parameterized so that the blind game of
`BlindGameR97.lean` is the **same program** with a different source for digests.

Model (`Prm`):
* `H_msg` answers are abstracted to their decoded content `Option D` (rejected / accepted with a
  digest). A fresh answer is `acc` (acceptance bit) followed, when accepted, by `dist` (the digest).
  For the concrete scheme `D = GoodDigest`, `dist = sampleGoodDigest`, and `acc` is the
  acceptance bit of a uniform 256-bit answer under `decodeHMsg`; the residual fiber is independent
  of everything (`decodeHMsgEquiv`), so an adversary that sees the full answer is a mixture.
* Message `m` has a secret start `R₀(m) ← r0Dist` and searches `line R₀ i`, `i < T`.
* The honest search prefix of `m` is sampled **at first touch** of `m` (its first `H_msg` query or
  its signing): rejected prefix points are cached, the first accepted point becomes `hidden x`.
  Against the eager random-oracle table (`FiniteTable.shared_eager`) reading these entries early is
  the same game; it makes "is this query the honest point of `m`?" a lookup.
* An adversary query at the hidden honest point of an unsigned message is an **early hit**: its
  digest is drawn from the early stream (`popOr eRest`), the message state becomes
  `earlyHit x g k`, and `(x, m, g)` is appended to the early log.
* Signing `m` at a hidden point draws the digest from the base stream (`popOr bRest`); at an
  early-hit point it re-uses the early digest. No bad event is raised either way.
* `other` queries stand for every non-`H_msg` query; each raises `otherBad` with probability
  `Pr[= true | oth]` (the per-tag cost `c` of the concrete potential).

With both streams empty, `popOr` draws fresh digests and the run **is** the detached game
`detGame`. The bad event `detBad` is the detached `finalBad` restricted to `H_msg`: some
adversary-seen accepted answer that is not the honest signature point is covered by the signed
digests, or an `other` query hit.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97

open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

set_option maxRecDepth 8192

/-! ### 1. Parameters, adversaries, state -/

/-- Model parameters. -/
structure Prm (G D : Type) where
  line : G → Nat → G
  T : Nat
  r0Dist : ProbComp G
  acc : ProbComp Bool
  dist : ProbComp D
  oth : ProbComp Bool

/-- Adaptive adversaries: `H_msg` queries (seeing the decoded answer), signing queries (seeing
    `(R_acc, digest)` or failure), and abstract `other` queries. Randomized adversaries are mixtures. -/
inductive Adv (G Msg D : Type) where
  | done : Adv G Msg D
  | hq (r : G) (m : Msg) (k : Option D → Adv G Msg D) : Adv G Msg D
  | sign (m : Msg) (k : Option (G × D) → Adv G Msg D) : Adv G Msg D
  | other (k : Adv G Msg D) : Adv G Msg D

/-- Per-message state. `k` in `earlyHit`/`signedEarly` is the index in the early log/stream. -/
inductive MState (G D : Type) where
  | untouched : MState G D
  | noHon : MState G D
  | hidden (x : G) : MState G D
  | earlyHit (x : G) (g : D) (k : Nat) : MState G D
  | signedFresh (x : G) (g : D) : MState G D
  | signedEarly (x : G) (g : D) (k : Nat) : MState G D

/-- The honest point of a message state, if any. -/
def MState.hon {G D : Type} : MState G D → Option G
  | .hidden x => some x
  | .earlyHit x _ _ => some x
  | .signedFresh x _ => some x
  | .signedEarly x _ _ => some x
  | _ => none

/-- The digest already attached to the honest point, if any. -/
def MState.dig {G D : Type} : MState G D → Option D
  | .earlyHit _ g _ => some g
  | .signedFresh _ g => some g
  | .signedEarly _ g _ => some g
  | _ => none

/-- Everything except the two streams (the observable part of a run). -/
structure Core (G Msg D : Type) where
  cache : G × Msg → Option (Option D)
  mst : Msg → MState G D
  sd : List D
  basePops : List D
  tag3 : List (G × Msg × D)
  early : List (G × Msg × D)
  otherBad : Bool

/-- Full state: the core and the unconsumed rests of the base and early streams. -/
structure St (G Msg D : Type) where
  core : Core G Msg D
  bRest : List D
  eRest : List D

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

def emptyCore : Core G Msg D :=
  { cache := fun _ => none, mst := fun _ => .untouched, sd := [], basePops := [], tag3 := [],
    early := [], otherBad := false }

def initSt (base0 early0 : List D) : St G Msg D := ⟨emptyCore, base0, early0⟩

/-! ### 2. Streams -/

/-- An iid list of `n` draws from `dist` (the generic `sampleTape`). -/
def sampleList (dist : ProbComp D) : Nat → ProbComp (List D)
  | 0 => pure []
  | n + 1 => do
      let x ← dist
      let xs ← sampleList dist n
      pure (x :: xs)

/-- Pop the head of a stream, or draw fresh when the stream is exhausted. -/
def popOr (dist : ProbComp D) : List D → ProbComp (D × List D)
  | g :: r => pure (g, r)
  | [] => dist >>= fun g => pure (g, [])

/-! ### 3. Steps -/

/-- Sample the honest search prefix of `m` from `R₀`: walk the line, cache rejected points,
    stop at the first accepted point (returned, not cached: its status lives in `mst`). -/
def walk (P : Prm G D) (m : Msg) (r0 : G) :
    Nat → Nat → (G × Msg → Option (Option D)) → ProbComp (Option G × (G × Msg → Option (Option D)))
  | 0, _, cache => pure (none, cache)
  | n + 1, i, cache =>
      match cache (P.line r0 i, m) with
      | some _ => walk P m r0 n (i + 1) cache
      | none => P.acc >>= fun b =>
          if b then pure (some (P.line r0 i), cache)
          else walk P m r0 n (i + 1) (Function.update cache (P.line r0 i, m) (some none))

/-- First touch of `m`: draw `R₀(m)` and sample its honest prefix. -/
def touch (P : Prm G D) (m : Msg) (c : Core G Msg D) : ProbComp (Core G Msg D) :=
  match c.mst m with
  | .untouched => P.r0Dist >>= fun r0 => walk P m r0 P.T 0 c.cache >>= fun w =>
      pure { c with cache := w.2,
                    mst := Function.update c.mst m (match w.1 with | none => .noHon | some x => .hidden x) }
  | _ => pure c

/-- Stream-free part of an `H_msg` query: either finished, or an early hit awaiting its digest. -/
inductive HqPre (G Msg D : Type) where
  | fin (a : Option D) (c : Core G Msg D) : HqPre G Msg D
  | early (x : G) (c : Core G Msg D) : HqPre G Msg D

def hqLookup (P : Prm G D) (r : G) (m : Msg) (c : Core G Msg D) : ProbComp (HqPre G Msg D) :=
  match c.mst m with
  | .hidden x =>
      if r = x then pure (.early x c) else hqFresh
  | .earlyHit x g _ => if r = x then pure (.fin (some g) c) else hqFresh
  | .signedFresh x g => if r = x then pure (.fin (some g) c) else hqFresh
  | .signedEarly x g _ => if r = x then pure (.fin (some g) c) else hqFresh
  | _ => hqFresh
where
  hqFresh : ProbComp (HqPre G Msg D) :=
    match c.cache (r, m) with
    | some a => pure (.fin a c)
    | none => P.acc >>= fun b =>
        if b then P.dist >>= fun g =>
          pure (.fin (some g) { c with cache := Function.update c.cache (r, m) (some (some g)),
                                       tag3 := (r, m, g) :: c.tag3 })
        else pure (.fin none { c with cache := Function.update c.cache (r, m) (some none) })

def hqPre (P : Prm G D) (r : G) (m : Msg) (c : Core G Msg D) : ProbComp (HqPre G Msg D) :=
  touch P m c >>= hqLookup P r m

/-- Record an early hit with digest `g` at the honest point `x` of `m`. -/
def earlyUpd (m : Msg) (x : G) (g : D) (c : Core G Msg D) : Core G Msg D :=
  { c with mst := Function.update c.mst m (.earlyHit x g c.early.length),
           early := c.early ++ [(x, m, g)] }

/-- An `H_msg` query. Only the early-hit branch touches a stream (one early pop). -/
def hqStep (P : Prm G D) (r : G) (m : Msg) (s : St G Msg D) : ProbComp (Option D × St G Msg D) :=
  hqPre P r m s.core >>= fun pre =>
    match pre with
    | .fin a c => pure (a, ⟨c, s.bRest, s.eRest⟩)
    | .early x c => popOr P.dist s.eRest >>= fun p =>
        pure (some p.1, ⟨earlyUpd m x p.1 c, s.bRest, p.2⟩)

/-- Stream-free part of a signing query. -/
inductive SgPre (G Msg D : Type) where
  | fin (a : Option (G × D)) (c : Core G Msg D) : SgPre G Msg D
  | fresh (x : G) (c : Core G Msg D) : SgPre G Msg D

def signLookup (m : Msg) (c : Core G Msg D) : SgPre G Msg D :=
  match c.mst m with
  | .hidden x => .fresh x c
  | .earlyHit x g k =>
      .fin (some (x, g)) { c with mst := Function.update c.mst m (.signedEarly x g k), sd := g :: c.sd }
  | .signedFresh x g => .fin (some (x, g)) c
  | .signedEarly x g _ => .fin (some (x, g)) c
  | _ => .fin none c

def sgPre (P : Prm G D) (m : Msg) (c : Core G Msg D) : ProbComp (SgPre G Msg D) :=
  touch P m c >>= fun c1 => pure (signLookup m c1)

/-- Sign at a hidden (fresh) honest point with base digest `g`. -/
def freshUpd (m : Msg) (x : G) (g : D) (c : Core G Msg D) : Core G Msg D :=
  { c with mst := Function.update c.mst m (.signedFresh x g), sd := g :: c.sd,
           basePops := g :: c.basePops }

/-- A signing query. Only the fresh branch touches a stream (one base pop). -/
def signStep (P : Prm G D) (m : Msg) (s : St G Msg D) : ProbComp (Option (G × D) × St G Msg D) :=
  sgPre P m s.core >>= fun pre =>
    match pre with
    | .fin a c => pure (a, ⟨c, s.bRest, s.eRest⟩)
    | .fresh x c => popOr P.dist s.bRest >>= fun p =>
        pure (some (x, p.1), ⟨freshUpd m x p.1 c, p.2, s.eRest⟩)

/-- A non-`H_msg` query: raises `otherBad` with probability `Pr[= true | oth]`. -/
def otherStep (P : Prm G D) (s : St G Msg D) : ProbComp (St G Msg D) :=
  P.oth >>= fun b => pure ⟨{ s.core with otherBad := s.core.otherBad || b }, s.bRest, s.eRest⟩

/-- Run an adversary with total budget `rem` (every query costs 1) and signing budget `srem`. -/
def run (P : Prm G D) : Adv G Msg D → Nat → Nat → St G Msg D → ProbComp (St G Msg D)
  | .done, _, _, s => pure s
  | .hq r m k, rem, srem, s =>
      match rem with
      | 0 => pure s
      | rem' + 1 => hqStep P r m s >>= fun p => run P (k p.1) rem' srem p.2
  | .sign m k, rem, srem, s =>
      match rem, srem with
      | rem' + 1, srem' + 1 => signStep P m s >>= fun p => run P (k p.1) rem' srem' p.2
      | _, _ => pure s
  | .other k, rem, srem, s =>
      match rem with
      | 0 => pure s
      | rem' + 1 => otherStep P s >>= fun s' => run P k rem' srem s'

/-! ### 4. The detached game and its bad event -/

/-- All adversary-seen accepted `H_msg` answers: fresh (`tag3`) and early hits. -/
def advSeen (c : Core G Msg D) : List (G × Msg × D) := c.tag3 ++ c.early

/-- Whether `(r, m, g)` is the honest signature point of a signed message (an allowed answer). -/
def isHonestSig (c : Core G Msg D) (r : G) (m : Msg) (g : D) : Prop :=
  ∃ k, c.mst m = .signedEarly r g k ∨ c.mst m = .signedFresh r g

/-- The detached bad event: an `other` hit, or an adversary-seen accepted answer that is not an
    honest signature point and is covered by the signed digests. -/
def detBad (covered : List D → D → Prop) (c : Core G Msg D) : Prop :=
  c.otherBad = true ∨ ∃ e ∈ advSeen c, ¬ isHonestSig c e.1 e.2.1 e.2.2 ∧ covered c.sd e.2.2

/-- The detached game: both streams empty, so every digest is a fresh `dist` draw. -/
def detGame (P : Prm G D) (adv : Adv G Msg D) (Q L : Nat) : ProbComp (Core G Msg D) :=
  run P adv Q L (initSt [] []) >>= fun s => pure s.core

/-! ### 5. Basic structural lemmas -/

/-- `touch` changes only `cache` and `mst`. -/
theorem touch_support (P : Prm G D) (m : Msg) (c : Core G Msg D) :
    ∀ c1 ∈ support (touch P m c),
      c1.sd = c.sd ∧ c1.basePops = c.basePops ∧ c1.tag3 = c.tag3 ∧ c1.early = c.early ∧
      c1.otherBad = c.otherBad ∧
      (∀ m', m' ≠ m → c1.mst m' = c.mst m') ∧
      (c.mst m ≠ .untouched → c1 = c) ∧
      (c.mst m = .untouched → c1.mst m = .noHon ∨ ∃ x, c1.mst m = .hidden x) := by
  intro c1 hc1
  unfold touch at hc1
  cases hm : c.mst m with
  | untouched =>
    rw [hm] at hc1
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hc1
    obtain ⟨r0, _, w, _, rfl⟩ := hc1
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro m' hne; simp [Function.update, hne]
    · intro h; exact absurd rfl h
    · intro _
      cases w.1 with
      | none => left; simp
      | some x => right; exact ⟨x, by simp⟩
  | noHon =>
    rw [hm] at hc1; simp only [support_pure, Set.mem_singleton_iff] at hc1; subst hc1
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun h => by cases h⟩
  | hidden x =>
    rw [hm] at hc1; simp only [support_pure, Set.mem_singleton_iff] at hc1; subst hc1
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun h => by cases h⟩
  | earlyHit x g k =>
    rw [hm] at hc1; simp only [support_pure, Set.mem_singleton_iff] at hc1; subst hc1
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun h => by cases h⟩
  | signedFresh x g =>
    rw [hm] at hc1; simp only [support_pure, Set.mem_singleton_iff] at hc1; subst hc1
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun h => by cases h⟩
  | signedEarly x g k =>
    rw [hm] at hc1; simp only [support_pure, Set.mem_singleton_iff] at hc1; subst hc1
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun h => by cases h⟩

end ShrincsGolfCandidate.Bgs4.Ext2899.R97
