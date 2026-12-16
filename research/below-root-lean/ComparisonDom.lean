import ShrincsGolfCandidate.Match.Tapered.CodeWReplay

/-!
# Finite Query Domain Covering `strategies adv pk` (`ComparisonDom.lean`)

Imports ONLY `CodeWReplay` (zero heavy `Comparison*` imports), proving that for every
adversary `adv : Adversary sizes`, there exists a finite `D : Finset Query` satisfying
`Covers adv D`, `Full D`, and `ScriptInDom D s` for every `s ∈ support (strategies adv pk)`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_bind onlyQueries_pure onlyQueries_hQuery)
open ShrincsGolfCandidate.S2795.Security.Proj (mem_support_tab)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

attribute [local irreducible] encode decode packHT packFts
  ftsVerifyM ftsVerifyRoundsM walk HT.walkM HT.endsM HT.climbM HT.pathM
  HT.leafM HT.layerM HT.rootM HT.levelsM HT.verifyPath HT.verifyIdeal verifyIdeal
  Route.ofRank Route.index Route.sibling

noncomputable section

def ScriptInDom (D : Finset Query) : Script → Prop
  | .finish _ => True
  | .hash q k => q ∈ D ∧ ∀ a, ScriptInDom D (k a)
  | .sign _ k => ∀ s, ScriptInDom D (k s)

private theorem scriptInDom_mono {D1 D2 : Finset Query} (hsub : D1 ⊆ D2) {s : Script}
    (hs : ScriptInDom D1 s) : ScriptInDom D2 s := by
  induction s with
  | finish _ => trivial
  | hash q k ih => exact ⟨hsub hs.1, fun a => ih a (hs.2 a)⟩
  | sign m k ih => exact fun o => ih o (hs o)

private theorem oq_ask {D : Finset Query} (hfull : Full D) (b : Block) :
    OnlyQueries (· ∈ D) (ask b) :=
  (onlyQueries_hQuery (· ∈ D) (asQuery b)).mpr (hfull b)

private theorem oq_walk {D : Finset Query} (hfull : Full D) (s : Site) (n st : Nat) (x : Node) :
    OnlyQueries (· ∈ D) (walk ask s n st x) := by
  induction n generalizing st x with
  | zero => rw [walk]; exact onlyQueries_pure _ _
  | succ n ih => rw [walk]; exact onlyQueries_bind (oq_ask hfull _) fun _ => ih _ _

private theorem oq_ftsVerifyM {D : Finset Query} (hfull : Full D) (r : Route) (op : Opening) (oth : Node) :
    OnlyQueries (· ∈ D) (ftsVerifyM ask r op oth) := by
  have hr : ∀ k, OnlyQueries (· ∈ D) (ftsVerifyRoundsM ask r op k) := by
    intro k; induction k with
    | zero =>
      rw [ftsVerifyRoundsM]
      refine onlyQueries_bind ?_ fun _ => onlyQueries_bind ?_ fun _ => onlyQueries_pure _ _
      · exact oq_walk hfull _ _ _ _
      · exact oq_ask hfull _
    | succ k ih =>
      rw [ftsVerifyRoundsM]
      refine onlyQueries_bind ih fun _ =>
        onlyQueries_bind ?_ fun _ =>
        onlyQueries_bind ?_ fun _ =>
        onlyQueries_bind ?_ fun _ => onlyQueries_pure _ _
      · exact oq_walk hfull _ _ _ _
      · exact oq_walk hfull _ _ _ _
      · exact oq_ask hfull _
  rw [ftsVerifyM]
  exact onlyQueries_bind (hr 49) fun _ => onlyQueries_pure _ _

private theorem oq_htWalkM {D : Finset Query} (hfull : Full D) (p : Pos) (l ci : Nat)
    (es : List Node) (n st : Nat) (x : Node) : OnlyQueries (· ∈ D) (HT.walkM ask p l ci es n st x) := by
  induction n generalizing st x with
  | zero => rw [HT.walkM]; exact onlyQueries_pure _ _
  | succ n ih =>
    rw [HT.walkM]
    refine onlyQueries_bind ?_ fun _ => ih _ _
    exact oq_ask hfull _

private theorem oq_htEndsM {D : Finset Query} (hfull : Full D) (p : Pos) (s : HTFields)
    (l : Nat) (es : List Node) (ds : List Nat) (ci : Nat) : OnlyQueries (· ∈ D) (HT.endsM ask p s l es ds ci) := by
  induction ds generalizing ci with
  | nil => rw [HT.endsM]; exact onlyQueries_pure _ _
  | cons d ds ih =>
    rw [HT.endsM]
    refine onlyQueries_bind ?_ fun _ => onlyQueries_bind (ih _) fun _ => onlyQueries_pure _ _
    exact oq_htWalkM hfull _ _ _ _ _ _ _

private theorem oq_htClimbM {D : Finset Query} (hfull : Full D) (p : Pos) (s : HTFields)
    (l top n j i : Nat) (cur : Node) : OnlyQueries (· ∈ D) (HT.climbM ask p s l top n j i cur) := by
  induction n generalizing j i cur with
  | zero => rw [HT.climbM]; exact onlyQueries_pure _ _
  | succ n ih =>
    rw [HT.climbM]
    refine onlyQueries_bind ?_ fun _ => ih _ _ _
    exact oq_ask hfull _

private theorem oq_levelsM {D : Finset Query} (hfull : Full D) (pk : BitVec 128) (p : Pos)
    (s : HTFields) (ctr top : Nat) (ls : List Nat) (roots : Node × Node) :
    OnlyQueries (· ∈ D) (HT.levelsM ask pk p s ctr top ls roots) := by
  induction ls generalizing roots with
  | nil =>
    rw [HT.levelsM, HT.rootM]
    refine onlyQueries_bind (onlyQueries_bind ?_ fun _ => onlyQueries_pure _ _) fun _ => onlyQueries_pure _ _
    exact oq_ask hfull _
  | cons l ls ih =>
    rw [HT.levelsM]
    refine onlyQueries_bind ?_ fun r => ?_
    · rw [HT.layerM]
      refine onlyQueries_bind ?_ fun a => ?_
      · exact oq_ask hfull _
      · cases HT.decodeWord l a with
        | none => exact onlyQueries_pure _ _
        | some dsc =>
          rcases dsc with ⟨ds, cv⟩
          dsimp only
          cases HT.joinLeaf s l cv with
          | none => exact onlyQueries_pure _ _
          | some sib =>
            dsimp only
            refine onlyQueries_bind ?_ fun _ => onlyQueries_pure _ _
            rw [HT.pathM, HT.leafM]
            refine onlyQueries_bind ?_ fun _ => onlyQueries_bind ?_ fun _ => ?_
            · refine onlyQueries_bind ?_ fun _ => onlyQueries_bind ?_ fun _ => onlyQueries_bind ?_ fun _ => onlyQueries_pure _ _
              · exact oq_htEndsM hfull _ _ _ _ _ _
              · exact oq_htEndsM hfull _ _ _ _ _ _
              · exact oq_ask hfull _
            · exact oq_ask hfull _
            · exact oq_htClimbM hfull _ _ _ _ _ _ _ _
    · cases r with
      | none => exact onlyQueries_pure _ _
      | some pair => exact ih pair

private theorem oq_map {D : Finset Query} {α β : Type} (f : α → β) {oa : OracleComp HashSpec α}
    (h : OnlyQueries (· ∈ D) oa) : OnlyQueries (· ∈ D) (f <$> oa) := by
  rw [map_eq_bind_pure_comp]
  exact onlyQueries_bind h fun _ => onlyQueries_pure _ _

private theorem oq_withDigest {D : Finset Query} (raw : Option (Carry × Digest))
    (join : Carry → Option Nat) (valid : Pos → Bool)
    (k : Digest → Nat → OracleComp HashSpec Bool)
    (hk : ∀ d top, OnlyQueries (· ∈ D) (k d top)) :
    OnlyQueries (· ∈ D) (HT.withDigest raw join valid k) := by
  unfold HT.withDigest
  cases raw with
  | none => exact onlyQueries_pure _ _
  | some cd =>
    dsimp only
    cases join cd.1 with
    | none => exact onlyQueries_pure _ _
    | some top =>
      dsimp only
      by_cases hv : valid cd.2.1 = true
      · rw [if_pos hv]; exact hk cd.2 top
      · rw [if_neg hv]; exact onlyQueries_pure _ _

private theorem oq_verifyDigest {D : Finset Query} (hfull : Full D) (pk : PublicKey)
    (x : ParsedSig) (a : Answer) : OnlyQueries (· ∈ D) (HT.verifyDigest ask pk x a) :=
  oq_withDigest _ _ _ _ fun d top => by
    unfold HT.verifyPath
    refine onlyQueries_bind ?_ fun _ => ?_
    · exact oq_ftsVerifyM hfull _ _ _
    · exact oq_levelsM hfull _ _ _ _ _ _ _

private theorem oq_opt_match {D : Finset Query} (ox : Option ParsedSig)
    (k : ParsedSig → OracleComp HashSpec Bool)
    (hk : ∀ x, OnlyQueries (· ∈ D) (k x)) :
    OnlyQueries (· ∈ D) (match ox with | none => pure false | some x => k x) := by
  cases ox with
  | none => exact onlyQueries_pure _ _
  | some x => exact hk x

private theorem oq_verifyIdeal {D : Finset Query} (hfull : Full D) (pk : PublicKey)
    (msg : Message) (sig : Sig) : OnlyQueries (· ∈ D) (verifyIdeal pk msg sig) := by
  unfold verifyIdeal HT.verifyIdeal
  exact oq_opt_match (decode sig) _ fun x =>
    onlyQueries_bind (oq_ask hfull _) fun a => oq_verifyDigest hfull pk x a

private theorem oq_verifyF {D : Finset Query} (hfull : Full D) (pk : PublicKey) (w : Forgery sizes) :
    OnlyQueries (· ∈ D) (verifyF pk w) := by
  rw [verifyF, idealProgram]
  exact oq_map _ (oq_verifyIdeal hfull pk w.message w.signature)

private theorem finishCheck_inDom {D : Finset Query} (w : Forgery sizes)
    (oa : OracleComp HashSpec (Option Unit)) (h : OnlyQueries (· ∈ D) oa) :
    ScriptInDom D (finishCheck w oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih =>
    change ScriptInDom D (.hash q (fun a => finishCheck w (k a)))
    exact ⟨h.1, fun a => ih a (h.2 a)⟩

private theorem appendCheck_inDom {D : Finset Query} (hfull : Full D) {pk : PublicKey} {s : Script}
    (hs : ScriptInDom D s) :
    ScriptInDom D (appendCheck pk s) := by
  induction s with
  | finish v =>
    cases v with
    | none => trivial
    | some w => exact finishCheck_inDom w (verifyF pk w) (oq_verifyF hfull pk w)
  | hash q k ih => exact ⟨hs.1, fun a => ih a (hs.2 a)⟩
  | sign m k ih => exact fun o => ih o (hs o)

private theorem exists_scripts_dom (oa : OracleComp PlayerSpec OutputF) :
    ∃ D : Finset Query, ∀ s ∈ support (scripts oa), ScriptInDom D s := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure v =>
    refine ⟨∅, fun s hs => ?_⟩
    rw [scripts, OracleComp.construct_pure, support_pure, Set.mem_singleton_iff] at hs
    subst hs; trivial
  | query_bind q k ih =>
    rcases q with (n | q) | m
    · choose D hD using ih
      refine ⟨Finset.univ.biUnion D, fun s hs => ?_⟩
      change s ∈ support ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun x => scripts (k x)) at hs
      rw [mem_support_bind_iff] at hs
      obtain ⟨x, _, hx⟩ := hs
      exact scriptInDom_mono (fun u hu => Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hu⟩) (hD x s hx)
    · let FA : Fintype Answer := Fintype.ofFinite Answer
      choose D hD using ih
      refine ⟨insert q ((@Finset.univ Answer FA).biUnion D), fun s hs => ?_⟩
      change s ∈ support (Script.hash q <$> S2795.Security.Proj.tab (fun a => scripts (k a))) at hs
      rw [support_map, Set.mem_image] at hs
      obtain ⟨f, hf, rfl⟩ := hs
      exact ⟨Finset.mem_insert_self _ _, fun a =>
        scriptInDom_mono (fun u hu => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, @Finset.mem_univ Answer FA a, hu⟩))
          (hD a (f a) (mem_support_tab hf a))⟩
    · let FO : Fintype (Option Sig) := Fintype.ofFinite (Option Sig)
      choose D hD using ih
      refine ⟨(@Finset.univ (Option Sig) FO).biUnion D, fun s hs => ?_⟩
      change s ∈ support (Script.sign m <$> S2795.Security.Proj.tab (fun o => scripts (k o))) at hs
      rw [support_map, Set.mem_image] at hs
      obtain ⟨f, hf, rfl⟩ := hs
      exact fun o =>
        scriptInDom_mono (fun u hu => Finset.mem_biUnion.mpr ⟨o, @Finset.mem_univ (Option Sig) FO o, hu⟩)
          (hD o (f o) (mem_support_tab hf o))

theorem exists_full_script_domain (adv : Adversary sizes) :
    ∃ D : Finset Query, Covers adv D ∧ Full D ∧
      ∀ pk s, s ∈ support (strategies adv pk) → ScriptInDom D s := by
  classical
  let FP : Fintype PublicKey := Fintype.ofFinite PublicKey
  obtain ⟨D0, hcov0, hfull0⟩ := full_domain adv
  choose Dpk hDpk using fun pk => exists_scripts_dom (adv pk)
  let D : Finset Query := D0 ∪ (@Finset.univ PublicKey FP).biUnion Dpk
  have h0D : D0 ⊆ D := Finset.subset_union_left
  have hfullD : Full D := fun b => h0D (hfull0 b)
  refine ⟨D, fun sk => (hcov0 sk).trans h0D, hfullD, ?_⟩
  intro pk s hs
  rw [strategies, support_map, Set.mem_image] at hs
  obtain ⟨s0, hs0, rfl⟩ := hs
  refine appendCheck_inDom hfullD (scriptInDom_mono ?_ (hDpk pk s0 hs0))
  intro u hu
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨pk, @Finset.mem_univ PublicKey FP pk, hu⟩)

end

#print axioms exists_full_script_domain

end ShrincsGolfCandidate.Match.Tapered.Comparison
