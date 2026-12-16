import ComparisonLazy
import ComparisonDom

/-!
# Polymorphic Lazy Simulator & Shadow Coupling (`ComparisonSim.lean`)

Abstract simulation lemmas parameterized over `(spec : IdealSpec)` and `(O : LazyOracle spec)`
so that neither the elaborator nor the kernel ever unfolds `plantIdealSpec` or `plantLazyOracle`
inside inductive proofs over `Script`:
- `toLScript`, `toLScript_inDom`
- `lazyTranslate`, `lazyTranslate_sim`
- `lazyTranslate_eq_translate_of_noBad`
- `realRun_eq_shadow`
- `address_none_of_tag_ne3`, `firstPair_mem_pool`
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2795.Security.Proj (mem_support_tab)
open ShrincsGolfCandidate.S2795.Eager (TInv etouch etouch_props ehqLookup ehqLookup_props
  esignLookup esignLookup_props erun)
open Bgs4.Ext2899.R97 (Adv)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000
set_option exponentiation.threshold 2048

attribute [local irreducible] reconstitute reply attemptM treeShape leafList srchCap encode decode

noncomputable section

private theorem cache_cons {h : Hash} {cache : List (Query × Answer)} {q : Query} {ans : Answer}
    (hcache : ∀ q' a', cache.lookup q' = some a' → h q' = a') (hhq : h q = ans) :
    ∀ q' a', ((q, ans) :: cache).lookup q' = some a' → h q' = a' := by
  intro q' a' hl
  by_cases he : q' = q
  · subst he; simp [List.lookup] at hl; rw [← hl]; exact hhq
  · simp [List.lookup, beq_false_of_ne he] at hl; exact hcache q' a' hl

def toLScript (a : Message → Answer) (v : Values)
    (P : Bgs4.Ext2899.R97.Prm Counter Digest) (f : Fibers) : Script → LScript OutputF
  | .finish out => .finish out
  | .hash q k =>
    (address q).elim
      (.hash q fun ans => toLScript a v P f (k ans))
      (fun pt => .hmsg (toLScript a v P f (k (f (pt, v pt)))))
  | .sign m k =>
    let cd := (firstPair a v P m).map fun y => (counterNonce y.1, y.2)
    .sign cd fun sig => toLScript a v P f (k sig)

theorem toLScript_inDom {D : Finset Query} (a : Message → Answer) (v : Values)
    (P : Bgs4.Ext2899.R97.Prm Counter Digest) (f : Fibers) {p : Script} (hp : ScriptInDom D p) :
    InDom D (toLScript a v P f p) := by
  induction p with
  | finish _ => trivial
  | hash q k ih =>
    unfold toLScript
    cases address q with
    | none => exact ⟨hp.1, fun ans => ih ans (hp.2 ans)⟩
    | some pt => exact ih _ (hp.2 _)
  | sign m k ih => exact fun sig => ih sig (hp sig)

def lazyTranslate (spec : IdealSpec) (O : LazyOracle spec) (ic : IdealTab) (gH : Hash) (f : Fibers) :
    Script → List (Query × Answer) → List Digest → Adv Counter Message Digest
  | .finish out, _, _ =>
    match out with
    | none => .done
    | some w => .hq (lastPoint w).1 (lastPoint w).2 (fun _ => .done)
  | .hash q k, cache, sd =>
    (address q).elim
      (match cache.lookup q with
       | some ans => .other (lazyTranslate spec O ic gH f (k ans) cache sd)
       | none =>
         let ans := lazyAns spec O.srchAns ic gH cache sd q
         .other (lazyTranslate spec O ic gH f (k ans) ((q, ans) :: cache) sd))
      (fun pt => .hq pt.1 pt.2 fun d => lazyTranslate spec O ic gH f (k (f (pt, d))) cache sd)
  | .sign m k, cache, sd =>
    .sign m fun cd =>
      let sd' := match cd with | none => sd | some (_, d) => d :: sd
      let sig := cd.bind fun y => O.replyOpt ic (counterNonce y.1) y.2
      lazyTranslate spec O ic gH f (k sig) cache sd'

theorem lazyTranslate_sim (spec : IdealSpec) (O : LazyOracle spec)
    (a : Message → Answer) (v : Values)
    (P : Bgs4.Ext2899.R97.Prm Counter Digest) (ic : IdealTab) (gH : Hash) (f : Fibers)
    (p : Script) (rem srem : Nat) (cache : List (Query × Answer)) (sd : List Digest) (core : CoreD)
    (hinv : TInv P (startCounter ∘ a) v core) (hsd : ∀ d ∈ sd, d ∈ core.sd) :
    let y := erun P (startCounter ∘ a) v (lazyTranslate spec O ic gH f p cache sd) rem srem core
    let lz := lazyRun spec O ic gH (toLScript a v P f p) cache sd rem srem
    y.2 = lz.2.2.1 ∧ ∀ d ∈ lz.2.1, d ∈ y.1.sd := by
  dsimp only
  induction p generalizing rem srem cache sd core with
  | finish out =>
    cases out with
    | none =>
      rw [lazyTranslate, toLScript, lazyRun]
      cases rem <;> exact ⟨rfl, hsd⟩
    | some w =>
      rw [lazyTranslate, toLScript, lazyRun]
      cases rem with
      | zero => exact ⟨rfl, hsd⟩
      | succ rem =>
        dsimp only [erun]
        obtain ⟨hi1, ht1, hg1, _⟩ := etouch_props P (lastPoint w).2 (startCounter ∘ a) v core hinv
        obtain ⟨_, _, hg2, _, _⟩ := ehqLookup_props hi1 (lastPoint w).1 (lastPoint w).2 ht1
        cases rem <;> exact ⟨rfl, fun d hd => hg2.sd d (hg1.sd d (hsd d hd))⟩
  | hash q k ih =>
    rw [lazyTranslate, toLScript]
    cases rem with
    | zero =>
      cases address q with
      | none =>
        dsimp only [Option.elim_none, lazyRun]
        cases cache.lookup q <;> exact ⟨rfl, hsd⟩
      | some pt =>
        dsimp only [Option.elim_some, lazyRun]
        exact ⟨rfl, hsd⟩
    | succ rem =>
      cases address q with
      | none =>
        dsimp only [Option.elim_none]
        rw [lazyRun]
        cases hlk : cache.lookup q with
        | some ans =>
          dsimp only [erun]
          obtain ⟨h1, h2⟩ := ih ans rem srem cache sd core hinv hsd
          exact ⟨by omega, h2⟩
        | none =>
          dsimp only [erun]
          obtain ⟨h1, h2⟩ := ih (lazyAns spec O.srchAns ic gH cache sd q) rem srem
            ((q, lazyAns spec O.srchAns ic gH cache sd q) :: cache) sd core hinv hsd
          exact ⟨by omega, h2⟩
      | some pt =>
        dsimp only [Option.elim_some, erun]
        rw [lazyRun]
        obtain ⟨hi1, ht1, hg1, _⟩ := etouch_props P pt.2 (startCounter ∘ a) v core hinv
        obtain ⟨he, hi2, hg2, _, _⟩ := ehqLookup_props hi1 pt.1 pt.2 ht1
        rw [he]
        exact ih (f (pt, v pt)) rem srem cache sd _ hi2 (fun d hd => hg2.sd d (hg1.sd d (hsd d hd)))
  | sign m k ih =>
    rw [lazyTranslate, toLScript]
    cases rem with
    | zero => exact ⟨rfl, hsd⟩
    | succ rem =>
      cases srem with
      | zero => exact ⟨rfl, hsd⟩
      | succ srem =>
        dsimp only [erun]
        rw [lazyRun.eq_def]
        dsimp only
        obtain ⟨hi1, ht1, hg1, _⟩ := etouch_props P m (startCounter ∘ a) v core hinv
        obtain ⟨_, hi2, hg2, _, hs⟩ := esignLookup_props hi1 m ht1
        have hrs := read_sign a v P m hinv
        rw [hrs] at hs ⊢
        cases hfp : firstPair a v P m with
        | none =>
          dsimp only
          exact ih none rem srem cache sd _ hi2 (fun d hd => hg2.sd d (hg1.sd d (hsd d hd)))
        | some xd =>
          rcases xd with ⟨x, d0⟩
          dsimp only
          refine ih (O.replyOpt ic (counterNonce x) d0) rem srem cache (d0 :: sd) _ hi2 ?_
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact (hs x d hfp).2
          · exact hg2.sd d (hg1.sd d (hsd d hd))

theorem lazyTranslate_eq_translate_of_noBad (spec : IdealSpec) (O : LazyOracle spec)
    {ω : Ω} {gH h : Hash} {u : Contest.Top}
    (hA : AgreesAll spec O ω.1 ω.2.2 gH h)
    (a : Message → Answer) (v : Values) (P : Bgs4.Ext2899.R97.Prm Counter Digest) (f : Fibers)
    (hrec : ∀ m, tableSign h u a v ω.1 P m =
      (firstPair a v P m).bind fun y => O.replyOpt ω.2.2 (counterNonce y.1) y.2)
    (p : Script) (rem srem : Nat) (cache : List (Query × Answer)) (sd : List Digest) (core : CoreD)
    (hinv : TInv P (startCounter ∘ a) v core)
    (hcache : ∀ q ans, cache.lookup q = some ans → h q = ans)
    (hnoBad : ¬ lazyBad spec O ω gH (toLScript a v P f p) cache sd rem srem) :
    erun P (startCounter ∘ a) v (lazyTranslate spec O ω.2.2 gH f p cache sd) rem srem core =
    erun P (startCounter ∘ a) v (translate h u f ω.1 p) rem srem core := by
  induction p generalizing rem srem cache sd core with
  | finish out =>
    cases out with
    | none => rw [lazyTranslate, translate]
    | some w => rw [lazyTranslate, translate]
  | hash q k ih =>
    rw [lazyTranslate, translate]
    rw [toLScript] at hnoBad
    cases rem with
    | zero =>
      cases address q with
      | none =>
        dsimp only [Option.elim_none]
        cases cache.lookup q <;> rfl
      | some _ =>
        dsimp only [Option.elim_some]; rfl
    | succ rem =>
      cases haddr : address q with
      | none =>
        rw [haddr] at hnoBad
        dsimp only [Option.elim_none] at hnoBad ⊢
        rw [lazyBad] at hnoBad
        cases hlk : cache.lookup q with
        | some ans =>
          rw [hlk] at hnoBad
          dsimp only [erun] at hnoBad ⊢
          rw [hcache q ans hlk]
          exact congrArg (fun x => (x.1, x.2 + 1)) (ih ans rem srem cache sd core hinv hcache hnoBad)
        | none =>
          rw [hlk] at hnoBad
          dsimp only [erun, lazyAns] at hnoBad ⊢
          rw [hlk]
          dsimp only
          cases hex1 : exposed1Ans spec O.srchAns sd ω.2.2 q with
          | some ans =>
            rw [hex1] at hnoBad
            dsimp only at hnoBad ⊢
            have hhq : h q = ans := hA.agrees_exposed1 sd q ans hex1
            rw [hhq]
            exact congrArg (fun x => (x.1, x.2 + 1))
              (ih ans rem srem ((q, ans) :: cache) sd core hinv (cache_cons hcache hhq) hnoBad)
          | none =>
            rw [hex1] at hnoBad
            dsimp only at hnoBad ⊢
            cases hpc : postCtrAns spec sd ω.2.2 q with
            | some ans =>
              rw [hpc] at hnoBad
              dsimp only at hnoBad ⊢
              have hhq : h q = ans := hA.agrees_postCtr sd q ans hpc
              rw [hhq]
              exact congrArg (fun x => (x.1, x.2 + 1))
                (ih ans rem srem ((q, ans) :: cache) sd core hinv (cache_cons hcache hhq)
                  (fun x => hnoBad (Or.inr x)))
            | none =>
              rw [hpc] at hnoBad
              dsimp only at hnoBad ⊢
              have hnoE : ¬ EarlyBad spec sd q ω :=
                fun x => hnoBad (Or.inl (Or.inl x))
              have hhq : h q = gH q := hA.agrees_unplanted sd q hex1 hpc
                (fun x => hnoE (Or.inr (Or.inl x))) (fun x => hnoE (Or.inr (Or.inr (Or.inl x))))
              rw [hhq]
              exact congrArg (fun x => (x.1, x.2 + 1))
                (ih (gH q) rem srem ((q, gH q) :: cache) sd core hinv (cache_cons hcache hhq)
                  (fun x => hnoBad (Or.inr x)))
      | some pt =>
        rw [haddr] at hnoBad
        dsimp only [Option.elim_some, erun] at hnoBad ⊢
        rw [lazyBad] at hnoBad
        obtain ⟨hi1, ht1, _, _⟩ := etouch_props P pt.2 (startCounter ∘ a) v core hinv
        obtain ⟨he, hi2, _, _, _⟩ := ehqLookup_props hi1 pt.1 pt.2 ht1
        rw [he]
        exact ih (f (pt, v pt)) rem srem cache sd _ hi2 hcache hnoBad
  | sign m k ih =>
    rw [lazyTranslate, translate]
    rw [toLScript] at hnoBad
    cases rem with
    | zero => rfl
    | succ rem =>
      cases srem with
      | zero => rfl
      | succ srem =>
        dsimp only [erun] at hnoBad ⊢
        rw [lazyBad.eq_def] at hnoBad
        dsimp only at hnoBad
        obtain ⟨hi1, ht1, _, _⟩ := etouch_props P m (startCounter ∘ a) v core hinv
        obtain ⟨_, hi2, _, _, _⟩ := esignLookup_props hi1 m ht1
        rw [read_sign a v P m hinv]
        have hrecm : reconstitute h u ω.1 (firstPair a v P m) =
            (firstPair a v P m).bind fun y => O.replyOpt ω.2.2 (counterNonce y.1) y.2 := hrec m
        rw [hrecm]
        cases hfp : firstPair a v P m with
        | none =>
          rw [hfp] at hnoBad; dsimp only at hnoBad ⊢
          exact ih none rem srem cache sd _ hi2 hcache hnoBad
        | some xd =>
          rcases xd with ⟨x, d0⟩
          rw [hfp] at hnoBad; dsimp only at hnoBad ⊢
          exact ih (O.replyOpt ω.2.2 (counterNonce x) d0) rem srem cache (d0 :: sd) _ hi2 hcache hnoBad

theorem realRun_eq_shadow (spec : IdealSpec) (O : LazyOracle spec)
    {seed : Seed} {ic : IdealTab} {h : Hash} {u : Contest.Top}
    (a : Message → Answer) (v : Values) (P : Bgs4.Ext2899.R97.Prm Counter Digest) (f : Fibers)
    (hrec : ∀ m, tableSign h u a v seed P m =
      (firstPair a v P m).bind fun y => O.replyOpt ic (counterNonce y.1) y.2)
    (p : Script) (rem srem : Nat) (sd : List Digest) (l : Log) (u0 : Nat)
    (hsd : ∀ d, d ∈ sd ↔ d ∈ digests a v P l) :
    let rl := realRun spec O ic h (toLScript a v P f p) sd rem srem
    let z := shadow h u a f v seed P p l u0
    rl.2.2 = others (base h f v) (tableSign h u a v seed P) p rem srem ∧
    (z.used < u0 + rem → z.log.length ≤ l.length + srem →
      ∀ d, d ∈ rl.2.1 ↔ d ∈ digests a v P z.log) := by
  dsimp only
  induction p generalizing rem srem sd l u0 with
  | finish out =>
    exact ⟨rfl, fun _ _ => hsd⟩
  | hash q k ih =>
    rw [toLScript]
    cases rem with
    | zero =>
      refine ⟨?_, fun hlt => ?_⟩
      · dsimp only [realRun, others]
        cases address q <;> rfl
      · have hm := (trace_mono (base h f v) (tableSign h u a v seed P) (k (base h f v q)) l (u0 + 1)).1
        unfold shadow trace at hlt; omega
    | succ rem =>
      cases haddr : address q with
      | none =>
        have hbq : base h f v q = h q := base_none h f v haddr
        dsimp only [Option.elim_none, realRun]
        rw [other_hash, haddr, Option.elim_none, hbq]
        obtain ⟨h1, h2⟩ := ih (h q) rem srem sd l (u0 + 1) hsd
        refine ⟨congrArg (List.cons q) h1, fun hlt hlog => ?_⟩
        unfold shadow at h2 hlt hlog ⊢; rw [trace, hbq] at hlt hlog ⊢
        exact h2 (by omega) hlog
      | some pt =>
        have hbq : base h f v q = f (pt, v pt) := by
          rw [← (address_iff q pt).mp haddr, base_at]; rfl
        dsimp only [Option.elim_some, realRun]
        rw [other_hash, haddr, Option.elim_some, hbq]
        obtain ⟨h1, h2⟩ := ih (f (pt, v pt)) rem srem sd l (u0 + 1) hsd
        refine ⟨h1, fun hlt hlog => ?_⟩
        unfold shadow at h2 hlt hlog ⊢; rw [trace, hbq] at hlt hlog ⊢
        exact h2 (by omega) hlog
  | sign m k ih =>
    rw [toLScript]
    have hts := hrec m
    cases rem with
    | zero =>
      refine ⟨rfl, fun hlt => ?_⟩
      have hm := (trace_mono (base h f v) (tableSign h u a v seed P) (k (tableSign h u a v seed P m))
        (l ++ [⟨m, tableSign h u a v seed P m⟩]) (u0 + 1)).1
      unfold shadow trace at hlt; omega
    | succ rem =>
      cases srem with
      | zero =>
        refine ⟨rfl, fun _ hlog => ?_⟩
        have hm := (trace_mono (base h f v) (tableSign h u a v seed P) (k (tableSign h u a v seed P m))
          (l ++ [⟨m, tableSign h u a v seed P m⟩]) (u0 + 1)).2
        simp only [List.length_append, List.length_singleton] at hm
        unfold shadow trace at hlog; omega
      | succ srem =>
        dsimp only [realRun]
        rw [other_sign]
        have hsig_eq : ((firstPair a v P m).map fun y => (counterNonce y.1, y.2)).bind
            (fun y => O.replyOpt ic y.1 y.2) = tableSign h u a v seed P m := by
          rw [hts]; cases firstPair a v P m <;> rfl
        rw [hsig_eq]
        let sd' := match (firstPair a v P m).map fun y => (counterNonce y.1, y.2) with
          | none => sd | some (_, d) => d :: sd
        have hsd' : ∀ d, d ∈ sd' ↔ d ∈ digests a v P (l ++ [⟨m, tableSign h u a v seed P m⟩]) := by
          intro d
          cases hfp : firstPair a v P m with
          | none =>
            simp only [sd', hfp, Option.map_none, hsd, digests, List.filterMap_append,
              List.filterMap_cons, List.filterMap_nil, List.mem_append, List.not_mem_nil, or_false]
          | some xd =>
            rcases xd with ⟨x, d0⟩
            simp only [sd', hfp, Option.map_some, List.mem_cons, hsd, digests, List.filterMap_append,
              List.filterMap_cons, List.filterMap_nil, List.mem_append, List.not_mem_nil, false_or, or_comm]
        obtain ⟨h1, h2⟩ := ih (tableSign h u a v seed P m) rem srem sd'
          (l ++ [⟨m, tableSign h u a v seed P m⟩]) (u0 + 1) hsd'
        refine ⟨h1, fun hlt hlog => ?_⟩
        unfold shadow at h2 hlt hlog ⊢; rw [trace] at hlt hlog ⊢
        refine h2 (by omega) ?_
        simp only [List.length_append, List.length_singleton]; omega

theorem address_none_of_tag_ne3 {q : Query} (h : q.2.toNat % 256 ≠ 3) :
    address q = none := by
  cases haddr : address q with
  | none => rfl
  | some pt =>
    have hq := (address_iff q pt).mp haddr
    have h3 : q.2.toNat % 256 = 3 := by rw [← hq, messageAddr]; exact Budget.msg_tag _ _
    exact absurd h3 h

theorem firstPair_mem_pool {A : Finset Pos} {tgt : Pos → Carry}
    {a : Message → Answer} {v : Values} {P : Bgs4.Ext2899.R97.Prm Counter Digest}
    (hv : v ∈ support (valueDraw A tgt)) {m : Message} {x : Counter} {d : Digest}
    (hfp : firstPair a v P m = some (x, d)) : d.1 ∈ A := by
  have hvd : v (x, m) = some d := by
    have hs := (walk_spec P m (startCounter (a m)) v P.T 0 (fun _ => none) (fun _ _ h => by cases h) (x, d)).mp hfp
    exact hs.choose_spec.2.2.2.1
  have hmem := mem_support_tab hv (x, m)
  rw [support_map, Set.mem_image] at hmem
  obtain ⟨ans, _, hans⟩ := hmem
  exact ((filter_some tgt ans d).mp (hans.trans hvd)).2

end

#print axioms toLScript_inDom
#print axioms lazyTranslate_sim
#print axioms lazyTranslate_eq_translate_of_noBad
#print axioms realRun_eq_shadow
#print axioms address_none_of_tag_ne3
#print axioms firstPair_mem_pool

end ShrincsGolfCandidate.Match.Tapered.Comparison
