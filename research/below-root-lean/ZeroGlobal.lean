import ZeroChoice

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open Classical
set_option Elab.async false
set_option maxHeartbeats 110000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Route.ofRank Route.index Route.sibling known fieldValue chainValue packFts ftsSignM ftsRoundsM ftsVerifyRoundsM walk

namespace ZeroMerge
variable {S : Set Route}


open GateC.Renewal Bgs4.Ext2899.R97
variable {A : Finset Pos}

theorem heavy_sublist {xs ys : List Digest} (h : xs.Sublist ys) (he : heavy xs) :
    heavy ys := by
  obtain ⟨z,hz⟩ := he
  exact ⟨z,hz.trans (List.Sublist.length_le (List.Sublist.filter _ h))⟩

theorem any_sublist_cost (ha : A.Nonempty) (hc : lamW_den ≤ A.card) :
    Pr[fun ys => ∃ xs : List Digest, xs.Sublist ys ∧ heavy xs |
      sampleList (liveDraw ha) lamM_num] ≤ tierFrac 35 (10^39) := by
  refine le_trans (probEvent_mono ?_) (heavy_cost ha hc)
  rintro ys _ ⟨xs,hsub,hh⟩
  exact heavy_sublist hsub hh

variable (h : Hash) (seed : Seed) (t : Contest.Top) (adv : Adversary sizes) (n : ℕ)
  (a : Message → Answer) (f : Fibers) (v : Values) (P : Bgs4.Ext2899.R97.Prm Counter Digest)
open S2795.Red (asked)
attribute [local irreducible] tableSign base address decode wire

theorem missing_or_heavy {p : Script} (hp : p ∈ support (strategies adv (rootPK h t)))
    (hm : MissingCut h t a f v seed P n p) :
    let z := shadow h t a f v seed P p [] 0
    ∃ w x c d, z.out = some w ∧ CheckedPath (base h f v) (rootPK h t) w x c d ∧
      v (lastPoint w) = some d ∧
      (heavy (digests a v P z.log) ∨ ∃ i < 50, ∃ u : Block,
        asQuery u ∈ externalQueries h t a f v seed P p n LIFETIME ∧
        asQuery u ∈ asked h (ftsRead d.route (genuine h seed d.route)) ∧
        Consumes d.route i (fieldValue x.2.1 i) (asQuery u) ∧
        HiddenSource h seed (digests a v P z.log) d i (fieldValue x.2.1 i) ∧
        Downstream h a v P z.log d.route i (fieldValue x.2.1 i) ∧
        ∃ (q : Query) (F : Answer → Node), fieldValue x.2.1 i = F (h q) ∧
          (∀ g, Pr[fun y => F y = g | ($ᵗ Answer : ProbComp Answer)] ≤ fieldFee d.route i) ∧
          savedFee u = fieldFee d.route i) := by
  let z := shadow h t a f v seed P p [] 0
  obtain ⟨hw,w,x,c,d,ho,hk,_,hv,hx,hmiss⟩ := hm
  refine ⟨w,x,c,d,ho,hk,hv,?_⟩
  rcases select_heavy _ d hmiss with hs|⟨i,hi,hu,hn⟩
  · exact Or.inl hs
  right
  have hfield : fieldValue x.2.1 i = chainValue seed (Contest.run h) d.route i := by
    rw [hx]
    exact field_value seed (Contest.run h) d.route i hi
  have hs : HiddenSource h seed (digests a v P z.log) d i (fieldValue x.2.1 i) := by
    rw [hfield]
    exact missing_source h seed _ d i hi hu
  obtain ⟨q,hq,hc⟩ := field_read h d.route x.2.1 i hi
  have hex := fts_probe h seed t adv n a f v P hp hw ho hk hq
  rw [hx] at hq
  obtain ⟨u,rfl,hfee⟩ := funded d.route hi hc
  obtain ⟨site,F,hy,he⟩ := priced_source h seed _ _ _ _ hs
  refine ⟨i,hi,u,hex,hq,hc,hs,?_,site,F,hy,he,hfee.resolve_right hn⟩
  have con : Consistent (tableSign h t a v seed P) z.log :=
    trace_consistent (base h f v) _ p [] 0 (by simp [Consistent])
  intro e he' sig hs'
  obtain ⟨g,hg,y,hy',hg'⟩ := signed_fields h t a v seed P z.log con e he' sig hs'
  refine ⟨g,hg,y,hy',?_⟩
  intro j hj hsame
  have hlt := missing_depth hu hg hsame
  refine ⟨hlt,?_⟩
  rw [hg' j hj,hfield]
  exact (forward_chain seed (Contest.run h) hj hsame.symm hlt.le).symm

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
