import WordMass
import CodeWLowerSplit

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open S2795.Red (asked asked_bind asked_hQuery asked_pure)
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ftsRoundsM ftsVerifyRoundsM ftsSignM walk Route.index
  Route.sibling wire address base decode known makeTopM

variable (h : Hash) (seed : Seed) (t : Contest.Top) (adv : Adversary sizes) (n : ℕ)
  (a : Message → Answer) (f : Fibers) (v : Values) (P : Bgs4.Ext2899.R97.Prm Counter Digest)
namespace Ring
variable (r : Route)
open Bgs4.Security.WaveD.Kernel (fr fr_le_fr)
open S2795.Red (card_range_mul_filter card_true probEvent_uniform_toNat toNat_extract)
open Bgs4.Ext2899.R97 (ev_const ev_const_mul)
open Bgs4.Security.WaveD.Kernel (fr_add fr_ne_top)

open HT (wordBlock layerM pathM decodeWord joinLeaf)
attribute [local irreducible] HT.pathM HT.layerM HT.parent HT.step HT.leafM HT.wordBlock
theorem leaf_carry {l : ℕ} (hl : l < 4) {y : Answer} {ds : List ℕ} {c : ℕ}
    (hw : decodeWord l y = some (ds,c)) {s : HTFields} {sib : Node}
    (hj : joinLeaf s l c = some sib) :
    sib.toNat % CT l = c ∧ sib.toNat / CT l = HT.rem0 s l := by
  have ht : 0 < CT l := by interval_cases l <;> decide
  have hc : c < CT l := by
    simp only [decodeWord] at hw
    split_ifs at hw
    rw [← (Prod.mk.inj (Option.some.inj hw)).2]
    exact Nat.mod_lt _ ht
  simp only [joinLeaf] at hj
  split at hj
  · rename_i hlt
    rw [← Option.some.inj hj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (hlt.trans_le (by decide))]
    constructor
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
    · rw [Nat.add_comm,Nat.add_mul_div_right _ _ ht,Nat.div_eq_of_lt hc,Nat.zero_add]
  · cases hj

theorem layer_sources {p : Pos} {s : HTFields} {ctr top l : ℕ} (hl : l < 4)
    {roots pair : Node × Node} (he : evalWithAnswerFn h (layerM ask p s ctr top l roots) = some pair) :
    ∃ (ds : List ℕ) (sib : Node),
      decodeWord l (h (asQuery (wordBlock p l ctr roots))) = some (ds,sib.toNat % CT l) ∧
      sib.toNat / CT l = HT.rem0 s l ∧
      evalWithAnswerFn h (pathM ask p s l top ds sib) = pair := by
  rw [layerM,evalWithAnswerFn_bind,ask,S2795.Scheme.evalWithAnswerFn_hQuery] at he
  split at he
  · rw [evalWithAnswerFn_pure] at he
    cases he
  · rename_i ds c hw
    split at he
    · rw [evalWithAnswerFn_pure] at he
      cases he
    · rename_i sib hj
      rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at he
      obtain ⟨hc,hr⟩ := leaf_carry hl hw hj
      exact ⟨ds,sib,by rwa [hc],hr,Option.some.inj he⟩

/-- The sibling uniquely fixes the carry even if the HT fields are
chosen after the answer. The word and sibling alone are fixed. -/
theorem one_layer_word {l : ℕ} (hl : l < 4) (ds : List ℕ) (sib : Node) :
    Pr[fun y => ∃ (s : HTFields) (c : ℕ), decodeWord l y = some (ds,c) ∧
      joinLeaf s l c = some sib | ($ᵗ Answer : ProbComp Answer)] ≤ rate := by
  refine (probEvent_mono ?_).trans ((one_word hl (sib.toNat % CT l) ds).trans ?_)
  · rintro a _ ⟨s,c,hw,hj⟩
    rw [(leaf_carry hl hw hj).1]
    exact hw
  · rw [rate_frac]
    exact fr_le_fr (by decide) (by decide) (by decide)

end Ring
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
