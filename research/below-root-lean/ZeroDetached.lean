import ZeroStreams

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open Classical
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Route.ofRank Route.index Route.sibling known

namespace ZeroMerge
variable {S : Set Route}


open GateC.Renewal Bgs4.Ext2899.R97
open S2795.Cen (ev_const ev_mul ev_sum)
variable {A : Finset Pos}
set_option exponentiation.threshold 8192

open S2795 (EARLY_CAP)
open S2795.Cost (tail_cap_le_r97 detGame_eq_detGameO)
variable (P : Prm Counter Digest) (a : Adv Counter Message Digest) (Q L N : ℕ)

variable (ha : A.Nonempty) (target : Pos → Carry) (other : ProbComp Bool)

theorem det_split :
    Pr[fun c => dense c.sd | detGame P a Q L] ≤
      Pr[dense | sampleList P.dist (L+N)] +
      Pr[fun c => N < c.early.length | detGame P a Q L] := by
  refine le_trans ?_ (add_le_add (capped_cost P a Q L N) le_rfl)
  refine le_trans (probEvent_mono ?_) (probEvent_or_le _ _ _)
  intro c _ hc
  exact or_iff_not_imp_right.mpr fun hn => ⟨hc,le_of_not_gt hn⟩

noncomputable def tapeBill := tierFrac 35 (10^39) + ENNReal.ofReal (Real.exp (-255))

theorem det_dense (hc : lamW_den ≤ A.card) (hq : Q ≤ 2^127) :
    Pr[fun c => dense c.sd | detGame (det ha target other) a Q LIFETIME] ≤ tapeBill := by
  refine (det_split _ _ _ _ EARLY_CAP).trans (add_le_add ?_ ?_)
  · rw [det_length]
    exact (probEvent_mono (mx:=sampleList (liveDraw ha) lamM_num)
      (fun xs _ h => heavy_sublist (List.dedup_sublist xs) h)).trans (heavy_cost ha hc)
  · obtain ⟨hm,hf,_,hr⟩ := det_early ha target other a Q LIFETIME hq
    exact tail_cap_le_r97 hm hf hr

theorem dense_law (hc : lamW_den ≤ A.card) (hq : Q ≤ 2^127) :
    (expectedValue salts fun r => expectedValue (valueDraw A target) fun v =>
      unitCost (dense (S2795.Eager.erun (det ha target other) (startCounter ∘ r)
        v a Q LIFETIME emptyCore).1.sd)) ≤ tapeBill := by
  have h := det_dense a Q ha target other hc hq
  let F := fun y : CoreD × ℕ => unitCost (dense y.1.sd)
  have he : expectedValue (S2795.Cost.detGameO (det ha target other) a Q LIFETIME) F ≤ tapeBill := by
    rw [detGame_eq_detGameO,← expectedValue_ite_one,expectedValue_bind] at h
    simp only [expectedValue_pure] at h
    exact h
  rw [adaptive_law ha target other a Q LIFETIME F (by intros; rfl),
    startDraw,expectedValue_map] at he
  exact he

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
