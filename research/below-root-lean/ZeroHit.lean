import ZeroLoad
import ZeroTrials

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

theorem hit_count (A : Finset Pos) (p : Pos) (b : Bool)
    [DecidablePred (fun x : Allowed A => hit p b (includeRank x))] :
    (Finset.univ.filter (fun x : Allowed A => hit p b (includeRank x))).card ≤ routes/2 := by
  let f := fun x : Allowed A => halve x.2
  rw [← Fintype.card_fin (routes/2),← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
  intro x hx y hy he
  obtain ⟨hx,hb⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨hy,hb'⟩ := (Finset.mem_filter.mp hy).2
  refine Prod.ext (Subtype.ext (hx.trans hy.symm)) (Fin.ext ?_)
  have h : x.2.val / 2 = y.2.val / 2 := congrArg Fin.val he
  have hh : x.2.val.testBit 0 = y.2.val.testBit 0 := hb.trans hb'.symm
  rw [Nat.testBit_zero,Nat.testBit_zero] at hh
  simp at hh
  omega

theorem hit_le (ha : A.Nonempty) (hc : lamW_den ≤ A.card) (p : Pos) (b : Bool) :
    Pr[hit p b | liveDraw ha] ≤ ENNReal.ofReal (1 / (2 * (lamW_den : ℝ))) := by
  let _ : Nonempty ↥A := ha.to_subtype
  rw [liveDraw,probEvent_map,probEvent_uniformSample]
  rw [show Fintype.card (Allowed A) = A.card * routes by simp [Allowed]]
  have hp : 0 < A.card * routes := Nat.mul_pos (Finset.card_pos.mpr ha) (by decide)
  change tierFrac _ _ ≤ _
  rw [← frac_real _ hp]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hp)
    (mul_pos (by norm_num) (Nat.cast_pos.mpr (by decide : 0 < lamW_den))),one_mul]
  have h : (routes/2)*(2*lamW_den) ≤ A.card * routes := by
    rw [← mul_assoc,show (routes/2)*2 = routes by decide,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hc
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_mul,← Nat.cast_mul]
  exact Nat.cast_le.mpr ((Nat.mul_le_mul_right (2*lamW_den) (hit_count A p b)).trans h)

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
