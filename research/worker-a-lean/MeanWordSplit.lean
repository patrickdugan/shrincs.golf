import MeanWordPay

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb MeanMarginal
open MeanChain MeanDP MeanSingle GateC.Renewal
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 6000
variable {q : ℕ} (p : Pos) (x : PathID)


open Classical

theorem conditional_add (a : Family) (m : ℕ) (G H : (Fin q → PathID) → ℚ) :
    conditionalQuota p a m (fun ps => G ps + H ps) =
      conditionalQuota p a m G + conditionalQuota p a m H := by
  have he (ps : Fin q → PathID) :
      (if hasCert p (firstPaths m ps) (quota a m) then G ps + H ps else 0) =
      (if hasCert p (firstPaths m ps) (quota a m) then G ps else 0) +
      (if hasCert p (firstPaths m ps) (quota a m) then H ps else 0) := by
    split <;> simp
  unfold conditionalQuota onQuota avgPaths
  simp_rw [he,Finset.sum_add_distrib,add_div]

theorem profile_add (a : Family) (G H : (Fin q → PathID) → ℚ) :
    profile p a (fun ps => G ps + H ps) = profile p a G + profile p a H := by
  unfold profile
  simp_rw [conditional_add,mul_add,Finset.sum_add_distrib]

theorem deep_parts (q : ℕ) :
    deepProfile p x q = deepWordPart p x q + deepFewPart p x q := by
  unfold deepProfile deepWordPart deepFewPart
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← profile_add]
  apply congrArg (profile p a)
  funext ps
  unfold manyWords fewWords
  split_ifs <;> first | omega | simp

theorem deep_remainder_eleven :
    avgPaths1 (fun y => deepProfile p y 11) <
      36 / 10^39 + avgPaths1 (fun y => deepFewPart p y 11) := by
  simp_rw [deep_parts]
  rw [avgPaths1_distrib]
  exact add_lt_add_left (deep_many_numeric p) _

theorem solo_change_zero (ps : Fin q → PathID) (k : ℕ) (b : Fin 10)
    (hb : k/5 = b.val) (hs : oneWord p x ps k b) : gain p x ps k = 0 := by
  obtain ⟨d,hd⟩ := hs
  have he : mask p x ps (k+1) b = mask p x ps k b := by
    funext u
    rw [(hd u).1]
    apply Bool.eq_false_iff.mpr
    intro hu
    apply Bool.eq_false_iff.mp (hd u).1
    unfold mask at hu ⊢
    split_ifs at hu ⊢ <;> first | exact hu | exact base_le p x ps b u hu | omega
  rw [gain_eq p x ps k b hb,pay,pay,he,sub_self,zero_mul]
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
