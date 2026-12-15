import ZeroSingle

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open Classical
set_option Elab.async false
set_option maxHeartbeats 50000
set_option pp.proofs false
set_option maxRecDepth 1600
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Route.ofRank Route.index Route.sibling known

namespace ZeroMerge
variable {S : Set Route}


open GateC.Renewal Bgs4.Ext2899.R97
open S2795.Cen (ev_const ev_mul ev_sum)
variable {A : Finset Pos}
set_option exponentiation.threshold 8192
def heavy (xs : List Digest) := ∃ z : Pos × Bool, many (hit z.1 z.2) 69 xs


theorem union_le {X I : Type} [Fintype I] (D : ProbComp X) (P : I → X → Prop)
    (c : ENNReal) (h : ∀ i, Pr[P i | D] ≤ c) :
    Pr[fun x => ∃ i, P i x | D] ≤ (Fintype.card I : ENNReal) * c := by
  let g (z : I) (xs : X) : ENNReal := if P z xs then 1 else 0
  have hu (xs : X) : (if ∃ i, P i xs then (1:ENNReal) else 0) ≤ ∑ z, g z xs := by
    split
    · rename_i he
      obtain ⟨z,hz⟩ := he
      exact le_trans (le_of_eq (show 1 = g z xs from (if_pos hz).symm))
        (Finset.single_le_sum (f:=fun i => g i xs) (fun _ _ => zero_le) (Finset.mem_univ z))
    · exact zero_le
  have hh (z : I) (_ : z ∈ Finset.univ) : expectedValue D (g z) ≤ c := by
    unfold g
    rw [expectedValue_ite_one]
    exact h _
  rw [← expectedValue_ite_one]
  refine (expectedValue_mono D hu).trans ?_
  rw [S2795.Cen.ev_sum]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum hh



end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
