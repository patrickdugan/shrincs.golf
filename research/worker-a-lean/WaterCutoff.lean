import WaterRepeated

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

set_option exponentiation.threshold 4096

def floor773 : ℕ := 304588695686998619639380

theorem low_zero (sd : List Digest) (x : PathID)
    (hp : 0 < pathMass sd origin x) (hm : pathMass sd origin x ≤ floor773) :
    heavy 1 waterCut (pathEdge (pathCell sd origin x)) = 0 := by
  have hb : (rankCount^10)^32 < 2^(pathCell sd origin x + 10) * pathMass sd origin x ^ 32 :=
    (path_bin_spec _ 10 hp (by decide)).2
  apply heavy_zero
  by_contra! h
  have hu : 2^773 * floor773^32 ≤ (rankCount^10)^32 := by decide +kernel
  exact hb.not_ge ((Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : pathCell sd origin x + 10 ≤ 773))
    (Nat.pow_le_pow_left hm 32)).trans hu)

theorem excess_filter (sd : List Digest) :
    binSum sd origin (heavy 1 waterCut) =
      ∑ x ∈ Finset.univ.filter (fun x => floor773 < pathMass sd origin x),
        heavy 1 waterCut (pathFast (pathCell sd origin x)) := by
  rw [binSum, hist_exact sd origin (fun k => heavy 1 waterCut (pathEdge k)),Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pathFast_eq]
  by_cases hx : floor773 < pathMass sd origin x
  · rw [if_pos hx, if_pos (Nat.zero_le _ |>.trans_lt hx)]
  · rw [if_neg hx]
    split
    · exact low_zero sd x ‹_› (Nat.le_of_not_lt hx)
    · rfl

theorem row_excess (q : ℕ) :
    pathDP q = ∑ a : Donors q,
      ∑ x ∈ Finset.univ.filter (fun x => floor773 < pathMass (tapeOf a) origin x),
        heavy 1 waterCut (pathFast (pathCell (tapeOf a) origin x)) := by
  rw [pathDP_eq,← path_count]
  exact Finset.sum_congr rfl fun a _ => excess_filter (tapeOf a)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
