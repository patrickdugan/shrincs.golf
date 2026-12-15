import WaterCutoff

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

theorem from_bin {a b k : ℕ} (h : 2^k * a^16 < 2^(k+10) * b^16) :
    1000 * a ≤ 1543 * b := by
  rw [pow_add, mul_assoc] at h
  have hl : a^16 < 2^10 * b^16 :=
    (Nat.mul_lt_mul_left (Nat.pow_pos (by decide : (0 : ℕ) < 2))).mp h
  rw [← Nat.pow_le_pow_iff_left (by decide : (16 : ℕ) ≠ 0),mul_pow,mul_pow]
  exact (Nat.mul_le_mul_left _ hl.le).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel))

theorem diag_edge (sd : List Digest) (x : PathID) (h : 0 < pathMass sd origin x) :
    1000 * diag 1 waterCut (pathEdge (pathCell sd origin x)) ≤
      1543 * pathMass sd origin x ^ 2 := by
  apply from_bin (k:=pathCell sd origin x)
  have hh := edge_spec (cap := rankCount^10) (den := (rankCount^10)^32)
    (k:=pathCell sd origin x) (by decide : 0 < 32)
  have he : (rankCount^10)^32 <
      2^(pathCell sd origin x + 10) * pathMass sd origin x ^ 32 :=
    (path_bin_spec _ 10 h (by decide)).2
  rw [diag,light,one_mul,← pow_mul,← pow_mul]
  exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (min_le_left _ _) 32)).trans hh.1) he

theorem diag_le (sd : List Digest) :
    1000 * binSum sd origin (diag 1 waterCut) ≤
      1543 * ∑ x : PathID, pathMass sd origin x ^ 2 := by
  rw [binSum, hist_exact sd origin (fun k => diag 1 waterCut (pathEdge k)),
      Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · exact diag_edge sd x ‹_›
  · simp

theorem late_edge (sd : List Digest) (s : Start9) (bc : End9 × End9)
    (h : 0 < pairCount9 sd origin s bc) :
    1000 * pairEdge (pairCell9 sd origin s bc) ≤ 1543 * pairCount9 sd origin s bc := by
  apply from_bin (k:=pairCell9 sd origin s bc)
  have he : rankCount^32 < 2^(pairCell9 sd origin s bc+1)*pairCount9 sd origin s bc^16 :=
    (pair_bin_spec (cdf_le _) (cdf_le _) h).2
  exact lt_of_le_of_lt (edge_spec (cap:=rankCount^2) (den:=rankCount^32)
    (k:=pairCell9 sd origin s bc) (by decide : 0 < 16)).1
    (lt_of_lt_of_le he (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))))

theorem late_le (sd : List Digest) :
    1000 * clippedBins sd origin 1 waterCut ≤ 1543 * latePair (pathMass sd origin) := by
  rw [clippedBins,latePair,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  simp only [one_pow,one_mul]
  rw [hist9_exact sd origin s (fun k => min (pre9 sd origin s ^ 2 * pairEdge k) (waterCut^2)),
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun bc _ => ?_
  rw [pair_mass9]
  split
  · rename_i h
    refine (Nat.mul_le_mul_left _ (min_le_left _ _)).trans ?_
    rw [mul_left_comm 1000, mul_left_comm 1543]
    exact Nat.mul_le_mul_left _ (late_edge sd s bc h)
  · simp

theorem early_le (sd : List Digest) :
    earlyPair (clipped sd origin 1 waterCut) ≤ earlyPair (pathMass sd origin) := by
  have h (s : Start9) :
      partial9 (clipped sd origin 1 waterCut) s ≤ partial9 (pathMass sd origin) s := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [clipped, light, one_mul]
    exact min_le_left _ _
  exact Finset.sum_le_sum fun st _ => Nat.mul_le_mul (h st.1) (h st.2)

noncomputable def raw (a : Donors q) : ℕ := ∑ x : PathID, pathMass (tapeOf a) origin x

theorem pair_square (a : Donors q) : 1000 * pairScore q a ≤ 1543 * raw a ^ 2 := by
  let sd := tapeOf a
  have he := Nat.mul_le_mul (by decide : 1000 ≤ 1543) (early_le sd)
  have hh := Nat.add_le_add (Nat.add_le_add (diag_le sd) (late_le sd)) he
  rw [← mul_add,← mul_add,← mul_add,← mul_add,← split_pairs] at hh
  exact hh

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
