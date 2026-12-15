import WaterTen

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 85000
set_option maxRecDepth 8000
variable {q : ℕ}

noncomputable section

def leftSide (r : Readings) : Fin 10 → Heights := fun i => (r i).1
def rightSide (r : Readings) : Fin 10 → Heights := fun i => (r i).2

def single (f : ℕ → ℕ) (r : Readings) : ℕ :=
  if 0 < size10 (leftSide r) then f (pathFast (bin10 (leftSide r))) else 0

def late (r : Readings) : ℕ :=
  let x := count5 (r 9).1
  let y := count5 (r 9).2
  if 0 < x*y then min ((pre (leftSide r))^2 * pairFast (pairBin x y)) (waterCut^2)
  else 0

def early (r : Readings) : ℕ :=
  min (size10 (leftSide r)) waterCut * min (size10 (rightSide r)) waterCut

theorem single_sum (q : ℕ) (f : ℕ → ℕ) :
    ∑ a : Donors q, binSum (tapeOf a) origin f =
      ∑ x : PathID, tally q x x (single f) := by
  have he (sd : List Digest) :
      binSum sd origin f = ∑ x : PathID, single f (view2 sd x x) := by
    rw [binSum,hist_exact sd origin (fun k => f (pathEdge k))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [raw_size,raw_bin,single,pathFast_eq]
    rfl
  simp_rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => tally_eq x x (single f)

def lateRow (q : ℕ) :=
  ∑ s : Start9, ∑ e ∈ off9, tally q (path9 s e.1) (path9 s e.2) late

theorem late_sum (q : ℕ) :
    ∑ a : Donors q, clippedBins (tapeOf a) origin 1 waterCut = lateRow q := by
  have he (sd : List Digest) : clippedBins sd origin 1 waterCut =
      ∑ s : Start9, ∑ e ∈ off9, late (view2 sd (path9 s e.1) (path9 s e.2)) := by
    unfold clippedBins
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [one_pow,one_mul]
    rw [hist9_exact sd origin s (fun k => min (pre9 sd origin s ^ 2 * pairEdge k) (waterCut^2))]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [raw_pre sd s e.1]
    simp only [late,pairFast_eq]
    rfl
  simp_rw [he]
  rw [Finset.sum_comm,lateRow]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => tally_eq _ _ late

def earlyRow (q : ℕ) :=
  ∑ st ∈ unequal Start9, ∑ e : End9, ∑ f : End9,
    tally q (path9 st.1 e) (path9 st.2 f) early

theorem early_sum (q : ℕ) :
    ∑ a : Donors q, earlyPair (clipped (tapeOf a) origin 1 waterCut) = earlyRow q := by
  have he (sd : List Digest) : earlyPair (clipped sd origin 1 waterCut) =
      ∑ st ∈ unequal Start9, ∑ e : End9, ∑ f : End9,
        early (view2 sd (path9 st.1 e) (path9 st.2 f)) := by
    unfold earlyPair partial9
    refine Finset.sum_congr rfl fun st _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [clipped,light,one_mul,raw_size]
    rfl
  simp_rw [he]
  rw [Finset.sum_comm,earlyRow]
  refine Finset.sum_congr rfl fun st _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => tally_eq _ _ early

def pathRowCount (q : ℕ) := ∑ x : PathID, tally q x x (single (heavy 1 waterCut))
def pairRowCount (q : ℕ) :=
  (∑ x : PathID, tally q x x (single (diag 1 waterCut))) + lateRow q + earlyRow q

theorem path_count (q : ℕ) : ∑ a, pathScore q a = pathRowCount q :=
  single_sum q _

theorem pair_count (q : ℕ) : ∑ a, pairScore q a = pairRowCount q := by
  simp only [pairScore,Finset.sum_add_distrib,pairRowCount]
  exact congrArg₂ Nat.add (congrArg₂ Nat.add (single_sum q _) (late_sum q)) (early_sum q)

def weighted (f : ℕ → ℕ) :=
  ∑ q ∈ Finset.Ico 2 33, (mass q * f q) * routes^(32-q)

theorem fold_total (s : Scores) (f : ℕ → ℕ) (h : ∀ q, ∑ a, s q a = f q) :
    total s = weighted f := congrArg weighted (funext h)

theorem path_count_iff : PathRest 1 waterCut ↔
    weighted pathRowCount * pathD ≤ pathRoom * denom routes := by
  exact path_iff.trans (iff_of_eq (congrArg (fun x => x * pathD ≤ pathRoom * denom routes)
    (fold_total pathScore pathRowCount path_count)))

theorem pair_count_iff : PairRest 1 waterCut ↔
    weighted pairRowCount * (pairD * 10^59) ≤ pairRoom * denom (routes^2) := by
  exact pair_iff.trans (iff_of_eq (congrArg (fun x => x * (pairD * 10^59) ≤ pairRoom * denom (routes^2))
    (fold_total pairScore pairRowCount pair_count)))

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
