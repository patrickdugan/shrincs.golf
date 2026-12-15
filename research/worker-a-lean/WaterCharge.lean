import WaterFlat
import WaterFlatNum

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

open Classical
noncomputable section

theorem weighted_eq (f : ℕ → ℕ) : weighted f = FlatNum.cost f 31 := by
  have hg (n : ℕ) : FlatNum.cost f n =
      ∑ i ∈ Finset.Ico 2 (2+n), mass i * f i * routes^(32-i) := by
    induction n with
    | zero => simp [FlatNum.cost]
    | succ n ih =>
      rw [Nat.add_succ 2 n,Finset.sum_Ico_succ_top (by omega),← ih]
      simp only [FlatNum.cost,List.range_succ,List.foldl_append]
      rfl
  exact (hg 31).symm

def pathFund := pathRoom * denom routes
def pairFund := pairRoom * denom (routes^2)

theorem flat_path_cost :
    200000000 * (total (flatPart pathScore) * pathD) ≤ pathFund := by
  have hh := flat_total (fun q hq => flat_path (q:=q) hq)
  rw [weighted_eq] at hh
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh)).trans FlatNum.path_bill

theorem flat_pair_cost :
    750000 * (total (flatPart pairScore) * (pairD * 10^59)) ≤ pairFund := by
  have hh := flat_total (fun q hq => flat_pair (q:=q) hq)
  rw [weighted_eq] at hh
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh)).trans FlatNum.pair_bill

def paid (B : ℕ) (f : Scores) : Scores := fun n a =>
  if Flat a ∨ raw a ≤ B then f n a else 0

def openPart (B : ℕ) (f : Scores) : Scores := fun n a =>
  if ¬Flat a ∧ B < raw a then f n a else 0

theorem paid_split (B : ℕ) (f : Scores) :
    total f = total (paid B f) + total (openPart B f) := by
  rw [← total_add]
  apply congrArg total
  funext n a
  simp only [paid,openPart]
  by_cases hf : Flat a
  · simp [hf]
  · by_cases hu : raw a ≤ B
    · simp [hu,not_lt.mpr hu]
    · simp [hf,hu,lt_of_not_ge hu]

theorem paid_path_cost :
    200000000 * (total (paid floor773 pathScore) * pathD) ≤ pathFund := by
  have he : paid floor773 pathScore = flatPart pathScore := by
    funext n a
    by_cases h : raw a ≤ floor773
    · simp [paid,flatPart,path_zero a h]
    · simp [paid,flatPart,h]
  rw [he]
  exact flat_path_cost

theorem add_pair_bound (x y b : ℕ) (hx : 750000*x ≤ b) (hy : 1000000*y ≤ b) :
      3000000*(x+y) ≤ 7*b := by omega

theorem add_pair_rest (x y b : ℕ) (hx : 3000000*x ≤ 7*b) (hy : 3000000*y ≤ 2999993*b) :
      x+y ≤ b := by omega

theorem paid_pair_cost :
    3000000 * (total (paid smallMass pairScore) * (pairD * 10^59)) ≤ 7 * pairFund := by
  have he : total (paid smallMass pairScore) ≤
      total (flatPart pairScore) + total (belowMass smallMass pairScore) := by
    rw [← total_add]
    apply total_mono
    intro n _ a
    by_cases h : Flat a <;> simp [paid,flatPart,belowMass,h]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)).trans ?_
  rw [add_mul]
  have ht := millionth
  rw [show (10:ℕ)^6 = 1000000 by decide] at ht
  exact add_pair_bound _ _ pairFund flat_pair_cost ht

theorem path_of_open
    (h : 200000000 * (total (openPart floor773 pathScore) * pathD) ≤ 199999999 * pathFund) :
    weighted pathDP * pathD ≤ pathFund := by
  apply path_dp_iff.mp
  apply path_iff.mpr
  rw [paid_split floor773,add_mul]
  have arith (x y b : ℕ) (hx : 200000000*x ≤ b) (hy : 200000000*y ≤ 199999999*b) :
      x+y ≤ b := by omega
  exact arith _ _ _ paid_path_cost h

theorem pair_of_open
    (h : 3000000 * (total (openPart smallMass pairScore) * (pairD * 10^59)) ≤ 2999993 * pairFund) :
    weighted sharedDP * (pairD * 10^59) ≤ pairFund := by
  apply shared_iff.mp
  apply pair_iff.mpr
  rw [paid_split smallMass,add_mul]
  exact add_pair_rest _ _ pairFund paid_pair_cost h

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
