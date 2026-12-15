import WaterCompression
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}


open Classical
noncomputable section
attribute [local irreducible] known Route.blocks Route.ofRank

attribute [local irreducible] bump counts states mix terminal

abbrev Prices := ℕ → Counts → ℕ

def payable (f : Prices) (n : ℕ) (s : Counts) :=
  if 2 ≤ n then mass n * f n s * routes^(32-n) else 0

/-- A bound for one further donor, including the cost of stopping here.
    At n = 32 a zero continuation suffices. -/
def Majorizes (v f : Prices) : Prop :=
  ∀ n < 33, ∀ s ∈ states n,
    payable f n s + (∑ x : PathID, v (n+1) (bump s x)) ≤ v n s

theorem step_mix {v f : Prices} (h : Majorizes v f) (n : ℕ) (hn : n < 33) :
    mix n (payable f n) + mix (n+1) (v (n+1)) ≤ mix n (v n) := by
  rw [mix_succ,mix,mix,mix,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (h n hn s hs)

theorem partial_mix {v f : Prices} (h : Majorizes v f) (n : ℕ) (hn : n ≤ 33) :
    (∑ i ∈ Finset.range n, mix i (payable f i)) + mix n (v n) ≤ v 0 0 := by
  induction n with
  | zero => simp [mix,states,ways]
  | succ n ih =>
    rw [Finset.sum_range_succ,add_assoc]
    exact (Nat.add_le_add_left (step_mix h n hn) _).trans (ih (by omega))

def bill (f : Prices) := weighted (fun n => mix n (f n))

theorem bill_eq (f : Prices) :
    bill f = ∑ i ∈ Finset.range 33, mix i (payable f i) := by
  have hr : Finset.Ico 2 33 = (Finset.range 33).filter (fun i => 2 ≤ i) := by
    ext i
    simp only [Finset.mem_Ico,Finset.mem_filter,Finset.mem_range,and_comm]
  rw [bill,weighted,hr,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rename_i hi
    rw [mix,mix,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [payable,if_pos hi]
    ac_rfl
  · rename_i hi
    simp [mix,payable,hi]

theorem bill_bound {v f : Prices} (h : Majorizes v f) : bill f ≤ v 0 0 := by
  rw [bill_eq]
  exact (Nat.le_add_right _ _).trans (partial_mix h 33 le_rfl)

def pathPrice : Prices := fun n => terminal n pathValue
def pairPrice : Prices := fun n => terminal n pairValue

theorem path_bill_eq : bill pathPrice = weighted pathMix := by
  unfold bill
  apply congrArg weighted
  funext n
  rfl

theorem pair_bill_eq : bill pairPrice = weighted pairMix := by
  unfold bill
  apply congrArg weighted
  funext n
  rfl

theorem path_transfer {v : Prices} (h : Majorizes v pathPrice) :
    200000000 * (weighted pathDP * pathD) ≤ pathFund + 200000000 * (v 0 0 * pathD) := by
  have hb := bill_bound h
  rw [path_bill_eq] at hb
  exact path_mixed.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ hb)) _)

theorem pair_transfer {v : Prices} (h : Majorizes v pairPrice) :
    3000000 * (weighted sharedDP * (pairD * 10^59)) ≤
    7 * pairFund + 3000000 * (v 0 0 * (pairD * 10^59)) := by
  have hb := bill_bound h
  rw [pair_bill_eq] at hb
  exact pair_mixed.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ hb)) _)

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
