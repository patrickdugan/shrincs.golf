import WaterSquare

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

set_option exponentiation.threshold 4096

theorem total_mono {f g : Scores} (h : ∀ q ∈ Finset.Ico 2 33, ∀ a, f q a ≤ g q a) :
    total f ≤ total g := by
  exact Finset.sum_le_sum fun n hn => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Finset.sum_le_sum fun a _ => h n hn a))

theorem total_add (f g : Scores) :
    total (fun q a => f q a + g q a) = total f + total g := by
  simp only [total,Finset.sum_add_distrib,mul_add,add_mul]

theorem total_mul (k : ℕ) (s : Scores) :
    total (fun q a => k * s q a) = k * total s := by
  unfold total
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum]
  ac_rfl

def sumLoad : ℕ := 1533435768596280159552454833884009092744202500133417863184

theorem sumLoad_eq : ∑ n ∈ Finset.Ico 2 33, mass n = sumLoad := by
  have fold (n : ℕ) : (List.range n).foldl (fun a i => a + mass (2+i)) 0 =
      ∑ q ∈ Finset.Ico 2 (2+n), mass q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,Nat.add_succ,Finset.sum_Ico_succ_top (by omega),ih]
      rfl
  rw [show 33 = 2+31 by decide,← fold]
  decide +kernel

theorem total_const (k : ℕ) :
    total (fun _ _ => k) = sumLoad * k * routes^32 := by
  rw [← sumLoad_eq,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have h : q ≤ 32 := Nat.le_of_lt_succ (Finset.mem_Ico.mp hq).2
  simp only [Finset.sum_const,Finset.card_univ,Donors,Fintype.card_fun,Fintype.card_fin,
    smul_eq_mul]
  conv_rhs => rw [← Nat.add_sub_of_le h,pow_add]
  ac_rfl

noncomputable section

def belowMass (B : ℕ) (s : Scores) : Scores :=
  fun q a => if raw a ≤ B then s q a else 0

def aboveMass (B : ℕ) (s : Scores) : Scores :=
  fun q a => if B < raw a then s q a else 0

theorem partition (B : ℕ) (s : Scores) :
    total s = total (aboveMass B s) + total (belowMass B s) := by
  rw [← total_add]
  apply congrArg total
  funext q a
  unfold belowMass aboveMass
  split <;> rename_i h
  · rw [if_neg (not_le_of_gt h),add_zero]
  · rw [if_pos (le_of_not_gt h),zero_add]

theorem path_zero (a : Donors q) (h : raw a ≤ floor773) :
    pathScore q a = 0 := by
  change binSum (tapeOf a) origin (heavy 1 waterCut) = 0
  rw [excess_filter]
  apply Finset.sum_eq_zero
  intro x hx
  have hx' := (Finset.mem_filter.mp hx).2
  exact (hx'.not_ge ((Finset.single_le_sum (f:=pathMass (tapeOf a) origin)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans h)).elim

theorem path_restrict : total pathScore = total (aboveMass floor773 pathScore) := by
  apply congrArg total
  funext q a
  unfold aboveMass
  split
  · rfl
  · exact path_zero a (le_of_not_gt ‹_›)

theorem below_le (B : ℕ) :
    1000 * total (belowMass B pairScore) ≤ sumLoad * (1543 * B^2) * routes^32 := by
  rw [← total_const,← total_mul]
  apply total_mono
  intro q _ a
  unfold belowMass
  split
  · exact (pair_square a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ‹_› 2))
  · simp

def smallMass : ℕ := 2^48

theorem millionth :
    10^6 * (total (belowMass smallMass pairScore) * (pairD * 10^59)) ≤
      pairRoom * denom (routes^2) := by
  have h := Nat.mul_le_mul_right (10^6 * (pairD * 10^59)) (below_le smallMass)
  apply (mul_le_mul_iff_right₀ (by decide : (0 : ℕ) < 1000)).mp
  have flip (x y z : ℕ) : 1000 * (y * (x * z)) = 1000 * x * (y * z) := by ac_rfl
  rw [flip]
  refine h.trans ?_
  decide +kernel

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
