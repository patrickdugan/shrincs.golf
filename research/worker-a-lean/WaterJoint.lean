import WaterEdges
import CodeWMeanExactCov

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

abbrev Heights := Fin 5 → Fin 8
abbrev Words (q : ℕ) := Fin q → Fin rankCount

structure Channel (q : ℕ) where
  mask : Fin 5 → Bool
  readers : Fin 5 → Finset (Fin q)

def Channel.level (c : Channel q) (z : Words q) : Heights := fun u =>
  ⟨blockHeight c.mask c.readers (fun d => wordVec (z d)) u,
    Nat.lt_succ_of_le (blockHeight_le _ _ _ _)⟩

def Channel.compatible (c : Channel q) (v : Heights) : Prop :=
  ∀ u, c.mask u = true → 7 ≤ (v u).val

instance (c : Channel q) (v : Heights) : Decidable (c.compatible v) := by
  unfold Channel.compatible
  infer_instance

def Channel.limit (c : Channel q) (v : Heights) (d : Fin q) : Heights := fun u =>
  if c.mask u = true then 7 else if d ∈ c.readers u then v u else 7

def fits (w : Fin rankCount) (v : Heights) : Prop :=
  ∀ u, (wordVec w u).val < (v u).val

instance (w : Fin rankCount) (v : Heights) : Decidable (fits w v) := by
  unfold fits
  infer_instance

theorem level_le (c : Channel q) (z : Words q) (v : Heights) :
    c.level z ≤ v ↔ c.compatible v ∧ ∀ d, fits (z d) (c.limit v d) := by
  constructor
  · intro h
    constructor
    · intro u hu
      have e := Fin.le_def.mp (h u)
      simpa only [Channel.level,blockHeight,if_pos hu] using e
    · intro d u
      have e := Fin.le_def.mp (h u)
      unfold Channel.limit
      split
      · exact (wordVec (z d) u).isLt
      · rename_i hu
        split
        · rename_i hd
          simp only [Channel.level,blockHeight,if_neg hu] at e
          exact (Finset.le_sup (f := fun i => (wordVec (z i) u).val + 1) hd).trans e
        · exact (wordVec (z d) u).isLt
  · rintro ⟨h,hz⟩ u
    apply Fin.le_def.mpr
    simp only [Channel.level,blockHeight]
    split
    · exact h u ‹_›
    · rename_i hu
      refine Finset.sup_le fun d hd => ?_
      simpa only [Channel.limit,if_neg hu,if_pos hd] using Nat.succ_le_of_lt (hz d u)

theorem fits_count (v : Heights) :
    (Finset.univ.filter fun w => fits w v).card = Mean.ltBoundDP v := by
  unfold Mean.ltBoundDP
  rw [← Mean.sum_rankCount_prod_eq_DP,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : fits w v
  · rw [if_pos h]
    exact (Finset.prod_eq_one fun u _ => if_pos (h u)).symm
  · rw [if_neg h]
    unfold fits at h
    push Not at h
    obtain ⟨u,hu⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ u) (if_neg (not_lt.mpr hu))).symm

def bothCDF (a b : Channel q) (v w : Heights) : ℕ :=
  if a.compatible v ∧ b.compatible w then
    ∏ d : Fin q, Mean.ltBoundDP (a.limit v d ⊓ b.limit w d)
  else 0

theorem min_val (x y : Fin 8) : (min x y).val = min x.val y.val := rfl

open Classical in
theorem bothCDF_eq (a b : Channel q) (v w : Heights) :
    bothCDF a b v w =
      (Finset.univ.filter fun z : Words q => a.level z ≤ v ∧ b.level z ≤ w).card := by
  let choices := fun d => Finset.univ.filter fun j => fits j (a.limit v d ⊓ b.limit w d)
  unfold bothCDF
  split
  · rename_i h
    have ht : (Finset.univ.filter fun z : Words q => a.level z ≤ v ∧ b.level z ≤ w) =
        Fintype.piFinset (δ := fun _ => Fin rankCount) choices := by
      ext z
      simp only [Fintype.mem_piFinset,choices,Finset.mem_filter,Finset.mem_univ,true_and,
        level_le,h.1,h.2,fits,Pi.inf_apply,min_val,lt_min_iff,forall_and]
    rw [ht,Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun d _ => (fits_count _).symm
  · rename_i h
    symm
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_of_forall_notMem fun z hz => h
      ⟨((level_le ..).mp (Finset.mem_filter.mp hz).2.1).1,
       ((level_le ..).mp (Finset.mem_filter.mp hz).2.2).1⟩

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
