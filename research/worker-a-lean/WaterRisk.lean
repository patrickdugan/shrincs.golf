import WaterEnvelope

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

open Classical
noncomputable section

def Same (ps : Paths q) : Prop := ∃ x, ∀ i, ps i = x
def pathRisk (ps : Paths q) : Prop :=
  ¬Same ps ∧ ∃ x ∈ targets ps, 8 ≤ (openBlocks ps x).card
def pairRisk (ps : Paths q) : Prop := ¬Same ps ∧ smallMass < room ps

theorem flat_iff (ps : Paths q) (z : Tape q) : Flat (unpack ps z) ↔ Same ps := by
  constructor
  · rintro ⟨x,t,he⟩
    have hh : ps = (fun _ => x) := congrArg Prod.fst ((eDonors q).symm.injective he)
    exact ⟨x,congrFun hh⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,z,congrArg (fun p => unpack p z) (funext hx)⟩

theorem path_needed (ps : Paths q) (z : Tape q)
    (h : 0 < pathScore q (unpack ps z)) : ∃ x ∈ targets ps, 8 ≤ (openBlocks ps x).card := by
  change 0 < binSum (tapeOf (unpack ps z)) origin (heavy 1 waterCut) at h
  rw [excess_filter] at h
  obtain ⟨x,hx⟩ := Finset.nonempty_of_sum_ne_zero h.ne'
  have he := (Finset.mem_filter.mp hx).2
  have hm : x ∈ targets ps := by
    by_contra hn
    rw [zero_outside ps z x hn] at he
    exact Nat.not_lt_zero _ he
  refine ⟨x,hm,?_⟩
  by_contra! hh
  have hv : rankCount^7 ≤ floor773 := by decide +kernel
  exact he.not_ge ((path_ceiling ps z x).trans
    ((Nat.pow_le_pow_right (by decide : 0 < rankCount) (Nat.le_of_lt_succ hh)).trans hv))

theorem room_low (ps : Paths q) (hc : (targets ps).card ≤ 140)
    (hb : ∀ x ∈ targets ps, (openBlocks ps x).card ≤ 4) : room ps ≤ smallMass := by
  have he : room ps ≤ ∑ _x ∈ targets ps, rankCount^4 :=
    Finset.sum_le_sum fun x hx => Nat.pow_le_pow_right (by decide : 0 < rankCount) (hb x hx)
  rw [Finset.sum_const,smul_eq_mul] at he
  exact he.trans ((Nat.mul_le_mul_right (rankCount^4) hc).trans (by decide +kernel))

abbrev TestPaths := ∀ {q : ℕ}, Paths q → Prop

def retain (p : TestPaths) (f : Scores) : Scores :=
  fun q a => if p (eDonors q a).1 then f q a else 0

def excluded (p : TestPaths) (f : Scores) : Scores :=
  fun q a => if p (eDonors q a).1 then 0 else f q a

theorem partition_paths (p : TestPaths) (f : Scores) :
    total f = total (excluded p f) + total (retain p f) := by
  rw [← total_add]
  apply congrArg total
  funext q a
  simp only [excluded,retain]
  split <;> simp

theorem path_omit :
    200000000 * (total (excluded pathRisk pathScore) * pathD) ≤ pathFund := by
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (total_mono ?_))) flat_path_cost
  intro q _ a
  obtain ⟨⟨ps,z⟩,rfl⟩ := (eDonors q).symm.surjective a
  change excluded pathRisk pathScore q (unpack ps z) ≤ flatPart pathScore q (unpack ps z)
  rw [excluded,flatPart,show eDonors q (unpack ps z) = (ps,z) from Equiv.apply_symm_apply _ _]
  split
  · exact Nat.zero_le _
  · rename_i h
    split
    · exact le_rfl
    · rename_i hn
      exact le_of_not_gt fun hp => h ⟨mt (flat_iff ps z).mpr hn, path_needed ps z hp⟩

theorem pair_omit :
    3000000 * (total (excluded pairRisk pairScore) * (pairD * 10^59)) ≤ 7 * pairFund := by
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (total_mono ?_))) paid_pair_cost
  intro q _ a
  obtain ⟨⟨ps,z⟩,rfl⟩ := (eDonors q).symm.surjective a
  change excluded pairRisk pairScore q (unpack ps z) ≤ paid smallMass pairScore q (unpack ps z)
  rw [excluded,paid,show eDonors q (unpack ps z) = (ps,z) from Equiv.apply_symm_apply _ _]
  split
  · exact Nat.zero_le _
  · rename_i h
    rw [if_pos]
    by_cases hf : Flat (unpack ps z)
    · exact Or.inl hf
    · exact Or.inr ((history_le ps z).trans
        (le_of_not_gt fun ht => h ⟨mt (flat_iff ps z).mpr hf,ht⟩))

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
