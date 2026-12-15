import WaterCharge

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

open Classical

theorem word_le {a b : Fin rankCount}
    (h : ∀ j, (wordVec a j).val ≤ (wordVec b j).val) : a = b := by
  have hsum (w : Fin rankCount) : (∑ u, (wordVec w u).val) = 12 :=
    (Finset.mem_filter.mp (Mean.wordVec_mem w)).2
  apply Mean.wordVec_inj
  funext i
  apply Fin.ext
  change (wordVec a i).val = (wordVec b i).val
  by_contra hn
  have he : (∑ j, (wordVec a j).val) < ∑ j, (wordVec b j).val :=
    Finset.sum_lt_sum (fun j _ => h j) ⟨i,Finset.mem_univ i,lt_of_le_of_ne (h i) hn⟩
  rw [hsum,hsum] at he
  exact (lt_irrefl _ he)

def Forced (c : Channel q) : Prop :=
  ∃ d, ∀ u, c.mask u = false ∧ c.readers u ⊆ {d}

def Live (c : Channel q) : Prop :=
  ∀ u, c.mask u = true ∨ (c.readers u).Nonempty

theorem forced_cost (c : Channel q) (h : Forced c) (z : Words q) :
    count5 (c.level z) ≤ 1 := by
  obtain ⟨d,hd⟩ := h
  have he (u : Fin 5) : (c.level z u).val ≤ (wordVec (z d) u).val + 1 := by
    simp only [Channel.level,blockHeight,(hd u).1,Bool.false_eq_true,if_false]
    refine Finset.sup_le fun i hi => ?_
    have heq : i = d := Finset.mem_singleton.mp ((hd u).2 hi)
    rw [heq]
  unfold count5 cdf5
  refine le_trans (Finset.card_le_card (t:={z d}) ?_) (Finset.card_singleton _).le
  intro a ha
  exact Finset.mem_singleton.mpr (word_le fun u =>
    Nat.le_of_lt_succ ((Finset.mem_filter.mp ha).2 u |>.trans_le (he u)))

theorem dead_cost (c : Channel q) (h : ¬Live c) (z : Words q) :
    count5 (c.level z) = 0 := by
  unfold Live at h
  push Not at h
  obtain ⟨u,hm,he⟩ := h
  have hz : (c.level z u).val = 0 := by
    have hem : c.readers u = ∅ := by simpa using he
    simp only [Channel.level,blockHeight,if_neg hm,hem,Finset.sup_empty]
    rfl
  unfold count5 cdf5
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro w hw
  have hl : (wordVec w u).val < (c.level z u).val := (Finset.mem_filter.mp hw).2 u
  omega

noncomputable section
abbrev Paths (q : ℕ) := Fin q → PathID

def openBlocks (ps : Paths q) (x : PathID) :=
  Finset.univ.filter (fun i => ¬Forced (instrument ps x i))

def targets (ps : Paths q) :=
  Finset.univ.filter (fun x => ∀ i, Live (instrument ps x i))

def unpack (ps : Paths q) (z : Tape q) := (eDonors q).symm (ps,z)

theorem raw_prod (ps : Paths q) (z : Tape q) (x : PathID) :
    pathMass (tapeOf (unpack ps z)) origin x =
      ∏ i, count5 ((instrument ps x i).level (z i)) := by
  rw [raw_size,size10]
  simp only [unpack,record_eq]

theorem zero_outside (ps : Paths q) (z : Tape q) (x : PathID) (h : x ∉ targets ps) :
    pathMass (tapeOf (unpack ps z)) origin x = 0 := by
  have hf : ¬∀ i, Live (instrument ps x i) := fun e => h (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,e⟩)
  push Not at hf
  obtain ⟨i,hi⟩ := hf
  rw [raw_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (dead_cost _ hi _)

theorem path_ceiling (ps : Paths q) (z : Tape q) (x : PathID) :
    pathMass (tapeOf (unpack ps z)) origin x ≤ rankCount^(openBlocks ps x).card := by
  rw [raw_prod]
  have he : rankCount^(openBlocks ps x).card =
      ∏ i, if ¬Forced (instrument ps x i) then rankCount else 1 := by
    rw [← Finset.prod_filter,Finset.prod_const]
    rfl
  rw [he]
  refine Finset.prod_le_prod' fun i _ => ?_
  split
  · exact cdf_le _
  · rename_i hn
    exact forced_cost _ (not_not.mp hn) _

def room (ps : Paths q) := ∑ x ∈ targets ps, rankCount^(openBlocks ps x).card

theorem history_le (ps : Paths q) (z : Tape q) :
    raw (unpack ps z) ≤ room ps := by
  have he : raw (unpack ps z) =
      ∑ x ∈ targets ps, pathMass (tapeOf (unpack ps z)) origin x := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => zero_outside ps z x hx
  rw [he]
  exact Finset.sum_le_sum fun x _ => path_ceiling ps z x

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
