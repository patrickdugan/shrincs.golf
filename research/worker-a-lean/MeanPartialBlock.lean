import MeanRankRate

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb MeanMarginal
open MeanChain MeanDP MeanSingle GateC.Renewal
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 6000
variable {q : ℕ} (p : Pos) (x : PathID)


open Classical

noncomputable def rankBill (ps : Fin q → PathID) (k : ℕ) (b : Fin 10) : ℚ :=
  rankRate (mask p x ps k b) (dOf p x ps b)

theorem bill_nn (ps : Fin q → PathID) (k : ℕ) (b : Fin 10) :
    0 ≤ rankBill p x ps k b := (pay_nonneg p x ps k b).trans (pay_le_rankRate p x ps k b)

noncomputable def rankProduct (ps : Fin q → PathID) (k : ℕ) : ℚ :=
  ∏ b, rankBill p x ps k b

theorem value_le_rank (ps : Fin q → PathID) (k : ℕ) :
    value p x ps k ≤ rankProduct p x ps k :=
  Finset.prod_le_prod (fun b _ => pay_nonneg p x ps k b) (fun b _ => pay_le_rankRate p x ps k b)

theorem rank_le_words (ps : Fin q → PathID) (k : ℕ) :
    rankProduct p x ps k ≤ (1/1190 : ℚ)^(wordBlocks p x ps k).card := by
  unfold rankProduct
  rw [← Finset.prod_sdiff (Finset.subset_univ (wordBlocks p x ps k))]
  have hr : (∏ b ∈ wordBlocks p x ps k, rankBill p x ps k b) =
      (1/1190 : ℚ)^(wordBlocks p x ps k).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun b hb => rank_oneWord p x ps k b (Finset.mem_filter.mp hb).2
  rw [hr]
  exact mul_le_of_le_one_left (by positivity)
    (Finset.prod_le_one (fun b _ => bill_nn p x ps k b) (fun _ _ => rankRate_le_one _ _))

/-- Four or more sites paid exclusively by the same donor. The
remaining site may be masked or have any number of donors. -/
def nearWord (ps : Fin q → PathID) (k : ℕ) (b : Fin 10) : Prop :=
  ∃ d : Fin q, 4 ≤ (Finset.univ.filter
    (fun u => mask p x ps k b u = false ∧ dOf p x ps b u = {d})).card

theorem one_near (ps : Fin q → PathID) (k : ℕ) (b : Fin 10) (h : oneWord p x ps k b) :
    nearWord p x ps k b := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,?_⟩
  rw [Finset.filter_true_of_mem (fun u _ => hd u),Finset.card_univ,Fintype.card_fin]
  decide

theorem near_bill (ps : Fin q → PathID) (k : ℕ) (b : Fin 10) (h : nearWord p x ps k b) :
    rankBill p x ps k b ≤ 44319 / 1416100 := by
  obtain ⟨d,hd⟩ := h
  unfold rankBill
  refine (rankRate_le_pair _ _ d d).trans ?_
  rw [pairRate,if_pos rfl]
  let c := (Finset.univ.filter (fun u => pairMask (mask p x ps k b) (dOf p x ps b)
    d d u = false)).card
  have hl : 4 ≤ c := by
    refine hd.trans (Finset.card_le_card ?_)
    intro u hu
    obtain ⟨_,hm,he⟩ := Finset.mem_filter.mp hu
    simp [pairMask,hm,he]
  have hh : c ≤ 5 := Finset.card_le_univ _
  change (Mean.e1NumVal c : ℚ) / (rankCount : ℚ)^2 ≤ _
  rcases (by omega : c = 4 ∨ c = 5) with h|h <;> rw [h] <;> norm_num [rankCount,Mean.e1NumVal]

noncomputable def credit (ps : Fin q → PathID) (k : ℕ) (b : Fin 10) : ℕ :=
  if oneWord p x ps k b then 2 else if nearWord p x ps k b then 1 else 0

theorem bill_credit (ps : Fin q → PathID) (k : ℕ) (b : Fin 10) :
    rankBill p x ps k b ≤ (1/31 : ℚ)^(credit p x ps k b) := by
  unfold credit
  split
  · rename_i h
    exact (rank_oneWord p x ps k b h).trans_le (by norm_num)
  split
  · rename_i h
    exact (near_bill p x ps k b h).trans (by norm_num)
  · rw [pow_zero]
    exact rankRate_le_one _ _

theorem eight_credits (ps : Fin q → PathID) (k : ℕ)
    (h : 8 ≤ ∑ b, credit p x ps k b) : rankProduct p x ps k ≤ 1 / 200000000000 := by
  have he : rankProduct p x ps k ≤ ∏ b, (1/31 : ℚ)^(credit p x ps k b) :=
    Finset.prod_le_prod (fun b _ => bill_nn p x ps k b) (fun b _ => bill_credit p x ps k b)
  rw [Finset.prod_pow_eq_pow_sum] at he
  exact he.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans (by norm_num))
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
