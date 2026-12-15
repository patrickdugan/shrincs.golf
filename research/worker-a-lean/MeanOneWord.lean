import MeanFourGain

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

/-- A whole unmasked block drawing the same depth word at all five sites. -/
def oneWord (ps : Fin q → PathID) (k : ℕ) (b : Fin 10) : Prop :=
  ∃ d : Fin q, ∀ u : Fin 5, mask p x ps k b u = false ∧ dOf p x ps b u = {d}

theorem word_antichain {a b : Fin rankCount}
    (h : ∀ u, (Mean.wordVec a u).val ≤ (Mean.wordVec b u).val) : a = b := by
  have hs (c : Fin rankCount) : (∑ u, (Mean.wordVec c u).val) = 12 :=
    (Finset.mem_filter.mp (Mean.wordVec_mem c)).2
  apply Mean.wordVec_inj
  funext u
  exact Fin.ext ((Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun i _ => h i)).mp
    ((hs a).trans (hs b).symm) u (Finset.mem_univ _))

theorem one_cdf (a : Fin rankCount) :
    cdf5 (fun u => (MeanFactor.wordVec a u).val + 1) = 1 := by
  unfold cdf5
  have h : Finset.univ.filter (below (fun u => (MeanFactor.wordVec a u).val + 1)) = {a} := by
    ext b
    rw [Finset.mem_singleton,Finset.mem_filter]
    constructor
    · exact fun hh => word_antichain fun u => Nat.le_of_lt_succ (hh.2 u)
    · rintro rfl
      exact ⟨Finset.mem_univ _,fun _ => Nat.lt_succ_self _⟩
  rw [h,Finset.card_singleton]

theorem pay_oneWord (ps : Fin q → PathID) (k : ℕ) (b : Fin 10)
    (h : oneWord p x ps k b) : pay p x ps k b = 1/1190 := by
  obtain ⟨d,hd⟩ := h
  have he (X : Fin q → Fin rankCount) :
      cdf5 (MeanFactor.blockHeight (mask p x ps k b) (dOf p x ps b)
        (fun j => MeanFactor.wordVec (X j))) = 1 := by
    refine Eq.trans (congrArg cdf5 ?_) (one_cdf (X d))
    funext u
    rw [MeanFactor.blockHeight,(hd u).1,(hd u).2,if_neg (by decide),Finset.sup_singleton]
  unfold pay MeanFactor.avgK
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  have hr : (rankCount : ℚ) = 1190 := by norm_num [rankCount]
  rw [hr,Nat.cast_one]
  field_simp

noncomputable def wordBlocks (ps : Fin q → PathID) (k : ℕ) : Finset (Fin 10) :=
  Finset.univ.filter (oneWord p x ps k)

theorem word_product (ps : Fin q → PathID) (k : ℕ) :
    value p x ps k =
      (∏ b ∈ Finset.univ \ wordBlocks p x ps k, pay p x ps k b) *
        (1/1190 : ℚ)^(wordBlocks p x ps k).card := by
  unfold value
  rw [← Finset.prod_sdiff (Finset.subset_univ (wordBlocks p x ps k))]
  apply congrArg (_ * ·)
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun b hb => pay_oneWord p x ps k b (Finset.mem_filter.mp hb).2

theorem value_le_words (ps : Fin q → PathID) (k : ℕ) :
    value p x ps k ≤ (1/1190 : ℚ)^(wordBlocks p x ps k).card := by
  rw [word_product]
  exact mul_le_of_le_one_left (by positivity)
    (Finset.prod_le_one (fun b _ => pay_nonneg p x ps k b) (fun b _ => pay_le_one p x ps k b))
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
