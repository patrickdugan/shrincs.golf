import MeanGainNum
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanMarginal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 110000
set_option maxRecDepth 10000
variable {q r : ℕ}


abbrev miss (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q))
    (X : Fin q → Fin 5 → Fin 7) (w : Fin rankCount) (j : Fin 5) : Prop :=
  m j = false ∧ ∀ d ∈ D j, X d j < Mean.wordVec w j

def pivotal (u : Fin 5) (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q))
    (X : Fin q → Fin 5 → Fin 7) (w : Fin rankCount) : Prop :=
  miss m D X w u ∧ ∀ j, j ≠ u → ¬ miss m D X w j

open Classical in
theorem pivotal_count (u : Fin 5) (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q))
    (X : Fin q → Fin 5 → Fin 7) :
    (cdf5 (Mean.blockHeight (fun j => m j || decide (j = u)) D X) : ℚ) -
    (cdf5 (Mean.blockHeight m D X) : ℚ) =
      ∑ w : Fin rankCount, if pivotal u m D X w then (1 : ℚ) else 0 := by
  rw [Mean.cdf5_blockHeight_eq_sum_prod, Mean.cdf5_blockHeight_eq_sum_prod,
      ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  let F := fun (c : Fin 5 → Bool) (j : Fin 5) =>
    (1 : ℚ) - if miss c D X w j then 1 else 0
  let a := fun j => m j || decide (j = u)
  change (∏ j, F a j) - (∏ j, F m j) = _
  have ht : F a u = 1 := by simp [F,miss,a]
  have eq : ∏ j ∈ Finset.univ.erase u, F a j = ∏ j ∈ Finset.univ.erase u, F m j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [F,miss,a,(Finset.mem_erase.mp hj).1]
  rw [← Finset.mul_prod_erase _ (F a) (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ (F m) (Finset.mem_univ u), eq, ht, ← sub_mul]
  by_cases hn : ∀ j, j ≠ u → ¬ miss m D X w j
  · have hp : ∏ j ∈ Finset.univ.erase u, F m j = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      simp [F, hn _ (Finset.mem_erase.mp hj).1]
    rw [hp]
    unfold F
    by_cases hm : miss m D X w u
    · rw [if_pos hm, if_pos (show pivotal u m D X w from ⟨hm, hn⟩)]
      norm_num
    · rw [if_neg hm, if_neg (show ¬ pivotal u m D X w from fun h => hm h.1)]
      norm_num
  · have hz : ∏ j ∈ Finset.univ.erase u, F m j = 0 := by
      push Not at hn
      obtain ⟨j,hj,hm⟩ := hn
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩) (by unfold F; rw [if_pos hm,sub_self])
    rw [hz]
    rw [mul_zero, if_neg (show ¬ pivotal u m D X w from fun h => hn h.2)]

open Classical in
theorem singleIE_pos_sum (u : Fin 5) (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) :
    singleIE u m D = Mean.avgK q (fun X =>
      (∑ w : Fin rankCount, if pivotal u m D X w then (1 : ℚ) else 0) / rankCount) := by
  rw [← diff_ie]
  unfold Mean.avgK
  rw [← sub_div,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ds _ => ?_
  rw [← sub_div,pivotal_count]

/-- Drop donors on the marked coordinate. On other coordinates expand
the donor set or cover that coordinate for free. -/
theorem singleIE_le (u : Fin 5) (m n : Fin 5 → Bool) (D E : Fin 5 → Finset (Fin q))
    (hu : n u = false) (hs : E u ⊆ D u)
    (hr : ∀ j, j ≠ u → n j = false → m j = false ∧ D j ⊆ E j) :
    singleIE u m D ≤ singleIE u n E := by
  classical
  rw [singleIE_pos_sum,singleIE_pos_sum]
  unfold Mean.avgK
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ds _ => ?_) (by positivity)
  let X := fun d => Mean.wordVec (ds d)
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  by_cases h : pivotal u m D X w
  · have h' : pivotal u n E X w := by
      refine ⟨⟨hu,fun d hd => h.1.2 d (hs hd)⟩,fun j hj hbad => ?_⟩
      obtain ⟨hc,hD⟩ := hr j hj hbad.1
      exact h.2 j hj ⟨hc, fun d hd => hbad.2 d (hD hd)⟩
    rw [if_pos h,if_pos h']
  · rw [if_neg h]
    split <;> norm_num

/-- Keep at most three named donors when bounding a gain. An unmarked
coordinate touched by an omitted donor is relaxed to automatic success.
On the marked coordinate, requiring fewer misses only increases the bound. -/
def relaxed (u : Fin 5) (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q))
    (f : Fin r ↪ Fin q) (j : Fin 5) : Bool :=
  if j = u then false else m j || decide (¬ D j ⊆ Finset.univ.image f)

theorem relaxed_le (u : Fin 5) (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q))
    (f : Fin r ↪ Fin q) :
    singleIE u m D ≤ singleIE u (relaxed u m D f) (restrictDonors f D) := by
  let E := fun j => D j ∩ Finset.univ.image f
  have hs : Supports (relaxed u m D f) E f := fun j _ _ hd => (Finset.mem_inter.mp hd).2
  have he : restrictDonors f E = restrictDonors f D := by
    funext j
    ext i
    simp [restrictDonors,E]
  rw [← he, ← singleIE_restrict _ _ E f hs]
  refine singleIE_le u m _ D E (by simp [relaxed]) (Finset.inter_subset_left) ?_
  intro j hj hn
  simp [relaxed,hj] at hn
  exact ⟨hn.1, fun _ hd => Finset.mem_inter.mpr ⟨hd,hn.2 hd⟩⟩

theorem gain_le_three (p : Pos) (x : PathID) (ps : Fin q → PathID)
    (b : Fin 10) (u : Fin 5) (hi : 5*b.val+u.val < 47)
    (hn : needed p x ps (5*b.val+u.val)) (f : Fin 3 ↪ Fin q) :
    let m := mask p x ps (5*b.val+u.val+1) b
    let D := dOf p x ps b
    gain p x ps (5*b.val+u.val) ≤
      ((singleNum u (relaxed u m D f) (restrictDonors f D) : ℚ) / 2005339210000) *
        ∏ j ∈ Finset.univ.erase b, pay p x ps (5*b.val+u.val) j := by
  classical
  dsimp only
  rw [gain_ie p x ps b u hi, if_pos hn]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun j _ => pay_nonneg p x ps _ j)
  apply (relaxed_le u _ _ f).trans
  rw [singleIE_num,show (rankCount : ℚ)^(3+1) = 2005339210000 by decide +kernel]

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanMarginal
