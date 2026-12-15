import ShrincsGolfCandidate.Match.Tapered.CodeWMeanBridge
import MeanWeighted

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanMarginal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb
open GateC.Renewal (activeCaps)
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
variable {q : ℕ} (p : Pos) (x : PathID) (ps : Fin q → PathID)

/-- A missing cut in the direct plus two-donor baseline. The prefix
and all ring cascades, including deep ones, use the same definition. -/
def needed (i : ℕ) : Prop :=
  extra (pathSet p ps) (i+1) ((pathOf p x).sibling i) ∧
  (i < 10 ∨ ¬ bothDirect (pathSet p ps) (i+1) ((pathOf p x).sibling i))

noncomputable def mask (k : ℕ) (b : Fin 10) (u : Fin 5) : Bool :=
  if 5*b.val + u.val < k then mcBDOnly p x ps b u else mcOf p x ps b u

noncomputable def pay (k : ℕ) (b : Fin 10) : ℚ :=
  avgK q (fun X => (cdf5 (blockHeight (mask p x ps k b) (dOf p x ps b) X) : ℚ) / (rankCount : ℚ))

noncomputable def value (k : ℕ) : ℚ := ∏ b, pay p x ps k b
noncomputable def gain (k : ℕ) : ℚ := value p x ps k - value p x ps (k+1)

open Classical in
theorem base_le (b : Fin 10) (u : Fin 5) (h : mcBDOnly p x ps b u = true) :
    mcOf p x ps b u = true := by
  rw [mcBDOnly,Bool.or_eq_true] at h
  rcases h with h|h
  · exact mcDirect_le_mcOf p x ps b u h
  · rw [bdBit,decide_eq_true_eq] at h
    rw [mcOf,decide_eq_true_eq]
    exact ⟨by omega,bothDirect_imp_known (by omega) (by omega)
      ((pathOf p x).sibling_lt _) h.2.2⟩

open Classical in
theorem new_cut (b : Fin 10) (u : Fin 5) (h : mcOf p x ps b u = true)
    (hd : mcBDOnly p x ps b u ≠ true) :
    5*b.val + u.val < 48 ∧ needed p x ps (5*b.val + u.val) := by
  rw [mcOf,decide_eq_true_eq] at h
  simp only [ne_eq,mcBDOnly,Bool.or_eq_true,mcDirect,bdBit,decide_eq_true_eq] at hd
  have he : extra (pathSet p ps) (5*b.val+u.val+1)
      ((pathOf p x).sibling (5*b.val+u.val)) :=
    ⟨h.2,fun hon => hd (.inl ⟨h.1,hon⟩)⟩
  have hl : 5*b.val+u.val < 48 := by
    by_contra ho
    rw [show 5*b.val+u.val=48 by omega] at he
    exact not_extra_49 _ _ he
  exact ⟨hl,he,or_iff_not_imp_left.mpr fun hn hbd => hd (.inr ⟨by omega,hl,hbd⟩)⟩

theorem pay_nonneg (k : ℕ) (b : Fin 10) : 0 ≤ pay p x ps k b :=
  avgK_nonneg q (fun _ => div_nonneg (Nat.cast_nonneg _) (by positivity))

theorem pay_step (k : ℕ) (b : Fin 10) : pay p x ps (k+1) b ≤ pay p x ps k b := by
  unfold pay
  refine Mean.cdf5_avgK_mono _ _ _ _ (fun u hu => ?_) (fun _ _ _ hd => hd)
  unfold mask at hu ⊢
  split_ifs at hu ⊢ <;> first | exact hu | exact base_le p x ps b u hu | omega

theorem gain_nonneg (k : ℕ) : 0 ≤ gain p x ps k :=
  sub_nonneg.mpr (Finset.prod_le_prod (fun b _ => pay_nonneg p x ps _ b)
    (fun b _ => pay_step p x ps k b))

theorem gain_eq (k : ℕ) (b : Fin 10) (hb : k/5 = b.val) :
    gain p x ps k = (pay p x ps k b - pay p x ps (k+1) b) *
      ∏ j ∈ Finset.univ.erase b, pay p x ps k j := by
  have same : (∏ j ∈ Finset.univ.erase b, pay p x ps (k+1) j) =
      ∏ j ∈ Finset.univ.erase b, pay p x ps k j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have ne : j.val ≠ b.val := fun he => (Finset.mem_erase.mp hj).1 (Fin.ext he)
    have eq : mask p x ps (k+1) j = mask p x ps k j := by
      funext u
      exact if_congr (by omega) rfl rfl
    rw [pay,eq,pay]
  unfold gain value
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
      ← Finset.mul_prod_erase _ (pay p x ps (k+1)) (Finset.mem_univ b), same,sub_mul]

theorem gain_zero (k : ℕ) (h : ¬(k < 48 ∧ needed p x ps k)) : gain p x ps k = 0 := by
  have eq : mask p x ps k = mask p x ps (k+1) := by
    funext b u
    unfold mask
    by_cases he : 5*b.val+u.val = k
    · subst k
      rw [if_neg (lt_irrefl _),if_pos (Nat.lt_succ_self _)]
      apply Bool.eq_iff_iff.mpr
      exact ⟨fun ht => by_contra fun hf => h (new_cut p x ps b u ht hf),base_le p x ps b u⟩
    exact if_congr (by omega) rfl rfl
  unfold gain value pay
  rw [eq,sub_self]

theorem full : value p x ps 0 = ∏ b, blockPayoff p x ps b := by
  have eq : mask p x ps 0 = mcOf p x ps := by funext b u; simp [mask]
  unfold value pay blockPayoff
  rw [eq]

theorem baseline : value p x ps 50 = ∏ b, blockPayoffBDOnly p x ps b := by
  have eq : mask p x ps 50 = mcBDOnly p x ps := by
    funext b u
    exact if_pos (by omega)
  unfold value pay blockPayoffBDOnly
  rw [eq]

theorem gain_47 : gain p x ps 47 = 0 := by
  apply gain_zero
  rintro ⟨_,he,hlt|hbd⟩
  · omega
  · exact hbd (last_direct he)

theorem price_identity :
    (∏ b, blockPayoff p x ps b) = (∏ b, blockPayoffBDOnly p x ps b) +
      ∑ i ∈ Finset.range 47, gain p x ps i := by
  have hs (n : ℕ) : ∑ i ∈ Finset.range n, gain p x ps i =
      value p x ps 0 - value p x ps n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,gain]
      exact sub_add_sub_cancel _ _ _
  have tail (i : ℕ) (h : 48 ≤ i) : value p x ps i = value p x ps (i+1) :=
    sub_eq_zero.mp (gain_zero p x ps i fun ht => h.not_gt ht.1)
  rw [hs,sub_eq_zero.mp (show value p x ps 47 - value p x ps 48 = 0 from gain_47 p x ps),tail 48 le_rfl,tail 49 (by decide),full,baseline]
  exact (add_sub_cancel _ _).symm

theorem base_price (q : ℕ) :
    avgPaths q (fun ds => ∏ b, blockPayoffBDOnly p x ds b) ≤
      seamDirectExact q + ringCombBothDirectExact q := by
  have h := add_le_add (direct_avgPaths_le_seam p x q)
    (avgPaths_ringBDOnly_excess_le (q:=q) p x)
  rw [← avgPaths_add] at h
  simpa only [add_sub_cancel] using h

theorem fixed_bound (q : ℕ) :
    avgPaths q (fun ds => ∏ b, blockPayoff p x ds b) ≤
      seamDirectExact q + ringCombBothDirectExact q +
        ∑ i ∈ Finset.range 47, avgPaths q (fun ds => gain p x ds i) := by
  simp_rw [price_identity]
  rw [avgPaths_add,avgPaths_sum q _ (fun i ds => gain p x ds i)]
  exact add_le_add (base_price p x q) le_rfl

theorem avg_one_add (f g : PathID → ℚ) :
    avgPaths1 (fun x => f x + g x) = avgPaths1 f + avgPaths1 g := by
  unfold avgPaths1
  rw [Finset.sum_add_distrib,add_div]

theorem avg_one_const (a : ℚ) : avgPaths1 (fun _ => a) = a := by
  unfold avgPaths1
  simp [PathID, nsmul_eq_mul]
  ring

noncomputable def term (q i : ℕ) : ℚ :=
  avgPaths1 fun y => avgPaths q (fun ds => gain p y ds i)

theorem weighted_bound (q : ℕ) :
    avgPaths1 (fun y => avgPaths q (fun ds => ∏ b, blockPayoff p y ds b)) ≤
      seamDirectExact q + ringCombBothDirectExact q +
        ∑ i ∈ Finset.range 47, term p q i := by
  have h := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s := Finset.univ) (fun y _ => fixed_bound p y q))
    (by positivity : (0 : ℚ) ≤ 2^50)
  apply h.trans
  rw [Finset.sum_add_distrib,add_div]
  apply le_of_eq
  congr 1
  · exact avg_one_const _
  · unfold term avgPaths1
    rw [Finset.sum_comm,Finset.sum_div]

theorem rowMean_of_marginals (q : ℕ) (hq : 1 ≤ q) {D B : ℚ} {G : ℕ → ℚ}
    (hd : seamDirectExact q ≤ D) (hb : ringCombBothDirectExact q ≤ B)
    (hg : ∀ i < 47, term p q i ≤ G i)
    (hc : D + B + ∑ i ∈ Finset.range 47, G i ≤ (activeCaps.getD (q-1) 0 : ℚ) / 10^42) :
    RowMean p (q-1) := by
  apply MeanWeighted.rowMean_of_target_average p q hq
  exact (weighted_bound p q).trans ((add_le_add (add_le_add hd hb)
    (Finset.sum_le_sum fun i hi => hg i (Finset.mem_range.mp hi))).trans hc)

structure Witness (q : ℕ) where
  direct : ℚ
  two : ℚ
  gains : ℕ → ℚ
  direct_le : seamDirectExact q ≤ direct
  two_le : ringCombBothDirectExact q ≤ two
  gains_le : ∀ i < 47, term origin q i ≤ gains i
  total : direct + two + ∑ i ∈ Finset.range 47, gains i ≤
    (activeCaps.getD (q-1) 0 : ℚ) / 10^42

theorem meanTable_of_marginals (h : ∀ q ∈ meanLoads, Nonempty (Witness q)) : MeanTable := by
  intro q hq
  obtain ⟨w⟩ := h q hq
  have pos : 1 ≤ q := by
    by_contra hn
    rw [show q = 0 by omega] at hq
    exact (by decide +kernel : 0 ∉ meanLoads) hq
  exact rowMean_of_marginals origin q pos w.direct_le w.two_le w.gains_le w.total
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanMarginal
