import MeanCapped
import MeanExtent
import MeanWindow

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb MeanMarginal
open MeanChain MeanDP MeanSingle GateC.Renewal
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
variable {q m : ℕ} (p : Pos) (x : PathID)

def outside (r s : ℕ) : Finset (Fin 10) :=
  Finset.univ.filter (fun b => b.val < r ∨ s ≤ b.val)

def overlap (ps : Fin q → PathID) (i r s : ℕ) : Prop :=
  ∃ b ∈ outside r s, blockPayoffDirect p x ps b < pay p x ps i b

theorem pay_le_one (ps : Fin q → PathID) (i : ℕ) (b : Fin 10) :
    pay p x ps i b ≤ 1 := by
  induction i with
  | zero =>
    have hm : mask p x ps 0 b = mcOf p x ps b := by funext u; simp [mask]
    rw [pay,hm]
    exact blockPayoff_le_one p x ps b
  | succ i ih => exact (pay_step p x ps i b).trans ih

theorem quiet_gain (ps : Fin q → PathID) (i r s : ℕ)
    (h : ¬ overlap p x ps i r s) :
    gain p x ps i ≤ ∏ b ∈ outside r s, blockPayoffDirect p x ps b := by
  have h1 : gain p x ps i ≤ value p x ps i :=
    sub_le_self _ (Finset.prod_nonneg fun b _ => pay_nonneg p x ps (i+1) b)
  apply h1.trans
  unfold value
  rw [← Finset.prod_sdiff (Finset.subset_univ (outside r s))]
  have h2 : ∏ b ∈ Finset.univ \ outside r s, pay p x ps i b ≤ 1 :=
    Finset.prod_le_one (fun b _ => pay_nonneg p x ps i b) (fun b _ => pay_le_one p x ps i b)
  exact (mul_le_of_le_one_left (Finset.prod_nonneg fun b _ => pay_nonneg p x ps i b) h2).trans
    (Finset.prod_le_prod (fun b _ => pay_nonneg p x ps i b)
      (fun b hb => le_of_not_gt fun hgt => h ⟨b,hb,hgt⟩))

open Classical in
noncomputable def collision (q i r s l v : ℕ) (c : Cert) : ℚ :=
  avgPaths q fun ps =>
    if occurs (pathSet p ps) l v c ∧ overlap p x ps i r s then gain p x ps i else 0

def frameCost (q r s n : ℕ) : ℚ :=
  (q.descFactorial n : ℚ) * (1/2048 : ℚ)^n *
    (seamPrefixBlocksExact q r * ringMultiValMix (3/1024) (9-s) q)

open Classical in
theorem separated {t v k r s : ℕ} {xs : Row} {c : Cert} (q i : ℕ)
    (hr : 1 ≤ r) (hgap : r + 2 ≤ s) (hs : 4 ≤ s) (hs9 : s ≤ 9)
    (ht : t + k ≤ 39) (hk1 : 1 ≤ k) (hk : k ≤ 10)
    (hm : xs.length * 2 ^ (k-1) ≤ 512) (hpre : 5*r+11 ≤ 10+t)
    (hpost : 10+t+(k-1)+10 ≤ 5*s) (hc : c ∈ trees k 0 xs) :
    avgPaths q (fun ps => if occurs (pathSet p ps) (10+t) v c then gain p x ps i else 0) ≤
      min (price p x q i (10+t) v c)
        (frameCost q r s c.length + collision p x q i r s (10+t) v c) := by
  refine le_min (weighted_occurs p x q i (by omega) hk hm hc) ?_
  have hb := avgPaths_occurs_pre_suf_dom_le (q:=q) (t:=t) (v:=v) (k:=k)
    (b_pre:=r) (b_post:=s) p x hr hgap hs hs9 ht hk1 hk hm hpre (by omega)
    hc 1 zero_le_one (3/1024) (by norm_num) (by norm_num)
    (fun ul hul E hEpre hEhit Gs hGs_nn hGs_mono => by
      have hu := (label_bounds_gen k 0 xs.length xs (by simp) c hc).2 ul hul
      let w := slot (10+t+ul.1) v ul.2
      let uM : ℤ := ((w : ℤ) - ((pathOf p x).index (10+t+ul.1) : ℤ)) * (geom.Xinv (10+t+ul.1) : ℤ)
      simpa only [mul_one] using single_layer_dom_after10_ring_mix p x (by omega) hs9 (by omega) uM E hEpre
        (fun a ha => (index_eq_iff_delta_ring (pathOf p a) (pathOf p x) (by omega) (prev_lt _ _)).mp (hEhit a ha))
        Gs hGs_nn hGs_mono)
    (ringMultiValMix (3/1024) (9-s) q)
    (by
      have hi : ∀ j : Fin q, (if j.val < c.length then (3/1024 : ℚ) else 3/1024) = 3/1024 :=
        fun _ => by split <;> rfl
      simp_rw [hi, sum_mixTailProb_eq_ringMultiValMix]
      exact le_rfl)
  rw [mul_one] at hb
  unfold frameCost collision
  apply le_trans _ (add_le_add hb le_rfl)
  rw [← avgPaths_add]
  refine avgPaths_mono q fun ps => ?_
  by_cases ho : occurs (pathSet p ps) (10+t) v c
  · rw [if_pos ho, if_pos ho]
    by_cases h : overlap p x ps i r s
    · rw [if_pos ⟨ho,h⟩]
      exact le_add_of_nonneg_left (Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg p x ps b)
    · rw [if_neg (fun hh => h hh.2),add_zero]
      exact quiet_gain p x ps i r s h
  · simp [ho]

/-- Split only if the ten-layer separation permits the existing
prefix and suffix domination result. Otherwise keep the joint charge. -/
noncomputable def cutCost (q i : ℕ) (a : Family) (c : Cert) : ℚ :=
  let t := a.l-10
  let r := (t-1)/5
  let s := (10+t+(extent c-1)+10+4)/5
  let base := price p x q i a.l a.v c
  if 1 ≤ r ∧ r+2 ≤ s ∧ 4 ≤ s ∧ s ≤ 9 ∧ t+extent c ≤ 39 ∧ 1 ≤ extent c ∧
     5*r+11 ≤ 10+t ∧ 10+t+(extent c-1)+10 ≤ 5*s then
    min base (frameCost q r s c.length + collision p x q i r s a.l a.v c)
  else base

theorem cutCost_le (q i : ℕ) (a : Family) (c : Cert) :
    cutCost p x q i a c ≤ price p x q i a.l a.v c := by
  unfold cutCost
  dsimp only
  split
  · exact min_le_left _ _
  · exact le_rfl

open Classical in
theorem cutCost_bound (q i : ℕ) (a : Family) (ha : a.valid)
    (c : Cert) (hc : c ∈ trees a.k 0 a.xs) :
    avgPaths q (fun ps => if occurs (pathSet p ps) a.l a.v c then gain p x ps i else 0) ≤
      cutCost p x q i a c := by
  unfold cutCost
  dsimp only
  split
  · rename_i h
    obtain ⟨hr,hgap,hs,hs9,ht,hk1,hpre,hpost⟩ := h
    obtain ⟨he,hc'⟩ := extent_spec hc
    have hm : a.xs.length * 2^(extent c-1) ≤ 512 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.sub_le_sub_right he 1))).trans ha.2.2
    have hv := separated p x (v:=a.v) q i hr hgap hs hs9 ht hk1 (he.trans ha.2.1) hm hpre hpost hc'
    have hl : 10+(a.l-10)=a.l := Nat.add_sub_of_le ha.1
    rw [hl] at hv ⊢
    exact hv
  · exact weighted_occurs p x q i ha.1 ha.2.1 ha.2.2 hc

open Classical in
noncomputable def splitTotal (q i : ℕ) (a : Family) : ℚ :=
  if a.valid then ∑ c ∈ a.certs q, cutCost p x q i a c else total p x q i a

theorem split_le (q i : ℕ) (a : Family) : splitTotal p x q i a ≤ total p x q i a := by
  unfold splitTotal
  split
  · exact Finset.sum_le_sum fun c _ => cutCost_le p x q i a c
  · exact le_rfl

noncomputable def splitPrice (q i : ℕ) : ℚ :=
  avgPaths1 fun y => ∑ a ∈ casesAt i ((pathOf p y).sibling i), splitTotal p y q i a

theorem splitPrice_le (q i : ℕ) : splitPrice p q i ≤ jointPrice p q i := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (s:=Finset.univ) fun y _ =>
    Finset.sum_le_sum fun a _ => split_le p y q i a) (by positivity : (0 : ℚ) ≤ 2^50)

theorem term_le_split (q i : ℕ) (hi : i < 47) : term p q i ≤ splitPrice p q i := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum (s:=Finset.univ) fun y _ => ?_)
    (by positivity : (0 : ℚ) ≤ 2^50)
  exact fixed_le_with p y q i hi (splitTotal p y q i) fun a =>
    family_le_with p y q i a (cutCost p y q i a) (cutCost_bound p y q i a)

noncomputable def rowPrice (q : ℕ) : ℚ :=
  seamDirectExact q + ringCombBothDirectExact q + ∑ i ∈ live q, splitPrice p q i

theorem rowPrice_le (q : ℕ) : rowPrice p q ≤ jointTotal p q :=
  add_le_add le_rfl (Finset.sum_le_sum fun i _ => splitPrice_le p q i)

theorem row_of_split (q : ℕ) (hq : 1 ≤ q)
    (h : rowPrice p q ≤ (activeCaps.getD (q-1) 0 : ℚ) / 10^42) : RowMean p (q-1) := by
  have he : ∑ i ∈ live q, term p q i = ∑ i ∈ Finset.range 47, term p q i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    exact blocked_term p _ _ (by by_contra hb; exact hn (Finset.mem_filter.mpr ⟨hi,hb⟩))
  apply MeanWeighted.rowMean_of_target_average p q hq
  refine (weighted_bound p q).trans ?_
  rw [← he]
  exact le_trans (add_le_add le_rfl (Finset.sum_le_sum fun i hi =>
    term_le_split p q i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))) h

theorem eleven_of_split
    (h : seamDirectExact 11 + ringCombBothDirectExact 11 +
      ∑ i ∈ Finset.Ico 6 47, splitPrice origin 11 i ≤ 73377005 / 10^42) :
    RowMean origin 10 := by
  apply row_of_split origin 11 (by decide)
  rw [rowPrice, live_eleven]
  exact h.trans (by decide +kernel)

theorem table_of_split
    (h : ∀ q ∈ meanLoads, rowPrice origin q ≤ (activeCaps.getD (q-1) 0 : ℚ) / 10^42) :
    MeanTable := by
  intro q hq
  have hpos : 1 ≤ q := by
    by_contra hn
    rw [show q = 0 by omega] at hq
    exact (by decide +kernel : 0 ∉ meanLoads) hq
  exact row_of_split origin q hpos (h q hq)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
