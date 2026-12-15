import MeanSeparated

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

theorem scan_strict (i : ℕ) (a : Bool) (xs : Row) (s : Step) (hs : s ∈ scan i a xs) :
    s.hits.Pairwise (· < ·) := by
  induction xs generalizing i a s with
  | nil =>
    simp only [scan,List.mem_singleton] at hs
    subst s
    exact List.Pairwise.nil
  | cons b xs ih =>
    rw [scan,List.mem_flatMap] at hs
    obtain ⟨j,_,ht0⟩ := hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ht0
    have h := ih _ _ _ ht
    have he := (scan_slots _ _ _ _ ht).2.1
    cases j
    · exact h
    · exact List.pairwise_cons.mpr ⟨fun z hz => (he z hz).1,h⟩

theorem row_strict (xs : Row) (s : Step) (hs : s ∈ row xs) : s.hits.Pairwise (· < ·) := by
  rw [row,List.mem_flatMap] at hs
  obtain ⟨b,_,ht0⟩ := hs
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ht0
  have h := scan_strict _ _ _ _ ht
  have he := (scan_slots _ _ _ _ ht).2.1
  cases b
  · exact h
  · exact List.pairwise_cons.mpr ⟨fun z hz => (he z hz).1,h⟩

def before (a b : Label) := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem cert_strict (k d m : ℕ) (xs : Row) (hx : xs.length = m * 2 ^ d)
    (c : Cert) (hc : c ∈ trees k d xs) : c.Pairwise before := by
  induction k generalizing d xs c with
  | zero =>
    rw [trees] at hc
    split at hc
    · simp at hc
    · rw [List.mem_singleton.mp hc]
      exact List.Pairwise.nil
  | succ k ih =>
    rw [trees,List.mem_flatMap] at hc
    obtain ⟨s,hs,ht0⟩ := hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ht0
    have hlen : s.next.length = m * 2^(d+1) := by
      rw [(row_slots _ _ hs).2.2,hx,pow_succ']; ac_rfl
    rw [attach,List.pairwise_append,List.pairwise_map]
    refine ⟨(row_strict _ _ hs).imp (fun h => Or.inr ⟨rfl,h⟩),ih _ _ hlen _ ht,?_⟩
    intro u hu v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    exact Or.inl (((label_bounds_gen _ _ _ _ hlen _ ht).2 v hv).1)

theorem cert_payers_all {a : Family} {c : Cert} (ha : a.valid) (hq : q ≤ a.lo)
    (hc : c ∈ a.certs q) (ps : Fin q → PathID) (ho : occurs (pathSet p ps) a.l a.v c)
    (d : Fin q) : ∃ j ∈ c, pays a.l a.v (pathOf p (ps d)) j := by
  obtain ⟨ht,⟨hl,_⟩,hu⟩ := Finset.mem_filter.mp hc
  obtain ⟨f,hf⟩ := exists_payers p ps ha.1 ha.2.1 ha.2.2 (List.mem_toFinset.mp ht) ho
  have hs : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective,by rw [Fintype.card_fin,Fintype.card_fin]; omega⟩
  obtain ⟨j,rfl⟩ := hs.2 d
  exact ⟨_,c.get_mem j,hf j⟩

theorem cert_subset {a : Family} {c e : Cert} (ha : a.valid) (hq : q ≤ a.lo)
    (hc : c ∈ a.certs q) (he : e ∈ a.certs q) (ps : Fin q → PathID)
    (ho : occurs (pathSet p ps) a.l a.v c) (ho' : occurs (pathSet p ps) a.l a.v e) :
    ∀ u ∈ c, u ∈ e := by
  intro u hu
  obtain ⟨_,⟨d,rfl⟩,hd⟩ := ho u hu
  obtain ⟨v,hv,hv'⟩ := cert_payers_all p ha hq he ps ho' d
  have bounds (t : Cert) (ht : t ∈ a.certs q) (z : Label) (hz : z ∈ t) :
      z.2 ≤ a.xs.length * 2^z.1 ∧ z.1 ≤ 9 ∧ a.xs.length * 2^z.1 ≤ 512 := by
    have h := (label_bounds_gen _ 0 a.xs.length _ (by simp)
      t (List.mem_toFinset.mp (Finset.mem_filter.mp ht).1)).2 z hz
    have hk := ha.2.1
    exact ⟨h.2.2,by omega,
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : z.1 ≤ a.k-1))).trans ha.2.2⟩
  obtain ⟨hu1,hu2,hu3⟩ := bounds c hc u hu
  obtain ⟨hv1,hv2,hv3⟩ := bounds e he v hv
  have hd' : pays a.l a.v (pathOf p (ps d)) u := hd
  have huv : u = v := by
    rcases le_total u.1 v.1 with h|h
    · exact ordered_unique_gen _ ha.1 hu1 hv1 h hv2 hv3 hd' hv'
    · exact (ordered_unique_gen _ ha.1 hv1 hu1 h hu2 hu3 hv' hd').symm
  exact huv.symm ▸ hv

theorem unique_cert {a : Family} {c e : Cert} (ha : a.valid) (hq : q ≤ a.lo)
    (hc : c ∈ a.certs q) (he : e ∈ a.certs q) (ps : Fin q → PathID)
    (ho : occurs (pathSet p ps) a.l a.v c) (ho' : occurs (pathSet p ps) a.l a.v e) :
    c = e := by
  have h₁ := List.mem_toFinset.mp (Finset.mem_filter.mp hc).1
  have h₂ := List.mem_toFinset.mp (Finset.mem_filter.mp he).1
  have h₃ := (label_bounds_gen _ _ a.xs.length _ (by simp) _ h₁).1
  have h₄ := (label_bounds_gen _ _ a.xs.length _ (by simp) _ h₂).1
  refine List.Perm.eq_of_pairwise ?_ (cert_strict _ _ a.xs.length _ (by simp) _ h₁)
    (cert_strict _ _ a.xs.length _ (by simp) _ h₂)
    ((List.perm_ext_iff_of_nodup h₃ h₄).mpr fun u =>
      ⟨cert_subset p ha hq hc he ps ho ho' u, cert_subset p ha hq he hc ps ho' ho u⟩)
  intro u v _ _ h₅ h₆
  unfold before at h₅ h₆
  omega

theorem only_assignment {a : Family} {c : Cert} (ha : a.valid) (hq : q ≤ a.lo)
    (hc : c ∈ a.certs q) (ps : Fin q → PathID) (f g : Fin c.length ↪ Fin q)
    (hf : ∀ j, demand p a.l a.v c j (ps (f j)))
    (hg : ∀ j, demand p a.l a.v c j (ps (g j))) : f = g := by
  obtain ⟨ht,⟨hl,_⟩,hu⟩ := Finset.mem_filter.mp hc
  have hs : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨g.injective,by rw [Fintype.card_fin,Fintype.card_fin]; omega⟩
  have hm := List.mem_toFinset.mp ht
  have hn := (label_bounds_gen _ _ a.xs.length _ (by simp) _ hm).1
  ext j
  obtain ⟨k,hk⟩ := hs.2 (f j)
  have hf' := hf j
  rw [← hk] at hf'
  have he : j = k := hn.get_inj_iff.mp
    (pays_unique_gen ha.2.1 ha.2.2 hm _ ha.1 (c.get_mem j) (c.get_mem k) hf' (hg k))
  exact congrArg Fin.val (by rw [he,hk,he])

open Classical
theorem price_saturated {a : Family} {c : Cert} (ha : a.valid) (hq : q ≤ a.lo)
    (hc : c ∈ a.certs q) (i : ℕ) :
    price p x q i a.l a.v c =
      avgPaths q (fun ps => if occurs (pathSet p ps) a.l a.v c then gain p x ps i else 0) := by
  have hm := List.mem_toFinset.mp (Finset.mem_filter.mp hc).1
  rw [price_eq, ← avgPaths_sum]
  apply congrArg (avgPaths q)
  funext ps
  by_cases h : occurs (pathSet p ps) a.l a.v c
  · obtain ⟨f,hf⟩ := exists_payers p ps ha.1 ha.2.1 ha.2.2 hm h
    rw [if_pos h,Finset.sum_eq_single f _ (by simp),assigned,if_pos hf]
    intro g _ hg
    exact if_neg fun he => hg (only_assignment p ha hq hc ps _ _ he hf)
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro g _
    apply if_neg
    intro hg
    apply h
    intro u hu
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
    exact ⟨pathOf p (ps (g j)), ⟨g j,rfl⟩, hg j⟩

theorem cutCost_saturated {a : Family} {c : Cert} (ha : a.valid) (hq : q ≤ a.lo)
    (hc : c ∈ a.certs q) (i : ℕ) :
    cutCost p x q i a c =
      avgPaths q (fun ps => if occurs (pathSet p ps) a.l a.v c then gain p x ps i else 0) := by
  refine le_antisymm ((cutCost_le p x _ _ _ _).trans (price_saturated p x ha hq hc i).le) ?_
  exact cutCost_bound p x q i a ha c (List.mem_toFinset.mp (Finset.mem_filter.mp hc).1)

theorem saturated {a : Family} (ha : a.valid) (hq : q ≤ a.lo) (i : ℕ) :
    splitTotal p x q i a =
      avgPaths q (fun ps => if Family.hit (pathSet p ps) a then gain p x ps i else 0) := by
  rw [splitTotal,if_pos ha]
  have h : (∑ c ∈ a.certs q, cutCost p x q i a c) =
      ∑ c ∈ a.certs q,
        avgPaths q (fun ps => if occurs (pathSet p ps) a.l a.v c then gain p x ps i else 0) :=
    Finset.sum_congr rfl fun c hc => cutCost_saturated p x ha hq hc i
  rw [h,← avgPaths_sum]
  apply congrArg (avgPaths q)
  funext ps
  split
  · rename_i he
    obtain ⟨_,c,hc,hlen,ho⟩ := he
    obtain ⟨f,_⟩ := exists_payers p ps ha.1 ha.2.1 ha.2.2 hc ho
    have hc' : c ∈ a.certs q := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc,hlen,
      by simpa using Fintype.card_le_of_embedding f⟩
    rw [Finset.sum_eq_single c _ (fun hn => False.elim (hn hc')), if_pos ho]
    intro e he hne
    exact if_neg fun ho' => hne (unique_cert p ha hq he hc' ps ho' ho)
  · rename_i hn
    refine Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨ht,hl,_⟩ := Finset.mem_filter.mp hc
    exact if_neg fun ho => hn ⟨ha,c,List.mem_toFinset.mp ht,hl,ho⟩

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
