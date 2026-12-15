import MeanDeterministic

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

def quota (a : Family) (m : ℕ) : Family := { a with lo := m }

def firstPaths (m : ℕ) (ps : Fin q → PathID) (j : Fin m) : PathID :=
  if h : j.val < q then ps ⟨j.val,h⟩ else 0

theorem firstPaths_eq {m : ℕ} (h : m ≤ q) (ps : Fin q → PathID) :
    firstPaths m ps = ps ∘ Fin.castLEEmb h := by
  funext j
  rw [firstPaths,dif_pos (lt_of_lt_of_le j.isLt h)]
  rfl

theorem cert_fiber {a : Family} {m : ℕ} (hm : m ∈ Finset.Icc a.lo q) :
    (a.certs q).filter (fun c => c.length = m) = (quota a m).certs m := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hm
  ext c
  constructor
  · intro h
    obtain ⟨hc,he⟩ := Finset.mem_filter.mp h
    obtain ⟨ht,⟨_,hz⟩,_⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨ht,⟨he.ge,hz⟩,he.le⟩
  · intro h
    obtain ⟨ht,⟨hl',hz⟩,hu'⟩ := Finset.mem_filter.mp h
    have he : c.length = m := le_antisymm hu' hl'
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht,⟨by omega,hz⟩,by omega⟩,he⟩

theorem price_perms {m : ℕ} (h : m ≤ q) (i l v : ℕ) (c : Cert) (hc : c.length = m) :
    price p x q i l v c =
      (q.choose m : ℚ) * ∑ f : Fin c.length ↪ Fin m,
        avgPaths q (assigned p x (demand p l v c) i (f.trans (Fin.castLEEmb h))) := by
  subst m
  have eq (f : Fin c.length ↪ Fin c.length) :
      avgPaths q (assigned p x (demand p l v c) i (f.trans (Fin.castLEEmb h))) =
      avgPaths q (assigned p x (demand p l v c) i (Fin.castLEEmb h)) :=
    assigned_eq p x _ i _ _
  rw [price,dif_pos h,← assigned_factor]
  simp_rw [eq]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,
    Nat.descFactorial_self,nsmul_eq_mul,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  ring

theorem first_sum {m : ℕ} (h : m ≤ q) {a : Family} (ha : a.valid)
    {c : Cert} (hc : c ∈ (quota a m).certs m) (ps : Fin q → PathID) (i : ℕ) :
    (∑ f : Fin c.length ↪ Fin m, assigned p x (demand p a.l a.v c) i
      (f.trans (Fin.castLEEmb h)) ps) =
      if occurs (pathSet p (firstPaths m ps)) a.l a.v c then gain p x ps i else 0 := by
  rw [firstPaths_eq h]
  have hm := List.mem_toFinset.mp (Finset.mem_filter.mp hc).1
  by_cases ho : occurs (pathSet p (ps ∘ Fin.castLEEmb h)) a.l a.v c
  · obtain ⟨f,hf⟩ := exists_payers p (ps ∘ Fin.castLEEmb h) ha.1 ha.2.1 ha.2.2 hm ho
    rw [if_pos ho,Finset.sum_eq_single f _ (by simp)]
    · exact if_pos hf
    intro g _ hg
    exact if_neg fun he => hg (only_assignment p (a:=quota a m) ha le_rfl hc
      (ps ∘ Fin.castLEEmb h) _ _ he hf)
  · rw [if_neg ho]
    apply Finset.sum_eq_zero
    intro g _
    apply if_neg
    intro hg
    apply ho
    intro u hu
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
    exact ⟨_, ⟨g j,rfl⟩, hg j⟩

theorem sum_occurs {a : Family} (ha : a.valid) (hq : q ≤ a.lo)
    (ps : Fin q → PathID) (z : ℚ) :
    (∑ c ∈ a.certs q, if occurs (pathSet p ps) a.l a.v c then z else 0) =
      if hasCert p ps a then z else 0 := by
  rw [if_congr (hasCert_iff p ps ha hq) rfl rfl]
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

theorem price_prefix {m : ℕ} (h : m ≤ q) {a : Family} (ha : a.valid)
    {c : Cert} (hc : c ∈ (quota a m).certs m) (i : ℕ) :
    price p x q i a.l a.v c =
      (q.choose m : ℚ) * avgPaths q (fun ps =>
        if occurs (pathSet p (firstPaths m ps)) a.l a.v c then gain p x ps i else 0) := by
  obtain ⟨_,⟨hl,_⟩,hu⟩ := Finset.mem_filter.mp hc
  rw [price_perms p x h i _ _ _ (le_antisymm hu hl),← avgPaths_sum]
  apply congrArg ((q.choose m : ℚ) * ·)
  apply congrArg (avgPaths q)
  funext ps
  exact first_sum p x h ha hc ps i

/-- One prefix scan per admissible size. Every donor still participates in the gain. -/
noncomputable def quotaPrice (q i : ℕ) (a : Family) : ℚ :=
  ∑ m ∈ Finset.Icc a.lo q, (q.choose m : ℚ) * avgPaths q (fun ps =>
      if hasCert p (firstPaths m ps) (quota a m) then gain p x ps i else 0)

theorem total_eq_quotaPrice (q i : ℕ) {a : Family} (ha : a.valid) :
    total p x q i a = quotaPrice p x q i a := by
  have h : ∀ c ∈ a.certs q, List.length c ∈ Finset.Icc a.lo q := by
    intro c hc
    obtain ⟨_,⟨hl,_⟩,hu⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_Icc.mpr ⟨hl,hu⟩
  rw [total,← Finset.sum_fiberwise_of_maps_to h,quotaPrice]
  apply Finset.sum_congr rfl
  intro m hm
  rw [cert_fiber hm]
  have hu := (Finset.mem_Icc.mp hm).2
  refine (Finset.sum_congr rfl (fun _ hc => price_prefix p x hu ha hc i)).trans ?_
  rw [← Finset.mul_sum,← avgPaths_sum]
  apply congrArg ((q.choose m : ℚ) * ·)
  apply congrArg (avgPaths q)
  funext ps
  exact sum_occurs p (a:=quota a m) ha le_rfl (firstPaths m ps) (gain p x ps i)

theorem split_le_quotaPrice (q i : ℕ) {a : Family} (ha : a.valid) :
    splitTotal p x q i a ≤ quotaPrice p x q i a :=
  (split_le p x q i a).trans_eq (total_eq_quotaPrice p x q i ha)
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
