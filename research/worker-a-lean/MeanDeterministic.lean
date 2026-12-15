import MeanForced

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


def paidBit (ps : Fin q → PathID) (a : Family) (d j : ℕ) : Bool :=
  decide (∃ n : Fin q, (pathOf p (ps n)).index (a.l+d) = slot (a.l+d) a.v j)

theorem paidBit_iff (ps : Fin q → PathID) (a : Family) (d j : ℕ) :
    paidBit p ps a d j = true ↔ onPath (pathSet p ps) (a.l+d) (slot (a.l+d) a.v j) := by
  rw [paidBit,decide_eq_true_eq]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨_,⟨n,rfl⟩,hn⟩
  · rintro ⟨_,⟨n,rfl⟩,hn⟩
    exact ⟨n,hn⟩

theorem forced_cert {a : Family} {c : Cert} (ha : a.valid) (hq : q ≤ a.lo)
    (hc : c ∈ a.certs q) (ps : Fin q → PathID)
    (ho : occurs (pathSet p ps) a.l a.v c) : pick (paidBit p ps a) a.k 0 a.xs = some c := by
  have ht := List.mem_toFinset.mp (Finset.mem_filter.mp hc).1
  apply pick_eq _ _ _ a.xs.length _ (by simp) _ ht
  intro u _ hu hu1
  constructor
  · exact fun h => (paidBit_iff ..).mpr (ho _ h)
  intro h
  obtain ⟨n,hn⟩ := of_decide_eq_true h
  obtain ⟨v,hv,hv'⟩ := cert_payers_all p ha hq hc ps ho n
  have hk := ha.2.1
  obtain ⟨_,hv0,hv1⟩ := (label_bounds_gen _ 0 a.xs.length _ (by simp) _ ht).2 v hv
  have hle (d : ℕ) (hd : d < 0 + a.k) : a.xs.length * 2^d ≤ 512 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : d ≤ a.k-1))).trans ha.2.2
  have hd : pays a.l a.v (pathOf p (ps n)) u := hn
  have huv : u = v := by
    rcases le_total u.1 v.1 with he|he
    · exact ordered_unique_gen _ ha.1 hu1 hv1 he (by omega) (hle _ hv0) hd hv'
    · exact (ordered_unique_gen _ ha.1 hv1 hu1 he (by omega) (hle _ hu) hv' hd).symm
  exact huv.symm ▸ hv

def hasCert (ps : Fin q → PathID) (a : Family) : Bool :=
  match pick (paidBit p ps a) a.k 0 a.xs with
  | none => false
  | some c => decide ((a.lo ≤ c.length ∧ (a.terminal = true → ∃ u ∈ c, u.1+1 = a.k)) ∧
      ∀ u ∈ c, paidBit p ps a u.1 u.2 = true)

theorem hasCert_iff (ps : Fin q → PathID) {a : Family} (ha : a.valid) (hq : q ≤ a.lo) :
    hasCert p ps a = true ↔ Family.hit (pathSet p ps) a := by
  constructor
  · unfold hasCert
    split
    · simp
    · rename_i c hc
      rw [decide_eq_true_eq]
      exact fun h => ⟨ha,c,pick_mem _ _ _ _ _ hc,h.1,
        fun u hu => (paidBit_iff ..).mp (h.2 u hu)⟩
  · rintro ⟨_,c,hc,hlen,ho⟩
    obtain ⟨f,_⟩ := exists_payers p ps ha.1 ha.2.1 ha.2.2 hc ho
    have hc' : c ∈ a.certs q := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc,hlen,
      by simpa using Fintype.card_le_of_embedding f⟩
    unfold hasCert
    rw [forced_cert p ha hq hc' ps ho]
    exact decide_eq_true ⟨hlen,fun u hu => (paidBit_iff ..).mpr (ho u hu)⟩

noncomputable def scanPrice (q m : ℕ) : ℚ :=
  (∑ i ∈ Finset.Ico m 47, localSum p x q i) +
    avgPaths q fun ps => ∑ a ∈ deepCases 0,
      if hasCert p ps a then value p x ps m - value p x ps a.l else 0

theorem reduced_eq_scanPrice (q m : ℕ) (hq : q ≤ 11) :
    reduced p x q m = scanPrice p x q m := by
  rw [reduced,scanPrice,avgPaths_sum]
  apply congrArg ((∑ i ∈ Finset.Ico m 47, localSum p x q i) + ·)
  refine Finset.sum_congr rfl (fun a ha => ?_)
  obtain ⟨_,hv,hl,_,_⟩ := deep_shape _ ha
  unfold deepDelta
  apply congrArg (avgPaths q)
  funext ps
  classical
  exact if_congr (hasCert_iff p ps hv (show q ≤ a.lo by omega)).symm rfl rfl

theorem rowPrice_eleven :
    rowPrice p 11 = seamDirectExact 11 + ringCombBothDirectExact 11 +
      avgPaths1 (fun y => scanPrice p y 11 6) := by
  rw [price_eleven]
  simp_rw [reduced_eq_scanPrice p _ 11 6 le_rfl]

theorem eleven_of_scan
    (h : seamDirectExact 11 + ringCombBothDirectExact 11 +
      avgPaths1 (fun y => scanPrice origin y 11 6) ≤ 73377005 / 10^42) :
    RowMean origin 10 := by
  apply eleven_of_split
  rw [split_interval origin 11 6 (by decide) (by decide)]
  simp_rw [reduced_eq_scanPrice origin _ 11 6 le_rfl]
  exact h
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
