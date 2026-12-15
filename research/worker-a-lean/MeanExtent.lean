import MeanCases

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb MeanMarginal
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
variable {q m : ℕ} (p : Pos) (x : PathID)

/-- Depth actually used by a certificate. -/
def extent (c : Cert) : ℕ := c.toFinset.sup (fun u => u.1+1)

theorem truncate_tree (k d : ℕ) (xs : Row) (c : Cert) (hc : c ∈ trees k d xs)
    (n : ℕ) (hn : n ≤ k) (hl : ∀ u ∈ c, d ≤ u.1 ∧ u.1 < d+n) :
    c ∈ trees n d xs := by
  induction n generalizing k d xs c with
  | zero =>
    have he : c = [] := by
      cases c with
      | nil => rfl
      | cons a cs => have := hl a (by simp); omega
    subst c
    have hx : active xs = 0 := by
      by_contra! hp
      have := trees_length_ge_active _ _ _ _ hc (by omega)
      simp at this
    simp [trees,(active_empty _).mp hx]
  | succ n ih =>
    obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    rw [trees,List.mem_flatMap] at hc ⊢
    obtain ⟨s,hs,hm⟩ := hc
    obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hm
    refine ⟨s,hs,List.mem_map.mpr ⟨tail,ih k (d+1) s.next tail ht (by omega) ?_,rfl⟩⟩
    intro u hu
    have h := hl u (List.mem_append.mpr (.inr hu))
    have hd : ∀ (k d : ℕ) (xs : Row) (c : Cert), c ∈ trees k d xs →
        ∀ u ∈ c, d ≤ u.1 := by
      intro K
      induction K with
      | zero =>
        intro d xs c hc
        rw [trees] at hc
        split at hc
        · simp at hc
        · have he : c = [] := List.mem_singleton.mp hc
          simp [he]
      | succ K ih =>
        intro d xs c hc u hu
        rw [trees,List.mem_flatMap] at hc
        obtain ⟨s,_,hm⟩ := hc
        obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hm
        rcases List.mem_append.mp hu with hm|hm
        · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
          exact le_rfl
        · exact (Nat.le_succ _).trans (ih _ _ _ ht u hm)
    exact ⟨hd _ _ _ _ ht u hu,by omega⟩

theorem extent_spec {k : ℕ} {xs : Row} {c : Cert} (hc : c ∈ trees k 0 xs) :
    extent c ≤ k ∧ c ∈ trees (extent c) 0 xs := by
  have h := (label_bounds_gen k 0 xs.length xs (by simp) c hc).2
  have he : extent c ≤ k := by
    apply Finset.sup_le
    intro u hu
    have := (h u (List.mem_toFinset.mp hu)).2.1
    omega
  refine ⟨he,truncate_tree k 0 xs c hc _ he ?_⟩
  intro u hu
  exact ⟨Nat.zero_le _,by
    rw [Nat.zero_add]
    exact Finset.le_sup (f:=fun u : Label => u.1+1) (List.mem_toFinset.mpr hu)⟩

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
