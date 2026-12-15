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

/-- Avoid constructing any subtree whose next row cannot be paid for.
Even a nonempty row needs one more donor than its active count. -/
def capped : ℕ → ℕ → Row → ℕ → List Cert
  | 0, d, xs, _ => trees 0 d xs
  | k+1, d, xs, room =>
    if 0 < active xs ∧ room < active xs + 1 then []
    else (row xs).flatMap fun s =>
      if s.hits.length ≤ room then
        (capped k (d+1) s.next (room - s.hits.length)).map (attach d s)
      else []

theorem mem_capped (k d : ℕ) (xs : Row) (room : ℕ) (c : Cert) :
    c ∈ capped k d xs room ↔ c ∈ trees k d xs ∧ c.length ≤ room := by
  induction k generalizing d xs room c with
  | zero =>
    rw [capped,trees]
    split
    · simp
    · simp
      rintro rfl
      simp
  | succ k ih =>
    rw [capped]
    split
    · rename_i h
      exact ⟨by simp,fun hc => False.elim
        (h.2.not_ge ((trees_length_ge_active _ _ _ _ hc.1 h.1).trans hc.2))⟩
    rw [trees,List.mem_flatMap,List.mem_flatMap]
    constructor
    · rintro ⟨s,hs,hm⟩
      split at hm
      · rename_i hr
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
        obtain ⟨ht,hl⟩ := (ih ..).mp ht
        exact ⟨⟨s,hs,List.mem_map.mpr ⟨t,ht,rfl⟩⟩,by
          rw [attach,List.length_append,List.length_map]; omega⟩
      · simp at hm
    · rintro ⟨⟨s,hs,hm⟩,hlen⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      rw [attach,List.length_append,List.length_map] at hlen
      refine ⟨s,hs,?_⟩
      rw [if_pos (by omega : s.hits.length ≤ room)]
      exact List.mem_map.mpr ⟨t,(ih ..).mpr ⟨ht,by omega⟩,rfl⟩

theorem family_capped (a : Family) (q : ℕ) :
    a.certs q = (capped a.k 0 a.xs q).toFinset.filter (fun c =>
      a.lo ≤ c.length ∧ (a.terminal = true → ∃ u ∈ c, u.1+1 = a.k)) := by
  ext c
  simp only [Family.certs,Finset.mem_filter,List.mem_toFinset,mem_capped]
  tauto

/-- The label probability depends on the depth of each individual leaf.
A bound at the root would discard that information. -/
def leafMass (t : ℕ) (c : Cert) : ℚ :=
  ∏ j : Fin c.length, marginal (t + (c.get j).1)

theorem mass_le {t v : ℕ} {k : ℕ} {xs : Row} {c : Cert}
    (ht : t+k ≤ 40) (hc : c ∈ trees k 0 xs) :
    mass (demand p (10+t) v c) ≤ leafMass t c := by
  unfold mass leafMass
  refine Finset.prod_le_prod (fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity)) fun j _ => ?_
  have hlt : (c.get j).1 < k := by
    simpa only [zero_add] using
      ((label_bounds_gen k 0 xs.length xs (by simp) c hc).2 _ (c.get_mem j)).2.1
  have ha : allowed (demand p (10+t) v c) j =
      Finset.univ.filter (fun a => (pathOf p a).index (10+(t+(c.get j).1)) =
        slot (10+t+(c.get j).1) v (c.get j).2) := by
    ext a
    simp [allowed,demand,pays,Nat.add_assoc]
  rw [ha]
  exact pos_le_path p _ _ (by omega)

theorem conditioned_nn (P : Fin m → PathID → Prop) (i : ℕ) (f : Fin m ↪ Fin q) :
    0 ≤ conditioned p x P i f := by
  unfold conditioned
  exact div_nonneg (Finset.sum_nonneg fun a _ => avgPaths_nonneg _ fun ys =>
    gain_nonneg p x _ i) (Nat.cast_nonneg _)

theorem bound_family (q i : ℕ) (a : Family) (hl : 10 ≤ a.l) (hu : a.l+a.k ≤ 50)
    (B : Cert → ℚ)
    (hB : ∀ c ∈ a.certs q, ∀ h : c.length ≤ q,
      conditioned p x (demand p a.l a.v c) i (Fin.castLEEmb h) ≤ B c) :
    total p x q i a ≤ ∑ c ∈ a.certs q,
      (q.descFactorial c.length : ℚ) * (leafMass (a.l-10) c * B c) := by
  refine Finset.sum_le_sum fun c hc => ?_
  obtain ⟨ht,_,hlen⟩ := Finset.mem_filter.mp hc
  have hm : mass (demand p a.l a.v c) ≤ leafMass (a.l-10) c := by
    have h := mass_le p (v:=a.v) (t:=a.l-10) (k:=a.k) (by omega) (List.mem_toFinset.mp ht)
    rwa [show 10+(a.l-10)=a.l by omega] at h
  have hp : 0 ≤ leafMass (a.l-10) c := Finset.prod_nonneg fun _ _ => marginal_nn _
  rw [price,dif_pos hlen]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hm (hB c hc hlen)
    (conditioned_nn p x _ _ _) hp) (Nat.cast_nonneg _)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
