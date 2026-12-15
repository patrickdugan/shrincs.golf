import MeanJoint

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb MeanMarginal
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
variable {q m : ℕ} (p : Pos) (x : PathID)

/-- If a shorter recovery failed, the actual tree has a label in
the last layer. This excludes shorter successful trees even when they
have the same number of leaves as a deep tree. -/
theorem terminal_tree (S : Set Route) (k l v d : ℕ) (xs : Row)
    (hk : 0 < k) (hr : ready S k (l+d) v 0 xs)
    (hn : ¬ ready S (k-1) (l+d) v 0 xs) :
    ∃ c ∈ trees k d xs, occurs S l v c ∧ active xs + k ≤ c.length ∧
      ∃ u ∈ c, u.1 + 1 = d+k := by
  induction k generalizing d xs with
  | zero => omega
  | succ k ih =>
    have ha : 0 < active xs := by
      by_contra! h
      exact hn (ready_empty _ _ _ _ _ ((active_empty _).mp (by omega)))
    obtain ⟨s,hs,hp,he⟩ := actual_row S (l+d) v xs
    have hstep := (he k).mp hr
    rw [Nat.add_assoc] at hstep
    have cost := row_demand xs s hs ha
    cases k with
    | zero =>
      have hz := (ready_zero ..).mp hstep
      have hnext := (active_empty _).mpr hz
      have htail : [] ∈ trees 0 (d+1) s.next := by simp [trees,hz]
      refine ⟨attach d s [],List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨[],htail,rfl⟩⟩,
        occurs_pre hp (by simp [occurs]),?_,?_⟩
      · simp only [attach,List.length_append,List.length_map,List.length_nil]; omega
      · have hm : 0 < s.hits.length := by omega
        exact ⟨(d,s.hits[0]),by simp [attach],rfl⟩
    | succ k =>
      have hn' : ¬ ready S (k+1-1) (l+(d+1)) v 0 s.next := by
        rw [←Nat.add_assoc,Nat.add_sub_cancel,←he]
        exact hn
      obtain ⟨c,hm,ho,hl,u,hu,hend⟩ := ih (d+1) _ (by omega) hstep hn'
      refine ⟨attach d s c,List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨c,hm,rfl⟩⟩,
        occurs_pre hp ho,?_,u,List.mem_append.mpr (.inr hu),by omega⟩
      rw [attach,List.length_append,List.length_map]
      omega

/-- A tree family, with the root, search depth, required starting vertices
and minimum number of distinct paying paths fixed. -/
structure Family where
  l : ℕ
  v : ℕ
  k : ℕ
  xs : Row
  lo : ℕ
  terminal : Bool
  deriving DecidableEq

def Family.valid (a : Family) : Prop :=
  10 ≤ a.l ∧ a.k ≤ 10 ∧ a.xs.length * 2 ^ (a.k - 1) ≤ 512

def Family.certs (a : Family) (q : ℕ) : Finset Cert :=
  (trees a.k 0 a.xs).toFinset.filter (fun c => (a.lo ≤ c.length ∧ (a.terminal = true → ∃ u ∈ c, u.1+1 = a.k)) ∧ c.length ≤ q)

def Family.hit (S : Set Route) (a : Family) : Prop :=
  a.valid ∧ ∃ c ∈ trees a.k 0 a.xs, (a.lo ≤ c.length ∧ (a.terminal = true → ∃ u ∈ c, u.1+1 = a.k)) ∧ occurs S a.l a.v c

noncomputable def total (q i : ℕ) (a : Family) : ℚ :=
  ∑ c ∈ a.certs q, price p x q i a.l a.v c

open Classical in
theorem family_le_with (q i : ℕ) (a : Family) (C : Cert → ℚ)
    (hb : a.valid → ∀ c ∈ trees a.k 0 a.xs,
      avgPaths q (fun ps => if occurs (pathSet p ps) a.l a.v c then gain p x ps i else 0) ≤ C c) :
    avgPaths q (fun ps => if Family.hit (pathSet p ps) a then gain p x ps i else 0) ≤
      (if a.valid then ∑ c ∈ a.certs q, C c else total p x q i a) := by
  split
  · rename_i hv
    let Y := fun (c : Cert) (ps : Fin q → PathID) =>
      if occurs (pathSet p ps) a.l a.v c then gain p x ps i else 0
    have hn (c : Cert) (ps : Fin q → PathID) : 0 ≤ Y c ps := by
      unfold Y
      split
      · exact gain_nonneg p x ps i
      · exact le_rfl
    have ht (c : Cert) (hc : c ∈ a.certs q) :
        avgPaths q (Y c) ≤ C c :=
      hb hv c
        (List.mem_toFinset.mp (Finset.mem_filter.mp hc).1)
    apply le_trans _ (Finset.sum_le_sum ht)
    rw [← avgPaths_sum]
    refine avgPaths_mono q fun ps => ?_
    split
    · rename_i h
      obtain ⟨_,c,hc,hlen,ho⟩ := h
      obtain ⟨f,_⟩ := exists_payers p ps hv.1 hv.2.1 hv.2.2 hc ho
      have hq : c.length ≤ q := by simpa using Fintype.card_le_of_embedding f
      have hm : c ∈ a.certs q :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc,hlen,hq⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun c => Y c ps) (fun c _ => hn c ps) hm)
      rw [show Y c ps = gain p x ps i from if_pos ho]
    · exact Finset.sum_nonneg fun c _ => hn c ps
  · rename_i hv
    refine le_trans (b := (0 : ℚ)) ?_ (Finset.sum_nonneg fun c _ => price_nn p x q i _ _ c)
    have h (ps : Fin q → PathID) : ¬Family.hit (pathSet p ps) a := fun hh => hv hh.1
    simp [avgPaths,h]

open Classical in
theorem family_le (q i : ℕ) (a : Family) :
    avgPaths q (fun ps => if Family.hit (pathSet p ps) a then gain p x ps i else 0) ≤
      total p x q i a := by
  have h := family_le_with p x q i a (price p x q i a.l a.v)
    (fun hv _ hc => weighted_occurs p x q i hv.1 hv.2.1 hv.2.2 hc)
  simpa only [total,ite_self] using h

theorem deep_hit {S : Set Route} (u : Fin 30) (y : Fin RING_M)
    (h : deep S (10+u.val) y.val) :
    Family.hit S ⟨10+u.val,y.val,10,[true],11,true⟩ := by
  obtain ⟨c,hc,ho,hlen,hend⟩ := terminal_tree _ 10 (10+u.val) y.val 0 [true] (by decide)
    ((single_ready y.isLt 10).mpr h.1) (fun r => h.2 ((single_ready y.isLt 9).mp r))
  exact ⟨⟨Nat.le_add_right _ _,le_rfl,by change 1 * 2 ^ (10 - 1) ≤ 512; decide⟩,c,hc,
    ⟨hlen,fun _ => hend⟩,ho⟩

theorem deep_eleven (u : Fin 30) (y : Fin RING_M)
    (ps : Fin 11 → PathID) (h : deep (pathSet p ps) (10+u.val) y.val) :
    ∃ c ∈ trees 10 0 [true], c.length = 11 ∧
      ∃ f : Fin c.length ↪ Fin 11, Function.Surjective f ∧
        ∀ j, demand p (10+u.val) y.val c j (ps (f j)) := by
  obtain ⟨ha,c,hc,⟨hl,_⟩,ho⟩ := deep_hit u y h
  change 11 ≤ c.length at hl
  obtain ⟨f,hf⟩ := exists_payers p ps ha.1 ha.2.1 ha.2.2 hc ho
  have hq : c.length ≤ 11 := by simpa using Fintype.card_le_of_embedding f
  have eq : c.length = 11 := by omega
  refine ⟨c,hc,eq,f,?_,hf⟩
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective,by simp [eq]⟩ |>.2

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
