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

/-- A tree family, with the root, search depth, required starting vertices
and minimum number of distinct paying paths fixed. -/
structure Family where
  l : ℕ
  v : ℕ
  k : ℕ
  xs : Row
  lo : ℕ
  deriving DecidableEq

def Family.valid (a : Family) : Prop :=
  10 ≤ a.l ∧ a.k ≤ 10 ∧ a.xs.length * 2 ^ (a.k - 1) ≤ 512

def Family.certs (a : Family) (q : ℕ) : Finset Cert :=
  (trees a.k 0 a.xs).toFinset.filter (fun c => a.lo ≤ c.length ∧ c.length ≤ q)

def Family.hit (S : Set Route) (a : Family) : Prop :=
  a.valid ∧ ∃ c ∈ trees a.k 0 a.xs, a.lo ≤ c.length ∧ occurs S a.l a.v c

noncomputable def total (q i : ℕ) (a : Family) : ℚ :=
  ∑ c ∈ a.certs q, price p x q i a.l a.v c

open Classical in
theorem family_le (q i : ℕ) (a : Family) :
    avgPaths q (fun ps => if Family.hit (pathSet p ps) a then gain p x ps i else 0) ≤
      total p x q i a := by
  by_cases hv : a.valid
  · let Y := fun (c : Cert) (ps : Fin q → PathID) =>
      if occurs (pathSet p ps) a.l a.v c then gain p x ps i else 0
    have hn (c : Cert) (ps : Fin q → PathID) : 0 ≤ Y c ps := by
      unfold Y
      split
      · exact gain_nonneg p x ps i
      · exact le_rfl
    have ht (c : Cert) (hc : c ∈ a.certs q) :
        avgPaths q (Y c) ≤ price p x q i a.l a.v c :=
      weighted_occurs p x q i hv.1 hv.2.1 hv.2.2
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
  · refine le_trans (b := (0 : ℚ)) ?_ (Finset.sum_nonneg fun c _ => price_nn p x q i _ _ c)
    have h (ps : Fin q → PathID) : ¬Family.hit (pathSet p ps) a := fun hh => hv hh.1
    simp [avgPaths,h]

theorem deep_hit {S : Set Route} (u : Fin 30) (y : Fin RING_M)
    (h : deep S (10+u.val) y.val) :
    Family.hit S ⟨10+u.val,y.val,10,[true],11⟩ := by
  obtain ⟨c,hc,ho,_,hlen⟩ := actual_tree _ 10 (10+u.val) y.val 0 [true]
    ((single_ready y.isLt 10).mpr h.1)
  exact ⟨⟨Nat.le_add_right _ _,le_rfl,by change 1 * 2 ^ (10 - 1) ≤ 512; decide⟩,c,hc,
    hlen (by decide) (fun r => h.2 ((single_ready y.isLt 9).mp r)),ho⟩

theorem deep_eleven (u : Fin 30) (y : Fin RING_M)
    (ps : Fin 11 → PathID) (h : deep (pathSet p ps) (10+u.val) y.val) :
    ∃ c ∈ trees 10 0 [true], c.length = 11 ∧
      ∃ f : Fin c.length ↪ Fin 11, Function.Surjective f ∧
        ∀ j, demand p (10+u.val) y.val c j (ps (f j)) := by
  obtain ⟨ha,c,hc,hl,ho⟩ := deep_hit u y h
  change 11 ≤ c.length at hl
  obtain ⟨f,hf⟩ := exists_payers p ps ha.1 ha.2.1 ha.2.2 hc ho
  have hq : c.length ≤ 11 := by simpa using Fintype.card_le_of_embedding f
  have eq : c.length = 11 := by omega
  refine ⟨c,hc,eq,f,?_,hf⟩
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective,by simp [eq]⟩ |>.2

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
