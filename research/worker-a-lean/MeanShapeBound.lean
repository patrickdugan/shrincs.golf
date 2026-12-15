import MeanShapeBridge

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

def acceptShape (t : Bool) (k d n : ℕ) (c : Cert) : Prop :=
  c.length = n ∧ (t = true → 0 < k → ∃ u ∈ c, u.1+1 = d+k)

noncomputable def ticket (t : Bool) (k d n : ℕ) (c : Cert) : ℕ :=
  if acceptShape t k d n c then 1 else 0

theorem ticket_tail (t : Bool) (k d n : ℕ) (s : Step) (c : Cert) :
    ticket t (k+1) d n (attach d s c) ≤
      if s.hits.length ≤ n then ticket t k (d+1) (n-s.hits.length) c else 0 := by
  unfold ticket
  split
  · rename_i h
    obtain ⟨hl,ht⟩ := h
    rw [attach,List.length_append,List.length_map] at hl
    rw [if_pos (show s.hits.length ≤ n by omega),if_pos]
    refine ⟨by omega,?_⟩
    intro hb hk
    cases k with
    | zero => omega
    | succ k => exact last_tail (ht hb (by omega))
  · exact Nat.zero_le _

theorem shape_bound (t : Bool) (k d n : ℕ) (xs : Row) :
    ((trees k d xs).map (ticket t k d n)).sum ≤ shapeCount t k xs n := by
  induction k generalizing d n xs with
  | zero =>
    rw [trees,shapeCount,live_eq]
    split
    · simp
    · rename_i h
      simp [ticket,acceptShape,(active_empty xs).mpr h,eq_comm]
  | succ k ih =>
    rw [shapeCount,live_eq]
    split
    · rename_i h
      rw [inactive_trees _ _ _ ((active_empty xs).mp h)]
      cases t <;> simp [ticket,acceptShape,eq_comm]
    by_cases hb : active xs + (if t then k+1 else 1) ≤ n
    · rw [if_pos hb,trees,sum_flat,row_sum]
      apply List.sum_le_sum
      intro s hs
      rw [List.map_map]
      refine (List.sum_le_sum (l:=trees k (d+1) s.next)
        (f:=ticket t (k+1) d n ∘ attach d s)
        (g:=fun c => if s.hits.length ≤ n then ticket t k (d+1) (n-s.hits.length) c else 0)
        (fun c _ => ticket_tail t k d n s c)).trans ?_
      rw [shape_strip]
      by_cases h : s.hits.length ≤ n
      · simp only [if_pos h]
        exact ih _ _ _
      · simp [h]
    · rename_i hact
      rw [if_neg hb]
      have he : ∀ c ∈ trees (k+1) d xs, ticket t (k+1) d n c = 0 := by
        intro c hc
        apply if_neg
        rintro ⟨hl,ht⟩
        apply hb
        rw [← hl]
        cases t with
        | false => exact trees_length_ge_active _ _ _ _ hc (by omega)
        | true => exact terminal_min _ _ _ _ hc (ht rfl (by omega))
      rw [List.map_congr_left (g:=fun _ => 0) he]
      simp

theorem ticket_card (t : Bool) (k d n : ℕ) (cs : List Cert) :
    (cs.filter (fun c => decide (acceptShape t k d n c))).length =
      (cs.map (ticket t k d n)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : acceptShape t k d n c
    · simp [ticket,h,ih,add_comm]
    · simp [ticket,h,ih]

theorem size_card_le (a : Family) (m : ℕ) :
    ((quota a m).certs m).card ≤ shapeCount a.terminal a.k a.xs m := by
  let cs := trees a.k 0 a.xs
  let f := fun c => decide (acceptShape a.terminal a.k 0 m c)
  have hs : (quota a m).certs m ⊆ (cs.filter f).toFinset := by
    intro c hc
    obtain ⟨ht,⟨hl,hterm⟩,hu⟩ := Finset.mem_filter.mp hc
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp ht,?_⟩)
    exact decide_eq_true ⟨le_antisymm hu hl,fun hb _ => by simpa only [quota,zero_add] using hterm hb⟩
  refine (Finset.card_le_card hs).trans ((List.toFinset_card_le _).trans ?_)
  unfold f
  rw [ticket_card]
  exact shape_bound ..

theorem deep_card_eleven {a : Family} (ha : a ∈ deepCases 0) :
    ((quota a 11).certs 11).card ≤ 9136 := by
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ha
  exact (size_card_le _ 11).trans_eq deep_eleven_count

theorem late_card_ten (w : ℕ) (j : Fin 4) :
    ((quota (late w j) 10).certs 10).card ≤ 3344 :=
  (size_card_le _ 10).trans_eq late_ten_count

theorem late_card_eleven (w : ℕ) (j : Fin 4) :
    ((quota (late w j) 11).certs 11).card ≤ 12408 :=
  (size_card_le _ 11).trans_eq late_eleven_count
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
