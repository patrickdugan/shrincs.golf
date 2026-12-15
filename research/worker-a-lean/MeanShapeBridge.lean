import MeanPad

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

theorem live_eq (xs : Row) : liveCount xs = active xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [liveCount,active,ih]

theorem inactive_scan (i : ℕ) (xs : Row) (hn : true ∉ xs) :
    ∃ ys : Row, true ∉ ys ∧ scan i false xs = [⟨[],ys⟩] := by
  induction xs generalizing i with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x xs ih =>
    have hx : x = false := by cases x <;> simp_all
    have ht : true ∉ xs := fun h => hn (List.mem_cons_of_mem x h)
    have he : first xs = false := by
      cases xs with
      | nil => rfl
      | cons a xs => cases a <;> simp_all [first]
    obtain ⟨ys,hm,hs⟩ := ih (i+1) ht
    refine ⟨false::false::ys,by simp [hm],?_⟩
    rw [scan,hx,he]
    simp [opts,hs,extend,mark]

theorem inactive_trees (k d : ℕ) (xs : Row) (hn : true ∉ xs) :
    trees k d xs = [[]] := by
  induction k generalizing d xs with
  | zero => rw [trees,if_neg hn]
  | succ k ih =>
    have he : first xs = false := by
      cases xs with
      | nil => rfl
      | cons a xs => cases a <;> simp_all [first]
    obtain ⟨ys,hm,hs⟩ := inactive_scan 0 xs hn
    have hr : row xs = [⟨[],ys⟩] := by simp [row,he,opts,hs,start,mark]
    rw [trees,hr]
    simp [ih (d+1) ys hm,attach]

theorem last_tail {d k : ℕ} {s : Step} {c : Cert}
    (hl : ∃ u ∈ attach d s c, u.1+1 = d+(k+1)+1) :
    ∃ u ∈ c, u.1+1 = (d+1)+(k+1) := by
  obtain ⟨u,hu,he⟩ := hl
  rcases List.mem_append.mp hu with h|h
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    dsimp at he
    omega
  exact ⟨u,h,by omega⟩

theorem terminal_min (k d : ℕ) (xs : Row) (c : Cert) (hc : c ∈ trees (k+1) d xs)
    (hl : ∃ u ∈ c, u.1+1 = d+k+1) : active xs + (k+1) ≤ c.length := by
  have hp : 0 < active xs := by
    by_contra! h
    rw [inactive_trees _ _ _ ((active_empty _).mp (by omega)),List.mem_singleton] at hc
    simp [hc] at hl
  induction k generalizing d xs c with
  | zero => exact trees_length_ge_active _ _ _ _ hc hp
  | succ k ih =>
    rw [trees,List.mem_flatMap] at hc
    obtain ⟨s,hs,ht0⟩ := hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ht0
    have hh := last_tail hl
    have hn : 0 < active s.next := by
      by_contra! h
      rw [inactive_trees _ _ _ ((active_empty _).mp (by omega)),List.mem_singleton] at ht
      simp [ht] at hh
    have := ih _ _ _ ht hh hn
    have := row_demand _ _ hs hp
    rw [attach,List.length_append,List.length_map]
    omega

theorem sum_flat {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem branch_sum (b : Bool) (f : Bool → ℕ) : branchSum b f = ((opts b).map f).sum := by
  cases b <;> simp [opts,branchSum]

theorem scan_sum (i : ℕ) (a : Bool) (xs : Row) (G : ℕ → Row → ℕ) :
    statsScan a xs G = ((scan i a xs).map (fun s => G s.hits.length s.next)).sum := by
  induction xs generalizing i a G with
  | nil => simp [statsScan,scan]
  | cons x xs ih =>
    rw [statsScan,branch_sum,scan,sum_flat]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    rw [ih (i+1),List.map_map]
    simp [Function.comp_def,extend,mark_len]

theorem row_sum (xs : Row) (G : ℕ → Row → ℕ) :
    statsRow xs G = ((row xs).map (fun s => G s.hits.length s.next)).sum := by
  rw [statsRow,branch_sum,row,sum_flat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  rw [scan_sum 0,List.map_map]
  simp [Function.comp_def,start,mark_len]
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
