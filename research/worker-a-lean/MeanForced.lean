import MeanDeepDelta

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

/-- Pick the unique row consistent with all available labels, including
the boundary between two adjacent active vertices. -/
def chooseScan (f : ℕ → Bool) (i : ℕ) (a : Bool) : Row → Step
  | [] => ⟨[],[]⟩
  | x::xs =>
    let b := (x || first xs) && f (i+1)
    extend i x a b (chooseScan f (i+1) b xs)

def chooseRow (f : ℕ → Bool) (xs : Row) : Step :=
  let b := first xs && f 0
  start 0 b (chooseScan f 0 b xs)

theorem option_mem (x a : Bool) : (x && a) ∈ opts x := by
  cases x <;> cases a <;> decide

theorem scan_mem (f : ℕ → Bool) (i : ℕ) (a : Bool) (xs : Row) :
    chooseScan f i a xs ∈ scan i a xs := by
  induction xs generalizing i a with
  | nil => simp [scan,chooseScan]
  | cons x xs ih =>
    rw [scan,chooseScan,List.mem_flatMap]
    exact ⟨_,option_mem _ _,List.mem_map.mpr ⟨_,ih _ _,rfl⟩⟩

theorem row_mem (f : ℕ → Bool) (xs : Row) : chooseRow f xs ∈ row xs := by
  rw [row,chooseRow,List.mem_flatMap]
  exact ⟨_,option_mem _ _,List.mem_map.mpr ⟨_,scan_mem ..,rfl⟩⟩

theorem mark_head (j : ℕ) (b : Bool) (xs : List ℕ) (hj : j ∉ xs) :
    j ∈ mark j b xs ↔ b = true := by cases b <;> simp [mark,hj]

theorem mark_tail (j k : ℕ) (b : Bool) (xs : List ℕ) (hj : j < k) :
    k ∈ mark j b xs ↔ k ∈ xs := by
  cases b <;> simp [mark,hj.ne']

theorem scan_forced (f : ℕ → Bool) (i : ℕ) (a : Bool) (xs : Row) (s : Step)
    (hs : s ∈ scan i a xs)
    (he : ∀ j, i < j → j ≤ i+xs.length → (j ∈ s.hits ↔ f j = true)) :
    chooseScan f i a xs = s := by
  induction xs generalizing i a s with
  | nil =>
    rw [scan,List.mem_singleton] at hs
    exact hs.symm
  | cons b xs ih =>
    rw [scan,List.mem_flatMap] at hs
    obtain ⟨y,hy,hm⟩ := hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    have hd : i+1 ∉ t.hits := fun h => (lt_irrefl _) ((scan_slots _ _ _ _ ht).2.1 _ h).1
    have hx := he (i+1) (by omega) (by simp)
    rw [extend,mark_head _ _ _ hd] at hx
    have hh : ((b || first xs) && f (i+1)) = y := by
      rw [Bool.eq_iff_iff,Bool.and_eq_true,← hx]
      exact ⟨fun h => h.2,fun h => ⟨by
        by_contra! hn
        simp [opts,hn,h] at hy,h⟩⟩
    rw [chooseScan]

    rw [hh]
    refine congrArg (extend i b a y) (ih _ _ _ ht ?_)
    intro j hj hu
    have hp := he j (by omega) (by simp; omega)
    rwa [extend,mark_tail _ _ _ _ hj] at hp

theorem row_forced (f : ℕ → Bool) (xs : Row) (s : Step) (hs : s ∈ row xs)
    (he : ∀ j, j ≤ xs.length → (j ∈ s.hits ↔ f j = true)) : chooseRow f xs = s := by
  rw [row,List.mem_flatMap] at hs
  obtain ⟨y,hy,hm⟩ := hs
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  have hd : 0 ∉ t.hits := fun h => (lt_irrefl _) ((scan_slots _ _ _ _ ht).2.1 _ h).1
  have hx := he 0 (by omega)
  rw [start,mark_head _ _ _ hd] at hx
  have hh : (first xs && f 0) = y := by
    rw [Bool.eq_iff_iff,Bool.and_eq_true,← hx]
    exact ⟨fun h => h.2,fun h => ⟨by
      by_contra! hn
      simp [opts,hn,h] at hy,h⟩⟩
  rw [chooseRow]

  rw [hh]
  refine congrArg (start 0 y) (scan_forced f 0 y xs t ht ?_)
  intro j hj hu
  have hp := he j (by omega)
  rwa [start,mark_tail _ _ _ _ hj] at hp


def pick (f : ℕ → ℕ → Bool) : ℕ → ℕ → Row → Option Cert
  | 0, _, xs => if true ∈ xs then none else some []
  | k+1, d, xs =>
    let s := chooseRow (f d) xs
    (pick f k (d+1) s.next).map (attach d s)

theorem pick_mem (f : ℕ → ℕ → Bool) (k d : ℕ) (xs : Row) (c : Cert)
    (hc : pick f k d xs = some c) : c ∈ trees k d xs := by
  induction k generalizing d xs c with
  | zero =>
    rw [trees]
    rw [pick] at hc
    split at hc
    · contradiction
    · simp_all
  | succ k ih =>
    rw [trees,List.mem_flatMap]
    rw [pick] at hc
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨_, row_mem _ _, List.mem_map.mpr ⟨_, ih _ _ _ ht,rfl⟩⟩

theorem pick_eq (f : ℕ → ℕ → Bool) (k d m : ℕ) (xs : Row) (hx : xs.length = m*2^d)
    (c : Cert) (hc : c ∈ trees k d xs) (hall : ∀ u : Label, d ≤ u.1 → u.1 < d+k →
      u.2 ≤ m*2^u.1 → (u ∈ c ↔ f u.1 u.2 = true)) : pick f k d xs = some c := by
  induction k generalizing d xs c with
  | zero =>
    rw [trees] at hc
    rw [pick]
    split at hc <;> simp_all
  | succ k ih =>
    rw [trees,List.mem_flatMap] at hc
    obtain ⟨s,hs,ht0⟩ := hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ht0
    have hlen : s.next.length = m * 2^(d+1) := by
      rw [(row_slots _ _ hs).2.2,hx,pow_succ']; ac_rfl
    have he : chooseRow (f d) xs = s := by
      apply row_forced _ _ _ hs
      intro j hj
      have hn : (d,j) ∉ t := by
        intro h
        have := ((label_bounds_gen _ _ _ _ hlen _ ht).2 _ h).1
        simp at this
      simpa [attach,hn] using hall (d,j) le_rfl (by simp) (by rwa [hx] at hj)
    have hi := ih _ _ hlen t ht (by
      intro u hd hu hj
      have hn : u ∉ s.hits.map (fun i => (d,i)) := by
        intro h
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        simp at hd
      simpa only [attach,List.mem_append,hn,false_or] using hall u (by omega) (by omega) hj)
    rw [pick,he]
    simp only [hi,Option.map_some]
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
