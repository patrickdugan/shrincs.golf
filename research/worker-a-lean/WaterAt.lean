import WaterCovered
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}


open Classical
noncomputable section

def oneAt (ps : Paths q) (B : ℕ) (f : ℕ → ℕ) (x : PathID) :=
  get (tabulate B 10 (instrument ps x) (fun k => f (pathFast k))) 0

def twoAt (ps : Paths q) (g : EndCost) (x y : PathID) :=
  step9 (fun i => bothCount (instrument ps x i) (instrument ps y i)) g

def sdAt (ps : Paths q) (z : Tape q) := tapeOf (unpack ps z)

theorem oneAt_eq (ps : Paths q) (B : ℕ) (f : ℕ → ℕ) (x : PathID)
    (hf : ∀ k, B ≤ k → f (pathFast k) = 0) :
    oneAt ps B f x = ∑ z : Tape q,
      if 0 < pathMass (sdAt ps z) origin x then f (pathEdge (pathCell (sdAt ps z) origin x)) else 0 := by
  rw [oneAt,tabulate_eq _ _ _ hf,chain_eq]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Nat.zero_add,raw_size,raw_bin,size10,bin10,sdAt,unpack,record_eq,pathFast_eq]

theorem twoAt_eq (ps : Paths q) (g : EndCost) (x y : PathID) :
    twoAt ps g x y = ∑ z : Tape q, finalValue g (view2 (sdAt ps z) x y) := by
  rw [twoAt,step9_eq,← joint_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  funext i
  simp only [view2,sdAt,unpack,record_eq,readBoth]

theorem one_sum (ps : Paths q) (B : ℕ) (f : ℕ → ℕ)
    (hf : ∀ k, B ≤ k → f (pathFast k) = 0) :
    ∑ x ∈ targets ps, oneAt ps B f x = ∑ z : Tape q, binSum (sdAt ps z) origin f := by
  rw [Finset.sum_subset (Finset.subset_univ (targets ps)) (f:=oneAt ps B f) (by
    intro x _ hx
    rw [oneAt_eq _ _ _ _ hf]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [sdAt,zero_outside ps z x hx,if_neg (lt_irrefl _)])]
  simp_rw [oneAt_eq _ _ _ _ hf]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => (hist_exact (sdAt ps z) origin (fun k => f (pathEdge k))).symm

def candidates (ps : Paths q) :=
  (targets ps).filter fun x => 8 ≤ (openBlocks ps x).card

def pathAt (ps : Paths q) := ∑ x ∈ candidates ps, oneAt ps 764 (heavy 1 waterCut) x

theorem pathAt_eq (ps : Paths q) :
    pathAt ps = ∑ z : Tape q, pathScore q (unpack ps z) := by
  have hf : ∀ k : ℕ, 764 ≤ k → heavy 1 waterCut (pathFast k) = 0 :=
    fun k hk => by rw [pathFast_eq,heavy_zero k hk]
  refine Eq.trans ?_ (one_sum ps _ _ hf)
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hx hn
  have hh : (openBlocks ps x).card ≤ 7 := Nat.le_of_lt_succ
    (lt_of_not_ge fun hu => hn (Finset.mem_filter.mpr ⟨hx,hu⟩))
  rw [oneAt_eq _ _ _ _ hf]
  refine Finset.sum_eq_zero fun z _ => ?_
  split
  · exact low_zero _ _ ‹_› ((path_ceiling ps z x).trans
      ((Nat.pow_le_pow_right (by decide : 0 < rankCount) hh).trans (by decide +kernel)))
  · rfl

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
