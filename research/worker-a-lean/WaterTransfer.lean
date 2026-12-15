import WaterInvariant
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}


open Classical
noncomputable section
attribute [local irreducible] known Route.blocks Route.ofRank

attribute [local irreducible] bump counts

def states : ℕ → Finset Counts
  | 0 => {0}
  | n+1 => (states n).biUnion fun s => Finset.univ.image (bump s)

def multiplicity (s t : Counts) :=
  (Finset.univ.filter fun x : PathID => bump s x = t).card

def ways : ℕ → Counts → ℕ
  | 0, s => if s = 0 then 1 else 0
  | n+1, t => ∑ s ∈ states n, ways n s * multiplicity s t

def mix (n : ℕ) (f : Counts → ℕ) := ∑ s ∈ states n, ways n s * f s

theorem bump_mem {s : Counts} (hs : s ∈ states q) (x : PathID) :
    bump s x ∈ states (q+1) := by
  rw [states,Finset.mem_biUnion]
  exact ⟨s,hs,Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

theorem counts_mem (ps : Paths q) : counts ps ∈ states q := by
  induction q with
  | zero => rw [counts_nil,states]; exact Finset.mem_singleton_self _
  | succ n ih =>
    obtain ⟨⟨x,ts⟩,rfl⟩ := (Fin.consEquiv (n:=n) (fun _ => PathID)).surjective ps
    change counts (q:=n+1) (Fin.cons x ts) ∈ states (n+1)
    rw [counts_cons]
    exact bump_mem (ih _) _

theorem transition {s : Counts} (hs : s ∈ states q) (f : Counts → ℕ) :
    (∑ t ∈ states (q+1), multiplicity s t * f t) = ∑ x : PathID, f (bump s x) := by
  have h := Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=states (q+1))
    (g:=bump s) (fun x _ => bump_mem hs x) (fun x => f (bump s x))
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [multiplicity,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun x hx => congrArg f (Finset.mem_filter.mp hx).2.symm

theorem mix_succ (n : ℕ) (f : Counts → ℕ) :
    mix (n+1) f = mix n (fun s => ∑ x : PathID, f (bump s x)) := by
  simp only [mix,ways,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← transition hs f,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => Nat.mul_assoc _ _ _

theorem mix_exact (n : ℕ) (f : Counts → ℕ) :
    mix n f = ∑ ps : Paths n, f (counts ps) := by
  induction n generalizing f with
  | zero =>
    simp only [mix,states,Finset.sum_singleton,ways,if_true,one_mul,counts_nil]
    simp [Paths]
  | succ n ih =>
    rw [mix_succ,ih,← (Fin.consEquiv (n:=n) (fun _ => PathID)).sum_comp,
      Fintype.sum_prod_type,Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ps _ =>
      congrArg f (counts_cons ps x).symm

theorem mass_check (n : ℕ) : mix n (fun _ => 1) = (2^50)^n := by
  rw [mix_exact]
  simp [Paths,PathID]

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
