import WaterAlign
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

variable {ps ts : Paths q}
attribute [local irreducible] instrument counts oneAt twoAt

theorem same_flat (h : counts ps = counts ts) (hf : Same ps) : Same ts := by
  obtain ⟨x,hx⟩ := hf
  refine ⟨x, fun i => path_ident fun l hl => ?_⟩
  obtain ⟨e,he⟩ := slot_perm h l hl
  obtain ⟨j,rfl⟩ := e.surjective i
  have heq := (he j).1
  rw [hx] at heq
  exact heq.symm

theorem same_targets (h : counts ps = counts ts) : targets ps = targets ts := by
  unfold targets
  refine Finset.filter_congr fun x _ => forall_congr' fun i => ?_
  obtain ⟨_,he⟩ := align h i
  exact (he x).live

theorem same_open (h : counts ps = counts ts) (x : PathID) : openBlocks ps x = openBlocks ts x := by
  unfold openBlocks
  refine Finset.filter_congr fun i _ => not_congr ?_
  obtain ⟨_,he⟩ := align h i
  exact (he x).force

theorem same_pathRisk (h : counts ps = counts ts) : pathRisk ps ↔ pathRisk ts := by
  have hf : Same ps ↔ Same ts := ⟨same_flat h,same_flat h.symm⟩
  simp only [pathRisk,hf,same_targets h,same_open h]

theorem same_pairRisk (h : counts ps = counts ts) : pairRisk ps ↔ pairRisk ts := by
  have hf : Same ps ↔ Same ts := ⟨same_flat h,same_flat h.symm⟩
  simp only [pairRisk,hf,room,same_targets h,same_open h]

theorem same_pathAt (h : counts ps = counts ts) : pathAt ps = pathAt ts := by
  simp only [pathAt,candidates,same_targets h,same_open h,same_oneAt h]

theorem same_livePair (h : counts ps = counts ts) (g : EndCost) (x y : PathID) :
    livePair ps g x y = livePair ts g x y := by
  unfold livePair
  apply ite_congr
  · rw [same_targets h]
  · exact fun _ => same_twoAt h _ _ _
  · exact fun _ => rfl

theorem same_pairAt (h : counts ps = counts ts) : pairAt ps = pairAt ts := by
  simp only [pairAt,lateAt,earlyAt,same_targets h,same_oneAt h,same_livePair h]

def pathValue (ps : Paths q) := if pathRisk ps then pathAt ps else 0
def pairValue (ps : Paths q) := if pairRisk ps then pairAt ps else 0

def Invariant (f : Paths q → ℕ) := ∀ ps ts, counts ps = counts ts → f ps = f ts

theorem path_invariant : Invariant (q:=q) pathValue := by
  intro ps ts h
  exact ite_congr (propext (same_pathRisk h)) (fun _ => same_pathAt h) (fun _ => rfl)

theorem pair_invariant : Invariant (q:=q) pairValue := by
  intro ps ts h
  exact ite_congr (propext (same_pairRisk h)) (fun _ => same_pairAt h) (fun _ => rfl)

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
