import WaterTransfer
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

attribute [local irreducible] bump counts states

theorem predecessor {t : Counts} (ht : t ∈ states (q+1)) :
    ∃ p : Counts × PathID, p.1 ∈ states q ∧ bump p.1 p.2 = t := by
  rw [states,Finset.mem_biUnion] at ht
  obtain ⟨s,hs,h⟩ := ht
  obtain ⟨x,_,he⟩ := Finset.mem_image.mp h
  exact ⟨(s,x),hs,he⟩

/-- Choose a predecessor and one added path at each stage. -/
def witness : (n : ℕ) → (s : Counts) → s ∈ states n → Paths n
  | 0, _, _ => fun i => Fin.elim0 i
  | n+1, _, ht => Fin.cons (predecessor ht).choose.2
      (witness n (predecessor ht).choose.1 (predecessor ht).choose_spec.1)

theorem witness_spec (n : ℕ) (s : Counts) (hs : s ∈ states n) :
    counts (witness n s hs) = s := by
  induction n generalizing s with
  | zero =>
    rw [counts_nil]
    rw [states,Finset.mem_singleton] at hs
    exact hs.symm
  | succ n ih =>
    rw [witness,counts_cons,ih]
    exact (predecessor hs).choose_spec.2

def terminal (n : ℕ) (f : Paths n → ℕ) (s : Counts) :=
  if hs : s ∈ states n then f (witness n s hs) else 0

theorem terminal_eq {f : Paths q → ℕ} (hf : Invariant f) (ps : Paths q) :
    terminal q f (counts ps) = f ps := by
  rw [terminal,dif_pos (counts_mem ps)]
  exact hf _ _ (witness_spec ..)

theorem aggregate (n : ℕ) (f : Paths n → ℕ) (hf : Invariant f) :
    mix n (terminal n f) = ∑ ps : Paths n, f ps := by
  rw [mix_exact]
  exact Finset.sum_congr rfl fun ps _ => terminal_eq hf ps

def pathMix (n : ℕ) := mix n (terminal n pathValue)
def pairMix (n : ℕ) := mix n (terminal n pairValue)

theorem pathMix_eq : pathMix = restricted @pathRisk @pathAt := by
  funext n
  rw [pathMix,aggregate _ _ path_invariant,restricted,Finset.sum_filter]
  rfl

theorem pairMix_eq : pairMix = restricted @pairRisk @pairAt := by
  funext n
  rw [pairMix,aggregate _ _ pair_invariant,restricted,Finset.sum_filter]
  rfl

theorem path_mixed :
    200000000 * (weighted pathDP * pathD) ≤
    pathFund + 200000000 * (weighted pathMix * pathD) := by
  rw [pathMix_eq]
  exact path_difference

theorem pair_mixed :
    3000000 * (weighted sharedDP * (pairD * 10^59)) ≤
    7 * pairFund + 3000000 * (weighted pairMix * (pairD * 10^59)) := by
  rw [pairMix_eq]
  exact pair_difference

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
