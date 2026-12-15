import WaterSeparation
import WaterClearNum
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}


open Classical ClearNum
noncomputable section
def safe (ps : Paths q) : Finset PathID :=
  Finset.univ \ Finset.univ.biUnion (fun i => forbidden (ps i))

def clean (n : ℕ) := Finset.univ.filter (Clear (q:=n))

attribute [local irreducible] loc near layerAt forbidden safe clean
theorem safe_size (ps : Paths q) : 2^50 - q*(195*2^39) ≤ (safe ps).card := by
  have h := cover_card (Finset.univ : Finset (Fin q)) (fun i => forbidden (ps i))
    (195*2^39) fun i _ => forbidden_card (ps i)
  rw [Finset.card_univ,Fintype.card_fin] at h
  rw [safe,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  exact Nat.sub_le_sub_left h _

theorem clear_cons (ps : Paths q) (h : Clear ps) {x : PathID} (hx : x ∈ safe ps) :
    Clear (q:=q+1) (Fin.cons x ps) := by
  have hh (i : Fin q) := separate (x:=ps i) (y:=x) (by
    rw [safe,Finset.mem_sdiff,Finset.mem_biUnion] at hx
    exact fun hn => hx.2 ⟨i,Finset.mem_univ _,hn⟩)
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Fin.cons_zero,Fin.cons_succ] <;> intro hne
  · exact False.elim (hne rfl)
  · exact (hh _).2
  · exact (hh _).1
  · exact h _ _ (fun he => hne (congrArg Fin.succ he))

theorem clean_step (n : ℕ) :
    (clean n).card * (2^50 - n*(195*2^39)) ≤ (clean (n+1)).card := by
  have hs : ∑ ps ∈ clean n, (safe ps).card ≤ (clean (n+1)).card := by
    rw [clean,clean,Finset.card_filter,← (Fin.consEquiv (n:=n) (fun _ => PathID)).sum_comp,
      Fintype.sum_prod_type,Finset.sum_comm,Finset.sum_filter]
    refine Finset.sum_le_sum fun ps _ => ?_
    split
    · rename_i hc
      rw [← Finset.card_filter]
      refine Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      exact clear_cons ps hc hx
    · exact Nat.zero_le _
  refine le_trans ?_ hs
  simpa only [Finset.sum_const,smul_eq_mul] using
    (Finset.sum_le_sum (s:=clean n) (fun ps _ => safe_size ps))

theorem clean_count (n : ℕ) : guaranteed n ≤ (clean n).card := by
  induction n with
  | zero =>
    rw [guaranteed,clean]
    exact Finset.card_pos.mpr ⟨fun i => Fin.elim0 i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    rw [guaranteed]
    exact (Nat.mul_le_mul_right _ ih).trans (clean_step n)

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
