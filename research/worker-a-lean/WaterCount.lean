import WaterDiff

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

def bothCount (a b : Channel q) (h : Heights × Heights) : ℕ :=
  exact5 (fun w => exact5 (fun v => bothCDF a b v w) h.1) h.2

open Classical
theorem bothCount_eq (a b : Channel q) (h : Heights × Heights) :
    bothCount a b h = (Finset.univ.filter fun z : Words q =>
      (a.level z,b.level z) = h).card := by
  have hf (w : Heights) : exact5 (fun v => bothCDF a b v w) h.1 =
      ((Finset.univ.filter fun z => a.level z = h.1).filter fun z => b.level z ≤ w).card := by
    let s := Finset.univ.filter fun z => b.level z ≤ w
    have he (v : Heights) : bothCDF a b v w = (s.filter fun z => a.level z ≤ v).card := by
      rw [bothCDF_eq]
      congr 1
      ext z
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,and_comm]
    rw [show (fun v => bothCDF a b v w) = _ from funext he,exact_count]
    congr 1
    ext z
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,and_comm]
  unfold bothCount
  rw [show (fun w => exact5 (fun v => bothCDF a b v w) h.1) = _ from funext hf,exact_count]
  congr 1
  ext z
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Prod.ext_iff]

abbrev Joint := Heights × Heights
abbrev Tape (q : ℕ) := Fin 10 → Words q
abbrev Readings := Fin 10 → Joint

def readBoth (a b : Fin 10 → Channel q) (z : Tape q) : Readings :=
  fun i => ((a i).level (z i),(b i).level (z i))

theorem fiber_sum {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (f : β → ℕ) :
    ∑ x, f (g x) = ∑ y, (Finset.univ.filter fun x => g x = y).card * f y := by
  simp only [Finset.card_filter,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem joint_sum (a b : Fin 10 → Channel q) (f : Readings → ℕ) :
    ∑ z : Tape q, f (readBoth a b z) =
      ∑ r : Readings, (∏ i, bothCount (a i) (b i) (r i)) * f r := by
  rw [fiber_sum (readBoth a b) f]
  refine Finset.sum_congr rfl fun r _ => ?_
  let S := fun i => Finset.univ.filter fun z : Words q =>
    ((a i).level z,(b i).level z) = r i
  have he : (Finset.univ.filter fun z => readBoth a b z = r) =
      Fintype.piFinset (δ := fun _ => Words q) S := by
    ext z
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    exact funext_iff
  rw [he,Fintype.card_piFinset]
  simp only [S,bothCount_eq]

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
