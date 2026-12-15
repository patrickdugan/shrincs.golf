import WaterCount

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

noncomputable section

def instrument (ps : Fin q → PathID) (x : PathID) (i : Fin 10) : Channel q :=
  ⟨mcOf origin x ps i,dOf origin x ps i⟩

def tapeOf (a : Donors q) := localTape origin (List.ofFn a)

def record (sd : List Digest) (x : PathID) (i : Fin 10) : Heights := fun j =>
  ⟨height (histAt sd origin) (pathOf origin x) (5*i.val+j.val),
    Nat.lt_succ_of_le (height_le ..)⟩

theorem record_eq (ps : Fin q → PathID) (z : Tape q) (x : PathID) (i : Fin 10) :
    record (tapeOf ((eDonors q).symm (ps,z))) x i =
      (instrument ps x i).level (z i) := by
  have he (a : Donors q) : histAt (tapeOf a) origin = sampleSet origin a := by
    rw [tapeOf,localTape,List.map_ofFn]
    exact sample_history origin a
  funext j
  apply Fin.ext
  simp only [record, he]
  exact height_eq_blockHeight origin x _ ps z ((eDonors q).apply_symm_apply (ps,z)) i j

def view2 (sd : List Digest) (x y : PathID) : Readings :=
  fun i => (record sd x i, record sd y i)

def tally (q : ℕ) (x y : PathID) (f : Readings → ℕ) :=
  ∑ ps : Fin q → PathID, ∑ r : Readings,
    (∏ i, bothCount (instrument ps x i) (instrument ps y i) (r i)) * f r

theorem tally_eq (x y : PathID) (f : Readings → ℕ) :
    ∑ a : Donors q, f (view2 (tapeOf a) x y) = tally q x y f := by
  rw [← (eDonors q).symm.sum_comp, Fintype.sum_prod_type,tally]
  refine Finset.sum_congr rfl fun ps _ => ?_
  rw [← joint_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  funext i
  simp only [view2,record_eq,readBoth]

theorem bin_blocks (H : ℕ → ℕ) (n : ℕ) :
    pathBin H n = ∑ i : Fin n, bin32 (cdf5 (fun j : Fin 5 => H (5*i.val+j.val))) := by
  induction n generalizing H with
  | zero => simp [pathBin]
  | succ n ih =>
    rw [pathBin,ih,Fin.sum_univ_succ]
    apply congrArg₂ Nat.add
    · simp; rfl
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : ∀ j : Fin 5, shift H (5*i.val+j.val) = H (5*i.succ.val+j.val) := by
      intro j
      unfold shift
      congr 1
      rw [Fin.val_succ]
      omega
    simp only [h]

def count5 (v : Heights) := cdf5 fun j => (v j).val

def size10 (t : Fin 10 → Heights) := ∏ i, count5 (t i)
def bin10 (t : Fin 10 → Heights) := ∑ i, bin32 (count5 (t i))
def pre (t : Fin 10 → Heights) := ∏ i : Fin 9, count5 (t i.castSucc)

theorem raw_size (sd : List Digest) (x : PathID) :
    pathMass sd origin x = size10 (record sd x) := by
  rw [pathMass,pathCount_eq_prod]
  rfl

theorem raw_bin (sd : List Digest) (x : PathID) :
    pathCell sd origin x = bin10 (record sd x) := by
  rw [pathCell,bin_blocks]
  rfl

theorem raw_pre (sd : List Digest) (s : Start9) (e : End9) :
    pre9 sd origin s = pre (record sd (path9 s e)) := by
  rw [pre9,pathCount_eq_prod,pre]
  refine Finset.prod_congr rfl fun b _ => ?_
  unfold count5 record
  apply congrArg cdf5
  funext j
  exact height9 _ _ _ _ _ (by omega)

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
