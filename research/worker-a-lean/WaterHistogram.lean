import WaterResidual
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 50000
set_option maxRecDepth 8000
variable {q : ℕ}


open Classical
noncomputable section
attribute [local irreducible] known Route.blocks Route.ofRank

/-- A donor's five consecutive pairs of visited and sibling coordinates. -/
abbrev Chunk := Fin 5 → ℕ × ℕ
abbrev Counts := Fin 10 → Chunk → ℕ

def chunk (b : Fin 10) (x : PathID) : Chunk := fun u =>
  let l := 5*b.val+u.val
  (loc x l, (routeAt x).sibling l)

def freq {α : Type} [DecidableEq α] (f : Fin q → α) (v : α) :=
  (Finset.univ.filter fun i => f i = v).card

def counts (ps : Paths q) : Counts := fun b => freq (fun i => chunk b (ps i))

def bump (s : Counts) (x : PathID) : Counts := fun b c =>
  (if chunk b x = c then 1 else 0) + s b c

attribute [local irreducible] chunk
theorem counts_cons (ps : Paths q) (x : PathID) :
    counts (q:=q+1) (Fin.cons x ps) = bump (counts ps) x := by
  funext b c
  simp only [counts,bump,freq,Finset.card_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem counts_nil (ps : Paths 0) : counts ps = 0 := by
  funext b c
  simp [counts,freq]

theorem match_freq {α : Type} [DecidableEq α] (f g : Fin q → α) (h : freq f = freq g) :
    ∃ e : Equiv.Perm (Fin q), ∀ i, f i = g (e i) := by
  let p (v : α) : {i // f i = v} ≃ {i // g i = v} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact congrFun h v)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight p).trans (Equiv.sigmaFiberEquiv g)), fun i => ?_⟩
  exact (p (f i) ⟨i,rfl⟩).property.symm

variable {ps ts : Paths q}

theorem block_perm (h : counts ps = counts ts) (b : Fin 10) :
    ∃ e : Equiv.Perm (Fin q), ∀ i, chunk b (ps i) = chunk b (ts (e i)) :=
  match_freq _ _ (congrFun h b)

theorem slot_perm (h : counts ps = counts ts) (l : ℕ) (hl : l ≤ 49) :
    ∃ e : Equiv.Perm (Fin q), ∀ i, loc (ps i) l = loc (ts (e i)) l ∧
      (routeAt (ps i)).sibling l = (routeAt (ts (e i))).sibling l := by
  obtain ⟨e,he⟩ := block_perm h ⟨l/5,by omega⟩
  refine ⟨e,fun i => ?_⟩
  have hf := congrFun (he i) (⟨l%5,by omega⟩ : Fin 5)
  simp only [chunk,show 5*(l/5)+l%5 = l by omega,Prod.mk.injEq] at hf
  exact hf

theorem move_exists {p t : Fin q → Prop} (e : Equiv.Perm (Fin q))
    (h : ∀ i, p i ↔ t (e i)) : (∃ i, p i) ↔ ∃ j, t j := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e i,(h i).mp hi⟩
  · rintro ⟨j,hj⟩
    exact ⟨e.symm j,(h _).mpr (by simpa using hj)⟩

theorem same_seen (h : counts ps = counts ts) (l v : ℕ) (hl : l ≤ 49) :
    onPath (pathSet origin ps) l v ↔ onPath (pathSet origin ts) l v := by
  obtain ⟨e,he⟩ := slot_perm h l hl
  simp only [onPath,pathSet,Set.exists_range_iff]
  exact move_exists e (fun i => iff_of_eq (congrArg (· = v) (he i).1))

theorem same_cut (h : counts ps = counts ts) (l v : ℕ) (hl : l ≤ 49) :
    cut (pathSet origin ps) l v 0 ↔ cut (pathSet origin ts) l v 0 := by
  obtain ⟨e,he⟩ := slot_perm h l hl
  simp only [cut,pathSet,Set.exists_range_iff,Fin.zero_le,and_true]
  exact move_exists e (fun i => iff_of_eq (congrArg (· = v) (he i).2))

theorem same_known (h : counts ps = counts ts) (k v : ℕ) :
    knownRev (pathSet origin ps) k v ↔ knownRev (pathSet origin ts) k v := by
  induction k generalizing v with
  | zero => exact same_seen h 49 v le_rfl
  | succ k ih =>
    unfold knownRev
    refine or_congr (same_seen h _ _ (by omega)) ?_
    refine and_congr_right fun _ => forall_congr' fun b => ?_
    exact or_congr (ih _) (same_cut h _ _ (by omega))

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
