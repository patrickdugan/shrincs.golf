import Init

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
set_option autoImplicit false
noncomputable section

variable {Q M A S P : Type}

/-- Keep the external oracle's old salt cells. The internal signer gets
the installed salt table. Both sides have the same message answers. -/
def externalView (salt : M → Q) (raw installed : Q → A) : Q → A := by
  classical
  exact fun q => if ∃ m, salt m = q then raw q else installed q

theorem view_eq (salt : M → Q) (raw installed base : Q → A)
    (off : ∀ q, (∀ m, salt m ≠ q) → installed q = base q)
    (atSalt : ∀ m, base (salt m) = raw (salt m)) :
    externalView salt raw installed = base := by
  funext q
  unfold externalView
  split
  · rename_i h
    obtain ⟨m,rfl⟩ := h
    exact (atSalt m).symm
  · rename_i h
    exact off q fun m e => h ⟨m,e⟩

theorem base_salt {I : Type} (salt : M → Q) (message : I → Q)
    (address : Q → Option I) (base raw : Q → A)
    (separate : ∀ m p, salt m ≠ message p)
    (decode : ∀ q p, address q = some p ↔ message p = q)
    (none : ∀ {q}, address q = Option.none → base q = raw q) (m : M) :
    base (salt m) = raw (salt m) := by
  apply none
  cases e : address (salt m) with
  | none => rfl
  | some p => exact False.elim (separate m p ((decode _ _).mp e).symm)

/-- No exclusion for a salt hit is needed, even for adaptive scripts.
The two signer equalities are once_eq on the installed good key and
installed_signer on supported value and fiber draws. -/
theorem installed_list (others : (Q → A) → (M → S) → P → Nat → Nat → List Q)
    (salt : M → Q) (raw installed base : Q → A) (ideal once table : M → S)
    (off : ∀ q, (∀ m, salt m ≠ q) → installed q = base q)
    (atSalt : ∀ m, base (salt m) = raw (salt m))
    (good : ∀ m, ideal m = once m) (supported : once = table) :
    others (externalView salt raw installed) ideal = others base table := by
  rw [view_eq salt raw installed base off atSalt, funext good, supported]

/-- A redrawn installed cell cannot affect any other external answer.
At salt cells even the tested answer remains unchanged. -/
theorem view_redraw (salt : M → Q) (raw f g : Q → A) (u : Q)
    (same : ∀ x, x ≠ u → g x = f x) (x : Q)
    (away : x ≠ u ∨ ∃ m, salt m = x) :
    externalView salt raw g x = externalView salt raw f x := by
  unfold externalView
  split
  · rfl
  · rename_i h
    exact same x (away.resolve_right h)

#print axioms base_salt
#print axioms view_eq
#print axioms installed_list
#print axioms view_redraw
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
