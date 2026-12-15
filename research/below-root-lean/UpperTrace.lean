import UpperBottom

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

abbrev Outcome := Option (Nat × List Nat)

variable {Q : Type} {M : Type → Type} [Monad M]
  (inp : Nat → Q) (f : Nat → Answer) (t : Nat)
  (ask : Nat → M Answer) (search : Nat → Nat → Nat → M Outcome)
  (observe : M Outcome → List Q × Outcome)

def view (inp : Nat → Q) (i : Nat) (r : Result) : List Q × Outcome :=
  ((List.range' i (r.1 - i)).map inp, r.2)

def record (q : Q) (r : List Q × Outcome) : List Q × Outcome := (q :: r.1, r.2)

theorem advance (m i k : Nat) : i ≤ (scan t f m i k).1 := by
  induction m generalizing i k with
  | zero => simp [scan]
  | succ m ih =>
    rw [scan.eq_def]; dsimp only
    split
    · exact Nat.le_trans (Nat.le_succ _) (ih _ _)
    split
    · exact Nat.le_succ _
    split
    · exact Nat.le_succ _
    · exact Nat.le_trans (Nat.le_succ _) (ih _ _)

theorem record_view (m i k : Nat) :
    record (inp i) (view inp (i+1) (scan t f m (i+1) k)) =
      view inp i (scan t f m (i+1) k) := by
  have ha := advance f t m (i+1) k
  unfold view record
  dsimp only
  rw [show (scan t f m (i+1) k).1 - i = (scan t f m (i+1) k).1 - (i+1) + 1 by omega]
  rfl

/-- Equations for searchSkipM with the layer-zero hit and validity
tests. Only the pure and single-query bind cases of the observer
are needed. The observer returns both asked and evalWithAnswerFn. -/
theorem scan_trace
    (hp : ∀ x, observe (pure x) = ([],x))
    (hq : ∀ c (g : Answer → M Outcome),
      observe (ask c >>= g) = record (inp c) (observe (g (f c))))
    (hz : ∀ c k, search 0 c k = pure none)
    (hs : ∀ n c k, search (n+1) c k = (do
      let a ← ask c
      match candidate 0 t a with
      | none => search n (c+1) k
      | some ds =>
        if HT.validDigits 0 ds then pure (some (c,ds))
        else match k with
          | 0 => pure none
          | j+1 => search n (c+1) j))
    (n i k : Nat) : observe (search n i k) = view inp i (scan t f n i k) := by
  induction n generalizing i k with
  | zero =>
    rw [hz,hp,scan]
    simp [view]
  | succ n ih =>
    rw [hs,hq,scan.eq_def]
    dsimp only
    cases ha : candidate 0 t (f i) with
    | none =>
      rw [ih]
      exact record_view inp f t n i k
    | some ds =>
      dsimp only
      split
      · rw [hp]
        simp [view,record]
      cases k with
      | zero =>
        dsimp only
        rw [hp]
        simp [view,record]
      | succ k =>
        dsimp only
        rw [ih]
        exact record_view inp f t n i k

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
