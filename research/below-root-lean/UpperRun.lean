import UpperTrace

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 95000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024

variable {M : Type → Type} [Monad M] {ask : Block → M Answer} (u : Run ask)

/-- Use with Contest.run h. Each block answer is then definitionally
h (Contest.asQuery b), with the same h at every HT level. -/
def tableOf (b : Block) : Answer := u.out (ask b)

variable (p : Pos) (s : HTFields) (l : Nat)

theorem out_walk (i : Nat) (es : List Node) (n j : Nat) (x : Node) :
    u.out (HT.walkM ask p l i es n j x) = run (tableOf u) p l i es n j x := by
  induction n generalizing j x with
  | zero => rw [HT.walkM,u.out_pure]; rfl
  | succ n ih =>
    rw [HT.walkM,u.out_bind,run_step,ih]
    rfl

theorem out_ends (es : List Node) (xs : List Nat) (i : Nat) :
    u.out (HT.endsM ask p s l es xs i) = HT.endsM (M:=Id) (tableOf u) p s l es xs i := by
  induction xs generalizing i with
  | nil => rw [HT.endsM,u.out_pure]; rfl
  | cons d xs ih =>
    rw [HT.endsM,u.out_bind,u.out_bind,u.out_pure,out_walk,ih]
    rfl

theorem out_leaf (xs : List Nat) :
    u.out (HT.leafM ask p s l xs) = HT.leafM (M:=Id) (tableOf u) p s l xs := by
  rw [HT.leafM,u.out_bind,u.out_bind,u.out_bind,u.out_pure,out_ends,out_ends]
  rfl

theorem out_climb (top n j i : Nat) (x : Node) :
    u.out (HT.climbM ask p s l top n j i x) =
      HT.climbM (M:=Id) (tableOf u) p s l top n j i x := by
  induction n generalizing j i x with
  | zero => rw [HT.climbM,u.out_pure]; rfl
  | succ n ih =>
    rw [HT.climbM,u.out_bind,ih]
    conv => rhs; rw [HT.climbM]
    rfl

theorem out_path (top : Nat) (xs : List Nat) (sib : Node) :
    u.out (HT.pathM ask p s l top xs sib) =
      HT.pathM (M:=Id) (tableOf u) p s l top xs sib := by
  rw [HT.pathM,u.out_bind,u.out_bind,out_climb,out_leaf]
  rfl

theorem out_layer (ctr top : Nat) (r : Node × Node) :
    u.out (HT.layerM ask p s ctr top l r) =
      HT.layerM (M:=Id) (tableOf u) p s ctr top l r := by
  rw [HT.layerM,u.out_bind]
  conv => rhs; rw [HT.layerM]; simp only [Bind.bind,Pure.pure]
  change u.out (match HT.decodeWord l (tableOf u (HT.wordBlock p l ctr r)) with
    | none => pure none
    | some (ds,c) => match HT.joinLeaf s l c with
      | none => pure none
      | some sib => do
        let pair ← HT.pathM ask p s l top ds sib
        pure (some pair)) = _
  cases h : HT.decodeWord l (tableOf u (HT.wordBlock p l ctr r)) with
  | none => exact u.out_pure _
  | some x =>
    obtain ⟨xs,c⟩ := x
    dsimp only
    cases HT.joinLeaf s l c with
    | none => exact u.out_pure _
    | some sib => simp only [u.out_bind,u.out_pure,out_path]

theorem out_root (r : Node × Node) :
    u.out (HT.rootM ask r) = HT.rootM (M:=Id) (tableOf u) r := by
  rw [HT.rootM,u.out_bind,u.out_pure]
  rfl

theorem out_levels (pk : BitVec 128) (ctr top : Nat) (ls : List Nat) (r : Node × Node) :
    u.out (HT.levelsM ask pk p s ctr top ls r) =
      HT.levelsM (M:=Id) (tableOf u) pk p s ctr top ls r := by
  induction ls generalizing r with
  | nil => rw [HT.levelsM,u.out_bind,u.out_pure,out_root,HT.levelsM]; rfl
  | cons i is ih =>
    rw [HT.levelsM,u.out_bind,out_layer,HT.levelsM]
    simp only [Bind.bind,Pure.pure]
    cases HT.layerM (M:=Id) (tableOf u) p s ctr top i r with
    | none => exact u.out_pure _
    | some q => exact ih q

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
