import Init
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

def branchSum (flag : Bool) (f : Bool → Nat) : Nat :=
  if flag then f false + f true else f false

def statsScan : Bool → List Bool → (Nat → List Bool → Nat) → Nat
  | _, [], G => G 0 []
  | a, x :: xs, G =>
      branchSum (x || xs.headD false) fun b =>
      statsScan b xs fun h ys => G (b.toNat+h) ((x && !a)::(x && !b)::ys)

def statsRow (xs : List Bool) (G : Nat → List Bool → Nat) : Nat :=
  branchSum (xs.headD false) fun a =>
  statsScan a xs fun h ys => G (a.toNat+h) ys

def stripLeft : List Bool → List Bool
  | false :: xs => stripLeft xs
  | xs => xs

def strip (xs : List Bool) := (stripLeft (stripLeft xs).reverse).reverse

def liveCount : List Bool → Nat
  | [] => 0
  | x :: xs => x.toNat + liveCount xs

def shapeCount (terminal : Bool) : Nat → List Bool → Nat → Nat
  | 0, xs, n => if liveCount xs = 0 ∧ n = 0 then 1 else 0
  | k+1, xs, n =>
    if liveCount xs = 0 then (if terminal then 0 else if n = 0 then 1 else 0)
    else if liveCount xs + (if terminal then k+1 else 1) ≤ n then
      statsRow xs fun h ys => if h ≤ n then shapeCount terminal k (strip ys) (n-h) else 0
    else 0

theorem shape_empty (t : Bool) (k n : Nat) :
    shapeCount t (k+1) [] n = (if t then 0 else if n = 0 then 1 else 0) := by
  rw [shapeCount]; rfl

theorem shape_low (t : Bool) (k n : Nat) (xs : List Bool) (h : 0 < liveCount xs)
    (hl : n < liveCount xs + (if t then k+1 else 1)) :
    shapeCount t (k+1) xs n = 0 := by
  rw [shapeCount,if_neg (Nat.ne_of_gt h),if_neg (Nat.not_le.mpr hl)]

/-- Evaluate one layer against a supplied continuation. -/
def oneLayer (t : Bool) (k : Nat) (xs : List Bool) (n : Nat)
    (F : List Bool → Nat → Nat) : Nat :=
  if liveCount xs = 0 then (if t then 0 else if n = 0 then 1 else 0)
  else if liveCount xs + (if t then k+1 else 1) ≤ n then
    statsRow xs fun h ys => if h ≤ n then F (strip ys) (n-h) else 0
  else 0

abbrev Cell := List Bool × Nat × Nat

def patched (F : List Bool → Nat → Nat) : List Cell → List Bool → Nat → Nat
  | [], x, n => F x n
  | (ys,m,v)::rest, x, n =>
    if m = n ∧ ys = x then v else patched F rest x n

def layerOK (t : Bool) (k : Nat) (F : List Bool → Nat → Nat) (cells : List Cell) : Bool :=
  cells.all (fun c => decide (oneLayer t k c.1 c.2.1 F = c.2.2))

theorem patched_eq {t : Bool} {k : Nat} {F : List Bool → Nat → Nat} {cells : List Cell}
    (hf : F = shapeCount t k) (h : layerOK t k F cells = true) :
    patched (shapeCount t (k+1)) cells = shapeCount t (k+1) := by
  subst F
  induction cells with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨xs,n,v⟩ := c
    rw [layerOK,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have he : shapeCount t (k+1) xs n = v := by
      rw [shapeCount]
      exact h.1
    funext ys m
    rw [patched]
    split
    · rename_i hu
      obtain ⟨rfl,rfl⟩ := hu
      exact he.symm
    · rw [ih h.2]
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
