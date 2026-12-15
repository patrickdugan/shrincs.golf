import MeanShape9
import MeanQuotaJoint

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb MeanMarginal
open MeanChain MeanDP MeanSingle GateC.Renewal
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 6000
variable {q : ℕ} (p : Pos) (x : PathID)


open Classical

theorem strip_right (xs : Row) : strip (xs ++ [false]) = strip xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · exact ih
    · simp [strip,stripLeft]

theorem statsScan_right (a : Bool) (xs : Row) (G : ℕ → Row → ℕ) :
    statsScan a (xs ++ [false]) G = statsScan a xs (fun h ys => G h (ys ++ [false,false])) := by
  induction xs generalizing a G with
  | nil => rfl
  | cons x xs ih =>
    have hh : (xs ++ [false]).headD false = xs.headD false := by cases xs <;> rfl
    rw [List.cons_append,statsScan,statsScan,hh]
    apply congrArg (branchSum _)
    funext b
    rw [ih]
    rfl

theorem statsRow_right (xs : Row) (G : ℕ → Row → ℕ) :
    statsRow (xs ++ [false]) G = statsRow xs (fun h ys => G h (ys ++ [false,false])) := by
  have hh : (xs ++ [false]).headD false = xs.headD false := by cases xs <;> rfl
  rw [statsRow,statsRow,hh]
  apply congrArg (branchSum _)
  funext a
  rw [statsScan_right]

theorem statsRow_left (xs : Row) (G : ℕ → Row → ℕ) :
    statsRow (false::xs) G = statsRow xs (fun h ys => G h (false::false::ys)) := by
  simp [statsRow,statsScan,branchSum]

theorem live_right (xs : Row) : liveCount (xs ++ [false]) = liveCount xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,liveCount,liveCount,ih]

theorem shape_right (t : Bool) (k : ℕ) (xs : Row) (n : ℕ) :
    shapeCount t k (xs ++ [false]) n = shapeCount t k xs n := by
  cases k with
  | zero => rw [shapeCount,shapeCount,live_right]
  | succ k =>
    have hm : ∀ ys : Row, strip (ys ++ [false,false]) = strip ys :=
      fun ys => by simpa using (strip_right (ys ++ [false])).trans (strip_right ys)
    rw [shapeCount,shapeCount,live_right,statsRow_right]
    simp only [hm]

theorem shape_left (t : Bool) (k : ℕ) (xs : Row) (n : ℕ) :
    shapeCount t k (false::xs) n = shapeCount t k xs n := by
  have ht : liveCount (false::xs) = liveCount xs := by simp [liveCount]
  cases k with
  | zero => rw [shapeCount,shapeCount,ht]
  | succ k =>
    rw [shapeCount,shapeCount,ht,statsRow_left]
    rfl

theorem shape_strip (t : Bool) (k : ℕ) (xs : Row) (n : ℕ) :
    shapeCount t k (strip xs) n = shapeCount t k xs n := by
  have hr (ys : Row) : shapeCount t k (stripLeft ys).reverse n =
      shapeCount t k ys.reverse n := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      cases y
      · rw [List.reverse_cons,shape_right]
        exact ih
      · rfl
  rw [strip,hr,List.reverse_reverse]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · rw [shape_left t k xs]
      exact ih
    · rfl
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
