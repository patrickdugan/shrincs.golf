import ShrincsGolfCandidate.Match.Tapered.FirewallAndComposition

/-! The two-step recurrence starts from zero, so monotonicity makes it
a lower bound for the full recurrence. Test the local two-level cost
and the whole-tree cost, including deep subtrees, against that bound.
The three smallest loads have their own geometric proofs. -/
namespace ShrincsGolfCandidate.Match.Tapered.Closure
open GateC (Q pPosQ P1Q crecStepQ champM)

def triplePrice (q t t' : Nat) :=
  Q.mul (Q.ofNat (q*(q-1)*(q-2))) (Q.mul (pPosQ champM t') (Q.sq (pPosQ champM t)))

def shallowPrice (q t : Nat) := Q.add (P1Q champM Q.one q t)
  (Q.add (Q.add (triplePrice q (t+1) t) (triplePrice q (t+1) t)) (triplePrice q (t+1) (t+1)))

def bottomTwo (q t : Nat) := crecStepQ champM Q.one q t (crecStepQ champM Q.one q (t+1) Q.zero)

def pow11 (a : Q) : Q :=
  let a2 := Q.sq a
  let a4 := Q.sq a2
  Q.mul (Q.sq a4) (Q.mul a2 a)

def fullQ (q t : Nat) : Q :=
  let z := Q.mul (Q.ofNat q) (pPosQ champM t)
  let d := Q.mkQ ((q-1 : Nat) : Int) (max 1 q) (by omega)
  let reg := Q.mul (Q.sq z) (Q.add Q.one (Q.mul (Q.mkQ 7 2) z))
  let tail := Q.mul (Q.mkQ (66090*107) 1000) (pow11 (Q.mul (Q.mkQ 40 9) z))
  Q.mul d (Q.add reg tail)

def checkPrices (q t : Nat) : Bool :=
  let b := bottomTwo q t
  decide (Q.le (shallowPrice q t) b) && (decide (q < 4) || decide (Q.le (fullQ q t) b))

set_option maxHeartbeats 4000000 in
theorem checkBoth : ∀ q < 81, ∀ t < 38, checkPrices q t = true := by
  decide +kernel

theorem shallow_check (q : Nat) (hq : q < 81) (t : Nat) (ht : t < 38) :
    Q.le (shallowPrice q t) (bottomTwo q t) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (checkBoth q hq t ht)).1

theorem full_check (q : Nat) (hq : 4 ≤ q) (hQ : q < 81) (t : Nat) (ht : t < 38) :
    Q.le (fullQ q t) (bottomTwo q t) := by
  have hh := (Bool.and_eq_true_iff.mp (checkBoth q hQ t ht)).2
  simpa only [decide_eq_false (Nat.not_lt.mpr hq),Bool.false_or,decide_eq_true_eq] using hh

end ShrincsGolfCandidate.Match.Tapered.Closure
