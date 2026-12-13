import ShrincsGolfCandidate.Match.Tapered.FirewallAndComposition

/-! Integer checks for combinations using the immediate external parents
or one further layer. The two-step bound uses zero for later layers,
so it is below the full monotone recurrence. -/
namespace ShrincsGolfCandidate.Match.Tapered.Closure
open GateC (Q pPosQ P1Q crecStepQ champM)

def triplePrice (q t t' : Nat) :=
  Q.mul (Q.ofNat (q*(q-1)*(q-2))) (Q.mul (pPosQ champM t') (Q.sq (pPosQ champM t)))

def shallowPrice (q t : Nat) := Q.add (P1Q champM Q.one q t)
  (Q.add (Q.add (triplePrice q (t+1) t) (triplePrice q (t+1) t)) (triplePrice q (t+1) (t+1)))

def bottomTwo (q t : Nat) := crecStepQ champM Q.one q t (crecStepQ champM Q.one q (t+1) Q.zero)

set_option maxHeartbeats 2500000 in
theorem shallow_check : ∀ q < 81, ∀ t < 38, Q.le (shallowPrice q t) (bottomTwo q t) := by
  decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Closure
