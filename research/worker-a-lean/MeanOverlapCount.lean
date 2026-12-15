import Init.Data.Rat

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint.Window.Overlap
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- All dates outside the ten-layer certificate, with the eleven
fresh bits needed by cert_meet_bound and cert_both. -/
def farDates (l : Nat) : List Nat :=
  ((List.range 40).map (· + 10)).filter fun i => decide (i + 11 ≤ l ∨ l + 20 ≤ i)

def datePairs (l : Nat) : List (Nat × Nat) :=
  (farDates l).flatMap fun i =>
    ((farDates l).filter fun j => decide (i + 11 ≤ j)).map (i, ·)

def starts : List Nat := (List.range 30).map (· + 10)

theorem single_count : (starts.map fun l => (farDates l).length).sum = 400 := by
  decide +kernel

theorem pair_count : (starts.map fun l => (datePairs l).length).sum = 450 := by
  decide +kernel

/-- Number of subsets of 11 donors of sizes 2, 3, 4 and 5. -/
def teams (k : Nat) : Nat :=
  [0,0,55,165,330,462].getD k 0

/-- Ordered teams. Members of the first may also be on the second. -/
def both (k : Nat) : Nat :=
  ((List.range 6).map fun j => teams j * teams (k-j)).sum

def oneBill (k : Nat) (limit : Rat) : Rat :=
  400 * 2203 * teams k * (1/2048)^k * limit

def twoBill (k : Nat) (limit : Rat) : Rat :=
  450 * 2203^2 * both k * (1/2048)^k * limit

def bills : Rat :=
  oneBill 3 (1/10^8) + oneBill 4 (1/10^5) + oneBill 5 (1/100) +
  twoBill 4 (1/10^9) + twoBill 5 (1/10^7) + twoBill 6 (1/10^4) + twoBill 7 (1/10)

/-- The seven collision classes together fit the residual allocation.
The leading 2203 counts starting sites. The thirty starting layers
are already counted in single_count and pair_count. -/
theorem collision_budget :
    let u : Rat := 11 * 79 * 83^2 / 2048^4
    let perFamily : Rat := 9136 * 39916800 * (1/2048)^11
    2203 * perFamily * u * bills < 140 / 10^39 := by
  decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint.Window.Overlap
