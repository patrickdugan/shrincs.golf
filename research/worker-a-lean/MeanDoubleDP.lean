import MeanOverlapDP

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint.Window.Overlap
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000

/-- Codes 0, 1 and 2 mean unrestricted, at most one reader and two
readers. Charge zero for a mask or for three or more readers. -/
def points (a : Fin 3) : Nat :=
  if a = 0 then 0 else if a = 1 then 3 else 2

def doubleWeight (a : Fin 3) (d : Fin 7) : Nat :=
  if a = 2 then [100000,96232,85381,69147,50055,30789,13620].getD d.val 0
  else weight (a == 1) d

def score (f : Fin 5 → Fin 3) := ((List.finRange 5).map (fun i => points (f i))).sum

def codes (a b c d e : Fin 3) (i : Fin 5) := [a,b,c,d,e].getD i.val 0

theorem double_numeric0 : ∀ b c d e : Fin 3,
    let f := codes 0 b c d e
    (charge (fun i => doubleWeight (f i)) : Rat) / 10^9 ≤
      157/50 * (91/125)^score f := by
  decide +kernel

theorem double_numeric1 : ∀ b c d e : Fin 3,
    let f := codes 1 b c d e
    (charge (fun i => doubleWeight (f i)) : Rat) / 10^9 ≤
      157/50 * (91/125)^score f := by
  decide +kernel

theorem double_numeric2 : ∀ b c d e : Fin 3,
    let f := codes 2 b c d e
    (charge (fun i => doubleWeight (f i)) : Rat) / 10^9 ≤
      157/50 * (91/125)^score f := by
  decide +kernel

theorem double_numeric : ∀ a b c d e : Fin 3,
    let f := codes a b c d e
    (charge (fun i => doubleWeight (f i)) : Rat) / 10^9 ≤
      157/50 * (91/125)^score f := by
  intro a
  have h : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases h with rfl|rfl|rfl
  · exact double_numeric0
  · exact double_numeric1
  · exact double_numeric2

theorem double_block (f : Fin 5 → Fin 3) :
    (charge (fun i => doubleWeight (f i)) : Rat) / 10^9 ≤ 157/50 * (91/125)^score f := by
  have hf : f = codes (f 0) (f 1) (f 2) (f 3) (f 4) := by
    funext i
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [hf]
  exact double_numeric (f 0) (f 1) (f 2) (f 3) (f 4)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint.Window.Overlap
