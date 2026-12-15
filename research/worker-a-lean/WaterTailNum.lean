import WaterFlatNum

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water.TailNum
set_option maxRecDepth 12000
set_option maxHeartbeats 500000
def guaranteed : Nat → Nat
  | 0 => 1
  | q+1 => guaranteed q * (2^50 - q*(70*2^39))

def minimum (n : Nat) := guaranteed n * (rankCount^10)^n

theorem coverage :
    229426 * FlatNum.cost (fun n => routes^n) 31 ≤ 1000000 * FlatNum.cost minimum 31 := by
  decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water.TailNum
