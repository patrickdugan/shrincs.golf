import ShrincsGolfCandidate.Match.Tapered.CodeWQ10
import ShrincsGolfCandidate.Match.Tapered.SkelParams

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water.FlatNum
open GateC.Renewal
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

def cost (f : Nat → Nat) (n : Nat) :=
  (List.range n).foldl (fun a i => a +
    1001 * (massTable false).getD (2+i-1) 0 * f (2+i) * routes^(32-(2+i))) 0

def cut : Nat := 370150608313519499900607
def P (n : Nat) : Nat :=
  2^50 * (2 * (if n = 2 then 146734400^10 else (rankCount^10)^(n+1)))
def S (n : Nat) : Nat := 2^50 * ((rankCount^10)^n * cut^2)
def base : Nat := 1000 * 2^180
def pathRoom : Nat := 22394602844338732656319903046348840098797707663181468838274151758
def pairD : Nat := base * routes^2
def pairRoom : Nat := 405 * pairD - 1001 * (massTable false).getD (1-1) 0 * 10^59

theorem path_bill :
    200000000 * (cost P 31 * (base * 10^42)) ≤ pathRoom * (base * (routes^32 * routes)) := by
  decide +kernel

theorem pair_bill :
    750000 * (cost S 31 * (pairD * 10^59)) ≤ pairRoom * (base * (routes^32 * routes^2)) := by
  decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water.FlatNum
