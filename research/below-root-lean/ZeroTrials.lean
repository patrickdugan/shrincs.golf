import ShrincsGolfCandidate.Match.Tapered.CodeWCovFrontier

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open Classical
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Route.ofRank Route.index Route.sibling known

namespace ZeroMerge
variable {S : Set Route}


open GateC.Renewal Bgs4.Ext2899.R97
open S2795.Cen (ev_const ev_mul ev_sum)
variable {A : Finset Pos}
set_option exponentiation.threshold 8192

/-- A hit only needs to match a position and a single bit. -/
def hit (p : Pos) (b : Bool) (x : Digest) : Prop := x.1 = p ∧ x.2.val.testBit 0 = b

def many (P : Digest → Prop) (m : ℕ) (xs : List Digest) : Prop :=
  m ≤ (xs.filter (fun x => decide (P x))).length

theorem many_le (D : ProbComp Digest) (P : Digest → Prop) (n m : ℕ) :
    Pr[many P m | sampleList D n] ≤ (n.choose m : ENNReal) * Pr[P | D] ^ m := by
  induction n generalizing m with
  | zero =>
    cases m <;> simp [sampleList,many]
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.choose_succ_succ,Nat.cast_add,add_mul,pow_succ]
      rw [← expectedValue_ite_one,sampleList,expectedValue_bind]
      let a := (n.choose m : ENNReal)*Pr[P | D]^m
      let c := (n.choose (m+1) : ENNReal)*Pr[P | D]^(m+1)
      refine le_trans (b:=expectedValue D (fun x => (if P x then 1 else 0)*a+c)) ?_ ?_
      · apply expectedValue_mono
        intro x
        simp only [expectedValue_bind,expectedValue_pure]
        by_cases hx : P x
        · have eq (l : List Digest) : many P (m+1) (x::l) ↔ many P m l := by
            simp [many,List.filter,hx]
          simp only [eq,expectedValue_ite_one,hx,if_true,one_mul]
          exact (ih m).trans le_self_add
        · have eq (l : List Digest) : many P (m+1) (x::l) ↔ many P (m+1) l := by
            simp [many,List.filter,hx]
          simp only [eq,expectedValue_ite_one,hx,if_false,zero_mul,zero_add]
          exact ih (m+1)
      · rw [expectedValue_add,S2795.Cen.ev_const,expectedValue_mul_const,expectedValue_ite_one]
        unfold a c
        rw [pow_succ,mul_comm (Pr[P | D]) _,mul_assoc]

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
