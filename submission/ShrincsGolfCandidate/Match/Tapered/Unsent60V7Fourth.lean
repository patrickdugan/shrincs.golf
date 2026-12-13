import ShrincsGolfCandidate.Match.Tapered.PairFourthMoment
import ShrincsGolfCandidate.Match.Tapered.Unsent60Tab1

/-! FRAMEUP-02 unshifted fourth-moment cross-check for the new layer-zero root.
The normal lev checks also apply the shifted bound proved in CostLevel. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace ShrincsGolfCandidate.Match.Tapered.Cost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open ShrincsGolfCandidate.Match.FourthMoment
noncomputable def cells4 (c gE D M : ℕ) (rs : List ℕ) (G : Pl) (vs : List ℕ) : ℕ → ℕ → Pl → Pl → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Pl → Pl → Bool) (fun _ _ _ _ => true)
    (fun v _ ih T pv l cs => fn (Nat.mul (Nat.pred T) c) fun X => fn (Nat.add X (Nat.add (Nat.div X 8) (Nat.add (Nat.mul 16 c) M))) fun thr =>
      (fun (l cs : Pl) => fn (headP cs) fun pc =>
        cond (Nat.ble pv v) (cond (Nat.ble
          (cond (Nat.ble T (Pair.thresholds c)) (run0 (cheb4 X c) gE pc (Nat.pred T) cs rs G W 0) (run1 (cheb4 X c) gE pc cs l W 0))
          (Nat.mul v W)) (fn (Nat.add T (cond (Nat.blt T D) 1 (Nat.div T D))) fun T => ih T v l cs) false) false)
        (dropP X l) (dropP thr cs)) vs

/-- Identical to `CostEval.lev`, using `cells4`. -/
noncomputable def lev4 (z b C : ℕ) (A B vs : List ℕ) : Bool :=
  Nat.blt C A.length && Nat.blt C B.length && Nat.blt 0 C &&
    (fun G => fn (lastG G 0) fun gE => cells4 (2 ^ b) gE 200 (match b with | 5 => 5185 | 4 => 2026 | 3 => 901 | 2 => 401 | _ => 0)
      (prow b) G vs 1 S G (thin 48 G 2 2)) (grid Nat.mul z C A B)

theorem c7_fourth : lev4 18446798701602677395 8 1473 (full 200 v6) (full 200 v6) v7 = true := by decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Cost
