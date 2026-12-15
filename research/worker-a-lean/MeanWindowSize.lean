import MeanScreens
import RingWindows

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


noncomputable local instance : DecidableEq Route := Classical.typeDecidableEq Route

def windowSize (i : ℕ) : ℕ := if i=49 then 11 else if i=38 then 79 else 83

theorem window_size (ps : Fin 11 → PathID) (i : ℕ) (hi : i ∈ [49,38,27,16]) :
    (Spread.sites (pathSet p ps) i).card ≤ windowSize i := by
  let B := Finset.univ.image (fun d => pathOf p (ps d))
  have hs : ∀ g ∈ pathSet p ps, g ∈ B := by
    rintro g ⟨d,rfl⟩
    exact Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩
  have hq : B.card ≤ 11 := Finset.card_image_le.trans (by simp)
  have h49 := (Spread.terminal B hs).trans hq
  have h38 : (Spread.sites (pathSet p ps) 38).card ≤ 79 :=
    Spread.step B hs (d:=6) (j:=5) (by decide) (by decide) rfl hq h49 (by decide)
  have h27 : (Spread.sites (pathSet p ps) 27).card ≤ 83 :=
    Spread.step B hs (d:=6) (j:=5) (by decide) (by decide) rfl hq h38 (by decide)
  have h16 : (Spread.sites (pathSet p ps) 16).card ≤ 83 :=
    Spread.step B hs (d:=6) (j:=5) (by decide) (by decide) rfl hq h27 (by decide)
  simp at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact h49
  · exact h38
  · exact h27
  · exact h16

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
