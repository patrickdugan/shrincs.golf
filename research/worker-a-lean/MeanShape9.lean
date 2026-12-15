import MeanShape8
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option Elab.async false

def cells9 : List Cell := [
  ([true],10,3344),
  ([true,true],11,2448),
  ([true],11,12408)]

def tab9 := patched (shapeCount true 9) cells9

theorem tab9_eq : tab9 = shapeCount true 9 :=
  patched_eq tab8_eq (by decide +kernel)

theorem deep_eleven_count : shapeCount true 10 [true] 11 = 9136 := by
  change oneLayer true 9 [true] 11 (shapeCount true 9) = 9136
  rw [← tab9_eq]
  decide +kernel

theorem late_ten_count : shapeCount true 9 [true] 10 = 3344 := by
  rw [← tab9_eq]
  decide +kernel

theorem late_eleven_count : shapeCount true 9 [true] 11 = 12408 := by
  rw [← tab9_eq]
  decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
