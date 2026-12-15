import MeanShape7
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option Elab.async false

def cells8 : List Cell := [
  ([true],9,1224),
  ([true,true],10,896),
  ([true,false,false,true],10,0),
  ([true],10,3904),
  ([true,true],11,4600)]

def tab8 := patched (shapeCount true 8) cells8

theorem tab8_eq : tab8 = shapeCount true 8 :=
  patched_eq tab7_eq (by decide +kernel)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
