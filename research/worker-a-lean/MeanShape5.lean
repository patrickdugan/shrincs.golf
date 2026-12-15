import MeanShape4
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option Elab.async false

def cells5 : List Cell := [
  ([true],6,60),
  ([true,true],7,44),
  ([true,false,false,true],7,0),
  ([true],7,98),
  ([true,false,false,false,false,true],7,0),
  ([true,false,false,false,false,false,true],7,0),
  ([true,false,false,false,false,false,false,true],7,0),
  ([true,true],8,156),
  ([true,true,true],8,44),
  ([true,false,false,true],8,120),
  ([true,true,false,false,false,false,true],8,0),
  ([true,true,false,false,false,false,false,true],8,0),
  ([true,false,false,false,false,false,true,true],8,0),
  ([true,false,false,false,false,true,true],8,0),
  ([true,true,true,true],9,44),
  ([true,true,false,false,false,false,true,true],9,0)]

def tab5 := patched (shapeCount true 5) cells5

theorem tab5_eq : tab5 = shapeCount true 5 :=
  patched_eq tab4_eq (by decide +kernel)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
