import MeanShape3
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option Elab.async false

def cells4 : List Cell := [
  ([true],5,22),
  ([true,true],6,16),
  ([true,false,false,true],6,0),
  ([true],6,24),
  ([true,false,false,false,false,true],6,0),
  ([true,false,false,false,false,false,true],6,0),
  ([true,false,false,false,false,false,false,true],6,0),
  ([true,true],7,50),
  ([true,true,true],7,16),
  ([true,false,false,true],7,44),
  ([true,true,false,false,false,false,true],7,0),
  ([true,true,false,false,false,false,false,true],7,0),
  ([true,false,false,false,false,false,true,true],7,0),
  ([true,false,false,false,false,true,true],7,0),
  ([true,true,true,true],8,16),
  ([true,true,false,false,false,false,true,true],8,0)]

def tab4 := patched (shapeCount true 4) cells4

theorem tab4_eq : tab4 = shapeCount true 4 :=
  patched_eq tab3_eq (by decide +kernel)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
