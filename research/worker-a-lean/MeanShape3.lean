import MeanShape2
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option Elab.async false

def cells3 : List Cell := [
  ([true],4,8),
  ([true,true],5,6),
  ([true,false,false,true],5,0),
  ([true],5,5),
  ([true,false,false,false,false,true],5,0),
  ([true,false,false,false,false,false,true],5,0),
  ([true,false,false,false,false,false,false,true],5,0),
  ([true,true],6,14),
  ([true,true,true],6,6),
  ([true,false,false,true],6,16),
  ([true,true,false,false,false,false,true],6,0),
  ([true,true,false,false,false,false,false,true],6,0),
  ([true,false,false,false,false,false,true,true],6,0),
  ([true,false,false,false,false,true,true],6,0),
  ([true,true,true,true],7,6),
  ([true,true,false,false,false,false,true,true],7,0)]

def tab3 := patched (shapeCount true 3) cells3

theorem tab3_eq : tab3 = shapeCount true 3 :=
  patched_eq tab2_eq (by decide +kernel)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
