import MeanShape1
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option Elab.async false

def cells2 : List Cell := [
  ([true],3,3),
  ([true,true],4,2),
  ([true,false,false,true],4,0),
  ([true],4,0),
  ([true,false,false,false,false,true],4,0),
  ([true,false,false,false,false,false,true],4,0),
  ([true,false,false,false,false,false,false,true],4,0),
  ([true,true],5,5),
  ([true,true,true],5,2),
  ([true,false,false,true],5,6),
  ([true,true,false,false,false,false,true],5,0),
  ([true,true,false,false,false,false,false,true],5,0),
  ([true,false,false,false,false,false,true,true],5,0),
  ([true,false,false,false,false,true,true],5,0),
  ([true,true,true,true],6,2),
  ([true,true,false,false,false,false,true,true],6,0)]

def tab2 := patched (shapeCount true 2) cells2

theorem tab2_eq : tab2 = shapeCount true 2 :=
  patched_eq tab1_eq (by decide +kernel)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
