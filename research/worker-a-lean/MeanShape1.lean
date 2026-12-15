import MeanShapeCounts
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option Elab.async false

def tab0 := shapeCount true 0
theorem tab0_eq : tab0 = shapeCount true 0 := rfl

def cells1 : List Cell := [
  ([true],2,1),
  ([true,true],3,1),
  ([true,false,false,true],3,0),
  ([true],3,0),
  ([true,false,false,false,false,true],3,0),
  ([true,false,false,false,false,false,true],3,0),
  ([true,false,false,false,false,false,false,true],3,0),
  ([true,true],4,0),
  ([true,true,true],4,1),
  ([true,false,false,true],4,1),
  ([true,true,false,false,false,false,true],4,0),
  ([true,true,false,false,false,false,false,true],4,0),
  ([true,false,false,false,false,false,true,true],4,0),
  ([true,false,false,false,false,true,true],4,0),
  ([true,true,true,true],5,1),
  ([true,true,false,false,false,false,true,true],5,0)]

def tab1 := patched (shapeCount true 1) cells1

theorem tab1_eq : tab1 = shapeCount true 1 :=
  patched_eq tab0_eq (by decide +kernel)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
