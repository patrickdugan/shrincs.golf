import MeanShape6
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option Elab.async false

def cells7 : List Cell := [
  ([true],8,448),
  ([true,true],9,328),
  ([true,false,false,true],9,0),
  ([true],9,1196),
  ([true,true],10,1512),
  ([true,true,true],10,328),
  ([true,false,false,true],10,896),
  ([true,true,true,true],11,328)]

def tab7 := patched (shapeCount true 7) cells7

theorem tab7_eq : tab7 = shapeCount true 7 :=
  patched_eq tab6_eq (by decide +kernel)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
