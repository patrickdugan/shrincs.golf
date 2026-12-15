import MeanShape5
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option Elab.async false

def cells6 : List Cell := [
  ([true],7,164),
  ([true,true],8,120),
  ([true,false,false,true],8,0),
  ([true],8,352),
  ([true,false,false,false,false,true],8,0),
  ([true,false,false,false,false,false,true],8,0),
  ([true,false,false,false,false,false,false,true],8,0),
  ([true,true],9,492),
  ([true,true,true],9,120),
  ([true,false,false,true],9,328),
  ([true,true,false,false,false,false,true],9,0),
  ([true,true,false,false,false,false,false,true],9,0),
  ([true,false,false,false,false,false,true,true],9,0),
  ([true,false,false,false,false,true,true],9,0),
  ([true,true,true,true],10,120),
  ([true,true,false,false,false,false,true,true],10,0)]

def tab6 := patched (shapeCount true 6) cells6

theorem tab6_eq : tab6 = shapeCount true 6 :=
  patched_eq tab5_eq (by decide +kernel)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
