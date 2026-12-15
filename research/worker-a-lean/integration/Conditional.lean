import ShrincsGolfCandidate.Match.Tapered.MachineSignerLevels
import ShrincsGolfCandidate.Match.Tapered.CodeWLower
import MeanSeparated
import WaterEdges

namespace ShrincsGolfCandidate.Match.Tapered
open ShrincsGolf Closure Closure.Frontier
open GateC.Renewal (activeCaps)
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

theorem conditional_certificate
    (hb : Replay.BelowRoot)
    (hm : ∀ q ∈ meanLoads, MeanJoint.rowPrice origin q ≤ (activeCaps.getD (q-1) 0 : ℚ) / 10^42)
    (hp : Water.total Water.fastPath * Water.pathD ≤ Water.pathRoom * Water.denom routes)
    (hs : Water.total Water.fastPair * (Water.pairD * 10^59) ≤ Water.pairRoom * Water.denom (routes^2)) :
    ShrincsGolf.Certificate Native.candidate 549600 :=
  Native.certificate_of_security (Replay.secure_of_lower hb (MeanJoint.table_of_split hm)
    (Water.fast_path_iff.mpr hp) (Water.fast_pair_iff.mpr hs))

#print axioms conditional_certificate
#print axioms Native.image_bytes
#print axioms MeanJoint.eleven_of_split
#print axioms Water.path_short
#print axioms Water.pairFast_eq
end ShrincsGolfCandidate.Match.Tapered
