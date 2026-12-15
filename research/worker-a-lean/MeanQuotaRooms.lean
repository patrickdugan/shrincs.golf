import Init.Data.Rat

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint

/-- Example allocation for the direct terms and the two weighted profiles.
All three charges must be bounded separately before this can close a row. -/
def directRoom : Rat := 70942921 / 10^42
def localRoom : Rat :=
  (205696083495669044013650817155 / 5192296858534827628530496329220096) /
    (2 * 10^31)
def deepRoom : Rat :=
  (2942101267875 / 324518553658426726783156020576256) / (2 * 10^16)

theorem room_check : directRoom + (localRoom + deepRoom) ≤ (73377005 : Rat) / 10^42 := by
  decide +kernel
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
