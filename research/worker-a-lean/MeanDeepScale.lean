import Init.Data.Rat
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint

def deepMassCeiling : Rat := 2942101267875 / 324518553658426726783156020576256

theorem deep_scale :
    (66090 : Rat) * (9136 * 39916800 * (1/2048)^11) = deepMassCeiling := by
  decide +kernel

theorem deep_scale_decimal : deepMassCeiling < (906605 : Rat) / 10^26 := by
  decide +kernel
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
