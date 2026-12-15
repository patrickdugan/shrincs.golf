import Init.Data.Rat
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint.Window

theorem numeric :
    let u : Rat := 11 * (1/2048) * (79 * (1/2048) * (83 * (1/2048) * (83 * (1/2048) * 1)))
    let b : Rat := 2942101267875 / 324518553658426726783156020576256
    let c : Rat := 40 * (2203 * (462 * (1/2048)^6))
    let d : Rat := (100 * ((2203 * 2203) * 261360)) * (1/2048)^8
    b * (1/10000000000 * u) + b * (c+d) * u < b / (2 * 10^16) - 141 / 10^39 := by
  decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint.Window
