import ShrincsGolfCandidate.Match.SearchNum
import ShrincsGolfCandidate.Match.Tapered.SkelParams

/-! SearchNum witnesses for the 22 internal levels of trees 0, 1 and 2. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace ShrincsGolfCandidate.Match.Tapered.Cost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
theorem cap0_0 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 0 []).getD 0 0) ((ls.getD 0 []).getD 0 0)
    (mT 0 - 1) 932307 4074 543 40 = true := by decide +kernel
theorem cap0_1 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 0 []).getD 1 0) ((ls.getD 0 []).getD 1 0)
    ((ls.getD 0 []).getD 0 0 - 1) 36530 3780 40 40 = true := by decide +kernel
theorem cap0_2 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 0 []).getD 2 0) ((ls.getD 0 []).getD 2 0)
    ((ls.getD 0 []).getD 1 0 - 1) 10433 3418 40 40 = true := by decide +kernel
theorem cap0_3 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 0 []).getD 3 0) ((ls.getD 0 []).getD 3 0)
    ((ls.getD 0 []).getD 2 0 - 1) 22680 3345 40 40 = true := by decide +kernel
theorem cap0_4 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 0 []).getD 4 0) ((ls.getD 0 []).getD 4 0)
    ((ls.getD 0 []).getD 3 0 - 1) 24442 3168 40 40 = true := by decide +kernel
theorem cap0_5 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 0 []).getD 5 0) ((ls.getD 0 []).getD 5 0)
    ((ls.getD 0 []).getD 4 0 - 1) 30106 3048 40 40 = true := by decide +kernel
theorem cap0_6 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 0 []).getD 6 0) ((ls.getD 0 []).getD 6 0)
    ((ls.getD 0 []).getD 5 0 - 1) 24730 2770 40 40 = true := by decide +kernel
theorem cap1_0 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 0 0) ((ls.getD 1 []).getD 0 0)
    (mT 1 - 1) 1056250 4071 613 46 = true := by decide +kernel
theorem cap1_1 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 1 0) ((ls.getD 1 []).getD 1 0)
    ((ls.getD 1 []).getD 0 0 - 1) 37076 3782 40 46 = true := by decide +kernel
theorem cap1_2 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 2 0) ((ls.getD 1 []).getD 2 0)
    ((ls.getD 1 []).getD 1 0 - 1) 10573 3413 40 46 = true := by decide +kernel
theorem cap1_3 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 3 0) ((ls.getD 1 []).getD 3 0)
    ((ls.getD 1 []).getD 2 0 - 1) 23016 3343 40 46 = true := by decide +kernel
theorem cap1_4 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 4 0) ((ls.getD 1 []).getD 4 0)
    ((ls.getD 1 []).getD 3 0 - 1) 25050 3162 40 46 = true := by decide +kernel
theorem cap1_5 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 5 0) ((ls.getD 1 []).getD 5 0)
    ((ls.getD 1 []).getD 4 0 - 1) 31181 3048 40 46 = true := by decide +kernel
theorem cap1_6 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 6 0) ((ls.getD 1 []).getD 6 0)
    ((ls.getD 1 []).getD 5 0 - 1) 38707 3052 41 46 = true := by decide +kernel
theorem cap1_7 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 7 0) ((ls.getD 1 []).getD 7 0)
    ((ls.getD 1 []).getD 6 0 - 1) 33869 2839 40 46 = true := by decide +kernel
theorem cap2_0 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 2 []).getD 0 0) ((ls.getD 2 []).getD 0 0)
    (mT 2 - 1) 1772467 4081 1015 51 = true := by decide +kernel
theorem cap2_1 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 2 []).getD 1 0) ((ls.getD 2 []).getD 1 0)
    ((ls.getD 2 []).getD 0 0 - 1) 22585 3695 40 51 = true := by decide +kernel
theorem cap2_2 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 2 []).getD 2 0) ((ls.getD 2 []).getD 2 0)
    ((ls.getD 2 []).getD 1 0 - 1) 12853 3393 40 51 = true := by decide +kernel
theorem cap2_3 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 2 []).getD 3 0) ((ls.getD 2 []).getD 3 0)
    ((ls.getD 2 []).getD 2 0 - 1) 24416 3379 40 51 = true := by decide +kernel
theorem cap2_4 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 2 []).getD 4 0) ((ls.getD 2 []).getD 4 0)
    ((ls.getD 2 []).getD 3 0 - 1) 25901 3179 40 51 = true := by decide +kernel
theorem cap2_5 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 2 []).getD 5 0) ((ls.getD 2 []).getD 5 0)
    ((ls.getD 2 []).getD 4 0 - 1) 31987 3058 40 51 = true := by decide +kernel
theorem cap2_6 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 2 []).getD 6 0) ((ls.getD 2 []).getD 6 0)
    ((ls.getD 2 []).getD 5 0 - 1) 40320 3059 42 51 = true := by decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Cost
