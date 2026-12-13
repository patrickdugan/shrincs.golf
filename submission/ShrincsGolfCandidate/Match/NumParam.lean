import Mathlib.Data.Nat.Notation
/-! Parameters and witness literals of S = 2,760: matched siblings, folded leaf, weighted middle words (255 ranks), no counter sent, from `Next60Num.lean`. Layers are counted from the bottom. -/
set_option maxRecDepth 100000
namespace Match2769
/-! ### Parameters -/
/-- Signature bytes. -/
def SZ : Nat := 2757
/-- Chain radix `A * 2^121`, Merkle radix `A * 2^120`. -/
def A : Nat := 135
/-- Guard step 1: radix `H1 * 2^121`. -/
def H1 : Nat := 143
/-- Prime of the chain starts: `A * 2^121 - PSUB`. -/
def PSUB : Nat := 7
/-- Leaves, deep leaves, height, chains, chain length, digit sum. -/
def N : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def deep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def ht : Nat → Nat | 0 => 9 | 1 => 10 | 2 => 9 | _ => 9
def L : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def w : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def V : Nat → Nat | 0 => 441 | 1 => 397 | 2 => 441 | _ => 397
/-- A leaf has no counter hit with probability at most `2^-B l`. -/
def B : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
/-- Carry of the counter search; tries after which a leaf fails with at most `2^-B l`. No counter is sent: tree `l` offers `CR (l+1) + 100` pairs (`mTop`), the few-time top `CR 0 + 100`. -/
def CT : Nat → Nat | 0 => 48784 | 1 => 56181 | 2 => 48784 | _ => 56181
def CR : Nat → Nat | 0 => 647241 | 1 => 908293 | 2 => 953829 | _ => 1342694
/-- Carry of the digest. -/
def T_MSG : Nat := 108098
/-- Digest: raw bits and three words. -/
def RAW : Nat := 81
def W1 : Nat := 50
def W2 : Nat := 62
def W3 : Nat := 63
/-- Matched bits by depth, from depth 1: trees of layers 0 to 3, few-time tops with 16, 32, 64 owners (tip-join bt4 = 3 on trees 4..6). -/
def mb : List (List Nat) := [[6, 8, 9, 7, 6, 5, 5, 0], [6, 8, 9, 7, 6, 5, 4, 4, 0], [6, 9, 9, 7, 6, 5, 5, 0], [19, 8, 7, 6, 4, 4, 4, 0], [6, 9, 9, 3], [6, 9, 9, 4, 3], [6, 9, 9, 4, 4, 3]]
/-- List caps by depth. -/
def ls : List (List Nat) := [[7668, 1473, 966, 404, 201, 112, 92, 11], [7860, 1495, 979, 411, 206, 116, 72, 63, 10], [9318, 2294, 1193, 450, 216, 120, 99, 10], [7183, 1492, 543, 274, 134, 115, 112, 12], [6477, 1915, 1083, 114], [6477, 1915, 1083, 156, 114], [6477, 1915, 1083, 156, 75, 114]]
/-- Nonce ranges: layers 0 to 3, few-time top. -/
def R : Nat → Nat | 0 => 11 | 1 => 10 | 2 => 10 | 3 => 12 | _ => 114
/-- Failed leaves per layer that a key of the strong and of the weak tier stays below. -/
def fs : Nat → Nat | 0 => 614408 | 1 => 83 | 2 => 3 | _ => 1
def fw : Nat → Nat | 0 => 614408 | 1 => 146 | 2 => 13 | _ => 6
/-! ### Witnesses: every one is checked in `NumSheet`, `NumMoment` or `NumSec` -/
/-- Words with digit sum `V l`; those that the signer takes: at most 2 largest digits, and the rule `FoldOK`. -/
def NX : Nat → Nat | 0 => 3678325644537860167151244618087285 | 1 => 3194032312224213006130468879363600 | 2 => 3678325644537860167151244618087285 | _ => 3194032312224213006130468879363600
def NS : Nat → Nat | 0 => 3651275060837418759234603033940030 | 1 => 3149627373765904546993620726510918 | 2 => 3651275060837418759234603033940030 | _ => 3149627373765904546993620726510918
/-- Skips per word, over 10^7. -/
def q : Nat → Nat | 0 => 73541 | 1 => 139025 | 2 => 73541 | _ => 139025
def K_MSG : Nat := 4002
/-- `Z1 = 2^T1 * O1`, `Z3 = 2^T3 * O3`. -/
def T1 : Nat := 7
def O1 : Nat := 39
def T3 : Nat := 4
def O3 : Nat := 135
/-- Longest list. -/
def LMAX : Nat := 9318
/-- Remainders of the carried nodes: raw low bits, radix of the top digit. -/
def TLO : Nat := 80
def THI : Nat := 524
def CLO : Nat → Nat | 0 => 104 | 1 => 104 | 2 => 104 | _ => 104
def CHI : Nat → Nat | 0 => 91 | 1 => 79 | 2 => 91 | _ => 79
/-- Weight of failing leaves. -/
def wt : Nat → Nat | 0 => 5391361 | 1 => 336961 | 2 => 10531 | _ => 165
/-- Over 10^10: counter search. -/
def SrN : Nat → Nat | 0 => 11703310759 | 1 => 12029663300 | 2 => 11703310759 | _ => 12029663300
/-- Upper bounds of e^-x, over 2^160. -/
def ex : List (Nat × Nat) := [(12523616425387869174644160, 46325023419072802999205911139075676745853177), (12523857015110012636250983, 46315805140015898498845751272682040582759107), (12700956884984301893802743, 40004409586897260891728772748088053260445820), (15028339710465443009572992, 5834705169246018806696964698631567441124002), (15028628418132015163501180, 5833311929925805713327488933778312545642159), (15241148261981162272563292, 4892936470567728936188243242763944895017835), (18034007652558531611487590, 485582288669430452760474579130076570975208), (18034354101758418196201416, 485443152347189180795790638324119357180355), (18289377914377394727075950, 393118634941165917254651911468445892176331)]
/-- Shift, over `100 * 2^127`; price of a light path. -/
def DN : Nat := 43
def kap : Nat → Nat | 0 => 7360392091 | 1 => 4416235255 | _ => 2649741153
/-- Second moment from coverage that is not direct, over 2^176; second moment, over 100 * 2^168; whole security sum, over 10^5 * 2^127. -/
def XN : Nat := 890
def MN : Nat := 576
def SN : Nat := 99999
end Match2769

/-! The enumeration order is shared by the executable search and the
finite probability model. It only depends on the matching predicate. -/
namespace ShrincsGolfCandidate.Match
variable {V : Type}

/-- Pairs found at half-step `s`: even steps read a new left entry, odd ones a new right entry. -/
def newp (r : V → V → Bool) (xs ys : List V) (s : ℕ) : List (V × V) :=
  if s % 2 = 0 then xs[s / 2]?.toList.flatMap fun x => ((ys.take (s / 2)).filter fun y => r x y).map fun y => (x, y)
  else ys[s / 2]?.toList.flatMap fun y => ((xs.take (s / 2 + 1)).filter fun x => r x y).map fun x => (x, y)

/-- Pairs found in the first `s` half-steps. -/
def disc (r : V → V → Bool) (xs ys : List V) : ℕ → List (V × V)
  | 0 => []
  | s + 1 => disc r xs ys s ++ newp r xs ys s

end ShrincsGolfCandidate.Match
