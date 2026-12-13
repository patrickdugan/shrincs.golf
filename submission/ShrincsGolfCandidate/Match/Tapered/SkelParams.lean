/-! Tapered Ring parameters for the primary FRAMEUP-04 construction. -/
set_option maxRecDepth 200000
set_option exponentiation.threshold 100000000
namespace ShrincsGolfCandidate.Match.Tapered

def SZ : Nat := 2748
def BUDGET_SIGN : Nat := 3744996
def BUDGET_KEYGEN : Nat := 395263
def A : Nat := 135
def H1 : Nat := 143
def KH : Nat := 2 ^ 24 / A
def RING_M : Nat := 2203
def HMSG_T : Nat := 154000
def TLO : Nat := 80
def THI : Nat := 1839
def SCAN_BITS : Nat := 2
def CAP_POW : Nat := 26
def FTS_BUILD : Nat := 644385
def FTS_VERIFY : Nat := 464

def N : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def deep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def ht : Nat → Nat | 0 => 9 | 1 => 10 | 2 => 9 | _ => 9
def L : Nat → Nat | 0 => 20 | 1 => 22 | 2 => 21 | _ => 22
def w : Nat → Nat | 0 => 66 | 1 => 43 | 2 => 54 | _ => 43
def V : Nat → Nat | 0 => 512 | 1 => 397 | 2 => 441 | _ => 397
def B : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
def R_nonce : Nat → Nat | 0 => 11 | 1 => 10 | 2 => 10 | _ => 12

def NX : Nat → Nat
  | 0 => 3148639499728924396265436476982465
  | 1 => 3194032312224213006130468879363600
  | 2 => 3678325644537860167151244618087285
  | _ => 3194032312224213006130468879363600

def NS : Nat → Nat
  | 0 => 3135643052720291401482335013342795
  | 1 => 3149627373765904546993620726510918
  | 2 => 3651275060837418759234603033940030
  | _ => 3149627373765904546993620726510918

def CT : Nat → Nat | 0 => 56991 | 1 => 56181 | 2 => 48784 | _ => 56181
def CHI : Nat → Nat | 0 => 156 | 1 => 158 | 2 => 182 | _ => 158
def q_skip : Nat → Nat | 0 => 41277 | 1 => 139025 | 2 => 73541 | _ => 139025
def CR : Nat → Nat | 0 => 753676 | 1 => 908293 | 2 => 953829 | _ => 1342694
def mT (l : Nat) : Nat := CR (l + 1) + 100
def SrN : Nat → Nat | 0 => 12040562272 | 1 => 12029663300 | 2 => 11703310759 | _ => 12029663300
def X_cheb4 : Nat → Nat | 0 => 31752 | 1 => 35171 | 2 => 29965 | _ => 12336
def XK_cheb4 : Nat := 12368
def HB : Nat → Nat | 0 => 124436 | 1 => 153876 | 2 => 124256 | _ => 101364
def LMAX : Nat := 7859


def SALT_BITS : Nat := 92
def N_CHAINS : Nat := 135
def N_MERKLE : Nat := 33
def mb : List (List Nat) :=
  [[6, 8, 9, 7, 6, 5, 5], [6, 8, 9, 7, 6, 5, 4, 4],
   [5, 9, 9, 7, 6, 5, 4], [19, 8, 7, 6, 4, 4, 4]]
def ls : List (List Nat) :=
  [[7667, 1473, 966, 405, 201, 112, 92],
   [7859, 1495, 979, 411, 206, 116, 72, 63],
   [6594, 1947, 1108, 436, 213, 119, 75],
   [7183, 1492, 543, 274, 134, 115, 112]]
def prfCalls (n : Nat) : Nat := n / 12 * 13 + if n % 12 = 0 then 0 else n % 12 + 1
def chainRadix : Nat := A * 2 ^ 121
def guardRadix : Nat := H1 * 2 ^ 121
def merkleRadix : Nat := A * 2 ^ 120
def positions : Nat := N 0 * N 1 * N 2 * N 3
def rankCount : Nat := 1190
def routes : Nat := 2 ^ 50 * rankCount ^ 10
def digestSpace : Nat := positions * routes * HMSG_T
def copies : Nat := 2 ^ 256 / digestSpace

/-- Rejection of the incomplete final interval makes all positions, routes and
carries equiprobable. This checks the mass per carry used by the budget sheet. -/
theorem digest_mass :
    positions = 107139301376 ∧ 0 < copies ∧ copies * digestSpace ≤ 2 ^ 256 ∧
    2 ^ 256 < (copies + 1) * digestSpace ∧
    2 ^ 256 ≤ (HMSG_T + 1) * positions * routes * copies := by decide +kernel

/-- Polynomial coefficients via packed base 2^160. The entire mass is
bounded by 66^22, so coefficients cannot carry between adjacent slots. -/
def coef (w n v : Nat) :=
  ((2^(160*w) - 1) / (2^160 - 1)) ^ n / 2^(160*v) % 2^160

def fM (l : Nat) : Nat := (L l - 3 + 1) / 2
/-- Failing 3-chain digit triples for staggered offsets 0, 3, 6 mod `m`. -/
def foldBad (m d0 d1 d2 : Nat) : Bool :=
  !((3 ≤ d0 || m - 3 ≤ d2 || m ≤ d1) && (3 ≤ d1 || 6 ≤ d0 || m ≤ d2) && (m - 6 ≤ d2 || m - 3 ≤ d1 || m ≤ d0))
def badCnt (m a : Nat) : Nat :=
  ((List.range m).map fun d0 => ((List.range m).map fun d1 =>
    if d0 + d1 ≤ a ∧ a - d0 - d1 < m ∧ foldBad m d0 d1 (a - d0 - d1) = true then 1 else 0).sum).sum
/-- Words of 3 failing absorbing digits and `n` digits below `w` with digit sum `v`. -/
def coef2 (m w n v : Nat) : Nat :=
  (((List.range (3 * m)).map fun a => badCnt m a * 2^(160*a)).sum * ((2^(160*w) - 1) / (2^160 - 1)) ^ n) / 2^(160*v) % 2^160

def choose2 (n : Nat) : Nat → Nat | 0 => 1 | 1 => n | _ => n * (n-1) / 2

/-- Count both all words and accepted words. The three absorbing digits
must pass FoldOK, and at most two digits can be maximal. -/
def countCheck (l : Nat) : Prop :=
  w l ≤ 66 ∧ L l ≤ 22 ∧ V l ≤ 512 ∧ fM l < w l - 1 ∧
  coef (w l) (L l) (V l) = NX l ∧
  ((List.range 3).map fun j => choose2 (L l - 3) j *
    coef2 (fM l) (w l - 1) (L l - 3 - j) (V l - j*(w l - 1))).sum + NS l =
  ((List.range 3).map fun j => choose2 (L l) j *
    coef (w l - 1) (L l - j) (V l - j*(w l - 1))).sum

instance (l : Nat) : Decidable (countCheck l) := by unfold countCheck; infer_instance
theorem no_carry : 66^22 < (2:Nat)^160 := by decide
theorem count0 : countCheck 0 := by decide +kernel
theorem count1 : countCheck 1 := by decide +kernel
theorem count2 : countCheck 2 := by decide +kernel
theorem count3 : countCheck 3 := by decide +kernel

def ftsBuildFormula (m : Nat) : Nat :=
  (2048 - 2) + (2 * 2048 - 4) * 6 + 2048 + 38 * m * 7 + (m + 1) / 2 + m * 13

theorem fts_build_exact : ftsBuildFormula RING_M = FTS_BUILD := by decide

theorem tree_full :
    (List.range 4).all (fun l =>
      decide (deep l % 2 = 0) &&
      decide (deep l / 2 + (N l - deep l) = 2 ^ (ht l - 1)) &&
      decide (N l % 4 = 0)) = true := by decide +kernel

theorem carries :
    (List.range 4).all (fun l =>
      decide (0 < CT l * NX l) &&
      decide (CT l * NX l ≤ A * 2 ^ 120) &&
      decide (A * 2 ^ 120 < (CT l + 1) * NX l) &&
      decide (KH * CT l * NX l < 2 ^ 144 - 1)) = true := by decide +kernel

theorem carried_remainders :
    A * 2 ^ (120 - 19) ≤ HMSG_T * (THI * 2 ^ TLO) ∧
    (List.range 4).all (fun l => decide (A * 2 ^ 120 ≤ CT l * (CHI l * 2 ^ 104))) = true := by
  decide +kernel

theorem caps :
    (List.range 4).all (fun l =>
      decide (2 * B l * 6931471808 * (2 ^ 144) ^ 2 ≤ (2 * (KH * NS l) * 2 ^ 144 + (KH * NS l) ^ 2) * CR l * 10000000000) &&
      decide (CR l < 2 ^ 24)) = true := by decide +kernel

theorem dead_room_and_room :
    (List.range 3).all (fun l =>
      decide (mT l * (KH * NS (l + 1)) ≤ 24 * 2 ^ 144) &&
      decide (2 ^ 144 ≤ KH * NS (l + 1) * 57000)) = true ∧
    (56999 ^ 100 : Nat) * 600 ≤ 599 * 57000 ^ 100 := by decide +kernel

theorem skips :
    (List.range 4).all (fun l =>
      decide ((NX l - NS l) * 10 ^ 7 ≤ q_skip l * NX l) &&
      decide (NS l ≤ NX l)) = true := by decide +kernel


/-- Single-hash leaves and one full-width root as in FRAMEUP-04.
The b4382b37 rehashes have a separate cost and cannot be included here. -/
def verifyCalls : Nat := 1 + FTS_VERIFY + (ht 0 + ht 1 + ht 2 + ht 3) +
  4 + (V 0 + V 1 + V 2 + V 3) + 1

theorem verify_comps_le_limit :
    verifyCalls = 2254 ∧ verifyCalls * 5024 ≤ 4121 * SZ ∧
    4121 * SZ < (verifyCalls + 1) * 5024 := by decide

theorem base_rehashes_exceed_limit :
    verifyCalls + 4 + 2 = 2260 ∧ 4121 * SZ < (verifyCalls + 4 + 2) * 5024 := by decide

end ShrincsGolfCandidate.Match.Tapered
