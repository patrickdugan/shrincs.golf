import ShrincsGolfCandidate.Match.Tapered.SkelParams

/-! FRAMEUP-04 rational witnesses regenerated for the 12-leaf PRF, sparse
top opening, and the matched-tree tables of Unsent60Tab1. -/
set_option maxRecDepth 200000
set_option exponentiation.threshold 100000000
namespace ShrincsGolfCandidate.Match.Tapered

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace Q
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by omega) : Q := ⟨n, d, hd⟩
def red (x : Q) : Q :=
  let g := Nat.gcd x.num.natAbs x.den
  if hg : 0 < g then
    ⟨x.num / (g : Int), x.den / g, Nat.div_pos (Nat.le_of_dvd x.den_pos (Nat.gcd_dvd_right _ _)) hg⟩
  else x
def add (a b : Q) : Q := red ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def sub (a b : Q) : Q := red ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def mul (a b : Q) : Q := red ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def powQ (a : Q) : Nat → Q
  | 0 => ofNat 1
  | n + 1 => mul a (powQ a n)
def le (a b : Q) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
def lt (a b : Q) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))
end Q

def treeBase (l : Nat) : Nat := N l * (L l * (w l - 1) + 1) + prfCalls (N l) + (N l - 2)
def keygenBase : Nat := treeBase 3 + 1

theorem keygen_ok_cheb4 :
    keygenBase + XK_cheb4 + 937 = BUDGET_KEYGEN ∧
    (List.range 4).all (fun l => decide (HB l ≤ BUDGET_KEYGEN)) = true ∧
    (List.range 3).all (fun l => decide (mT l + HB l ≤ 2 ^ 21)) = true := by decide +kernel

def cCharge : Q := Q.mkQ (2 ^ 59 + A : Nat) (A * 2 ^ 179) (by decide)

theorem matched_charge_LMAX :
    let base := Q.mkQ 1 (A * 2 ^ 120) (by decide)
    let tail := Q.mkQ 1 (2 ^ 184) (by decide)
    let fac  := Q.add (Q.ofNat 1) (Q.mkQ (LMAX * LMAX : Nat) (A * 2 ^ 120) (by decide))
    let s    := Q.add base tail
    Q.le (Q.add (Q.add (Q.mul base fac) tail) (Q.mul s s)) cCharge = true := by decide +kernel

/-! ### 4. Complete Signing Exponential Moment (`Next60Num` + `cheb4` + Tapered Ring `M = 2203`) -/

def ZR : Q := Q.mkQ (10 ^ 13 + 29613885) (10 ^ 13) (by decide)
def accLo : Q := Q.mkQ 1 (HMSG_T + 1) (by decide)
def opC : Nat := L 3 * 7
def sibC (l : Nat) : Nat := L l * (w l - 1) + 1 + 13

def rows : List Nat :=
  [treeBase 3 + X_cheb4 3, FTS_BUILD + 1,
   treeBase 0 + X_cheb4 0, treeBase 1 + X_cheb4 1, treeBase 2 + X_cheb4 2, opC,
   CR 0 + 1, treeBase 0 + HB 0 + mT 0 + 1, treeBase 1 + HB 1 + mT 1 + 1, treeBase 2 + HB 2 + mT 2 + 1,
   sibC 0, sibC 1, sibC 2]

def ws : List (Nat × Nat × Nat × Nat) := [(394293, 1, 11216, 1607223220167), (644386, 2, 12339, 1685425424003), (698929, 2, 16156, 1980801049937), (954836, 4, 1302, 1056628166538), (601398, 2, 9329, 1483903189181), (154, 0, 11, 1000465478113), (753677, 3, 3605, 1164759210075), (1700007, 7, 4310, 1200022556001), (2027471, 8, 10848, 1582394563860), (2038484, 8, 11619, 1634860434644), (1314, 0, 92, 1003899768260), (938, 0, 66, 1002796120741), (1127, 0, 79, 1003347792754)]
def kNum : List Nat := [16220832184270, 628595, 2023007819149931, 14446423293835, 67417016961]
def UNum : List Nat := [20120003828, 20212015413, 20304872393, 20398586476, 20493169584, 20588633863, 20684991685, 20782255657, 20880438621, 20979553666, 21079614129, 21180633603, 21282625943, 21385605272, 21489585988, 21594582771, 21700610588, 21807684703, 21915820681, 22025034399, 22135342051, 22246760158, 22359305572, 22472994770, 22587609691, 22628923836, 1000000]

theorem ws_n : ws.map (·.1) = rows ∧ ws.length = 13 := by decide +kernel

theorem ws_ok :
    ws.all (fun x =>
      decide (16 * x.1 * 2 ^ 14 ≤ (2 ^ 14 * x.2.1 + x.2.2.1) * BUDGET_SIGN) &&
      decide (2 ^ x.2.2.1 * (10 ^ 12) ^ (2 ^ 14) ≤ x.2.2.2 ^ (2 ^ 14))) = true := by decide +kernel

def zRow (i : Nat) : Q :=
  let x := ws.getD i (0, 0, 0, 0)
  Q.mul (Q.mkQ x.2.2.2 (10 ^ 12) (by decide)) (Q.ofNat (2 ^ x.2.1))

def Sr (l : Nat) : Q := Q.mkQ (SrN l) (10 ^ 10) (by decide)
def pL (l : Nat) : Q := Q.add (Q.mkQ 1 (2 ^ B l) (Nat.pow_pos (by decide))) (Q.powQ (Q.mkQ (q_skip l) (10 ^ 7) (by decide)) 14)
def zT (l : Nat) : Q := zRow (2 + l)
def zC (l : Nat) : Q := zRow (6 + l)
def sibQ : Nat → Q | 3 => Q.ofNat 1 | l => zRow (10 + l)
def fFail (l : Nat) : Q := Q.mul (sibQ l) (Q.mul (zC l) (pL l))
def kQ (i : Nat) : Q := Q.mkQ (kNum.getD i 0) (10 ^ 10) (by decide)
def Uq (j : Nat) : Q := Q.mkQ (UNum.getD j 0) (10 ^ 6) (by decide)

theorem Sr_ok :
    (List.range 4).all (fun l =>
      let x := Q.mkQ (KH * NS l) (2 ^ 144) (by decide)
      let den := Q.sub (Q.ofNat 1) (Q.mul ZR (Q.sub (Q.ofNat 1) x))
      Q.lt (Q.ofNat 0) den && Q.le (Q.mul ZR x) (Q.mul (Sr l) den) && Q.le x (Q.ofNat 1)) = true := by
  decide +kernel

theorem affine_ok :
    Q.le (Q.mul (Sr 0) (Q.mul (Sr 1) (Q.mul (zT 0) (Q.mul (Sr 2) (Q.mul (zT 1) (Q.mul (Sr 3) (Q.mul (zT 2) (zT 3)))))))) (kQ 0) = true ∧
    Q.le (Q.add (Q.mul (Sr 0) (Q.add (Q.mul (Sr 1) (Q.mul (zT 0) (Q.add (Q.mul (Sr 2) (Q.mul (zT 1) (fFail 3))) (fFail 2)))) (fFail 1))) (fFail 0)) (kQ 1) = true ∧
    Q.le (Q.mul (zC 0) (Q.mul (zC 1) (Q.mul (Sr 2) (Q.mul (zT 1) (Q.mul (Sr 3) (Q.mul (zT 2) (zT 3))))))) (kQ 2) = true ∧
    Q.le (Q.mul (zC 0) (Q.add (Q.mul (zC 1) (Q.add (Q.add (Q.mul (Sr 2) (Q.mul (zT 1) (fFail 3))) (fFail 2)) (sibQ 1))) (sibQ 0))) (kQ 3) = true ∧
    Q.le (zRow 1) (kQ 4) = true := by
  decide +kernel

theorem level_ok :
    UNum.getD 26 0 = 10 ^ 6 ∧
    (List.range 26).all (fun j =>
      let p3 := Q.mkQ j (N 3) (by decide)
      let p1 := Q.mkQ j (N 3 * N 2 * N 1) (by decide)
      let t1 := Q.mul (Q.sub (Q.ofNat 1) accLo) (Uq j)
      let t2 := Q.mul accLo (Q.add (Q.add (Q.mul p3 (Uq j))
                  (Q.mul (kQ 4) (Q.add (kQ 0) (Q.mul (kQ 1) (Uq (j + 1))))))
                  (Q.mul p1 (Q.mul (zRow 1) (Q.add (kQ 2) (Q.mul (kQ 3) (Uq (j + 1)))))))
      Q.le (Q.mul ZR (Q.add t1 t2)) (Uq j)) = true := by
  decide +kernel

/-- Numerical last step of the moment bound, conditional on the per-row estimates. -/
theorem moment_ok : Q.le (Q.mul (zRow 0) (Q.mul ZR (Uq 0))) (Q.ofNat (2 ^ 16)) = true := by
  decide +kernel

/-! ### 5. All-`2^256`-Message Completeness Fuel & Universal Finite Termination -/

theorem completeness_fuel_certified :
    25 * 16 ≤ N 3 ∧
    408 * 16 * (HMSG_T + 1) ≤ 2 ^ CAP_POW * 15 ∧
    2 ^ 584 * 10 ^ 408 ≤ 27 ^ 408 ∧
    256 + 128 < 584 := by
  decide +kernel

end ShrincsGolfCandidate.Match.Tapered
