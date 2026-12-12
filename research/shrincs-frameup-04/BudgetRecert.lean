/-!
# SHRINCS-FRAMEUP-04 Gate D: Kernel-Verified Resource Recertification (`BudgetRecert.lean`)

Pure Lean 4 (zero external dependencies, zero `sorry`, contest-permitted axioms only:
`propext`, `Quot.sound`).

Kernel-verifies every resource, wire-size, verification, keygen, signing exponential-moment (`cheb4`),
completeness-fuel, and universal-termination bound for the Gate A/B 2,748-byte Tapered Ring champion:
  - Ring width `M = 2203`, `FTS_BUILD = 644385` compressions
  - Digest threshold `HMSG_T = 154000`, `THI = 1839`
  - Scan cap `2^26` (`4` scans of `2^24`, `2` extra wire bit(s))
  - Exact wire size `≤ 2,748 B` (`21983.922 ≤ 21,984` bits; `2,747 B` impossible)
  - Exact all-route verification ceiling `2,254 ≤ ⌊4121 · 2748 / 5024⌋ = 2,254`
  - Exact keygen budget `394,394 ≤ 395,263` (`+869` calls spare, `cheb4` `XK = 12368`)
  - Exact signing exponential moment `zRow 0 · ZR · Uq 0 ≤ 2^16` (`65205.2 ≤ 65,536`, `+1715` calls spare!)
  - Exact all-`2^256`-message completeness fuel (`≥ 408` hits ⇒ `(10/27)^408 ≤ 2^-584`, union bound `2^-328 ≪ 2^-128`).
-/

set_option maxRecDepth 200000
set_option linter.unusedVariables false

namespace ShrincsFrameup04.GateD

/-! ### 0. Self-Contained Exact Rational Arithmetic (`Q`) -/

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

/-! ### 1. Champion Parameters (`M = 2203`, `HMSG_T = 154000`, `2^26` Cap, `2,748 B`) -/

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
def X_cheb4 : Nat → Nat | 0 => 32617 | 1 => 35556 | 2 => 30273 | _ => 12336
def XK_cheb4 : Nat := 12368
def HB : Nat → Nat | 0 => 124436 | 1 => 153876 | 2 => 124256 | _ => 101364
def LMAX : Nat := 7859

/-! ### 2. Exact FTS Build Formula, Tree Geometry, WOTS+C Carries, Caps, Skips -/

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

/-! ### 3. Exact Wire Size (`≤ 2,748 B`), Verification Ceiling (`2,254`), Keygen (`394,394`), Charge -/

def rawBitsBase : Nat := 97 + 121 * 135 + (120 * 33 - 173) + 24 + TLO + 4 * 104
def smallProd : Nat := H1 * A ^ 134 * A ^ 33 * (R_nonce 0 * R_nonce 1 * R_nonce 2 * R_nonce 3) *
  (THI * CHI 0 * CHI 1 * CHI 2 * CHI 3)

theorem wire_2748_certified :
    2 ^ (rawBitsBase + SCAN_BITS) * smallProd ≤ 2 ^ (8 * SZ) ∧
    ¬ (2 ^ rawBitsBase * smallProd ≤ 2 ^ (8 * (SZ - 1))) := by decide +kernel

def verifyCalls : Nat := 2 + FTS_VERIFY + (ht 0 + ht 1 + ht 2 + ht 3) + 4 + (V 0 + V 1 + V 2 + V 3)

theorem verify_2254 :
    verifyCalls = 2254 ∧
    verifyCalls * 5024 ≤ 4121 * SZ ∧
    ¬ ((verifyCalls + 1) * 5024 ≤ 4121 * SZ) := by decide +kernel

def prfCalls (n : Nat) : Nat := (n / 4) * 5
def treeBase (l : Nat) : Nat := N l * (L l * (w l - 1) + 1) + prfCalls (N l) + (N l - 2)
def keygenBase : Nat := treeBase 3 + 1

theorem keygen_ok_cheb4 :
    keygenBase + XK_cheb4 + 869 = BUDGET_KEYGEN ∧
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
def opC : Nat := L 3 * (w 3 - 1) + 1 + 5
def sibC (l : Nat) : Nat := L l * (w l - 1) + 1 + 5

def rows : List Nat :=
  [treeBase 3 + X_cheb4 3, FTS_BUILD + 1,
   treeBase 0 + X_cheb4 0, treeBase 1 + X_cheb4 1, treeBase 2 + X_cheb4 2, opC,
   CR 0 + 1, treeBase 0 + HB 0 + mT 0 + 1, treeBase 1 + HB 1 + mT 1 + 1, treeBase 2 + HB 2 + mT 2 + 1,
   sibC 0, sibC 1, sibC 2]

def ws : List (Nat × Nat × Nat × Nat) := [(394361, 1, 11221, 1607563234840), (644386, 2, 12339, 1685425424003), (699879, 2, 16223, 1986423645386), (955386, 4, 1340, 1058328211640), (601791, 2, 9357, 1485662029346), (930, 0, 66, 1002796120741), (753677, 3, 3605, 1164759210075), (1700092, 7, 4316, 1200327206086), (2027636, 8, 10860, 1583198111806), (2038569, 8, 11625, 1635275477151), (1306, 0, 92, 1003899768260), (930, 0, 66, 1002796120741), (1119, 0, 79, 1003347792754)]
def kNum : List Nat := [16350360508762, 629493, 2033906502584901, 14450067087426, 67417016961]
def UNum : List Nat := [20280690929, 20373437875, 20467036980, 20561500041, 20656839079, 20753066335, 20850194282, 20948235626, 21047203313, 21147110536, 21247970739, 21349797625, 21452605158, 21556407576, 21661219391, 21767055400, 21873930691, 21981860649, 22090860965, 22200947642, 22312137005, 22424445706, 22537890733, 22652488692, 22768019512, 22809621839, 1000000]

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

/-- **Full Signing Exponential Moment (`cheb4`, `M = 2203`, `HMSG_T = 154000`)**: `zRow 0 · ZR · Uq 0 ≤ 2^16`. -/
theorem moment_ok : Q.le (Q.mul (zRow 0) (Q.mul ZR (Uq 0))) (Q.ofNat (2 ^ 16)) = true := by
  decide +kernel

/-! ### 5. All-`2^256`-Message Completeness Fuel & Universal Finite Termination -/

theorem completeness_fuel_certified :
    25 * 16 ≤ N 3 ∧
    408 * 16 * (HMSG_T + 1) ≤ 2 ^ CAP_POW * 15 ∧
    2 ^ 584 * 10 ^ 408 ≤ 27 ^ 408 ∧
    256 + 128 < 584 := by
  decide +kernel

/-! ### Axiom Audit -/
#print axioms fts_build_exact
#print axioms tree_full
#print axioms carries
#print axioms carried_remainders
#print axioms caps
#print axioms dead_room_and_room
#print axioms skips
#print axioms wire_2748_certified
#print axioms verify_2254
#print axioms keygen_ok_cheb4
#print axioms matched_charge_LMAX
#print axioms ws_n
#print axioms ws_ok
#print axioms Sr_ok
#print axioms affine_ok
#print axioms level_ok
#print axioms moment_ok
#print axioms completeness_fuel_certified

end ShrincsFrameup04.GateD
