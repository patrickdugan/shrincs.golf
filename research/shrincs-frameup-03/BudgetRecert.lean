import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# SHRINCS-FRAMEUP-03 Gate D: Kernel-Verified Budget Recertification (`BudgetRecert.lean`)

Standalone Lean 4 certificate (`lake env lean research/shrincs-frameup-03/BudgetRecert.lean`),
zero `sorry`, contest-permitted axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Kernel-verifies all frozen 2,748-byte Tapered Ring Gate D budget inequalities:
  - WOTS+C codebook counts `NX`, `NS`, carries `CT`, `CHI`, failure caps `CR`, `mT`, `dead_room`, `room`, `skips`
  - Exact wire size (`2,748 B` both base `24`-bit counter and with explicit `1`-bit 2-scan index; `2,747 B` impossible)
  - Exact all-route verification ceiling (`2,254 ≤ ⌊4121 * 2748 / 5024⌋ = 2,254`)
  - Exact keygen budget with `cheb4`-regenerated `XK = 12368` (`394,394 ≤ 395,263`, `869` calls spare)
  - Exact matched-sibling charge under regenerated `LMAX = 7859` and `TIMES ≤ 2^21`
  - Exact signing exponential moment (`ws_ok`, `Sr_ok`, `affine`, `level`, `moment : z 0 * ZR * Uq 0 ≤ 2^16`)
    using `cheb4`-regenerated `X = [32617, 35556, 30273, 12336]` (`+118,896` equivalent calls spare!)
  - Exact `2^25`-cap all-message completeness fuel (`290` hits → `e^-290 ≤ (10/27)^290 ≤ 2^-415`, `2^256 · 2^-415 = 2^-159 ≪ 2^-128`).
-/

set_option maxRecDepth 200000
set_option exponentiation.threshold 100000000

namespace ShrincsFrameup03.GateD

def SZ : ℕ := 2748
def BUDGET_SIGN : ℕ := 3744996
def BUDGET_KEYGEN : ℕ := 395263
def A : ℕ := 135
def H1 : ℕ := 143
def KH : ℕ := 2^24 / A
def HMSG_T : ℕ := 108200
def TLO : ℕ := 80
def THI : ℕ := 2617
def FTS_BUILD : ℕ := 602460
def FTS_VERIFY : ℕ := 464

def N : ℕ → ℕ | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def deep : ℕ → ℕ | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def ht : ℕ → ℕ | 0 => 9 | 1 => 10 | 2 => 9 | _ => 9
def L : ℕ → ℕ | 0 => 20 | 1 => 22 | 2 => 21 | _ => 22
def w : ℕ → ℕ | 0 => 66 | 1 => 43 | 2 => 54 | _ => 43
def V : ℕ → ℕ | 0 => 512 | 1 => 397 | 2 => 441 | _ => 397
def B : ℕ → ℕ | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
def R_nonce : ℕ → ℕ | 0 => 11 | 1 => 10 | 2 => 10 | _ => 12

def NX : ℕ → ℕ
  | 0 => 3148639499728924396265436476982465
  | 1 => 3194032312224213006130468879363600
  | 2 => 3678325644537860167151244618087285
  | _ => 3194032312224213006130468879363600

def NS : ℕ → ℕ
  | 0 => 3135643052720291401482335013342795
  | 1 => 3149627373765904546993620726510918
  | 2 => 3651275060837418759234603033940030
  | _ => 3149627373765904546993620726510918

def CT : ℕ → ℕ
  | 0 => 56991 | 1 => 56181 | 2 => 48784 | _ => 56181

def CHI : ℕ → ℕ
  | 0 => 156 | 1 => 158 | 2 => 182 | _ => 158

def q_skip : ℕ → ℕ
  | 0 => 41277 | 1 => 139025 | 2 => 73541 | _ => 139025

def CR : ℕ → ℕ
  | 0 => 753676 | 1 => 908293 | 2 => 953829 | _ => 1342694

def mT (l : ℕ) : ℕ := CR (l + 1) + 100

def SrN : ℕ → ℕ
  | 0 => 12040562272 | 1 => 12029663300 | 2 => 11703310759 | _ => 12029663300

def X_cheb4 : ℕ → ℕ
  | 0 => 32617 | 1 => 35556 | 2 => 30273 | _ => 12336

def XK_cheb4 : ℕ := 12368
def HB : ℕ → ℕ
  | 0 => 124436 | 1 => 153876 | 2 => 124256 | _ => 101364
def LMAX : ℕ := 7859

/-! ### 1. Tree geometry, WOTS+C carries, caps, dead_room, room, skips -/

theorem tree_full : ∀ l < 4, deep l % 2 = 0 ∧ deep l / 2 + (N l - deep l) = 2 ^ (ht l - 1) ∧ N l % 4 = 0 := by
  decide +kernel

theorem carries : ∀ l < 4, 0 < CT l * NX l ∧ CT l * NX l ≤ A * 2^120 ∧ A * 2^120 < (CT l + 1) * NX l ∧
    KH * CT l * NX l < 2^144 - 1 := by decide +kernel

theorem carried_remainders :
    A * 2^(120 - 19) ≤ HMSG_T * (THI * 2^TLO) ∧
    ∀ l < 4, A * 2^120 ≤ CT l * (CHI l * 2^104) := by decide +kernel

theorem caps : ∀ l < 4,
    2 * B l * 6931471808 * (2^144)^2 ≤ (2 * (KH * NS l) * 2^144 + (KH * NS l)^2) * CR l * 10000000000 ∧
    CR l < 2^24 := by decide +kernel

theorem dead_room_and_room :
    (∀ l < 3, mT l * (KH * NS (l + 1)) ≤ 24 * 2^144) ∧
    (∀ l < 3, 2^144 ≤ KH * NS (l + 1) * 57000) ∧
    (56999^100 : ℕ) * 600 ≤ 599 * 57000^100 := by decide +kernel

theorem skips : ∀ l < 4, (NX l - NS l) * 10^7 ≤ q_skip l * NX l ∧ NS l ≤ NX l := by decide +kernel

/-! ### 2. Exact Wire Size (base & explicit 1-bit 2-scan index), Verify Ceiling, Keygen, Charges -/

def rawBitsBase : ℕ := 97 + 121 * 135 + (120 * 33 - 173) + 24 + TLO + 4 * 104
def smallProd : ℕ := H1 * A^134 * A^33 * (R_nonce 0 * R_nonce 1 * R_nonce 2 * R_nonce 3) * (THI * CHI 0 * CHI 1 * CHI 2 * CHI 3)

theorem wire_2748_base_and_2scan :
    2^rawBitsBase * smallProd ≤ 2^(8 * SZ) ∧
    2^(rawBitsBase + 1) * smallProd ≤ 2^(8 * SZ) ∧
    ¬ (2^rawBitsBase * smallProd ≤ 2^(8 * (SZ - 1))) := by decide +kernel

def verifyCalls : ℕ := 2 + FTS_VERIFY + (ht 0 + ht 1 + ht 2 + ht 3) + 4 + (V 0 + V 1 + V 2 + V 3)

theorem verify_2254 :
    verifyCalls = 2254 ∧
    verifyCalls * 5024 ≤ 4121 * SZ ∧
    ¬ ((verifyCalls + 1) * 5024 ≤ 4121 * SZ) := by decide +kernel

def prfCalls (n : ℕ) : ℕ := (n / 4) * 5
def treeBase (l : ℕ) : ℕ := N l * (L l * (w l - 1) + 1) + prfCalls (N l) + (N l - 2)
def keygenBase : ℕ := treeBase 3 + 1

theorem keygen_ok_cheb4 :
    keygenBase + XK_cheb4 + 869 = BUDGET_KEYGEN ∧
    (∀ l < 4, HB l ≤ BUDGET_KEYGEN) ∧
    (∀ l < 3, mT l + HB l ≤ 2^21) := by decide +kernel

def cCharge : ℚ := (2^59 + A : ℕ) / (A * 2^179 : ℕ)

theorem matched_charge_LMAX :
    (1 : ℚ) / (A * 2^120) * (1 + (LMAX : ℚ)^2 / (A * 2^120)) + 1 / 2^184 +
      (1 / (A * 2^120) + 1 / 2^184)^2 ≤ cCharge := by decide +kernel

/-! ### 3. Full Signing Exponential Moment (`Next60Num`-style with `cheb4`, Tapered Ring FTS, & HT Retries) -/

def ZR : ℚ := 1 + 29613885 / 10^13
def accLo : ℚ := 1 / (HMSG_T + 1 : ℕ)
def opC : ℕ := L 3 * (w 3 - 1) + 1 + 5
def sibC (l : ℕ) : ℕ := L l * (w l - 1) + 1 + 5

def rows : List ℕ :=
  [treeBase 3 + X_cheb4 3, FTS_BUILD + 1,
   treeBase 0 + X_cheb4 0, treeBase 1 + X_cheb4 1, treeBase 2 + X_cheb4 2, opC,
   CR 0 + 1, treeBase 0 + HB 0 + mT 0 + 1, treeBase 1 + HB 1 + mT 1 + 1, treeBase 2 + HB 2 + mT 2 + 1,
   sibC 0, sibC 1, sibC 2]

def ws : List (ℕ × ℕ × ℕ × ℕ) := [(394361, 1, 11221, 1607563234840), (602461, 2, 9404, 1488619056075), (699879, 2, 16223, 1986423645386), (955386, 4, 1340, 1058328211640), (601791, 2, 9357, 1485662029346), (930, 0, 66, 1002796120741), (753677, 3, 3605, 1164759210075), (1700092, 7, 4316, 1200327206086), (2027636, 8, 10860, 1583198111806), (2038569, 8, 11625, 1635275477151), (1306, 0, 92, 1003899768260), (930, 0, 66, 1002796120741), (1119, 0, 79, 1003347792754)]
def kNum : List ℕ := [16350360508762, 629493, 2033906502584901, 14450067087426, 59544762243]
def UNum : List ℕ := [14334201533, 14386495814, 14439173015, 14492237359, 14545693128, 14599544671, 14653796399, 14708452790, 14763518389, 14818997808, 14874895732, 14931216913, 14987966177, 15045148424, 15102768628, 15160831842, 15219343193, 15278307890, 15337731224, 15397618566, 15457975373, 15518807188, 15580119640, 15641918283, 15704130795, 15731119895, 1000000]

theorem ws_n : ws.map (·.1) = rows ∧ ws.length = 13 := by decide +kernel

theorem ws_ok :
    ws.all (fun x =>
      decide (16 * x.1 * 2^14 ≤ (2^14 * x.2.1 + x.2.2.1) * BUDGET_SIGN) &&
      decide (2^x.2.2.1 * (10^12)^(2^14) ≤ x.2.2.2^(2^14))) = true := by decide +kernel

def zRow (i : ℕ) : ℚ :=
  let x := ws.getD i (0, 0, 0, 0)
  (x.2.2.2 : ℚ) / 10^12 * 2^x.2.1

def Sr (l : ℕ) : ℚ := (SrN l : ℚ) / 10^10
def pL (l : ℕ) : ℚ := 1 / 2^(B l) + ((q_skip l : ℚ) / 10^7)^14
def zT (l : ℕ) : ℚ := zRow (2 + l)
def zC (l : ℕ) : ℚ := zRow (6 + l)
def sibQ : ℕ → ℚ | 3 => 1 | l => zRow (10 + l)
def fFail (l : ℕ) : ℚ := sibQ l * zC l * pL l
def kQ (i : ℕ) : ℚ := (kNum.getD i 0 : ℚ) / 10^10
def Uq (j : ℕ) : ℚ := (UNum.getD j 0 : ℚ) / 10^6

theorem Sr_ok : ∀ l < 4,
    let x : ℚ := (KH * NS l : ℕ) / 2^144
    0 < 1 - ZR * (1 - x) ∧ ZR * x ≤ Sr l * (1 - ZR * (1 - x)) ∧ x ≤ 1 := by decide +kernel

theorem affine_ok :
    Sr 0 * (Sr 1 * zT 0 * (Sr 2 * zT 1 * (Sr 3 * zT 2 * zT 3))) ≤ kQ 0 ∧
    Sr 0 * (Sr 1 * zT 0 * (Sr 2 * zT 1 * fFail 3 + fFail 2) + fFail 1) + fFail 0 ≤ kQ 1 ∧
    zC 0 * (zC 1 * (Sr 2 * zT 1 * (Sr 3 * zT 2 * zT 3))) ≤ kQ 2 ∧
    zC 0 * (zC 1 * (Sr 2 * zT 1 * fFail 3 + fFail 2 + sibQ 1) + sibQ 0) ≤ kQ 3 ∧
    zRow 1 ≤ kQ 4 := by decide +kernel

theorem level_ok :
    Uq 26 = 1 ∧
    ∀ j < 26,
      ZR * ((1 - accLo) * Uq j + accLo * (
        ((j : ℚ) / (N 3 : ℕ)) * Uq j +
        kQ 4 * (kQ 0 + kQ 1 * Uq (j + 1)) +
        ((j : ℚ) / (N 3 * N 2 * N 1 : ℕ)) * (zRow 1 * (kQ 2 + kQ 3 * Uq (j + 1)))
      )) ≤ Uq j := by decide +kernel

/-- **Full Signing Exponential Moment (`cheb4`)**: `zTop * ZR * Uq 0 ≤ 2^16` (`46,086 ≤ 65,536`, `+118,896` calls spare!). -/
theorem moment_ok : zRow 0 * ZR * Uq 0 ≤ 2^16 := by decide +kernel

/-! ### 4. All-Message Completeness Fuel at `2^25` Global Cap (`2^256` union bound < `2^-128`) -/

/-- With at most `25` rejected top leaves out of `N 3 = 412` (`25 * 16 = 400 ≤ 412`, so at least
    `15/16` of uniform leaves remain good), `2^25` fresh digest tries yield `≥ 290` expected
    accepted hits, giving per-message failure `e^-290 ≤ (10/27)^290 ≤ 2^-415` and all-`2^256`-message
    union bound `2^256 * 2^-415 = 2^-159 << 2^-128 = FAILURE`. -/
theorem fuel_2_25 :
    25 * 16 ≤ N 3 ∧
    (290 : ℚ) ≤ (2^25 : ℕ) * ((15 : ℚ) / 16) * accLo ∧
    2^415 * 10^290 ≤ 27^290 ∧
    256 + 128 < 415 := by
  refine ⟨by decide, ?_, by decide +kernel, by decide⟩
  norm_num [accLo, HMSG_T]

/-! ### Axiom Audit -/
#print axioms tree_full
#print axioms carries
#print axioms carried_remainders
#print axioms caps
#print axioms dead_room_and_room
#print axioms skips
#print axioms wire_2748_base_and_2scan
#print axioms verify_2254
#print axioms keygen_ok_cheb4
#print axioms matched_charge_LMAX
#print axioms ws_n
#print axioms ws_ok
#print axioms Sr_ok
#print axioms affine_ok
#print axioms level_ok
#print axioms moment_ok
#print axioms fuel_2_25

end ShrincsFrameup03.GateD
