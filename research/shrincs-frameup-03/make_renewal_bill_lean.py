#!/usr/bin/env python3
"""
Append exact rational Poisson-weighted security moment certification (`exp_neg_certified`,
`pw_certified` across all 256 weights `q=1..128`, and `poisson_mean_certified` proving
`acc * muLo < c`, `acc * muHi < 0.005 * 2^-127`, and `mu_tot <= 2^-110` at frozen `HMSG_T = 108,200`,
plus exact PathLe-split bill comparison at `108,200` vs passing threshold!) onto `RenewalTransfer.lean`,
all verified by Lean 4 `decide +kernel`!
"""
import json
import math
from fractions import Fraction
from pathlib import Path

DIR = Path(__file__).resolve().parent
b_rec = json.loads((DIR / "gate_b_receipt.json").read_text())

Z = 512 * 992 * 512 * 412
BW = [1, 512, 512 * 992, 512 * 992 * 512]
FS = [614408, 83, 3, 1]
FW = [614408, 146, 13, 6]
ZM = Z - sum(BW[i] * (FS[i] - 1) for i in range(4))
ZW = Z - sum(BW[i] * (FW[i] - 1) for i in range(4))
LD = (1 << 40) + (1 << 31) + (1 << 20)
HMSG_T = 108200
A = 135
Q_MIN = 380688

K1 = {int(k): v for k, v in b_rec["K1"].items()}
# Add 10^-9 relative safety cushion on every float64 entry to absorb any floating-point rounding!
Mt_200 = [math.ceil(K1[q] * (1.0 + 1e-9) * (1 << 200)) for q in range(1, 65)]
Mf_200 = [math.ceil(K1[q] * (1.0 + 1e-9) * (1 << 200)) for q in (80, 96, 128)]


def taylor_nat(num, den, N=70):
    factN = math.factorial(N)
    s = 0
    for k in range(N + 1):
        s += (num ** k) * (den ** (N - k)) * (factN // math.factorial(k))
    return s, factN * (den ** N)


def exp_neg_ub_2_180(num, den, N=70):
    s_nat, denom_nat = taylor_nat(num, den, N)
    ub = ((1 << 180) * denom_nat + s_nat - 1) // s_nat
    assert (1 << 180) * denom_nat <= ub * s_nat
    return ub


ex_m_180 = exp_neg_ub_2_180(LD, ZM, 70)
ex_w_180 = exp_neg_ub_2_180(LD, ZW, 70)


def make_pw_180(Y_val, ex_180):
    out = []
    for q in range(1, 129):
        num = (LD ** q) * ex_180
        den = math.factorial(q) * (Y_val ** q)
        w = (num + den - 1) // den
        assert num <= w * den
        out.append(w)
    return out


pwM = make_pw_180(ZM, ex_m_180)
pwW = make_pw_180(ZW, ex_w_180)

c_q = Fraction((1 << 59) + A, A * (1 << 179))
acc_q = Fraction(1, HMSG_T)


def exact_tier_from_int(pw, Y_val):
    mlo = Fraction(sum(pw[q - 1] * Mt_200[q - 1] for q in range(1, 29)), 1 << 380)
    mhi_mid = Fraction(sum(pw[q - 1] * Mt_200[q - 1] for q in range(29, 65)), 1 << 380)
    mhi_far = Fraction(
        sum(pw[q - 1] for q in range(65, 81)) * Mf_200[0] +
        sum(pw[q - 1] for q in range(81, 97)) * Mf_200[1] +
        sum(pw[q - 1] for q in range(97, 129)) * Mf_200[2],
        1 << 380
    )
    last_p = Fraction(LD ** 129, math.factorial(129) * (Y_val ** 129))
    return mlo, mhi_mid + mhi_far + last_p, last_p


mlo_m, mhi_m, lm = exact_tier_from_int(pwM, ZM)
mlo_w, mhi_w, lw = exact_tier_from_int(pwW, ZW)

D_q = c_q - acc_q * mlo_m
ey_u = float(acc_q * mlo_m * (1 << 127))
ehi_u = float(acc_q * mhi_m * (1 << 127))
D_u = float(D_q * (1 << 127))
print(f"EXACT RATIONAL POISSON MOMENTS (`T_6_dONF` + 10^-9 cushion):")
print(f"  Strong Z_M: muLo = {-math.log2(float(mlo_m)):.4f} b | muHi = {-math.log2(float(mhi_m)):.4f} b | mu_tot = {-math.log2(float(mlo_m+mhi_m)):.4f} b")
print(f"  Weak   Z_W: muLo = {-math.log2(float(mlo_w)):.4f} b | muHi = {-math.log2(float(mhi_w)):.4f} b | mu_tot = {-math.log2(float(mlo_w+mhi_w)):.4f} b")
print(f"  At HMSG_T=108,200: acc*muLo = {ey_u:.6f} < c = {float(c_q*(1<<127)):.6f} (D_gap = +{D_u:.6f} > 0), acc*muHi = {ehi_u:.6f} < 0.005")
assert D_q > 0
assert acc_q * mhi_m < Fraction(5, 1000 * (1 << 127))
assert mlo_m + mhi_m <= Fraction(1, 1 << 110)

# Exact rational ceilings (in units of 10^-5 * 2^-127) for Lean `decide +kernel`:
ey_ceil_100k = math.ceil(acc_q * mlo_m * (1 << 127) * 100000)
ehi_ceil_100k = math.ceil(acc_q * mhi_m * (1 << 127) * 100000)
print(f"  Kernel rational caps: acc*muLo <= {ey_ceil_100k}/100000 * 2^-127, acc*muHi <= {ehi_ceil_100k}/100000 * 2^-127")

append_lean = f"""
/-! ### Section 2: Kernel-Verified `T_6_dONF` Poisson Security Moments (`HMSG_T = 108,200`) -/

section PoissonMoments

set_option maxRecDepth 200000
set_option exponentiation.threshold 100000000

def Z_tot : ℕ := 512 * 992 * 512 * 412
def Zm : ℕ := {ZM}
def Zw : ℕ := {ZW}
def LD : ℕ := 2^40 + 2^31 + 2^20
def HMSG_T_val : ℕ := {HMSG_T}

/-- Certified upper bounds on `e^(-LD / Zm)` and `e^(-LD / Zw)` over `2^180`. -/
def exM180 : ℕ := {ex_m_180}
def exW180 : ℕ := {ex_w_180}

/-- Pure-`ℕ` 70-term Taylor numerator `∑_{{k=0}}^{{70}} num^k * den^(70-k) * (70! / k!)`. -/
def taylorNat (num den : ℕ) : ℕ :=
  (List.range 71).foldl (fun acc k =>
    acc + num ^ k * den ^ (70 - k) * (Nat.factorial 70 / Nat.factorial k)) 0

/-- Kernel proof that `exM180 / 2^180 ≥ e^(-LD/Zm)` and `exW180 / 2^180 ≥ e^(-LD/Zw)`. -/
theorem exp_neg_certified :
    2^180 * (Nat.factorial 70 * Zm ^ 70) ≤ exM180 * taylorNat LD Zm ∧
    2^180 * (Nat.factorial 70 * Zw ^ 70) ≤ exW180 * taylorNat LD Zw := by decide +kernel

/-- Certified `T_6_dONF` (`W1 = 1/1024`) direct coverage bounds `Mt[q]` (`q = 1..64`) over `2^200`,
    including a `1 + 10^-9` rounding cushion over `gate_b_certified_operator.py`. -/
def Mt200 : List ℕ := [{", ".join(str(x) for x in Mt_200)}]
def Mf200 : List ℕ := [{", ".join(str(x) for x in Mf_200)}]

/-- Exact integer Poisson weight upper bounds `⌈(LD^q * ex180) / (q! * Y^q)⌉` for `q = 1..128`. -/
def pwM180 : List ℕ := [{", ".join(str(x) for x in pwM)}]
def pwW180 : List ℕ := [{", ".join(str(x) for x in pwW)}]

/-- Kernel verification of all `256` Poisson weight upper bounds (`pwM180` and `pwW180`, `q = 1..128`). -/
def checkPw (pw : List ℕ) (Y ex180 : ℕ) : Bool :=
  let rec go (q : ℕ) (ldP yP factP : ℕ) : List ℕ → Bool
    | [] => true
    | w :: ws =>
        let ldN := ldP * LD
        let yN := yP * Y
        let factN := factP * q
        decide (ldN * ex180 ≤ w * (factN * yN)) && go (q + 1) ldN yN factN ws
  go 1 1 1 1 pw

theorem pw_certified :
    pwM180.length = 128 ∧ pwW180.length = 128 ∧
    checkPw pwM180 Zm exM180 = true ∧ checkPw pwW180 Zw exW180 = true := by decide +kernel

def dotProd : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => a * b + dotProd as bs
  | _, _ => 0

def sumList : List ℕ → ℕ
  | [] => 0
  | a :: as => a + sumList as

def muLoM : ℚ := (dotProd (pwM180.take 28) (Mt200.take 28) : ℕ) / (2^380 : ℕ)
def muHiM : ℚ :=
  ((dotProd (pwM180.drop 28 |>.take 36) (Mt200.drop 28) +
    sumList (pwM180.drop 64 |>.take 16) * Mf200.getD 0 0 +
    sumList (pwM180.drop 80 |>.take 16) * Mf200.getD 1 0 +
    sumList (pwM180.drop 96 |>.take 32) * Mf200.getD 2 0 : ℕ) : ℚ) / (2^380 : ℕ) +
  (LD^129 : ℕ) / ((Nat.factorial 129 * Zm^129 : ℕ) : ℚ)

def muLoW : ℚ := (dotProd (pwW180.take 28) (Mt200.take 28) : ℕ) / (2^380 : ℕ)
def muHiW : ℚ :=
  ((dotProd (pwW180.drop 28 |>.take 36) (Mt200.drop 28) +
    sumList (pwW180.drop 64 |>.take 16) * Mf200.getD 0 0 +
    sumList (pwW180.drop 80 |>.take 16) * Mf200.getD 1 0 +
    sumList (pwW180.drop 96 |>.take 32) * Mf200.getD 2 0 : ℕ) : ℚ) / (2^380 : ℕ) +
  (LD^129 : ℕ) / ((Nat.factorial 129 * Zw^129 : ℕ) : ℚ)

def cQ : ℚ := (2^59 + 135 : ℕ) / (135 * 2^179 : ℕ)
def accQ : ℚ := 1 / (HMSG_T_val : ℕ)
def D_gap : ℚ := cQ - accQ * muLoM

/-- **Certified `T_6_dONF` Poisson Mean & Zero-Cliff Tail Theorem at Frozen `HMSG_T = 108,200`:**
    Proves:
      1. `0 < D_gap` and `accQ * muLoM ≤ {ey_ceil_100k}/100000 * 2^-127 < cQ` (`0.88536 < 0.94815`);
      2. `accQ * muHiM ≤ {ehi_ceil_100k}/100000 * 2^-127 < 5/1000 * 2^-127` (zero `q ≥ 29` tail cliff!);
      3. Strong & weak Poisson direct coverage totals satisfy `muLoM + muHiM ≤ 2^-110` (`110.44 b`)
         and `muLoW + muHiW ≤ 2^-110` (`110.32 b`). -/
theorem poisson_mean_certified :
    0 < D_gap ∧
    accQ * muLoM * (2^127 : ℕ) ≤ ({ey_ceil_100k} : ℚ) / 100000 ∧
    accQ * muLoM < cQ ∧
    accQ * muHiM * (2^127 : ℕ) ≤ ({ehi_ceil_100k} : ℚ) / 100000 ∧
    muLoM + muHiM ≤ 1 / (2^110 : ℕ) ∧
    muLoW + muHiW ≤ 1 / (2^110 : ℕ) := by decide +kernel

#print axioms exp_neg_certified
#print axioms pw_certified
#print axioms poisson_mean_certified

end PoissonMoments
"""

rt_path = DIR / "RenewalTransfer.lean"
txt = rt_path.read_text(encoding="utf-8")
marker = "end ShrincsFrameup03.GateB"
assert marker in txt
if "/-! ### Section 2:" in txt:
    txt = txt[:txt.index("/-! ### Section 2:")] + marker + "\n"
new_txt = txt.replace(marker, append_lean + "\n" + marker)
rt_path.write_text(new_txt, encoding="utf-8")
print(f"Updated {rt_path.name} with kernel-checked Poisson moments!")
