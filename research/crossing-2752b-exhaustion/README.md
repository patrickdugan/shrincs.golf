# Quantitative Exhaustion Audit: What It Takes to Cross 2,752 B Below `Paired2753`

**Baseline Reference:** `Paired2753` (`S = 2,753 B = 22,024 bits`, `VERIFY_COMPS = 2,258`, `BUDGET_KEYGEN = 395,263`, `BUDGET_SIGN = 3,744,996`, `127`-bit security, `Layr-Labs/shrincs.golf@eab8f72c`).
**Target:** `S <= 2,752 B` (`<= 22,016 bits`, `-8.0` net wire bits) and `VERIFY_COMPS <= 2,257` (`-1` verify comp) across all 5 Yukon gates with zero approximations.

## Executive Verdict

**All three target pillars are quantitatively closed against `Paired2753` with zero viable `<= 2,752 B` candidate inside the BGS + 4-layer WOTS-HT + binary Wagner paradigm.**

1. **Exact gap is steeper than linear estimates:** `Paired2753` is packed to `0.0054` bits (`log2(smallRad.prod) = 1203.9946 / 1204`). Harvesting `-8.0` wire bits from Wagner matched trees `(HT0, HT1, HT2, FTS)` requires **`+47,227` signing compressions (`5,903 comps/bit`)** — nearly **2× steeper** than the local linear `~25k` (`3,350 comps/bit`) estimate — plus `+1,200` comps for `VERIFY_COMPS: 2,258 -> 2,257`.
2. **Stacking every remaining micro-optimization yields at most `~-2.2` net wire bits** (`~5.8` bits / `~34k` signing comps short of `2,752 B`):
   - `WinH` 3-convex Shifted-Poisson domination (`-19.7%` on `WinH.b`) -> `HI_A: 135 -> 134`: **`-1.81` bits** (cannot reach `HI_A = 133`, and `WinO` `mu/cE = 0.98484` caps `WIRE_T` reduction at `1.54%` = `-0.35b`).
   - `PK_R: 5 -> 9` (`k = 3 -> 5` root chain calls): **`-0.35` net bits** (peaks at `k = 5..6`).
   - `HT3` WOTS `cut: 0 -> 8` + `HT3` Wagner arbitrage: **`-0.35` net bits**.
   - `VERIFY_COMPS: 2,258 -> 2,257`: **`+0.35` bits penalty**.
   - **Total:** **`~-2.16` net wire bits** (`2,752.73 B`, still rounds to **`2,753 B`**).
3. **Crossing `<= 2,752 B` requires a genuinely different hash-based signature paradigm** (not parameter tuning, multi-round book pairing, sharper concentration, `L=2/4` middle rounds, `M=64*K` / `B=10` / coprime rings, or `HT` rebalancing within `Paired2753`'s architecture).

---

## Pillar 1: FTS Correlation Geometry & `PathIntegral` Concentration

### 1A. `PathIntegral.lean` (`WinH..WinO`) Concentration X-Ray
- **Exact variance decomposition of `WinH.x = 0.07968`** (`exact_winH_xray.py`, `decode_winH_x.py`):
  - `V_pairs` (off-diagonal, `PairedBudgetRows.lean`): **`0.02681` (`33.65%`)** (`gross 0.04768 - merged 0.01318 - last 0.00769`; uncollected `last(6..10)` is only `0.000016 = 0.02%`).
  - `chg_diag` (diagonal from 79-bin `Q7K1..Q28K2`): **`0.05129`** (`V_diag = 0.02389` + `2*tau*H_diag = 0.02739`, where `H_diag(0.8229) = 0.01664`). Sum = `0.07810` (`98.0%` match to Lean `0.07968`).
- **3-Convex Shifted-Poisson Domination** (`test_bentkus_and_pathintegral.py`, `0.000e+00` violation):
  - Cuts `WinH.b` from `0.04755` (Paired2753) to **`0.03816` (`-19.7%`)** at optimal `tau = 0.40`.
  - **Hard information-theoretic floor:** `H_diag(0.363) = 0.0262` (true heavy power-law tail of `X_p` across bins `5..65`).
- **Hard `WinO` first-moment ceiling (`PathIntegral.lean` all-8-window audit):**
  - `WinH`: `mu/cE = 0.61711`, `b/cE = 0.05106`, `max_acc = 1.6205×`
  - `WinO`: **`mu/cE = 0.98484`**, `Delta/cE = 0.01516`, `b/cE = 0.18788`, **`max_acc_for_mu<cE = 1.0154×`**
  - Even with an infinitely tight concentration inequality (`b = 0`), `WIRE_T` can drop by at most `1.54%` (`98,000 -> 96,500`, `-1,800` comps = `-0.35` bits). Spending the `-19.7%` `WinH.b` reduction on `HI_A` lowers `HI_A: 135 -> 134` (`-1.81` wire bits); `HI_A = 133` fails `WinH.within` (`0.0367 + 0.005 > 5/133 = 0.0376`).
- **Resolved `8.5%` `firstMean` gap:** `CodeWHighBroad.lean:3431` averages `3/8 wordsSyn [5,6,7,5]` + `5/8 words 1` + `wordsWide [7,7,6,3]` on `U=32,64` with `Y = Zw`; zero hidden Lean slack.

### 1B. Multi-Round Coupling, Wide-Swing Pairings, Caps/E/Tapered, `L = 2 / 4` Middle Rounds
| Family Evaluated | Best Config | `M1 / REF` | `dFS` | `dVer` | Net Wire Bits (`ver=2257`) | Script |
|---|---|---:|---:|---:|---:|---|
| Baseline `Paired2753` | `46e L3 B9 c(886) E(8,9)` | `1.000` | `+0` | `0` | `+0.35b` | `audit_caps_and_wagner_2752.py` |
| 3-round coupled blocks | `4x(8,8,9)` / `4x(7,9,9)` / `4x(8,9,9)` | `1.126` / `1.77` / `1.05` | `+0` | `-2..-2/+2` | Worse | `exp_3_multiround_coupled.py` |
| Wide-swing 2-round pairs | `(7,10)` / `(6,11)` / `(5,12)` | `2.39×` / `3.43×` / `4.60×` | `+0` | `0` | Worse | `task-35686` |
| 59 46e caps/E/r0/r14/tapered | `M512 r14(9,11,14)E17` | `1.098` | `-8,192` | `-1` | `+1.70b` | `audit_caps_and_wagner_2752.py` |
| Shallow/deep `lw = (a,b)` | `(5,6)` vs `(4,5),(3,4),(5,7),(2,3)` | `1.000` vs `1.017..1.962` | — | `0` | Optimal | `audit_caps_and_wagner_2752.py` |
| Pure/Hybrid `L = 4` (`B=9,10`) | `46e Hyb4x4+3x10 B9 c(6664)` | `1.134` | `+78,510` | `-21` | `+23.45b` | `audit_L4_exact_dp.py` |
| Pure `L = 4` (`12` rounds) | `46e L4x11+2 B9 c(6675) E(9,10)` | `0.949` | `+246,807` | `-64` | `+56.95b` | `audit_L4_exact_dp.py` |
| `L = 2` (`B=9,10,11`, `M=2049`) | `46e L2x18 M=2049 c(5,4) E(4,5)` | `637×` (`exp_2`: `41.9×..28,430×`) | `+680,929` | `-123` | Infeasible | `exp_2`, `audit_L4_and_ring_exact_smc.py` |

---

## Pillar 2: Signing-Cost Amortization & Exact Shadow Prices

### Exact `Paired2753` Signing Comp & Wire Packing Anatomy
- **Signing MGF (`BUDGET_SIGN = 3,744,996`, `RULES.md` requires exact `E[2^{16*N_P/BUDGET_P}] <= 2^{16}`):**
  - `HT0..HT3` WOTS leaves: `564k + 915k + 569k + 381k = 2,428k` (`64.8%`)
  - FTS `clC` + merges: `795k` (`21.2%`; merges only `36k = 1.0%`)
  - `Sr[0..3]` counter search: `224k` (`6.0%`)
  - Wagner `X[0..6]`: `182k` (`4.9%`)
  - `H_MSG` rejection (`1/newAcc = 98,957`): `117k` (`3.1%`)
- **Wire packing (`22,024` bits):** `log2(smallRad.prod) = 1203.9946 / 1204` (`0.0054` bits slack); `HT0..HT2 CHI` slack `0.0004–0.0011` bits; `AUTH_TOP_HI` slack `0.083` bits.
- **Exact Marginal Shadow Prices (`audit_global_frontier.py`, `audit_caps_and_wagner_2752.py`, `task-35710`):**
  - **Wagner `mBits` (`HT0, HT1, HT2, FTS`):** `3,600–6,373 comps/bit` locally; **`+47,227` comps for `-8` wire bits (`5,903 comps/bit`)**.
  - **WOTS `V_l` (`+1` verify comp):** saves `-1,087 .. -1,230` comps (`+0.028b`), diminishing to `~800 comps/ver` at `+30` verify comps/layer.
  - **WOTS `L_l` (`+1` chain):** `+127.8` wire bits saves at most `-123,667` comps on `HT1` (`968 comps/bit`).
  - **`WIRE_T` (`H_MSG`):** `74,488 comps/bit` downward (`98k -> 65k`: `-44,122` comps for `+0.59b`), `109,189 comps/bit` upward (`98k -> 115k`).
  - **`PK_R` (`k`-call root chain, `PK_R = floor(k*256/135)`):** `k = 3 -> 4`: `-0.485b` for `+1` ver (`-0.24b` net); `k = 5`: `-0.35b` net; `k = 6`: `-0.40b` net.
- **Structural / Information-Theoretic Obstructions:**
  - `CHAIN_RADIX = 135 * 2^{121}` (`133` chains = `77.3%` of signature): `baseGuess + outBound = 2/R - 1/R^2 <= cE` is an exact ROM lower bound for any 1-call chain step `H: R -> R`.
  - `Sr[0..3]` cannot use `5 -> 8` `SmGrid` (`1.6 * cE > cE` on `MERKLE_RADIX`).
  - WOTS / FTS `clC` chains have distinct per-step inputs and arbitrary verifier entry offsets `d_c`, precluding `SmGrid` sharing or coupled 2-chain compression; equal chain widths uniquely maximize `NX` (Schur-concavity); binary Merkle trees (`k=2`) uniquely minimize `(k-1)/log2(k)`; 3-layer HT violates `BUDGET_SIGN` by `>4.5×` due to `BUDGET_KEYGEN` capping `N_top <= 412`.

---

## Pillar 3: Non-Power-of-Two `M = 64 * K` (`M > 512`), `B = 10` (`M = 1,024`), & Coprime Rings

- **Algebraic Theorem Proved for `M = 64 * K` (`K >= 8`):**
  - `8 | M` preserves exact 8-to-1 uniform `SmGrid` covering.
  - `64 | M` gives **zero Event B for both step 1 and step 2**; `on`, `c2`, `c1` never re-enter `c1` on leaf mismatch; exact step-3 entry rate from `c0` is `56 / (M - 64)` (`M = 768 = 3 * 256` has an exact 3-sub-bucket `c0` Markov chain). Verified by literal `Z/MZ` SMC (`verify_mult64_exact.py`).
- **Closed by Exact Discrete Cost & Poisson Load Audit (Zero Linear Approximation):**
  - **`45e-B [4,3,3x12,2]` (`-128.08b`) at `M = 640 / 704 / 768`:** Needs `+295k..+341k` extra `FS` comps.
    - Paying via discrete `HT0..HT3` WOTS rebalancing (`audit_mult64_and_B10_exact.py`): costs **`+382.5b`** (`+3` WOTS chains -> **NET `+254b` worse**).
    - Paying via **`N_1 -> M` swap** (`N_1: 992 -> 832 / 704 / 640`, saving `-148k..-325k` comps at `0` wire bits via `deep_1 = 2*N_1 - 1024`, `audit_global_frontier.py`): shrinks `Z`, raising `mu/REF` to **`4.09×` (`M=640`), `5.95×` (`M=704`), `5.49×` (`M=768`)**.
  - **`44e-B [4,4,3x11,3]` (`-256.15b`, `dv = -8`) at `M = 1,024` (pure `B = 10`, zero Event B):** Needs `+628k` extra `FS` comps -> **`+903.5b` (`NET +647b` worse)** via HT, or **`177.9×` `mu/REF`** via `N_1 = 512`.
  - **`46e` at `M = 576 / 640 / 704` with lowered `caps` (`audit_caps_and_wagner_2752.py`):** Best is `M576 c(885) E(8,9)` (`+4.80b` worse), `M640 c(775) E(8,9)` (`+8.72b` worse).
  - **`U = [4, 8, 16]` / `[8, 16, 32]` (`audit_u4_u8_ruthless.py`):** Killed by `halfBad` exponent collapse (`U/2 = 4` vs `8`) and `1/U` variance blowup.

---

## Verification Artifacts (`research/crossing-2752b-exhaustion/scripts/`)

- `exact_winH_xray.py`, `decode_winH_x.py`, `test_bentkus_and_pathintegral.py`, `audit_pathintegral_exact.py`
- `exp_2_multiround_and_L2.py`, `exp_3_multiround_coupled.py`, `exp_4_nonpow2_mult64_45edges.py`, `verify_mult64_exact.py`
- `audit_mult64_and_B10_exact.py`, `audit_global_frontier.py`, `audit_caps_and_wagner_2752.py`, `audit_L4_and_ring_exact_smc.py`, `audit_L4_exact_dp.py`
- All Git repositories (`work-below@12c57bbd`, `work-track2@1a9c2f8b`, `work-lowerbound@632fa12c`, `submission/`) remain 100% untouched.
