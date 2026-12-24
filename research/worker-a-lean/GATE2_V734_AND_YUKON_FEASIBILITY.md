# FRAMEUP-05 (`2,748 B`, `M = 2203`): Gate 2 Exact-Rational Pass & Yukon Lean-Kernel Feasibility Audit

## 1. Executive Verdict

1. **Mathematical Gate 2 (`MeanTable`, `PathRest 1 waterCut`, `PairRest 1 waterCut`) PASSES numerically under 100% ZERO-FE exact-dyadic `v7.34/v7.35`:**
   - Parameters: `K = 27`, `miss_inflation = 10003/10000`, `waterCut = 370150608313519499900607` (`bin 764`).
   - Exact reduction total: **`main_p_u = 0.999709 / 2^127 ≤ 0.99987 / 2^127`** (`reduction_total = 0.999824 ≤ 1.0`, `gate2_pass: true`).
   - `MeanTable` (`44` DP loads + `row_one` + `terminal_cap 72..80`): `r_pM = 0.9105x`, `r_pW = 0.9053x`, `r_sqM = 0.8119x`, `r_sqW = 0.9112x` (~9% headroom).
   - `Water` (`q = 2..27`): `P_tot = 1.433211` (`P_lo = 1.13884`, `P_hi = 0.29437`), `Q_tot = 1.138803` (`Q_diag = 0.46192`, `Q_late = 0.53161`, `Q_early = 0.14527`), `early_u = 0.002916`.
   - Exact rational artifacts:
     - `audit/gate2_v734_complete.json`
     - `audit/gate2_mean_v734.json`
     - `audit/gate2_water_pdl_v734.json`
     - `audit/gate2_water_early_v734.json`
     - `audit/gate2_water_configs.json`

2. **Step 4a Lean 4.33.1 Core Modules Compiled & Axiom-Audited (`ONLY [propext, Classical.choice, Quot.sound]`, ZERO `sorryAx`, ZERO `native_decide`):**
   - Updated and kernel-verified `CodeWQ10.lean` (`K=27`, `10003/10000`, `waterCut`, `caps80`), `CodeWCovGame.lean`, `CodeWCovFrontier.lean` (10/10 axiom checks clean, `3.95 GiB` peak RSS, `0` swap), and `CodeWMeanFactor.lean` (`3.70 GiB` peak RSS).
   - Compiled and verified Track 2 ZERO-FE soundness & SWAR primitives: `Track2PackedNat.lean`, `Track2WExV734.lean`, `Track2EventBV734.lean`, `Track2LMinV735.lean`, `Track2EventBGoldRouteBridge.lean`, `Track2BlockBridge.lean`, `Track2SlotSweep.lean`.

3. **Hard Blocker — Yukon Verifier Wall-Clock & Size Ceiling (`10h × 2 CPUs = 20 CPU-h`, `32 MiB` / `1,000` files):**
   - Re-certifying the `v7.34/v7.35` proof inside Lean 4.33.1 `decide +kernel` + `comparator` replay exceeds Yukon's `20 CPU-hour` hard ceiling by **`300×–2,500×`**.
   - Sensitivity analysis + direct compression experiments prove there is **no viable compression escape hatch** for this `M = 2203`, `2,748 B` construction under its **`+0.8%` max Water slack**.

---

## 2. Measured Compute vs. Yukon Hard Verifier Budget

### Yukon Hard Limits (`verifier/verify.py`, `verifier/check_submission.py`)
- **Wall clock:** `WALL_SECONDS = 36,000 s` (`10 h`) with `CPUAffinity = 2 CPUs` → **`20.0 CPU-hours` TOTAL** (shared across `lake build` + `lean4export` + `comparator` replay, and including `Comparison` + `MachineSignerLevels` + `MachineUnpack` + `CodeWReplay`). This leaves at most **`~8 CPU-hours`** for all Gate 2 `decide +kernel` checks.
- **Submission size:** `MAX_TOTAL_BYTES = 32 MiB`, `MAX_FILE_BYTES = 8 MiB`, `MAX_FILES = 1,000` (`~15.4 MiB` remaining after pruning dead `S2769` files).
- **Memory:** `24 GiB`, `MemorySwapMax = 0`.

### Actual Native C++ (`g++ -O3 -march=native`, 10 cores) Compute of Passing `v7.34/v7.35`
| Component | Native C++ Wall (10 cores) | **Native C++ CPU-Hours** | Raw Table Size |
|---|---:|---:|---:|
| EVB DAG (`q = 2..46` BASE+REQ0 + `q = 48..71`) | ~14,000 s | **~39.0 CPU-h** | 1.14 GiB |
| `MeanTable` (`44` loads, `compact3/q18_opt/hi64/q80`) | ~14,000 s | **~39.0 CPU-h** | — |
| `Water PATH` (`q = 2..27`, `8x5/b49`, `q=18 b98`) | ~5,500 s | **~15.3 CPU-h** | 351 MiB kernels |
| `Water DIAG + LATE` (`q = 2..27`, `8x5/b49`, `q=18 b98`) | ~11,500 s | **~31.9 CPU-h** | 1.08 GiB kernels |
| `Water EARLY` (`q = 2..27`, `6x4/b36`, 46 splits) | ~27,000 s | **~75.0 CPU-h** | — |
| **TOTAL (Native `-O3 -march=native` C++)** | **~72,000 s (~20 h)** | **~200.2 CPU-h** | **> 2.5 GiB** |

Even in native `-O3 -march=native` C++, the passing Gate 2 computation alone consumes **`10×`** Yukon's total `20 CPU-hour` budget.

### Measured Lean 4.33.1 `decide +kernel` Throughput (GMP + CPS `fn`)
| Kernel Primitive (Lean 4.33.1, single CPU) | Measured Throughput |
|---|---:|
| `192`-bin SWAR cyclic conv (`precomputed d = 2^(W*P)`) | `11,000–18,000` convs/s |
| `49`-lane SWAR MAC (`W = 48`, `2352`-bit `Nat`, `80k` iters = `6.999 s`) | `11,430` vector steps/s (`~88 µs/step`) |
| `16`-lane SWAR EVB PB step (`768`-bit `TailUN`, `100k` iters = `9.73 s`) | `10,300` vector steps/s |
| Scalar `Track2EventBGoldExec.evbOutTailN` (`List DyN`, 1 query `q=10`) | `10.5 s` / query |

Exact `Water PDL` (`q = 2..27`) operation counts: **`1,264,730`** `(b, a, n, j, nd)` NJD triples, **`34,172,649`** `build_mpset` calls (1 pass; `102.5M` across P/D/L), **`~378.8M`** `Val<P>` convolutions — before `EARLY` (`~2×` PDL) and `MeanTable` + `EVB`. Even under an idealized `30×` pure-SWAR C++-to-Lean ratio (actual DP/mpset/EVB ratio is `100×–500×`), Lean kernel replay requires **`6,000–50,000+ CPU-hours`** (**`300×–2,500×` over Yukon's `20 CPU-hour` limit**).

---

## 3. Exact Sensitivity & Exhaustive Compression Failure Points

Fixed ideal-signer baseline consumes `t_cR = 0.948148 / 2^127` (`94.81%` of the entire security budget) before Gate 2 starts; Gate 2's remaining budget (`0.051852`) is `99.66%` saturated by `v7.34/v7.35` (`t_P = 0.025968`, `t_vLo = 0.022681`, `e_u = 0.002916`, leaving `0.000176`):
- **Maximum allowable `Water PATH` (`P_lo`) slack:** **`+0.816%`** (`+0.0093`)
- **Maximum allowable `Water Pair` (`Q_tot`) slack:** **`+0.778%`** (`+0.0089`)

| Compression / Approximation Tested | Result vs. Passing `v7.34/v7.35` | Native C++ Cost | Verdict |
|---|---|---|---|
| `P = 1` MGF (`12`-tilt) on `Water` (`q = 6, 10, 14`) | `PATH`: **`2.68–2.78×`** (`+170%`), `DIAG`: **`2.45–3.17×`** (`+217%`) | `254 CPU-s` at `q=14` just for `mpset` | **DEAD** (`200×` over slack) |
| Compressed `Water PATH96` (`6x4, b25, pat-j=0, bin-b3`, `q=14`) | `0.056445 → 0.095199` (**`+68.7%`**) | `155 CPU-s` at `q=14` alone | **DEAD** (`84×` over slack) |
| Compressed `Water EARLY` (`6x4_hi, b25_hi`, `q=22..25`) | `0.0347 → 0.0749` (**`+0.0402`**) | `14.1 CPU-h` (4 loads) | **DEAD** (`4.5×` total `Q_tot` slack) |
| `Water PDL` `b98 → b49` at `q = 18` only | `+0.00385` PATH, `+0.00309` D+L | `4.1 CPU-h` at `q=18` | Eats `~40%` of total slack on 1 load |
| Compressed `MeanTable` (`compact, 5x3, ks=6`, `q=10`) | `0.4358 → 1.3287` (**FAIL `+33%`**) | `358 CPU-s` at `q=10` alone | **DEAD** |
| Direct-only (`0`-virtual) lower bound (`q = 2..27`) | `PATH = 0.6130`, `DIAG = 0.3057`, `LATE = 0.3348` (`v7.34/dir = 1.51–1.86×`) | — | Confirms prime-ring virtual coupling is an intrinsic `O(1)` factor |
| Precomputed `V_b` / `EVB` literals in `.lean` | Still must evaluate `T_b(V_{b+1})` (`100%` of DP work) + `> 1.14 GiB` literals | — | **IMPOSSIBLE** (`20 CPU-h`, `15.4 MiB`) |

### `v8.0 / v8.1` Causal `F_{b+1}` Donor-Promotion Audit (Eliminating `(a1, a2, a3)` Future Conditioning)

To test whether replacing `v7.34`'s `49–98`-bin backward-Bayes conditioning with causal `F_{b+1}` donor promotion (`a_{b+1} += v_loc` for `F_{b+1}`-measurable Class-I hits) could recover enough slack and speed to fit inside Yukon's `20 CPU-h` ceiling:

| Variant (`q = 2..27` or `q = 14, 18, 22, 27`) | Result vs. Passing `v7.34` | Native C++ / Op Count | Verdict |
|---|---|---|---|
| **Optimistic `v8.0-b1`** (`N_PAIRS=1`, **NO `EVB`**, `r1=r2=r3=0`, `6x4`, `bin-b3`, `pat-j=2`, all `q = 2..27`) | `PATH = 0.9106` (**`-20.1%`** vs `1.1396`), `D+L = 0.9246` (`-7.0%` vs `0.9942`) | **`413.8 s × 10 cores = 1.15 CPU-h`** C++; **`78,663,639`** `Val<P>` convs (`1.82 CPU-h` Lean SWAR for convs alone, before `mpset`/`poly`/`EVB`/`b4`/`EARLY`/`MeanTable`) | **Floor alone still too slow** once `b4/b8` (`≥4×`), `EARLY`, `MeanTable`, `EVB` are restored (`~100–500 CPU-h` Lean) |
| **Sound `v8.1`** (`N_PAIRS=1` + `EVB(rH=80, r2=80, r3=80)` + `c2_r80`, `6x4`, `pat-j=2`) | `q=14`: `2.49×`, `q=18`: **`77.8×`**, `q=22`: **`22,234×`**, `q=27`: **`2,656,725×`** | `115.5 s` (4 loads), `21.4M` convs | **DEAD** — `r2=r3=80` in `EVB` explodes (`33×` at `q=18` alone), proving multi-block `(a2, a3)` tracking cannot be eliminated on `M = 2203` |
| **Coarse `b1` NO-`EVB`** (`3x2` grid `DB={0,3,32}, CB={0,32}`, `pat-j=0`, `P=96`) | `q=14`: **`5.08×`**, `q=18`: **`8.10×`**, `q=22`: **`9.10×`** | `27.1 s` (3 loads), `4.94M` convs | **DEAD** — `3x2 + pat-j=0` explodes `5×–9×` even with zero `EVB` |
| **Isolation (`3x2`, `pat-j=0`, `P=192`, `q = 14, 18`)** | `EVB(80,0,0)`: `4.66× / 7.70×` vs `c2_r80`: `5.05× / 9.01×` vs `EVB(80,80,80)`: **`9.80× / 254.4×`** | `8.6–15.8 s` (2 loads) | Confirms `EVB` `r2=r3=80` (`33×`) and `pat-j=0 + 3x2` (`5.4×`) independently block compression |

---

## 4. Conclusion & Recommended Path to Beat `2,754 B`

The `2,748 B` (`M = 2203`) candidate is mathematically sound (`main_p_u = 0.999709 ≤ 0.99987`), but sits on a knife-edge (`+0.8%` Water slack) combined with a prime ring width (`M = 2203`) whose non-dyadic wrap-around coupling requires a `~200 CPU-hour` multi-block DP that cannot execute inside Yukon's `10h × 2 CPU / 32 MiB` Lean kernel verifier.

To produce a Yukon-verified world record below `2,754 B` cleanly within `< 2–4 CPU-hours` and `< 5 MiB`:
1. Trade `2–5 B` (`2,750–2,753 B`, still strictly below `2,754 B`) for security headroom (`t_cR` down by `~5–15%`) and/or a dyadic-aligned ring width (`2048` / `2049`), eliminating the multi-block `EVB` DAG and allowing `S2795`-style compact kernel DP (`< 500` states/layer) or `P = 1` MGF.
2. Reuse all already-verified Track 1 (`Comparison.comparison_proved`), Gate 4 verifier bounds, and Step 4a / SWAR `Track2PackedNat` infrastructure directly.
