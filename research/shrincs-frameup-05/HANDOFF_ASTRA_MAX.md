# SHRINCS-FRAMEUP-05: Handoff Specification — Full VCVio, Lean 4, and RV64IM Certification of the 2,748-Byte Tapered Ring

**Target Benchmark:** Yukon `eigenlabs/shrincspl-us/full` (`91db5f85-9498-4e65-8900-287c0975a1b4`, upstream `Layr-Labs/shrincs.golf`)  
**Objective:** Ship a complete, `comparator`-verified `S = 2,748 B` stateless signature submission (8 full signature bytes below the `S = 2,756 B` leaderboard, beating any `S = 2,756 B` program-size compaction by `8 * 2^26 = 536,870,912` score points).  
**Status at Handoff:** Standalone pure Lean 4 math/security/resource certificates for the `2,748 B` Tapered Ring are **PROVED** (`0 sorryAx`, contest-permitted axioms only) in `SHRINCS-FRAMEUP-04`. Remaining work is wiring them into the contest's `VCVio` / `ShrincsGolf.Challenge` contract, extending kernel replay to full `q = 1..80` + measure-level `PathLe`/`PairLe_Unified`, regenerating HT budget tables, and producing verified pure-native RV64IM images.

---

## 1. Authoritative Pinned Sources

| Role | Repository / ID | Commit / Reference | Notes |
|---|---|---|---|
| **FRAMEUP-04 (Primary Math & Standalone Lean 4 Certs)** | `patrickdugan/shrincs.golf` (`research/shrincs-frameup-04`) | [`2ce0360c6e4f2eef8d7fee5969b5ef20b9861c65`](https://github.com/patrickdugan/shrincs.golf/tree/2ce0360c6e4f2eef8d7fee5969b5ef20b9861c65/research/shrincs-frameup-04) | Contains `REPORT.md`, `candidate_receipt.json`, `CooldownGeometry.lean`, `RenewalTransfer.lean`, `FirewallAndComposition.lean`, `BudgetRecert.lean`, and full Python replay/sweep engines. |
| **FRAMEUP-02 (Fourth-Moment Pair-Collision Lean 4 Proofs)** | `patrickdugan/shrincs.golf` (`research/shrincs-frameup-02`) | [`68f0597e98a9c4b889ad41e68a15b15b8b950eba`](https://github.com/patrickdugan/shrincs.golf/tree/68f0597e98a9c4b889ad41e68a15b15b8b950eba/research/shrincs-frameup-02) | Contains `PairFourthMoment.lean` and `Unsent60V7Fourth.lean` (reproduces all 958 old tail cells, preserves bipartite 4-cycle term, lowers conditional min `X0` / `XK`). |
| **Contest Base (`S = 2,756 B`, Pure-Native RV64IM, ZERO VM Layers)** | `Layr-Labs/shrincs.golf` (submission `b4382b37-95ed-41c8-afff-bd5ab87206ec`) | [`4d7204e642e52ab207ec1601e44939835233e217`](https://github.com/Layr-Labs/shrincs.golf/tree/4d7204e642e52ab207ec1601e44939835233e217) | **`S = 2,756, C = 551,200, A = 40,912`**. Already contains full `VCVio` `S2795/`, `Bgs4/`, `M167_2832/`, `Match/` (`SALT_BITS = 92`, `PK_R = 5`, `12`-leaf PRF, `J8`/`J9` window bridge, `CodeWCov*`, `CodeWPathFrac*`, `CodeWPairAll*`, `UnsentBud60*`) and **123 pure-native `Match/Machine/` files with zero `KgVm`/`SgVm` bytecode interpreters**. |
| **Low-Memory Replay Patch Reference (Optional Port)** | `Layr-Labs/shrincs.golf` (validating submission `4d6cb082-4d07-49de-a04d-c0cb77a06078`, derived from `c190f4da`) | Yukon PR #864 (`submissions/4d6cb082-...`) | Keep `b4382b37`'s native RV64IM, **do not** adopt `KgVm`/`SgVm`; selectively port only the memory-replay fixes in `Bind2`, `BudCode`, `SkelCorrFts`, and `SignerCaps` if needed to keep 2-thread `comparator` peak RSS `< 16 GiB` (limit `24 GiB`). |
| **Prebuilt Lean `v4.33.1` `.olean` Cache & 6-File Low-Memory Patch** | `AlephFunk/shrincs-frameup-05-olean-cache` (HF) + [`OLEAN_CACHE_MANIFEST.md`](./OLEAN_CACHE_MANIFEST.md) | [`d8bd9149f0ded2c55ecf25d7cab8114fdea31944`](https://huggingface.co/datasets/AlephFunk/shrincs-frameup-05-olean-cache/commit/d8bd9149f0ded2c55ecf25d7cab8114fdea31944) | `857 MB` total across 3 `zstd` archives (`core` `221 MB`, `match-nonmachine` `438 MB`, optional `match-machine-4d6` `198 MB`) + self-contained `lowmem_4d6_onto_b4382b37.patch` (`165.5 KB`). **Mandatory on 4-core / 16 GiB RAM hosts** to keep 2-thread peak RSS `< 15 GiB`; drop to `LEAN_NUM_THREADS=1` for peak modules and `comparator`. |
| **Lean Toolchain** | `lean-toolchain` | `leanprover/lean4:v4.33.1` | Pinned by `yukon setup --track full`. |

---

## 2. Contest Contract & Non-Negotiable Verification Constraints

From `ShrincsGolf/Challenge.lean`, `ShrincsGolf/Parameters.lean`, `ShrincsGolf/Statements.lean`, and `benchmark.json`:

1. **Scoring:** `score = (S << 26) | A` (lower wins), where `S = submission.sizes.signature`, `A = keygen.byteSize + sign.byteSize + verify.byteSize`.
2. **Editable paths:** ONLY `submission/claim.json`, `submission/Solution.lean`, and Lean modules under `submission/ShrincsGolfCandidate/`. Never edit `ShrincsGolf/`, `verifier/`, `scripts/`, or `lakefile.lean`.
3. **Permitted Lean axioms:** Strictly `[propext, Classical.choice, Quot.sound]` (`0 sorryAx`, no custom axioms, no `native_decide`).
4. **Hard ceilings at `S = 2,748 B`:**
   - Verification cycles: `C ≤ 200 * S = 549,600` (universal over **all** inputs & oracles, including rejected/failed runs).
   - Verification compressions: `5024 * comps ≤ 4121 * 2748` ⇒ **`≤ 2,254` compressions** (exact match to `FRAMEUP-04`'s `verifyCalls = 2,254`).
   - Keygen compression MGF (`λ = 16`): `E[2^(16 * N_kg / 395263)] ≤ 2^16`.
   - Signing compression MGF (`λ = 16`): `E[2^(16 * N_sg / 3744996)] ≤ 2^16`.
   - Completeness: `∀ sk, 1 - 2^-128 ≤ Pr[everyMessageSucceeds sk]`.
   - Security: `∀ adv Q ≥ 1, Pr[won ∧ calls ≤ Q] ≤ Q / 2^127` (adaptive SUF-CMA, lifetime `2^40`).
   - Universal termination: `< CYCLE_LIMIT` for every `(hash, program, input)`.
   - Per-image size limit: `image.byteSize < MAX_PROGRAM_BYTES = 2^20` (1 MiB per image — **zero need for VM compression**).
   - Submission bundle cap: `maxSubmissionBytes = 33,554,432` (**32 MiB** total for `submission/` — critical when sizing sharded Lean certificate tables!).
5. **Verifier & CI runtime limits (`scripts/run.py` / `verifier/verify.py`):**
   - Runs under `systemd-run --user` with `2` CPUs, `MemoryMax = 24 GiB`, `MemorySwapMax = 0`, Landlock, and `comparator` (`lean4export` + default Lean kernel replay), `10h` GitHub Actions timeout.
   - **Operational rule for local Lake builds:** Always set `LEAN_NUM_THREADS=2` or `3` (`taskset` alone does **not** cap Lake's spawned `lean` worker count and causes OOM/swap thrashing).

---

## 3. Frozen Candidate Parameters & High-Leverage Base-Stack Synergy

### 3.1 Tapered Ring Construction (`FRAMEUP-04`, `2,748 B`)

- **FTS Graph:** 2 top roots, 10 expanding binary prefix transitions (`Layer 10` holds the `2,048` prefix-reachable nodes; remaining `m - 2048` coordinates omitted), `49` transitions total (`38` prime-width ring layers of width `m` + `1` private terminal layer), chain cap `6`, `10` length-5 depth words of sum `12`. Continuous halving seam `X_0 = (m + 1) / 2` (`X_ℓ = 2^(9-ℓ) mod m` for `ℓ ≤ 9`, `X_ℓ = (2^-1)^(ℓ-9) mod m` for `ℓ ≥ 10`).
- **Header & Domain Separation:** Domain byte `64` and explicit `6`-bit layer field (`packHeader_injective`, `packHeader4_injective`, `domain_disjoint_legacy4` already proved in `FirewallAndComposition.lean`).
- **HT Parameters (85 HT chains, 50 FTS chains = 135 total chains):**
  - `N = [512, 992, 512, 412]` (`deep = [512, 960, 512, 312]`, `ht = [9, 10, 9, 9]`)
  - `L = [20, 22, 21, 22]`, `w = [66, 43, 54, 43]`, `V = [512, 397, 441, 397]`
  - `B = [19, 23, 28, 34]`, `R_nonce = [11, 10, 10, 12]`
  - `CT = [56991, 56181, 48784, 56181]`, `CHI = [156, 158, 182, 158]`
  - `FTS_VERIFY = 464`, total `verifyCalls = 2 + 464 + 37 + 4 + 1747 = 2,254 ≤ 2,254`.

### 3.2 Primary vs. Strict-`2^25` Candidate Choice

| Candidate | Cap | `FTS_BUILD` | Wire (legacy 97b salt) | Sign Spare (legacy 4-leaf PRF) | Certified `Bill(A)` (`fire=0`, Full `PairLe`) | Headroom | Engineering Tradeoff |
|---|---:|---:|---:|---:|---:|---:|---|
| **`m = 2203, HMSG_T = 154,000` (Primary)** | **`2^26`** | `644,385` | `21,983.922 b` | `+1,715` | **`0.98650`** (`≤ 987/1000` in Lean) | **`+1.35%`** | **Recommended:** `3.4×` more security margin to absorb Lean `VCVio` discretization overhead. Requires 2-bit scan index (`4` scans of `2^24`) in codec & completeness. |
| `m = 2437, HMSG_T = 114,000` (Strict `2^25`) | `2^25` | `709,788` | `21,983.356 b` | `+2,845` | `0.99596` | `+0.40%` | Reuses `b4382b37`'s existing `2^25` scan/completeness plumbing, but tighter security margin (`+0.40%`). |
| `m = 2411, HMSG_T = 114,000` (High-Spare `2^25`) | `2^25` | `702,521` | `21,983.356 b` | `+10,122` | `0.99612` | `+0.39%` | Same `2^25` plumbing with `+10k` sign calls spare. |

### 3.3 Major Discovered Synergy When Basing on `b4382b37` (`4d7204e6`)

`FRAMEUP-04`'s `BudgetRecert.lean` proved `2,748 B` using `S2795`'s **legacy** `SALT_BITS = 97`, `PK_R = 1`, and `4`-leaf PRF groups (`prf(n) = (n/4)*5`). Meanwhile, `b4382b37` (`4d7204e6`) **already** proves in Lean:
1. **`SALT_BITS = 92`** (`J8Sec.lean`, `J9Table92.lean`) → **`-5.00` wire bits**!
2. **`PK_R = 5`** (`SkelParams.lean` lines 341–420) → **`-2.32` wire bits** (`log2(5)`)!
3. **`12`-leaf polynomial PRF groups** (`SkelParams.lean` lines 232–256, `prf(n) = n/12 * 13 + ...`) → **`~+550` signing calls** and **`~+170` keygen calls** spare!

**Recommendation:** Keep **`S = 2,748 B`** as Milestone 1 (so `verifyCalls = 2,254` passes without touching `V = [512, 397, 441, 397]`), and exploit the `+7.32` wire bits + `+550` sign calls from `b4382b37` to make the `2^26` scan index, `HMSG_T`, and `VCVio` `SALT_BITS = 92` window proofs clean and spacious. *(Do not chase `2,747 B` until `2,748 B` is verified and submitted; `2,747 B` lowers the verify ceiling to `2,253`.)*

---

## 4. Exact Module Mapping: `FRAMEUP-04` → `b4382b37` (`Match/`)

In `b4382b37` (`4d7204e6`), `submission/Solution.lean` simply delegates to `ShrincsGolfCandidate.Match.SkelSolution.certificate_of_open`, which invokes:
```lean
certificateP ShrincsGolfCandidate.J9.ideal_secure_j9 admission prog_ok verify_cycles (by decide)
```
Below is the exact slot-by-slot replacement plan inside `submission/ShrincsGolfCandidate/`:

| Layer | Existing `b4382b37` Modules (Keep vs. Replace) | Exact Port Required for `2,748 B` Tapered Ring |
|---|---|---|
| **Reusable Core (Keep Untouched)** | `S2795/*` (71.7k lines), `Bgs4/*` (7.7k lines — `AdaptivePoissonDom`, `BlindGameR97`, `DetFMLazyEager`, `WaveDKernel`), `M167_2832/*` (6k lines) | Reuse verbatim. Do not rewrite `VCVio` plumbing that already bridges `ProbComp` ↔ `OracleComp`. |
| **1. Scheme, Params & Wire Codec** | `Match/NumParam.lean`, `Match/SkelParams.lean`, `Match/SkelCodec.lean`, `Match/SkelScheme.lean`, `Match/SkelCorrFts.lean`, `Match/Bind2Fts.lean`, `Match/Bind2Wire.lean` | Replace BGS FTS definition (`ftsRoundsM`, `ftsVerifyM`, `ftsSignM`) with Tapered Ring (`m = 2203`, 2 top roots, 10 binary prefix layers + 38 prime ring layers + private terminal layer, halving seam `X_ℓ`, domain byte `64`, 6-bit layer field). Update `N, L, w, V, CT, CHI, HMSG_T`, `S_BYTES = 2748`, `N_CHAINS = 135`, and canonical wire codec (`packHeader_injective` / `Bind2Wire`). |
| **2. Sound Coverage Closure & `VCVio` Bridge (Hardest Mathematical Gate)** | `Match/CodeWCovGame.lean`, `Match/CodeWCovLoad.lean`, `Match/CodeWCovFire.lean`, `Match/CodeWCovSecond.lean`, `Match/CodeWCovClose.lean`, `Match/CodeWPathFrac.lean`, `Match/CodeWPairAll.lean`, `Match/CodeWP*`, `Match/CodeWQ*`, `Match/J8Sec.lean`, `Match/J9Table92.lean` | **Crucial soundness requirement from `FRAMEUP-04`:** Because `p_endpoint = 1.0`, any standalone additive firewall fails (`AddBill ≥ 1.091`). Replace `CodeWCovFire` (`fire > 0`) with unified closure (`fire = 0`) using `FRAMEUP-04`'s 13-state `T_SandwichTwoON+C4_10+ADJ1`:<br>1. Import/adapt `CooldownGeometry.lean`, `RenewalTransfer.lean`, and `FirewallAndComposition.lean` (all 0 `sorryAx`).<br>2. Prove measure-level domination linking `histAt` / `covL` on Tapered Ring paths inside `CodeWCovGame` to `RenewalTransfer.DomLe` + `FirewallAndComposition.CrecQ_bounds`.<br>3. Formalize `1/32`-bit 5D-CDF `PathLe` (connecting to `CodeWPathFrac.lean`'s existing fractional water-filling `PathLeFrac` / `B-FRAC`) and 4-state shared-history `PairLe_Unified` (`PT / PC1 / PC2 / PA` + Block-9 `H_la_pair`).<br>4. Shard `q = 1..80` multi-donor replay & `PathLe`/`PairLe` rational certificates cleanly across small modules (staying well under `maxSubmissionBytes = 32 MiB` and `24 GiB` `comparator` RAM).<br>5. Close `J8.WinBillJ8` / `J9Sec.ideal_secure_j9` (at `SALT_BITS = 92` or `97`). |
| **3. HT & Signing Budget Recertification** | `Match/UnsentBud60*.lean`, `Match/Unsent60Tab1*.lean`, `Match/Bud*.lean`, `Match/SparseBudget.lean` | Port `PairFourthMoment.lean` + `Unsent60V7Fourth.lean` (`FRAMEUP-02` `68f0597e`) and `BudgetRecert.lean` (`FRAMEUP-04` `2ce0360c`). Regenerate HT matched-tree cost tables for `w0 = 66, V0 = 512` (fixing DP padding & `w, V` numerical bounds) and combine conditional MGFs with `FTS_BUILD = 644,385`, retries, and universal finite counter termination (`2^26` or `2^25` global limit). |
| **4. Pure-Native RV64IM Images & Machine Proofs** | `Match/Machine/*` (123 pure-native files in `b4382b37`, **NO `KgVm`/`SgVm`**) | **Keygen (`ImgKeygen`, `KeygenTopOk`):** Update `htN/L/w/V` constants and `w0=66` DP/search tables only (top tree layer 3 is `N3=412, L3=22, w3=43, V3=397` — identical to `b4382b37`!).<br>**Verify (`FtsVer*`, `HtVer*`, `VerifyTop*`, `VerifyOk`):** Replace BGS FTS verifier with Tapered Ring verifier (`mod m`, halving seam `X_ℓ`, 2 top roots, 2,748 B unpack); update HT layer-0 constants (`L0=20, w0=66, V0=512`). Prove `cycles ≤ 549,600` (existing native verify is ~`547,838` cycles, leaving ~`1,760+` cycles even before trivial loop tweaks) and `compressions ≤ 2,254` on **all** inputs including rejected encodings.<br>**Sign (`FtsSign*`, `FtsOwner*`, `Dig*`, `HtSign*`, `SignTop*`, `ImgSign`, `SignAll`):** Replace BGS build/sign/unrank with Tapered Ring build/sign/digest-rank; update HT layer-0 WOTS+C DP (`w0=66, V0=512`) and scan cap (`2^26` or `2^25`); prove `OutputRefines`, `CompRefines`, and `< CYCLE_LIMIT` termination. |

---

## 5. Recommended Staged Execution Plan (Fail-Fast Gates)

Do **not** write RV64IM assembly until Gates 1–3 compile cleanly against `ShrincsGolf.Challenge` (using temporary `sorry` only for the machine images while closing `IdealSecure`, `CompressionBudgets`, and `Completeness` first).

- **Gate 1 — Scheme, Codec, Completeness & HT Budget in `VCVio` (`Match/Skel*`, `Match/Bind2*`, `Match/UnsentBud60*`):**
  - Fork `b4382b37` (`4d7204e6`), strip nothing from `S2795/` or `Bgs4/`.
  - Instantiate Tapered Ring (`m = 2203, HMSG_T = 154,000, 2^26` cap; retain `m = 2437, T = 114,000` as fallback) in `SkelParams`/`SkelScheme`/`SkelCorrFts`/`Bind2Fts`/`Bind2Wire`.
  - Integrate `PairFourthMoment.lean` (`FRAMEUP-02`) and regenerate `UnsentBud60*` tables for `w0 = 66, V0 = 512`.
  - **Exit criterion:** `ideal_completeness`, `V_keygen`, `V_sign`, and `verify_comps_le_limit` (`2,254 ≤ 2,254`) build with `0 sorryAx`.
- **Gate 2 — Unified Disclosure Closure Bridge (`CodeWCov*`, `CodeWPath*`, `CodeWPair*`, `J8`/`J9`):**
  - Port `CooldownGeometry.lean`, `RenewalTransfer.lean`, and `FirewallAndComposition.lean` into `Match/`.
  - Prove the measure-level bridge from `histAt` / Tapered Ring `covL` to the 13-state `DomLe` chain, `CrecQ_bounds` (`p_endpoint = 1.0`, `fire = 0`), `1/32`-bit 5D-CDF `PathLe`, and 4-state shared-history `PairLe_Unified`.
  - Emit sharded `q = 1..80` certificate modules (`CodeWP*` / `CodeWQ*` style) verifying total `submission/` source stays `< 25 MiB` (well below `32 MiB`) and peak Lean RSS `< 16 GiB` under `LEAN_NUM_THREADS=2`.
  - **Exit criterion:** `IdealSecure` (`J9.ideal_secure_j9` equivalent) builds with `0 sorryAx` and permitted axioms only.
- **Gate 3 — Pure-Native RV64IM Implementation + Golden Differential Testing:**
  - Build native RV64IM images for `keygen`, `sign`, `verify` (starting from `b4382b37`'s clean non-VM layout; `A` can be `40,000–80,000 B` — **do not** waste effort on `KgVm`/`SgVm`).
  - Run bit-exact differential tests in Python/RV64IM sim across honest signatures, edge-case layer-10/seam transitions, rejected encodings, and worst-case verify cycle count (`≤ 549,600`).
- **Gate 4 — Machine Equivalence & Cycle Proofs (`Match/Machine/*`):**
  - Port `KeygenTopOk`, `VerifyOk` (`C = 549,600`), and `SignTop` / `SignAll` to the new native images.
  - Assemble `submission/Solution.lean` and `submission/claim.json` (`"S": 2748, "C": 549600`).
- **Gate 5 — Full Local Acceptance & Submission:**
  1. `LEAN_NUM_THREADS=2 lake build Solution` (0 warnings on target, 0 `sorryAx`).
  2. Audit axioms on `ShrincsGolf.Challenge.certificate`, `signature_bytes`, `algorithm_bytes`, `layout_offsets` → strictly subset of `[propext, Classical.choice, Quot.sound]`.
  3. Verify `du -sb submission/` `< 33,554,432` bytes.
  4. Run `python3 scripts/run.py` (or `yukon run --track full`) and confirm `comparator` prints `Your solution is okay!` within `24 GiB` RAM / `0` swap.
  5. Record proper `dependencies.json` provenance (referencing upstream `b4382b37-95ed-41c8-afff-bd5ab87206ec` and any ported memory-replay patch UUIDs without tagging/mentioning external contributor handles) and submit via `yukon submit --track full`.

---

## 6. Hard Traps Already Caught (Do Not Repeat)

1. **Never assume `p_rev = 0.526` for shared-chain combination:** Revealing *any* depth `e ∈ {0..6}` hashes forward deterministically to the endpoint `H^6(child)`, so upward combination occurs with `p_endpoint = 1.0`. Every standalone additive firewall fails under `p_endpoint = 1.0`; unified closure (`fire = 0`) is strictly mandatory.
2. **Never use naive `E[U]^2` or Monte Carlo `PathLe`:** Shared-history off-diagonal route pairs contribute `29%–58%` of `E[cov_tot^2]`, so `PairLe_Unified` (4-state cooldown `PT/PC1/PC2/PA` + Block-9 `H_la_pair`) is required; and MC `PathLe` understated `q = 20..32` by up to `10×` before replacement by the exact `1/32`-bit 5D-CDF `PathLe`.
3. **Never touch `S = 2,756 B` VM compression (`KgVm`/`SgVm`) before `S = 2,748 B` lands:** Pure-native RV64IM from `b4382b37` eliminates ~40 files of VM interpreter/boot/compressed-stream proof churn while still winning the leaderboard by `536M+` points.
4. **Always enforce `LEAN_NUM_THREADS=2` (or `3`)** on 24 GiB hosts; never rely on `taskset` alone to throttle Lake.
5. **External repository conduct:** Keep all exploratory work on user-controlled forks (`patrickdugan/shrincs.golf`), never tag or mention external contributors, scrub all local paths/secrets before pushing, and do not claim contest acceptance until `yukon run --track full` + `comparator` pass with zero `sorryAx`.
