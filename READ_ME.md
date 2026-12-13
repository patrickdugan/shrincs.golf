# FRAMEUP-05 proof checkpoint

Local commit `76e1b07bcb94370e68693031501bf2bcba232fdb`. Gate 1's four exit declarations are proved. Gate 2 has a conditional assembly theorem. Gates 3 through 5 have not started. The existing Solution and score claim still select the base entry. This package is for review and development only.

## Applying the patches

The original [handoff](https://raw.githubusercontent.com/patrickdugan/shrincs.golf/fdb09666551c4ab44e89ea72320719e5b42c348d/research/shrincs-frameup-05/HANDOFF_ASTRA_MAX.md) and [shared Gate 1 commit](https://github.com/patrickdugan/shrincs.golf/commit/30536db72d59e7e5a9091b6e3d3791986bde6964) are pinned. From the repository root, set REVIEW to the extracted directory. Begin with the first patch only if starting at contest commit `4d7204e642e52ab207ec1601e44939835233e217`. Skip it if already at `30536db`. Do not apply the six low-memory diffs a second time.

```sh
git apply "$REVIEW/00-gate1-shared.patch"
git apply "$REVIEW/gate1-salt97.patch"
git apply "$REVIEW/gate2.patch"
python3 verifier/check_submission.py submission
```

The first patch includes the six low-memory edits and Worker 2's search proof work from `d85f66420a020d76fc3affb0fed6bf151f26b272`. The next two patches have not been pushed to the shared branch. All three patches were applied sequentially in a scratch Git index. The resulting Git tree was identical to the local commit, tree `cc2433bc5ed6fcd8ce1952a04072f96c04523c84`.

The candidate module directory is `submission/ShrincsGolfCandidate/Match/Tapered`. The source checker reports 1,000 entries and 22,892,295 bytes. Seven single-consumer modules in the legacy Match directory were folded into their importers to free file slots. The source and import checks passed. The affected legacy targets have not all been rebuilt. Future shards will need more free slots.

## Parameters and validation

The local variant uses m = 2203, HMSG_T = 154000, four scans of 2^24 trials, w0 = 66, V0 = 512 and PRF groups of 12. It follows FRAMEUP-04's single-hash hypertree leaves with a full-width root. Retaining the additional PK_R = 5 rehashing from the native base would exceed the 2,254-compression verification ceiling for this layout.

The public Gate 1 branch uses 92 salt bits. The local version uses the 97-bit alternative permitted in section 4 of the handoff. The early-hit count behind the supplied Poisson table uses a 97-bit cyclic counter. Its tape length is 2^40 + 2^31 + 2^20. The 92-bit window would require a new early-hit analysis and different load bounds. In the 97-bit candidate the low 97 bits of a fresh hash select the initial salt. Bits 24 and 25 label the scan, with 95 other bits carried separately. The cyclic search covers 2^24 distinct low words for each label even if it wraps. The 24-bit WOTS+C field is separate.

Single-worker direct Lean 4.33.1 compilation used the contest dependencies and prebuilt dependency oleans. All 21 Tapered modules have current compiled outputs. The included audits checked 233 Gate 1 and 537 Gate 2 declarations with only propext, Classical.choice and Quot.sound. These counts include conditional theorems. The audit files contain the names and the log files report the dependencies. The final run of CodeWQ10 peaked at 1,940,060 KiB RSS. The large structural proofs in CodeWCovGame and CodeWCovFrontier peaked at about 3.93 GiB each. The machine reported zero swap use and zero OOM kills during the checks.

A Lake workspace for independent development checks has ShrincsGolfCandidate/ copied from submission/ into the workspace root as the contest verifier does. In that workspace with cached prerequisites, run these targets separately.

```bash
export LEAN_NUM_THREADS=1
for x in SkelParams Bind2Wire SkelScheme SkelCodec Bind2Fts SkelSign Unsent60Tab{1..5} Unsent60Roots UnsentBud60Sheet UnsentBud60Gen CooldownGeometry RenewalTransfer FirewallAndComposition CodeWQShallow CodeWQ10 CodeWCovGame CodeWCovFrontier
do
  lake build "ShrincsGolfCandidate.Match.Tapered.$x" || exit 1
done
for x in g1audit g2audit g2bad
do
  lake env lean -DautoImplicit=false "$REVIEW/$x.lean" || exit 1
done
```

Run `importaudit.py` from the repository root with the shared commit available locally. It checks the seven source consolidations and import reachability. The separate Lake replay of the unmodified baseline plus its six low-memory edits is distinct from these proof checks. The contest Solution build, lean4export, Yukon and comparator have not been validated for the candidate.

## Gate 2 proof boundary

The entry point is `ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.secure_of_tree`. It yields `S2795.Transfer.IdealSecure Contest.idealProgram` only given the following proofs and an integer threshold t/d with d positive.

* `MeanTable` requires actual expected coverage of uniform rank histories at one position. The 30 required loads are 4, 8, 11 through 32, 34, 36, 40, 48, 64 and 80. Monotonicity covers all intervening loads. The q = 1 mean is also proved directly.
* `PathRest d t` bounds the weighted excess from q = 2 through 80. The theorem `waterCut_eq` certifies that bin 764 (23.875 bits) has integer edge 370150608313519499900607. The lemma `at_waterCut` specializes the remaining inequalities at d = 1 and this edge. The first 32 loads use exact 1/32-bit bins. For q = 33 through 80 the bound pays the full mean. The tail beyond 80 is included.
* `PairRest d t` bounds the weighted clipped second moment for q = 2 through 32. It includes diagonal terms, all 240 distinct ordered Block-9 endings for each prefix, and the earlier divergences. The histories must be shared. Both histogram sums have exact reductions at q = 0 and 1.
* `TreeSimulation` must bound the real adversary by the detached game for budgets 381547 through 2^127. The sweep lemma proves the joint failure law on the lazy oracle for every ordering used by allWork and all admissible inputs. It does not establish that the planted oracle and adaptive adversary simulate the real experiment. The proof must account for the remaining site, root, bias and cap charges. Alternatively, use the more general `secure_of_reduction` with a separate planted law. The unconditional keygen floor and the upper-budget trivial case are already proved.

The main pool size is 107137629177 and the weak pool size is 105832283641. The corresponding lower-tail bounds under the failure law are 2^-24 and 2^-160. For the two-tier average, the current main charge is 0.9995 Q/2^127 plus exp(-255), conditional on the numerical proofs. A shift of 1/(50 × 2^127) in the centred estimate pays for the higher load-11 ceiling. The outer inequality also has an allowance of 10^-4 Q/2^127 for site and root charges. These allowances are upper limits. Charging the actual experiment still needs proof.

## Numerical evidence and pitfalls

The included Lean diagnostic `g2bad.lean` proves that the supplied 150-state q = 10 quotient exceeds 17 times the original q = 10 ceiling. This is about the looseness of an upper envelope. It gives no lower bound on forgery probability. The active price computation uses monotonicity at q = 11 for q = 9 and 10 instead. Lean recomputed both tier sums and second moments. Proving the load-11 mean remains necessary.

The full q = 11 experiment had 1,199 states. The diagnostic rounded the supplied binary64 matrices upward at several precisions. With decimal exponents 18, 24, 42, it gave 73,377,015.53 in units of 10^-42, over the target of 73,377,005. With 24, 30, 50 it gave 73,377,003.58. The latter raw sparse rows alone take about 7.74 MB in Python text representation. They do not provide a verified upper bound on the exact transition coefficients. A compact mathematical recurrence or a proof of safe compression is still needed to handle every load within the source limit.

In the pinned FRAMEUP-04 code, `gate_b_unified_closure.py` lines 293 through 355 sample 120 or 320 histories for part of Block 9. The Lean histogram identity is deterministic. Proving the weighted joint bound from it requires a separate exact calculation. The sampled values are excluded from the Lean evidence.
