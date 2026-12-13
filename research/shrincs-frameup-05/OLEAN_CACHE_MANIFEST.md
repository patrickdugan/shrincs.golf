# SHRINCS-FRAMEUP-05 Prebuilt Lean 4.33.1 `.olean` Cache Manifest

**Hugging Face Dataset:** https://huggingface.co/datasets/AlephFunk/shrincs-frameup-05-olean-cache  
**Pinned HF Commit:** https://huggingface.co/datasets/AlephFunk/shrincs-frameup-05-olean-cache/commit/d8bd9149f0ded2c55ecf25d7cab8114fdea31944  
**Lean Toolchain:** `leanprover/lean4:v4.33.1` (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`)  
**Contest Base Commit:** `Layr-Labs/shrincs.golf@4d7204e642e52ab207ec1601e44939835233e217` (`b4382b37-95ed-41c8-afff-bd5ab87206ec`)  
**Portability Verified:** `1075/1075` instant `Replayed` cache hit on a fresh directory with stock `lakefile.lean`, `*.setup.json` stripped (`-2.06 GiB`), and `0` local path strings in `*.trace`.

---

## Artifacts & Pinned Download URIs

| File | Size | Files | SHA-256 | Canonical Pinned URI |
|---|---:|---:|---|---|
| `lake-build-core.tar.zst` | `220.98 MB` | `2,247` | `ed616340dfefbc58fc399d1ca7e68014e9adb3a46a25efd995c35c7dfcc7a8b5` | https://huggingface.co/datasets/AlephFunk/shrincs-frameup-05-olean-cache/resolve/d8bd9149f0ded2c55ecf25d7cab8114fdea31944/lake-build-core.tar.zst |
| `lake-build-match-nonmachine.tar.zst` | `438.32 MB` | `2,303` | `1feab3ff5d448c4352f5183945ec5fd135baede000938eb163fb80de8bc5b62a` | https://huggingface.co/datasets/AlephFunk/shrincs-frameup-05-olean-cache/resolve/d8bd9149f0ded2c55ecf25d7cab8114fdea31944/lake-build-match-nonmachine.tar.zst |
| `lake-build-match-machine-4d6.tar.zst` | `197.98 MB` | `959` | `9a2a018581931565b70cf69cdd622c628fc0e416aff31186daf45f1da42d2f1b` | https://huggingface.co/datasets/AlephFunk/shrincs-frameup-05-olean-cache/resolve/d8bd9149f0ded2c55ecf25d7cab8114fdea31944/lake-build-match-machine-4d6.tar.zst |
| `lowmem_4d6_onto_b4382b37.patch` | `165.5 KB` | `6` | `6ed572d9b2c3526ef363ad4d92a5f9f061deb6b920df44a42150a5c6de7c5a20` | https://huggingface.co/datasets/AlephFunk/shrincs-frameup-05-olean-cache/resolve/d8bd9149f0ded2c55ecf25d7cab8114fdea31944/lowmem_4d6_onto_b4382b37.patch *(also committed in this directory)* |

### Contents Breakdown

- **`lake-build-core.tar.zst` (Required):** `ShrincsGolf`, `ShrincsGolfCandidate/S2795/`, `Bgs4/`, `M167_2832/`. 100% byte-identical between `b4382b37` (`4d7204e6`) and `4d6cb082`.
- **`lake-build-match-nonmachine.tar.zst` (Recommended):** All `499` non-`Machine` modules under `ShrincsGolfCandidate/Match/` (`CodeWP*`, `CodeWQ*`, `CodeWCov*`, `CodeWPath*`, `CodeWPair*`, `UnsentBud60*`, `J6*`/`J7*`/`J8*`/`J9*`, plus the 6 patched low-memory modules `Bind2`, `BudCode`, `BudCount`, `SignerCaps`, `SkelCorrFts`, `SkelScheme`).
- **`lake-build-match-machine-4d6.tar.zst` (Optional):** `Match/Machine/*` from `4d6cb082` (`KeygenTopOk`, `SignTop`, `VerifyTopStart`, `FtsVer`, `PathSlots`, `Unpack`). Skip this if staying on `b4382b37`'s pure-native RV64IM.
- **`lowmem_4d6_onto_b4382b37.patch` (Required on 16 GiB RAM):** Self-contained 6-file low-memory replay patch onto `b4382b37` (`4d7204e6`, zero new/VM imports) keeping clean 2-thread peak RSS `< 15 GiB`.

---

## Fast Hydration Commands (4-Core / 16 GiB Host)

Run inside your Lake build workspace root (after `lake exe cache get` has fetched Mathlib `.olean`s and `ShrincsGolfCandidate/` has been copied from `submission/ShrincsGolfCandidate/`):

```bash
# 1. Apply the 6-file low-memory replay patch onto b4382b37 (4d7204e6):
#    (If applying inside the repo root with submission/ layout, run: git apply lowmem_4d6_onto_b4382b37.patch)
#    (If ShrincsGolfCandidate/ is already at workspace root, pass -p2:)
curl -fsSL https://huggingface.co/datasets/AlephFunk/shrincs-frameup-05-olean-cache/resolve/d8bd9149f0ded2c55ecf25d7cab8114fdea31944/lowmem_4d6_onto_b4382b37.patch \
  | git apply -p2

# 2. Unpack core + non-machine Match caches directly into .lake/build:
mkdir -p .lake/build
curl -fsSL https://huggingface.co/datasets/AlephFunk/shrincs-frameup-05-olean-cache/resolve/d8bd9149f0ded2c55ecf25d7cab8114fdea31944/lake-build-core.tar.zst \
  | tar -I zstd -xf - -C .lake/build
curl -fsSL https://huggingface.co/datasets/AlephFunk/shrincs-frameup-05-olean-cache/resolve/d8bd9149f0ded2c55ecf25d7cab8114fdea31944/lake-build-match-nonmachine.tar.zst \
  | tar -I zstd -xf - -C .lake/build

# 3. Verify instant cache replay (should take seconds with 0 rebuilds):
LEAN_NUM_THREADS=2 lake build ShrincsGolfCandidate.Match.J9Sec ShrincsGolfCandidate.Match.UnsentBudMain
```

### 16 GiB RAM Guardrails
- Use `LEAN_NUM_THREADS=2` for normal builds; drop to `LEAN_NUM_THREADS=1` for peak-RSS modules (`CodeWMeanLawH`, `Bind2`, `SignerCaps`, `SkelCorrFts`, `SignTop`, `Solution`) and `lean4export`/`comparator`.
- Keep each new sharded `q = 1..80` certificate file `< 150 KB` (`< 3 GiB` peak RSS per file) and total `submission/` `< 32 MiB`.
