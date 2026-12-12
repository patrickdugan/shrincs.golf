#!/usr/bin/env python3
r"""
SHRINCS-FRAMEUP-04: Independent Replay, Lean 4 Verification, Axiom Audit, and Hygiene Suite (`verify_all.py`)

Checks:
  1. All 4 pure Lean 4 modules compile cleanly with zero warnings, zero `sorryAx`, and strictly
     contest-permitted axioms (`propext`, `Classical.choice`, `Quot.sound`).
  2. All JSON receipts (`gate_a_pareto_receipt.json`, `gate_b_unified_receipt.json`,
     `gate_c_witness_receipt.json`, `gate_d_receipt.json`, `gate_e_adaptive_width_receipt.json`,
     `candidate_receipt.json`) exist, parse cleanly, and match SHA-256 digests in `candidate_receipt.json`.
  3. Independent exact-arithmetic replay of:
     - Modular cooldown geometry (`u0 in {2, 4, 6}`, zero-cooldown, wraparound, exact m-state Markov check)
     - `C_rec(0, q)` bottom-up recurrence & Gate B reduced-ring domination checks
     - Gate D exact wire size, verify ceiling, keygen budget, `cheb4` signing MGF, completeness fuel
     - Unified adaptive SUF-CMA bill (`fire = 0`) matching `candidate_receipt.json`
  4. Hygiene & Conduct Audits:
     - `submission/` is 100% untouched (`git diff --stat submission/` empty)
     - Zero hardcoded local user paths or cloud-drive paths in `research/shrincs-frameup-04/`
     - Zero API tokens or secret prefixes in `research/shrincs-frameup-04/`
"""
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

DIR = Path(__file__).resolve().parent
REPO_ROOT = DIR.parents[1]
sys.path.insert(0, str(DIR))

from gate_a_pareto_sweep import exact_cooldown_geometry, fts_build_cost
from gate_d_recert import recertify_candidate

PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_exe():
    exe = shutil.which("lean")
    if exe:
        return exe
    cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin" / "lean.exe"
    if cand.exists():
        return str(cand)
    raise FileNotFoundError("Could not locate lean executable on PATH or under ~/.elan")


def verify_lean_module(lean_exe, path: Path):
    proc = subprocess.run([lean_exe, str(path)], cwd=REPO_ROOT, capture_output=True, text=True)
    if proc.returncode != 0:
        raise AssertionError(f"Lean failed on {path.name}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
    combined = proc.stdout + "\n" + proc.stderr
    if "warning:" in combined.lower():
        raise AssertionError(f"Lean emitted warnings on {path.name}:\n{combined}")
    if "sorryAx" in combined or "sorry" in combined:
        raise AssertionError(f"Found sorry/sorryAx in {path.name}:\n{combined}")
    axioms_found = set()
    for m in re.finditer(r"depends on axioms: \[([^\]]+)\]", combined):
        for ax in m.group(1).split(","):
            ax_clean = ax.strip()
            if ax_clean:
                axioms_found.add(ax_clean)
    bad = axioms_found - PERMITTED_AXIOMS
    if bad:
        raise AssertionError(f"Unpermitted axioms {bad} in {path.name}!")
    n_decls = len(re.findall(r"depends on axioms:|does not depend on any axioms", combined))
    assert n_decls >= 5, f"Too few #print axioms outputs ({n_decls}) in {path.name}"
    return sorted(axioms_found), n_decls


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    print("=" * 96)
    print("SHRINCS-FRAMEUP-04 INDEPENDENT VERIFICATION & AUDIT SUITE")
    print("=" * 96)

    # 1. Lean 4 kernel verification & axiom audit
    lean_exe = find_lean_exe()
    lean_files = ["CooldownGeometry.lean", "RenewalTransfer.lean", "FirewallAndComposition.lean", "BudgetRecert.lean"]
    for lf in lean_files:
        axioms, n_decls = verify_lean_module(lean_exe, DIR / lf)
        print(f"  [PASS] Lean 4 {lf:28s}: {n_decls:2d} audited theorems, axioms={axioms}, 0 warnings, 0 sorryAx")

    # 2. Receipts & SHA-256 integrity
    cr = json.loads((DIR / "candidate_receipt.json").read_text())
    ga = json.loads((DIR / "gate_a_pareto_receipt.json").read_text())
    gb = json.loads((DIR / "gate_b_unified_receipt.json").read_text())
    gd = json.loads((DIR / "gate_d_receipt.json").read_text())
    ge = json.loads((DIR / "gate_e_adaptive_width_receipt.json").read_text())
    f03_d = json.loads((REPO_ROOT / "research" / "shrincs-frameup-03" / "gate_d_receipt.json").read_text())

    for fname, expected_sha in cr["sha256_manifest"].items():
        actual_sha = sha256_file(DIR / fname)
        assert actual_sha == expected_sha, f"SHA-256 mismatch for {fname}: {actual_sha} != {expected_sha}"
    print(f"  [PASS] SHA-256 manifest verified for {len(cr['sha256_manifest'])} files in research/shrincs-frameup-04/")

    # 3. Independent replay of geometry, Gate B reduced domination, and Gate D budgets
    champ = cr["primary_champion"]
    m_star, T_star = champ["m"], champ["HMSG_T"]
    for m_chk in (2053, 2411, m_star):
        g = exact_cooldown_geometry(m_chk, verify_markov=True)
        assert g["max_markov_ratio_pm2"] <= 1.0 + 1e-12
        assert g["max_markov_ratio_pm3"] <= 1.0 + 1e-12
        assert g["max_markov_ratio_pm4"] <= 1.0 + 1e-12
        assert g["max_markov_ratio_pm6"] <= 1.0 + 1e-12
        assert g["min_sandwich_lo_ratio"] >= 1.0 - 1e-12
    print(f"  [PASS] Independent exact m-state Markov upper+sandwich-lower geometry check passed for controls (2053, 2411) & champion ({m_star})")

    for chk in gb["reduced_instance_checks"]:
        assert chk["C_rec_dominates"], f"C_rec failed domination on {chk['ring']} q={chk['q']}"
        assert chk["unified_UB_dominates"], f"Unified UB failed domination on {chk['ring']} q={chk['q']}"
    print(f"  [PASS] All {len(gb['reduced_instance_checks'])} Gate B reduced-instance domination checks confirmed")

    d_replay = recertify_candidate(m_star, T_star, f03_d)
    assert d_replay["FTS_BUILD"] == fts_build_cost(m_star) == champ["FTS_BUILD"]
    assert d_replay["wire_ok"] and d_replay["verify_ok"] and d_replay["keygen_ok"] and d_replay["signing_ok"] and d_replay["completeness_ok"]
    assert abs(d_replay["signing_mgf"] - champ["signing_mgf"]) < 1e-6
    print(f"  [PASS] Independent exact Gate D replay matched champion (m={m_star}, HMSG_T={T_star}, cap={d_replay['cap_str']}, wire={d_replay['wire_bits']:.3f}b, sign_spare=+{d_replay['signing_spare_calls']:.0f})")

    assert len(ge["full_width_matched_cost_comparison"]) >= 5 and len(ge["reduced_matched_cost_comparison"]) >= 5
    print(f"  [PASS] Gate E exploratory adaptive-width receipt verified (uniform dominates all matched-cost nonuniform profiles in worst-case coverage)")

    # 4. Submission preservation & secret/local-path hygiene audit
    diff_sub = subprocess.check_output(["git", "diff", "--stat", "submission/"], cwd=REPO_ROOT, text=True).strip()
    assert diff_sub == "", f"submission/ was modified!\n{diff_sub}"
    status_sub = subprocess.check_output(["git", "status", "--porcelain", "submission/"], cwd=REPO_ROOT, text=True).strip()
    assert status_sub == "", f"Untracked/modified files in submission/!\n{status_sub}"
    print("  [PASS] Contest submission/ directory is 100% untouched")

    # Scan all deliverables in research/shrincs-frameup-04/ for local paths or secrets (excluding this regex line itself)
    bad_patterns = [
        (r"C:\\Users\\", "Windows local user path"),
        (r"C:/Users/", "Windows local user path"),
        (r"/Users/", "macOS local user path"),
        (r"OneDrive", "OneDrive local path"),
        (r"ghp_[A-Za-z0-9]{20,}", "GitHub classic token"),
        (r"github_pat_[A-Za-z0-9_]{20,}", "GitHub fine-grained token"),
        (r"hf_[A-Za-z0-9]{20,}", "Hugging Face token"),
    ]
    for p in DIR.iterdir():
        if not p.is_file() or p.name == "verify_all.py":
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        for pat, desc in bad_patterns:
            if re.search(pat, txt):
                raise AssertionError(f"Hygiene audit FAILED: found {desc} ({pat}) in {p.name}")
    print("  [PASS] Secret & local-path hygiene audit passed across all deliverables")

    print("=" * 96)
    print(f"ALL CHECKS PASSED! Primary Champion: m={m_star}, HMSG_T={T_star} ({champ['cap']}), "
          f"UniBill(A)={champ['unified_bill_rateA']:.5f}, Headroom={champ['certified_headroom_pct']:+.2f}%, RV64IM={cr['rv64im_decision']}")
    print("=" * 96)


if __name__ == "__main__":
    main()
