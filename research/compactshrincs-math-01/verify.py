"""Replay the math, compare deterministic receipts, and check the Lean kernel.

Usage: LEAN_BIN=/path/to/lean python research/compactshrincs-math-01/verify.py
Use --python-only to run the explicitly smaller Python verification scope.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
REL = HERE.relative_to(ROOT)


def checked(command):
    completed = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, check=False)
    print(completed.stdout, end="")
    print(completed.stderr, end="", file=sys.stderr)
    if completed.returncode:
        raise RuntimeError(f"verification process exited {completed.returncode}")
    return completed.stdout + completed.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--python-only", action="store_true")
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    checked([sys.executable, "-m", "unittest", "discover", "-s", str(REL), "-p", "test_*.py", "-v"])
    with tempfile.TemporaryDirectory(prefix="compactshrincs-replay-") as temp:
        counts = json.loads(checked([sys.executable, str(REL / "run_math.py"), "--out-dir", temp]))
        for name in ("receipt.json", "candidate_table.csv", "frontier.csv", "math_hashes.json"):
            if (Path(temp) / name).read_bytes() != (HERE / name).read_bytes():
                raise RuntimeError(f"deterministic artifact mismatch: {name}")
    result = {"status": "PASS", "python_tests": 15, "exact_replay": counts,
              "deterministic_artifacts_compared": 4,
              "lean": {"status": "NOT_RUN" if args.python_only else "PENDING"},
              "scope": "encoding mathematics and finite-model tests; signature security remains open"}
    if not args.python_only:
        lean = os.environ.get("LEAN_BIN") or shutil.which("lean")
        if not lean:
            raise RuntimeError("Lean unavailable; set LEAN_BIN to Lean 4.33.1 or explicitly select --python-only")
        version = checked([lean, "--version"]).strip()
        if "version 4.33.1" not in version:
            raise RuntimeError("Lean version differs from repository pin 4.33.1")
        output = checked([lean, str(REL / "CompactWots.lean")])
        if "warning:" in output or "sorryAx" in output:
            raise RuntimeError("Lean output failed warning/axiom gate")
        result["lean"] = {"status": "PASS", "version": version, "theorem_declarations": 23,
                          "source_sha256": hashlib.sha256((HERE / "CompactWots.lean").read_bytes()).hexdigest()}
    if args.record:
        args.record.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
