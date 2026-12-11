"""Build or verify the deterministic research archive with an explicit allowlist."""

import argparse
import hashlib
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED


HERE = Path(__file__).resolve().parent
PREFIX = "research/compactshrincs-math-01/"
FILES = sorted([
    "REPORT.md", "THEORY.md", "SOURCES.md", "CompactWots.lean", "LEAN_STATUS.md",
    "lean_verify.log", "compact_wots.py", "test_compact_wots.py", "run_math.py",
    "verify.py", "plot_frontier.py", "build_repro.py", "candidate_table.csv",
    "frontier.csv", "frontier.svg", "frontier.png", "receipt.json",
    "math_hashes.json", "verification.json",
])


def expected_files():
    result = {name: (HERE / name).read_bytes() for name in FILES}
    result["SHA256SUMS"] = "".join(
        f"{hashlib.sha256(result[name]).hexdigest()}  {name}\n" for name in FILES
    ).encode()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    expected = expected_files()
    archive = HERE / "reproducibility.zip"
    if not args.verify:
        (HERE / "SHA256SUMS").write_bytes(expected["SHA256SUMS"])
        with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=9) as out:
            for name, data in sorted(expected.items()):
                info = ZipInfo(PREFIX + name, date_time=(1980, 1, 1, 0, 0, 0))
                info.compress_type = ZIP_DEFLATED
                info.external_attr = 0o100644 << 16
                out.writestr(info, data, compresslevel=9)
    with ZipFile(archive) as saved:
        assert saved.testzip() is None, "ZIP CRC failure"
        assert set(saved.namelist()) == {PREFIX + name for name in expected}
        for name, data in expected.items():
            assert saved.read(PREFIX + name) == data, f"archive mismatch: {name}"
    assert (HERE / "SHA256SUMS").read_bytes() == expected["SHA256SUMS"]
    print(f"PASS: {len(expected)} archived files, {archive.stat().st_size} bytes")
    print(f"SHA256 {hashlib.sha256(archive.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
