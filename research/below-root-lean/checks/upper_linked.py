"""Audit the upper proofs against compiled SkelSign in a temporary directory.

The default imports only the definition of asked from RedFts.
Add --full when the complete RedFts import is available.
"""
from pathlib import Path
import re
import sys
import tempfile

from upper_signer import check, IMPORTS, PROOF
from upper_counter import PROOF as trace, decl, CANDIDATE, IMPORTS as full_imports

if not __debug__:
    raise RuntimeError("Enable assertions for the axiom audit")


def main():
    asked = decl(CANDIDATE / "S2795/RedFts.lean", "def asked ")
    subset = IMPORTS + f"""
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp
{asked}
end ShrincsGolfCandidate.S2795.Red
"""
    full = "--full" in sys.argv
    print("Using compiled SkelSign and", "compiled RedFts" if full else "extracted asked")
    with tempfile.TemporaryDirectory() as t:
        d = Path(t)
        for name,content in (
            ('UpperCounterM',(full_imports if full else subset)+trace),
            ('UpperSigner',IMPORTS+PROOF),
            ('TableCharge',(Path(__file__).resolve().parents[1]/'TableCharge.lean').read_text()),
            ('TableVisits',(Path(__file__).resolve().parents[1]/'TableVisits.lean').read_text()),
            ('UpperTable',(Path(__file__).resolve().parents[1]/'UpperTable.lean').read_text()),
            ('UpperVisits',(Path(__file__).resolve().parents[1]/'UpperVisits.lean').read_text()),
            ('UpperFailure',(Path(__file__).resolve().parents[1]/'UpperFailure.lean').read_text())):
            output = check(d,name,content)
            ax = re.findall(r"depends on axioms: \[([^\]]*)\]",output)
            assert len(ax)+output.count('does not depend on any axioms') == content.count('#print axioms')
            for a in ax:
                assert set(map(str.strip,a.split(','))) <= {'Classical.choice','propext','Quot.sound'}


if __name__ == '__main__':
    main()
