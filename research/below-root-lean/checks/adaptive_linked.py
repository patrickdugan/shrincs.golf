"""Check table transport with the real signer and the Replay definitions."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
import tempfile

from replay_slice import emit
from upper_signer import check
from upper_counter import IMPORTS, PROOF


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    base = Path(__file__).resolve().parents[1]
    with redirect_stdout(StringIO()) as source:
        emit()
    modules = ("ReplaySlice","TableCharge","TableVisits","AdaptiveTrace",
               "AdaptiveTable","AdaptiveIdeal","AdaptiveVisible","AdaptiveResidual",
               "AdaptiveSensitivity","AdaptiveBudget","UpperCounterM",
               "UpperTable","UpperVisits","AdaptiveCounter",
               "AdaptiveUnion","AdaptiveAllowance","AdaptiveDebit","AdaptivePlain")
    generated = {"ReplaySlice":source.getvalue(),"UpperCounterM":IMPORTS+PROOF}
    with tempfile.TemporaryDirectory() as tmp:
        for name in modules:
            code = generated[name] if name in generated else (base/(name+".lean")).read_text()
            out = check(Path(tmp),name,code)
            axioms = re.findall(r"depends on axioms: \[([^\]]*)\]",out)
            assert len(axioms)+out.count("does not depend on any axioms")==code.count("#print axioms")
            for a in axioms:
                assert set(map(str.strip,a.split(","))) <= {"propext","Classical.choice","Quot.sound"}
    print("Adaptive table audit passed")


if __name__=="__main__":
    main()
