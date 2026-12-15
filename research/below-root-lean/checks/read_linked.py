"""Check concrete field transport and counting with the pinned Lean toolchain.

Set LEAN_PATH with lake env after building Mathlib.Data.Finset.Card. By
default the signer and codec are compiled verbatim. The small Replay slice
is generated from source. Pass --full for a prebuilt CodeWLowerSplit.
"""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import argparse
import re
import tempfile

from read_site import emit, T, NS
from upper_signer import check


def audit(directory, name, code):
    output = check(directory,name,code)
    axioms = re.findall(r"depends on axioms: \[([^\]]*)\]",output)
    count = len(axioms)+output.count("does not depend on any axioms")
    if count!=code.count("#print axioms") or "sorry" in output:
        raise RuntimeError(f"Unverified declarations in {name}")
    for group in axioms:
        if not set(map(str.strip,group.split(","))) <= {"propext","Classical.choice","Quot.sound"}:
            raise RuntimeError(group)
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true')
    full = parser.parse_args().full
    base = Path(__file__).resolve().parents[1]
    names = ("ReadCharge","ReadSite","ReadSource","ReadField","ReadStages",
             "ReadRedraw","ReadTest","ReadPair","ReadCount","ReadRate","ReadUnion","ReadBudget",
             "ReadOrientation","ReadSeparate","ReadVector","ReadExchange","ReadUniform")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        if full:
            print("Full CodeWLowerSplit import",flush=True)
        else:
            print("Signer and codec with extracted Replay declarations",flush=True)
            path = NS.replace('.','/')
            (directory/path).mkdir(parents=True)
            for name in ("SkelParams","SkelScheme","SkelCodec"):
                audit(directory,path+'/'+name,(T/(name+'.lean')).read_text())
            with redirect_stdout(StringIO()) as source:
                emit()
            audit(directory,"ReadSlice",source.getvalue())
        total = 0
        for name in names:
            code = (base/(name+'.lean')).read_text()
            if name=='ReadSite' and not full:
                if not code.startswith('import CodeWLowerSplit\n'):
                    raise RuntimeError('Unexpected ReadSite imports')
                code = code.replace('import CodeWLowerSplit','import ReadSlice',1)
            total += audit(directory,name,code)
        print(total,"read declaration axiom checks passed")


if __name__=='__main__':
    main()
