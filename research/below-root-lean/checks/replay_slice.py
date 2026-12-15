"""Emit the Replay types and definitions used by the adaptive table audit."""
from pathlib import Path

root = Path(__file__).resolve().parents[3]/"submission/ShrincsGolfCandidate/Match/Tapered"
frontier = (root/"CodeWCovFrontier.lean").read_text()
replay = (root/"CodeWReplay.lean").read_text()


def declaration(file, start):
    i = file.index("\n"+start)+1
    return file[i:file.index("\n\n",i)]


def emit():
    print("""import ShrincsGolfCandidate.Match.Tapered.SkelSign
import ShrincsGolfCandidate.S2795.RedFts

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolf OracleComp Contest
""")
    for s in ("abbrev Counter :=", "def counterNonce "):
        print(declaration(frontier,s))
    print("namespace Replay")
    for s in ("abbrev Point :=", "def messageAddr ", "abbrev OutputF :=",
              "inductive Script where", "abbrev Signer :=", "noncomputable def address "):
        if s.startswith("abbrev") or s.startswith("def"):
            print(next(line for line in replay.splitlines() if line.startswith(s)))
        else:
            print(declaration(replay,s))
    print("variable (b : Hash) (s : Signer)")
    print(declaration(replay,"noncomputable def others :"))
    print("end Replay\nend ShrincsGolfCandidate.Match.Tapered.Closure.Frontier")


if __name__=="__main__":
    emit()
