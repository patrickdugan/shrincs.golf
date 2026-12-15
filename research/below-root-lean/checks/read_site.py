"""Generate a lightweight import for the concrete ReadSite audit.

Build SkelParams, SkelScheme and SkelCodec verbatim and put their output on LEAN_PATH.
Use this generated module in place of the full CodeWLowerSplit import only
for checking the site arithmetic and the exact Consumes predicate.
"""
from upper_counter import ROOT, CANDIDATE, ORACLE, decl

T = CANDIDATE / "Match/Tapered"
BIND = T / "Bind2Fts.lean"
SPLIT = ROOT / "research/below-root-lean/CodeWLowerSplit.lean"
SIGN = T / "SkelSign.lean"
REPLAY = T / "CodeWReplay.lean"
NS = "ShrincsGolfCandidate.Match.Tapered"


def emit():
    cuts = REPLAY.read_text().split("section Cuts\n")[1].split("end Cuts")[0]
    print(f"""import {NS}.SkelCodec
import Mathlib.Data.Nat.Notation
set_option autoImplicit false
namespace ShrincsGolf
{decl(ROOT / 'ShrincsGolf/Parameters.lean', 'abbrev Bytes ')}
{decl(ORACLE, 'abbrev Query ')}
end ShrincsGolf
namespace {NS}.Contest
open ShrincsGolf
{decl(BIND, 'def asQuery ')}
{decl(BIND, 'theorem wire_injective ')}
{decl(SIGN, 'def low ')}
{decl(SIGN, 'def packFts ')}
{decl(SIGN, 'theorem pack_fts_eq ')}
end {NS}.Contest
namespace {NS}.Closure.Frontier.Replay
open ShrincsGolf Contest
section Cuts
variable (seed : Seed)
{cuts}
end Cuts
namespace Ring
variable (r : Route)
{decl(SPLIT, 'def Consumes ')}
end Ring
end {NS}.Closure.Frontier.Replay""")


if __name__ == "__main__":
    emit()
