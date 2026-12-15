"""Generate a lightweight import for the concrete ReadSite audit.

Build SkelParams and SkelScheme verbatim and put their output on LEAN_PATH.
Use this generated module in place of the full CodeWLowerSplit import only
for checking the site arithmetic and the exact Consumes predicate.
"""
from upper_counter import ROOT, CANDIDATE, ORACLE, decl

T = CANDIDATE / "Match/Tapered"
BIND = T / "Bind2Fts.lean"
SPLIT = ROOT / "research/below-root-lean/CodeWLowerSplit.lean"
NS = "ShrincsGolfCandidate.Match.Tapered"


def emit():
    print(f"""import {NS}.SkelScheme
set_option autoImplicit false
notation "ℕ" => Nat
namespace ShrincsGolf
{decl(ROOT / 'ShrincsGolf/Parameters.lean', 'abbrev Bytes ')}
{decl(ORACLE, 'abbrev Query ')}
end ShrincsGolf
namespace {NS}.Contest
open ShrincsGolf
{decl(BIND, 'def asQuery ')}
{decl(BIND, 'theorem wire_injective ')}
end {NS}.Contest
namespace {NS}.Closure.Frontier.Replay
open ShrincsGolf Contest
{decl(T / 'CodeWReplay.lean', 'def chainSite ')}
namespace Ring
variable (r : Route)
{decl(SPLIT, 'def Consumes ')}
end Ring
end {NS}.Closure.Frontier.Replay""")


if __name__ == "__main__":
    emit()
