"""Check a counterM trace proof with Lean 4.33.1.

The default mode compiles the relevant declarations verbatim from their
pinned sources on top of VCVio.QueryImpl, ShrincsGolf.Parameters and
UpperReference. Pass --full when SkelSign and RedFts have been built to
check the same proof with those imports. Pass --emit to print the full
import version for use as a module. Set LEAN_PATH to the compiled modules.
"""

import argparse
from pathlib import Path
import re
import resource
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[3]
CANDIDATE = ROOT / "submission/ShrincsGolfCandidate"
SIGN = CANDIDATE / "Match/Tapered/SkelSign.lean"
SCHEME = CANDIDATE / "S2795/Scheme.lean"
SIM = ROOT / ".lake/packages/VCVio/VCVio/OracleComp/SimSemantics/SimulateQ.lean"
ORACLE = ROOT / "ShrincsGolf/Oracle.lean"
IMPORTS = """import UpperReference
import ShrincsGolfCandidate.Match.Tapered.SkelSign
import ShrincsGolfCandidate.S2795.RedFts
"""


def decl(path, start):
    """Select one exact declaration, with no body rewriting."""
    source = path.read_text()
    matches = list(re.finditer("^" + re.escape(start), source, re.M))
    if len(matches) != 1:
        raise ValueError(f"{start} occurs {len(matches)} times in {path}")
    return re.split(r"\n(?=\S|\n)", source[matches[0].start():], 1)[0]


def declarations():
    return f"""import UpperReference
import ShrincsGolf.Parameters
import VCVio.OracleComp.SimSemantics.QueryImpl.Basic

open OracleComp OracleSpec
universe u
{decl(SIM, "def simulateQ ")}
{decl(SIM, "def evalWithAnswerFn ")}

namespace ShrincsGolf
{decl(ORACLE, "abbrev Query ")}
{decl(ORACLE, "abbrev HashSpec ")}
{decl(ORACLE, "abbrev Hash ")}
end ShrincsGolf

open ShrincsGolf
namespace ShrincsGolfCandidate.S2795
{decl(CANDIDATE / "S2795/Params.lean", "abbrev SKIP_K ")}
namespace Scheme
{decl(SCHEME, "def hQuery ")}
{decl(SCHEME, "def searchSkipM ")}
end Scheme
namespace Red
{decl(CANDIDATE / "S2795/RedFts.lean", "def asked ")}
end Red
end ShrincsGolfCandidate.S2795

namespace ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2795.Scheme (searchSkipM)
open ShrincsGolfCandidate.S2795 (SKIP_K)
{decl(CANDIDATE / "Match/Tapered/Bind2Fts.lean", "def asQuery ")}
{decl(SIGN, "def hit ")}
{decl(SIGN, "def counterM ")}
end ShrincsGolfCandidate.Match.Tapered.Contest
"""


PROOF = r"""
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2795.Scheme (searchSkipM hQuery)
open ShrincsGolfCandidate.S2795.Red (asked)
open Contest (asQuery counterM hit)
set_option Elab.async false
set_option maxHeartbeats 400000

def observeCounter (h : Hash) (m : OracleComp HashSpec Outcome) : List Query × Outcome :=
  (asked h m, evalWithAnswerFn h m)

/-- The actual result and ordered list of counter queries, including
both failure exits. The first unread index is the length of this list. -/
theorem counter_trace (h : Hash) (p : Pos) (r : Node × Node) (sib : Node) :
    observeCounter h (counterM p sib r) =
      view (fun j => asQuery (HT.wordBlock p 0 j r)) 0
        (bottomScan (fun b => h (asQuery b)) p r sib) := by
  let inp := fun j => asQuery (HT.wordBlock p 0 j r)
  let t := sib.toNat % CT 0
  refine scan_trace inp (fun j => h (inp j)) t (fun j => hQuery (inp j))
    (searchSkipM inp (hit 0 t) (HT.validDigits 0)) (observeCounter h)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ (CR 0) 0 13
  · intro c k
    rw [searchSkipM]
  · intro n c k
    rw [searchSkipM.eq_def]
    dsimp only
    congr 1
    funext a
    rw [show hit 0 t a = candidate 0 t a by rfl]
    cases candidate 0 t a with
    | none => rfl
    | some xs => cases k <;> rfl

/-- Changing the verifier's word response preserves every counter
query and the final selection for a different reference pair. -/
theorem changed_counter_trace (h g : Hash) (p : Pos) (r t : Node × Node)
    (sib : Node) (ctr : Nat) (hc : ctr < CR 0) (hne : r ≠ t)
    (hg : ∀ q, q ≠ asQuery (HT.wordBlock p 0 ctr r) → g q = h q) :
    observeCounter g (counterM p sib t) = observeCounter h (counterM p sib t) := by
  rw [counter_trace,counter_trace,other_roots (fun b => h (asQuery b)) p ctr
    (fun b => g (asQuery b)) r t sib hc hne]
  exact fun b hb => hg _ fun e => hb (eq_of_heq (Sigma.mk.inj e).2)

/-- The unchanged-root case needs the search failure or discrepancy.
The premise concerns the actual OracleComp result. -/
theorem fresh_counter_trace (h g : Hash) (p : Pos) (r : Node × Node)
    (sib : Node) (s : HTFields) (ctr c : Nat) (xs : List Nat) (hc : ctr < CR 0)
    (hw : HT.decodeWord 0 (h (asQuery (HT.wordBlock p 0 ctr r))) = some (xs,c))
    (hj : HT.joinLeaf s 0 c = some sib)
    (hn : evalWithAnswerFn h (counterM p sib r) ≠ some (ctr,xs))
    (hg : ∀ q, q ≠ asQuery (HT.wordBlock p 0 ctr r) → g q = h q) :
    observeCounter g (counterM p sib r) = observeCounter h (counterM p sib r) := by
  change (observeCounter h (counterM p sib r)).2 ≠ _ at hn
  rw [counter_trace] at hn
  have ht := counter_fresh (fun b => h (asQuery b)) (fun b => g (asQuery b))
    p r sib s ctr c xs hc hw hj hn
    (fun b hb => hg _ fun e => hb (eq_of_heq (Sigma.mk.inj e).2))
  rw [counter_trace,counter_trace,ht.2]

#print axioms observeCounter
#print axioms counter_trace
#print axioms changed_counter_trace
#print axioms fresh_counter_trace
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    if args.emit:
        print(IMPORTS + PROOF)
        return
    mode = "full imports" if args.full else "extracted declarations"
    print("Checking", mode, flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "UpperCounterM.lean"
        path.write_text((IMPORTS if args.full else declarations()) + PROOF)
        result = subprocess.run(
            ["lean", "-j1", "-M3750", "-DautoImplicit=false", str(path)],
            capture_output=True, text=True,
        )
        print(result.stdout, end="")
        if result.stderr:
            print(result.stderr)
        result.check_returncode()
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        print("Peak KiB", usage.ru_maxrss, "swap count", usage.ru_nswap)
        if usage.ru_maxrss >= 3.8 * 1024**2 or usage.ru_nswap:
            raise RuntimeError("Resource limit exceeded")
        axioms = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
        total = len(axioms) + result.stdout.count("does not depend on any axioms")
        if total != PROOF.count("#print axioms"):
            raise RuntimeError("Incomplete audit")
        for names in axioms:
            if set(map(str.strip, names.split(","))) - {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError("Unexpected axioms " + names)


if __name__ == "__main__":
    main()
