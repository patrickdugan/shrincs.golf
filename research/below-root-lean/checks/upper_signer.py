"""Check the connection from LayerWitness to the four-level theorem.

The default mode compiles the relevant project declarations from the
pinned sources with the one lane_ok enumeration split over its four
layers to bound kernel memory. The remaining proofs are unchanged.
Use --emit for the Lean module importing SkelSign or --full to check
against the built import. Set LEAN_PATH to the compiled dependencies.
"""

import argparse
import os
from pathlib import Path
import re
import resource
import subprocess
import tempfile

from upper_counter import CANDIDATE, SCHEME, SIGN, SIM, ORACLE, decl, declarations


SEARCH = CANDIDATE / 'Match/SkelSearch.lean'
BIND = CANDIDATE / 'Match/Tapered/Bind2Fts.lean'

def part(path, start, end):
    text = path.read_text()
    left = text.index('\n'+start)+1
    return text[left:text.index('\n'+end, left)]

def source():
    return 'import Mathlib.Data.List.GetD\n' + declarations() + f"""
set_option Elab.async false
section
variable {{α β : Type u}}
section
variable {{ι}} {{spec : OracleSpec ι}} {{r : Type u → Type*}}
    [Monad r] (impl : QueryImpl spec r)
{decl(SIM, 'lemma simulateQ_bind ')}
end
@[simp] {decl(SIM, 'theorem evalWithAnswerFn_pure ')}
@[simp] {decl(SIM, 'theorem evalWithAnswerFn_bind ')}
end

namespace ShrincsGolf
{decl(ORACLE, 'def Query.blocks ')}
end ShrincsGolf
namespace ShrincsGolfCandidate.S2795
{decl(CANDIDATE/'S2795/Params.lean', 'abbrev Node ')}
{decl(CANDIDATE/'S2795/Starts.lean', 'def joinAns ')}
namespace Scheme
{part(SCHEME,'def compBlocks ','/-! ### Repeated nodes')}
{decl(SCHEME, 'def seqM ')}
{decl(SCHEME, 'theorem eval_seqM ')}
{decl(SCHEME, 'def order ')}
end Scheme
end ShrincsGolfCandidate.S2795

namespace ShrincsGolfCandidate.S2769
export ShrincsGolfCandidate.S2795 (Node SKIP_K)
{decl(SEARCH,'def htN ')}
{decl(SEARCH,'abbrev L_MAX ')}
{part(SEARCH,'abbrev HI_A ','namespace Tr')}
{part(SEARCH,'inductive VT','/-- What the lazy phase knows')}
{part(SEARCH,'def VT.Good ','end ShrincsGolfCandidate.S2769')}
end ShrincsGolfCandidate.S2769

namespace ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_pure compBlocks_bind compBlocks_hQuery seqM)
open ShrincsGolfCandidate.S2795 (joinAns)
open ShrincsGolfCandidate.S2769 (Tr VT Ctx grpLeaves grpCalls grpCoefs nGrps coefsOf startOf merkleNodeOf)
{decl(BIND,'def ask ')}
{decl(BIND,'def run ')}
{decl(SIGN,'def shape ')}
{decl(SIGN,'def treeShape ')}
{part(SIGN,'def leafAt ','def up ')}
{part(SIGN,'def atLeaf ','def makeTopM ')}
{decl(SIGN,'def nodes ')}
{part(SIGN,'def topPath ','def topTarget ')}
{decl(SIGN,'def siblingM ')}
{decl(SIGN,'structure OpenLayer ')}
{part(SIGN,'def openTopM ','def packFts ')}
{part(SIGN,'def streamOf ','/-- The sibling and its PRF coefficients')}
{part(SIGN,'def DigitsLt ','theorem chain_cost ')}
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] leavesM treeShape
{part(SIGN,'section Stream','end LayerVerification')}
end LayerVerification
end ShrincsGolfCandidate.Match.Tapered.Contest
"""

NAMESPACE = "ShrincsGolfCandidate.Match.Tapered.Contest"


def parts():
    head, rest = source().split('private def lane ')
    lane, tail = rest.split('theorem leaf_lt ')
    yield "Head", head + f"end Path\nend {NAMESPACE}\n"
    definition = lane.split('set_option maxRecDepth')[0]
    checks = "\n".join(f"""theorem lane{i} : ∀ x : Fin (N {i}), lane {i} x := by
  simp only [lane]
  decide +kernel
""" for i in range(4))
    yield "Lane", f"""import Head
namespace {NAMESPACE}.Path
def lane {definition}
set_option maxRecDepth 100000
{checks}
theorem lane_ok : ∀ l : Fin 4, ∀ x : Fin (N l), lane l x := by
  intro l
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl|rfl|rfl|rfl
  · exact lane0
  · exact lane1
  · exact lane2
  · exact lane3
end {NAMESPACE}.Path
"""
    yield "SignerSlice", f"""import Lane
namespace {NAMESPACE}
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_pure compBlocks_bind compBlocks_hQuery seqM evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795 (joinAns)
open ShrincsGolfCandidate.S2769 (Tr VT Ctx grpLeaves grpCalls grpCoefs nGrps coefsOf startOf merkleNodeOf)
set_option Elab.async false
{decl(SIGN,'theorem parent_eq ')}
attribute [local irreducible] leavesM treeShape
namespace Path
open HT (leaf shallow skip pathLen index)
theorem leaf_lt {tail}"""


IMPORTS = """import UpperReference
import ShrincsGolfCandidate.Match.Tapered.SkelSign
"""

PROOF = r"""
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 (VT startOf)
open Contest (asQuery ask LayerWitness OpenLayer FitsLayers packed packed_cut packed_header nodes)
open Contest.Wots (coeff verify_leaf treeNodes map_at)
set_option Elab.async false
set_option maxHeartbeats 350000

variable {h : Hash} {seed : Seed} {p : Pos} {l ctr : Nat} {msg : Node × Node}
  {ds : List Nat} {o : Nat → OpenLayer} {q : VT × VT}

/-- Use the genuine packed cuts and the signer's polynomial starts.
An internal layer can succeed in an attempt which later fails.
In that case no digit vector from this attempt has been issued. -/
def signedAttempt (w : LayerWitness h seed p l ctr msg ds (o l) q)
    (hl : l < 4) (f : FitsLayers p o) (sent : Bool) :
    AttemptAt (fun b => h (asQuery b)) p l (nodes q) := by
  have hc (c : Nat) (hi : c < L l) :=
    (packed_cut f hl hi).trans (congrArg (fun xs => List.getD xs c (0 : Node)) w.cuts)
  have hf := verify_leaf h p l _ ds w.valid (packed p o) hc
  have hp := w.check (o:=o) hl f
  have hw := w.word
  rw [← w.sibling] at hw
  simp only [HT.layerM,evalWithAnswerFn_bind,ask,
    ShrincsGolfCandidate.S2795.Scheme.evalWithAnswerFn_hQuery,hw,
    (packed_header f hl).2,evalWithAnswerFn_pure,Option.some.injEq] at hp
  refine fromPath (Contest.run h) p l (startOf (coeff h seed p l (HT.leaf p l)) (HT.leaf p l))
    (packed p o) (Contest.Path.topValue o) ds (nodes q) (o l).sibling
    (if sent then some ds else none) ?_ hf hp
  intro ys hy
  cases sent <;> simp at hy
  exact hy ▸ w.valid

theorem signedAttempt_fields (w : LayerWitness h seed p l ctr msg ds (o l) q)
    (hl : l < 4) (f : FitsLayers p o) (sent : Bool) :
    let a := signedAttempt w hl f sent
    a.sib = (o l).sibling ∧ a.issued = (if sent then some ds else none) ∧
    a.u.seed = startOf (coeff h seed p l (HT.leaf p l)) (HT.leaf p l) :=
  ⟨rfl,rfl,rfl⟩

#print axioms signedAttempt
#print axioms signedAttempt_fields
/-- A family of four signed layers supplies the entire reference for
the pointwise discrepancy theorem. The digest and the packed fields
of the verifying signature can differ from those issued. -/
theorem signed_levels (pairs : Nat → VT × VT) (words : Nat → List Nat)
    (r : Node × Node) (f : FitsLayers p o)
    (w : ∀ i, i < 4 → LayerWitness h seed p i ctr
      (if i = 0 then r else nodes (pairs (i-1))) (words i) (o i) (pairs i))
    (s : HTFields) (k top : Nat) (start : Node × Node)
    (he : evalWithAnswerFn h (HT.levelsM ask (evalWithAnswerFn h
      (HT.rootM ask (nodes (pairs 3)))) p s k top [0,1,2,3] start) = true)
    (hne : start ≠ r) (hc : k < CR 0) :
    let H := fun b => h (asQuery b)
    (∃ v, Reached H p s k top start 4 v ∧ rootQuery v ≠ rootQuery (nodes (pairs 3)) ∧
      HT.rootM (M:=Id) H v = HT.rootM (M:=Id) H (nodes (pairs 3))) ∨
    (∃ i, ∃ hi : i < 4, ∃ v, Reached H p s k top start i v ∧
      (∀ j < CR 0, HT.wordBlock p i k v ≠ HT.wordBlock p i j
        (if i = 0 then r else nodes (pairs (i-1)))) ∧
      evidence H p s k top v i (signedAttempt (w i hi) hi f true)) := by
  let u := Contest.run h
  let ref : Nat → Node × Node
    | 0 => r
    | n+1 => nodes (pairs n)
  let attempts : ∀ i, i < 4 → AttemptAt (tableOf u) p i (ref (i+1)) :=
    fun i hi => signedAttempt (w i hi) hi f true
  change u.out (HT.levelsM ask (u.out (HT.rootM ask (nodes (pairs 3))))
    p s k top [0,1,2,3] start) = true at he
  rw [out_levels,out_root] at he
  rcases changed (tableOf u) p s k top start ref attempts he hne hc with
    hr|⟨i,hi,v,hv,hq,hb⟩
  · exact Or.inl hr
  refine Or.inr ⟨i,hi,v,hv,?_,hb⟩
  cases i with
  | zero => exact hq
  | succ i => simpa only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using hq

#print axioms signed_levels

/-- Internal comparison words only. No hash response or successful
counter search is required to obtain them. -/
def comparisonDigits : Nat → List Nat
  | 0 => 37 :: List.replicate 19 25
  | 1 => 19 :: List.replicate 21 18
  | 2 => List.replicate 21 21
  | _ => 19 :: List.replicate 21 18

theorem comparison_valid {i : Nat} (hi : i < 4) :
    HT.validDigits i (comparisonDigits i) = true := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    decide +kernel

open ShrincsGolfCandidate.S2769 (PairGood)
open Contest (context treeShape topPath)
open Contest.Wots (node openings)

variable (h₀ : Hash) (seed₀ : Seed) (p₀ : Pos) (pairs₀ : Nat → VT × VT)

def comparisonLayer (i : Nat) : OpenLayer :=
  ⟨node h₀ seed₀ p₀ i (HT.leaf p₀ i ^^^ 1), (topPath p₀ i (pairs₀ i)).1,
   (topPath p₀ i (pairs₀ i)).2,
   openings h₀ p₀ i (coeff h₀ seed₀ p₀ i (HT.leaf p₀ i)) (comparisonDigits i)⟩

variable (good : ∀ i, i < 4 → PairGood h₀ (context p₀ i (treeNodes h₀ seed₀ p₀ i))
    (treeShape i) (ht i) (pairs₀ i))

include good in
theorem comparison_fits : FitsLayers p₀ (comparisonLayer h₀ seed₀ p₀ pairs₀) := by
  intro i hi
  obtain ⟨ha,hb,hc,_⟩ := Contest.Path.honest_pair h₀ p₀ i hi _ _ (good i hi)
  exact ⟨hb,Contest.Wots.node_in h₀ seed₀ p₀ i _,ha,hc,
    Contest.Wots.openings_length _ _ _ _ _,Contest.Wots.openings_in _ _ _ _ _⟩

/-- For a family of good tree pairs we can compare against every layer
even when the signing attempt stopped before it decoded the first word. -/
def unissuedAttempt (i : Nat) (hi : i < 4) :
    AttemptAt (fun b => h₀ (asQuery b)) p₀ i (nodes (pairs₀ i)) := by
  let o := comparisonLayer h₀ seed₀ p₀ pairs₀
  have f := comparison_fits h₀ seed₀ p₀ pairs₀ good
  have hf := verify_leaf h₀ p₀ i (coeff h₀ seed₀ p₀ i (HT.leaf p₀ i))
    (comparisonDigits i) (comparison_valid hi) (packed p₀ o) (fun _ hc => packed_cut f hi hc)
  have hs : (o i).sibling = (treeNodes h₀ seed₀ p₀ i).getD (HT.leaf p₀ i ^^^ 1) 0 := by
    rw [treeNodes,map_at _ _ (Contest.Path.lane_spec p₀ hi).2.2.1]
    rfl
  have hp := Contest.Path.path_fwd h₀ p₀ o f i hi _ _ (good i hi) rfl rfl hs
    (comparisonDigits i) (hf.trans (Contest.Wots.self_node h₀ seed₀ p₀ i hi).symm)
  exact fromPath (Contest.run h₀) p₀ i
    (startOf (coeff h₀ seed₀ p₀ i (HT.leaf p₀ i)) (HT.leaf p₀ i))
    (packed p₀ o) (Contest.Path.topValue o) (comparisonDigits i) (nodes (pairs₀ i))
    (o i).sibling none (fun _ hn => by cases hn) hf hp

theorem unissued_fields (i : Nat) (hi : i < 4) :
    let a := unissuedAttempt h₀ seed₀ p₀ pairs₀ good i hi
    a.issued = none ∧ a.sib = node h₀ seed₀ p₀ i (HT.leaf p₀ i ^^^ 1) ∧
      a.u.seed = startOf (coeff h₀ seed₀ p₀ i (HT.leaf p₀ i)) (HT.leaf p₀ i) :=
  ⟨rfl,rfl,rfl⟩

#print axioms comparison_valid
#print axioms comparison_fits
#print axioms unissuedAttempt
#print axioms unissued_fields

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
"""


def check(directory, name, source):
    (directory / f"{name}.lean").write_text(source)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(directory), env.get("LEAN_PATH", "")])
    result = subprocess.run(
        ["lean", "-j1", "-M3750", "-DautoImplicit=false",
         "-o", f"{name}.olean", f"{name}.lean"],
        cwd=directory, env=env, capture_output=True, text=True,
    )
    print(result.stdout, end="")
    if result.stderr:
        print(result.stderr)
    result.check_returncode()
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    print(name, "peak so far KiB", usage.ru_maxrss, "swap count", usage.ru_nswap, flush=True)
    if usage.ru_maxrss >= 3.8 * 1024**2 or usage.ru_nswap:
        raise RuntimeError("Resource limit exceeded")
    return result.stdout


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
        directory = Path(tmp)
        imports = IMPORTS
        if not args.full:
            for name, text in parts():
                check(directory, name, text)
            imports = "import SignerSlice\n"
        output = check(directory, "UpperSigner", imports + PROOF)
        axioms = re.findall(r"depends on axioms: \[([^\]]*)\]", output)
        total = len(axioms) + output.count("does not depend on any axioms")
        if total != PROOF.count("#print axioms"):
            raise RuntimeError("Incomplete audit")
        for names in axioms:
            if set(map(str.strip, names.split(","))) - {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError("Unexpected axioms " + names)


if __name__ == "__main__":
    main()
