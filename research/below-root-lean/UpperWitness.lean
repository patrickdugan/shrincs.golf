import UpperLevels
import UpperFresh

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 500000
set_option maxRecDepth 6000

variable (h : Block → Answer) (p : Pos)

/-- Data needed from a reference attempt. A failed attempt supplies
no issued word. The path to the root can still be compared. -/
structure AttemptAt (i : Nat) (out : Node × Node) where
  t : HTFields
  top : Nat
  ds : List Nat
  sib : Node
  u : Reference h p i
  issued : Option (List Nat)
  valid : ∀ xs, issued = some xs → HT.validDigits i xs = true
  leaf : HT.leafM (M:=Id) h p t i ds = Reference.node h p i u
  path : HT.pathM (M:=Id) h p t i top ds sib = out

variable (s : HTFields) (ctr top : Nat)

/-- The last branch is exactly the word-and-sibling test on the
reference's issued word. It is absent for an unissued attempt. -/
def evidence (r : Node × Node) (i : Nat) {out : Node × Node}
    (a : AttemptAt h p i out) :=
  ∃ xs c, HT.decodeWord i (h (HT.wordBlock p i ctr r)) = some (xs,c) ∧
    ((∃ x, HT.joinLeaf s i c = some x ∧
      rejoins h (parents h p i s top xs x).2 (parents h p i a.t a.top a.ds a.sib).2) ∨
     (HT.joinLeaf s i c = some a.sib ∧
       (collision h p i s xs a.u ∨ earlier h p i s xs a.u a.issued ∨ a.issued = some xs)))

theorem classify (r : Node × Node) (i : Nat) {out : Node × Node}
    (a : AttemptAt h p i out) (he : HT.layerM (M:=Id) h p s ctr top i r = some out) :
    evidence h p s ctr top r i a := by
  obtain ⟨xs,c,x,hw,hj,hr⟩ :=
    layer_match h p i s ctr top r a.t a.top a.ds a.sib a.u a.issued a.valid a.leaf
      (he.trans (congrArg some a.path.symm))
  refine ⟨xs,c,hw,?_⟩
  rcases hr with hr | ⟨_,hx,_,_,_,_,hd⟩
  · exact Or.inl ⟨x,hj,hr⟩
  refine Or.inr ⟨hj.trans (congrArg some hx),?_⟩
  rcases hd with hd | hd | hd
  · exact Or.inr (Or.inr hd)
  · exact Or.inl hd
  · exact Or.inr (Or.inl hd)

theorem word_pair {r t : Node × Node} {i j : Nat}
    (hc : ctr < CR 0) (hj : j < CR 0)
    (he : HT.wordBlock p i ctr r = HT.wordBlock p i j t) : r = t := by
  by_cases hi : i = 0
  · subst i
    have e := congrArg BitVec.toNat he
    simp only [HT.wordBlock,if_true,HT.block,BitVec.toNat_ofNat] at e
    simp only [CR] at hc hj
    have heq : ctr = j := by omega
    subst j
    exact word_inj p he
  simp only [HT.wordBlock,if_neg hi] at he
  exact Prod.ext (lanes he).1 (lanes he).2.1

/-- A changed initial pair forces a root collision or evidence on a
reachable layer whose word input is distinct for *every* valid reference
counter, including all counters of a failed bottom search. -/
theorem changed (start : Node × Node) (ref : Nat → Node × Node)
    (attempts : ∀ i, i < 4 → AttemptAt h p i (ref (i+1)))
    (he : HT.levelsM (M:=Id) h (HT.rootM (M:=Id) h (ref 4)) p s ctr top [0,1,2,3] start = true)
    (hne : start ≠ ref 0) (hc : ctr < CR 0) :
    (∃ r, Reached h p s ctr top start 4 r ∧ rootQuery r ≠ rootQuery (ref 4) ∧
      HT.rootM (M:=Id) h r = HT.rootM (M:=Id) h (ref 4)) ∨
    (∃ i, ∃ hi : i < 4, ∃ r, Reached h p s ctr top start i r ∧
      (∀ j < CR 0, HT.wordBlock p i ctr r ≠ HT.wordBlock p i j (ref i)) ∧
      evidence h p s ctr top r i (attempts i hi)) := by
  rcases boundary h p s ctr top start ref he hne with hc|⟨i,hi,r,hr,hn,_,hl⟩
  · exact Or.inl hc
  refine Or.inr ⟨i,hi,r,hr,?_,classify h p s ctr top r i (attempts i hi) hl⟩
  intro j hj e
  exact hn (word_pair p ctr hc hj e)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
