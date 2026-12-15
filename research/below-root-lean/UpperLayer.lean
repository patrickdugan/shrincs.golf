import UpperAttempt
import UpperParents
import UpperCounter

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024

variable (h : Block → Answer) (p : Pos) (l : Nat) (s : HTFields)
  (ctr top : Nat) (roots : Node × Node)

theorem read_layer {out : Node × Node}
    (he : HT.layerM (M:=Id) h p s ctr top l roots = some out) :
    ∃ xs c sib, HT.decodeWord l (h (HT.wordBlock p l ctr roots)) = some (xs,c) ∧
      HT.joinLeaf s l c = some sib ∧ HT.pathM (M:=Id) h p s l top xs sib = out := by
  simp only [HT.layerM,Bind.bind,Pure.pure] at he
  split at he <;> try contradiction
  split at he <;> try contradiction
  exact ⟨_,_,_,by assumption,by assumption,Option.some.inj he⟩

/-- For l > 0 the word has no counter component. An accepted word
different from the one issued for these targets requires different
input roots, and changes the actual word query. -/
theorem above {other : Node × Node} {xs ys : List Nat} {sib : Node} {c : Nat}
    (hl : l ≠ 0)
    (hw : HT.decodeWord l (h (HT.wordBlock p l ctr roots)) = some (xs,c))
    (hj : HT.joinLeaf s l c = some sib)
    (hy : candidate l (sib.toNat % CT l) (h (HT.wordBlock p l 0 other)) = some ys)
    (hne : xs ≠ ys) :
    roots ≠ other ∧ HT.wordBlock p l ctr roots ≠ HT.wordBlock p l 0 other := by
  have hn : HT.wordBlock p l ctr roots ≠ HT.wordBlock p l 0 other := by
    intro e
    have ha := (accepts hw hj).1
    rw [e,hy] at ha
    exact hne (Option.some.inj ha.symm)
  exact ⟨fun e => hn (by simp only [HT.wordBlock,if_neg hl,e]),hn⟩

def searchAgreement (sib : Node) (xs : List Nat) :=
  let t := sib.toNat % CT l
  if l = 0 then
    let f := fun j => h (HT.wordBlock p 0 j roots)
    let r := scan t f (CR 0) 0 13
    r.2 = some (ctr,xs) ∨
      (r.1 ≤ ctr ∧ ∀ g, (∀ j < ctr, g j = f j) → scan t g (CR 0) 0 13 = r)
  else candidate l t (h (HT.wordBlock p l 0 roots)) = some xs

theorem search_match {xs : List Nat} {sib : Node} {c : Nat}
    (hw : HT.decodeWord l (h (HT.wordBlock p l ctr roots)) = some (xs,c))
    (hj : HT.joinLeaf s l c = some sib) :
    searchAgreement h p l ctr roots sib xs := by
  unfold searchAgreement
  dsimp only
  split
  · subst l
    by_cases ha : (scan (sib.toNat % CT 0) (fun j => h (HT.wordBlock p 0 j roots)) (CR 0) 0 13).2 = some (ctr,xs)
    · exact Or.inl ha
    exact Or.inr (outside_search h p roots sib s ctr c xs hw hj ha)
  · rename_i hl
    simpa only [HT.wordBlock,if_neg hl] using (accepts hw hj).1

/-- An accepted layer whose output matches a reference path. The
reference path fields can differ, including the nonce and top carry.
The failed case uses issued = none. The scan statement refers to the
input roots of this evaluated layer. -/
theorem layer_match (t : HTFields) (b : Nat) (ys : List Nat) (y : Node)
    (u : Reference h p l) (issued : Option (List Nat))
    (hv : ∀ ds, issued = some ds → HT.validDigits l ds = true)
    (ht : HT.leafM (M:=Id) h p t l ys = Reference.node h p l u)
    (he : HT.layerM (M:=Id) h p s ctr top l roots =
      some (HT.pathM (M:=Id) h p t l b ys y)) :
    ∃ xs c x, HT.decodeWord l (h (HT.wordBlock p l ctr roots)) = some (xs,c) ∧
      HT.joinLeaf s l c = some x ∧
      (rejoins h (parents h p l s top xs x).2 (parents h p l t b ys y).2 ∨
       (HT.nonce s l = HT.nonce t l ∧ x = y ∧
        parents h p l s top xs x = parents h p l t b ys y ∧
        y.toNat % CT l = c ∧ y.toNat / CT l = HT.rem0 s l ∧
        searchAgreement h p l ctr roots y xs ∧
        (issued = some xs ∨ collision h p l s xs u ∨ earlier h p l s xs u issued))) := by
  obtain ⟨xs,c,x,hw,hj,hp⟩ := read_layer h p l s ctr top roots he
  refine ⟨xs,c,x,hw,hj,?_⟩
  rcases path_match h p l s t top b xs ys x y hp with ⟨hn,hx,hvfy,hps⟩ | hr
  · subst x
    obtain ⟨hc,ha⟩ := joined hw hj
    exact Or.inr ⟨hn,rfl,hps,hc,ha,search_match h p l s ctr roots hw hj,
      attempt h p l s xs u issued hw hv (hvfy.trans ht)⟩
  exact Or.inl hr

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
