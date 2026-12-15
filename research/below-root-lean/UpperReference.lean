import UpperRun

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 180000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024

variable {M : Type → Type} [Monad M] {ask : Block → M Answer} (u : Run ask)
  (p : Pos) (l : Nat) (seed : Nat → Node)

/-- With u = Contest.run h and seed = startOf co (HT.leaf p l),
the list fields reduce to Wots.lowEnds and the three tail endpoints
used by Wots.finalNode. There is no endpoint agreement hypothesis. -/
def fromStarts : Reference (tableOf u) p l :=
  let fs := (List.range (L l-3)).map fun c =>
    u.out (HT.walkM ask p l c [] (w l-1) 0 (seed c))
  let ts := (List.range' (L l-3) 3).map fun c =>
    u.out (HT.walkM ask p l c fs (w l-1) 0 (seed c))
  { seed := seed
    fs := fs
    ts := ts
    first := by
      intro i hi
      have h : i < fs.length := by simpa [fs] using hi
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
      unfold fs
      rw [List.getElem_map,List.getElem_range,out_walk]
      rfl
    last := by
      intro j hj
      have h : j < ts.length := by simpa [ts] using hj
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
      unfold ts
      rw [List.getElem_map,List.getElem_range',Nat.one_mul,out_walk]
      rfl }

variable (t : HTFields) (top : Nat) (ds : List Nat) (out : Node × Node)

/-- A reference path with any disclosure status. If a later layer
failed after the present layer succeeded, use issued = none even
though ds is the internal word used to build the path. -/
def fromPath (sib : Node) (issued : Option (List Nat))
    (hv : ∀ xs, issued = some xs → HT.validDigits l xs = true)
    (hf : u.out (HT.leafM ask p t l ds) =
      Reference.node (tableOf u) p l (fromStarts u p l seed))
    (hp : u.out (HT.pathM ask p t l top ds sib) = out) :
    AttemptAt (tableOf u) p l out where
  t := t
  top := top
  ds := ds
  sib := sib
  u := fromStarts u p l seed
  issued := issued
  valid := hv
  leaf := (out_leaf u p t l ds).symm.trans hf
  path := (out_path u p t l top ds sib).symm.trans hp

/-- The hypotheses are the word, leaf, and checked-layer equations
in LayerWitness.check. The decoded sibling is recovered from them.
The output pair can then be used directly in UpperWitness.changed. -/
def fromChecked (ctr : Nat) (r : Node × Node) (c : Nat)
    (hw : HT.decodeWord l (tableOf u (HT.wordBlock p l ctr r)) = some (ds,c))
    (hf : u.out (HT.leafM ask p t l ds) =
      Reference.node (tableOf u) p l (fromStarts u p l seed))
    (he : u.out (HT.layerM ask p t ctr top l r) = some out) :
    AttemptAt (tableOf u) p l out := by
  refine fromPath u p l seed t top ds out ((HT.joinLeaf t l c).getD 0) (some ds) ?_ hf ?_
  · rintro xs e
    cases e
    exact (decoded hw).1
  rw [out_path]
  rw [out_layer] at he
  obtain ⟨ys,d,x,hy,hj,hp⟩ := read_layer (tableOf u) p l t ctr top r he
  rw [hw] at hy
  cases hy
  rw [hj]
  exact hp

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
