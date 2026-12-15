import UpperSigner

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
open ShrincsGolf OracleComp Contest
open ShrincsGolfCandidate.S2769 (VT startOf)
open Contest.Wots (coeff verify_leaf treeNodes map_at)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

variable (h : Hash) (seed : Seed) (t : Top) (p : Pos)

/-- Dummy data for the unused coordinates of a packed verification.
No search result or equality of any lower pair is required. -/
def paddingLayer (i : Nat) : OpenLayer :=
  ⟨0,List.replicate (HT.pathLen p i - 1) 0,0,List.replicate (L i) 0⟩

theorem padding_fits (i : Nat) (hi : i < 4) : FitsLayer p i (paddingLayer p i) := by
  have hm : (0 : Node).toNat < merkleRadix := by decide +kernel
  have hc : (0 : Node).toNat < chainRadix := by decide +kernel
  refine ⟨?_,hm,List.length_replicate,?_,List.length_replicate,?_⟩
  · change 0 < R_nonce i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> decide
  · intro x hx
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
    exact hm
  · intro x hx
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
    exact hc

def topFields (i : Nat) : OpenLayer :=
  if i = 3 then comparisonLayer h seed p (fun _ => t.pair) 3 else paddingLayer p i

theorem top_fits (ok : TopOK h seed t) : FitsLayers p (topFields h seed t p) := by
  intro i hi
  unfold topFields
  split
  · subst i
    obtain ⟨ha,hb,hc,_⟩ := Contest.Path.honest_pair h p 3 (by decide) _ _ (ok.pair p)
    exact ⟨hb,Wots.node_in h seed p 3 _,ha,hc,Wots.openings_length _ _ _ _ _,
      Wots.openings_in _ _ _ _ _⟩
  · exact padding_fits p i hi

private def layerCompare (i : Nat) (hi : i < 4) (q : VT × VT)
    (o : Nat → OpenLayer) (f : FitsLayers p o)
    (ho : o i = comparisonLayer h seed p (fun _ => q) i)
    (good : ShrincsGolfCandidate.S2769.PairGood h (context p i (treeNodes h seed p i))
      (treeShape i) (ht i) q) :
    AttemptAt (fun b => h (asQuery b)) p i (nodes q) := by
  have hf := verify_leaf h p i (coeff h seed p i (HT.leaf p i))
    (comparisonDigits i) (comparison_valid hi) (packed p o) (fun _ hc => by
      rw [packed_cut f hi hc,ho]; rfl)
  have hs : (o i).sibling = (treeNodes h seed p i).getD (HT.leaf p i ^^^ 1) 0 := by
    rw [ho,treeNodes,map_at _ _ (Contest.Path.lane_spec p hi).2.2.1]
    rfl
  have hp := Contest.Path.path_fwd h p o f i hi _ q good
    (by rw [ho]; rfl) (by rw [ho]; rfl) hs
    (comparisonDigits i) (hf.trans (Wots.self_node h seed p i hi).symm)
  exact fromPath (Contest.run h) p i
    (startOf (coeff h seed p i (HT.leaf p i)) (HT.leaf p i))
    (packed p o) (Contest.Path.topValue o) (comparisonDigits i) (nodes q)
    (o i).sibling none (fun _ hn => by cases hn) hf hp

def topAttempt (ok : TopOK h seed t) :
    AttemptAt (fun b => h (asQuery b)) p 3 (nodes t.pair) :=
  layerCompare h seed p 3 (by decide) t.pair _ (top_fits h seed t p ok) rfl (ok.pair p)

/-- The comparison is against no disclosed top word. To price the
earlier-opening branch separately, one still needs to establish that
the transcript did not already disclose an opening at that site. -/
theorem top_only (ht : evalWithAnswerFn h (makeTopM seed) = some t)
    (s : HTFields) (ctr top : Nat) (start : Node × Node)
    (he : evalWithAnswerFn h (HT.levelsM ask (rootPK h t) p s ctr top [0,1,2,3] start) = true) :
    let H := fun b => h (asQuery b)
    let a := topAttempt h seed t p (top_ok h seed ht)
    (∃ v, Reached H p s ctr top start 4 v ∧ rootQuery v ≠ rootQuery (nodes t.pair) ∧
      HT.rootM (M:=Id) H v = HT.rootM (M:=Id) H (nodes t.pair)) ∨
    (∃ v, Reached H p s ctr top start 3 v ∧
      ∃ xs c, HT.decodeWord 3 (H (HT.wordBlock p 3 ctr v)) = some (xs,c) ∧
        ((∃ x, HT.joinLeaf s 3 c = some x ∧
          rejoins H (parents H p 3 s top xs x).2 (parents H p 3 a.t a.top a.ds a.sib).2) ∨
         (HT.joinLeaf s 3 c = some a.sib ∧
          (collision H p 3 s xs a.u ∨ earlier H p 3 s xs a.u none)))) := by
  let u := Contest.run h
  let H := tableOf u
  change u.out (HT.levelsM ask (u.out (HT.rootM ask (nodes t.pair))) p s ctr top
    [0,1,2,3] start) = true at he
  rw [out_levels,out_root] at he
  obtain ⟨x,h0,hx⟩ := peel H p s ctr top _ _ _ _ he
  obtain ⟨y,h1,hy⟩ := peel H p s ctr top _ _ _ _ hx
  obtain ⟨z,h2,hz⟩ := peel H p s ctr top _ _ _ _ hy
  obtain ⟨r,h3,hr⟩ := peel H p s ctr top _ _ _ _ hz
  have b : Reached H p s ctr top start 0 start := .base
  have b1 := Reached.next (by decide : 0 < 4) b h0
  have b2 := Reached.next (by decide : 1 < 4) b1 h1
  have b3 := Reached.next (by decide : 2 < 4) b2 h2
  by_cases e : r = nodes t.pair
  · subst r
    let a := topAttempt h seed t p (top_ok h seed ht)
    obtain ⟨xs,c,hw,hh⟩ := classify H p s ctr top z 3 a h3
    have ha : a.issued = none := rfl
    rw [ha] at hh
    exact Or.inr ⟨z,b3,xs,c,hw,hh.imp_right fun h' =>
      ⟨h'.1,h'.2.imp_right fun e' => e'.resolve_right (by simp)⟩⟩
  simp only [HT.levelsM, Bind.bind, Pure.pure] at hr
  exact Or.inl ⟨r,.next (by decide : 3 < 4) b3 h3,fun eq => e (root_inj eq),eq_of_beq hr⟩

#print axioms topAttempt
#print axioms top_only
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
