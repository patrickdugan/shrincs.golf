import UpperSigner
import UpperCounterM

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 (VT PairGood)
open Contest (asQuery ask counterM nodes context treeShape)
open Contest.Wots (treeNodes node)
set_option Elab.async false
set_option maxHeartbeats 450000

variable (h : Hash) (seed : Seed) (p : Pos) (pairs : Nat → VT × VT)
    (good : ∀ i, i < 4 → PairGood h (context p i (treeNodes h seed p i))
      (treeShape i) (ht i) (pairs i))

/-- On an unissued attempt, an accepted verification has a differing
root query or a reachable layer with a parent collision, a leaf/chain
collision or a strictly earlier opening. At layer zero, when the scan
did not select the verifier's counter and digit vector, agreement of
the sibling also gives invariance of the full counter transcript. -/
theorem unissued_levels (s : HTFields) (ctr top : Nat) (start : Node × Node)
    (hc : ctr < CR 0)
    (he : evalWithAnswerFn h (HT.levelsM ask (evalWithAnswerFn h
      (HT.rootM ask (nodes (pairs 3)))) p s ctr top [0,1,2,3] start) = true) :
    let H := fun b => h (asQuery b)
    (∃ v, Reached H p s ctr top start 4 v ∧ rootQuery v ≠ rootQuery (nodes (pairs 3)) ∧
      HT.rootM (M:=Id) H v = HT.rootM (M:=Id) H (nodes (pairs 3))) ∨
    (∃ i, ∃ hi : i < 4, ∃ v, Reached H p s ctr top start i v ∧
      (0 < i → ∀ j < CR 0, HT.wordBlock p i ctr v ≠ HT.wordBlock p i j (nodes (pairs (i-1)))) ∧
      let a := unissuedAttempt h seed p pairs good i hi
      ∃ xs c, HT.decodeWord i (H (HT.wordBlock p i ctr v)) = some (xs,c) ∧
        ((∃ x, HT.joinLeaf s i c = some x ∧
          rejoins H (parents H p i s top xs x).2 (parents H p i a.t a.top a.ds a.sib).2) ∨
         (HT.joinLeaf s i c = some a.sib ∧
          (collision H p i s xs a.u ∨ earlier H p i s xs a.u none) ∧
          (i = 0 → evalWithAnswerFn h (counterM p a.sib v) ≠ some (ctr,xs) →
            ∀ g : Hash, (∀ q, q ≠ asQuery (HT.wordBlock p 0 ctr v) → g q = h q) →
              observeCounter g (counterM p a.sib v) = observeCounter h (counterM p a.sib v))))) := by
  let u := Contest.run h
  change u.out (HT.levelsM ask (u.out (HT.rootM ask (nodes (pairs 3))))
    p s ctr top [0,1,2,3] start) = true at he
  rw [out_levels,out_root] at he
  -- No reference bottom message is needed. Compare all four outputs
  -- and always allow the boundary to reach the zero layer.
  obtain ⟨other,ho⟩ : ∃ r : Node × Node, start ≠ r := by
    by_cases hz : start = (0,0)
    · exact ⟨(1,0), by rw [hz]; decide⟩
    · exact ⟨(0,0),hz⟩
  let ref : Nat → Node × Node
    | 0 => other
    | n+1 => nodes (pairs n)
  rcases boundary (tableOf u) p s ctr top start ref he ho with hr|⟨i,hi,v,hv,hn,_,hl⟩
  · exact Or.inl hr
  right
  refine ⟨i,hi,v,hv,?_,?_⟩
  · intro hpos j hj e
    apply hn
    cases i with
    | zero => omega
    | succ i => exact word_pair p ctr hc hj e
  have out : HT.layerM (M:=Id) (tableOf u) p s ctr top i v = some (nodes (pairs i)) := hl
  obtain ⟨xs,c,hw,hx⟩ := classify (tableOf u) p s ctr top v i
    (unissuedAttempt h seed p pairs good i hi) out
  refine ⟨xs,c,hw,?_⟩
  rcases hx with hx|⟨hj,hrest⟩
  · exact Or.inl hx
  refine Or.inr ⟨hj,?_,?_⟩
  · rw [(unissued_fields h seed p pairs good i hi).1] at hrest
    exact hrest.imp_right fun e => e.resolve_right (by simp)
  · rintro rfl hmiss g hg
    exact fresh_counter_trace h g p v _ s ctr c xs hc hw hj hmiss hg

#print axioms unissued_levels
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
