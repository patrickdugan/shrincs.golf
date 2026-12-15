import UpperWitness

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000

variable (h : Block → Answer) (p : Pos) (s : HTFields) (ctr top : Nat)

/-- A matching bottom layer with unchanged input roots. If the
reference search failed or selected another counter, either two
parent queries rejoin, or the word query can be refreshed without
changing the scan. In the latter case an unissued word forces a
leaf collision or an earlier opening. -/
theorem same_roots (r : Node × Node) {out : Node × Node}
    (a : AttemptAt h p 0 out) (hc : ctr < CR 0)
    (he : HT.layerM (M:=Id) h p s ctr top 0 r = some out)
    (hd : ∀ xs, (bottomScan h p r a.sib).2 ≠ some (ctr,xs)) :
    ∃ xs c, HT.decodeWord 0 (h (HT.wordBlock p 0 ctr r)) = some (xs,c) ∧
      ((∃ x, HT.joinLeaf s 0 c = some x ∧
        rejoins h (parents h p 0 s top xs x).2 (parents h p 0 a.t a.top a.ds a.sib).2) ∨
       (HT.joinLeaf s 0 c = some a.sib ∧
        (bottomScan h p r a.sib).1 ≤ ctr ∧
        (∀ g : Block → Answer, (∀ b, b ≠ HT.wordBlock p 0 ctr r → g b = h b) →
          bottomScan g p r a.sib = bottomScan h p r a.sib) ∧
        (collision h p 0 s xs a.u ∨ earlier h p 0 s xs a.u a.issued ∨ a.issued = some xs))) := by
  obtain ⟨xs,c,hw,hr⟩ := classify h p s ctr top r 0 a he
  refine ⟨xs,c,hw,?_⟩
  rcases hr with hr | ⟨hj,ha⟩
  · exact Or.inl hr
  have fresh := fun g => counter_fresh h g p r a.sib s ctr c xs hc hw hj (hd xs)
  exact Or.inr ⟨hj,(fresh h (fun _ _ => rfl)).1,fun g hg => (fresh g hg).2,ha⟩

/-- On changed input roots an arbitrary change at the verifier word
query preserves the entire bottom search on the reference roots. -/
theorem other_roots (g : Block → Answer) (r t : Node × Node) (sib : Node)
    (hc : ctr < CR 0) (hne : r ≠ t)
    (hg : ∀ b, b ≠ HT.wordBlock p 0 ctr r → g b = h b) :
    bottomScan g p t sib = bottomScan h p t sib := by
  have bound (f : Nat → Answer) (n i k : Nat) :
      (scan (sib.toNat % CT 0) f n i k).1 ≤ i+n := by
    induction n generalizing i k with
    | zero => simp [scan]
    | succ n ih =>
      rw [scan.eq_def]
      dsimp only
      split
      · exact Nat.le_trans (ih _ _) (by omega)
      split
      · simp
      split
      · simp
      · exact Nat.le_trans (ih _ _) (by omega)
  unfold bottomScan
  apply scan_congr
  intro j _ hj
  have hj' : j < CR 0 := by simpa using Nat.lt_of_lt_of_le hj (bound _ _ _ _)
  exact hg _ fun e => hne (word_pair p ctr hc hj' e.symm)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
