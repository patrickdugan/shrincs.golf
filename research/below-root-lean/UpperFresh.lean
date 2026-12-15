import UpperCounter

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024

theorem counter_inj (p : Pos) (roots : Node × Node) {j k : Nat}
    (hj : j < CR 0) (hk : k < CR 0)
    (he : HT.wordBlock p 0 j roots = HT.wordBlock p 0 k roots) : j = k := by
  have h := congrArg BitVec.toNat he
  simp only [HT.wordBlock,if_true,HT.block,BitVec.toNat_ofNat] at h
  simp only [CR] at hj hk
  omega

def bottomScan (h : Block → Answer) (p : Pos) (roots : Node × Node) (sib : Node) :=
  scan (sib.toNat % CT 0) (fun j => h (HT.wordBlock p 0 j roots)) (CR 0) 0 13

/-- On failure or a changed counter, changing the answer to the
verifier's word query leaves both the search result and its first
unread counter unchanged. This concerns the bottom scan alone. -/
theorem counter_fresh (h g : Block → Answer) (p : Pos) (roots : Node × Node)
    (sib : Node) (s : HTFields) (ctr c : Nat) (xs : List Nat)
    (hc : ctr < CR 0)
    (hw : HT.decodeWord 0 (h (HT.wordBlock p 0 ctr roots)) = some (xs,c))
    (hj : HT.joinLeaf s 0 c = some sib)
    (hn : (bottomScan h p roots sib).2 ≠ some (ctr,xs))
    (hg : ∀ b, b ≠ HT.wordBlock p 0 ctr roots → g b = h b) :
    (bottomScan h p roots sib).1 ≤ ctr ∧
    bottomScan g p roots sib = bottomScan h p roots sib := by
  obtain ⟨hu,he⟩ := outside_search h p roots sib s ctr c xs hw hj hn
  exact ⟨hu,he (fun j => g (HT.wordBlock p 0 j roots)) fun j hlt =>
    hg _ fun eq => (Nat.ne_of_lt hlt) (counter_inj p roots (Nat.lt_trans hlt hc) hc eq)⟩

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
