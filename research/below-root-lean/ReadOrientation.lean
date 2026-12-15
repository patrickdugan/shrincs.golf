import ReadUnion

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false
attribute [local irreducible] ftsRoundsM walk Route.index Route.sibling wire

variable {M : Type → Type} [Monad M] {call : Block → M Answer}
  (u : Run call) (seed : Seed) {r t : Route} {i j : Nat} {x z : Node} {q : Query}

theorem same_args (hp : r.pos = t.pos) (n k : Nat)
    (hn : n < 49) (hk : k < width (49-n)) :
    rowArgs u r seed n k = rowArgs u t seed n k := by
  cases n with
  | zero => simp only [rowArgs,pairSeed,seeds,terminal,hp]
  | succ n =>
    rw [show 49-(n+1) = 48-n by omega] at hk
    have h (b : Bool) : rowOutput u r seed n (child (48-n) k b) =
        rowOutput u t seed n (child (48-n) k b) :=
      u.same_row r t hp seed n (by omega) _
        (by rw [show 49-n = 48-n+1 by omega]; exact child_lt hk b)
    simp only [rowArgs,h,incoming,hp]

theorem oriented_chain (hi : i < 50) (hj : j < 50) (hx : Consumes r i x q)
    (hz : Consumes t j z q) (ho : rightInput r i = rightInput t j) :
    chainSite r i = chainSite t j := by
  obtain ⟨rfl,hd,he,_⟩ := same_read hi hj hx hz
  by_cases ht : i = 49
  · subst i
    simp [consumer,hd,chainSite,terminal,bottom] at he ⊢
    split at he <;> simpa using he
  by_cases h : 0 < (t.depth i).val
  · simp [consumer,hd,h,ht,chainSite,incoming] at he ⊢
    exact he
  have h0 : (t.depth i).val = 0 := by omega
  simp [consumer,hd,h0,ht,merge] at he
  simp [rightInput,hd,h0,show i < 49 by omega] at ho
  simp [chainSite,ht,incoming,Route.sibling,he.1,he.2,ho]

/-- The external query and the input side identify one source address
even when different routes are chosen after observing the answers. -/
theorem oriented_wire (hi : i < 50) (hj : j < 50) (hx : Consumes r i x q)
    (hz : Consumes t j z q) (ho : rightInput r i = rightInput t j) :
    producerWire u r seed i = producerWire u t seed j := by
  have hs := oriented_chain hi hj hx hz ho
  obtain ⟨rfl,hd,_,_⟩ := same_read hi hj hx hz
  have hu : chainStart seed u r i = chainStart seed u t i := by
    by_cases ht : i = 49
    · subst i
      simp [chainSite,terminal] at hs
      simp only [chainStart,if_true,terminalStart,pairSeed,seeds,hs.1,hs.2]
    simp [chainSite,ht,incoming] at hs
    simp only [chainStart,if_neg ht,edgeStart,hs.2]
    exact u.same_row r t hs.1 seed _ (by omega) _
      (by rw [show 49-(48-i) = i+1 by omega]; exact t.sibling_lt i)
  unfold producerWire producerArgs producer
  rw [hd,hs,hu]
  cases h : 6 - (t.depth i).val with
  | succ k => rfl
  | zero =>
    by_cases ht : i = 49
    · subst i
      simp [chainSite,terminal] at hs
      simp only [if_true,seeds,hs.1,hs.2]
    simp [chainSite,ht,incoming] at hs
    have he := same_args u seed hs.1 (48-i) (t.sibling i) (by omega)
      (by rw [show 49-(48-i) = i+1 by omega]; exact t.sibling_lt i)
    simp only [if_neg ht,hs.2,he,bottom,merge,hs.1]

theorem same_stage (hi : i < 50) (hj : j < 50) (hx : Consumes r i x q)
    (hz : Consumes t j z q) : stage (producer r i) = stage (producer t j) := by
  obtain ⟨rfl,hd,_,_⟩ := same_read hi hj hx hz
  unfold producer
  rw [hd]
  cases h : 6 - (t.depth i).val with
  | zero =>
    by_cases h1 : i = 49 <;> by_cases h2 : i = 48 <;> simp only [h1,h2,if_true,if_false] <;> rfl
  | succ k => by_cases ht : i = 49 <;> simp only [chainSite,ht,if_true,if_false] <;> rfl

#print axioms same_args
#print axioms oriented_chain
#print axioms oriented_wire
#print axioms same_stage
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
