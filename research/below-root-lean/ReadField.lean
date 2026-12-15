import ReadSource

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] ftsRoundsM ftsSignM walk Route.index Route.sibling wire

variable {M : Type → Type} [Monad M] {call : Block → M Answer}
  (seed : Seed) (u : Run call) (r : Route)

/-- The projection is fixed before the answer is sampled. -/
def projection (r : Route) (i : Nat) (y : Answer) : Node :=
  match 6 - (r.depth i).val with
  | 0 => if i = 49 then
           (y.extractLsb' (128*(r.index 49 % 2)) 128).setWidth 129
         else reduce chainRadix y
  | k+1 => reduce (if (chainSite r i).op = 2 ∧ k = 0 then guardRadix else chainRadix) y

theorem chain_producer (i : Nat) (hi : i < 50) :
    ∃ a b, chainValue seed u r i =
      projection r i (u.out (call (wire (producer r i) a b))) := by
  unfold chainValue producer projection
  cases hk : 6 - (r.depth i).val with
  | succ k =>
    have he := u.walk_split (chainSite r i) k 1 0 (chainStart seed u r i)
    rw [Nat.zero_add] at he
    rw [← he,walk,u.out_bind,walk,u.out_pure]
    exact ⟨_,0,rfl⟩
  | zero =>
    rw [walk,u.out_pure,chainStart]
    by_cases ht : i = 49
    · subst i
      exact ⟨seed.setWidth 129,0,rfl⟩
    simp only [if_neg ht]
    have hu := r.sibling_lt i
    unfold edgeStart
    cases hn : 48-i with
    | zero =>
      have : i = 48 := by omega
      subst i
      change r.sibling 48 < RING_M at hu
      rw [ftsRoundsM,u.out_bind,u.out_bind,u.out_pure]
      simp only [u.table_at _ hu,bottomCell,u.out_bind,u.out_pure,if_true]
      exact ⟨_,0,rfl⟩
    | succ k =>
      have he : 48-k = i+1 := by omega
      have hl : i ≠ 48 := by omega
      rw [ftsRoundsM,he,u.out_bind,u.out_bind,u.out_bind,u.out_pure]
      simp only [u.table_at _ hu,parentCell,u.out_bind,u.out_pure,
        Nat.succ_ne_zero,if_false,hl]
      exact ⟨_,_,rfl⟩

/-- On the actual packed output use the same producer for the value
equation and the separation proof. Neither result needs freshness. -/
theorem packed_source {i : Nat} (hi : i < 50) {q : Query}
    (hc : Consumes r i (fieldValue (packFts (u.out (ftsSignM call r seed))) i) q) :
    ∃ a b, let w := wire (producer r i) a b
           asQuery w ≠ q ∧ fieldValue (packFts (u.out (ftsSignM call r seed))) i =
             projection r i (u.out (call w)) := by
  obtain ⟨a,b,he⟩ := chain_producer seed u r i hi
  exact ⟨a,b,source_ne_read hi hc a b,(field_value seed u r i hi).trans he⟩

#print axioms chain_producer
#print axioms packed_source
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
