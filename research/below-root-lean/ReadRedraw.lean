import ReadStages

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
attribute [local irreducible] ftsRoundsM ftsSignM walk Route.index Route.sibling wire

variable {M : Type → Type} [Monad M] {call : Block → M Answer}
  (u v : Run call) (r : Route) (seed : Seed)

def producerArgs (i : Nat) : Node × Node :=
  match 6 - (r.depth i).val with
  | 0 => if i = 49 then (seed.setWidth 129,0)
         else rowArgs u r seed (48-i) (r.sibling i)
  | k+1 => (u.out (walk call (chainSite r i) k 0 (chainStart seed u r i)),0)

def producerWire (i : Nat) : Block :=
  wire (producer r i) (producerArgs u r seed i).1 (producerArgs u r seed i).2

theorem edge_site (i : Nat) (hi : i < 49) :
    rowSite r (48-i) (r.sibling i) =
      if i = 48 then bottom r (r.sibling i) else merge r (i+1) (r.sibling i) := by
  unfold rowSite
  rw [show 49-(48-i) = i+1 by omega]
  split <;> split <;> first | rfl | omega

theorem packed_eq (i : Nat) (hi : i < 50) :
    fieldValue (packFts (u.out (ftsSignM call r seed))) i =
      projection r i (u.out (call (producerWire u r seed i))) := by
  rw [field_value seed u r i hi]
  unfold producerWire producerArgs producer chainValue projection
  cases hk : 6 - (r.depth i).val with
  | succ k =>
    have he := u.walk_split (chainSite r i) k 1 0 (chainStart seed u r i)
    rw [Nat.zero_add] at he
    rw [← he,walk,u.out_bind,walk,u.out_pure]
    rfl
  | zero =>
    rw [walk,u.out_pure,chainStart]
    by_cases ht : i = 49
    · subst i; rfl
    have hl : i < 49 := by omega
    have he := row_eq_wire u r seed (48-i) (r.sibling i) (by omega)
      (by rw [show 49-(48-i) = i+1 by omega]; exact r.sibling_lt i)
    rw [edge_site r i hl] at he
    simp only [if_neg ht]
    exact he

theorem start_agree (i : Nat) (hi : i < 50)
    (h : beforeStage u v (stage (chainSite r i))) :
    chainStart seed u r i = chainStart seed v r i := by
  by_cases ht : i = 49
  · subst i
    have hj : r.index 49 < RING_M := r.index_lt 49
    have he := h (seeds r (r.index 49/2)) (by simp [seeds,Site.Valid]; omega)
      (by simp [stage,seeds,chainSite,terminal])
    simp only [chainStart,if_true,terminalStart,pairSeed,he]
  · simp only [chainStart,if_neg ht]
    have hj : r.sibling i < width (49-(48-i)) := by
      rw [show 49-(48-i) = i+1 by omega]
      exact r.sibling_lt i
    exact row_output_of_args u v r seed (48-i) _ (by omega) hj
      (row_args_agree u v r seed _ _ (by omega) hj)
      (earlier u v h (by simp [stage,chainSite,ht,incoming]))

theorem wire_agree (i : Nat) (hi : i < 50)
    (h : beforeStage u v (stage (producer r i))) :
    producerWire u r seed i = producerWire v r seed i := by
  suffices he : producerArgs u r seed i = producerArgs v r seed i by
    rw [producerWire,producerWire,he]
  unfold producerArgs
  unfold producer at h
  cases hk : 6 - (r.depth i).val with
  | zero =>
    by_cases ht : i = 49
    · subst i; rfl
    simp only [hk,if_neg ht] at h ⊢
    apply row_args_agree u v r seed _ _ (by omega)
    · rw [show 49-(48-i) = i+1 by omega]
      exact r.sibling_lt i
    · apply earlier u v h
      split <;> simp [stage,bottom,merge] <;> omega
  | succ k =>
    have hv : (chainSite r i).Valid := by
      have hj : r.index 49 < RING_M := r.index_lt 49
      have hs := Nat.lt_of_lt_of_le (r.sibling_lt i) (row_width _)
      unfold chainSite
      split <;> simp [Site.Valid,incoming,terminal,hj,hs] <;> omega
    have ht : (chainSite r i).step = 0 := by unfold chainSite; split <;> rfl
    have ho : (chainSite r i).op = 1 ∨ (chainSite r i).op = 2 := by
      unfold chainSite; split <;> simp [incoming,terminal]
    rw [hk] at h
    have he : beforeStage u v (stage (chainSite r i)+k) := by
      apply earlier u v h
      rcases ho with ho|ho <;> simp [stage,ho,ht,Nat.add_assoc]
    have hs := start_agree u v r seed i hi (earlier u v he (by omega))
    have hw := walk_agree u v _ hv ht ho k (by omega) (chainStart seed u r i) he
    rw [hs] at hw
    simp only [hs,hw]

/-- The exact source wire is selected on the original run. For every
fresh answer at that wire, the new packed field is its projection. -/
theorem packed_redraw (i : Nat) (hi : i < 50) (y : Answer)
    (away : ∀ b, b ≠ producerWire u r seed i → u.out (call b) = v.out (call b))
    (atWire : v.out (call (producerWire u r seed i)) = y) :
    fieldValue (packFts (v.out (ftsSignM call r seed))) i = projection r i y := by
  have he : beforeStage u v (stage (producer r i)) := by
    intro s hs hl a b
    apply away
    intro eq
    have hw := (wire_inj hs (producer_info r i hi).1 eq).1
    rw [hw] at hl
    omega
  rw [packed_eq v r seed i hi,← wire_agree u v r seed i hi he,atWire]

#print axioms edge_site
#print axioms packed_eq
#print axioms start_agree
#print axioms wire_agree
#print axioms packed_redraw
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
