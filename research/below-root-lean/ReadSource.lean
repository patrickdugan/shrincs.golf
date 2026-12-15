import ReadSite

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false

/-- The wire producing a cut, before the consuming operation. At depth
six this is a seed pair, bottom hash or child merge. Otherwise it is
the preceding step of the same chain, including step five at depth zero. -/
def producer (r : Route) (i : Nat) : Site :=
  match 6 - (r.depth i).val with
  | 0 => if i = 49 then seeds r (r.index 49 / 2)
         else if i = 48 then bottom r (r.sibling i)
         else merge r (i+1) (r.sibling i)
  | k+1 => {chainSite r i with step := k}

/-- Order the sites by evaluation stage within each row. -/
def stage (s : Site) : Nat :=
  14 * (49 - s.layer) +
    match s.op with
    | 4 => 0
    | 2 => 1 + s.step
    | 1 => 8 + s.step
    | _ => 7

theorem producer_info (r : Route) (i : Nat) (hi : i < 50) :
    (producer r i).Valid ∧ stage (producer r i) < stage (consumer r i) := by
  have h : r.index 49 < RING_M := r.index_lt 49
  have hs : r.sibling i < RING_M := by
    have hu := r.sibling_lt i
    rw [width] at hu
    split at hu
    · rename_i hl
      exact Nat.lt_of_lt_of_le hu (Nat.le_trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1+1 ≤ 11 by omega)) (by decide))
    · exact hu
  have hd := (r.depth i).isLt
  unfold producer
  cases hk : 6 - (r.depth i).val with
  | zero =>
    have hp : 0 < (r.depth i).val := by omega
    by_cases ht : i = 49
    · subst i
      simp [consumer,hp,chainSite,seeds,terminal,Site.Valid,stage,hk]
      omega
    · by_cases hb : i = 48
      · subst i
        simp [consumer,hp,chainSite,bottom,incoming,Site.Valid,stage,hk,hs]
      · simp [consumer,hp,chainSite,ht,hb,merge,incoming,Site.Valid,stage,hk,hs]
        omega
  | succ k =>
    by_cases ht : i = 49
    · subst i
      by_cases hp : 0 < (r.depth 49).val <;>
        simp [consumer,hp,chainSite,bottom,terminal,Site.Valid,stage,hk,h] <;> omega
    · by_cases hp : 0 < (r.depth i).val <;>
        simp [consumer,hp,chainSite,ht,merge,incoming,Site.Valid,stage,hk,hs] <;> omega

theorem source_ne_read {r : Route} {i : Nat} {x : Node} {q : Query}
    (hi : i < 50) (hc : Consumes r i x q) (a b : Node) :
    asQuery (wire (producer r i) a b) ≠ q := by
  obtain ⟨c,d,he,_⟩ := read_wire hc
  obtain ⟨hp,hs⟩ := producer_info r i hi
  intro eq
  have h := (wire_injective hp (consumer_info r i hi).1 (eq.trans he)).1
  rw [h] at hs
  omega

/-- A change at the source cannot be treated as a redraw of the
consuming cell. The consumer still sees its old answer. -/
theorem consumer_unchanged {r : Route} {i : Nat} {x : Node} {q : Query}
    (hi : i < 50) (hc : Consumes r i x q) (a b : Node)
    (f g : Query → Answer)
    (away : ∀ u, u ≠ asQuery (wire (producer r i) a b) → g u = f u) :
    g q = f q :=
  away q (Ne.symm (source_ne_read hi hc a b))

#print axioms producer_info
#print axioms source_ne_read
#print axioms consumer_unchanged
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
