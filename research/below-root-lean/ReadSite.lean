import CodeWLowerSplit

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false

private theorem width_bound (i : Nat) : width i ≤ RING_M := by
  unfold width
  split
  · rename_i h
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show i+1 ≤ 11 by omega)) (by decide)
  · exact Nat.le_refl _

/-- Only a zero-depth merge can consume the right input. -/
def rightInput (r : Route) (i : Nat) : Bool :=
  if (r.depth i).val = 0 ∧ i < 49 then !(r.branch i) else false

def consumer (r : Route) (i : Nat) : Site :=
  if 0 < (r.depth i).val then
    {chainSite r i with step := 6 - (r.depth i).val}
  else if i = 49 then bottom r (r.index 49) else merge r i (r.index i)

def slotOf (s : Site) : Nat := if s.op = 1 then s.layer - 1 else s.layer

def depthOf (s : Site) : Nat :=
  if s.op = 1 ∨ s.op = 2 then 6 - s.step else 0

theorem consumer_info (r : Route) (i : Nat) (hi : i < 50) :
    (consumer r i).Valid ∧ slotOf (consumer r i) = i ∧
      depthOf (consumer r i) = (r.depth i).val := by
  have h := Nat.lt_of_lt_of_le (r.index_lt i) (width_bound _)
  have hs := Nat.lt_of_lt_of_le (r.sibling_lt i) (width_bound _)
  have hd := (r.depth i).isLt
  by_cases ht : i = 49
  · subst i
    by_cases hp : 0 < (r.depth 49).val <;>
      simp [consumer, hp, chainSite, terminal, bottom, Site.Valid, slotOf, depthOf, h] <;> omega
  · by_cases hp : 0 < (r.depth i).val <;>
      simp [consumer, hp, chainSite, ht, incoming, merge, Site.Valid, slotOf, depthOf, h, hs] <;>
      omega

theorem read_wire {r : Route} {i : Nat} {x : Node} {q : Query}
    (hc : Consumes r i x q) :
    ∃ a b, q = asQuery (wire (consumer r i) a b) ∧
      x = (if rightInput r i then b else a) := by
  rcases hc with ⟨hd,rfl⟩ | ⟨hd,⟨rfl,rfl⟩|⟨hl,y,rfl⟩⟩
  · rw [consumer,if_pos hd]
    exact ⟨x,0,rfl,by simp [rightInput,Nat.ne_of_gt hd]⟩
  · exact ⟨x,0,by simp [consumer,hd],by simp [rightInput]⟩
  · refine ⟨(orient (r.branch i) y x).1,(orient (r.branch i) y x).2,?_,?_⟩
    · simp [consumer,hd,Nat.ne_of_lt hl]
    · cases hb : r.branch i <;> simp [rightInput,hd,hl,hb,orient]

/-- One external query fixes the slot and depth across every successful
redraw, even when the route changes. Only a merge can give two guesses. -/
theorem same_read {r t : Route} {i j : Nat} {x y : Node} {q : Query}
    (hi : i < 50) (hj : j < 50) (hx : Consumes r i x q) (hy : Consumes t j y q) :
    i = j ∧ (r.depth i).val = (t.depth j).val ∧ consumer r i = consumer t j ∧
      (x = y ∨ ((r.depth i).val = 0 ∧ i < 49 ∧ r.branch i ≠ t.branch j)) := by
  obtain ⟨a,b,ha,hx'⟩ := read_wire hx
  obtain ⟨c,d,hc,hy'⟩ := read_wire hy
  obtain ⟨hr,ir,dr⟩ := consumer_info r i hi
  obtain ⟨ht,it,dt⟩ := consumer_info t j hj
  obtain ⟨he,rfl,rfl⟩ := wire_injective hr ht (ha.symm.trans hc)
  rw [he,it] at ir
  rw [he,dt] at dr
  refine ⟨ir.symm,dr.symm,he,?_⟩
  subst j
  by_cases h : (r.depth i).val = 0 ∧ i < 49
  · by_cases hb : r.branch i = t.branch i
    · left
      rw [hx',hy',rightInput,rightInput,dr,hb]
    · exact Or.inr ⟨h.1,h.2,hb⟩
  · left
    rw [hx',hy',rightInput,rightInput,dr,if_neg h,if_neg h]

#print axioms consumer_info
#print axioms read_wire
#print axioms same_read
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
