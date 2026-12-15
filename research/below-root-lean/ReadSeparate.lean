import ReadOrientation

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
attribute [local irreducible] ftsSignM wire

variable {M : Type → Type} [Monad M] {call : Block → M Answer}
  (u : Run call) (seed : Seed) (q : Query)

/-- A cylinder in the vector of producer answers, specified by
one coordinate and one value. -/
def cylinder (side : Bool) (z : Block × Answer) : Prop :=
  ∃ r i, i < 50 ∧ rightInput r i = side ∧ producerWire u r seed i = z.1 ∧
    Consumes r i (projection r i z.2) q

theorem cylinder_count {r : Route} {i : Nat} {x : Node} (hi : i < 50)
    (hx : Consumes r i x q) (side : Bool) (s : Finset (Block × Answer))
    (hit : ∀ z ∈ s, cylinder u seed q side z) :
    s.card ≤ if i = 49 ∧ (r.depth i).val = 6 then 2^128 else chainCount := by
  classical
  obtain ⟨a,b,ha,_⟩ := read_wire hx
  have hinj : Set.InjOn Prod.snd (s : Set (Block × Answer)) := by
    intro y hy z hz eq
    obtain ⟨t,j,hj,ho,hw,hc⟩ := hit y hy
    obtain ⟨t',j',hj',ho',hw',hc'⟩ := hit z hz
    exact Prod.ext (hw.symm.trans ((oriented_wire u seed hj hj' hc hc'
      (ho.trans ho'.symm)).trans hw')) eq
  rw [← Finset.card_image_iff.mpr hinj]
  apply projected_count r i (if side then b else a)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨t,j,hj,ho,_,hc⟩ := hit z hz
  obtain ⟨c,d,he,hp⟩ := read_wire hc
  obtain ⟨_,rfl,rfl⟩ := wire_injective (consumer_info r i hi).1
    (consumer_info t j hj).1 (ha.symm.trans he)
  rw [projection_fixed hi hj hx hc,hp,ho]

/-- Each address may have its own independent answer. Count distinct
cylinders, allowing the successful route to depend on the full vector.
For a terminal seed there is only one orientation. -/
theorem separate_rate (s : Finset (Block × Answer))
    (hit : ∀ z ∈ s, ∃ side, cylinder u seed q side z) :
    s.card * (135*2^179) ≤ (2^59+135)*2^256 := by
  classical
  by_cases ne : s.Nonempty
  · obtain ⟨y,hy⟩ := ne
    obtain ⟨_,r,i,hi,_,_,hx⟩ := hit y hy
    have cost := cylinder_count u seed q hi hx
    by_cases one : i = 49 ∨ 0 < (r.depth i).val
    · have hs : ∀ z ∈ s, cylinder u seed q false z := by
        intro z hz
        obtain ⟨side,h⟩ := hit z hz
        suffices side = false by rwa [← this]
        obtain ⟨t,j,hj,ho,_,hc⟩ := h
        obtain ⟨hij,hd,_,_⟩ := same_read hi hj hx hc
        rw [← ho,rightInput,if_neg (by omega)]
      apply (Nat.mul_le_mul_right _ (cost false s hs)).trans
      split <;> decide
    let P := cylinder u seed q false
    have h₁ := cost false (s.filter P) (fun _ hz => (Finset.mem_filter.mp hz).2)
    have h₂ := cost true (s.filter fun z => ¬P z) (by
      intro z hz
      obtain ⟨hz,hn⟩ := Finset.mem_filter.mp hz
      obtain ⟨side,h⟩ := hit z hz
      cases side
      · exact (hn h).elim
      · exact h)
    have h := Nat.add_le_add h₁ h₂
    rw [Finset.card_filter_add_card_filter_not,if_neg (by omega)] at h
    exact (Nat.mul_le_mul_right _ h).trans (by decide)
  rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty,Nat.zero_mul]
  exact Nat.zero_le _

#print axioms cylinder_count
#print axioms separate_rate
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
