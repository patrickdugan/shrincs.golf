import CodeWLowerAdaptive

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Contest
open scoped Classical
set_option autoImplicit false
set_option Elab.async false

variable {D : Finset Query} (seed : Seed) (adv : Adversary sizes) (n : ℕ)

/-- Screening removes the tree part. This is a count equality, not a bound. -/
theorem screened_unseen_eq_other_pairs (T : Targets D) (u : D → Answer)
    {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D))) :
    let c := (requests seed (screened seed T) (replayTape seed adv n w)).raw seed
    (c.unseen seed u).card = (otherPairs seed c u).card := by
  let c := (requests seed (screened seed T) (replayTape seed adv n w)).raw seed
  change (c.unseen seed u).card = (otherPairs seed c u).card
  have hzero : treeMass c u = 0 :=
    screened_mass (seed := seed) (adv := adv) (n := n) u hw T
  have hsplit := unseen_split_count seed c u
  rw [hzero, Nat.mul_zero, Nat.zero_add] at hsplit
  have hpos : 0 < (2 : Nat)^256 := by positivity
  exact le_antisymm
    (Nat.le_of_mul_le_mul_right hsplit.le hpos)
    (Nat.le_of_mul_le_mul_right hsplit.ge hpos)

/-- Equivalent screened room gate. Preserve multiplicity of successful
pairs, the original constants, and the per-tape support quantifier. -/
theorem screened_pair_room_iff_exact_count (T : Targets D) (u : D → Answer) :
    PairRoom seed adv n (screened seed T) u ↔
      (∀ w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)),
        let c := (requests seed (screened seed T) (replayTape seed adv n w)).raw seed
        (otherPairs seed c u).card * (135*2^179) ≤
          (n / 28445 + ((c.seen (hashAt u)).card - (c.observed seed u).card)) *
            ((Finset.univ : Finset (D → Answer)).card * (2^59+135))) := by
  unfold PairRoom
  constructor
  · intro bound w hw
    have hb := bound w hw
    rw [screened_unseen_eq_other_pairs seed adv n T u hw] at hb
    exact hb
  · intro bound w hw
    rw [screened_unseen_eq_other_pairs seed adv n T u hw]
    exact bound w hw

#print axioms screened_unseen_eq_other_pairs
#print axioms screened_pair_room_iff_exact_count


namespace FrozenMask

variable {ι A : Type}

/-- Complete an arbitrary function on the complement of a fixed mask with
the given values on that mask. No replay assumptions enter this equivalence. -/
def fibreEquiv (mask : ι → Prop) [DecidablePred mask] (g : ι → A) :
    {z : ι → A // ∀ i, mask i → z i = g i} ≃
      ({i : ι // ¬ mask i} → A) where
  toFun z := fun i => z.val i.val
  invFun a :=
    ⟨fun i => if hm : mask i then g i else a ⟨i, hm⟩,
      by intro i hi; simp only [dif_pos hi]⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    by_cases hi : mask i
    · simp only [dif_pos hi]
      exact (z.property i hi).symm
    · simp only [dif_neg hi]
  right_inv a := by
    funext i
    simp only [dif_neg i.property]

/-- The actual fibre has one free answer per coordinate off the mask. -/
theorem fibre_card [Fintype ι] [Fintype A]
    (mask : ι → Prop) [DecidablePred mask] (g : ι → A) :
    Nat.card {z : ι → A // ∀ i, mask i → z i = g i} =
      Fintype.card A ^ Nat.card {i : ι // ¬ mask i} := by
  classical
  rw [Nat.card_congr (fibreEquiv mask g)]
  letI : Fintype {i : ι // ¬ mask i} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun]

#print axioms fibreEquiv
#print axioms fibre_card

end FrozenMask

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
