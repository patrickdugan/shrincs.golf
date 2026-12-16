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


/-- A projected table with the right off-mask entries has exactly the
same auxiliary fibre as the restriction of the table to the redraw mask. -/
noncomputable def exchangeFibreEquiv
    (q : Query) (u g : D → Answer)
    (hoff : ∀ i : D, ¬ redrawAt runTable seed q u i.val → g i = u i) :
    {z : D → Answer // (exchange runTable seed q (u,z)).1 = g} ≃
      ({i : D // ¬ redrawAt runTable seed q u i.val} → Answer) := by
  classical
  let e :
      {z : D → Answer // (exchange runTable seed q (u,z)).1 = g} ≃
      {z : D → Answer // ∀ i : D, redrawAt runTable seed q u i.val → z i = g i} :=
    { toFun := fun z =>
        ⟨z.val, by
          intro i hi
          simpa only [exchange, if_pos hi] using congrFun z.property i⟩
      invFun := fun z =>
        ⟨z.val, by
          funext i
          by_cases hi : redrawAt runTable seed q u i.val
          · simpa only [exchange, if_pos hi] using z.property i hi
          · simpa only [exchange, if_neg hi] using (hoff i hi).symm⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  exact e.trans (FrozenMask.fibreEquiv (fun i : D => redrawAt runTable seed q u i.val) g)

/-- Exact weight of a compatible projected table, before imposing success. -/
theorem exchange_fibre_card
    (q : Query) (u g : D → Answer)
    (hoff : ∀ i : D, ¬ redrawAt runTable seed q u i.val → g i = u i) :
    Nat.card {z : D → Answer // (exchange runTable seed q (u,z)).1 = g} =
      Fintype.card Answer ^ Nat.card {i : D // ¬ redrawAt runTable seed q u i.val} := by
  classical
  let m := fun i : D => redrawAt runTable seed q u i.val
  calc
    _ = Nat.card ({i : D // ¬ m i} → Answer) :=
      Nat.card_congr (exchangeFibreEquiv seed q u g hoff)
    _ = _ :=
      (Nat.card_congr (FrozenMask.fibreEquiv m g)).symm.trans
        (FrozenMask.fibre_card m g)

/-- Regroup the native finite set by address and first exchanged table.
Each successful auxiliary remains in exactly one fibre. -/
theorem other_pairs_sum_projected_fibres (c : Redraw D) (u : D → Answer) :
    let P := otherPairs seed c u
    let project := fun p : D × (D → Answer) =>
      (p.1, (exchange runTable seed p.1.val (u,p.2)).1)
    P.card = ∑ g ∈ P.image project, (P.filter fun p => project p = g).card := by
  classical
  let P := otherPairs seed c u
  let project := fun p : D × (D → Answer) =>
    (p.1, (exchange runTable seed p.1.val (u,p.2)).1)
  change P.card = ∑ g ∈ P.image project, (P.filter fun p => project p = g).card
  have hall : (P.filter fun p => project p ∈ P.image project) = P := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨And.left, fun hp => ⟨hp, Finset.mem_image_of_mem project hp⟩⟩
  rw [Finset.sum_card_fiberwise_eq_card_filter P (P.image project) project, hall]


/-- In the native set, success and eligibility are constant on a fibre
with the address and first exchanged table held fixed. -/
theorem other_pairs_mem_iff_of_same_projection (c : Redraw D) (u : D → Answer)
    (x : D) (z z' : D → Answer)
    (he : (exchange runTable seed x.val (u,z)).1 =
      (exchange runTable seed x.val (u,z')).1) :
    (x,z) ∈ otherPairs seed c u ↔ (x,z') ∈ otherPairs seed c u := by
  classical
  simp only [otherPairs, Redraw.unseen, Redraw.unpaid, Redraw.rowsOf, referenceRow,
    Finset.mem_filter, Finset.mem_product, Finset.mem_attach, Finset.mem_univ,
    true_and, and_assoc, he]

#print axioms other_pairs_mem_iff_of_same_projection


/-- The exact weight of an occupied native projection class. -/
theorem occupied_projected_fibre_card (c : Redraw D) (u : D → Answer)
    (x : D) (z₀ : D → Answer) (hz₀ : (x,z₀) ∈ otherPairs seed c u) :
    let g := (exchange runTable seed x.val (u,z₀)).1
    ((otherPairs seed c u).filter fun p =>
       (p.1, (exchange runTable seed p.1.val (u,p.2)).1) = (x,g)).card =
      Fintype.card Answer ^ Nat.card {i : D // ¬ redrawAt runTable seed x.val u i.val} := by
  classical
  let g := (exchange runTable seed x.val (u,z₀)).1
  let F := (otherPairs seed c u).filter fun p =>
    (p.1, (exchange runTable seed p.1.val (u,p.2)).1) = (x,g)
  change F.card = _
  have hoff : ∀ i : D, ¬ redrawAt runTable seed x.val u i.val → g i = u i := by
    intro i hi
    simp only [g, exchange, if_neg hi]
  let e : (↥F) ≃ {z : D → Answer // (exchange runTable seed x.val (u,z)).1 = g} :=
    { toFun := fun p =>
        ⟨p.val.2, by
          have hk := (Finset.mem_filter.mp p.property).2
          have hx := congrArg Prod.fst hk
          simpa only [hx] using congrArg Prod.snd hk⟩
      invFun := fun z =>
        ⟨(x,z.val), Finset.mem_filter.mpr
          ⟨(other_pairs_mem_iff_of_same_projection seed c u x z₀ z.val
              z.property.symm).mp hz₀, Prod.ext rfl z.property⟩⟩
      left_inv := fun p => by
        apply Subtype.ext
        exact Prod.ext (congrArg Prod.fst (Finset.mem_filter.mp p.property).2).symm rfl
      right_inv := fun _ => Subtype.ext rfl }
  calc
    F.card = Nat.card (↥F) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.card {z : D → Answer // (exchange runTable seed x.val (u,z)).1 = g} :=
      Nat.card_congr e
    _ = _ := exchange_fibre_card seed x.val u g hoff

/-- Express the native successful pair count as a sum of exact weights
over occupied address/projected-table classes. This is an identity only. -/
theorem other_pairs_projected_weight_sum (c : Redraw D) (u : D → Answer) :
    let P := otherPairs seed c u
    let project := fun p : D × (D → Answer) =>
      (p.1, (exchange runTable seed p.1.val (u,p.2)).1)
    P.card = ∑ k ∈ P.image project,
      Fintype.card Answer ^ Nat.card {i : D // ¬ redrawAt runTable seed k.1.val u i.val} := by
  classical
  let P := otherPairs seed c u
  let project := fun p : D × (D → Answer) =>
    (p.1, (exchange runTable seed p.1.val (u,p.2)).1)
  change P.card = ∑ k ∈ P.image project,
    Fintype.card Answer ^ Nat.card {i : D // ¬ redrawAt runTable seed k.1.val u i.val}
  calc
    P.card = ∑ k ∈ P.image project, (P.filter fun p => project p = k).card :=
      other_pairs_sum_projected_fibres seed c u
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨⟨x,z₀⟩,hz₀,rfl⟩ := Finset.mem_image.mp hk
      exact occupied_projected_fibre_card seed c u x z₀ hz₀

#print axioms occupied_projected_fibre_card
#print axioms other_pairs_projected_weight_sum

#print axioms exchangeFibreEquiv
#print axioms exchange_fibre_card
#print axioms other_pairs_sum_projected_fibres


namespace LeafBudget

/-- A total partition bills each auxiliary input exactly once.  A leaf
may supply an exact volume or a proved upper bound. -/
theorem sum_le_leaf_bill {Z L : Type} [Fintype Z] [DecidableEq L]
    (leaves : Finset L) (leaf : Z → L) (load : Z → Nat)
    (volume cap : L → Nat)
    (hcover : ∀ z, leaf z ∈ leaves)
    (hcap : ∀ z, load z ≤ cap (leaf z))
    (hvolume : ∀ l ∈ leaves, (Finset.univ.filter fun z => leaf z = l).card ≤ volume l) :
    (∑ z, load z) ≤ ∑ l ∈ leaves, volume l * cap l := by
  classical
  calc
    (∑ z, load z) =
        ∑ z, ∑ l ∈ leaves, if leaf z = l then load z else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      symm
      rw [Finset.sum_eq_single (leaf z)]
      · simp only [if_pos rfl]
      · intro l _ hne
        exact if_neg (Ne.symm hne)
      · intro hn
        exact (hn (hcover z)).elim
    _ = ∑ l ∈ leaves, ∑ z, if leaf z = l then load z else 0 := Finset.sum_comm
    _ ≤ ∑ l ∈ leaves, ∑ z, if leaf z = l then cap l else 0 := by
      apply Finset.sum_le_sum
      intro l _
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : leaf z = l
      · simpa only [hz, if_pos rfl] using hcap z
      · simp only [if_neg hz, le_refl]
    _ ≤ ∑ l ∈ leaves, volume l * cap l := by
      apply Finset.sum_le_sum
      intro l hl
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right (cap l) (hvolume l hl)

#print axioms sum_le_leaf_bill

end LeafBudget


/-- Multiplicity on one original auxiliary table. Overlapping projected
classes still pay one unit each. -/
noncomputable def auxiliaryLoad (c : Redraw D) (u z : D → Answer) : Nat := by
  classical
  exact ((otherPairs seed c u).filter fun p => p.2 = z).card

theorem other_pairs_sum_auxiliary_load (c : Redraw D) (u : D → Answer) :
    (otherPairs seed c u).card = ∑ z : D → Answer, auxiliaryLoad seed c u z := by
  classical
  simpa [auxiliaryLoad] using
    (Finset.sum_card_fiberwise_eq_card_filter (otherPairs seed c u)
      (Finset.univ : Finset (D → Answer)) Prod.snd).symm

theorem other_pairs_le_leaf_bill {L : Type} [DecidableEq L]
    (c : Redraw D) (u : D → Answer)
    (leaves : Finset L) (leaf : (D → Answer) → L) (volume cap : L → Nat)
    (cover : ∀ z, leaf z ∈ leaves)
    (cap_valid : ∀ z, auxiliaryLoad seed c u z ≤ cap (leaf z))
    (volume_valid : ∀ l ∈ leaves,
      (Finset.univ.filter fun z => leaf z = l).card ≤ volume l) :
    (otherPairs seed c u).card ≤ ∑ l ∈ leaves, volume l * cap l := by
  rw [other_pairs_sum_auxiliary_load seed c u]
  exact LeafBudget.sum_le_leaf_bill leaves leaf (auxiliaryLoad seed c u) volume cap
    cover cap_valid volume_valid

/-- Audit interface: check the original integer budget for every supported
tape, using the same screened specification that supplies coverage. -/
theorem screened_pair_room_of_leaf_certificates {L : Type} [DecidableEq L]
    (T : Targets D) (u : D → Answer)
    (cert : ∀ w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)),
      let c := (requests seed (screened seed T) (replayTape seed adv n w)).raw seed
      ∃ (leaves : Finset L) (leaf : (D → Answer) → L) (volume cap : L → Nat),
        (∀ z, leaf z ∈ leaves) ∧
        (∀ z, auxiliaryLoad seed c u z ≤ cap (leaf z)) ∧
        (∀ l ∈ leaves, (Finset.univ.filter fun z => leaf z = l).card ≤ volume l) ∧
        (∑ l ∈ leaves, volume l * cap l) * (135*2^179) ≤
          (n / 28445 + ((c.seen (hashAt u)).card - (c.observed seed u).card)) *
            ((Finset.univ : Finset (D → Answer)).card * (2^59+135))) :
    PairRoom seed adv n (screened seed T) u := by
  apply (screened_pair_room_iff_exact_count seed adv n T u).2
  intro w hw
  let c := (requests seed (screened seed T) (replayTape seed adv n w)).raw seed
  change (otherPairs seed c u).card * (135*2^179) ≤ _
  obtain ⟨leaves,leaf,volume,cap,cover,hcap,hvol,hbill⟩ := cert w hw
  have hb := other_pairs_le_leaf_bill seed c u leaves leaf volume cap cover hcap hvol
  exact (Nat.mul_le_mul_right _ hb).trans hbill

#print axioms other_pairs_sum_auxiliary_load
#print axioms other_pairs_le_leaf_bill
#print axioms screened_pair_room_of_leaf_certificates


/-- A concrete zero-load criterion: after each eligible coordinate's
own exchange, the resulting replay must not select that coordinate.
Only unpaid, unseen non-tree addresses need to be checked. -/
theorem auxiliary_load_zero_of_selector_exclusion
    (T : Targets D) (v : Hash → Visits) (u z : D → Answer)
    (exclude : ∀ x : D, x ∉ treeCells D →
      x ∉ ((requests seed T v).raw seed).paid (hashAt u) →
      x ∉ ((requests seed T v).raw seed).seen (hashAt u) →
      (v (hashAt (exchange runTable seed x.val (u,z)).1)).2.2 ≠ some x.val) :
    auxiliaryLoad seed ((requests seed T v).raw seed) u z = 0 := by
  classical
  unfold auxiliaryLoad
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  rcases p with ⟨x,z'⟩
  have ⟨hpair,haux⟩ := Finset.mem_filter.mp hp
  change z' = z at haux
  subst z'
  obtain ⟨hunseen,hntree⟩ := Finset.mem_filter.mp hpair
  obtain ⟨hunpaid,hnseen⟩ := Finset.mem_filter.mp hunseen
  have hnpaid := (Finset.mem_filter.mp hunpaid).2
  exact exclude x hntree hnpaid hnseen (other_selected seed T v u x z hpair)

/-- Pointwise selector exclusion lifts to an entire symbolic leaf. -/
theorem auxiliary_load_zero_on_selector_leaf {L : Type}
    (T : Targets D) (v : Hash → Visits) (u : D → Answer)
    (leaf : (D → Answer) → L) (l : L)
    (exclude : ∀ z, leaf z = l → ∀ x : D, x ∉ treeCells D →
      x ∉ ((requests seed T v).raw seed).paid (hashAt u) →
      x ∉ ((requests seed T v).raw seed).seen (hashAt u) →
      (v (hashAt (exchange runTable seed x.val (u,z)).1)).2.2 ≠ some x.val) :
    ∀ z, leaf z = l → auxiliaryLoad seed ((requests seed T v).raw seed) u z = 0 := by
  intro z hz
  exact auxiliary_load_zero_of_selector_exclusion seed T v u z (exclude z hz)

#print axioms auxiliary_load_zero_of_selector_exclusion
#print axioms auxiliary_load_zero_on_selector_leaf


/-- The original-table read test removes an address from every auxiliary
fibre, using the existing uniform localization theorem. -/
theorem other_pair_mem_reference_candidates (T : Targets D) (u : D → Answer)
    {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)))
    (x : D) (z : D → Answer)
    (hp : (x,z) ∈ otherPairs seed
      ((requests seed T (replayTape seed adv n w)).raw seed) u) :
    x ∈ candidates seed adv n u w T := by
  classical
  have hu := (Finset.mem_filter.mp hp).1
  have hr := unseen_reference seed adv n u hw T x
    (Finset.mem_image_of_mem Prod.fst hu)
  obtain ⟨hb,hseen⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hb).2, hseen, hr⟩

/-- Strengthen selector exclusion: inspect only the reference candidates,
a set independent of the auxiliary table, and only non-tree members. -/
theorem auxiliary_load_zero_on_reference_leaf {L : Type}
    (T : Targets D) (u : D → Answer) {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)))
    (leaf : (D → Answer) → L) (l : L)
    (exclude : ∀ z, leaf z = l → ∀ x ∈ candidates seed adv n u w T,
      x ∉ treeCells D →
      (replayTape seed adv n w
        (hashAt (exchange runTable seed x.val (u,z)).1)).2.2 ≠ some x.val) :
    ∀ z, leaf z = l →
      auxiliaryLoad seed ((requests seed T (replayTape seed adv n w)).raw seed) u z = 0 := by
  classical
  intro z hz
  unfold auxiliaryLoad
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  rcases p with ⟨x,z'⟩
  obtain ⟨hpair,haux⟩ := Finset.mem_filter.mp hp
  change z' = z at haux
  subst z'
  exact exclude z hz x (other_pair_mem_reference_candidates seed adv n T u hw x z hpair)
    (Finset.mem_filter.mp hpair).2
    (other_selected seed T (replayTape seed adv n w) u x z hpair)

#print axioms other_pair_mem_reference_candidates
#print axioms auxiliary_load_zero_on_reference_leaf


/-- Once the original auxiliary input is fixed, retaining the first
coordinate preserves multiplicity: there is one pair per surviving address. -/
theorem auxiliary_load_eq_address_count (c : Redraw D) (u z : D → Answer) :
    auxiliaryLoad seed c u z =
      (((otherPairs seed c u).filter fun p => p.2 = z).image Prod.fst).card := by
  classical
  let S := (otherPairs seed c u).filter fun p => p.2 = z
  change S.card = (S.image Prod.fst).card
  refine Finset.card_bij' (fun p _ => p.1) (fun x _ => (x,z)) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_image_of_mem Prod.fst hp
  · intro x hx
    obtain ⟨⟨a,b⟩,hm,he⟩ := Finset.mem_image.mp hx
    change a = x at he
    have hz := (Finset.mem_filter.mp hm).2
    change b = z at hz
    simpa only [he,hz] using hm
  · intro p hp
    exact Prod.ext rfl (Finset.mem_filter.mp hp).2.symm
  · intro x hx
    rfl

/-- To certify a positive leaf cap, cover only surviving selectors in a
finite list. The outer certificate charges this list per auxiliary input
in the leaf; it does not assume disjoint projected fibres. -/
theorem auxiliary_load_le_reference_selector_list
    (T : Targets D) (u z : D → Answer) {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)))
    (S : Finset D)
    (cover : ∀ x ∈ candidates seed adv n u w T, x ∉ treeCells D →
      (replayTape seed adv n w
        (hashAt (exchange runTable seed x.val (u,z)).1)).2.2 = some x.val →
      x ∈ S) :
    auxiliaryLoad seed ((requests seed T (replayTape seed adv n w)).raw seed) u z ≤
      S.card := by
  classical
  rw [auxiliary_load_eq_address_count]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨⟨a,b⟩,hm,he⟩ := Finset.mem_image.mp hx
  change a = x at he
  have ⟨hpair,hz⟩ := Finset.mem_filter.mp hm
  change b = z at hz
  subst a
  subst b
  exact cover x (other_pair_mem_reference_candidates seed adv n T u hw x z hpair)
    (Finset.mem_filter.mp hpair).2
    (other_selected seed T (replayTape seed adv n w) u x z hpair)

#print axioms auxiliary_load_eq_address_count
#print axioms auxiliary_load_le_reference_selector_list


/-- Success needs both a live residual flag and a recorded external visit,
regardless of the selector result. -/
theorem other_pair_active_and_visited (T : Targets D) (v : Hash → Visits)
    (u z : D → Answer) (x : D)
    (hp : (x,z) ∈ otherPairs seed ((requests seed T v).raw seed) u) :
    let g := hashAt (exchange runTable seed x.val (u,z)).1
    (v g).2.1 = true ∧ x.val ∈ (v g).1 := by
  classical
  obtain ⟨hunseen,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨hunpaid,_⟩ := Finset.mem_filter.mp hunseen
  obtain ⟨hrow,_⟩ := Finset.mem_filter.mp hunpaid
  exact ⟨(Finset.mem_filter.mp hrow).2.1.1, (Finset.mem_filter.mp hrow).2.1.2.1⟩

/-- Agreement on top-generation reads preserves its evaluator result. This
is weaker than requiring equality of the full tables or tape selection. -/
theorem top_result_eq_on_reference_reads (b g : Hash)
    (agree : ∀ q ∈ asked b (makeTopM seed), b q = g q) :
    evalWithAnswerFn b (makeTopM seed) = evalWithAnswerFn g (makeTopM seed) := by
  by_contra h
  obtain ⟨q,hq,hne⟩ := changed_read_on_reference b g (makeTopM seed) h
  exact hne (agree q hq)

/-- A candidate cannot succeed when top-generation failed on the
reference and its own exchange preserves every top-generation read. -/
theorem other_pair_excluded_of_missing_top (T : Targets D) (u z : D → Answer)
    {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)))
    (x : D) (none_at_reference :
      evalWithAnswerFn (hashAt u) (makeTopM seed) = none)
    (agree : ∀ q ∈ asked (hashAt u) (makeTopM seed),
      hashAt u q = hashAt (exchange runTable seed x.val (u,z)).1 q) :
    (x,z) ∉ otherPairs seed ((requests seed T (replayTape seed adv n w)).raw seed) u := by
  intro hp
  let e := (exchange runTable seed x.val (u,z)).1
  have active : (replayTape seed adv n w (hashAt e)).2.1 = true :=
    (other_pair_active_and_visited seed T (replayTape seed adv n w) u z x hp).1
  obtain ⟨t,ht,_⟩ := visit_live seed adv n e hw active
  have h := top_result_eq_on_reference_reads seed (hashAt u) (hashAt e) agree
  rw [none_at_reference, ht] at h
  exact Option.noConfusion h

#print axioms other_pair_active_and_visited
#print axioms top_result_eq_on_reference_reads
#print axioms other_pair_excluded_of_missing_top


/-- Pool probes are observable only through their answers on the reference
path; preserving those reads preserves the full pool. -/
theorem pool_eq_on_reference_probe_reads (b g : Hash) (t : Contest.Top)
    (agree : ∀ p (l : Fin 4), ∀ q ∈ asked b (probeM seed t p l.val), b q = g q) :
    pool b seed t = pool g seed t := by
  by_contra h
  obtain ⟨p,l,hbad⟩ := pool_probe b seed t g h
  obtain ⟨q,hq,hne⟩ := changed_read_on_reference b g (probeM seed t p l.val) hbad
  exact hne (agree p l q hq)

/-- The other inactive-reference case: an existing top with an empty pool
cannot contribute when its exchange preserves both top and probe reads. -/
theorem other_pair_excluded_of_empty_pool (T : Targets D) (u z : D → Answer)
    {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)))
    (x : D) (t : Contest.Top)
    (top_at_reference : evalWithAnswerFn (hashAt u) (makeTopM seed) = some t)
    (empty_at_reference : ¬ (pool (hashAt u) seed t).Nonempty)
    (top_agree : ∀ q ∈ asked (hashAt u) (makeTopM seed),
      hashAt u q = hashAt (exchange runTable seed x.val (u,z)).1 q)
    (probe_agree : ∀ p (l : Fin 4), ∀ q ∈ asked (hashAt u) (probeM seed t p l.val),
      hashAt u q = hashAt (exchange runTable seed x.val (u,z)).1 q) :
    (x,z) ∉ otherPairs seed ((requests seed T (replayTape seed adv n w)).raw seed) u := by
  intro hp
  let e := (exchange runTable seed x.val (u,z)).1
  have active : (replayTape seed adv n w (hashAt e)).2.1 = true :=
    (other_pair_active_and_visited seed T (replayTape seed adv n w) u z x hp).1
  obtain ⟨t',ht',hnonempty⟩ := visit_live seed adv n e hw active
  have ht := top_result_eq_on_reference_reads seed (hashAt u) (hashAt e) top_agree
  rw [top_at_reference, ht'] at ht
  have heq : t = t' := Option.some.inj ht
  have pool_eq := pool_eq_on_reference_probe_reads seed (hashAt u) (hashAt e) t probe_agree
  exact empty_at_reference (pool_eq.symm ▸ (heq.symm ▸ hnonempty))

#print axioms pool_eq_on_reference_probe_reads
#print axioms other_pair_excluded_of_empty_pool


/-- The union of relevant mask/read intersections on an inactive reference.
Pinning these coordinates does not pin the entire auxiliary table. -/
noncomputable def inactivePinSet (T : Targets D) (u : D → Answer)
    (w : (D → Answer) → Tape) : Finset D := by
  classical
  exact D.attach.filter fun y =>
    (∃ x ∈ candidates seed adv n u w T,
      x ∉ treeCells D ∧ redrawAt runTable seed x.val u y.val) ∧
    (y.val ∈ asked (hashAt u) (makeTopM seed) ∨
      ∃ t : Contest.Top, evalWithAnswerFn (hashAt u) (makeTopM seed) = some t ∧
        ∃ p, ∃ l : Fin 4, y.val ∈ asked (hashAt u) (probeM seed t p l.val))

/-- Only reads inside an exchange mask can change. -/
theorem exchange_agree_of_pinned_coordinate (u z : D → Answer)
    (x : D) (q : Query)
    (pin : ∀ y : D, y.val = q → redrawAt runTable seed x.val u q → z y = u y) :
    hashAt u q = hashAt (exchange runTable seed x.val (u,z)).1 q := by
  classical
  by_cases hq : q ∈ D
  · simp only [hashAt, S2795.Budgets.extend, dif_pos hq]
    by_cases hm : redrawAt runTable seed x.val u q
    · simpa only [exchange, if_pos hm] using (pin ⟨q,hq⟩ rfl hm).symm
    · simp only [exchange, if_neg hm]
  · simp only [hashAt, S2795.Budgets.extend, dif_neg hq]

/-- All auxiliary inputs in the pinned cylinder have zero multiplicity
when the reference is inactive. -/
theorem inactive_pin_cylinder_zero (T : Targets D) (u z : D → Answer)
    {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)))
    (inactive : ∀ t : Contest.Top,
      evalWithAnswerFn (hashAt u) (makeTopM seed) = some t →
      ¬ (pool (hashAt u) seed t).Nonempty)
    (pin : ∀ y ∈ inactivePinSet seed adv n T u w, z y = u y) :
    auxiliaryLoad seed ((requests seed T (replayTape seed adv n w)).raw seed) u z = 0 := by
  classical
  unfold auxiliaryLoad
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  rcases p with ⟨x,z'⟩
  obtain ⟨hpair,haux⟩ := Finset.mem_filter.mp hp
  change z' = z at haux
  subst z'
  have hx := other_pair_mem_reference_candidates seed adv n T u hw x z hpair
  have htree := (Finset.mem_filter.mp hpair).2
  have preserve (q : Query)
      (hread : q ∈ asked (hashAt u) (makeTopM seed) ∨
        ∃ t : Contest.Top, evalWithAnswerFn (hashAt u) (makeTopM seed) = some t ∧
          ∃ p, ∃ l : Fin 4, q ∈ asked (hashAt u) (probeM seed t p l.val)) :
      hashAt u q = hashAt (exchange runTable seed x.val (u,z)).1 q := by
    apply exchange_agree_of_pinned_coordinate
    intro y hy hm
    subst q
    exact pin y (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ⟨x,hx,htree,hm⟩, hread⟩)
  cases ht : evalWithAnswerFn (hashAt u) (makeTopM seed) with
  | none =>
      exact other_pair_excluded_of_missing_top seed adv n T u z hw x ht
        (fun q hq => preserve q (Or.inl hq)) hpair
  | some t =>
      exact other_pair_excluded_of_empty_pool seed adv n T u z hw x t ht (inactive t ht)
        (fun q hq => preserve q (Or.inl hq))
        (fun p l q hq => preserve q (Or.inr ⟨t,ht,p,l,hq⟩)) hpair

/-- The pinned cylinder always includes the reference auxiliary table.
The fraction under a uniform draw is A^(-|inactivePinSet|). -/
theorem inactive_pin_cylinder_card (T : Targets D) (u : D → Answer)
    (w : (D → Answer) → Tape) :
    Nat.card {z : D → Answer // ∀ y ∈ inactivePinSet seed adv n T u w, z y = u y} =
      Fintype.card Answer ^ Nat.card {y : D // y ∉ inactivePinSet seed adv n T u w} := by
  classical
  exact FrozenMask.fibre_card (fun y : D => y ∈ inactivePinSet seed adv n T u w) u

#print axioms exchange_agree_of_pinned_coordinate
#print axioms inactive_pin_cylinder_zero
#print axioms inactive_pin_cylinder_card

/-- On a non-tree address the raw event never consults the tree-word
specification. Retain the properness and wire-cost conditions: selection
and activity alone do not characterize a raw event by definition. -/
theorem non_tree_event_targets_irrelevant (T T' : Targets D) (v : Hash → Visits)
    (h : Hash) (x : D) (hn : ¬ treeAddress x.val) :
    ((requests seed T v).raw seed).event h x ↔
      ((requests seed T' v).raw seed).event h x := by
  simp [Trace.raw, requests, hn]

/-- The entire non-tree pair set is invariant under changing the tree
targets, not just its cardinality. This does not replace the screened
specification in the final budget: the observed term also sees tree rows. -/
theorem other_pairs_targets_irrelevant (T T' : Targets D) (v : Hash → Visits)
    (u : D → Answer) :
    otherPairs seed ((requests seed T v).raw seed) u =
      otherPairs seed ((requests seed T' v).raw seed) u := by
  classical
  ext p
  rcases p with ⟨x,z⟩
  by_cases hx : x ∈ treeCells D
  · simp [otherPairs, hx]
  · have hn : ¬ treeAddress x.val := fun ht =>
      hx (Finset.mem_filter.mpr ⟨Finset.mem_attach _ x, ht⟩)
    have hp : ((requests seed T v).raw seed).paid =
        ((requests seed T' v).raw seed).paid := rfl
    have hs : ((requests seed T v).raw seed).seen =
        ((requests seed T' v).raw seed).seen := rfl
    have he := non_tree_event_targets_irrelevant seed T T' v
      (hashAt (exchange runTable seed x.val (u,z)).1) x hn
    simp only [otherPairs, Redraw.unseen, Redraw.unpaid, Redraw.rowsOf, referenceRow,
      Finset.mem_filter, Finset.mem_product, Finset.mem_attach, Finset.mem_univ,
      true_and, and_assoc, hp, hs, he]

/-- Live tables with identical top, pool and root key use the same tape
slot. This removes one dependency on table completion, not the dependence
of the visits computation on the exchanged hash. -/
theorem live_tape_slot_eq_of_key_summary (g₀ g₁ : D → Answer) (t : Contest.Top)
    (h₀ : evalWithAnswerFn (hashAt g₀) (makeTopM seed) = some t)
    (h₁ : evalWithAnswerFn (hashAt g₁) (makeTopM seed) = some t)
    (hp : (pool (hashAt g₀) seed t).Nonempty)
    (he : pool (hashAt g₀) seed t = pool (hashAt g₁) seed t)
    (hk : rootPK (hashAt g₀) t = rootPK (hashAt g₁) t) :
    slot (tapes seed adv n D) g₀ = slot (tapes seed adv n D) g₁ := by
  apply slot_same
  unfold tapes
  rw [same_tape (hashAt g₀) seed t adv n (hashAt g₁) h₀ h₁ hp he hk]

#print axioms non_tree_event_targets_irrelevant
#print axioms other_pairs_targets_irrelevant
#print axioms live_tape_slot_eq_of_key_summary

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
