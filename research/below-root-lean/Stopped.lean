import CodeWLowerJointGhost

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open S2795.Red (asked asked_bind asked_hQuery asked_pure)
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ftsRoundsM ftsVerifyRoundsM ftsSignM walk Route.index
  Route.sibling wire address base decode known makeTopM

variable (h : Hash) (seed : Seed) (t : Contest.Top) (adv : Adversary sizes) (n : ℕ)
  (a : Message → Answer) (f : Fibers) (v : Values) (P : Bgs4.Ext2899.R97.Prm Counter Digest)
namespace Ring
variable (r : Route)
open Bgs4.Security.WaveD.Kernel (fr fr_le_fr)
open S2795.Red (card_range_mul_filter card_true probEvent_uniform_toNat toNat_extract)
open Bgs4.Ext2899.R97 (ev_const ev_const_mul)
open Bgs4.Security.WaveD.Kernel (fr_add fr_ne_top)

namespace Joint

variable (s : Signer) (p : Script) (rem sr : ℕ) (D : Finset Query)
    (z : Block) (pick : Block → Block) (plan : Block → Test)

open Classical
noncomputable section

def atVisit (w : Hash × Hash) (q : Query) :=
  ∃ z, Eligible z ∧ q = asQuery z ∧ fires (w.1 (asQuery (pick z))) (w.2 q) (plan z)

/-- Include the first charged visit and discard the continuation. -/
def stop (w : Hash × Hash) : List Query → List Query
  | [] => []
  | q::qs => if atVisit pick plan w q then [q] else q :: stop w qs

def stopped (w : Hash × Hash) :=
  stop pick plan w (others (base w.2 f v) s p rem sr)

theorem replace_eq (replacement : Hash) (w : Hash × Hash) (q : Query)
    (hn : ¬atVisit pick plan w q) :
    planted pick plan replacement w q = w.2 q := by
  unfold planted
  split
  · obtain ⟨z,hz,hq,h⟩ := ‹∃ _, _›
    exact False.elim (hn ⟨z,hz,hq,h _⟩)
  · rfl

theorem atVisit_eq (replacement : Hash) (w : Hash × Hash) (q : Query) :
    atVisit pick plan (w.1,planted pick plan replacement w) q ↔ atVisit pick plan w q := by
  by_cases hc : ∃ z, Eligible z ∧ q = asQuery z ∧
      ∀ y, fires (w.1 (asQuery (pick z))) y (plan z)
  · obtain ⟨z,hz,hq,h⟩ := hc
    exact iff_of_true ⟨z,hz,hq,h _⟩ ⟨z,hz,hq,h _⟩
  · simp only [atVisit, planted, if_neg hc]

theorem stop_coupled (replacement : Hash) (w : Hash × Hash) :
    stopped f v s p rem sr pick plan (w.1,planted pick plan replacement w) =
      stopped f v s p rem sr pick plan w := by
  unfold stopped
  dsimp only
  induction p generalizing rem sr with
  | finish z => rw [other_fin,other_fin,stop,stop]
  | sign m k ih =>
    cases rem with
    | zero => rw [others,others] <;> simp [stop]
    | succ rem =>
      cases sr with
      | zero => rw [others,others] <;> simp [stop]
      | succ sr =>
        rw [other_sign,other_sign]
        exact ih (s m) rem sr
  | hash q k ih =>
    cases rem with
    | zero => rw [others,others,stop,stop]
    | succ rem =>
      rw [other_hash,other_hash]
      cases hq : address q with
      | some point =>
        have hb : base (planted pick plan replacement w) f v q = base w.2 f v q := by
          rw [← (address_iff ..).mp hq,base_at,base_at]
        rw [Option.elim_some,Option.elim_some,hb]
        exact ih _ rem sr
      | none =>
        rw [Option.elim_none,Option.elim_none,stop,stop,atVisit_eq]
        by_cases hv : atVisit pick plan w q
        · rw [if_pos hv, if_pos hv]
        have hb : base (planted pick plan replacement w) f v q = base w.2 f v q := by
          rw [base_none _ _ _ hq,base_none _ _ _ hq,replace_eq pick plan replacement w q hv]
        rw [if_neg hv, if_neg hv, hb, ih (base w.2 f v q) rem sr]

theorem stop_detects (w : Hash × Hash) :
    anyHit f v s p rem sr pick plan w ↔
      ∃ q ∈ stopped f v s p rem sr pick plan w, atVisit pick plan w q := by
  have aux (xs : List Query) :
      (∃ q ∈ xs, atVisit pick plan w q) ↔
      ∃ q ∈ stop pick plan w xs, atVisit pick plan w q := by
    induction xs with
    | nil => simp [stop]
    | cons q qs ih =>
      by_cases h : atVisit pick plan w q
      · exact iff_of_true ⟨q,List.mem_cons_self,h⟩ ⟨q,by rw [stop, if_pos h]; simp,h⟩
      simp only [stop, if_false, List.mem_cons, or_and_right, exists_or, exists_eq_left, h, false_or, ih]
  rw [stopped, ← aux]
  constructor
  · rintro ⟨z,⟨hz,hv⟩,hf⟩
    exact ⟨asQuery z,hv,z,hz,rfl,hf⟩
  · rintro ⟨_,hv,z,hz,rfl,hf⟩
    exact ⟨z,⟨hz,hv⟩,hf⟩

theorem planted_hit_iff (replacement : Hash) (w : Hash × Hash) :
    anyHit f v s p rem sr pick plan (w.1,planted pick plan replacement w) ↔
      anyHit f v s p rem sr pick plan w := by
  rw [stop_detects,stop_detects,stop_coupled]
  simp only [atVisit_eq]

theorem stop_sub (w : Hash × Hash) (xs : List Query) :
    stop pick plan w xs ⊆ xs := by
  induction xs with
  | nil => exact List.Subset.refl _
  | cons x xs ih =>
    rw [stop]
    split
    · intro y hy
      exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hy))
    · exact List.cons_subset_cons _ ih

/-- Preserve the credit for salt probes and root pairs, computed on
the stopped planted transcript rather than an independent full run. -/
def reserved (w : Hash × Hash) : ENNReal :=
  let xs := stopped f v s p rem sr pick plan w
  rate * ((probes xs).card + (rootPairs t xs).card : ℕ)

set_option linter.constructorNameAsVariable false in
theorem roots_mono (xs ys : List Query) (hsub : ys ⊆ xs) :
    (rootPairs t ys).card ≤ (rootPairs t xs).card := by
  apply Finset.card_le_card
  unfold rootPairs
  intro r hr
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hr ⊢
  exact And.intro hr.1 (hsub hr.2)

theorem joint_room (replacement : Hash) (w : Hash × Hash) :
    remaining t f v s p rem sr w.2 +
        reserved t f v s p rem sr pick plan (w.1,planted pick plan replacement w) ≤
      rate * rem := by
  simp only [reserved, stop_coupled, remaining, ← mul_add, ← Nat.cast_add]
  apply mul_le_mul_right
  apply Nat.cast_le.mpr
  let xs := others (base w.2 f v) s p rem sr
  let ys := stopped f v s p rem sr pick plan w
  have hsub : ys ⊆ xs := stop_sub pick plan w xs
  have hpr : (probes ys).card ≤ (probes xs).card := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hm)),hr⟩
  have hrt := roots_mono t xs ys hsub
  have hc := roots_fit t xs
  have hl : xs.length ≤ rem := other_length (base w.2 f v) s p rem sr
  change xs.length - (probes xs).card - (rootPairs t xs).card +
    ((probes ys).card + (rootPairs t ys).card) ≤ rem
  omega

theorem stopped_global (hd : Full D) (replacement : Hash × Hash → Hash) :
    let plug := fun w : Hash × Hash => (w.1,planted pick plan (replacement w) w)
    Pr[fun w => anyHit f v s p rem sr pick plan (plug w) | worlds D] +
        expectedValue (worlds D) (fun w => reserved t f v s p rem sr pick plan (plug w)) ≤
      rate * rem := by
  dsimp only
  refine (add_le_add (planted_bound t f v s p rem sr D pick plan hd replacement).1 le_rfl).trans ?_
  have he : expectedValue (drawHash D) (remaining t f v s p rem sr) =
      expectedValue (worlds D) (fun w => remaining t f v s p rem sr w.2) := by
    rw [worlds,expectedValue_bind]
    simp only [expectedValue_map, ev_const]
  rw [he,← expectedValue_add,← ev_const (worlds D) (rate * rem)]
  exact expectedValue_mono_of_support fun w _ =>
    joint_room t f v s p rem sr pick plan (replacement w) w

end
end Joint
end Ring
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
