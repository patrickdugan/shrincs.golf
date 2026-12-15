import CodeWLowerGhost
import LayerPrice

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

/-- Both the input and output tests are charged to the same visit. -/
inductive Test where
  | skip
  | terminal (i : ℕ) (x target : Node)
  | chain (guard : Bool) (x target : Node)
  | parent (target : Node)
  | merkle (target : Node)
  | word (l : Fin 4) (digits : List ℕ) (sibling : Node)

def fires (u y : Answer) : Test → Prop
  | .skip => False
  | .terminal i x target => halfOut i u = x ∨ reduce guardRadix y = target
  | .chain guard x target => reduce (if guard then guardRadix else chainRadix) u = x ∨
      reduce chainRadix y = target
  | .parent target => HT.parentNode y = target
  | .merkle target => reduce merkleRadix y = target
  | .word l digits sibling => ∃ (s : HTFields) (c : ℕ),
      HT.decodeWord l.val y = some (digits,c) ∧ HT.joinLeaf s l.val c = some sibling

theorem only_output {E : Answer → Prop} (he : Pr[E | fresh] ≤ rate) :
    Pr[fun z => E z.2 | twoDraws] ≤ rate := by
  have h := joint_independent (fun _ => True) E
  simp only [true_and] at h
  rw [h]
  exact (mul_le_of_le_one_left' probEvent_le_one).trans he

theorem joint_mass (j : Test) :
    Pr[fun z => fires z.1 z.2 j | twoDraws] ≤ rate := by
  cases j with
  | skip => exact (probEvent_eq_zero_iff.mpr (fun _ _ h => h)).le.trans zero_le
  | terminal i x y => exact Inspection.terminal_mass y i x
  | chain g x y =>
    exact Inspection.chain_mass _ y (by cases g; exact Or.inl rfl; exact Or.inr rfl) x
  | parent y => exact only_output (one_parent y)
  | merkle y => exact only_output (one_merkle y)
  | word l digits sib => exact only_output (one_layer_word l.isLt digits sib)

def Eligible (z : Block) := TreeTag (asQuery z) ∧ ∀ r, asQuery z ≠ rootWire r

theorem room (xs : List Query) (s : Finset Block)
    (hs : ∀ z ∈ s, Eligible z ∧ asQuery z ∈ xs) :
    (probes xs).card + s.card + (rootPairs t xs).card ≤ xs.length := by
  classical
  let ys := s.image asQuery
  have dis : Disjoint (probes xs) ys := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨-,k,m,he⟩ := Finset.mem_filter.mp hq
    have hg := (hs z hz).1.1
    rw [← he,TreeTag,Budget.salt_tag] at hg
    exact (by decide : ¬5 ≤ 2) hg
  have hcard : ((probes xs) ∪ ys).card = (probes xs).card + s.card := by
    rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ query_inj]
  rw [← hcard]
  refine separate_card xs _ _ rootWire rootWire_inj ?_ ?_ ?_
  · intro q hq
    rcases Finset.mem_union.mp hq with hm|hm
    · exact List.mem_toFinset.mp (Finset.mem_filter.mp hm).1
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hm
      exact (hs z hz).2
  · unfold rootPairs
    exact paid_mem _ rootWire (nodes t.pair) xs
  · intro r hr
    rcases Finset.mem_union.mp hr with hm|hm
    · obtain ⟨-,k,m,he⟩ := Finset.mem_filter.mp hm
      exact salt_separate r k m he
    · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hm
      exact (hs z hz).1.2 r he

variable (s : Signer) (p : Script) (rem sr : ℕ) (D : Finset Query)
    (z : Block) (pick : Block → Block) (plan : Block → Test)

def visited (g : Hash) : Prop :=
  Eligible z ∧ asQuery z ∈ others (base g f v) s p rem sr

theorem visit_eq (g : Hash) (y : Answer) :
    visited f v s p rem sr z (Function.update g (asQuery z) y) ↔ visited f v s p rem sr z g := by
  apply and_congr_right
  intro hz
  have ha : address (asQuery z) = none := by
    cases he : address (asQuery z) with
    | none => rfl
    | some pt => exact False.elim (message_low pt (by rw [(address_iff ..).mp he]; exact hz.1))
  refine same_visit _ _ _ ha ?_ s p rem sr
  intro q hq
  cases hx : address q with
  | none => rw [base_none _ _ _ hx,base_none _ _ _ hx,Function.update_of_ne hq]
  | some pt => rw [← (address_iff ..).mp hx,base_at,base_at]

noncomputable def worlds : ProbComp (Hash × Hash) :=
  drawHash D >>= fun u => Prod.mk u <$> drawHash D

def charged (w : Hash × Hash) : Prop :=
  visited f v s p rem sr z w.2 ∧ fires (w.1 (asQuery (pick z))) (w.2 (asQuery z)) (plan z)

theorem joint_refresh (hd : Full D) (g : Hash × Hash → ENNReal) :
    expectedValue (worlds D) g =
      expectedValue (worlds D) fun w => expectedValue twoDraws fun a =>
        g (Function.update w.1 (asQuery (pick z)) a.1, Function.update w.2 (asQuery z) a.2) := by
  simp only [worlds,twoDraws,expectedValue_bind,expectedValue_map]
  rw [refresh D _ (hd (pick z))]
  apply expectedValue_congr_of_support
  intro u _
  rw [S2795.Red.Gen.ev_swap fresh (drawHash D)]
  rw [refresh D _ (hd z)]
  apply expectedValue_congr_of_support
  intro h _
  rw [S2795.Red.Gen.ev_swap]

theorem charged_price (hd : Full D) :
    Pr[charged f v s p rem sr z pick plan | worlds D] ≤
      rate * expectedValue (drawHash D) (fun h => unitCost (visited f v s p rem sr z h)) := by
  classical
  have hg (j : Hash → ENNReal) :
      expectedValue (drawHash D) j = expectedValue (worlds D) (fun w => j w.2) := by
    simp only [worlds,expectedValue_bind,expectedValue_map,ev_const]
  rw [hg,← ev_const_mul,← expectedValue_ite_one,joint_refresh D z pick hd]
  apply expectedValue_mono_of_support
  intro w _
  by_cases hv : visited f v s p rem sr z w.2
  · simp only [charged,visit_eq,hv,true_and,Function.update_self,expectedValue_ite_one,
      unitCost,if_true,mul_one]
    exact joint_mass (plan z)
  · simp only [charged,visit_eq,hv,false_and,unitCost,if_false,ev_const,mul_zero,le_refl]

def anyHit (w : Hash × Hash) :=
  ∃ z, charged f v s p rem sr z pick plan w

noncomputable def remaining (g : Hash) :=
  let xs := others (base g f v) s p rem sr
  rate * (xs.length - (probes xs).card - (rootPairs t xs).card : ℕ)

/-- All addresses share one source oracle and one transcript. No
independence of source answers at different blocks is required. -/
theorem shared_price (hd : Full D) :
    Pr[anyHit f v s p rem sr pick plan | worlds D] ≤
      expectedValue (drawHash D) (remaining t f v s p rem sr) := by
  classical
  refine le_trans ?_ ((probEvent_exists_finset_le_sum Finset.univ (worlds D)
    (fun z => charged f v s p rem sr z pick plan)).trans ?_)
  · exact probEvent_mono fun _ _ ⟨z,hz⟩ => ⟨z,Finset.mem_univ _,hz⟩
  refine (Finset.sum_le_sum fun z _ => charged_price f v s p rem sr D z pick plan hd).trans ?_
  rw [← Finset.mul_sum,← S2795.Cen.ev_sum,← ev_const_mul]
  apply expectedValue_mono_of_support
  intro g _
  rw [count_cost]
  apply mul_le_mul_right
  apply Nat.cast_le.mpr
  let xs := others (base g f v) s p rem sr
  let pool := Finset.univ.filter fun z => visited f v s p rem sr z g
  have hpool : ∀ z ∈ pool, Eligible z ∧ asQuery z ∈ xs := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  change pool.card ≤ xs.length - (probes xs).card - (rootPairs t xs).card
  have hr := room t xs pool hpool
  omega

include t in
theorem shared_cap (hd : Full D) :
    Pr[anyHit f v s p rem sr pick plan | worlds D] ≤ rate * rem := by
  refine (shared_price t f v s p rem sr D pick plan hd).trans ?_
  rw [← ev_const (drawHash D) (rate * rem)]
  apply expectedValue_mono_of_support
  intro g _
  unfold remaining
  apply mul_le_mul_right
  apply Nat.cast_le.mpr
  exact (Nat.sub_le ..).trans ((Nat.sub_le ..).trans (other_length _ _ _ _ _))

/-- Agreement on the observed non-message queries suffices even when
the continuation branches on the entire oracle answer. -/
theorem transfer (g g' : Hash)
    (he : ∀ q ∈ others (base g f v) s p rem sr, g q = g' q) :
    others (base g f v) s p rem sr = others (base g' f v) s p rem sr := by
  induction p generalizing rem sr with
  | finish z => rw [other_fin,other_fin]
  | sign m k ih =>
    cases rem with
    | zero => rw [others,others] <;> simp
    | succ rem =>
      cases sr with
      | zero => rw [others,others] <;> simp
      | succ sr =>
        rw [other_sign] at he
        rw [other_sign,other_sign]
        exact ih (s m) rem sr he
  | hash q k ih =>
    cases rem with
    | zero => rw [others,others]
    | succ rem =>
      rw [other_hash] at he
      rw [other_hash,other_hash]
      cases hq : address q with
      | some point =>
        have hb : base g f v q = base g' f v q := by
          have hq' := (address_iff ..).mp hq
          rw [← hq',base_at,base_at]
        rw [hq,Option.elim_some] at he
        rw [Option.elim_some,Option.elim_some,← hb]
        exact ih (base g f v q) rem sr he
      | none =>
        rw [hq,Option.elim_none] at he
        have hb : base g f v q = base g' f v q := by
          rw [base_none _ _ _ hq,base_none _ _ _ hq,he q List.mem_cons_self]
        rw [Option.elim_none,Option.elim_none,← hb]
        have ht := ih (base g f v q) rem sr (fun q' h => he q' (List.mem_cons_of_mem q h))
        rw [ht]

open Classical in
/-- At genuine input sites the independent answer can be replaced
arbitrarily. This operation uses the same hidden table for every site. -/
noncomputable def planted (replacement : Hash) (w : Hash × Hash) : Hash :=
  fun q => if ∃ z, Eligible z ∧ q = asQuery z ∧
    ∀ y, fires (w.1 (asQuery (pick z))) y (plan z) then replacement q else w.2 q

theorem first_hit (replacement : Hash) (w : Hash × Hash) :
    anyHit f v s p rem sr pick plan (w.1,planted pick plan replacement w) →
      anyHit f v s p rem sr pick plan w := by
  intro event
  by_contra no
  have hx (q : Query) (hq : q ∈ others (base w.2 f v) s p rem sr) :
      w.2 q = planted pick plan replacement w q := by
    unfold planted
    split
    · rename_i he
      obtain ⟨z,hz,rfl,hy⟩ := he
      exact False.elim (no ⟨z,⟨hz,hq⟩,hy _⟩)
    · rfl
  have he := transfer f v s p rem sr _ _ hx
  obtain ⟨z,⟨hz,hv⟩,hw⟩ := event
  change asQuery z ∈ others (base (planted pick plan replacement w) f v) s p rem sr at hv
  rw [← he] at hv
  apply no
  refine ⟨z,⟨hz,hv⟩,?_⟩
  rwa [hx _ hv]

include t in
/-- The visit count in this bound is computed before planting.
The event is measured on the transcript with every matching input
replaced, including arbitrary dependencies among the replacements. -/
theorem planted_bound (hd : Full D) (replacement : Hash × Hash → Hash) :
    let event := fun w : Hash × Hash =>
      anyHit f v s p rem sr pick plan (w.1,planted pick plan (replacement w) w)
    Pr[event | worlds D] ≤ expectedValue (drawHash D) (remaining t f v s p rem sr) ∧
      Pr[event | worlds D] ≤ rate * rem := by
  dsimp only
  have h := probEvent_mono (mx := worlds D)
    (fun w _ => first_hit f v s p rem sr pick plan (replacement w) w)
  exact ⟨h.trans (shared_price t f v s p rem sr D pick plan hd),
    h.trans (shared_cap t f v s p rem sr D pick plan hd)⟩

end Joint

end Ring
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
