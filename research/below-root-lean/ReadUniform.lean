import ReadExchange
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
attribute [local irreducible] ftsSignM wire

variable {D : Finset Query}

/-- Each fibre injects into each of the 2^256 disjoint answer fibres
by a replacement. Only closure at the specified coordinate is needed. -/
theorem table_marginal (space wins : Finset (D → Answer)) (a : D) (y : Answer)
    (sub : wins ⊆ space) (fixed : ∀ g ∈ wins, g a = y)
    (closed : ∀ g ∈ space, ∀ v, Function.update g a v ∈ space) :
    wins.card ≤ space.card / 2^256 := by
  have lower (s : Finset Nat) (hs : ∀ n ∈ s, n < 2^256) :
      wins.card*s.card ≤ (space.filter fun g => (g a).toNat ∈ s).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert n s hn ih =>
      let put := fun g : D → Answer => Function.update g a (BitVec.ofNat 256 n)
      have val (g) : (put g a).toNat = n := by
        simp only [put,Function.update_self,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (hs n (Finset.mem_insert_self _ _))]
      have inj : Set.InjOn put (wins : Set (D → Answer)) := by
        intro f hf g hg he
        funext b
        by_cases hb : b = a
        · subst b; exact (fixed f hf).trans (fixed g hg).symm
        · simpa only [put,Function.update_of_ne hb] using congrFun he b
      let old := space.filter fun g => (g a).toNat ∈ s
      have dis : Disjoint (wins.image put) old := by
        apply Finset.disjoint_left.mpr
        intro g hg h
        obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hg
        exact hn ((val f) ▸ (Finset.mem_filter.mp h).2)
      have small : wins.image put ∪ old ⊆
          space.filter fun g => (g a).toNat ∈ insert n s := by
        intro g hg
        rcases Finset.mem_union.mp hg with h|h
        · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
          exact Finset.mem_filter.mpr ⟨closed _ (sub hf) _,Finset.mem_insert.mpr (Or.inl (val _))⟩
        · obtain ⟨hw,hm⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨hw,Finset.mem_insert_of_mem hm⟩
      have c := Finset.card_le_card small
      rw [Finset.card_union_of_disjoint dis,Finset.card_image_iff.mpr inj] at c
      rw [Finset.card_insert_of_notMem hn,Nat.mul_add,Nat.mul_one,Nat.add_comm]
      exact (Nat.add_le_add_left (ih fun k hk => hs k (Finset.mem_insert_of_mem hk)) _).trans c
  have h := lower (Finset.range (2^256)) (fun _ hn => Finset.mem_range.mp hn)
  rw [Finset.card_range] at h
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (h.trans (Finset.card_filter_le _ _))

variable {M : Type → Type} [Monad M] {call : Block → M Answer}
  (atTable : (D → Answer) → Run call) (seed : Seed) (q : Query)

/-- Price the complete adaptive input event on a fresh finite table.
Every source is looked up at its own coordinate of the second table. -/
theorem exchange_rate (f : D → Answer) (space wins : Finset (D → Answer))
    (locality : ∀ f g b, (∀ a : D, a.val = asQuery b → f a = g a) →
       (atTable f).out (call b) = (atTable g).out (call b))
    (lookup : ∀ g b (a : D), a.val = asQuery b → (atTable g).out (call b) = g a)
    (full : ∀ b y side, cylinder (atTable f) seed q side (b,y) → asQuery b ∈ D)
    (sub : wins ⊆ space)
    (closed : ∀ g ∈ space, ∀ a y, Function.update g a y ∈ space)
    (win : ∀ g ∈ wins, let v := atTable (exchange atTable seed q (f,g)).1
      ∃ r i, i < 50 ∧ Consumes r i (fieldValue (packFts (v.out (ftsSignM call r seed))) i) q) :
    wins.card * (135*2^179) ≤ space.card * (2^59+135) := by
  let runs := fun g => atTable (exchange atTable seed q (f,g)).1
  have cap (b : Block) (y : Answer) (_ : asQuery b ≠ q)
      (hc : ∃ side, cylinder (atTable f) seed q side (b,y)) :
      (wins.filter fun g => (runs g).out (call b) = y).card ≤ space.card / 2^256 := by
    obtain ⟨side,hc⟩ := hc
    let a : D := ⟨asQuery b,full b y side hc⟩
    have h : redrawAt atTable seed q f a.val := by
      obtain ⟨r,i,hi,_,he,hx⟩ := hc
      exact Or.inr ⟨r,i,_,hi,hx,congrArg asQuery he⟩
    refine table_marginal space _ a y ((Finset.filter_subset _ _).trans sub) ?_
      (fun g hg => closed g hg a)
    intro g hg
    have he := (Finset.mem_filter.mp hg).2
    unfold runs at he
    rw [lookup _ b a rfl] at he
    simpa only [exchange,if_pos h] using he
  have bound := vector_rate (atTable f) seed q runs wins _ cap (fun g hg =>
    ⟨exchange_away atTable seed q locality f g,win g hg⟩)
  apply bound.trans
  rw [Nat.mul_comm (2^59+135),← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

#print axioms table_marginal
#print axioms exchange_rate

/-- Tags of the four upper-tree queries (step, folded leaf, parent and
word). The consuming FTS query has byte 64 for every route. -/
def treeAddress (a : Query) : Prop :=
  ∃ tag l tr idx c st ctr x y z, 5 ≤ tag ∧ tag ≤ 8 ∧
    a = asQuery (HT.block tag l tr idx c st ctr x y z)

theorem tree_not_input {a : Query} (ha : treeAddress a)
    {r : Route} {i : Nat} {x : Node} (hc : Consumes r i x a) : False := by
  obtain ⟨tag,l,tr,idx,c,st,ctr,u,v,w,hlo,hhi,rfl⟩ := ha
  obtain ⟨b,d,he,_⟩ := read_wire hc
  have inj (a b : Block) (e : asQuery a = asQuery b) : a = b := by
    unfold asQuery at e
    cases e
    rfl
  have eq : HT.block tag l tr idx c st ctr u v w = wire (consumer r i) b d := by
    exact inj _ _ he
  have h := wire_tag (consumer r i) b d
  rw [← eq,HT.block,BitVec.toNat_ofNat] at h
  omega

theorem table_tests (a : D) (space wins : Finset (D → Answer))
    (tests : Finset Answer)
    (closed : ∀ g ∈ space, ∀ y, Function.update g a y ∈ space)
    (sub : wins ⊆ space) (hit : ∀ g ∈ wins, g a ∈ tests)
    : wins.card ≤ space.card / 2^256 * tests.card := by
  have bound (s : Finset Answer) :
      (wins.filter fun g => g a ∈ s).card ≤ space.card / 2^256 * s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert y s hy ih =>
      have incl : (wins.filter fun g => g a ∈ insert y s) ⊆
          (wins.filter fun g => g a = y) ∪ (wins.filter fun g => g a ∈ s) := by
        intro g hg
        obtain ⟨hw,hm⟩ := Finset.mem_filter.mp hg
        rcases Finset.mem_insert.mp hm with h|h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,h⟩)
      rw [Finset.card_insert_of_notMem hy,Nat.mul_add,Nat.mul_one,Nat.add_comm]
      exact (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (table_marginal space _ a y ((Finset.filter_subset _ _).trans sub)
          (fun _ h => (Finset.mem_filter.mp h).2) closed) ih))
  have h := bound tests
  rw [Finset.filter_true_of_mem hit] at h
  exact h

#print axioms table_tests

/-- A reference-table test on the exchanged upper query. No conditioning
on the complement of a successful input event is required. -/
theorem upper_marginal (a : D) (space wins : Finset (D → Answer))
    (tests : Finset Answer)
    (closed : ∀ g ∈ space, ∀ y, Function.update g a y ∈ space)
    (sub : wins ⊆ space) (hit : ∀ g ∈ wins, g a ∈ tests)
    (cost : tests.card * (135*2^179) ≤ 2^256 * (2^59+135)) :
    wins.card * (135*2^179) ≤ space.card * (2^59+135) := by
  have h := table_tests a space wins tests closed sub hit
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [Nat.mul_assoc]
  refine (Nat.mul_le_mul_left _ cost).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

variable (f : D → Answer) (space : Finset (D → Answer)) (tests : D → Finset Answer)
  (locality : ∀ f g b, (∀ a : D, a.val = asQuery b → f a = g a) →
     (atTable f).out (call b) = (atTable g).out (call b))
  (lookup : ∀ g b (a : D), a.val = asQuery b → (atTable g).out (call b) = g a)
  (full : ∀ (a : D) b y side, cylinder (atTable f) seed a.val side (b,y) → asQuery b ∈ D)
  (closed : ∀ g ∈ space, ∀ a y, Function.update g a y ∈ space)
  (cost : ∀ a : D, treeAddress a.val →
    (tests a).card * (135*2^179) ≤ 2^256 * (2^59+135))

def mixedHit (a : D) (g : D → Answer) : Prop :=
  (treeAddress a.val ∧ g a ∈ tests a) ∨
  let v := atTable (exchange atTable seed a.val (f,g)).1
  ∃ r i, i < 50 ∧ Consumes r i (fieldValue (packFts (v.out (ftsSignM call r seed))) i) a.val

include locality lookup full closed cost in
theorem mixed_rate (a : D) (wins : Finset (D → Answer)) (sub : wins ⊆ space)
    (win : ∀ g ∈ wins, mixedHit atTable seed f tests a g) :
    wins.card * (135*2^179) ≤ space.card * (2^59+135) := by
  by_cases ht : treeAddress a.val
  · refine upper_marginal a space wins (tests a) (fun g hg => closed g hg a) sub ?_ (cost a ht)
    intro g hg
    rcases win g hg with h|⟨r,i,_,hc⟩
    · exact h.2
    · exact (tree_not_input ht hc).elim
  exact exchange_rate atTable seed a.val f space wins locality lookup (full a) sub closed
    fun g hg => (win g hg).resolve_left (fun h => ht h.1)

#print axioms tree_not_input
#print axioms upper_marginal
#print axioms mixed_rate

include locality lookup full closed cost in
theorem mixed_count (cells : Finset D) (wins : Finset (D × (D → Answer)))
    (member : ∀ z ∈ wins, z.1 ∈ cells)
    (sub : ∀ z ∈ wins, z.2 ∈ space)
    (win : ∀ z ∈ wins, mixedHit atTable seed f tests z.1 z.2) :
    wins.card * (135*2^179) ≤ cells.card * (space.card * (2^59+135)) := by
  induction cells using Finset.induction_on generalizing wins with
  | empty =>
    have h : wins = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
      Finset.notMem_empty _ (member z hz)
    simp [h]
  | @insert a cells ha ih =>
    let same := wins.filter (fun z => z.1 = a)
    let rest := wins.filter (fun z => ¬z.1 = a)
    have parts : same.card + rest.card = wins.card :=
      Finset.card_filter_add_card_filter_not (fun z : D × (D → Answer) => z.1 = a)
    have inj : Set.InjOn Prod.snd (same : Set (D × (D → Answer))) := by
      intro x hx y hy eq
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) eq
    have hrate := mixed_rate atTable seed f space tests locality lookup full closed cost
      a (same.image Prod.snd) (by
        intro g hg
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hg
        exact sub _ (Finset.mem_filter.mp hz).1) (by
        intro g hg
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨hw,he⟩ := Finset.mem_filter.mp hz
        rw [← he]
        exact win z hw)
    rw [Finset.card_image_iff.mpr inj] at hrate
    have hrest := ih rest (by
      intro z hz
      obtain ⟨hw,hne⟩ := Finset.mem_filter.mp hz
      exact (Finset.mem_insert.mp (member z hw)).resolve_left hne)
      (fun z hz => sub z (Finset.mem_filter.mp hz).1)
      (fun z hz => win z (Finset.mem_filter.mp hz).1)
    rw [← parts,Nat.add_mul,Finset.card_insert_of_notMem ha,Nat.add_mul,Nat.one_mul,
      Nat.add_comm (cells.card * _)]
    exact Nat.add_le_add hrate hrest

/- Count the actual successful redraws at newly visible cells. This permits
arbitrarily many sensitive addresses if their combined mass is small.
The unused observed budget is available before charging the residual. -/
include locality lookup full closed cost in
theorem mixed_unseen (seen : Finset D) (wins : Finset (D × (D → Answer)))
    (sub : ∀ z ∈ wins, z.2 ∈ space)
    (win : ∀ z ∈ wins, mixedHit atTable seed f tests z.1 z.2)
    (free rem : Nat)
    (eligible : ((wins.filter fun z => z.1 ∈ seen).image Prod.fst).card ≤ free)
    (sensitive :
      (wins.filter fun z => z.1 ∉ seen).card * (135*2^179) ≤
        (free - ((wins.filter fun z => z.1 ∈ seen).image Prod.fst).card + rem / 28445) *
          (space.card * (2^59+135))) :
    wins.card * (135*2^179) ≤ (free + rem / 28445) * (space.card * (2^59+135)) := by
  let obs := wins.filter fun z => z.1 ∈ seen
  have visible := mixed_count atTable seed f space tests locality lookup full closed cost
    (obs.image Prod.fst) obs (fun _ h => Finset.mem_image_of_mem _ h)
    (fun z hz => sub z (Finset.mem_filter.mp hz).1)
    (fun z hz => win z (Finset.mem_filter.mp hz).1)
  have h := Nat.add_le_add visible sensitive
  rw [← Nat.add_mul,← Nat.add_mul,← Nat.add_assoc, Nat.add_sub_of_le eligible] at h
  exact (show obs.card + (wins.filter fun z => z.1 ∉ seen).card = wins.card from
    Finset.card_filter_add_card_filter_not (fun z : D × (D → Answer) => z.1 ∈ seen)) ▸ h

#print axioms mixed_count
#print axioms mixed_unseen

/- Lift a union of tagged cells to the original uniform experiment.
Different reference tables may choose different paid sets. Reversing
the exchange maps each charged pair back to an original successful
table and its auxiliary draw. Multiple witnesses need no tie-breaking. -/
include locality in
theorem exchange_union (wins : Finset (D → Answer))
    (rows : (D → Answer) → Finset (D × (D → Answer)))
    (budget : (D → Answer) → Nat)
    (nonempty : space.Nonempty)
    (cover : ∀ u ∈ wins, ∀ v ∈ space, ∃ a : D,
      let p := exchange atTable seed a.val (u,v)
      p.1 ∈ space ∧ (a,p.2) ∈ rows p.1)
    (charge : ∀ u ∈ space, (rows u).card * (135*2^179) ≤
      budget u * (space.card * (2^59+135))) :
    wins.card * (135*2^179) ≤ (∑ u ∈ space, budget u) * (2^59+135) := by
  let back := fun (u : D → Answer) (z : D × (D → Answer)) =>
    exchange atTable seed z.1.val (u,z.2)
  let hits := fun u => (rows u).image (back u)
  have sub : wins ×ˢ space ⊆ space.biUnion hits := by
    rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp h
    obtain ⟨a,hp,hr⟩ := cover u hu v hv
    exact Finset.mem_biUnion.mpr ⟨_,hp,Finset.mem_image.mpr
      ⟨_,hr,exchange_twice atTable seed a.val locality (u,v)⟩⟩
  have count := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  rw [Finset.card_product] at count
  apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr nonempty)
  rw [Nat.mul_right_comm wins.card,Nat.mul_right_comm (∑ u ∈ space, budget u),
    Nat.mul_assoc (∑ u ∈ space, budget u)]
  refine (Nat.mul_le_mul_right _ count).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun u hu =>
    (Nat.mul_le_mul_right _ Finset.card_image_le).trans (charge u hu)

#print axioms exchange_union


/-- The four upper tree answer shapes. A word is specified before
unranking by its packed residue (rank plus carry times NX). -/
inductive UpperShape where
  | chain (x : Node)
  | leaf (x : Node)
  | parent (x : Node)
  | word (l residue : Nat)

def UpperShape.passes (target : UpperShape) (a : Answer) : Prop :=
  match target with
  | .chain x => reduce chainRadix a = x
  | .leaf x => reduce merkleRadix a = x
  | .parent x => HT.parentNode a = x
  | .word l residue =>
      a.toNat % 2^144 < KH * (CT l * NX l) ∧
      a.toNat % 2^144 % (CT l * NX l) = residue

private theorem fibre_cap (s : Finset Answer) (n : Nat) (index : Answer → Nat)
    (bound : ∀ a ∈ s, index a < n)
    (inj : ∀ a ∈ s, ∀ b ∈ s, index a = index b → a = b)
    (pay : n * (135*2^179) ≤ 2^256 * (2^59+135)) :
    s.card * (135*2^179) ≤ 2^256 * (2^59+135) := by
  have le : s.card ≤ (Finset.range n).card :=
    Finset.card_le_card_of_injOn index (fun a h => Finset.mem_range.mpr (bound a h)) inj
  rw [Finset.card_range] at le
  exact (Nat.mul_le_mul_right _ le).trans pay

private theorem recover {n x y : Nat} (r : x % n = y % n) (q : x / n = y / n) :
    x = y := by
  rw [← Nat.mod_add_div x n,r,q,Nat.mod_add_div]

private theorem fields {n a b c d : Nat} (ha : a < n) (hc : c < n)
    (e : a + n*b = c + n*d) : a = c ∧ b = d := by
  have hp : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have h := congrArg (fun x => x%n) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at h
  rw [h] at e
  exact ⟨h,Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel e)⟩

theorem upper_shape_price (target : UpperShape) (s : Finset Answer)
    (passes : ∀ a ∈ s, target.passes a) :
    s.card * (135*2^179) ≤ 2^256 * (2^59+135) := by
  cases target with
  | chain x =>
    exact (Nat.mul_le_mul_right _ (reduce_count _ (Or.inl rfl) x s passes)).trans (by decide)
  | leaf x =>
    refine fibre_cap s (2^256 / merkleRadix + 1) (fun a => a.toNat / merkleRadix)
      ?_ ?_ (by decide)
    · intro a _
      exact Nat.lt_succ_of_le (Nat.div_le_div_right a.isLt.le)
    · intro a ha b hb he
      have h := congrArg BitVec.toNat ((passes a ha).trans (passes b hb).symm)
      have small (z : Answer) : z.toNat % merkleRadix < 2^129 :=
        (Nat.mod_lt _ (by decide : 0 < merkleRadix)).trans_le (by decide)
      simp only [reduce,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small _)] at h
      exact BitVec.eq_of_toNat_eq (recover h he)
  | parent x =>
    -- The two discarded slices have widths 8 and 64. Store those
    -- bits together with the quotient of the reduced 64-bit slice.
    refine fibre_cap s ((2^64 / 135 + 1)*2^72) (fun a =>
      (a.toNat / 2^120 % 2^8 + 2^8*(a.toNat / 2^192)) +
        2^72*((a.toNat / 2^128 % 2^64) / 135)) ?_ ?_ (by decide)
    · intro a _
      have := a.isLt
      omega
    · intro a ha b hb he
      have h := congrArg BitVec.toNat ((passes a ha).trans (passes b hb).symm)
      simp only [HT.parentNode,BitVec.toNat_ofNat,BitVec.extractLsb'_toNat,
        Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one,A] at h
      have sm (y : Answer) :
          y.toNat % 2^120 + (y.toNat / 2^128 % 2^64 % 135)*2^120 < 2^129 := by
        have hl := Nat.mod_lt y.toNat (by decide : 0 < 2^120)
        have hu := Nat.mod_lt (y.toNat / 2^128 % 2^64) (by decide : 0 < 135)
        omega
      rw [Nat.mod_eq_of_lt (sm a),Nat.mod_eq_of_lt (sm b),Nat.mul_comm _ (2^120),
        Nat.mul_comm _ (2^120)] at h
      have ⟨hl,hm⟩ := fields (Nat.mod_lt _ (by decide : 0 < 2^120))
        (Nat.mod_lt _ (by decide)) h
      have parts (y : Answer) :
          y.toNat / 2^120 % 2^8 + 2^8*(y.toNat / 2^192) < 2^72 := by
        have hy : y.toNat / 2^192 < 2^64 :=
          (Nat.div_lt_iff_lt_mul (by decide)).mpr y.isLt
        omega
      obtain ⟨hs,hq⟩ := fields (parts a) (parts b) he
      obtain ⟨hmiddle,hhi⟩ := fields (Nat.mod_lt _ (by decide : 0 < 2^8))
        (Nat.mod_lt _ (by decide)) hs
      apply BitVec.eq_of_toNat_eq
      apply recover hl
      apply recover hmiddle
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
      change a.toNat / 2^128 = b.toNat / 2^128
      apply recover (recover hm hq)
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
      exact hhi
  | word l r =>
    let d := CT l * NX l
    refine fibre_cap s (2^112*KH) (fun a =>
      a.toNat % 2^144 / d + KH * (a.toNat / 2^144)) ?_ ?_ (by decide)
    · intro a ha
      have h : a.toNat % 2^144 < KH * d := (passes a ha).1
      have hd : 0 < d := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt h)
      have hq := (Nat.div_lt_iff_lt_mul hd).mpr h
      have := a.isLt
      unfold KH A at *
      omega
    · intro a ha b hb he
      have limit (z : Answer) (hz : z ∈ s) : z.toNat % 2^144 / d < KH := by
        have h : z.toNat % 2^144 < KH * d := (passes z hz).1
        exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left
          ((Nat.zero_le _).trans_lt h))).mpr h
      have h1 := limit a ha
      have h2 := limit b hb
      have hm : a.toNat % 2^144 % d = b.toNat % 2^144 % d :=
        (passes a ha).2.trans (passes b hb).2.symm
      obtain ⟨hq,hhi⟩ := fields h1 h2 he
      exact BitVec.eq_of_toNat_eq (recover (recover hm hq) hhi)

#print axioms upper_shape_price

theorem tree_exchange (a : D) (ht : treeAddress a.val) (u v : D → Answer) :
    (exchange atTable seed a.val (u,v)).1 = Function.update u a (v a) := by
  funext b
  by_cases hb : b = a
  · subst b
    have h : redrawAt atTable seed a.val u a.val := Or.inl rfl
    simp only [exchange,if_pos h,Function.update_self]
  have h : ¬redrawAt atTable seed a.val u b.val := by
    rintro (he|⟨r,i,x,_,hc,_⟩)
    · exact hb (Subtype.ext he)
    · exact tree_not_input ht hc
  simp only [exchange,if_neg h,Function.update_of_ne hb]

#print axioms tree_exchange

variable (event : (D → Answer) → D → Prop)

/-- Exact rows in the reference experiment. Only the original table
must win. Its auxiliary draw need not win or induce the same visit. -/
noncomputable def referenceRow (u : D → Answer) : Finset (D × (D → Answer)) :=
  (D.attach ×ˢ space).filter fun z =>
    event (exchange atTable seed z.1.val (u,z.2)).1 z.1

include locality lookup in
theorem mixed_average
    (allTables : ∀ g, g ∈ space)
    (upper : (D → Answer) → D → Finset Answer)
    (seen : (D → Answer) → Finset D) (free : (D → Answer) → Nat) (rem : Nat)
    (sources : ∀ u (a : D) b y side,
      cylinder (atTable u) seed a.val side (b,y) → asQuery b ∈ D)
    (targets : ∀ u (a : D), treeAddress a.val →
      ∃ target : UpperShape, ∀ y ∈ upper u a, target.passes y)
    (classify : ∀ u (a : D), event u a → treeAddress a.val ∨
      ∃ r i, i < 50 ∧ Consumes r i
        (fieldValue (packFts ((atTable u).out (ftsSignM call r seed))) i) a.val)
    (stable : ∀ u (a : D), treeAddress a.val → event u a →
      ∀ y, u a ∈ upper (Function.update u a y) a)
    (eligible : ∀ u, let row := referenceRow atTable seed space event u
      ((row.filter fun z => z.1 ∈ seen u).image Prod.fst).card ≤ free u)
    (sensitive : ∀ u, let row := referenceRow atTable seed space event u
      (row.filter fun z => z.1 ∉ seen u).card * (135*2^179) ≤
        (free u - ((row.filter fun z => z.1 ∈ seen u).image Prod.fst).card + rem / 28445) *
          (space.card * (2^59+135))) :
    (space.filter fun u => ∃ a, event u a).card * (135*2^179) ≤
      (∑ u ∈ space, (free u + rem / 28445)) * (2^59+135) := by
  refine exchange_union atTable seed space locality _ (referenceRow atTable seed space event)
    (fun u => free u + rem / 28445) ⟨fun _ => 0,allTables _⟩ ?_ ?_
  · intro u hu v _
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hu).2
    refine ⟨a,allTables _,Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _,allTables _⟩,?_⟩⟩
    change event (exchange atTable seed a.val (exchange atTable seed a.val (u,v))).1 a
    rwa [exchange_twice atTable seed a.val locality]
  intro u _
  have price (a : D) (ht : treeAddress a.val) :
      (upper u a).card * (135*2^179) ≤ 2^256 * (2^59+135) := by
    obtain ⟨target,hit⟩ := targets u a ht
    exact upper_shape_price target _ hit
  refine mixed_unseen atTable seed u space (upper u) locality lookup (sources u)
    (fun _ _ _ _ => allTables _) price (seen u) _ (fun _ _ => allTables _) ?_
    (free u) rem (eligible u) (sensitive u)
  rintro ⟨a,v⟩ hz
  have he : event (exchange atTable seed a.val (u,v)).1 a := (Finset.mem_filter.mp hz).2
  rcases classify _ a he with ht|hi
  · refine Or.inl ⟨ht,?_⟩
    have h := stable _ a ht he (u a)
    simpa only [tree_exchange atTable seed a ht,Function.update_self,
      Function.update_idem,Function.update_eq_self] using h
  · exact Or.inr hi

#print axioms mixed_average

/-- Count mixed visits directly on the external list. In particular
tag 8 (word) and non-root tag 7 (parent) are allowed here, although
neither is Budget.Plain. Use images of the root pairs and reservations
under their respective injective query encodings. -/
theorem mixed_observed (xs : List Query) (cells : Finset D)
    (probes roots reserved : Finset Query)
    (probe : ∀ a ∈ probes, a ∈ xs ∧ a.2.toNat % 256 = 2)
    (root : ∀ a ∈ roots, a ∈ xs ∧ a.2.toNat % 256 = 7)
    (reserve : ∀ a ∈ reserved, a ∈ xs ∧ a.2.toNat % 256 = 64)
    (visit : ∀ a ∈ cells, a.val ∈ xs)
    (kind : ∀ a ∈ cells, (treeAddress a.val ∧ a.val ∉ roots) ∨
      ((∃ r i x, Consumes r i x a.val) ∧ a.val ∉ reserved)) :
    cells.card ≤ xs.length - probes.card - roots.card - reserved.card := by
  let used := cells.image (fun a : D => a.val)
  have separate (a : Query) (ha : a ∈ used) :
      a ∉ probes ∧ a ∉ roots ∧ a ∉ reserved := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    rcases kind b hb with ⟨ht,hr⟩ | ⟨⟨r,i,x,hc⟩,hs⟩
    · have h : 5 ≤ b.val.2.toNat % 256 ∧ b.val.2.toNat % 256 ≤ 8 := by
        obtain ⟨tag,l,tr,idx,c,st,ctr,u,v,w,hlo,hhi,e⟩ := ht
        rw [e]
        simp only [asQuery,HT.block,BitVec.toNat_ofNat]
        omega
      refine ⟨fun hm => ?_,hr,fun hm => ?_⟩
      · have := (probe _ hm).2
        omega
      · have := (reserve _ hm).2
        omega
    · obtain ⟨u,v,e,_⟩ := read_wire hc
      have h : b.val.2.toNat % 256 = 64 := by
        rw [e]
        exact wire_tag _ _ _
      refine ⟨fun hm => ?_,fun hm => ?_,hs⟩
      · have := (probe _ hm).2
        omega
      · have := (root _ hm).2
        omega
  have dp : Disjoint used probes :=
    Finset.disjoint_left.mpr fun a h => (separate a h).1
  have dr : Disjoint (used ∪ probes) roots := by
    apply Finset.disjoint_left.mpr
    intro a h hr
    rcases Finset.mem_union.mp h with hu|hp
    · exact (separate a hu).2.1 hr
    · have := (root _ hr).2
      have := (probe _ hp).2
      omega
  have ds : Disjoint (used ∪ probes ∪ roots) reserved := by
    apply Finset.disjoint_left.mpr
    intro a h hs
    have := (reserve _ hs).2
    rcases Finset.mem_union.mp h with h|hr
    · rcases Finset.mem_union.mp h with hu|hp
      · exact (separate a hu).2.2 hs
      · have := (probe _ hp).2
        omega
    · have := (root _ hr).2
      omega
  have sub : used ∪ probes ∪ roots ∪ reserved ⊆ xs.toFinset := by
    intro a ha
    apply List.mem_toFinset.mpr
    rcases Finset.mem_union.mp ha with h|hs
    · rcases Finset.mem_union.mp h with h|hr
      · rcases Finset.mem_union.mp h with hu|hp
        · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hu
          exact visit _ hb
        · exact (probe _ hp).1
      · exact (root _ hr).1
    · exact (reserve _ hs).1
  have h := (Finset.card_le_card sub).trans xs.toFinset_card_le
  rw [Finset.card_union_of_disjoint ds,Finset.card_union_of_disjoint dr,
    Finset.card_union_of_disjoint dp,show used.card = cells.card from
      Finset.card_image_of_injective _ Subtype.val_injective] at h
  omega

#print axioms mixed_observed

/- On a proper query one fixed route suffices, even if both sides of a
merge are possible. The two hypotheses on proper queries are uniqueness
of the inputs at a site and existence of the genuine verifier read. -/
include locality lookup closed in
theorem reserved_projection (a : D) (r : Route) (i : Nat) (x : Node)
    (hi : i < 50) (hx : Consumes r i x a.val)
    (src : asQuery (producerWire (atTable f) r seed i) ∈ D)
    (properAt : (D → Answer) → Query → Prop)
    (unique : ∀ g (s : Site), s.Valid → ∀ u v b c,
      properAt g (asQuery (wire s u v)) → properAt g (asQuery (wire s b c)) →
      (u,v) = (b,c))
    (realized : ∀ g, ∃ z, properAt g z ∧
      Consumes r i (fieldValue (packFts ((atTable g).out (ftsSignM call r seed))) i) z)
    (wins : Finset (D → Answer)) (sub : wins ⊆ space)
    (win : ∀ g ∈ wins, properAt (exchange atTable seed a.val (f,g)).1 a.val) :
    wins.card * 2^256 ≤
      space.card * (if i = 49 ∧ (r.depth i).val = 6 then 2^128 else chainCount) := by
  let b : D := ⟨_,src⟩
  have fixed (g) (hg : g ∈ wins) : projection r i (g b) = x := by
    let h := (exchange atTable seed a.val (f,g)).1
    obtain ⟨z,hz,hc⟩ := realized h
    obtain ⟨u,v,he,hx'⟩ := read_wire hx
    obtain ⟨u',v',he',hp⟩ := read_wire hc
    have hit : properAt h a.val := win g hg
    rw [he] at hit
    rw [he'] at hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (unique h _ (consumer_info r i hi).1 _ _ _ _ hit hz)
    have hv := vector_wire _ _ _ _ (exchange_away atTable seed a.val locality f g) hi hx
    have hb : redrawAt atTable seed a.val f b.val := Or.inr ⟨r,i,x,hi,hx,rfl⟩
    have hu : h b = g b := by simp only [h,exchange,if_pos hb]
    rw [packed_eq (atTable h) r seed i hi,← hv,lookup h _ b rfl,hu] at hp
    exact hp.trans hx'.symm
  let answers := wins.image (fun g => g b)
  have price := projected_count r i x answers (by
    intro y hy
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hy
    exact fixed g hg)
  have bound := table_tests b space wins answers (fun g hg => closed g hg b) sub
    (fun _ hg => Finset.mem_image_of_mem _ hg)
  refine (Nat.mul_le_mul_right _ (bound.trans (Nat.mul_le_mul_left _ price))).trans ?_
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

#print axioms reserved_projection

/- Sum proper input guesses at the saved price. The designated route
can depend on the reference table and address, never on the fresh draw.
A reservation with no possible successes requires no designated route. -/
include locality lookup closed in
theorem reserved_rows (paid : Finset D) (fee : D → Nat)
    (properAt : (D → Answer) → Query → Prop)
    (unique : ∀ g (s : Site), s.Valid → ∀ u v b c,
      properAt g (asQuery (wire s u v)) → properAt g (asQuery (wire s b c)) →
      (u,v) = (b,c))
    (realized : ∀ g r i, i < 50 → ∃ z, properAt g z ∧
      Consumes r i (fieldValue (packFts ((atTable g).out (ftsSignM call r seed))) i) z)
    (wins : Finset (D × (D → Answer)))
    (sub : ∀ z ∈ wins, z.1 ∈ paid ∧ z.2 ∈ space)
    (win : ∀ z ∈ wins, properAt (exchange atTable seed z.1.val (f,z.2)).1 z.1.val ∧
      ∃ r i x, i < 50 ∧ Consumes r i x z.1.val ∧
        asQuery (producerWire (atTable f) r seed i) ∈ D ∧
        (if i = 49 ∧ (r.depth i).val = 6 then 2^128 else chainCount) ≤ fee z.1) :
    wins.card * 2^256 ≤ space.card * ∑ a ∈ paid, fee a := by
  let sectionAt := fun a : D => wins.filter fun z => z.1 = a
  have section_price (a : D) :
      (sectionAt a).card * 2^256 ≤ space.card * fee a := by
    by_cases ne : (sectionAt a).Nonempty
    · obtain ⟨⟨b,g⟩,hz⟩ := ne
      obtain ⟨hw,he⟩ := Finset.mem_filter.mp hz
      change b = a at he
      subst b
      obtain ⟨_,r,i,x,hi,hx,hb,hc⟩ := win _ hw
      have inj : Set.InjOn Prod.snd (sectionAt a : Set (D × (D → Answer))) := by
        intro x hx y hy eq
        exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) eq
      rw [← Finset.card_image_iff.mpr inj]
      refine le_trans (reserved_projection atTable seed f space locality lookup closed
        a r i x hi hx hb properAt unique (fun h => realized h _ _ hi) _ ?_ ?_)
        (Nat.mul_le_mul_left _ hc)
      · intro v hv
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
        exact (sub z (Finset.mem_filter.mp hz).1).2
      · intro v hv
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hw,he⟩ := Finset.mem_filter.mp hz
        rw [← he]
        exact (win _ hw).1
    rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty,Nat.zero_mul]
    exact Nat.zero_le _
  have cover : wins ⊆ paid.biUnion sectionAt := by
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨z.1,(sub _ hz).1,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
  refine (Nat.mul_le_mul_right _ ((Finset.card_le_card cover).trans Finset.card_biUnion_le)).trans ?_
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => section_price a

#print axioms reserved_rows

/- Exchange all successes first and then sum the actual numerator on
each reference table. This permits different amounts of reserved credit
and different numbers of external reads. -/
include locality in
theorem billed_union (allTables : ∀ g, g ∈ space)
    (den : Nat) (bill : (D → Answer) → Nat)
    (charge : ∀ u, (referenceRow atTable seed space event u).card * den ≤ space.card * bill u) :
    (space.filter fun u => ∃ a, event u a).card * den ≤ ∑ u ∈ space, bill u := by
  let back := fun (u : D → Answer) (z : D × (D → Answer)) =>
    exchange atTable seed z.1.val (u,z.2)
  let hits := fun u => (referenceRow atTable seed space event u).image (back u)
  have sub : (space.filter fun u => ∃ a, event u a) ×ˢ space ⊆ space.biUnion hits := by
    rintro ⟨u,v⟩ h
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
    let p := exchange atTable seed a.val (u,v)
    have he : exchange atTable seed a.val p = (u,v) :=
      exchange_twice atTable seed a.val locality (u,v)
    refine Finset.mem_biUnion.mpr ⟨p.1,allTables _,Finset.mem_image.mpr
      ⟨(a,p.2),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _,allTables _⟩,?_⟩,he⟩⟩
    change event (exchange atTable seed a.val p).1 a
    rwa [he]
  have count := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  rw [Finset.card_product] at count
  apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr
    (show space.Nonempty from ⟨fun _ => 0,allTables _⟩))
  rw [Nat.mul_right_comm _ den, Nat.mul_comm (∑ u ∈ space, bill u) space.card]
  refine (Nat.mul_le_mul_right _ count).trans ?_
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ =>
    (Nat.mul_le_mul_right _ Finset.card_image_le).trans (charge u)

#print axioms billed_union

/- Use one denominator for the full-rate and reserved terms. A reserved
cell is removed on the reference table before counting the observed
and unseen successes. Its winning redraws must make the wire proper. -/
include locality lookup in
theorem funded_average
    (allTables : ∀ g, g ∈ space) (allBlocks : ∀ b, asQuery b ∈ D)
    (upper : (D → Answer) → D → Finset Answer)
    (paid seen : (D → Answer) → Finset D)
    (fee : (D → Answer) → D → Nat) (free : (D → Answer) → Nat) (rem : Nat)
    (properAt : (D → Answer) → Query → Prop)
    (unique : ∀ g (s : Site), s.Valid → ∀ u v b c,
      properAt g (asQuery (wire s u v)) → properAt g (asQuery (wire s b c)) →
      (u,v) = (b,c))
    (realized : ∀ g r i, i < 50 → ∃ z, properAt g z ∧
      Consumes r i (fieldValue (packFts ((atTable g).out (ftsSignM call r seed))) i) z)
    (targets : ∀ u (a : D), treeAddress a.val →
      ∃ target : UpperShape, ∀ y ∈ upper u a, target.passes y)
    (classify : ∀ u (a : D), event u a → treeAddress a.val ∨
      ∃ r i, i < 50 ∧ Consumes r i
        (fieldValue (packFts ((atTable u).out (ftsSignM call r seed))) i) a.val)
    (stable : ∀ u (a : D), treeAddress a.val → event u a →
      ∀ y, u a ∈ upper (Function.update u a y) a)
    (funded : ∀ u z, z ∈ referenceRow atTable seed space event u → z.1 ∈ paid u →
      properAt (exchange atTable seed z.1.val (u,z.2)).1 z.1.val ∧
      ∃ r i x, i < 50 ∧ Consumes r i x z.1.val ∧
        (if i = 49 ∧ (r.depth i).val = 6 then 2^128 else chainCount) ≤ fee u z.1)
    (room : ∀ u, let row := (referenceRow atTable seed space event u).filter
                        fun z => z.1 ∉ paid u
      let used := ((row.filter fun z => z.1 ∈ seen u).image Prod.fst).card
      used ≤ free u ∧
      (row.filter fun z => z.1 ∉ seen u).card * (135*2^179) ≤
        (free u - used + rem / 28445) * (space.card * (2^59+135))) :
    (space.filter fun u => ∃ a, event u a).card * (135*2^256) ≤
      ∑ u ∈ space, ((∑ a ∈ paid u, fee u a) * 135 +
        (free u + rem / 28445) * ((2^59+135)*2^77)) := by
  apply billed_union atTable seed space locality event allTables
  intro u
  let row := referenceRow atTable seed space event u
  let saved := row.filter fun z => z.1 ∈ paid u
  let other := row.filter fun z => z.1 ∉ paid u
  have hs := reserved_rows atTable seed u space locality lookup (fun _ _ _ _ => allTables _)
    (paid u) (fee u) properAt unique realized saved
    (fun z hz => ⟨(Finset.mem_filter.mp hz).2,allTables _⟩) (by
      intro z hz
      obtain ⟨hr,ha⟩ := Finset.mem_filter.mp hz
      obtain ⟨hp,r,i,x,hi,hx,hc⟩ := funded u z hr ha
      exact ⟨hp,r,i,x,hi,hx,allBlocks _,hc⟩)
  have price (a : D) (ht : treeAddress a.val) :
      (upper u a).card * (135*2^179) ≤ 2^256 * (2^59+135) := by
    obtain ⟨target,hit⟩ := targets u a ht
    exact upper_shape_price target _ hit
  have ho := mixed_unseen atTable seed u space (upper u) locality lookup
    (fun _ b _ _ _ => allBlocks b) (fun _ _ _ _ => allTables _) price (seen u) other
    (fun _ _ => allTables _) (by
      rintro ⟨a,v⟩ hz
      have he : event (exchange atTable seed a.val (u,v)).1 a :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
      rcases classify _ a he with ht|hi
      · refine Or.inl ⟨ht,?_⟩
        have h := stable _ a ht he (u a)
        simpa only [tree_exchange atTable seed a ht,Function.update_self,
          Function.update_idem,Function.update_eq_self] using h
      · exact Or.inr hi) (free u) rem (room u).1 (room u).2
  have parts : saved.card + other.card = row.card :=
    Finset.card_filter_add_card_filter_not (fun z : D × (D → Answer) => z.1 ∈ paid u)
  change row.card * _ ≤ _
  rw [← parts,Nat.add_mul,Nat.mul_add]
  apply Nat.add_le_add
  · rw [Nat.mul_comm 135,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hs
  · rw [show 135*2^256 = 135*2^179*2^77 from rfl,← Nat.mul_assoc,
      ← Nat.mul_assoc (free u + _),← Nat.mul_assoc space.card,
      Nat.mul_left_comm space.card (free u + _)]
    exact Nat.mul_le_mul_right _ ho

#print axioms funded_average
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
