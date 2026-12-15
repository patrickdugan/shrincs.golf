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

/-- A reference-table test on the exchanged upper query. No conditioning
on the complement of a successful input event is required. -/
theorem upper_marginal (a : D) (space wins : Finset (D → Answer))
    (tests : Finset Answer)
    (closed : ∀ g ∈ space, ∀ y, Function.update g a y ∈ space)
    (sub : wins ⊆ space) (hit : ∀ g ∈ wins, g a ∈ tests)
    (cost : tests.card * (135*2^179) ≤ 2^256 * (2^59+135)) :
    wins.card * (135*2^179) ≤ space.card * (2^59+135) := by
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
    (price : ∀ u (a : D), treeAddress a.val →
      (upper u a).card * (135*2^179) ≤ 2^256 * (2^59+135))
    (classify : ∀ u (a : D), event u a → treeAddress a.val ∨
      ∃ r i, i < 50 ∧ Consumes r i
        (fieldValue (packFts ((atTable u).out (ftsSignM call r seed))) i) a.val)
    (stable : ∀ u v (a : D), treeAddress a.val → event u a →
      u a ∈ upper (exchange atTable seed a.val (u,v)).1 a)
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
  refine mixed_unseen atTable seed u space (upper u) locality lookup (sources u)
    (fun _ _ _ _ => allTables _) (price u) (seen u) _ (fun _ _ => allTables _) ?_
    (free u) rem (eligible u) (sensitive u)
  rintro ⟨a,v⟩ hz
  have he : event (exchange atTable seed a.val (u,v)).1 a := (Finset.mem_filter.mp hz).2
  rcases classify _ a he with ht|hi
  · refine Or.inl ⟨ht,?_⟩
    have h := stable _ (exchange atTable seed a.val (u,v)).2 a ht he
    rw [exchange_twice atTable seed a.val locality] at h
    have hq : redrawAt atTable seed a.val u a.val := Or.inl rfl
    simpa only [exchange,if_pos hq] using h
  · exact Or.inr hi

#print axioms mixed_average
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
