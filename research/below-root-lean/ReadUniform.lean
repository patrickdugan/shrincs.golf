import ReadExchange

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
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
