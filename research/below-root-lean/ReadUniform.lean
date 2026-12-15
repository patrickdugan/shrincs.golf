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
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
