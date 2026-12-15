import Mathlib.Data.Sym.Card
import WaterMixed
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}


open Classical
noncomputable section
attribute [local irreducible] known Route.blocks Route.ofRank

attribute [local irreducible] chunk counts

def bag (m : Multiset PathID) : Counts := fun b c =>
  m.countP (fun x => chunk b x = c)

theorem bag_cons (m : Multiset PathID) (x : PathID) :
    bag (x ::ₘ m) = bump (bag m) x := by
  funext b c
  rw [bag,bump,bag,Multiset.countP_cons,Nat.add_comm]

theorem bag_reach {s : Counts} (h : s ∈ states q) :
    ∃ m : Multiset PathID, m.card = q ∧ bag m = s := by
  induction q generalizing s with
  | zero =>
    rw [states,Finset.mem_singleton] at h
    exact ⟨0,rfl,by subst s; funext b c; simp [bag]⟩
  | succ n ih =>
    obtain ⟨⟨t,x⟩,ht,hx⟩ := predecessor h
    obtain ⟨m,hm,he⟩ := ih ht
    exact ⟨x ::ₘ m,by rw [Multiset.card_cons,hm],by rw [bag_cons,he]; exact hx⟩

theorem state_count (n : ℕ) : (states n).card ≤ ((2:ℕ)^50+n-1).choose n := by
  have hs : states n ⊆ Finset.univ.image (fun m : Sym PathID n => bag m.val) := by
    intro s h
    obtain ⟨m,hm,he⟩ := bag_reach h
    exact Finset.mem_image.mpr ⟨⟨m,hm⟩,Finset.mem_univ _,he⟩
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ,Sym.card_sym_eq_choose,Fintype.card_fin]

theorem state_ratio (n : ℕ) :
    n.factorial * (states n).card ≤ ((2:ℕ)^50).ascFactorial n := by
  refine (Nat.mul_le_mul_left _ (state_count n)).trans ?_
  have he := Nat.ascFactorial_eq_factorial_mul_choose (2^50-1) n
  rw [show (2:ℕ)^50-1+1 = 2^50 by decide,show (2:ℕ)^50-1+n = 2^50+n-1 by omega] at he
  exact he.ge

theorem state_ratio_eleven :
    39916799 * (states 11).card ≤ (2^50)^11 := by
  have h : 39916799 * ((2:ℕ)^50).ascFactorial 11 ≤ (11 : ℕ).factorial * (2^50)^11 := by
    decide +kernel
  have aux (x y a b c : ℕ) (ha : 0 < a) (hx : a*x ≤ b) (hy : c*b ≤ a*y) :
      c*x ≤ y := by
    apply (Nat.mul_le_mul_left_iff ha).mp
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ hx).trans hy
  exact aux _ _ _ _ _ (Nat.factorial_pos 11) (state_ratio 11) h

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
