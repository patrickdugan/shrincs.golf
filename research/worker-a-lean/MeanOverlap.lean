import MeanOverlapDP
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint.Window.Overlap
set_option Elab.async false
set_option maxHeartbeats 350000
open scoped BigOperators

/-- A coordinate is exceptional when masked or read by multiple donors.
Unmasked empty coordinates can be counted as ordinary since they
force the whole block payoff to vanish. -/
def ordinary (m : Fin 5 → Bool) (d : Fin 5 → ℕ) (i : Fin 5) : Bool :=
  !m i && decide (d i ≤ 1)

theorem count_compl (f : Fin 5 → Bool) : count f + count (fun i => !f i) = 5 := by
  have aux (l : List (Fin 5)) :
      l.countP f + l.countP (fun i => !f i) = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases h : f a <;> simp [h] <;> omega
  exact aux (List.finRange 5)

/-- The integer upper bound is allowed to be rounded upwards for every
block. No independence between readers within a word is required. -/
theorem fifteen (m : Fin 10 → Fin 5 → Bool) (d : Fin 10 → Fin 5 → ℕ)
    (r : Fin 10 → ℚ) (hn : ∀ b, 0 ≤ r b)
    (h : ∀ b, r b ≤ (charge (fun i => weight (ordinary (m b) (d b) i)) : ℚ) / 10^9)
    (hp : 1 / (10:ℚ)^10 < ∏ b, r b) :
    15 ≤ ∑ b, count (fun i => !(ordinary (m b) (d b) i)) := by
  let f := fun b => ordinary (m b) (d b)
  have hs : (∑ b, count (f b)) + (∑ b, count (fun i => !(f b i))) = 50 := by
    rw [← Finset.sum_add_distrib]
    simp only [count_compl, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have hb : ∏ b, r b ≤ ∏ b, ((19:ℚ)/10 * (54/125)^count (f b)) :=
    Finset.prod_le_prod (fun b _ => hn b) (fun b _ => (h b).trans (block (f b)))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum] at hb
  change 15 ≤ ∑ b, count (fun i => !(f b i))
  by_contra hsmall
  have hc : 36 ≤ ∑ b, count (f b) := by omega
  have hx : (54 / 125 : ℚ)^(∑ b, count (f b)) ≤ (54/125)^36 :=
    pow_le_pow_of_le_one (by decide +kernel) (by decide +kernel) hc
  exact hp.not_ge (hb.trans ((mul_le_mul_of_nonneg_left hx
    (by decide +kernel : (0:ℚ) ≤ (19/10)^10)).trans (by decide +kernel)))

/-- Use the single-word identity on blocks where all five coordinates
are unmasked and have the same sole reader. -/
theorem seven (single : Fin 10 → Bool) (r : Fin 10 → ℚ)
    (hn : ∀ b, 0 ≤ r b) (hu : ∀ b, r b ≤ 1)
    (hw : ∀ b, single b = true → r b ≤ 1/1190)
    (hp : 1 / (10:ℚ)^10 < ∏ b, r b) :
    7 ≤ (Finset.univ.filter fun b => single b = false).card := by
  let good := Finset.univ.filter fun b => single b = true
  have hc : (Finset.univ.filter fun b => single b = false) =
      Finset.univ \ good := by
    ext b
    simp [good]
  rw [hc, Finset.card_sdiff_of_subset (Finset.subset_univ good),
    Finset.card_univ,Fintype.card_fin]
  by_contra hs
  have hg : 4 ≤ good.card := by omega
  have hb : ∏ b, r b ≤ (1/1190 : ℚ)^good.card := by
    rw [← Finset.prod_sdiff (Finset.subset_univ good), ← Finset.prod_const]
    refine (mul_le_of_le_one_left (Finset.prod_nonneg (fun b _ => hn b))
      (Finset.prod_le_one (fun b _ => hn b) (fun b _ => hu b))).trans ?_
    exact Finset.prod_le_prod (fun b _ => hn b)
      (fun b h => hw b (Finset.mem_filter.mp h).2)
  exact hp.not_ge (hb.trans ((pow_le_pow_of_le_one
    (by decide +kernel) (by decide +kernel) hg).trans (by decide +kernel)))

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint.Window.Overlap
