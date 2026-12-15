import MeanDoubleDP
import MeanOverlapRate

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint.Window.Overlap

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators

def band (m : Bool) (d : ℕ) : Fin 3 :=
  if m then 0 else if d ≤ 1 then 1 else if d = 2 then 2 else 0

def DoubleOK (p : Fin 11 → Fin 7 → ℕ) : Prop :=
  TableOK p ∧ ∀ h, p 2 h ≤ doubleWeight 2 h

theorem double_le {p : Fin 11 → Fin 7 → ℕ} (hp : DoubleOK p)
    (m : Fin 5 → Bool) (d : Fin 5 → ℕ) :
    price p m d ≤ charge (fun u => doubleWeight (band (m u) (d u))) := by
  unfold price
  split
  · exact Nat.zero_le _
  rename_i hn
  apply charge_mono
  intro u h
  cases hm : m u
  · have hd : d u ≠ 0 := by
      intro hz
      apply hn
      exact List.any_eq_true.mpr ⟨u,List.mem_finRange _,by simp [hm,hz]⟩
    by_cases h1 : d u ≤ 1
    · rw [Nat.le_antisymm h1 (Nat.one_le_iff_ne_zero.mpr hd)]
      exact hp.1.1 h
    by_cases h2 : d u = 2
    · rw [h2]
      exact hp.2 h
    simp only [band,Bool.false_eq_true,if_false,h1,h2]
    exact hp.1.2 _ _
  · exact hp.1.2 _ _

/-- Each double reading spends one unit. Each mask or site shared by at
least three donors spends three. A product above the threshold needs 42
units out of 150. No independence of sites is used. -/
theorem forty_two {p : Fin 11 → Fin 7 → ℕ} (hp : DoubleOK p)
    (m : Fin 10 → Fin 5 → Bool) (d : Fin 10 → Fin 5 → ℕ)
    (r : Fin 10 → ℚ) (hn : ∀ b, 0 ≤ r b)
    (hr : ∀ b, r b ≤ (price p (m b) (d b) : ℚ) / 10^9)
    (h : 1 / (10:ℚ)^10 < ∏ b, r b) :
    42 ≤ 150 - ∑ b, score (fun i => band (m b i) (d b i)) := by
  let f := fun b i => band (m b i) (d b i)
  have hb : ∏ b, r b ≤ ∏ b, ((157:ℚ)/50 * (91/125)^score (f b)) := by
    refine Finset.prod_le_prod (fun b _ => hn b) fun b _ => (hr b).trans ?_
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (double_le hp (m b) (d b)))
      (by decide +kernel : (0:ℚ) ≤ 10^9)).trans (double_block (f b))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum] at hb
  change 42 ≤ 150 - ∑ b, score (f b)
  by_contra hsmall
  have hc : 109 ≤ ∑ b, score (f b) := by omega
  have hx : (91 / 125 : ℚ)^(∑ b, score (f b)) ≤ (91/125)^109 :=
    pow_le_pow_of_le_one (by decide +kernel) (by decide +kernel) hc
  exact h.not_ge (hb.trans ((mul_le_mul_of_nonneg_left hx
    (by decide +kernel : (0:ℚ) ≤ (157/50)^10)).trans (by decide +kernel)))

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint.Window.Overlap
