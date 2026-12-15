import MeanOverlap
import Mathlib.Data.Finset.Max

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint.Window.Overlap

set_option Elab.async false
set_option maxHeartbeats 500000
open scoped BigOperators

/-- Only finite tests on pUpExt are needed here. -/
def TableOK (p : Fin 11 → Fin 7 → ℕ) : Prop :=
  (∀ h, p 1 h ≤ weight true h) ∧ ∀ k h, p k h ≤ 100000

def code (m : Bool) (d : ℕ) : Fin 11 :=
  if m then ⟨0, by decide⟩ else if h : d < 11 then ⟨d,h⟩ else ⟨0, by decide⟩

/-- Integer charge with the same empty-coordinate branch as fnaExtNat. -/
def price (p : Fin 11 → Fin 7 → ℕ) (m : Fin 5 → Bool) (d : Fin 5 → ℕ) : ℕ :=
  if (List.finRange 5).any (fun u => !m u && d u == 0) then 0
  else charge (fun u => p (code (m u) (d u)))

theorem price_le {p : Fin 11 → Fin 7 → ℕ} (hp : TableOK p)
    (m : Fin 5 → Bool) (d : Fin 5 → ℕ) :
    price p m d ≤ charge (fun u => weight (ordinary m d u)) := by
  unfold price
  split
  · exact Nat.zero_le _
  rename_i hn
  apply charge_mono
  intro u h
  cases ho : ordinary m d u
  · exact hp.2 _ _
  · simp [ordinary] at ho
    have hd : d u ≠ 0 := by
      intro hz
      apply hn
      exact List.any_eq_true.mpr ⟨u,List.mem_finRange _,by simp [ho.1,hz]⟩
    have he : d u = 1 := Nat.le_antisymm ho.2 (Nat.one_le_iff_ne_zero.mpr hd)
    rw [ho.1, he]
    exact hp.1 h

/-- Any additional pair rates can only decrease the minimum. -/
theorem rate_le {p : Fin 11 → Fin 7 → ℕ} (hp : TableOK p)
    (m : Fin 5 → Bool) (d : Fin 5 → ℕ) (others : Finset ℚ) :
    (insert (1:ℚ) (insert ((price p m d : ℚ) / 10^9) others)).min'
      (Finset.insert_nonempty ..) ≤
        (charge (fun u => weight (ordinary m d u)) : ℚ) / 10^9 := by
  refine (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))).trans ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (price_le hp m d)) (by decide +kernel)

theorem fifteen_of_min {p : Fin 11 → Fin 7 → ℕ} (hp : TableOK p)
    (m : Fin 10 → Fin 5 → Bool) (d : Fin 10 → Fin 5 → ℕ)
    (others : Fin 10 → Finset ℚ) :
    let r := fun b => (insert (1:ℚ) (insert ((price p (m b) (d b) : ℚ) / 10^9)
      (others b))).min' (Finset.insert_nonempty ..)
    (∀ b, 0 ≤ r b) → 1 / (10:ℚ)^10 < ∏ b, r b →
      15 ≤ ∑ b, count (fun i => !(ordinary (m b) (d b) i)) := by
  intro r hn hlarge
  exact fifteen m d r hn (fun b => rate_le hp _ _ _) hlarge

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint.Window.Overlap
