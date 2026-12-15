import WaterJoint

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

open Classical

def down (v : Heights) (i : Fin 5) : Heights :=
  Function.update v i ⟨(v i).val - 1, by omega⟩

def diff (f : Heights → ℕ) : List (Fin 5) → Heights → ℕ
  | [], v => f v
  | i::is, v => diff f is v - if (v i).val = 0 then 0 else diff f is (down v i)

def exact5 (f : Heights → ℕ) : Heights → ℕ := diff f (List.finRange 5)

def restrict (t : Heights) (is : List (Fin 5)) (v : Heights) : Prop :=
  t ≤ v ∧ ∀ j ∈ is, t j = v j

theorem down_iff (t v : Heights) (i : Fin 5) (hi : (v i).val ≠ 0) :
    t ≤ down v i ↔ t ≤ v ∧ t i ≠ v i := by
  constructor
  · intro h
    have hh : (t i).val ≤ (v i).val-1 := by
      simpa only [down, Function.update_self] using Fin.le_def.mp (h i)
    refine ⟨fun j => ?_, by omega⟩
    by_cases hj : j = i
    · subst j; exact Fin.le_def.mpr (hh.trans (Nat.sub_le _ _))
    · simpa only [down, Function.update_of_ne hj] using h j
  · rintro ⟨h,hne⟩ j
    by_cases hj : j = i
    · subst j
      have he := Fin.le_def.mp (h i)
      have hx : (t i).val ≠ (v i).val := fun e => hne (Fin.ext e)
      rw [down, Function.update_self]
      exact Fin.le_def.mpr (show (t i).val ≤ (v i).val-1 by omega)
    · simpa only [down, Function.update_of_ne hj] using h j

theorem step_iff (t v : Heights) (i : Fin 5) (is : List (Fin 5)) (hi : i ∉ is)
    (hp : (v i).val ≠ 0) :
    restrict t is (down v i) ↔ restrict t is v ∧ t i ≠ v i := by
  have ha (j : Fin 5) (hj : j ∈ is) : down v i j = v j :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  rw [restrict,down_iff t v i hp,restrict]
  exact ⟨fun h => ⟨⟨h.1.1,fun j hj => (h.2 j hj).trans (ha j hj)⟩,h.1.2⟩,
    fun h => ⟨⟨h.1.1,h.2⟩,fun j hj => (h.1.2 j hj).trans (ha j hj).symm⟩⟩

variable {α : Type}

theorem diff_count (s : Finset α) (g : α → Heights) (is : List (Fin 5))
    (hn : is.Nodup) (v : Heights) :
    diff (fun w => (s.filter fun z => g z ≤ w).card) is v =
      (s.filter fun z => restrict (g z) is v).card := by
  induction is generalizing v with
  | nil => simp [diff,restrict]
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
    rw [diff,ih ht v,ih ht (down v i)]
    by_cases hp : (v i).val = 0
    · rw [if_pos hp,Nat.sub_zero]
      congr 1
      ext z
      rw [Finset.mem_filter,Finset.mem_filter]
      simp only [restrict,List.forall_mem_cons]
      exact and_congr_right fun _ => ⟨fun h => ⟨h.1,by have := Fin.le_def.mp (h.1 i); apply Fin.ext; omega,h.2⟩,
        fun h => ⟨h.1,h.2.2⟩⟩
    · rw [if_neg hp]
      let A := s.filter fun z => restrict (g z) is v
      have he : (s.filter fun z => restrict (g z) is (down v i)) =
          A.filter (fun z => ¬ g z i = v i) := by
        ext z
        simp only [A,Finset.mem_filter,step_iff _ _ _ _ hi hp,and_assoc,ne_eq]
      have hf : (s.filter fun z => restrict (g z) (i::is) v) =
          A.filter (fun z => g z i = v i) := by
        ext z
        unfold A
        rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
        simp only [restrict,List.forall_mem_cons]
        exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.2⟩,h.2.2.1⟩,fun h =>
          ⟨h.1.1,h.1.2.1,h.2,h.1.2.2⟩⟩
      rw [he,hf]
      have := Finset.card_filter_add_card_filter_not (s:=A) (fun z => g z i = v i)
      change A.card - _ = _
      omega

theorem exact_count (s : Finset α) (g : α → Heights) (v : Heights) :
    exact5 (fun w => (s.filter fun z => g z ≤ w).card) v =
      (s.filter fun z => g z = v).card := by
  rw [exact5,diff_count _ _ _ (List.nodup_finRange _)]
  congr 1
  ext z
  simp only [Finset.mem_filter,restrict,List.mem_finRange,forall_const]
  exact and_congr_right fun _ => ⟨fun h => funext h.2, fun h => by simp [h]⟩

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
