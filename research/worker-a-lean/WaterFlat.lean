import WaterTwins

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

open Classical
noncomputable section

def Flat (a : Donors q) : Prop := ∃ x : PathID, ∃ z : Tape q, a = clone x z

def flatPart (f : Scores) : Scores := fun n a => if Flat a then f n a else 0

theorem flat_sum (f : Scores) (hq : 0 < q) :
    ∑ a : Donors q, flatPart f q a = ∑ x : PathID, ∑ z : Tape q, f q (clone x z) := by
  let e : PathID × Tape q → Donors q := fun p => clone p.1 p.2
  have hi : Function.Injective e := by
    rintro ⟨x,z⟩ ⟨y,w⟩ he
    have h := (eDonors q).symm.injective he
    have hw : z = w := congrArg Prod.snd h
    exact Prod.ext (congrFun (congrArg Prod.fst h) ⟨0,hq⟩) hw
  rw [← Fintype.sum_prod_type (fun p => f q (e p))]
  symm
  apply Fintype.sum_of_injective e hi
  · intro a ha
    exact if_neg (fun ⟨x,z,h⟩ => ha ⟨(x,z),h.symm⟩)
  · intro p
    exact (if_pos (show Flat (e p) from ⟨p.1,p.2,rfl⟩)).symm

theorem tapes (q : ℕ) : Fintype.card (Tape q) = (rankCount^10)^q := by
  simp only [Tape,Words,Fintype.card_fun,Fintype.card_fin,← pow_mul,Nat.mul_comm q 10]

def flatPathPrice (n : ℕ) :=
  2^50 * (2 * (if n = 2 then 146734400^10 else (rankCount^10)^(n+1)))

def flatPairPrice (n : ℕ) := 2^50 * ((rankCount^10)^n * waterCut^2)

theorem path_at (hq : 0 < q) (x : PathID) :
    ∑ z : Tape q, pathScore q (clone x z) ≤
      2 * (if q = 2 then 146734400^10 else (rankCount^10)^(q+1)) := by
  refine (Finset.sum_le_sum fun z _ => lone_path _ (clone_lone hq x z)).trans ?_
  rw [← Finset.mul_sum]
  apply Nat.mul_le_mul_left
  split
  · subst q
    exact (two_raw x).le
  · have hu (z : Tape q) : raw (clone x z) ≤ rankCount^10 :=
      (lone_sum (clone_lone hq x z) id rfl).le.trans (pathCount_le _ _)
    refine (Finset.sum_le_sum (s:=Finset.univ) fun z _ => hu z).trans ?_
    rw [Finset.sum_const,Finset.card_univ,tapes,smul_eq_mul,pow_succ _ q]

theorem flat_path (hq : 0 < q) : ∑ a, flatPart pathScore q a ≤ flatPathPrice q := by
  rw [flat_sum _ hq]
  refine (Finset.sum_le_sum fun x _ => path_at hq x).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_rfl

theorem flat_pair (hq : 0 < q) : ∑ a, flatPart pairScore q a ≤ flatPairPrice q := by
  rw [flat_sum _ hq]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
    lone_pair _ (clone_lone hq x z)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Finset.sum_const,
    Finset.card_univ,tapes,smul_eq_mul]
  exact le_rfl

theorem flat_total {s : Scores} {f : ℕ → ℕ}
    (h : ∀ q : ℕ, 0 < q → ∑ a, flatPart s q a ≤ f q) :
    total (flatPart s) ≤ weighted f := by
  refine Finset.sum_le_sum fun q hq => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h q ?_))
  exact (by decide : 0 < 2).trans_le (Finset.mem_Ico.mp hq).1

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
