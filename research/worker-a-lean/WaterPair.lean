import WaterDP

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

def cap (x : ℕ) := min x waterCut

theorem cap_mul (x y : ℕ) : cap (cap x * y) = cap (x*y) := by
  by_cases h : x ≤ waterCut
  · rw [show cap x = x from min_eq_left h]
  · rw [show cap x = waterCut from min_eq_right (by omega)]
    by_cases hy : y = 0
    · rw [hy,mul_zero,mul_zero]
    · exact (min_eq_right (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hy))).trans
        (min_eq_right ((le_of_not_ge h).trans (Nat.le_mul_of_pos_right x (Nat.pos_of_ne_zero hy)))).symm

theorem cap_square (x y : ℕ) :
    min (cap x ^ 2 * y) (waterCut^2) = min (x^2 * y) (waterCut^2) := by
  by_cases h : x ≤ waterCut
  · rw [show cap x = x from min_eq_left h]
  · rw [show cap x = waterCut from min_eq_right (by omega)]
    by_cases hy : y = 0
    · rw [hy,mul_zero,mul_zero]
    · exact (min_eq_right (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hy))).trans
        (min_eq_right ((Nat.pow_le_pow_left (le_of_not_ge h) 2).trans
          (Nat.le_mul_of_pos_right (x^2) (Nat.pos_of_ne_zero hy)))).symm

abbrev EndCost := ℕ → ℕ → Joint → ℕ

def firstCost : EndCost := fun x y h => cap (x * count5 h.1) * cap (y * count5 h.2)

def lastCost : EndCost := fun x _ h =>
  if 0 < count5 h.1 * count5 h.2 then
    min (x^2 * pairFast (pairBin (count5 h.1) (count5 h.2))) (waterCut^2)
  else 0

def foldPair : (n : ℕ) → (Fin n → Joint → ℕ) → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
  | 0, _, f, x, y => f (cap x) (cap y)
  | n+1, w, f, x, y =>
    ∑ h : Joint, w 0 h * foldPair n (fun i => w i.succ) f
      (cap (x * count5 h.1)) (cap (y * count5 h.2))

theorem foldPair_eq (n : ℕ) (w : Fin n → Joint → ℕ)
    (f : ℕ → ℕ → ℕ) (x y : ℕ) :
    foldPair n w f x y = ∑ r : Fin n → Joint, (∏ i, w i (r i)) *
      f (cap (x * ∏ i, count5 (r i).1)) (cap (y * ∏ i, count5 (r i).2)) := by
  induction n generalizing x y with
  | zero => simp [foldPair]
  | succ n ih =>
    conv_rhs => rw [← (Fin.consEquiv (n:=n) (fun _ => Joint)).sum_comp, Fintype.sum_prod_type]
    rw [foldPair]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ih (fun i => w i.succ) (cap (x * count5 h.1)) (cap (y * count5 h.2)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Fin.prod_univ_succ, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
      cap_mul, mul_assoc]

def step9 (w : Fin 10 → Joint → ℕ) (g : EndCost) :=
  foldPair 9 (fun i => w i.castSucc)
    (fun x y => ∑ h, w (Fin.last 9) h * g x y h) 1 1

def finalValue (g : EndCost) (r : Readings) :=
  g (cap (pre (leftSide r))) (cap (pre (rightSide r))) (r (Fin.last 9))

theorem step9_eq (w : Fin 10 → Joint → ℕ) (g : EndCost) :
    step9 w g = ∑ r : Readings, (∏ i, w i (r i)) * finalValue g r := by
  rw [step9,foldPair_eq, ← (Fin.snocEquiv (n:=9) (fun _ => Joint)).sum_comp,
    Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fin.prod_univ_castSucc (n:=9)]
  simp only [Fin.snocEquiv,Equiv.coe_fn_mk,Fin.snoc_last,Fin.snoc_castSucc,finalValue,pre,
    leftSide,rightSide,one_mul,mul_assoc]

theorem firstCost_eq : finalValue firstCost = early := by
  funext r
  unfold finalValue firstCost early size10
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc (n:=9),cap_mul,cap_mul]
  rfl

theorem lastCost_eq : finalValue lastCost = late := by
  funext r
  simp only [finalValue,lastCost,cap_square]
  rfl


noncomputable section

def pairFold (q : ℕ) (x y : PathID) (g : EndCost) :=
  ∑ ps : Fin q → PathID,
    step9 (fun i => bothCount (instrument ps x i) (instrument ps y i)) g

theorem pairFold_eq (q : ℕ) (x y : PathID) (g : EndCost) :
    pairFold q x y g = tally q x y (finalValue g) :=
  Finset.sum_congr rfl fun _ _ => step9_eq _ _

def lateFold (q : ℕ) :=
  ∑ s : Start9, ∑ e ∈ off9, pairFold q (path9 s e.1) (path9 s e.2) lastCost

def earlyFold (q : ℕ) :=
  ∑ st ∈ unequal Start9, ∑ e : End9, ∑ f : End9,
    pairFold q (path9 st.1 e) (path9 st.2 f) firstCost

theorem lateFold_eq (q : ℕ) : lateFold q = lateRow q := by
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e _ => ?_
  rw [pairFold_eq,lastCost_eq]

theorem earlyFold_eq (q : ℕ) : earlyFold q = earlyRow q := by
  refine Finset.sum_congr rfl fun st _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun f _ => ?_
  rw [pairFold_eq,firstCost_eq]

def sharedDP (q : ℕ) := tableSum 3270 q (diag 1 waterCut) + lateFold q + earlyFold q

theorem shared_eq : sharedDP = pairDP := by
  funext q
  exact congrArg₂ Nat.add (congrArg₂ Nat.add rfl (lateFold_eq q)) (earlyFold_eq q)

theorem shared_iff : PairRest 1 waterCut ↔
    weighted sharedDP * (pairD * 10^59) ≤ pairRoom * denom (routes^2) := by
  rw [shared_eq]
  exact pair_dp_iff

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
