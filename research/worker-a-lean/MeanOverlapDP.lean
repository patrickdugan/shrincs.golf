import Init.Data.Rat

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint.Window.Overlap
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

/-- The same truncated convolution as Mean.wordProdDP. Kept separate
so the numerical check does not load the probability development. -/
def conv (g : Fin 7 → Nat) (prev : List Nat) : List Nat :=
  (List.range 13).map fun s =>
    (List.finRange 7).foldl
      (fun acc (a : Fin 7) => acc + if a.val ≤ s then prev.getD (s - a.val) 0 * g a else 0) 0

def coeff : (m : Nat) → (Fin m → Fin 7 → Nat) → List Nat
  | 0, _ => [1]
  | m+1, g => conv (g 0) (coeff m (fun i => g i.succ))

theorem conv_mono {f g : Fin 7 → Nat} {xs ys : List Nat}
    (hf : ∀ a, f a ≤ g a) (hx : ∀ s, xs.getD s 0 ≤ ys.getD s 0) (s : Nat) :
    (conv f xs).getD s 0 ≤ (conv g ys).getD s 0 := by
  by_cases hs : s < 13
  · simp only [conv,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hs,
      Option.map_some,Option.getD_some]
    have aux (as : List (Fin 7)) (a b : Nat) (hab : a ≤ b) :
        as.foldl (fun acc i => acc + if i.val ≤ s then xs.getD (s-i.val) 0 * f i else 0) a ≤
        as.foldl (fun acc i => acc + if i.val ≤ s then ys.getD (s-i.val) 0 * g i else 0) b := by
      induction as generalizing a b with
      | nil => exact hab
      | cons i is ih =>
        simp only [List.foldl_cons]
        apply ih
        apply Nat.add_le_add hab
        split
        · exact Nat.mul_le_mul (hx _) (hf _)
        · exact Nat.le_refl _
    exact aux _ 0 0 (Nat.le_refl _)
  · simp [conv,List.getD_eq_getElem?_getD,List.getElem?_eq_none
      (show (List.range 13).length ≤ s by simp; omega)]

theorem coeff_mono (n : Nat) (f g : Fin n → Fin 7 → Nat)
    (h : ∀ i d, f i d ≤ g i d) (s : Nat) : (coeff n f).getD s 0 ≤ (coeff n g).getD s 0 := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [coeff,coeff]
    exact conv_mono (h 0) (ih _ _ (fun i => h i.succ)) s

def charge (g : Fin 5 → Fin 7 → Nat) : Nat :=
  ((coeff 5 g).getD 12 0 * 10^9 + 1190 * 100000^5 - 1) / (1190 * 100000^5)

theorem charge_mono (f g : Fin 5 → Fin 7 → Nat) (h : ∀ i d, f i d ≤ g i d) :
    charge f ≤ charge g :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (coeff_mono 5 f g h 12)) _) _)

/-- The one-reader row of Mean.pUpExt. Relax all masked or shared
coordinates to full coverage, including counts greater than ten. -/
def weight (solo : Bool) (d : Fin 7) : Nat :=
  if solo then [100000,80589,61765,44454,29328,16807,7059].getD d.val 0 else 100000

def count (f : Fin 5 → Bool) : Nat :=
  (List.finRange 5).countP f

def five (a b c d e : Bool) (i : Fin 5) := [a,b,c,d,e].getD i.val false

theorem numeric : ∀ a b c d e : Bool,
    let f := five a b c d e
    (charge (fun i => weight (f i)) : Rat) / 10^9 ≤
      19/10 * (54/125)^count f := by
  decide +kernel

theorem block (f : Fin 5 → Bool) :
    (charge (fun i => weight (f i)) : Rat) / 10^9 ≤ 19/10 * (54/125)^count f := by
  have hf : f = five (f 0) (f 1) (f 2) (f 3) (f 4) := by
    funext i
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [hf]
  exact numeric (f 0) (f 1) (f 2) (f 3) (f 4)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint.Window.Overlap
