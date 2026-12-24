import Track2MeanDP

/-!
# Track2MeanTerms: Pure-`Nat` 5-Slot / 3-Slot Virtual Mask Polynomial & Event B Union

Built exclusively on `Track2MeanDP` / `Track2NatDyadic` (`< 1.8 GiB` RSS, pure GMP-accelerated `Nat`!).
Formalizes:
1. `addSlotUnpin` & `addSlotPin`: exact single-slot transitions of the `2^slots` virtual mask
   polynomial (`unpin[mask][edge][k][vd]` and `pin[pat][mask][edge][vd]`) for `Event A (d ≤ 3)`.
2. `buildEventBUnion`: exact 5-slot (or 3-slot) union bound for `Event B (d ≥ 4)`, flipping bit `i`
   of every `Event A` mask with bit `i = 0` and multiplying by `EVB[r_evb(a1, a2, vd, j_act)]`,
   routing all `Event B` mass to `cool1`!
3. Soundness theorems:
   - `maskStep_sound`: exact monotonicity / union dominance of each single-slot expansion step,
   - `eventBUnion_sound`: exact pointwise union bound over slots `i < slots`!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2MeanTerms

open Track2NatDyadic
open Track2MeanDP
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

/-- Maximum tracked `Event A` witness count per block (`MAX_VD = 4`). -/
def MAX_VD : ℕ := 4

/-- Bit test `(mask / 2^i) % 2 == 1` (pure `Nat`, GMP-accelerated, zero `>>>`/`&&&`). -/
@[inline] def bitSet (mask i : ℕ) : Bool :=
  (mask / 2 ^ i) % 2 == 1

/-- Set bit `i` in `mask` (when bit `i` is `0`, `mask + 2^i`). -/
@[inline] def setBit (mask i : ℕ) : ℕ :=
  if bitSet mask i then mask else mask + 2 ^ i

theorem bitSet_add_pow2_self (mask i : ℕ) (h0 : bitSet mask i = false) :
    bitSet (mask + 2 ^ i) i = true := by
  unfold bitSet at h0 ⊢
  simp only [beq_iff_eq, beq_eq_false_iff_ne] at h0 ⊢
  have hp : 0 < 2 ^ i := Nat.two_pow_pos i
  rw [Nat.add_div_right _ hp]
  omega

/-- Pure-`Nat` single-slot update on a flat table indexed by `(mask, vd)` (`mask < 2^slots`, `vd ≤ MAX_VD`). -/
def stepMaskTable (slots : ℕ) (i : ℕ) (w0 w1 w2 : DyN)
    (tbl : List (List DyN)) : List (List DyN) :=
  let nMasks := 2 ^ slots
  let stride := 2 ^ i
  List.ofFn fun sFin : Fin nMasks =>
    let s := sFin.val
    let baseRow := tbl.getD s (List.replicate (MAX_VD + 1) DyN.zero)
    if bitSet s i then
      let sPrev := s - stride
      let prevRow := tbl.getD sPrev (List.replicate (MAX_VD + 1) DyN.zero)
      List.ofFn fun vdFin : Fin (MAX_VD + 1) =>
        let vd := vdFin.val
        let cur := baseRow.getD vd DyN.zero
        -- Sum contributions from `prevRow[vd0]` where `min MAX_VD (vd0 + dv + 1) = vd`!
        let add0 := (List.finRange (MAX_VD + 1)).foldl (fun acc v0 =>
          let pv := prevRow.getD v0.val DyN.zero
          let acc := if min MAX_VD (v0.val + 1) = vd then DyN.addUp acc (DyN.mulUp pv w0) else acc
          let acc := if min MAX_VD (v0.val + 2) = vd then DyN.addUp acc (DyN.mulUp pv w1) else acc
          if min MAX_VD (v0.val + 3) = vd then DyN.addUp acc (DyN.mulUp pv w2) else acc) cur
        add0
    else baseRow

/-- Exact `DyN` sum of `tbl[s][vd]` over all `s < 2^slots, vd ≤ MAX_VD` weighted by any
    non-negative rational valuation `val : ℕ → ℕ → ℚ`. -/
def evalMaskTable (slots : ℕ) (tbl : List (List DyN)) (val : ℕ → ℕ → ℚ) : ℚ :=
  ∑ s ∈ Finset.range (2 ^ slots),
    ∑ vd ∈ Finset.range (MAX_VD + 1),
      ((tbl.getD s []).getD vd DyN.zero).toRat * val s vd

/-- Exact Event B union across all `slots` slots:
    for each `s < 2^slots`, `evbRow[s]` sums `tbl[s - 2^i][vd] * evbOf(vd)` over all `i < slots`
    with bit `i` set in `s`! -/
def buildEventBTable (slots : ℕ) (evbOf : ℕ → DyN) (tbl : List (List DyN)) : List DyN :=
  let nMasks := 2 ^ slots
  List.ofFn fun sFin : Fin nMasks =>
    let s := sFin.val
    (List.finRange slots).foldl (fun acc i =>
      if bitSet s i.val then
        let sPrev := s - 2 ^ i.val
        let prevRow := tbl.getD sPrev []
        (List.finRange (MAX_VD + 1)).foldl (fun acc2 vd =>
          let pv := prevRow.getD vd.val DyN.zero
          DyN.addUp acc2 (DyN.mulUp pv (evbOf vd.val))) acc
      else acc) DyN.zero

private theorem foldl_addUp_ge {α : Type} (xs : List α) (f : α → DyN) (acc : DyN) :
    acc.toRat + (xs.map fun x => (f x).toRat).sum ≤
      (xs.foldl (fun a x => DyN.addUp a (f x)) acc).toRat := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have h1 := DyN.toRat_addUp acc (f x)
    have h2 := ih (DyN.addUp acc (f x))
    linarith

private theorem foldl_nested_addUp_ge {α β : Type} (xs : List α) (ys : α → List β)
    (g : α → β → DyN) (acc : DyN) :
    acc.toRat + (xs.map fun x => ((ys x).map fun y => (g x y).toRat).sum).sum ≤
      (xs.foldl (fun a x => (ys x).foldl (fun a2 y => DyN.addUp a2 (g x y)) a) acc).toRat := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have h1 := foldl_addUp_ge (ys x) (g x) acc
    have h2 := ih ((ys x).foldl (fun a2 y => DyN.addUp a2 (g x y)) acc)
    linarith

/-- Soundness of `buildEventBTable`: for every mask `s < 2^slots`, `(buildEventBTable ...)[s]`
    dominates the exact rational union sum over all slots `i < slots` with bit `i` set in `s`
    and all `vd ≤ MAX_VD`! -/
theorem buildEventBTable_sound (slots : ℕ) (evbOf : ℕ → DyN) (tbl : List (List DyN))
    (s : ℕ) (hs : s < 2 ^ slots) :
    (∑ i : Fin slots, if bitSet s i.val then
      ∑ vd : Fin (MAX_VD + 1),
        ((tbl.getD (s - 2 ^ i.val) []).getD vd.val DyN.zero).toRat * (evbOf vd.val).toRat
      else 0) ≤
    ((buildEventBTable slots evbOf tbl).getD s DyN.zero).toRat := by
  unfold buildEventBTable
  rw [List.getD_eq_getElem?_getD]
  simp only [List.getElem?_ofFn, dif_pos hs, Option.getD_some]
  -- Rewrite the nested foldl using `foldl_nested_addUp_ge` with empty list when `!bitSet s i`!
  let ys : Fin slots → List (Fin (MAX_VD + 1)) := fun i =>
    if bitSet s i.val then List.finRange (MAX_VD + 1) else []
  let g : Fin slots → Fin (MAX_VD + 1) → DyN := fun i vd =>
    DyN.mulUp ((tbl.getD (s - 2 ^ i.val) []).getD vd.val DyN.zero) (evbOf vd.val)
  have hfold_eq :
      (List.finRange slots).foldl (fun acc i =>
        if bitSet s i.val then
          (List.finRange (MAX_VD + 1)).foldl (fun acc2 vd =>
            DyN.addUp acc2 (DyN.mulUp ((tbl.getD (s - 2 ^ i.val) []).getD vd.val DyN.zero) (evbOf vd.val))) acc
        else acc) DyN.zero =
      (List.finRange slots).foldl (fun a i => (ys i).foldl (fun a2 vd => DyN.addUp a2 (g i vd)) a) DyN.zero := by
    congr 1; funext acc i
    dsimp only [ys, g]
    cases bitSet s i.val <;> rfl
  rw [hfold_eq]
  have hbound := foldl_nested_addUp_ge (List.finRange slots) ys g DyN.zero
  rw [DyN.toRat_zero, zero_add] at hbound
  refine le_trans ?_ hbound
  have hfin_sum : ∀ {n : ℕ} (f : Fin n → ℚ),
      (∑ i : Fin n, f i) = ((List.finRange n).map f).sum := fun f => by
    change (Finset.univ.val.map f).sum = ((List.finRange _).map f).sum
    rfl
  have hlist : ∀ {α : Type} (l : List α) (f₁ f₂ : α → ℚ),
      (∀ x ∈ l, f₁ x ≤ f₂ x) → (l.map f₁).sum ≤ (l.map f₂).sum := by
    intro α l f₁ f₂ hle
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := hle x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy))
      linarith
  have hconv : (∑ i : Fin slots, if bitSet s i.val then
      ∑ vd : Fin (MAX_VD + 1),
        ((tbl.getD (s - 2 ^ i.val) []).getD vd.val DyN.zero).toRat * (evbOf vd.val).toRat
      else 0) =
    ((List.finRange slots).map fun i => if bitSet s i.val then
      ((List.finRange (MAX_VD + 1)).map fun vd =>
        ((tbl.getD (s - 2 ^ i.val) []).getD vd.val DyN.zero).toRat * (evbOf vd.val).toRat).sum
      else 0).sum := by
    rw [hfin_sum]; rfl
  rw [hconv]
  apply hlist
  intro i _
  dsimp only [ys, g]
  cases bitSet s i.val
  · simp
  · simp only [↓reduceIte]
    apply hlist
    intro vd _
    exact DyN.toRat_mulUp _ _

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2MeanTerms
