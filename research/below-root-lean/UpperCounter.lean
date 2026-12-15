import UpperDigits

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 350000

/-- The decision in Contest.hit, before the validity test. -/
def candidate (l target : Nat) (a : Answer) : Option (List Nat) :=
  let x := a.toNat % 2^144
  if x < KH * CT l * NX l ∧ x / NX l % CT l = target then
    some (HT.unrank (w l) (L l) (V l) (x % NX l)) else none

theorem accepts {l c : Nat} {a : Answer} {ds : List Nat} {s : HTFields} {sib : Node}
    (hw : HT.decodeWord l a = some (ds,c)) (hj : HT.joinLeaf s l c = some sib) :
    candidate l (sib.toNat % CT l) a = some ds ∧ HT.validDigits l ds = true := by
  rw [(joined hw hj).1]
  have hv := (decoded hw).1
  simp only [HT.decodeWord] at hw
  split at hw <;> try contradiction
  rename_i ht
  split at hw <;> try contradiction
  cases hw
  exact ⟨if_pos ⟨ht,rfl⟩,hv⟩

abbrev Result := Nat × Option (Nat × List Nat)

/-- Evaluated searchSkipM at layer zero, retaining the first unread
counter on success, fuel exhaustion, and skip exhaustion. -/
def scan (target : Nat) (f : Nat → Answer) : Nat → Nat → Nat → Result
  | 0, c, _ => (c, none)
  | n+1, c, k =>
    match candidate 0 target (f c) with
    | none => scan target f n (c+1) k
    | some ds =>
      if HT.validDigits 0 ds then (c+1, some (c,ds))
      else match k with
        | 0 => (c+1, none)
        | j+1 => scan target f n (c+1) j

variable {t : Nat} {f g : Nat → Answer} {ds : List Nat} {u : Nat}

theorem visited (n c k : Nat) (hlo : c ≤ u) (hi : u < (scan t f n c k).1)
    (hd : candidate 0 t (f u) = some ds) (hv : HT.validDigits 0 ds = true) :
    (scan t f n c k).2 = some (u,ds) := by
  induction n generalizing c k with
  | zero => simp only [scan] at hi; omega
  | succ n ih =>
    by_cases he : c = u
    · subst c
      simp only [scan,hd,hv,if_true]
    rw [scan.eq_def] at hi ⊢; dsimp only at hi ⊢
    cases hx : candidate 0 t (f c) with
    | none =>
      rw [hx] at hi
      exact ih _ _ (by omega) hi
    | some xs =>
      rw [hx] at hi
      cases hb : HT.validDigits 0 xs <;> simp only [hb,Bool.false_eq_true,if_false,if_true] at hi ⊢
      · cases k with
        | zero => simp only at hi; omega
        | succ k => exact ih _ _ (by omega) hi
      · omega

theorem scan_congr (n c k : Nat)
    (ha : ∀ j, c ≤ j → j < (scan t f n c k).1 → g j = f j) :
    scan t g n c k = scan t f n c k := by
  have lo (m i b : Nat) : i ≤ (scan t f m i b).1 := by
    induction m generalizing i b with
    | zero => simp [scan]
    | succ m ih =>
      rw [scan.eq_def]; dsimp only
      split
      · exact Nat.le_trans (Nat.le_succ _) (ih _ _)
      split
      · exact Nat.le_succ _
      cases b
      · exact Nat.le_succ _
      · exact Nat.le_trans (Nat.le_succ _) (ih _ _)
  induction n generalizing c k with
  | zero => rfl
  | succ n ih =>
    have hc : c < (scan t f (n+1) c k).1 := by
      rw [scan.eq_def]; dsimp only
      split
      · exact lo _ _ _
      split
      · exact Nat.lt_succ_self _
      cases k
      · exact Nat.lt_succ_self _
      · exact lo _ _ _
    rw [scan.eq_def, scan.eq_def t f (n+1) c k]; dsimp only; rw [ha c (Nat.le_refl _) hc]
    rw [scan.eq_def] at ha; dsimp only at ha
    cases hx : candidate 0 t (f c) with
    | none =>
      rw [hx] at ha
      exact ih _ _ fun j hj => ha j (by omega)
    | some xs =>
      rw [hx] at ha
      cases hb : HT.validDigits 0 xs <;> simp only [hb,Bool.false_eq_true,if_false,if_true] at ha ⊢
      · cases k
        · rfl
        · exact ih _ _ fun j hj => ha j (by omega)

/-- In particular when the bottom attempt failed, every verifying
counter with the honest roots and sibling lies outside the search.
The same holds for a changed counter or digit vector on success.
Replacing all answers from that point onwards preserves the outcome. -/
theorem outside_search (h : Block → Answer) (p : Pos) (roots : Node × Node)
    (sib : Node) (s : HTFields) (ctr c : Nat) (xs : List Nat)
    (hw : HT.decodeWord 0 (h (HT.wordBlock p 0 ctr roots)) = some (xs,c))
    (hj : HT.joinLeaf s 0 c = some sib) :
    let f := fun j => h (HT.wordBlock p 0 j roots)
    let t := sib.toNat % CT 0
    let r := scan t f (CR 0) 0 13
    r.2 ≠ some (ctr,xs) → r.1 ≤ ctr ∧
      ∀ g, (∀ j < ctr, g j = f j) → scan t g (CR 0) 0 13 = r := by
  intro f t r hn
  obtain ⟨hd,hv⟩ := accepts hw hj
  have hu : r.1 ≤ ctr := Nat.le_of_not_gt fun he =>
    hn (visited (t:=t) (f:=f) _ _ _ (Nat.zero_le ctr) he hd hv)
  exact ⟨hu,fun _ hg => scan_congr _ _ _ fun j _ hj => hg j (Nat.lt_of_lt_of_le hj hu)⟩

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
