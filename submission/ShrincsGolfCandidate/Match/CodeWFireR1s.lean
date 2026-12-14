import ShrincsGolfCandidate.Match.CodeWFireYs

section
/-! # Firewall: siblings of round 1 (`CodeWFireR1.lean`, copy of `S2795/FireR1.lean`)

Sibling `B` of round 1 (not 0 or 8) is known but not opened. If no group below `B % 8` is full, eight signatures open its children, and
they can be shifted as in later rounds. Otherwise give up round 1 and add a signature that agrees with the target there. -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW

theorem agr_fin : ∀ (l : Fin 16) (a : Fin 4) (d : Fin 5), l.val % 4 = 0 → l.val ≠ 0 →
    (0 / 2 ^ (4 - d.val) = (a.val ^^^ l.val) / 2 ^ (4 - d.val) ↔ 0 / 2 ^ (4 - d.val) = l.val / 2 ^ (4 - d.val)) := by decide +kernel
theorem agr_shift (l : Nat) (hl : l < 16) (h4 : l % 4 = 0) (h0 : l ≠ 0) (a : Nat) (ha : a < 4) (d : Nat) (hd : d < 5) :
    agr 4 d 0 (a ^^^ l) ↔ agr 4 d 0 l := agr_fin ⟨l, hl⟩ ⟨a, ha⟩ ⟨d, hd⟩ h4 h0

open Finset
open scoped Classical

variable {j : Nat} {t : Choice}

def RelA (B r o : Nat) : Prop :=
  (r = 1 → 0 < o ∧ o < 4) ∧ (r = 2 → o < 16 ∧ o ≠ B) ∧ (r = 3 → o < 128 ∧ o / 8 ≠ B) ∧ (r = 4 → o / 64 ≠ B % 8)
/-- Below the target's owner of round 2 only. -/
def RelB (r o : Nat) : Prop := (r = 1 → 0 < o ∧ o < 4) ∧ r ≠ 2 ∧ (r = 3 → o < 8) ∧ (r = 4 → o < 64)

theorem RelB.toA {B r o : Nat} (hB : B % 8 ≠ 0) (h : RelB r o) : RelA B r o :=
  ⟨h.1, fun h2 => absurd h2 h.2.1, fun h3 => by have := h.2.2.1 h3; omega, fun h3 => by have := h.2.2.2 h3; omega⟩

theorem Kp.mono {U : Nat} {HL HL' Rel Rel' : Nat → Nat → Prop} {c c' : Choice} (h : Kp U t HL Rel c c') (h1 : ∀ r d, HL r d → HL' r d)
    (h2 : ∀ r o, Rel' r o → Rel r o) : Kp U t HL' Rel' c c' :=
  ⟨fun r o a b hr => h.rel r o a b (h2 r o hr), fun r hr d hd hl => h.a r hr d hd fun x => hl (h1 r d x), h.a14, h.l14, h.wd⟩

theorem mk2_late {U e : Nat} (he : e < 512) (hU : 2 ≤ U) : owner U (mk 2 e) 3 = e % 64 * 8 ∧ owner U (mk 2 e) 4 = e % 8 * 64 ∧
    ∀ r, 5 ≤ r → r ≤ 14 → owner U (mk 2 e) r = 0 := by
  obtain ⟨b1, b2, b3⟩ := mk_late (U := U) (R := 2) (e := e) le_rfl (mk_two he hU).2.2
  refine ⟨b1 (by omega), b2 (by omega), fun r h h' => ?_⟩
  have := b3 (r - 5) (by omega)
  rwa [show 2 + 3 + (r - 5) = r by omega] at this

theorem kpA {B e : Nat} (hj : 1 ≤ j) (ht : Zt t) (hB : B % 8 ≠ 0 ∧ B < 16) (he : e < 64) {c : Choice}
    (h1 : owner (2 ^ j) c 2 % 64 = B) (h2 : owner (2 ^ j) c 2 ≠ B) : Kp (2 ^ j) t no2 (RelA B) c (act (mk 2 e) c) := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  obtain ⟨a0, a1, a2⟩ := mk_two (U := 2 ^ j) (e := e) (by omega) hU
  obtain ⟨b1, b2, b3⟩ := mk2_late (U := 2 ^ j) (e := e) (by omega) hU
  have s0 := dig4 (2 ^ j) c (r := 0) (by omega)
  have s1 := dig4 (2 ^ j) c (r := 1) (by omega)
  have s2 := dig3 (2 ^ j) c (r := 2) (by omega) (by omega)
  have s3 := dig3 (2 ^ j) c (r := 3) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2 s3
  have l1 := owner_lt (2 ^ j) c (r := 1) (by omega)
  have l2 := owner_lt (2 ^ j) c (r := 2) (by omega)
  have o0 : owner (2 ^ j) (act (mk 2 e) c) 0 = owner (2 ^ j) c 0 := owner_same (by omega) (by omega)
  have o5 : ∀ r, 5 ≤ r → r ≤ 14 → owner (2 ^ j) (act (mk 2 e) c) r = owner (2 ^ j) c r := fun r h h' => owner_same (by omega) (b3 r h h')
  have lf : ∀ r, 2 ≤ r → r ≤ 14 → (act (mk 2 e) c).leaf r = c.leaf r := fun r h h' => leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d hd _ h0 hme => ?_, fun h0 => by rw [o5 14 (by omega) le_rfl, h0], lf 14 (by omega) le_rfl, rfl⟩
  · obtain ⟨r1, r2, r3, r4⟩ := hR
    by_cases hx : 5 ≤ r
    · rw [o5 r hx hr', ho]
    · exfalso
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · have := r1 rfl; omega
      · have := r2 rfl; omega
      · have := r3 rfl; omega
      · have := r4 rfl; omega
  · by_cases hx : 5 ≤ r
    · rw [o5 r hx (by omega)]; exact ⟨h0, (meets_congr (lf r (by omega) (by omega)) rfl d).mpr hme⟩
    · have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · refine ⟨by rw [o0, h0], ?_⟩
        rw [roundL_lo (by omega)] at hd
        have e1 : (act (mk 2 e) c).leaf 0 = e / 16 ^^^ c.leaf 0 := by
          rw [leaf_act, show (mk 2 e).leaf 0 = e / 16 % 16 from mk_leaf 2 e 0 (by omega)]; congr 1; omega
        have k := agr_shift (c.leaf 0) (by omega) (by omega) (by omega) (e / 16) (by omega)
        unfold meets at hme ⊢
        rw [roundL_lo (by omega), ht.leaf, digit_act] at *
        rw [e1, k d (by omega), k (d + 1) (by omega)]
        exact hme
      · omega
      · omega
      · omega
      · omega

theorem kpI {b e : Nat} (hj : 1 ≤ j) (hb : b ≠ 0) (he : e < 8) {c : Choice} (h1 : owner (2 ^ j) c 2 % 8 = b) :
    Kp (2 ^ j) t (fun r _ => r = 1) RelB c (act (mk 2 e) c) := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  obtain ⟨a0, a1, a2⟩ := mk_two (U := 2 ^ j) (e := e) (by omega) hU
  obtain ⟨b1, b2, b3⟩ := mk2_late (U := 2 ^ j) (e := e) (by omega) hU
  have s2 := dig3 (2 ^ j) c (r := 2) (by omega) (by omega)
  have s3 := dig3 (2 ^ j) c (r := 3) (by omega) (by omega)
  simp only [Nat.reduceAdd] at s2 s3
  have o0 : owner (2 ^ j) (act (mk 2 e) c) 0 = owner (2 ^ j) c 0 := owner_same (by omega) (by omega)
  have o1 : owner (2 ^ j) (act (mk 2 e) c) 1 = owner (2 ^ j) c 1 := owner_same (by omega) (by omega)
  have o5 : ∀ r, 5 ≤ r → r ≤ 14 → owner (2 ^ j) (act (mk 2 e) c) r = owner (2 ^ j) c r := fun r h h' => owner_same (by omega) (b3 r h h')
  have lf : ∀ r ≠ 1, r ≤ 14 → (act (mk 2 e) c).leaf r = c.leaf r := fun r h h' => leaf_same (by
    by_cases h0 : r = 0
    · subst h0; rw [show (mk 2 e).leaf 0 = e / 16 % 16 from mk_leaf 2 e 0 (by omega)]; omega
    · exact mk_leaf0 _ _ _ (by omega) (by omega))
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d hd hl h0 hme => ?_, fun h0 => by rw [o5 14 (by omega) le_rfl, h0], lf 14 (by omega) le_rfl, rfl⟩
  · obtain ⟨-, r2, r3, r4⟩ := hR
    by_cases hx : 5 ≤ r
    · rw [o5 r hx hr', ho]
    · have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [o1, ho]
      · exact absurd rfl r2
      · have := r3 rfl; omega
      · have := r4 rfl; omega
  · refine ⟨?_, (meets_congr (lf r hl (by omega)) rfl d).mpr hme⟩
    by_cases hx : 5 ≤ r
    · rw [o5 r hx (by omega), h0]
    · have : r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [o0, h0]
      · omega
      · omega
      · omega

/-- Owner `x` in round 2. -/
theorem card_owner2 (hj : 1 ≤ j) (x : Nat) (hx : x < 512) : Fintype.card Choice ≤ 512 * gc fun f => owner (2 ^ j) f 2 = x := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have lt : ∀ f : Choice, owner (2 ^ j) f 2 ^^^ x < 512 := fun f => Nat.xor_lt_two_pow (n := 9) (owner_lt _ f (by omega)) hx
  refine card_fresh (D := Fin 512) 512 (Fintype.card_fin _) (fun f => owner (2 ^ j) f 2 = x) (fun f => act (mk 2 (owner (2 ^ j) f 2 ^^^ x)) f)
    (fun f => ⟨owner (2 ^ j) f 2, owner_lt _ f (by omega)⟩) (fun f => ?_) (fun f f' h h' => ?_)
  · rw [owner_act _ _ 2 (by omega), (mk_two (lt f) hU).2.2, Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [Fin.mk.injEq] at h; rw [h] at h'; exact act_inj _ h'

/-- Agreement with the target in round 1: owner, leaf, word. -/
def same1 (j : Nat) (t f : Choice) : Prop := owner (2 ^ j) f 1 = 0 ∧ f.leaf 1 = 0 ∧ f.wd 1 = t.wd 1

theorem o1_lt (j : Nat) (f : Choice) : owner (2 ^ j) f 1 / 16 < 2 ^ j := by
  have := (dig4 (2 ^ j) f (r := 0) (by omega)).1
  simp only [Nat.zero_add] at this
  have h : owner (2 ^ j) f 0 < 2 ^ j := Nat.mod_lt _ (by positivity)
  omega

theorem zero1 (j : Nat) (f : Choice) : owner (2 ^ j) (act (mk 1 (owner (2 ^ j) f 1)) f) 1 = 0 := by
  have h := owner_lt (2 ^ j) f (r := 1) (by omega)
  rw [owner_act _ _ 1 (by omega), (mk_one (by omega) (o1_lt j f)).2.1, Nat.mod_eq_of_lt h, Nat.xor_self]

theorem card_same1 (j : Nat) (t : Choice) : Fintype.card Choice ≤ 512 * 16 * 255 * gc (same1 j t) := by
  let g (f : Choice) : Choice := let c := act (mk 1 (owner (2 ^ j) f 1)) f
    ⟨c.u, Function.update c.lf 1 0, Function.update c.wd 1 (t.wd 1)⟩
  refine card_fresh (D := Fin 512 × Fin 16 × Fin 255) (512 * 16 * 255) (by simp [Fintype.card_prod, Fintype.card_fin]) (same1 j t) g
    (fun f => (⟨owner (2 ^ j) f 1, owner_lt _ f (by omega)⟩, f.lf 1, f.wd 1)) (fun f => ⟨?_, ?_, ?_⟩) (fun f f' h h' => ?_)
  · exact zero1 j f
  · show ((Function.update (act (mk 1 (owner (2 ^ j) f 1)) f).lf 1 0) 1).val = 0
    simp
  · show Function.update (act (mk 1 (owner (2 ^ j) f 1)) f).wd 1 (t.wd 1) 1 = t.wd 1
    simp
  · have h1 : owner (2 ^ j) f 1 = owner (2 ^ j) f' 1 := congrArg (fun x => x.1.val) h
    have h2 : f.lf 1 = f'.lf 1 := congrArg (fun x => x.2.1) h
    have h3 : f.wd 1 = f'.wd 1 := congrArg (fun x => x.2.2) h
    simp only [g, h1, Choice.mk.injEq] at h'
    refine act_inj (mk 1 (owner (2 ^ j) f' 1)) ?_
    have e1 : (act (mk 1 (owner (2 ^ j) f' 1)) f).lf = (act (mk 1 (owner (2 ^ j) f' 1)) f').lf := funext fun r => by
      by_cases hr : r = 1
      · subst hr; show fx _ (f.lf 1) = fx _ (f'.lf 1); rw [h2]
      · have := congrFun h'.2.1 r
        rwa [Function.update_of_ne hr, Function.update_of_ne hr] at this
    have e2 : f.wd = f'.wd := funext fun r => by
      by_cases hr : r = 1
      · subst hr; exact h3
      · have := congrFun h'.2.2 r
        rwa [Function.update_of_ne hr, Function.update_of_ne hr] at this
    exact (Choice.mk.injEq ..).mpr ⟨h'.1, e1, e2⟩

theorem meets_same {r d : Nat} {f : Choice} (ht : Zt t) (hr : r < 15) (hl : f.leaf r = 0) (hw : f.wd ⟨r, hr⟩ = t.wd ⟨r, hr⟩) : meets r d t f := by
  refine ⟨by rw [ht.leaf, hl]; rfl, .inr (le_of_eq ?_)⟩
  unfold Choice.digit Choice.digits; rw [dif_pos hr, dif_pos hr, hw]

end ShrincsGolfCandidate.CodeW.Fire

end

/-! # Firewall: the steps of round 1 (`CodeWFireR1s.lean`, copy of `S2795/FireR1s.lean`) -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW
open Finset
open scoped Classical

variable {ι : Type*} {j : Nat} {t : Choice}

theorem blk_small {d x k : Nat} (hd : k ≤ d) (h : blk 4 d x) : x < 2 ^ (4 - k) :=
  lt_of_lt_of_le (blk_lt h) (Nat.pow_le_pow_right (by decide) (by omega))

theorem child3' {r o x : Nat} (h : 2 ≤ r) (h' : r < 14) (hx : x < 2 ^ roundL r) : child r o x = 8 * (o % 64) + x ∧ x < 8 := by
  rw [roundL_mid h h'] at hx
  unfold child; rw [roundL_mid h h']; omega

theorem step1 {q B : Nat} (hj : 1 ≤ j) (ht : Zt t) (hB : B % 8 ≠ 0 ∧ B < 16) {b1 : ℚ} {b2 : Fin 8 → ℚ}
    (hb1 : ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price true false 64 8 (n y) ≤ b1)
    (hb2 : ∀ y0, ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price (decide (y ≠ y0)) true 64 8 (n y) ≤ b2 y0) :
    pb (fun H : Fin q → Choice => St (2 ^ j) t (16 + B) 2 0 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t (16 + B + 1) 2 0 H) +
      f4b q + b1 * 512 * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t (16 + B + 1) 2 0 H) +
      (∑ y0, b2 y0) * (512 * 16 * 255) * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t 32 2 1 H) := by
  let Bad (H : Fin q → Choice) : Prop := St (2 ^ j) t (16 + B) 2 0 H ∧ ¬ F4 (2 ^ j) (Set.range H) ∧
    ¬ opened (2 ^ j) (Set.range H) 2 B ∧ known (2 ^ j) (Set.range H) 2 B
  let P (H : Fin q → Choice) : Prop := Bad H ∧ ∀ y < 8, ¬ full (2 ^ j) (Set.range H) 4 (8 * (B % 8) + y)
  let Q (y0 : Fin 8) (H : Fin q → Choice) : Prop := Bad H ∧ full (2 ^ j) (Set.range H) 4 (8 * (B % 8) + y0.val)
  let HS (r x : Nat) : Prop := r = 1 ∧ x = B
  let P' (H : Fin q → Choice) : Prop := Cv (2 ^ j) t (pr (16 + B)) (ao 2 0) no2 HS H
  let Q' (H : Fin q → Choice) : Prop := Cv (2 ^ j) t (pr (16 + B)) (ao 2 0) (fun r _ => r = 1) no2 H
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have h0 : 0 ≤ b1 := (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (hb1 (fun _ => 0) (by simp))
  have h0' : ∀ y, 0 ≤ b2 y := fun y => (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (hb2 y (fun _ => 0) (by simp))
  -- a direct child
  have dir : ∀ H : Fin q → Choice, Bad H → ∀ y < 8, opened (2 ^ j) (Set.range H) 3 (8 * B + y) →
      ∃ i, (H i).leaf 2 = y ∧ owner (2 ^ j) (H i) 2 % 64 = B ∧ owner (2 ^ j) (H i) 2 ≠ B := fun H hH y hy h => by
    obtain ⟨i, hi⟩ := op_iff.mp h
    have := dig3 (2 ^ j) (H i) (r := 2) (by omega) (by omega)
    simp only [Nat.reduceAdd] at this
    exact ⟨i, by omega, by omega, fun h => hH.2.2.1 (op_iff.mpr ⟨i, h⟩)⟩
  have kids : ∀ H : Fin q → Choice, Bad H → ∀ y < 8, known (2 ^ j) (Set.range H) 3 (8 * B + y) ∧
      (opened (2 ^ j) (Set.range H) 3 (8 * B + y) ∨ full (2 ^ j) (Set.range H) 4 (8 * (B % 8) + y)) := fun H hH y hy => by
    have h := full_of (by omega) (by omega) hH.2.2.2 hH.2.2.1
    rw [Nat.mod_eq_of_lt (by omega)] at h
    refine ⟨h y hy, ?_⟩
    by_cases ho : opened (2 ^ j) (Set.range H) 3 (8 * B + y)
    · exact .inl ho
    · have := full_of (r := 3) (by omega) (by omega) (h y hy) ho
      rw [show (8 * B + y) % 64 = 8 * (B % 8) + y by omega] at this
      exact .inr this
  have read2 : ∀ e < 512, owner (2 ^ j) (mk 2 e) 2 = e := fun e he => (mk_two he hU).2.2
  have hsib : ∀ r < 14, ∀ d < roundL r, ¬ ao 2 0 r d → ∀ x < 2 ^ roundL r, blk (roundL r) d x → r = 0 → 0 < x ∧ x < 4 := fun r hr d hd ha x hx hbk h => by
    subst h
    have h1 := not_blk_zero hbk
    rw [roundL_lo (by omega)] at hbk
    have : 2 ≤ d := by by_contra h3; exact ha (.inl ⟨rfl, by omega⟩)
    exact ⟨by omega, blk_small this hbk⟩
  have h1 : pb P ≤ b1 * pb P' := by
    refine pb_of_cnt (classes_le 2 64 8 (by decide) (by decide) (fun y : Fin 8 => y.val) Fin.val_injective (fun c => c.leaf 2)
      (fun _ => true) (fun _ => false) (fun _ c => owner (2 ^ j) c 2 % 64 = B ∧ owner (2 ^ j) c 2 ≠ B)
      (fun _ _ => False) P P' b1 ?_ ?_ ?_ (fun _ _ _ _ _ h => h.elim) ?_ hb1)
    · rintro H ⟨hH, hn⟩ y
      exact .inl ⟨rfl, dir H hH y.val y.2 ((kids H hH y.val y.2).2.resolve_right (hn _ y.2))⟩
    · intro y c e _; exact leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
    · intro y c c' e e' h h' he he' heq
      have := congrArg (fun c => owner (2 ^ j) c 2) heq
      simp only [owner_act _ _ 2 (by omega), read2 e (by omega), read2 e' (by omega)] at this
      exact xor_mod64 he he' h.1 h'.1 this
    · rintro H ⟨hH, hn⟩ e he
      refine Cv.keep (Rel := RelA B) 2 hH.1 (fun i => ?_) ?_ ?_
      · rcases he i with h | ⟨y, -, ⟨h, h'⟩ | ⟨h, -⟩⟩
        · rw [h, mk_zero]; exact Kp.refl _ _ _
        · exact kpA hj ht hB h' h.1 h.2
        · exact h.elim
      · intro r hr hr' o hR ho hk x hx
        obtain ⟨hc, hx8⟩ := child3' (o := o) hr hr' hx
        obtain ⟨-, r2, r3, -⟩ := hR
        rw [hc]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h h4 => ?_⟩
        · omega
        · omega
        · have := r2 (by omega); omega
        · obtain rfl : r = 3 := by omega
          have := r3 rfl
          have hf := full_of (by omega) (by omega) hk ho
          refine hn (o % 8) (by omega) ?_
          rwa [show 8 * (B % 8) + o % 8 = o % 64 by omega]
      · intro r hr d hd _ ha x hx hbk
        have h16 := L16 r
        have h8 : 2 ≤ r → x < 8 := fun h => by rwa [roundL_mid h hr] at hx
        by_cases hBx : r = 1 ∧ x = B
        · exact .inl hBx
        refine .inr ⟨⟨fun h => hsib r hr d hd ha x hx hbk (by omega), fun h => by omega, fun h => ?_, fun h => ?_⟩, ?_⟩
        · have := h8 (by omega); omega
        · have := h8 (by omega); omega
        · by_cases h : r = 0
          · exact .inl ⟨by omega, by omega⟩
          · exact .inr (by omega)
  have h2 : pb P' ≤ (512 : Nat) * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t (16 + B + 1) 2 0 H) := by
    refine fresh_le (K := 512) _ (card_owner2 hj B (by omega)) _ _ fun H f hH hf => ?_
    refine Cv.fill hH (fun r _ _ _ _ x hx h => ?_) (fun r d h => .inl h) (fun _ _ _ _ h => h.elim) (fun r _ x _ h => by rw [h.1, h.2]; exact hf)
    by_cases hp : pr (16 + B) r x
    · exact .inl hp
    · refine .inr ?_
      have : 16 * r + x = 16 + B := by
        by_contra h5; exact hp ⟨by have := h.1; omega, h.2⟩
      have := L16 r
      exact ⟨by omega, by omega⟩
  have g1 : ∀ y0, pb (Q y0) ≤ b2 y0 * pb Q' := fun y0 => by
    refine pb_of_cnt (classes_le 2 64 8 (by decide) (by decide) (fun y : Fin 8 => y.val) Fin.val_injective (fun c => c.leaf 2)
      (fun y => decide (y ≠ y0)) (fun _ => true) (fun _ c => owner (2 ^ j) c 2 % 64 = B ∧ owner (2 ^ j) c 2 ≠ B)
      (fun _ c => owner (2 ^ j) c 2 % 8 = B % 8) (Q y0) Q' (b2 y0) ?_ ?_ ?_ ?_ ?_ (hb2 y0))
    · rintro H ⟨hH, hn⟩ y
      have ind : full (2 ^ j) (Set.range H) 4 (8 * (B % 8) + y.val) →
          5 ≤ (univ.filter fun i => (H i).leaf 2 = y.val ∧ owner (2 ^ j) (H i) 2 % 8 = B % 8).card := fun h => by
        refine (five_sig (r := 3) (by omega) (by omega) (five_open (by omega) (by omega) h fun _ => not_f4 hH.2.1 (by omega) (by omega))).trans
          (card_le_card fun i hi => ?_)
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        have := dig3 (2 ^ j) (H i) (r := 2) (by omega) (by omega)
        simp only [Nat.reduceAdd] at this
        have := y.2
        omega
      by_cases hy : y = y0
      · subst hy; exact .inr ⟨rfl, by convert ind hn⟩
      · rcases (kids H hH y.val y.2).2 with h | h
        · exact .inl ⟨by simpa using hy, dir H hH y.val y.2 h⟩
        · exact .inr ⟨rfl, by convert ind h⟩
    · intro y c e _; exact leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
    · intro y c c' e e' h h' he he' heq
      have := congrArg (fun c => owner (2 ^ j) c 2) heq
      simp only [owner_act _ _ 2 (by omega), read2 e (by omega), read2 e' (by omega)] at this
      exact xor_mod64 he he' h.1 h'.1 this
    · intro y c c' e e' h h' he he' heq
      have := congrArg (fun c => owner (2 ^ j) c 2) heq
      simp only [owner_act _ _ 2 (by omega), read2 e (by omega), read2 e' (by omega)] at this
      exact xor_mod8 he he' h h' this
    · rintro H ⟨hH, -⟩ e he
      refine Cv.keep (Rel := RelB) 3 hH.1 (fun i => ?_) ?_ ?_
      · rcases he i with h | ⟨y, -, ⟨h, h'⟩ | ⟨h, h'⟩⟩
        · rw [h, mk_zero]; exact Kp.refl _ _ _
        · exact (kpA hj ht hB h' h.1 h.2).mono (fun _ _ h => h.elim) fun r o h => h.toA hB.1
        · exact kpI hj hB.1 h' h
      · intro r hr hr' o hR _ _ x hx
        obtain ⟨hc, hx8⟩ := child3' (o := o) (by omega) hr' hx
        obtain ⟨-, -, r3, -⟩ := hR
        rw [hc]
        exact ⟨fun h => by omega, by omega, fun h => by omega, fun h => by have := r3 (by omega); omega⟩
      · intro r hr d hd hl ha x hx hbk
        have h8 : 2 ≤ r → x < 8 := fun h => by rwa [roundL_mid h hr] at hx
        have h16 := L16 r
        refine .inr ⟨⟨fun h => hsib r hr d hd ha x hx hbk (by omega), by omega, fun h => h8 (by omega), fun h => by have := h8 (by omega); omega⟩, ?_⟩
        by_cases h : r = 0
        · exact .inl ⟨by omega, by omega⟩
        · exact .inr (by omega)
  have g2 : pb Q' ≤ (512 * 16 * 255 : Nat) * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t 32 2 1 H) := by
    refine fresh_le (K := 512 * 16 * 255) _ (card_same1 j t) _ _ fun H f hH hf => ?_
    refine Cv.fill hH (fun r _ d _ hl x hx h => .inl ⟨?_, h.2⟩) (fun r d h => ?_) (fun r _ d _ h => ?_) (fun _ _ _ _ h => h.elim)
    · have := h.1; have := L16 r; omega
    · rcases h with h | h
      · exact .inl (.inl h)
      · exact .inr h.1
    · subst h; exact ⟨hf.1, meets_same ht (by omega) hf.2.1 hf.2.2⟩
  have tot : pb Bad ≤ pb P + ∑ y0, pb (Q y0) := by
    refine (pb_or (P1 := P) (P2 := fun H => ∃ y0 ∈ (univ : Finset (Fin 8)), Q y0 H) fun H hH => ?_).trans (by
      have := pb_union (univ : Finset (Fin 8)) (P := fun H => ∃ y0 ∈ (univ : Finset (Fin 8)), Q y0 H) Q fun H h => h
      linarith)
    by_cases h : ∀ y < 8, ¬ full (2 ^ j) (Set.range H) 4 (8 * (B % 8) + y)
    · exact .inl ⟨hH, h⟩
    · push Not at h; obtain ⟨y, hy, h⟩ := h
      exact .inr ⟨⟨y, hy⟩, mem_univ _, hH, h⟩
  have big : ∑ y0, pb (Q y0) ≤ (∑ y0, b2 y0) * pb Q' := by rw [sum_mul]; exact sum_le_sum fun y _ => g1 y
  have hs0 : 0 ≤ ∑ y0, b2 y0 := sum_nonneg fun y _ => h0' y
  calc _ ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t (16 + B + 1) 2 0 H ∨ F4 (2 ^ j) (Set.range H)) + pb Bad := pb_or fun H hH => by
        by_cases hF : F4 (2 ^ j) (Set.range H)
        · exact .inl (.inr hF)
        by_cases ho : known (2 ^ j) (Set.range H) 2 B ∧ ¬ opened (2 ^ j) (Set.range H) 2 B
        · exact .inr ⟨hH, hF, ho.2, ho.1⟩
        · exact .inl (.inl (St.next (m := 1) hH rfl (by omega) (by omega) fun hk => by by_contra h; exact ho ⟨hk, h⟩))
    _ ≤ _ := by
        have a := pb_or (q := q) (P := fun H : Fin q → Choice => St (2 ^ j) t (16 + B + 1) 2 0 H ∨ F4 (2 ^ j) (Set.range H)) (fun H h => h)
        have c := f4_le j q
        have d := mul_le_mul_of_nonneg_left h2 h0
        have e := mul_le_mul_of_nonneg_left g2 hs0
        push_cast at d e
        linarith

/-- Leaf 8 of round 1 is never processed; nothing to do for it. -/
theorem skip8 {c e0 e1 : Nat} {H : ι → Choice} (hc : c = 24) (h : St (2 ^ j) t c e0 e1 H) : St (2 ^ j) t (c + 1) e0 e1 H := by
  refine ⟨fun r hr d hd => ?_, h.2⟩
  rcases h.1 r hr d hd with h1 | h1 | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨h1, fun x hx hb => .inr ?_⟩)
    have h3 := (h2 x hx hb).resolve_left id
    have := L16 r
    have e : pr c r x ↔ pr (c + 1) r x := by unfold pr; omega
    by_cases hp : pr c r x
    · rw [if_pos hp] at h3; rw [if_pos (e.mp hp)]; exact h3
    · rw [if_neg hp] at h3; rw [if_neg fun x => hp (e.mpr x)]; exact h3

/-- A level that the target's owner meets can be marked so. -/
theorem St.mark {U c e0 e1 e0' e1' : Nat} {H : ι → Choice} (h : St U t c e0 e1 H)
    (hm : ∀ r < 14, ∀ d < roundL r, ao e0' e1' r d → ao e0 e1 r d ∨ Amet U t H r d) : St U t c e0' e1' H := by
  refine ⟨fun r hr d hd => ?_, h.2⟩
  rcases h.1 r hr d hd with h1 | h1 | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · by_cases ha : ao e0' e1' r d
    · exact .inr (.inl ((hm r hr d hd ha).resolve_left h1))
    · exact .inr (.inr ⟨ha, h2⟩)

def RelE (r o : Nat) : Prop := (r = 1 → 0 < o ∧ o < 16) ∧ (r = 2 → o < 8) ∧ (r = 3 → o < 8) ∧ (r = 4 → o < 64)

theorem kpE1 {v e : Nat} (hj : 1 ≤ j) (hv : 8 < v ∧ v < 16) (he : e < 512) {c : Choice} (h1 : owner (2 ^ j) c 2 = v) (h2 : owner (2 ^ j) c 1 ≠ 0) :
    Kp (2 ^ j) t (fun r d => r = 1 ∧ d = 0) RelE c (act (mk 2 e) c) := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  obtain ⟨b1, b2, b3⟩ := mk2_late (U := 2 ^ j) (e := e) (by omega) hU
  have s0 := dig4 (2 ^ j) c (r := 0) (by omega)
  have s1 := dig4 (2 ^ j) c (r := 1) (by omega)
  have s2 := dig3 (2 ^ j) c (r := 2) (by omega) (by omega)
  have s3 := dig3 (2 ^ j) c (r := 3) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2 s3
  have l1 := owner_lt (2 ^ j) c (r := 1) (by omega)
  have o5 : ∀ r, 5 ≤ r → r ≤ 14 → owner (2 ^ j) (act (mk 2 e) c) r = owner (2 ^ j) c r := fun r h h' => owner_same (by omega) (b3 r h h')
  have lf : ∀ r, 2 ≤ r → r ≤ 14 → (act (mk 2 e) c).leaf r = c.leaf r := fun r h h' => leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d hd _ h0 hme => ?_, fun h0 => by rw [o5 14 (by omega) le_rfl, h0], lf 14 (by omega) le_rfl, rfl⟩
  · obtain ⟨r1, r2, r3, r4⟩ := hR
    by_cases hx : 5 ≤ r
    · rw [o5 r hx hr', ho]
    · exfalso
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · have := r1 rfl; omega
      · have := r2 rfl; omega
      · have := r3 rfl; omega
      · have := r4 rfl; omega
  · by_cases hx : 5 ≤ r
    · rw [o5 r hx (by omega)]; exact ⟨h0, (meets_congr (lf r (by omega) (by omega)) rfl d).mpr hme⟩
    · exfalso
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

/-- The target's owner of round 1 with a leaf in the other half. -/
def half1 (j : Nat) (f : Choice) : Prop := owner (2 ^ j) f 1 = 0 ∧ 8 ≤ f.leaf 1

theorem card_half1 (hj : 1 ≤ j) : Fintype.card Choice ≤ 1024 * gc (half1 j) := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have x8 : ∀ x : Fin 16, 8 ≤ (if 8 ≤ x.val then 0 else 8) ^^^ x.val := by decide +kernel
  have e8 : ∀ f : Choice, (if 8 ≤ f.leaf 1 then 0 else 8) < 512 := fun f => by split_ifs <;> omega
  refine card_fresh (D := Fin 512 × Bool) 1024 (by simp) (half1 j)
    (fun f => act (mk 2 (if 8 ≤ f.leaf 1 then 0 else 8)) (act (mk 1 (owner (2 ^ j) f 1)) f))
    (fun f => (⟨owner (2 ^ j) f 1, owner_lt _ f (by omega)⟩, decide (8 ≤ f.leaf 1))) (fun f => ⟨?_, ?_⟩) (fun f f' h h' => ?_)
  · rw [owner_act _ _ 1 (by omega), zero1, (mk_two (e8 f) hU).2.1]
    split_ifs <;> rfl
  · have hl : f.leaf 1 < 16 := (dig4 (2 ^ j) f (r := 1) (by omega)).2.2
    rw [leaf_act, leaf_act, mk_leaf0 1 _ 1 (by omega) (by omega), Nat.zero_xor, show ∀ e, (mk 2 e).leaf 1 = e % 16 % 16 from fun e => mk_leaf 2 e 1 (by omega)]
    have := x8 ⟨f.leaf 1, hl⟩
    simp only at this
    split_ifs at this ⊢ <;> exact this
  · have h1 : owner (2 ^ j) f 1 = owner (2 ^ j) f' 1 := congrArg (fun x => x.1.val) h
    have h2 : (8 ≤ f.leaf 1) = (8 ≤ f'.leaf 1) := propext (decide_eq_decide.mp (congrArg (fun x => x.2) h))
    simp only [h1, h2] at h'
    exact act_inj _ (act_inj _ h')

theorem amet_half {H : ι → Choice} (ht : Zt t) {i : ι} (h1 : owner (2 ^ j) (H i) 1 = 0) (h2 : 8 ≤ (H i).leaf 1) : Amet (2 ^ j) t H 1 0 :=
  ⟨i, h1, (meets_top _ (ht.leaf 1) 0 h2).mpr rfl⟩

theorem stepE1 {q : Nat} (hj : 1 ≤ j) (ht : Zt t) :
    pb (fun H : Fin q → Choice => St (2 ^ j) t 32 2 0 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t 32 2 1 H) +
      q.descFactorial 7 / 512 ^ 7 * 1024 * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t 32 2 1 H) := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  let P (H : Fin q → Choice) : Prop := St (2 ^ j) t 32 2 0 H ∧ ¬ Amet (2 ^ j) t H 1 0
  let P' (H : Fin q → Choice) : Prop := Cv (2 ^ j) t (pr 32) (ao 2 0) (fun r d => r = 1 ∧ d = 0) no2 H
  have h1 : pb P ≤ (q.descFactorial 7 / 512 ^ 7 : ℚ) * pb P' := by
    have := slots_le (q := q) (k := 7) (fun _ => 512) (fun _ => mk 2) (fun y c => owner (2 ^ j) c 2 = 9 + y.val ∧ owner (2 ^ j) c 1 ≠ 0) P P' ?_ ?_ ?_ ?_
    · refine pb_of_cnt ?_
      rw [prod_const, card_univ, Fintype.card_fin] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact_mod_cast this
    · rintro H ⟨hH, hn⟩ y
      rcases hH.1 1 (by omega) 0 (by rw [roundL_lo (by omega)]; omega) with h | h | ⟨-, h⟩
      · exact h.elim
      · exact absurd h hn
      · have hy := y.2
        have h3 := (h (9 + y.val) (by rw [roundL_lo (by omega)]; omega) (by
          rw [roundL_lo (by omega)]; unfold blk agr; simp only [Nat.zero_div, Nat.sub_zero, Nat.zero_add, Nat.reduceSub, Nat.reducePow]; omega)).resolve_left id
        rw [if_pos ⟨by omega, by omega⟩] at h3
        obtain ⟨i, hi⟩ := op_iff.mp h3
        refine ⟨i, hi, fun h0 => hn (amet_half ht h0 ?_)⟩
        have := dig4 (2 ^ j) (H i) (r := 1) (by omega)
        simp only [Nat.reduceAdd] at this hi
        omega
    · intro y y' c h h'; exact Fin.ext (by have := h.1; have := h'.1; omega)
    · intro y c c' e e' h h' he he' heq
      have := congrArg (fun c => owner (2 ^ j) c 2) heq
      simp only [owner_act _ _ 2 (by omega), (mk_two he hU).2.2, (mk_two he' hU).2.2, h.1, h'.1] at this
      exact xor_cancel this
    · rintro H ⟨hH, -⟩ G hG
      refine Cv.keep (Rel := RelE) 3 hH (fun i => ?_) ?_ ?_
      · rcases hG i with h | ⟨y, e, h, he, h'⟩
        · rw [h]; exact Kp.refl _ _ _
        · rw [h']; exact kpE1 hj (by have := y.2; omega) he h.1 h.2
      · intro r hr hr' o hR _ _ x hx
        obtain ⟨hc, hx8⟩ := child3' (o := o) (by omega) hr' hx
        obtain ⟨-, -, r3, -⟩ := hR
        rw [hc]
        exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by have := r3 (by omega); omega⟩
      · intro r hr d hd hl ha x hx hbk
        have h8 : 2 ≤ r → x < 8 := fun h => by rwa [roundL_mid h hr] at hx
        have h16 := L16 r
        have hx0 := not_blk_zero hbk
        have h1 : r = 1 → x < 8 := fun h => by
          subst h; rw [roundL_lo (by omega)] at hbk
          exact blk_small (k := 1) (by by_contra h3; exact hl ⟨rfl, by omega⟩) hbk
        refine .inr ⟨⟨fun h => by omega, fun h => h1 (by omega), fun h => h8 (by omega), fun h => by have := h8 (by omega); omega⟩, ?_⟩
        by_cases h : r < 2
        · exact .inl ⟨by omega, fun h2 => by have := h1 h2.1; omega⟩
        · exact .inr (by omega)
  have h2 : pb P' ≤ (1024 : Nat) * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t 32 2 1 H) := by
    refine fresh_le (K := 1024) _ (card_half1 hj) _ _ fun H f hH hf => ?_
    refine Cv.fill hH (fun _ _ _ _ _ _ _ h => .inl h) (fun r d h => ?_) (fun r _ d _ h => ?_) (fun _ _ _ _ h => h.elim)
    · rcases h with h | h
      · exact .inl (.inl h)
      · exact .inr ⟨h.1, by omega⟩
    · rw [h.1, h.2]; exact ⟨hf.1, (meets_top _ (ht.leaf 1) 0 hf.2).mpr rfl⟩
  have h3 : pb (fun H : Fin q → Choice => St (2 ^ j) t 32 2 0 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t 32 2 1 H) + pb P := pb_or fun H hH => by
    by_cases h : Amet (2 ^ j) t H 1 0
    · refine .inl (St.mark hH fun r _ d _ ha => ?_)
      rcases ha with ha | ⟨rfl, ha⟩
      · exact .inl (.inl ha)
      · obtain rfl : d = 0 := by omega
        exact .inr h
    · exact .inr ⟨hH, h⟩
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ q.descFactorial 7 / 512 ^ 7)
  push_cast at h4
  linarith

end ShrincsGolfCandidate.CodeW.Fire
