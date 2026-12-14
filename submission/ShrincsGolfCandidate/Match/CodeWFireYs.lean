import ShrincsGolfCandidate.Match.CodeWFireSt
import ShrincsGolfCandidate.Match.CodeWFireF4

section
/-! # Firewall: rounds 2 to 12 (`CodeWFireY.lean`, copy of `S2795/FireY.lean`)

Sibling `B` of round `m` is known but not opened. Signatures below its children have leaf `B` in round `m`, so they have no part in the
rest of the coverage, and their last two owner symbols can be shifted. -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW

variable {ι : Type*} {j : Nat} {t : Choice}

theorem mk_gen {U R e : Nat} (he : e < 512) (h : 3 ≤ R) (h' : R ≤ 14) : (∀ r, r + 3 ≤ R → owner U (mk R e) r = 0) ∧
    owner U (mk R e) (R - 2) = (if R = 3 then e / 128 else e / 64) ∧ owner U (mk R e) (R - 1) = e / 8 ∧ owner U (mk R e) R = e := by
  rcases Nat.eq_or_lt_of_le h with rfl | h3
  · have := mk_three (U := U) he
    exact ⟨fun r hr => by obtain rfl : r = 0 := by omega
                          exact this.1, by simpa using this.2.1, this.2.2.1, this.2.2.2⟩
  · rw [if_neg (by omega)]; exact mk_hi he h3 h'

theorem mk_leaf0 (R e r : Nat) (hr : r < 15) (h : R ≤ r ∨ r + 3 < R) : (mk R e).leaf r = 0 := by
  rw [mk_leaf _ _ _ hr, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.zero_mod]

theorem owner_same {s c : Choice} {r : Nat} (hr : r ≤ 15) (h : owner (2 ^ j) s r = 0) : owner (2 ^ j) (act s c) r = owner (2 ^ j) c r := by
  rw [owner_act s c r hr, h, Nat.zero_xor]
theorem leaf_same {s c : Choice} {r : Nat} (h : s.leaf r = 0) : (act s c).leaf r = c.leaf r := by rw [leaf_act, h, Nat.zero_xor]

/-- Relevant owners for sibling `B` of round `m`. -/
def RelY (m B r o : Nat) : Prop :=
  (r = m → 0 < o ∧ o < 8) ∧ (r = m + 1 → o < 8 ∧ o ≠ B) ∧ (r = m + 2 → o < 64 ∧ o / 8 ≠ B) ∧ (r = m + 3 → o / 64 ≠ B)

theorem meets_top (c : Choice) (h : t.leaf 1 = 0) (d : Nat) (h1 : 8 ≤ c.leaf 1) : meets 1 d t c ↔ d = 0 := by
  have := leaf_lt c 1
  rw [roundL_lo (by omega)] at this
  unfold meets agr
  rw [h, roundL_lo (by omega)]
  rcases d with _ | d
  · have : 1 ≤ c.leaf 1 / 2 ^ 3 := by omega
    simp only [Nat.sub_zero, Nat.zero_div, Nat.zero_add, Nat.reduceSub, iff_true]
    exact ⟨by omega, .inl (by omega)⟩
  · simp only [Nat.zero_div, Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false, not_and]
    intro h2
    exfalso
    have : 2 ^ (4 - (d + 1)) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    rcases Nat.div_eq_zero_iff.mp h2.symm with h3 | h3
    · exact absurd h3 (by positivity)
    · exact absurd (lt_of_lt_of_le h3 this) (by omega)

theorem kpY {m B e : Nat} (ht : Zt t) (hm : 2 ≤ m) (hm' : m ≤ 12) (hB : 0 < B ∧ B < 8) (he : e < 64) {c : Choice}
    (h1 : owner (2 ^ j) c (m + 1) % 8 = B) (h2 : owner (2 ^ j) c (m + 1) ≠ B) (h3 : 8 ≤ e → owner (2 ^ j) c (m + 1) % 64 = B) :
    Kp (2 ^ j) t no2 (RelY m B) c (act (mk (m + 1) e) c) := by
  obtain ⟨a0, a1, a2, a3⟩ := mk_gen (U := 2 ^ j) (R := m + 1) (e := e) (by omega) (by omega) (by omega)
  obtain ⟨b1, b2, b3⟩ := mk_late (U := 2 ^ j) (R := m + 1) (e := e) (by omega) a3
  have s0 := dig3 (2 ^ j) c (r := m) (by omega) (by omega)
  have s1 : owner (2 ^ j) c (m + 2) / 8 = owner (2 ^ j) c (m + 1) % 64 ∧ _ := dig3 (2 ^ j) c (r := m + 1) (by omega) (by omega)
  have lt := fun r (h : 0 < r) => owner_lt (2 ^ j) c h
  have z1 : owner (2 ^ j) (mk (m + 1) e) (m - 1) = 0 := by
    have : owner (2 ^ j) (mk (m + 1) e) (m - 1) = _ := a1
    rw [this]; split_ifs <;> omega
  have ow : ∀ r ≤ 14, r < m ∨ m + 4 ≤ r → owner (2 ^ j) (act (mk (m + 1) e) c) r = owner (2 ^ j) c r := fun r hr h => by
    refine owner_same (by omega) ?_
    rcases h with h | h
    · rcases Nat.lt_or_ge r (m - 1) with h' | h'
      · exact a0 r (by omega)
      · obtain rfl : r = m - 1 := by omega
        exact z1
    · have := b3 (r - (m + 4)) (by omega)
      rwa [show m + 1 + 3 + (r - (m + 4)) = r by omega] at this
  have z2 : e < 8 → owner (2 ^ j) (act (mk (m + 1) e) c) m = owner (2 ^ j) c m := fun h => by
    refine owner_same (by omega) ?_
    have : owner (2 ^ j) (mk (m + 1) e) m = _ := a2
    omega
  have lf : ∀ r ≤ 14, r < m - 1 ∨ m + 1 ≤ r → (act (mk (m + 1) e) c).leaf r = c.leaf r := fun r hr h => by
    refine leaf_same ?_
    rcases h with h | h
    · rw [mk_leaf _ _ _ (by omega), if_neg (by omega), if_neg (by omega)]
      split_ifs with h5
      · have h6 := roundL_mid (r := r + 2) (by omega) (by omega)
        have : 3 ≤ roundL (r + 1) := by unfold roundL; split_ifs <;> omega
        have : 2 ^ 6 ≤ 2 ^ (roundL (r + 1) + roundL (r + 2)) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod]
      · exact Nat.zero_mod _
    · exact mk_leaf0 _ _ _ (by omega) (by omega)
  have s2 : m + 2 < 14 → owner (2 ^ j) c (m + 3) / 8 = owner (2 ^ j) c (m + 2) % 64 ∧ _ := fun h => dig3 (2 ^ j) c (r := m + 2) (by omega) h
  have l1 := lt (m + 1) (by omega)
  have l0 := lt m (by omega)
  -- round `m - 1`
  have key : owner (2 ^ j) c (m - 1) = 0 → 8 ≤ e → m = 2 ∧ c.leaf 1 = 8 := fun h h' => by
    have h3 := h3 h'
    rcases Nat.eq_or_lt_of_le hm with rfl | h4
    · have := dig4 (2 ^ j) c (r := 1) (by omega)
      simp only [Nat.reduceAdd, Nat.reduceSub] at this h h2 s0 h3
      refine ⟨rfl, ?_⟩
      omega
    · exfalso
      have := dig3 (2 ^ j) c (r := m - 1) (by omega) (by omega)
      rw [show m - 1 + 1 = m by omega] at this
      omega
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d hd _ h0 hme => ?_, fun h0 => ?_, lf 14 le_rfl (by omega), rfl⟩
  · obtain ⟨r1, r2, r3, r4⟩ := hR
    by_cases hx : r < m ∨ m + 4 ≤ r
    · rw [ow r hr' hx, ho]
    · have : r = m ∨ r = m + 1 ∨ r = m + 2 ∨ r = m + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · by_cases h8 : e < 8
        · rw [z2 h8, ho]
        · have := r1 rfl; have := h3 (by omega); omega
      · have := r2 rfl; omega
      · have := r3 rfl; omega
      · have := r4 rfl; have := s2 (by omega); omega
  · by_cases hx : r < m ∨ m + 4 ≤ r
    · rw [ow r (by omega) hx]
      refine ⟨h0, ?_⟩
      by_cases hl : r < m - 1 ∨ m + 1 ≤ r
      · exact (meets_congr (lf r (by omega) hl) rfl d).mpr hme
      · obtain rfl : r = m - 1 := by omega
        by_cases h8 : e < 8
        · refine (meets_congr (leaf_same ?_) rfl d).mpr hme
          rw [mk_leaf _ _ _ (by omega), if_neg (by omega), if_pos (by omega), roundL_mid (r := m - 1 + 1) (by omega) (by omega),
            Nat.div_eq_of_lt (by omega), Nat.zero_mod]
        · obtain ⟨rfl, hl8⟩ := key h0 (by omega)
          have h9 : (act (mk (2 + 1) e) c).leaf 1 = e / 8 ^^^ 8 := by
            rw [leaf_act, hl8]; congr 1
            have : (mk 3 e).leaf 1 = e / 8 % 16 := mk_leaf 3 e 1 (by omega)
            rw [show 2 + 1 = 3 from rfl, this]; omega
          have h10 : 8 ≤ e / 8 ^^^ 8 := by
            have : ∀ y < 8, 8 ≤ y ^^^ 8 := by decide
            exact this _ (by omega)
          exact (meets_top _ (ht.leaf 1) d (by omega)).mpr ((meets_top _ (ht.leaf 1) d (by omega)).mp hme)
    · exfalso
      have : r = m ∨ r = m + 1 ∨ r = m + 2 ∨ r = m + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · have := s2 (by omega); omega
  · by_cases hx : 14 < m ∨ m + 4 ≤ 14
    · rw [ow 14 le_rfl hx, h0]
    · exfalso
      have : 14 = m + 2 ∨ 14 = m + 3 := by omega
      rcases this with h | h
      · rw [h] at h0; omega
      · have := s2 (by omega); rw [h] at h0; omega

end ShrincsGolfCandidate.CodeW.Fire

end

/-! # Firewall: one sibling of rounds 2 to 12 (`CodeWFireYs.lean`, copy of `S2795/FireYs.lean`) -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW
open Finset
open scoped Classical

variable {ι : Type*} {U : Nat} {t : Choice}

theorem blk_lt {L d x : Nat} (h : blk L d x) : x < 2 ^ (L - d) := by
  have h1 : 0 / 2 ^ (L - d) = x / 2 ^ (L - d) := h.1
  rw [Nat.zero_div] at h1
  exact (Nat.div_eq_zero_iff.mp h1.symm).resolve_left (by positivity)
theorem blk_ge {L d x : Nat} (h : blk L d x) : 2 ^ (L - (d + 1)) ≤ x := by
  by_contra h1
  exact h.2 (show 0 / _ = x / _ by rw [Nat.zero_div, Nat.div_eq_of_lt (by omega)])

theorem L16 (r : Nat) : 2 ^ roundL r ≤ 16 := Nat.pow_le_pow_right (by decide) (roundL_le r).2

/-- A sibling that is opened as soon as it is known can be counted as processed. -/
theorem St.next {c e0 e1 m B : Nat} {H : ι → Choice} (h : St U t c e0 e1 H) (hc : c = 16 * m + B) (hB : B < 16) (hm : m < 14)
    (ho : known U (Set.range H) (m + 1) B → opened U (Set.range H) (m + 1) B) : St U t (c + 1) e0 e1 H := by
  refine ⟨fun r hr d hd => ?_, h.2⟩
  rcases h.1 r hr d hd with h1 | h1 | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨h1, fun x hx hb => .inr ?_⟩)
    have h3 := (h2 x hx hb).resolve_left id
    have := L16 r
    by_cases hp : pr c r x
    · rw [if_pos hp] at h3; rw [if_pos ⟨by have := hp.1; omega, hp.2⟩]; exact h3
    · rw [if_neg hp] at h3
      split_ifs with hp'
      · have : 16 * r + x = c := by
          by_contra h5; exact hp ⟨by have := hp'.1; omega, hp'.2⟩
        obtain rfl : r = m := by omega
        obtain rfl : x = B := by omega
        exact ho h3
      · exact h3

theorem St.prev {c c' e0 e1 e0' e1' : Nat} {H : ι → Choice} (hc : c ≤ c') (h0 : e0 ≤ e0') (h1 : e1 ≤ e1') (h : St U t c' e0' e1' H) : St U t c e0 e1 H := by
  refine ⟨fun r hr d hd => ?_, h.2⟩
  rcases h.1 r hr d hd with h2 | h2 | ⟨h2, h3⟩
  · exact .inl h2
  · exact .inr (.inl h2)
  · refine .inr (.inr ⟨fun ha => h2 (by unfold ao at *; omega), fun x hx hb => .inr ?_⟩)
    have h4 := (h3 x hx hb).resolve_left id
    by_cases a : pr c' r x
    · rw [if_pos a] at h4
      split_ifs
      · exact h4
      · exact opened_known (by omega) h4
    · rw [if_neg a] at h4
      rw [if_neg fun b => a ⟨by have := b.1; omega, b.2⟩]
      exact h4

/-- Owner `x` in round `R`: every 512th signature. -/
theorem card_owner (j R x : Nat) (hR : 3 ≤ R) (hR' : R ≤ 14) (hx : x < 512) :
    Fintype.card Choice ≤ 512 * gc fun f => owner (2 ^ j) f R = x := by
  have lt : ∀ f : Choice, owner (2 ^ j) f R ^^^ x < 512 := fun f => Nat.xor_lt_two_pow (n := 9) (owner_lt _ f (by omega)) hx
  refine card_fresh (D := Fin 512) 512 (Fintype.card_fin _) (fun f => owner (2 ^ j) f R = x) (fun f => act (mk R (owner (2 ^ j) f R ^^^ x)) f)
    (fun f => ⟨owner (2 ^ j) f R, owner_lt _ f (by omega)⟩) (fun f => ?_) (fun f f' h h' => ?_)
  · rw [owner_act _ _ R (by omega), (mk_gen (lt f) hR hR').2.2.2, Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [Fin.mk.injEq] at h; rw [h] at h'; exact act_inj _ h'

/-- Five signatures with different leaves, from five opened owners of a group. -/
theorem five_sig {q j r g : Nat} {H : Fin q → Choice} (hr : 2 ≤ r) (hr' : r < 14)
    (h : 5 ≤ ((range 8).filter fun x => opened (2 ^ j) (Set.range H) (r + 1) (8 * g + x)).card) :
    5 ≤ (univ.filter fun i => owner (2 ^ j) (H i) r % 64 = g).card := by
  refine h.trans ?_
  have : ∀ x ∈ (range 8).filter fun x => opened (2 ^ j) (Set.range H) (r + 1) (8 * g + x), ∃ i, owner (2 ^ j) (H i) (r + 1) = 8 * g + x :=
    fun x hx => op_iff.mp (mem_filter.mp hx).2
  have : Nonempty (Fin q) := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < ((range 8).filter fun x => opened (2 ^ j) (Set.range H) (r + 1) (8 * g + x)).card)
    exact ⟨(this x hx).choose⟩
  choose! f hf using ‹∀ x ∈ _, ∃ i, _›
  refine card_le_card_of_injOn f (fun x hx => ?_) fun x hx y hy hxy => ?_
  · have h1 := hf x hx
    have h2 := (dig3 (2 ^ j) (H (f x)) hr hr').1
    have := mem_range.mp (mem_filter.mp hx).1
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    omega
  · have h1 := hf x hx; have h2 := hf y hy
    rw [hxy] at h1; omega

theorem xor_mod64 {a b o o' B : Nat} (ha : a < 64) (hb : b < 64) (h : o % 64 = B) (h' : o' % 64 = B) (he : a ^^^ o = b ^^^ o') : a = b := by
  have := congrArg (· % 2 ^ 6) he
  simp only [Nat.xor_mod_two_pow] at this
  rw [show 2 ^ 6 = 64 from rfl, h, h', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact xor_cancel this
theorem xor_mod8 {a b o o' B : Nat} (ha : a < 8) (hb : b < 8) (h : o % 8 = B) (h' : o' % 8 = B) (he : a ^^^ o = b ^^^ o') : a = b := by
  have := congrArg (· % 2 ^ 3) he
  simp only [Nat.xor_mod_two_pow] at this
  rw [show 2 ^ 3 = 8 from rfl, h, h', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact xor_cancel this

theorem not_f4 {S : Set Choice} (h : ¬ F4 U S) {r : Nat} (h1 : 3 ≤ r) (h2 : r ≤ 14) : (fset U S r).card ≤ 3 := by
  by_contra h3; exact h ⟨r, h1, h2, by omega⟩

theorem stepY {q j m B : Nat} (ht : Zt t) (hm : 2 ≤ m) (hm' : m ≤ 12) (hB : 0 < B ∧ B < 8) {b : ℚ}
    (hb : ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price true true 64 8 (n y) ≤ b) :
    pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * m + B) 2 1 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * m + B + 1) 2 1 H) +
      f4b q + b * 512 * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t (16 * m + B + 1) 2 1 H) := by
  let P (H : Fin q → Choice) : Prop := St (2 ^ j) t (16 * m + B) 2 1 H ∧ ¬ F4 (2 ^ j) (Set.range H) ∧
    ¬ opened (2 ^ j) (Set.range H) (m + 1) B ∧ known (2 ^ j) (Set.range H) (m + 1) B
  let HS (r x : Nat) : Prop := r = m ∧ x = B
  let P' (H : Fin q → Choice) : Prop := Cv (2 ^ j) t (pr (16 * m + B)) (ao 2 1) no2 HS H
  have h0 : 0 ≤ b := (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (hb (fun _ => 0) (by simp))
  have h1 : pb P ≤ b * pb P' := by
    refine pb_of_cnt (classes_le (m + 1) 64 8 (by decide) (by decide) (fun y : Fin 8 => y.val) Fin.val_injective (fun c => c.leaf (m + 1))
      (fun _ => true) (fun _ => true) (fun _ c => owner (2 ^ j) c (m + 1) % 64 = B ∧ owner (2 ^ j) c (m + 1) ≠ B)
      (fun _ c => owner (2 ^ j) c (m + 1) % 8 = B ∧ owner (2 ^ j) c (m + 1) ≠ B) P P' b ?_ ?_ ?_ ?_ ?_ hb)
    · rintro H ⟨-, hF, ho, hk⟩ y
      have hne : ∀ i, owner (2 ^ j) (H i) (m + 1) ≠ B := fun i hi => ho (op_iff.mpr ⟨i, hi⟩)
      have hf := full_of (by omega) (by omega) hk ho
      rw [Nat.mod_eq_of_lt (by omega)] at hf
      by_cases hy : opened (2 ^ j) (Set.range H) (m + 1 + 1) (8 * B + y.val)
      · obtain ⟨i, hi⟩ := op_iff.mp hy
        have := dig3 (2 ^ j) (H i) (r := m + 1) (by omega) (by omega)
        exact .inl ⟨rfl, i, by have := y.2; omega, by have := y.2; omega, hne i⟩
      · refine .inr ⟨rfl, ?_⟩
        have h14 : m + 2 < 14 := by
          by_contra h14
          have : m + 1 + 1 = 14 := by omega
          have h2 := hf y.val y.2
          rw [this] at h2 hy; exact hy h2
        have h3 := full_of (by omega) h14 (hf y.val y.2) hy
        rw [Nat.mod_eq_of_lt (by have := y.2; omega)] at h3
        have h4 := five_sig (by omega) h14 (five_open (by omega) (by omega) h3 fun h => not_f4 hF (by omega) (by omega))
        refine h4.trans (card_le_card fun i hi => ?_)
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        have h5 : owner (2 ^ j) (H i) (m + 2) / 8 = owner (2 ^ j) (H i) (m + 1) % 64 ∧ owner (2 ^ j) (H i) (m + 2) % 8 = _ ∧ _ :=
          dig3 (2 ^ j) (H i) (r := m + 1) (by omega) (by omega)
        have := y.2
        exact ⟨by omega, by omega, hne i⟩
    · intro y c e _
      exact leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
    · intro y c c' e e' h h' he he' heq
      have := congrArg (fun c => owner (2 ^ j) c (m + 1)) heq
      simp only [owner_act _ _ (m + 1) (by omega)] at this
      rw [(mk_gen (by omega) (by omega) (by omega)).2.2.2, (mk_gen (by omega) (by omega) (by omega)).2.2.2] at this
      exact xor_mod64 he he' h.1 h'.1 this
    · intro y c c' e e' h h' he he' heq
      have := congrArg (fun c => owner (2 ^ j) c (m + 1)) heq
      simp only [owner_act _ _ (m + 1) (by omega)] at this
      rw [(mk_gen (by omega) (by omega) (by omega)).2.2.2, (mk_gen (by omega) (by omega) (by omega)).2.2.2] at this
      exact xor_mod8 he he' h.1 h'.1 this
    · rintro H ⟨hS, -, -, -⟩ e he
      refine Cv.keep (Rel := RelY m B) (m + 1) hS (fun i => ?_) ?_ ?_
      · rcases he i with h | ⟨y, -, ⟨h, h'⟩ | ⟨h, h'⟩⟩
        · rw [h, mk_zero]; exact Kp.refl _ _ _
        · exact kpY ht hm hm' hB h' (by omega) h.2 fun _ => h.1
        · exact kpY ht hm hm' hB (by omega) h.1 h.2 fun h3 => by omega
      · intro r hr hr' o hR _ _ x hx
        rw [roundL_mid (by omega) hr'] at hx
        have hc : child r o x = (o * 8 + x) % 512 := by unfold child; rw [roundL_mid (by omega) hr']; rfl
        obtain ⟨-, r2, r3, r4⟩ := hR
        rw [hc]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · omega
        · omega
        · have := r2 (by omega); omega
        · have := r3 (by omega); omega
      · intro r hr d hd _ ha x hx hbk
        have hx0 := not_blk_zero hbk
        have hx8 : r = 1 → x < 8 := fun h => by
          subst h
          have h2 := blk_lt hbk
          rw [roundL_lo (by omega)] at h2
          have : 1 ≤ d := by by_contra h3; exact ha (.inr ⟨rfl, by omega⟩)
          exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ (4 - d) ≤ 2 ^ 3)
        have hx16 := L16 r
        have hx3 : 2 ≤ r → x < 8 := fun h => by rwa [roundL_mid h hr] at hx
        by_cases hBx : r = m ∧ x = B
        · exact .inl hBx
        refine .inr ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_⟩
        · by_cases h1 : r = 1
          · have := hx8 h1; omega
          · have := hx3 (by omega); omega
        · have := hx3 (by omega); omega
        · have := hx3 (by omega); omega
        · have := hx3 (by omega); omega
        · by_cases h : m ≤ r
          · exact .inr (by omega)
          · exact .inl ⟨by omega, fun h1 => by have := hx8 h1.1; omega⟩
  have h2 : pb P' ≤ (512 : Nat) * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t (16 * m + B + 1) 2 1 H) := by
    refine fresh_le (K := 512) _ (card_owner j (m + 1) B (by omega) (by omega) (by omega)) _ _ fun H f hH hf => ?_
    refine Cv.fill hH (fun r _ _ _ _ x hx h => ?_) (fun r d h => .inl h) (fun _ _ _ _ h => h.elim) (fun r _ x _ h => by rw [h.1, h.2]; exact hf)
    by_cases hp : pr (16 * m + B) r x
    · exact .inl hp
    · refine .inr ?_
      have : 16 * r + x = 16 * m + B := by
        by_contra h5; exact hp ⟨by have := h.1; omega, h.2⟩
      have := L16 r
      exact ⟨by omega, by omega⟩
  calc _ ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * m + B + 1) 2 1 H ∨ F4 (2 ^ j) (Set.range H)) + pb P := pb_or fun H hH => by
        by_cases hF : F4 (2 ^ j) (Set.range H)
        · exact .inl (.inr hF)
        by_cases ho : known (2 ^ j) (Set.range H) (m + 1) B ∧ ¬ opened (2 ^ j) (Set.range H) (m + 1) B
        · exact .inr ⟨hH, hF, ho.2, ho.1⟩
        · exact .inl (.inl (St.next hH rfl (by omega) (by omega) fun hk => by by_contra h; exact ho ⟨hk, h⟩))
    _ ≤ _ := by
        have a := pb_or (q := q) (P := fun H : Fin q → Choice => St (2 ^ j) t (16 * m + B + 1) 2 1 H ∨ F4 (2 ^ j) (Set.range H)) (fun H h => h)
        have c := f4_le j q
        have d := mul_le_mul_of_nonneg_left h2 h0
        push_cast at d
        linarith

end ShrincsGolfCandidate.CodeW.Fire
