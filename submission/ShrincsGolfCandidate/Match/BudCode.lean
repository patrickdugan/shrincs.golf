import Mathlib.Data.List.GetD
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.S2795.BudVSkip

set_option Elab.async false

/-!
# Counter answers at 2,769 (`BudCode.lean`)

From `S2795/WotsProof.lean` and `BudVSkip.lean`: how many counter answers the signer takes or skips.
-/

namespace ShrincsGolfCandidate.S2769.Bud

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind compBlocks_seqM eval_seqM)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono)
open scoped BigOperators ENNReal

open ShrincsGolfCandidate.S2795 (cntW splitFind unrankHalf digFind)
open ShrincsGolfCandidate.S2795.WotsCode (find digFind_eq splitFind_eq find_spec find_eq find_succ sum_prefix_lt find_bij HalfOK unrankHalf_bij split_bij)
open ShrincsGolfCandidate.S2795.Budgets.SignV (wF mem_wF wG wG_succ wG_eq row_getD card_low card_carry card_low_carry)

theorem N_HTX_eq {l : Nat} (hl : l < 4) :
    N_HTX l = ∑ j ∈ Finset.range (htV l + 1), cntW (htW l) (htLeft l) j * cntW (htW l) (htRight l) (htV l - j) := by
  rw [totRow_all l hl, totRow_eq (by interval_cases l <;> decide)]

/-- `unrankWots` numbers the words: each rank below `N_HTX l` gives a word, each word has one rank. -/
theorem unrankWots_bij {l : Nat} (hl : l < 4) : Set.BijOn (unrankWots l) (Set.Iio (N_HTX l)) {v | WotsOK l v} := by
  have h := split_bij (htW l) (htLeft l) (htRight l) (htV l)
  rw [← N_HTX_eq hl, show htLeft l + htRight l = htL l by unfold htLeft htRight; omega] at h
  exact h

theorem unrankWots_ok {l r : Nat} (hl : l < 4) (hr : r < N_HTX l) : WotsOK l (unrankWots l r) := (unrankWots_bij hl).1 hr

theorem unrankWots_inj {l r r' : Nat} (hl : l < 4) (hr : r < N_HTX l) (hr' : r' < N_HTX l) (h : unrankWots l r = unrankWots l r') : r = r' :=
  (unrankWots_bij hl).2.1 hr hr' h

theorem skipOK_iff (l : Nat) (v : List Nat) : skipOK l v = true ↔ v.count (htW l - 1) ≤ 2 ∧ Fold.FoldOK l v := by
  unfold skipOK startsOf; exact decide_eq_true_iff

/-! ### Words that the signer takes

`Match2769.rule_counts`: the words with at most 2 largest digits, without those failing `FoldOK` (staggered 3-chain cyclic folding). -/

def foldBad (m d0 d1 d2 : Nat) : Bool :=
  !((3 ≤ d0 || m - 3 ≤ d2 || m ≤ d1) && (3 ≤ d1 || 6 ≤ d0 || m ≤ d2) && (m - 6 ≤ d2 || m - 3 ≤ d1 || m ≤ d0))

theorem foldBad_lt {m d0 d1 d2 : Nat} (hm : 6 ≤ m) (h : foldBad m d0 d1 d2 = true) : d0 < m ∧ d1 < m ∧ d2 < m := by
  unfold foldBad at h
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  omega

def badCnt (m a : Nat) : Nat :=
  ((List.range m).map fun d0 => ((List.range m).map fun d1 =>
    if d0 + d1 ≤ a ∧ a - d0 - d1 < m ∧ foldBad m d0 d1 (a - d0 - d1) = true then 1 else 0).sum).sum

/-- `foldRow`: bad 3-chain triples convolved with `cntRow u V k`. -/
def foldRow (m u V k : Nat) : Nat :=
  ((List.range (3 * m)).map fun a => if a ≤ V then badCnt m a * (cntRow u V k).getD (V - a) 0 else 0).sum

private theorem list_range_sum (n : Nat) (f : Nat → Nat) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Finset.sum_range_succ, ih]

theorem badCnt_eq (m a : Nat) : badCnt m a =
    ((Finset.range m ×ˢ Finset.range m).filter fun p => p.1 + p.2 ≤ a ∧ a - p.1 - p.2 < m ∧ foldBad m p.1 p.2 (a - p.1 - p.2) = true).card := by
  unfold badCnt
  rw [list_range_sum]
  simp only [list_range_sum, Finset.card_filter, Finset.sum_product]

theorem badCnt_zero {m a : Nat} (h : 3 * m ≤ a) : badCnt m a = 0 := by
  rw [badCnt_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range] at hp
  omega

theorem card_badCnt (m a : Nat) :
    ((wF m 3 a).filter fun q => foldBad m (q.getD 0 0) (q.getD 1 0) (q.getD 2 0) = true).card = badCnt m a := by
  rw [badCnt_eq]
  refine Finset.card_bij' (fun q _ => (q.getD 0 0, q.getD 1 0)) (fun p _ => [p.1, p.2, a - p.1 - p.2]) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, mem_wF, HalfOK, Finset.mem_product, Finset.mem_range] at hq ⊢
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hq
    rcases q with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩⟩ <;> simp at h1
    simp only [List.sum_cons, List.sum_nil, add_zero, List.getD_cons_zero, List.getD_cons_succ] at h3 h4 ⊢
    have a0 := h2 d0 (by simp); have a1 := h2 d1 (by simp); have a2 := h2 d2 (by simp)
    refine ⟨⟨a0, a1⟩, by omega, by omega, ?_⟩
    rwa [show a - d0 - d1 = d2 by omega]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_wF, HalfOK] at hp ⊢
    obtain ⟨⟨h0, h1⟩, h2, h3, h4⟩ := hp
    refine ⟨⟨rfl, fun d hd => ?_, by simp; omega⟩, h4⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  · intro q hq
    simp only [Finset.mem_filter, mem_wF, HalfOK] at hq
    obtain ⟨⟨h1, _, h3⟩, _⟩ := hq
    rcases q with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩⟩ <;> simp at h1
    simp only [List.sum_cons, List.sum_nil, add_zero, List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true, true_and] at h3 ⊢
    omega
  · intro p _; rfl

theorem foldRow_eq {m u : Nat} (hu : 0 < u) (V k : Nat) :
    foldRow m u V k = ∑ a ∈ Finset.range (V + 1), badCnt m a * cntW u k (V - a) := by
  unfold foldRow
  rw [list_range_sum]
  have h1 : ∑ a ∈ Finset.range (3 * m), (if a ≤ V then badCnt m a * (cntRow u V k).getD (V - a) 0 else 0) =
      ∑ a ∈ Finset.range (min (3 * m) (V + 1)), badCnt m a * cntW u k (V - a) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _))]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a ≤ V := by have := Finset.mem_range.mp ha; omega
      rw [if_pos ha', row_getD hu V k (V - a) (Nat.sub_le _ _)]
    · intro a ha hb
      have : ¬ a ≤ V := by
        have := Finset.mem_range.mp ha
        have : ¬ a < min (3 * m) (V + 1) := fun h => hb (Finset.mem_range.mpr h)
        omega
      rw [if_neg this]
  rw [h1]
  refine Finset.sum_subset (Finset.range_mono (Nat.min_le_right _ _)) fun a ha hb => ?_
  have : 3 * m ≤ a := by
    have := Finset.mem_range.mp ha
    have : ¬ a < min (3 * m) (V + 1) := fun h => hb (Finset.mem_range.mpr h)
    omega
  rw [badCnt_zero this, Nat.zero_mul]

private theorem check_skip_rows_0 : N_SKIP 0 + ∑ j ∈ Finset.range 3, (Fold.foldA 0).choose j * foldRow (Fold.foldM 0) (htW 0 - 1) (htV 0 - j * (htW 0 - 1)) (Fold.foldA 0 - j) =
    ∑ j ∈ Finset.range 3, (htL 0).choose j * (cntRow (htW 0 - 1) (htV 0) (htL 0 - j)).getD (htV 0 - j * (htW 0 - 1)) 0 := by decide +kernel
private theorem check_skip_rows_1 : N_SKIP 1 + ∑ j ∈ Finset.range 3, (Fold.foldA 1).choose j * foldRow (Fold.foldM 1) (htW 1 - 1) (htV 1 - j * (htW 1 - 1)) (Fold.foldA 1 - j) =
    ∑ j ∈ Finset.range 3, (htL 1).choose j * (cntRow (htW 1 - 1) (htV 1) (htL 1 - j)).getD (htV 1 - j * (htW 1 - 1)) 0 := by decide +kernel
private theorem check_skip_rows_2 : N_SKIP 2 + ∑ j ∈ Finset.range 3, (Fold.foldA 2).choose j * foldRow (Fold.foldM 2) (htW 2 - 1) (htV 2 - j * (htW 2 - 1)) (Fold.foldA 2 - j) =
    ∑ j ∈ Finset.range 3, (htL 2).choose j * (cntRow (htW 2 - 1) (htV 2) (htL 2 - j)).getD (htV 2 - j * (htW 2 - 1)) 0 := by decide +kernel
private theorem check_skip_rows_3 : N_SKIP 3 + ∑ j ∈ Finset.range 3, (Fold.foldA 3).choose j * foldRow (Fold.foldM 3) (htW 3 - 1) (htV 3 - j * (htW 3 - 1)) (Fold.foldA 3 - j) =
    ∑ j ∈ Finset.range 3, (htL 3).choose j * (cntRow (htW 3 - 1) (htV 3) (htL 3 - j)).getD (htV 3 - j * (htW 3 - 1)) 0 := by decide +kernel

/-- The sheet's numbers, from rows of `cntW`. -/
theorem skip_rows : ∀ l < 4, N_SKIP l + ∑ j ∈ Finset.range 3, (Fold.foldA l).choose j * foldRow (Fold.foldM l) (htW l - 1) (htV l - j * (htW l - 1)) (Fold.foldA l - j) =
    ∑ j ∈ Finset.range 3, (htL l).choose j * (cntRow (htW l - 1) (htV l) (htL l - j)).getD (htV l - j * (htW l - 1)) 0 := by
  intro l h
  interval_cases l
  · exact check_skip_rows_0
  · exact check_skip_rows_1
  · exact check_skip_rows_2
  · exact check_skip_rows_3

/-- Words of `k + 3` digits with `j` largest digits `u` and the last 3 digits failing `FoldOK`. -/
theorem card_bad {m u : Nat} (hm6 : 6 ≤ m) (hm : m ≤ u) (j k V : Nat) :
    ((wF (u + 1) (k + 3) V).filter fun v => v.count u = j ∧ foldBad m (v.getD k 0) (v.getD (k + 1) 0) (v.getD (k + 2) 0) = true).card =
      ∑ a ∈ Finset.range (V + 1), badCnt m a * wG u j k (V - a) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v : List Nat => (v.drop k).sum) (t := Finset.range (V + 1))]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha := Finset.mem_range.mp ha
    rw [← card_badCnt, wG, ← Finset.card_product]
    refine Finset.card_bij' (fun v _ => (v.drop k, v.take k)) (fun x _ => x.2 ++ x.1) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, mem_wF, HalfOK] at hv
      obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩ := hv
      have l3 : (v.drop k).length = 3 := by rw [List.length_drop]; omega
      have g0 : (v.drop k).getD 0 0 = v.getD k 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have g1 : (v.drop k).getD 1 0 = v.getD (k + 1) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have g2 : (v.drop k).getD 2 0 = v.getD (k + 2) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hbad : foldBad m ((v.drop k).getD 0 0) ((v.drop k).getD 1 0) ((v.drop k).getD 2 0) = true := by rwa [g0, g1, g2]
      obtain ⟨b0, b1, b2⟩ := foldBad_lt hm6 hbad
      have lo : ∀ d ∈ v.drop k, d < m := fun d hd => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · rwa [List.getD_eq_getElem _ _ hi] at b0
        · rwa [List.getD_eq_getElem _ _ hi] at b1
        · rwa [List.getD_eq_getElem _ _ hi] at b2
      have e := List.take_append_drop k v
      have es : (v.take k).sum + (v.drop k).sum = V := by rw [← List.sum_append, e, h3]
      have ec : (v.take k).count u + (v.drop k).count u = j := by rw [← List.count_append, e, h4]
      have c0 : (v.drop k).count u = 0 := List.count_eq_zero.mpr fun h => by have := lo _ h; omega
      simp only [Finset.mem_product, Finset.mem_filter, mem_wF, HalfOK]
      exact ⟨⟨⟨l3, lo, h6⟩, hbad⟩, ⟨by rw [List.length_take]; omega, fun d hd => h2 d (List.mem_of_mem_take hd), by omega⟩, by omega⟩
    · rintro ⟨q, p⟩ hx
      simp only [Finset.mem_product, Finset.mem_filter, mem_wF, HalfOK] at hx
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, ⟨h5, h6, h7⟩, h8⟩ := hx
      simp only [Finset.mem_filter, mem_wF, HalfOK]
      have g : ∀ i, (p ++ q).getD (k + i) 0 = q.getD i 0 := fun i => by
        rw [List.getD_append_right _ _ _ _ (by omega), h5, Nat.add_sub_cancel_left]
      refine ⟨⟨⟨by rw [List.length_append]; omega, fun d hd => ?_, by rw [List.sum_append]; omega⟩, ?_, ?_⟩, ?_⟩
      · rcases List.mem_append.mp hd with h | h
        · exact h6 d h
        · have := h2 d h; omega
      · rw [List.count_append, h8, List.count_eq_zero.mpr fun h => by have := h2 _ h; omega, Nat.add_zero]
      · have g0 : (p ++ q).getD k 0 = q.getD 0 0 := by simpa using g 0
        rw [g0, g 1, g 2]; exact h4
      · rw [← h5, List.drop_left]; exact h3
    · intro v _; exact List.take_append_drop k v
    · rintro ⟨q, p⟩ hx
      simp only [Finset.mem_product, Finset.mem_filter, mem_wF, HalfOK] at hx
      obtain ⟨-, ⟨h5, -, -⟩, -⟩ := hx
      simp only [← h5, List.drop_left, List.take_left]
  · intro v hv
    have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
    rw [mem_wF, HalfOK] at h
    have es : (v.take k).sum + (v.drop k).sum = V := by rw [← List.sum_append, List.take_append_drop, h.2.2]
    simp only [Finset.coe_range, Set.mem_Iio]; omega

theorem sum_bad {m u j k V : Nat} (hu : 0 < u) (hj : j * u ≤ V) :
    ∑ a ∈ Finset.range (V + 1), badCnt m a * wG u j k (V - a) = k.choose j * foldRow m u (V - j * u) (k - j) := by
  rw [foldRow_eq hu, Finset.mul_sum]
  symm
  refine (Finset.sum_congr rfl fun a ha => ?_).trans (Finset.sum_subset (Finset.range_mono (by omega)) fun a ha hb => ?_)
  · have ha := Finset.mem_range.mp ha
    rw [wG_eq, if_pos (by omega), Nat.sub_right_comm]
    ring
  · have ha := Finset.mem_range.mp ha
    have hb : ¬ a < V - j * u + 1 := fun h => hb (Finset.mem_range.mpr h)
    rw [wG_eq u, if_neg (by omega), Nat.mul_zero]

/-- A class of words by its number of largest digits. -/
theorem card_le2 {S : Finset (List Nat)} {u : Nat} (P : List Nat → Prop) [DecidablePred P] :
    (S.filter fun v => v.count u ≤ 2 ∧ P v).card = ∑ j ∈ Finset.range 3, (S.filter fun v => v.count u = j ∧ P v).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v : List Nat => v.count u) (t := Finset.range 3)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr fun v _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by omega, h.2⟩, h.1⟩⟩)
  · intro v hv
    have := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.1
    simp only [Finset.coe_range, Set.mem_Iio]; omega

/-- Words that the signer takes. -/
theorem words_skip {l : Nat} (hl : l < 4) : ((wF (htW l) (htL l) (htV l)).filter fun v => skipOK l v = true).card = N_SKIP l := by
  have hw : 2 ≤ htW l ∧ 2 * (htW l - 1) ≤ htV l ∧ 6 ≤ Fold.foldM l ∧ Fold.foldM l ≤ htW l - 1 ∧ Fold.foldA l + 3 = htL l := by interval_cases l <;> decide
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw
  have jl : ∀ j ∈ Finset.range 3, j * (htW l - 1) ≤ htV l := fun j hj => (Nat.mul_le_mul_right _ (by have := Finset.mem_range.mp hj; omega)).trans w2
  have e1 : ((wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ True).card =
      ∑ j ∈ Finset.range 3, (htL l).choose j * (cntRow (htW l - 1) (htV l) (htL l - j)).getD (htV l - j * (htW l - 1)) 0 := by
    rw [card_le2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [row_getD (by omega) _ _ _ (Nat.sub_le _ _), ← (wG_eq (htW l - 1) (htL l) j (htV l)).trans (if_pos (jl j hj)), wG, Nat.sub_add_cancel (by omega)]
    simp only [and_true]
  have e2 : ((wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ ¬ Fold.FoldOK l v).card =
      ∑ j ∈ Finset.range 3, (Fold.foldA l).choose j * foldRow (Fold.foldM l) (htW l - 1) (htV l - j * (htW l - 1)) (Fold.foldA l - j) := by
    rw [card_le2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← sum_bad (by omega) (jl j hj), ← card_bad w3 w4, Nat.sub_add_cancel (by omega), w5]
    refine congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
    unfold Fold.FoldOK foldBad
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    tauto
  have e3 := Finset.card_filter_add_card_filter_not (s := (wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ True) (fun v => Fold.FoldOK l v)
  rw [Finset.filter_filter, Finset.filter_filter] at e3
  simp only [and_true] at e1 e3
  have e4 : ((wF (htW l) (htL l) (htV l)).filter fun v => skipOK l v = true) = (wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ Fold.FoldOK l v :=
    Finset.filter_congr fun v _ => skipOK_iff l v
  have := skip_rows l hl
  rw [e4]; omega

/-- Word numbers that the signer takes. -/
theorem ranks_skip {l : Nat} (hl : l < 4) : ((Finset.range (N_HTX l)).filter fun r => skipOK l (unrankWots l r) = true).card = N_SKIP l := by
  rw [← words_skip hl]
  have hb := unrankWots_bij hl
  refine Finset.card_bij (fun r _ => unrankWots l r) (fun r hr => ?_) (fun r hr r' hr' h => ?_) (fun v hv => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨(mem_wF _ _ _ _).mpr (hb.1 (Finset.mem_range.mp h1)), h2⟩
  · exact hb.2.1 (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) (Finset.mem_range.mp (Finset.mem_filter.mp hr').1) h
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
    obtain ⟨r, hr, rfl⟩ := hb.2.2 ((mem_wF _ _ _ _).mp h1)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, h2⟩, rfl⟩

theorem hWotsX_eq (u : BitVec 256) : hWotsX u = u.toNat % 2 ^ 144 := by rw [hWotsX, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem carry_room : ∀ l < 4, K_HIT_144 * htCarryT l * N_HTX l ≤ 2 ^ 144 := by decide +kernel

theorem target_iff (l t : Nat) (u : BitVec 256) (v : List Nat) : decodeHWotsTarget l t u = some v ↔
    hWotsX u < K_HIT_144 * htCarryT l * N_HTX l ∧ hWotsX u / N_HTX l % htCarryT l = t ∧ unrankWots l (hWotsX u % N_HTX l) = v := by
  unfold decodeHWotsTarget decodeHWots
  dsimp only
  split_ifs with h
  · dsimp only; split_ifs with h' <;> simp [h, h']
  · simp [h]

theorem target_ok {l t : Nat} (hl : l < 4) {u : BitVec 256} {v : List Nat} (h : decodeHWotsTarget l t u = some v) : WotsOK l v := by
  obtain ⟨h1, -, rfl⟩ := (target_iff l t u v).mp h
  exact unrankWots_ok hl (Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1))

/-- Answers that decode, for the signer's carry, to a word with property `p`. -/
theorem card_target {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) (p : List Nat → Prop) [DecidablePred p]
    [DecidablePred fun u : BitVec 256 => ∃ v, decodeHWotsTarget l t u = some v ∧ p v] :
    (Finset.univ.filter fun u : BitVec 256 => ∃ v, decodeHWotsTarget l t u = some v ∧ p v).card =
      K_HIT_144 * ((Finset.range (N_HTX l)).filter fun r => p (unrankWots l r)).card * 2 ^ 112 := by
  rw [← card_low_carry (carry_room l hl) ht fun r => p (unrankWots l r)]
  refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
  simp only [target_iff]
  constructor
  · rintro ⟨v, ⟨h1, h2, rfl⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨_, ⟨h1, h2, rfl⟩, h3⟩

end ShrincsGolfCandidate.S2769.Bud
