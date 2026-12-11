import ShrincsGolfCandidate.S2795.PairM2Step

/-!
# Step M: two targets with the same owner, one middle round (definitions)

State: `a` signatures with the owner, `b` more in the group, `h` more with the same last leaf; `s = a + b`, `O = q - s - h`.
-/
namespace P512S
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open Finset
section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Law of two targets with one owner at the same leaf `l` (two target words, the same signature words), `x` hits at `l`. -/
def K2OKm (q : ℕ) (K2 : ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Leaf) (x : ℕ), Fintype.card Z ≤ q → x ≤ Fintype.card Z →
    (umean (Z → Leaf) fun r => umean (M → Wd) fun v => if (univ.filter fun i => r i = l).card = x then frZ M l r v * frZ M l r v else 0) ≤
      K2 M.card (Fintype.card Z - M.card) x

/-- Law of two targets with one owner at different leaves `l`, `m`, with `x` hits at `l` and `z` hits at `m`. -/
def TSOK (q : ℕ) (TS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l m : Leaf) (x z : ℕ), l ≠ m → Fintype.card Z ≤ q → x + z ≤ Fintype.card Z →
    (umean (Z → Leaf) fun r => umean (M → Wd) fun v =>
      if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = z then frZ M l r v * frZ M m r v else 0) ≤
      TS (dvl l m) M.card (Fintype.card Z - M.card) x z

/-- One middle round for two targets with the same owner `t`. `Φ` is the value of the later rounds after different leaves, `Ψ` after the same leaf.
Whole value: `Ψ p t = Φ p t t`. Part with `t'` different from `t`: `Ψ` counts only the later paths of `t'` that differ from those of `t`. -/
noncomputable def ownRound (Φ : (I → Owner) → Owner → Owner → ℚ) (Ψ : (I → Owner) → Owner → ℚ) (p : I → Owner) (t : Owner) : ℚ :=
  umean (I → Leaf) fun r => umean (I → Wd) fun v => umean Leaf fun l => ∑ m : Leaf, frc p t l r v * frc p t m r v *
    if m = l then Ψ (fun i => shift (p i) (r i)) (shift t l) else Φ (fun i => shift (p i) (r i)) (shift t l) (shift t m)

/-- `Ψ` obeys the bound `V` for all owners. -/
def OwnOK (Ψ : (I → Owner) → Owner → ℚ) (V : Tab) : Prop := ∀ p t, Ψ p t ≤ V (sA p t) (sB p t) (sH p t)

/-- **Contraction of a merge term** over the `H` signatures with the same last leaf: `j` hit the leaf of `t`, `k` that of `t'`. -/
def cMg (K1 : ℕ → ℕ → ℕ → ℚ) (f : Fam) (x z H : ℕ) : ℚ := ∑ j ∈ range (H + 1), ∑ k ∈ range (H - j + 1),
  (H.choose j * (H - j).choose k : ℕ) * (6 * f.u) ^ (H - j - k) / 8 ^ H * mrg K1 f x j z k
/-- Value after different leaves with `x`, `z` hits among the `s` signatures of the group. -/
def mD (K1 : ℕ → ℕ → ℕ → ℚ) (Ws : List Tab) (fs : List Fam) (s x z H O : ℕ) : ℚ :=
  (Ws.map fun W => barK 1 W x H O * barK 1 W z H O).sum +
    (fs.map fun f => cMg K1 f x z H * f.u ^ (s - x - z) * ((6 * f.u + 2 * f.v) / 8) ^ O).sum
/-- Value of step M: same next leaf (`K2`), different next leaves (`TS`, summed over the seven other leaves). -/
def mV (K2 : ℕ → ℕ → ℕ → ℚ) (TS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (K1 : ℕ → ℕ → ℕ → ℚ) (Ws : List Tab) (fs : List Fam) (V : Tab) (q a b h : ℕ) : ℚ :=
  ∑ x ∈ range (a + b + 1), K2 a b x * barK 1 V x h (q - a - b - h) +
  ∑ x ∈ range (a + b + 1), ∑ z ∈ range (a + b - x + 1), ks7 TS a b x z * mD K1 Ws fs (a + b) x z h (q - a - b - h)
end
end P512S

/-! Step M: proof. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset)
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### Exact law of the hits at two leaves -/
/-- Probability of `J` hits at `l` and `K` hits at `m` among `n` signatures. -/
def triM (n J K : ℕ) : ℚ := (n.choose J * (n - J).choose K : ℕ) * 6 ^ (n - J - K) / 8 ^ n

theorem mean_triM (S : Finset I) {l m : Leaf} (h : l ≠ m) (J : ℕ) {K : ℕ} (hK : K ≤ S.card) :
    umean (I → Leaf) (fun r => if hc S l r = J ∧ hc S m r = K then (1 : ℚ) else 0) = triM S.card J K := by
  classical
  set n := S.card with hn
  let P : Polynomial ℚ := ∑ K ∈ range (n + 1), Polynomial.C (umean (I → Leaf) fun r => if hc S l r = J ∧ hc S m r = K then (1 : ℚ) else 0) * Polynomial.X ^ K
  let Q : Polynomial ℚ := ∑ K ∈ range (n + 1), Polynomial.C (triM n J K) * Polynomial.X ^ K
  have key : P = Q := by
    refine Polynomial.funext fun κ => ?_
    simp only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have e1 : ∑ K ∈ range (n + 1), (umean (I → Leaf) fun r => if hc S l r = J ∧ hc S m r = K then (1 : ℚ) else 0) * κ ^ K =
        umean (I → Leaf) fun r => if hc S l r = J then κ ^ hc S m r else 0 := by
      simp_rw [← umean_mul_right]
      rw [← umean_sum]
      refine umean_congr fun r => ?_
      rw [sum_eq_single (hc S m r)]
      · by_cases a : hc S l r = J <;> simp [a]
      · intro b _ hb; simp [hb.symm]
      · intro hb; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hc_le S m r))) hb
    rw [e1, mean_two S h κ J, ← hn, add_comm (6 : ℚ) κ, add_pow, mul_sum, sum_div]
    have sub : range (n - J + 1) ⊆ range (n + 1) := range_subset_range.mpr (by omega)
    rw [← sum_subset sub fun K _ hK' => ?_]
    · refine sum_congr rfl fun K _ => ?_
      unfold triM; push_cast; ring
    · have : (n - J).choose K = 0 := Nat.choose_eq_zero_of_lt (by rw [mem_range] at hK'; omega)
      unfold triM; rw [this]; simp
  have c := congrArg (fun p => Polynomial.coeff p K) key
  simp only [P, Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at c
  rw [sum_ite_eq, sum_ite_eq, if_pos (mem_range.mpr (by omega)), if_pos (mem_range.mpr (by omega))] at c
  exact c

/-- Mean over the hits at two leaves. -/
theorem mean_hc_two (S : Finset I) {l m : Leaf} (h : l ≠ m) (Q : ℕ → ℕ → ℚ) :
    umean (I → Leaf) (fun r => Q (hc S l r) (hc S m r)) = ∑ j ∈ range (S.card + 1), ∑ k ∈ range (S.card - j + 1), triM S.card j k * Q j k := by
  have e : ∀ r : I → Leaf, Q (hc S l r) (hc S m r) =
      ∑ j ∈ range (S.card + 1), ∑ k ∈ range (S.card - j + 1), (if hc S l r = j ∧ hc S m r = k then 1 else 0) * Q j k := fun r => by
    have h2 := hc_two S h r
    rw [sum_eq_single (hc S l r), sum_eq_single (hc S m r)]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hk; exact absurd (mem_range.mpr (by omega)) hk
    · intro j _ hj; exact sum_eq_zero fun k _ => by simp [hj.symm]
    · intro hj; exact absurd (mem_range.mpr (by omega)) hj
  rw [umean_congr e, umean_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [umean_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hj hk
  rw [umean_mul_right, mean_triM S h j (by omega)]

/-- Weight `v` per hit at `l` or `m`, weight `u` per other signature. -/
theorem mean_pow2 (S : Finset I) {l m : Leaf} (h : l ≠ m) (v u : ℚ) :
    umean (I → Leaf) (fun r => v ^ (hc S l r + hc S m r) * u ^ (S.card - hc S l r - hc S m r)) = ((6 * u + 2 * v) / 8) ^ S.card := by
  have e : ∀ r : I → Leaf, v ^ (hc S l r + hc S m r) * u ^ (S.card - hc S l r - hc S m r) = ∏ i ∈ S, if r i = l ∨ r i = m then v else u := fun r => by
    have c : (S.filter fun i => r i = l ∨ r i = m).card = hc S l r + hc S m r := by
      rw [filter_or, card_union_of_disjoint]
      · rfl
      · rw [disjoint_left]; intro i; simp only [mem_filter]; rintro ⟨_, h1⟩ ⟨_, h2⟩; exact h (h1.symm.trans h2)
    have c2 := card_filter_add_card_filter_not (s := S) (fun i => r i = l ∨ r i = m)
    rw [prod_ite, prod_const, prod_const, c]
    congr 2; omega
  rw [umean_congr e, mean_prod S fun _ a => if a = l ∨ a = m then v else u, prod_const]
  congr 1
  have c : ∀ l m : Leaf, l ≠ m → (univ.filter fun a => a = l ∨ a = m).card = 2 ∧ (univ.filter fun a => ¬ (a = l ∨ a = m)).card = 6 := by decide
  unfold umean
  rw [sum_ite, sum_const, sum_const, (c l m h).1, (c l m h).2]
  simp; ring

/-! ### Coverage of two targets with one owner -/
/-- Mean over the signature words. -/
noncomputable def pr2M (p : I → Owner) (t : Owner) (l m : Leaf) (r : I → Leaf) : ℚ := umean (I → Wd) fun v => frc p t l r v * frc p t m r v

theorem pr2M_nonneg (p : I → Owner) (t : Owner) (l m : Leaf) (r : I → Leaf) : 0 ≤ pr2M p t l m r :=
  umean_nonneg fun _ => mul_nonneg (frZ_nonneg _ _ _ _) (frZ_nonneg _ _ _ _)

theorem pr2M_eq (p : I → Owner) (t : Owner) (l m : Leaf) (r : I → Leaf) : pr2M p t l m r =
    umean (ownM p t → Wd) fun v => frZ (ownM p t) l (fun i => r i.val) v * frZ (ownM p t) m (fun i => r i.val) v := by
  unfold pr2M frc
  rw [← umean_restrict_finset (ownM p t) (A := Wd), ← umean_restrict_finset (clG p t) (A := Wd)]

theorem pr2M_dep (p : I → Owner) (t : Owner) (l m : Leaf) : Dep (clG p t) (pr2M p t l m) := fun r r' h => by
  have : (fun i : clG p t => r i.val) = fun i => r' i.val := funext fun i => h i.val i.2
  rw [pr2M_eq, pr2M_eq, this]

theorem pr2_K2 {q : ℕ} (hI : Fintype.card I = q) {K2 : ℕ → ℕ → ℕ → ℚ} (h2 : K2OKm q K2) (p : I → Owner) (t : Owner) (l : Leaf) {x : ℕ}
    (hx : x ≤ (clG p t).card) :
    umean (I → Leaf) (fun r => if hc (clG p t) l r = x then pr2M p t l l r else 0) ≤ K2 (sA p t) (sB p t) x := by
  have c : Fintype.card (clG p t) = (clG p t).card := Fintype.card_coe _
  have := h2 (clG p t) (ownM p t) l x (by rw [c, ← hI]; exact card_le_univ _) (by rw [c]; exact hx)
  rw [c, card_ownM] at this
  refine le_trans (le_of_eq ?_) this
  rw [← umean_restrict_finset (clG p t) (A := Leaf)]
  refine umean_congr fun r => ?_
  rw [pr2M_eq, card_in (clG p t) fun i => r i = l]
  change (if ((clG p t).filter fun i => r i = l).card = x then _ else _) = _
  split_ifs
  · rfl
  · rw [umean_const]

theorem pr2_TS {q : ℕ} (hI : Fintype.card I = q) {TS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hS : TSOK q TS) (p : I → Owner) (t : Owner) {l m : Leaf}
    (h : l ≠ m) {x z : ℕ} (hx : x + z ≤ (clG p t).card) :
    umean (I → Leaf) (fun r => if hc (clG p t) l r = x ∧ hc (clG p t) m r = z then pr2M p t l m r else 0) ≤
      TS (dvl l m) (sA p t) (sB p t) x z := by
  have c : Fintype.card (clG p t) = (clG p t).card := Fintype.card_coe _
  have := hS (clG p t) (ownM p t) l m x z h (by rw [c, ← hI]; exact card_le_univ _) (by rw [c]; exact hx)
  rw [c, card_ownM] at this
  refine le_trans (le_of_eq ?_) this
  rw [← umean_restrict_finset (clG p t) (A := Leaf)]
  refine umean_congr fun r => ?_
  rw [pr2M_eq, card_in (clG p t) fun i => r i = l, card_in (clG p t) fun i => r i = m]
  change (if ((clG p t).filter fun i => r i = l).card = x ∧ ((clG p t).filter fun i => r i = m).card = z then _ else _) = _
  split_ifs
  · rfl
  · rw [umean_const]

/-! ### Value after different leaves -/
theorem Fam.Ok.v0 {q : ℕ} {f : Fam} (ok : f.Ok q) : 0 ≤ f.v := by have := ok.be0; have := ok.e00; unfold Fam.v; positivity
theorem Fam.Ok.u0 {q : ℕ} {f : Fam} (ok : f.Ok q) : 0 ≤ f.u := by have := ok.e10; have := ok.e00; unfold Fam.u; positivity

theorem mrg_nonneg {q : ℕ} {K1 : ℕ → ℕ → ℕ → ℚ} (k0 : ∀ a b x, 0 ≤ K1 a b x) {f : Fam} (ok : f.Ok q) {a b a' b' : ℕ} (h : a + b + (a' + b') ≤ q) :
    0 ≤ mrg K1 f a b a' b' := sum_nonneg fun x hx => sum_nonneg fun y hy => by
  rw [mem_range] at hx hy
  have := ok.E0 x y (by omega)
  have := ok.e00
  have := k0 a b x
  have := k0 a' b' y
  positivity

theorem cMg_nonneg {q : ℕ} {K1 : ℕ → ℕ → ℕ → ℚ} (k0 : ∀ a b x, 0 ≤ K1 a b x) {f : Fam} (ok : f.Ok q) {x z H : ℕ} (h : x + z + H ≤ q) :
    0 ≤ cMg K1 f x z H := sum_nonneg fun j hj => sum_nonneg fun k hk => by
  rw [mem_range] at hj hk
  have := mrg_nonneg k0 ok (a := x) (b := j) (a' := z) (b' := k) (by omega)
  have := ok.u0
  positivity

theorem mD_nonneg {q : ℕ} {K1 : ℕ → ℕ → ℕ → ℚ} (k0 : ∀ a b x, 0 ≤ K1 a b x) {Ws : List Tab} {fs : List Fam} (hW : ∀ W ∈ Ws, YOk q W)
    (hf : ∀ f ∈ fs, f.Ok q) {s x z H O : ℕ} (hs : s + H + O ≤ q) (hx : x + z ≤ s) : 0 ≤ mD K1 Ws fs s x z H O := by
  refine add_nonneg (List.sum_nonneg ?_) (List.sum_nonneg ?_)
  · simp only [List.mem_map]; rintro _ ⟨W, hm, rfl⟩
    rw [barK_one, barK_one]
    exact mul_nonneg (mb_nonneg fun j hj k hk => (hW W hm).nn _ _ _ (by omega)) (mb_nonneg fun j hj k hk => (hW W hm).nn _ _ _ (by omega))
  · simp only [List.mem_map]; rintro _ ⟨f, hm, rfl⟩
    have ok := hf f hm
    have := ok.u0
    have := ok.v0
    have := cMg_nonneg k0 ok (x := x) (z := z) (H := H) (by omega)
    positivity

/-- The merge term of one family: exact mean. -/
theorem merge_mean (K1 : ℕ → ℕ → ℕ → ℚ) (f : Fam) {H O : Finset I} (d : Disjoint H O) {l m : Leaf} (h : l ≠ m) (x z n : ℕ) :
    umean (I → Leaf) (fun r => mrg K1 f x (hc H l r) z (hc H m r) * f.v ^ (hc O l r + hc O m r) *
      f.u ^ (n + (H.card - hc H l r - hc H m r) + (O.card - hc O l r - hc O m r))) =
      cMg K1 f x z H.card * f.u ^ n * ((6 * f.u + 2 * f.v) / 8) ^ O.card := by
  have e : ∀ r : I → Leaf, mrg K1 f x (hc H l r) z (hc H m r) * f.v ^ (hc O l r + hc O m r) *
      f.u ^ (n + (H.card - hc H l r - hc H m r) + (O.card - hc O l r - hc O m r)) =
      (mrg K1 f x (hc H l r) z (hc H m r) * f.u ^ (H.card - hc H l r - hc H m r) * f.u ^ n) *
        (f.v ^ (hc O l r + hc O m r) * f.u ^ (O.card - hc O l r - hc O m r)) := fun r => by rw [pow_add, pow_add]; ring
  rw [umean_congr e, indep (S := H) (T := O)
    (f := fun r => mrg K1 f x (hc H l r) z (hc H m r) * f.u ^ (H.card - hc H l r - hc H m r) * f.u ^ n)
    (g := fun r => f.v ^ (hc O l r + hc O m r) * f.u ^ (O.card - hc O l r - hc O m r))
    (fun r r' e => by simp only [hc_dep H l r r' e, hc_dep H m r r' e]) (fun r r' e => by simp only [hc_dep O l r r' e, hc_dep O m r r' e]) d,
    mean_pow2 O h, umean_mul_right, mean_hc_two H h fun j k => mrg K1 f x j z k * f.u ^ (H.card - j - k)]
  congr 2
  unfold cMg triM
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [mul_pow]; ring

/-- The whole value after different leaves, given the hits of the group. -/
theorem diff_mean {q : ℕ} (K1 : ℕ → ℕ → ℕ → ℚ) {Ws : List Tab} {fs : List Fam} (hW : ∀ W ∈ Ws, YOk q W)
    {H O : Finset I} (d : Disjoint H O) {l m : Leaf} (h : l ≠ m) {s x z : ℕ} (hs : s + H.card + O.card ≤ q) (hx : x + z ≤ s) :
    umean (I → Leaf) (fun r => d0B K1 Ws fs x (hc H l r) (hc O l r) z (hc H m r) (hc O m r)
      (s - x - z + (H.card - hc H l r - hc H m r) + (O.card - hc O l r - hc O m r))) ≤ mD K1 Ws fs s x z H.card O.card := by
  have ls : ∀ {α : Type} (L : List α) (g : α → (I → Leaf) → ℚ), umean (I → Leaf) (fun r => (L.map fun a => g a r).sum) = (L.map fun a => umean (I → Leaf) (g a)).sum :=
    fun L g => by
      induction L with
      | nil => simp [umean_const]
      | cons a L ih => simp only [List.map_cons, List.sum_cons]; rw [umean_add, ih]
  unfold d0B mD
  rw [umean_add, ls Ws fun W r => W x (hc H l r) (hc O l r) * W z (hc H m r) (hc O m r),
    ls fs fun f r => mrg K1 f x (hc H l r) z (hc H m r) * f.v ^ (hc O l r + hc O m r) *
      f.u ^ (s - x - z + (H.card - hc H l r - hc H m r) + (O.card - hc O l r - hc O m r))]
  refine add_le_add (List.sum_le_sum fun W hm => ?_) (List.sum_le_sum fun f _ => (merge_mean K1 f d h x z (s - x - z)).le)
  obtain ⟨_, x2, x3⟩ := ext2_mono (hW W hm) (x := x) (H := H.card) (O := O.card) (by omega)
  obtain ⟨_, y2, y3⟩ := ext2_mono (hW W hm) (x := z) (H := H.card) (O := O.card) (by omega)
  have := neg2 d h x2 x3 y2 y3
  rw [mb_ext2, mb_ext2] at this
  refine le_trans (le_of_eq (umean_congr fun r => ?_)) this
  simp only [ext2]
  rw [min_eq_left (hc_le H l r), min_eq_left (hc_le O l r), min_eq_left (hc_le H m r), min_eq_left (hc_le O m r)]

/-- **Step M.** Two targets with the same owner, one middle round; `V` bounds the value `Ψ` after the same next leaf. -/
theorem m_step {q : ℕ} (hI : Fintype.card I = q) {K2 : ℕ → ℕ → ℕ → ℚ} {TS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} {K1 : ℕ → ℕ → ℕ → ℚ} (h2 : K2OKm q K2)
    (hS : TSOK q TS) (k0 : ∀ a b x, 0 ≤ K1 a b x) {V : Tab} (v0 : ∀ a b h, a + b + h ≤ q → 0 ≤ V a b h) {Ws : List Tab} {fs : List Fam}
    (hW : ∀ W ∈ Ws, YOk q W) (hf : ∀ f ∈ fs, f.Ok q) {Φ : (I → Owner) → Owner → Owner → ℚ} {Ψ : (I → Owner) → Owner → ℚ}
    (d : D0OK q Φ (d0B K1 Ws fs)) (m : OwnOK Ψ V) : OwnOK (ownRound Φ Ψ) (mV K2 TS K1 Ws fs V q) := by
  intro p t
  set G := clG p t with hGd
  set H := clL p t \ clG p t with hHd
  set O := (clL p t)ᶜ with hOd
  have dGH : Disjoint G H := disjoint_sdiff
  have dHO : Disjoint H O := disjoint_of_subset_left sdiff_subset disjoint_compl_right
  have dGO : Disjoint G O := disjoint_of_subset_left (clG_sub p t) disjoint_compl_right
  have dG : Disjoint G (H ∪ O) := disjoint_union_right.mpr ⟨dGH, dGO⟩
  have cH : H.card = sH p t := card_H p t
  have cG : G.card = sA p t + sB p t := card_G p t
  have cL : (clL p t).card = G.card + H.card := by rw [cH, card_L, cG]
  have cO : O.card = q - sA p t - sB p t - sH p t := by rw [hOd, card_compl, hI, cL, cG, cH]; omega
  have lL : G.card + H.card + O.card = q := by have := card_le_univ (clL p t); rw [hI] at this; omega
  have hcL : ∀ (l : Leaf) (r : I → Leaf), hc univ l r = hc G l r + hc H l r + hc O l r := fun l r => by
    rw [← hc_L, ← hc_union disjoint_compl_right, union_compl]
  let N : (I → Leaf) → Leaf → Leaf → ℚ := fun r l m => if m = l then Ψ (fun i => shift (p i) (r i)) (shift t l) else
    Φ (fun i => shift (p i) (r i)) (shift t l) (shift t m)
  let U : Leaf → Leaf → ℚ := fun l m => umean (I → Leaf) fun r => pr2M p t l m r * N r l m
  have e : ownRound Φ Ψ p t = umean Leaf fun l => ∑ m, U l m := by
    unfold ownRound
    calc _ = umean (I → Leaf) fun r => umean Leaf fun l => ∑ m : Leaf, pr2M p t l m r * N r l m := umean_congr fun r => by
          rw [umean_comm]
          refine umean_congr fun l => ?_
          rw [umean_sum]
          exact sum_congr rfl fun m _ => by rw [umean_mul_right]; rfl
      _ = _ := by
          rw [umean_comm]; exact umean_congr fun l => umean_sum _ _
  rw [e]
  refine (umean_mono fun l => ?_).trans_eq (umean_const Leaf _)
  unfold mV
  rw [← cG, ← cO, ← cH, ← add_sum_erase _ _ (mem_univ l)]
  refine add_le_add ?_ ?_
  · -- same leaf
    let g : ℕ → (I → Leaf) → ℚ := fun x r => if hc G l r = x then pr2M p t l l r else 0
    have gD : ∀ x, Dep G (g x) := fun x r r' h => by simp only [g]; rw [hc_dep G l r r' h, pr2M_dep p t l l r r' h]
    calc U l l ≤ umean (I → Leaf) fun r => ∑ x ∈ range (G.card + 1), g x r * V x (hc H l r) (hc O l r) := by
          refine umean_mono fun r => ?_
          have := m (fun i => shift (p i) (r i)) (shift t l)
          obtain ⟨a1, a2, a3, _⟩ := state p t l r
          rw [a1, a2, a3] at this
          rw [sum_eq_single (hc G l r)]
          · simp only [g, N, if_true]; exact mul_le_mul_of_nonneg_left this (pr2M_nonneg _ _ _ _ _)
          · intro x _ h; simp [g, h.symm]
          · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hc_le G l r))) h
      _ = ∑ x ∈ range (G.card + 1), umean (I → Leaf) (g x) * barK 1 V x H.card O.card := by
          rw [umean_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [barK_one, ← mean_hc2 dHO l]
          exact indep (gD x) (fun r r' h => by
            show V x _ _ = V x _ _
            rw [hc_dep H l r r' fun i hi => h i (mem_union_left _ hi), hc_dep O l r r' fun i hi => h i (mem_union_right _ hi)]) dG
      _ ≤ _ := by
          refine sum_le_sum fun x hx => ?_
          have hx' := mem_range.mp hx
          refine mul_le_mul_of_nonneg_right (pr2_K2 hI h2 p t l (x := x) (by rw [← hGd]; omega)) ?_
          rw [barK_one]
          exact mb_nonneg fun j hj k hk => v0 _ _ _ (by omega)
  · -- different leaves
    let g : Leaf → ℕ → ℕ → (I → Leaf) → ℚ := fun m x z r => if hc G l r = x ∧ hc G m r = z then pr2M p t l m r else 0
    have gD : ∀ m x z, Dep G (g m x z) := fun m x z r r' h => by
      simp only [g]; rw [hc_dep G l r r' h, hc_dep G m r r' h, pr2M_dep p t l m r r' h]
    have g0 : ∀ m x z r, 0 ≤ g m x z r := fun m x z r => by simp only [g]; have := pr2M_nonneg p t l m r; split_ifs <;> simp [this]
    let B : ℕ → ℕ → Leaf → (I → Leaf) → ℚ := fun x z m r => d0B K1 Ws fs x (hc H l r) (hc O l r) z (hc H m r) (hc O m r)
      (G.card - x - z + (H.card - hc H l r - hc H m r) + (O.card - hc O l r - hc O m r))
    have one : ∀ m ∈ univ.erase l, U l m ≤ ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G.card - x + 1),
        TS (dvl l m) (sA p t) (sB p t) x z * mD K1 Ws fs G.card x z H.card O.card := fun m hm => by
      have hlm : l ≠ m := (ne_of_mem_erase hm).symm
      calc U l m ≤ umean (I → Leaf) fun r => ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G.card - x + 1), g m x z r * B x z m r := by
            refine umean_mono fun r => ?_
            have := d (fun i => shift (p i) (r i)) (shift t l) (shift t m) hlm
            obtain ⟨a1, a2, a3, a4⟩ := state p t l r
            obtain ⟨b1, b2, b3, b4⟩ := state p t m r
            have h2 := hc_two G hlm r
            have h3 := hc_two H hlm r
            have h4 := hc_two O hlm r
            have eC : q - hc univ l r - hc univ m r = G.card - hc G l r - hc G m r + (H.card - hc H l r - hc H m r) +
                (O.card - hc O l r - hc O m r) := by rw [hcL, hcL]; omega
            rw [a1, a2, a3, a4, b1, b2, b3, b4, eC] at this
            rw [sum_eq_single (hc G l r), sum_eq_single (hc G m r)]
            · simp only [g, N, and_self, if_true, if_neg hlm.symm]
              exact mul_le_mul_of_nonneg_left this (pr2M_nonneg _ _ _ _ _)
            · intro u _ h; simp [g, h.symm]
            · intro h; exact absurd (mem_range.mpr (by omega)) h
            · intro x _ h; exact sum_eq_zero fun u _ => by simp [g, h.symm]
            · intro h; exact absurd (mem_range.mpr (by omega)) h
        _ ≤ _ := by
            rw [umean_sum]
            refine sum_le_sum fun x hx => ?_
            rw [umean_sum]
            refine sum_le_sum fun z hz => ?_
            rw [mem_range] at hx hz
            rw [indep (gD m x z) (T := H ∪ O) (g := B x z m)
              (fun r r' h => by
                have h1 : ∀ i ∈ H, r i = r' i := fun i hi => h i (mem_union_left _ hi)
                have h2 : ∀ i ∈ O, r i = r' i := fun i hi => h i (mem_union_right _ hi)
                simp only [B, hc_dep H l r r' h1, hc_dep O l r r' h2, hc_dep H m r r' h1, hc_dep O m r r' h2]) dG]
            exact (mul_le_mul_of_nonneg_left (diff_mean K1 hW dHO hlm (by omega) (by omega)) (umean_nonneg (g0 m x z))).trans
              (mul_le_mul_of_nonneg_right (pr2_TS hI hS p t hlm (by rw [← hGd]; omega)) (mD_nonneg k0 hW hf (by omega) (by omega)))
    refine (sum_le_sum one).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_mul, leaves l fun d => TS d (sA p t) (sB p t) x z]
    rfl

theorem ownRound_self (Φ : (I → Owner) → Owner → Owner → ℚ) (p : I → Owner) (t : Owner) :
    ownRound Φ (fun p t => Φ p t t) p t = pairRound Φ p t t := by
  unfold ownRound pairRound
  refine umean_congr fun r => umean_congr fun v => umean_congr fun l => sum_congr rfl fun m _ => ?_
  by_cases h : m = l
  · subst h; rw [if_pos rfl]
  · rw [if_neg h]

/-- **Step M, whole value `VX`**, in the form that step M2 uses. -/
theorem m_step_whole {q : ℕ} (hI : Fintype.card I = q) {K2 : ℕ → ℕ → ℕ → ℚ} {TS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} {K1 : ℕ → ℕ → ℕ → ℚ} (h2 : K2OKm q K2)
    (hS : TSOK q TS) (k0 : ∀ a b x, 0 ≤ K1 a b x) {VX : Tab} (v0 : ∀ a b h, a + b + h ≤ q → 0 ≤ VX a b h) {Ws : List Tab} {fs : List Fam}
    (hW : ∀ W ∈ Ws, YOk q W) (hf : ∀ f ∈ fs, f.Ok q) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ (d0B K1 Ws fs)) (m : MOK Φ VX) : MOK (pairRound Φ) (mV K2 TS K1 Ws fs VX q) := fun p t => by
  rw [← ownRound_self]
  exact m_step hI h2 hS k0 v0 hW hf d (Ψ := fun p t => Φ p t t) m p t
end P512S
