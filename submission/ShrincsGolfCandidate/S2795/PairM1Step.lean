import ShrincsGolfCandidate.S2795.PairM2Step

/-!
# Step M1: two targets with the same last leaf and different groups, one middle round (definitions)

State: `a`, `b` for `t` and `a'`, `b'` for `t'` (owner, rest of the group); `H` signatures with the same last leaf in neither group; `C` others.
-/
namespace P512S
open Finset

/-- A one-target table for step M1: increasing in the last two coordinates, at most a factor `κ` per step in the middle one. -/
structure YClo (q : ℕ) (κ : ℚ) (Y : Tab) : Prop extends YOk q Y where
  k1 : 1 ≤ κ
  clo : ∀ a b h, a + b + h + 1 ≤ q → Y a (b + 1) h ≤ κ * Y a b h

/-- One target, different next leaves that part at level `d`: weight `κ` for each hit of its group at the other leaf. -/
def alM (KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (κ : ℚ) (Y : Tab) (q d a b h : ℕ) : ℚ :=
  ∑ x ∈ range (a + b + 1), mK KD κ d a b x * barK 1 Y x h (q - a - b - h)

/-- `N` absorbs the seven other leaves (Cauchy-Schwarz over the levels 0, 1, 2). -/
def NextM (KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (q : ℕ) (κ : ℚ) (Y N : Tab) : Prop := ∀ a b h, a + b + h ≤ q → 0 ≤ N a b h ∧
  4 * alM KD κ Y q 0 a b h ^ 2 + 2 * alM KD κ Y q 1 a b h ^ 2 + alM KD κ Y q 2 a b h ^ 2 ≤ N a b h ^ 2

/-- Same next leaf: hits of the two groups. -/
def mgM (K1 : ℕ → ℕ → ℕ → ℚ) (E0 : ℕ → ℕ → ℚ) (a b a' b' : ℕ) : ℚ :=
  ∑ x ∈ range (a + b + 1), ∑ y ∈ range (a' + b' + 1), K1 a b x * K1 a' b' y * E0 x y

/-- Value of step M1 before the fit. -/
def m1V (K1 : ℕ → ℕ → ℕ → ℚ) (E0 : ℕ → ℕ → ℚ) (e2 e1 : ℚ) (N : Tab) (a b a' b' H C : ℕ) : ℚ :=
  mgM K1 E0 a b a' b' * ((7 + e2) / 8) ^ H * ((7 + e1) / 8) ^ C + N a b H * N a' b' H

/-- The family `f` covers the same next leaf. -/
structure FitS (q : ℕ) (K1 : ℕ → ℕ → ℕ → ℚ) (E0 : ℕ → ℕ → ℚ) (e2 e1 : ℚ) (f : Fam) : Prop where
  fit : ∀ a b a' b', a + b + (a' + b') ≤ q → mgM K1 E0 a b a' b' ≤ f.E a a' * f.be ^ (b + b')
  h1 : (7 + e2) / 8 ≤ f.e1
  h0 : (7 + e1) / 8 ≤ f.e0

/-- The family `f` covers the different next leaves, through `N a b h ≤ g a * β ^ b * γ ^ h`. -/
structure FitD (q : ℕ) (N : Tab) (g : ℕ → ℚ) (γ : ℚ) (f : Fam) : Prop where
  fit : ∀ a b h, a + b + h ≤ q → N a b h ≤ g a * f.be ^ b * γ ^ h
  E : ∀ a a', a + a' ≤ q → g a * g a' ≤ f.E a a'
  g0 : ∀ a, 0 ≤ g a
  be0 : 0 ≤ f.be
  y0 : 0 ≤ γ
  h1 : γ ^ 2 ≤ f.e1
  h0 : 1 ≤ f.e0
end P512S

/-! Step M1: proof. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm)
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

/-- More signatures outside, larger mean. -/
theorem mb_mono {O O' : Finset I} (h : O ⊆ O') {F : ℕ → ℕ → ℚ} (Fk : ∀ j, Monotone (F j)) (n : ℕ) : mb F n O.card ≤ mb F n O'.card := by
  unfold mb
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (bw_nn _ _)
  rw [← mean_hc O 0 (F j), ← mean_hc O' 0 (F j)]
  exact umean_mono fun r => Fk j (hc_mono h 0 r)

/-- `i` more hits in the middle coordinate cost at most `κ ^ i`. -/
theorem clo_add {q : ℕ} {κ : ℚ} {Y : Tab} (T : YClo q κ Y) {a b h : ℕ} : ∀ i, a + b + h + i ≤ q → Y a (b + i) h ≤ κ ^ i * Y a b h
  | 0, _ => by simp
  | i + 1, hq => calc _ ≤ κ * Y a (b + i) h := T.clo a (b + i) h (by omega)
      _ ≤ κ * (κ ^ i * Y a b h) := mul_le_mul_of_nonneg_left (clo_add T i (by omega)) (zero_le_one.trans T.k1)
      _ = _ := by ring

/-- Last-leaf class outside both groups. -/
noncomputable def clH (p : I → Owner) (t t' : Owner) : Finset I := clL p t \ (clG p t ∪ clG p t')

theorem clL_eq (p : I → Owner) {t t' : Owner} (h : t.2.2 = t'.2.2) : clL p t' = clL p t := by unfold clL; rw [h]
theorem dG1 (p : I → Owner) {t t' : Owner} (h : t.2 ≠ t'.2) : Disjoint (clG p t) (clG p t') := by
  rw [disjoint_left]; intro i; simp only [clG, mem_filter, mem_univ, true_and]; intro h1 h2; exact h (h1.symm.trans h2)
theorem clH_comm (p : I → Owner) {t t' : Owner} (h : t.2.2 = t'.2.2) : clH p t' t = clH p t t' := by
  unfold clH; rw [clL_eq p h, union_comm]
/-- The last-leaf class of `t` outside its group: the other group and `clH`. -/
theorem rest_eq (p : I → Owner) {t t' : Owner} (h : t.2.2 = t'.2.2) (hg : t.2 ≠ t'.2) : clL p t \ clG p t = clG p t' ∪ clH p t t' := by
  have a1 := disjoint_left.mp (dG1 p hg)
  ext i
  have a1 := @a1 i
  have a2 : i ∈ clG p t' → i ∈ clL p t := fun hi => clL_eq p h ▸ clG_sub p t' hi
  simp only [clH, mem_union, mem_sdiff]; tauto
theorem dGH1 (p : I → Owner) (t t' : Owner) : Disjoint (clG p t') (clH p t t') := by
  rw [disjoint_left]; intro i; simp only [clH, mem_union, mem_sdiff]; tauto
theorem dHO1 (p : I → Owner) (t t' : Owner) : Disjoint (clH p t t') (clL p t)ᶜ :=
  disjoint_of_subset_left sdiff_subset disjoint_compl_right
theorem card4 (p : I → Owner) {t t' : Owner} (h : t.2.2 = t'.2.2) (hg : t.2 ≠ t'.2) :
    (clL p t).card = (clG p t).card + (clG p t').card + (clH p t t').card := by
  have := card_sdiff_of_subset (clG_sub p t)
  have l := card_le_card (clG_sub p t)
  rw [rest_eq p h hg, card_union_of_disjoint (dGH1 p t t')] at this
  omega
theorem dGO (p : I → Owner) {t t' : Owner} (h : t.2.2 = t'.2.2) : Disjoint (clG p t ∪ clG p t') (clH p t t' ∪ (clL p t)ᶜ) := by
  rw [disjoint_left]; intro i
  have a2 : i ∈ clG p t' → i ∈ clL p t := fun hi => clL_eq p h ▸ clG_sub p t' hi
  have a3 := @clG_sub _ _ _ p t i
  simp only [clH, mem_union, mem_sdiff, mem_compl]; tauto

theorem gU_sum (p : I → Owner) (t : Owner) (l m : Leaf) (κ : ℚ) (F : ℕ → ℚ) (r : I → Leaf) :
    pr p t l r * κ ^ hc (clG p t) m r * F (hc (clG p t) l r) = ∑ x ∈ range ((clG p t).card + 1), gU p t l m κ x r * F x := by
  rw [sum_eq_single (hc (clG p t) l r)]
  · simp [gU]
  · intro x _ h; simp [gU, h.symm]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hc_le _ l r))) h

/-- **Different next leaves**, one pair. -/
theorem cross1 {q : ℕ} (hI : Fintype.card I = q) {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hD : KDOK q KD) (p : I → Owner) {t t' : Owner}
    (ht : t.2.2 = t'.2.2) (hg : t.2 ≠ t'.2) {l m : Leaf} (h : l ≠ m) {κ : ℚ} {Y : Tab} (T : YClo q κ Y) :
    umean (I → Leaf) (fun r => pr p t l r * pr p t' m r *
      (Y (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) (hc (clL p t)ᶜ l r) *
        Y (hc (clG p t') m r) (hc (clL p t' \ clG p t') m r) (hc (clL p t')ᶜ m r))) ≤
      alM KD κ Y q (dvl l m) (sA p t) (sB p t) (clH p t t').card * alM KD κ Y q (dvl l m) (sA p t') (sB p t') (clH p t t').card := by
  have k0 : 0 ≤ κ := zero_le_one.trans T.k1
  -- one side
  let Z : Owner → Owner → ℕ → Leaf → (I → Leaf) → ℚ := fun t t' x l r =>
    ext2 Y x (clH p t t').card ((clL p t)ᶜ ∪ clG p t').card (hc (clH p t t') l r) (hc (clL p t)ᶜ l r)
  have dOG : ∀ t t' : Owner, t.2.2 = t'.2.2 → Disjoint (clL p t)ᶜ (clG p t') := fun t t' ht => by
    rw [disjoint_left]; intro i hi h2; exact (mem_compl.mp hi) (clL_eq p ht ▸ clG_sub p t' h2)
  have sz : ∀ t t' : Owner, t.2.2 = t'.2.2 → t.2 ≠ t'.2 → ((clL p t)ᶜ ∪ clG p t').card = q - sA p t - sB p t - (clH p t t').card ∧
      (clG p t).card + (clH p t t').card + ((clL p t)ᶜ ∪ clG p t').card ≤ q := fun t t' ht hg => by
    have a1 := card4 p ht hg
    have a2 := card_G p t
    have a3 : (clL p t).card ≤ q := hI ▸ card_le_univ _
    rw [card_union_of_disjoint (dOG t t' ht), card_compl, hI]
    omega
  have side : ∀ t t' : Owner, t.2.2 = t'.2.2 → t.2 ≠ t'.2 → ∀ (l : Leaf) (r : I → Leaf),
      0 ≤ Y (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) (hc (clL p t)ᶜ l r) ∧
      Y (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) (hc (clL p t)ᶜ l r) ≤ κ ^ hc (clG p t') l r * Z t t' (hc (clG p t) l r) l r := fun t t' ht hg l r => by
    have b1 := hc_le (clG p t) l r
    have b2 := hc_le (clG p t') l r
    have b3 := hc_le (clH p t t') l r
    have b4 := hc_le (clL p t)ᶜ l r
    have b5 : (clL p t)ᶜ.card = q - (clL p t).card := by rw [card_compl, hI]
    have b6 := card4 p ht hg
    have b7 : (clL p t).card ≤ q := hI ▸ card_le_univ _
    have b8 : (clL p t)ᶜ.card ≤ ((clL p t)ᶜ ∪ clG p t').card := card_le_card subset_union_left
    rw [rest_eq p ht hg, hc_union (dGH1 p t t'), add_comm (hc (clG p t') l r)]
    refine ⟨T.nn _ _ _ (by omega), ?_⟩
    simp only [Z, ext2]
    rw [min_eq_left b3, min_eq_left (b4.trans b8)]
    exact clo_add T _ (by omega)
  have Zm : ∀ t t' : Owner, t.2.2 = t'.2.2 → t.2 ≠ t'.2 → ∀ x ≤ (clG p t).card,
      (∀ k, Monotone fun j => ext2 Y x (clH p t t').card ((clL p t)ᶜ ∪ clG p t').card j k) ∧
      (∀ j, Monotone (ext2 Y x (clH p t t').card ((clL p t)ᶜ ∪ clG p t').card j)) ∧
      (∀ j k, 0 ≤ ext2 Y x (clH p t t').card ((clL p t)ᶜ ∪ clG p t').card j k) := fun t t' ht hg x hx => by
    obtain ⟨z0, z1, z2⟩ := ext2_mono T.toYOk (x := x) (H := (clH p t t').card) (O := ((clL p t)ᶜ ∪ clG p t').card) (by have := (sz t t' ht hg).2; omega)
    exact ⟨z1, z2, z0⟩
  let M : Owner → Owner → ℕ → ℚ := fun t t' x =>
    mb (ext2 Y x (clH p t t').card ((clL p t)ᶜ ∪ clG p t').card) (clH p t t').card (clL p t)ᶜ.card
  have M0 : ∀ t t' : Owner, t.2.2 = t'.2.2 → t.2 ≠ t'.2 → ∀ x ≤ (clG p t).card, 0 ≤ M t t' x := fun t t' ht hg x hx =>
    mb_nonneg fun j _ k _ => (Zm t t' ht hg x hx).2.2 j k
  have fin : ∀ t t' : Owner, t.2.2 = t'.2.2 → t.2 ≠ t'.2 → ∀ {l m : Leaf}, l ≠ m →
      ∑ x ∈ range ((clG p t).card + 1), umean (I → Leaf) (gU p t l m κ x) * M t t' x ≤
        alM KD κ Y q (dvl l m) (sA p t) (sB p t) (clH p t t').card := fun t t' ht hg l m h => by
    unfold alM
    rw [card_G]
    refine sum_le_sum fun x hx => ?_
    have hx' := mem_range.mp hx
    have hx2 : x ≤ (clG p t).card := by rw [card_G]; omega
    have u := gU_le hI hD p t h k0 hx2
    refine mul_le_mul u ?_ (M0 t t' ht hg x hx2) ((umean_nonneg fun r => gU_nonneg p t l m k0 x r).trans u)
    refine (mb_mono (subset_union_left (s₂ := clG p t')) (Zm t t' ht hg x hx2).2.1 _).trans_eq ?_
    rw [mb_ext2, (sz t t' ht hg).1]
  have f1 := fin t t' ht hg h
  have f2 := fin t' t ht.symm hg.symm h.symm
  rw [dvl_comm m l, clH_comm p ht] at f2
  have n2 : 0 ≤ ∑ x ∈ range ((clG p t').card + 1), umean (I → Leaf) (gU p t' m l κ x) * M t' t x := sum_nonneg fun x hx =>
    mul_nonneg (umean_nonneg fun r => gU_nonneg p t' m l k0 x r) (M0 t' t ht.symm hg.symm x (Nat.lt_succ_iff.mp (mem_range.mp hx)))
  have n1 : 0 ≤ ∑ x ∈ range ((clG p t).card + 1), umean (I → Leaf) (gU p t l m κ x) * M t t' x := sum_nonneg fun x hx =>
    mul_nonneg (umean_nonneg fun r => gU_nonneg p t l m k0 x r) (M0 t t' ht hg x (Nat.lt_succ_iff.mp (mem_range.mp hx)))
  refine le_trans ?_ (mul_le_mul f1 f2 n2 (n1.trans f1))
  calc _ ≤ umean (I → Leaf) (fun r => ∑ x ∈ range ((clG p t).card + 1), ∑ y ∈ range ((clG p t').card + 1),
          gU p t l m κ x r * gU p t' m l κ y r * (Z t t' x l r * Z t' t y m r)) := umean_mono fun r => by
        obtain ⟨p1, u1⟩ := side t t' ht hg l r
        obtain ⟨p2, u2⟩ := side t' t ht.symm hg.symm m r
        have := mul_le_mul_of_nonneg_left (mul_le_mul u1 u2 p2 (p1.trans u1)) (mul_nonneg (pr_nonneg p t l r) (pr_nonneg p t' m r))
        refine this.trans (le_of_eq ?_)
        have s1 := gU_sum p t l m κ (fun x => Z t t' x l r) r
        have s2 := gU_sum p t' m l κ (fun x => Z t' t x m r) r
        calc _ = (pr p t l r * κ ^ hc (clG p t) m r * Z t t' (hc (clG p t) l r) l r) *
              (pr p t' m r * κ ^ hc (clG p t') l r * Z t' t (hc (clG p t') m r) m r) := by ring
          _ = _ := by
              rw [s1, s2, sum_mul_sum]
              exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = ∑ x ∈ range ((clG p t).card + 1), ∑ y ∈ range ((clG p t').card + 1), umean (I → Leaf) (fun r =>
          gU p t l m κ x r * gU p t' m l κ y r * (Z t t' x l r * Z t' t y m r)) := by
        rw [umean_sum]; exact sum_congr rfl fun x _ => umean_sum _ _
    _ ≤ _ := by
        rw [sum_mul_sum]
        refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
        have hx' := Nat.lt_succ_iff.mp (mem_range.mp hx)
        have hy' := Nat.lt_succ_iff.mp (mem_range.mp hy)
        have eO : (clL p t')ᶜ = (clL p t)ᶜ := by rw [clL_eq p ht]
        have D3 : Dep (clH p t t' ∪ (clL p t)ᶜ) fun r => Z t t' x l r * Z t' t y m r := fun r r' e => by
          have h1 : ∀ i ∈ clH p t t', r i = r' i := fun i hi => e i (mem_union_left _ hi)
          have h2 : ∀ i ∈ (clL p t)ᶜ, r i = r' i := fun i hi => e i (mem_union_right _ hi)
          simp only [Z, clH_comm p ht, eO]
          rw [hc_dep _ l r r' h1, hc_dep _ l r r' h2, hc_dep _ m r r' h1, hc_dep _ m r r' h2]
        rw [indep ((gU_dep p t l m κ x).mul (gU_dep p t' m l κ y)) D3 (dGO p ht), indep (gU_dep _ _ _ _ _ _) (gU_dep _ _ _ _ _ _) (dG1 p hg)]
        have g0 := mul_nonneg (umean_nonneg fun r => gU_nonneg p t l m k0 x r) (umean_nonneg fun r => gU_nonneg p t' m l k0 y r)
        obtain ⟨x1, x2, _⟩ := Zm t t' ht hg x hx'
        obtain ⟨y1, y2, _⟩ := Zm t' t ht.symm hg.symm y hy'
        have N := neg2 (dHO1 p t t') h x1 x2 y1 y2
        have N' : umean (I → Leaf) (fun r => Z t t' x l r * Z t' t y m r) ≤ M t t' x * M t' t y := by
          simp only [Z, M, clH_comm p ht, eO] at N ⊢; exact N
        refine (mul_le_mul_of_nonneg_left N' g0).trans_eq (by ring)

/-- **Same next leaf.** -/
theorem same1 {q : ℕ} (hI : Fintype.card I = q) {K1 : ℕ → ℕ → ℕ → ℚ} (h1 : K1OK q K1) (p : I → Owner) {t t' : Owner}
    (ht : t.2.2 = t'.2.2) (hg : t.2 ≠ t'.2) (l : Leaf) {E0 : ℕ → ℕ → ℚ} {e2 e1 : ℚ} (E00 : ∀ x y, x + y ≤ q → 0 ≤ E0 x y) (e20 : 0 ≤ e2) (e10 : 0 ≤ e1) :
    umean (I → Leaf) (fun r => pr p t l r * pr p t' l r * (E0 (hc (clG p t) l r) (hc (clG p t') l r) *
      e2 ^ hc (clH p t t') l r * e1 ^ hc (clL p t)ᶜ l r)) ≤
      mgM K1 E0 (sA p t) (sB p t) (sA p t') (sB p t') * ((7 + e2) / 8) ^ (clH p t t').card * ((7 + e1) / 8) ^ (clL p t)ᶜ.card := by
  set H := clH p t t'
  set O := (clL p t)ᶜ
  let g : Owner → ℕ → (I → Leaf) → ℚ := fun t X r => if hc (clG p t) l r = X then pr p t l r else 0
  have gD : ∀ t X, Dep (clG p t) (g t X) := fun t X r r' h => by simp only [g]; rw [hc_dep _ l r r' h, pr_dep p t l r r' h]
  have g0 : ∀ t X r, 0 ≤ g t X r := fun t X r => by simp only [g]; have := pr_nonneg p t l r; split_ifs <;> simp [this]
  let w : ℚ → Finset I → (I → Leaf) → ℚ := fun e S r => e ^ hc S l r
  have wD : ∀ e S, Dep S (w e S) := fun e S r r' h => by simp only [w]; rw [hc_dep _ l r r' h]
  have wM : ∀ e S, umean (I → Leaf) (w e S) = ((7 + e) / 8) ^ S.card := fun e S => by
    have := mean_pow S l e 1
    simpa [w] using this
  have key : ∀ r, pr p t l r * pr p t' l r * (E0 (hc (clG p t) l r) (hc (clG p t') l r) * e2 ^ hc H l r * e1 ^ hc O l r) =
      ∑ X ∈ range ((clG p t).card + 1), ∑ Y ∈ range ((clG p t').card + 1), E0 X Y * (g t X r * g t' Y r * (w e2 H r * w e1 O r)) := fun r => by
    rw [sum_eq_single (hc (clG p t) l r), sum_eq_single (hc (clG p t') l r)]
    · simp only [g, w, if_true]; ring
    · intro Y _ hY; simp [g, hY.symm]
    · intro hn; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hc_le _ l r))) hn
    · intro X _ hX; simp [g, hX.symm]
    · intro hn; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hc_le _ l r))) hn
  have c4 := card4 p ht hg
  have cq : (clL p t).card ≤ q := hI ▸ card_le_univ _
  rw [umean_congr key, umean_sum]
  unfold mgM
  rw [← card_G, ← card_G, sum_mul, sum_mul]
  refine sum_le_sum fun X hX => ?_
  rw [umean_sum, sum_mul, sum_mul]
  refine sum_le_sum fun Y hY => ?_
  have hX' := mem_range.mp hX
  have hY' := mem_range.mp hY
  rw [umean_mul_left, indep ((gD t X).mul (gD t' Y)) ((wD e2 H).mul (wD e1 O)) (dGO p ht), indep (gD t X) (gD t' Y) (dG1 p hg),
    indep (wD e2 H) (wD e1 O) (dHO1 p t t'), wM, wM]
  have k1 := pr_K1 hI h1 p t l (x := X) (by omega)
  have k2 := pr_K1 hI h1 p t' l (x := Y) (by omega)
  have kk := mul_le_mul k1 k2 (umean_nonneg (g0 t' Y)) ((umean_nonneg (g0 t X)).trans k1)
  have e := E00 X Y (by omega)
  calc _ = umean (I → Leaf) (g t X) * umean (I → Leaf) (g t' Y) * (E0 X Y * ((7 + e2) / 8) ^ H.card * ((7 + e1) / 8) ^ O.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right kk (by positivity)
    _ = _ := by ring

/-- **Step M1 before the fit.** Two targets with the same last leaf and different groups, one middle round. -/
theorem m1_val {q : ℕ} (hI : Fintype.card I = q) {K1 : ℕ → ℕ → ℕ → ℚ} {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (h1 : K1OK q K1) (hD : KDOK q KD)
    {κ : ℚ} {Y N : Tab} (hY : YClo q κ Y) (hN : NextM KD q κ Y N)
    {E0 : ℕ → ℕ → ℚ} {e2 e1 : ℚ} (E00 : ∀ x y, x + y ≤ q → 0 ≤ E0 x y) (e20 : 0 ≤ e2) (e10 : 0 ≤ e1) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ fun a b h a' b' h' _ => Y a b h * Y a' b' h') (m : M2OK Φ fun a a' c H => E0 a a' * e2 ^ c * e1 ^ H) :
    M1OK q (pairRound Φ) (m1V K1 E0 e2 e1 N) := by
  intro p t t' ht hg
  have hne : t ≠ t' := fun h => hg (by rw [h])
  have c4 := card4 p ht hg
  have cq : (clL p t).card ≤ q := hI ▸ card_le_univ _
  have cH : (clL p t).card - (clG p t).card - (clG p t').card = (clH p t t').card := by omega
  have cO : q - (clL p t).card = (clL p t)ᶜ.card := by rw [card_compl, hI]
  rw [cH, cO]
  let V : Leaf → Leaf → ℚ := fun l m => umean (I → Leaf) fun r =>
    pr p t l r * pr p t' m r * Φ (fun i => shift (p i) (r i)) (shift t l) (shift t' m)
  have e : pairRound Φ p t t' = umean Leaf fun l => ∑ m, V l m := by
    unfold pairRound
    calc _ = umean (I → Leaf) fun r => umean Leaf fun l => ∑ m : Leaf,
          pr p t l r * pr p t' m r * Φ (fun i => shift (p i) (r i)) (shift t l) (shift t' m) := umean_congr fun r => by
          rw [umean_comm]
          refine umean_congr fun l => ?_
          rw [umean_sum]
          exact sum_congr rfl fun m _ => by rw [umean_mul_right, pr_pair p hne]
      _ = _ := by
          rw [umean_comm]; exact umean_congr fun l => umean_sum _ _
  rw [e]
  refine (umean_mono fun l => ?_).trans_eq (umean_const Leaf _)
  have pp : ∀ l m r, 0 ≤ pr p t l r * pr p t' m r := fun l m r => mul_nonneg (pr_nonneg _ _ _ _) (pr_nonneg _ _ _ _)
  rw [← add_sum_erase _ _ (mem_univ l)]
  unfold m1V
  refine add_le_add ?_ ?_
  · refine le_trans (umean_mono fun r => ?_) (same1 hI h1 p ht hg l E00 e20 e10)
    have s1 : (shift t l).2 = (shift t' l).2 := by unfold shift; rw [ht]
    have s2 : shift t l ≠ shift t' l := fun h => by
      have h1 : (shift t l).1 = (shift t' l).1 := by rw [h]
      exact hg (Prod.ext h1 ht)
    have := m (fun i => shift (p i) (r i)) (shift t l) (shift t' l) s1 s2
    obtain ⟨a1, a2, a3, _⟩ := state p t l r
    obtain ⟨b1, _, _, _⟩ := state p t' l r
    have hG := card_G (fun i => shift (p i) (r i)) (shift t l)
    rw [a1, a2, rest_eq p ht hg, hc_union (dGH1 p t t')] at hG
    rw [hG, a1, b1, a3, show hc (clG p t) l r + (hc (clG p t') l r + hc (clH p t t') l r) - hc (clG p t) l r - hc (clG p t') l r = hc (clH p t t') l r by omega] at this
    exact mul_le_mul_of_nonneg_left this (pp l l r)
  · have Dm : ∀ m ∈ univ.erase l, V l m ≤ alM KD κ Y q (dvl l m) (sA p t) (sB p t) (clH p t t').card *
        alM KD κ Y q (dvl l m) (sA p t') (sB p t') (clH p t t').card := fun m hm => by
      have hlm : l ≠ m := (ne_of_mem_erase hm).symm
      refine le_trans (umean_mono fun r => ?_) (cross1 hI hD p ht hg hlm hY)
      have := d (fun i => shift (p i) (r i)) (shift t l) (shift t' m) hlm
      obtain ⟨a1, a2, a3, _⟩ := state p t l r
      obtain ⟨b1, b2, b3, _⟩ := state p t' m r
      simp only [a1, a2, a3, b1, b2, b3] at this
      exact mul_le_mul_of_nonneg_left this (pp l m r)
    refine (sum_le_sum Dm).trans ?_
    rw [leaves l fun d => alM KD κ Y q d (sA p t) (sB p t) (clH p t t').card * alM KD κ Y q d (sA p t') (sB p t') (clH p t t').card]
    have g1 := card_G p t
    have g2 := card_G p t'
    obtain ⟨w0, w⟩ := hN (sA p t) (sB p t) (clH p t t').card (by omega)
    obtain ⟨w0', w'⟩ := hN (sA p t') (sB p t') (clH p t t').card (by omega)
    exact cs3 w0 w0' w w'

/-- **Step M1.** The value is at most the sum of the two families `f` (same next leaf) and `g` (different next leaves). -/
theorem m1_step {q : ℕ} (hI : Fintype.card I = q) {K1 : ℕ → ℕ → ℕ → ℚ} {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (h1 : K1OK q K1) (hD : KDOK q KD)
    (k0 : ∀ a b x, 0 ≤ K1 a b x) {κ : ℚ} {Y N : Tab} (hY : YClo q κ Y) (hN : NextM KD q κ Y N)
    {E0 : ℕ → ℕ → ℚ} {e2 e1 : ℚ} (E00 : ∀ x y, x + y ≤ q → 0 ≤ E0 x y) (e20 : 0 ≤ e2) (e10 : 0 ≤ e1)
    {f g : Fam} {u : ℕ → ℚ} {γ : ℚ} (hf : FitS q K1 E0 e2 e1 f) (hg : FitD q N u γ g) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ fun a b h a' b' h' _ => Y a b h * Y a' b' h') (m : M2OK Φ fun a a' c H => E0 a a' * e2 ^ c * e1 ^ H) :
    M1OK q (pairRound Φ) (m1B [f, g]) := by
  intro p t t' ht hgt
  refine (m1_val hI h1 hD hY hN E00 e20 e10 d m p t t' ht hgt).trans ?_
  have c4 := card4 p ht hgt
  have cq : (clL p t).card ≤ q := hI ▸ card_le_univ _
  have g1 := card_G p t
  have g2 := card_G p t'
  have cH : (clL p t).card - (clG p t).card - (clG p t').card = (clH p t t').card := by omega
  rw [cH]
  generalize q - (clL p t).card = C
  have q1 : sA p t + sB p t + (clH p t t').card ≤ q := by omega
  have q2 : sA p t' + sB p t' + (clH p t t').card ≤ q := by omega
  have q3 : sA p t + sB p t + (sA p t' + sB p t') ≤ q := by omega
  generalize (clH p t t').card = H at *
  generalize sA p t = a at *
  generalize sB p t = b at *
  generalize sA p t' = a' at *
  generalize sB p t' = b' at *
  simp only [m1V, m1B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine add_le_add ?_ ?_
  · have m0 : 0 ≤ mgM K1 E0 a b a' b' := sum_nonneg fun x hx => sum_nonneg fun y hy => by
      rw [mem_range] at hx hy
      exact mul_nonneg (mul_nonneg (k0 _ _ _) (k0 _ _ _)) (E00 x y (by omega))
    have F := hf.fit a b a' b' q3
    have p1 := pow_le_pow_left₀ (by positivity) hf.h1 H
    have p0 := pow_le_pow_left₀ (by positivity) hf.h0 C
    have z1 : 0 ≤ ((7 + e2) / 8) ^ H := by positivity
    have z0 : 0 ≤ ((7 + e1) / 8) ^ C := by positivity
    exact mul_le_mul (mul_le_mul F p1 z1 (m0.trans F)) p0 z0 (mul_nonneg (m0.trans F) (z1.trans p1))
  · have F1 := hg.fit a b H q1
    have F2 := hg.fit a' b' H q2
    have n2 := (hN a' b' H q2).1
    have n1 := (hN a b H q1).1
    have be0 := hg.be0
    have y0 := hg.y0
    have u1 := hg.g0 a
    have u2 := hg.g0 a'
    have E := hg.E a a' (by omega)
    have p1 := pow_le_pow_left₀ (by positivity) hg.h1 H
    have p0 := one_le_pow₀ (n := C) hg.h0
    calc _ ≤ (u a * g.be ^ b * γ ^ H) * (u a' * g.be ^ b' * γ ^ H) := mul_le_mul F1 F2 n2 (n1.trans F1)
      _ = u a * u a' * g.be ^ (b + b') * (γ ^ 2) ^ H * 1 := by rw [← pow_mul, two_mul, pow_add, pow_add]; ring
      _ ≤ _ := by
        have uu := mul_nonneg u1 u2
        have e0 := uu.trans E
        have y2 : 0 ≤ (γ ^ 2) ^ H := by positivity
        have b2 : 0 ≤ g.be ^ (b + b') := by positivity
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right E b2) p1 y2 (mul_nonneg e0 b2)) p0 zero_le_one
          (mul_nonneg (mul_nonneg e0 b2) (y2.trans p1))
end P512S
