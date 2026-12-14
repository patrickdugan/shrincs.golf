import ShrincsGolfCandidate.Match.CostRoot
import ShrincsGolfCandidate.Match.Unsent3
import ShrincsGolfCandidate.Match.UnsentBudGen
import ShrincsGolfCandidate.Match.UnsentTab1

section
/-!
# From the cost tables to the joint search (`UnsentBudJoint.lean`)

`MoU_tab`: `MoU_le` for two halves that have tables `A`, `B` in the form of `Cost.kind_ok`. `mean_acc`: its success chance. `joint_tab` (`UnsentTab2.lean`) goes on to
whole calls, the field `joint` of `Tables`.
-/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

open Shp Cost

section
variable {V N : Type} [Fintype V] [DecidableEq V] [Fintype N] [DecidableEq N] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {Acc : V → Bool}

theorem MoU_tab [Nonempty V] {x z y M : ℝ} (hx : (𝔼 v, if Acc v then (1 : ℝ) else 0) = x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz : 1 ≤ z) (hy : y = 1 - (1 - x) * z) (y0 : 0 < y) {b C : ℕ}
    {l r : Shp} (hb : Bal fun v => res b (π v)) (hc : l.cap = r.cap) {A B : List ℕ} (mA : Mon A) (mB : Mon B) (lA : l.cap < A.length) (lB : l.cap < B.length) (bA : Bd π res z l A)
    (bB : Bd π res z r B) (q : ℕ → ℝ) (hq : ∀ s < l.cap + l.cap, sv (Fin (2 ^ b)) y ((s + 1) / 2) (s / 2) ≤ q s)
    (hM : x * z / y * (cost z A B 0 + ∑ s ∈ range (l.cap + l.cap), q s * (cost z A B (s + 1) - cost z A B s)) ≤ M) : MoU π res Acc z (join b C l r) ≤ M := by
  refine (MoU_le π res Acc hx hx0 hx1 hz hy y0 b C l r hb hc (fun j => (A.getD j 0 : ℝ) / S) (fun j => (B.getD j 0 : ℝ) / S) bA (fun j hj => bB j (hc ▸ hj)) q hq
    fun s hs => cost_mono hz mA mB lA lB s (by omega)).trans (le_trans (le_of_eq ?_) hM)
  simp only [cost, pow_zero, one_mul, Nat.zero_add, show (0 + 1) / 2 = 0 from rfl]
end
end ShrincsGolfCandidate.Match

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Budgets (zSign one_le_zSign V RCache)
open ShrincsGolfCandidate.Match (MoU errG)
open ShrincsGolfCandidate.Match.Cost (S S_pos pwL pwL_le)
open scoped ENNReal BigOperators

theorem mean_acc {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) : (𝔼 v : BitVec 256, if accU (skipOK l) l t v then (1 : ℝ) else 0) = (hit l : ℝ) := by
  classical
  have h := card_target hl ht (fun v => skipOK l v = true)
  rw [ranks_skip hl] at h
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Finset.filter_congr fun u _ => accU_iff l t u, h, Fintype.card_bitVec, hit]
  generalize K_HIT_144 * N_SKIP l = B
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The signing rate as a real number. -/
noncomputable def zr : ℝ := (2 : ℝ) ^ ((16 : ℝ) / 3744996)
theorem zr_one : 1 ≤ zr := Real.one_le_rpow (by norm_num) (by positivity)
theorem zr_pow : zr ^ 3744996 = 2 ^ 16 := by
  rw [zr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
theorem zr_eq : zSign = ENNReal.ofReal zr := by rw [ShrincsGolfCandidate.S2795.Budgets.zSign_eq_ofReal, zr]; norm_num [BUDGET_SIGN]

end ShrincsGolfCandidate.S2769.BudU

end

/-!
# Joint search cost: tables to whole calls (`UnsentTab2.lean`)

`MoU_rt`: a kernel check `rtU` for the tables of the two halves bounds the moment of the joint search. `joint_tab`: the same for tree `l` of the signer, as the field `joint` of
`Tables` (`UnsentBudGen.lean`). The numbers of a tree are one `Jn`.
-/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

open Shp Cost

/-- More entries, less chance that no pair is accepted. -/
theorem sv_anti {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') : sv R y n' m' ≤ sv R y n m := by
  classical
  have pull : ∀ {a a' : ℕ} (h : a ≤ a') (F : (Fin a → R) → ℝ), (𝔼 g : Fin a' → R, F fun i => g (Fin.castLE h i)) = 𝔼 g, F g := fun h F =>
    ex_pull (V := R) (R := R) id (fun a => by simp [filter_eq']) _ (Fin.castLE_injective h) F
  unfold sv
  rw [ex_prod, ex_prod, ← pull hn]
  refine ex_le_ex fun f => ?_
  rw [← pull hm]
  refine ex_le_ex fun g => pow_le_pow_of_le_one (by linarith) (by linarith) ?_
  refine card_le_card_of_injOn (fun p => (Fin.castLE hn p.1, Fin.castLE hm p.2)) (fun p hp => ?_) fun p _ q _ h => ?_
  · simpa using hp
  · exact Prod.ext (Fin.castLE_injective hn (congrArg Prod.fst h)) (Fin.castLE_injective hm (congrArg Prod.snd h))

section
variable {V N : Type} [Fintype V] [DecidableEq V] [Fintype N] [DecidableEq N] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {Acc : V → Bool}

/-- **The checker is sound**: `A` and `D` bound the moments of the two halves, as `kind_ok` gives them. -/
theorem MoU_rt [Nonempty V] {za zn : ℕ} {J : Jn} {A D : List ℕ} (h : rtU za zn J A D = true) {z : ℝ} (hz : 1 ≤ z) (ha : za ≤ z * S) (hn : z * S ≤ zn)
    (hx : (𝔼 v, if Acc v then (1 : ℝ) else 0) = (J.B : ℝ) / Tt) {C : ℕ} {l r : Shp} (hb : Bal fun v => res J.b (π v)) (hc : l.cap = r.cap) (hC : l.cap ≤ J.C) (mA : Mon A) (mD : Mon D)
    (bA : Bd π res z l A) (bD : Bd π res z r D) : MoU π res Acc z (join J.b C l r) ≤ J.R / S := by
  have g := J.good (Bool.and_eq_true_iff.1 h).1 hz ha hn rfl rfl
  have x0 : (0 : ℝ) ≤ (J.B : ℝ) / Tt := by positivity
  have anti : ∀ s t, s ≤ t → sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((t + 1) / 2) (t / 2) ≤ sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((s + 1) / 2) (s / 2) :=
    fun s t h => sv_anti g.y0.le g.y1 (by omega) (by omega)
  have s1 : ∀ n m, 0 ≤ sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) n m := fun n m => expect_nonneg fun _ _ => pow_nonneg (by linarith [g.y1]) _
  obtain ⟨⟨lA, lD⟩, key⟩ := rtU_ok h hz ha hn rfl rfl mA mD (P := fun s => sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((s + 1) / 2) (s / 2))
    (le_of_eq (by simp [sv, cnt])) anti fun s hs => (sv_le g.y0.le g.y1 _ _ hs (r := ((2 ^ J.b : ℕ) : ℝ)) (by rw [Fintype.card_fin])).trans (le_of_eq rfl)
  refine MoU_tab hx x0 g.x1 hz rfl g.y0 hb hc mA mD (by omega) (by omega) bA bD _ (fun s _ => le_rfl) (le_trans ?_ key)
  refine mul_le_mul_of_nonneg_left (add_le_add_right (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun s hs _ => ?_) _) (div_nonneg (mul_nonneg x0 (by linarith)) g.y0.le)
  exact mul_nonneg (s1 _ _) (sub_nonneg.2 (cost_mono hz mA mD lA lD s (mem_range.1 hs)))
end

theorem errG_nn {κ : ℝ} (h : 0 ≤ κ) : ∀ s : Shp, 0 ≤ errG κ s
  | .tip _ => le_rfl
  | .join b n l r => add_nonneg (add_nonneg (errG_nn h l) (errG_nn h r)) (add_nonneg (pr_nonneg _) (by positivity))
end ShrincsGolfCandidate.Match

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Budgets (zSign V)
open ShrincsGolfCandidate.Match (errG)
open ShrincsGolfCandidate.Match.Cost (S S_pos pwL pwL_le Jn rtU Bd Mon Tt)

/-- `TIMES` calls weigh at most `2 ^ 9`. -/
theorem zr_times : zr ^ 2097152 ≤ 2 ^ 9 := by
  rw [zr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 9]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

/-- **Joint search of tree `l`**, for every program `P` with at most the calls of `fullU` on a good hash, and never more than `capU l`: `h` and `hn` are the two kernel checks, `bA` and `bD` come from the tables of the two halves. `M` pays for short lists and twins (`errG_31`). -/
theorem joint_tab {l : Nat} (hl : l < 3) {za zn : ℕ} (ha : za ≤ zr * S) (hzn : zr * S ≤ zn) {J : Jn} {A D : List ℕ} (h : rtU za zn J A D = true) (hB : J.B = K_HIT_144 * N_SKIP (l + 1))
    {n Y M : ℕ} {tl tr : Tr} (hj : htShape l = .join J.b n tl tr) (hc : (shp tl).cap = (shp tr).cap) (hC : (shp tl).cap ≤ J.C) (mA : Mon A) (mD : Mon D)
    (bA : Bd merkleNodeOf rsd zr (shp tl) A) (bD : Bd merkleNodeOf rsd zr (shp tr) D) (hS : 2 ^ 42 ≤ M) (hx : (htN l - 2) + Y < 2 ^ 17)
    (hn : Nat.ble (J.R + M) (pwL za 17 ((htN l - 2) + Y)) = true) (p : HTPos) (nds : List Node) (cr : Nat) (hcr : cr < htCarryT (l + 1))
    {β : Type} (P : OracleComp HashSpec β) (hP : ∀ h, Gd h (upOf p l nds) (htShape l) (htHeight l) 0 →
      S2795.Scheme.compBlocks h P ≤ S2795.Scheme.compBlocks h (fullU (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)))
    (hh : ∀ h, S2795.Scheme.compBlocks h P ≤ capU l) (ch : S2795.Budgets.RCache) (h0 : ∀ k i n a b, ch ((upOf p l nds).ask k i n a b) = none) : V zSign P ch ≤ zSign ^ ((htN l - 2) + Y) := by
  have hi := up_inj p hl nds
  obtain ⟨f1, f2, f3, _⟩ := okb_sound (ok_ht l (by omega)).1
  have z0 : (0 : ℝ) ≤ zr := zero_le_one.trans zr_one
  have g2 : zr ^ capU l ≤ 2 ^ 9 := (pow_le_pow_right₀ zr_one (capU_le l hl)).trans zr_times
  have e0 : 0 ≤ errG (1 / 2 ^ 126) (shp (htShape l)) := ShrincsGolfCandidate.Match.errG_nn (by positivity) _
  have hS' : (2 : ℝ) ^ 42 ≤ M := by exact_mod_cast hS
  have g3 : errG (1 / 2 ^ 126) (shp (htShape l)) * zr ^ capU l ≤ M / S := by
    refine (mul_le_mul (errG_31 hl) g2 (by positivity) (by positivity)).trans (le_trans ?_ (div_le_div_of_nonneg_right hS' S_pos.le))
    norm_num [S]
  have g4 : ((J.R + M : ℕ) : ℝ) ≤ zr ^ ((htN l - 2) + Y) * S := le_trans (Nat.cast_le.2 (Nat.le_of_ble_eq_true hn)) (pwL_le z0 ha 17 _ hx)
  have g5 : (J.R : ℝ) / S + M / S ≤ zr ^ ((htN l - 2) + Y) := by
    rw [← add_div, div_le_iff₀ S_pos, ← Nat.cast_add]; exact g4
  have hM : ShrincsGolfCandidate.Match.MoU merkleNodeOf rsd (accU (skipOK (l + 1)) (l + 1) cr) zr (shp (htShape l)) ≤ J.R / S := by
    rw [hj] at f3 ⊢
    refine ShrincsGolfCandidate.Match.MoU_rt h zr_one ha hzn ((mean_acc (by omega) hcr).trans ?_) f3.bal.1 hc hC mA mD bA bD
    rw [hB, hit, Tt]
    generalize K_HIT_144 * N_SKIP (l + 1) = B
    norm_num
  rw [zr_eq, ← ENNReal.ofReal_pow z0]
  clear hn
  generalize capU l = C at hh g3
  generalize htShape l = t at hj hi hP hM f1 f2 f3 g3 ⊢
  subst hj
  exact (V_unsent_le _ _ P hi f1 f2 f3 (fun h hg => (hP h hg).trans (searchU_lazy h _ (one_up p l nds) _ _ f2 hg)) hh (fresh_at h0 _ _) (fun _ => h0 ..) zr zr_one).trans (ENNReal.ofReal_le_ofReal (by linarith))

end ShrincsGolfCandidate.S2769.BudU
