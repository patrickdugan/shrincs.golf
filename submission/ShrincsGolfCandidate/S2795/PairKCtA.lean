import ShrincsGolfCandidate.S2795.PairKRc
import ShrincsGolfCandidate.S2795.PairKVc
import ShrincsGolfCandidate.S2795.PairKVe
import ShrincsGolfCandidate.S2795.PairKZf
import ShrincsGolfCandidate.S2795.PairLinkA
import ShrincsGolfCandidate.S2795.Cover
/-! # Smaller loads and weights (`PairLinkB.lean`): the part of `PairLinkAll.lean` that needs no table. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000
namespace P512P
set_option linter.unusedSectionVars false
open Finset
open P512S
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono umean_nonneg)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
open ShrincsGolfCandidate.S2795 (PairLe)

/-! ### Smaller loads and weights -/
section
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}
theorem pz_nn {Z : Type} [DecidableEq Z] (M : Finset Z) (l : L16) (r : Z → L16) : 0 ≤ pz M l r := umean_nonneg fun _ => frZ1_nonneg _ _ _ _
theorem kw_le (hq : q ≤ 28) {y z y' z' : ℚ} {K : Tb3} (y0 : 0 ≤ y) (z0 : 0 ≤ z) (hy : y ≤ y') (hz : z ≤ z') (h : KWOK 28 y' z' K) : KWOK q y z K := fun Z _ _ M l x c hx => by
  refine le_trans (umean_mono fun r => ?_) (h Z M l x (c.trans hq) hx)
  split_ifs
  · exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ y0 hy _) (pow_le_pow_left₀ z0 hz _) (pow_nonneg z0 _) (pow_nonneg (y0.trans hy) _)) (pz_nn _ _ _)
  · exact le_rfl
theorem r0_le (hq : q ≤ 28) {X : R1T} {L : R0T} (h : L.Ok 28 X) : L.Ok q X where
  k2 := fun Z _ _ M l x c => h.k2 Z M l x (c.trans hq)
  j := fun Z _ _ M M' l x d c => h.j Z M M' l x d (c.trans hq)
  ku := fun Z _ _ M l x c => h.ku Z M l x (c.trans hq)
  fs := fun e he f hf Z _ _ l x z c => h.fs e he f hf Z l x z (c.trans hq)
  fp := fun e he f hf Z _ _ M l x c => h.fp e he f hf Z M l x (c.trans hq)
  fq := fun e f hf Z _ _ M l x c => h.fq e f hf Z M l x (c.trans hq)
  ps := fun e he Z _ _ l x z c => h.ps e he Z l x z (c.trans hq)
  pp := fun e he Z _ _ M l x c => h.pp e he Z M l x (c.trans hq)
  pq := fun e Z _ _ M l x c => h.pq e Z M l x (c.trans hq)
end

/-! ### The weights at round 2 -/
/-- `S` has weights below those of the local tables. -/
structure WtOk (S : St) : Prop where
  e2 : S.e2 ≤ 262144
  e1 : S.e1 ≤ 82688
  b1 : S.n1.be ≤ 168761
  f1 : S.n1.e1 ≤ 90080
  o1 : S.n1.e0 ≤ 67664
  b2 : S.n2.be ≤ 233984
  f2 : S.n2.e1 ≤ 90112
  o2 : S.n2.e0 ≤ 65536
  p : 0 < S.f1.e0 ∧ 0 < S.f2.e0 ∧ 0 < S.n1.e0 ∧ 0 < S.n2.e0
/-- The two families of a pair are different. -/
def Dif (f f' : PD0.FamL) (g g' : ℕ) : Prop := f.be ≠ f'.be ∨ g = g' ∧ ∃ x < 3, ∃ y < 3, nth 0 (nth [] f.E x) y ≠ nth 0 (nth [] f'.E x) y
noncomputable instance (f f' : PD0.FamL) (g g' : ℕ) : Decidable (Dif f f' g g') := inferInstanceAs (Decidable (_ ∨ _))
theorem Dif.ne {f f' : PD0.FamL} {g g' : ℕ} (h : Dif f f' g g') : famQ f g ≠ famQ f' g' := fun e => by
  rcases h with h | ⟨rfl, x, -, y, -, h⟩
  · have := congrArg Fam.be e
    simp only [famQ] at this
    exact h (by exact_mod_cast (div_left_inj' (by positivity)).mp this)
  · have := congrFun (congrFun (congrArg Fam.E e) x) y
    simp only [famQ] at this
    exact h (by exact_mod_cast (div_left_inj' (by positivity)).mp this)
/-! ### Round 1 -/
variable {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
theorem st_le (hI : Fintype.card I = q) (p : I → Owner) (t : Owner) : sA p t + sB p t + sH p t ≤ q := by
  have a := card_le_card (clA_sub p t); have b := card_le_card (clG_sub p t)
  have c : (clL p t).card ≤ q := hI ▸ card_le_univ _
  unfold sA sB sH; omega
end P512P

/-! # The checks of one load give its three certificates (`PairKCtA.lean`) -/
namespace P512K
open P512S Finset P512P P512V ShrincsGolfCandidate.S2795
open P512G hiding cond_ble an_eq
set_option exponentiation.threshold 100000
/-- All kernel checks of load `q`, for the numbers `B 0`, `B 1`, `B 2` to reach. -/
structure LdG (q : ℕ) (S : St) (B : ℕ → ℕ) (c : Ck) : Prop where
  s : StOk q S Lcr c
  e : bd2 (2 ^ 112) S.E = true
  v : ckV q S (La q) = true
  h16 : run2 q 8 S (La q) c.o [(1, Lgr1, B 0)] = true
  h32 : run2 q 16 S (La q) c.o [(1, Lgr1, B 1)] = true
  h64 : run2 q 16 S (La q) c.o [(2, Lgr2, B 2)] = true
theorem stP_b {q : ℕ} {K : List (ℕ × T2)} {b P : P512K.T3} (h : stP q K b P = true) : bd3 (2 ^ 69) P = true := by
  unfold stP at h; rw [fLL_eq, fL3_eq] at h
  exact (cnd (cnd (cnd (cnd h).2).2).2).2
theorem al_mk {α : Type} {f : α → Bool} {l : List α} (h : ∀ a ∈ l, f a = true) : al f l = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change cond (f a) (al f l) false = true
    rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl
theorem bd3_up {m n : ℕ} (hm : m ≤ n) {P : P512K.T3} (h : bd3 m P = true) : bd3 n P = true :=
  al_mk fun R hR => al_mk fun r hr => al_mk fun a ha => Nat.ble_eq_true_of_le ((bd_ok (al_ok (al_ok h R hR) r hr) a ha).trans hm)
/-- The five forms alone. -/
noncomputable def DV (V : ℕ → Tb4) : Dt1 := ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, 0, 0, fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0, V 0, V 1, V 2, V 3, V 4, fun _ _ _ => 0, fun _ _ _ => 0⟩
theorem fm_all {q : ℕ} {S : St} (hq : q ≤ 28) (h : ckV q S (La q) = true) : ∀ e, ∀ f ∈ (DV (Vi q S)).X.fs e, f.Ok q := by
  have z3 : ∀ κ : ℚ, 1 ≤ κ → HClo q κ (fun _ _ _ => 0) := fun κ hκ => ⟨hκ, fun _ _ _ _ => le_rfl, fun _ _ _ _ => by simp⟩
  have y3 : YClo q 4 (fun _ _ _ => 0) := ⟨⟨fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩, by norm_num, fun _ _ _ _ => by simp⟩
  exact (X_ok (D := DV (Vi q S)) hq h rfl rfl rfl rfl rfl (z3 _ (by norm_num)) (z3 _ (by norm_num)) (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ => by simp [DV]) y3 y3 (z3 _ (by norm_num)) (z3 _ (by norm_num))).f
theorem ck12 {q : ℕ} {S : St} {A : Ls0} (h : ckV q S A = true) : ckS q S.n1.E = true ∧ ckS q S.n2.E = true := by
  unfold ckV at h
  exact ⟨(cnd (cnd h).2).1, (cnd (cnd (cnd h).2).2).1⟩
theorem num_all {q : ℕ} {S : St} {B : ℕ → ℕ} {c : Ck} (hq : q ≤ 28) (h : LdG q S B c) : Num1 q S Lr (mkD S c (Vi q S)) := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := Vi_num hq S
  obtain ⟨s1, s2⟩ := ck12 h.v
  exact num1_ok hq lc_ok h.s s1 s2 (fm_all hq h.v) v0 v1 v2 v3 v4
theorem out_all {q : ℕ} {S : St} {B : ℕ → ℕ} {c : Ck} (h : LdG q S B c) : P512Z.OuOK q S (La q) c.o (mkD S c (Vi q S)) where
  MO _ _ _ _ := le_rfl
  MT _ _ _ _ := le_rfl
  U _ _ _ _ _ := le_rfl
  V0 := z_V0 rfl
  V1 := z_V1 rfl
  V2 := z_V2 rfl
  V3 := z_V3 rfl
  V4 := z_V4 rfl
  PH := rfl
  PD := rfl
  bE := h.e
  b1 := h.s.t.e1
  b2 := h.s.t.e2
  bH := bd3_up (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (stP_b h.s.H)
  bD := stP_b h.s.D
theorem r0_all {q : ℕ} {S : St} {B : ℕ → ℕ} {c : Ck} (hq : q ≤ 28) (h : LdG q S B c) : r0B q 8 1 (mkD S c (Vi q S)).X P512G.L0 ≤ (B 0 : ℚ) / 2 ^ 320 ∧ r0B q 16 1 (mkD S c (Vi q S)).X P512G.L0 ≤ (B 1 : ℚ) / 2 ^ 320 ∧ r0B q 16 2 (mkD S c (Vi q S)).X P512G.L0 ≤ (B 2 : ℚ) / 2 ^ 320 := by
  have o := out_all h
  have l := z_la q (mkD S c (Vi q S))
  have g1 := z_lg1 (mkD S c (Vi q S)); have g2 := z_lg2 (mkD S c (Vi q S))
  rw [← La_J q] at g1 g2
  exact ⟨P512Z.run2_ok hq (Or.inl rfl) h.h16 l o (1, Lgr1, B 0) (List.mem_singleton.mpr rfl) le_rfl g1, P512Z.run2_ok hq (Or.inr rfl) h.h32 l o (1, Lgr1, B 1) (List.mem_singleton.mpr rfl) le_rfl g1,
    P512Z.run2_ok hq (Or.inr rfl) h.h64 l o (2, Lgr2, B 2) (List.mem_singleton.mpr rfl) one_le_two g2⟩
end P512K
