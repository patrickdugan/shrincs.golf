import ComparisonPlanDef

/-!
# Node-Answer Shifts, Tree Structural Checks, and Double Counting (`ComparisonShiftCore.lean`)

Lightweight module (imports ONLY `ComparisonPlanDef`, RSS ~3.08 GiB under `-M3750`).
Provides `NodeShift`, `shift111`, `rotTop`, `isNodeTag7`, `checkTree_ok`, `double_count_unif`,
`wordBlock_eq_of_tree_eq`, and `ask_inj_ab`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match (newp disc)
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2769
  (Tr VT Ctx St Half Judge agree merkleNodeOf fillM nextM forL pairs lone dl addM batchM
   searchM tryM searchU lastM newPair restU fullU)
open ShrincsGolfCandidate.S2795.Red.Gen (unif prob_unif)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

attribute [local irreducible] treeShape leafList srchCap encode packHT packFts

section

private theorem add_mul_lt_mul {a b B M : Nat} (ha : a < M) (hb : b < B) :
    a + b * M < B * M := by
  calc a + b * M < M + b * M := Nat.add_lt_add_right ha _
    _ = (b + 1) * M := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ ≤ B * M := Nat.mul_le_mul_right M hb

private theorem mod_add_cancel {m q a b : Nat} (hq : q < m) (ha : a < m) (hb : b < m)
    (h : (q + a) % m = (q + b) % m) : a = b := by
  have hs : ∀ x < m, (q + x) % m = if q + x < m then q + x else q + x - m := by
    intro x hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hs a ha, hs b hb] at h
  split_ifs at h <;> omega
/-! ### 1. Abstract Node-Answer Bijections (`NodeShift`) -/

/-- A pair of bijections `(φ, ψ)` on `(Answer, Node)` commuting with `merkleNodeOf`. -/
structure NodeShift where
  φ : Answer ≃ Answer
  ψ : Node ≃ Node
  comm : ∀ a : Answer, merkleNodeOf (φ a) = ψ (merkleNodeOf a)

def NodeShift.symm (S : NodeShift) : NodeShift where
  φ := S.φ.symm
  ψ := S.ψ.symm
  comm a := by
    apply S.ψ.injective
    rw [S.ψ.apply_symm_apply, ← S.comm, S.φ.apply_symm_apply]

def NodeShift.id : NodeShift where
  φ := Equiv.refl Answer
  ψ := Equiv.refl Node
  comm _ := rfl

/-! #### 1a. `shift111`: 111-bit shift preserving low 9 bits -/

def shiftLo111 (δ : Nat) (x : Nat) : Nat :=
  ((x % 2 ^ 120) + δ * 2 ^ 9) % 2 ^ 120 + (x / 2 ^ 120) * 2 ^ 120

theorem shiftLo111_add (δ1 δ2 x : Nat) :
    shiftLo111 δ1 (shiftLo111 δ2 x) = shiftLo111 (δ1 + δ2) x := by
  unfold shiftLo111
  have h1 : (((x % 2 ^ 120 + δ2 * 2 ^ 9) % 2 ^ 120 + x / 2 ^ 120 * 2 ^ 120) % 2 ^ 120) =
      (x % 2 ^ 120 + δ2 * 2 ^ 9) % 2 ^ 120 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  have h2 : (((x % 2 ^ 120 + δ2 * 2 ^ 9) % 2 ^ 120 + x / 2 ^ 120 * 2 ^ 120) / 2 ^ 120) =
      x / 2 ^ 120 := by
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
      Nat.zero_add]
  rw [h1, h2]
  congr 1
  rw [Nat.mod_add_mod, add_assoc, ← add_mul, add_comm δ2 δ1]

theorem shiftLo111_zero (x : Nat) : shiftLo111 0 x = x := by
  unfold shiftLo111
  simp only [zero_mul, add_zero, Nat.mod_mod]
  rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]

theorem shiftLo111_mod2p111 (δ x : Nat) :
    shiftLo111 (δ % 2 ^ 111) x = shiftLo111 δ x := by
  unfold shiftLo111
  congr 1
  have h : (δ % 2 ^ 111) * 2 ^ 9 = (δ * 2 ^ 9) % 2 ^ 120 := by
    have : 2 ^ 120 = 2 ^ 111 * 2 ^ 9 := by rw [← Nat.pow_add]
    rw [this, Nat.mul_mod_mul_right]
  rw [h, Nat.add_mod_mod]

theorem shiftLo111_lt {w : Nat} (hw : 120 ≤ w) (δ x : Nat) (hx : x < 2 ^ w) :
    shiftLo111 δ x < 2 ^ w := by
  unfold shiftLo111
  have hpow : 2 ^ w = 2 ^ (w - 120) * 2 ^ 120 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hw]
  have hdiv : x / 2 ^ 120 < 2 ^ (w - 120) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow]; exact hx
  have hmod : (x % 2 ^ 120 + δ * 2 ^ 9) % 2 ^ 120 < 2 ^ 120 := Nat.mod_lt _ (by positivity)
  rw [hpow]; exact add_mul_lt_mul hmod hdiv

def shift111 (δ : Fin (2 ^ 111)) : NodeShift where
  φ :=
    { toFun := fun a => BitVec.ofNat 256 (shiftLo111 δ.val a.toNat)
      invFun := fun a => BitVec.ofNat 256 (shiftLo111 ((2 ^ 111 - δ.val) % 2 ^ 111) a.toNat)
      left_inv := fun a => by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (shiftLo111_lt (by decide) _ _ a.isLt),
          Nat.mod_eq_of_lt (shiftLo111_lt (by decide) _ _ (shiftLo111_lt (by decide) _ _ a.isLt)),
          shiftLo111_add, ← shiftLo111_mod2p111,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.sub_add_cancel (Nat.le_of_lt δ.isLt), Nat.mod_self, shiftLo111_zero]
      right_inv := fun a => by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (shiftLo111_lt (by decide) _ _ a.isLt),
          Nat.mod_eq_of_lt (shiftLo111_lt (by decide) _ _ (shiftLo111_lt (by decide) _ _ a.isLt)),
          shiftLo111_add, ← shiftLo111_mod2p111,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm δ.val,
          Nat.sub_add_cancel (Nat.le_of_lt δ.isLt), Nat.mod_self, shiftLo111_zero] }
  ψ :=
    { toFun := fun x => BitVec.ofNat 129 (shiftLo111 δ.val x.toNat)
      invFun := fun x => BitVec.ofNat 129 (shiftLo111 ((2 ^ 111 - δ.val) % 2 ^ 111) x.toNat)
      left_inv := fun x => by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (shiftLo111_lt (by decide) _ _ x.isLt),
          Nat.mod_eq_of_lt (shiftLo111_lt (by decide) _ _ (shiftLo111_lt (by decide) _ _ x.isLt)),
          shiftLo111_add, ← shiftLo111_mod2p111,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.sub_add_cancel (Nat.le_of_lt δ.isLt), Nat.mod_self, shiftLo111_zero]
      right_inv := fun x => by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (shiftLo111_lt (by decide) _ _ x.isLt),
          Nat.mod_eq_of_lt (shiftLo111_lt (by decide) _ _ (shiftLo111_lt (by decide) _ _ x.isLt)),
          shiftLo111_add, ← shiftLo111_mod2p111,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm δ.val,
          Nat.sub_add_cancel (Nat.le_of_lt δ.isLt), Nat.mod_self, shiftLo111_zero] }
  comm a := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [merkleNodeOf, Equiv.coe_fn_mk]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
      BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.shiftRight_zero]
    have hlt_a : shiftLo111 δ.val a.toNat < 2 ^ 256 := shiftLo111_lt (by decide) _ _ a.isLt
    rw [Nat.mod_eq_of_lt hlt_a]
    have hlo : shiftLo111 δ.val a.toNat % 2 ^ 120 = (a.toNat % 2 ^ 120 + δ.val * 2 ^ 9) % 2 ^ 120 := by
      unfold shiftLo111; rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
    have hhi : shiftLo111 δ.val a.toNat >>> 128 = a.toNat >>> 128 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ 128 = 2 ^ 120 * 2 ^ 8 := by rw [← Nat.pow_add]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      congr 1
      unfold shiftLo111
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
        Nat.zero_add]
    have hm_lt : a.toNat % 2 ^ 120 + (a.toNat >>> 128) % 2 ^ 64 % S2769.HI_A * 2 ^ 120 < 2 ^ 129 := by
      have h1 : a.toNat % 2 ^ 120 < 2 ^ 120 := Nat.mod_lt _ (by positivity)
      have h2 : (a.toNat >>> 128) % 2 ^ 64 % S2769.HI_A < 135 := Nat.mod_lt _ (by decide)
      have h135 : 135 * 2 ^ 120 ≤ 2 ^ 129 := by
        rw [show (2 ^ 129 : Nat) = 2 ^ 9 * 2 ^ 120 by rw [← Nat.pow_add]]
        exact Nat.mul_le_mul_right _ (by decide)
      exact lt_of_lt_of_le (add_mul_lt_mul h1 h2) h135
    have hm_lt2 : shiftLo111 δ.val (a.toNat % 2 ^ 120 + (a.toNat >>> 128) % 2 ^ 64 % S2769.HI_A * 2 ^ 120) < 2 ^ 129 :=
      shiftLo111_lt (by decide) _ _ hm_lt
    rw [hlo, hhi, Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hm_lt2]
    have h3 : (a.toNat % 2 ^ 120 + δ.val * 2 ^ 9) % 2 ^ 120 +
        (a.toNat >>> 128) % 2 ^ 64 % S2769.HI_A * 2 ^ 120 < 2 ^ 129 := by
      have h1 : (a.toNat % 2 ^ 120 + δ.val * 2 ^ 9) % 2 ^ 120 < 2 ^ 120 := Nat.mod_lt _ (by positivity)
      have h2 : (a.toNat >>> 128) % 2 ^ 64 % S2769.HI_A < 135 := Nat.mod_lt _ (by decide)
      have h135 : 135 * 2 ^ 120 ≤ 2 ^ 129 := by
        rw [show (2 ^ 129 : Nat) = 2 ^ 9 * 2 ^ 120 by rw [← Nat.pow_add]]
        exact Nat.mul_le_mul_right _ (by decide)
      exact lt_of_lt_of_le (add_mul_lt_mul h1 h2) h135
    rw [Nat.mod_eq_of_lt h3]
    unfold shiftLo111
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
      Nat.zero_add]

theorem shift111_mod_low (δ : Fin (2 ^ 111)) (x : Node) {b : Nat} (hb : b ≤ 9) :
    ((shift111 δ).ψ x).toNat % 2 ^ b = x.toNat % 2 ^ b := by
  change (BitVec.ofNat 129 (shiftLo111 δ.val x.toNat)).toNat % 2 ^ b = x.toNat % 2 ^ b
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (shiftLo111_lt (by decide) _ _ x.isLt)]
  have hdvd9 : 2 ^ b ∣ 2 ^ 9 := Nat.pow_dvd_pow 2 hb
  have hdvd120 : 2 ^ b ∣ 2 ^ 120 := Nat.pow_dvd_pow 2 (by omega)
  unfold shiftLo111
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd120,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd120 _), Nat.add_zero, Nat.mod_mod,
    Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd120,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd9 _), Nat.add_zero, Nat.mod_mod]

theorem shift111_agree (δL δR : Fin (2 ^ 111)) {b : Nat} (hb : b ≤ 9) (x y : Node) :
    agree b ((shift111 δL).ψ x) ((shift111 δR).ψ y) = agree b x y := by
  unfold agree
  rw [shift111_mod_low δL x hb, shift111_mod_low δR y hb]

theorem shift111_inj (x : Node) : Function.Injective (fun δ : Fin (2 ^ 111) => (shift111 δ).ψ x) := by
  intro δ1 δ2 heq
  have h := congrArg (fun v : Node => (v.toNat % 2 ^ 120) / 2 ^ 9) heq
  change ((BitVec.ofNat 129 (shiftLo111 δ1.val x.toNat)).toNat % 2 ^ 120) / 2 ^ 9 =
    ((BitVec.ofNat 129 (shiftLo111 δ2.val x.toNat)).toNat % 2 ^ 120) / 2 ^ 9 at h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (shiftLo111_lt (by decide) _ _ x.isLt),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (shiftLo111_lt (by decide) _ _ x.isLt)] at h
  have hstep : ∀ δ : Fin (2 ^ 111),
      (shiftLo111 δ.val x.toNat % 2 ^ 120) / 2 ^ 9 = ((x.toNat % 2 ^ 120) / 2 ^ 9 + δ.val) % 2 ^ 111 := by
    intro δ
    unfold shiftLo111
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
    have hpow : 2 ^ 120 = 2 ^ 9 * 2 ^ 111 := by rw [← Nat.pow_add]
    have hdecomp : x.toNat % 2 ^ 120 = (x.toNat % 2 ^ 120) % 2 ^ 9 + ((x.toNat % 2 ^ 120) / 2 ^ 9) * 2 ^ 9 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    conv_lhs => rw [hdecomp, add_assoc, ← add_mul]
    have hmod_div : ∀ r q : Nat, r < 2 ^ 9 →
        ((r + q * 2 ^ 9) % (2 ^ 9 * 2 ^ 111)) / 2 ^ 9 = q % 2 ^ 111 := by
      intro r q hr
      rw [show r + q * 2 ^ 9 = r + (q % 2 ^ 111) * 2 ^ 9 + (q / 2 ^ 111) * (2 ^ 9 * 2 ^ 111) by
        conv_lhs => rw [← Nat.div_add_mod q (2 ^ 111)]
        ring]
      rw [Nat.add_mul_mod_self_right]
      have hlt : r + q % 2 ^ 111 * 2 ^ 9 < 2 ^ 9 * 2 ^ 111 := by
        rw [Nat.mul_comm (2 ^ 9)]; exact add_mul_lt_mul hr (Nat.mod_lt q (by positivity))
      rw [Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hr, Nat.zero_add]
    rw [hpow]
    exact hmod_div _ _ (Nat.mod_lt _ (by positivity))
  rw [hstep δ1, hstep δ2] at h
  set q0 := (x.toNat % 2 ^ 120) / 2 ^ 9
  have h1 : (q0 + δ1.val) % 2 ^ 111 = (q0 + δ2.val) % 2 ^ 111 := h
  have hd1 := δ1.isLt; have hd2 := δ2.isLt
  have hsub : (q0 % 2 ^ 111 + δ1.val) % 2 ^ 111 = (q0 % 2 ^ 111 + δ2.val) % 2 ^ 111 := by
    rwa [Nat.mod_add_mod, Nat.mod_add_mod]
  have hq0 := Nat.mod_lt q0 (show 0 < 2 ^ 111 by positivity)
  exact Fin.ext (mod_add_cancel hq0 hd1 hd2 hsub)

/-! #### 1b. `rotTop`: Fibre-preserving 101-bit rotation preserving low 19 bits AND `(topStrip ·).2` -/

abbrev Q_TOP : Nat := 2 ^ 101 / HMSG_T

def fibreSz (r : Nat) : Nat :=
  if r < 2 ^ 101 % HMSG_T then Q_TOP + 1 else Q_TOP

theorem fibreSz_ge (r : Nat) : Q_TOP ≤ fibreSz r := by
  unfold fibreSz; split_ifs <;> omega

theorem Q_TOP_pos : 0 < Q_TOP := by unfold Q_TOP HMSG_T; decide +kernel

theorem fibreSz_pos (r : Nat) : 0 < fibreSz r := lt_of_lt_of_le Q_TOP_pos (fibreSz_ge r)

theorem lt_2p101_iff {q r : Nat} (hr : r < HMSG_T) :
    q * HMSG_T + r < 2 ^ 101 ↔ q < fibreSz r := by
  have hdiv : 2 ^ 101 = Q_TOP * HMSG_T + 2 ^ 101 % HMSG_T := by
    unfold Q_TOP; rw [Nat.mul_comm, Nat.div_add_mod]
  have hrm : 2 ^ 101 % HMSG_T < HMSG_T := Nat.mod_lt _ (by unfold HMSG_T; decide)
  have hT : 0 < HMSG_T := by unfold HMSG_T; decide
  unfold fibreSz
  split_ifs with hlt
  · constructor
    · intro h; by_contra hge; push Not at hge
      have h1 : (Q_TOP + 1) * HMSG_T ≤ q * HMSG_T := Nat.mul_le_mul_right _ hge
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    · intro h; have : q ≤ Q_TOP := by omega
      have : q * HMSG_T ≤ Q_TOP * HMSG_T := Nat.mul_le_mul_right _ this
      omega
  · constructor
    · intro h; by_contra hge; push Not at hge
      have : Q_TOP * HMSG_T ≤ q * HMSG_T := Nat.mul_le_mul_right _ hge
      omega
    · intro h; have hle : q + 1 ≤ Q_TOP := by omega
      have h1 : (q + 1) * HMSG_T ≤ Q_TOP * HMSG_T := Nat.mul_le_mul_right _ hle
      rw [Nat.add_mul, Nat.one_mul] at h1; omega

def rotU (d : Nat) (u : Nat) : Nat :=
  let r := u % HMSG_T
  let q := u / HMSG_T
  ((q + d) % fibreSz r) * HMSG_T + r

def rotUInv (d : Nat) (u : Nat) : Nat :=
  let r := u % HMSG_T
  let q := u / HMSG_T
  let m := fibreSz r
  ((q + m - d % m) % m) * HMSG_T + r

theorem rotU_lt (d u : Nat) : rotU d u < 2 ^ 101 := by
  unfold rotU
  exact (lt_2p101_iff (Nat.mod_lt _ (by unfold HMSG_T; decide))).mpr
    (Nat.mod_lt _ (fibreSz_pos _))

theorem rotUInv_lt (d u : Nat) : rotUInv d u < 2 ^ 101 := by
  unfold rotUInv
  exact (lt_2p101_iff (Nat.mod_lt _ (by unfold HMSG_T; decide))).mpr
    (Nat.mod_lt _ (fibreSz_pos _))

theorem rotU_mod (d u : Nat) : rotU d u % HMSG_T = u % HMSG_T := by
  unfold rotU
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem rotU_div (d u : Nat) : rotU d u / HMSG_T = (u / HMSG_T + d) % fibreSz (u % HMSG_T) := by
  unfold rotU
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by unfold HMSG_T; decide),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by unfold HMSG_T; decide)), Nat.zero_add]

theorem rotUInv_mod (d u : Nat) : rotUInv d u % HMSG_T = u % HMSG_T := by
  unfold rotUInv
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem rotUInv_div (d u : Nat) :
    rotUInv d u / HMSG_T = (u / HMSG_T + fibreSz (u % HMSG_T) - d % fibreSz (u % HMSG_T)) % fibreSz (u % HMSG_T) := by
  unfold rotUInv
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by unfold HMSG_T; decide),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by unfold HMSG_T; decide)), Nat.zero_add]

theorem rotUInv_rotU (d u : Nat) (hu : u < 2 ^ 101) : rotUInv d (rotU d u) = u := by
  have hT : 0 < HMSG_T := by unfold HMSG_T; decide
  have hq : u / HMSG_T < fibreSz (u % HMSG_T) := by
    apply (lt_2p101_iff (Nat.mod_lt _ hT)).mp
    rwa [Nat.mul_comm, Nat.div_add_mod]
  unfold rotUInv
  dsimp only
  rw [rotU_mod, rotU_div]
  set r := u % HMSG_T; set q := u / HMSG_T; set m := fibreSz r
  have hm : 0 < m := fibreSz_pos r
  have hd : d % m < m := Nat.mod_lt d hm
  have hcan : ((q + d) % m + m - d % m) % m = q := by
    clear_value r q m
    have h1 : (q + d) % m = (q + d % m) % m := by rw [Nat.add_mod_mod]
    have h2 : (q + d % m) % m = if q + d % m < m then q + d % m else q + d % m - m := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    split_ifs with hlt
    · rw [show q + d % m + m - d % m = q + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
    · rw [show q + d % m - m + m - d % m = q by omega, Nat.mod_eq_of_lt hq]
  rw [hcan, Nat.mul_comm, Nat.div_add_mod]

theorem rotU_rotUInv (d u : Nat) (hu : u < 2 ^ 101) : rotU d (rotUInv d u) = u := by
  have hT : 0 < HMSG_T := by unfold HMSG_T; decide
  have hq : u / HMSG_T < fibreSz (u % HMSG_T) := by
    apply (lt_2p101_iff (Nat.mod_lt _ hT)).mp
    rwa [Nat.mul_comm, Nat.div_add_mod]
  unfold rotU
  dsimp only
  rw [rotUInv_mod, rotUInv_div]
  set r := u % HMSG_T; set q := u / HMSG_T; set m := fibreSz r
  have hm : 0 < m := fibreSz_pos r
  have hd : d % m < m := Nat.mod_lt d hm
  have hcan : ((q + m - d % m) % m + d) % m = q := by
    clear_value r q m
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod,
      show q + m - d % m + d % m = q + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  rw [hcan, Nat.mul_comm, Nat.div_add_mod]

def rotLo19 (f : Nat → Nat) (x : Nat) : Nat :=
  (x % 2 ^ 19) + f ((x % 2 ^ 120) / 2 ^ 19) * 2 ^ 19 + (x / 2 ^ 120) * 2 ^ 120

theorem rotLo19_lt {w : Nat} (hw : 120 ≤ w) {f : Nat → Nat} (hf : ∀ u, f u < 2 ^ 101)
    (x : Nat) (hx : x < 2 ^ w) : rotLo19 f x < 2 ^ w := by
  unfold rotLo19
  have hpow : 2 ^ w = 2 ^ (w - 120) * 2 ^ 120 := by rw [← Nat.pow_add, Nat.sub_add_cancel hw]
  have hdiv : x / 2 ^ 120 < 2 ^ (w - 120) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow]; exact hx
  have hlo : x % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt _ (by positivity)
  have hmid : f ((x % 2 ^ 120) / 2 ^ 19) < 2 ^ 101 := hf _
  have h2 : 2 ^ 120 = 2 ^ 101 * 2 ^ 19 := by rw [← Nat.pow_add]
  have hpart : x % 2 ^ 19 + f ((x % 2 ^ 120) / 2 ^ 19) * 2 ^ 19 < 2 ^ 120 := by
    rw [h2]; exact add_mul_lt_mul hlo hmid
  rw [hpow]; exact add_mul_lt_mul hpart hdiv

theorem rotLo19_comp {f g : Nat → Nat} (hf : ∀ u, f u < 2 ^ 101)
    (hinv : ∀ u, u < 2 ^ 101 → g (f u) = u) (x : Nat) :
    rotLo19 g (rotLo19 f x) = x := by
  unfold rotLo19
  have h2 : 2 ^ 120 = 2 ^ 101 * 2 ^ 19 := by rw [← Nat.pow_add]
  have hlo : x % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt _ (by positivity)
  have hu : (x % 2 ^ 120) / 2 ^ 19 < 2 ^ 101 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← h2]; exact Nat.mod_lt _ (by positivity)
  have hpart : x % 2 ^ 19 + f ((x % 2 ^ 120) / 2 ^ 19) * 2 ^ 19 < 2 ^ 120 := by
    rw [h2]; exact add_mul_lt_mul hlo (hf _)
  have hdvd : 2 ^ 19 ∣ 2 ^ 120 := Nat.pow_dvd_pow 2 (by decide)
  have hm19 : (x % 2 ^ 19 + f ((x % 2 ^ 120) / 2 ^ 19) * 2 ^ 19 + x / 2 ^ 120 * 2 ^ 120) % 2 ^ 19 = x % 2 ^ 19 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _), Nat.add_zero, Nat.mod_mod,
      Nat.add_mul_mod_self_right, Nat.mod_mod]
  have hm120 : (x % 2 ^ 19 + f ((x % 2 ^ 120) / 2 ^ 19) * 2 ^ 19 + x / 2 ^ 120 * 2 ^ 120) % 2 ^ 120 =
      x % 2 ^ 19 + f ((x % 2 ^ 120) / 2 ^ 19) * 2 ^ 19 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpart]
  have hd120 : (x % 2 ^ 19 + f ((x % 2 ^ 120) / 2 ^ 19) * 2 ^ 19 + x / 2 ^ 120 * 2 ^ 120) / 2 ^ 120 =
      x / 2 ^ 120 := by
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hpart, Nat.zero_add]
  rw [hm19, hm120, hd120,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add, hinv _ hu]
  have hx120 : x % 2 ^ 19 + (x % 2 ^ 120) / 2 ^ 19 * 2 ^ 19 = x % 2 ^ 120 := by
    have hm : (x % 2 ^ 120) % 2 ^ 19 = x % 2 ^ 19 := Nat.mod_mod_of_dvd x hdvd
    rw [← hm, Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  rw [hx120, Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]

def rotTop (d : Nat) : NodeShift where
  φ :=
    { toFun := fun a => BitVec.ofNat 256 (rotLo19 (rotU d) a.toNat)
      invFun := fun a => BitVec.ofNat 256 (rotLo19 (rotUInv d) a.toNat)
      left_inv := fun a => by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (rotLo19_lt (by decide) (rotU_lt d) _ a.isLt),
          Nat.mod_eq_of_lt (rotLo19_lt (by decide) (rotUInv_lt d) _ (rotLo19_lt (by decide) (rotU_lt d) _ a.isLt)),
          rotLo19_comp (rotU_lt d) (rotUInv_rotU d)]
      right_inv := fun a => by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (rotLo19_lt (by decide) (rotUInv_lt d) _ a.isLt),
          Nat.mod_eq_of_lt (rotLo19_lt (by decide) (rotU_lt d) _ (rotLo19_lt (by decide) (rotUInv_lt d) _ a.isLt)),
          rotLo19_comp (rotUInv_lt d) (rotU_rotUInv d)] }
  ψ :=
    { toFun := fun x => BitVec.ofNat 129 (rotLo19 (rotU d) x.toNat)
      invFun := fun x => BitVec.ofNat 129 (rotLo19 (rotUInv d) x.toNat)
      left_inv := fun x => by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (rotLo19_lt (by decide) (rotU_lt d) _ x.isLt),
          Nat.mod_eq_of_lt (rotLo19_lt (by decide) (rotUInv_lt d) _ (rotLo19_lt (by decide) (rotU_lt d) _ x.isLt)),
          rotLo19_comp (rotU_lt d) (rotUInv_rotU d)]
      right_inv := fun x => by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (rotLo19_lt (by decide) (rotUInv_lt d) _ x.isLt),
          Nat.mod_eq_of_lt (rotLo19_lt (by decide) (rotU_lt d) _ (rotLo19_lt (by decide) (rotUInv_lt d) _ x.isLt)),
          rotLo19_comp (rotUInv_lt d) (rotU_rotUInv d)] }
  comm a := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [merkleNodeOf, Equiv.coe_fn_mk]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
      BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.shiftRight_zero]
    have hlt_a := rotLo19_lt (by decide) (rotU_lt d) a.toNat a.isLt
    rw [Nat.mod_eq_of_lt hlt_a]
    have h2 : 2 ^ 120 = 2 ^ 101 * 2 ^ 19 := by rw [← Nat.pow_add]
    have hpart : a.toNat % 2 ^ 19 + rotU d ((a.toNat % 2 ^ 120) / 2 ^ 19) * 2 ^ 19 < 2 ^ 120 := by
      rw [h2]; exact add_mul_lt_mul (Nat.mod_lt _ (by positivity)) (rotU_lt d _)
    have hlo : rotLo19 (rotU d) a.toNat % 2 ^ 120 =
        a.toNat % 2 ^ 19 + rotU d ((a.toNat % 2 ^ 120) / 2 ^ 19) * 2 ^ 19 := by
      unfold rotLo19; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpart]
    have hhi : rotLo19 (rotU d) a.toNat >>> 128 = a.toNat >>> 128 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ 128 = 2 ^ 120 * 2 ^ 8 := by rw [← Nat.pow_add]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      congr 1; unfold rotLo19
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hpart, Nat.zero_add]
    have hm_lt : a.toNat % 2 ^ 120 + (a.toNat >>> 128) % 2 ^ 64 % S2769.HI_A * 2 ^ 120 < 2 ^ 129 := by
      have h1 := Nat.mod_lt a.toNat (show 0 < 2 ^ 120 by positivity)
      have h2 : (a.toNat >>> 128) % 2 ^ 64 % S2769.HI_A < 135 := Nat.mod_lt _ (by decide)
      have h135 : 135 * 2 ^ 120 ≤ 2 ^ 129 := by
        rw [show (2 ^ 129 : Nat) = 2 ^ 9 * 2 ^ 120 by rw [← Nat.pow_add]]
        exact Nat.mul_le_mul_right _ (by decide)
      exact lt_of_lt_of_le (add_mul_lt_mul h1 h2) h135
    have hm_lt2 := rotLo19_lt (by decide) (rotU_lt d) _ hm_lt
    have hm_lt3 : a.toNat % 2 ^ 19 + rotU d ((a.toNat % 2 ^ 120) / 2 ^ 19) * 2 ^ 19 +
        (a.toNat >>> 128) % 2 ^ 64 % S2769.HI_A * 2 ^ 120 < 2 ^ 129 := by
      have h2 : (a.toNat >>> 128) % 2 ^ 64 % S2769.HI_A < 135 := Nat.mod_lt _ (by decide)
      have h135 : 135 * 2 ^ 120 ≤ 2 ^ 129 := by
        rw [show (2 ^ 129 : Nat) = 2 ^ 9 * 2 ^ 120 by rw [← Nat.pow_add]]
        exact Nat.mul_le_mul_right _ (by decide)
      exact lt_of_lt_of_le (add_mul_lt_mul hpart h2) h135
    rw [hlo, hhi, Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hm_lt2, Nat.mod_eq_of_lt hm_lt3]
    unfold rotLo19
    have hdvd : 2 ^ 19 ∣ 2 ^ 120 := Nat.pow_dvd_pow 2 (by decide)
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _),
      Nat.add_zero, Nat.mod_mod,
      Nat.add_mul_mod_self_right, Nat.mod_mod,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
      Nat.zero_add]

theorem rotTop_agree (dL dR : Nat) {b : Nat} (hb : b ≤ 19) (x y : Node) :
    agree b ((rotTop dL).ψ x) ((rotTop dR).ψ y) = agree b x y := by
  have hlow : ∀ d (v : Node), ((rotTop d).ψ v).toNat % 2 ^ b = v.toNat % 2 ^ b := by
    intro d v
    change (BitVec.ofNat 129 (rotLo19 (rotU d) v.toNat)).toNat % 2 ^ b = v.toNat % 2 ^ b
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rotLo19_lt (by decide) (rotU_lt d) _ v.isLt)]
    have hdvd19 : 2 ^ b ∣ 2 ^ 19 := Nat.pow_dvd_pow 2 hb
    have hdvd120 : 2 ^ b ∣ 2 ^ 120 := Nat.pow_dvd_pow 2 (by omega)
    unfold rotLo19
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd120 _), Nat.add_zero, Nat.mod_mod,
      Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd19, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd19 _),
      Nat.add_zero, Nat.mod_mod]
  unfold agree; rw [hlow dL x, hlow dR y]

theorem rotTop_topStrip (d : Nat) (x : Node) :
    (topStrip ((rotTop d).ψ x)).2 = (topStrip x).2 := by
  apply Fin.ext
  unfold topStrip
  change (BitVec.ofNat 129 (rotLo19 (rotU d) x.toNat)).toNat / 2 ^ 19 % HMSG_T =
    x.toNat / 2 ^ 19 % HMSG_T
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rotLo19_lt (by decide) (rotU_lt d) _ x.isLt)]
  have h2 : 2 ^ 120 = 2 ^ 101 * 2 ^ 19 := by rw [← Nat.pow_add]
  have hdiv_rot : rotLo19 (rotU d) x.toNat / 2 ^ 19 =
      rotU d ((x.toNat % 2 ^ 120) / 2 ^ 19) + (x.toNat / 2 ^ 120) * 2 ^ 101 := by
    unfold rotLo19
    rw [show x.toNat % 2 ^ 19 + rotU d ((x.toNat % 2 ^ 120) / 2 ^ 19) * 2 ^ 19 +
        x.toNat / 2 ^ 120 * 2 ^ 120 =
        x.toNat % 2 ^ 19 + (rotU d ((x.toNat % 2 ^ 120) / 2 ^ 19) + x.toNat / 2 ^ 120 * 2 ^ 101) * 2 ^ 19 by
      rw [h2]; ring]
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
      Nat.zero_add]
  have hdiv_x : x.toNat / 2 ^ 19 = (x.toNat % 2 ^ 120) / 2 ^ 19 + (x.toNat / 2 ^ 120) * 2 ^ 101 := by
    conv_lhs => rw [← Nat.div_add_mod x.toNat (2 ^ 120)]
    rw [show 2 ^ 120 * (x.toNat / 2 ^ 120) + x.toNat % 2 ^ 120 =
        x.toNat % 2 ^ 120 + (x.toNat / 2 ^ 120 * 2 ^ 101) * 2 ^ 19 by rw [h2]; ring]
    rw [Nat.add_mul_div_right _ _ (by positivity)]
  rw [hdiv_rot, hdiv_x, Nat.add_mod, rotU_mod, ← Nat.add_mod]

theorem rotTop_inj (x : Node) : Function.Injective (fun d : Fin Q_TOP => (rotTop d.val).ψ x) := by
  intro d1 d2 heq
  have h := congrArg (fun v : Node => ((v.toNat % 2 ^ 120) / 2 ^ 19) / HMSG_T) heq
  have hval : ∀ d : Fin Q_TOP,
      (((rotTop d.val).ψ x).toNat % 2 ^ 120) / 2 ^ 19 = rotU d.val ((x.toNat % 2 ^ 120) / 2 ^ 19) := by
    intro d
    change (BitVec.ofNat 129 (rotLo19 (rotU d.val) x.toNat)).toNat % 2 ^ 120 / 2 ^ 19 = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rotLo19_lt (by decide) (rotU_lt d.val) _ x.isLt)]
    have h2 : 2 ^ 120 = 2 ^ 101 * 2 ^ 19 := by rw [← Nat.pow_add]
    have hpart : x.toNat % 2 ^ 19 + rotU d.val ((x.toNat % 2 ^ 120) / 2 ^ 19) * 2 ^ 19 < 2 ^ 120 := by
      rw [h2]; exact add_mul_lt_mul (Nat.mod_lt _ (by positivity)) (rotU_lt d.val _)
    unfold rotLo19
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpart,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
      Nat.zero_add]
  rw [hval d1, hval d2, rotU_div, rotU_div] at h
  set u := (x.toNat % 2 ^ 120) / 2 ^ 19
  set r := u % HMSG_T
  set q := u / HMSG_T
  set m := fibreSz r
  have hm_ge : Q_TOP ≤ m := fibreSz_ge r
  have hd1 : d1.val < m := lt_of_lt_of_le d1.isLt hm_ge
  have hd2 : d2.val < m := lt_of_lt_of_le d2.isLt hm_ge
  have hq : q < m := by
    apply (lt_2p101_iff (Nat.mod_lt _ (by unfold HMSG_T; decide))).mp
    rw [Nat.mul_comm, Nat.div_add_mod]
    have h2 : 2 ^ 120 = 2 ^ 101 * 2 ^ 19 := by rw [← Nat.pow_add]
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← h2]; exact Nat.mod_lt _ (by positivity)
  exact Fin.ext (mod_add_cancel hq hd1 hd2 h)

/-! ### 3. List Helpers for `disc`, `dl`, `pairs`, `lone`, `lookup`, `forL` -/

theorem newp_map {V : Type} (r : V → V → Bool) (f g : V → V)
    (hr : ∀ x y, r (f x) (g y) = r x y) (xs ys : List V) (s : Nat) :
    newp r (xs.map f) (ys.map g) s = (newp r xs ys s).map (fun p => (f p.1, g p.2)) := by
  unfold newp
  split_ifs with he
  · rw [List.getElem?_map, Option.toList_map, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun x _ => ?_
    rw [← List.map_take, List.filter_map, List.map_map, List.map_map]
    congr 1; exact List.filter_congr fun y _ => hr x y
  · rw [List.getElem?_map, Option.toList_map, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun y _ => ?_
    rw [← List.map_take, List.filter_map, List.map_map, List.map_map]
    congr 1; exact List.filter_congr fun x _ => hr x y

theorem disc_map {V : Type} (r : V → V → Bool) (f g : V → V)
    (hr : ∀ x y, r (f x) (g y) = r x y) (xs ys : List V) (s : Nat) :
    disc r (xs.map f) (ys.map g) s = (disc r xs ys s).map (fun p => (f p.1, g p.2)) := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [disc, ih, newp_map r f g hr, List.map_append]

theorem dl_map (b n : Nat) (f g : Node → Node)
    (hr : ∀ x y, agree b (f x) (g y) = agree b x y) (xs ys : List Node) :
    dl b n (xs.map f) (ys.map g) = (dl b n xs ys).map (fun p => (f p.1, g p.2)) := by
  unfold dl
  rw [List.length_map, List.length_map, disc_map (agree b) f g hr, List.map_take]

theorem list_count_map_inj {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (f : α → α)
    (hf : Function.Injective f) (l : List α) (x : α) :
    (l.map f).count (f x) = l.count x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : a = x
    · subst h; simp
    · have hne : f a ≠ f x := fun e => h (hf e)
      simp [beq_false_of_ne h, beq_false_of_ne hne]

theorem list_contains_map_inj {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (f : α → α)
    (hf : Function.Injective f) (l : List α) (x : α) :
    (l.map f).contains (f x) = l.contains x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.contains_cons, ih]
    by_cases h : a = x
    · subst h; simp
    · have hne : f a ≠ f x := fun e => h (hf e)
      simp [beq_false_of_ne (Ne.symm h), beq_false_of_ne (Ne.symm hne)]

theorem list_nodup_map_inj {α : Type} (f : α → α) (hf : Function.Injective f) (l : List α) :
    (l.map f).Nodup ↔ l.Nodup :=
  List.nodup_map_iff hf

theorem list_lookup_map_bi {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (f : α → α) (g : β → β) (hf : Function.Injective f)
    (m : List (α × β)) (k : α) :
    (m.map fun e => (f e.1, g e.2)).lookup (f k) = (m.lookup k).map g := by
  induction m with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.lookup]
    by_cases h : k = e.1
    · subst h; simp
    · have hne : f k ≠ f e.1 := fun eq => h (hf eq)
      simp [beq_false_of_ne h, beq_false_of_ne hne, ih]

theorem forall2_filter_map {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop}
    {p : α → Bool} {q : β → Bool} {f : α → γ} {g : β → δ}
    {xs : List α} {ys : List β} (h : List.Forall₂ P xs ys)
    (hp : ∀ a b, P a b → p a = q b) (hf : ∀ a b, P a b → Q (f a) (g b)) :
    List.Forall₂ Q ((xs.filter p).map f) ((ys.filter q).map g) := by
  induction h with
  | nil => exact .nil
  | cons hab htl ih =>
    simp only [List.filter_cons, hp _ _ hab]
    cases q _
    · exact ih
    · exact .cons (hf _ _ hab) ih

theorem forall2_append {α β : Type} {P : α → β → Prop} {l1 l2 : List α} {r1 r2 : List β}
    (h1 : List.Forall₂ P l1 r1) (h2 : List.Forall₂ P l2 r2) :
    List.Forall₂ P (l1 ++ l2) (r1 ++ r2) := by
  induction h1 with
  | nil => exact h2
  | cons hx _ ih => exact .cons hx ih

theorem forall2_pairs {b : Nat} {f g : Node → Node}
    (hr : ∀ x y, agree b (f x) (g y) = agree b x y)
    {L1 L2 R1 R2 : List VT}
    (hL : List.Forall₂ (fun x y => y.val = f x.val) L1 L2)
    (hR : List.Forall₂ (fun x y => y.val = g x.val) R1 R2) :
    List.Forall₂ (fun p q => q.1.val = f p.1.val ∧ q.2.val = g p.2.val)
      (pairs b L1 R1) (pairs b L2 R2) := by
  induction hL with
  | nil => exact .nil
  | cons hx hLtl ih =>
    simp only [pairs, List.flatMap_cons]
    refine forall2_append ?_ ih
    exact forall2_filter_map hR (fun a c hc => by rw [hx, hc, hr]) (fun a c hc => ⟨hx, hc⟩)

theorem forall2_take {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) (n : Nat) : List.Forall₂ P (xs.take n) (ys.take n) := by
  induction h generalizing n with
  | nil => simp
  | cons hab htl ih =>
    cases n with
    | zero => exact .nil
    | succ n => exact .cons hab (ih n)

/-! ### 6. Concrete Tree Checks & Stream-Level Bijection -/

def isNodeTag7 (l : Fin 4) (tr : Fin (treeCount l.val)) (k i : Nat) (q : Query) : Bool :=
  decide (q.2.toNat % 256 = 7 ∧
    q.2.toNat / 256 % 4 = l.val ∧
    q.2.toNat / (256 * 4) % 2 ^ 37 = tr.val ∧
    q.2.toNat / (256 * 4 * 2 ^ 37) % 1024 = i ∧
    q.2.toNat / (256 * 4 * 2 ^ 37 * 1024) % 32 = k - 1)

theorem isNodeTag7_parent (l : Fin 4) (tr : Fin (treeCount l.val))
    {k i salt k' i' : Nat} {a b : Node}
    (hk : 1 ≤ k) (hk_lt : k ≤ 32) (hi : i < 1024) (hs : salt < 128) :
    isNodeTag7 l tr k' i' (asQuery (HT.parent l.val tr.val i (k - 1) salt (a, b))) =
      decide (k - 1 = k' - 1 ∧ i = i') := by
  unfold isNodeTag7 HT.parent HT.block asQuery
  have htr_lt : tr.val < 2 ^ 37 := lt_trans tr.isLt (treeCount_lt_2p37 l)
  have hl_lt : l.val < 4 := l.isLt
  have ha := a.isLt; have hb := b.isLt
  have hbig : 7 + 256 * (l.val + 4 * (tr.val + 2 ^ 37 * (i + 1024 * ((k - 1) + 32 * (salt + 128 * 0)))) +
      2 ^ 96 * (a.toNat + 2 ^ 129 * (b.toNat + 2 ^ 129 * (0 : Node).toNat))) < 2 ^ 512 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbig]
  have h1 : (7 + 256 * (l.val + 4 * (tr.val + 2 ^ 37 * (i + 1024 * (k - 1 + 32 * (salt + 128 * 0)))) +
      2 ^ 96 * (a.toNat + 2 ^ 129 * (b.toNat + 2 ^ 129 * (0 : Node).toNat)))) % 256 = 7 := by omega
  have h2 : (7 + 256 * (l.val + 4 * (tr.val + 2 ^ 37 * (i + 1024 * (k - 1 + 32 * (salt + 128 * 0)))) +
      2 ^ 96 * (a.toNat + 2 ^ 129 * (b.toNat + 2 ^ 129 * (0 : Node).toNat)))) / 256 % 4 = l.val := by omega
  have h3 : (7 + 256 * (l.val + 4 * (tr.val + 2 ^ 37 * (i + 1024 * (k - 1 + 32 * (salt + 128 * 0)))) +
      2 ^ 96 * (a.toNat + 2 ^ 129 * (b.toNat + 2 ^ 129 * (0 : Node).toNat)))) / (256 * 4) % 2 ^ 37 = tr.val := by omega
  have h4 : (7 + 256 * (l.val + 4 * (tr.val + 2 ^ 37 * (i + 1024 * (k - 1 + 32 * (salt + 128 * 0)))) +
      2 ^ 96 * (a.toNat + 2 ^ 129 * (b.toNat + 2 ^ 129 * (0 : Node).toNat)))) / (256 * 4 * 2 ^ 37) % 1024 = i := by omega
  have h5 : (7 + 256 * (l.val + 4 * (tr.val + 2 ^ 37 * (i + 1024 * (k - 1 + 32 * (salt + 128 * 0)))) +
      2 ^ 96 * (a.toNat + 2 ^ 129 * (b.toNat + 2 ^ 129 * (0 : Node).toNat)))) / (256 * 4 * 2 ^ 37 * 1024) % 32 = k - 1 := by omega
  rw [h1, h2, h3, h4, h5]
  simp only [true_and, and_comm]

theorem isNodeTag7_wordBlock (l : Fin 4) (tr : Fin (treeCount l.val))
    (k' i' : Nat) (p : Pos) (l' ctr : Nat) (ab : Node × Node) :
    isNodeTag7 l tr k' i' (asQuery (HT.wordBlock p l' ctr ab)) = false := by
  unfold isNodeTag7 HT.wordBlock HT.block asQuery
  have h8 : (BitVec.ofNat 512 (8 + 256 * (l' + 4 * (HT.tree p l' + 2 ^ 37 * (HT.leaf p l' +
      1024 * (0 + 32 * (0 + 128 * (if l' = 0 then ctr else 0))))) +
      2 ^ 96 * (ab.1.toNat + 2 ^ 129 * (ab.2.toNat + 2 ^ 129 * (0 : Node).toNat))))).toNat % 256 = 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ 512 by decide)]
    omega
  dsimp only; rw [h8]; exact decide_eq_false (fun h => by omega)

/-- Computable verifier of all structural bounds on `treeShape l` (`decide +kernel`). -/
def checkTree (l : Nat) : Tr → Nat → Nat → Bool
  | .tip r, k, i =>
      decide (1 ≤ k ∧ k < ht l ∧ i < 1024 ∧ r ≤ 128 ∧
        (k - 1 = 0 ∨ (k - 1 = 1 ∧ deep l / 2 ≤ 2 * i)))
  | .join b _ tl tr, k, i =>
      decide (2 ≤ k ∧ k ≤ ht l ∧ i < 1024 ∧ (k = ht l → i = 0) ∧
        ((k < ht l ∨ l < 3) → b ≤ 9) ∧ b ≤ 19) &&
      checkTree l tl (k - 1) (2 * i) &&
      checkTree l tr (k - 1) (2 * i + 1)

theorem checkTree_ok :
    ∀ l : Fin 4, checkTree l.val (treeShape l.val) (ht l.val) 0 = true := by
  intro l; fin_cases l <;> (unfold treeShape; decide +kernel)

def mkAct (l : Fin 4) (tr : Fin (treeCount l.val)) (k0 i0 : Nat) (SL SR : NodeShift) :
    Query → Answer → Answer :=
  fun q a =>
    if isNodeTag7 l tr (k0 - 1) (2 * i0) q then SL.φ a
    else if isNodeTag7 l tr (k0 - 1) (2 * i0 + 1) q then SR.φ a
    else a

/-! ### 7. Generic Double-Counting Lemma on `unif Ssub` -/

theorem double_count_unif {α ι : Type} [Finite α] [Fintype ι] (hι_pos : 0 < Fintype.card ι)
    (Ssub : α → Prop) (hS : ∃ x, Ssub x) (Hit : α → Prop)
    (act actInv : ι → α → α)
    (hleft : ∀ g x, actInv g (act g x) = x)
    (hright : ∀ g x, act g (actInv g x) = x)
    (hS_act : ∀ g x, Ssub x → Ssub (act g x))
    (hS_inv : ∀ g x, Ssub x → Ssub (actInv g x))
    (B : Nat) (hB : ∀ x, Ssub x → Nat.card {g : ι // Hit (act g x)} ≤ B) :
    Pr[Hit | unif Ssub hS] ≤ (B : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞) := by
  classical
  let _ := Fintype.ofFinite α
  have hcard_g : ∀ g : ι,
      Nat.card {x : α // Ssub x ∧ Hit x} =
        (Finset.univ.filter fun x : {x : α // Ssub x} => Hit (act g x.1)).card := by
    intro g
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨actInv g x.1, hS_inv g x.1 x.2.1⟩, by rw [hright]; exact x.2.2⟩
        invFun := fun y => ⟨act g y.1.1, hS_act g y.1.1 y.1.2, y.2⟩
        left_inv := fun x => Subtype.ext (hright g x.1)
        right_inv := fun y => Subtype.ext (Subtype.ext (hleft g y.1.1)) }
  have hsum : Fintype.card ι * Nat.card {x : α // Ssub x ∧ Hit x} ≤
      Nat.card {x : α // Ssub x} * B := by
    calc Fintype.card ι * Nat.card {x : α // Ssub x ∧ Hit x}
        = ∑ _g : ι, Nat.card {x : α // Ssub x ∧ Hit x} := by simp
      _ = ∑ g : ι, (Finset.univ.filter fun x : {x : α // Ssub x} => Hit (act g x.1)).card :=
          Finset.sum_congr rfl fun g _ => hcard_g g
      _ = ∑ g : ι, ∑ x : {x : α // Ssub x}, if Hit (act g x.1) then 1 else 0 := by
          refine Finset.sum_congr rfl fun g _ => by simp [Finset.sum_boole]
      _ = ∑ x : {x : α // Ssub x}, ∑ g : ι, if Hit (act g x.1) then 1 else 0 := Finset.sum_comm
      _ = ∑ x : {x : α // Ssub x}, Nat.card {g : ι // Hit (act g x.1)} := by
          refine Finset.sum_congr rfl fun x _ => by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp [Finset.sum_boole]
      _ ≤ ∑ _x : {x : α // Ssub x}, B := Finset.sum_le_sum fun x _ => hB x.1 x.2
      _ = Nat.card {x : α // Ssub x} * B := by
          simp [Nat.card_eq_fintype_card]
  rw [prob_unif]
  have hSpos : 0 < Nat.card {x : α // Ssub x} := by
    have : Nonempty {x : α // Ssub x} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
    exact Nat.card_pos
  have hSne : (Nat.card {x : α // Ssub x} : ℝ≥0∞) ≠ 0 := by positivity
  have hιne : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by positivity
  rw [ENNReal.div_le_iff_le_mul (Or.inl hSne) (Or.inl (ENNReal.natCast_ne_top _)),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hιne) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm (Nat.card {x : α // Ssub x ∧ Hit x} : ℝ≥0∞), mul_comm (B : ℝ≥0∞),
    ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr hsum

theorem wordBlock_eq_of_tree_eq {l : Fin 4} (hl : l.val < 3) {tr : Fin (treeCount l.val)}
    {p : Pos} (htr : HT.tree p l.val = tr.val) (ab : Node × Node) :
    HT.wordBlock p (l.val + 1) 0 ab = HT.wordBlock (posOf l tr ⟨0, N_pos l⟩) (l.val + 1) 0 ab := by
  let p0 := posOf l tr ⟨0, N_pos l⟩
  have htr0 : HT.tree p0 l.val = tr.val := tree_posOf l tr ⟨0, N_pos l⟩
  have heq : HT.tree p l.val = HT.tree p0 l.val := htr.trans htr0.symm
  have hup1 := tree_up_eq p l.val hl
  have hup2 := tree_up_eq p0 l.val hl
  have hN := N_pos ⟨l.val + 1, by omega⟩
  have hl1 := leaf_lt_N p ⟨l.val + 1, by omega⟩
  have hl2 := leaf_lt_N p0 ⟨l.val + 1, by omega⟩
  have hdiv : HT.tree p (l.val + 1) = HT.tree p0 (l.val + 1) := by
    have := congrArg (· / N (l.val + 1)) (hup1.symm.trans (heq.trans hup2))
    rwa [Nat.mul_comm _ (N _), Nat.mul_add_div hN, Nat.div_eq_of_lt hl1, Nat.add_zero,
         Nat.mul_comm _ (N _), Nat.mul_add_div hN, Nat.div_eq_of_lt hl2, Nat.add_zero] at this
  have hmod : HT.leaf p (l.val + 1) = HT.leaf p0 (l.val + 1) := by
    have := congrArg (· % N (l.val + 1)) (hup1.symm.trans (heq.trans hup2))
    rwa [Nat.mul_comm _ (N _), Nat.mul_add_mod, Nat.mod_eq_of_lt hl1,
         Nat.mul_comm _ (N _), Nat.mul_add_mod, Nat.mod_eq_of_lt hl2] at this
  unfold HT.wordBlock
  rw [hdiv, hmod]

theorem ask_inj_ab {l : Fin 4} {tr : Fin (treeCount l.val)} {leaves : List Node}
    {k0 i0 : Nat} (hk0 : 2 ≤ k0) (hk0_le : k0 ≤ ht l.val) (hi0_lt : i0 < 1024)
    (hi0_top : k0 = ht l.val → i0 = 0) {a1 b1 a2 b2 : Node} :
    let p0 := posOf l tr ⟨0, N_pos l⟩
    let c := if l.val < 3 then up (context p0 l.val leaves) p0 l.val else context p0 l.val leaves
    c.ask k0 i0 0 a1 b1 = c.ask k0 i0 0 a2 b2 → a1 = a2 ∧ b1 = b2 := by
  intro p0 c heq
  have htr_p0 : HT.tree p0 l.val = tr.val := tree_posOf l tr ⟨0, N_pos l⟩
  have hht_le : ht l.val ≤ 32 := by fin_cases l <;> decide
  have hblock_ab : ∀ tag ll tt ii cc ss ct (x1 y1 x2 y2 : Node),
      tag < 256 → ll < 4 → tt < 2 ^ 37 → ii < 1024 → cc < 32 → ss < 128 → ct < 2 ^ 24 →
      asQuery (HT.block tag ll tt ii cc ss ct x1 y1 0) = asQuery (HT.block tag ll tt ii cc ss ct x2 y2 0) →
      x1 = x2 ∧ y1 = y2 := by
    intro tag ll tt ii cc ss ct x1 y1 x2 y2 ht' hl' htt hii hc hs hct eq
    have hb := congrArg BitVec.toNat (eq_of_heq (Sigma.mk.inj eq).2)
    simp only [HT.block, BitVec.toNat_ofNat] at hb
    have := x1.isLt; have := y1.isLt; have := x2.isLt; have := y2.isLt
    have h1 : tag + 256 * (ll + 4 * (tt + 2 ^ 37 * (ii + 1024 * (cc + 32 * (ss + 128 * ct)))) +
        2 ^ 96 * (x1.toNat + 2 ^ 129 * (y1.toNat + 2 ^ 129 * (0 : Node).toNat))) < 2 ^ 512 := by omega
    have h2 : tag + 256 * (ll + 4 * (tt + 2 ^ 37 * (ii + 1024 * (cc + 32 * (ss + 128 * ct)))) +
        2 ^ 96 * (x2.toNat + 2 ^ 129 * (y2.toNat + 2 ^ 129 * (0 : Node).toNat))) < 2 ^ 512 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hb
    exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩
  by_cases hk0t : k0 = ht l.val
  · have hi00 : i0 = 0 := hi0_top hk0t
    rw [hk0t, hi00] at heq
    dsimp only [c] at heq; split_ifs at heq with hl3
    · simp only [up, if_true] at heq
      have hl1 : l.val + 1 < 4 := by omega
      have htt := lt_trans (tree_lt_treeCount p0 ⟨l.val + 1, hl1⟩) (treeCount_lt_2p37 ⟨l.val + 1, hl1⟩)
      have hii : HT.leaf p0 (l.val + 1) < 1024 :=
        lt_of_lt_of_le (leaf_lt_N p0 ⟨l.val + 1, hl1⟩) (N_le_1024 ⟨l.val + 1, hl1⟩)
      exact hblock_ab 8 (l.val + 1) _ _ 0 0 (if l.val + 1 = 0 then 0 else 0) a1 b1 a2 b2
        (by decide) hl1 htt hii (by decide) (by decide) (by split_ifs <;> decide) heq
    · simp only [context, htr_p0] at heq
      exact hblock_ab 7 l.val tr.val 0 (ht l.val - 1) 0 0 a1 b1 a2 b2
        (by decide) l.isLt (lt_trans tr.isLt (treeCount_lt_2p37 l)) (by decide) (by omega)
        (by decide) (by decide) heq
  · have hlt : k0 < ht l.val := by omega
    have hc : ∀ x y, c.ask k0 i0 0 x y = asQuery (HT.parent l.val tr.val i0 (k0 - 1) 0 (x, y)) := by
      intro x y; dsimp only [c]; split_ifs
      · simp only [up, if_neg (Nat.ne_of_lt hlt), context, htr_p0]
      · simp only [context, htr_p0]
    rw [hc, hc] at heq
    exact hblock_ab 7 l.val tr.val i0 (k0 - 1) 0 0 a1 b1 a2 b2
      (by decide) l.isLt (lt_trans tr.isLt (treeCount_lt_2p37 l)) hi0_lt (by omega)
      (by decide) (by decide) heq


end

#print axioms shift111_agree
#print axioms shift111_inj
#print axioms rotTop_agree
#print axioms rotTop_topStrip
#print axioms rotTop_inj
#print axioms checkTree_ok
#print axioms double_count_unif

end ShrincsGolfCandidate.Match.Tapered.Comparison
