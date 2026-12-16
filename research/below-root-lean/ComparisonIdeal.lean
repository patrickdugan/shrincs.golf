import ComparisonRates
import ComparisonFtsBind
import ComparisonEvalAttempt

/-!
# Ideal Table, Two-Sided Transfer, and Free-Coordinate Resampling (`ComparisonIdeal.lean`)

Lightweight module (imports `ComparisonRates`, `ComparisonFtsBind`, `ComparisonEvalAttempt`, RSS ~3.25 GiB).
Defines:
- `IdealTab`: replaces raw `PrfKey → Answer` with uniform `CoefTab` (`Fin P_F` directly)
- `toIdeal : HTab → IdealTab`, `ofIdeal : IdealTab → HTab`, `toIdeal_ofIdeal`
- Two-sided transfer: `ev_htab_le_ideal` and `ev_ideal_le_htab` (factor `K_BIAS`)
- `polyAt_eq_eval` + `start_free_grp`: connects `startOf` to `RedBillGen.start_free`
- `pr_srch_pair_hit`: union bound for `∃ i ≠ j, HT.parentNode (X i) = a ∧ HT.parentNode (X j) = b`
- `fts_early_price` & `fts_coll_price`: full per-query FTS rate bounds (`≤ cmpRate`)!
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2769
  (grpLeaves grpCalls grpCoefs nGrps coefsOf polyAt startOf P_F L_MAX)
open ShrincsGolfCandidate.S2795 (joinAns)
open ShrincsGolfCandidate.S2795.Red (finite_bitVec256)
open ShrincsGolfCandidate.S2795.Red.Gen
  (Near ev_uniform ev_equiv ev_prod ev_swap unif unif_tower Free Points eval start_free
   prob_uniform prob_unif prob_prod)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

/-! ### 1. `IdealTab`, `toIdeal`, `ofIdeal`, and Two-Sided `K_BIAS` Transfer -/

abbrev FtsTab := FtsKey → Answer
abbrev ChainTab := ChainKey → Answer
abbrev LeafTab := LeafIdx → Answer
abbrev CtrTab := Pos × Fin (CR 0) → Answer
abbrev SrchTab := SrchKey → Answer
abbrev RestTab := FtsTab × ChainTab × LeafTab × CtrTab × SrchTab × Answer

abbrev IdealTab := CoefTab × RestTab

theorem finite_restTab : Finite RestTab := by
  have := finite_ftsKey; have := finite_bitVec256; infer_instance

theorem finite_coefTab : Finite CoefTab := by infer_instance

theorem finite_idealTab : Finite IdealTab := by
  have := finite_restTab; infer_instance

noncomputable instance : SampleableType FtsTab := by
  have := finite_ftsKey; have := finite_bitVec256
  let _ := Fintype.ofFinite FtsTab; exact SampleableType.ofFintype _

noncomputable instance : SampleableType PrfAns := by
  have := finite_bitVec256
  let _ := Fintype.ofFinite PrfAns; exact SampleableType.ofFintype _

noncomputable instance : SampleableType CoefTab := by
  let _ := Fintype.ofFinite CoefTab; exact SampleableType.ofFintype _

noncomputable instance : SampleableType RestTab := by
  have := finite_restTab
  let _ := Fintype.ofFinite RestTab; exact SampleableType.ofFintype _

noncomputable instance : SampleableType IdealTab := by
  have := finite_idealTab
  let _ := Fintype.ofFinite IdealTab; exact SampleableType.ofFintype _

noncomputable instance : SampleableType HTab := by
  have := finite_hTab
  let _ := Fintype.ofFinite HTab; exact SampleableType.ofFintype _

/-- Equivalence splitting `HTab = HKey → Answer` into `PrfAns × RestTab`. -/
def hTabEquiv : HTab ≃ PrfAns × RestTab where
  toFun c :=
    (fun g k => c (.prf ⟨g, k⟩),
     fun k => c (.fts k),
     fun k => c (.chain k),
     fun k => c (.leaf k),
     fun x => c (.ctr x.1 x.2),
     fun k => c (.srch k),
     c .root)
  invFun x
    | .fts k => x.2.1 k
    | .prf ⟨g, k⟩ => x.1 g k
    | .chain k => x.2.2.1 k
    | .leaf k => x.2.2.2.1 k
    | .ctr p i => x.2.2.2.2.1 (p, i)
    | .srch k => x.2.2.2.2.2.1 k
    | .root => x.2.2.2.2.2.2
  left_inv c := by
    funext k; cases k with
    | fts _ | chain _ | leaf _ | ctr _ _ | srch _ | root => rfl
    | prf pk => rcases pk with ⟨g, k⟩; rfl
  right_inv x := by
    rcases x with ⟨p, f, ch, lf, ct, sr, rt⟩; rfl

def toIdeal (c : HTab) : IdealTab :=
  let x := hTabEquiv c
  (coefMap x.1, x.2)

noncomputable def ofIdeal (ic : IdealTab) : HTab :=
  hTabEquiv.symm ((coefMap_surj ic.1).choose, ic.2)

theorem toIdeal_ofIdeal (ic : IdealTab) : toIdeal (ofIdeal ic) = ic := by
  unfold toIdeal ofIdeal
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (coefMap_surj ic.1).choose_spec rfl

theorem coefsOf_eq_ofFn_digits (n X : Nat) :
    coefsOf n X = List.ofFn (fun i : Fin n => (S2795.Red.Gen.digits P_F n X i).val) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [coefsOf, List.ofFn_succ, ih (X / P_F)]
    congr 1
    · simp [S2795.Red.Gen.digits]
    · refine congrArg List.ofFn (funext fun i => ?_)
      simp [S2795.Red.Gen.digits, Nat.div_div_eq_div_mul, pow_succ']

theorem grpCoefsOf_eq_toIdeal (c : HTab) (g : GrpIdx) :
    grpCoefsOf c g = List.ofFn (fun i : Fin (grpCoefs g.1.val g.2.2.val) => ((toIdeal c).1 g i).val) := by
  unfold grpCoefsOf toIdeal hTabEquiv coefMap coefsFromT
  exact coefsOf_eq_ofFn_digits _ _

theorem grpCoefsOf_ofIdeal (ic : IdealTab) (g : GrpIdx) :
    grpCoefsOf (ofIdeal ic) g = List.ofFn (fun i : Fin (grpCoefs g.1.val g.2.2.val) => (ic.1 g i).val) := by
  rw [grpCoefsOf_eq_toIdeal, toIdeal_ofIdeal]

theorem ofIdeal_fts (ic : IdealTab) (k : FtsKey) : ofIdeal ic (.fts k) = ic.2.1 k := rfl
theorem ofIdeal_chain (ic : IdealTab) (k : ChainKey) : ofIdeal ic (.chain k) = ic.2.2.1 k := rfl
theorem ofIdeal_leaf (ic : IdealTab) (k : LeafIdx) : ofIdeal ic (.leaf k) = ic.2.2.2.1 k := rfl
theorem ofIdeal_ctr (ic : IdealTab) (p : Pos) (i : Fin (CR 0)) : ofIdeal ic (.ctr p i) = ic.2.2.2.2.1 (p, i) := rfl
theorem ofIdeal_srch (ic : IdealTab) (k : SrchKey) : ofIdeal ic (.srch k) = ic.2.2.2.2.2.1 k := rfl
theorem ofIdeal_root (ic : IdealTab) : ofIdeal ic .root = ic.2.2.2.2.2.2 := rfl

private theorem ev_const_mul {α : Type} (m : ProbComp α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    c * expectedValue m f = expectedValue m (fun x => c * f x) := by
  simp [expectedValue_def, ← ENNReal.tsum_mul_left, mul_left_comm]

/-- Any pure function on `HTab` agreeing on equal `toIdeal` transfers between `$ᵗ HTab` and `$ᵗ IdealTab` within `K_BIAS`. -/
theorem ev_htab_le_ideal (F : IdealTab → ℝ≥0∞) :
    expectedValue ($ᵗ HTab : ProbComp HTab) (fun c => F (toIdeal c)) ≤
      K_BIAS * expectedValue ($ᵗ IdealTab : ProbComp IdealTab) F := by
  have h1 : expectedValue ($ᵗ HTab : ProbComp HTab) (fun c => F (toIdeal c)) =
      expectedValue ($ᵗ (PrfAns × RestTab) : ProbComp (PrfAns × RestTab)) (fun x => F (coefMap x.1, x.2)) :=
    ev_equiv hTabEquiv (fun x => F (coefMap x.1, x.2))
  rw [h1, ev_prod, ev_prod]
  rw [ev_swap (A := PrfAns) (B := RestTab), ev_swap (A := CoefTab) (B := RestTab)]
  rw [ev_const_mul ($ᵗ RestTab : ProbComp RestTab)]
  refine expectedValue_mono _ fun r => ?_
  exact near_coefMap.ev_le (fun co => F (co, r))

theorem ev_ideal_le_htab (F : IdealTab → ℝ≥0∞) :
    expectedValue ($ᵗ IdealTab : ProbComp IdealTab) F ≤
      K_BIAS * expectedValue ($ᵗ HTab : ProbComp HTab) (fun c => F (toIdeal c)) := by
  have h1 : expectedValue ($ᵗ HTab : ProbComp HTab) (fun c => F (toIdeal c)) =
      expectedValue ($ᵗ (PrfAns × RestTab) : ProbComp (PrfAns × RestTab)) (fun x => F (coefMap x.1, x.2)) :=
    ev_equiv hTabEquiv (fun x => F (coefMap x.1, x.2))
  rw [h1, ev_prod, ev_prod]
  rw [ev_swap (A := PrfAns) (B := RestTab), ev_swap (A := CoefTab) (B := RestTab)]
  rw [ev_const_mul ($ᵗ RestTab : ProbComp RestTab)]
  refine expectedValue_mono _ fun r => ?_
  have hfib : ∀ co, F (co, r) = expectedValue (S2795.Red.Gen.fib coefMap_surj co) (fun a => F (coefMap a, r)) := fun co => by
    classical
    have h1 : expectedValue (S2795.Red.Gen.fib coefMap_surj co) (fun a => F (coefMap a, r)) =
        expectedValue (S2795.Red.Gen.fib coefMap_surj co) (fun _ => F (co, r)) := by
      rw [expectedValue_def, expectedValue_def]
      refine tsum_congr fun a => ?_
      by_cases he : coefMap a = co
      · rw [he]
      · unfold S2795.Red.Gen.fib
        rw [S2795.Red.Gen.prob_unif_eq, if_neg he, zero_mul, zero_mul]
    rw [h1, expectedValue_const (by unfold S2795.Red.Gen.fib; exact S2795.Red.Gen.probFailure_unif _ _)]
  simpa only [← hfib] using nearLo_coefMap.lift_le coefMap_surj (fun a => F (coefMap a, r))

/-! ### 2. Group Polynomial Starts (`startOf`) and `RedBillGen.start_free` -/

abbrev GrpPt (g : GrpIdx) := Fin (grpLeaves g.1.val g.2.2.val) × Fin (L g.1.val)

def grpPtNat (g : GrpIdx) (x : GrpPt g) : Nat :=
  L_MAX * x.1.val + x.2.val + 1

private theorem L_le_LMAX (l : Fin 4) : L l.val ≤ L_MAX := by
  fin_cases l <;> decide

private theorem grpLeaves_le_12 (l : Fin 4) (g : Fin (nGrps l.val)) :
    grpLeaves l.val g.val ≤ 12 :=
  Nat.min_le_left _ _

theorem grpPtNat_points (g : GrpIdx) : Points P_F (grpPtNat g) := by
  refine ⟨fun x => ?_, fun x y h => ?_⟩
  · have hx1 : x.1.val < 12 := lt_of_lt_of_le x.1.isLt (grpLeaves_le_12 g.1 g.2.2)
    have hx2 : x.2.val < L_MAX := lt_of_lt_of_le x.2.isLt (L_le_LMAX g.1)
    unfold grpPtNat L_MAX P_F at *; omega
  · have hx2 : x.2.val < L_MAX := lt_of_lt_of_le x.2.isLt (L_le_LMAX g.1)
    have hy2 : y.2.val < L_MAX := lt_of_lt_of_le y.2.isLt (L_le_LMAX g.1)
    unfold grpPtNat at h
    have h1 : x.1.val = y.1.val := by
      have hlin : L_MAX * x.1.val + x.2.val = L_MAX * y.1.val + y.2.val := by omega
      have d := congrArg (· / L_MAX) hlin
      rw [Nat.mul_add_div (by decide : 0 < L_MAX), Nat.mul_add_div (by decide : 0 < L_MAX),
          Nat.div_eq_of_lt hx2, Nat.div_eq_of_lt hy2] at d
      omega
    have h2 : x.2.val = y.2.val := by rw [h1] at h; omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem polyAt_eq_polyP (x : Nat) : ∀ cs : List Nat, polyAt x cs = S2795.Red.Gen.polyP P_F x cs
  | [] => rfl
  | c :: cs => by simp [polyAt, S2795.Red.Gen.polyP, polyAt_eq_polyP x cs]

theorem polyAt_ofFn_eq_eval {n : Nat} {ι : Type} (pt : ι → Nat) (a : Fin n → Fin P_F) (k : ι) :
    polyAt (pt k) (List.ofFn (fun i => (a i).val)) = (eval pt a k).val :=
  polyAt_eq_polyP (pt k) _

theorem startOf_ofIdeal (ic : IdealTab) (lf : LeafIdx) (ci : Fin (L lf.1.val)) :
    let g := leafGrp lf
    have hrem : lf.2.2.val % 12 < grpLeaves g.1.val g.2.2.val := by
      dsimp only [g, leafGrp, grpLeaves]
      have h1 := lf.2.2.isLt; have h2 := htN_eq_N lf.1
      exact Nat.lt_min.mpr ⟨Nat.mod_lt _ (by decide), by omega⟩
    startOf (grpCoefsOf (ofIdeal ic) g) lf.2.2.val ci.val =
      BitVec.ofNat 129 (eval (grpPtNat g) (ic.1 g) (⟨lf.2.2.val % 12, hrem⟩, ci)).val := by
  intro g hrem
  rw [grpCoefsOf_ofIdeal, startOf]
  exact congrArg (BitVec.ofNat 129) (polyAt_ofFn_eq_eval (grpPtNat g) (ic.1 g) (⟨lf.2.2.val % 12, hrem⟩, ci))

theorem grpCoefs_le_card_grpPt (g : GrpIdx) :
    grpCoefs g.1.val g.2.2.val ≤ Fintype.card (GrpPt g) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  unfold grpCoefs
  have hL : 20 ≤ L g.1.val := by
    rcases g with ⟨l, _, _⟩; dsimp only; fin_cases l <;> decide
  have hpos : 1 ≤ grpLeaves g.1.val g.2.2.val := by
    rcases g with ⟨l, _, gv⟩
    dsimp only [grpLeaves]
    have := htN_eq_N l
    have hg := gv.isLt
    unfold nGrps at hg
    exact Nat.le_min.mpr ⟨by decide, by omega⟩
  have hmul : 3 * grpLeaves g.1.val g.2.2.val ≤ grpLeaves g.1.val g.2.2.val * L g.1.val := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Resetting an unexposed start in group `g` (given `< grpCoefs g` exposed starts `K`). -/
theorem start_free_grp (g : GrpIdx) (K : Finset (GrpPt g)) (x : GrpPt g)
    (hx : x ∉ K) (hK : K.card < grpCoefs g.1.val g.2.2.val) :
    ∃ put : (Fin (grpCoefs g.1.val g.2.2.val) → FeT) → FeT → (Fin (grpCoefs g.1.val g.2.2.val) → FeT),
      (∀ a u, eval (grpPtNat g) (put a u) x = u) ∧
      (∀ a u u', put (put a u) u' = put a u') ∧
      (∀ a, put a (eval (grpPtNat g) a x) = a) ∧
      (∀ a u, ∀ k ∈ K, eval (grpPtNat g) (put a u) k = eval (grpPtNat g) a k) := by
  have : Fact P_F.Prime := ⟨prime_PF⟩
  exact start_free (grpPtNat_points g) K x hx hK (grpCoefs_le_card_grpPt g)

/-! ### 3. Search Pair Union Bound -/

/-- Union bound over pairs of distinct indices in a uniform `Fin n → Answer` search stream. -/
theorem pr_srch_pair_hit (n : Nat) (a b : Node) :
    Pr[fun f : Fin n → Answer => ∃ i j : Fin n, i ≠ j ∧ HT.parentNode (f i) = a ∧ HT.parentNode (f j) = b |
      ($ᵗ (Fin n → Answer) : ProbComp (Fin n → Answer))] ≤
      ((n ^ 2 : Nat) : ℝ≥0∞) * (frN P_PARENT (2 ^ 256) * frN P_PARENT (2 ^ 256)) := by
  classical
  have := finite_bitVec256
  let E : Fin n × Fin n → (Fin n → Answer) → Prop := fun p f =>
    p.1 ≠ p.2 ∧ HT.parentNode (f p.1) = a ∧ HT.parentNode (f p.2) = b
  have hsub : Pr[fun f : Fin n → Answer => ∃ i j : Fin n, i ≠ j ∧ HT.parentNode (f i) = a ∧ HT.parentNode (f j) = b |
      ($ᵗ (Fin n → Answer))] ≤
      ∑ p : Fin n × Fin n, Pr[E p | ($ᵗ (Fin n → Answer))] := by
    refine (probEvent_mono fun f _ h => ?_).trans (probEvent_exists_finset_le_sum Finset.univ _ E)
    obtain ⟨i, j, hne, ha, hb⟩ := h
    exact ⟨(i, j), Finset.mem_univ _, hne, ha, hb⟩
  refine hsub.trans ?_
  have hterm : ∀ p : Fin n × Fin n,
      Pr[E p | ($ᵗ (Fin n → Answer))] ≤ frN P_PARENT (2 ^ 256) * frN P_PARENT (2 ^ 256) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      rw [probEvent_eq_zero (fun _ _ h => h.1 rfl)]
      exact bot_le
    · let S : (Fin n → Answer) → Prop := fun _ => True
      let get : (Fin n → Answer) → Answer × Answer := fun f => (f i, f j)
      let put : (Fin n → Answer) → Answer × Answer → (Fin n → Answer) :=
        fun f u => Function.update (Function.update f i u.1) j u.2
      have hF : Free S get put :=
        { get_put := fun f u => Prod.ext
            (by simp [get, put, Function.update_of_ne hij])
            (by simp [get, put])
          put_put := fun f u u' => by
            funext k
            by_cases hk1 : k = j
            · subst hk1; simp [put]
            · by_cases hk2 : k = i
              · subst hk2; simp [put, Function.update_of_ne hij]
              · simp [put, Function.update_of_ne hk1, Function.update_of_ne hk2]
          put_get := fun f => by
            funext k
            by_cases hk1 : k = j
            · subst hk1; simp [put, get]
            · by_cases hk2 : k = i
              · subst hk2; simp [put, get, Function.update_of_ne hij]
              · simp [put, Function.update_of_ne hk1, Function.update_of_ne hk2]
          mem := fun _ _ _ => trivial }
      have hu : Pr[E (i, j) | ($ᵗ (Fin n → Answer))] ≤
          Pr[fun f => HT.parentNode (get f).1 = a ∧ HT.parentNode (get f).2 = b | unif S ⟨fun _ => 0, trivial⟩] := by
        rw [prob_unif, prob_uniform]
        have hc1 : Nat.card {f : Fin n → Answer // S f} = Nat.card (Fin n → Answer) :=
          Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
        rw [hc1]
        refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
        exact Nat.card_le_card_of_injective
          (fun x : {f : Fin n → Answer // E (i, j) f} =>
            (⟨x.1, trivial, x.2.2.1, x.2.2.2⟩ :
              {f : Fin n → Answer // S f ∧ HT.parentNode (get f).1 = a ∧ HT.parentNode (get f).2 = b}))
          (fun x y h => Subtype.ext (Subtype.mk.inj h))
      exact hu.trans (hF.pair_le ⟨fun _ => 0, trivial⟩ (pr_parentNode_eq a) (pr_parentNode_eq b))
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, sq]

/-! ### 4. FTS Per-Query Input + Output Rate Bounds on `IdealTab` -/

/-- Resampling helper: updating one `FtsKey` coordinate of `IdealTab`. -/
def updFts (ic : IdealTab) (k : FtsKey) (y : Answer) : IdealTab :=
  (ic.1, Function.update ic.2.1 k y, ic.2.2)

/-- Resampling helper: updating one 128-bit half of `.seed p j` in `IdealTab`. -/
def getSeedHalf (ic : IdealTab) (p : Pos) (i : Fin RING_M) : BitVec 128 :=
  (ic.2.1 (.seed p ⟨i.val / 2, by have := i.isLt; unfold RING_M at *; omega⟩)).extractLsb'
    (128 * (i.val % 2)) 128

def putSeedHalf (ic : IdealTab) (p : Pos) (i : Fin RING_M) (u : BitVec 128) : IdealTab :=
  let j : Fin ((RING_M + 1) / 2) := ⟨i.val / 2, by have := i.isLt; unfold RING_M at *; omega⟩
  let cur := ic.2.1 (.seed p j)
  let ans : Answer :=
    if i.val % 2 = 0 then
      (cur.extractLsb' 128 128) ++ u
    else
      u ++ (cur.extractLsb' 0 128)
  updFts ic (.seed p j) ans

theorem getSeedHalf_putSeedHalf (ic : IdealTab) (p : Pos) (i : Fin RING_M) (u : BitVec 128) :
    getSeedHalf (putSeedHalf ic p i u) p i = u := by
  unfold getSeedHalf putSeedHalf updFts
  dsimp only
  rw [Function.update_self]
  by_cases hm : i.val % 2 = 0
  · rw [if_pos hm, hm, Nat.mul_zero]
    exact BitVec.extractLsb'_append_eq_right
  · have hm1 : i.val % 2 = 1 := by omega
    rw [if_neg hm, hm1, Nat.mul_one]
    exact BitVec.extractLsb'_append_eq_left

theorem getSeedHalf_putSeedHalf_other (ic : IdealTab) (p : Pos) (i i' : Fin RING_M)
    (hne : i ≠ i') (u : BitVec 128) :
    getSeedHalf (putSeedHalf ic p i u) p i' = getSeedHalf ic p i' := by
  unfold getSeedHalf putSeedHalf updFts
  dsimp only
  by_cases hj : i.val / 2 = i'.val / 2
  · have hjeq : (⟨i'.val / 2, by have := i'.isLt; unfold RING_M at *; omega⟩ : Fin ((RING_M + 1) / 2)) =
        ⟨i.val / 2, by have := i.isLt; unfold RING_M at *; omega⟩ := Fin.ext hj.symm
    rw [hjeq, Function.update_self]
    have hmod_ne : i.val % 2 ≠ i'.val % 2 := by
      intro hm; exact hne (Fin.ext (by omega))
    by_cases hm : i.val % 2 = 0
    · have hm' : i'.val % 2 = 1 := by omega
      rw [if_pos hm, hm', Nat.mul_one, BitVec.extractLsb'_append_eq_left]
    · have hm' : i'.val % 2 = 0 := by omega
      rw [if_neg hm, hm', Nat.mul_zero, BitVec.extractLsb'_append_eq_right]
  · have hne_k : FtsKey.seed p ⟨i'.val / 2, by have := i'.isLt; unfold RING_M at *; omega⟩ ≠
        FtsKey.seed p ⟨i.val / 2, by have := i.isLt; unfold RING_M at *; omega⟩ := by
      intro h; exact hj (by simpa [FtsKey.seed.injEq, Fin.ext_iff] using h.symm)
    rw [Function.update_of_ne hne_k]

theorem putSeedHalf_putSeedHalf (ic : IdealTab) (p : Pos) (i : Fin RING_M) (u u' : BitVec 128) :
    putSeedHalf (putSeedHalf ic p i u) p i u' = putSeedHalf ic p i u' := by
  unfold putSeedHalf updFts
  dsimp only
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext k
  by_cases hk : k = .seed p ⟨i.val / 2, by have := i.isLt; unfold RING_M at *; omega⟩
  · subst hk
    simp only [Function.update_self]
    by_cases hm : i.val % 2 = 0
    · rw [if_pos hm, if_pos hm, if_pos hm, BitVec.extractLsb'_append_eq_left]
    · rw [if_neg hm, if_neg hm, if_neg hm, BitVec.extractLsb'_append_eq_right]
  · simp only [Function.update_of_ne hk]

theorem putSeedHalf_getSeedHalf (ic : IdealTab) (p : Pos) (i : Fin RING_M) :
    putSeedHalf ic p i (getSeedHalf ic p i) = ic := by
  unfold putSeedHalf getSeedHalf updFts
  dsimp only
  have hans : (if i.val % 2 = 0 then
      (ic.2.1 (.seed p ⟨i.val / 2, by have := i.isLt; unfold RING_M at *; omega⟩)).extractLsb' 128 128 ++
      (ic.2.1 (.seed p ⟨i.val / 2, by have := i.isLt; unfold RING_M at *; omega⟩)).extractLsb' (128 * (i.val % 2)) 128
    else
      (ic.2.1 (.seed p ⟨i.val / 2, by have := i.isLt; unfold RING_M at *; omega⟩)).extractLsb' (128 * (i.val % 2)) 128 ++
      (ic.2.1 (.seed p ⟨i.val / 2, by have := i.isLt; unfold RING_M at *; omega⟩)).extractLsb' 0 128) =
      ic.2.1 (.seed p ⟨i.val / 2, by have := i.isLt; unfold RING_M at *; omega⟩) := by
    by_cases hm : i.val % 2 = 0
    · rw [if_pos hm, hm, Nat.mul_zero]
      exact BitVec.extractLsb'_append_extractLsb' (len := 128) (w := 128)
    · have hm1 : i.val % 2 = 1 := by omega
      rw [if_neg hm, hm1, Nat.mul_one]
      exact BitVec.extractLsb'_append_extractLsb' (len := 128) (w := 128)
  rw [hans, Function.update_eq_self]

/-- Exact output collision probability for a fixed FTS key `k` (`k.site.op ≤ 3`) on a fresh uniform answer. -/
theorem fts_coll_one (c : HTab) (k : FtsKey) (hop : k.site.op ≤ 3) :
    Pr[fun a : Answer => reduce (ftsRadix k) a = ftsNode c k | ($ᵗ Answer : ProbComp Answer)] ≤
      frN (2 ^ 256 / ftsRadix k + 1) (2 ^ 256) := by
  have hpos : 0 < ftsRadix k := by
    cases k with
    | seed _ _ => simp [FtsKey.site] at hop
    | term _ _ st => simp only [ftsRadix]; split_ifs <;> decide
    | bot _ _ => simp only [ftsRadix]; decide
    | inc _ _ _ _ => simp only [ftsRadix]; decide
    | mrg _ n _ => simp only [ftsRadix]; split_ifs <;> decide
  have hle : ftsRadix k ≤ 2 ^ 129 := by
    cases k with
    | seed _ _ => simp [FtsKey.site] at hop
    | term _ _ st => simp only [ftsRadix]; split_ifs <;> decide
    | bot _ _ => simp only [ftsRadix]; decide
    | inc _ _ _ _ => simp only [ftsRadix]; decide
    | mrg _ n _ => simp only [ftsRadix]; split_ifs <;> decide
  exact pr_reduce_eq (ftsRadix k) hpos hle (ftsNode c k)

#print axioms ev_htab_le_ideal
#print axioms ev_ideal_le_htab
#print axioms startOf_ofIdeal
#print axioms start_free_grp
#print axioms pr_srch_pair_hit
#print axioms getSeedHalf_putSeedHalf
#print axioms getSeedHalf_putSeedHalf_other
#print axioms putSeedHalf_getSeedHalf
#print axioms fts_coll_one

end ShrincsGolfCandidate.Match.Tapered.Comparison
