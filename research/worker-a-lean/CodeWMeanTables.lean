import ShrincsGolfCandidate.Match.Tapered.CodeWMeanTablesSeam1

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanTables
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Mean
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanChain
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanDP
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanKernel
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanSingleDom
open scoped BigOperators

set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

private theorem seamFactor_b2 (q ot ca cb o w sa : ℕ) (hle : ot + ca + cb + o + w + sa ≤ q)
    (ys_cb : Fin cb → Fin 3) (ys_sb : Fin (q - ot - ca - cb - o - w - sa) → Fin 4)
    (hsum : ot + ca + cb + o + w + sa + (q - ot - ca - cb - o - w - sa) = q) :
    let sb := q - ot - ca - cb - o - w - sa
    (∑ xs2 : Fin q → BlockOut, (∏ d : Fin q, b2Prob (seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb d) (xs2 d)) *
      (blockCovExact (fun d => (xs2 d).2) * ringMultiVal 6 (fun d => (xs2 d).1))) =
    b2ExactCounts q ot ca cb o w sa sb hsum := by
  intro sb
  let cs := seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb
  -- Split `Fin q` into active `T = ((Fin o ⊕ Fin ca) ⊕ Fin cb) ⊕ Fin ot` and deterministic `(w, sa, sb)`!
  let T := ((Fin o ⊕ Fin ca) ⊕ Fin cb) ⊕ Fin ot
  let Dset := (Fin w ⊕ Fin sa) ⊕ Fin sb
  let eT : T ≃ Fin (o + ca + cb + ot) :=
    ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr (Equiv.refl _) |>.trans finSumFinEquiv
  let eQ : T ⊕ Dset ≃ Fin q :=
    { toFun := fun x => match x with
        | Sum.inl (.inl (.inl (.inl i))) => ⟨ot + ca + cb + i.val, by omega⟩
        | Sum.inl (.inl (.inl (.inr i))) => ⟨ot + i.val, by omega⟩
        | Sum.inl (.inl (.inr i)) => ⟨ot + ca + i.val, by omega⟩
        | Sum.inl (.inr i) => ⟨i.val, by omega⟩
        | Sum.inr (.inl (.inl i)) => ⟨ot + ca + cb + o + i.val, by omega⟩
        | Sum.inr (.inl (.inr i)) => ⟨ot + ca + cb + o + w + i.val, by omega⟩
        | Sum.inr (.inr i) => ⟨ot + ca + cb + o + w + sa + i.val, by omega⟩
      invFun := fun j =>
        if h1 : j.val < ot then Sum.inl (.inr ⟨j.val, h1⟩)
        else if h2 : j.val < ot + ca then Sum.inl (.inl (.inl (.inr ⟨j.val - ot, by omega⟩)))
        else if h3 : j.val < ot + ca + cb then Sum.inl (.inl (.inr ⟨j.val - (ot + ca), by omega⟩))
        else if h4 : j.val < ot + ca + cb + o then Sum.inl (.inl (.inl (.inl ⟨j.val - (ot + ca + cb), by omega⟩)))
        else if h5 : j.val < ot + ca + cb + o + w then Sum.inr (.inl (.inl ⟨j.val - (ot + ca + cb + o), by omega⟩))
        else if h6 : j.val < ot + ca + cb + o + w + sa then Sum.inr (.inl (.inr ⟨j.val - (ot + ca + cb + o + w), by omega⟩))
        else Sum.inr (.inr ⟨j.val - (ot + ca + cb + o + w + sa), by omega⟩)
      left_inv := fun x => by
        rcases x with (((i | i) | i) | i) | ((i | i) | i)
        · simp [show ¬ (ot + ca + cb + i.val < ot) by omega,
            show ¬ (ot + ca + cb + i.val < ot + ca) by omega,
            show ¬ (ot + ca + cb + i.val < ot + ca + cb) by omega,
            show ot + ca + cb + i.val < ot + ca + cb + o by omega]
        · simp [show ¬ (ot + i.val < ot) by omega, show ot + i.val < ot + ca by omega]
        · simp [show ¬ (ot + ca + i.val < ot) by omega, show ¬ (ot + ca + i.val < ot + ca) by omega,
            show ot + ca + i.val < ot + ca + cb by omega]
        · simp [i.isLt]
        · simp [show ¬ (ot + ca + cb + o + i.val < ot) by omega,
            show ¬ (ot + ca + cb + o + i.val < ot + ca) by omega,
            show ¬ (ot + ca + cb + o + i.val < ot + ca + cb) by omega,
            show ¬ (ot + ca + cb + o + i.val < ot + ca + cb + o) by omega,
            show ot + ca + cb + o + i.val < ot + ca + cb + o + w by omega]
        · simp [show ¬ (ot + ca + cb + o + w + i.val < ot) by omega,
            show ¬ (ot + ca + cb + o + w + i.val < ot + ca) by omega,
            show ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb) by omega,
            show ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb + o) by omega,
            show ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb + o + w) by omega,
            show ot + ca + cb + o + w + i.val < ot + ca + cb + o + w + sa by omega]
        · simp [show ¬ (ot + ca + cb + o + w + sa + i.val < ot) by omega,
            show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca) by omega,
            show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb) by omega,
            show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o) by omega,
            show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o + w) by omega,
            show ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o + w + sa) by omega]
      right_inv := fun j => by
        by_cases h1 : j.val < ot
        · simp [h1]
        · by_cases h2 : j.val < ot + ca
          · simp [h1, h2]; ext; dsimp only; omega
          · by_cases h3 : j.val < ot + ca + cb
            · simp [h1, h2, h3]; ext; dsimp only; omega
            · by_cases h4 : j.val < ot + ca + cb + o
              · simp [h1, h2, h3, h4]; ext; dsimp only; omega
              · by_cases h5 : j.val < ot + ca + cb + o + w
                · simp [h1, h2, h3, h4, h5]; ext; dsimp only; omega
                · by_cases h6 : j.val < ot + ca + cb + o + w + sa
                  · simp [h1, h2, h3, h4, h5, h6]; ext; dsimp only; omega
                  · simp [h1, h2, h3, h4, h5, h6]; ext; dsimp only; omega }
  let eX : (T → BlockOut) × (Dset → BlockOut) ≃ (Fin q → BlockOut) :=
    { toFun := fun p d => Sum.elim p.1 p.2 (eQ.symm d)
      invFun := fun xs => (fun a => xs (eQ (Sum.inl a)), fun b => xs (eQ (Sum.inr b)))
      left_inv := fun ⟨_, _⟩ => by apply Prod.ext <;> funext x <;> simp
      right_inv := fun xs => by
        funext d; dsimp only
        cases h : eQ.symm d with
        | inl a => rw [Sum.elim_inl, ← h, eQ.apply_symm_apply]
        | inr b => rw [Sum.elim_inr, ← h, eQ.apply_symm_apply] }
  rw [← eX.sum_comp, Fintype.sum_prod_type]
  let detOut : Dset → BlockOut := fun b => match b with
    | .inl (.inl _) => (.W2, zeroMask5)
    | .inl (.inr _) => (.W1_a, zeroMask5)
    | .inr _ => (.W1_b, zeroMask5)
  unfold b2ExactCounts
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [Finset.sum_eq_single detOut]
  · have hpr : (∏ d : Fin q, b2Prob (cs d) (eX (xs, detOut) d)) =
        ∏ a : T, Sum.elim (Sum.elim (Sum.elim (fun _ => blockProb .ON_0) (fun _ => blockProb .W1_a))
          (fun _ => blockProb .W1_b)) (fun _ => blockProb .W2) a (xs a) := by
      rw [← eQ.prod_comp, Fintype.prod_sum_type]
      have hdet1 : ∏ b : Dset, b2Prob (cs (eQ (Sum.inr b))) (eX (xs, detOut) (eQ (Sum.inr b))) = 1 := by
        refine Finset.prod_eq_one fun b _ => ?_
        simp only [eX, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inr]
        rcases b with (i | i) | i
        · have ha1 : ¬ (ot + ca + cb + o + i.val < ot) := by omega
          have ha2 : ¬ (ot + ca + cb + o + i.val < ot + ca) := by omega
          have ha3 : ¬ (ot + ca + cb + o + i.val < ot + ca + cb) := by omega
          have ha4 : ¬ (ot + ca + cb + o + i.val < ot + ca + cb + o) := by omega
          have ha5 : ot + ca + cb + o + i.val < ot + ca + cb + o + w := by omega
          have hcs : cs (eQ (Sum.inr (.inl (.inl i)))) = ⟨5, by decide⟩ := by
            simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk, if_neg ha1, dif_neg ha2, dif_neg ha3, if_neg ha4, if_pos ha5]
          rw [hcs]; rfl
        · have ha1 : ¬ (ot + ca + cb + o + w + i.val < ot) := by omega
          have ha2 : ¬ (ot + ca + cb + o + w + i.val < ot + ca) := by omega
          have ha3 : ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb) := by omega
          have ha4 : ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb + o) := by omega
          have ha5 : ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb + o + w) := by omega
          have ha6 : ot + ca + cb + o + w + i.val < ot + ca + cb + o + w + sa := by omega
          have hcs : cs (eQ (Sum.inr (.inl (.inr i)))) = ⟨6, by decide⟩ := by
            simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk, if_neg ha1, dif_neg ha2, dif_neg ha3, if_neg ha4, if_neg ha5, dif_pos ha6]
          rw [hcs]; rfl
        · have ha1 : ¬ (ot + ca + cb + o + w + sa + i.val < ot) := by omega
          have ha2 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca) := by omega
          have ha3 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb) := by omega
          have ha4 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o) := by omega
          have ha5 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o + w) := by omega
          have ha6 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o + w + sa) := by omega
          simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk, if_neg ha1, dif_neg ha2, dif_neg ha3,
            if_neg ha4, if_neg ha5, dif_neg ha6, detOut]
          exact b2Prob_seamSbFin12_self _
      rw [hdet1, mul_one]
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [eX, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inl]
      rcases a with ((i | i) | i) | i
      · have ha1 : ¬ (ot + ca + cb + i.val < ot) := by omega
        have ha2 : ¬ (ot + ca + cb + i.val < ot + ca) := by omega
        have ha3 : ¬ (ot + ca + cb + i.val < ot + ca + cb) := by omega
        have ha4 : ot + ca + cb + i.val < ot + ca + cb + o := by omega
        have hcs : cs (eQ (Sum.inl (.inl (.inl (.inl i))))) = ⟨11, by decide⟩ := by
          simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk, if_neg ha1, dif_neg ha2, dif_neg ha3, if_pos ha4]
        rw [hcs]; rfl
      · have ha1 : ¬ (ot + i.val < ot) := by omega
        have ha2 : ot + i.val < ot + ca := by omega
        have hcs : cs (eQ (Sum.inl (.inl (.inl (.inr i))))) = ⟨1, by decide⟩ := by
          simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk, if_neg ha1, dif_pos ha2]
        rw [hcs]; rfl
      · have ha1 : ¬ (ot + ca + i.val < ot) := by omega
        have ha2 : ¬ (ot + ca + i.val < ot + ca) := by omega
        have ha3 : ot + ca + i.val < ot + ca + cb := by omega
        simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk, if_neg ha1, dif_neg ha2, dif_pos ha3,
          Sum.elim_inl, Sum.elim_inr]
        exact b2Prob_seamCbFin12 _ _
      · have hcs : cs (eQ (Sum.inl (.inr i))) = ⟨0, by decide⟩ := by
          simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk, if_pos i.isLt]
        rw [hcs]; rfl
    have hcov : blockCovExact (fun d => (eX (xs, detOut) d).2) =
        blockCovExact (fun i : Fin (o + ca + cb + ot) => (xs (eT.symm i)).2) := by
      let embT : Fin (o + ca + cb + ot) ↪ Fin q :=
        ⟨fun i => eQ (Sum.inl (eT.symm i)), fun _ _ h => eT.symm.injective (Sum.inl.inj (eQ.injective h))⟩
      refine blockCovExact_embed_zero _ _ embT (fun i => by
        change (eX (xs, detOut) (eQ (Sum.inl (eT.symm i)))).2 = _
        simp only [eX, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inl]) (fun j hj => ?_)
      cases h : eQ.symm j with
      | inl a =>
        exfalso
        refine hj ⟨eT a, ?_⟩
        change eQ (Sum.inl (eT.symm (eT a))) = j
        rw [Equiv.symm_apply_apply, ← h, eQ.apply_symm_apply]
      | inr b => simp only [eX, Equiv.coe_fn_mk, h, Sum.elim_inr]; rcases b with (_ | _) | _ <;> rfl
    have hrv : ringMultiVal 6 (fun d => (eX (xs, detOut) d).1) =
        ringMultiValVec 6 (vecAdd (subCountVec xs) (mkDetVec sa sb w).toStateVec) := by
      rw [ringMultiValVec_eq]
      congr 1; funext s
      have heq : {d : Fin q // (eX (xs, detOut) d).1 = s} ≃
          {a : T // (xs a).1 = s} ⊕ {b : Dset // (detOut b).1 = s} :=
        (Equiv.subtypeEquiv eQ.symm (q := Sum.elim (fun a => (xs a).1 = s) (fun b => (detOut b).1 = s)) fun d => by
          change (Sum.elim xs detOut (eQ.symm d)).1 = s ↔
            Sum.elim (fun a => (xs a).1 = s) (fun b => (detOut b).1 = s) (eQ.symm d)
          cases eQ.symm d <;> rfl).trans
        { toFun := fun ⟨x, hx⟩ => match x, hx with | .inl a, h => .inl ⟨a, h⟩ | .inr b, h => .inr ⟨b, h⟩
          invFun := fun y => match y with | .inl ⟨a, h⟩ => ⟨.inl a, h⟩ | .inr ⟨b, h⟩ => ⟨.inr b, h⟩
          left_inv := fun ⟨x, _⟩ => by cases x <;> rfl
          right_inv := fun y => by cases y <;> rfl }
      unfold countVec subCountVec vecAdd
      simp only [← Fintype.card_subtype]; rw [Fintype.card_congr heq, Fintype.card_sum]
      congr 1
      have hdetS : Fintype.card {b : Dset // (detOut b).1 = s} = (mkDetVec sa sb w).toStateVec s := by
        have hsplit : {b : Dset // (detOut b).1 = s} ≃
            ({i : Fin w // (.W2 : RState) = s} ⊕ {i : Fin sa // (.W1_a : RState) = s}) ⊕
            {i : Fin sb // (.W1_b : RState) = s} :=
          { toFun := fun ⟨b, hb⟩ => match b, hb with
              | .inl (.inl i), h => .inl (.inl ⟨i, h⟩)
              | .inl (.inr i), h => .inl (.inr ⟨i, h⟩)
              | .inr i, h => .inr ⟨i, h⟩
            invFun := fun y => match y with
              | .inl (.inl ⟨i, h⟩) => ⟨.inl (.inl i), h⟩
              | .inl (.inr ⟨i, h⟩) => ⟨.inl (.inr i), h⟩
              | .inr ⟨i, h⟩ => ⟨.inr i, h⟩
            left_inv := fun ⟨b, _⟩ => by rcases b with (_ | _) | _ <;> rfl
            right_inv := fun y => by rcases y with (_ | _) | _ <;> rfl }
        rw [Fintype.card_congr hsplit, Fintype.card_sum, Fintype.card_sum]
        cases s <;> simp [mkDetVec, Vec17.toStateVec, Vec17.get, Vec17.zero]
      exact hdetS
    rw [hpr, hcov, hrv]
  · intro yd _ hne
    have hex : ∃ b : Dset, yd b ≠ detOut b := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨b0, hb0⟩ := hex
    have h0 : b2Prob (cs (eQ (Sum.inr b0))) (eX (xs, yd) (eQ (Sum.inr b0))) = 0 := by
      simp only [eX, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inr]
      rcases b0 with (i | i) | i
      · have ha1 : ¬ (ot + ca + cb + o + i.val < ot) := by omega
        have ha2 : ¬ (ot + ca + cb + o + i.val < ot + ca) := by omega
        have ha3 : ¬ (ot + ca + cb + o + i.val < ot + ca + cb) := by omega
        have ha4 : ¬ (ot + ca + cb + o + i.val < ot + ca + cb + o) := by omega
        have ha5 : ot + ca + cb + o + i.val < ot + ca + cb + o + w := by omega
        have hcs : cs (eQ (Sum.inr (.inl (.inl i)))) = ⟨5, by decide⟩ := by
          simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk, if_neg ha1, dif_neg ha2, dif_neg ha3, if_neg ha4, if_pos ha5]
        rw [hcs]; change (if yd (.inl (.inl i)) = detOut (.inl (.inl i)) then (1 : ℚ) else 0) = 0
        exact if_neg hb0
      · have ha1 : ¬ (ot + ca + cb + o + w + i.val < ot) := by omega
        have ha2 : ¬ (ot + ca + cb + o + w + i.val < ot + ca) := by omega
        have ha3 : ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb) := by omega
        have ha4 : ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb + o) := by omega
        have ha5 : ¬ (ot + ca + cb + o + w + i.val < ot + ca + cb + o + w) := by omega
        have ha6 : ot + ca + cb + o + w + i.val < ot + ca + cb + o + w + sa := by omega
        have hcs : cs (eQ (Sum.inr (.inl (.inr i)))) = ⟨6, by decide⟩ := by
          simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk, if_neg ha1, dif_neg ha2, dif_neg ha3, if_neg ha4, if_neg ha5, dif_pos ha6]
        rw [hcs]; change (if yd (.inl (.inr i)) = detOut (.inl (.inr i)) then (1 : ℚ) else 0) = 0
        exact if_neg hb0
      · have ha1 : ¬ (ot + ca + cb + o + w + sa + i.val < ot) := by omega
        have ha2 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca) := by omega
        have ha3 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb) := by omega
        have ha4 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o) := by omega
        have ha5 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o + w) := by omega
        have ha6 : ¬ (ot + ca + cb + o + w + sa + i.val < ot + ca + cb + o + w + sa) := by omega
        simp only [eQ, cs, seamCanonCS, Equiv.coe_fn_mk, if_neg ha1, dif_neg ha2, dif_neg ha3,
          if_neg ha4, if_neg ha5, dif_neg ha6]
        rw [b2Prob_seamSbFin12]; exact if_neg hb0
    rw [Finset.prod_eq_zero (Finset.mem_univ (eQ (Sum.inr b0))) h0, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem seamDirectExact_factor (q ot ca cb o w sa : ℕ) (hle : ot + ca + cb + o + w + sa ≤ q) :
    let sb := q - ot - ca - cb - o - w - sa
    have hsum : ot + ca + cb + o + w + sa + sb = q := by omega
    (∑ ys_cb : Fin cb → Fin 3, ∑ ys_sb : Fin sb → Fin 4,
      seamG0 q (seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb)) =
    ((1024 ^ ot * 512 ^ ca * 448 ^ cb * 32 ^ w * 16 ^ sa * 15 ^ sb : ℕ) : ℚ) / ((2048 ^ q : ℕ) : ℚ) *
    (∑ ys : Fin cb → Fin 3, (∏ i : Fin cb, cbWeight3 (ys i)) * blockCovExact (canonB0 ca cb w (sa + sb + o) ys)) *
    (∑ ys : Fin sb → Fin 4, (∏ j : Fin sb, sbWeight4 (ys j)) * blockCovExact (canonB1 sa sb o ys)) *
    b2ExactCounts q ot ca cb o w sa sb hsum := by
  intro sb hsum
  have hpt : ∀ (ys_cb : Fin cb → Fin 3) (ys_sb : Fin sb → Fin 4),
      seamG0 q (seamCanonCS q ot ca cb o w sa hle ys_cb ys_sb) =
      (((1024 ^ ot * 512 ^ ca * 448 ^ cb * 32 ^ w * 16 ^ sa * 15 ^ sb : ℕ) : ℚ) / ((2048 ^ q : ℕ) : ℚ)) *
      ((∏ i : Fin cb, cbWeight3 (ys_cb i)) * blockCovExact (canonB0 ca cb w (sa + sb + o) ys_cb)) *
      ((∏ j : Fin sb, sbWeight4 (ys_sb j)) * blockCovExact (canonB1 sa sb o ys_sb)) *
      b2ExactCounts q ot ca cb o w sa sb hsum := by
    intro ys_cb ys_sb
    unfold seamG0
    rw [seamFactor_dw q ot ca cb o w sa hle ys_cb ys_sb,
        seamFactor_b0 q ot ca cb o w sa hle ys_cb ys_sb,
        seamFactor_b1 q ot ca cb o w sa hle ys_cb ys_sb,
        seamFactor_b2 q ot ca cb o w sa hle ys_cb ys_sb hsum]
    ring
  simp_rw [hpt, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

private theorem evalSeamBody_eq_sum (q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (proj : Vec17 → ℕ) (y6Trie : NatLookupTrie)
    (cbPows sbPows : List (List (CovSummary × ℕ × ℕ)))
    (gOn gCa gCb : List (List ((Vec17 × CovSummary) × ℕ)))
    (gOtT : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (yOfOn : ℕ → ℕ) :
    evalSeamBody q k_jump pStep fastSeamPred proj y6Trie cbPows sbPows gOn gCa gCb gOtT yOfOn =
    ∑ ot ∈ Finset.range (q + 1), ∑ ca ∈ Finset.range (q - ot + 1),
    ∑ cb ∈ Finset.range (q - ot - ca + 1), ∑ o ∈ Finset.range (q - ot - ca - cb + 1),
      evalSeamInnerFn q k_jump pStep fastSeamPred proj y6Trie
        cbPows sbPows gOn gCa gCb gOtT yOfOn ot ca cb o := by
  unfold evalSeamBody
  have h1 : ∀ (n : ℕ) (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ),
      (∀ a k, f a k = a + g k) → ∀ acc, (List.range n).foldl f acc = acc + ∑ k ∈ Finset.range n, g k := by
    intro n f g hfg acc
    have : (List.range n).foldl f acc = (List.range n).foldl (fun a k => a + g k) acc := by
      congr 1; funext a k; exact hfg a k
    rw [this, foldl_range_add_eq]
  refine (h1 (q + 1) _ (fun ot => ∑ ca ∈ Finset.range (q - ot + 1),
      ∑ cb ∈ Finset.range (q - ot - ca + 1), ∑ o ∈ Finset.range (q - ot - ca - cb + 1),
        evalSeamInnerFn q k_jump pStep fastSeamPred proj y6Trie
          cbPows sbPows gOn gCa gCb gOtT yOfOn ot ca cb o) (fun acc0 ot => ?_) 0).trans (zero_add _)
  refine h1 (q - ot + 1) _ (fun ca => ∑ cb ∈ Finset.range (q - ot - ca + 1),
      ∑ o ∈ Finset.range (q - ot - ca - cb + 1),
        evalSeamInnerFn q k_jump pStep fastSeamPred proj y6Trie
          cbPows sbPows gOn gCa gCb gOtT yOfOn ot ca cb o) (fun acc1 ca => ?_) acc0
  refine h1 (q - ot - ca + 1) _ (fun cb => ∑ o ∈ Finset.range (q - ot - ca - cb + 1),
      evalSeamInnerFn q k_jump pStep fastSeamPred proj y6Trie
        cbPows sbPows gOn gCa gCb gOtT yOfOn ot ca cb o) (fun acc2 cb => ?_) acc1
  exact foldl_range_add_eq (q - ot - ca - cb + 1) _ acc2

private theorem evalSeamInnerList_fold (cbPows sbPows : List (List (CovSummary × ℕ × ℕ)))
    (ca cb o rem : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    (evalSeamInnerList cbPows sbPows ca cb o rem).foldl (fun s e => s + e.2.2.2 * f e.1 e.2.1 e.2.2.1) 0 =
    ∑ w ∈ Finset.range (rem + 1), ∑ sa ∈ Finset.range (rem - w + 1),
      Nat.choose rem w * 32 ^ w * Nat.choose (rem - w) sa * 16 ^ sa * 15 ^ (rem - w - sa) *
      evalJ0Nat cbPows ca cb w (sa + (rem - w - sa) + o) * evalJ1Nat sbPows sa (rem - w - sa) o *
      f sa (rem - w - sa) w := by
  unfold evalSeamInnerList
  have hfl : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (acc : ℕ),
      l.foldl (fun s e => s + e.2.2.2 * f e.1 e.2.1 e.2.2.1) acc =
      acc + (l.map fun e => e.2.2.2 * f e.1 e.2.1 e.2.2.1).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons hd tl ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hfl _ 0, zero_add]
  have hgen_sa : ∀ (w m : ℕ) (init : List (ℕ × ℕ × ℕ × ℕ)),
      (((List.range m).foldl (fun l2 sa =>
        let r4 := rem - w
        let sb := r4 - sa
        let j0 := evalJ0Nat cbPows ca cb w (sa + sb + o)
        if j0 == 0 then l2
        else
          let j1 := evalJ1Nat sbPows sa sb o
          if j1 == 0 then l2
          else
            let wIn := chooseFastStep rem w * 32 ^ w * chooseFastStep r4 sa * 16 ^ sa * 15 ^ sb * j0 * j1
            (sa, sb, w, wIn) :: l2) init).map fun e => e.2.2.2 * f e.1 e.2.1 e.2.2.1).sum =
      (init.map fun e => e.2.2.2 * f e.1 e.2.1 e.2.2.1).sum +
      ∑ sa ∈ Finset.range m,
        Nat.choose rem w * 32 ^ w * Nat.choose (rem - w) sa * 16 ^ sa * 15 ^ (rem - w - sa) *
        evalJ0Nat cbPows ca cb w (sa + (rem - w - sa) + o) * evalJ1Nat sbPows sa (rem - w - sa) o *
        f sa (rem - w - sa) w := by
    intro w m; induction m with
    | zero => intro init; simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
      by_cases hj0 : evalJ0Nat cbPows ca cb w (k + (rem - w - k) + o) = 0
      · simp only [hj0, beq_self_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero]; exact ih init
      · have hb0 : (evalJ0Nat cbPows ca cb w (k + (rem - w - k) + o) == 0) = false := beq_false_of_ne hj0
        by_cases hj1 : evalJ1Nat sbPows k (rem - w - k) o = 0
        · simp only [hb0, Bool.false_eq_true, ↓reduceIte, hj1, beq_self_eq_true, mul_zero, zero_mul, add_zero]
          exact ih init
        · have hb1 : (evalJ1Nat sbPows k (rem - w - k) o == 0) = false := beq_false_of_ne hj1
          simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          rw [ih init]; simp only [chooseFastStep_eq]; ring
  have hgen_w : ∀ (n : ℕ) (init : List (ℕ × ℕ × ℕ × ℕ)),
      (((List.range n).foldl (fun l1 w =>
        let r4 := rem - w
        let cW := chooseFastStep rem w * 32 ^ w
        (List.range (r4 + 1)).foldl (fun l2 sa =>
          let sb := r4 - sa
          let j0 := evalJ0Nat cbPows ca cb w (sa + sb + o)
          if j0 == 0 then l2
          else
            let j1 := evalJ1Nat sbPows sa sb o
            if j1 == 0 then l2
            else
              let wIn := cW * chooseFastStep r4 sa * 16 ^ sa * 15 ^ sb * j0 * j1
              (sa, sb, w, wIn) :: l2) l1) init).map fun e => e.2.2.2 * f e.1 e.2.1 e.2.2.1).sum =
      (init.map fun e => e.2.2.2 * f e.1 e.2.1 e.2.2.1).sum +
      ∑ w ∈ Finset.range n, ∑ sa ∈ Finset.range (rem - w + 1),
        Nat.choose rem w * 32 ^ w * Nat.choose (rem - w) sa * 16 ^ sa * 15 ^ (rem - w - sa) *
        evalJ0Nat cbPows ca cb w (sa + (rem - w - sa) + o) * evalJ1Nat sbPows sa (rem - w - sa) o *
        f sa (rem - w - sa) w := by
    intro n; induction n with
    | zero => intro init; simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [hgen_sa, ih init]
      rw [Finset.sum_range_succ (n := k)]
      exact Nat.add_assoc _ _ _
  simpa only [List.map_nil, List.sum_nil, zero_add] using hgen_w (rem + 1) []

private theorem evalSeamInnerFn_abstract
    (wOut : ℕ) (iL : List (ℕ × ℕ × ℕ × ℕ)) (cond : Bool)
    (B_fast : ℕ) (B_det : ℕ → ℕ → ℕ → ℕ) (S_fast S_det : ℕ)
    (hfast_eq : iL.foldl (fun s e => s + e.2.2.2 * B_fast) 0 = S_fast)
    (hdet_eq : iL.foldl (fun s e => s + e.2.2.2 * B_det e.1 e.2.1 e.2.2.1) 0 = S_det) :
    (if iL.isEmpty = true then 0
     else if cond = true then wOut * iL.foldl (fun s e => s + e.2.2.2) 0 * B_fast
     else wOut * iL.foldl (fun s e => s + e.2.2.2 * B_det e.1 e.2.1 e.2.2.1) 0) =
    wOut * (if cond = true then S_fast else S_det) := by
  by_cases hemp : iL.isEmpty = true
  · rw [if_pos hemp]
    have hnil : iL = [] := List.isEmpty_iff.mp hemp
    subst hnil
    simp only [List.foldl_nil] at hfast_eq hdet_eq
    by_cases hc : cond = true
    · rw [if_pos hc, ← hfast_eq, mul_zero]
    · rw [if_neg hc, ← hdet_eq, mul_zero]
  · rw [if_neg hemp]
    by_cases hc : cond = true
    · rw [if_pos hc, if_pos hc]
      have aux : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (a : ℕ),
          l.foldl (fun s e => s + e.2.2.2) a * B_fast =
          l.foldl (fun s e => s + e.2.2.2 * B_fast) (a * B_fast) := by
        intro l; induction l with
        | nil => intro a; rfl
        | cons hd tl ih => intro a; simp only [List.foldl_cons, ih, add_mul]
      have hpull : iL.foldl (fun s e => s + e.2.2.2) 0 * B_fast =
          iL.foldl (fun s e => s + e.2.2.2 * B_fast) 0 := by
        simpa only [zero_mul] using aux iL 0
      rw [mul_assoc, hpull, hfast_eq]
    · rw [if_neg hc, if_neg hc, hdet_eq]

private theorem evalSeamInnerFn_eq (q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (proj : Vec17 → ℕ) (y6Trie : NatLookupTrie)
    (cbPows sbPows : List (List (CovSummary × ℕ × ℕ)))
    (gOn gCa gCb : List (List ((Vec17 × CovSummary) × ℕ)))
    (gOtT : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (yOfOn : ℕ → ℕ) (ot ca cb o : ℕ) :
    let rem := q - ot - ca - cb - o
    let b2Bound : ℕ → ℕ → ℕ → ℕ :=
      if 4 < o || fastSeamPred o ca cb ot then fun _ _ _ => evalB2FastNat o ca cb ot yOfOn
      else fun sa sb w => evalB2WithDet proj y6Trie (evalB2HeadList pStep gOn gCa gCb gOtT o ca cb ot)
        (evalB2TailNat k_jump o ca cb ot yOfOn) sa sb w
    evalSeamInnerFn q k_jump pStep fastSeamPred proj y6Trie
      cbPows sbPows gOn gCa gCb gOtT yOfOn ot ca cb o =
    (Nat.choose q ot * 1024 ^ ot * Nat.choose (q - ot) ca * 512 ^ ca *
     Nat.choose (q - ot - ca) cb * 448 ^ cb * Nat.choose (q - ot - ca - cb) o) *
    ∑ w ∈ Finset.range (rem + 1), ∑ sa ∈ Finset.range (rem - w + 1),
      Nat.choose rem w * 32 ^ w * Nat.choose (rem - w) sa * 16 ^ sa * 15 ^ (rem - w - sa) *
      evalJ0Nat cbPows ca cb w (sa + (rem - w - sa) + o) * evalJ1Nat sbPows sa (rem - w - sa) o *
      b2Bound sa (rem - w - sa) w := by
  intro rem b2Bound
  have h1 := evalSeamInnerFn_abstract
    (chooseFastStep q ot * (1024 ^ ot) * chooseFastStep (q - ot) ca * (512 ^ ca) *
      chooseFastStep (q - ot - ca) cb * (448 ^ cb) * chooseFastStep (q - ot - ca - cb) o)
    (evalSeamInnerList cbPows sbPows ca cb o rem)
    (decide (4 < o) || fastSeamPred o ca cb ot)
    (evalB2FastNat o ca cb ot yOfOn)
    (evalB2WithDet proj y6Trie (evalB2HeadList pStep gOn gCa gCb gOtT o ca cb ot)
      (evalB2TailNat k_jump o ca cb ot yOfOn))
    _ _
    (evalSeamInnerList_fold cbPows sbPows ca cb o rem (fun _ _ _ => evalB2FastNat o ca cb ot yOfOn))
    (evalSeamInnerList_fold cbPows sbPows ca cb o rem
      (evalB2WithDet proj y6Trie (evalB2HeadList pStep gOn gCa gCb gOtT o ca cb ot)
        (evalB2TailNat k_jump o ca cb ot yOfOn)))
  change evalSeamInnerFn q k_jump pStep fastSeamPred proj y6Trie
      cbPows sbPows gOn gCa gCb gOtT yOfOn ot ca cb o = _ at h1
  rw [h1]
  have hwOut : chooseFastStep q ot * (1024 ^ ot) * chooseFastStep (q - ot) ca * (512 ^ ca) *
      chooseFastStep (q - ot - ca) cb * (448 ^ cb) * chooseFastStep (q - ot - ca - cb) o =
      Nat.choose q ot * 1024 ^ ot * Nat.choose (q - ot) ca * 512 ^ ca *
      Nat.choose (q - ot - ca) cb * 448 ^ cb * Nat.choose (q - ot - ca - cb) o := by
    simp only [chooseFastStep_eq]
  rw [hwOut]
  by_cases hc : (decide (4 < o) || fastSeamPred o ca cb ot) = true
  · rw [if_pos hc]; dsimp only [b2Bound]; rw [if_pos hc]
  · rw [if_neg hc]; dsimp only [b2Bound]; rw [if_neg hc]

theorem seamDirectExact_le_of_seamCheckNat
    (S_Y q k_jump : ℕ) (pStep : Vec17 → Vec17)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (proj : Vec17 → ℕ) (y6Nat : Array ℕ) (dirCapNat : ℕ)
    (hpStep_sum : ∀ v, (pStep v).sum = v.sum)
    (hpStep_le : ∀ v, VecLe v.toStateVec (pStep v).toStateVec)
    (hproj_lt : ∀ v : Vec17, v.sum = q → proj v < y6Nat.size)
    (hy6 : ∀ sts : Fin q → RState,
      ringMultiVal 6 sts ≤ (y6Nat.getD (proj (Vec17.ofStateVec (countVec sts))) 0 : ℚ) / (S_Y : ℚ))
    (hcheck : seamCheckNat S_Y q k_jump pStep fastSeamPred proj y6Nat dirCapNat = true) :
    seamDirectExact q ≤ (dirCapNat : ℚ) / (S_Y : ℚ) := by
  unfold seamCheckNat at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hSY, hySz⟩, hnumLe⟩ := hcheck
  let y6Trie := NatLookupTrie.ofList 7 y6Nat.toList
  have hy6Trie : ∀ sts : Fin q → RState,
      ringMultiVal 6 sts ≤ (y6Trie.get 7 (proj (Vec17.ofStateVec (countVec sts))) : ℚ) / (S_Y : ℚ) := by
    intro sts
    have hs : (Vec17.ofStateVec (countVec sts)).sum = q := by
      rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_ofStateVec, sum_countVec]
    have hlt : proj (Vec17.ofStateVec (countVec sts)) < y6Nat.toList.length := by
      simpa using hproj_lt _ hs
    rw [NatLookupTrie.get_ofList 7 _ (by simpa using hySz) _ hlt]
    have hget : y6Nat.toList.getD (proj (Vec17.ofStateVec (countVec sts))) 0 =
        y6Nat.getD (proj (Vec17.ofStateVec (countVec sts))) 0 := by
      have hltA : proj (Vec17.ofStateVec (countVec sts)) < y6Nat.size := hproj_lt _ hs
      rw [List.getD_eq_getElem _ _ hlt, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hltA, Option.getD_some]; rfl
    rw [hget]; exact hy6 sts
  have hmain : seamDirectExact q ≤
      (evalSeamNumNat q k_jump pStep fastSeamPred proj y6Trie : ℚ) /
        (((2048 ^ q * D_CONV ^ 2 : ℕ) : ℚ) * (S_Y : ℚ)) := by
    unfold evalSeamNumNat
    dsimp only
    let yOfOn : ℕ → ℕ := fun nu => y6Trie.get 7 (proj (Vec17.maxOnP q nu))
    rw [seamDirectExact_peel6 q, evalSeamBody_eq_sum]
    simp only [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun ot hot => ?_
    have hot_le : ot ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hot)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ca hca => ?_
    have hca_le : ca ≤ q - ot := Nat.lt_succ_iff.mp (Finset.mem_range.mp hca)
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun cb hcb => ?_
    have hcb_le : cb ≤ q - ot - ca := Nat.lt_succ_iff.mp (Finset.mem_range.mp hcb)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun o ho => ?_
    have ho_le : o ≤ q - ot - ca - cb := Nat.lt_succ_iff.mp (Finset.mem_range.mp ho)
    set rem := q - ot - ca - cb - o
    rw [evalSeamInnerFn_eq]
    set b2Bound : ℕ → ℕ → ℕ → ℕ :=
      if 4 < o || fastSeamPred o ca cb ot then fun _ _ _ => evalB2FastNat o ca cb ot yOfOn
      else fun sa sb w => evalB2WithDet proj y6Trie
        (evalB2HeadList pStep (seamGOn q pStep) (seamGCa q k_jump pStep) (seamGCb q k_jump pStep)
          (seamGOtT q k_jump pStep) o ca cb ot)
        (evalB2TailNat k_jump o ca cb ot yOfOn) sa sb w
    simp only [Nat.cast_mul, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun w hw => ?_
    have hw_le : w ≤ rem := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    refine Finset.sum_le_sum fun sa hsa => ?_
    have hsa_le : sa ≤ rem - w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsa)
    have htot_le : ot + ca + cb + o + w + sa ≤ q := by omega
    rw [dif_pos htot_le, seamDirectExact_factor q ot ca cb o w sa htot_le]
    set sb := q - ot - ca - cb - o - w - sa
    have hsum : ot + ca + cb + o + w + sa + sb = q := by omega
    have hJ0 := evalJ0Nat_sound q ca cb w (sa + sb + o) (by omega)
    have hJ1 := evalJ1Nat_sound q sa sb o (by omega)
    have hB2 : b2ExactCounts q ot ca cb o w sa sb hsum ≤ (b2Bound sa sb w : ℚ) / (S_Y : ℚ) := by
      dsimp only [b2Bound]
      by_cases hfast : (4 < o || fastSeamPred o ca cb ot) = true
      · rw [if_pos hfast]
        exact evalB2FastNat_sound S_Y q ot ca cb o w sa sb hSY hsum proj y6Trie hy6Trie
      · rw [if_neg hfast]
        have ho4 : o ≤ 4 := by
          have : ¬ (4 < o) := fun h => hfast (by simp [h])
          omega
        exact evalB2WithDet_sound S_Y q k_jump ot ca cb o w sa sb hSY hsum ho4
          pStep hpStep_sum hpStep_le proj y6Trie hy6Trie
    have hJ0_nn : 0 ≤ ∑ ys : Fin cb → Fin 3, (∏ i : Fin cb, cbWeight3 (ys i)) * blockCovExact (canonB0 ca cb w (sa + sb + o) ys) :=
      Finset.sum_nonneg fun ys _ => mul_nonneg (Finset.prod_nonneg fun i _ => by generalize ys i = u; fin_cases u <;> norm_num [cbWeight3]) (blockCovExact_nonneg _)
    have hJ1_nn : 0 ≤ ∑ ys : Fin sb → Fin 4, (∏ j : Fin sb, sbWeight4 (ys j)) * blockCovExact (canonB1 sa sb o ys) :=
      Finset.sum_nonneg fun ys _ => mul_nonneg (Finset.prod_nonneg fun j _ => by generalize ys j = u; fin_cases u <;> norm_num [sbWeight4]) (blockCovExact_nonneg _)
    have hB2_nn : 0 ≤ b2ExactCounts q ot ca cb o w sa sb hsum :=
      Finset.sum_nonneg fun xs _ => mul_nonneg
        (Finset.prod_nonneg fun d _ => by
          rcases d with ((_ | _) | _) | _ <;> (simp only [Sum.elim_inl, Sum.elim_inr]; exact blockProb_nonneg _ _))
        (mul_nonneg (blockCovExact_nonneg _) (ringMultiValVec_nonneg 6 _))
    have hprod3 :
        (∑ ys : Fin cb → Fin 3, (∏ i : Fin cb, cbWeight3 (ys i)) * blockCovExact (canonB0 ca cb w (sa + sb + o) ys)) *
        (∑ ys : Fin sb → Fin 4, (∏ j : Fin sb, sbWeight4 (ys j)) * blockCovExact (canonB1 sa sb o ys)) *
        b2ExactCounts q ot ca cb o w sa sb hsum ≤
        ((evalJ0Nat (seamCbPows q) ca cb w (sa + sb + o) : ℚ) / (D_CONV : ℚ)) *
        ((evalJ1Nat (seamSbPows q) sa sb o : ℚ) / (D_CONV : ℚ)) *
        ((b2Bound sa sb w : ℚ) / (S_Y : ℚ)) :=
      mul_le_mul (mul_le_mul hJ0 hJ1 hJ1_nn (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        hB2 hB2_nn (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hCnn : 0 ≤ (Nat.choose q ot : ℚ) * (Nat.choose (q - ot) ca : ℚ) * (Nat.choose (q - ot - ca) cb : ℚ) *
        (Nat.choose (q - ot - ca - cb) o : ℚ) * (Nat.choose rem w : ℚ) * (Nat.choose (rem - w) sa : ℚ) *
        (((1024 ^ ot * 512 ^ ca * 448 ^ cb * 32 ^ w * 16 ^ sa * 15 ^ sb : ℕ) : ℚ) / ((2048 ^ q : ℕ) : ℚ)) := by
      positivity
    have hfinal := mul_le_mul_of_nonneg_left hprod3 hCnn
    generalize (∑ ys : Fin cb → Fin 3, (∏ i : Fin cb, cbWeight3 (ys i)) * blockCovExact (canonB0 ca cb w (sa + sb + o) ys)) = X0 at hfinal ⊢
    generalize (∑ ys : Fin sb → Fin 4, (∏ j : Fin sb, sbWeight4 (ys j)) * blockCovExact (canonB1 sa sb o ys)) = X1 at hfinal ⊢
    generalize b2ExactCounts q ot ca cb o w sa sb hsum = X2 at hfinal ⊢
    generalize (evalJ0Nat (seamCbPows q) ca cb w (sa + sb + o) : ℚ) = Y0 at hfinal ⊢
    generalize (evalJ1Nat (seamSbPows q) sa sb o : ℚ) = Y1 at hfinal ⊢
    generalize (b2Bound sa sb w : ℚ) = Y2 at hfinal ⊢
    refine (le_of_eq (by ring)).trans (hfinal.trans (le_of_eq ?_))
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  refine hmain.trans ?_
  have hden_pos : (0 : ℚ) < ((2048 ^ q * D_CONV ^ 2 : ℕ) : ℚ) * (S_Y : ℚ) := by
    have hD : 0 < D_CONV := by decide
    have h1 : 0 < 2048 ^ q * D_CONV ^ 2 := by positivity
    exact mul_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr hSY)
  rw [div_le_div_iff₀ hden_pos (Nat.cast_pos.mpr hSY)]
  have hcast : (evalSeamNumNat q k_jump pStep fastSeamPred proj y6Trie : ℚ) ≤
      (dirCapNat : ℚ) * ((2048 ^ q * D_CONV ^ 2 : ℕ) : ℚ) := by exact_mod_cast hnumLe
  calc (evalSeamNumNat q k_jump pStep fastSeamPred proj y6Trie : ℚ) * (S_Y : ℚ)
      ≤ ((dirCapNat : ℚ) * ((2048 ^ q * D_CONV ^ 2 : ℕ) : ℚ)) * (S_Y : ℚ) :=
        mul_le_mul_of_nonneg_right hcast (Nat.cast_nonneg _)
    _ = (dirCapNat : ℚ) * (((2048 ^ q * D_CONV ^ 2 : ℕ) : ℚ) * (S_Y : ℚ)) := mul_assoc _ _ _

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanTables
