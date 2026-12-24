import Track2NatDyadic
import Mathlib.Tactic.Ring

/-!
# Track2EventBDP: Pure-`Nat` Kernel-Fast `DyN` Verifier for Event B (`d ≥ 4`) Witness-Tree DP

Built strictly on `Track2NatDyadic` (`< 1.8 GiB` RSS, zero `Int`, zero Mathlib-heavy imports).
All soundness theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBDP

open Track2NatDyadic
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

/-- Exact `DyN` for a natural number `n` (`n * 2^BIAS / 2^BIAS`). -/
def ofNatUp (n : ℕ) : DyN :=
  if n = 0 then DyN.zero else DyN.normUp n BIAS

theorem toRat_ofNatUp (n : ℕ) : (n : ℚ) ≤ (ofNatUp n).toRat := by
  unfold ofNatUp
  split_ifs with h0
  · subst h0; simp [DyN.toRat_zero]
  · refine le_trans ?_ (DyN.toRat_le_normUp n BIAS)
    unfold DyN.toRat
    dsimp only
    have hp : (2 : ℚ) ^ BIAS ≠ 0 := by positivity
    rw [mul_div_cancel_right₀ _ hp]

/-- Upward power `d^k` on `DyN`. -/
def powUp (d : DyN) : ℕ → DyN
  | 0 => DyN.one
  | k + 1 => DyN.mulUp d (powUp d k)

theorem toRat_powUp (d : DyN) (k : ℕ) : d.toRat ^ k ≤ (powUp d k).toRat := by
  induction k with
  | zero => simp [powUp, DyN.toRat_one]
  | succ k ih =>
    rw [pow_succ', powUp]
    exact le_trans (mul_le_mul_of_nonneg_left ih (DyN.toRat_nonneg d)) (DyN.toRat_mulUp _ _)

/-- Pure-`Nat` upward `DyN` for `atom(g) = ⌈2^g / 2203⌉ / 2^g` (returns `1` for `g = 0`). -/
def atomDyN (g : ℕ) : DyN :=
  if g = 0 then DyN.one else DyN.ofFracUp ((2 ^ g + 2202) / 2203) (2 ^ g)

/-- Pure-`Nat` upward `DyN` for `BASE = 15 / 32768`. -/
def wFarDyN : DyN := DyN.ofFracUp 15 32768

/-- Universal strict-backward minimum gap table (`k = 0..10`). -/
def minGapUnivN : ℕ → ℕ
  | 0 => 9 | 1 => 8 | 2 => 7 | 3 => 6 | 4 => 5 | 5 => 4 | 6 => 3 | 7 => 2 | 8 => 1 | 9 => 1 | _ => 0

/-- Universal conditioned witness rate `W_COND_UNIV[k]` in pure-`Nat` `DyN`. -/
def wCondUnivDyN (k : ℕ) : DyN :=
  atomDyN (minGapUnivN k)

theorem atomDyN_sound (g : ℕ) (hg : 1 ≤ g) :
    (((2 ^ g + 2202) / 2203 : ℕ) : ℚ) / (2 ^ g : ℚ) ≤ (atomDyN g).toRat := by
  unfold atomDyN
  have hne : g ≠ 0 := by omega
  rw [if_neg hne]
  have hpos : 0 < 2 ^ g := Nat.two_pow_pos g
  have h := DyN.toRat_ofFracUp (num := (2 ^ g + 2202) / 2203) (den := 2 ^ g) hpos
  simpa using h

theorem wFarDyN_sound : (15 : ℚ) / 32768 ≤ wFarDyN.toRat := by
  unfold wFarDyN
  have h := DyN.toRat_ofFracUp (num := 15) (den := 32768) (by decide)
  simpa using h

/-- Falling factorial `P(n, k) = n * (n - 1) * ... * (n - k + 1)`. -/
def fallFact : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, k + 1 => n * fallFact (n - 1) k

/-- Pure-`Nat` upward `DyN` for `C(j, jc) * P(cPool, jc) * wc^jc`. -/
def condWeight (cPool j jc : ℕ) (wc : DyN) : DyN :=
  DyN.mulUp (ofNatUp (Nat.choose j jc * fallFact cPool jc)) (powUp wc jc)

/-- Pure-`Nat` upward `DyN` for `∑_{jrm ∈ lo..hi} C(jp, jrm) * P(recM, jrm) * P(mRem, jp - jrm) * wRecM^jrm * wFar^(jp - jrm)`. -/
def farWeight (mRem recM jp : ℕ) (wRecM : DyN) : DyN :=
  let lo := jp - mRem
  let hi := min jp recM
  if hi < lo then DyN.zero
  else
    (List.range (hi - lo + 1)).foldl (fun acc d =>
      let jrm := lo + d
      let jf := jp - jrm
      let coeff := Nat.choose jp jrm * fallFact recM jrm * fallFact mRem jf
      let term := DyN.mulUp (ofNatUp coeff)
                    (DyN.mulUp (powUp wRecM jrm) (powUp wFarDyN jf))
      DyN.addUp acc term) DyN.zero

/-- One `(j, remN, nextRuns)` transition contribution given lookup `getNext`. -/
def evalJ (rRem mRem recR recM j : ℕ) (wc wRecM : DyN)
    (getNext : ℕ → ℕ → DyN) : DyN :=
  let cPool := rRem + recR
  let lo := j - (mRem + recM)
  let hi := min j cPool
  if hi < lo then DyN.zero
  else
    (List.range (hi - lo + 1)).foldl (fun acc d =>
      let jc := lo + d
      let jp := j - jc
      let cc := condWeight cPool j jc wc
      let cp := farWeight mRem recM jp wRecM
      let rNext := rRem - (jc - recR)
      let mNext := mRem - (jp - recM)
      let nxt := getNext rNext mNext
      DyN.addUp acc (DyN.mulUp (DyN.mulUp cc cp) nxt)) DyN.zero

private theorem foldl_addUp_ge {α : Type} (xs : List α) (f : α → DyN) (acc : DyN) :
    acc.toRat + (xs.map fun x => (f x).toRat).sum ≤
      (xs.foldl (fun a x => DyN.addUp a (f x)) acc).toRat := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have h1 := DyN.toRat_addUp acc (f x)
    have h2 := ih (DyN.addUp acc (f x))
    linarith

private theorem list_sum_range_eq (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

theorem condWeight_sound (cPool j jc : ℕ) (wc : DyN) (w : ℚ) (hw0 : 0 ≤ w) (hw : w ≤ wc.toRat) :
    ((Nat.choose j jc * fallFact cPool jc : ℕ) : ℚ) * w ^ jc ≤ (condWeight cPool j jc wc).toRat := by
  unfold condWeight
  refine le_trans ?_ (DyN.toRat_mulUp _ _)
  have hc : ((Nat.choose j jc * fallFact cPool jc : ℕ) : ℚ) ≤
      (ofNatUp (Nat.choose j jc * fallFact cPool jc)).toRat := toRat_ofNatUp _
  have hp : w ^ jc ≤ (powUp wc jc).toRat :=
    le_trans (pow_le_pow_left₀ hw0 hw jc) (toRat_powUp wc jc)
  exact mul_le_mul hc hp (by positivity) (DyN.toRat_nonneg _)

theorem farWeight_sound (mRem recM jp : ℕ) (wRecM : DyN) (wr : ℚ) (hwr0 : 0 ≤ wr) (hwr : wr ≤ wRecM.toRat) :
    (∑ d ∈ Finset.range (if min jp recM < jp - mRem then 0 else min jp recM - (jp - mRem) + 1),
      let jrm := (jp - mRem) + d
      ((Nat.choose jp jrm * fallFact recM jrm * fallFact mRem (jp - jrm) : ℕ) : ℚ) *
        wr ^ jrm * ((15 : ℚ) / 32768) ^ (jp - jrm)) ≤ (farWeight mRem recM jp wRecM).toRat := by
  unfold farWeight
  dsimp only
  by_cases hlt : min jp recM < jp - mRem
  · rw [if_pos hlt, if_pos hlt]
    simp [DyN.toRat_zero]
  · rw [if_neg hlt, if_neg hlt]
    have hfold := foldl_addUp_ge (List.range (min jp recM - (jp - mRem) + 1)) (fun d =>
      let jrm := (jp - mRem) + d
      let jf := jp - jrm
      let coeff := Nat.choose jp jrm * fallFact recM jrm * fallFact mRem jf
      DyN.mulUp (ofNatUp coeff) (DyN.mulUp (powUp wRecM jrm) (powUp wFarDyN jf))) DyN.zero
    rw [DyN.toRat_zero, zero_add, list_sum_range_eq] at hfold
    refine le_trans ?_ hfold
    refine Finset.sum_le_sum fun d _ => ?_
    set jrm := (jp - mRem) + d
    set jf := jp - jrm
    have h1 : wr ^ jrm ≤ (powUp wRecM jrm).toRat :=
      le_trans (pow_le_pow_left₀ hwr0 hwr jrm) (toRat_powUp wRecM jrm)
    have h2 : ((15 : ℚ) / 32768) ^ jf ≤ (powUp wFarDyN jf).toRat :=
      le_trans (pow_le_pow_left₀ (by norm_num) wFarDyN_sound jf) (toRat_powUp wFarDyN jf)
    have hmul1 : wr ^ jrm * ((15 : ℚ) / 32768) ^ jf ≤
        (DyN.mulUp (powUp wRecM jrm) (powUp wFarDyN jf)).toRat :=
      le_trans (mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)) (DyN.toRat_mulUp _ _)
    have hc := toRat_ofNatUp (Nat.choose jp jrm * fallFact recM jrm * fallFact mRem jf)
    have hmul2 := DyN.toRat_mulUp (ofNatUp (Nat.choose jp jrm * fallFact recM jrm * fallFact mRem jf))
      (DyN.mulUp (powUp wRecM jrm) (powUp wFarDyN jf))
    calc _ = ((Nat.choose jp jrm * fallFact recM jrm * fallFact mRem jf : ℕ) : ℚ) *
              (wr ^ jrm * ((15 : ℚ) / 32768) ^ jf) := by ring
      _ ≤ _ := mul_le_mul hc hmul1 (by positivity) (DyN.toRat_nonneg _)
      _ ≤ _ := hmul2

#print axioms atomDyN_sound
#print axioms wFarDyN_sound
#print axioms condWeight_sound
#print axioms farWeight_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBDP
