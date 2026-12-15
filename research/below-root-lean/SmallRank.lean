import ShrincsGolfCandidate.Match.Tapered.SkelCodec
import Mathlib.Tactic.IntervalCases

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/- The packed-row identities and digit specification below are the
   corresponding lemmas of MachineHT.lean, without its native image dependencies. -/
def unpackCoefficients (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v % base :: unpackCoefficients base n (v / base)

theorem coefficient_at (base : ℕ) : ∀ {n j : ℕ} (_hj : j < n) (v : ℕ),
    (unpackCoefficients base n v).getD j 0 = v / base ^ j % base
  | n + 1, 0, _, v => by simp [unpackCoefficients]
  | n + 1, j + 1, hj, v => by
    simp only [unpackCoefficients, List.getD_cons_succ]
    rw [coefficient_at base (by omega : j < n), Nat.div_div_eq_div_mul, Nat.pow_succ,
      Nat.mul_comm base (base ^ j)]

def packedRow (w n V : ℕ) : List ℕ :=
  unpackCoefficients (2 ^ 160) (V + 1) (((2 ^ (160 * w) - 1) / (2 ^ 160 - 1)) ^ n)

def row (l n : ℕ) : List ℕ :=
  ((packedRow (w l) n (V l)).scanl Nat.add 0).drop 1

def diff (l n : ℕ) : List ℕ :=
  (row l n).zipWith Nat.sub (List.replicate (w l) 0 ++ row l n)

/-- Each cumulative row fits 128 bits. Its sliding differences are
exactly the next coefficients extracted from the specification. -/
def rowsOK (l : ℕ) : Prop :=
  row l 0 = List.replicate (V l + 1) 1 ∧
  coef (w l) (L l) (V l) = NX l ∧
  ∀ n < L l, diff l n = packedRow (w l) (n+1) (V l) ∧
    (row l n).all (fun x => decide (x < 2^128)) = true

instance (l : ℕ) : Decidable (rowsOK l) := by unfold rowsOK; infer_instance

set_option maxRecDepth 100000 in
theorem rows₀ : rowsOK 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows₁ : rowsOK 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows₂ : rowsOK 2 := by decide +kernel

theorem rows {l : ℕ} (hl : l < 4) : rowsOK l := by
  interval_cases l
  · exact rows₀
  · exact rows₁
  · exact rows₂
  · exact rows₁

theorem unpack_len (b k x : ℕ) : (unpackCoefficients b k x).length = k := by
  induction k generalizing x <;> simp [unpackCoefficients, *]

theorem packed_len (l n : ℕ) : (packedRow (w l) n (V l)).length = V l + 1 := by
  rw [packedRow,unpack_len]

theorem row_len (l n : ℕ) : (row l n).length = V l + 1 := by
  simp [row,packed_len]

def pref (l n i : ℕ) : ℕ :=
  ((packedRow (w l) n (V l)).scanl Nat.add 0).getD i 0

theorem pref_zero (l n : ℕ) : pref l n 0 = 0 := by simp [pref,List.getD_eq_getElem?_getD]

theorem row_at (l n i : ℕ) : (row l n).getD i 0 = pref l n (i+1) := by
  simp only [row,pref,List.getD_eq_getElem?_getD,List.getElem?_drop,Nat.add_comm 1]

theorem row_lookup {l i : ℕ} (n : ℕ) (hi : i ≤ V l) :
    (row l n)[i]? = some (pref l n (i+1)) := by
  rw [← row_at,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [row_len];omega)]
  rfl

theorem packed_at {l i : ℕ} (n : ℕ) (hi : i ≤ V l) :
    (packedRow (w l) n (V l)).getD i 0 = coef (w l) n i := by
  rw [packedRow,coefficient_at _ (by omega),← pow_mul];rfl

theorem pref_step {l i : ℕ} (n : ℕ) (hi : i ≤ V l) :
    pref l n (i+1) = pref l n i + coef (w l) n i := by
  rw [← packed_at n hi]
  unfold pref
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem
    (by simp only [List.length_scanl,packed_len];omega : i+1 <
      ((packedRow (w l) n (V l)).scanl Nat.add 0).length),
    List.getElem?_eq_getElem (by rw [List.length_scanl,packed_len];omega :
      i < ((packedRow (w l) n (V l)).scanl Nat.add 0).length),
    List.getElem?_eq_getElem (by rw [packed_len];omega :
      i < (packedRow (w l) n (V l)).length),Option.getD_some,List.getElem_succ_scanl]
  rfl

theorem pref_mono {l i j : ℕ} (n : ℕ) (he : i ≤ j) (hj : j ≤ V l + 1) :
    pref l n i ≤ pref l n j := by
  induction j with
  | zero => have : i = 0 := by omega
            rw [this]
  | succ j ih =>
    by_cases h : i = j+1
    · rw [h]
    · rw [pref_step _ (by omega)]
      exact (ih (by omega) (by omega)).trans (Nat.le_add_right ..)

theorem fits {l n i : ℕ} (hl : l < 4) (hn : n < L l) (hi : i ≤ V l) :
    pref l n (i+1) < 2^128 := by
  exact of_decide_eq_true (List.all_eq_true.mp ((rows hl).2.2 n hn).2 _
    (List.mem_of_getElem? (row_lookup n hi)))

theorem window {l n t : ℕ} (hl : l < 4) (hn : n < L l) (ht : t ≤ V l) :
    coef (w l) (n+1) t = pref l n (t+1) - pref l n (t - (w l - 1)) := by
  have hw : 1 ≤ w l := by interval_cases l <;> decide
  have he : (List.replicate (w l) 0 ++ row l n)[t]? =
      some (pref l n (t - (w l - 1))) := by
    by_cases h : t < w l
    · rw [List.getElem?_append_left (by simpa),show t - (w l - 1) = 0 by omega,pref_zero]
      simp [h]
    · rw [List.getElem?_append_right (by simp;omega),List.length_replicate,
        show t - (w l - 1) = t - w l + 1 by omega]
      exact row_lookup n (by omega)
  rw [← packed_at _ ht,← ((rows hl).2.2 n hn).1,diff,
    List.getD_eq_getElem?_getD,List.getElem?_zipWith,row_lookup _ ht,he]
  rfl

theorem origin_rank {l r : ℕ} (hl : l < 4) (hr : r < NX l) :
    r < coef (w l) (L l) (V l) := by rw [(rows hl).2.1];exact hr

theorem row_of_zero {l : ℕ} (hl : l < 4) {i : ℕ} (hi : i ≤ V l) :
    pref l 0 (i+1) = 1 := by
  have h := row_lookup 0 hi
  rw [(rows hl).1,List.getElem?_replicate,if_pos (by omega)] at h
  exact (Option.some.inj h).symm

def need (l n t r : ℕ) : ℕ := pref l n (t+1) - r

structure Bracket (l n target left right : ℕ) : Prop where
  le : left ≤ right
  left_lt : pref l n left < target
  right_ge : target ≤ pref l n (right+1)

theorem initial_bracket {l n t r : ℕ} (hl : l < 4) (hn : n < L l)
    (ht : t ≤ V l) (hr : r < coef (w l) (n+1) t) :
    Bracket l n (need l n t r) (t - (w l - 1)) t := by
  rw [window hl hn ht] at hr
  unfold need
  exact ⟨by omega,by omega,by omega⟩

theorem select_in_bracket {l n t i target : ℕ} (ht : t ≤ V l)
    (hb : Bracket l n target i i) :
    ∀ (k d r : ℕ), d + k ≤ t → d ≤ t-i → t-i ≤ d+k → i ≤ t →
      r + target = pref l n (t-d+1) →
      HT.selectDigit (w l) n t k d r = (t-i,pref l n (i+1)-target)
  | 0,d,r,_,_,_,_,he => by
    rw [HT.selectDigit,show t-i = d by omega,show i = t-d by omega]
    simp [← he]
  | k+1,d,r,hk,hd,hi,hit,he => by
    have h := pref_step n (show t-d ≤ V l by omega)
    rw [HT.selectDigit]
    by_cases hd' : i = t-d
    · have := hb.left_lt
      rw [hd'] at this
      rw [if_pos (by omega),show t-i = d by omega,hd']
      simp [← he]
    · have hle := (hb.right_ge).trans (pref_mono n (show i+1 ≤ t-d by omega) (by omega))
      rw [if_neg (by omega)]
      apply select_in_bracket ht hb k <;> try omega
      rw [show t-(d+1)+1 = t-d by omega]
      omega

theorem digit_spec {l n t r i : ℕ} (hl : l < 4) (hn : n < L l) (ht : t ≤ V l)
    (hr : r < coef (w l) (n+1) t) (hi : t - (w l - 1) ≤ i) (hit : i ≤ t)
    (hb : Bracket l n (need l n t r) i i) :
    let q := pref l n (i+1) - need l n t r
    HT.unrank (w l) (n+1) t r = (t-i) :: HT.unrank (w l) n i q ∧
    q < coef (w l) n i ∧ t-i < w l := by
  have hw : 1 ≤ w l := by interval_cases l <;> decide
  have h := select_in_bracket ht hb (min (w l - 1) t) 0 r (by omega) (by omega)
    (by omega) hit (by rw [window hl hn ht] at hr;unfold need;rw [Nat.sub_zero];omega)
  rw [HT.unrank,h]
  dsimp only
  rw [show t - (t-i) = i by omega]
  have := hb.left_lt
  have := pref_step n (show i ≤ V l by omega)
  have := hb.right_ge
  exact ⟨rfl,by omega,by omega⟩

theorem done_spec {l t r : ℕ} (hl : l < 4) (ht : t ≤ V l) (hr : r < coef (w l) 0 t) :
    t = 0 ∧ r = 0 := by
  have h := row_of_zero hl ht
  rw [pref_step _ ht] at h
  cases t with
  | zero => omega
  | succ t =>
    rw [row_of_zero hl (by omega)] at h
    omega
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
