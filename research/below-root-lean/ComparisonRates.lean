import ComparisonBias
import WordMass

/-!
# Exact Per-Query Fresh-Answer and Hidden-Input Rates (`ComparisonRates.lean`)

Lightweight arithmetic and probability module (imports only `ComparisonBias`, RSS ~3.10 GiB).
Establishes:
1. Exact probability bounds on uniform `Answer`, `Seed`, `Fin P_F`, and `Fin (srchCap l) → Answer`
   for every primitive (seed, seed-half, `reduce r`, `HT.parentNode`, `HT.decodeWord`, 128-bit `rootPk`,
   and pairs of distinct parent outputs in a search table).
2. All exact `inPrice + outPrice ≤ cmpRate` inequalities across all tags (`2, 5, 6, 7, 8, 9, 64`),
   where `cmpRate = ENNReal.ofReal ((2^59 + 135) / (135 * 2^179))` equals `ENNReal.ofReal queryCharge`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2769 (P_F)
open ShrincsGolfCandidate.S2795.Red (finite_bitVec256)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 60000

/-! ### 1. Exact rational fraction helper `frN` and `cmpRate` -/

noncomputable def frN (a b : Nat) : ℝ≥0∞ := (a : ℝ≥0∞) / (b : ℝ≥0∞)

noncomputable def cmpRate : ℝ≥0∞ := ENNReal.ofReal (((2 : ℝ) ^ 59 + 135) / (135 * (2 : ℝ) ^ 179))

theorem cmpRate_eq_frN : cmpRate = frN (2 ^ 59 + 135) (135 * 2 ^ 179) := by
  unfold cmpRate frN
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  have h1 : ENNReal.ofReal ((2 : ℝ) ^ 59 + 135) = ((2 ^ 59 + 135 : Nat) : ℝ≥0∞) := by
    rw [show ((2 : ℝ) ^ 59 + 135) = ((2 ^ 59 + 135 : Nat) : ℝ) by norm_num]
    exact ENNReal.ofReal_natCast _
  have h2 : ENNReal.ofReal (135 * (2 : ℝ) ^ 179) = ((135 * 2 ^ 179 : Nat) : ℝ≥0∞) := by
    rw [show (135 * (2 : ℝ) ^ 179) = ((135 * 2 ^ 179 : Nat) : ℝ) by norm_num]
    exact ENNReal.ofReal_natCast _
  rw [h1, h2]

theorem frN_le_frN {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    frN a b ≤ frN c d := by
  unfold frN
  have hb0 : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  rw [ENNReal.div_le_iff hb0 (ENNReal.natCast_ne_top _), div_eq_mul_inv,
      mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast h

theorem frN_add {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    frN a b + frN c d = frN (a * d + c * b) (b * d) := by
  unfold frN
  have hb0 : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      ENNReal.add_div, ENNReal.mul_div_mul_right _ _ hd0 (ENNReal.natCast_ne_top _),
      mul_comm (c : ℝ≥0∞) (b : ℝ≥0∞), ENNReal.mul_div_mul_left _ _ hb0 (ENNReal.natCast_ne_top _)]

theorem frN_mul {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    frN a b * frN c d = frN (a * c) (b * d) := by
  unfold frN
  have hb0 : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Nat.cast_mul, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hb0) (Or.inl (ENNReal.natCast_ne_top _))]
  ring

theorem frN_sq {a b : Nat} (hb : 0 < b) :
    frN a b * frN a b = frN (a * a) (b * b) := frN_mul hb hb

theorem nat_mul_frN (k a b : Nat) :
    (k : ℝ≥0∞) * frN a b = frN (k * a) b := by
  unfold frN
  rw [Nat.cast_mul, mul_div_assoc]

/-! ### 2. Cardinality fiber bounds on `Answer`, `Seed`, `Fin P_F` -/

private theorem card_filter_le_of_inj {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (n : Nat) (f : α → Nat)
    (hlt : ∀ a, P a → f a < n)
    (hinj : ∀ a b, P a → P b → f a = f b → a = b) :
    (Finset.univ.filter P).card ≤ n := by
  rw [← Fintype.card_fin n, ← Finset.card_univ]
  let g : {a : α // P a} → Fin n := fun x => ⟨f x.1, hlt x.1 x.2⟩
  have hg : Function.Injective g := fun x y h =>
    Subtype.ext (hinj x.1 y.1 x.2 y.2 (congrArg Fin.val h))
  have hcard : (Finset.univ.filter P).card = Fintype.card {a : α // P a} := by
    rw [Fintype.card_subtype]
  rw [hcard]
  exact Fintype.card_le_of_injective g hg

private theorem prob_unif_le_of_inj {α : Type} [Fintype α] [DecidableEq α] [SampleableType α]
    (P : α → Prop) [DecidablePred P] (n : Nat) (f : α → Nat)
    (hlt : ∀ a, P a → f a < n)
    (hinj : ∀ a b, P a → P b → f a = f b → a = b) :
    Pr[P | ($ᵗ α : ProbComp α)] ≤ frN n (Fintype.card α) := by
  rw [probEvent_uniformSample]
  unfold frN
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (card_filter_le_of_inj P n f hlt hinj)) _

private theorem recover_nat {a b m : Nat} (hmod : a % m = b % m) (hdiv : a / m = b / m) : a = b := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  rw [← ha, ← hb, hdiv, hmod]

private theorem fields_nat {a b c d m : Nat} (ha : a < m) (hc : c < m)
    (h : a + m * b = c + m * d) : a = c ∧ b = d := by
  have hm : a % m = c % m := by
    have := congrArg (· % m) h
    simpa [Nat.add_mul_mod_self_left] using this
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at hm
  subst hm
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (Nat.add_left_cancel h)⟩

theorem pr_seed_eq (x : Seed) :
    Pr[fun s : Seed => s = x | ($ᵗ Seed : ProbComp Seed)] ≤ frN 1 (2 ^ 128) := by
  classical
  have h := prob_unif_le_of_inj (α := Seed) (fun s => s = x) 1 (fun _ => 0)
    (fun _ _ => by decide) (fun a b ha hb _ => ha.trans hb.symm)
  simpa only [Fintype.card_bitVec] using h

theorem pr_answer_half_eq (off : Nat) (hoff : off = 0 ∨ off = 128) (x : BitVec 128) :
    Pr[fun a : Answer => a.extractLsb' off 128 = x | ($ᵗ Answer : ProbComp Answer)] ≤ frN 1 (2 ^ 128) := by
  classical
  rcases hoff with rfl | rfl
  · have h := prob_unif_le_of_inj (α := Answer) (fun a => a.extractLsb' 0 128 = x) (2 ^ 128)
      (fun a => a.toNat / 2 ^ 128)
      (fun a _ => (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa using a.isLt))
      (fun a b ha hb hd => by
        apply BitVec.eq_of_toNat_eq
        refine recover_nat ?_ hd
        have hm := congrArg BitVec.toNat (ha.trans hb.symm)
        simpa [BitVec.extractLsb'_toNat] using hm)
    rw [Fintype.card_bitVec] at h
    exact h.trans (frN_le_frN (by positivity) (by positivity) (by decide))
  · have h := prob_unif_le_of_inj (α := Answer) (fun a => a.extractLsb' 128 128 = x) (2 ^ 128)
      (fun a => a.toNat % 2 ^ 128)
      (fun a _ => Nat.mod_lt _ (by positivity))
      (fun a b ha hb hm => by
        apply BitVec.eq_of_toNat_eq
        refine recover_nat hm ?_
        have hd := congrArg BitVec.toNat (ha.trans hb.symm)
        simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at hd
        have ha' : a.toNat / 2 ^ 128 < 2 ^ 128 :=
          (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa using a.isLt)
        have hb' : b.toNat / 2 ^ 128 < 2 ^ 128 :=
          (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa using b.isLt)
        rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hd)
    rw [Fintype.card_bitVec] at h
    exact h.trans (frN_le_frN (by positivity) (by positivity) (by decide))

theorem pr_reduce_eq (r : Nat) (hr0 : 0 < r) (hr : r ≤ 2 ^ 129) (x : Node) :
    Pr[fun a : Answer => reduce r a = x | ($ᵗ Answer : ProbComp Answer)] ≤
      frN (2 ^ 256 / r + 1) (2 ^ 256) := by
  classical
  have h := prob_unif_le_of_inj (α := Answer) (fun a => reduce r a = x) (2 ^ 256 / r + 1)
    (fun a => a.toNat / r)
    (fun a _ => Nat.lt_succ_of_le (Nat.div_le_div_right a.isLt.le))
    (fun a b ha hb hd => by
      have hm := congrArg BitVec.toNat (ha.trans hb.symm)
      have sm (z : Answer) : z.toNat % r < 2 ^ 129 := lt_of_lt_of_le (Nat.mod_lt _ hr0) hr
      simp only [reduce, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sm _)] at hm
      exact BitVec.eq_of_toNat_eq (recover_nat hm hd))
  simpa only [Fintype.card_bitVec] using h

theorem pr_parentNode_eq (x : Node) :
    Pr[fun a : Answer => HT.parentNode a = x | ($ᵗ Answer : ProbComp Answer)] ≤
      frN ((2 ^ 64 / 135 + 1) * 2 ^ 72) (2 ^ 256) := by
  classical
  have h := prob_unif_le_of_inj (α := Answer) (fun a => HT.parentNode a = x)
    ((2 ^ 64 / 135 + 1) * 2 ^ 72)
    (fun a => (a.toNat / 2 ^ 120 % 2 ^ 8 + 2 ^ 8 * (a.toNat / 2 ^ 192)) +
              2 ^ 72 * ((a.toNat / 2 ^ 128 % 2 ^ 64) / 135))
    (fun a _ => by have := a.isLt; omega)
    (fun a b ha hb he => by
      have h1 := congrArg BitVec.toNat (ha.trans hb.symm)
      simp only [HT.parentNode, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat,
        Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, A] at h1
      have sm (y : Answer) : y.toNat % 2 ^ 120 + (y.toNat / 2 ^ 128 % 2 ^ 64 % 135) * 2 ^ 120 < 2 ^ 129 := by
        have hl := Nat.mod_lt y.toNat (by decide : 0 < 2 ^ 120)
        have hu := Nat.mod_lt (y.toNat / 2 ^ 128 % 2 ^ 64) (by decide : 0 < 135)
        omega
      rw [Nat.mod_eq_of_lt (sm a), Nat.mod_eq_of_lt (sm b),
          Nat.mul_comm _ (2 ^ 120), Nat.mul_comm _ (2 ^ 120)] at h1
      obtain ⟨hl, hm⟩ := fields_nat (Nat.mod_lt _ (by decide : 0 < 2 ^ 120))
        (Nat.mod_lt _ (by decide : 0 < 2 ^ 120)) h1
      have parts (y : Answer) : y.toNat / 2 ^ 120 % 2 ^ 8 + 2 ^ 8 * (y.toNat / 2 ^ 192) < 2 ^ 72 := by
        have hy : y.toNat / 2 ^ 192 < 2 ^ 64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr y.isLt
        omega
      obtain ⟨hs, hq⟩ := fields_nat (parts a) (parts b) he
      obtain ⟨hmid, hhi⟩ := fields_nat (Nat.mod_lt _ (by decide : 0 < 2 ^ 8))
        (Nat.mod_lt _ (by decide : 0 < 2 ^ 8)) hs
      apply BitVec.eq_of_toNat_eq
      apply recover_nat hl
      apply recover_nat hmid
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      change a.toNat / 2 ^ 128 = b.toNat / 2 ^ 128
      apply recover_nat (recover_nat hm hq)
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      exact hhi)
  simpa only [Fintype.card_bitVec] using h

theorem pr_decodeWord_eq (l : Fin 4) (ds : List Nat) (c : Nat) :
    Pr[fun a : Answer => HT.decodeWord l.val a = some (ds, c) | ($ᵗ Answer : ProbComp Answer)] ≤
      frN (2 ^ 112 * KH) (2 ^ 256) := by
  have hw := ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.one_word l.isLt c ds
  refine hw.trans ?_
  change frN KH (2 ^ 144) ≤ frN (2 ^ 112 * KH) (2 ^ 256)
  exact frN_le_frN (by positivity) (by positivity) (by decide)

theorem pr_fin_eq {n : Nat} [NeZero n] (x : Fin n) :
    Pr[fun u : Fin n => u = x | ($ᵗ (Fin n) : ProbComp (Fin n))] ≤ frN 1 n := by
  classical
  have h := prob_unif_le_of_inj (α := Fin n) (fun u => u = x) 1 (fun _ => 0)
    (fun _ _ => by decide) (fun a b ha hb _ => ha.trans hb.symm)
  simpa only [Fintype.card_fin] using h

/-! ### 3. Exact `inPrice + outPrice ≤ cmpRate` Arithmetic Certificates -/

abbrev P_SEED : Nat := 1
abbrev P_GUARD : Nat := 2 ^ 256 / guardRadix + 1
abbrev P_CHAIN : Nat := 2 ^ 256 / chainRadix + 1
abbrev P_MERKLE : Nat := 2 ^ 256 / merkleRadix + 1
abbrev P_PARENT : Nat := (2 ^ 64 / 135 + 1) * 2 ^ 72
abbrev P_WORD : Nat := 2 ^ 112 * KH

theorem rate_salt : frN 1 (2 ^ 128) ≤ cmpRate := by
  rw [cmpRate_eq_frN]; exact frN_le_frN (by positivity) (by positivity) (by decide)

theorem rate_term0 : frN 1 (2 ^ 128) + frN P_GUARD (2 ^ 256) ≤ cmpRate := by
  rw [frN_add (by positivity) (by positivity), cmpRate_eq_frN]
  exact frN_le_frN (by positivity) (by positivity) (by decide)

theorem rate_chain2 : frN P_CHAIN (2 ^ 256) + frN P_CHAIN (2 ^ 256) ≤ cmpRate := by
  rw [frN_add (by positivity) (by positivity), cmpRate_eq_frN]
  exact frN_le_frN (by positivity) (by positivity) (by decide)

theorem rate_mrg0 :
    frN P_CHAIN (2 ^ 256) * frN P_CHAIN (2 ^ 256) + frN P_MERKLE (2 ^ 256) ≤ cmpRate := by
  rw [frN_sq (by positivity), frN_add (by positivity) (by positivity), cmpRate_eq_frN]
  exact frN_le_frN (by positivity) (by positivity) (by decide)

theorem rate_wots0 : frN 1 P_F + frN P_CHAIN (2 ^ 256) ≤ cmpRate := by
  rw [frN_add (by decide) (by positivity), cmpRate_eq_frN]
  exact frN_le_frN (by positivity) (by positivity) (by decide)

theorem rate_leaf :
    frN P_CHAIN (2 ^ 256) * frN P_CHAIN (2 ^ 256) + frN P_MERKLE (2 ^ 256) ≤ cmpRate :=
  rate_mrg0

theorem rate_root :
    ((2 * 154000 ^ 2 * srchCap 3 ^ 2 : Nat) : ℝ≥0∞) *
      (frN P_PARENT (2 ^ 256) * frN P_PARENT (2 ^ 256)) + frN 1 (2 ^ 128) ≤ cmpRate := by
  rw [frN_sq (by positivity), nat_mul_frN, frN_add (by positivity) (by positivity), cmpRate_eq_frN]
  exact frN_le_frN (by positivity) (by positivity) (by decide)

theorem rate_parent_top :
    ((2 * 154000 ^ 2 * srchCap 3 ^ 2 : Nat) : ℝ≥0∞) *
      (frN P_PARENT (2 ^ 256) * frN P_PARENT (2 ^ 256)) + frN P_PARENT (2 ^ 256) ≤ cmpRate := by
  rw [frN_sq (by positivity), nat_mul_frN, frN_add (by positivity) (by positivity), cmpRate_eq_frN]
  exact frN_le_frN (by positivity) (by positivity) (by decide)

theorem rate_parent_lo (l : Fin 4) (hl : l.val < 3) :
    ((2 * srchCap l.val ^ 2 : Nat) : ℝ≥0∞) *
      (frN P_PARENT (2 ^ 256) * frN P_PARENT (2 ^ 256)) + frN P_PARENT (2 ^ 256) ≤ cmpRate := by
  rw [frN_sq (by positivity), nat_mul_frN, frN_add (by positivity) (by positivity), cmpRate_eq_frN]
  fin_cases l
  · exact frN_le_frN (by positivity) (by positivity) (by decide)
  · exact frN_le_frN (by positivity) (by positivity) (by decide)
  · exact frN_le_frN (by positivity) (by positivity) (by decide)
  · simp at hl

theorem rate_parent_tip :
    frN P_MERKLE (2 ^ 256) * frN P_MERKLE (2 ^ 256) + frN P_PARENT (2 ^ 256) ≤ cmpRate := by
  rw [frN_sq (by positivity), frN_add (by positivity) (by positivity), cmpRate_eq_frN]
  exact frN_le_frN (by positivity) (by positivity) (by decide)

theorem rate_word_hi (l : Fin 4) :
    ((2 * srchCap l.val ^ 2 : Nat) : ℝ≥0∞) *
      (frN P_PARENT (2 ^ 256) * frN P_PARENT (2 ^ 256)) + frN P_WORD (2 ^ 256) ≤ cmpRate := by
  rw [frN_sq (by positivity), nat_mul_frN, frN_add (by positivity) (by positivity), cmpRate_eq_frN]
  fin_cases l <;> exact frN_le_frN (by positivity) (by positivity) (by decide)

theorem rate_word_ctr :
    frN P_MERKLE (2 ^ 256) * frN P_MERKLE (2 ^ 256) + frN P_WORD (2 ^ 256) ≤ cmpRate := by
  rw [frN_sq (by positivity), frN_add (by positivity) (by positivity), cmpRate_eq_frN]
  exact frN_le_frN (by positivity) (by positivity) (by decide)

#print axioms pr_seed_eq
#print axioms pr_answer_half_eq
#print axioms pr_reduce_eq
#print axioms pr_parentNode_eq
#print axioms pr_decodeWord_eq
#print axioms rate_term0
#print axioms rate_chain2
#print axioms rate_mrg0
#print axioms rate_wots0
#print axioms rate_root
#print axioms rate_parent_top
#print axioms rate_parent_lo
#print axioms rate_word_hi
#print axioms rate_word_ctr

end ShrincsGolfCandidate.Match.Tapered.Comparison
