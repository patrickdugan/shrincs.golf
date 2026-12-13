import ShrincsGolfCandidate.Match.NumSheet
import ShrincsGolfCandidate.Match.Next60Num
import ShrincsGolfCandidate.Match.UnsentLeak3
import ShrincsGolfCandidate.Match.UnsentSignTree
import ShrincsGolfCandidate.Match.CovClose
import ShrincsGolfCandidate.S2795.BudFTab

/- The single-tier fold uses the accepted word counts NS. Each root list
   allows 100 offers beyond CR for short lists and twins. -/
namespace Match2769

/-- `Sheet.caps` and `htMaxCtr_lt` -/
theorem caps : ∀ l < 4, 2 * B l * 6931471808 * (2^144)^2 ≤ (2 * (KH * NS l) * 2^144 + (KH * NS l)^2) * CR l * 10000000000 ∧ CR l < 2^24 := by decide +kernel

end Match2769

namespace Next60

/-- `Sheet.caps` and `htMaxCtr_lt` -/
theorem caps : ∀ l < 4, 2 * B l * 6931471808 * (2^144)^2 ≤ (2 * (KH * NS l) * 2^144 + (KH * NS l)^2) * CR l * 10000000000 ∧ CR l < 2^24 := Match2769.caps

end Next60

/-!
# Failure of one leaf when three counters are not sent (`UnsentFail.lean`)

`unsent_le`: the searches below the leaves of layers 1 to 3 (`Leak.unsent_law`); layer 0 (no counter at 2,760) is `Leak.unsent_le_all` of `UnsentLeak5.lean`. Both are at most `pF`, the failure chance of the sheet:
`mTop` is the old counter cap plus 100, and these 100 pairs pay for the lists.
-/

namespace ShrincsGolfCandidate.S2769.CapU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind compBlocks_seqM eval_seqM)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono)
open scoped BigOperators ENNReal

open ShrincsGolfCandidate.S2769.Red (WotsLeaf wotsLeafAt TreeN htTreeBits_succ)
open ShrincsGolfCandidate.CodeW (card_choice)
open ShrincsGolfCandidate.S2795.BudF (Good Skip good_not_skip Miss pr pr_miss_le pr_bits pr_add_not pr_le_one pr_mono pr_and_le pr_or_le ov ov_neg ov_pos pr_equiv pr_exists_le pr_false
  pr_le_ov pr_none_le EB pr_EB_le exists_draw fibre_mono fuel_aux total_num)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_pow qE_one qE_nat qE_div)

attribute [local instance 10] Classical.propDecidable

/-- Failure chance of a leaf of layer `l`. -/
noncomputable def pF (l : Nat) : ℝ≥0∞ := ENNReal.ofReal (S2769.Tail.pR l)

/-- Sheet and scheme agree. `CR` is the old counter cap. -/
theorem kn : ∀ l < 4, Match2769.KH = K_HIT_144 ∧ Match2769.NS l = N_SKIP l ∧ Match2769.B l = htB l ∧ if l = 0 then Match2769.CR l + 100 = mTop 4 else Match2769.CR l + 100 = mTop (l - 1) := by
  decide +kernel
theorem caps_ok : ∀ l < 4, 2 * htB l * 6931471808 * (2^144)^2 ≤ (2 * (K_HIT_144 * N_SKIP l) * 2^144 + (K_HIT_144 * N_SKIP l)^2) * Match2769.CR l * 10000000000 := by
  intro l hl
  obtain ⟨e1, e2, e4, -⟩ := kn l hl
  rw [← e1, ← e2, ← e4]
  exact (Match2769.caps l hl).1

/-- Share of counter answers that the signer takes. -/
def hit (l : Nat) : ℚ := (K_HIT_144 * N_SKIP l : Nat) / 2 ^ 144

theorem hit_nn (l : Nat) : 0 ≤ hit l := by unfold hit; positivity

theorem hit_le {l : Nat} (hl : l < 4) : hit l ≤ 1 := by
  revert l; decide +kernel

theorem miss_pow {l : Nat} (hl : l < 4) : qE (1 - hit l) ^ Match2769.CR l ≤ qE (1 / 2 ^ htB l) := by
  rw [← qE_pow (sub_nonneg.mpr (hit_le hl))]
  apply ENNReal.ofReal_le_ofReal
  have h := caps_ok l hl
  have h0 : (0 : ℝ) ≤ (hit l : ℝ) := by exact_mod_cast hit_nn l
  have h1 : (hit l : ℝ) ≤ 1 := by exact_mod_cast hit_le hl
  push_cast
  rw [← one_div_pow]
  refine S2795.Budgets.SignV.one_sub_pow_le h0 h1 ?_
  have hR : 2 * (htB l : ℝ) * 6931471808 * ((2 : ℝ) ^ 144) ^ 2 ≤
      (2 * ((K_HIT_144 * N_SKIP l : Nat) : ℝ) * 2 ^ 144 + ((K_HIT_144 * N_SKIP l : Nat) : ℝ) ^ 2) * (Match2769.CR l : ℝ) * 10000000000 := by
    exact_mod_cast h
  have e : (hit l : ℝ) = ((K_HIT_144 * N_SKIP l : Nat) : ℝ) / 2 ^ 144 := by unfold hit; push_cast; rfl
  rw [e]
  generalize K_HIT_144 * N_SKIP l = B at hR ⊢
  have hA : (0 : ℝ) < 2 ^ 144 := by positivity
  generalize (2 : ℝ) ^ 144 = A at hR hA ⊢
  have e2 : ((B : ℝ) / A + ((B : ℝ) / A) ^ 2 / 2) * Match2769.CR l = ((2 * B * A + B ^ 2) * Match2769.CR l) / (2 * A ^ 2) := by field_simp
  rw [e2, le_div_iff₀ (by positivity)]
  nlinarith

def skq (l : Nat) : ℚ := Match2769.q l / 10 ^ 7
theorem skq_nn (l : Nat) : 0 ≤ skq l := by unfold skq; positivity

theorem skips_ok : ∀ l < 4, N_SKIP l ≤ N_HTX l ∧ (N_HTX l - N_SKIP l) * 10 ^ 7 ≤ Match2769.q l * N_HTX l := by decide +kernel

section
variable {l t : Nat} (hl : l < 4) (ht : t < htCarryT l)
include hl ht

theorem pr_good : pr (Good (decodeHWotsTarget l t) (skipOK l)) = qE (hit l) := by
  have h := Bud.card_target hl ht fun v => skipOK l v = true
  rw [Bud.ranks_skip hl] at h
  generalize hm : 2 ^ 112 = m at h
  refine pr_bits _ hm.symm (Eq.trans (congrArg Finset.card ?_) h)
  ext u; simp only [Finset.mem_filter, Good, Skip]

theorem pr_skip : pr (Skip (decodeHWotsTarget l t) (skipOK l)) = qE ((K_HIT_144 * (N_HTX l - N_SKIP l) : Nat) / 2 ^ 144) := by
  have h := Bud.card_target hl ht fun v => ¬ skipOK l v = true
  have hn := Finset.card_filter_add_card_filter_not (s := Finset.range (N_HTX l)) fun r => skipOK l (unrankWots l r) = true
  rw [Bud.ranks_skip hl, Finset.card_range] at hn
  rw [show ((Finset.range (N_HTX l)).filter fun r => ¬ skipOK l (unrankWots l r) = true).card = N_HTX l - N_SKIP l by omega] at h
  generalize hm : 2 ^ 112 = m at h
  refine pr_bits _ hm.symm (Eq.trans (congrArg Finset.card ?_) h)
  ext u; simp only [Finset.mem_filter, Good, Skip]

theorem pr_not_good : pr (fun u => ¬ Good (decodeHWotsTarget l t) (skipOK l) u) = qE (1 - hit l) := by
  have h := pr_add_not (Good (decodeHWotsTarget l t) (skipOK l))
  rw [pr_good hl ht] at h
  have h1 : qE (hit l) + qE (1 - hit l) = 1 := by rw [← qE_add (hit_nn l) (sub_nonneg.2 (hit_le hl)), add_sub_cancel, qE_one]
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans h1.symm)

theorem skip_share : pr (Skip (decodeHWotsTarget l t) (skipOK l)) ≤
    qE (skq l) * (pr (Good (decodeHWotsTarget l t) (skipOK l)) + pr (Skip (decodeHWotsTarget l t) (skipOK l))) := by
  have hn : N_SKIP l ≤ N_HTX l := skips_ok l hl |>.1
  have h := (skips_ok l hl).2
  have h2 : ((N_HTX l - N_SKIP l : Nat) : ℚ) * 10 ^ 7 ≤ Match2769.q l * N_HTX l := by exact_mod_cast h
  rw [pr_good hl ht, pr_skip hl ht, ← qE_add (hit_nn l) (by positivity), ← qE_mul (skq_nn l)]
  apply qE_mono
  unfold hit skq
  rw [← add_div, ← Nat.cast_add, ← Nat.mul_add, Nat.add_sub_cancel' hn, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Nat.cast_mul, Nat.cast_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℚ) K_HIT_144]

end

/-! Layer 0 has no counter search at 2,760: its few-time top offers `mTop 4 = CR 0 + 100` pairs (`kn`). The bound of that search is `Leak0.fail0`
(`Unsent0Law.lean`), and `Leak.unsent_le_all` (`UnsentLeak5.lean`) joins it with `unsent_le`. The old `miss_le` (counter search, `htMaxCtr 0` tries) is gone. -/

theorem rho_hit {l : Nat} (hl : l < 4) : Red.Leak.rho (accU (skipOK l) l 0) = qE (1 - hit l) := by
  rw [Red.Leak.rho_eq hl]
  refine congrArg ENNReal.ofReal ?_
  unfold hit
  rw [Nat.cast_mul (K_HIT_144 * N_SKIP l)]
  generalize K_HIT_144 * N_SKIP l = y
  push_cast
  ring

/-- **Short lists, twins, refused words and `mTop` rejected offers together**: 100 offers more than the sheet's `CR` pay for everything but the rejected offers. -/
theorem law_le {l : Nat} (hl : l < 3) : ENNReal.ofReal (Signer.eU l) + Red.Leak.rho (accU (skipOK (l + 1)) (l + 1) 0) ^ mTop l ≤ pF (l + 1) := by
  have h4 : l + 1 < 4 := by omega
  have hm : Match2769.CR (l + 1) + 100 = mTop l := by have := (kn _ h4).2.2.2; rwa [if_neg (by omega)] at this
  have hr := (Red.Leak.rho_bounds h4 (by omega)).2
  have h1 : Red.Leak.rho (accU (skipOK (l + 1)) (l + 1) 0) ^ mTop l ≤ ENNReal.ofReal (1 / 2 ^ htB (l + 1) * (599 / 600)) := by
    rw [← hm, pow_add, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' ?_ ?_
    · rw [rho_hit h4]
      refine (miss_pow h4).trans (le_of_eq (congrArg ENNReal.ofReal ?_))
      push_cast; rfl
    · refine (pow_le_pow_left₀ bot_le hr 100).trans ?_
      rw [← ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine (add_le_add le_rfl h1).trans ?_
  rw [← ENNReal.ofReal_add (Signer.eU_nonneg _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold S2769.Tail.pR
  rw [show S2769.Sheet.B (l + 1) = htB (l + 1) from (kn _ h4).2.2.1, ← one_div]
  have h2 := Signer.eU_room hl
  have h3 : (0 : ℝ) ≤ ((Match2769.q (l + 1) : ℝ) / 10 ^ 7) ^ 14 := by positivity
  have h5 : (0 : ℝ) ≤ 1 / 2 ^ htB (l + 1) := by positivity
  linarith

/-- **Chance that the search below a leaf of layers 1 to 3 fails.** -/
theorem unsent_le (w : WotsLeaf) (h0 : w.l.val ≠ 0) :
    Pr[fun f : Red.TimeN → BitVec 256 => Red.pairU (skipOK w.l.val) (Red.stream f) w = none | $ᵗ (Red.TimeN → BitVec 256)] ≤ pF w.l.val := by
  have hl := w.l.isLt
  have h := law_le (l := w.l.val - 1) (by omega)
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at h
  exact (Red.Leak.unsent_law w h0).2.trans h

end ShrincsGolfCandidate.S2769.CapU
