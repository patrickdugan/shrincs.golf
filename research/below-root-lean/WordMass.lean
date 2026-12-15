import SmallRank
import ShrincsGolfCandidate.S2795.RedBillMass

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open S2795 S2795.Red
open Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] HT.unrank HT.selectDigit coef HT.decodeWord
namespace Ring

/-- Rank intervals narrow to one digit because the prefix sums bracket the target. -/
theorem one_bracket {l n target a b : ℕ} (hb : Bracket l n target a b) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ Bracket l n target i i := by
  by_cases he : a = b
  · subst a
    exact ⟨b,le_rfl,le_rfl,hb⟩
  have hl := hb.le
  by_cases h : target ≤ pref l n (a+1)
  · exact ⟨a,le_rfl,hl,⟨le_rfl,hb.left_lt,h⟩⟩
  obtain ⟨i,hi,hj,hb'⟩ := one_bracket (a := a+1) (b := b) (l := l) (n := n) (target := target)
    ⟨by omega,lt_of_not_ge h,hb.right_ge⟩
  exact ⟨i,by omega,hj,hb'⟩
termination_by b-a
decreasing_by omega

theorem unrank_injective {l n t r s : ℕ} (hl : l < 4) (hn : n ≤ L l) (ht : t ≤ V l)
    (hr : r < coef (w l) n t) (hs : s < coef (w l) n t)
    (he : HT.unrank (w l) n t r = HT.unrank (w l) n t s) : r = s := by
  induction n generalizing t r s with
  | zero => exact (done_spec hl ht hr).2.trans (done_spec hl ht hs).2.symm
  | succ n ih =>
    have hn' : n < L l := hn
    obtain ⟨i,hi,hit,hi'⟩ := one_bracket (initial_bracket hl hn' ht hr)
    obtain ⟨j,hj,hjt,hj'⟩ := one_bracket (initial_bracket hl hn' ht hs)
    obtain ⟨h₁,h₂,-⟩ := digit_spec hl hn' ht hr hi hit hi'
    obtain ⟨h₃,h₄,-⟩ := digit_spec hl hn' ht hs hj hjt hj'
    rw [h₁,h₃,List.cons.injEq] at he
    have h := he.1
    have hij : i = j := by omega
    subst j
    have hx := ih (by omega) (by omega) h₂ h₄ he.2
    have a₁ := hi'.right_ge
    have a₂ := hj'.right_ge
    unfold need at hx a₁ a₂
    rw [window hl hn' ht] at hr hs
    omega

theorem word_injective {l r s : ℕ} (hl : l < 4) (hr : r < NX l) (hs : s < NX l)
    (he : HT.unrank (w l) (L l) (V l) r = HT.unrank (w l) (L l) (V l) s) : r = s :=
  unrank_injective hl le_rfl le_rfl (origin_rank hl hr) (origin_rank hl hs) he

/-- A specified decoded word and carry at any of the four Tapered HT levels. -/
theorem one_word {l : ℕ} (hl : l < 4) (c : ℕ) (ds : List ℕ) :
    Pr[fun x : BitVec 256 => HT.decodeWord l x = some (ds,c) | ($ᵗ BitVec 256)] ≤
      fr KH (2^144) := by
  classical
  have hM : 0 < CT l * NX l := by interval_cases l <;> decide
  have hcap : KH * (CT l * NX l) ≤ 2^144 := by interval_cases l <;> decide
  have hN : 0 < NX l := Nat.pos_of_mul_pos_left hM
  by_cases hex : ∃ r < NX l, HT.unrank (w l) (L l) (V l) r = ds
  swap
  · rw [probEvent_eq_zero_iff.mpr]
    · exact bot_le
    intro x _ hx
    simp only [HT.decodeWord] at hx
    split_ifs at hx
    exact hex ⟨_, Nat.mod_lt _ hN, congrArg Prod.fst (Option.some.inj hx)⟩
  obtain ⟨r,hr,rfl⟩ := hex
  set M := CT l * NX l with hMd
  refine (probEvent_uniform_toNat_le 256 (fun n =>
    (n % 2^144 < KH * M ∧ n % 2^144 % M = r + c * NX l) ∧ True) _ ?_).trans ?_
  · intro x hx
    simp only [HT.decodeWord] at hx
    split_ifs at hx with h₁ h₂
    obtain ⟨he,hc⟩ := Prod.mk.inj (Option.some.inj hx)
    have h₃ := word_injective hl (Nat.mod_lt _ hN) hr he
    refine ⟨⟨by rwa [hMd,← Nat.mul_assoc],?_⟩,trivial⟩
    rw [hMd,Nat.mul_comm (CT l),Nat.mod_mul,hc,h₃,Nat.mul_comm (NX l)]
  · have hc := card_range_mul_filter (2^144)
      (fun y => y < KH * M ∧ y % M = r + c * NX l) (fun _ => True) (2^112)
    rw [← pow_add,card_true] at hc
    have hwin : ((Finset.range (2^144)).filter
        (fun y => y < KH * M ∧ y % M = r + c * NX l)).card ≤ KH := by
      by_cases hb : r + c * NX l < M
      · exact (Bgs4.Security.WaveD.HitMult.card_mod_window hb hcap).le
      · rw [Finset.filter_false_of_mem fun y _ (a : y < KH * M ∧ y % M = r + c * NX l) =>
          hb (a.2 ▸ Nat.mod_lt _ hM)]
        exact Nat.zero_le _
    have hle := hc.trans_le (Nat.mul_le_mul_right _ hwin)
    refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right (2^256) hle)).trans ?_
    refine fr_le_fr (by positivity) (by positivity) ?_
    rw [show (2 : Nat)^256 = 2^144 * 2^112 from (pow_add 2 144 112)]
    exact le_of_eq (by ring)

end Ring
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
