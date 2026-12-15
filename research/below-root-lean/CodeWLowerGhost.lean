import CodeWLowerAdaptive

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open S2795.Red (asked asked_bind asked_hQuery asked_pure)
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ftsRoundsM ftsVerifyRoundsM ftsSignM walk Route.index
  Route.sibling wire address base decode known makeTopM

variable (h : Hash) (seed : Seed) (t : Contest.Top) (adv : Adversary sizes) (n : ℕ)
  (a : Message → Answer) (f : Fibers) (v : Values) (P : Bgs4.Ext2899.R97.Prm Counter Digest)
namespace Ring
variable (r : Route)
open Bgs4.Security.WaveD.Kernel (fr fr_le_fr)
open S2795.Red (card_range_mul_filter card_true probEvent_uniform_toNat toNat_extract)
open Bgs4.Ext2899.R97 (ev_const ev_const_mul)
open Bgs4.Security.WaveD.Kernel (fr_add fr_ne_top)

namespace Inspection

variable (F : Answer → Node) (d : ℕ) (target : Node)

/-- Continue on the independent answer even at a hidden input.
Only output matches and the policy itself stop this transcript. -/
noncomputable def ghost : Inspection → ENNReal
  | .done => 0
  | .test _ k => 1 + expectedValue fresh fun a =>
      if reduce d a = target then 0 else ghost (k a)

theorem ghost_first
    (hit : ∀ x, Pr[fun z => F z.1 = x ∨ reduce d z.2 = target | twoDraws] ≤ rate)
    (s : Inspection) (S : Finset Node) :
    weighed F d target true S s ≤ rate * ghost d target s := by
  induction s generalizing S with
  | done => simp only [weighed,play,ite_self,ev_const,ghost,mul_zero,le_refl]
  | test x k ih =>
    rw [step,if_pos rfl,ghost,mul_add,mul_one]
    refine add_le_add ((probEvent_mono ?_).trans (hit x)) ?_
    · exact fun _ _ hx => hx.2
    rw [← ev_const_mul]
    apply expectedValue_mono_of_support
    intro a _
    by_cases ha : reduce d a = target
    · rw [if_pos ha,if_pos ha,mul_zero]
    · rw [if_neg ha,if_neg ha]
      exact ih a (insert x S)

theorem ghost_cap {m : ℕ} {s : Inspection} {S : Finset Node} (hs : FreshUntil m S s) :
    ghost d target s ≤ ↑(m+1-S.card) := by
  induction hs with
  | done => exact zero_le
  | @test S x k hx hm _ ih =>
    rw [ghost]
    have hb : (expectedValue fresh fun a => if reduce d a = target then 0 else ghost d target (k a)) ≤
        ↑(m+1-(insert x S).card) := by
      rw [← ev_const fresh ↑(m+1-(insert x S).card)]
      apply expectedValue_mono_of_support
      intro a _
      split
      · exact zero_le
      · exact ih a
    refine (add_le_add le_rfl hb).trans ?_
    rw [Finset.card_insert_of_notMem hx,← Nat.cast_one (R := ENNReal),← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)

theorem terminal_mass (i : ℕ) (x : Node) :
    Pr[fun z => halfOut i z.1 = x ∨ reduce guardRadix z.2 = target | twoDraws] ≤ rate := by
  have h := terminal_adjusted i ∅ (by simp) x target
  simp only [Finset.notMem_empty,not_false_eq_true,true_and] at h
  exact h.trans (mul_le_of_le_one_right' probEvent_le_one)

theorem chain_mass (hd : d = chainRadix ∨ d = guardRadix) (x : Node) :
    Pr[fun z => reduce d z.1 = x ∨ reduce chainRadix z.2 = target | twoDraws] ≤ rate := by
  refine (probEvent_or_le twoDraws (fun z => reduce d z.1 = x)
    (fun z => reduce chainRadix z.2 = target)).trans (le_trans ?_
    (two_chains _ _ hd (Or.inl rfl) x target))
  have h₁ := joint_independent (fun a => reduce d a = x) (fun _ => True)
  have h₂ := joint_independent (fun _ => True) (fun a => reduce chainRadix a = target)
  simp only [true_and,and_true] at h₁ h₂
  rw [h₁,h₂]
  exact add_le_add (mul_le_of_le_one_right' probEvent_le_one)
    (mul_le_of_le_one_left' probEvent_le_one)

theorem terminal_ghost (i : ℕ) (s : Inspection) :
    expectedValue fresh (fun u => play (halfOut i) guardRadix target true u s) ≤
      rate * ghost guardRadix target s := by
  simpa only [weighed,Finset.notMem_empty,if_false] using
    ghost_first _ _ _ (terminal_mass target i) s ∅

theorem chain_ghost (hd : d = chainRadix ∨ d = guardRadix) (s : Inspection) :
    expectedValue fresh (fun u => play (reduce d) chainRadix target true u s) ≤
      rate * ghost chainRadix target s := by
  simpa only [weighed,Finset.notMem_empty,if_false] using
    ghost_first _ _ _ (chain_mass d target hd) s ∅

theorem terminal_cap (i : ℕ) {q : ℕ} (hq : 0 < q)
    {s : Inspection} (hs : FreshUntil (q-1) ∅ s) :
    expectedValue fresh (fun u => play (halfOut i) guardRadix target true u s) ≤ rate * q := by
  refine (terminal_ghost target i s).trans (mul_le_mul_right ?_ _)
  simpa only [Nat.sub_add_cancel hq,Finset.card_empty,Nat.sub_zero] using ghost_cap guardRadix target hs

theorem chain_cap (hd : d = chainRadix ∨ d = guardRadix) {q : ℕ} (hq : 0 < q)
    {s : Inspection} (hs : FreshUntil (q-1) ∅ s) :
    expectedValue fresh (fun u => play (reduce d) chainRadix target true u s) ≤ rate * q := by
  refine (chain_ghost d target hd s).trans (mul_le_mul_right ?_ _)
  simpa only [Nat.sub_add_cancel hq,Finset.card_empty,Nat.sub_zero] using ghost_cap chainRadix target hs

/-- In general the independent ledger cannot be replaced by the
actual one using monotonicity. Here two distinct candidates suffice. -/
def twoCandidates : Inspection :=
  .test 0 (fun _ => .test 1 (fun _ => .done))

theorem ghost_strict :
    expectedValue fresh (fun u => play (halfOut 0) guardRadix target false u twoCandidates) <
      ghost guardRadix target twoCandidates := by
  classical
  have hp := next_price target
  have hreach :
      (expectedValue fresh fun u => expectedValue fresh fun a =>
        if halfOut 0 u = 0 ∨ reduce guardRadix a = target then 0 else 1) =
      Pr[fun z => second target z.1 z.2 | twoDraws] := by
    rw [← expectedValue_ite_one,twoDraws,expectedValue_bind]
    apply expectedValue_congr_of_support
    intro u _
    rw [expectedValue_map]
    apply expectedValue_congr_of_support
    intro a _
    by_cases hu : halfOut 0 u = 0
    · simp [second,hu]
    · simp only [second,hu,if_false,false_or]
      by_cases ha : reduce guardRadix a = target <;> simp [ha]
  have hy :
      (expectedValue fresh fun a => if reduce guardRadix a = target then 0 else 1) =
      Pr[fun a => reduce guardRadix a ≠ target | fresh] := by
    rw [← expectedValue_ite_one]
    apply expectedValue_congr_of_support
    intro a _
    by_cases ha : reduce guardRadix a = target <;> simp [ha]
  simp only [twoCandidates,play,ghost,Bool.false_eq_true,if_false,ite_self,
    ev_const,add_zero,expectedValue_add]
  rw [hreach,hy]
  exact ENNReal.add_lt_add_left ENNReal.one_ne_top hp

end Inspection

end Ring
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
