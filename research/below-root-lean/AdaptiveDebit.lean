import AdaptiveAllowance

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Contest TableCharge UpperTree
open S2795.Budgets (tableDraw)
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 700000
noncomputable section

variable (D : Finset Query) (sk : SecretKey) (strategy : Option Top → Script)
  (rem sr : ℕ) (env : Point → Answer)
  (test : D → Tab D → Answer → Prop) (site : D → CounterSite D)

local notation "A" => payable D sk strategy rem sr env test site
local notation "V" => observed D sk strategy rem sr env
local notation "P" => jointFee D test site

/-- Exactly the unpaid, newly visible addresses. -/
def unseen (funded : Tab D → Finset D) (f : Tab D) :=
  (A f \ funded f) \ V f

theorem unseen_change (funded : Tab D → Finset D) (f : Tab D) (u : D)
    (hu : u ∈ unseen D sk strategy rem sr env test site funded f) :
    changes D sk strategy rem sr env u f ∧ internal D sk strategy rem sr env u f := by
  obtain ⟨h,n⟩ := Finset.mem_sdiff.mp hu
  exact payable_internal D sk strategy rem sr env test site f u (Finset.mem_sdiff.mp h).1 n

/-- Allow any charges for reserved offers up to their total saving.
The count hypothesis taxes only changes not absorbed by free visits.
The reference table may select all three budgets. -/
theorem adaptive_debit (funded : Tab D → Finset D)
    (free : Tab D → ℕ) (saving : Tab D → ℝ≥0∞) (rate : ℝ≥0∞)
    (hr : rate = ENNReal.ofReal ((2^59+135) / (135*2^179)))
    (full : ∀ f, ∀ u ∈ A f \ funded f, P u f ≤ rate)
    (paid : ∀ f, ∑ u ∈ A f ∩ funded f, P u f ≤ saving f)
    (external : ∀ f, ((A f \ funded f) ∩ V f).card ≤ free f)
    (sensitiveCap : ∀ f, 28445 *
      ((unseen D sk strategy rem sr env test site funded f).card -
        (free f - ((A f \ funded f) ∩ V f).card)) ≤ rem) :
    Pr[fun f => ∃ u, eitherHit D sk strategy rem sr env test site u f | tableDraw D] ≤
      (expectedValue (tableDraw D) fun f => rate * free f + saving f) +
        ENNReal.ofReal ((rem : ℝ) / (30000 * 2^127)) := by
  refine (union_budget D sk strategy rem sr env test site).trans ?_
  have h : Pr[⊥ | tableDraw D] = 0 := by simp [tableDraw]
  rw [← expectedValue_const h (ENNReal.ofReal _),← expectedValue_add]
  apply expectedValue_mono_of_support
  intro f _
  apply charge_split (A f) (funded f) (fun u => P u f) rate (saving f) hr
    (free f) rem (full f) (paid f)
  have hc := Finset.card_sdiff_add_card_inter (A f \ funded f) (V f)
  have he := external f
  have hs := sensitiveCap f
  unfold unseen at hs
  rw [show (A f \ funded f).card - free f =
    ((A f \ funded f) \ V f).card - (free f - ((A f \ funded f) ∩ V f).card) by omega]
  exact hs

#print axioms unseen_change
#print axioms adaptive_debit
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
