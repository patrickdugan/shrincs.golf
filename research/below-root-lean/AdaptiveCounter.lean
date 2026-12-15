import AdaptiveBudget
import UpperVisits

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Contest TableCharge UpperTree
open S2795.Budgets (tableDraw)
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 550000
noncomputable section

variable (D : Finset Query) (sk : SecretKey) (strategy : Option Top → Script)
  (rem sr : ℕ) (env : Point → Answer)

/-- The actual success test can depend on the counter's ordered
transcript, even when the tested address is read by that counter. -/
theorem counter_redraw (u : CounterSite D) (f : Tab D) (y : Answer)
    (hit : u.hit (Function.update f u.q y)) :
    history D u.p u.t u.sib f = history D u.p u.t u.sib (Function.update f u.q y) ∧
      u.test (history D u.p u.t u.sib f) y := by
  unfold CounterSite.hit at hit
  rw [Function.update_self] at hit
  let g := oracle D (Function.update f u.q y)
  have alt : ∀ x, x ≠ asQuery (HT.wordBlock u.p 0 u.ctr u.r) →
      oracle D f x = g x := by
    rw [← u.hq]
    exact fun x hx => (redraw_other D u.q f y x hx).symm
  have inv : history D u.p u.t u.sib f =
      history D u.p u.t u.sib (Function.update f u.q y) := by
    by_cases ne : u.r ≠ u.t
    · exact changed_counter_trace g _ u.p u.r u.t u.sib u.ctr u.hc ne alt
    obtain ⟨xs,c,hw,hj,hn⟩ := hit.2.resolve_left ne
    have atq : g (asQuery (HT.wordBlock u.p 0 u.ctr u.r)) = y := by
      rw [← u.hq]
      simp [g,oracle,S2795.Budgets.extend,u.q.property]
    have eq : u.t = u.r := (not_not.mp ne).symm
    rw [eq] at hn ⊢
    exact fresh_counter_trace g _ u.p u.r u.sib u.s u.ctr c xs u.hc
      (atq.symm ▸ hw) hj hn alt
  exact ⟨inv,inv.symm ▸ hit.1⟩

/-- Select sites using the external transcript, with a different
site per cell. A visible change can still be charged to a reference
counter if the successful redraw preserves its history. -/
def trial (site : (u : D) → CounterSite D) (u : D) (f : Tab D) :=
  address u.val = none ∧ u ∈ observed D sk strategy rem sr env f ∧ (site u).q = u ∧ (site u).hit f

def sensitive (site : (u : D) → CounterSite D) (f : Tab D) : Finset D := by
  classical
  exact Finset.univ.filter fun u =>
    u ∉ observed D sk strategy rem sr env f ∧ internal D sk strategy rem sr env u f ∧
    changes D sk strategy rem sr env u f ∧
    ∃ y, trial D sk strategy rem sr env site u (Function.update f u y)

def billed (site : D → CounterSite D) (f : Tab D) : Finset D :=
  (observed D sk strategy rem sr env f ∪ sensitive D sk strategy rem sr env site f).filter
    fun u => (site u).q = u

theorem counter_budget (site : D → CounterSite D) :
    Pr[fun f => ∃ u, trial D sk strategy rem sr env site u f | tableDraw D] ≤
      expectedValue (tableDraw D) fun f =>
        ∑ u ∈ billed D sk strategy rem sr env site f,
          (site u).fee f := by
  classical
  apply joint D _ (trial D sk strategy rem sr env site) _ (fun _ h => h)
  intro f
  let pool := billed D sk strategy rem sr env site f
  let fee := fun u => Pr[fun y => trial D sk strategy rem sr env site u
    (Function.update f u y) | ($ᵗ Answer : ProbComp _)]
  have mem (u : D) (y : Answer) (h : trial D sk strategy rem sr env site u
      (Function.update f u y)) : u ∈ pool := by
    refine Finset.mem_filter.mpr ⟨?_,h.2.2.1⟩
    apply Finset.mem_union.mpr
    apply or_iff_not_imp_left.mpr
    intro hn
    have hc := (move_or_change D sk strategy rem sr env u f y h.1 h.2.1).resolve_left hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn,
      changed_read D sk strategy rem sr env u f hc,hc,y,h⟩
  rw [← Finset.sum_subset (Finset.subset_univ pool) (f := fee) (by
    intro u _ hu
    have he : (fun y => trial D sk strategy rem sr env site u (Function.update f u y))
        = (fun _ => False) := by
      funext y
      exact propext ⟨fun h => hu (mem u y h),False.elim⟩
    unfold fee
    rw [he]
    simp)]
  refine Finset.sum_le_sum fun u _ => ?_
  apply probEvent_mono
  intro y _ h
  exact (counter_redraw D (site u) f y (by rw [h.2.2.1]; exact h.2.2.2)).2

#print axioms counter_redraw
#print axioms counter_budget
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
