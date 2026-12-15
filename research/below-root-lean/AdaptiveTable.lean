import AdaptiveTrace

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Contest TableCharge
open S2795.Budgets (tableDraw)
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 500000
noncomputable section

variable (D : Finset Query) (a : Program) (p : Script) (rem sr : ℕ)

def oracle (f : Tab D) : Hash := S2795.Budgets.extend D ∅ f

/-- Message cells are supplied by an arbitrary fixed environment. All
other responses come from the same table evaluated inside the signer. -/
def replyAt (env : Point → Answer) (f : Tab D) : Hash :=
  fun q => (address q).elim (oracle D f q) env

variable (env : Point → Answer)

def queries (f : Tab D) :=
  others (replyAt D env f) (signer (oracle D f) a) p rem sr

def visits (f : Tab D) : Finset D :=
  Finset.univ.filter fun u => u.val ∈ queries D a p rem sr env f

theorem visit_cap (f : Tab D) : (visits D a p rem sr env f).card ≤ rem := by
  have bound (b : Hash) (s : Signer) (z : Script) (n k : ℕ) :
      (others b s z n k).length ≤ n := by
    induction z generalizing n k with
    | finish => simp [others]
    | hash u next ih =>
      cases n with
      | zero => simp [others]
      | succ n =>
        have h := ih (b u) n k
        rw [others]
        cases address u <;> simp <;> omega
    | sign m next ih =>
      cases n with
      | zero => simp [others]
      | succ n =>
        cases k with
        | zero => simp [others]
        | succ k =>
          rw [others]
          exact (ih _ _ _).trans (Nat.le_succ _)
  refine le_trans (b := (queries D a p rem sr env f).toFinset.card) ?_
    ((List.toFinset_card_le _).trans (bound _ _ _ _ _))
  refine Finset.card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
  intro q hq
  exact List.mem_toFinset.mpr (Finset.mem_filter.mp hq).2

def reached (u : D) (f : Tab D) : Prop :=
  address u.val = none ∧ first u.val (replyAt D env f) (oracle D f) a p rem sr

theorem stable (u : D) (f : Tab D) (y : Answer)
    (h : reached D a p rem sr env u (Function.update f u y)) :
    reached D a p rem sr env u f := by
  have hop : ∀ x, x ≠ u.val →
      oracle D f x = oracle D (Function.update f u y) x := by
    intro x hx
    by_cases e : x ∈ D
    · have hn : (⟨x,e⟩ : D) ≠ u := fun he => hx (congrArg Subtype.val he)
      simp [oracle,S2795.Budgets.extend,e,Function.update_of_ne hn]
    · simp [oracle,S2795.Budgets.extend,e]
  refine ⟨h.1,first_move _ _ _ _ _ _ _ _ _ ?_ hop h.2⟩
  intro x hx
  unfold replyAt
  rw [hop x hx]

/-- The answer under test may be charged after an adaptive signing
prefix. The move onto the common reference run is now internal. -/
theorem adaptive_cap (test : D → Answer → Prop) (rate : ℝ≥0∞)
    (fresh : ∀ u, Pr[test u | ($ᵗ Answer : ProbComp _)] ≤ rate) :
    Pr[fun f => ∃ u, reached D a p rem sr env u f ∧ test u (f u) | tableDraw D] ≤
      rate * rem := by
  let W := fun u f => reached D a p rem sr env u f ∧ test u (f u)
  have h := capped D (fun f => ∃ u, W u f) W (visits D a p rem sr env)
    (fun u _ => test u) rate rem (fun _ => 0) (fun _ he => he)
    (by
      intro u f y h
      obtain ⟨hx,hy⟩ := stable D a p rem sr env u f y h.1
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,first_mem _ _ _ _ _ _ _ hx hy⟩,?_⟩
      simpa only [Function.update_self] using h.2)
    (fun u _ _ => fresh u)
    (by
      intro f
      rw [add_zero]
      exact mul_le_mul_right (Nat.cast_le.mpr (visit_cap D a p rem sr env f)) _)
  exact le_self_add.trans h

#print axioms visit_cap
#print axioms stable
#print axioms adaptive_cap
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
