import AdaptiveIdeal

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Contest TableCharge
open S2795.Budgets (tableDraw)
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 500000
noncomputable section

variable (q : Query) (b : Hash) (s s' : Signer)

/-- Stop at the tested query. Only differences in earlier returned
signatures matter, even if their computations queried the cell. -/
def visible : Script → ℕ → ℕ → Prop
  | .finish _, _, _ => False
  | .hash _ _, 0, _ => False
  | .hash u k, n+1, sr => u ≠ q ∧ visible (k (b u)) n sr
  | .sign m k, n+1, sr+1 => s m ≠ s' m ∨ visible (k (s m)) n sr
  | .sign _ _, _, _ => False

theorem transport (c : Hash) (p : Script) (n sr : ℕ)
    (addr : address q = none)
    (same : ∀ u, u ≠ q → c u = b u)
    (quiet : ¬ visible q b s s' p n sr)
    (visit : q ∈ others b s p n sr) :
    q ∈ others c s' p n sr := by
  induction p generalizing n sr with
  | finish => simp [others] at visit
  | hash u k ih =>
    cases n with
    | zero => simp [others] at visit
    | succ n =>
      rw [others] at visit ⊢
      rw [visible] at quiet
      by_cases e : u = q
      · subst u
        simp [addr]
      rw [same u e]
      have h := ih (b u) n sr (fun hv => quiet ⟨e,hv⟩)
      cases he : address u <;> simp [he,Ne.symm e] at visit ⊢ <;> exact h visit
  | sign m k ih =>
    cases n with
    | zero => simp [others] at visit
    | succ n =>
      cases sr with
      | zero => simp [others] at visit
      | succ sr =>
        rw [visible] at quiet
        have he : s m = s' m := Classical.byContradiction fun h => quiet (.inl h)
        rw [others] at visit ⊢
        rw [← he]
        exact ih _ _ _ (fun h => quiet (.inr h)) visit

variable (D : Finset Query) (sk : SecretKey) (strategy : Option Top → Script)
  (rem sr : ℕ) (env : Point → Answer)

def observed (f : Tab D) := visits D (signIdeal sk) (scriptAt D sk strategy f) rem sr env f

def changes (u : D) (f : Tab D) :=
  ∃ y, let g := Function.update f u y
       scriptAt D sk strategy f ≠ scriptAt D sk strategy g ∨
         visible u.val (replyAt D env f) (signer (oracle D f) (signIdeal sk))
           (signer (oracle D g) (signIdeal sk)) (scriptAt D sk strategy f) rem sr

theorem observed_move (u : D) (f : Tab D) (y : Answer)
    (ha : address u.val = none)
    (hit : u ∈ observed D sk strategy rem sr env (Function.update f u y))
    (quiet : ¬ changes D sk strategy rem sr env u (Function.update f u y)) :
    u ∈ observed D sk strategy rem sr env f := by
  have h := fun he => quiet ⟨f u,he⟩
  simp only [Function.update_idem,Function.update_eq_self] at h
  have he : scriptAt D sk strategy (Function.update f u y) = scriptAt D sk strategy f :=
    Classical.byContradiction fun e => h (.inl e)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  unfold queries
  rw [← he]
  apply transport _ _ _ _ _ _ _ _ ha _ (fun hv => h (.inr hv)) (Finset.mem_filter.mp hit).2
  intro x hx
  by_cases e : x ∈ D
  · have ne : (⟨x,e⟩ : D) ≠ u := fun hh => hx (congrArg Subtype.val hh)
    simp [replyAt,oracle,S2795.Budgets.extend,e,Function.update_of_ne ne]
  · simp [replyAt,oracle,S2795.Budgets.extend,e]

#print axioms transport
#print axioms observed_move
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
