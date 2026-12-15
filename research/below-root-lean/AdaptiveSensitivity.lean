import AdaptiveResidual

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Contest TableCharge S2795.Red
open S2795 (skSeedOf)
set_option Elab.async false
set_option maxHeartbeats 500000
noncomputable section

variable (q : Query) (b c : Hash) (s s' : Signer)

/-- Before the first external visit the changed cell can only alter
the branch through a difference of returned signatures. -/
theorem visible_flip (p : Script) (n sr : ℕ)
    (same : ∀ u, u ≠ q → c u = b u)
    (h : visible q b s s' p n sr) : visible q c s' s p n sr := by
  induction p generalizing n sr with
  | finish => simp [visible] at h
  | hash u k ih =>
    cases n with
    | zero => simp [visible] at h
    | succ n =>
      rw [visible] at h ⊢
      rw [same u h.1]
      exact ⟨h.1,ih _ _ _ h.2⟩
  | sign m k ih =>
    cases n with
    | zero => simp [visible] at h
    | succ n =>
      cases sr with
      | zero => simp [visible] at h
      | succ sr =>
        rw [visible] at h ⊢
        by_cases e : s m = s' m
        · rw [← e]
          exact Or.inr (ih _ _ _ (h.resolve_left (not_not.mpr e)))
        · exact Or.inl (Ne.symm e)

variable (D : Finset Query) (sk : SecretKey) (strategy : Option Top → Script)
  (rem sr : ℕ) (env : Point → Answer)

theorem redraw_other (u : D) (f : Tab D) (y : Answer) (x : Query) (hx : x ≠ u.val) :
    oracle D (Function.update f u y) x = oracle D f x := by
  by_cases e : x ∈ D
  · have ne : (⟨x,e⟩ : D) ≠ u := fun hh => hx (congrArg Subtype.val hh)
    simp [oracle,S2795.Budgets.extend,e,Function.update_of_ne ne]
  · simp [oracle,S2795.Budgets.extend,e]

/-- Charge a newly visited cell on the original table. The witness
uses exactly the fresh answer which caused the visit. -/
theorem move_or_change (u : D) (f : Tab D) (y : Answer)
    (ha : address u.val = none)
    (hit : u ∈ observed D sk strategy rem sr env (Function.update f u y)) :
    u ∈ observed D sk strategy rem sr env f ∨ changes D sk strategy rem sr env u f := by
  apply or_iff_not_imp_right.mpr
  intro quiet
  have h := fun he => quiet ⟨y,he⟩
  have he : scriptAt D sk strategy f = scriptAt D sk strategy (Function.update f u y) :=
    Classical.byContradiction fun e => h (.inl e)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  unfold queries
  rw [he]
  have hb : ∀ x, x ≠ u.val →
      replyAt D env f x = replyAt D env (Function.update f u y) x := by
    intro x hx
    unfold replyAt
    rw [redraw_other D u f y x hx]
  apply transport _ _ _ _ _ _ _ _ ha hb _ (Finset.mem_filter.mp hit).2
  intro hv
  apply h
  apply Or.inr
  rw [he]
  exact visible_flip _ _ _ _ _ _ _ _ hb hv

/-- Internal addresses on the actual signing prefix. Stop collecting
as soon as the tested external query is reached. -/
def prior (h : Hash) (a : Program) : Script → ℕ → ℕ → List Query
  | .finish _, _, _ => []
  | .hash _ _, 0, _ => []
  | .hash u k, n+1, r => if u = q then [] else prior h a (k (b u)) n r
  | .sign m k, n+1, r+1 => asked h (a m) ++ prior h a (k (signer h a m)) n r
  | .sign _ _, _, _ => []

theorem visible_read (h g : Hash) (a : Program) (p : Script) (n sr : ℕ)
    (same : ∀ x, x ≠ q → g x = h x)
    (hv : visible q b (signer h a) (signer g a) p n sr) :
    q ∈ prior q b h a p n sr := by
  induction p generalizing n sr with
  | finish => simp [visible] at hv
  | hash u k ih =>
    cases n with
    | zero => simp [visible] at hv
    | succ n =>
      rw [visible] at hv
      rw [prior,if_neg hv.1]
      exact ih _ _ _ hv.2
  | sign m k ih =>
    cases n with
    | zero => simp [visible] at hv
    | succ n =>
      cases sr with
      | zero => simp [visible] at hv
      | succ sr =>
        rw [visible] at hv
        rw [prior,List.mem_append]
        rcases hv with ne|rest
        · left
          by_contra hn
          exact ne (unchanged h g (a m) (fun x hx => same x (fun e => hn (e ▸ hx)))).2.symm
        · exact Or.inr (ih _ _ _ rest)

def internal (u : D) (f : Tab D) :=
  u.val ∈ asked (oracle D f) (makeTopM (skSeedOf sk)) ++
    prior u.val (replyAt D env f) (oracle D f) (signIdeal sk) (scriptAt D sk strategy f) rem sr

theorem changed_read (u : D) (f : Tab D)
    (hc : changes D sk strategy rem sr env u f) :
    internal D sk strategy rem sr env u f := by
  rw [internal,List.mem_append]
  obtain ⟨y,he⟩ := hc
  rcases he with h|h
  · left
    by_contra hn
    exact h (congrArg strategy (unchanged _ _ _ (fun x hx =>
      redraw_other D u f y x (fun e => hn (e ▸ hx)))).2.symm)
  · exact Or.inr (visible_read _ _ _ _ _ _ _ _ (redraw_other D u f y) h)

#print axioms visible_flip
#print axioms move_or_change
#print axioms visible_read
#print axioms changed_read
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
