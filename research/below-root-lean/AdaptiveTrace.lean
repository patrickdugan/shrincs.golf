import ReplaySlice
import TableVisits

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf OracleComp OracleSpec
open Contest
open S2795.Red (asked)
set_option Elab.async false
set_option maxHeartbeats 450000

/-- The signer may compute its response adaptively from the same table.
Keep both its answer and the ordered internal queries. -/
theorem unchanged (h g : Hash) {α : Type} (a : OracleComp HashSpec α)
    (same : ∀ x ∈ asked h a, g x = h x) :
    asked g a = asked h a ∧ evalWithAnswerFn g a = evalWithAnswerFn h a := by
  induction a using OracleComp.inductionOn with
  | pure y => exact ⟨rfl,rfl⟩
  | query_bind q k ih =>
    change ∀ x ∈ q :: asked h (k (h q)), g x = h x at same
    obtain ⟨hu,hv⟩ := ih (h q) fun x hx => same x (List.mem_cons_of_mem _ hx)
    change q :: asked g (k (g q)) = q :: asked h (k (h q)) ∧
      evalWithAnswerFn g (k (g q)) = evalWithAnswerFn h (k (h q))
    rw [same q List.mem_cons_self,hu,hv]
    exact ⟨rfl,rfl⟩

abbrev Program := Message → OracleComp HashSpec (Option Sig)

def signer (h : Hash) (a : Program) : Signer := fun m => evalWithAnswerFn h (a m)

variable (q : Query) (b h : Hash) (a : Program)

/-- A first external visit reached without the signer reading this cell
on the way. After the first visit there are no restrictions. -/
def first : Script → ℕ → ℕ → Prop
  | .finish _, _, _ => False
  | .hash _ _, 0, _ => False
  | .hash u k, n+1, sr => u = q ∨ first (k (b u)) n sr
  | .sign m k, n+1, sr+1 =>
      q ∉ asked h (a m) ∧ first (k (signer h a m)) n sr
  | .sign _ _, _, _ => False

/-- The two hash maps can differ at the tested query, as can the two
maps used inside the signing algorithm. The signing and query budgets
both stop the induction. -/
theorem first_move (c g : Hash) (p : Script) (n sr : ℕ)
    (hb : ∀ u, u ≠ q → c u = b u) (hh : ∀ u, u ≠ q → g u = h u)
    (hit : first q b h a p n sr) :
    first q c g a p n sr := by
  induction p generalizing n sr with
  | finish => simp [first] at hit
  | hash u k ih =>
    cases n with
    | zero => simp [first] at hit
    | succ n =>
      rw [first] at hit ⊢
      by_cases e : u = q
      · exact .inl e
      rw [hb _ e]
      exact .inr (ih _ _ _ (hit.resolve_left e))
  | sign m k ih =>
    cases n with
    | zero => simp [first] at hit
    | succ n =>
      cases sr with
      | zero => simp [first] at hit
      | succ sr =>
        rw [first] at hit ⊢
        obtain ⟨hx,hy⟩ := unchanged h g (a m) (fun x hu =>
          hh x (fun e => hit.1 (e ▸ hu)))
        have he : signer g a m = signer h a m := hy
        rw [hx,he]
        exact ⟨hit.1,ih _ _ _ hit.2⟩

theorem first_mem (p : Script) (n sr : ℕ) (hq : address q = none)
    (hit : first q b h a p n sr) : q ∈ others b (signer h a) p n sr := by
  induction p generalizing n sr with
  | finish => simp [first] at hit
  | hash u k ih =>
    cases n with
    | zero => simp [first] at hit
    | succ n =>
      rw [first] at hit
      rw [others]
      rcases hit with rfl | rest
      · simp [hq]
      have hx := ih (b u) n sr rest
      cases address u <;> simp [hx]
  | sign m k ih =>
    cases n with
    | zero => simp [first] at hit
    | succ n =>
      cases sr with
      | zero => simp [first] at hit
      | succ sr =>
        rw [first] at hit
        rw [others]
        exact ih _ _ _ hit.2

#print axioms unchanged
#print axioms first_move
#print axioms first_mem
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
