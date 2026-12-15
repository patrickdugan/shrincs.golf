import ZeroGlobal

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open Classical
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Route.ofRank Route.index Route.sibling known

namespace ZeroMerge
variable {S : Set Route}


open S2795.Eager (erun)
open Bgs4.Ext2899.R97 (emptyCore)
variable (h : Hash) (t : Contest.Top) (a : Message → Answer) (f : Fibers) (v : Values)
    (seed : Seed) (P : Bgs4.Ext2899.R97.Prm Counter Digest)
attribute [local irreducible] base address
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4000

theorem synced_run (p : Script) (rem sr : ℕ) (c : CoreD) (l : Log) (u : ℕ)
    (hc : Synced a v P l c) :
    let y := runTable h t a f v seed P p rem sr c
    let z := shadow h t a f v seed P p l u
    z.used < u + rem → z.log.length ≤ l.length + sr →
      Synced a v P z.log y.1 := by
  unfold runTable shadow
  dsimp only
  induction p generalizing rem sr c l u with
  | finish out =>
    rw [trace]
    cases out with
    | none =>
      rw [fin_none,erun]
      exact fun _ _ => hc
    | some w =>
      rw [fin_some]
      cases rem with
      | zero => exact fun hu => False.elim (Nat.lt_irrefl _ hu)
      | succ rem =>
        rw [erun,erun]
        exact fun _ _ => (hc.query (lastPoint w).1 (lastPoint w).2).2.1
  | hash q k ih =>
    rw [trace,trans_hash]
    cases rem with
    | zero =>
      have hu := (trace_mono (base h f v) (tableSign h t a v seed P)
        (k (base h f v q)) l (u+1)).1
      exact fun hb => False.elim (by omega)
    | succ rem =>
      cases he : address q with
      | none =>
        rw [Option.elim_none,erun,base_none h f v he]
        have step := ih (h q) rem sr c l (u+1) hc
        rw [Nat.add_succ u rem,← Nat.succ_add u]
        exact step
      | some j =>
        obtain ⟨hr,hi,-⟩ := hc.query j.1 j.2
        rw [Option.elim_some,erun,hr,← (address_iff ..).mp he,base_at,Nat.add_succ u rem,← Nat.succ_add u]
        exact ih (f (j,v j)) rem sr _ l (u+1) hi
  | sign m k ih =>
    rw [trace,trans_sign]
    let s := tableSign h t a v seed P
    have hm := trace_mono (base h f v) s (k (s m)) (l ++ [⟨m,s m⟩]) (u+1)
    cases rem with
    | zero =>
      exact fun hb => False.elim ((Nat.not_lt_of_ge (Nat.le_of_succ_le hm.1)) hb)
    | succ rem =>
      cases sr with
      | zero =>
        have hl := hm.2
        rw [List.length_append,List.length_singleton] at hl
        exact fun _ hlog => False.elim ((Nat.not_succ_le_self _) (hl.trans hlog))
      | succ sr =>
        rw [erun,read_sign a v P m hc.inv]
        have step := ih (s m) rem sr _ _ (u+1) (hc.sign m (s m))
        rw [List.length_append,List.length_singleton] at step
        rw [Nat.add_succ u rem,Nat.add_succ l.length sr,← Nat.succ_add u,← Nat.succ_add l.length]
        exact step



end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
