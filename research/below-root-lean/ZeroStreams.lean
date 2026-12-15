import ZeroReplay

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


open GateC.Renewal Bgs4.Ext2899.R97
open S2795.Cen (ev_const ev_mul ev_sum)
variable {A : Finset Pos}
set_option exponentiation.threshold 8192

open S2795 (EARLY_CAP)
open S2795.Cost (tail_cap_le_r97 detGame_eq_detGameO)
variable (P : Prm Counter Digest) (a : Adv Counter Message Digest) (Q L N : ℕ)

theorem run_dense (b e : List Digest) (hb : b.length = L) (he : e.length = N)
    (s : St Counter Message Digest) (hs : s ∈ support (Bgs4.Ext2899.R97.run P a Q L (initSt b e)))
    (hc : s.core.early.length ≤ N) (hd : dense s.core.sd) : dense (b ++ e) := by
  obtain ⟨_,hh⟩ := run_inv P b e a Q L (initSt b e) (inv_init b e L hb.ge) s hs
  refine dense_seen ?_ hd
  intro y hy
  rcases hh.core.hsd y hy with h|⟨j,x,m,hj,_⟩
  · refine List.mem_append_left _ ?_
    rw [← hh.hbase]
    exact List.mem_append_left _ (List.mem_reverse.mpr h)
  · have hj' : j < e.length := by
      obtain ⟨hj',_⟩ := List.getElem?_eq_some_iff.mp hj
      omega
    exact List.mem_append_right _ (List.mem_of_getElem? (hh.hval j x m y hj hj'))

def capped (N : ℕ) (c : CoreD) := dense c.sd ∧ c.early.length ≤ N

theorem capped_cost :
    Pr[capped N | detGame P a Q L] ≤ Pr[dense | sampleList P.dist (L+N)] := by
  rw [probEvent_def,detGame_eq_blind P a Q L N,← probEvent_def]
  conv_rhs => rw [probEvent_def,← sampleList_append P.dist L N,← probEvent_def]
  rw [probEvent_bind_eq_expectedValue,probEvent_bind_eq_expectedValue]
  apply expectedValue_mono_of_support
  intro b hb
  rw [probEvent_bind_eq_expectedValue,probEvent_bind_eq_expectedValue]
  apply expectedValue_mono_of_support
  intro e he
  have hbl := sampleList_length_of_mem P.dist L b hb
  have hel := sampleList_length_of_mem P.dist N e he
  by_cases h : dense (b ++ e)
  · rw [probEvent_pure,if_pos h]
    exact probEvent_le_one
  · refine le_trans (le_of_eq ?_) zero_le
    rw [probEvent_eq_zero_iff]
    intro c hc hd
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hc
    obtain ⟨s,hs,rfl⟩ := hc
    exact h (run_dense P a Q L N b e hbl hel s hs hd.2 hd.1)

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
