import UpperWalk

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024

/-- A valid tail covers all pairs of prefix endpoints. The offset k
counts backwards from the last step of the indicated chain. -/
theorem fold_cover {l : Nat} {xs : List Nat} (hv : HT.validDigits l xs = true)
    (r : Nat) (hr : r < fM l) :
    ∃ j < 3, ∃ k < xs.getD (L l - 3 + j) 0, (3*j+k) % fM l = r := by
  have hm : 6 ≤ fM l := by unfold fM L; split <;> decide
  simp only [HT.validDigits,foldBad,Bool.and_eq_true,Bool.not_not,Bool.or_eq_true,
    decide_eq_true_eq] at hv
  obtain ⟨⟨ha,hb⟩,hc⟩ := hv.2
  by_cases h : r < 3
  · rcases ha with (h0|h2)|h1
    · exact ⟨0,by decide,r,by rw [Nat.add_zero]; omega,by simpa using Nat.mod_eq_of_lt hr⟩
    · refine ⟨2,by decide,fM l+r-6,by omega,?_⟩
      rw [show 3*2+(fM l+r-6) = fM l+r by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hr]
    · refine ⟨1,by decide,fM l+r-3,by omega,?_⟩
      rw [show 3*1+(fM l+r-3) = fM l+r by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hr]
  by_cases h' : r < 6
  · rcases hb with (h1|h0)|h2
    · refine ⟨1,by decide,r-3,by omega,?_⟩
      rw [show 3*1+(r-3) = r by omega,Nat.mod_eq_of_lt hr]
    · exact ⟨0,by decide,r,by rw [Nat.add_zero]; omega,by simpa using Nat.mod_eq_of_lt hr⟩
    · refine ⟨2,by decide,fM l+r-6,by omega,?_⟩
      rw [show 3*2+(fM l+r-6) = fM l+r by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hr]
  rcases hc with (h2|h1)|h0
  · refine ⟨2,by decide,r-6,by omega,?_⟩
    rw [show 3*2+(r-6) = r by omega,Nat.mod_eq_of_lt hr]
  · refine ⟨1,by decide,r-3,by omega,?_⟩
    rw [show 3*1+(r-3) = r by omega,Nat.mod_eq_of_lt hr]
  exact ⟨0,by decide,r,by rw [Nat.add_zero]; omega,by simpa using Nat.mod_eq_of_lt hr⟩

theorem lanes {a b c d e f : Node} {tag l tr i u st ctr : Nat}
    (he : HT.block tag l tr i u st ctr a b c = HT.block tag l tr i u st ctr d e f) :
    a = d ∧ b = e ∧ c = f := by
  have h := congrArg BitVec.toNat he
  simp only [HT.block,BitVec.toNat_ofNat] at h
  have := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have he := e.isLt
  have hf := f.isLt
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩ <;> omega

variable (h : Block → Answer) (p : Pos) (l i : Nat)

/-- Equality at the chain endpoint forces equality of every corresponding
query unless a distinct pair actually rejoins in the traversed suffix. -/
theorem run_queries (es fs : List Node) (n j : Nat) (x y : Node)
    (he : run h p l i es n j x = run h p l i fs n j y)
    (hn : ¬ meets h p l i es fs n j x y) (k : Nat) (hk : k < n) :
    HT.step p l i (j+k) es (run h p l i es k j x) =
    HT.step p l i (j+k) fs (run h p l i fs k j y) := by
  induction n generalizing x y j k with
  | zero => omega
  | succ n ih =>
    let z := reduce chainRadix (h (HT.step p l i j es x))
    let w := reduce chainRadix (h (HT.step p l i j fs y))
    rw [run_step,run_step h p l i fs] at he
    have hn' : ¬ meets h p l i es fs n (j+1) z w := by
      rintro ⟨t,ht,hu⟩
      apply hn
      refine ⟨t+1,Nat.succ_lt_succ ht,?_⟩
      simp only [run_step,show j+(t+1) = j+1+t by omega]
      exact hu
    cases k with
    | zero =>
      have hz : z = w := Classical.byContradiction fun hne =>
        hn' (meet_of_equal h p l i es fs n (j+1) z w hne he)
      exact Classical.byContradiction fun hne => hn ⟨0,Nat.zero_lt_succ _,hne,hz⟩
    | succ k =>
      simp only [run_step,show j+(k+1) = j+1+k by omega]
      exact ih _ z w he hn' k (by omega)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
