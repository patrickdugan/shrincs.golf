import UpperDigits

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024

variable (h : Block → Answer) (p : Pos) (l i : Nat)

def run (es : List Node) (n j : Nat) (x : Node) : Node :=
  HT.walkM (M := Id) h p l i es n j x

theorem run_step (es : List Node) (n j : Nat) (x : Node) :
    run h p l i es (n+1) j x =
    run h p l i es n (j+1) (reduce chainRadix (h (HT.step p l i j es x))) := by
  unfold run
  rw [HT.walkM]
  rfl

theorem run_append (es : List Node) (m n j : Nat) (x : Node) :
    run h p l i es (m+n) j x =
      run h p l i es n (j+m) (run h p l i es m j x) := by
  induction m generalizing x j with
  | zero => simp [run,HT.walkM]; rfl
  | succ m ih =>
    rw [Nat.succ_add, run_step, ih,run_step h p l i es m,
      show j+1+m = j+(m+1) by omega]

/-- The input lane remains injective even if the folded side inputs
differ. They occupy higher lanes, starting at bit 233. -/
theorem step_input (es fs : List Node) (j : Nat) (x y : Node)
    (he : HT.step p l i j es x = HT.step p l i j fs y) : x = y := by
  have e := congrArg (fun z : Block => z.toNat % 2^233) he
  simp only [HT.step,HT.block,BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 233 ≤ 512))] at e
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  omega

/-- The witness includes both actual input blocks and the exact offset
of the step in the two chains. -/
def meets (es fs : List Node) (n j : Nat) (x y : Node) :=
  ∃ k < n,
    let a := HT.step p l i (j+k) es (run h p l i es k j x)
    let b := HT.step p l i (j+k) fs (run h p l i fs k j y)
    a ≠ b ∧ reduce chainRadix (h a) = reduce chainRadix (h b)

theorem meet_of_equal (es fs : List Node) (n j : Nat) (x y : Node)
    (hn : x ≠ y) (he : run h p l i es n j x = run h p l i fs n j y) :
    meets h p l i es fs n j x y := by
  induction n generalizing x y j with
  | zero => simp [run,HT.walkM] at he; contradiction
  | succ n ih =>
    rw [run_step,run_step h p l i fs] at he
    by_cases eq : reduce chainRadix (h (HT.step p l i j es x)) =
        reduce chainRadix (h (HT.step p l i j fs y))
    · refine ⟨0,Nat.zero_lt_succ _,?_⟩
      simp only [Nat.add_zero,run,HT.walkM]
      exact ⟨fun e => hn (step_input p l i es fs j x y e),eq⟩
    obtain ⟨k,hk,hw⟩ := ih _ _ _ eq he
    refine ⟨k+1, Nat.succ_lt_succ hk, ?_⟩
    simp only [run_step, show j+(k+1) = j+1+k by omega]
    exact hw

/-- A longer verifying chain ending at the honest endpoint either
starts at the corresponding undisclosed state or rejoins on a pair
of distinct blocks. The two lists of folded endpoints may differ. -/
theorem opening_or_meet (es fs : List Node) (d : Nat) (x seed : Node)
    (hd : d < w l)
    (he : run h p l i es d (w l-1-d) x = run h p l i fs (w l-1) 0 seed) :
    let j := w l-1-d
    let y := run h p l i fs j 0 seed
    x = y ∨ meets h p l i es fs d j x y := by
  have he' : run h p l i fs (w l-1-d+d) 0 seed = run h p l i es d (w l-1-d) x := by
    rw [show w l-1-d+d = w l-1 by omega,he]
  rw [run_append, Nat.zero_add] at he'
  by_cases hn : x = run h p l i fs (w l-1-d) 0 seed
  · exact Or.inl hn
  exact Or.inr (meet_of_equal h p l i es fs _ _ _ _ hn he'.symm)

/-- Simultaneous comparison of all decoded chains. At the witness
the honest cut is strictly later than the verifier's first step. -/
theorem discrepancy_step {xs ys : List Nat} {a : Answer} {c : Nat}
    (hx : HT.decodeWord l a = some (xs,c)) (hy : HT.validDigits l ys = true)
    (hne : xs ≠ ys) (es fs : Nat → List Node) (s : HTFields) (seed : Nat → Node)
    (he : ∀ u < L l, let d := xs.getD u 0
      run h p l u (es u) d (w l-1-d) (HT.cut s l u) =
      run h p l u (fs u) (w l-1) 0 (seed u)) :
    ∃ u < L l, let d := xs.getD u 0
               let j := w l-1-d
               let y := run h p l u (fs u) j 0 (seed u)
               j < w l-1-ys.getD u 0 ∧
                (HT.cut s l u = y ∨ meets h p l u (es u) (fs u) d j (HT.cut s l u) y) := by
  obtain ⟨u,hu,hj,_⟩ := earlier_step hx hy hne
  obtain ⟨hl,_,hb⟩ := valid_parts (decoded hx).1
  exact ⟨u,hu,hj,opening_or_meet h p l u (es u) (fs u) _ _ _
    (hb u (by omega)) (he u hu)⟩

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
