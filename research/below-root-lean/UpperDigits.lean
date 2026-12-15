import ShrincsGolfCandidate.Match.Tapered.SkelCodec

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 350000

theorem larger_digit {xs ys : List Nat} (hl : xs.length = ys.length)
    (hs : ys.sum ≤ xs.sum) (hne : xs ≠ ys) :
    ∃ i < xs.length, ys.getD i 0 < xs.getD i 0 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.sum_cons] at hs
      by_cases h : y < x
      · exact ⟨0, Nat.zero_lt_succ _, h⟩
      have ne : xs ≠ ys := by
        rintro rfl
        have : x = y := by omega
        exact hne (by rw [this])
      obtain ⟨i,hi,hd⟩ := ih hl (by omega) ne
      exact ⟨i+1, Nat.succ_lt_succ hi, by simpa only [List.getD_cons_succ]⟩

theorem decoded {l c : Nat} {a : Answer} {ds : List Nat}
    (h : HT.decodeWord l a = some (ds,c)) :
    HT.validDigits l ds = true ∧ c < CT l := by
  have hp : 0 < CT l := by
    unfold CT
    split <;> decide
  simp only [HT.decodeWord] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨by assumption, Nat.mod_lt _ hp⟩

theorem valid_parts {l : Nat} {xs : List Nat} (h : HT.validDigits l xs = true) :
    xs.length = L l ∧ xs.sum = V l ∧ ∀ i < xs.length, xs.getD i 0 < w l := by
  simp only [HT.validDigits, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, fun i hi => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact of_decide_eq_true (List.all_eq_true.mp h.1.1.2 _ (List.getElem_mem hi))

/-- A changed accepted digit vector requires a step strictly before
the honest opening of at least one of the chains. -/
theorem earlier_step {l c : Nat} {a : Answer} {xs ys : List Nat}
    (hx : HT.decodeWord l a = some (xs,c)) (hy : HT.validDigits l ys = true)
    (hne : xs ≠ ys) :
    ∃ i < L l, let j := w l - 1 - xs.getD i 0
               j < w l - 1 - ys.getD i 0 ∧ j + xs.getD i 0 = w l - 1 := by
  obtain ⟨hl,hs,hb⟩ := valid_parts (decoded hx).1
  obtain ⟨hl',hs',_⟩ := valid_parts hy
  obtain ⟨i,hi,hd⟩ := larger_digit (hl.trans hl'.symm) (by omega) hne
  have := hb i hi
  exact ⟨i, by omega, by dsimp; omega⟩

/-- This is the word-search target, including the carry of the decoded
word. It also recovers the transmitted high part at the same layer. -/
theorem joined {s : HTFields} {l c : Nat} {a : Answer} {xs : List Nat} {sib : Node}
    (hx : HT.decodeWord l a = some (xs,c)) (hj : HT.joinLeaf s l c = some sib) :
    sib.toNat % CT l = c ∧ sib.toNat / CT l = HT.rem0 s l := by
  have hc := (decoded hx).2
  simp only [HT.joinLeaf] at hj
  split at hj <;> try contradiction
  rename_i ht
  cases hj
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans ht (by decide : merkleRadix < 2^129)),
    Nat.mul_comm, Nat.mul_add_mod,Nat.mod_eq_of_lt hc,
    Nat.mul_add_div (Nat.zero_lt_of_lt hc), Nat.div_eq_of_lt hc,Nat.add_zero]
  exact ⟨rfl,rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
