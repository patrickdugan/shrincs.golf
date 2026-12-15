import ShrincsGolfCandidate.Match.Tapered.SkelCodec

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 500000

/-- Follow the branches of Contest.shape. A successful result means
exactly the supplied bits were consumed when the nonce tip was reached.
The second component is the parent index used by Contest.context. -/
def descend (nd : Nat) : Nat → Nat → List Bool → Option (Nat × Nat)
  | 0, i, [] => some (0, i)
  | 0, _, _ :: _ => none
  | m+1, i, bs =>
    if m = 0 ∧ nd ≤ 2*i then
      if bs.isEmpty then some (1, i) else none
    else match bs with
      | [] => none
      | b :: rest => descend nd m (2*i+b.toNat) rest

theorem parent_bit (i n : Nat) :
    2 * (i / 2^(n+1)) + (i.testBit n).toNat = i / 2^n := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : i / 2^n % 2 = 1 <;> simp [h] <;> omega

theorem descend_bits (nd s i n : Nat) (hs : s ≤ 1)
    (hd : s = 0 → i < nd) (hl : s = 1 → nd ≤ 2*i) :
    descend nd (s+n) (i / 2^n) ((List.range n).reverse.map i.testBit) = some (s,i) := by
  induction n with
  | zero =>
    cases s with
    | zero => simp [descend]
    | succ s =>
      have : s = 0 := by omega
      subst s
      simp [descend, hl rfl]
  | succ n ih =>
    have hn : ¬ (s+n = 0 ∧ nd ≤ 2*(i / 2^(n+1))) := by
      intro h
      have : n = 0 := by omega
      subst n
      simp at h
      omega
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, Nat.add_succ]
    rw [descend, if_neg hn]
    simp only [parent_bit]
    exact ih

/-- Reading the two leaves under a nonce tip uses Contest.leafAt. -/
def atTip (l k i : Nat) := if k = 0 then i else deep l + (i - deep l / 2)

theorem index_bounds (p : Pos) (l : Nat) (hl : l < 4) :
    let s := HT.shallow p l
    let j := HT.index p l / 2
    s ≤ 1 ∧ 2 ≤ HT.pathLen p l ∧ ht l - 1 = s + (HT.pathLen p l - 1) ∧
    j < 2^(HT.pathLen p l - 1) ∧
    (s = 0 → j < deep l / 2) ∧ (s = 1 → deep l / 2 ≤ 2*j) ∧
    HT.index p l % 2 = HT.leaf p l % 2 ∧
    atTip l s (2*j) = 2*(HT.leaf p l / 2) ∧
    atTip l s (2*j+1) = 2*(HT.leaf p l / 2)+1 := by
  have h : HT.leaf p l < N l := Nat.mod_lt _ (HT.span_mul l hl).2.1
  simp only [atTip, HT.pathLen, HT.shallow, HT.index]

  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;>
    simp only [N,deep,ht] at * <;> split <;> simp <;> omega

/-- The first bit chooses the member of the root pair. The tail is
exactly the argument of VT.path in Contest.topPath. -/
theorem index_match (p : Pos) (l : Nat) (hl : l < 4) :
    let i := HT.index p l / 2
    let n := HT.pathLen p l - 2
    descend (deep l / 2) (ht l - 1) 0
      (i.testBit n :: (List.range n).reverse.map i.testBit) =
      some (HT.shallow p l, i) := by
  obtain ⟨hs,hp,he,hi,hd,hl',_⟩ := index_bounds p l hl
  have h := descend_bits (deep l / 2) (HT.shallow p l) (HT.index p l / 2)
    (HT.pathLen p l - 1) hs hd hl'
  rw [← he, Nat.div_eq_of_lt hi, show HT.pathLen p l - 1 =
    (HT.pathLen p l - 2) + 1 by omega, List.range_succ, List.reverse_append] at h
  exact h

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
