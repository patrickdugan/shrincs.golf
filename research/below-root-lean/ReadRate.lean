import ReadCount

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

def chainCount : Nat := 2^256 / chainRadix + 1

private theorem inject_range (s : Finset Answer) (n : Nat) (f : Answer → Nat)
    (bound : ∀ y, f y < n) (inj : ∀ y ∈ s, ∀ z ∈ s, f y = f z → y = z) :
    s.card ≤ n := by
  rw [← Finset.card_range n]
  exact Finset.card_le_card_of_injOn f (fun y _ => Finset.mem_range.mpr (bound y)) inj

theorem reduce_count (d : Nat) (hd : d = chainRadix ∨ d = guardRadix)
    (x : Node) (s : Finset Answer) (hit : ∀ y ∈ s, reduce d y = x) :
    s.card ≤ chainCount := by
  have hb : chainRadix ≤ d ∧ d ≤ 2^129 := by
    rcases hd with rfl|rfl <;> decide
  have hp : 0 < d := Nat.lt_of_lt_of_le (by decide : 0 < chainRadix) hb.1
  apply inject_range s chainCount (fun y => y.toNat / d)
  · intro y
    exact Nat.lt_succ_of_le ((Nat.div_le_div_right y.isLt.le).trans
      (Nat.div_le_div_left hb.1 (by decide)))
  · intro y hy z hz he
    have h := congrArg BitVec.toNat ((hit y hy).trans (hit z hz).symm)
    have lt (a : Answer) := Nat.lt_of_lt_of_le (Nat.mod_lt a.toNat hp) hb.2
    simp only [reduce,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lt _)] at h
    apply BitVec.eq_of_toNat_eq
    rw [← Nat.mod_add_div y.toNat d,h,he,Nat.mod_add_div]

theorem half_count (i : Nat) (x : Node) (s : Finset Answer)
    (hit : ∀ y ∈ s, ((y.extractLsb' (128*(i%2)) 128).setWidth 129) = x) :
    s.card ≤ 2^128 := by
  have he (y : Answer) (hy : y ∈ s) :
      (y.toNat / 2^(128*(i%2))) % 2^128 = x.toNat := by
    have h := congrArg BitVec.toNat (hit y hy)
    rw [BitVec.toNat_setWidth,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 2^128))
        (by decide : 2^128 ≤ 2^129))] at h
    exact h
  rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with h|h
  · apply inject_range s _ (fun y => y.toNat / 2^128)
    · intro y
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr y.isLt
    · intro y hy z hz eq
      have ha := (he y hy).trans (he z hz).symm
      simp only [h,Nat.mul_zero,Nat.pow_zero,Nat.div_one] at ha
      apply BitVec.eq_of_toNat_eq
      omega
  · apply inject_range s _ (fun y => y.toNat % 2^128)
    · intro y; exact Nat.mod_lt _ (by decide)
    · intro y hy z hz eq
      have ha := (he y hy).trans (he z hz).symm
      simp only [h,Nat.mul_one] at ha
      have := y.isLt
      have := z.isLt
      apply BitVec.eq_of_toNat_eq
      omega

theorem projected_count (r : Route) (i : Nat) (x : Node) (s : Finset Answer)
    (hit : ∀ y ∈ s, projection r i y = x) :
    s.card ≤ if i = 49 ∧ (r.depth i).val = 6 then 2^128 else chainCount := by
  have := (r.depth i).isLt
  cases hk : 6 - (r.depth i).val with
  | zero =>
    have hd : (r.depth i).val = 6 := by omega
    by_cases ht : i = 49
    · rw [if_pos ⟨ht,hd⟩]
      exact half_count (r.index 49) x s (by simpa only [projection,hk,if_pos ht] using hit)
    · rw [if_neg (fun h => ht h.1)]
      exact reduce_count chainRadix (Or.inl rfl) x s
        (by simpa only [projection,hk,if_neg ht] using hit)
  | succ k =>
    rw [if_neg (fun h => by omega)]
    apply reduce_count (if (chainSite r i).op = 2 ∧ k = 0 then guardRadix else chainRadix)
      (by split <;> simp) x
    simpa only [projection,hk] using hit

/-- Exact integer comparison with the full non-root rate. This is a
fresh test bound. It does not charge a second output test at the same
address or assert independence after conditioning on adaptive visits. -/
theorem input_rate (r : Route) (i : Nat) (a b : Node) (s : Finset Answer)
    (hit : ∀ y ∈ s, inputTest r i a b y) :
    s.card * (135*2^179) ≤ (2^59+135)*2^256 := by
  by_cases h : (r.depth i).val = 0 ∧ i < 49
  · have hn : ¬ (i = 49 ∧ (r.depth i).val = 6) := by omega
    have cost (x : Node) : (s.filter fun y => projection r i y = x).card ≤ chainCount := by
      have hr := projected_count r i x (s.filter fun y => projection r i y = x)
        (fun _ hy => (Finset.mem_filter.mp hy).2)
      rw [if_neg hn] at hr
      exact hr
    have sub : s ⊆ (s.filter fun y => projection r i y = a) ∪
        (s.filter fun y => projection r i y = b) := by
      intro y hy
      rcases hit y hy with e|⟨_,_,e⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy,e⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy,e⟩)
    have le := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (cost a) (cost b)))
    exact (Nat.mul_le_mul_right _ le).trans (by decide)
  · have hr := projected_count r i a s (fun y hy =>
      (hit y hy).resolve_right fun hz => h ⟨hz.1,hz.2.1⟩)
    apply (Nat.mul_le_mul_right _ hr).trans
    split <;> decide

#print axioms reduce_count
#print axioms half_count
#print axioms projected_count
#print axioms input_rate
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
