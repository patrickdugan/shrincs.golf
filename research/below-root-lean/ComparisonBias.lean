import ShrincsGolfCandidate.Match.Tapered.SkelSign
import ShrincsGolfCandidate.S2795.RedOverGen
import ShrincsGolfCandidate.S2795.RedFieldLucas
import ShrincsGolfCandidate.S2795.RedBias
import ShrincsGolfCandidate.S2795.RedBillGen

/-!
# Primality, tree indexing, carry shift, and two-sided bias (`ComparisonBias.lean`)

Lightweight arithmetic and probability foundation (importing only `SkelSign` and `S2795.Red*`,
keeping RSS ~3.1 GiB well under `-M3750`):
- Primality of `S2769.P_F` (`prime_PF`)
- Hypertree indexing (`treeCount`, `posOf`, `tree_posOf`, `leaf_posOf`, `xor_one_lt_N`)
- Carry shift involution (`shiftAns`, `shiftEquiv`, `hit_shiftAns`, `judge_shiftAns`)
- Two-sided `Near`/`NearLo` bias for `CoefTab` (`K_BIAS`, `K_BIAS_sq_le`)
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2769
  (Tr grpLeaves grpCalls grpCoefs nGrps coefsOf startOf P_F L_MAX)
open ShrincsGolfCandidate.S2795 (joinAns)
open ShrincsGolfCandidate.S2795.Red
  (joinAns_lt joinAns_inj card_answers finite_bitVec256 prime_of_lucasOk)
open ShrincsGolfCandidate.S2795.Red.Gen
  (Near ev_uniform fib near_digits one_add_inv_pow_le digits)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

/-! ### 1. Primality of `S2769.P_F` -/

private theorem prime_0 : Nat.Prime 33863831 :=
  prime_of_lucasOk (a := 14) (qs := [2, 5, 7, 11, 13, 17, 199])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by decide +kernel)

private theorem prime_1 : Nat.Prime 1683683761 :=
  prime_of_lucasOk (a := 13) (qs := [2, 2, 2, 2, 3, 5, 11, 109, 5851])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by decide +kernel)

private theorem prime_2 : Nat.Prime 2706323 :=
  prime_of_lucasOk (a := 2) (qs := [2, 19, 229, 311])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by decide +kernel)

private theorem prime_3 : Nat.Prime 5169076931 :=
  prime_of_lucasOk (a := 2) (qs := [2, 5, 191, 2706323])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_2, by simp⟩)
    (by decide +kernel)

private theorem prime_4 : Nat.Prime 76108586129 :=
  prime_of_lucasOk (a := 3) (qs := [2, 2, 2, 2, 179, 307, 86561])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by decide +kernel)

private theorem prime_5 : Nat.Prime 152217172259 :=
  prime_of_lucasOk (a := 2) (qs := [2, 76108586129])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, prime_4, by simp⟩)
    (by decide +kernel)

theorem prime_PF : Nat.Prime P_F :=
  prime_of_lucasOk (a := 3) (qs := [2, 2, 2, 33863831, 1683683761, 5169076931, 152217172259])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_0, prime_1, prime_3, prime_5, by simp⟩)
    (by decide +kernel)

instance fact_prime_PF : Fact (Nat.Prime P_F) := ⟨prime_PF⟩

/-! ### 2. Hypertree indexing -/

theorem htN_eq_N : ∀ l : Fin 4, S2769.htN l.val = N l.val := by decide

def treeCount : Nat → Nat
  | 0 => N 1 * N 2 * N 3
  | 1 => N 2 * N 3
  | 2 => N 3
  | _ => 1

theorem treeCount_mul_span (l : Fin 4) : treeCount l.val * HT.span (l.val + 1) = positions := by
  fin_cases l <;> decide

theorem treeCount_lt_2p37 (l : Fin 4) : treeCount l.val < 2 ^ 37 := by
  fin_cases l <;> decide

theorem span_succ_pos (l : Fin 4) : 0 < HT.span (l.val + 1) := by
  fin_cases l <;> decide

theorem tree_lt_treeCount (p : Pos) (l : Fin 4) : HT.tree p l.val < treeCount l.val := by
  rw [HT.tree, Nat.div_lt_iff_lt_mul (span_succ_pos l), treeCount_mul_span]
  exact p.isLt

theorem leaf_lt_N (p : Pos) (l : Fin 4) : HT.leaf p l.val < N l.val :=
  Nat.mod_lt _ (by fin_cases l <;> decide)

theorem N_pos (l : Fin 4) : 0 < N l.val := by fin_cases l <;> decide
theorem N_le_1024 (l : Fin 4) : N l.val ≤ 1024 := by fin_cases l <;> decide
theorem L_le_32 (l : Fin 4) : L l.val ≤ 32 := by fin_cases l <;> decide
theorem L_ge_3 (l : Fin 4) : 3 ≤ L l.val := by fin_cases l <;> decide
theorem w_le_66 (l : Fin 4) : w l.val ≤ 66 := by fin_cases l <;> decide
theorem w_le_128 (l : Fin 4) : w l.val ≤ 128 := by fin_cases l <;> decide
theorem w_ge_2 (l : Fin 4) : 2 ≤ w l.val := by fin_cases l <;> decide
theorem nGrps_lt_1024 (l : Fin 4) : nGrps l.val < 1024 := by fin_cases l <;> decide
theorem grpCalls_lt_32 (l : Fin 4) (g : Fin (nGrps l.val)) : grpCalls l.val g.val < 32 := by
  unfold grpCalls grpLeaves; omega

theorem posOf_bound (l : Fin 4) (tr : Fin (treeCount l.val)) (idx : Fin (N l.val)) :
    (tr.val * N l.val + idx.val) * HT.span l.val < positions := by
  have h1 : tr.val * N l.val + idx.val < treeCount l.val * N l.val := by
    have htr := tr.isLt; have hidx := idx.isLt
    calc tr.val * N l.val + idx.val < tr.val * N l.val + N l.val := Nat.add_lt_add_left hidx _
      _ = (tr.val + 1) * N l.val := by ring
      _ ≤ treeCount l.val * N l.val := Nat.mul_le_mul_right _ htr
  have hsp : 0 < HT.span l.val := (HT.span_mul l.val l.isLt).1
  have hmul : treeCount l.val * N l.val * HT.span l.val = positions := by
    fin_cases l <;> decide
  calc (tr.val * N l.val + idx.val) * HT.span l.val
      < (treeCount l.val * N l.val) * HT.span l.val := Nat.mul_lt_mul_of_pos_right h1 hsp
    _ = positions := hmul

def posOf (l : Fin 4) (tr : Fin (treeCount l.val)) (idx : Fin (N l.val)) : Pos :=
  ⟨(tr.val * N l.val + idx.val) * HT.span l.val, posOf_bound l tr idx⟩

theorem tree_posOf (l : Fin 4) (tr : Fin (treeCount l.val)) (idx : Fin (N l.val)) :
    HT.tree (posOf l tr idx) l.val = tr.val := by
  have hsp : 0 < HT.span l.val := (HT.span_mul l.val l.isLt).1
  have hN : 0 < N l.val := N_pos l
  unfold HT.tree posOf
  rw [HT.span, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hsp,
      Nat.mul_comm tr.val (N l.val), Nat.mul_add_div hN, Nat.div_eq_of_lt idx.isLt, Nat.add_zero]

theorem leaf_posOf (l : Fin 4) (tr : Fin (treeCount l.val)) (idx : Fin (N l.val)) :
    HT.leaf (posOf l tr idx) l.val = idx.val := by
  have hsp : 0 < HT.span l.val := (HT.span_mul l.val l.isLt).1
  unfold HT.leaf posOf
  rw [Nat.mul_div_cancel _ hsp, Nat.mul_comm tr.val (N l.val), Nat.mul_add_mod, Nat.mod_eq_of_lt idx.isLt]

theorem treeCount_succ (l : Nat) (hl : l < 3) :
    treeCount l = treeCount (l + 1) * N (l + 1) := by
  interval_cases l <;> decide

theorem tree_up_eq (p : Pos) (l : Nat) (_hl : l < 3) :
    HT.tree p l = HT.tree p (l + 1) * N (l + 1) + HT.leaf p (l + 1) := by
  unfold HT.tree HT.leaf
  have hsp : HT.span (l + 2) = HT.span (l + 1) * N (l + 1) := rfl
  rw [hsp, ← Nat.div_div_eq_div_mul, Nat.mul_comm]
  exact (Nat.div_add_mod (p.val / HT.span (l + 1)) (N (l + 1))).symm

theorem tree_posOf_zero_up (l : Fin 4) (hl : l.val < 3) (tr : Fin (treeCount l.val)) :
    HT.tree (posOf l tr ⟨0, N_pos l⟩) (l.val + 1) = tr.val / N (l.val + 1) ∧
    HT.leaf (posOf l tr ⟨0, N_pos l⟩) (l.val + 1) = tr.val % N (l.val + 1) := by
  have heq := tree_up_eq (posOf l tr ⟨0, N_pos l⟩) l.val hl
  rw [tree_posOf] at heq
  have hN : 0 < N (l.val + 1) := N_pos ⟨l.val + 1, by omega⟩
  have hlf : HT.leaf (posOf l tr ⟨0, N_pos l⟩) (l.val + 1) < N (l.val + 1) :=
    leaf_lt_N _ ⟨l.val + 1, by omega⟩
  constructor
  · have hdiv : (HT.tree (posOf l tr ⟨0, N_pos l⟩) (l.val + 1) * N (l.val + 1) +
        HT.leaf (posOf l tr ⟨0, N_pos l⟩) (l.val + 1)) / N (l.val + 1) =
        HT.tree (posOf l tr ⟨0, N_pos l⟩) (l.val + 1) := by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hlf, Nat.add_zero]
    rw [heq, hdiv]
  · rw [heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlf]

private theorem testBit_two_mul_succ (m k : Nat) :
    (2 * m).testBit (k + 1) = m.testBit k ∧ (2 * m + 1).testBit (k + 1) = m.testBit k := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
  have h1 : 2 * m / 2 = m := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

private theorem testBit_one_succ (k : Nat) : Nat.testBit 1 (k + 1) = false := by
  have hlt : 1 < 2 ^ (k + 1) :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le k)))
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

theorem xor_one_lt_N (l : Fin 4) {i : Nat} (hi : i < N l.val) : i ^^^ 1 < N l.val := by
  have hev : N l.val % 2 = 0 := by fin_cases l <;> decide
  have hxor : i ^^^ 1 = if i % 2 = 0 then i + 1 else i - 1 := by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [if_pos h]
      have hi_eq : i = 2 * (i / 2) := by omega
      rw [hi_eq]
      apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
        rw [Nat.testBit_xor, (testBit_two_mul_succ (i / 2) k).1, (testBit_two_mul_succ (i / 2) k).2,
            testBit_one_succ, Bool.xor_false]
    · rw [if_neg (by omega)]
      have hi_eq : i = 2 * (i / 2) + 1 := by omega
      have h1 : (2 * (i / 2) + 1) ^^^ 1 = 2 * (i / 2) := by
        apply Nat.eq_of_testBit_eq; intro k
        cases k with
        | zero => simp [Nat.testBit_zero]
        | succ k =>
          rw [Nat.testBit_xor, (testBit_two_mul_succ (i / 2) k).1, (testBit_two_mul_succ (i / 2) k).2,
              testBit_one_succ, Bool.xor_false]
      rw [hi_eq, h1]; omega
  rw [hxor]; split_ifs <;> omega

def srchCap (l : Nat) : Nat :=
  if l < 3 then HB l + mT l else HB 3

theorem srchCap_pos (l : Fin 4) : 0 < srchCap l.val := by
  fin_cases l <;> decide

theorem treeShape_hard (l : Fin 4) : (treeShape l.val).hard = HB l.val := by
  have h := shape_cost
  rw [List.all_eq_true] at h
  have hl := h l.val (List.mem_range.2 l.isLt)
  exact beq_iff_eq.1 hl

theorem treeShape_join (l : Fin 4) :
    ∃ b tl tr, treeShape l.val = .join b (if l.val < 3 then mT l.val else 1) tl tr := by
  fin_cases l <;> exact ⟨_, _, _, rfl⟩

/-! ### 3. Carry shift bijection (`shiftAns`, `shiftEquiv`) -/

theorem ct_nums : ∀ l : Fin 4, 0 < NX l.val ∧ 0 < CT l.val ∧ KH * CT l.val * NX l.val ≤ 2 ^ 144 := by
  decide +kernel

def swapC (l c t : Nat) : Nat :=
  if c < CT l ∧ t < CT l then (Equiv.swap 0 c) t else t

theorem swapC_lt (l c t : Nat) (ht : t < CT l) : swapC l c t < CT l := by
  unfold swapC
  split_ifs with h
  · rw [Equiv.swap_apply_def]; split_ifs <;> omega
  · exact ht

theorem swapC_invol (l c t : Nat) : swapC l c (swapC l c t) = t := by
  unfold swapC
  split_ifs with h1 h2
  · exact Equiv.swap_apply_self 0 c t
  · exfalso; apply h2
    refine ⟨h1.1, ?_⟩
    rw [Equiv.swap_apply_def]; split_ifs <;> omega
  · rfl

theorem swapC_eq_iff (l c t : Nat) (hc : c < CT l) (ht : t < CT l) :
    swapC l c t = c ↔ t = 0 := by
  unfold swapC
  rw [if_pos ⟨hc, ht⟩, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · subst h2; exact ⟨fun e => e.symm, fun e => e.symm⟩
  · exact ⟨fun e => absurd e h2, fun e => absurd e h1⟩

def shiftAns (l c : Nat) (a : Answer) : Answer :=
  let x := a.toNat % 2 ^ 144
  if x < KH * CT l * NX l then
    let hi := a.toNat / 2 ^ 144
    let q := x / (CT l * NX l)
    let t := x / NX l % CT l
    let r := x % NX l
    BitVec.ofNat 256 (hi * 2 ^ 144 + ((q * CT l + swapC l c t) * NX l + r))
  else a

private theorem div_mul_add_right {a b m : Nat} (hm : 0 < m) (hb : b < m) :
    (a * m + b) / m = a := by
  rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]

private theorem mod_mul_add_right {a b m : Nat} (hb : b < m) :
    (a * m + b) % m = b := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

theorem shiftAns_parts (l : Fin 4) (c : Nat) (a : Answer)
    (hx : a.toNat % 2 ^ 144 < KH * CT l.val * NX l.val) :
    (shiftAns l.val c a).toNat % 2 ^ 144 =
      ((a.toNat % 2 ^ 144 / (CT l.val * NX l.val) * CT l.val +
        swapC l.val c (a.toNat % 2 ^ 144 / NX l.val % CT l.val)) * NX l.val +
       a.toNat % 2 ^ 144 % NX l.val) ∧
    (shiftAns l.val c a).toNat / 2 ^ 144 = a.toNat / 2 ^ 144 ∧
    (shiftAns l.val c a).toNat % 2 ^ 144 < KH * CT l.val * NX l.val := by
  obtain ⟨hN, hC, hB⟩ := ct_nums l
  set x := a.toNat % 2 ^ 144
  set hi := a.toNat / 2 ^ 144
  set q := x / (CT l.val * NX l.val)
  set t := x / NX l.val % CT l.val
  set r := x % NX l.val
  have hq : q < KH := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hC hN)]
    simpa [Nat.mul_assoc] using hx
  have ht : t < CT l.val := Nat.mod_lt _ hC
  have hsw : swapC l.val c t < CT l.val := swapC_lt l.val c t ht
  have hr : r < NX l.val := Nat.mod_lt _ hN
  have hlow : (q * CT l.val + swapC l.val c t) * NX l.val + r < KH * CT l.val * NX l.val := by
    have h1 : q * CT l.val + swapC l.val c t < KH * CT l.val := by
      calc q * CT l.val + swapC l.val c t < q * CT l.val + CT l.val := Nat.add_lt_add_left hsw _
        _ = (q + 1) * CT l.val := by ring
        _ ≤ KH * CT l.val := Nat.mul_le_mul_right _ hq
    calc (q * CT l.val + swapC l.val c t) * NX l.val + r
        < (q * CT l.val + swapC l.val c t) * NX l.val + NX l.val := Nat.add_lt_add_left hr _
      _ = (q * CT l.val + swapC l.val c t + 1) * NX l.val := by ring
      _ ≤ (KH * CT l.val) * NX l.val := Nat.mul_le_mul_right _ h1
  have hlow144 : (q * CT l.val + swapC l.val c t) * NX l.val + r < 2 ^ 144 :=
    lt_of_lt_of_le hlow hB
  have hhi : hi < 2 ^ 112 := by
    have ha := a.isLt
    change a.toNat / 2 ^ 144 < 2 ^ 112
    omega
  have htot : hi * 2 ^ 144 + ((q * CT l.val + swapC l.val c t) * NX l.val + r) < 2 ^ 256 := by
    omega
  have hval : (shiftAns l.val c a).toNat =
      hi * 2 ^ 144 + ((q * CT l.val + swapC l.val c t) * NX l.val + r) := by
    unfold shiftAns
    dsimp only
    rw [if_pos hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot]
  refine ⟨?_, ?_, ?_⟩
  · rw [hval, mod_mul_add_right hlow144]
  · rw [hval, div_mul_add_right (by positivity) hlow144]
  · rw [hval, mod_mul_add_right hlow144]; exact hlow

theorem shiftAns_invol (l : Fin 4) (c : Nat) (a : Answer) :
    shiftAns l.val c (shiftAns l.val c a) = a := by
  by_cases hx : a.toNat % 2 ^ 144 < KH * CT l.val * NX l.val
  · obtain ⟨hN, hC, _⟩ := ct_nums l
    obtain ⟨h1, h2, h3⟩ := shiftAns_parts l c a hx
    obtain ⟨h1', h2', _⟩ := shiftAns_parts l c (shiftAns l.val c a) h3
    set x := a.toNat % 2 ^ 144
    set q := x / (CT l.val * NX l.val)
    set t := x / NX l.val % CT l.val
    set r := x % NX l.val
    have hr : r < NX l.val := Nat.mod_lt _ hN
    have hsw : swapC l.val c t < CT l.val := swapC_lt l.val c t (Nat.mod_lt _ hC)
    have hdivN : ((q * CT l.val + swapC l.val c t) * NX l.val + r) / NX l.val =
        q * CT l.val + swapC l.val c t := div_mul_add_right hN hr
    have hmodN : ((q * CT l.val + swapC l.val c t) * NX l.val + r) % NX l.val = r :=
      mod_mul_add_right hr
    have hdivCN : ((q * CT l.val + swapC l.val c t) * NX l.val + r) / (CT l.val * NX l.val) = q := by
      rw [Nat.mul_comm (CT l.val) (NX l.val), ← Nat.div_div_eq_div_mul, hdivN,
          div_mul_add_right hC hsw]
    have hmodC : ((q * CT l.val + swapC l.val c t) * NX l.val + r) / NX l.val % CT l.val =
        swapC l.val c t := by
      rw [hdivN, mod_mul_add_right hsw]
    rw [h1, hdivCN, hmodC, hmodN, swapC_invol] at h1'
    have hx_eq : (q * CT l.val + t) * NX l.val + r = x := by
      have hqt : q * CT l.val + t = x / NX l.val := by
        dsimp only [q, t]
        rw [Nat.mul_comm (CT l.val) (NX l.val), ← Nat.div_div_eq_div_mul, Nat.mul_comm]
        exact Nat.div_add_mod (x / NX l.val) (CT l.val)
      rw [hqt, Nat.mul_comm]
      exact Nat.div_add_mod x (NX l.val)
    rw [hx_eq] at h1'
    rw [h2] at h2'
    apply BitVec.eq_of_toNat_eq
    have e1 := Nat.div_add_mod (shiftAns l.val c (shiftAns l.val c a)).toNat (2 ^ 144)
    have e2 := Nat.div_add_mod a.toNat (2 ^ 144)
    omega
  · unfold shiftAns; dsimp only; rw [if_neg hx, if_neg hx]

def shiftEquiv (l : Fin 4) (c : Nat) : Answer ≃ Answer where
  toFun := shiftAns l.val c
  invFun := shiftAns l.val c
  left_inv := shiftAns_invol l c
  right_inv := shiftAns_invol l c

theorem hit_shiftAns (l : Fin 4) {c : Nat} (hc : c < CT l.val) (a : Answer) :
    hit l.val c (shiftAns l.val c a) = hit l.val 0 a := by
  by_cases hx : a.toNat % 2 ^ 144 < KH * CT l.val * NX l.val
  · obtain ⟨hN, hC, _⟩ := ct_nums l
    obtain ⟨h1, _, h3⟩ := shiftAns_parts l c a hx
    set x := a.toNat % 2 ^ 144
    set q := x / (CT l.val * NX l.val)
    set t := x / NX l.val % CT l.val
    set r := x % NX l.val
    have hr : r < NX l.val := Nat.mod_lt _ hN
    have ht : t < CT l.val := Nat.mod_lt _ hC
    have hsw : swapC l.val c t < CT l.val := swapC_lt l.val c t ht
    have hdivN : ((q * CT l.val + swapC l.val c t) * NX l.val + r) / NX l.val =
        q * CT l.val + swapC l.val c t := div_mul_add_right hN hr
    have hmodN : ((q * CT l.val + swapC l.val c t) * NX l.val + r) % NX l.val = r :=
      mod_mul_add_right hr
    have hmodC : ((q * CT l.val + swapC l.val c t) * NX l.val + r) / NX l.val % CT l.val =
        swapC l.val c t := by
      rw [hdivN, mod_mul_add_right hsw]
    unfold hit
    dsimp only
    rw [h1, hmodN, hmodC]
    have hlt' : ((q * CT l.val + swapC l.val c t) * NX l.val + r) < KH * CT l.val * NX l.val := by
      rwa [h1] at h3
    have hiff : (((q * CT l.val + swapC l.val c t) * NX l.val + r) < KH * CT l.val * NX l.val ∧
        swapC l.val c t = c) ↔ (x < KH * CT l.val * NX l.val ∧ t = 0) := by
      simp only [hlt', hx, true_and, swapC_eq_iff l.val c t hc ht]
    by_cases ht0 : t = 0
    · rw [if_pos (hiff.2 ⟨hx, ht0⟩), if_pos ⟨hx, ht0⟩]
    · rw [if_neg (fun h => ht0 (hiff.1 h).2), if_neg (fun h => ht0 h.2)]
  · unfold hit shiftAns
    dsimp only
    rw [if_neg hx, if_neg (fun h => hx h.1), if_neg (fun h => hx h.1)]

theorem judge_shiftAns (l : Fin 4) {c : Nat} (hc : c < CT l.val) (a : Answer) :
    (judge l.val c).ok (shiftAns l.val c a) = (judge l.val 0).ok a ∧
    (judge l.val c).bad (shiftAns l.val c a) = (judge l.val 0).bad a := by
  simp only [judge, hit_shiftAns l hc a, and_self]

/-! ### 4. Two-sided bias (`Near` and `NearLo`) for ideal `CoefTab` -/

/-- Lower-bound counterpart of `Near`: no fibre is smaller than `1 / K` times the average. -/
def NearLo {A C : Type} (φ : A → C) (K : ℝ≥0∞) : Prop :=
  ∀ c, (Nat.card A : ℝ≥0∞) ≤ K * (Nat.card {a // φ a = c} : ℝ≥0∞) * Nat.card C

section NearLoSec
variable {A C : Type} {φ : A → C} {K : ℝ≥0∞}

theorem NearLo.mono {K' : ℝ≥0∞} (h : NearLo φ K) (hK : K ≤ K') : NearLo φ K' :=
  fun c => (h c).trans (by gcongr)

theorem NearLo.lift_le [SampleableType A] [SampleableType C]
    (h : NearLo φ K) (hs : Function.Surjective φ) (f : A → ℝ≥0∞) :
    expectedValue ($ᵗ C) (fun c => expectedValue (fib hs c) f) ≤ K * expectedValue ($ᵗ A) f := by
  have := Fintype.ofFinite A; have := Fintype.ofFinite C
  have : DecidableEq C := Classical.decEq C
  have hA0 : (Fintype.card A : ℝ≥0∞) ≠ 0 := by simp
  have hC0 : (Fintype.card C : ℝ≥0∞) ≠ 0 := by simp
  have hAt : (Fintype.card A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hCt : (Fintype.card C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ev_uniform, ev_uniform, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := φ), Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hfib_pos : 0 < Nat.card {a // φ a = c} := by
    obtain ⟨a0, ha0⟩ := hs c
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.2 ⟨⟨a0, ha0⟩⟩
  have hf0 : (Nat.card {a // φ a = c} : ℝ≥0∞) ≠ 0 := by exact_mod_cast hfib_pos.ne'
  have hft : (Nat.card {a // φ a = c} : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hev : expectedValue (fib hs c) f =
      (Nat.card {a // φ a = c} : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.univ.filter (fun a => φ a = c), f a := by
    rw [expectedValue_def, tsum_fintype, Finset.mul_sum]
    have hsum : ∑ a : A, Pr[= a | fib hs c] * f a =
        ∑ a ∈ Finset.univ.filter (fun a => φ a = c), Pr[= a | fib hs c] * f a := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => φ a = c)]
      have hz : ∑ a ∈ Finset.univ.filter (fun a => ¬ φ a = c), Pr[= a | fib hs c] * f a = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hne : φ a ≠ c := (Finset.mem_filter.1 ha).2
        unfold fib
        rw [S2795.Red.Gen.prob_unif_eq, if_neg hne, zero_mul]
      rw [hz, add_zero]
    rw [hsum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have heq : φ a = c := (Finset.mem_filter.1 ha).2
    unfold fib
    rw [S2795.Red.Gen.prob_unif_eq, if_pos heq]
  have hc := h c
  rw [Nat.card_eq_fintype_card (α := A), Nat.card_eq_fintype_card (α := C)] at hc
  have hinv : ((Fintype.card C : ℝ≥0∞)⁻¹ * (Nat.card {a // φ a = c} : ℝ≥0∞)⁻¹) ≤
      K * (Fintype.card A : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl hC0) (Or.inl hCt), ← div_eq_mul_inv,
        ← one_mul (((Fintype.card C : ℝ≥0∞) * (Nat.card {a // φ a = c} : ℝ≥0∞))⁻¹), ← div_eq_mul_inv,
        ENNReal.div_le_iff (mul_ne_zero hC0 hf0) (ENNReal.mul_ne_top hCt hft),
        mul_comm (K / _), ← mul_div_assoc,
        ENNReal.le_div_iff_mul_le (Or.inl hA0) (Or.inl hAt), one_mul]
    calc (Fintype.card A : ℝ≥0∞) ≤ K * (Nat.card {a // φ a = c} : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞) := hc
      _ = ((Fintype.card C : ℝ≥0∞) * (Nat.card {a // φ a = c} : ℝ≥0∞)) * K := by ring
  rw [hev, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_assoc]
  gcongr

theorem NearLo.pi {G : Type} [Fintype G] {A C : G → Type}
    {φ : (g : G) → A g → C g} {K : ℝ≥0∞} (h : ∀ g, NearLo (φ g) K) :
    NearLo (fun (a : (g : G) → A g) g => φ g (a g)) (K ^ Fintype.card G) := fun c => by
  have e : {a : (g : G) → A g // (fun g => φ g (a g)) = c} ≃ ((g : G) → {a : A g // φ g a = c g}) :=
    (Equiv.subtypeEquivRight fun a => funext_iff).trans (Equiv.subtypePiEquivPi (p := fun g a => φ g a = c g))
  rw [Nat.card_congr e, Nat.card_pi, Nat.card_pi, Nat.card_pi,
      Nat.cast_prod, Nat.cast_prod, Nat.cast_prod,
      show K ^ Fintype.card G = ∏ _ : G, K by simp,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' fun g _ => h g (c g)

end NearLoSec

theorem joinAns_surjT (m X : Nat) (hX : X < 2 ^ (256 * m)) :
    ∃ a : Fin m → BitVec 256, joinAns (List.ofFn a) = X := by
  have := finite_bitVec256
  have hf : Function.Injective fun a : Fin m → BitVec 256 =>
      (⟨joinAns (List.ofFn a), by simpa using joinAns_lt (List.ofFn a)⟩ : Fin (2 ^ (256 * m))) :=
    fun a b h => List.ofFn_injective (joinAns_inj (by simp) (congrArg Fin.val h))
  obtain ⟨a, ha⟩ := (hf.bijective_of_nat_card_le (by rw [card_answers, Nat.card_fin])).2 ⟨X, hX⟩
  exact ⟨a, congrArg Fin.val ha⟩

theorem digits_surjT (p n : Nat) [hp : Fact p.Prime] (c : Fin n → Fin p) :
    ∃ X < p ^ n, digits p n X = c := by
  have hf : Function.Injective fun X : Fin (p ^ n) => digits p n X.val := fun X Y h => Fin.ext (by
    have := S2795.Red.Gen.mod_pow_eq_of_digits h
    rwa [Nat.mod_eq_of_lt X.isLt, Nat.mod_eq_of_lt Y.isLt] at this)
  obtain ⟨X, hX⟩ := (hf.bijective_of_nat_card_le (by simp)).2 c
  exact ⟨X.val, X.isLt, hX⟩

theorem nearLo_digits {A : Type} [Finite A] (p n R : Nat) [hp : Fact p.Prime]
    (j : A → Nat) (hj : Function.Injective j) (hN : ∀ a, j a < Nat.card A)
    (hR : 0 < R) (hb : p ^ n * R ≤ Nat.card A) :
    NearLo (fun a => digits p n (j a)) (1 + (R : ℝ≥0∞)⁻¹) := fun c => by
  have hM : 0 < p ^ n := pow_pos hp.out.pos n
  have := Fintype.ofFinite A
  have hbij : Function.Bijective (fun a : A => (⟨j a, hN a⟩ : Fin (Nat.card A))) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b h => hj (congrArg Fin.val h), by simp [Nat.card_eq_fintype_card]⟩
  obtain ⟨r, hr, hdr⟩ := digits_surjT p n c
  set q := Nat.card A / p ^ n
  have hq_ge : q ≤ Nat.card {a // digits p n (j a) = c} := by
    rw [← Nat.card_fin q]
    have hex : ∀ k : Fin q, ∃ a : A, j a = k.val * p ^ n + r := by
      intro k
      have hlt : k.val * p ^ n + r < Nat.card A := by
        have hk : k.val + 1 ≤ q := k.isLt
        calc k.val * p ^ n + r < k.val * p ^ n + p ^ n := Nat.add_lt_add_left hr _
          _ = (k.val + 1) * p ^ n := by ring
          _ ≤ q * p ^ n := Nat.mul_le_mul_right _ hk
          _ ≤ Nat.card A := Nat.div_mul_le_self _ _
      obtain ⟨a, ha⟩ := hbij.2 ⟨k.val * p ^ n + r, hlt⟩
      exact ⟨a, congrArg Fin.val ha⟩
    choose g hg using hex
    have hdig : ∀ k : Fin q, digits p n (j (g k)) = c := by
      intro k
      rw [hg k]
      funext i
      simp only [digits, ← hdr]
      apply Fin.ext
      have hpow : p ^ i.val * p ^ (n - i.val) = p ^ n := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt i.isLt)]
      have hdiv : (k.val * p ^ n + r) / p ^ i.val = k.val * p ^ (n - i.val) + r / p ^ i.val := by
        have hm : k.val * p ^ n = p ^ i.val * (k.val * p ^ (n - i.val)) := by
          rw [← hpow]; ring
        rw [hm, Nat.mul_add_div (pow_pos hp.out.pos i.val)]
      have hdvd : p ∣ p ^ (n - i.val) := dvd_pow_self p (by omega)
      obtain ⟨m, hm⟩ := hdvd
      have hkm : k.val * (p * m) = p * (k.val * m) := by ring
      dsimp only
      rw [hdiv, hm, hkm, Nat.mul_add_mod]
    refine Nat.card_le_card_of_injective (fun k => ⟨g k, hdig k⟩) fun k1 k2 heq => ?_
    have hval := congrArg (fun x : {a // digits p n (j a) = c} => j x.1) heq
    dsimp only at hval
    rw [hg k1, hg k2] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hM (Nat.add_right_cancel hval))
  have hq_pos : R ≤ q := by
    rw [Nat.le_div_iff_mul_le hM, Nat.mul_comm]; exact hb
  have h1 : Nat.card A ≤ q * p ^ n + p ^ n := by
    have hd := Nat.div_add_mod (Nat.card A) (p ^ n)
    have hmod := Nat.mod_lt (Nat.card A) hM
    rw [Nat.mul_comm] at hd
    change q * p ^ n + Nat.card A % p ^ n = Nat.card A at hd
    omega
  have h2 : ((p ^ n : Nat) : ℝ≥0∞) ≤ (R : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞) * ((p ^ n : Nat) : ℝ≥0∞)) := by
    rw [mul_comm ((R : ℝ≥0∞)⁻¹), ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hR.ne'))
          (Or.inl (ENNReal.natCast_ne_top _))]
    have h3 : p ^ n * R ≤ q * p ^ n := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hq_pos
    exact_mod_cast h3
  have hC : Nat.card (Fin n → Fin p) = p ^ n := by simp
  rw [hC, add_mul, one_mul, add_mul]
  calc (Nat.card A : ℝ≥0∞) ≤ (q : ℝ≥0∞) * ((p ^ n : Nat) : ℝ≥0∞) + ((p ^ n : Nat) : ℝ≥0∞) := by
        exact_mod_cast h1
    _ ≤ (q : ℝ≥0∞) * ((p ^ n : Nat) : ℝ≥0∞) + (R : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞) * ((p ^ n : Nat) : ℝ≥0∞)) :=
        add_le_add le_rfl h2
    _ = (q : ℝ≥0∞) * ((p ^ n : Nat) : ℝ≥0∞) + (R : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞) * ((p ^ n : Nat) : ℝ≥0∞) := by
        ring
    _ ≤ (Nat.card {a // digits p n (j a) = c} : ℝ≥0∞) * ((p ^ n : Nat) : ℝ≥0∞) +
        (R : ℝ≥0∞)⁻¹ * (Nat.card {a // digits p n (j a) = c} : ℝ≥0∞) * ((p ^ n : Nat) : ℝ≥0∞) := by
      gcongr

abbrev GrpIdx := (l : Fin 4) × Fin (treeCount l.val) × Fin (nGrps l.val)
abbrev PrfKey := (g : GrpIdx) × Fin (grpCalls g.1.val g.2.2.val)
abbrev LeafIdx := (l : Fin 4) × Fin (treeCount l.val) × Fin (N l.val)
abbrev ChainKey := (lf : LeafIdx) × Fin (L lf.1.val) × Fin (w lf.1.val - 1)
abbrev SrchKey := (l : Fin 4) × Fin (treeCount l.val) × Fin (srchCap l.val)

abbrev FeT := Fin P_F
abbrev CoefTab := (g : GrpIdx) → Fin (grpCoefs g.1.val g.2.2.val) → FeT
abbrev PrfAns := (g : GrpIdx) → Fin (grpCalls g.1.val g.2.2.val) → Answer

def coefsFromT {m : Nat} (n : Nat) (a : Fin m → Answer) : Fin n → FeT :=
  digits P_F n (joinAns (List.ofFn a))

def coefMap (a : PrfAns) : CoefTab := fun g => coefsFromT _ (a g)

theorem grp_bias_tapered : ∀ (l : Fin 4) (g : Fin (nGrps l.val)),
    P_F ^ grpCoefs l.val g.val * 2 ^ 126 ≤ 2 ^ (256 * grpCalls l.val g.val) := by
  decide +kernel

theorem card_grpIdx : Fintype.card GrpIdx = 9015553367 := by
  rw [Fintype.card_sigma]
  have h : (∑ l : Fin 4, Fintype.card (Fin (treeCount l.val) × Fin (nGrps l.val))) =
      ∑ l : Fin 4, treeCount l.val * nGrps l.val :=
    Finset.sum_congr rfl fun l _ => by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [h]; decide +kernel

noncomputable def K_BIAS : ℝ≥0∞ := 1 + ((2 ^ 89 : Nat) : ℝ≥0∞)⁻¹

theorem near_grpT (g : GrpIdx) :
    Near (coefsFromT (m := grpCalls g.1.val g.2.2.val) (grpCoefs g.1.val g.2.2.val))
      (1 + ((2 ^ 126 : Nat) : ℝ≥0∞)⁻¹) := by
  have := finite_bitVec256
  refine near_digits P_F _ (2 ^ 126)
    (fun a : Fin (grpCalls g.1.val g.2.2.val) → Answer => joinAns (List.ofFn a))
    (fun a b h => List.ofFn_injective (joinAns_inj (by simp) h))
    (fun a => by rw [card_answers]; simpa using joinAns_lt (List.ofFn a))
    (by positivity) ?_
  rw [card_answers]; exact grp_bias_tapered g.1 g.2.2

theorem nearLo_grpT (g : GrpIdx) :
    NearLo (coefsFromT (m := grpCalls g.1.val g.2.2.val) (grpCoefs g.1.val g.2.2.val))
      (1 + ((2 ^ 126 : Nat) : ℝ≥0∞)⁻¹) := by
  have := finite_bitVec256
  refine nearLo_digits P_F _ (2 ^ 126)
    (fun a : Fin (grpCalls g.1.val g.2.2.val) → Answer => joinAns (List.ofFn a))
    (fun a b h => List.ofFn_injective (joinAns_inj (by simp) h))
    (fun a => by rw [card_answers]; simpa using joinAns_lt (List.ofFn a))
    (by positivity) ?_
  rw [card_answers]; exact grp_bias_tapered g.1 g.2.2

theorem near_coefMap : Near coefMap K_BIAS :=
  (Near.pi near_grpT).mono (one_add_inv_pow_le (T := 2 ^ 89) (by positivity) _
    (by rw [card_grpIdx]; decide +kernel) (by positivity))

theorem nearLo_coefMap : NearLo coefMap K_BIAS :=
  (NearLo.pi nearLo_grpT).mono (one_add_inv_pow_le (T := 2 ^ 89) (by positivity) _
    (by rw [card_grpIdx]; decide +kernel) (by positivity))

theorem coefMap_surj : Function.Surjective coefMap := fun co => by
  have hs : ∀ g : GrpIdx, ∃ a : Fin (grpCalls g.1.val g.2.2.val) → Answer, coefsFromT _ a = co g := fun g => by
    obtain ⟨X, hX, hd⟩ := digits_surjT P_F _ (co g)
    have h : P_F ^ grpCoefs g.1.val g.2.2.val ≤ 2 ^ (256 * grpCalls g.1.val g.2.2.val) :=
      (Nat.le_mul_of_pos_right _ (by positivity)).trans (grp_bias_tapered g.1 g.2.2)
    obtain ⟨a, ha⟩ := joinAns_surjT _ X (lt_of_lt_of_le hX h)
    exact ⟨a, by unfold coefsFromT; rw [ha, hd]⟩
  choose a ha using hs
  exact ⟨a, funext ha⟩

theorem K_BIAS_sq_le : K_BIAS * K_BIAS ≤ ENNReal.ofReal (1 + 1 / (2 : ℝ) ^ 80) := by
  have h1 : K_BIAS = ENNReal.ofReal (1 + 1 / (2 : ℝ) ^ 89) := by
    unfold K_BIAS
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 2; push_cast; norm_num
  rw [h1, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

#print axioms prime_PF
#print axioms tree_posOf
#print axioms leaf_posOf
#print axioms xor_one_lt_N
#print axioms shiftAns_invol
#print axioms hit_shiftAns
#print axioms judge_shiftAns
#print axioms NearLo.lift_le
#print axioms near_coefMap
#print axioms nearLo_coefMap
#print axioms coefMap_surj
#print axioms K_BIAS_sq_le

end ShrincsGolfCandidate.Match.Tapered.Comparison
