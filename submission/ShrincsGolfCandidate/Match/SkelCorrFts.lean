import ShrincsGolfCandidate.Match.SignerLog
import ShrincsGolfCandidate.Match.Bind2Wire
import ShrincsGolfCandidate.Match.Bind2Ht
import ShrincsGolfCandidate.S2795.CorrectHt
import ShrincsGolfCandidate.Match.Bind2Fts
import ShrincsGolfCandidate.S2795.RedDiscFts
import Mathlib.Data.List.GetD

set_option Elab.async false

section E1SkelCorrTree

/-! # The verifier climbs to the matched pair that the signer chose (`SkelCorrTree.lean`): `tree_fwd` -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery order evalWithAnswerFn_hQuery)

/-- Nonce range at the end of a route, and the matched bits on the way, lowest first. -/
def bitsOn : Tr → List Bool → Option (Nat × List Nat)
  | .tip r, [] => some (r, [])
  | .join b _ l r, x :: bs => (bitsOn (if x then r else l) bs).map fun q => (q.1, q.2 ++ [b])
  | _, _ => none

theorem route_succ (m i : Nat) : route (m + 1) i = i.testBit m :: route m i := by
  simp [route, List.range_succ]

theorem climb_snoc (h : Hash) (ask : Nat → Nat → Node → Node → Query) (sib : Nat → Node → Node) : ∀ n k idx cur,
    evalWithAnswerFn h (climbM ask sib (n + 1) k idx cur) =
      let x := evalWithAnswerFn h (climbM ask sib n k idx cur)
      let q := order (idx / 2 ^ n) x (sib (k + n) x)
      merkleNodeOf (h (ask (k + n) (idx / 2 ^ (n + 1)) q.1 q.2))
  | 0, k, idx, cur => by
    simp only [climbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, Nat.add_zero]
    rw [show idx / 2 ^ 0 = idx from Nat.div_one idx]; rfl
  | n + 1, k, idx, cur => by
    have e := climb_snoc h ask sib n (k + 1) (idx / 2)
    rw [climbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e, climbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have d (a : Nat) : idx / 2 / 2 ^ a = idx / 2 ^ (a + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ']
    dsimp only
    rw [d, d, show k + 1 + n = k + (n + 1) by omega]

theorem order_bit {i j : Nat} {b : Bool} (hb : i = 2 * j + b.toNat) (x y : Node) : order i (if b then y else x) (if b then x else y) = (x, y) := by
  subst hb; cases b <;> simp [order]

theorem bit_div (idx m : Nat) : idx / 2 ^ m = 2 * (idx / 2 ^ (m + 1)) + (idx.testBit m).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]
  rcases Nat.mod_two_eq_zero_or_one (idx / 2 ^ m) with e | e <;> simp [e] <;> omega

theorem red_lt {H lo hi e : Nat} (hl : lo < 2 ^ e) (hh : hi < H) : lo + hi * 2 ^ e < H * 2 ^ e :=
  calc _ < 2 ^ e + hi * 2 ^ e := Nat.add_lt_add_right hl _
    _ = (hi + 1) * 2 ^ e := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hh
theorem inMerkle_merkleNodeOf (a : BitVec 256) : InMerkle (merkleNodeOf a) := by
  have e := red_lt (a.extractLsb' 0 120).isLt (Nat.mod_lt (a.extractLsb' 128 64).toNat (show HI_A > 0 by decide))
  unfold InMerkle merkleNodeOf; rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans_lt e
theorem inChain_chainNodeOf (a : BitVec 256) : InChain (chainNodeOf a) := by
  have e := red_lt (a.extractLsb' 0 121).isLt (Nat.mod_lt (a.extractLsb' 128 64).toNat (show HI_A > 0 by decide))
  unfold InChain chainNodeOf; rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans_lt e
theorem inStep1_step1NodeOf (a : BitVec 256) : InStep1 (step1NodeOf a) := by
  have e := red_lt (a.extractLsb' 0 121).isLt (Nat.mod_lt (a.extractLsb' 128 64).toNat (show HI_1 > 0 by decide))
  unfold InStep1 step1NodeOf; rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans_lt e

variable (h : Hash) (c : Ctx)

theorem good_in {t : Tr} {k i : Nat} {v : VT} (hv : v.Good h c t k i) : InMerkle v.val := by
  rcases t with _ | _ <;> rcases v with _ | _
  · rw [VT.val, hv.2]; exact inMerkle_merkleNodeOf _
  · exact hv.elim
  · exact hv.elim
  · rw [VT.val, hv.2.1]; exact inMerkle_merkleNodeOf _

/-- What a sibling function must do on a path with siblings `S` and matched bits `B`. -/
def SibOk (sib : Nat → Node → Node) (kk m : Nat) (S : List Node) (B : List Nat) : Prop :=
  ∀ j < m, ∀ cur, agree (B.getD j 0) cur (S.getD j 0) = true → sib (kk + j) cur = S.getD j 0

theorem val_side (s : Bool) (x y : VT) : (if s then x else y).val = if s then x.val else y.val := by cases s <;> rfl
theorem agree_symm {b : Nat} {x y : Node} (e : agree b x y = true) : agree b y x = true := by
  unfold agree at *; rw [beq_iff_eq] at *; exact e.symm
theorem agree_side {b : Nat} {x y : Node} (e : agree b x y = true) (s : Bool) : agree b (if s then y else x) (if s then x else y) = true := by
  cases s
  · exact e
  · exact agree_symm e

theorem sib_init {sib : Nat → Node → Node} {kk m : Nat} {S : List Node} {B : List Nat} {x : Node} {b : Nat} (hS : S.length = m) (hB : B.length = m)
    (hs : SibOk sib kk (m + 1) (S ++ [x]) (B ++ [b])) : SibOk sib kk m S B ∧ ∀ cur, agree b cur x = true → sib (kk + m) cur = x := by
  constructor
  · intro j hj cur ha
    have := hs j (by omega) cur
    rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)] at this
    exact this ha
  · intro cur ha
    have := hs m (by omega) cur
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hS, hB, Nat.sub_self] at this
    exact this ha

/-- One subtree. -/
theorem node_fwd {r idx kk : Nat} : ∀ m t i v B, VT.Good h c t (kk + m) i v → bitsOn t (route m idx) = some (r, B) → idx / 2 ^ m = i →
    (v.path (route m idx)).1.length = m ∧ B.length = m ∧ (v.path (route m idx)).2 < r ∧ (∀ x ∈ (v.path (route m idx)).1, InMerkle x) ∧
    ∀ sib, SibOk sib kk m (v.path (route m idx)).1 B →
      evalWithAnswerFn h (climbM (fun k i => c.ask (k + 1) i 0) sib m kk idx
        (merkleNodeOf (h (c.ask kk idx (v.path (route m idx)).2 (c.lv kk idx).1 (c.lv kk idx).2)))) = v.val := by
  intro m
  induction m with
  | zero =>
    intro t i v B hv hb hi
    rw [pow_zero, Nat.div_one] at hi
    subst hi
    rcases t with r' | _
    · rcases v with ⟨x, n⟩ | _
      · cases hb
        exact ⟨rfl, rfl, hv.1, by simp [route, VT.path], fun _ _ => hv.2.symm⟩
      · exact hv.elim
    · cases hb
  | succ m ih =>
    intro t i v B hv hb hi
    rw [route_succ] at hb ⊢
    rcases t with _ | ⟨b, n, tl, tr⟩
    · cases hb
    rcases v with _ | ⟨x, l, r'⟩
    · exact hv.elim
    obtain ⟨ag, hx, g1, g2⟩ := hv
    rw [bitsOn] at hb
    obtain ⟨⟨r0, B0⟩, hb0, e⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hg : VT.Good h c (if idx.testBit m then tr else tl) (kk + m) (idx / 2 ^ m) (if idx.testBit m then r' else l) := by
      rw [bit_div, hi]
      cases idx.testBit m
      · exact g1
      · exact g2
    obtain ⟨p1, p2, p3, p4, p6⟩ := ih _ _ _ _ hg hb0 rfl
    have hv2 : InMerkle (if idx.testBit m then l else r').val := by
      cases idx.testBit m
      · exact good_in h c g2
      · exact good_in h c g1
    simp only [VT.path]
    refine ⟨by rw [List.length_append, p1]; rfl, by rw [List.length_append, p2]; rfl, p3, ?_, fun sib hs => ?_⟩
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact p4 y hy
      · rw [List.mem_singleton.1 hy]; exact hv2
    · obtain ⟨s1, s2⟩ := sib_init p1 p2 hs
      have hc := p6 sib s1
      rw [climb_snoc]
      dsimp only
      rw [hc, hi]
      have ha := agree_side ag (idx.testBit m)
      rw [val_side] at s2 ⊢
      rw [s2 _ ha, order_bit (bit_div idx m)]
      exact hx.symm

/-- **The whole tree**: `m + 1` siblings above a nonce node at height `kk`. -/
theorem tree_fwd {t : Tr} {r idx kk m : Nat} {p : VT × VT} {B : List Nat} (hp : PairGood h c t (kk + m + 1) p)
    (hb : bitsOn t (route (m + 1) idx) = some (r, B)) (hi : idx < 2 ^ (m + 1)) :
    (openPair p (route (m + 1) idx)).1.length = m + 1 ∧ (openPair p (route (m + 1) idx)).2 < r ∧ (∀ x ∈ (openPair p (route (m + 1) idx)).1, InMerkle x) ∧
    ∀ sib : Nat → Node → Node, (∀ j < m + 1, ∀ cur,
      let x := (openPair p (route (m + 1) idx)).1.getD j 0
      agree (B.getD j 0) cur x = true →
      (j = m → pkSumOf cur x = pkSumOf p.1.val p.2.val) → sib (kk + j) cur = x) →
      ∃ nd, evalWithAnswerFn h (climbM (fun k i => c.ask (k + 1) i 0) sib m kk idx
        (merkleNodeOf (h (c.ask kk idx (openPair p (route (m + 1) idx)).2 (c.lv kk idx).1 (c.lv kk idx).2)))) = nd ∧
        order (idx / 2 ^ m) nd (sib (kk + m) nd) = nodesOf p := by
  rw [route_succ] at hb ⊢
  rcases t with _ | ⟨b, n, tl, tr⟩
  · exact hp.elim
  obtain ⟨ag, g1, g2⟩ := hp
  rw [Nat.add_sub_cancel] at g1 g2
  rw [bitsOn] at hb
  obtain ⟨⟨r0, B0⟩, hb0, e⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have hd := bit_div idx m
  have hg : VT.Good h c (if idx.testBit m then tr else tl) (kk + m) (idx / 2 ^ m) (if idx.testBit m then p.2 else p.1) := by
    rw [hd, Nat.div_eq_of_lt hi]
    cases idx.testBit m
    · exact g1
    · exact g2
  obtain ⟨p1, p2, p3, p4, p6⟩ := node_fwd h c _ _ _ _ _ hg hb0 rfl
  have hv2 : InMerkle (if idx.testBit m then p.1 else p.2).val := by
    cases idx.testBit m
    · exact good_in h c g2
    · exact good_in h c g1
  simp only [openPair]
  refine ⟨by rw [List.length_append, p1]; rfl, p3, ?_, fun sib hs => ?_⟩
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact p4 y hy
    · rw [List.mem_singleton.1 hy]; exact hv2
  · refine ⟨_, p6 sib ?_, ?_⟩
    · intro j hj cur ha
      have e := hs j (by omega) cur
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)] at e
      exact e ha (by intro h; omega)
    have s2 := hs m (by omega)
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), p1, p2, Nat.sub_self] at s2
    have ha := agree_side ag (idx.testBit m)
    rw [val_side] at s2 ⊢
    have hsum : pkSumOf (if idx.testBit m then p.2.val else p.1.val)
        (if idx.testBit m then p.1.val else p.2.val) = pkSumOf p.1.val p.2.val := by
      cases idx.testBit m
      · rfl
      · exact pkSumOf_comm _ _
    rw [s2 _ ha (fun _ => hsum), List.getD_cons_zero, order_bit hd]; rfl

end ShrincsGolfCandidate.S2769.Corr

end E1SkelCorrTree

section E1SkelCorrBits

/-! # Matched bits on the way to a leaf are those of the wire format (`SkelCorrBits.lean`) -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

private theorem routeBits0_0 : ∀ lf < 128, bitsOn (htShape 0) (leafRoute 0 lf) = some (mNonce 0, (List.range (pathLen 0 lf - 1)).map fun j => layBits 0 lf (j + 1)) := by decide +kernel
private theorem routeBits0_128 : ∀ lf < 128, bitsOn (htShape 0) (leafRoute 0 (lf + 128)) = some (mNonce 0, (List.range (pathLen 0 (lf + 128) - 1)).map fun j => layBits 0 (lf + 128) (j + 1)) := by decide +kernel
private theorem routeBits0_256 : ∀ lf < 128, bitsOn (htShape 0) (leafRoute 0 (lf + 256)) = some (mNonce 0, (List.range (pathLen 0 (lf + 256) - 1)).map fun j => layBits 0 (lf + 256) (j + 1)) := by decide +kernel
private theorem routeBits0_384 : ∀ lf < 128, bitsOn (htShape 0) (leafRoute 0 (lf + 384)) = some (mNonce 0, (List.range (pathLen 0 (lf + 384) - 1)).map fun j => layBits 0 (lf + 384) (j + 1)) := by decide +kernel
private theorem check_bits_ht_0 : ∀ lf < htN 0, bitsOn (htShape 0) (leafRoute 0 lf) = some (mNonce 0, (List.range (pathLen 0 lf - 1)).map fun j => layBits 0 lf (j + 1)) := by
  intro lf hl
  change lf < 512 at hl
  by_cases hx0 : lf < 128
  · exact routeBits0_0 lf hx0
  by_cases hx128 : lf < 256
  · have hh := routeBits0_128 (lf - 128) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 128 ≤ lf)] at hh
  by_cases hx256 : lf < 384
  · have hh := routeBits0_256 (lf - 256) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 256 ≤ lf)] at hh
  have hh := routeBits0_384 (lf - 384) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 384 ≤ lf)] at hh
private theorem routeBits1_0 : ∀ lf < 128, bitsOn (htShape 1) (leafRoute 1 lf) = some (mNonce 1, (List.range (pathLen 1 lf - 1)).map fun j => layBits 1 lf (j + 1)) := by decide +kernel
private theorem routeBits1_128 : ∀ lf < 128, bitsOn (htShape 1) (leafRoute 1 (lf + 128)) = some (mNonce 1, (List.range (pathLen 1 (lf + 128) - 1)).map fun j => layBits 1 (lf + 128) (j + 1)) := by decide +kernel
private theorem routeBits1_256 : ∀ lf < 128, bitsOn (htShape 1) (leafRoute 1 (lf + 256)) = some (mNonce 1, (List.range (pathLen 1 (lf + 256) - 1)).map fun j => layBits 1 (lf + 256) (j + 1)) := by decide +kernel
private theorem routeBits1_384 : ∀ lf < 128, bitsOn (htShape 1) (leafRoute 1 (lf + 384)) = some (mNonce 1, (List.range (pathLen 1 (lf + 384) - 1)).map fun j => layBits 1 (lf + 384) (j + 1)) := by decide +kernel
private theorem routeBits1_512 : ∀ lf < 128, bitsOn (htShape 1) (leafRoute 1 (lf + 512)) = some (mNonce 1, (List.range (pathLen 1 (lf + 512) - 1)).map fun j => layBits 1 (lf + 512) (j + 1)) := by decide +kernel
private theorem routeBits1_640 : ∀ lf < 128, bitsOn (htShape 1) (leafRoute 1 (lf + 640)) = some (mNonce 1, (List.range (pathLen 1 (lf + 640) - 1)).map fun j => layBits 1 (lf + 640) (j + 1)) := by decide +kernel
private theorem routeBits1_768 : ∀ lf < 128, bitsOn (htShape 1) (leafRoute 1 (lf + 768)) = some (mNonce 1, (List.range (pathLen 1 (lf + 768) - 1)).map fun j => layBits 1 (lf + 768) (j + 1)) := by decide +kernel
private theorem routeBits1_896 : ∀ lf < 96, bitsOn (htShape 1) (leafRoute 1 (lf + 896)) = some (mNonce 1, (List.range (pathLen 1 (lf + 896) - 1)).map fun j => layBits 1 (lf + 896) (j + 1)) := by decide +kernel
private theorem check_bits_ht_1 : ∀ lf < htN 1, bitsOn (htShape 1) (leafRoute 1 lf) = some (mNonce 1, (List.range (pathLen 1 lf - 1)).map fun j => layBits 1 lf (j + 1)) := by
  intro lf hl
  change lf < 992 at hl
  by_cases hx0 : lf < 128
  · exact routeBits1_0 lf hx0
  by_cases hx128 : lf < 256
  · have hh := routeBits1_128 (lf - 128) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 128 ≤ lf)] at hh
  by_cases hx256 : lf < 384
  · have hh := routeBits1_256 (lf - 256) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 256 ≤ lf)] at hh
  by_cases hx384 : lf < 512
  · have hh := routeBits1_384 (lf - 384) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 384 ≤ lf)] at hh
  by_cases hx512 : lf < 640
  · have hh := routeBits1_512 (lf - 512) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 512 ≤ lf)] at hh
  by_cases hx640 : lf < 768
  · have hh := routeBits1_640 (lf - 640) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 640 ≤ lf)] at hh
  by_cases hx768 : lf < 896
  · have hh := routeBits1_768 (lf - 768) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 768 ≤ lf)] at hh
  have hh := routeBits1_896 (lf - 896) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 896 ≤ lf)] at hh
private theorem routeBits2_0 : ∀ lf < 128, bitsOn (htShape 2) (leafRoute 2 lf) = some (mNonce 2, (List.range (pathLen 2 lf - 1)).map fun j => layBits 2 lf (j + 1)) := by decide +kernel
private theorem routeBits2_128 : ∀ lf < 128, bitsOn (htShape 2) (leafRoute 2 (lf + 128)) = some (mNonce 2, (List.range (pathLen 2 (lf + 128) - 1)).map fun j => layBits 2 (lf + 128) (j + 1)) := by decide +kernel
private theorem routeBits2_256 : ∀ lf < 128, bitsOn (htShape 2) (leafRoute 2 (lf + 256)) = some (mNonce 2, (List.range (pathLen 2 (lf + 256) - 1)).map fun j => layBits 2 (lf + 256) (j + 1)) := by decide +kernel
private theorem routeBits2_384 : ∀ lf < 128, bitsOn (htShape 2) (leafRoute 2 (lf + 384)) = some (mNonce 2, (List.range (pathLen 2 (lf + 384) - 1)).map fun j => layBits 2 (lf + 384) (j + 1)) := by decide +kernel
private theorem check_bits_ht_2 : ∀ lf < htN 2, bitsOn (htShape 2) (leafRoute 2 lf) = some (mNonce 2, (List.range (pathLen 2 lf - 1)).map fun j => layBits 2 lf (j + 1)) := by
  intro lf hl
  change lf < 512 at hl
  by_cases hx0 : lf < 128
  · exact routeBits2_0 lf hx0
  by_cases hx128 : lf < 256
  · have hh := routeBits2_128 (lf - 128) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 128 ≤ lf)] at hh
  by_cases hx256 : lf < 384
  · have hh := routeBits2_256 (lf - 256) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 256 ≤ lf)] at hh
  have hh := routeBits2_384 (lf - 384) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 384 ≤ lf)] at hh
private theorem routeBits3_0 : ∀ lf < 128, bitsOn (htShape 3) (leafRoute 3 lf) = some (mNonce 3, (List.range (pathLen 3 lf - 1)).map fun j => layBits 3 lf (j + 1)) := by decide +kernel
private theorem routeBits3_128 : ∀ lf < 128, bitsOn (htShape 3) (leafRoute 3 (lf + 128)) = some (mNonce 3, (List.range (pathLen 3 (lf + 128) - 1)).map fun j => layBits 3 (lf + 128) (j + 1)) := by decide +kernel
private theorem routeBits3_256 : ∀ lf < 128, bitsOn (htShape 3) (leafRoute 3 (lf + 256)) = some (mNonce 3, (List.range (pathLen 3 (lf + 256) - 1)).map fun j => layBits 3 (lf + 256) (j + 1)) := by decide +kernel
private theorem routeBits3_384 : ∀ lf < 28, bitsOn (htShape 3) (leafRoute 3 (lf + 384)) = some (mNonce 3, (List.range (pathLen 3 (lf + 384) - 1)).map fun j => layBits 3 (lf + 384) (j + 1)) := by decide +kernel
private theorem check_bits_ht_3 : ∀ lf < htN 3, bitsOn (htShape 3) (leafRoute 3 lf) = some (mNonce 3, (List.range (pathLen 3 lf - 1)).map fun j => layBits 3 lf (j + 1)) := by
  intro lf hl
  change lf < 412 at hl
  by_cases hx0 : lf < 128
  · exact routeBits3_0 lf hx0
  by_cases hx128 : lf < 256
  · have hh := routeBits3_128 (lf - 128) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 128 ≤ lf)] at hh
  by_cases hx256 : lf < 384
  · have hh := routeBits3_256 (lf - 256) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 256 ≤ lf)] at hh
  have hh := routeBits3_384 (lf - 384) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 384 ≤ lf)] at hh

theorem bits_ht : ∀ l < 4, ∀ lf < htN l, bitsOn (htShape l) (leafRoute l lf) = some (mNonce l, (List.range (pathLen l lf - 1)).map fun j => layBits l lf (j + 1)) := by
  intro l h
  interval_cases l
  · exact check_bits_ht_0
  · exact check_bits_ht_1
  · exact check_bits_ht_2
  · exact check_bits_ht_3
private theorem check_bits_fts_0 : ∀ o < 2 ^ (4 + 0), bitsOn (ftsShape (4 + 0)) (route (4 + 0) o) = some (mNonce 4, (List.range (4 + 0)).map (ftsBits (4 + 0))) := by decide +kernel
private theorem check_bits_fts_1 : ∀ o < 2 ^ (4 + 1), bitsOn (ftsShape (4 + 1)) (route (4 + 1) o) = some (mNonce 4, (List.range (4 + 1)).map (ftsBits (4 + 1))) := by decide +kernel
private theorem check_bits_fts_2 : ∀ o < 2 ^ (4 + 2), bitsOn (ftsShape (4 + 2)) (route (4 + 2) o) = some (mNonce 4, (List.range (4 + 2)).map (ftsBits (4 + 2))) := by decide +kernel

theorem bits_fts : ∀ s < 3, ∀ o < 2 ^ (4 + s), bitsOn (ftsShape (4 + s)) (route (4 + s) o) = some (mNonce 4, (List.range (4 + s)).map (ftsBits (4 + s))) := by
  intro s h
  interval_cases s
  · exact check_bits_fts_0
  · exact check_bits_fts_1
  · exact check_bits_fts_2

end ShrincsGolfCandidate.S2769.Corr

end E1SkelCorrBits

section E1SkelCorrWire

/-! # Path nodes come back from the stream (`SkelCorrWire.lean`): `sibAt_fwd`, `pad_fwd`, `topJoin_fwd`, `auth0_join` -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Bind2 (offW slotOff_eq slotOff_end slotBits_le)

/-- A number written in pieces of `w j` bits: its size, and each piece. -/
theorem sum_lt {w x : Nat → Nat} (hx : ∀ j, x j < 2 ^ w j) : ∀ n, ((List.range n).map fun j => x j * 2 ^ offW w j).sum < 2 ^ offW w n
  | 0 => by simp [offW]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, offW, Nat.add_comm (offW w n), pow_add]
    exact red_lt (sum_lt hx n) (hx n)
theorem sum_piece {w x : Nat → Nat} (hx : ∀ j, x j < 2 ^ w j) {j : Nat} : ∀ n, j < n → ((List.range n).map fun j => x j * 2 ^ offW w j).sum / 2 ^ offW w j % 2 ^ w j = x j
  | n + 1, hj => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · have hle : ∀ m, j + 1 ≤ m → offW w j + w j ≤ offW w m := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base => exact le_rfl
        | succ m _ ih => exact ih.trans (Nat.le_add_right _ _)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hle n h)
      rw [hd, show x n * 2 ^ (offW w j + w j + d) = 2 ^ offW w j * (2 ^ w j * (x n * 2 ^ d)) by ring, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
      exact sum_piece hx n h
    · rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (sum_lt hx j), Nat.zero_add, Nat.mod_eq_of_lt (hx j)]

theorem piece_lt (p : HTPos) (L : List Node) (j : Nat) : (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 < 2 ^ (120 - (slotBits p).getD j 0) := by
  refine Nat.div_lt_of_lt_mul ?_
  rw [← pow_add, Nat.add_sub_cancel' (slotBits_le p j)]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem stream_toNat (p : HTPos) (L : List Node) : (streamOf p L).toNat = ((List.range N_MERKLE).map fun j =>
    (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ offW (fun j => 120 - (slotBits p).getD j 0) j).sum ∧
    (streamOf p L).toNat < 2 ^ slotOff p N_MERKLE := by
  have e : ((List.range N_MERKLE).map fun j => (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ slotOff p j) = (List.range N_MERKLE).map fun j =>
      (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ offW (fun j => 120 - (slotBits p).getD j 0) j :=
    List.map_congr_left fun j hj => by rw [slotOff_eq p j (List.mem_range.1 hj).le]
  have hlt := sum_lt (piece_lt p L) N_MERKLE
  have hle : slotOff p N_MERKLE ≤ STREAM_BITS := (slotOff_end p).le
  rw [← slotOff_eq p _ le_rfl] at hlt
  have hs : (streamOf p L).toNat = _ := (BitVec.toNat_ofNat _ _).trans (by rw [e, Nat.mod_eq_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by decide) hle))])
  exact ⟨hs, hs ▸ hlt⟩

theorem node_join {b : Nat} (hb : b ≤ 120) (x cur : Node) (ha : agree b cur x = true) :
    BitVec.ofNat 129 (x.toNat / 2 ^ 120 * 2 ^ 120 + x.toNat % 2 ^ 120 / 2 ^ b * 2 ^ b + cur.toNat % 2 ^ b) = x := by
  have e : cur.toNat % 2 ^ b = x.toNat % 2 ^ 120 % 2 ^ b := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hb)]; exact beq_iff_eq.1 ha
  rw [e, Nat.add_assoc, Nat.div_add_mod', Nat.div_add_mod', BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A sent path node comes back.** -/
theorem sibAt_fwd {p : HTPos} {sg : ParsedSig} {L : List Node} (h1 : sg.hi = fun j => (L.getD j.val 0).toNat / 2 ^ 120) (h2 : sg.stream = streamOf p L) {j : Nat}
    (hj : j < N_MERKLE) (cur : Node) (ha : agree ((slotBits p).getD j 0) cur (L.getD j 0) = true) : sibAt p sg j cur = L.getD j 0 := by
  have e : (sg.stream.extractLsb' (slotOff p j) (120 - (slotBits p).getD j 0)).toNat = (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h2, (stream_toNat p L).1, slotOff_eq p j hj.le]
    exact sum_piece (w := fun j => 120 - (slotBits p).getD j 0) (piece_lt p L) N_MERKLE hj
  unfold sibAt
  dsimp only
  rw [e, dif_pos hj, h1]
  exact node_join (slotBits_le p j) _ _ ha
theorem pad_fwd {p : HTPos} {sg : ParsedSig} {L : List Node} (h2 : sg.stream = streamOf p L) : padOK p sg = true := by
  unfold padOK; rw [h2]; exact decide_eq_true (stream_toNat p L).2

/-! ### Carried nodes -/

theorem auth0_join (l : Nat) {x : Node} (hx : InLeaf l x) : auth0Join l (auth0Strip l x).1 (auth0Strip l x).2 = some x := by
  unfold auth0Join auth0Strip
  dsimp only
  rw [Nat.div_add_mod', if_pos (show x.toNat < LEAF_RADIX l from hx), BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem authTop_join {x : Node} (hx : InMerkle x) :
    authTopJoin (authTopStrip x).1 (authTopStrip x).2 = some (x.toNat / 2 ^ mBit 3 1 / PK_R) :=
  authTopJoinR5_fwd hx

theorem topJoin_fwd {x cur : Node} {pkSum : Nat} (ha : agree (mBit 3 1) cur x = true)
    (hs : pkSum % PK_R = pkSumOf cur x) : topJoin pkSum (x.toNat / 2 ^ mBit 3 1 / PK_R) cur = x :=
  topJoinR5_fwd (beq_iff_eq.1 ha) hs

theorem auth0_rem {l : Nat} (hl : l < 4) {x : Node} (hx : InLeaf l x) : (auth0Strip l x).1 < htAuth0HiRadix l * 2 ^ 104 := by
  have h : ∀ l < 4, LEAF_RADIX l ≤ htCarryT l * (htAuth0HiRadix l * 2 ^ 104) := carried_fit.2
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx (h l hl))
theorem authTop_rem {x : Node} (hx : InMerkle x) : (authTopStrip x).1 < AUTH_TOP_HI * 2 ^ 80 :=
  authTopStripR5_rem hx

end ShrincsGolfCandidate.S2769.Corr

end E1SkelCorrWire

section E1SkelCorrFts

/-!
# The verifier computes the signer's few-time values (`SkelCorrFts.lean`)

Forward direction, on the programs themselves: `rounds_fwd`.
-/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireBgsGuard wireBgsMerge wireBgsPrf)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range)

variable (h : Hash)

/-- `order` of two entries of a family. -/
theorem order_fam (f : Nat → Node) (i : Nat) : order i (f i) (f (i ^^^ 1)) = (f (2 * (i / 2)), f (2 * (i / 2) + 1)) := S2795.Correct.order_nodes f i

theorem fchain_add (pos r ow d i : Nat) : ∀ a st b x, evalWithAnswerFn h (ftsChainM pos r ow d i st (a + b) x) =
    evalWithAnswerFn h (ftsChainM pos r ow d i (st + a) b (evalWithAnswerFn h (ftsChainM pos r ow d i st a x)))
  | 0, st, b, x => by simp [ftsChainM]
  | a + 1, st, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega, ftsChainM, ftsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, fchain_add pos r ow d i a (st + 1) b,
      show st + 1 + a = st + (a + 1) by omega]

theorem save_fst {pos r ow d i e : Nat} (he : e ≤ cap r d) (x : Node) :
    (evalWithAnswerFn h (ftsChainSaveM pos r ow d i e x)).1 = evalWithAnswerFn h (ftsChainM pos r ow d i 0 (cap r d) x) := by
  have e1 := fchain_add h pos r ow d i (cap r d - e) 0 e x
  rw [Nat.sub_add_cancel he, Nat.zero_add] at e1
  rw [e1]; simp only [ftsChainSaveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
theorem save_snd (pos r ow d i e : Nat) (x : Node) : (evalWithAnswerFn h (ftsChainSaveM pos r ow d i e x)).1 =
    evalWithAnswerFn h (ftsChainM pos r ow d i (cap r d - e) e (evalWithAnswerFn h (ftsChainSaveM pos r ow d i e x)).2) := by
  simp only [ftsChainSaveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem div_lt {r lf d : Nat} (hlf : lf < 2 ^ roundL r) (hd : d + 1 ≤ roundL r) : lf / 2 ^ (roundL r - (d + 1)) < 2 ^ d * 2 := by
  rw [← pow_succ, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show d + 1 + (roundL r - (d + 1)) = roundL r by omega]; exact hlf
theorem idx_lt {r lf d : Nat} (hlf : lf < 2 ^ roundL r) (hd : d + 1 ≤ roundL r) : lf / 2 ^ (roundL r - 1 - d) ^^^ 1 < 2 ^ (d + 1) := by
  have e : lf / 2 ^ (roundL r - 1 - d) < 2 ^ d * 2 := by
    rw [← pow_succ, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show d + 1 + (roundL r - 1 - d) = roundL r by omega]; exact hlf
  rw [S2795.Red.xor_one_eq, pow_succ]; generalize lf / 2 ^ (roundL r - 1 - d) = i at *; split_ifs <;> omega

/-- Level `d` of one owner, as values. -/
def chs (pos r ow d e : Nat) (cur : List Node) (j : Nat) : Node × Node := evalWithAnswerFn h (ftsChainSaveM pos r ow d j e (cur.getD j 0))
def nxt (pos r ow d e : Nat) (cur : List Node) : List Node :=
  if d = 0 then (List.range (2 ^ (d + 1))).map fun j => (chs h pos r ow d e cur j).1
  else (List.range (2 ^ d)).map fun p => evalWithAnswerFn h (ftsNodeM pos r ow d p (chs h pos r ow d e cur (2 * p)).1 (chs h pos r ow d e cur (2 * p + 1)).1)

theorem climb_succ {pos r ow lf d : Nat} (ds : List Nat) (cur : List Node) (hi : lf / 2 ^ (roundL r - 1 - d) ^^^ 1 < 2 ^ (d + 1)) :
    evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) cur) =
      ((evalWithAnswerFn h (ftsClimbM pos r ow lf ds d (nxt h pos r ow d (ds.getD d 0) cur))).1,
        (evalWithAnswerFn h (ftsClimbM pos r ow lf ds d (nxt h pos r ow d (ds.getD d 0) cur))).2 ++
          [(chs h pos r ow d (ds.getD d 0) cur (lf / 2 ^ (roundL r - 1 - d) ^^^ 1)).2]) := by
  have e1 : evalWithAnswerFn h (seqM (fun j => ftsChainSaveM pos r ow d j (ds.getD d 0) (cur.getD j 0)) (2 ^ (d + 1)) 0) =
      (List.range (2 ^ (d + 1))).map (chs h pos r ow d (ds.getD d 0) cur) := eval_seqM_range h _ _
  rw [ftsClimbM]
  simp only [evalWithAnswerFn_bind, e1]
  rw [getD_map_range _ _ hi]
  unfold nxt
  split_ifs with h0
  · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.map_map]; rfl
  · have e2 : evalWithAnswerFn h (seqM (fun p => ftsNodeM pos r ow d p ((((List.range (2 ^ (d + 1))).map (chs h pos r ow d (ds.getD d 0) cur)).map Prod.fst).getD (2 * p) 0)
        ((((List.range (2 ^ (d + 1))).map (chs h pos r ow d (ds.getD d 0) cur)).map Prod.fst).getD (2 * p + 1) 0)) (2 ^ d) 0) =
        (List.range (2 ^ d)).map fun p => evalWithAnswerFn h (ftsNodeM pos r ow d p (chs h pos r ow d (ds.getD d 0) cur (2 * p)).1
          (chs h pos r ow d (ds.getD d 0) cur (2 * p + 1)).1) := by
      rw [List.map_map, eval_seqM_range]
      refine List.map_congr_left fun p hp => ?_
      have hp := List.mem_range.1 hp
      rw [pow_succ, getD_map_range _ _ (by omega), getD_map_range _ _ (by omega)]; rfl
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, e2]

theorem climb_length {pos r ow lf : Nat} (ds : List Nat) (hlf : lf < 2 ^ roundL r) : ∀ n ≤ roundL r, ∀ cur,
    (evalWithAnswerFn h (ftsClimbM pos r ow lf ds n cur)).2.length = n
  | 0, _, _ => rfl
  | d + 1, hd, cur => by
    rw [climb_succ h ds cur (idx_lt hlf hd), List.length_append, climb_length ds hlf d (by omega)]; rfl

/-- **One owner.** -/
theorem climb_fwd {pos r ow lf : Nat} {ds : List Nat} (hds : ∀ d < roundL r, ds.getD d 0 ≤ cap r d) (hlf : lf < 2 ^ roundL r) (eds : Nat → Node) :
    ∀ d < roundL r, ∀ cur, (∀ j < d + 1, eds j = (evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) cur)).2.getD j 0) →
      evalWithAnswerFn h (ftsVerifyClimbM pos r ow ds eds (d + 1) (lf / 2 ^ (roundL r - (d + 1))) (cur.getD (lf / 2 ^ (roundL r - (d + 1))) 0)) =
        ((evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) cur)).1.getD 0 0, (evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) cur)).1.getD 1 0) := by
  intro d
  induction d with
  | zero =>
    intro hd cur he
    have hx := idx_lt hlf hd
    have hs := he 0 (by omega)
    rw [climb_succ h ds cur hx] at hs ⊢
    rw [show roundL r - 1 - 0 = roundL r - (0 + 1) by omega] at hs hx
    set i := lf / 2 ^ (roundL r - (0 + 1)) with hi
    have hs : eds 0 = (chs h pos r ow 0 (ds.getD 0 0) cur (i ^^^ 1)).2 := hs
    rw [ftsVerifyClimbM]
    simp only [evalWithAnswerFn_bind, if_true, evalWithAnswerFn_pure]
    rw [← save_fst h (hds 0 hd), hs, chs, ← save_snd]
    refine (order_fam (fun j => (chs h pos r ow 0 (ds.getD 0 0) cur j).1) i).trans ?_
    have hi2 : i < 2 := by simpa using div_lt hlf hd
    rw [Nat.div_eq_of_lt hi2]
    simp only [ftsClimbM, evalWithAnswerFn_pure, nxt, if_true]; rfl
  | succ d ih =>
    intro hd cur he
    have hx := idx_lt hlf hd
    have hl := climb_length h (pos := pos) (ow := ow) ds hlf (d + 1) (by omega) (nxt h pos r ow (d + 1) (ds.getD (d + 1) 0) cur)
    have hs := he (d + 1) (by omega)
    have ht : ∀ j < d + 1, eds j = (evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) (nxt h pos r ow (d + 1) (ds.getD (d + 1) 0) cur))).2.getD j 0 := fun j hj => by
      rw [he j (by omega), climb_succ h ds cur hx, List.getD_append _ _ _ _ (by rw [hl]; exact hj)]
    rw [climb_succ h ds cur hx] at hs ⊢
    rw [List.getD_append_right _ _ _ _ (by rw [hl]), hl, Nat.sub_self, List.getD_cons_zero] at hs
    have h3 := ih (by omega) _ ht
    rw [show roundL r - 1 - (d + 1) = roundL r - (d + 1 + 1) by omega] at hs hx
    have hdiv : lf / 2 ^ (roundL r - (d + 1)) = lf / 2 ^ (roundL r - (d + 1 + 1)) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, show roundL r - (d + 1 + 1) + 1 = roundL r - (d + 1) by omega]
    rw [hdiv] at h3
    set i := lf / 2 ^ (roundL r - (d + 1 + 1)) with hi
    have hi2 : i / 2 < 2 ^ (d + 1) := by have := div_lt hlf hd; rw [← hi] at this; omega
    rw [ftsVerifyClimbM]
    simp only [evalWithAnswerFn_bind, if_neg (Nat.succ_ne_zero d)]
    rw [← save_fst h (hds (d + 1) hd), hs, chs, ← save_snd]
    have ho := order_fam (fun j => (chs h pos r ow (d + 1) (ds.getD (d + 1) 0) cur j).1) i
    simp only [chs] at ho
    rw [ho]
    have hn : (nxt h pos r ow (d + 1) (ds.getD (d + 1) 0) cur).getD (i / 2) 0 = evalWithAnswerFn h (ftsNodeM pos r ow (d + 1) (i / 2)
        (chs h pos r ow (d + 1) (ds.getD (d + 1) 0) cur (2 * (i / 2))).1 (chs h pos r ow (d + 1) (ds.getD (d + 1) 0) cur (2 * (i / 2) + 1)).1) := by
      unfold nxt; rw [if_neg (Nat.succ_ne_zero d), getD_map_range _ _ hi2]
    rw [hn] at h3
    exact h3

/-! ### Rounds -/

/-- Edges sent before round `n`. -/
def eOff (n : Nat) : Nat := min (ftsEdgeOff n) 46
theorem eOff_eq : ∀ r < 15, ftsEdgeOff r = eOff r := by decide
theorem edgeOff_succ : ∀ r < 15, eOff (r + 1) = eOff r + roundL r := by decide
theorem roundL_pos (r : Nat) : 1 ≤ roundL r := by unfold CodeW.roundL; split_ifs <;> decide
theorem U_pos (p : HTPos) : 0 < p.U := Nat.two_pow_pos _

/-- At each middle-round lane the row lookup agrees with the verifier on the same pair. -/
theorem group_lane {pos r ow x : Nat} (tp : Node × Node) (hr : 2 ≤ r) (hr' : r < 14)
    (ho : ow < 512) (hx : x < 2 ^ roundL r) :
    (evalWithAnswerFn h (ftsGroupM pos r (child r ow x) tp)).getD (smLane ow) 0 =
      evalWithAnswerFn h (ftsVerifyMergeM pos r ow x tp) := by
  have hw : roundL r = 3 := by simp [CodeW.roundL, Nat.not_lt.mpr hr, hr']
  rw [hw] at hx
  have hl : smLane ow < 8 := by unfold smLane; omega
  have hx' : child r ow x % 8 = x := by unfold CodeW.child; rw [hw]; omega
  have ho' : smOwner (child r ow x) (smLane ow) = ow := by
    unfold CodeW.child smOwner smLane
    rw [hw]
    omega
  unfold ftsGroupM ftsVerifyMergeM
  by_cases hm : smMasked r (child r ow x) = true
  · rw [if_pos hm, evalWithAnswerFn_bind, S2795.Scheme.eval_seqM, evalWithAnswerFn_pure,
      getD_map_range _ _ hl]
    have read (f : Nat → BitVec 256) (k : Nat) (lo : 3 ≤ k) (hi : k < 8) :
        ((List.range' 3 5).map f).getD (k - 3) 0 = f k := by
      have hk : k - 3 < 5 := by omega
      simp [List.getD_eq_getElem?_getD, hk, Nat.add_sub_of_le lo]
    simp only [smValue, smExtra, hm, Bool.true_and, decide_eq_true_eq, hx',
      evalWithAnswerFn_hQuery]
    split_ifs with hj
    · have bounds : ∀ i : Fin 8, 3 ≤ smFst i.val ∧ smFst i.val < 8 ∧
          3 ≤ smSnd i.val ∧ smSnd i.val < 8 := by decide
      obtain ⟨a, b, c, d⟩ := bounds ⟨_, hl⟩
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_hQuery]
      rw [read _ _ a b, read _ _ c d]
    · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_hQuery, hm, if_true]
      rw [read _ _ (Nat.le_of_not_lt hj) hl, ho']
  · have he : smExtra r ow x = false := by simp [smExtra, hm]
    rw [if_neg hm, eval_seqM_range, getD_map_range _ _ hl]
    simp only [he, Bool.false_eq_true, if_false, evalWithAnswerFn_bind,
      evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, hm, hx', ho']

/-- Leaves of an owner: node, and the guard value that is sent. -/
def lvs (seed : BitVec 128) (pos r ow : Nat) (tops : List (Node × Node)) (e : Nat) : List (Node × Node) := evalWithAnswerFn h (ftsLeavesM seed pos r ow tops (evalWithAnswerFn h (ftsMergeRowM pos r tops)) e)

theorem leaf_merge (seed : BitVec 128) {pos r ow x : Nat} (tops : List (Node × Node)) (e : Nat) (hr : r < 14)
    (ho : 2 ≤ r → ow < 512) (hx : x < 2 ^ roundL r) :
    (lvs h seed pos r ow tops e).getD x 0 =
      (evalWithAnswerFn h (ftsVerifyMergeM pos r ow x (tops.getD (child r ow x) 0)), 0) := by
  rw [lvs, ftsLeavesM, if_neg hr.ne]
  by_cases h2 : 2 ≤ r
  · have hc : child r ow x < 512 := Nat.mod_lt _ (by decide)
    rw [if_pos h2, evalWithAnswerFn_pure, getD_map_range _ _ hx,
      ftsMergeRowM, if_pos ⟨h2, hr⟩, eval_seqM_range, getD_map_range _ _ hc,
      group_lane h _ h2 hr (ho h2) hx]
  · have hm : smMasked r (child r ow x) = false := by simp [smMasked, h2]
    rw [if_neg h2, eval_seqM_range, getD_map_range _ _ hx]
    simp only [ftsVerifyMergeM, smExtra, hm, Bool.false_and, Bool.false_eq_true, if_false,
      evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]

theorem leaf_guard (seed : BitVec 128) {pos ow x : Nat} (tops : List (Node × Node)) (e : Nat) (hx : x < 4) :
    ((lvs h seed pos 14 ow tops e).getD x 0).1 = evalWithAnswerFn h (ftsChainM pos 14 ow 2 x (cap 14 2 - e) e ((lvs h seed pos 14 ow tops e).getD x 0).2) := by
  rw [lvs, ftsLeavesM, if_pos rfl]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rw [eval_seqM_range, getD_map_range _ _ hx]
  exact save_snd h _ _ _ _ _ _ _

theorem eval_owner (seed : BitVec 128) (pos r : Nat) (tops : List (Node × Node)) (lf : Nat) (ds : List Nat) (ow : Nat) :
    evalWithAnswerFn h (ftsOwnerM seed pos r tops (evalWithAnswerFn h (ftsMergeRowM pos r tops)) lf ds ow) =
      let L := lvs h seed pos r ow tops (ds.getD 2 0)
      let c := evalWithAnswerFn h (ftsClimbM pos r ow lf ds (roundL r) (L.map Prod.fst))
      ((c.1.getD 0 0, c.1.getD 1 0), (L.getD lf 0).2, c.2) := by
  rw [ftsOwnerM]; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]; rfl

/-- The opened owner of round `r`. -/
def own (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) (ow : Nat) : (Node × Node) × Node × List Node :=
  evalWithAnswerFn h (ftsOwnerM seed gd.pos.nat r tops (evalWithAnswerFn h (ftsMergeRowM gd.pos.nat r tops)) (gd.ch.leaf r) (gd.ch.digits r) ow)
def nextTops (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) : List (Node × Node) :=
  (List.range (nOwners gd.pos.U r)).map fun ow => (own h seed gd r tops ow).1

theorem rounds_succ (seed : BitVec 128) (gd : GoodDigest) {r : Nat} (hr : r < 15) (tops : List (Node × Node)) :
    evalWithAnswerFn h (ftsRoundsM seed gd (r + 1) tops) =
      let o := own h seed gd r tops (gd.owner r)
      let R := evalWithAnswerFn h (ftsRoundsM seed gd r (nextTops h seed gd r tops))
      (R.1, if r = 14 then o.2.1 else R.2.1, R.2.2 ++ o.2.2) := by
  have ho : gd.owner r < nOwners gd.pos.U r := S2769.owner_lt_nOwners (U_pos _) gd.ch r hr
  have e : evalWithAnswerFn h (seqM (ftsOwnerM seed gd.pos.nat r tops (evalWithAnswerFn h (ftsMergeRowM gd.pos.nat r tops)) (gd.ch.leaf r) (gd.ch.digits r)) (nOwners gd.pos.U r) 0) =
      (List.range (nOwners gd.pos.U r)).map (own h seed gd r tops) := eval_seqM_range h _ _
  rw [ftsRoundsM]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, e]
  rw [getD_map_range _ _ ho, List.map_map]; rfl

theorem own_length (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) (ow : Nat) : (own h seed gd r tops ow).2.2.length = roundL r := by
  rw [own, eval_owner]; exact climb_length h _ (S2769.leaf_lt gd.ch r) _ le_rfl _
theorem rounds_length (seed : BitVec 128) (gd : GoodDigest) : ∀ n ≤ 15, ∀ tops, (evalWithAnswerFn h (ftsRoundsM seed gd n tops)).2.2.length = eOff n
  | 0, _, _ => rfl
  | r + 1, hr, tops => by
    rw [rounds_succ h seed gd (by omega), edgeOff_succ r (by omega)]
    dsimp only
    rw [List.length_append, rounds_length seed gd r (by omega), own_length]

/-- **The few-time rounds**: guard and edges of the signer lead the verifier to the signer's top pair. -/
theorem rounds_fwd (seed : BitVec 128) (gd : GoodDigest) (sg : ParsedSig) : ∀ n ≤ 15, ∀ tops t, (n < 15 → t = tops.getD (gd.owner n) 0) →
    (n = 15 → sg.guard = (evalWithAnswerFn h (ftsRoundsM seed gd n tops)).2.1) →
    (∀ i < eOff n, sg.chainLike (1 + i) = (evalWithAnswerFn h (ftsRoundsM seed gd n tops)).2.2.getD i 0) →
    evalWithAnswerFn h (ftsVerifyRoundsM gd sg n t) = (evalWithAnswerFn h (ftsRoundsM seed gd n tops)).1.getD (gd.owner 0) 0
  | 0, _, tops, t, ht, _, _ => ht (by decide)
  | r + 1, hr, tops, t, ht, hg, he => by
    have hr' : r < 15 := hr
    have ho : gd.owner r < nOwners gd.pos.U r := S2769.owner_lt_nOwners (U_pos _) gd.ch r hr'
    have hlf := S2769.leaf_lt gd.ch r
    have hL := rounds_length h seed gd r (by omega) (nextTops h seed gd r tops)
    rw [rounds_succ h seed gd hr'] at hg he ⊢
    rw [edgeOff_succ r hr'] at he
    dsimp only at hg he ⊢
    have ih := rounds_fwd seed gd sg r (by omega) (nextTops h seed gd r tops) (own h seed gd r tops (gd.owner r)).1
      (fun _ => by rw [nextTops, getD_map_range _ _ ho]) (fun h0 => by omega)
      (fun i hi => by rw [he i (by omega), List.getD_append _ _ _ _ (by rw [hL]; exact hi)])
    have hed : ∀ d < roundL r, sg.chainLike (1 + ftsEdgeOff r + d) = (own h seed gd r tops (gd.owner r)).2.2.getD d 0 := fun d hd => by
      rw [eOff_eq r hr', Nat.add_assoc, he _ (by omega), List.getD_append_right _ _ _ _ (by rw [hL]; omega), hL, Nat.add_sub_cancel_left]
    rw [← ih, Bind2.rounds_succ, evalWithAnswerFn_bind, evalWithAnswerFn_bind]
    congr 2
    -- the leaf
    have hleaf : evalWithAnswerFn h (Bind2.leafM gd sg r t) =
        ((lvs h seed gd.pos.nat r (gd.owner r) tops ((gd.ch.digits r).getD 2 0)).map Prod.fst).getD (gd.ch.leaf r) 0 := by
      have hm : ((lvs h seed gd.pos.nat r (gd.owner r) tops ((gd.ch.digits r).getD 2 0)).map Prod.fst).getD (gd.ch.leaf r) 0 =
          ((lvs h seed gd.pos.nat r (gd.owner r) tops ((gd.ch.digits r).getD 2 0)).getD (gd.ch.leaf r) 0).1 :=
        List.getD_map (f := Prod.fst) (d := (0 : Node × Node)) ..
      rw [hm, Bind2.leafM]
      split_ifs with h14
      · subst h14
        rw [leaf_guard h seed tops _ hlf, hg rfl, if_pos rfl, own, eval_owner]
      · rw [leaf_merge h seed tops _ (by omega) (by
          intro h2; simpa [CodeW.nOwners, show r ≠ 0 by omega, show r ≠ 1 by omega] using ho) hlf, ht (by omega)]
        have : gd.owner (r + 1) = child r (gd.owner r) (gd.ch.leaf r) := by
          unfold GoodDigest.owner CodeW.Choice.leaf; rw [CodeW.owner, dif_pos hr', dif_pos hr']
        rw [this]
    rw [hleaf]
    obtain ⟨d, hd⟩ : ∃ d, roundL r = d + 1 := ⟨roundL r - 1, by have := roundL_pos r; omega⟩
    have hc := climb_fwd h (pos := gd.pos.nat) (ow := gd.owner r) (ds := gd.ch.digits r) (fun d _ => S2769.digit_le gd.ch hr' d) hlf
      (fun d => sg.chainLike (1 + ftsEdgeOff r + d)) d (by omega) ((lvs h seed gd.pos.nat r (gd.owner r) tops ((gd.ch.digits r).getD 2 0)).map Prod.fst)
      (fun j hj => by rw [hed j (by omega), own, eval_owner, hd])
    rw [← hd, Nat.sub_self, pow_zero, Nat.div_one] at hc
    rw [hc, own, eval_owner]

end ShrincsGolfCandidate.S2769.Corr

end E1SkelCorrFts
