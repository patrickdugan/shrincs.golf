import ComparisonEvalAttempt
import ComparisonFtsBind
import UpperBottom
import UpperRun

/-!
# Top-Down Hypertree Exposure and Deterministic Binding (`ComparisonHtBind.lean`)

Lightweight module (imports only `ComparisonEvalAttempt`, `ComparisonFtsBind`,
`UpperBottom`, `UpperRun`; RSS ~3.2 GiB under `-M3750`).

Proves:
- `htFields_eq`: two `HTFields` with `padOK = true` agreeing on `nonce`, `rem0`,
  top high quotient `s.2.2.1`, all `cut`s, and all active `sibling`s are equal.
- `carry_of_layer3`: layer-3 acceptance fixes `c_carry = (topStrip ((topPath p 3 pair).1.getLastD 0)).2`
  and `s.2.2.1.val = (topStrip ((topPath p 3 pair).1.getLastD 0)).1`.
- HT exposure predicates (`Pub`, `LeafSigned`, `wordAt`, `issuedWord`, `KeyExposedHt`),
  bad-query events (`HtEarlyHit`, `HtCollHit`, `HtCtrCollHit`), and abstract `HtBindProps`.
- `ht_binding`: deterministic top-down (`l = 3 → 2 → 1 → 0`) binding theorem forcing
  exact agreement of `c_carry`, liveness of `p`, `start = ftsRoots c p`, `ctr = ctr0`,
  and `s = packHT p a b o2 (openTopOf c pair3 p z)`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2769 (VT PairGood merkleNodeOf)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000
set_option exponentiation.threshold 2048

attribute [local irreducible] treeShape leafList srchCap encode packFts

/-! ### 1. `Run` bridge between `evalWithAnswerFn h` and `UpperTree` -/

def runOf (h : Hash) : Run ask where
  out := evalWithAnswerFn h
  charge p := (qAsked h p).length
  out_pure _ := evalWithAnswerFn_pure _ _
  out_bind _ _ := evalWithAnswerFn_bind _ _ _
  charge_pure _ := rfl
  charge_bind p f := by rw [qAsked_bind, List.length_append]
  one _ := rfl

abbrev hBlk (h : Hash) : Block → Answer := fun b => h (asQuery b)

theorem tableOf_runOf (h : Hash) : UpperTree.tableOf (runOf h) = hBlk h := by
  funext b; exact eval_ask h b

theorem asQuery_inj {a b : Block} (e : asQuery a = asQuery b) : a = b := by
  unfold asQuery at e; exact eq_of_heq (Sigma.mk.inj e).2

/-! ### 2. `qAsked` membership lemmas for `HT` verification -/

theorem qAsked_htWalk_mem (h : Hash) (p : Pos) (l ci : Nat) (es : List Node) :
    ∀ (n st : Nat) (x : Node) (k : Nat), k < n →
      asQuery (HT.step p l ci (st + k) es (UpperTree.run (hBlk h) p l ci es k st x)) ∈
        qAsked h (HT.walkM ask p l ci es n st x)
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, st, x, 0, _ => by
    rw [HT.walkM, qAsked_bind, qAsked_ask, List.singleton_append]
    change asQuery (HT.step p l ci (st + 0) es x) ∈ _
    rw [Nat.add_zero]
    exact List.mem_cons_self
  | n + 1, st, x, k + 1, hk => by
    rw [HT.walkM, qAsked_bind, qAsked_ask, List.singleton_append]
    refine List.mem_cons_of_mem _ ?_
    rw [eval_ask]
    have hrec := qAsked_htWalk_mem h p l ci es n (st + 1) (reduce chainRadix (hBlk h (HT.step p l ci st es x))) k (Nat.lt_of_succ_lt_succ hk)
    simpa only [UpperTree.run_step, show st + (k + 1) = (st + 1) + k by omega] using hrec

theorem qAsked_endsM_mem (h : Hash) (p : Pos) (s : HTFields) (l : Nat) (es : List Node) :
    ∀ (ds : List Nat) (c j : Nat), j < ds.length →
      ∀ q ∈ qAsked h (HT.walkM ask p l (c + j) es (ds.getD j 0) (w l - 1 - ds.getD j 0) (HT.cut s l (c + j))),
        q ∈ qAsked h (HT.endsM ask p s l es ds c)
  | [], _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | d :: ds, c, 0, _, q, hq => by
    rw [HT.endsM, qAsked_bind]
    exact List.mem_append_left _ (by simpa using hq)
  | d :: ds, c, j + 1, hj, q, hq => by
    rw [HT.endsM, qAsked_bind]
    refine List.mem_append_right _ ?_
    rw [qAsked_bind]
    refine List.mem_append_left _ ?_
    have hrec := qAsked_endsM_mem h p s l es ds (c + 1) j (Nat.lt_of_succ_lt_succ hj) q
    rw [show c + 1 + j = c + (j + 1) by omega] at hrec
    exact hrec (by simpa only [List.getD_cons_succ] using hq)

theorem qAsked_leafM_block (h : Hash) (p : Pos) (s : HTFields) (l : Nat) (xs : List Nat) :
    asQuery (HT.leafBlock p l (UpperTree.late (hBlk h) p l s xs)) ∈
      qAsked h (HT.leafM ask p s l xs) := by
  rw [HT.leafM, qAsked_bind]
  refine List.mem_append_right _ ?_
  rw [qAsked_bind]
  refine List.mem_append_right _ ?_
  rw [qAsked_bind, qAsked_ask]
  have he1 : evalWithAnswerFn h (HT.endsM ask p s l [] (xs.take (L l - 3)) 0) =
      UpperTree.early (hBlk h) p l s xs := by
    have := UpperTree.out_ends (runOf h) p s l [] (xs.take (L l - 3)) 0
    rwa [tableOf_runOf] at this
  have he2 : evalWithAnswerFn h (HT.endsM ask p s l (UpperTree.early (hBlk h) p l s xs) (xs.drop (L l - 3)) (L l - 3)) =
      UpperTree.late (hBlk h) p l s xs := by
    have := UpperTree.out_ends (runOf h) p s l (UpperTree.early (hBlk h) p l s xs) (xs.drop (L l - 3)) (L l - 3)
    rwa [tableOf_runOf] at this
  rw [he1, he2]
  exact List.mem_cons_self

theorem qAsked_leafM_step (h : Hash) (p : Pos) (s : HTFields) (l : Nat) {xs : List Nat}
    (hv : HT.validDigits l xs = true) {i k : Nat} (hi : i < L l) (hk : k < xs.getD i 0) :
    let d := xs.getD i 0
    let j := w l - 1 - d
    let es := UpperTree.sides l (UpperTree.early (hBlk h) p l s xs) i
    asQuery (HT.step p l i (j + k) es (UpperTree.run (hBlk h) p l i es k j (HT.cut s l i))) ∈
      qAsked h (HT.leafM ask p s l xs) := by
  have hlen := (UpperTree.valid_parts hv).1
  have hl3 : 3 ≤ L l := by unfold L; split <;> decide
  rw [HT.leafM, qAsked_bind]
  by_cases hi' : i < L l - 3
  · refine List.mem_append_left _ ?_
    have hget : (xs.take (L l - 3)).getD i 0 = xs.getD i 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi']
    have hlt : i < (xs.take (L l - 3)).length := by rw [List.length_take]; omega
    have hw := qAsked_htWalk_mem h p l i [] (xs.getD i 0) (w l - 1 - xs.getD i 0) (HT.cut s l i) k hk
    have hmem := qAsked_endsM_mem h p s l [] (xs.take (L l - 3)) 0 i hlt _ (by simpa only [Nat.zero_add, hget] using hw)
    simpa only [UpperTree.sides, if_pos hi'] using hmem
  · refine List.mem_append_right _ ?_
    rw [qAsked_bind]
    refine List.mem_append_left _ ?_
    have he1 : evalWithAnswerFn h (HT.endsM ask p s l [] (xs.take (L l - 3)) 0) =
        UpperTree.early (hBlk h) p l s xs := by
      have := UpperTree.out_ends (runOf h) p s l [] (xs.take (L l - 3)) 0
      rwa [tableOf_runOf] at this
    rw [he1]
    set j0 := i - (L l - 3)
    have hj0 : j0 < (xs.drop (L l - 3)).length := by rw [List.length_drop]; omega
    have hadd : L l - 3 + j0 = i := by omega
    have hget : (xs.drop (L l - 3)).getD j0 0 = xs.getD i 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, hadd]
    have hw := qAsked_htWalk_mem h p l i (UpperTree.early (hBlk h) p l s xs)
      (xs.getD i 0) (w l - 1 - xs.getD i 0) (HT.cut s l i) k hk
    have hmem := qAsked_endsM_mem h p s l (UpperTree.early (hBlk h) p l s xs)
      (xs.drop (L l - 3)) (L l - 3) j0 hj0 _ (by simpa only [hadd, hget] using hw)
    simpa only [UpperTree.sides, if_neg hi'] using hmem

theorem qAsked_climb_mem (h : Hash) (p : Pos) (s : HTFields) (l top : Nat) :
    ∀ (n j i : Nat) (x : Node) (b : Block),
      b ∈ (UpperTree.climb (hBlk h) p l s top n j i x).2 →
        asQuery b ∈ qAsked h (HT.climbM ask p s l top n j i x)
  | 0, _, _, _, _, hb => by simp [UpperTree.climb] at hb
  | n + 1, j, i, x, b, hb => by
    simp only [UpperTree.climb, List.mem_cons] at hb
    rw [HT.climbM, qAsked_bind, qAsked_ask]
    rcases hb with rfl | hb
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      rw [eval_ask]
      exact qAsked_climb_mem h p s l top n (j + 1) (i / 2) _ b hb

theorem qAsked_path_parents (h : Hash) (p : Pos) (s : HTFields) (l top : Nat)
    (xs : List Nat) (sib : Node) (b : Block)
    (hb : b ∈ (UpperTree.parents (hBlk h) p l s top xs sib).2) :
    asQuery b ∈ qAsked h (HT.pathM ask p s l top xs sib) := by
  simp only [UpperTree.parents, List.mem_cons] at hb
  rw [HT.pathM, qAsked_bind]
  refine List.mem_append_right _ ?_
  have hl : evalWithAnswerFn h (HT.leafM ask p s l xs) = HT.leafM (M := Id) (hBlk h) p s l xs := by
    have := UpperTree.out_leaf (runOf h) p s l xs
    rwa [tableOf_runOf] at this
  rw [hl, qAsked_bind, qAsked_ask]
  rcases hb with rfl | hb
  · exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ ?_
    rw [eval_ask]
    exact qAsked_climb_mem h p s l top (HT.pathLen p l - 2) 0 (HT.index p l / 2) _ b hb

theorem qAsked_path_leaf (h : Hash) (p : Pos) (s : HTFields) (l top : Nat)
    (xs : List Nat) (sib : Node) (q : Query)
    (hq : q ∈ qAsked h (HT.leafM ask p s l xs)) :
    q ∈ qAsked h (HT.pathM ask p s l top xs sib) := by
  rw [HT.pathM, qAsked_bind]
  exact List.mem_append_left _ hq

theorem qAsked_layer_word (h : Hash) (p : Pos) (s : HTFields) (ctr top l : Nat) (r : Node × Node) :
    asQuery (HT.wordBlock p l ctr r) ∈ qAsked h (HT.layerM ask p s ctr top l r) := by
  rw [HT.layerM, qAsked_bind, qAsked_ask]
  exact List.mem_cons_self

theorem qAsked_layer_path (h : Hash) (p : Pos) (s : HTFields) (ctr top l : Nat) (r : Node × Node)
    {xs : List Nat} {c : Nat} {sib : Node}
    (hw : HT.decodeWord l (hBlk h (HT.wordBlock p l ctr r)) = some (xs, c))
    (hj : HT.joinLeaf s l c = some sib)
    {q : Query} (hq : q ∈ qAsked h (HT.pathM ask p s l top xs sib)) :
    q ∈ qAsked h (HT.layerM ask p s ctr top l r) := by
  rw [HT.layerM, qAsked_bind, qAsked_ask]
  refine List.mem_cons_of_mem _ ?_
  rw [eval_ask]
  change q ∈ qAsked h (match HT.decodeWord l (hBlk h (HT.wordBlock p l ctr r)) with
    | none => pure none
    | some (ds, c) => match HT.joinLeaf s l c with
      | none => pure none
      | some sib => HT.pathM ask p s l top ds sib >>= fun pair => pure (some pair))
  rw [hw]
  dsimp only
  rw [hj]
  dsimp only
  rw [qAsked_bind]
  exact List.mem_append_left _ hq

/-! ### 3. Uniqueness of `HTFields` (`htFields_eq`) and Layer-3 Carry (`carry_of_layer3`) -/

private theorem slot_cover (p : Pos) (k : Nat) (hk : k < (HT.slotBits p).length) :
    ∃ l j, l < 4 ∧ j < HT.slotCount p l ∧ HT.startSlot p l + j = k := by
  rw [slots_len] at hk
  change k < ((0 + HT.slotCount p 0) + HT.slotCount p 1) + HT.slotCount p 2 + HT.slotCount p 3 at hk
  by_cases h0 : k < HT.slotCount p 0
  · exact ⟨0, k, by decide, h0, by simp [HT.startSlot]⟩
  · by_cases h1 : k < HT.slotCount p 0 + HT.slotCount p 1
    · exact ⟨1, k - HT.slotCount p 0, by decide, by omega, by simp [HT.startSlot]; omega⟩
    · by_cases h2 : k < HT.slotCount p 0 + HT.slotCount p 1 + HT.slotCount p 2
      · exact ⟨2, k - (HT.slotCount p 0 + HT.slotCount p 1), by decide, by omega, by simp [HT.startSlot]; omega⟩
      · exact ⟨3, k - (HT.slotCount p 0 + HT.slotCount p 1 + HT.slotCount p 2), by decide, by omega,
          by simp [HT.startSlot]; omega⟩

private theorem sibling_parts (p : Pos) (s t : HTFields) {l j : Nat}
    (hl : l < 4) (hj : j < HT.slotCount p l) (cur : Node)
    (heq : HT.sibling p s l j cur = HT.sibling p t l j cur) :
    let k := HT.startSlot p l + j
    let b := HT.skip p l j
    HT.hi s k = HT.hi t k ∧
    HT.stream s / 2 ^ (HT.streamOff p k) % 2 ^ (120 - b) =
      HT.stream t / 2 ^ (HT.streamOff p k) % 2 ^ (120 - b) := by
  intro k b
  have hk_lt : k < (HT.slotBits p).length := (slot_at p hl hj).1
  have hk_auth : k < authSlots := hk_lt.trans_le (slot_bounds p).1
  have hb_le : b ≤ 120 := skip_le p hl hj
  have hval := congrArg BitVec.toNat heq
  simp only [HT.sibling, BitVec.toNat_ofNat] at hval
  have hhi_lt : ∀ u : HTFields, HT.hi u k < A := fun u => by
    simp only [HT.hi, dif_pos hk_auth]; exact (u.2.2.2.2.1 ⟨k, hk_auth⟩).isLt
  have hbound : ∀ u : HTFields,
      HT.hi u k * 2 ^ 120 +
        HT.stream u / 2 ^ HT.streamOff p k % 2 ^ (120 - b) * 2 ^ b +
        cur.toNat % 2 ^ b < 2 ^ 129 := fun u => by
    have h1 : HT.hi u k < 135 := hhi_lt u
    have h2 : HT.stream u / 2 ^ HT.streamOff p k % 2 ^ (120 - b) < 2 ^ (120 - b) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have h3 : cur.toNat % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h23 : HT.stream u / 2 ^ HT.streamOff p k % 2 ^ (120 - b) * 2 ^ b + cur.toNat % 2 ^ b < 2 ^ 120 := by
      have hm : (HT.stream u / 2 ^ HT.streamOff p k % 2 ^ (120 - b) + 1) * 2 ^ b ≤ 2 ^ (120 - b) * 2 ^ b :=
        Nat.mul_le_mul_right _ h2
      rw [← Nat.pow_add, Nat.sub_add_cancel hb_le, Nat.add_mul, Nat.one_mul] at hm
      omega
    omega
  rw [Nat.mod_eq_of_lt (hbound s), Nat.mod_eq_of_lt (hbound t)] at hval
  have hlow_lt : ∀ u : HTFields,
      HT.stream u / 2 ^ HT.streamOff p k % 2 ^ (120 - b) * 2 ^ b + cur.toNat % 2 ^ b < 2 ^ 120 := fun u => by
    have h2 : HT.stream u / 2 ^ HT.streamOff p k % 2 ^ (120 - b) < 2 ^ (120 - b) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have h3 : cur.toNat % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hm : (HT.stream u / 2 ^ HT.streamOff p k % 2 ^ (120 - b) + 1) * 2 ^ b ≤ 2 ^ (120 - b) * 2 ^ b :=
      Nat.mul_le_mul_right _ h2
    rw [← Nat.pow_add, Nat.sub_add_cancel hb_le, Nat.add_mul, Nat.one_mul] at hm
    omega
  have hhi_eq : HT.hi s k = HT.hi t k := by
    have hd := congrArg (· / 2 ^ 120) hval
    rw [Nat.add_assoc, Nat.add_assoc, Nat.mul_comm (HT.hi s k), Nat.mul_comm (HT.hi t k),
        Nat.mul_add_div (Nat.two_pow_pos 120), Nat.mul_add_div (Nat.two_pow_pos 120),
        Nat.div_eq_of_lt (hlow_lt s), Nat.div_eq_of_lt (hlow_lt t)] at hd
    omega
  have hmid_eq : HT.stream s / 2 ^ HT.streamOff p k % 2 ^ (120 - b) =
      HT.stream t / 2 ^ HT.streamOff p k % 2 ^ (120 - b) := by
    rw [hhi_eq] at hval
    have hmul : HT.stream s / 2 ^ HT.streamOff p k % 2 ^ (120 - b) * 2 ^ b =
        HT.stream t / 2 ^ HT.streamOff p k % 2 ^ (120 - b) * 2 ^ b := by omega
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos b) hmul
  exact ⟨hhi_eq, hmid_eq⟩

private theorem streamOff_succ (p : Pos) {k : Nat} (hk : k < (HT.slotBits p).length) :
    HT.streamOff p (k + 1) = HT.streamOff p k + (120 - (HT.slotBits p).getD k 0) := by
  unfold HT.streamOff
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      List.getD_eq_getElem _ _ hk]

private theorem mod_pow_add_eq {x y a d : Nat}
    (h1 : x % 2 ^ a = y % 2 ^ a) (h2 : x / 2 ^ a % 2 ^ d = y / 2 ^ a % 2 ^ d) :
    x % 2 ^ (a + d) = y % 2 ^ (a + d) := by
  have split : ∀ z, z % 2 ^ (a + d) = z % 2 ^ a + (z / 2 ^ a % 2 ^ d) * 2 ^ a := fun z => by
    rw [Nat.pow_add, ← Nat.div_add_mod (z % (2 ^ a * 2 ^ d)) (2 ^ a),
        Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.mul_comm, Nat.add_comm]
  rw [split x, split y, h1, h2]

/-- Two valid `HTFields` agreeing on all verifier-read components are identical. -/
theorem htFields_eq (p : Pos) (s t : HTFields)
    (hps : HT.padOK p s = true) (hpt : HT.padOK p t = true)
    (hnonce : ∀ l < 4, HT.nonce s l = HT.nonce t l)
    (hrem : ∀ l < 4, HT.rem0 s l = HT.rem0 t l)
    (htop : s.2.2.1 = t.2.2.1)
    (hcut : ∀ l < 4, ∀ c < L l, HT.cut s l c = HT.cut t l c)
    (hsib : ∀ l < 4, ∀ j < HT.slotCount p l, ∃ cur, HT.sibling p s l j cur = HT.sibling p t l j cur) :
    s = t := by
  rcases s with ⟨⟨s10, s11, s12, s13⟩, ⟨s20, s21, s22, s23⟩, s3, s4, s5, s6⟩
  rcases t with ⟨⟨t10, t11, t12, t13⟩, ⟨t20, t21, t22, t23⟩, t3, t4, t5, t6⟩
  have hn0 : s10 = t10 := Fin.ext (hnonce 0 (by decide))
  have hn1 : s11 = t11 := Fin.ext (hnonce 1 (by decide))
  have hn2 : s12 = t12 := Fin.ext (hnonce 2 (by decide))
  have hn3 : s13 = t13 := Fin.ext (hnonce 3 (by decide))
  have hr0 : s20 = t20 := Fin.ext (hrem 0 (by decide))
  have hr1 : s21 = t21 := Fin.ext (hrem 1 (by decide))
  have hr2 : s22 = t22 := Fin.ext (hrem 2 (by decide))
  have hr3 : s23 = t23 := Fin.ext (hrem 3 (by decide))
  have hcuts : s4 = t4 := by
    funext idx
    have hi : idx.val < L 0 + L 1 + L 2 + L 3 := idx.isLt
    have hex : ∃ l c, l < 4 ∧ c < L l ∧ HT.chainOff l + c = idx.val := by
      by_cases h0 : idx.val < L 0
      · exact ⟨0, idx.val, by decide, h0, by simp [HT.chainOff]⟩
      · by_cases h1 : idx.val < L 0 + L 1
        · exact ⟨1, idx.val - L 0, by decide, by omega, by simp [HT.chainOff]; omega⟩
        · by_cases h2 : idx.val < L 0 + L 1 + L 2
          · exact ⟨2, idx.val - (L 0 + L 1), by decide, by omega, by simp [HT.chainOff]; omega⟩
          · exact ⟨3, idx.val - (L 0 + L 1 + L 2), by decide, by omega, by simp [HT.chainOff]; omega⟩
    obtain ⟨l, c, hl, hc, heq⟩ := hex
    have hc_eq := hcut l hl c hc
    have hlt : HT.chainOff l + c < htChains := heq.symm ▸ idx.isLt
    simp only [HT.cut, dif_pos hlt] at hc_eq
    have hv := congrArg BitVec.toNat hc_eq
    simp only [BitVec.toNat_ofNat] at hv
    have hidx : (⟨HT.chainOff l + c, hlt⟩ : Fin htChains) = idx := Fin.ext heq
    rw [hidx] at hv
    have hs_lt : (s4 idx).val < 2 ^ 129 := lt_of_lt_of_le (s4 idx).isLt (by decide)
    have ht_lt : (t4 idx).val < 2 ^ 129 := lt_of_lt_of_le (t4 idx).isLt (by decide)
    rw [Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt ht_lt] at hv
    exact Fin.ext hv
  simp only [HT.padOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, beq_iff_eq] at hps hpt
  have hhi_eq : s5 = t5 := by
    funext k
    by_cases hk : k.val < (HT.slotBits p).length
    · obtain ⟨l, j, hl, hj, hkj⟩ := slot_cover p k.val hk
      obtain ⟨cur, hsc⟩ := hsib l hl j hj
      have hp := (sibling_parts p _ _ hl hj cur hsc).1
      rw [hkj] at hp
      simp only [HT.hi, dif_pos k.isLt] at hp
      exact Fin.ext hp
    · have hs0 : HT.hi _ k.val = 0 := (hps.2 k.val k.isLt).resolve_left hk
      have ht0 : HT.hi _ k.val = 0 := (hpt.2 k.val k.isLt).resolve_left hk
      simp only [HT.hi, dif_pos k.isLt] at hs0 ht0
      exact Fin.ext (hs0.trans ht0.symm)
  have hstr_mod : ∀ m ≤ (HT.slotBits p).length,
      s6.val % 2 ^ HT.streamOff p m = t6.val % 2 ^ HT.streamOff p m := by
    intro m
    induction m with
    | zero => intro _; simp [HT.streamOff, Nat.mod_one]
    | succ m ih =>
      intro hm
      have hmlt : m < (HT.slotBits p).length := by omega
      obtain ⟨l, j, hl, hj, hmj⟩ := slot_cover p m hmlt
      obtain ⟨cur, hsc⟩ := hsib l hl j hj
      have hmid := (sibling_parts p _ _ hl hj cur hsc).2
      have hbit : (HT.slotBits p).getD m 0 = HT.skip p l j := by
        rw [← hmj]; exact (slot_at p hl hj).2
      rw [streamOff_succ p hmlt, hbit]
      rw [hmj] at hmid
      exact mod_pow_add_eq (ih (by omega)) hmid
  have hoff_eq : HT.streamOff p authSlots = HT.streamOff p (HT.slotBits p).length := by
    unfold HT.streamOff
    rw [List.take_of_length_le hps.1.1.1, List.take_length]
  have hstr_eq : s6 = t6 := by
    have hm := hstr_mod (HT.slotBits p).length le_rfl
    have hs_lt : s6.val < 2 ^ HT.streamOff p authSlots := hps.1.2
    have ht_lt : t6.val < 2 ^ HT.streamOff p authSlots := hpt.1.2
    rw [← hoff_eq, Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt ht_lt] at hm
    exact Fin.ext hm
  subst hn0 hn1 hn2 hn3 hr0 hr1 hr2 hr3 htop hcuts hhi_eq hstr_eq
  rfl

/-! ### 4. Layer-3 Carry Recovery (`carry_of_layer3`) -/

private def sideB (b : Bool) (q : Node × Node) : Node := if b then q.2 else q.1

private def finalBitB (p : Pos) (l : Nat) : Bool :=
  (HT.index p l / 2).testBit (HT.pathLen p l - 2)

private theorem top_opposite_b (p : Pos) (pair : VT × VT) :
    (topPath p 3 pair).1.getLastD 0 = sideB (!(finalBitB p 3)) (nodes pair) := by
  simp only [topPath, finalBitB, Nat.sub_sub, show 1 + 1 = 2 from rfl]
  cases (HT.index p 3 / 2).testBit (HT.pathLen p 3 - 2) <;> simp [sideB, nodes]

private theorem climb_top_b (h : Hash) (p : Pos) (s : HTFields) (top k j i : Nat) (cur : Node) :
    let q := evalWithAnswerFn h (HT.climbM ask p s 3 top k j i cur)
    sideB (!(i.testBit k)) q = HT.topSibling top (sideB (i.testBit k) q) := by
  induction k generalizing j i cur with
  | zero =>
    simp only [HT.climbM, evalWithAnswerFn_pure, if_true]
    cases i.testBit 0 <;> rfl
  | succ k ih =>
    simp only [HT.climbM, evalWithAnswerFn_bind, Nat.testBit_succ]
    exact ih _ _ _

private theorem layer_top_b (h : Hash) (p : Pos) (s : HTFields) (ctr top : Nat) (r q : Node × Node)
    (he : evalWithAnswerFn h (HT.layerM ask p s ctr top 3 r) = some q) :
    sideB (!(finalBitB p 3)) q = HT.topSibling top (sideB (finalBitB p 3) q) := by
  rw [HT.layerM, evalWithAnswerFn_bind] at he
  split at he
  · rw [evalWithAnswerFn_pure] at he; cases he
  · split at he
    · rw [evalWithAnswerFn_pure] at he; cases he
    · rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at he
      cases Option.some.inj he
      simp only [HT.pathM, evalWithAnswerFn_bind, finalBitB]
      exact climb_top_b h p s top _ _ _ _

theorem carry_of_layer3 (h : Hash) (p : Pos) (s : HTFields) (ctr top : Nat) (c_carry : Carry)
    (pair : VT × VT) (r : Node × Node)
    (hj : HT.joinTop s c_carry = some top)
    (hl3 : evalWithAnswerFn h (HT.layerM ask p s ctr top 3 r) = some (nodes pair)) :
    c_carry = (topStrip ((topPath p 3 pair).1.getLastD 0)).2 ∧
    s.2.2.1.val = (topStrip ((topPath p 3 pair).1.getLastD 0)).1 := by
  have he := layer_top_b h p s ctr top r (nodes pair) hl3
  simp only [HT.joinTop] at hj
  split at hj
  · rename_i hlt
    rw [← Option.some.inj hj] at he
    have aux : ∀ x y z : Nat, y < 154000 → (x * 154000 + y) * 2 ^ 19 < 135 * 2 ^ 120 →
        let w := ((x * 154000 + y) * 2 ^ 19 + z % 2 ^ 19) % 2 ^ 129
        w / 2 ^ 19 / 154000 = x ∧ w / 2 ^ 19 % 154000 = y := by
      intro x y z hy hlt'
      dsimp only
      have hz : z % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt _ (by decide)
      have hl : (x * 154000 + y) * 2 ^ 19 + z % 2 ^ 19 < 2 ^ 129 :=
        lt_of_lt_of_le (Nat.add_lt_add hlt' hz) (by decide)
      rw [Nat.mod_eq_of_lt hl,
          Nat.add_comm (_ * 2 ^ 19), Nat.add_mul_div_right _ _ (by decide),
          Nat.div_eq_of_lt hz, Nat.zero_add, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hy,
          Nat.add_comm (_ * 154000), Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hy,
          Nat.zero_add]
      exact ⟨rfl, rfl⟩
    obtain ⟨h1, h2⟩ := aux s.2.2.1.val c_carry.val (sideB (finalBitB p 3) (nodes pair)).toNat c_carry.isLt hlt
    rw [top_opposite_b, he]
    simp only [topStrip, HT.topSibling, BitVec.toNat_ofNat]
    exact ⟨Fin.ext h2.symm, h1.symm⟩
  · cases hj

/-! ### 5. HT Exposure Predicates, Targets, and Bad Events -/

def vtDnAt : VT → Nat → Nat → VT
  | v, 0, _ => v
  | .up _ l r, d + 1, i' => vtDnAt (if i' / 2 ^ d % 2 = 1 then r else l) d i'
  | v, _ + 1, _ => v

def parentTarget (pair : VT × VT) (l : Fin 4) (height idx : Nat) : Node :=
  let d := ht l.val - 2 - height
  (vtDnAt (if idx / 2 ^ d % 2 = 1 then pair.2 else pair.1) d idx).val

def Pub (sd : List Digest) (l : Fin 4) (tr : Fin (treeCount l.val)) : Prop :=
  ∃ d ∈ sd, HT.tree d.1 l.val = tr.val

def LeafSigned (sd : List Digest) (lf : LeafIdx) : Prop :=
  ∃ d ∈ sd, HT.tree d.1 lf.1.val = lf.2.1.val ∧ HT.leaf d.1 lf.1.val = lf.2.2.val

def wordAt {c : HTab} (S : HtSpec c) (lf : LeafIdx) : Option (List Nat) :=
  if h0 : lf.1.val = 0 then
    (S.ctrRes (posOf lf.1 lf.2.1 lf.2.2)).map Prod.snd
  else
    let l' : Fin 4 := ⟨lf.1.val - 1, by omega⟩
    let hl' : l'.val < 3 := by dsimp only [l']; have := lf.1.isLt; omega
    (S.signTreeOf (posOf lf.1 lf.2.1 lf.2.2) l' hl' []).map Prod.snd

open Classical in
noncomputable def issuedWord {c : HTab} (S : HtSpec c) (sd : List Digest) (lf : LeafIdx) :
    Option (List Nat) :=
  if LeafSigned sd lf then wordAt S lf else none

noncomputable def KeyExposedHt {c : HTab} (S : HtSpec c) (sd : List Digest) : HKey → Prop
  | .fts k => KeyExposedFts sd k
  | .prf _ => False
  | .chain ⟨lf, ci, st⟩ =>
      LeafSigned sd lf ∧ w lf.1.val - 1 - UpperTree.disclosed (issuedWord S sd lf) ci.val ≤ st.val
  | .leaf lf => LeafSigned sd lf
  | .ctr p _ => ∃ d ∈ sd, d.1 = p
  | .srch ⟨l, tr, _⟩ => Pub sd l tr
  | .root => sd ≠ []

private theorem pos_decomp0 (p : Pos) : p.val = HT.tree p 0 * N 0 + HT.leaf p 0 := by
  unfold HT.tree HT.leaf HT.span
  simp only [Nat.div_one, HT.span, Nat.one_mul]
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem leafSigned_zero_iff (sd : List Digest) (lf : LeafIdx) (h0 : lf.1.val = 0) :
    LeafSigned sd lf ↔ ∃ d ∈ sd, d.1 = posOf lf.1 lf.2.1 lf.2.2 := by
  constructor
  · rintro ⟨d, hd, htr, hlf⟩
    refine ⟨d, hd, Fin.ext ?_⟩
    have htr0 := tree_posOf lf.1 lf.2.1 lf.2.2
    have hlf0 := leaf_posOf lf.1 lf.2.1 lf.2.2
    have htr' : HT.tree d.1 0 = HT.tree (posOf lf.1 lf.2.1 lf.2.2) 0 := by
      rw [← h0]; exact htr.trans htr0.symm
    have hlf' : HT.leaf d.1 0 = HT.leaf (posOf lf.1 lf.2.1 lf.2.2) 0 := by
      rw [← h0]; exact hlf.trans hlf0.symm
    rw [pos_decomp0 d.1, pos_decomp0 (posOf lf.1 lf.2.1 lf.2.2), htr', hlf']
  · rintro ⟨d, hd, hdeq⟩
    exact ⟨d, hd, hdeq ▸ tree_posOf lf.1 lf.2.1 lf.2.2, hdeq ▸ leaf_posOf lf.1 lf.2.1 lf.2.2⟩

theorem leafSigned_succ_iff (sd : List Digest) (l : Fin 4) (hl : l.val < 3) (p : Pos) :
    let l1 : Fin 4 := ⟨l.val + 1, by omega⟩
    let lf : LeafIdx := ⟨l1, ⟨HT.tree p l1.val, tree_lt_treeCount p l1⟩, ⟨HT.leaf p l1.val, leaf_lt_N p l1⟩⟩
    LeafSigned sd lf ↔ Pub sd l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ := by
  intro l1 lf
  constructor
  · rintro ⟨d, hd, htr, hlf⟩
    refine ⟨d, hd, ?_⟩
    change HT.tree d.1 l.val = HT.tree p l.val
    rw [tree_up_eq d.1 l.val hl, tree_up_eq p l.val hl]
    exact congrArg₂ (· * N (l.val + 1) + ·) htr hlf
  · rintro ⟨d, hd, htr⟩
    refine ⟨d, hd, ?_, ?_⟩
    · have hN : 0 < N (l.val + 1) := N_pos l1
      have hd_eq := tree_up_eq d.1 l.val hl
      have hp_eq := tree_up_eq p l.val hl
      have hdl := leaf_lt_N d.1 l1
      have hpl := leaf_lt_N p l1
      have hdiv := congrArg (· / N (l.val + 1)) (hd_eq.symm.trans (htr.trans hp_eq))
      rwa [Nat.mul_comm _ (N _), Nat.mul_add_div hN, Nat.div_eq_of_lt hdl, Nat.add_zero,
           Nat.mul_comm _ (N _), Nat.mul_add_div hN, Nat.div_eq_of_lt hpl, Nat.add_zero] at hdiv
    · have hd_eq := tree_up_eq d.1 l.val hl
      have hp_eq := tree_up_eq p l.val hl
      have hdl := leaf_lt_N d.1 l1
      have hpl := leaf_lt_N p l1
      have hmod := congrArg (· % N (l.val + 1)) (hd_eq.symm.trans (htr.trans hp_eq))
      rwa [Nat.mul_comm _ (N _), Nat.mul_add_mod, Nat.mod_eq_of_lt hdl,
           Nat.mul_comm _ (N _), Nat.mul_add_mod, Nat.mod_eq_of_lt hpl] at hmod

def rootPkVal (c : HTab) : BitVec 128 := (c .root).extractLsb' 0 128

/-- Unexposed planted HT key hit on query `q`. -/
def HtEarlyHit (seed : Seed) (c : HTab) (S : HtSpec c)
    (srchQ : (l : Fin 4) → Fin (treeCount l.val) → List Query)
    (sd : List Digest) (q : Query) : Prop :=
  (∃ pk : PrfKey,
    q = asQuery (HT.block 9 pk.1.1.val pk.1.2.1.val pk.1.2.2.val pk.2.val 0 0 (seed.setWidth 129) 0 0)) ∨
  (∃ (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)),
    ¬ KeyExposedHt S sd (.chain ⟨lf, ci, st⟩) ∧
    q = asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val
      (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds c lf) (chainInput c lf ci st))) ∨
  (∃ lf : LeafIdx,
    ¬ LeafSigned sd lf ∧
    q = asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (absEnds c lf))) ∨
  (∃ (p : Pos) (i : Fin (CR 0)),
    ¬ (∃ d ∈ sd, d.1 = p) ∧
    q = asQuery (HT.wordBlock p 0 i.val (ftsRoots c p))) ∨
  (∃ (l : Fin 4) (tr : Fin (treeCount l.val)),
    ¬ Pub sd l tr ∧ q ∈ srchQ l tr) ∨
  (sd = [] ∧ ∃ pair, S.srchVal l3 tr3 = some pair ∧
    q = asQuery (HT.parent 3 0 0 8 0 (nodes pair)))

/-- Output collision on an unplanted HT query `q` with answer `y`. -/
def HtCollHit (c : HTab) (S : HtSpec c)
    (srchQ : (l : Fin 4) → Fin (treeCount l.val) → List Query)
    (sd : List Digest) (q : Query) (y : Answer) : Prop :=
  (∃ (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)) (es : List Node) (x : Node),
    q = asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val es x) ∧
    q ≠ asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ci.val st.val
      (if ci.val < L lf.1.val - 3 then [] else nonAbsEnds c lf) (chainInput c lf ci st)) ∧
    reduce chainRadix y = chainNode c lf ci (st.val + 1)) ∨
  (∃ (lf : LeafIdx) (ts : List Node),
    q = asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val ts) ∧
    q ≠ asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) lf.1.val (absEnds c lf)) ∧
    reduce merkleRadix y = leafVal c lf) ∨
  (∃ (l : Fin 4) (tr : Fin (treeCount l.val)) (idx height salt : Nat) (ab : Node × Node) (pair : VT × VT),
    idx < 1024 ∧ height < ht l.val - 1 ∧ salt < 128 ∧
    q = asQuery (HT.parent l.val tr.val idx height salt ab) ∧
    q ∉ srchQ l tr ∧
    S.srchVal l tr = some pair ∧
    HT.parentNode y = parentTarget pair l height idx) ∨
  (∃ (ab : Node × Node) (pair : VT × VT),
    q = asQuery (HT.parent 3 0 0 8 0 ab) ∧
    S.srchVal l3 tr3 = some pair ∧
    ab ≠ nodes pair ∧
    y.extractLsb' 0 128 = rootPkVal c) ∨
  (∃ (p : Pos) (ctr : Nat) (roots : Node × Node) (ctr0 : Nat) (ds : List Nat),
    ctr < 2 ^ 24 ∧
    q = asQuery (HT.wordBlock p 0 ctr roots) ∧
    (roots ≠ ftsRoots c p ∨ CR 0 ≤ ctr) ∧
    (∃ d ∈ sd, d.1 = p) ∧
    S.ctrRes p = some (ctr0, ds) ∧
    HT.decodeWord 0 y = some (ds, (sibLeaf0 c p).toNat % CT 0)) ∨
  (∃ (l : Fin 4) (hl : l.val < 3) (tr : Fin (treeCount l.val)) (p : Pos) (ctr : Nat)
      (roots : Node × Node) (ds : List Nat),
    HT.tree p l.val = tr.val ∧
    q = asQuery (HT.wordBlock p (l.val + 1) ctr roots) ∧
    q ∉ srchQ l tr ∧
    Pub sd l tr ∧
    wordAt S ⟨⟨l.val + 1, by omega⟩, ⟨HT.tree p (l.val + 1), tree_lt_treeCount p ⟨l.val + 1, by omega⟩⟩,
      ⟨HT.leaf p (l.val + 1), leaf_lt_N p ⟨l.val + 1, by omega⟩⟩⟩ = some ds ∧
    HT.decodeWord (l.val + 1) y = some (ds, (sibLeafUp c l hl tr).toNat % CT (l.val + 1)))

/-- Post-winning counter collision on exposed planted `.ctr p ctr` (`ctr0 < ctr < CR 0`). -/
def HtCtrCollHit (c : HTab) (S : HtSpec c) (sd : List Digest) (q : Query) (y : Answer) : Prop :=
  ∃ (p : Pos) (ctr ctr0 : Nat) (ds : List Nat),
    ctr < CR 0 ∧ ctr0 < ctr ∧
    q = asQuery (HT.wordBlock p 0 ctr (ftsRoots c p)) ∧
    (∃ d ∈ sd, d.1 = p) ∧
    S.ctrRes p = some (ctr0, ds) ∧
    HT.decodeWord 0 y = some (ds, (sibLeaf0 c p).toNat % CT 0)

/-! ### 6. Abstract `HtBindProps` (discharged once for `plantH` in `ComparisonPlantBridge`) -/

/-- Reference layer data produced by the planted oracle `h` for `(p, l)` when `S.srchVal l tr = some pair`. -/
structure HonLayerRef (c : HTab) (h : Hash) (srchQ : (l : Fin 4) → Fin (treeCount l.val) → List Query)
    (p : Pos) (l : Fin 4) (pair : VT × VT) where
  t : HTFields
  top : Nat
  ds : List Nat
  sib : Node
  sib_eq : sib = leafVal c ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩,
    ⟨HT.leaf p l.val ^^^ 1, xor_one_lt_N l (leaf_lt_N p l)⟩⟩
  nonce_eq : HT.nonce t l.val = (topPath p l.val pair).2
  leaf_eq : HT.leafM (M := Id) (hBlk h) p t l.val ds =
    leafVal c ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩
  path_eq : HT.pathM (M := Id) (hBlk h) p t l.val top ds sib = nodes pair
  parents_spec : ∀ idx height salt ab,
    idx < 1024 → height < ht l.val - 1 → salt < 128 →
    HT.parent l.val (HT.tree p l.val) idx height salt ab ∈
      (UpperTree.parents (hBlk h) p l.val t top ds sib).2 →
    asQuery (HT.parent l.val (HT.tree p l.val) idx height salt ab) ∈
      srchQ l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ ∧
    HT.parentNode (hBlk h (HT.parent l.val (HT.tree p l.val) idx height salt ab)) =
      parentTarget pair l height idx

structure HtBindProps (seed : Seed) (c : HTab) (S : HtSpec c)
    (srchQ : (l : Fin 4) → Fin (treeCount l.val) → List Query) (h : Hash) : Prop where
  agreesHt : AgreesHt seed c S h
  word_valid : ∀ lf ds, wordAt S lf = some ds → HT.validDigits lf.1.val ds = true
  hon_ref : ∀ p (l : Fin 4) pair,
    S.srchVal l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ = some pair →
    Nonempty (HonLayerRef c h srchQ p l pair)
  srch_twin : ∀ (l : Fin 4) (tr : Fin (treeCount l.val)) (pair : VT × VT)
      (idx height salt1 salt2 : Nat) (ab1 ab2 : Node × Node),
    S.srchVal l tr = some pair →
    idx < 1024 → height < ht l.val - 1 → salt1 < 128 → salt2 < 128 →
    asQuery (HT.parent l.val tr.val idx height salt1 ab1) ∈ srchQ l tr →
    asQuery (HT.parent l.val tr.val idx height salt2 ab2) ∈ srchQ l tr →
    HT.parentNode (hBlk h (HT.parent l.val tr.val idx height salt1 ab1)) = parentTarget pair l height idx →
    HT.parentNode (hBlk h (HT.parent l.val tr.val idx height salt2 ab2)) = parentTarget pair l height idx →
    salt1 = salt2 ∧ ab1 = ab2
  srch_rejected : ∀ (l : Fin 4) (hl : l.val < 3) (tr : Fin (treeCount l.val)) (p : Pos)
      (ctr : Nat) (roots : Node × Node) (pair : VT × VT) (xs : List Nat),
    HT.tree p l.val = tr.val →
    S.srchVal l tr = some pair →
    roots ≠ nodes pair →
    asQuery (HT.wordBlock p (l.val + 1) ctr roots) ∈ srchQ l tr →
    HT.decodeWord (l.val + 1) (hBlk h (HT.wordBlock p (l.val + 1) ctr roots)) ≠
      some (xs, (sibLeafUp c l hl tr).toNat % CT (l.val + 1))
  ctr_rejected : ∀ (p : Pos) (ctr ctr0 : Nat) (ds xs : List Nat),
    S.ctrRes p = some (ctr0, ds) →
    ctr < ctr0 →
    HT.decodeWord 0 (hBlk h (HT.wordBlock p 0 ctr (ftsRoots c p))) ≠
      some (xs, (sibLeaf0 c p).toNat % CT 0)
  signTree_word_eq : ∀ p (l : Fin 4) (hl : l.val < 3) ds o ys,
    S.signTreeOf p l hl ds = some (o, ys) →
    wordAt S ⟨⟨l.val + 1, by omega⟩, ⟨HT.tree p (l.val + 1), tree_lt_treeCount p ⟨l.val + 1, by omega⟩⟩,
      ⟨HT.leaf p (l.val + 1), leaf_lt_N p ⟨l.val + 1, by omega⟩⟩⟩ = some ys
  honest_pack_ok : ∀ (p : Pos) (ctr0 : Nat) (ds0 : List Nat) (a b o2 : OpenLayer)
      (u v z : List Nat) (pair3 : VT × VT),
    S.ctrRes p = some (ctr0, ds0) →
    S.signTreeOf p ⟨0, by decide⟩ (by decide) ds0 = some (a, u) →
    S.signTreeOf p ⟨1, by decide⟩ (by decide) u = some (b, v) →
    S.signTreeOf p ⟨2, by decide⟩ (by decide) v = some (o2, z) →
    S.srchVal l3 tr3 = some pair3 →
    let t := packHT p a b o2 (openTopOf c pair3 p z)
    HT.padOK p t = true ∧
    t.2.2.1.val = (topStrip ((topPath p 3 pair3).1.getLastD 0)).1 ∧
    (∀ (l : Fin 4) (pair_l : VT × VT),
      S.srchVal l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ = some pair_l →
      let lf : LeafIdx := ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩
      let sibLf : LeafIdx := ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩,
        ⟨HT.leaf p l.val ^^^ 1, xor_one_lt_N l (leaf_lt_N p l)⟩⟩
      let ds_l := match l.val with | 0 => ds0 | 1 => u | 2 => v | _ => z
      let top_t := ((topPath p 3 pair3).1.getLastD 0).toNat / 2 ^ 19
      HT.nonce t l.val = (topPath p l.val pair_l).2 ∧
      HT.rem0 t l.val = (leafVal c sibLf).toNat / CT l.val ∧
      (∀ ci : Fin (L l.val), HT.cut t l.val ci.val = chainNode c lf ci (w l.val - 1 - ds_l.getD ci.val 0)) ∧
      ∃ ref : HonLayerRef c h srchQ p l pair_l, ref.t = t ∧ ref.top = top_t ∧ ref.ds = ds_l)

/-! ### 7. Helper: `Reference` from `AgreesLeaf`, and `attempt_exact` -/

private theorem htStep_congr_pos (p q : Pos) (l ci st : Nat) (es : List Node) (x : Node)
    (htr : HT.tree p l = HT.tree q l) (hlf : HT.leaf p l = HT.leaf q l) :
    HT.step p l ci st es x = HT.step q l ci st es x := by
  unfold HT.step; rw [htr, hlf]

private theorem htLeafBlock_congr_pos (p q : Pos) (l : Nat) (ts : List Node)
    (htr : HT.tree p l = HT.tree q l) (hlf : HT.leaf p l = HT.leaf q l) :
    HT.leafBlock p l ts = HT.leafBlock q l ts := by
  unfold HT.leafBlock; rw [htr, hlf]

private theorem run_eq_chainNode {seed : Seed} {c : HTab} {h : Hash}
    (hh : AgreesLeaf seed c h) (p : Pos) (l : Fin 4) (ci : Fin (L l.val)) :
    let lf : LeafIdx := ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩
    ∀ k, k ≤ w l.val - 1 →
      UpperTree.run (hBlk h) p l.val ci.val (if ci.val < L l.val - 3 then [] else nonAbsEnds c lf) k 0
        (chainNode c lf ci 0) = chainNode c lf ci k := by
  intro lf k hk
  have htr : HT.tree p l.val = HT.tree (posOf lf.1 lf.2.1 lf.2.2) l.val :=
    (tree_posOf lf.1 lf.2.1 lf.2.2).symm
  have hlf : HT.leaf p l.val = HT.leaf (posOf lf.1 lf.2.1 lf.2.2) l.val :=
    (leaf_posOf lf.1 lf.2.1 lf.2.2).symm
  have hw := eval_htWalkM_of hh lf ci k 0 (by simpa using hk)
  have hcongr : ∀ m st x,
      HT.walkM ask p l.val ci.val (if ci.val < L l.val - 3 then [] else nonAbsEnds c lf) m st x =
      HT.walkM ask (posOf lf.1 lf.2.1 lf.2.2) l.val ci.val
        (if ci.val < L l.val - 3 then [] else nonAbsEnds c lf) m st x := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro st x
      rw [HT.walkM, HT.walkM, htStep_congr_pos p (posOf lf.1 lf.2.1 lf.2.2) l.val ci.val st _ x htr hlf]
      congr 1; funext a; exact ih (st + 1) _
  have hout := UpperTree.out_walk (runOf h) p l.val ci.val
    (if ci.val < L l.val - 3 then [] else nonAbsEnds c lf) k 0 (chainNode c lf ci 0)
  rw [tableOf_runOf] at hout
  rw [← hout]
  change evalWithAnswerFn h (HT.walkM ask p l.val ci.val _ k 0 (chainNode c lf ci 0)) = _
  rw [hcongr k 0 (chainNode c lf ci 0), hw, Nat.zero_add]

private def refOf {seed : Seed} {c : HTab} {h : Hash}
    (hh : AgreesLeaf seed c h) (p : Pos) (l : Fin 4) :
    UpperTree.Reference (hBlk h) p l.val :=
  let lf : LeafIdx := ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩
  { seed := fun i => if hi : i < L l.val then chainNode c lf ⟨i, hi⟩ 0 else 0
    fs := nonAbsEnds c lf
    ts := absEnds c lf
    first := fun i hi => by
      have hiL : i < L l.val := by omega
      have hrun := run_eq_chainNode hh p l ⟨i, hiL⟩ (w l.val - 1) le_rfl
      rw [if_pos hi] at hrun
      unfold nonAbsEnds UpperTree.full
      rw [List.getD_eq_getElem _ _ (by simp [lf, hi]), List.getElem_ofFn]
      dsimp only
      rw [dif_pos hiL, hrun]
      unfold chainNode; rw [dif_neg (Nat.lt_irrefl _)]
    last := fun j hj => by
      have hl3 : 3 ≤ L l.val := L_ge_3 l
      have hiL : L l.val - 3 + j < L l.val := by omega
      have hrun := run_eq_chainNode hh p l ⟨L l.val - 3 + j, hiL⟩ (w l.val - 1) le_rfl
      rw [if_neg (show ¬ (L l.val - 3 + j < L l.val - 3) by omega)] at hrun
      unfold absEnds UpperTree.full
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_ofFn]
      dsimp only
      rw [dif_pos hiL, hrun]
      unfold chainNode; rw [dif_neg (Nat.lt_irrefl _)] }

private theorem refOf_node {seed : Seed} {c : HTab} {h : Hash}
    (hh : AgreesLeaf seed c h) (p : Pos) (l : Fin 4) :
    let lf : LeafIdx := ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩
    UpperTree.Reference.node (hBlk h) p l.val (refOf hh p l) = leafVal c lf := by
  intro lf
  unfold UpperTree.Reference.node refOf
  dsimp only
  have htr : HT.tree p l.val = HT.tree (posOf lf.1 lf.2.1 lf.2.2) l.val := (tree_posOf lf.1 lf.2.1 lf.2.2).symm
  have hlf : HT.leaf p l.val = HT.leaf (posOf lf.1 lf.2.1 lf.2.2) l.val := (leaf_posOf lf.1 lf.2.1 lf.2.2).symm
  rw [htLeafBlock_congr_pos p (posOf lf.1 lf.2.1 lf.2.2) l.val (absEnds c lf) htr hlf]
  change reduce merkleRadix (h (asQuery (HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) l.val (absEnds c lf)))) = _
  rw [hh.leaf lf]
  rfl

private theorem endsM_id_length (h : Block → Answer) (p : Pos) (s : HTFields) (l : Nat)
    (es : List Node) : ∀ (ds : List Nat) (c : Nat), (HT.endsM (M := Id) h p s l es ds c).length = ds.length
  | [], _ => rfl
  | _ :: ds, c => by
    change (HT.endsM (M := Id) h p s l es ds (c + 1)).length + 1 = ds.length + 1
    rw [endsM_id_length h p s l es ds (c + 1)]

private theorem htStep_eq_of_getD (p : Pos) (l ci st : Nat) (es1 es2 : List Node) (x : Node)
    (h1 : es1.length = L l - 3) (h2 : es2.length = L l - 3)
    (h : ∀ m < L l - 3, es1.getD m 0 = es2.getD m 0) :
    HT.step p l ci st es1 x = HT.step p l ci st es2 x := by
  have hall : ∀ m, es1.getD m 0 = es2.getD m 0 := fun m => by
    by_cases hm : m < L l - 3
    · exact h m hm
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  unfold HT.step
  by_cases hc : ci < L l - 3
  · simp only [if_pos hc]
  · simp only [if_neg hc, hall]

/-- Exact WOTS+C leaf binding: under no `HtEarlyHit`/`HtCollHit` on `HT.leafM` queries,
forces `issuedWord S sd lf = some xs` AND every `HT.cut s l ci` equals `chainNode c lf ci (w l - 1 - xs.getD ci 0)`. -/
private theorem leaf_bind_exact {seed : Seed} {c : HTab} {S : HtSpec c}
    {srchQ : (l : Fin 4) → Fin (treeCount l.val) → List Query} {h : Hash}
    (hP : HtBindProps seed c S srchQ h) (sd : List Digest)
    (p : Pos) (l : Fin 4) (s : HTFields) {xs : List Nat} {c_w : Nat} {a_w : Answer}
    (hw : HT.decodeWord l.val a_w = some (xs, c_w))
    (hleaf : HT.leafM (M := Id) (hBlk h) p s l.val xs =
      leafVal c ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩)
    (hNoBad : ∀ q ∈ qAsked h (HT.leafM ask p s l.val xs),
      ¬ HtEarlyHit seed c S srchQ sd q ∧ ¬ HtCollHit c S srchQ sd q (h q)) :
    let lf : LeafIdx := ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩
    issuedWord S sd lf = some xs ∧
    ∀ ci : Fin (L l.val), HT.cut s l.val ci.val = chainNode c lf ci (w l.val - 1 - xs.getD ci.val 0) := by
  intro lf
  have hh := hP.agreesHt.agreesLeaf
  have htr : HT.tree p l.val = HT.tree (posOf lf.1 lf.2.1 lf.2.2) l.val := (tree_posOf lf.1 lf.2.1 lf.2.2).symm
  have hlf : HT.leaf p l.val = HT.leaf (posOf lf.1 lf.2.1 lf.2.2) l.val := (leaf_posOf lf.1 lf.2.1 lf.2.2).symm
  have hv := (UpperTree.decoded hw).1
  obtain ⟨hlen, _, hbd⟩ := UpperTree.valid_parts hv
  have hl3 : 3 ≤ L l.val := L_ge_3 l
  let u := refOf hh p l
  have hu_node : UpperTree.Reference.node (hBlk h) p l.val u = leafVal c lf := refOf_node hh p l
  have hno_merge : ∀ (ci : Fin (L l.val)),
      ¬ UpperTree.mergeAt (hBlk h) p l.val s
        (UpperTree.sides l.val (UpperTree.early (hBlk h) p l.val s xs) ci.val)
        (UpperTree.sides l.val (nonAbsEnds c lf) ci.val) u.seed xs ci.val := by
    intro ci hm
    obtain ⟨k, hk, hne, hred⟩ := hm
    set d := xs.getD ci.val 0
    set j := w l.val - 1 - d
    set es := UpperTree.sides l.val (UpperTree.early (hBlk h) p l.val s xs) ci.val
    set es_h := UpperTree.sides l.val (nonAbsEnds c lf) ci.val
    have hd_lt : d < w l.val := hbd ci.val (by omega)
    have hjk_lt : j + k < w l.val - 1 := by omega
    have hq_mem : asQuery (HT.step p l.val ci.val (j + k) es
        (UpperTree.run (hBlk h) p l.val ci.val es k j (HT.cut s l.val ci.val))) ∈
        qAsked h (HT.leafM ask p s l.val xs) :=
      qAsked_leafM_step h p s l.val hv ci.isLt hk
    have hrun_hon : UpperTree.run (hBlk h) p l.val ci.val es_h k j
        (UpperTree.run (hBlk h) p l.val ci.val es_h j 0 (u.seed ci.val)) =
        chainInput c lf ci ⟨j + k, hjk_lt⟩ := by
      have hra := UpperTree.run_append (hBlk h) p l.val ci.val es_h j k 0 (u.seed ci.val)
      rw [Nat.zero_add] at hra
      rw [← hra]
      have hseed : u.seed ci.val = chainNode c lf ci 0 := by dsimp only [u, refOf]; rw [dif_pos ci.isLt]
      rw [hseed]
      have hes_eq : es_h = (if ci.val < L l.val - 3 then [] else nonAbsEnds c lf) := rfl
      rw [hes_eq, run_eq_chainNode hh p l ci (j + k) (Nat.le_of_lt hjk_lt)]
      unfold chainNode; rw [dif_pos hjk_lt]
    have hhon_red : reduce chainRadix
        (hBlk h (HT.step p l.val ci.val (j + k) es_h
          (UpperTree.run (hBlk h) p l.val ci.val es_h k j
            (UpperTree.run (hBlk h) p l.val ci.val es_h j 0 (u.seed ci.val))))) =
        chainNode c lf ci (j + k + 1) := by
      rw [hrun_hon, htStep_congr_pos p (posOf lf.1 lf.2.1 lf.2.2) l.val ci.val (j + k) _ _ htr hlf]
      change reduce chainRadix (h (asQuery (HT.step (posOf lf.1 lf.2.1 lf.2.2) l.val ci.val (j + k)
        (if ci.val < L l.val - 3 then [] else nonAbsEnds c lf) (chainInput c lf ci ⟨j + k, hjk_lt⟩)))) = _
      rw [hh.chain lf ci ⟨j + k, hjk_lt⟩]
      unfold chainNode
      by_cases h1 : j + k + 1 < w l.val - 1
      · rw [dif_pos h1]; rfl
      · rw [dif_neg h1]
        have hlast : j + k = w l.val - 2 := by have := w_ge_2 l; omega
        unfold chainEnd
        exact congrArg (fun z => reduce chainRadix (c (.chain ⟨lf, ci, z⟩))) (Fin.ext hlast)
    refine (hNoBad _ hq_mem).2 (.inl ⟨lf, ci, ⟨j + k, hjk_lt⟩, es,
        UpperTree.run (hBlk h) p l.val ci.val es k j (HT.cut s l.val ci.val), ?_, ?_, ?_⟩)
    · exact congrArg asQuery (htStep_congr_pos p (posOf lf.1 lf.2.1 lf.2.2) l.val ci.val (j + k) _ _ htr hlf)
    · intro heq
      have hbe : HT.step p l.val ci.val (j + k) es (UpperTree.run (hBlk h) p l.val ci.val es k j (HT.cut s l.val ci.val)) =
          HT.step (posOf lf.1 lf.2.1 lf.2.2) l.val ci.val (j + k)
            (if ci.val < L l.val - 3 then [] else nonAbsEnds c lf) (chainInput c lf ci ⟨j + k, hjk_lt⟩) :=
        asQuery_inj heq
      rw [← htStep_congr_pos p (posOf lf.1 lf.2.1 lf.2.2) l.val ci.val (j + k) _ _ htr hlf] at hbe
      exact hne (by rwa [hrun_hon])
    · exact hred.trans hhon_red
  have hlm := UpperTree.leaf_match (hBlk h) p l.val s hv u.fs u.ts u.seed u.last (hleaf.trans hu_node.symm)
  rcases hlm with ⟨hf, ht_eq⟩ | ⟨hb_ne, hb_red⟩ | ⟨j, hj, hmg⟩
  · have hcut_all : ∀ ci : Fin (L l.val),
        HT.cut s l.val ci.val = chainNode c lf ci (w l.val - 1 - xs.getD ci.val 0) := by
      intro ci
      have hd_lt : xs.getD ci.val 0 < w l.val := hbd ci.val (by omega)
      have hrun : UpperTree.suffix (hBlk h) p l.val s
            (UpperTree.sides l.val (UpperTree.early (hBlk h) p l.val s xs) ci.val) ci.val (xs.getD ci.val 0) =
          UpperTree.full (hBlk h) p l.val (UpperTree.sides l.val u.fs ci.val) u.seed ci.val := by
        by_cases hi' : ci.val < L l.val - 3
        · simp only [UpperTree.sides, if_pos hi']
          exact (UpperTree.early_get (hBlk h) p l.val s hv ci.val hi').symm.trans ((hf ci.val hi').trans (u.first ci.val hi'))
        · simp only [UpperTree.sides, if_neg hi']
          set j0 := ci.val - (L l.val - 3)
          have hj0 : j0 < 3 := by omega
          have e := (UpperTree.late_get (hBlk h) p l.val s hv j0 hj0).symm.trans ((ht_eq j0 hj0).trans (u.last j0 hj0))
          rw [show L l.val - 3 + j0 = ci.val by omega] at e
          exact e
      rcases UpperTree.opening_or_meet (hBlk h) p l.val ci.val _ _ _ _ _ hd_lt hrun with hcut | hmeet
      · have hseed : u.seed ci.val = chainNode c lf ci 0 := by dsimp only [u, refOf]; rw [dif_pos ci.isLt]
        rw [hseed] at hcut
        have hcn := run_eq_chainNode hh p l ci (w l.val - 1 - xs.getD ci.val 0) (by omega)
        exact hcut.trans hcn
      · exact False.elim (hno_merge ci hmeet)
    refine ⟨?_, hcut_all⟩
    by_contra hne
    have hval_iss : ∀ ys, issuedWord S sd lf = some ys → HT.validDigits l.val ys = true := by
      intro ys hys
      unfold issuedWord at hys
      split_ifs at hys with hls
      exact hP.word_valid lf ys hys
    obtain ⟨i, hi, hlt_st⟩ := UpperTree.prior hw hval_iss hne
    let ci : Fin (L l.val) := ⟨i, hi⟩
    have hd_lt : xs.getD i 0 < w l.val := hbd i (by omega)
    have hst_lt : w l.val - 1 - xs.getD i 0 < w l.val - 1 :=
      lt_of_lt_of_le hlt_st (Nat.sub_le _ _)
    have hd_pos : 0 < xs.getD i 0 := by omega
    have hq_mem := qAsked_leafM_step h p s l.val hv hi hd_pos
    have hcut_eq : HT.cut s l.val i = chainInput c lf ci ⟨w l.val - 1 - xs.getD i 0, hst_lt⟩ := by
      have hc := hcut_all ci
      unfold chainNode at hc; rwa [dif_pos hst_lt] at hc
    have hstep_eq : HT.step p l.val i (w l.val - 1 - xs.getD i 0 + 0)
        (UpperTree.sides l.val (UpperTree.early (hBlk h) p l.val s xs) i)
        (UpperTree.run (hBlk h) p l.val i
          (UpperTree.sides l.val (UpperTree.early (hBlk h) p l.val s xs) i)
          0 (w l.val - 1 - xs.getD i 0) (HT.cut s l.val i)) =
        HT.step (posOf lf.1 lf.2.1 lf.2.2) l.val i (w l.val - 1 - xs.getD i 0)
          (if i < L l.val - 3 then [] else nonAbsEnds c lf)
          (chainInput c lf ci ⟨w l.val - 1 - xs.getD i 0, hst_lt⟩) := by
      simp only [Nat.add_zero, UpperTree.run, HT.walkM, hcut_eq]
      rw [htStep_congr_pos p (posOf lf.1 lf.2.1 lf.2.2) l.val i _ _ _ htr hlf]
      by_cases hi' : i < L l.val - 3
      · simp only [UpperTree.sides, if_pos hi']; rfl
      · simp only [UpperTree.sides, if_neg hi']
        have hlen1 : (UpperTree.early (hBlk h) p l.val s xs).length = L l.val - 3 := by
          unfold UpperTree.early
          rw [endsM_id_length, List.length_take]; omega
        have hlen2 : (nonAbsEnds c lf).length = L l.val - 3 := by
          unfold nonAbsEnds; simp [lf]
        exact htStep_eq_of_getD _ _ _ _ _ _ _ hlen1 hlen2 hf
    refine (hNoBad _ hq_mem).1 (.inr (.inl ⟨lf, ci, ⟨w l.val - 1 - xs.getD i 0, hst_lt⟩, ?_, ?_⟩))
    · intro hexp
      exact Nat.not_le_of_gt hlt_st hexp.2
    · exact congrArg asQuery hstep_eq
  · exfalso
    have hq_mem := qAsked_leafM_block h p s l.val xs
    refine (hNoBad _ hq_mem).2 (.inr (.inl ⟨lf, UpperTree.late (hBlk h) p l.val s xs, ?_, ?_, ?_⟩))
    · exact congrArg asQuery (htLeafBlock_congr_pos p (posOf lf.1 lf.2.1 lf.2.2) l.val _ htr hlf)
    · intro heq
      have hbe : HT.leafBlock p l.val (UpperTree.late (hBlk h) p l.val s xs) =
          HT.leafBlock (posOf lf.1 lf.2.1 lf.2.2) l.val (absEnds c lf) :=
        asQuery_inj heq
      rw [← htLeafBlock_congr_pos p (posOf lf.1 lf.2.1 lf.2.2) l.val _ htr hlf] at hbe
      exact hb_ne hbe
    · exact hb_red.trans hu_node
  · exfalso
    have hci : L l.val - 3 + j < L l.val := by omega
    have hns : ¬ (L l.val - 3 + j < L l.val - 3) := by omega
    refine hno_merge ⟨L l.val - 3 + j, hci⟩ ?_
    change UpperTree.mergeAt (hBlk h) p l.val s
      (UpperTree.sides l.val (UpperTree.early (hBlk h) p l.val s xs) (L l.val - 3 + j))
      (UpperTree.sides l.val (nonAbsEnds c lf) (L l.val - 3 + j)) u.seed xs (L l.val - 3 + j)
    simp only [UpperTree.sides, if_neg hns]
    exact hmg

/-! ### 8. Single-Layer Descent Lemma (`layer_bind`) -/

private theorem climb_match_step (h : Block → Answer) (p : Pos) (l : Nat) (s t : HTFields) (a b : Nat) :
    ∀ (n j i : Nat) (x y : Node),
      HT.climbM (M := Id) h p s l a n j i x = HT.climbM (M := Id) h p t l b n j i y →
      (x = y ∧ UpperTree.climb h p l s a n j i x = UpperTree.climb h p l t b n j i y) ∨
      ∃ k < n, ∃ x' y',
        let q := HT.parent l (HT.tree p l) (i / 2 ^ (k + 1)) (HT.shallow p l + 1 + (j + k)) 0
          (orient ((i / 2 ^ k).testBit 0) x' (HT.sibling p s l (j + k) x'))
        let r := HT.parent l (HT.tree p l) (i / 2 ^ (k + 1)) (HT.shallow p l + 1 + (j + k)) 0
          (orient ((i / 2 ^ k).testBit 0) y' (HT.sibling p t l (j + k) y'))
        q ∈ (UpperTree.climb h p l s a n j i x).2 ∧
        r ∈ (UpperTree.climb h p l t b n j i y).2 ∧
        q ≠ r ∧ HT.parentNode (h q) = HT.parentNode (h r)
  | 0, j, i, x, y, he => by
    rw [HT.climbM, HT.climbM] at he
    obtain ⟨rfl, hs⟩ := UpperTree.orient_eq (b := i.testBit 0) he
    exact .inl ⟨rfl, by simp [UpperTree.climb, hs]⟩
  | n + 1, j, i, x, y, he => by
    let u := HT.sibling p s l j x
    let v := HT.sibling p t l j y
    let q0 := HT.parent l (HT.tree p l) (i / 2) (HT.shallow p l + 1 + j) 0 (orient (i.testBit 0) x u)
    let r0 := HT.parent l (HT.tree p l) (i / 2) (HT.shallow p l + 1 + j) 0 (orient (i.testBit 0) y v)
    rw [HT.climbM, HT.climbM] at he
    rcases climb_match_step h p l s t a b n (j + 1) (i / 2) (HT.parentNode (h q0)) (HT.parentNode (h r0)) he with
      ⟨ho, hcl⟩ | ⟨k, hk, x', y', hqm, hrm, hne, hpeq⟩
    · by_cases hq : q0 = r0
      · obtain ⟨hx, hy⟩ := UpperTree.orient_eq (UpperTree.parent_fields (by decide : 0 < 128) (by decide) hq).2
        exact .inl ⟨hx, by simp only [UpperTree.climb]; exact UpperTree.extend hy hq hcl⟩
      · refine .inr ⟨0, Nat.zero_lt_succ n, x, y, ?_, ?_, ?_, ?_⟩
        · simp only [UpperTree.climb, Nat.add_zero, pow_zero, Nat.div_one]
          exact List.mem_cons_self
        · simp only [UpperTree.climb, Nat.add_zero, pow_zero, Nat.div_one]
          exact List.mem_cons_self
        · simpa only [Nat.add_zero, Nat.zero_add, pow_one, pow_zero, Nat.div_one] using hq
        · simpa only [Nat.add_zero, Nat.zero_add, pow_one, pow_zero, Nat.div_one] using ho
    · refine .inr ⟨k + 1, Nat.succ_lt_succ hk, x', y', ?_, ?_, ?_, ?_⟩
      · simp only [UpperTree.climb]
        refine List.mem_cons_of_mem _ ?_
        simpa only [Nat.div_div_eq_div_mul, ← pow_succ', show j + 1 + k = j + (k + 1) by omega] using hqm
      · simp only [UpperTree.climb]
        refine List.mem_cons_of_mem _ ?_
        simpa only [Nat.div_div_eq_div_mul, ← pow_succ', show j + 1 + k = j + (k + 1) by omega] using hrm
      · simpa only [Nat.div_div_eq_div_mul, ← pow_succ', show j + 1 + k = j + (k + 1) by omega] using hne
      · simpa only [Nat.div_div_eq_div_mul, ← pow_succ', show j + 1 + k = j + (k + 1) by omega] using hpeq

private theorem path_match_aligned (h : Block → Answer) (p : Pos) (l : Nat) (hl : l < 4)
    (s t : HTFields) (a b : Nat) (ds es : List Nat) (x y : Node)
    (he : HT.pathM (M := Id) h p s l a ds x = HT.pathM (M := Id) h p t l b es y) :
    (HT.nonce s l = HT.nonce t l ∧ x = y ∧
      HT.leafM (M := Id) h p s l ds = HT.leafM (M := Id) h p t l es ∧
      UpperTree.parents h p l s a ds x = UpperTree.parents h p l t b es y) ∨
    ∃ idx height salt1 salt2 ab1 ab2,
      idx < 1024 ∧ height < ht l - 1 ∧ salt1 < 128 ∧ salt2 < 128 ∧
      HT.parent l (HT.tree p l) idx height salt1 ab1 ∈ (UpperTree.parents h p l s a ds x).2 ∧
      HT.parent l (HT.tree p l) idx height salt2 ab2 ∈ (UpperTree.parents h p l t b es y).2 ∧
      (salt1 ≠ salt2 ∨ ab1 ≠ ab2) ∧
      HT.parentNode (h (HT.parent l (HT.tree p l) idx height salt1 ab1)) =
        HT.parentNode (h (HT.parent l (HT.tree p l) idx height salt2 ab2)) := by
  obtain ⟨_, hp2, hht_eq, hidx_lt, _⟩ := UpperTree.index_bounds p l hl
  have h512 : HT.index p l / 2 < 1024 := by
    have hpow : 2 ^ (HT.pathLen p l - 1) ≤ 1024 := by
      have : HT.pathLen p l - 1 ≤ 10 := by
        have : ht l ≤ 10 := by rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl|rfl|rfl|rfl <;> decide
        omega
      exact Nat.pow_le_pow_right (by decide) this
    exact lt_of_lt_of_le hidx_lt hpow
  let q := UpperTree.firstParent h p l s ds x
  let r := UpperTree.firstParent h p l t es y
  rcases climb_match_step h p l s t a b (HT.pathLen p l - 2) 0 (HT.index p l / 2)
      (HT.parentNode (h q)) (HT.parentNode (h r)) he with
    ⟨ho, hcl⟩ | ⟨k, hk, x', y', hqm, hrm, hne, hpeq⟩
  · by_cases hq : q = r
    · obtain ⟨ha, hpair⟩ := UpperTree.parent_fields (UpperTree.nonce_lt s l) (UpperTree.nonce_lt t l) hq
      obtain ⟨hx, hy⟩ := UpperTree.orient_eq hpair
      exact .inl ⟨ha, hy, hx, UpperTree.extend hy hq hcl⟩
    · refine .inr ⟨HT.index p l / 2, HT.shallow p l, HT.nonce s l, HT.nonce t l, _, _,
        h512, by omega, UpperTree.nonce_lt s l, UpperTree.nonce_lt t l,
        List.mem_cons_self, List.mem_cons_self, ?_, ho⟩
      by_contra hnot
      push Not at hnot
      exact hq (by unfold q r UpperTree.firstParent; dsimp only; rw [hnot.1, hnot.2])
  · refine .inr ⟨HT.index p l / 2 / 2 ^ (k + 1), HT.shallow p l + 1 + (0 + k), 0, 0, _, _,
      lt_of_le_of_lt (Nat.div_le_self _ _) h512, by omega, by decide, by decide,
      List.mem_cons_of_mem _ hqm, List.mem_cons_of_mem _ hrm, ?_, hpeq⟩
    by_contra hnot
    push Not at hnot
    exact hne (by rw [hnot.2])

private theorem climb_siblings_agree (h : Block → Answer) (p : Pos) (l : Nat) (s t : HTFields) (a b : Nat) :
    ∀ (n j i : Nat) (x y : Node),
      x = y →
      UpperTree.climb h p l s a n j i x = UpperTree.climb h p l t b n j i y →
      ∀ m < n, ∃ cur, HT.sibling p s l (j + m) cur = HT.sibling p t l (j + m) cur ∧
        (l ≠ 3 → HT.sibling p s l (j + n) (HT.parentNode (h (HT.parent l (HT.tree p l) 0 0 0 (0, 0)))) =
          HT.sibling p s l (j + n) (HT.parentNode (h (HT.parent l (HT.tree p l) 0 0 0 (0, 0)))))
  | 0, _, _, _, _, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, j, i, x, y, hxy, heq, 0, _ => by
    subst hxy
    simp only [UpperTree.climb, Prod.mk.injEq, List.cons.injEq] at heq
    exact ⟨x, by simpa using heq.1.1, fun _ => rfl⟩
  | n + 1, j, i, x, y, hxy, heq, m + 1, hm => by
    subst hxy
    simp only [UpperTree.climb, Prod.mk.injEq, List.cons.injEq] at heq
    have hsub : UpperTree.climb h p l s a n (j + 1) (i / 2)
        (HT.parentNode (h (HT.parent l (HT.tree p l) (i / 2) (HT.shallow p l + 1 + j) 0
          (orient (i.testBit 0) x (HT.sibling p s l j x))))) =
        UpperTree.climb h p l t b n (j + 1) (i / 2)
        (HT.parentNode (h (HT.parent l (HT.tree p l) (i / 2) (HT.shallow p l + 1 + j) 0
          (orient (i.testBit 0) x (HT.sibling p t l j x))))) := by
      exact Prod.ext heq.1.2 heq.2.2
    rw [heq.1.1] at hsub
    obtain ⟨cur, hs, _⟩ := climb_siblings_agree h p l s t a b n (j + 1) (i / 2) _ _ rfl hsub m (Nat.lt_of_succ_lt_succ hm)
    exact ⟨cur, by simpa only [show j + 1 + m = j + (m + 1) by omega] using hs, fun _ => rfl⟩

private theorem climb_last_sibling_agree (h : Block → Answer) (p : Pos) (l : Nat) (hl3 : l ≠ 3)
    (s t : HTFields) (a b : Nat) :
    ∀ (n j i : Nat) (x y : Node),
      x = y →
      UpperTree.climb h p l s a n j i x = UpperTree.climb h p l t b n j i y →
      ∃ cur, HT.sibling p s l (j + n) cur = HT.sibling p t l (j + n) cur
  | 0, j, _, x, y, hxy, heq => by
    subst hxy
    simp only [UpperTree.climb, if_neg hl3, Prod.mk.injEq, List.cons.injEq] at heq
    exact ⟨x, by simpa using heq.1.1⟩
  | n + 1, j, i, x, y, hxy, heq => by
    subst hxy
    simp only [UpperTree.climb, Prod.mk.injEq, List.cons.injEq] at heq
    have hsub : UpperTree.climb h p l s a n (j + 1) (i / 2) _ =
        UpperTree.climb h p l t b n (j + 1) (i / 2) _ := Prod.ext heq.1.2 heq.2.2
    rw [heq.1.1] at hsub
    obtain ⟨cur, hs⟩ := climb_last_sibling_agree h p l hl3 s t a b n (j + 1) (i / 2) _ _ rfl hsub
    exact ⟨cur, by simpa only [show j + 1 + n = j + (n + 1) by omega] using hs⟩

private theorem climb_slot_cur_agree (h : Block → Answer) (p : Pos) (l : Nat) (hl : l < 4)
    (s t : HTFields) (a b : Nat) (x : Node)
    (heq : UpperTree.climb h p l s a (HT.pathLen p l - 2) 0 (HT.index p l / 2) x =
      UpperTree.climb h p l t b (HT.pathLen p l - 2) 0 (HT.index p l / 2) x) :
    ∀ j < HT.slotCount p l, ∃ cur, HT.sibling p s l j cur = HT.sibling p t l j cur := by
  intro j hj
  have hp2 : 2 ≤ HT.pathLen p l := (UpperTree.index_bounds p l hl).2.1
  unfold HT.slotCount at hj
  by_cases h3 : l = 3
  · rw [if_pos h3] at hj
    obtain ⟨cur, hs, _⟩ := climb_siblings_agree h p l s t a b (HT.pathLen p l - 2) 0 (HT.index p l / 2) x x rfl heq j (by omega)
    exact ⟨cur, by simpa using hs⟩
  · rw [if_neg h3] at hj
    by_cases hlt : j < HT.pathLen p l - 2
    · obtain ⟨cur, hs, _⟩ := climb_siblings_agree h p l s t a b (HT.pathLen p l - 2) 0 (HT.index p l / 2) x x rfl heq j hlt
      exact ⟨cur, by simpa using hs⟩
    · have hj_eq : j = 0 + (HT.pathLen p l - 2) := by omega
      rw [hj_eq]
      exact climb_last_sibling_agree h p l h3 s t a b (HT.pathLen p l - 2) 0 (HT.index p l / 2) x x rfl heq

/-- Single-layer binding: if `HT.layerM` at layer `l` reaches `nodes pair_l` without bad queries,
then `LeafSigned sd lf`, `wordAt S lf = some xs`, `nonce`, `rem0`, all `cut`s, and all path `sibling`s
match the honest opening, AND the wordBlock query decodes to `(xs, sib % CT l)`. -/
theorem layer_bind {seed : Seed} {c : HTab} {S : HtSpec c}
    {srchQ : (l : Fin 4) → Fin (treeCount l.val) → List Query} {h : Hash}
    (hP : HtBindProps seed c S srchQ h) (sd : List Digest)
    (p : Pos) (l : Fin 4) (s : HTFields) (ctr top : Nat) (r_l : Node × Node) (pair_l : VT × VT)
    (hsrch : S.srchVal l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ = some pair_l)
    (hlay : evalWithAnswerFn h (HT.layerM ask p s ctr top l.val r_l) = some (nodes pair_l))
    (hNoBad : ∀ q ∈ qAsked h (HT.layerM ask p s ctr top l.val r_l),
      ¬ HtEarlyHit seed c S srchQ sd q ∧ ¬ HtCollHit c S srchQ sd q (h q)) :
    let tr : Fin (treeCount l.val) := ⟨HT.tree p l.val, tree_lt_treeCount p l⟩
    let lf : LeafIdx := ⟨l, tr, ⟨HT.leaf p l.val, leaf_lt_N p l⟩⟩
    let sibLf : LeafIdx := ⟨l, tr, ⟨HT.leaf p l.val ^^^ 1, xor_one_lt_N l (leaf_lt_N p l)⟩⟩
    ∃ xs,
      LeafSigned sd lf ∧
      wordAt S lf = some xs ∧
      HT.decodeWord l.val (hBlk h (HT.wordBlock p l.val ctr r_l)) = some (xs, (leafVal c sibLf).toNat % CT l.val) ∧
      HT.nonce s l.val = (topPath p l.val pair_l).2 ∧
      HT.rem0 s l.val = (leafVal c sibLf).toNat / CT l.val ∧
      (∀ ci : Fin (L l.val), HT.cut s l.val ci.val = chainNode c lf ci (w l.val - 1 - xs.getD ci.val 0)) ∧
      (∀ (ref : HonLayerRef c h srchQ p l pair_l),
        UpperTree.parents (hBlk h) p l.val s top xs (leafVal c sibLf) =
          UpperTree.parents (hBlk h) p l.val ref.t ref.top ref.ds ref.sib) := by
  intro tr lf sibLf
  have hlay_id : HT.layerM (M := Id) (hBlk h) p s ctr top l.val r_l = some (nodes pair_l) := by
    have := UpperTree.out_layer (runOf h) p s l.val ctr top r_l
    rw [tableOf_runOf] at this
    exact this.symm.trans hlay
  obtain ⟨xs, c_w, sib_s, hw, hj, hpath⟩ := UpperTree.read_layer (hBlk h) p l.val s ctr top r_l hlay_id
  have hno_align : ∀ (ref : HonLayerRef c h srchQ p l pair_l),
      HT.nonce s l.val = HT.nonce ref.t l.val ∧ sib_s = ref.sib ∧
      HT.leafM (M := Id) (hBlk h) p s l.val xs = HT.leafM (M := Id) (hBlk h) p ref.t l.val ref.ds ∧
      UpperTree.parents (hBlk h) p l.val s top xs sib_s =
        UpperTree.parents (hBlk h) p l.val ref.t ref.top ref.ds ref.sib := by
    intro ref
    rcases path_match_aligned (hBlk h) p l.val l.isLt s ref.t top ref.top xs ref.ds sib_s ref.sib
        (hpath.trans ref.path_eq.symm) with
      hok | ⟨idx, height, salt1, salt2, ab1, ab2, hidx, hht, hs1, hs2, hqm, hrm, hne, hpeq⟩
    · exact hok
    · exfalso
      obtain ⟨hmem_r, hpt⟩ := ref.parents_spec idx height salt2 ab2 hidx hht hs2 hrm
      have hnot_in : asQuery (HT.parent l.val tr.val idx height salt1 ab1) ∉ srchQ l tr := by
        intro hmem_q
        obtain ⟨hs_eq, hab_eq⟩ := hP.srch_twin l tr pair_l idx height salt1 salt2 ab1 ab2
          hsrch hidx hht hs1 hs2 hmem_q hmem_r (hpeq.trans hpt) hpt
        rcases hne with h | h
        · exact h hs_eq
        · exact h hab_eq
      have hq_mem : asQuery (HT.parent l.val tr.val idx height salt1 ab1) ∈
          qAsked h (HT.layerM ask p s ctr top l.val r_l) :=
        qAsked_layer_path h p s ctr top l.val r_l hw hj (qAsked_path_parents h p s l.val top xs sib_s _ hqm)
      exact (hNoBad _ hq_mem).2 (.inr (.inr (.inl ⟨l, tr, idx, height, salt1, ab1, pair_l,
        hidx, hht, hs1, rfl, hnot_in, hsrch, hpeq.trans hpt⟩)))
  obtain ⟨ref0⟩ := hP.hon_ref p l pair_l hsrch
  obtain ⟨hnonce0, hsib0, hleaf0, _⟩ := hno_align ref0
  have hsib_eq : sib_s = leafVal c sibLf := hsib0.trans ref0.sib_eq
  have hleaf_eq : HT.leafM (M := Id) (hBlk h) p s l.val xs = leafVal c lf := hleaf0.trans ref0.leaf_eq
  obtain ⟨hc_eq, hrem_eq⟩ := UpperTree.joined hw (hsib_eq ▸ hj)
  have hNoBad_leaf : ∀ q ∈ qAsked h (HT.leafM ask p s l.val xs),
      ¬ HtEarlyHit seed c S srchQ sd q ∧ ¬ HtCollHit c S srchQ sd q (h q) := fun q hq =>
    hNoBad q (qAsked_layer_path h p s ctr top l.val r_l hw hj (qAsked_path_leaf h p s l.val top xs sib_s q hq))
  obtain ⟨hiss, hcuts⟩ := leaf_bind_exact hP sd p l s hw hleaf_eq hNoBad_leaf
  have hls : LeafSigned sd lf ∧ wordAt S lf = some xs := by
    unfold issuedWord at hiss
    split_ifs at hiss with hls
    exact ⟨hls, hiss⟩
  refine ⟨xs, hls.1, hls.2, hc_eq ▸ hw, hnonce0.trans ref0.nonce_eq, hrem_eq.symm, hcuts, fun ref => ?_⟩
  simpa only [← hsib_eq] using (hno_align ref).2.2.2

/-! ### 9. Main Top-Down HT Binding Theorem (`ht_binding`) -/

private theorem qAsked_levels_peel (h : Hash) (pk : BitVec 128) (p : Pos) (s : HTFields)
    (ctr top : Nat) (l : Nat) (ls : List Nat) (r q : Node × Node)
    (hlay : evalWithAnswerFn h (HT.layerM ask p s ctr top l r) = some q) :
    qAsked h (HT.levelsM ask pk p s ctr top (l :: ls) r) =
      qAsked h (HT.layerM ask p s ctr top l r) ++ qAsked h (HT.levelsM ask pk p s ctr top ls q) := by
  rw [HT.levelsM, qAsked_bind, hlay]

private theorem eval_levels_peel (h : Hash) (pk : BitVec 128) (p : Pos) (s : HTFields)
    (ctr top : Nat) (l : Nat) (ls : List Nat) (r : Node × Node)
    (hlev : evalWithAnswerFn h (HT.levelsM ask pk p s ctr top (l :: ls) r) = true) :
    ∃ q, evalWithAnswerFn h (HT.layerM ask p s ctr top l r) = some q ∧
      evalWithAnswerFn h (HT.levelsM ask pk p s ctr top ls q) = true := by
  rw [HT.levelsM, evalWithAnswerFn_bind] at hlev
  cases hlay : evalWithAnswerFn h (HT.layerM ask p s ctr top l r) with
  | none => rw [hlay, evalWithAnswerFn_pure] at hlev; cases hlev
  | some q => rw [hlay] at hlev; exact ⟨q, rfl, hlev⟩

private theorem eval_levels_nil (h : Hash) (pk : BitVec 128) (p : Pos) (s : HTFields)
    (ctr top : Nat) (r : Node × Node)
    (hlev : evalWithAnswerFn h (HT.levelsM ask pk p s ctr top [] r) = true) :
    (h (asQuery (HT.parent 3 0 0 8 0 r))).extractLsb' 0 128 = pk ∧
    asQuery (HT.parent 3 0 0 8 0 r) ∈ qAsked h (HT.levelsM ask pk p s ctr top [] r) := by
  rw [HT.levelsM, HT.rootM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, eval_ask,
      evalWithAnswerFn_pure, evalWithAnswerFn_pure] at hlev
  refine ⟨eq_of_beq hlev, ?_⟩
  rw [HT.levelsM, HT.rootM, qAsked_bind, qAsked_bind, qAsked_ask]
  exact List.mem_cons_self

private theorem sibLeafUp_eq_leafVal (c : HTab) (p : Pos) (l : Fin 4) (hl : l.val < 3) :
    let l1 : Fin 4 := ⟨l.val + 1, by omega⟩
    let tr : Fin (treeCount l.val) := ⟨HT.tree p l.val, tree_lt_treeCount p l⟩
    let sibLf : LeafIdx := ⟨l1, ⟨HT.tree p l1.val, tree_lt_treeCount p l1⟩,
      ⟨HT.leaf p l1.val ^^^ 1, xor_one_lt_N l1 (leaf_lt_N p l1)⟩⟩
    sibLeafUp c l hl tr = leafVal c sibLf := by
  intro l1 tr sibLf
  have heq := tree_up_eq p l.val hl
  have hN : 0 < N (l.val + 1) := N_pos l1
  have hlf : HT.leaf p (l.val + 1) < N (l.val + 1) := leaf_lt_N p l1
  have hdiv : HT.tree p l.val / N (l.val + 1) = HT.tree p (l.val + 1) := by
    rw [heq, Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hlf, Nat.add_zero]
  have hmod : HT.tree p l.val % N (l.val + 1) = HT.leaf p (l.val + 1) := by
    rw [heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlf]
  unfold sibLeafUp
  dsimp only [tr, sibLf, l1]
  refine congrArg (leafVal c) (Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_)))
  · exact Fin.ext hdiv
  · exact Fin.ext (by dsimp only; rw [hmod])

private theorem sibLeaf0_eq_leafVal (c : HTab) (p : Pos) :
    let l0 : Fin 4 := ⟨0, by decide⟩
    let sibLf : LeafIdx := ⟨l0, ⟨HT.tree p 0, tree_lt_treeCount p l0⟩,
      ⟨HT.leaf p 0 ^^^ 1, xor_one_lt_N l0 (leaf_lt_N p l0)⟩⟩
    sibLeaf0 c p = leafVal c sibLf := rfl

private theorem posOf_zero_eq (p : Pos) :
    let l0 : Fin 4 := ⟨0, by decide⟩
    posOf l0 ⟨HT.tree p 0, tree_lt_treeCount p l0⟩ ⟨HT.leaf p 0, leaf_lt_N p l0⟩ = p := by
  intro l0
  apply Fin.ext
  rw [pos_decomp0, pos_decomp0 p, tree_posOf l0, leaf_posOf l0]

/-- Top-down descent step from layer `l + 1` to layer `l` (`l < 3`). -/
private theorem descend_word {seed : Seed} {c : HTab} {S : HtSpec c}
    {srchQ : (l : Fin 4) → Fin (treeCount l.val) → List Query} {h : Hash}
    (hP : HtBindProps seed c S srchQ h) (sd : List Digest)
    (hLiveSd : ∀ d ∈ sd, ∀ l : Fin 4, layerFailed S d.1 l = false)
    (p : Pos) (l : Fin 4) (hl : l.val < 3) (s : HTFields) (ctr top : Nat) (r_up : Node × Node)
    {xs : List Nat}
    (hls : LeafSigned sd ⟨⟨l.val + 1, by omega⟩,
      ⟨HT.tree p (l.val + 1), tree_lt_treeCount p ⟨l.val + 1, by omega⟩⟩,
      ⟨HT.leaf p (l.val + 1), leaf_lt_N p ⟨l.val + 1, by omega⟩⟩⟩)
    (hwat : wordAt S ⟨⟨l.val + 1, by omega⟩,
      ⟨HT.tree p (l.val + 1), tree_lt_treeCount p ⟨l.val + 1, by omega⟩⟩,
      ⟨HT.leaf p (l.val + 1), leaf_lt_N p ⟨l.val + 1, by omega⟩⟩⟩ = some xs)
    (hdec : HT.decodeWord (l.val + 1) (hBlk h (HT.wordBlock p (l.val + 1) ctr r_up)) =
      some (xs, (sibLeafUp c l hl ⟨HT.tree p l.val, tree_lt_treeCount p l⟩).toNat % CT (l.val + 1)))
    (hNoBad : ∀ q ∈ qAsked h (HT.layerM ask p s ctr top (l.val + 1) r_up),
      ¬ HtEarlyHit seed c S srchQ sd q ∧ ¬ HtCollHit c S srchQ sd q (h q)) :
    let tr : Fin (treeCount l.val) := ⟨HT.tree p l.val, tree_lt_treeCount p l⟩
    ∃ pair_l, S.srchVal l tr = some pair_l ∧ r_up = nodes pair_l := by
  intro tr
  have hpub : Pub sd l tr := (leafSigned_succ_iff sd l hl p).1 hls
  obtain ⟨d', hd', htr'⟩ := hpub
  have hlive := hLiveSd d' hd' ⟨l.val + 1, by omega⟩
  have hnot_none : (S.srchVal l tr).isNone = false := by
    have htr_eq : (⟨HT.tree d'.1 l.val, tree_lt_treeCount d'.1 l⟩ : Fin (treeCount l.val)) = tr :=
      Fin.ext htr'
    fin_cases l
    · simpa [layerFailed, htr_eq] using hlive
    · simpa [layerFailed, htr_eq] using hlive
    · simpa [layerFailed, htr_eq] using hlive
    · simp at hl
  cases hval : S.srchVal l tr with
  | none => rw [hval] at hnot_none; cases hnot_none
  | some pair_l =>
    refine ⟨pair_l, rfl, ?_⟩
    by_contra hne
    have hqw_mem : asQuery (HT.wordBlock p (l.val + 1) ctr r_up) ∈
        qAsked h (HT.layerM ask p s ctr top (l.val + 1) r_up) :=
      qAsked_layer_word h p s ctr top (l.val + 1) r_up
    have hnot_in : asQuery (HT.wordBlock p (l.val + 1) ctr r_up) ∉ srchQ l tr := by
      intro hin
      exact hP.srch_rejected l hl tr p ctr r_up pair_l xs rfl hval hne hin hdec
    exact (hNoBad _ hqw_mem).2 (.inr (.inr (.inr (.inr (.inr
      ⟨l, hl, tr, p, ctr, r_up, xs, rfl, rfl, hnot_in, ⟨d', hd', htr'⟩, hwat, hdec⟩)))))

/-- **Main Deterministic Top-Down HT Binding Theorem (`ht_binding`)**:
If `HT.levelsM` accepts `(rootPkVal c, p, s, ctr, top, start)` with `HT.joinTop s c_carry = some top`,
`HT.padOK p s = true`, `ctr < 2 ^ 24`, and no `HtEarlyHit`, `HtCollHit`, or `HtCtrCollHit` occurs on
verifier queries, then:
1. `c_carry = (topStrip ((topPath p 3 pair3).1.getLastD 0)).2`
2. `∀ l : Fin 4, layerFailed S p l = false`
3. `start = ftsRoots c p`
4. `ctr = ctr0` and `s = packHT p a b o2 (openTopOf c pair3 p z)` (matching `attemptOf S pair3 n d`). -/
theorem ht_binding {seed : Seed} {c : HTab} {S : HtSpec c}
    {srchQ : (l : Fin 4) → Fin (treeCount l.val) → List Query} {h : Hash}
    (hP : HtBindProps seed c S srchQ h) (sd : List Digest)
    (hLiveSd : ∀ d ∈ sd, ∀ l : Fin 4, layerFailed S d.1 l = false)
    (pair3 : VT × VT) (hroot : S.srchVal l3 tr3 = some pair3)
    (p : Pos) (s : HTFields) (ctr top : Nat) (c_carry : Carry) (start : Node × Node)
    (hctr : ctr < 2 ^ 24)
    (hjt : HT.joinTop s c_carry = some top)
    (hpad : HT.padOK p s = true)
    (hlev : evalWithAnswerFn h (HT.levelsM ask (rootPkVal c) p s ctr top [0, 1, 2, 3] start) = true)
    (hNoBad : ∀ q ∈ qAsked h (HT.levelsM ask (rootPkVal c) p s ctr top [0, 1, 2, 3] start),
      ¬ HtEarlyHit seed c S srchQ sd q ∧ ¬ HtCollHit c S srchQ sd q (h q) ∧ ¬ HtCtrCollHit c S sd q (h q)) :
    c_carry = (topStrip ((topPath p 3 pair3).1.getLastD 0)).2 ∧
    (∀ l : Fin 4, layerFailed S p l = false) ∧
    start = ftsRoots c p ∧
    ∃ ctr0 ds0 a u b v o2 z,
      S.ctrRes p = some (ctr0, ds0) ∧
      ctr = ctr0 ∧
      S.signTreeOf p ⟨0, by decide⟩ (by decide) ds0 = some (a, u) ∧
      S.signTreeOf p ⟨1, by decide⟩ (by decide) u = some (b, v) ∧
      S.signTreeOf p ⟨2, by decide⟩ (by decide) v = some (o2, z) ∧
      s = packHT p a b o2 (openTopOf c pair3 p z) := by
  -- Step 0: Peel all 4 layers + root from `HT.levelsM`.
  obtain ⟨r1, hl0, hlev1⟩ := eval_levels_peel h (rootPkVal c) p s ctr top 0 [1, 2, 3] start hlev
  obtain ⟨r2, hl1, hlev2⟩ := eval_levels_peel h (rootPkVal c) p s ctr top 1 [2, 3] r1 hlev1
  obtain ⟨r3, hl2, hlev3⟩ := eval_levels_peel h (rootPkVal c) p s ctr top 2 [3] r2 hlev2
  obtain ⟨r4, hl3, hlev4⟩ := eval_levels_peel h (rootPkVal c) p s ctr top 3 [] r3 hlev3
  obtain ⟨hpk4, hq4_mem⟩ := eval_levels_nil h (rootPkVal c) p s ctr top r4 hlev4
  have hqa0 : qAsked h (HT.levelsM ask (rootPkVal c) p s ctr top [0, 1, 2, 3] start) =
      qAsked h (HT.layerM ask p s ctr top 0 start) ++
      (qAsked h (HT.layerM ask p s ctr top 1 r1) ++
      (qAsked h (HT.layerM ask p s ctr top 2 r2) ++
      (qAsked h (HT.layerM ask p s ctr top 3 r3) ++
       qAsked h (HT.levelsM ask (rootPkVal c) p s ctr top [] r4)))) := by
    rw [qAsked_levels_peel _ _ _ _ _ _ _ _ _ _ hl0,
        qAsked_levels_peel _ _ _ _ _ _ _ _ _ _ hl1,
        qAsked_levels_peel _ _ _ _ _ _ _ _ _ _ hl2,
        qAsked_levels_peel _ _ _ _ _ _ _ _ _ _ hl3]
  have hNB0 : ∀ q ∈ qAsked h (HT.layerM ask p s ctr top 0 start),
      ¬ HtEarlyHit seed c S srchQ sd q ∧ ¬ HtCollHit c S srchQ sd q (h q) ∧ ¬ HtCtrCollHit c S sd q (h q) :=
    fun q hq => hNoBad q (by rw [hqa0]; exact List.mem_append_left _ hq)
  have hNB1 : ∀ q ∈ qAsked h (HT.layerM ask p s ctr top 1 r1),
      ¬ HtEarlyHit seed c S srchQ sd q ∧ ¬ HtCollHit c S srchQ sd q (h q) :=
    fun q hq => let h := hNoBad q (by rw [hqa0]; exact List.mem_append_right _ (List.mem_append_left _ hq)); ⟨h.1, h.2.1⟩
  have hNB2 : ∀ q ∈ qAsked h (HT.layerM ask p s ctr top 2 r2),
      ¬ HtEarlyHit seed c S srchQ sd q ∧ ¬ HtCollHit c S srchQ sd q (h q) :=
    fun q hq => let h := hNoBad q (by rw [hqa0]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hq))); ⟨h.1, h.2.1⟩
  have hNB3 : ∀ q ∈ qAsked h (HT.layerM ask p s ctr top 3 r3),
      ¬ HtEarlyHit seed c S srchQ sd q ∧ ¬ HtCollHit c S srchQ sd q (h q) :=
    fun q hq => let h := hNoBad q (by rw [hqa0]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hq)))); ⟨h.1, h.2.1⟩
  have hNB4 : ¬ HtCollHit c S srchQ sd (asQuery (HT.parent 3 0 0 8 0 r4)) (h (asQuery (HT.parent 3 0 0 8 0 r4))) :=
    (hNoBad _ (by rw [hqa0]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hq4_mem))))).2.1
  -- Step 1: Root check forces `r4 = nodes pair3`, then `carry_of_layer3`.
  have hr4 : r4 = nodes pair3 := by
    by_contra hne
    exact hNB4 (.inr (.inr (.inr (.inl ⟨r4, pair3, rfl, hroot, hne, hpk4⟩))))
  subst hr4
  obtain ⟨hcarry, htop_val⟩ := carry_of_layer3 h p s ctr top c_carry pair3 r3 hjt hl3
  -- Step 2: Layer 3 binding → `r3 = nodes pair2`.
  have htr3_eq : (⟨HT.tree p l3.val, tree_lt_treeCount p l3⟩ : Fin (treeCount l3.val)) = tr3 :=
    Fin.ext (HT.tree_top p)
  have hsrch3 : S.srchVal l3 ⟨HT.tree p l3.val, tree_lt_treeCount p l3⟩ = some pair3 := by
    rwa [htr3_eq]
  obtain ⟨xs3, hls3, hwat3, hdec3, hnon3, hrem3, hcut3, hpar3⟩ :=
    layer_bind hP sd p l3 s ctr top r3 pair3 hsrch3 hl3 hNB3
  rw [← sibLeafUp_eq_leafVal c p ⟨2, by decide⟩ (by decide)] at hdec3
  obtain ⟨pair2, hsrch2, hr3⟩ :=
    descend_word hP sd hLiveSd p ⟨2, by decide⟩ (by decide) s ctr top r3 hls3 hwat3 hdec3 hNB3
  subst hr3
  -- Step 3: Layer 2 binding → `r2 = nodes pair1`.
  obtain ⟨xs2, hls2, hwat2, hdec2, hnon2, hrem2, hcut2, hpar2⟩ :=
    layer_bind hP sd p ⟨2, by decide⟩ s ctr top r2 pair2 hsrch2 hl2 hNB2
  rw [← sibLeafUp_eq_leafVal c p ⟨1, by decide⟩ (by decide)] at hdec2
  obtain ⟨pair1, hsrch1, hr2⟩ :=
    descend_word hP sd hLiveSd p ⟨1, by decide⟩ (by decide) s ctr top r2 hls2 hwat2 hdec2 hNB2
  subst hr2
  -- Step 4: Layer 1 binding → `r1 = nodes pair0`.
  obtain ⟨xs1, hls1, hwat1, hdec1, hnon1, hrem1, hcut1, hpar1⟩ :=
    layer_bind hP sd p ⟨1, by decide⟩ s ctr top r1 pair1 hsrch1 hl1 hNB1
  rw [← sibLeafUp_eq_leafVal c p ⟨0, by decide⟩ (by decide)] at hdec1
  obtain ⟨pair0, hsrch0, hr1⟩ :=
    descend_word hP sd hLiveSd p ⟨0, by decide⟩ (by decide) s ctr top r1 hls1 hwat1 hdec1 hNB1
  subst hr1
  -- Step 5: Layer 0 binding → `p` signed, `S.ctrRes p = some (ctr0, ds0)`, `start = ftsRoots c p`, `ctr = ctr0`.
  obtain ⟨xs0, hls0, hwat0, hdec0, hnon0, hrem0, hcut0, hpar0⟩ :=
    layer_bind hP sd p ⟨0, by decide⟩ s ctr top start pair0 hsrch0 hl0
      (fun q hq => ⟨(hNB0 q hq).1, (hNB0 q hq).2.1⟩)
  have hmem_p : ∃ d ∈ sd, d.1 = p := by
    have h0 := (leafSigned_zero_iff sd _ rfl).1 hls0
    rwa [posOf_zero_eq p] at h0
  obtain ⟨d0, hd0, hdp0⟩ := hmem_p
  have hlive0 : (S.ctrRes p).isNone = false := by
    have h := hLiveSd d0 hd0 ⟨0, by decide⟩
    rwa [hdp0] at h
  cases hctr_res : S.ctrRes p with
  | none => rw [hctr_res] at hlive0; cases hlive0
  | some x0 =>
    rcases x0 with ⟨ctr0, ds0⟩
    have hxs0_eq : ds0 = xs0 := by
      unfold wordAt at hwat0
      dsimp only at hwat0
      rw [dif_pos rfl, posOf_zero_eq p, hctr_res] at hwat0
      exact Option.some.inj hwat0
    subst hxs0_eq
    rw [← sibLeaf0_eq_leafVal c p] at hdec0
    have hqw0_mem : asQuery (HT.wordBlock p 0 ctr start) ∈ qAsked h (HT.layerM ask p s ctr top 0 start) :=
      qAsked_layer_word h p s ctr top 0 start
    have hstart : start = ftsRoots c p := by
      by_contra hne
      exact (hNB0 _ hqw0_mem).2.1 (.inr (.inr (.inr (.inr (.inl
        ⟨p, ctr, start, ctr0, ds0, hctr, rfl, .inl hne, ⟨d0, hd0, hdp0⟩, hctr_res, hdec0⟩)))))
    subst hstart
    have hctr_lt_cr : ctr < CR 0 := by
      by_contra hge
      have hge' : CR 0 ≤ ctr := Nat.le_of_not_lt hge
      exact (hNB0 _ hqw0_mem).2.1 (.inr (.inr (.inr (.inr (.inl
        ⟨p, ctr, ftsRoots c p, ctr0, ds0, hctr, rfl, .inr hge', ⟨d0, hd0, hdp0⟩, hctr_res, hdec0⟩)))))
    have hctr_eq : ctr = ctr0 := by
      rcases Nat.lt_trichotomy ctr ctr0 with hlt | heq | hgt
      · exact False.elim (hP.ctr_rejected p ctr ctr0 ds0 ds0 hctr_res hlt hdec0)
      · exact heq
      · exact False.elim ((hNB0 _ hqw0_mem).2.2
          ⟨p, ctr, ctr0, ds0, hctr_lt_cr, hgt, rfl, ⟨d0, hd0, hdp0⟩, hctr_res, hdec0⟩)
    -- Step 6: Extract `signTreeOf` outputs `a, u, b, v, o2, z` and prove `s = packHT p a b o2 (openTopOf c pair3 p z)`.
    have hlive_all : ∀ l : Fin 4, layerFailed S p l = false := by
      intro l; fin_cases l
      · simp [layerFailed, hctr_res]
      · dsimp only [layerFailed]; rw [hsrch0]; rfl
      · dsimp only [layerFailed]; rw [hsrch1]; rfl
      · dsimp only [layerFailed]; rw [hsrch2]; rfl
    have hs0_ne : (S.signTreeOf p ⟨0, by decide⟩ (by decide) ds0).isNone = false := by
      rw [S.signTreeOf_isNone, hsrch0]; rfl
    cases hst0 : S.signTreeOf p ⟨0, by decide⟩ (by decide) ds0 with
    | none => rw [hst0] at hs0_ne; cases hs0_ne
    | some y0 =>
      rcases y0 with ⟨a, u⟩
      have hu_eq : u = xs1 := by
        have h1 := hP.signTree_word_eq p ⟨0, by decide⟩ (by decide) ds0 a u hst0
        exact Option.some.inj (h1.symm.trans hwat1)
      subst hu_eq
      have hs1_ne : (S.signTreeOf p ⟨1, by decide⟩ (by decide) u).isNone = false := by
        rw [S.signTreeOf_isNone, hsrch1]; rfl
      cases hst1 : S.signTreeOf p ⟨1, by decide⟩ (by decide) u with
      | none => rw [hst1] at hs1_ne; cases hs1_ne
      | some y1 =>
        rcases y1 with ⟨b, v⟩
        have hv_eq : v = xs2 := by
          have h1 := hP.signTree_word_eq p ⟨1, by decide⟩ (by decide) u b v hst1
          exact Option.some.inj (h1.symm.trans hwat2)
        subst hv_eq
        have hs2_ne : (S.signTreeOf p ⟨2, by decide⟩ (by decide) v).isNone = false := by
          rw [S.signTreeOf_isNone, hsrch2]; rfl
        cases hst2 : S.signTreeOf p ⟨2, by decide⟩ (by decide) v with
        | none => rw [hst2] at hs2_ne; cases hs2_ne
        | some y2 =>
          rcases y2 with ⟨o2, z⟩
          have hz_eq : z = xs3 := by
            have h1 := hP.signTree_word_eq p ⟨2, by decide⟩ (by decide) v o2 z hst2
            exact Option.some.inj (h1.symm.trans hwat3)
          subst hz_eq
          obtain ⟨hpad_t, htop_t, hlayers_t⟩ :=
            hP.honest_pack_ok p ctr0 ds0 a b o2 u v z pair3 hctr_res hst0 hst1 hst2 hroot
          set t := packHT p a b o2 (openTopOf c pair3 p z)
          obtain ⟨hnt0, hrt0, hct0, ref0, hrt0_t, _, _⟩ := hlayers_t ⟨0, by decide⟩ pair0 hsrch0
          obtain ⟨hnt1, hrt1, hct1, ref1, hrt1_t, _, _⟩ := hlayers_t ⟨1, by decide⟩ pair1 hsrch1
          obtain ⟨hnt2, hrt2, hct2, ref2, hrt2_t, _, _⟩ := hlayers_t ⟨2, by decide⟩ pair2 hsrch2
          obtain ⟨hnt3, hrt3, hct3, ref3, hrt3_t, _, _⟩ := hlayers_t l3 pair3 hsrch3
          have hs_eq_t : s = t := by
            refine htFields_eq p s t hpad hpad_t ?_ ?_ (Fin.ext (htop_val.trans htop_t.symm)) ?_ ?_
            · intro l hl
              rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
              · exact hnon0.trans hnt0.symm
              · exact hnon1.trans hnt1.symm
              · exact hnon2.trans hnt2.symm
              · exact hnon3.trans hnt3.symm
            · intro l hl
              rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
              · exact hrem0.trans hrt0.symm
              · exact hrem1.trans hrt1.symm
              · exact hrem2.trans hrt2.symm
              · exact hrem3.trans hrt3.symm
            · intro l hl ci hci
              rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
              · exact (hcut0 ⟨ci, hci⟩).trans (hct0 ⟨ci, hci⟩).symm
              · exact (hcut1 ⟨ci, hci⟩).trans (hct1 ⟨ci, hci⟩).symm
              · exact (hcut2 ⟨ci, hci⟩).trans (hct2 ⟨ci, hci⟩).symm
              · exact (hcut3 ⟨ci, hci⟩).trans (hct3 ⟨ci, hci⟩).symm
            · intro l hl j hj
              have hfrom_par : ∀ (l' : Fin 4) (pair' : VT × VT) (xs' : List Nat) (ref' : HonLayerRef c h srchQ p l' pair'),
                  ref'.t = t →
                  UpperTree.parents (hBlk h) p l'.val s top xs'
                    (leafVal c ⟨l', ⟨HT.tree p l'.val, tree_lt_treeCount p l'⟩,
                      ⟨HT.leaf p l'.val ^^^ 1, xor_one_lt_N l' (leaf_lt_N p l')⟩⟩) =
                  UpperTree.parents (hBlk h) p l'.val ref'.t ref'.top ref'.ds ref'.sib →
                  ∀ m < HT.slotCount p l'.val, ∃ cur, HT.sibling p s l'.val m cur = HT.sibling p t l'.val m cur := by
                intro l' pair' xs' ref' hrt_eq hpeq m hm
                unfold UpperTree.parents at hpeq
                have hfp : UpperTree.firstParent (hBlk h) p l'.val s xs'
                    (leafVal c ⟨l', ⟨HT.tree p l'.val, tree_lt_treeCount p l'⟩,
                      ⟨HT.leaf p l'.val ^^^ 1, xor_one_lt_N l' (leaf_lt_N p l')⟩⟩) =
                    UpperTree.firstParent (hBlk h) p l'.val ref'.t ref'.ds ref'.sib :=
                  (List.cons.inj (Prod.mk.inj hpeq).2).1
                have hcl : UpperTree.climb (hBlk h) p l'.val s top (HT.pathLen p l'.val - 2) 0 (HT.index p l'.val / 2)
                    (HT.parentNode (hBlk h (UpperTree.firstParent (hBlk h) p l'.val s xs' _))) =
                    UpperTree.climb (hBlk h) p l'.val ref'.t ref'.top (HT.pathLen p l'.val - 2) 0 (HT.index p l'.val / 2)
                    (HT.parentNode (hBlk h (UpperTree.firstParent (hBlk h) p l'.val ref'.t ref'.ds ref'.sib))) :=
                  Prod.ext (List.cons.inj (Prod.mk.inj hpeq).1).2 (List.cons.inj (Prod.mk.inj hpeq).2).2
                rw [← hfp, hrt_eq] at hcl
                exact climb_slot_cur_agree (hBlk h) p l'.val l'.isLt s t top ref'.top _ hcl m hm
              rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
              · exact hfrom_par ⟨0, by decide⟩ pair0 ds0 ref0 hrt0_t (hpar0 ref0) j hj
              · exact hfrom_par ⟨1, by decide⟩ pair1 u ref1 hrt1_t (hpar1 ref1) j hj
              · exact hfrom_par ⟨2, by decide⟩ pair2 v ref2 hrt2_t (hpar2 ref2) j hj
              · exact hfrom_par l3 pair3 z ref3 hrt3_t (hpar3 ref3) j hj
          exact ⟨hcarry, hlive_all, rfl, ctr0, ds0, a, u, b, v, o2, z, rfl, hctr_eq, hst0, hst1, hst2, hs_eq_t⟩

#print axioms htFields_eq
#print axioms carry_of_layer3
#print axioms layer_bind
#print axioms ht_binding

end ShrincsGolfCandidate.Match.Tapered.Comparison
