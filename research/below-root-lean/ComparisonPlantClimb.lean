import ComparisonEvalHt
import ComparisonHtBind

/-!
# Planted Oracle Search Logs & Climb Specification (`ComparisonPlantClimb.lean`)

Proves `parent_block_decode`, `asked_searchM_ge3_plant`, `srch_alone_pair`,
abstract `climb_snoc_gen`, and `alone_climb_spec`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2769 (Tr Ctx VT Judge agree PairGood merkleNodeOf searchM fullU)
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Scheme (order)
open ShrincsGolfCandidate.S2795.Red (asked)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

attribute [local irreducible] treeShape searchM fullU leafList srchCap srchVal encode packHT packFts

section

/-! ### 1. Basic Helpers -/

theorem vtDnAt_eq_dnAt : ∀ (v : VT) (d i : Nat), vtDnAt v d i = dnAt v d i
  | _, 0, _ => rfl
  | .up _ l r, d + 1, i => vtDnAt_eq_dnAt (if i / 2 ^ d % 2 = 1 then r else l) d i
  | .low _ _, _ + 1, _ => rfl

private theorem qs_congr {c1 c2 : Ctx} (hl : c1.lv = c2.lv) {K : Nat}
    (ha : ∀ k < K, c1.ask k = c2.ask k) :
    ∀ (L : Lt) (k i : Nat), k < K → L.qs c1 k i = L.qs c2 k i
  | .tip _, k, i, hk => by simp [Lt.qs, ha k hk, hl]
  | .join _ a b, k, i, hk => by
    simp only [Lt.qs, ha k hk, qs_congr hl ha a (k - 1) (2 * i) (by omega),
      qs_congr hl ha b (k - 1) (2 * i + 1) (by omega)]

private theorem alone_congr {h : Hash} {c1 c2 : Ctx} (hl : c1.lv = c2.lv) {K : Nat}
    (ha : ∀ k < K, c1.ask k = c2.ask k) :
    ∀ (t : Tr) (k i : Nat) (L : Lt) (v : VT), k < K →
      Alone h c1 t k i L v → Alone h c2 t k i L v
  | .tip _, k, i, .tip _, .low _ _, hk, e => by
    have htv : ∀ n, tv h c2 k i n = tv h c1 k i n := fun n => by unfold tv; rw [← ha k hk, ← hl]
    exact ⟨e.1, by rw [htv]; exact e.2.1, e.2.2.1, fun n' hn' he => e.2.2.2 n' hn' (by rwa [← htv])⟩
  | .join _ _ tl tr, k, i, .join _ La Lb, .up _ a a', hk, e => by
    have hjv : ∀ pr, jv h c2 k i pr = jv h c1 k i pr := fun pr => by unfold jv; rw [← ha k hk]
    exact ⟨e.1, by rw [hjv]; exact e.2.1, e.2.2.1, fun pr hpr he => e.2.2.2.1 pr hpr (by rwa [← hjv]),
      alone_congr hl ha tl (k - 1) (2 * i) La a (by omega) e.2.2.2.2.1,
      alone_congr hl ha tr (k - 1) (2 * i + 1) Lb a' (by omega) e.2.2.2.2.2⟩
  | .tip _, _, _, .tip _, .up .., _, e => e.elim
  | .tip _, _, _, .join .., _, _, e => by cases ‹VT› <;> exact e.elim
  | .join .., _, _, .tip _, _, _, e => by cases ‹VT› <;> exact e.elim
  | .join .., _, _, .join .., .low .., _, e => e.elim

theorem context_congr_pos (p q : Pos) (l : Nat) (xs : List Node)
    (htr : HT.tree p l = HT.tree q l) :
    context p l xs = context q l xs := by
  unfold context; rw [htr]

theorem leafList_getD (c : HTab) (l : Fin 4) (tr : Fin (treeCount l.val)) (i : Fin (N l.val)) :
    (leafList c l tr).getD i.val 0 = leafVal c ⟨l, tr, i⟩ := by
  unfold leafList
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]

theorem treeNodes_eq_leafList (seed : Seed) (c : HTab) (g : Hash) (p : Pos) (l : Fin 4) :
    Wots.treeNodes (plantH seed c g) seed p l.val =
      leafList c l ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ := by
  have hev := eval_leavesM_of (plant_agreesLeaf seed c g) p l [] (empty_digits l.val)
  have hgn := Wots.grouped_nodes (plantH seed c g) seed p l.val l.isLt [] (empty_digits l.val)
  rw [hev, leavesOf_nodes] at hgn
  exact hgn.symm

theorem wots_node_eq_leafVal (seed : Seed) (c : HTab) (g : Hash) (p : Pos) (l : Fin 4)
    (i : Fin (N l.val)) :
    Wots.node (plantH seed c g) seed p l.val i.val =
      leafVal c ⟨l, ⟨HT.tree p l.val, tree_lt_treeCount p l⟩, i⟩ := by
  have h1 := Wots.map_at (Wots.node (plantH seed c g) seed p l.val) (0 : Node) i.isLt
  have h2 := treeNodes_eq_leafList seed c g p l
  change (Wots.treeNodes (plantH seed c g) seed p l.val).getD i.val 0 = _ at h1
  rw [h2, leafList_getD] at h1
  exact h1.symm

theorem sibLeafUp_eq_wots (seed : Seed) (c : HTab) (g : Hash) (p : Pos) (l : Fin 4) (hl : l.val < 3) :
    sibLeafUp c l hl ⟨HT.tree p l.val, tree_lt_treeCount p l⟩ =
      Wots.node (plantH seed c g) seed p (l.val + 1) (HT.leaf p (l.val + 1) ^^^ 1) := by
  let l1 : Fin 4 := ⟨l.val + 1, by omega⟩
  have hsi : HT.leaf p l1.val ^^^ 1 < N l1.val := xor_one_lt_N l1 (leaf_lt_N p l1)
  rw [wots_node_eq_leafVal seed c g p l1 ⟨HT.leaf p l1.val ^^^ 1, hsi⟩]
  unfold sibLeafUp
  have heq := tree_up_eq p l.val hl
  have hN : 0 < N l1.val := N_pos l1
  have hlf : HT.leaf p l1.val < N l1.val := leaf_lt_N p l1
  have hdiv : HT.tree p l.val / N l1.val = HT.tree p l1.val := by
    rw [heq, Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hlf, Nat.add_zero]
  have hmod : HT.tree p l.val % N l1.val = HT.leaf p l1.val := by
    rw [heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlf]
  refine congrArg (leafVal c) (Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_)))
  · exact Fin.ext (by dsimp only [l1]; exact hdiv)
  · exact Fin.ext (by dsimp only [l1]; rw [hmod])

theorem sibLeaf0_eq_wots (seed : Seed) (c : HTab) (g : Hash) (p : Pos) :
    sibLeaf0 c p = Wots.node (plantH seed c g) seed p 0 (HT.leaf p 0 ^^^ 1) := by
  let l0 : Fin 4 := ⟨0, by decide⟩
  have hsi : HT.leaf p 0 ^^^ 1 < N 0 := xor_one_lt_N l0 (leaf_lt_N p l0)
  rw [wots_node_eq_leafVal seed c g p l0 ⟨HT.leaf p 0 ^^^ 1, hsi⟩]
  rfl

theorem parent_block_decode {l : Fin 4} {tr : Fin (treeCount l.val)}
    {idx1 height1 salt1 idx2 height2 salt2 : Nat} {ab1 ab2 : Node × Node}
    (hi1 : idx1 < 1024) (hh1 : height1 < 32) (hs1 : salt1 < 128)
    (hi2 : idx2 < 1024) (hh2 : height2 < 32) (hs2 : salt2 < 128)
    (heq : HT.parent l.val tr.val idx1 height1 salt1 ab1 =
           HT.parent l.val tr.val idx2 height2 salt2 ab2) :
    idx1 = idx2 ∧ height1 = height2 ∧ salt1 = salt2 ∧ ab1 = ab2 := by
  have hf1 : Address.Fits 7 l.val tr.val idx1 height1 salt1 0 :=
    ⟨by decide, l.isLt, lt_trans tr.isLt (treeCount_lt_2p37 l), hi1, hh1, hs1, by decide⟩
  have hf2 : Address.Fits 7 l.val tr.val idx2 height2 salt2 0 :=
    ⟨by decide, l.isLt, lt_trans tr.isLt (treeCount_lt_2p37 l), hi2, hh2, hs2, by decide⟩
  have hnat := congrArg BitVec.toNat heq
  simp only [HT.parent] at hnat
  rw [Address.exact_block hf1, Address.exact_block hf2] at hnat
  have hinner := Nat.mul_left_cancel (by decide : 0 < 256) (Nat.add_left_cancel hnat)
  have hlt_addr : ∀ idx height salt, idx < 1024 → height < 32 → salt < 128 →
      l.val + 4 * (tr.val + 2 ^ 37 * (idx + 1024 * (height + 32 * (salt + 128 * 0)))) < 2 ^ 96 := by
    intro idx height salt hi hh hs
    have htr := lt_trans tr.isLt (treeCount_lt_2p37 l)
    have hlow : idx + 1024 * (height + 32 * (salt + 128 * 0)) < 2 ^ 22 := by omega
    have hmid : tr.val + 2 ^ 37 * (idx + 1024 * (height + 32 * (salt + 128 * 0))) < 2 ^ 37 * 2 ^ 22 := by
      calc _ < 2 ^ 37 + 2 ^ 37 * (idx + 1024 * (height + 32 * (salt + 128 * 0))) := Nat.add_lt_add_right htr _
        _ = 2 ^ 37 * (1 + (idx + 1024 * (height + 32 * (salt + 128 * 0)))) := by ring
        _ ≤ 2 ^ 37 * 2 ^ 22 := Nat.mul_le_mul_left _ (by omega)
    have hl4 : l.val < 4 := l.isLt
    calc _ < 4 + 4 * (tr.val + 2 ^ 37 * (idx + 1024 * (height + 32 * (salt + 128 * 0)))) := Nat.add_lt_add_right hl4 _
      _ = 4 * (1 + (tr.val + 2 ^ 37 * (idx + 1024 * (height + 32 * (salt + 128 * 0))))) := by ring
      _ ≤ 4 * (2 ^ 37 * 2 ^ 22) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 ^ 96 := by decide
  have ha1 := hlt_addr idx1 height1 salt1 hi1 hh1 hs1
  have ha2 := hlt_addr idx2 height2 salt2 hi2 hh2 hs2
  have haddr : l.val + 4 * (tr.val + 2 ^ 37 * (idx1 + 1024 * (height1 + 32 * (salt1 + 128 * 0)))) =
      l.val + 4 * (tr.val + 2 ^ 37 * (idx2 + 1024 * (height2 + 32 * (salt2 + 128 * 0)))) := by
    have hm := congrArg (· % 2 ^ 96) hinner
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hm
  have hpay : ab1.1.toNat + 2 ^ 129 * (ab1.2.toNat + 2 ^ 129 * (0 : Node).toNat) =
      ab2.1.toNat + 2 ^ 129 * (ab2.2.toNat + 2 ^ 129 * (0 : Node).toNat) := by
    have hd := congrArg (· / 2 ^ 96) hinner
    rwa [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 96), Nat.add_mul_div_left _ _ (Nat.two_pow_pos 96),
      Nat.div_eq_of_lt ha1, Nat.div_eq_of_lt ha2, Nat.zero_add, Nat.zero_add] at hd
  have hlow_eq : idx1 + 1024 * (height1 + 32 * (salt1 + 128 * 0)) =
      idx2 + 1024 * (height2 + 32 * (salt2 + 128 * 0)) :=
    Nat.mul_left_cancel (Nat.two_pow_pos 37) (Nat.add_left_cancel (Nat.mul_left_cancel (by decide : 0 < 4) (Nat.add_left_cancel haddr)))
  have hhi : idx1 = idx2 ∧ height1 = height2 ∧ salt1 = salt2 := by omega
  have hab1 : ab1.1.toNat = ab2.1.toNat := by
    have hm := congrArg (· % 2 ^ 129) hpay
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ab1.1.isLt, Nat.mod_eq_of_lt ab2.1.isLt] at hm
  have hab2 : ab1.2.toNat = ab2.2.toNat := by
    have hd := congrArg (· / 2 ^ 129) hpay
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 129), Nat.add_mul_div_left _ _ (Nat.two_pow_pos 129),
      Nat.div_eq_of_lt ab1.1.isLt, Nat.div_eq_of_lt ab2.1.isLt, Nat.zero_add, Nat.zero_add] at hd
    have h0 : (0 : Node).toNat = 0 := rfl
    simpa only [h0, Nat.mul_zero, Nat.add_zero] using hd
  exact ⟨hhi.1, hhi.2.1, hhi.2.2, Prod.ext (BitVec.eq_of_toNat_eq hab1) (BitVec.eq_of_toNat_eq hab2)⟩

theorem asked_searchM_ge3_plant (seed : Seed) (c : HTab) (g : Hash) (l : Fin 4)
    (tr : Fin (treeCount l.val)) (hl : ¬ l.val < 3) :
    asked (plantH seed c g)
      (searchM (context (posOf l tr ⟨0, N_pos l⟩) l.val (leafList c l tr)) (treeShape 3) (ht 3)) =
    (srchRun c l tr).2 := by
  have hprog : srchProg0 c l tr =
      searchM (context (posOf l tr ⟨0, N_pos l⟩) l.val (leafList c l tr)) (treeShape 3) (ht 3) := by
    unfold srchProg0; rw [if_neg hl]
  rw [← hprog]; unfold srchRun
  exact asked_runS (srchProg0 c l tr) fun i q hq => by
    have hps := plant_srch seed c g l tr i q hq
    rwa [dif_neg hl] at hps

theorem srch_alone_pair (seed : Seed) (c : HTab) (g : Hash)
    (l : Fin 4) (tr : Fin (treeCount l.val)) (p : Pos) (htr : HT.tree p l.val = tr.val)
    (pair : VT × VT) (hval : srchVal c l tr = some pair) :
    let h := plantH seed c g
    let ctx := context p l.val (leafList c l tr)
    ∃ b tl tr' La Lb,
      treeShape l.val = .join b (if l.val < 3 then mT l.val else 1) tl tr' ∧
      (∀ q ∈ La.qs ctx (ht l.val - 1) 0 ++ Lb.qs ctx (ht l.val - 1) 1, q ∈ (srchRun c l tr).2) ∧
      Alone h ctx tl (ht l.val - 1) 0 La pair.1 ∧
      Alone h ctx tr' (ht l.val - 1) 1 Lb pair.2 ∧
      PairGood h ctx (treeShape l.val) (ht l.val) pair := by
  intro h ctx
  obtain ⟨b, tl, tr', hsh⟩ := treeShape_join l
  have hht_pos : 0 < ht l.val := by fin_cases l <;> decide
  by_cases hl : l.val < 3
  · rw [if_pos hl] at hsh
    obtain ⟨hev, hask⟩ := eval_fullU_plant seed c g p l hl
    have htr_fin : (⟨HT.tree p l.val, tree_lt_treeCount p l⟩ : Fin (treeCount l.val)) = tr := Fin.ext htr
    rw [htr_fin] at hev hask
    rw [hval] at hev
    rw [hsh] at hev hask
    obtain ⟨qsL, qsR, offs, _, _, hperm, _, _, hsome, _⟩ :=
      fullU_log h (up ctx p l.val) (judge (l.val + 1) ((sibLeafUp c l hl tr).toNat % CT (l.val + 1)))
        b (mT l.val) tl tr' (ht l.val)
    obtain ⟨La, Lb, _, _, pL, pR, hag, g1, g2, _, _⟩ := hsome pair hev
    have hup_ask : ∀ k < ht l.val, (up ctx p l.val).ask k = ctx.ask k := by
      intro k hk; funext i n a b'; simp [up, Nat.ne_of_lt hk]
    have hg1 : Alone h ctx tl (ht l.val - 1) 0 La pair.1 :=
      alone_congr (c1 := up ctx p l.val) (c2 := ctx) (K := ht l.val) rfl hup_ask tl _ _ La pair.1 (by omega) g1
    have hg2 : Alone h ctx tr' (ht l.val - 1) 1 Lb pair.2 :=
      alone_congr (c1 := up ctx p l.val) (c2 := ctx) (K := ht l.val) rfl hup_ask tr' _ _ Lb pair.2 (by omega) g2
    refine ⟨b, tl, tr', La, Lb, by rw [if_pos hl]; exact hsh, fun q hq => ?_, hg1, hg2, ?_⟩
    · rw [← hask]
      refine hperm.mem_iff.2 (List.mem_append_left _ ?_)
      rcases List.mem_append.1 hq with hq | hq
      · rw [← qs_congr (c1 := up ctx p l.val) (c2 := ctx) (K := ht l.val) rfl hup_ask La (ht l.val - 1) 0 (by omega)] at hq
        exact List.mem_append_left _ (pL.mem_iff.2 hq)
      · rw [← qs_congr (c1 := up ctx p l.val) (c2 := ctx) (K := ht l.val) rfl hup_ask Lb (ht l.val - 1) 1 (by omega)] at hq
        exact List.mem_append_right _ (pR.mem_iff.2 hq)
    · rw [hsh]; exact ⟨hag, hg1.good, hg2.good⟩
  · have hl3 : l.val = 3 := by have := l.isLt; omega
    rw [if_neg hl] at hsh
    have hev := eval_searchM_ge3_plant seed c g l tr hl
    have hask := asked_searchM_ge3_plant seed c g l tr hl
    rw [hval] at hev
    have hctx_eq : context (posOf l tr ⟨0, N_pos l⟩) l.val (leafList c l tr) = ctx :=
      context_congr_pos _ p l.val _ ((tree_posOf l tr ⟨0, N_pos l⟩).trans htr.symm)
    rw [hctx_eq, ← hl3, hsh] at hev hask
    obtain ⟨La, Lb, hperm, _, _, hsome⟩ := search2_log h ctx b 1 tl tr' (ht l.val)
    obtain ⟨hag, g1, g2⟩ := hsome pair hev
    refine ⟨b, tl, tr', La, Lb, by rw [if_neg hl]; exact hsh, fun q hq => ?_, g1, g2, ?_⟩
    · rw [← hask]; exact hperm.mem_iff.2 hq
    · rw [hsh]; exact ⟨hag, g1.good, g2.good⟩

/-! ### 2. Abstract Snoc Recursion & `alone_climb_spec` -/

def climbV (stepQ : Nat → Nat → Node → Block) (nxt : Block → Node) : Nat → Nat → Nat → Node → Node
  | 0, _, _, x => x
  | n + 1, j, i, x => climbV stepQ nxt n (j + 1) (i / 2) (nxt (stepQ j i x))

def climbQ (stepQ : Nat → Nat → Node → Block) (nxt : Block → Node) : Nat → Nat → Nat → Node → List Block
  | 0, _, _, _ => []
  | n + 1, j, i, x =>
    let q := stepQ j i x
    q :: climbQ stepQ nxt n (j + 1) (i / 2) (nxt q)

theorem climbQ_eq_upperClimb (h : Block → Answer) (p : Pos) (l : Nat) (t : HTFields) (top : Nat) :
    ∀ n j i x,
      (UpperTree.climb h p l t top n j i x).2 =
        climbQ (fun j i x => HT.parent l (HT.tree p l) (i / 2) (HT.shallow p l + 1 + j) 0
          (orient (i.testBit 0) x (HT.sibling p t l j x))) (fun q => HT.parentNode (h q)) n j i x
  | 0, _, _, _ => rfl
  | n + 1, j, i, _ => congrArg (_ :: ·) (climbQ_eq_upperClimb h p l t top n (j + 1) (i / 2) _)

theorem climb_snoc_gen (stepQ : Nat → Nat → Node → Block) (nxt : Block → Node) :
    ∀ n j i x,
      climbV stepQ nxt (n + 1) j i x = nxt (stepQ (j + n) (i / 2 ^ n) (climbV stepQ nxt n j i x)) ∧
      climbQ stepQ nxt (n + 1) j i x =
        climbQ stepQ nxt n j i x ++ [stepQ (j + n) (i / 2 ^ n) (climbV stepQ nxt n j i x)] := by
  intro n
  induction n with
  | zero =>
    intro j i x
    simp only [climbV, climbQ, Nat.add_zero, Nat.pow_zero, Nat.div_one, List.nil_append, and_self]
  | succ n ih =>
    intro j i x
    have hrec := ih (j + 1) (i / 2) (nxt (stepQ j i x))
    have hd : i / 2 / 2 ^ n = i / 2 ^ (n + 1) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
    have hja : j + 1 + n = j + (n + 1) := by omega
    refine ⟨?_, ?_⟩
    · change climbV stepQ nxt (n + 1) (j + 1) (i / 2) (nxt (stepQ j i x)) = _
      rw [hrec.1, hd, hja]; rfl
    · change stepQ j i x :: climbQ stepQ nxt (n + 1) (j + 1) (i / 2) (nxt (stepQ j i x)) = _
      rw [hrec.2, hd, hja]; rfl

theorem alone_climb_spec (h : Hash) (p : Pos) (l : Fin 4) (xs : List Node)
    (t : HTFields) (idx : Nat) :
    let stepQ : Nat → Nat → Node → Block := fun j i x =>
      HT.parent l.val (HT.tree p l.val) (i / 2) (HT.shallow p l.val + 1 + j) 0
        (orient (i.testBit 0) x (HT.sibling p t l.val j x))
    let nxt : Block → Node := fun q => HT.parentNode (hBlk h q)
    ∀ (m : Nat) (T : Tr) (i : Nat) (L : Lt) (v : VT) (r : Nat) (B : List Nat),
      let kk := HT.shallow p l.val + 1
      let ctx := context p l.val xs
      r ≤ 128 →
      Alone h ctx T (kk + m) i L v →
      Path.bitsOn T (Path.route m idx) = some (r, B) →
      idx / 2 ^ m = i →
      Path.SibOk (fun k' cur => HT.sibling p t l.val (k' - kk) cur) kk m (v.path (Path.route m idx)).1 B →
      let q0 := HT.parent l.val (HT.tree p l.val) idx (HT.shallow p l.val) (v.path (Path.route m idx)).2 (ctx.lv kk idx)
      let x0 := nxt q0
      climbV stepQ nxt m 0 idx x0 = v.val ∧
      ∀ b ∈ q0 :: climbQ stepQ nxt m 0 idx x0,
        ∃ (k : Nat) (salt : Nat) (ab : Node × Node),
          k ≤ m ∧ salt < 128 ∧
          b = HT.parent l.val (HT.tree p l.val) (idx / 2 ^ k) (HT.shallow p l.val + k) salt ab ∧
          asQuery b ∈ L.qs ctx (kk + m) i ∧
          nxt b = (dnAt v (m - k) (idx / 2 ^ k)).val := by
  intro stepQ nxt m
  induction m with
  | zero =>
    intro T i L v r B kk ctx hr128 hal hbits hi _ q0 x0
    rw [Nat.pow_zero, Nat.div_one] at hi; subst hi
    cases T with
    | tip r' =>
      cases L with
      | tip seen =>
        cases v with
        | low val n =>
          simp only [Path.route, List.range_zero, List.reverse_nil, List.map_nil, Path.bitsOn,
            Option.some.injEq, Prod.mk.injEq] at hbits
          rcases hbits with ⟨rfl, rfl⟩
          have hq0_eq : asQuery q0 = ctx.ask kk idx n (ctx.lv kk idx).1 (ctx.lv kk idx).2 := by
            simp only [q0, kk, ctx, context, VT.path, Path.route, List.range_zero, List.reverse_nil,
              List.map_nil, Nat.add_sub_cancel]
          have hval_eq : x0 = val := by
            change merkleNodeOf (h (asQuery q0)) = val
            rw [hq0_eq]; exact hal.2.1.symm
          refine ⟨hval_eq, fun b hb => ?_⟩
          simp only [climbQ, List.mem_singleton] at hb
          subst hb
          refine ⟨0, n, ctx.lv kk idx, le_rfl, lt_of_lt_of_le hal.1 hr128,
            by simp only [q0, Nat.pow_zero, Nat.div_one, Nat.add_zero, Path.route, List.range_zero,
              List.reverse_nil, List.map_nil, VT.path], ?_, ?_⟩
          · rw [Nat.add_zero, hq0_eq]; simp only [Lt.qs, List.mem_map]; exact ⟨n, hal.2.2.1, rfl⟩
          · exact hval_eq
        | up _ _ _ => exact hal.elim
      | join _ _ _ => exact hal.elim
    | join _ _ _ _ => simp [Path.route, Path.bitsOn] at hbits
  | succ m ih =>
    intro T i L v r B kk ctx hr128 hal hbits hi hsib q0 x0
    cases T with
    | tip _ => simp [Path.route_succ, Path.bitsOn] at hbits
    | join b0 n0 tl tr =>
      cases L with
      | tip _ => exact hal.elim
      | join J La Lb =>
        cases v with
        | low _ _ => exact hal.elim
        | up val a a' =>
          rw [Path.route_succ, Path.bitsOn, Option.map_eq_some_iff] at hbits
          obtain ⟨⟨r', B'⟩, hbits', hrb⟩ := hbits
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrb
          set s := idx.testBit m with hs_def
          have hdiv_s : idx / 2 ^ m = 2 * i + s.toNat := by rw [Path.bit_div idx m, hi]
          have hsub_km : kk + (m + 1) - 1 = kk + m := by omega
          have hhal_sub : Alone h ctx (if s then tr else tl) (kk + m) (2 * i + s.toNat)
              (if s then Lb else La) (if s then a' else a) := by
            cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false,
              Bool.toNat_true, Nat.add_zero]
            · simpa only [hsub_km] using hal.2.2.2.2.1
            · simpa only [hsub_km] using hal.2.2.2.2.2
          have hpath_eq : (VT.up val a a').path (Path.route (m + 1) idx) =
              (((if s then a' else a).path (Path.route m idx)).1 ++ [(if s then a else a').val],
               ((if s then a' else a).path (Path.route m idx)).2) := by
            rw [Path.route_succ]; simp only [VT.path, ← hs_def]
          have hsib_split : Path.SibOk (fun k' cur => HT.sibling p t l.val (k' - kk) cur) kk m
              ((if s then a' else a).path (Path.route m idx)).1 B' ∧
              ∀ cur, agree b0 cur (if s then a else a').val = true →
                HT.sibling p t l.val m cur = (if s then a else a').val := by
            have hgood := hhal_sub.good
            have hnf := Path.node_fwd h ctx m (if s then tr else tl) (2 * i + s.toNat)
              (if s then a' else a) B' hgood hbits' hdiv_s
            have hsp := Path.sib_init hnf.1 hnf.2.1 (by rwa [hpath_eq] at hsib)
            refine ⟨hsp.1, fun cur hag => ?_⟩
            have := hsp.2 cur hag
            simpa only [Nat.add_sub_cancel_left] using this
          have hsub := ih (if s then tr else tl) (2 * i + s.toNat) (if s then Lb else La)
            (if s then a' else a) r' B' hr128 hhal_sub hbits' hdiv_s hsib_split.1
          have hq0_same : q0 = HT.parent l.val (HT.tree p l.val) idx (HT.shallow p l.val)
              ((if s then a' else a).path (Path.route m idx)).2 ((context p l.val xs).lv (HT.shallow p l.val + 1) idx) := by
            dsimp only [q0, kk, ctx]; rw [hpath_eq]
          have hsnoc := climb_snoc_gen stepQ nxt m 0 idx x0
          have hu_eq : climbV stepQ nxt m 0 idx x0 = (if s then a' else a).val := by
            simpa only [x0, ← hq0_same] using hsub.1
          have hag_s : agree b0 (if s then a' else a).val (if s then a else a').val = true := by
            rw [Path.val_side, Path.val_side]; exact Path.agree_side hal.1 s
          have hsib_m : HT.sibling p t l.val m (climbV stepQ nxt m 0 idx x0) = (if s then a else a').val := by
            rw [hu_eq]; exact hsib_split.2 _ hag_s
          have hor_m : orient ((idx / 2 ^ m).testBit 0)
              (climbV stepQ nxt m 0 idx x0)
              (HT.sibling p t l.val m (climbV stepQ nxt m 0 idx x0)) = (a.val, a'.val) := by
            have hbit0 : (idx / 2 ^ m).testBit 0 = s := by
              rw [hdiv_s, Nat.testBit_zero]; cases s <;> simp [Nat.add_mod]
            rw [hsib_m, hu_eq, hbit0]; cases s <;> rfl
          have hdiv_step : idx / 2 ^ m / 2 = i := by
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; exact hi
          have hqm_block : stepQ (0 + m) (idx / 2 ^ m) (climbV stepQ nxt m 0 idx x0) =
              HT.parent l.val (HT.tree p l.val) i (HT.shallow p l.val + (m + 1)) 0 (a.val, a'.val) := by
            dsimp only [stepQ]
            rw [Nat.zero_add, hdiv_step, hor_m, show HT.shallow p l.val + 1 + m = HT.shallow p l.val + (m + 1) by omega]
          have hqm_eq : asQuery (stepQ (0 + m) (idx / 2 ^ m) (climbV stepQ nxt m 0 idx x0)) =
              ctx.ask (kk + (m + 1)) i 0 a.val a'.val := by
            rw [hqm_block]; dsimp only [kk, ctx, context]
            rw [show HT.shallow p l.val + 1 + (m + 1) - 1 = HT.shallow p l.val + (m + 1) by omega]
          have hval_top : climbV stepQ nxt (m + 1) 0 idx x0 = val := by
            rw [hsnoc.1]
            change merkleNodeOf (h (asQuery _)) = val
            rw [hqm_eq]; exact hal.2.1.symm
          refine ⟨hval_top, fun b hb => ?_⟩
          rw [hsnoc.2, ← List.cons_append, List.mem_append] at hb
          rcases hb with hb | hb
          · dsimp only [x0] at hb; rw [hq0_same] at hb
            obtain ⟨k, salt, ab, hkm, hs128, rfl, hq_sub, hnode⟩ := hsub.2 b hb
            refine ⟨k, salt, ab, by omega, hs128, rfl, ?_, ?_⟩
            · simp only [Lt.qs, List.mem_append]; right; rw [hsub_km]
              cases hs : s <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false,
                Bool.toNat_true, Nat.add_zero] at hq_sub
              · exact Or.inl hq_sub
              · exact Or.inr hq_sub
            · rw [hnode]
              have hsub_k : m + 1 - k = (m - k) + 1 := by omega
              rw [hsub_k, dnAt]
              have hbit : (idx / 2 ^ k) / 2 ^ (m - k) % 2 = s.toNat := by
                rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show k + (m - k) = m by omega, hdiv_s]
                cases s <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] <;> omega
              cases hs : s <;> simp only [hs, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte] at hbit ⊢
              · rw [if_neg (by omega)]
              · rw [if_pos hbit]
          · simp only [List.mem_singleton] at hb
            subst hb
            refine ⟨m + 1, 0, (a.val, a'.val), le_rfl, by decide, ?_, ?_, ?_⟩
            · rw [hqm_block, hi]
            · rw [hqm_eq]; simp only [Lt.qs, List.mem_append, List.mem_map]
              left; exact ⟨(a.val, a'.val), hal.2.2.1, rfl⟩
            · rw [Nat.sub_self, dnAt]
              change merkleNodeOf (h (asQuery _)) = val
              rw [hqm_eq]; exact hal.2.1.symm

end

#print axioms srch_alone_pair
#print axioms alone_climb_spec

end ShrincsGolfCandidate.Match.Tapered.Comparison
