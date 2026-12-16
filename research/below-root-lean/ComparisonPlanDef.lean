import ComparisonBias

/-!
# Planted key definitions and pure table extractors (`ComparisonPlanDef.lean`)

Lightweight definitions module (importing only `ComparisonBias`, keeping RSS ~3.15 GiB):
- `FtsKey`, `HKey`, `HTab`, finiteness proofs, and rank `HKey.rk`
- Pure table extractors (`ftsNode`, `ftsArgs`, `ftsRoots`, `grpCoefsOf`, `chainInput`,
  `chainEnd`, `nonAbsEnds`, `absEnds`, `leafVal`, `leafList`, `sibLeaf0`, `sibLeafUp`,
  `srchStream`, `srchProg0`, `ctrStream`, `ctrProg0`)
- Dependency helpers (`ftsArgs_dep`, `grpCoefsOf_dep`, `leafList_dep`)
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.S2769
  (Tr Ctx VT Judge searchM fullU grpCalls grpCoefs nGrps coefsOf startOf)
open ShrincsGolfCandidate.S2795 (SKIP_K joinAns)
open ShrincsGolfCandidate.S2795.Scheme (searchSkipM)
open ShrincsGolfCandidate.S2795.Red (finite_bitVec256)

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 60000

/-! ### 1. Finite planted key types `FtsKey` and `HKey` -/

theorem width_le_ring (k : Nat) : width k ≤ RING_M := by
  unfold width
  split_ifs with h
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show k + 1 ≤ 11 by omega)) (by decide)
  · exact le_rfl

inductive FtsKey : Type
  | seed (p : Pos) (j : Fin ((RING_M + 1) / 2))
  | term (p : Pos) (i : Fin RING_M) (st : Fin 6)
  | bot  (p : Pos) (i : Fin RING_M)
  | inc  (p : Pos) (n : Fin 49) (i : Fin (width (49 - n.val))) (st : Fin 6)
  | mrg  (p : Pos) (n : Fin 49) (i : Fin (width (48 - n.val)))
  deriving DecidableEq

def FtsKey.site : FtsKey → Site
  | .seed p j      => ⟨p, 49, j.val, 4, 0⟩
  | .term p i st   => ⟨p, 49, i.val, 2, st.val⟩
  | .bot  p i      => ⟨p, 49, i.val, 3, 0⟩
  | .inc  p n i st => ⟨p, 49 - n.val, i.val, 1, st.val⟩
  | .mrg  p n i    => ⟨p, 48 - n.val, i.val, 0, 0⟩

theorem FtsKey.site_valid (k : FtsKey) : k.site.Valid := by
  cases k with
  | seed p j =>
    simp only [FtsKey.site, Site.Valid]
    have := j.isLt; unfold RING_M at *; omega
  | term p i st =>
    simp only [FtsKey.site, Site.Valid]
    exact ⟨by decide, i.isLt, by decide, st.isLt⟩
  | bot p i =>
    simp only [FtsKey.site, Site.Valid]
    exact ⟨by decide, i.isLt, by decide, by decide⟩
  | inc p n i st =>
    simp only [FtsKey.site, Site.Valid]
    exact ⟨by omega, lt_of_lt_of_le i.isLt (width_le_ring _), by decide, st.isLt⟩
  | mrg p n i =>
    simp only [FtsKey.site, Site.Valid]
    exact ⟨by omega, lt_of_lt_of_le i.isLt (width_le_ring _), by decide, by decide⟩

theorem FtsKey.site_inj : Function.Injective FtsKey.site := by
  intro a b h
  cases a with
  | seed p1 j1 =>
    cases b with
    | seed p2 j2 =>
      simp only [FtsKey.site, Site.mk.injEq] at h
      obtain ⟨rfl, _, hj, _, _⟩ := h
      rw [Fin.ext hj]
    | term _ _ _ | bot _ _ | inc _ _ _ _ | mrg _ _ _ =>
      simp only [FtsKey.site, Site.mk.injEq] at h; omega
  | term p1 i1 st1 =>
    cases b with
    | term p2 i2 st2 =>
      simp only [FtsKey.site, Site.mk.injEq] at h
      obtain ⟨rfl, _, hi, _, hst⟩ := h
      rw [Fin.ext hi, Fin.ext hst]
    | seed _ _ | bot _ _ | inc _ _ _ _ | mrg _ _ _ =>
      simp only [FtsKey.site, Site.mk.injEq] at h; omega
  | bot p1 i1 =>
    cases b with
    | bot p2 i2 =>
      simp only [FtsKey.site, Site.mk.injEq] at h
      obtain ⟨rfl, _, hi, _, _⟩ := h
      rw [Fin.ext hi]
    | seed _ _ | term _ _ _ | inc _ _ _ _ | mrg _ _ _ =>
      simp only [FtsKey.site, Site.mk.injEq] at h; omega
  | inc p1 n1 i1 st1 =>
    cases b with
    | inc p2 n2 i2 st2 =>
      simp only [FtsKey.site, Site.mk.injEq] at h
      obtain ⟨rfl, hn, hi, _, hst⟩ := h
      have hn' : n1 = n2 := Fin.ext (by have := n1.isLt; have := n2.isLt; omega)
      subst hn'
      rw [Fin.ext hi, Fin.ext hst]
    | seed _ _ | term _ _ _ | bot _ _ | mrg _ _ _ =>
      simp only [FtsKey.site, Site.mk.injEq] at h; omega
  | mrg p1 n1 i1 =>
    cases b with
    | mrg p2 n2 i2 =>
      simp only [FtsKey.site, Site.mk.injEq] at h
      obtain ⟨rfl, hn, hi, _, _⟩ := h
      have hn' : n1 = n2 := Fin.ext (by have := n1.isLt; have := n2.isLt; omega)
      subst hn'
      rw [Fin.ext hi]
    | seed _ _ | term _ _ _ | bot _ _ | inc _ _ _ _ =>
      simp only [FtsKey.site, Site.mk.injEq] at h; omega

def FtsKey.rk : FtsKey → Nat
  | .seed _ _      => 0
  | .term _ _ st   => 1 + st.val
  | .bot  _ _      => 7
  | .inc  _ n _ st => 8 + 7 * n.val + st.val
  | .mrg  _ n _    => 8 + 7 * n.val + 6

theorem FtsKey.rk_lt (k : FtsKey) : k.rk < 400 := by
  cases k with
  | seed _ _ => simp [FtsKey.rk]
  | term _ _ st => have := st.isLt; simp [FtsKey.rk]; omega
  | bot _ _ => simp [FtsKey.rk]
  | inc _ n _ st => have := n.isLt; have := st.isLt; simp [FtsKey.rk]; omega
  | mrg _ n _ => have := n.isLt; simp [FtsKey.rk]; omega

theorem finite_ftsKey : Finite FtsKey :=
  Finite.of_injective (β := Pos × Fin 50 × Fin RING_M × Fin 5 × Fin 6)
    (fun k =>
      have hv := k.site_valid
      have hv1 : k.site.layer ≤ 49 := hv.1
      have hv3 : k.site.op ≤ 4 := hv.2.2.1
      (k.site.pos, ⟨k.site.layer, by omega⟩, ⟨k.site.idx, hv.2.1⟩,
       ⟨k.site.op, by omega⟩, ⟨k.site.step, hv.2.2.2⟩))
    (fun a b h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply FtsKey.site_inj
      cases ha : a.site; cases hb : b.site
      rw [ha, hb] at h1 h2 h3 h4 h5
      dsimp only at h1 h2 h3 h4 h5
      subst h1 h2 h3 h4 h5; rfl)

inductive HKey : Type
  | fts   (k : FtsKey)
  | prf   (k : PrfKey)
  | chain (k : ChainKey)
  | leaf  (k : LeafIdx)
  | ctr   (p : Pos) (i : Fin (CR 0))
  | srch  (k : SrchKey)
  | root
  deriving DecidableEq

theorem finite_hKey : Finite HKey := by
  have := finite_ftsKey
  exact Finite.of_injective
    (β := FtsKey ⊕ PrfKey ⊕ ChainKey ⊕ LeafIdx ⊕ (Pos × Fin (CR 0)) ⊕ SrchKey ⊕ Unit)
    (fun
      | .fts k => .inl k
      | .prf k => .inr (.inl k)
      | .chain k => .inr (.inr (.inl k))
      | .leaf k => .inr (.inr (.inr (.inl k)))
      | .ctr p i => .inr (.inr (.inr (.inr (.inl (p, i)))))
      | .srch k => .inr (.inr (.inr (.inr (.inr (.inl k)))))
      | .root => .inr (.inr (.inr (.inr (.inr (.inr ()))))))
    (fun a b h => by cases a <;> cases b <;> cases h <;> rfl)

abbrev HTab := HKey → Answer

theorem finite_hTab : Finite HTab := by
  have := finite_hKey; have := finite_bitVec256; infer_instance

def HKey.rk : HKey → Nat
  | .fts k => k.rk
  | .prf _ => 0
  | .chain ⟨lf, ci, st⟩ =>
    if ci.val < L lf.1.val - 3 then 1000 + st.val else 1100 + st.val
  | .leaf _ => 1200
  | .ctr _ _ => 1300
  | .srch ⟨_, _, i⟩ => 2000 + i.val
  | .root => 2000 + srchCap 3

/-! ### 2. Pure table extractors (`c : HTab`) -/

def ftsRadix : FtsKey → Nat
  | .seed _ _ => 2 ^ 256
  | .term _ _ st => if st.val = 0 then guardRadix else chainRadix
  | .bot _ _ => chainRadix
  | .inc _ _ _ _ => chainRadix
  | .mrg _ n _ => if n.val = 48 then merkleRadix else chainRadix

def ftsNode (c : HTab) (k : FtsKey) : Node :=
  reduce (ftsRadix k) (c (.fts k))

def ftsSeedNode (c : HTab) (p : Pos) (i : Fin RING_M) : Node :=
  let y := c (.fts (.seed p ⟨i.val / 2, by have := i.isLt; unfold RING_M at *; omega⟩))
  (y.extractLsb' (128 * (i.val % 2)) 128).setWidth 129

def ftsArgs (seed : Seed) (c : HTab) : FtsKey → Node × Node
  | .seed _ _ => (seed.setWidth 129, 0)
  | .term p i ⟨0, _⟩ => (ftsSeedNode c p i, 0)
  | .term p i ⟨st + 1, _⟩ => (ftsNode c (.term p i ⟨st, by omega⟩), 0)
  | .bot p i => (ftsNode c (.term p i ⟨5, by decide⟩), 0)
  | .inc p ⟨0, _⟩ i ⟨0, _⟩ =>
    (ftsNode c (.bot p ⟨i.val, lt_of_lt_of_le i.isLt (width_le_ring _)⟩), 0)
  | .inc p ⟨n + 1, _⟩ i ⟨0, _⟩ =>
    have hi : i.val < width (48 - n) := by
      have h1 := i.isLt
      have h2 : 49 - (n + 1) = 48 - n := by omega
      exact h2 ▸ h1
    (ftsNode c (.mrg p ⟨n, by omega⟩ ⟨i.val, hi⟩), 0)
  | .inc p n i ⟨st + 1, _⟩ =>
    (ftsNode c (.inc p n i ⟨st, by omega⟩), 0)
  | .mrg p n i =>
    have hfl : child (48 - n.val) i.val false < width (49 - n.val) := by
      rw [show 49 - n.val = (48 - n.val) + 1 by omega]; exact child_lt i.isLt false
    have htr : child (48 - n.val) i.val true < width (49 - n.val) := by
      rw [show 49 - n.val = (48 - n.val) + 1 by omega]; exact child_lt i.isLt true
    (ftsNode c (.inc p n ⟨_, hfl⟩ ⟨5, by decide⟩),
     ftsNode c (.inc p n ⟨_, htr⟩ ⟨5, by decide⟩))

def ftsRoots (c : HTab) (p : Pos) : Node × Node :=
  (ftsNode c (.mrg p ⟨48, by decide⟩ ⟨0, by decide⟩),
   ftsNode c (.mrg p ⟨48, by decide⟩ ⟨1, by decide⟩))

def grpCoefsOf (c : HTab) (g : GrpIdx) : List Nat :=
  coefsOf (grpCoefs g.1.val g.2.2.val)
    (joinAns (List.ofFn fun k : Fin (grpCalls g.1.val g.2.2.val) => c (.prf ⟨g, k⟩)))

def leafGrp (lf : LeafIdx) : GrpIdx :=
  ⟨lf.1, lf.2.1, ⟨lf.2.2.val / 12, by
    have h1 := lf.2.2.isLt
    have h2 := htN_eq_N lf.1
    unfold nGrps; omega⟩⟩

def chainInput (c : HTab) (lf : LeafIdx) (ci : Fin (L lf.1.val)) (st : Fin (w lf.1.val - 1)) : Node :=
  match st with
  | ⟨0, _⟩ => startOf (grpCoefsOf c (leafGrp lf)) lf.2.2.val ci.val
  | ⟨s + 1, _⟩ => reduce chainRadix (c (.chain ⟨lf, ci, ⟨s, by omega⟩⟩))

def chainEnd (c : HTab) (lf : LeafIdx) (ci : Fin (L lf.1.val)) : Node :=
  reduce chainRadix (c (.chain ⟨lf, ci, ⟨w lf.1.val - 2, by have := w_ge_2 lf.1; omega⟩⟩))

def nonAbsEnds (c : HTab) (lf : LeafIdx) : List Node :=
  List.ofFn fun i : Fin (L lf.1.val - 3) =>
    chainEnd c lf ⟨i.val, by have := i.isLt; omega⟩

def absEnds (c : HTab) (lf : LeafIdx) : List Node :=
  List.ofFn fun i : Fin 3 =>
    chainEnd c lf ⟨L lf.1.val - 3 + i.val, by have := L_ge_3 lf.1; have := i.isLt; omega⟩

def leafVal (c : HTab) (lf : LeafIdx) : Node :=
  reduce merkleRadix (c (.leaf lf))

def leafList (c : HTab) (l : Fin 4) (tr : Fin (treeCount l.val)) : List Node :=
  List.ofFn fun i : Fin (N l.val) => leafVal c ⟨l, tr, i⟩

def sibLeaf0 (c : HTab) (p : Pos) : Node :=
  let tr : Fin (treeCount 0) := ⟨HT.tree p 0, tree_lt_treeCount p ⟨0, by decide⟩⟩
  let idx : Fin (N 0) := ⟨HT.leaf p 0 ^^^ 1, xor_one_lt_N ⟨0, by decide⟩ (leaf_lt_N p ⟨0, by decide⟩)⟩
  leafVal c ⟨⟨0, by decide⟩, tr, idx⟩

def sibLeafUp (c : HTab) (l : Fin 4) (hl : l.val < 3) (tr : Fin (treeCount l.val)) : Node :=
  let l1 : Fin 4 := ⟨l.val + 1, by omega⟩
  have htc : treeCount l.val = treeCount l1.val * N l1.val := treeCount_succ l.val hl
  let tr1 : Fin (treeCount l1.val) := ⟨tr.val / N l1.val, by
    rw [Nat.div_lt_iff_lt_mul (N_pos l1), ← htc]; exact tr.isLt⟩
  let idx1 : Fin (N l1.val) := ⟨(tr.val % N l1.val) ^^^ 1, xor_one_lt_N l1 (Nat.mod_lt _ (N_pos l1))⟩
  leafVal c ⟨l1, tr1, idx1⟩

def srchStream (c : HTab) (l : Fin 4) (tr : Fin (treeCount l.val)) (i : Nat) : Answer :=
  if h : i < srchCap l.val then c (.srch ⟨l, tr, ⟨i, h⟩⟩) else 0

def srchProg0 (c : HTab) (l : Fin 4) (tr : Fin (treeCount l.val)) :
    OracleComp HashSpec (Option (VT × VT)) :=
  let p := posOf l tr ⟨0, N_pos l⟩
  let ctx := context p l.val (leafList c l tr)
  if l.val < 3 then
    fullU (up ctx p l.val) (judge (l.val + 1) 0) (treeShape l.val) (ht l.val)
  else
    searchM ctx (treeShape 3) (ht 3)

def ctrStream (c : HTab) (p : Pos) (i : Nat) : Answer :=
  if h : i < CR 0 then c (.ctr p ⟨i, h⟩) else 0

def ctrProg0 (c : HTab) (p : Pos) : OracleComp HashSpec (Option (Nat × List Nat)) :=
  searchSkipM (fun ctr => asQuery (HT.wordBlock p 0 ctr (ftsRoots c p)))
    (hit 0 0) (HT.validDigits 0) (CR 0) 0 SKIP_K

/-! ### 3. Dependency helpers -/

theorem ftsArgs_dep (seed : Seed) (c c' : HTab) (k : FtsKey)
    (h : ∀ j, HKey.rk j < k.rk → c j = c' j) :
    ftsArgs seed c k = ftsArgs seed c' k := by
  cases k with
  | seed p j => rfl
  | term p i st =>
    cases st with
    | mk s hs =>
      cases s with
      | zero =>
        simp only [ftsArgs, ftsSeedNode]
        rw [h (.fts (.seed p _)) (by simp [HKey.rk, FtsKey.rk])]
      | succ s =>
        simp only [ftsArgs, ftsNode]
        rw [h (.fts (.term p i ⟨s, by omega⟩)) (by simp [HKey.rk, FtsKey.rk])]
  | bot p i =>
    simp only [ftsArgs, ftsNode]
    rw [h (.fts (.term p i ⟨5, by decide⟩)) (by simp [HKey.rk, FtsKey.rk])]
  | inc p n i st =>
    cases st with
    | mk s hs =>
      cases s with
      | zero =>
        cases n with
        | mk nv hnv =>
          cases nv with
          | zero =>
            simp only [ftsArgs, ftsNode]
            rw [h (.fts (.bot p _)) (by simp [HKey.rk, FtsKey.rk])]
          | succ nv =>
            simp only [ftsArgs, ftsNode]
            rw [h (.fts (.mrg p ⟨nv, by omega⟩ _)) (by simp [HKey.rk, FtsKey.rk]; omega)]
      | succ s =>
        simp only [ftsArgs, ftsNode]
        rw [h (.fts (.inc p n i ⟨s, by omega⟩)) (by simp [HKey.rk, FtsKey.rk])]
  | mrg p n i =>
    simp only [ftsArgs, ftsNode]
    rw [h (.fts (.inc p n _ ⟨5, by decide⟩)) (by simp [HKey.rk, FtsKey.rk]),
        h (.fts (.inc p n _ ⟨5, by decide⟩)) (by simp [HKey.rk, FtsKey.rk])]

theorem grpCoefsOf_dep (c c' : HTab) (g : GrpIdx)
    (h : ∀ k : Fin (grpCalls g.1.val g.2.2.val), c (.prf ⟨g, k⟩) = c' (.prf ⟨g, k⟩)) :
    grpCoefsOf c g = grpCoefsOf c' g := by
  unfold grpCoefsOf
  congr 2; exact congrArg List.ofFn (funext h)

theorem leafList_dep (c c' : HTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (h : ∀ i : Fin (N l.val), c (.leaf ⟨l, tr, i⟩) = c' (.leaf ⟨l, tr, i⟩)) :
    leafList c l tr = leafList c' l tr := by
  unfold leafList leafVal
  congr 1; funext i; rw [h i]

#print axioms FtsKey.site_valid
#print axioms FtsKey.site_inj
#print axioms finite_hKey
#print axioms ftsArgs_dep

end ShrincsGolfCandidate.Match.Tapered.Comparison
