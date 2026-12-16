import ComparisonEvalFts
import RingWindows

/-!
# FTS Exposure, Layer-0 Density Exclusion, and Deterministic FTS Binding (`ComparisonFtsBind.lean`)

Lightweight module (imports only `ComparisonEvalFts` and `RingWindows`, RSS ~3.2 GiB).
Defines:
- `qAsked`: ordered list of queries made by an `OracleComp HashSpec` program
- `denseFts`: identical to `ZeroMerge.dense` (`∃ p b, 69 ≤ |filter (hit p b) sd.dedup|`)
- `KeyExposedFts`, `OutExposedFts`, `SeedHalfExposed`, and monotonicity in `sd`
- `fts_layer0_both_hidden`: when `¬ denseFts sd` and `¬ KeyExposedFts sd (.mrg p ⟨48,_⟩ i)`,
  BOTH layer-1 children are NOT `OutExposedFts sd`
- `ftsLoc`, `FtsEarlyHit`, `FtsCollHit`
- `fts_binding`: if `ftsVerifyM` reaches `ftsRoots c d.1` without `FtsEarlyHit` or `FtsCollHit`,
  then `f = packFts (ftsSignOf c d.route)` AND `covL sd d`!
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure
  (histAt onPath cut known knownRev covered covL histAt_mono cut_mono path_mono
   knownRev_mono covered_mono covL_mono known_step width_le index_lt known_lt
   prefix_parent child_ring Spread.sites Spread.mem_sites Spread.terminal Spread.back Spread.step)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] wire ftsVerifyRoundsM walk Route.ofRank Route.index Route.sibling known

/-! ### 1. Query trace `qAsked` -/

def qAsked {α : Type} (h : Hash) : OracleComp HashSpec α → List Query
  | .pure _ => []
  | .queryBind q k => q :: qAsked h (k (h q))

@[simp] theorem qAsked_pure {α : Type} (h : Hash) (a : α) :
    qAsked h (pure a : OracleComp HashSpec α) = [] := rfl

theorem qAsked_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (g : α → OracleComp HashSpec β) :
    qAsked h (p >>= g) = qAsked h p ++ qAsked h (g (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q :: qAsked h (k (h q) >>= g) = q :: (qAsked h (k (h q)) ++ qAsked h (g (evalWithAnswerFn h (k (h q)))))
    rw [ih (h q)]

@[simp] theorem qAsked_ask (h : Hash) (b : Block) :
    qAsked h (ask b) = [asQuery b] := rfl

theorem qAsked_walk_first (h : Hash) (s : Site) {k : Nat} (hk : 0 < k) (st : Nat) (x : Node) :
    asQuery (chainStep s st x) ∈ qAsked h (walk ask s k st x) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [walk, qAsked_bind, qAsked_ask]
    exact List.mem_cons_self

/-! ### 2. `denseFts` (definitionally matching `ZeroMerge.dense`) and Layer-0 Exclusion -/

def ftsHit (p : Pos) (b : Bool) (x : Digest) : Prop :=
  x.1 = p ∧ x.2.val.testBit 0 = b

instance (p : Pos) (b : Bool) (x : Digest) : Decidable (ftsHit p b x) :=
  inferInstanceAs (Decidable (x.1 = p ∧ x.2.val.testBit 0 = b))

def denseFts (sd : List Digest) : Prop :=
  ∃ z : Pos × Bool,
    69 ≤ (sd.dedup.filter (fun x : Digest => decide (ftsHit z.1 z.2 x))).length

theorem denseFts_mono {xs ys : List Digest} (h : ∀ g ∈ xs, g ∈ ys) (hd : denseFts xs) :
    denseFts ys := by
  classical
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, ?_⟩
  let f : Digest → Bool := fun g => decide (ftsHit z.1 z.2 g)
  have hi : (xs.dedup.filter f).toFinset ⊆ (ys.dedup.filter f).toFinset := by
    intro g hg
    obtain ⟨hm, hh⟩ := List.mem_filter.mp (List.mem_toFinset.mp hg)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_dedup.mpr (h g (List.mem_dedup.mp hm)), hh⟩)
  have hc := Finset.card_le_card hi
  rw [List.toFinset_card_of_nodup ((List.nodup_dedup xs).filter f),
      List.toFinset_card_of_nodup ((List.nodup_dedup ys).filter f)] at hc
  exact hz.trans hc

private theorem known_mono_aux {S T : Set Route} (h : S ⊆ T) {l i : Nat} :
    known S l i → known T l i := by
  unfold known; exact knownRev_mono h _ _

private theorem next_absent_aux {S : Set Route} {i v : Nat} (hi : i < 10)
    (hn : ¬ onPath S i v) (b : Bool) : ¬ onPath S (i + 1) (child i v b) := by
  rintro ⟨g, hg, he⟩
  rw [Route.index] at he
  have h := prefix_parent hi g (g.branch i)
  rw [he, child, if_pos hi] at h
  exact hn ⟨g, hg, by cases b <;> simp at h <;> omega⟩

private theorem virtual_step_aux {S : Set Route} {i v : Nat} (hi : i < 10)
    (h : known S i v ∧ ¬ onPath S i v) (b : Bool) :
    known S (i + 1) (child i v b) ∧ ¬ onPath S (i + 1) (child i v b) := by
  refine ⟨?_, next_absent_aux hi h.2 b⟩
  rcases (((known_step (by omega)).mp h.1).resolve_left h.2).2 b with hk | ⟨g, hg, he, _⟩
  · exact hk
  · have hh := prefix_parent hi g (!g.branch i)
    unfold Route.sibling at he
    rw [he, child, if_pos hi] at hh
    exact False.elim (h.2 ⟨g, hg, by cases b <;> simp at hh <;> omega⟩)

private theorem expand_aux {S : Set Route} {i v : Nat} (hi : i ≤ 10)
    (h : known S i v ∧ ¬ onPath S i v) :
    ∀ j < 2 ^ (10 - i), known S 10 (v * 2 ^ (10 - i) + j) := by
  induction hi using Nat.decreasingInduction generalizing v with
  | self =>
    intro j hj
    simp only [Nat.sub_self, pow_zero] at hj ⊢
    simpa [show j = 0 by omega] using h.1
  | of_succ i hi ih =>
    intro j hj
    rw [show 10 - i = 10 - (i + 1) + 1 by omega, pow_succ] at hj ⊢
    by_cases hc : j < 2 ^ (10 - (i + 1))
    · have e := ih (virtual_step_aux hi h false) j hc
      rw [child, if_pos hi, Bool.toNat_false, Nat.add_zero] at e
      convert e using 1; ring
    · have e := ih (virtual_step_aux hi h true) (j - 2 ^ (10 - (i + 1))) (by omega)
      rw [child, if_pos hi, Bool.toNat_true, add_mul, one_mul] at e
      rw [show 2 * v * 2 ^ (10 - (i + 1)) = v * (2 ^ (10 - (i + 1)) * 2) by ring] at e
      rwa [add_assoc, Nat.add_sub_of_le (by omega)] at e

private theorem known_edge_aux {S : Set Route} {i v : Nat} (hi : i < 49)
    (h : known S i v) (b : Bool) :
    known S (i + 1) (child i v b) ∨ cut S i (child i v b) 0 := by
  rcases (known_step hi).mp h with ⟨g, hg, rfl⟩ | h
  · by_cases hb : b = g.branch i
    · rw [hb, ← Route.index]
      left
      by_cases he : i + 1 = 49
      · rw [he, known, Nat.sub_self, knownRev]
        exact ⟨g, hg, congrArg g.index he.symm⟩
      · exact (known_step (by omega)).mpr (.inl ⟨g, hg, rfl⟩)
    · have hn : b = !g.branch i := by cases b <;> cases he : g.branch i <;> simp [he] at hb ⊢
      exact Or.inr ⟨g, hg, by rw [hn, Route.sibling], Fin.zero_le _⟩
  · exact h.2 b

private abbrev DescLeaf := Fin 512 × Bool × Bool

private def descIdx (a : Nat) (x : DescLeaf) : Nat :=
  child 11 (child 10 (a * 512 + x.1.val) x.2.1) x.2.2

private theorem descIdx_form (v : Nat) (x y : Bool) :
    child 11 (child 10 v x) y = (v + x.toNat * 1102 + y.toNat * 551) % 2203 := by
  rw [child, child, if_neg (by decide), if_neg (by decide)]
  rw [show X 10 = 1102 by decide, show X 11 = 551 by decide]
  exact Nat.mod_add_mod _ _ _

private theorem descIdx_inj (a : Nat) : Function.Injective (descIdx a) := by
  rintro ⟨i, x, y⟩ ⟨j, u, v⟩ h
  simp only [descIdx, descIdx_form] at h
  have hval : i.val = j.val ∧ x.toNat = u.toNat ∧ y.toNat = v.toNat := by
    have hx : x.toNat ≤ 1 := by cases x <;> decide
    have hy : y.toNat ≤ 1 := by cases y <;> decide
    have hu : u.toNat ≤ 1 := by cases u <;> decide
    have hv : v.toNat ≤ 1 := by cases v <;> decide
    have aux : i.val + x.toNat * 1102 + y.toNat * 551 = j.val + u.toNat * 1102 + v.toNat * 551 := by omega
    omega
  obtain ⟨h1, h2, h3⟩ := hval
  have hx : x = u := by cases x <;> cases u <;> simp_all only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have hy : y = v := by cases y <;> cases v <;> simp_all only [Bool.toNat_false, Bool.toNat_true] <;> omega
  rw [Fin.ext h1, hx, hy]

private theorem twelve_cap_aux {S : Set Route} (B : Finset Route)
    (hs : ∀ g ∈ S, g ∈ B) (hb : B.card ≤ 68) : (Spread.sites S 12).card ≤ 1818 := by
  have h45 : (Spread.sites S 45).card ≤ 340 := by
    have ht := Spread.terminal B hs
    have h45 := Spread.back B hs (by decide : 10 ≤ 45) (by decide)
    have h46 := Spread.back B hs (by decide : 10 ≤ 46) (by decide)
    have h47 := Spread.back B hs (by decide : 10 ≤ 47) (by decide)
    have h48 := Spread.back B hs (by decide : 10 ≤ 48) (by decide)
    norm_num at h45 h46 h47 h48
    omega
  have h34 : (Spread.sites S 34).card ≤ 833 :=
    Spread.step B hs (d := 9) (j := 2) (by decide) (by decide) rfl hb h45 (by decide)
  have h23 : (Spread.sites S 23).card ≤ 1214 :=
    Spread.step B hs (d := 10) (j := 1) (by decide) (by decide) rfl hb h34 (by decide)
  exact Spread.step B hs (d := 10) (j := 1) (by decide) (by decide) rfl hb h23 (by decide)

private theorem sixty_nine_of_virtual_layer1 {S : Set Route} (B : Finset Route)
    (hs : ∀ g ∈ S, g ∈ B) {v : Nat} (hk : known S 1 v) (hn : ¬ onPath S 1 v) :
    69 ≤ B.card := by
  classical
  have hr := expand_aux (by decide : 1 ≤ 10) ⟨hk, hn⟩
  have hsub : Finset.univ.image (descIdx v) ⊆
      (Spread.sites S 12 ∪ (B.image fun g => g.sibling 11) ∪
       ((B ×ˢ (Finset.univ : Finset Bool)).image fun x => child 11 (x.1.sibling 10) x.2)) := by
    intro y hy
    obtain ⟨⟨j, b, c⟩, _, rfl⟩ := Finset.mem_image.mp hy
    simp only [descIdx, Finset.mem_union]
    rcases known_edge_aux (by decide : 10 < 49) (hr j.val j.isLt) b with h | ⟨g, hg, he, _⟩
    · left
      rcases known_edge_aux (by decide : 11 < 49) h c with h' | ⟨g, hg, he, _⟩
      · exact Or.inl (Spread.mem_sites.mpr h')
      · exact Or.inr (Finset.mem_image.mpr ⟨g, hs _ hg, he⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨(g, c), Finset.mem_product.mpr
        ⟨hs _ hg, Finset.mem_univ _⟩, congrArg (fun a => child 11 a c) he⟩)
  by_contra! hb
  have he := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le ..).trans
      (Nat.add_le_add ((Finset.card_union_le ..).trans
        (Nat.add_le_add (twelve_cap_aux B hs (by omega)) Finset.card_image_le)) Finset.card_image_le))
  rw [Finset.card_image_of_injective _ (descIdx_inj _), Finset.card_univ, Finset.card_product,
      Finset.card_univ, Fintype.card_bool] at he
  rw [show Fintype.card DescLeaf = 2048 by simp [DescLeaf]] at he
  omega

/-! ### 3. FTS Exposure Predicates -/

def KeyExposedFts (sd : List Digest) : FtsKey → Prop
  | .seed _ _ => False
  | .term p i st =>
      ∃ r ∈ histAt sd p, r.index 49 = i.val ∧ 6 - (r.depth 49).val ≤ st.val
  | .bot p i => onPath (histAt sd p) 49 i.val
  | .inc p n i st =>
      known (histAt sd p) (49 - n.val) i.val ∨
      cut (histAt sd p) (48 - n.val) i.val ⟨6 - st.val, by have := st.isLt; omega⟩
  | .mrg p n i => known (histAt sd p) (48 - n.val) i.val

def SeedHalfExposed (sd : List Digest) (p : Pos) (i : Fin RING_M) : Prop :=
  ∃ r ∈ histAt sd p, r.index 49 = i.val ∧ (r.depth 49).val = 6

def OutExposedFts (sd : List Digest) : FtsKey → Prop
  | .seed _ _ => False
  | .term p i st =>
      ∃ r ∈ histAt sd p, r.index 49 = i.val ∧ 6 - (r.depth 49).val ≤ st.val + 1
  | .bot p i =>
      known (histAt sd p) 49 i.val ∨ cut (histAt sd p) 48 i.val ⟨6, by decide⟩
  | .inc p n i st =>
      known (histAt sd p) (49 - n.val) i.val ∨
      cut (histAt sd p) (48 - n.val) i.val ⟨5 - st.val, by have := st.isLt; omega⟩
  | .mrg p n i =>
      if n.val = 48 then (histAt sd p).Nonempty
      else known (histAt sd p) (48 - n.val) i.val ∨
           cut (histAt sd p) (47 - n.val) i.val ⟨6, by decide⟩

theorem KeyExposedFts_mono {a b : List Digest} (h : ∀ d ∈ a, d ∈ b) {k : FtsKey} :
    KeyExposedFts a k → KeyExposedFts b k := by
  cases k with
  | seed _ _ => exact id
  | term p i st =>
    rintro ⟨r, hr, hi, hd⟩; exact ⟨r, histAt_mono h p hr, hi, hd⟩
  | bot p i => exact path_mono (histAt_mono h p)
  | inc p n i st =>
    intro hk; exact hk.imp (known_mono_aux (histAt_mono h p)) (cut_mono (histAt_mono h p))
  | mrg p n i => exact known_mono_aux (histAt_mono h p)

theorem SeedHalfExposed_mono {a b : List Digest} (h : ∀ d ∈ a, d ∈ b) {p : Pos} {i : Fin RING_M} :
    SeedHalfExposed a p i → SeedHalfExposed b p i := by
  rintro ⟨r, hr, hi, hd⟩; exact ⟨r, histAt_mono h p hr, hi, hd⟩

theorem OutExposedFts_mono {a b : List Digest} (h : ∀ d ∈ a, d ∈ b) {k : FtsKey} :
    OutExposedFts a k → OutExposedFts b k := by
  cases k with
  | seed _ _ => exact id
  | term p i st =>
    rintro ⟨r, hr, hi, hd⟩; exact ⟨r, histAt_mono h p hr, hi, hd⟩
  | bot p i =>
    intro hk; exact hk.imp (known_mono_aux (histAt_mono h p)) (cut_mono (histAt_mono h p))
  | inc p n i st =>
    intro hk; exact hk.imp (known_mono_aux (histAt_mono h p)) (cut_mono (histAt_mono h p))
  | mrg p n i =>
    simp only [OutExposedFts]
    split_ifs
    · rintro ⟨r, hr⟩; exact ⟨r, histAt_mono h p hr⟩
    · intro hk; exact hk.imp (known_mono_aux (histAt_mono h p)) (cut_mono (histAt_mono h p))

theorem known_nonempty {S : Set Route} {l i : Nat} (h : known S l i) : S.Nonempty := by
  have aux : ∀ k j, knownRev S k j → S.Nonempty := by
    intro k
    induction k with
    | zero => rintro j ⟨r, hr, _⟩; exact ⟨r, hr⟩
    | succ k ih =>
      rintro j (⟨r, hr, _⟩ | ⟨_, hb⟩)
      · exact ⟨r, hr⟩
      · rcases hb false with hk | ⟨r, hr, _, _⟩
        · exact ih _ hk
        · exact ⟨r, hr⟩
  unfold known at h
  exact aux _ _ h

theorem keyExposed_imp_outExposed {sd : List Digest} {k : FtsKey}
    (hk : KeyExposedFts sd k) : OutExposedFts sd k := by
  cases k with
  | seed _ _ => exact hk
  | term p i st =>
    obtain ⟨r, hr, hi, hd⟩ := hk
    exact ⟨r, hr, hi, by omega⟩
  | bot p i =>
    left; unfold known; exact hk
  | inc p n i st =>
    rcases hk with h | ⟨r, hr, hs, hd⟩
    · exact Or.inl h
    · refine Or.inr ⟨r, hr, hs, Fin.le_def.2 ?_⟩
      have hd' : 6 - st.val ≤ (r.depth (48 - n.val)).val := Fin.le_def.1 hd
      dsimp only; omega
  | mrg p n i =>
    simp only [OutExposedFts]
    split_ifs
    · exact known_nonempty hk
    · exact Or.inl hk

/-- When `¬ denseFts sd` and a layer-0 merge `(p, 0, i)` is NOT key-exposed,
NEITHER of its two layer-1 children is output-exposed. -/
theorem fts_layer0_both_hidden (sd : List Digest) (hd : ¬ denseFts sd)
    (p : Pos) (i : Fin (width 0)) (hn : ¬ KeyExposedFts sd (.mrg p ⟨48, by decide⟩ i)) (b : Bool) :
    ¬ OutExposedFts sd (.inc p ⟨48, by decide⟩ ⟨child 0 i.val b, child_lt i.isLt b⟩ ⟨5, by decide⟩) := by
  let _ : DecidableEq Route := Classical.typeDecidableEq Route
  have hnot_known : ¬ known (histAt sd p) 0 i.val := hn
  have hnot_path : ¬ onPath (histAt sd p) 0 i.val := fun hp =>
    hnot_known ((known_step (by decide : 0 < 49)).mpr (.inl hp))
  rintro (hk | ⟨r, hr, hs, _⟩)
  · have hk1 : known (histAt sd p) 1 (child 0 i.val b) := hk
    have hnot_p1 : ¬ onPath (histAt sd p) 1 (child 0 i.val b) :=
      next_absent_aux (by decide : 0 < 10) hnot_path b
    let tr : List Digest := sd.dedup.filter (fun d : Digest => decide (d.1 = p))
    let B : Finset Route := (tr.map Digest.route).toFinset
    have hinc : ∀ g ∈ histAt sd p, g ∈ B := by
      rintro g ⟨c, hc, rfl⟩
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨(p, c), List.mem_filter.mpr ⟨List.mem_dedup.mpr hc, decide_eq_true rfl⟩, rfl⟩)
    have h69 : 69 ≤ B.card := sixty_nine_of_virtual_layer1 B hinc hk1 hnot_p1
    have htr_len : 69 ≤ tr.length := by
      refine h69.trans ((List.toFinset_card_le (tr.map Digest.route)).trans ?_)
      rw [List.length_map]
    let rb : Bool := decide (i.val = 1)
    have hhi : i.val < 2 := i.isLt
    have hrb : rb.toNat = i.val := by
      unfold rb; by_cases h1 : i.val = 1
      · simp [h1]
      · simp [h1]; omega
    have hall : ∀ g ∈ tr, ftsHit p (!rb) g := by
      intro g hg
      obtain ⟨hmem, hp⟩ := List.mem_filter.mp hg
      have hgp : g.1 = p := of_decide_eq_true hp
      refine ⟨hgp, ?_⟩
      have hne : g.route.root ≠ rb := by
        intro heq
        apply hnot_path
        refine ⟨g.route, ⟨g.2, ?_, ?_⟩, ?_⟩
        · rw [← hgp]; exact List.mem_dedup.mp hmem
        · rw [← hgp]; rfl
        · unfold Route.index; rw [heq, hrb]
      have hbit : g.2.val.testBit 0 = g.route.root := by
        unfold Digest.route Route.ofRank; rfl
      rw [hbit]
      cases hgr : g.route.root <;> cases hrb' : rb <;> simp [hgr, hrb'] at hne ⊢
    apply hd
    refine ⟨(p, !rb), ?_⟩
    have hfilt : tr.filter (fun x => decide (ftsHit p (!rb) x)) = tr :=
      List.filter_eq_self.mpr fun g hg => decide_eq_true (hall g hg)
    have hsub : tr.Sublist sd.dedup := List.filter_sublist
    have hlen := (List.Sublist.filter (fun x => decide (ftsHit p (!rb) x)) hsub).length_le
    rw [hfilt] at hlen
    exact htr_len.trans hlen
  · have hh := prefix_parent (by decide : 0 < 10) r (!r.branch 0)
    unfold Route.sibling at hs
    dsimp only at hs
    rw [hs, child, if_pos (by decide : 0 < 10)] at hh
    exact hnot_path ⟨r, hr, by cases b <;> simp at hh <;> omega⟩

/-- Every unexposed FTS key has an unexposed parent (either `seed`, a seed half, or an unexposed `OutExposedFts` key). -/
def FtsParentHidden (sd : List Digest) : FtsKey → Prop
  | .seed _ _ => True
  | .term p i ⟨0, _⟩ => ¬ SeedHalfExposed sd p i
  | .term p i ⟨s + 1, hs⟩ => ¬ OutExposedFts sd (.term p i ⟨s, by omega⟩)
  | .bot p i => ¬ OutExposedFts sd (.term p i ⟨5, by decide⟩)
  | .inc p n i ⟨s + 1, hs⟩ => ¬ OutExposedFts sd (.inc p n i ⟨s, by omega⟩)
  | .inc p ⟨0, _⟩ i ⟨0, _⟩ =>
      ¬ OutExposedFts sd (.bot p ⟨i.val, lt_of_lt_of_le i.isLt (width_le_ring _)⟩)
  | .inc p ⟨m + 1, hm⟩ i ⟨0, _⟩ =>
      ¬ OutExposedFts sd (.mrg p ⟨m, by omega⟩ ⟨i.val, by
        have hi := i.isLt
        have h : 49 - (m + 1) = 48 - m := by omega
        exact h ▸ hi⟩)
  | .mrg p n i =>
      ∃ b : Bool, ¬ OutExposedFts sd
        (.inc p n ⟨child (48 - n.val) i.val b, by
          have h := child_lt i.isLt b
          have h1 : 48 - n.val + 1 = 49 - n.val := by have := n.isLt; omega
          exact h1 ▸ h⟩ ⟨5, by decide⟩)

theorem fts_unexposed_parent (sd : List Digest) {k : FtsKey} (hn : ¬ KeyExposedFts sd k) :
    FtsParentHidden sd k := by
  cases k with
  | seed _ _ => trivial
  | term p i st =>
    rcases st with ⟨st, hst⟩
    cases st with
    | zero =>
      rintro ⟨r, hr, hi, hd⟩
      exact hn ⟨r, hr, hi, by omega⟩
    | succ s =>
      rintro ⟨r, hr, hi, hd⟩
      exact hn ⟨r, hr, hi, by omega⟩
  | bot p i =>
    rintro ⟨r, hr, hi, _⟩
    exact hn ⟨r, hr, hi⟩
  | inc p n i st =>
    rcases st with ⟨st, hst⟩
    cases st with
    | zero =>
      rcases n with ⟨nv, hnv⟩
      cases nv with
      | zero =>
        rintro (hk | hc)
        · exact hn (.inl hk)
        · exact hn (.inr hc)
      | succ m =>
        simp only [FtsParentHidden, OutExposedFts, if_neg (show m ≠ 48 by omega)]
        rintro (hk | hc)
        · exact hn (.inl (by simpa only [show 49 - (m + 1) = 48 - m by omega] using hk))
        · exact hn (.inr (by simpa only [show 48 - (m + 1) = 47 - m by omega] using hc))
    | succ s =>
      rintro (hk | ⟨r, hr, hs, hd⟩)
      · exact hn (.inl hk)
      · refine hn (.inr ⟨r, hr, hs, Fin.le_def.2 ?_⟩)
        have hd' : 5 - s ≤ (r.depth (48 - n.val)).val := Fin.le_def.1 hd
        dsimp only; omega
  | mrg p n i =>
    dsimp only [FtsParentHidden]
    by_contra! hall
    apply hn
    have hlt : 48 - n.val < 49 := by have := n.isLt; omega
    refine (known_step hlt).mpr (.inr ⟨i.isLt, fun b => ?_⟩)
    have hb := hall b
    simp only [OutExposedFts] at hb
    have h1 : 48 - n.val + 1 = 49 - n.val := by have := n.isLt; omega
    rwa [h1]

/-! ### 4. FTS Bad Events and Deterministic Binding -/

def ftsLoc (seed : Seed) (c : HTab) (k : FtsKey) : Query :=
  asQuery (wire k.site (ftsArgs seed c k).1 (ftsArgs seed c k).2)

def FtsEarlyHit (seed : Seed) (c : HTab) (sd : List Digest) (q : Query) : Prop :=
  ∃ k : FtsKey, ¬ KeyExposedFts sd k ∧ q = ftsLoc seed c k

def FtsCollHit (seed : Seed) (c : HTab) (h : Hash) (q : Query) : Prop :=
  ∃ k : FtsKey, k.site.op ≤ 3 ∧ ∃ a b : Node,
    q = asQuery (wire k.site a b) ∧ q ≠ ftsLoc seed c k ∧
    reduce (ftsRadix k) (h q) = ftsNode c k

private theorem fts_step_back {seed : Seed} {c : HTab} {h : Hash}
    {k : FtsKey} (hop : k.site.op ≤ 3) {a b : Node}
    (hnc : ¬ FtsCollHit seed c h (asQuery (wire k.site a b)))
    (he : reduce (ftsRadix k) (h (asQuery (wire k.site a b))) = ftsNode c k) :
    a = (ftsArgs seed c k).1 ∧ b = (ftsArgs seed c k).2 := by
  by_cases hq : asQuery (wire k.site a b) = ftsLoc seed c k
  · exact (wire_injective k.site_valid k.site_valid hq).2
  · exact (hnc ⟨k, hop, a, b, rfl, hq, he⟩).elim

theorem walk_term_back {seed : Seed} {c : HTab} {h : Hash}
    (r : Route) (i : Fin RING_M) (k : Nat) :
    ∀ st, st + k ≤ 6 → ∀ x : Node,
      (∀ q ∈ qAsked h (walk ask (terminal r i.val) k st x), ¬ FtsCollHit seed c h q) →
      evalWithAnswerFn h (walk ask (terminal r i.val) k st x) = ftsTermVal c r.pos i (st + k) →
      x = ftsTermVal c r.pos i st := by
  induction k with
  | zero =>
    intro st _ x _ he
    rw [walk, evalWithAnswerFn_pure] at he
    simpa only [Nat.add_zero] using he
  | succ k ih =>
    intro st hsk x hnc he
    have hst : st < 6 := by omega
    rw [walk, evalWithAnswerFn_bind, eval_ask] at he
    rw [walk, qAsked_bind, qAsked_ask] at hnc
    have hnc_hd : ¬ FtsCollHit seed c h
        (asQuery (wire { terminal r i.val with step := st } x 0)) :=
      hnc _ List.mem_cons_self
    have hnc_tl : ∀ q ∈ qAsked h (walk ask (terminal r i.val) k (st + 1) _),
        ¬ FtsCollHit seed c h q :=
      fun q hq => hnc q (List.mem_cons_of_mem _ hq)
    have hnext := ih (st + 1) (by omega) _ hnc_tl (by
      rwa [show st + 1 + k = st + (k + 1) by omega])
    rw [eval_ask] at hnext
    unfold chainStep at hnext
    set fk : FtsKey := .term r.pos i ⟨st, hst⟩
    have hsite : { terminal r i.val with step := st } = fk.site := rfl
    have hrad : (if (terminal r i.val).op = 2 ∧ st = 0 then guardRadix else chainRadix) = ftsRadix fk := by
      simp only [fk, ftsRadix, terminal, true_and]
    have hval : ftsTermVal c r.pos i (st + 1) = ftsNode c fk := by
      simp only [ftsTermVal, dif_pos hst, fk]
    rw [hsite] at hnc_hd hnext
    rw [hrad, hval] at hnext
    have harg := (fts_step_back (k := fk) (by simp [fk, FtsKey.site]) hnc_hd hnext).1
    rw [harg]
    cases st with
    | zero => rfl
    | succ s => simp only [fk, ftsArgs, ftsTermVal, dif_pos (show s < 6 by omega)]

theorem walk_inc_back {seed : Seed} {c : HTab} {h : Hash}
    (r : Route) (n : Fin 49) (i : Fin (width (49 - n.val))) (k : Nat) :
    ∀ st, st + k ≤ 6 → ∀ x : Node,
      (∀ q ∈ qAsked h (walk ask (incoming r (49 - n.val) i.val) k st x), ¬ FtsCollHit seed c h q) →
      evalWithAnswerFn h (walk ask (incoming r (49 - n.val) i.val) k st x) = ftsIncVal c r.pos n i (st + k) →
      x = ftsIncVal c r.pos n i st := by
  induction k with
  | zero =>
    intro st _ x _ he
    rw [walk, evalWithAnswerFn_pure] at he
    simpa only [Nat.add_zero] using he
  | succ k ih =>
    intro st hsk x hnc he
    have hst : st < 6 := by omega
    rw [walk, evalWithAnswerFn_bind, eval_ask] at he
    rw [walk, qAsked_bind, qAsked_ask] at hnc
    have hnc_hd : ¬ FtsCollHit seed c h
        (asQuery (wire { incoming r (49 - n.val) i.val with step := st } x 0)) :=
      hnc _ List.mem_cons_self
    have hnc_tl : ∀ q ∈ qAsked h (walk ask (incoming r (49 - n.val) i.val) k (st + 1) _),
        ¬ FtsCollHit seed c h q :=
      fun q hq => hnc q (List.mem_cons_of_mem _ hq)
    have hnext := ih (st + 1) (by omega) _ hnc_tl (by
      rwa [show st + 1 + k = st + (k + 1) by omega])
    rw [eval_ask] at hnext
    unfold chainStep at hnext
    set fk : FtsKey := .inc r.pos n i ⟨st, hst⟩
    have hsite : { incoming r (49 - n.val) i.val with step := st } = fk.site := rfl
    have hrad : (if (incoming r (49 - n.val) i.val).op = 2 ∧ st = 0 then guardRadix else chainRadix) = ftsRadix fk := by
      rw [if_neg (by simp [incoming])]; rfl
    have hval : ftsIncVal c r.pos n i (st + 1) = ftsNode c fk := by
      simp only [ftsIncVal, dif_pos hst, fk]
    rw [hsite] at hnc_hd hnext
    rw [hrad, hval] at hnext
    have harg := (fts_step_back (k := fk) (by simp [fk, FtsKey.site]) hnc_hd hnext).1
    rw [harg]
    cases st with
    | zero => rcases n with ⟨nv, hnv⟩; cases nv <;> rfl
    | succ s => simp only [fk, ftsArgs, ftsIncVal, dif_pos (show s < 6 by omega)]

private theorem orient_back {b : Bool} {x y z w : Node}
    (he : orient b x y = orient b z w) : x = z ∧ y = w := by
  cases b <;> simp_all only [orient, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq, and_comm, true_and]

private theorem ftsIncVal_congr' (c : HTab) (p : Pos) {n1 n2 : Fin 49} (hn : n1 = n2)
    {i1 : Fin (width (49 - n1.val))} {i2 : Fin (width (49 - n2.val))} (hi : i1.val = i2.val) (s : Nat) :
    ftsIncVal c p n1 i1 s = ftsIncVal c p n2 i2 s := by
  subst hn; rw [Fin.ext hi]

theorem rounds_back {seed : Seed} {c : HTab} {h : Hash}
    (sd : List Digest) (r : Route) (op : Opening) (k : Nat) :
    ∀ (hk : k ≤ 49),
      (∀ q ∈ qAsked h (ftsVerifyRoundsM ask r op k), ¬ FtsEarlyHit seed c sd q ∧ ¬ FtsCollHit seed c h q) →
      evalWithAnswerFn h (ftsVerifyRoundsM ask r op k) = ftsCellVal c r.pos k hk (r.index (49 - k)) (r.index_lt _) →
      op.privateCut = ftsTermVal c r.pos ⟨r.index 49, index_lt r 49⟩ (6 - (r.depth 49).val) ∧
      (∀ l, 49 - k ≤ l → (hl : l < 49) →
        op.edge l = ftsIncVal c r.pos ⟨48 - l, by omega⟩
          ⟨r.sibling l, by have hs := r.sibling_lt l; rwa [show 49 - (48 - l) = l + 1 by omega]⟩
          (6 - (r.depth l).val)) ∧
      (∃ g ∈ histAt sd r.pos, g.index 49 = r.index 49 ∧ r.depth 49 ≤ g.depth 49) ∧
      (∀ l, 49 - k ≤ l → l < 49 →
        known (histAt sd r.pos) (l + 1) (r.sibling l) ∨ cut (histAt sd r.pos) l (r.sibling l) (r.depth l)) := by
  induction k with
  | zero =>
    intro hk hok he
    rw [ftsVerifyRoundsM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, eval_ask, evalWithAnswerFn_pure] at he
    rw [ftsVerifyRoundsM, qAsked_bind, qAsked_bind, qAsked_ask, qAsked_pure, List.append_nil] at hok
    have hnc_w : ∀ q ∈ qAsked h (walk ask (terminal r (r.index 49)) (r.depth 49).val (6 - (r.depth 49).val) op.privateCut),
        ¬ FtsCollHit seed c h q :=
      fun q hq => (hok q (List.mem_append_left _ hq)).2
    have hok_b := hok _ (List.mem_append_right _ List.mem_cons_self)
    set bk : FtsKey := .bot r.pos ⟨r.index 49, index_lt r 49⟩
    have hsite_b : bottom r (r.index 49) = bk.site := rfl
    have hcell : ftsCellVal c r.pos 0 hk (r.index 49) (r.index_lt 49) = ftsNode c bk := rfl
    rw [hsite_b] at hok_b he
    rw [hcell] at he
    have harg_b := (fts_step_back (k := bk) (by simp [bk, FtsKey.site]) hok_b.2 he).1
    have hpc : op.privateCut = ftsTermVal c r.pos ⟨r.index 49, index_lt r 49⟩ (6 - (r.depth 49).val) := by
      refine walk_term_back r ⟨r.index 49, index_lt r 49⟩ (r.depth 49).val (6 - (r.depth 49).val)
        (by have := (r.depth 49).isLt; omega) op.privateCut hnc_w ?_
      rw [show 6 - (r.depth 49).val + (r.depth 49).val = 6 by have := (r.depth 49).isLt; omega]
      exact harg_b
    refine ⟨hpc, fun _ h1 h2 => by omega, ?_, fun _ h1 h2 => by omega⟩
    by_cases hd0 : (r.depth 49).val = 0
    · have hbl : asQuery (wire bk.site (evalWithAnswerFn h (walk ask (terminal r (r.index 49))
          (r.depth 49).val (6 - (r.depth 49).val) op.privateCut)) 0) = ftsLoc seed c bk := by
        rw [harg_b]; rfl
      rw [hbl] at hok_b
      have hexp : KeyExposedFts sd bk := by
        by_contra hne; exact hok_b.1 ⟨bk, hne, rfl⟩
      obtain ⟨g, hg, hi⟩ := hexp
      exact ⟨g, hg, hi, Fin.le_def.2 (by rw [hd0]; exact Nat.zero_le _)⟩
    · have hpos : 0 < (r.depth 49).val := by omega
      have hst : 6 - (r.depth 49).val < 6 := by omega
      have hmem := qAsked_walk_first h (terminal r (r.index 49)) hpos (6 - (r.depth 49).val) op.privateCut
      have hok_t := hok _ (List.mem_append_left _ hmem)
      set tk : FtsKey := .term r.pos ⟨r.index 49, index_lt r 49⟩ ⟨6 - (r.depth 49).val, hst⟩
      have htl : asQuery (chainStep (terminal r (r.index 49)) (6 - (r.depth 49).val) op.privateCut) =
          ftsLoc seed c tk := by
        rw [hpc]; unfold ftsLoc chainStep; congr 1
        refine wire_congr rfl ?_ ?_
        · cases h6 : 6 - (r.depth 49).val with
          | zero => simp only [tk, h6, ftsArgs, ftsTermVal]
          | succ s => simp only [tk, h6, ftsArgs, ftsTermVal, dif_pos (show s < 6 by omega)]
        · cases h6 : 6 - (r.depth 49).val <;> simp only [tk, h6, ftsArgs]
      rw [htl] at hok_t
      have hexp : KeyExposedFts sd tk := by
        by_contra hne; exact hok_t.1 ⟨tk, hne, rfl⟩
      obtain ⟨g, hg, hi, hdg⟩ := hexp
      refine ⟨g, hg, hi, Fin.le_def.2 ?_⟩
      have hdg' : 6 - (g.depth 49).val ≤ 6 - (r.depth 49).val := hdg
      have hrl := (r.depth 49).isLt
      have hgl := (g.depth 49).isLt
      omega
  | succ m ih =>
    intro hk hok he
    rw [ftsVerifyRoundsM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind,
        evalWithAnswerFn_bind, eval_ask, evalWithAnswerFn_pure] at he
    rw [ftsVerifyRoundsM, qAsked_bind, qAsked_bind, qAsked_bind, qAsked_bind,
        qAsked_ask, qAsked_pure, List.append_nil] at hok
    set l := 48 - m
    have hl : l < 49 := by omega
    have h49 : 49 - m = l + 1 := by omega
    have hidx_lt : r.index (l + 1) < width (49 - m) := by rw [h49]; exact r.index_lt (l + 1)
    have hsib_lt : r.sibling l < width (49 - m) := by rw [h49]; exact r.sibling_lt l
    have hsub_prev : ∀ q ∈ qAsked h (ftsVerifyRoundsM ask r op m),
        ¬ FtsEarlyHit seed c sd q ∧ ¬ FtsCollHit seed c h q :=
      fun q hq => hok q (List.mem_append_left _ hq)
    have hsub_on : ∀ q ∈ qAsked h (walk ask (incoming r (l + 1) (r.index (l + 1))) 6 0
        (evalWithAnswerFn h (ftsVerifyRoundsM ask r op m))),
        ¬ FtsEarlyHit seed c sd q ∧ ¬ FtsCollHit seed c h q :=
      fun q hq => hok q (List.mem_append_right _ (List.mem_append_left _ hq))
    have hsub_sib : ∀ q ∈ qAsked h (walk ask (incoming r (l + 1) (r.sibling l)) (r.depth l).val
        (6 - (r.depth l).val) (op.edge l)),
        ¬ FtsEarlyHit seed c sd q ∧ ¬ FtsCollHit seed c h q :=
      fun q hq => hok q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hq)))
    have hok_m := hok _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)))
    set mk : FtsKey := .mrg r.pos ⟨m, by omega⟩ ⟨r.index l, r.index_lt l⟩
    have hsite_m : merge r l (r.index l) = mk.site := rfl
    have hrad_m : (if l = 0 then merkleRadix else chainRadix) = ftsRadix mk := by
      simp only [mk, ftsRadix]
      have hiff : (l = 0) ↔ (m = 48) := by omega
      by_cases hm48 : m = 48
      · rw [if_pos (hiff.2 hm48), if_pos hm48]
      · rw [if_neg (fun h => hm48 (hiff.1 h)), if_neg hm48]
    have hcell_m : ftsCellVal c r.pos (m + 1) hk (r.index (49 - (m + 1))) (r.index_lt _) = ftsNode c mk := by
      dsimp only [ftsCellVal]
      exact congrArg (ftsNode c) (by congr 1; exact Fin.ext (congrArg r.index (by omega)))
    rw [hsite_m] at hok_m he
    rw [hrad_m, hcell_m] at he
    have hpair_m := fts_step_back (k := mk) (by simp [mk, FtsKey.site]) hok_m.2 he
    have horient : orient (r.branch l)
        (evalWithAnswerFn h (walk ask (incoming r (l + 1) (r.index (l + 1))) 6 0
          (evalWithAnswerFn h (ftsVerifyRoundsM ask r op m))))
        (evalWithAnswerFn h (walk ask (incoming r (l + 1) (r.sibling l)) (r.depth l).val
          (6 - (r.depth l).val) (op.edge l))) =
        orient (r.branch l)
          (ftsNode c (.inc r.pos ⟨m, by omega⟩ ⟨r.index (l + 1), hidx_lt⟩ ⟨5, by decide⟩))
          (ftsNode c (.inc r.pos ⟨m, by omega⟩ ⟨r.sibling l, hsib_lt⟩ ⟨5, by decide⟩)) := by
      have hm1 : (ftsArgs seed c mk).1 = ftsNode c (.inc r.pos ⟨m, by omega⟩
          ⟨child l (r.index l) false, by rw [h49]; exact child_lt (r.index_lt l) false⟩ ⟨5, by decide⟩) := rfl
      have hm2 : (ftsArgs seed c mk).2 = ftsNode c (.inc r.pos ⟨m, by omega⟩
          ⟨child l (r.index l) true, by rw [h49]; exact child_lt (r.index_lt l) true⟩ ⟨5, by decide⟩) := rfl
      have hpe : orient (r.branch l) _ _ = ((ftsArgs seed c mk).1, (ftsArgs seed c mk).2) :=
        Prod.ext hpair_m.1 hpair_m.2
      rw [hpe, hm1, hm2]
      have hidx_step : r.index (l + 1) = child l (r.index l) (r.branch l) := by
        conv_lhs => unfold Route.index
      have hsib_step : r.sibling l = child l (r.index l) (!r.branch l) := by
        unfold Route.sibling; rfl
      cases hbr : r.branch l
      · simp only [orient, Bool.false_eq_true, if_false, Prod.mk.injEq]
        refine ⟨congrArg (ftsNode c) ?_, congrArg (ftsNode c) ?_⟩
        · congr 1; exact Fin.ext (by dsimp only; rw [hidx_step, hbr])
        · congr 1; exact Fin.ext (by dsimp only; rw [hsib_step, hbr]; rfl)
      · simp only [orient, if_true, Prod.mk.injEq]
        refine ⟨congrArg (ftsNode c) ?_, congrArg (ftsNode c) ?_⟩
        · congr 1; exact Fin.ext (by dsimp only; rw [hsib_step, hbr]; rfl)
        · congr 1; exact Fin.ext (by dsimp only; rw [hidx_step, hbr])
    obtain ⟨hon_eq, hsib_eq⟩ := orient_back horient
    have hon_in : evalWithAnswerFn h (ftsVerifyRoundsM ask r op m) =
        ftsCellVal c r.pos m (by omega) (r.index (49 - m)) (r.index_lt _) := by
      have hwb := walk_inc_back r ⟨m, by omega⟩ ⟨r.index (l + 1), hidx_lt⟩ 6 0 (by decide)
        (evalWithAnswerFn h (ftsVerifyRoundsM ask r op m))
        (by
          have : incoming r (49 - m) (r.index (l + 1)) = incoming r (l + 1) (r.index (l + 1)) :=
            congrArg (fun x => incoming r x _) h49
          rw [this]; exact fun q hq => (hsub_on q hq).2)
        (by
          have : incoming r (49 - m) (r.index (l + 1)) = incoming r (l + 1) (r.index (l + 1)) :=
            congrArg (fun x => incoming r x _) h49
          rw [this]; exact hon_eq)
      rw [hwb]
      cases m with
      | zero => exact congrArg (ftsNode c) (by congr 1)
      | succ m' => exact congrArg (ftsNode c) (by congr 1; exact Fin.ext (congrArg r.index h49.symm))
    have hsib_in : op.edge l = ftsIncVal c r.pos ⟨m, by omega⟩
        ⟨r.sibling l, hsib_lt⟩ (6 - (r.depth l).val) := by
      refine walk_inc_back r ⟨m, by omega⟩ ⟨r.sibling l, hsib_lt⟩
        (r.depth l).val (6 - (r.depth l).val) (by have := (r.depth l).isLt; omega) (op.edge l)
        (by
          have : incoming r (49 - m) (r.sibling l) = incoming r (l + 1) (r.sibling l) :=
            congrArg (fun x => incoming r x _) h49
          rw [this]; exact fun q hq => (hsub_sib q hq).2)
        (by
          have : incoming r (49 - m) (r.sibling l) = incoming r (l + 1) (r.sibling l) :=
            congrArg (fun x => incoming r x _) h49
          rw [this, show 6 - (r.depth l).val + (r.depth l).val = 6 by have := (r.depth l).isLt; omega]
          exact hsib_eq)
    obtain ⟨hpc, hedges, hterm, hcov_prev⟩ := ih (by omega) hsub_prev hon_in
    have hcov_l : known (histAt sd r.pos) (l + 1) (r.sibling l) ∨
        cut (histAt sd r.pos) l (r.sibling l) (r.depth l) := by
      by_cases hd0 : (r.depth l).val = 0
      · rw [wire_congr rfl hpair_m.1 hpair_m.2] at hok_m
        have hexp : KeyExposedFts sd mk := by
          by_contra hne; exact hok_m.1 ⟨mk, hne, rfl⟩
        have hkn : known (histAt sd r.pos) l (r.index l) := hexp
        have hedge := known_edge_aux hl hkn (!r.branch l)
        rw [← Route.sibling] at hedge
        exact hedge.imp_right fun ⟨g, hg, hs, _⟩ => ⟨g, hg, hs, Fin.le_def.2 (by rw [hd0]; exact Nat.zero_le _)⟩
      · have hpos : 0 < (r.depth l).val := by omega
        have hst : 6 - (r.depth l).val < 6 := by omega
        have hmem := qAsked_walk_first h (incoming r (l + 1) (r.sibling l)) hpos (6 - (r.depth l).val) (op.edge l)
        have hok_i := hsub_sib _ hmem
        set ik : FtsKey := .inc r.pos ⟨m, by omega⟩ ⟨r.sibling l, hsib_lt⟩ ⟨6 - (r.depth l).val, hst⟩
        have hil : asQuery (chainStep (incoming r (l + 1) (r.sibling l)) (6 - (r.depth l).val) (op.edge l)) =
            ftsLoc seed c ik := by
          rw [hsib_in]; unfold ftsLoc chainStep; congr 1
          refine wire_congr (by simp [ik, FtsKey.site, incoming, h49]) ?_ ?_
          · cases h6 : 6 - (r.depth l).val with
            | zero =>
              cases m with
              | zero => simp only [ik, h6, ftsArgs, ftsIncVal]
              | succ m' => simp only [ik, h6, ftsArgs, ftsIncVal]
            | succ s => simp only [ik, h6, ftsArgs, ftsIncVal, dif_pos (show s < 6 by omega)]
          · cases h6 : 6 - (r.depth l).val with
            | zero => cases m <;> simp only [ik, h6, ftsArgs]
            | succ s => simp only [ik, h6, ftsArgs]
        rw [hil] at hok_i
        have hexp : KeyExposedFts sd ik := by
          by_contra hne; exact hok_i.1 ⟨ik, hne, rfl⟩
        rcases hexp with hk' | ⟨g, hg, hs, hdg⟩
        · dsimp only at hk'
          exact Or.inl (by rwa [h49] at hk')
        · refine Or.inr ⟨g, hg, hs, Fin.le_def.2 ?_⟩
          have hdg' : 6 - (6 - (r.depth l).val) ≤ (g.depth l).val := Fin.le_def.1 hdg
          have hrl := (r.depth l).isLt
          omega
    refine ⟨hpc, fun j hj1 hj2 => ?_, hterm, fun j hj1 hj2 => ?_⟩
    · by_cases hjl : j = l
      · subst hjl
        rw [hsib_in]
        exact ftsIncVal_congr' c r.pos (n1 := ⟨m, by omega⟩) (n2 := ⟨48 - l, by omega⟩)
          (Fin.ext (by dsimp only [l]; omega)) rfl _
      · exact hedges j (by omega) hj2
    · by_cases hjl : j = l
      · subst hjl; exact hcov_l
      · exact hcov_prev j (by omega) hj2

private theorem fts_field_num {m : Nat} (hm : m ≤ 2 ^ 129) {i j : Fin m}
    (hij : BitVec.ofNat 129 i.val = BitVec.ofNat 129 j.val) : i = j := by
  apply Fin.ext
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (i.isLt.trans_le hm),
    Nat.mod_eq_of_lt (j.isLt.trans_le hm)] using congrArg BitVec.toNat hij

private theorem ftsTermVal_lt (c : HTab) (p : Pos) (i : Fin RING_M) (s : Nat) :
    (ftsTermVal c p i s).toNat < guardRadix := by
  cases s with
  | zero =>
    dsimp only [ftsTermVal, ftsSeedNode]
    rw [BitVec.toNat_setWidth]
    exact lt_trans (lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)) (by decide)
  | succ s =>
    simp only [ftsTermVal]
    split_ifs with hs
    · simp only [ftsNode, reduce, BitVec.toNat_ofNat]
      have hpos : 0 < ftsRadix (.term p i ⟨s, hs⟩) := by
        simp only [ftsRadix]; split_ifs <;> decide
      have hrad : ftsRadix (.term p i ⟨s, hs⟩) ≤ guardRadix := by
        simp only [ftsRadix]; split_ifs <;> decide
      have hmod := Nat.mod_lt (c (.fts (.term p i ⟨s, hs⟩))).toNat hpos
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hmod (hrad.trans (by decide : guardRadix ≤ 2 ^ 129)))]
      exact lt_of_lt_of_le hmod hrad
    · decide

private theorem ftsIncVal_lt (c : HTab) (p : Pos) (n : Fin 49) (i : Fin (width (49 - n.val))) (s : Nat) :
    (ftsIncVal c p n i s).toNat < chainRadix := by
  cases s with
  | zero =>
    rcases n with ⟨nv, hnv⟩
    cases nv with
    | zero =>
      simp only [ftsIncVal, ftsNode, ftsRadix, reduce, BitVec.toNat_ofNat]
      have hmod := Nat.mod_lt (c (.fts (.bot p ⟨i.val, lt_of_lt_of_le i.isLt (width_le_ring _)⟩))).toNat (by decide : 0 < chainRadix)
      rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hmod (by decide : chainRadix ≤ 2 ^ 129))]
    | succ m =>
      have hi : i.val < width (48 - m) := by
        have h1 := i.isLt
        have h2 : width (49 - (m + 1)) = width (48 - m) := congrArg width (by omega)
        exact h2 ▸ h1
      simp only [ftsIncVal, ftsNode, ftsRadix, reduce, BitVec.toNat_ofNat]
      rw [if_neg (by omega)]
      have hmod := Nat.mod_lt (c (.fts (.mrg p ⟨m, by omega⟩ ⟨i.val, hi⟩))).toNat (by decide : 0 < chainRadix)
      rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hmod (by decide : chainRadix ≤ 2 ^ 129))]
  | succ s =>
    simp only [ftsIncVal]
    split_ifs with hs
    · simp only [ftsNode, ftsRadix, reduce, BitVec.toNat_ofNat]
      have hmod := Nat.mod_lt (c (.fts (.inc p n i ⟨s, hs⟩))).toNat (by decide : 0 < chainRadix)
      rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hmod (by decide : chainRadix ≤ 2 ^ 129))]
    · decide

private theorem ftsRoot_lt (c : HTab) (p : Pos) (i : Fin (width 0)) :
    (ftsNode c (.mrg p ⟨48, by decide⟩ i)).toNat < merkleRadix := by
  simp only [ftsNode, ftsRadix, reduce, BitVec.toNat_ofNat, if_true]
  have hmod := Nat.mod_lt (c (.fts (.mrg p ⟨48, by decide⟩ i))).toNat (by decide : 0 < merkleRadix)
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hmod (by decide : merkleRadix ≤ 2 ^ 129))]

/-- **Deterministic FTS Binding**: if `ftsVerifyM` reproduces `ftsRoots c d.1` with neither
an unexposed FTS key hit nor an FTS output collision, then the FTS fields equal the honest
packed FTS opening `packFts (ftsSignOf c d.route)` AND `covL sd d` holds. -/
theorem fts_binding {seed : Seed} {c : HTab} {h : Hash}
    (sd : List Digest) (d : Digest) (f : FtsFields)
    (hok : ∀ q ∈ qAsked h (ftsVerifyM ask d.route f.opening f.other),
      ¬ FtsEarlyHit seed c sd q ∧ ¬ FtsCollHit seed c h q)
    (he : evalWithAnswerFn h (ftsVerifyM ask d.route f.opening f.other) = ftsRoots c d.1) :
    f = packFts (ftsSignOf c d.route) ∧ covL sd d := by
  rw [ftsVerifyM, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at he
  rw [ftsVerifyM, qAsked_bind, qAsked_pure, List.append_nil] at hok
  have hrpos : d.route.pos = d.1 := by unfold Digest.route Route.ofRank; rfl
  have horient : orient d.route.root
      (evalWithAnswerFn h (ftsVerifyRoundsM ask d.route f.opening 49)) f.other =
      orient d.route.root
        (ftsNode c (.mrg d.1 ⟨48, by decide⟩ ⟨d.route.root.toNat, by cases d.route.root <;> decide⟩))
        (ftsNode c (.mrg d.1 ⟨48, by decide⟩ ⟨(!d.route.root).toNat, by cases d.route.root <;> decide⟩)) := by
    rw [he]; unfold ftsRoots
    cases d.route.root <;> rfl
  obtain ⟨h0, hoth⟩ := orient_back horient
  have h0' : evalWithAnswerFn h (ftsVerifyRoundsM ask d.route f.opening 49) =
      ftsCellVal c d.route.pos 49 le_rfl (d.route.index (49 - 49)) (d.route.index_lt _) := by
    rw [h0]
    exact congrArg (ftsNode c) (by
      congr 1
      · exact hrpos.symm
      · exact Fin.ext (by change d.route.root.toNat = d.route.index 0; unfold Route.index; rfl))
  obtain ⟨hpc, hedges, hterm, hcov⟩ := rounds_back sd d.route f.opening 49 le_rfl hok h0'
  refine ⟨?_, ⟨fun l hl => by rw [← hrpos]; exact hcov l (Nat.zero_le l) hl, by rw [← hrpos]; exact hterm⟩⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply fts_field_num (by decide)
    have hlt := ftsRoot_lt c d.1 ⟨(!d.route.root).toNat, by cases d.route.root <;> decide⟩
    change f.other = BitVec.ofNat 129 ((ftsSignOf c d.route).other.toNat % merkleRadix)
    rw [hoth]; unfold ftsSignOf; dsimp only
    rw [show ftsNode c (.mrg d.route.pos ⟨48, by decide⟩ ⟨(!d.route.root).toNat, _⟩) =
          ftsNode c (.mrg d.1 ⟨48, by decide⟩ ⟨(!d.route.root).toNat, _⟩) from
          congrArg (ftsNode c) (by congr 1)]
    rw [Nat.mod_eq_of_lt hlt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · apply fts_field_num (by decide)
    have hlt := ftsTermVal_lt c d.route.pos ⟨d.route.index 49, index_lt d.route 49⟩ (6 - (d.route.depth 49).val)
    change f.opening.privateCut = BitVec.ofNat 129 ((ftsSignOf c d.route).proof.privateCut.toNat % guardRadix)
    rw [hpc]; unfold ftsSignOf ftsOpeningOf; dsimp only
    rw [Nat.mod_eq_of_lt hlt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · funext j
    apply fts_field_num (by decide)
    have hlt := ftsIncVal_lt c d.route.pos ⟨48 - j.val, by omega⟩
      ⟨d.route.sibling j.val, by have hs := d.route.sibling_lt j.val; rwa [show 49 - (48 - j.val) = j.val + 1 by omega]⟩
      (6 - (d.route.depth j.val).val)
    have hej := hedges j.val (Nat.zero_le _) j.isLt
    simp only [FtsFields.opening, dif_pos j.isLt] at hej
    change BitVec.ofNat 129 (f.2.2 j).val = BitVec.ofNat 129 (((ftsSignOf c d.route).proof.edge j.val).toNat % chainRadix)
    rw [hej]; unfold ftsSignOf ftsOpeningOf; dsimp only
    rw [dif_pos ⟨Nat.zero_le _, j.isLt⟩, Nat.mod_eq_of_lt hlt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

#print axioms fts_layer0_both_hidden
#print axioms fts_unexposed_parent
#print axioms fts_binding

end ShrincsGolfCandidate.Match.Tapered.Comparison
