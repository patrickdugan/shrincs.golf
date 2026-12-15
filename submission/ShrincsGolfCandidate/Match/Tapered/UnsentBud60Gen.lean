import Mathlib.Analysis.Complex.ExponentialBounds
import ShrincsGolfCandidate.Match.Tapered.UnsentBud60Sheet
import ShrincsGolfCandidate.Match.Tapered.SkelSign
import ShrincsGolfCandidate.Match.CostSearch
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.S2795.BudVSearch

namespace ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 (searchM Ctx Tr merkleNodeOf)
open ShrincsGolfCandidate.S2795 (skSeedOf)
set_option Elab.async false
set_option maxRecDepth 100000

namespace Address
set_option maxHeartbeats 800000

/-- All address fields fit before the three node words, including the
24-bit layer-zero counter and the 37-bit hypertree index. -/
def Fits (tag l tree i c s n : Nat) : Prop :=
  tag < 256 ∧ l < 4 ∧ tree < 2^37 ∧ i < 1024 ∧ c < 32 ∧ s < 128 ∧ n < 2^24

theorem exact_block {tag l tr i c s n : Nat} (hf : Fits tag l tr i c s n) (a b d : Node) :
    (HT.block tag l tr i c s n a b d).toNat =
      tag + 256 * (l + 4 * (tr + 2^37 * (i + 1024 * (c + 32 * (s + 128 * n)))) +
        2^96 * (a.toNat + 2^129 * (b.toNat + 2^129 * d.toNat))) := by
  rw [HT.block,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  unfold Fits at hf
  have := a.isLt
  have := b.isLt
  have := d.isLt
  omega

theorem lanes {r x y a b : Nat} (hx : x < r) (hy : y < r) (e : x + r*a = y + r*b) :
    x = y ∧ a = b := by
  have ht := congrArg (· % r) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at ht
  subst y
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) (Nat.add_left_cancel e)⟩

theorem injective {t l tr i c s n t' l' tr' i' c' s' n' : Nat} {a b d a' b' d' : Node}
    (hf : Fits t l tr i c s n) (hg : Fits t' l' tr' i' c' s' n')
    (e : asQuery (HT.block t l tr i c s n a b d) = asQuery (HT.block t' l' tr' i' c' s' n' a' b' d')) :
    t = t' ∧ l = l' ∧ tr = tr' ∧ i = i' ∧ c = c' ∧ s = s' ∧ n = n' ∧
    a = a' ∧ b = b' ∧ d = d' := by
  have eq := congrArg (fun q : Query => q.2.toNat) e
  simp only [asQuery,exact_block hf,exact_block hg] at eq
  obtain ⟨ht,hl,hr,hi,hc,hs,hn⟩ := hf
  obtain ⟨gt,gl,gr,gi,gc,gs,gn⟩ := hg
  obtain ⟨et,eq⟩ := lanes ht gt eq
  have bound : l + 4 * (tr + 2^37 * (i + 1024 * (c + 32 * (s + 128 * n)))) < 2^96 := by omega
  have bound' : l' + 4 * (tr' + 2^37 * (i' + 1024 * (c' + 32 * (s' + 128 * n')))) < 2^96 := by omega
  obtain ⟨addr,word⟩ := lanes bound bound' eq
  obtain ⟨el,addr⟩ := lanes hl gl addr
  obtain ⟨er,addr⟩ := lanes hr gr addr
  obtain ⟨ei,addr⟩ := lanes hi gi addr
  obtain ⟨ec,addr⟩ := lanes hc gc addr
  obtain ⟨es,en⟩ := lanes hs gs addr
  obtain ⟨ea,word⟩ := lanes a.isLt a'.isLt word
  obtain ⟨eb,ed⟩ := lanes b.isLt b'.isLt word
  exact ⟨et,el,er,ei,ec,es,en,BitVec.eq_of_toNat_eq ea,BitVec.eq_of_toNat_eq eb,BitVec.eq_of_toNat_eq ed⟩

theorem tree_lt (p : Pos) (l : Nat) : HT.tree p l < 2^37 :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans p.isLt (by decide))

theorem leaf_lt (p : Pos) (l : Nat) : HT.leaf p l < 1024 := by
  have hb : 0 < N l ∧ N l ≤ 1024 := by unfold N; split <;> decide
  exact lt_of_lt_of_le (Nat.mod_lt _ hb.1) hb.2

theorem parent_fields {p : Pos} {l k i n : Nat}
    (hl : l < 4) (hk : k ≤ 10) (hi : i < 1024) (hn : n < 128) :
    Fits 7 l (HT.tree p l) i (k-1) n 0 :=
  ⟨by decide,hl,tree_lt p l,hi,by omega,hn,by decide⟩

theorem parent_injective (p : Pos) {l k k' i i' n n' : Nat} {xs : List Node}
    {a a' b b' : Node} (hl : l < 4) (hk : 1 ≤ k ∧ k ≤ 10) (hk' : 1 ≤ k' ∧ k' ≤ 10)
    (hi : i < 1024) (hi' : i' < 1024) (hn : n < 128) (hn' : n' < 128)
    (e : (context p l xs).ask k i n a b = (context p l xs).ask k' i' n' a' b') :
    k = k' ∧ i = i' ∧ n = n' ∧ a = a' ∧ b = b' := by
  simp only [context,HT.parent] at e
  obtain ⟨_,_,_,ei,ek,en,_,ea,eb,_⟩ := injective
    (parent_fields hl hk.2 hi hn) (parent_fields hl hk'.2 hi' hn') e
  exact ⟨by omega,ei,en,ea,eb⟩

theorem word_injective (p : Pos) {l c c' : Nat} {a a' b b' : Node}
    (hl : l < 4) (hc : c < 2^24) (hc' : c' < 2^24)
    (e : asQuery (HT.wordBlock p l c (a,b)) = asQuery (HT.wordBlock p l c' (a',b'))) :
    (l = 0 → c = c') ∧ a = a' ∧ b = b' := by
  have hf : ∀ x, x < 2^24 → Fits 8 l (HT.tree p l) (HT.leaf p l) 0 0 (if l = 0 then x else 0) :=
    fun _ h => ⟨by decide,hl,tree_lt _ _,leaf_lt _ _,by decide,by decide,by split <;> omega⟩
  simp only [HT.wordBlock] at e
  obtain ⟨_,_,_,_,_,_,ec,ea,eb,_⟩ := injective (hf _ hc) (hf _ hc') e
  exact ⟨fun h => by simpa only [h,if_true] using ec,ea,eb⟩

end Address

namespace Completeness
open OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun roRun_bind roRun_pure roRun_preserves_fresh)
open ShrincsGolfCandidate.S2769 (searchM)
open scoped ENNReal
attribute [local irreducible] makeTopM treeShape searchM leavesM

theorem top_from_search {q : ENNReal} (seed : Seed)
    (h : ∀ (xs : List Node) (ch : RCache),
      let c := context ⟨0,by decide⟩ 3 xs
      (∀ k i n a b, ch (c.ask k i n a b) = none) →
      Pr[fun x => x.1 = none | roRun (searchM c (treeShape 3) (ht 3)) ch] ≤ q) :
    Pr[= none | withRandomOracle (makeTopM seed)] ≤ q := by
  rw [← probEvent_eq_eq_probOutput,withRandomOracle,StateT.run'_eq,probEvent_map]
  change Pr[fun x => x.1 = none | roRun (makeTopM seed) ∅] ≤ q
  rw [makeTopM,roRun_bind]
  refine probEvent_bind_le_of_forall_le fun y hy => ?_
  rw [roRun_bind]
  refine (probEvent_bind_le_probEvent ?_).trans (h _ _ (fun k i n a b =>
    roRun_preserves_fresh (Budget.leaves_plain _ _ _ _) (Budget.parent_fresh _ _ _ k i n a b)
      ∅ rfl y hy))
  intro x _ hx
  rw [roRun_pure]
  classical
  simp only [probEvent_pure,Option.map_eq_none_iff,hx,if_false]

end Completeness

namespace Budget
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2769.Scheme (htShape)
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun zSign)
open OracleSpec OracleComp.EvalDist
open scoped ENNReal

theorem top_shape : treeShape 3 = htShape 3 := by decide +kernel
theorem top_height : ht 3 = ShrincsGolfCandidate.S2769.htHeight 3 := by decide

theorem one_context (p : Pos) (l : Nat) (xs : List Node) :
    One (context p l xs) := fun _ _ _ _ _ => rfl

theorem one_up (p : Pos) (l : Nat) (xs : List Node) :
    One (up (context p l xs) p l) := by
  intro k i n a b
  simp only [up]
  split <;> rfl

/-- Transferred independently of the unrelated leaf encodings of the old scheme. -/
theorem wellformed : ∀ l < 4, okb 1 2 (treeShape l) (ht l) = true ∧
    0 < (treeShape l).hard ∧ 2 < ht l ∧ ht l ≤ 10 := by decide +kernel

theorem context_inj (p : Pos) (l : Nat) (hl : l < 4) (xs : List Node) :
    AskInjAt (context p l xs) (treeShape l) (ht l) 0 :=
  Cost.context_inj p l hl xs

theorem up_inj (p : Pos) (l : Nat) (hl : l < 3) (xs : List Node) :
    AskInjAt (up (context p l xs) p l) (treeShape l) (ht l) 0 :=
  Cost.up_inj p l hl xs

theorem top_error :
    ShrincsGolfCandidate.Match.errF (1 / 2 ^ 126) (shp (treeShape 3)) ≤ 1 / 2 ^ 132 := by
  rw [top_shape]
  exact err_ht3

theorem top_failure (seed : Seed) :
    Pr[= none | withRandomOracle (makeTopM seed)] ≤ ENNReal.ofReal (1 / 2 ^ 132) := by
  apply Completeness.top_from_search
  intro xs ch c h
  obtain ⟨hf,hw,hb,_⟩ := okb_sound (wellformed 3 (by decide)).1
  exact (search2_fail c (wellformed 3 (by decide)).2.1
      (context_inj _ _ (by decide) _) hf hw hb (fresh_of h _ _)).trans
    (ENNReal.ofReal_le_ofReal top_error)

theorem top_limits :
    (treeShape 3).hard ≤ 395263 ∧ sqs (shp (treeShape 3)) ≤ 2^40 := by decide +kernel

set_option exponentiation.threshold 1024 in
theorem completeness_of_retries (sk : SecretKey)
    (h : ∀ m, Pr[= false | withRandomOracle (Completeness.afterTop sk m)] ≤
      ENNReal.ofReal (1 / 2 ^ 402)) :
    1 - FAILURE ≤ Pr[= true | withRandomOracle (Completeness.allOf (Completeness.honest sk))] := by
  refine Completeness.lower_bound sk (top_failure _) h ?_
  have a : (1 / 2^132 : ℝ) + 2^256 * (1 / 2^402) ≤ 1 / 2^128 := by norm_num
  have e := ENNReal.ofReal_le_ofReal a
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat,one_div (2 ^ 128 : ℝ),ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at e
  rw [FAILURE,one_div ((2 : ENNReal)^128)]
  exact e

/-- Instantiate the certified tables at the actual keygen and signing rates. -/
theorem keygen_search : TopBound keyRate XK_cheb4 :=
  fun xs => Cost.contest_key60 ⟨0,by decide⟩ xs

theorem top_search : TopBound zSign (X_cheb4 3) :=
  fun xs => Cost.contest_top60 ⟨0,by decide⟩ xs

theorem signing_top (seed : Seed) :
    ShrincsGolfCandidate.S2795.Budgets.V zSign (makeTopM seed) ∅ ≤ zSign ^ 394293 :=
  sign_top_of_search top_search seed

end Budget

/-- The keygen compression moment at the contest rate for every secret key. -/
theorem V_keygen (sk : SecretKey) :
    ShrincsGolfCandidate.S2795.Budgets.V Budget.keyRate (keygenIdeal sk) ∅ ≤ 2^16 :=
  Budget.keygen_of_search Budget.keygen_search sk

theorem V_keygen_program (sk : SecretKey) :
    ShrincsGolfCandidate.S2795.Budgets.V Budget.keyRate (idealProgram .keygen sk) ∅ ≤ 2^16 := by
  change ShrincsGolfCandidate.S2795.Budgets.V Budget.keyRate (some <$> keygenIdeal sk) ∅ ≤ _
  rw [ShrincsGolfCandidate.S2795.Budgets.V_map]
  exact V_keygen sk

namespace Budget
open ShrincsGolfCandidate.S2795.Budgets (zSign one_le_zSign V_map V_bind_le V_of_compBlocks_le
  roRun_preserves_fresh RCache)
open scoped ENNReal
local notation "Moment" => ShrincsGolfCandidate.S2795.Budgets.V
attribute [local irreducible] leavesM signTreeM treeShape

def FreshLayer (p : Pos) (l : Nat) (ch : RCache) : Prop :=
  ∀ k i n a b, ch ((up (context p l []) p l).ask k i n a b) = none

theorem search_separate (p : Pos) (l : Nat) (xs : List Node)
    (k i n : Nat) (a b : Node) :
    ¬ Plain ((up (context p l xs) p l).ask k i n a b) := by
  simp only [up]
  split
  · unfold Plain
    simp only [HT.wordBlock,tag 8 _ _ _ _ _ _ _ _ _ (by decide)]
    decide
  · exact parent_fresh _ _ _ _ _ _ _ _

/-- Pay for a complete signing layer, including its repeated word query.
The earlier leaf calls leave every search input fresh. -/
theorem sign_tree_moment (seed : Seed) (p : Pos) {l : Nat} (hl : l < 3)
    (ds : List Nat) (hd : DigitsLt l ds) (above : Node) (ch : RCache)
    (hf : FreshLayer p l ch) :
    Moment zSign (signTreeM seed p l ds above) ch ≤
      ENNReal.ofReal (SrN (l+1) / 10^10) * zSign ^ (treeBase l + X_cheb4 l) := by
  rw [Cost.signTreeM_uses_ask60]
  have hnum : treeBase l + X_cheb4 l = fixedLeaves l + Cost.signingCalls l := by
    unfold treeBase fixedLeaves Cost.signingCalls
    omega
  rw [hnum,pow_add,← mul_assoc,mul_comm _ (zSign ^ fixedLeaves l),mul_assoc]
  refine (V_bind_le zSign _ _ ch _ ?_).trans
    (mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ (fixedLeaves l)
      (fun h => (leaves_cost h seed p l ds (by omega) hd).le) ch) le_rfl)
  intro y hy
  rw [V_map]
  refine Cost.contest_ask60 hl p _ above y.2 ?_
  intro k i n a b
  exact roRun_preserves_fresh (leaves_plain seed p l ds) (search_separate p l _ k i n a b)
    ch (hf k i n a b) _ hy

end Budget

namespace Scan
open OracleSpec OracleComp.EvalDist
open scoped ENNReal

def usable (t : Pos → Carry) (b3 : List Nat) (b2 : List (Nat × Nat)) (a : Answer) : Bool :=
  match decodeHMsgTarget t a with
  | none => false
  | some d =>
    let i := HT.leaf d.1 3
    let j := HT.leaf d.1 2
    !(b3.contains i || b2.contains (i,j))

/-- For the lower bound, discard the entire top branch of a bad
layer-two subtree. The signer itself only discards the failed subtree. -/
def branches (b3 : List Nat) (b2 : List (Nat × Nat)) :=
  Finset.range (N 3) \ (b3 ++ b2.map Prod.fst).toFinset

theorem count_branches (b3 : List Nat) (b2 : List (Nat × Nat))
    (hb : b3.length + b2.length ≤ 25) : 387 ≤ (branches b3 b2).card := by
  have h := Finset.le_card_sdiff (b3 ++ b2.map Prod.fst).toFinset (Finset.range (N 3))
  have hc := List.toFinset_card_le (b3 ++ b2.map Prod.fst)
  rw [List.length_append,List.length_map] at hc
  refine le_trans ?_ h
  rw [Finset.card_range,show N 3 = 412 from rfl]
  exact le_trans (by decide : 387 ≤ 412 - 25) (Nat.sub_le_sub_left (hc.trans hb) _)

def place (i : Nat) (j : Fin (HT.span 3)) : Pos :=
  ⟨(i * HT.span 3 + j.val) % positions,Nat.mod_lt _ (by decide)⟩

theorem place_eq (i : Nat) (j : Fin (HT.span 3)) (hi : i < N 3) :
    (place i j).val = i * HT.span 3 + j.val ∧ HT.leaf (place i j) 3 = i := by
  have e : (place i j).val = i * HT.span 3 + j.val := by
    refine Nat.mod_eq_of_lt ?_
    have h := j.isLt
    change j.val < 260046848 at h
    change i < 412 at hi
    change i * 260046848 + j.val < 107139301376
    omega
  refine ⟨e,?_⟩
  rw [HT.leaf,e,Nat.mul_comm,Nat.mul_add_div (by decide : 0 < HT.span 3),
    Nat.div_eq_of_lt j.isLt,Nat.add_zero,Nat.mod_eq_of_lt hi]

abbrev Rest := Fin (HT.span 3) × Fin routes × Fin copies

def marked (t : Pos → Carry) (x : Nat × Rest) : Answer :=
  targetAnswer t ((place x.1 x.2.1,x.2.2.1),x.2.2.2)

attribute [local irreducible] marked place decodeHMsgTarget usable targetAnswer

theorem marked_count (t : Pos → Carry) (b3 : List Nat) (b2 : List (Nat × Nat)) :
    (branches b3 b2).card * Fintype.card Rest ≤
      (Finset.univ.filter (fun a : Answer => usable t b3 b2 a)).card := by
  rw [← Finset.card_univ, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (marked t)
  · rintro ⟨i,j,r,k⟩ hx
    have hi := (Finset.mem_product.mp hx).1
    obtain ⟨h,hd⟩ := Finset.mem_sdiff.mp hi
    have e := (place_eq i j (Finset.mem_range.mp h)).2
    have hm : decodeHMsgTarget t (marked t (i,j,r,k)) = some (place i j,r) :=
      (target_spec _ _ _).mpr ⟨k,by rw [marked,targetAnswer]⟩
    have h3 : i ∉ b3 := fun hh => hd (List.mem_toFinset.mpr (List.mem_append_left _ hh))
    have h2 : (i,HT.leaf (place i j) 2) ∉ b2 :=
      fun hh => hd (List.mem_toFinset.mpr (List.mem_append_right _
        (List.mem_map.mpr ⟨_,hh,rfl⟩)))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [usable,hm]
    dsimp only
    simp [e,h3,h2]
  · rintro ⟨i,j,r,k⟩ hx ⟨i',j',r',k'⟩ hy eq
    have h := Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_product.mp hx).1).1
    have h' := Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_product.mp hy).1).1
    unfold marked at eq
    obtain ⟨epr,ek⟩ := Prod.mk.inj ((target_bijection t).1 _ _ eq)
    obtain ⟨ep,er⟩ := Prod.mk.inj epr
    obtain ⟨ev,ei⟩ := place_eq i j h
    obtain ⟨ev',ei'⟩ := place_eq i' j' h'
    rw [ep,ei'] at ei
    subst i'
    rw [ep,ev'] at ev
    have ej : j = j' := Fin.ext (Nat.add_left_cancel ev.symm)
    dsimp only at er ek
    rw [ej, er, ek]

theorem marked_rate (t : Pos → Carry) (b3 : List Nat) (b2 : List (Nat × Nat))
    (hb : b3.length + b2.length ≤ 25) :
    15 * 2^256 ≤ 16 * (HMSG_T + 1) *
      (Finset.univ.filter (fun a : Answer => usable t b3 b2 a)).card := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (count_branches _ _ hb)).trans
    (marked_count t b3 b2)))
  simp only [Rest,Fintype.card_prod,Fintype.card_fin]
  decide +kernel

theorem usable_probability (t : Pos → Carry) (b3 : List Nat) (b2 : List (Nat × Nat))
    (hb : b3.length + b2.length ≤ 25) :
    (15:ENNReal) / ((16 * (HMSG_T + 1) : Nat) : ENNReal) ≤
      Pr[fun a => usable t b3 b2 a | $ᵗ Answer] := by
  rw [probEvent_uniformSample,Fintype.card_bitVec]
  have hn : ((16 * (HMSG_T+1) : Nat) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have hd : ((2^256 : Nat) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  rw [ENNReal.div_le_iff hn (ENNReal.natCast_ne_top _),mul_comm, div_eq_mul_inv, ← mul_assoc,
    ← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (Or.inl hd) (Or.inl (ENNReal.natCast_ne_top _)),
    ← Nat.cast_mul]
  exact_mod_cast marked_rate t b3 b2 hb
end Scan

namespace Scan
open scoped ENNReal
noncomputable def rate : ℝ := 15 / (16 * (HMSG_T + 1 : ℕ) : ℕ)

theorem rate_range : 0 < rate ∧ rate < 1 := by norm_num [rate,HMSG_T]

set_option exponentiation.threshold 1024 in
/-- The numerical tail for all misses. This is a geometric bound,
separate from the probability of exhausting the retry allowance. -/
theorem miss_power : (1 - rate) ^ (2 ^ CAP_POW) ≤ 1 / 2 ^ 584 := by
  have hcount : (408 : ℝ) ≤ ↑(2 ^ CAP_POW : ℕ) * rate := by
    rw [rate,← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact_mod_cast completeness_fuel_certified.2.1
  have hbase : 1 - rate ≤ Real.exp (-rate) := by
    rw [sub_eq_add_neg,add_comm]
    exact Real.add_one_le_exp _
  have hscale : (2 : ℝ)^584 ≤ Real.exp 408 := by
    have h : (2:ℝ)^584 * 10^408 ≤ 27^408 := by
      exact_mod_cast completeness_fuel_certified.2.2.1
    have h' : (2:ℝ)^584 ≤ (27/10:ℝ)^408 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact h
    refine h'.trans ((pow_le_pow_left₀ (by norm_num)
      (show (27:ℝ) / 10 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 408).trans ?_)
    rw [← Real.exp_nat_mul]
    norm_num
  refine (pow_le_pow_left₀ (sub_nonneg.mpr rate_range.2.le) hbase _).trans ?_
  rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (hscale.trans (Real.exp_le_exp.mpr hcount))

end Scan

namespace Scan
open OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Budgets (tableDraw tableSampler ratio_fun_forall)
open scoped ENNReal

theorem miss_probability (t : Pos → Carry) (b3 : List Nat) (b2 : List (Nat × Nat))
    (hb : b3.length + b2.length ≤ 25) :
    Pr[fun u => ¬ usable t b3 b2 u = true | $ᵗ Answer] ≤ ENNReal.ofReal (1 - rate) := by
  have hs := probEvent_compl ($ᵗ Answer : ProbComp Answer) (fun u => usable t b3 b2 u = true)
  have ha := usable_probability t b3 b2 hb
  have hr : ENNReal.ofReal rate ≤ Pr[fun u => usable t b3 b2 u | $ᵗ Answer] := by
    rw [rate, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]
    exact ha
  have hf : Pr[⊥ | ($ᵗ Answer : ProbComp Answer)] = 0 := by simp
  rw [hf,tsub_zero] at hs
  rw [ENNReal.ofReal_sub _ rate_range.1.le, ENNReal.ofReal_one,
    ENNReal.le_sub_iff_add_le_left ENNReal.ofReal_ne_top (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal rate_range.2.le)]
  exact (add_le_add hr le_rfl).trans hs.le

/-- Each pair of scan label and low 24 bits occurs exactly once,
including when the 97-bit cyclic counter wraps. -/
theorem scan_bijection (r : Salt) (s : Tapered.Scan) (w : Fin (2^24)) :
    ∃ i : Trial, (trialNonce r i).2 = s ∧ (trialNonce r i).1.val % 2^24 = w.val ∧
      ∀ j : Trial, (trialNonce r j).2 = s → (trialNonce r j).1.val % 2^24 = w.val → j = i := by
  let off := 2^24*s.val + w.val
  let slot : Trial := ⟨(2^26 + off - r.val % 2^26) % 2^26,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have hs := s.isLt
  have hw := w.isLt
  have hr := r.isLt
  refine ⟨slot,Fin.ext ?_,?_,?_⟩
  · simp only [trialNonce,slot,off,splitSalt,SCAN_BITS,SALT_BITS] at *
    omega
  · simp only [trialNonce,slot,off,splitSalt,SCAN_BITS,SALT_BITS] at *
    omega
  · intro j h k
    have hj := j.isLt
    have e := congrArg Fin.val h
    apply Fin.ext
    simp only [trialNonce,slot,off,splitSalt,SCAN_BITS,SALT_BITS,CAP_POW] at *
    omega

/-- Exact law of the low bits used by signIdeal, counting the discarded
159 bits of a fresh salt answer. -/
theorem salt_probability (r : Salt) :
    Pr[fun a => Contest.low (2^SALT_BITS) a.toNat = r | ($ᵗ Answer : ProbComp Answer)] =
      ((2 : ENNReal)^97)⁻¹ := by
  rw [probEvent_uniformSample,Fintype.card_bitVec]
  let s := Finset.univ.filter (fun a : Answer => Contest.low (2^SALT_BITS) a.toNat = r)
  have hc : s.card = 2^159 := by
    refine Eq.trans (Eq.symm ?_) ((Finset.card_univ (α := Fin (2^159))).trans (Fintype.card_fin _))
    apply Finset.card_bij (fun i _ => BitVec.ofNat 256 (r.val + 2^97*i.val))
    · intro i _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,Fin.ext ?_⟩
      have hi := i.isLt
      have hr := r.isLt
      simp only [Contest.low,SALT_BITS,BitVec.toNat_ofNat] at *
      omega
    · intro i _ j _ e
      have he := congrArg BitVec.toNat e
      have hi := i.isLt
      have hj := j.isLt
      have hr := r.isLt
      simp only [SALT_BITS,BitVec.toNat_ofNat] at *
      apply Fin.ext
      omega
    · intro a ha
      have e := congrArg Fin.val (Finset.mem_filter.mp ha).2
      have h := a.isLt
      refine ⟨⟨a.toNat / 2^97,by omega⟩,Finset.mem_univ _,BitVec.eq_of_toNat_eq ?_⟩
      simp only [Contest.low,SALT_BITS,BitVec.toNat_ofNat] at *
      omega
  change (s.card : ENNReal) / _ = _
  rw [hc,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,show 256 = 159+97 by rfl,pow_add,
    div_eq_mul_inv,ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
    ← mul_assoc,ENNReal.mul_inv_cancel (by positivity) (by finiteness),one_mul]

def scanQuery (m : Message) (r : Salt) (i : Trial) := asQuery (msgBlock (trialNonce r i) m)

private theorem block_inj {a b : Block} (e : asQuery a = asQuery b) : a = b := by
  have h := congrArg (fun q : ShrincsGolf.Query => q.2.toNat) e
  exact BitVec.eq_of_toNat_eq h

theorem scan_inj (m : Message) (r : Salt) : Function.Injective (scanQuery m r) := by
  intro i j e
  apply trialNonce_inj r
  unfold scanQuery at e
  exact (msgBlock_inj (block_inj e)).1

theorem all_bad_table (D : Finset Query) (s : Finset D)
    (P : Answer → Prop) [DecidablePred P] :
    Pr[fun g => ∀ i ∈ s, P (g i) | tableDraw D] =
      Pr[P | $ᵗ Answer] ^ s.card := by
  classical
  let _ : SampleableType (D → BitVec 256) := tableSampler D
  unfold tableDraw
  rw [probEvent_uniformSample,probEvent_uniformSample,Fintype.card_bitVec,
    Nat.cast_pow,Nat.cast_ofNat,← Fintype.card_subtype,← Fintype.card_subtype]
  exact ratio_fun_forall _ _

theorem miss_table (m : Message) (r : Salt) (t : Pos → Carry)
    (b3 : List Nat) (b2 : List (Nat × Nat)) (hb : b3.length + b2.length ≤ 25)
    (D : Finset Query) (hd : ∀ i, scanQuery m r i ∈ D) :
    Pr[fun g => ∀ i, ¬ usable t b3 b2 (g ⟨scanQuery m r i,hd i⟩) = true | tableDraw D] ≤
      ENNReal.ofReal (1 / 2 ^ 584) := by
  classical
  let f : Trial → D := fun i => ⟨scanQuery m r i,hd i⟩
  have hf : Function.Injective f := fun _ _ h => scan_inj m r (congrArg Subtype.val h)
  let s := Finset.univ.image f
  have hs : s.card = 2 ^ CAP_POW := by
    unfold s
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ,Fintype.card_fin]
  refine le_trans ?_ ((all_bad_table D s (fun u => ¬ usable t b3 b2 u = true)).le.trans ?_)
  · refine probEvent_mono fun g _ h i hi => ?_
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact h j
  · rw [hs]
    refine (pow_le_pow_left₀ (by exact bot_le) (miss_probability _ _ _ hb) _).trans ?_
    rw [← ENNReal.ofReal_pow (sub_nonneg.mpr rate_range.2.le)]
    exact ENNReal.ofReal_le_ofReal miss_power
end Scan

namespace Budget
open OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 (skPrfOf REJ_CAP)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks_hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Budgets (zSign one_le_zSign V_bind_le V_pure V_of_compBlocks_le
  RCache roRun roRun_bind roRun_pure roRun_map withRandomOracle_ext)
open scoped ENNReal
local notation "Moment" => ShrincsGolfCandidate.S2795.Budgets.V
attribute [local irreducible] makeTopM signIdeal signLoopM

/-- Budget for the loop, after the top search and salt query. -/
theorem loop_payment : zSign ^ 394293 * (zSign * 20121) ≤ (2 : ENNReal)^16 := by
  rw [← mul_assoc,← pow_succ]
  let z : ℝ := (2:ℝ)^((COMPRESSION_TAIL_PARAMETER:ℝ)/ShrincsGolf.BUDGET_SIGN)
  have hz : 0 < z := by unfold z; positivity
  have h : z ^ 394294 * 20121 ≤ (2:ℝ)^16 := by
    apply le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) (by positivity)
    rw [mul_pow,← pow_mul,← pow_mul]
    have hw : z ^ (394294 * 16) ≤ (2:ℝ)^27 := by
      unfold z
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      norm_num [COMPRESSION_TAIL_PARAMETER,ShrincsGolf.BUDGET_SIGN]
    refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
    norm_num
  have e := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hz.le,ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat] at e
  have ez : ENNReal.ofReal z = zSign := by
    unfold z zSign
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  rwa [ez] at e

/-- Cache states reached at the start of the nonce loop. -/
def Start (sk : SecretKey) (m : Message) (t : Top) (r : Salt) (c : RCache) : Prop :=
  ∃ (ch : RCache) (a : Answer), (some t,ch) ∈ support (roRun (makeTopM (skSeedOf sk)) ∅) ∧
    (a,c) ∈ support (roRun (ask (saltBlock (skPrfOf sk) m)) ch) ∧ r = low (2^SALT_BITS) a.toNat

theorem sign_from_loop (sk : SecretKey) (m : Message)
    (hs : ∀ t r c, Start sk m t r c →
      Moment zSign (signLoopM (skSeedOf sk) m t r (2^CAP_POW) REJ_CAP [] []) c ≤ 20121) :
    Moment zSign (signIdeal sk m) ∅ ≤ 2^16 := by
  rw [signIdeal]
  refine (V_bind_le zSign _ _ ∅ (zSign * 20121) ?_).trans
    ((mul_le_mul' (signing_top _) le_rfl).trans loop_payment)
  rintro ⟨_|t,ch⟩ ht'
  · dsimp only
    rw [V_pure]
    exact one_le_mul_of_one_le_of_one_le one_le_zSign (by norm_num)
  · dsimp only
    refine (V_bind_le zSign _ _ ch 20121 ?_).trans (mul_le_mul' ?_ le_rfl)
    · intro y hy
      exact hs t (low (2^SALT_BITS) y.1.toNat) y.2 ⟨ch,y.1,ht',hy,rfl⟩
    refine (V_of_compBlocks_le _ one_le_zSign _ 1 (fun h => ?_) _).trans (pow_one _).le
    rw [ask,compBlocks_hQuery]
    exact le_rfl


/-! All message trials are untouched in any cache reached at loop entry. -/
section FreshScan
set_option exponentiation.threshold 1024
attribute [local irreducible] ShrincsGolfCandidate.S2769.searchM treeShape leavesM
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_mono onlyQueries_pure
  onlyQueries_bind onlyQueries_hQuery roRun_preserves_fresh)
open ShrincsGolfCandidate.S2769.BudU (only_search)

theorem top_tags (seed : Seed) :
    OnlyQueries (fun q => 5 ≤ q.2.toNat % 256) (makeTopM seed) := by
  rw [makeTopM]
  refine onlyQueries_bind (onlyQueries_mono (fun _ h => h.1) (leaves_plain ..)) fun ys => ?_
  refine onlyQueries_bind ?_ (fun _ => onlyQueries_pure _ _)
  apply only_search
  intro k i n a b
  simp only [context, HT.parent, tag 7 _ _ _ _ _ _ _ _ _ (by decide)]
  decide

theorem msg_tag (r : Nonce) (m : Message) : (asQuery (msgBlock r m)).2.toNat % 256 = 3 := by
  change (msgBlock r m).toNat % 256 = 3
  rw [msgBlock_exact]
  omega

theorem salt_tag (s : Seed) (m : Message) : (asQuery (saltBlock s m)).2.toNat % 256 = 2 := by
  change (saltBlock s m).toNat % 256 = 2
  rw [saltBlock,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (show 256 ∣ 2^512 by decide)]
  omega

theorem Start.fresh {sk : SecretKey} {m : Message} {t : Top} {r : Salt} {ch : RCache}
    (hs : Start sk m t r ch) (n : Nonce) : ch (asQuery (msgBlock n m)) = none := by
  obtain ⟨c,a,hc,ha,_⟩ := hs
  have htop : c (asQuery (msgBlock n m)) = none :=
    roRun_preserves_fresh (top_tags _) (q := asQuery (msgBlock n m))
      (by rw [msg_tag]; decide) ∅ rfl _ hc
  have hsalt : OnlyQueries (fun q => q.2.toNat % 256 = 2) (ask (saltBlock (skPrfOf sk) m)) :=
    (onlyQueries_hQuery _ _).mpr (salt_tag _ _)
  exact roRun_preserves_fresh hsalt (q := asQuery (msgBlock n m))
    (by rw [msg_tag]; decide) c htop _ ha

end FreshScan

/-- Replay the post-top experiment with a single top search. In the original
definition the second search is identical for every fixed hash function. -/
def post (sk : SecretKey) (m : Message) : OracleComp HashSpec Bool := do
  match ← makeTopM (skSeedOf sk) with
  | none => pure true
  | some t =>
    let a ← ask (saltBlock (skPrfOf sk) m)
    Option.isSome <$> signLoopM (skSeedOf sk) m t (low (2^SALT_BITS) a.toNat) (2^CAP_POW) REJ_CAP [] []

theorem after_eq (h : Hash) (sk : SecretKey) (m : Message) :
    evalWithAnswerFn h (Completeness.afterTop sk m) = evalWithAnswerFn h (post sk m) := by
  rw [Completeness.afterTop,post,evalWithAnswerFn_bind,evalWithAnswerFn_bind]
  cases ht : evalWithAnswerFn h (makeTopM (skSeedOf sk)) with
  | none => rfl
  | some t =>
    dsimp only
    rw [evalWithAnswerFn_map,signIdeal,evalWithAnswerFn_bind,ht]
    dsimp only
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_map]

theorem after_bound (sk : SecretKey) (m : Message) {q : ENNReal}
    (hs : ∀ t r c, Start sk m t r c →
      Pr[fun x => x.1 = none |
        roRun (signLoopM (skSeedOf sk) m t r (2^CAP_POW) REJ_CAP [] []) c] ≤ q) :
    Pr[= false | withRandomOracle (Completeness.afterTop sk m)] ≤ q := by
  have e : Pr[= false | withRandomOracle (Completeness.afterTop sk m)] =
      Pr[= false | withRandomOracle (post sk m)] := by
    rw [probOutput_def,probOutput_def,withRandomOracle_ext _ _ (fun h => after_eq h sk m)]
  rw [e,← probEvent_eq_eq_probOutput,withRandomOracle,StateT.run'_eq,probEvent_map]
  change Pr[fun x => x.1 = false | roRun (post sk m) ∅] ≤ q
  rw [post,roRun_bind]
  refine probEvent_bind_le_of_forall_le ?_
  rintro ⟨_|t,ch⟩ ht'
  · dsimp only
    rw [roRun_pure]
    simp
  · dsimp only
    rw [roRun_bind]
    refine probEvent_bind_le_of_forall_le fun y hy => ?_
    rw [roRun_map,probEvent_map]
    refine le_trans ?_ (hs t (low (2^SALT_BITS) y.1.toNat) y.2 ⟨ch,y.1,ht',hy,rfl⟩)
    exact probEvent_mono fun x _ hx => by simpa using hx

end Budget

namespace Budget
open ShrincsGolfCandidate.S2795 (REJ_CAP)
open ShrincsGolfCandidate.S2795.Budgets (roRun tableDraw hashEager footprint RCache extend)
open OracleSpec OracleComp.EvalDist
open scoped ENNReal

def loop (sk : SecretKey) (m : Message) (t : Top) (r : Salt) :=
  signLoopM (skSeedOf sk) m t r (2^CAP_POW) REJ_CAP [] []

noncomputable def cells (sk : SecretKey) (m : Message) (t : Top) (r : Salt) : Finset ShrincsGolf.Query :=
  footprint (loop sk m t r) ∪ Finset.univ.image (Scan.scanQuery m r)

attribute [local irreducible] loop cells

theorem in_cells (sk : SecretKey) (m : Message) (t : Top) (r : Salt) (i : Trial) :
    Scan.scanQuery m r i ∈ cells sk m t r := by
  unfold cells
  apply Finset.mem_union_right
  exact Finset.mem_image_of_mem (Scan.scanQuery m r) (Finset.mem_univ i)

/-- A failed signing loop in which a usable message digest occurred.
The hash, target and retry state are shared by the entire experiment. -/
def retryFailure (sk : SecretKey) (m : Message) (t : Top) (r : Salt) (c : RCache)
    (g : cells sk m t r → Answer) : Prop :=
  let h := extend (cells sk m t r) c g
  evalWithAnswerFn h (loop sk m t r) = none ∧
    ∃ i, Scan.usable (topTarget t) [] [] (h (Scan.scanQuery m r i)) = true

theorem split_misses (sk : SecretKey) (m : Message) (t : Top) (r : Salt) (c : RCache)
    (hf : ∀ i, c (Scan.scanQuery m r i) = none) :
    Pr[fun x => x.1 = none | roRun (loop sk m t r) c] ≤
      ENNReal.ofReal (1 / 2^584) +
        Pr[retryFailure sk m t r c | tableDraw (cells sk m t r)] := by
  let D := cells sk m t r
  let P := fun g : D → Answer => evalWithAnswerFn (extend D c g) (loop sk m t r) = none
  have hd : footprint (loop sk m t r) ⊆ D := by
    unfold D cells
    exact Finset.subset_union_left
  have e : Pr[fun x => x.1 = none | roRun (loop sk m t r) c] = Pr[P | tableDraw D] := by
    have h := hashEager _ _ hd c
    rw [StateT.run'_eq] at h
    have a : Pr[fun x => x = none | Prod.fst <$> roRun (loop sk m t r) c] =
        Pr[fun x => x = none | (fun g => evalWithAnswerFn (extend D c g) (loop sk m t r)) <$> tableDraw D] :=
      probEvent_congr' (fun _ _ => Iff.rfl) (h.trans (by rw [map_eq_bind_pure_comp]; rfl))
    rw [probEvent_map,probEvent_map] at a
    exact a
  rw [e]
  let missed := fun g : D → Answer =>
    ∀ i, ¬ Scan.usable (topTarget t) [] [] (g ⟨Scan.scanQuery m r i,in_cells sk m t r i⟩) = true
  refine le_trans ?_ ((probEvent_or_le _ missed (retryFailure sk m t r c)).trans
    (add_le_add (Scan.miss_table _ _ _ _ _ (by decide) _ (in_cells sk m t r)) le_rfl))
  refine probEvent_mono fun g _ h => ?_
  by_cases a : missed g
  · exact Or.inl a
  · unfold missed at a
    push Not at a
    obtain ⟨i,hi⟩ := a
    refine Or.inr ⟨h,i,?_⟩
    simp only [extend,hf,dif_pos (in_cells sk m t r i),Option.getD_none]
    exact hi

set_option exponentiation.threshold 1024 in
theorem completeness_of_retry_failure (sk : SecretKey)
    (hr : ∀ m t r c, Start sk m t r c →
      Pr[retryFailure sk m t r c | tableDraw (cells sk m t r)] ≤ ENNReal.ofReal (1 / 2^403)) :
    1 - FAILURE ≤ Pr[= true | withRandomOracle (Completeness.allOf (Completeness.honest sk))] := by
  refine completeness_of_retries sk fun m => after_bound sk m ?_
  intro t r c hs
  have h := split_misses sk m t r c (fun i => hs.fresh _)
  rw [loop] at h
  refine h.trans
    ((add_le_add le_rfl (hr m t r c hs)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num
end Budget

end ShrincsGolfCandidate.Match.Tapered.Contest

set_option maxRecDepth 200000
set_option exponentiation.threshold 100000000
set_option Elab.async false
set_option maxHeartbeats 800000

namespace ShrincsGolfCandidate.Match.Tapered.Contest.Counter

open Finset BigOperators
open ShrincsGolfCandidate.S2769.Bud (card_le2 card_bad sum_bad foldRow)
open ShrincsGolfCandidate.S2795 (cntW digFind unrankHalf)
open ShrincsGolfCandidate.S2795.Scheme.Counts (cntRow)
open ShrincsGolfCandidate.S2795.Budgets.SignV (card_low_carry row_getD mem_wF wF wG wG_eq)
open ShrincsGolfCandidate.S2795.WotsCode (HalfOK find find_succ digFind_eq find_spec unrankHalf_bij)

/-- The layer-zero counter has its own word space, with twenty digits
in base 66. Reuse the generic folded triple convolution from BudCode. -/
private def lastStart (l : ℕ) := L l - 3
private def passes (l : ℕ) (v : List ℕ) : Prop :=
  let k := lastStart l
  S2769.Bud.foldBad (fM l) (v.getD k 0) (v.getD (k+1) 0) (v.getD (k+2) 0) = false
private instance (l : ℕ) (v : List ℕ) : Decidable (passes l v) := by unfold passes; infer_instance
private def takeWord (l : ℕ) (v : List ℕ) := decide (v.count (w l - 1) ≤ 2 ∧ passes l v)
private theorem takeWord_iff (l : ℕ) (v : List ℕ) :
    takeWord l v = true ↔ v.count (w l - 1) ≤ 2 ∧ passes l v := decide_eq_true_iff

private theorem skip_rows : NS 0 + ∑ j ∈ Finset.range 3, (lastStart 0).choose j * foldRow (fM 0) (w 0 - 1) (V 0 - j * (w 0 - 1)) (lastStart 0 - j) =
    ∑ j ∈ Finset.range 3, (L 0).choose j * (cntRow (w 0 - 1) (V 0) (L 0 - j)).getD (V 0 - j * (w 0 - 1)) 0 := by decide +kernel
/-- Words that the signer takes. -/
private theorem words_skip {l : Nat} (hl : l < 1) : ((wF (w l) (L l) (V l)).filter fun v => takeWord l v = true).card = NS l := by
  have hw : 2 ≤ w l ∧ 2 * (w l - 1) ≤ V l ∧ 6 ≤ fM l ∧ fM l ≤ w l - 1 ∧ lastStart l + 3 = L l := by interval_cases l; decide
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw
  have jl : ∀ j ∈ Finset.range 3, j * (w l - 1) ≤ V l := fun j hj => (Nat.mul_le_mul_right _ (by have := Finset.mem_range.mp hj; omega)).trans w2
  have e1 : ((wF (w l) (L l) (V l)).filter fun v => v.count (w l - 1) ≤ 2 ∧ True).card =
      ∑ j ∈ Finset.range 3, (L l).choose j * (cntRow (w l - 1) (V l) (L l - j)).getD (V l - j * (w l - 1)) 0 := by
    rw [card_le2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [row_getD (by omega) _ _ _ (Nat.sub_le _ _), ← (wG_eq (w l - 1) (L l) j (V l)).trans (if_pos (jl j hj)), wG, Nat.sub_add_cancel (by omega)]
    simp only [and_true]
  have e2 : ((wF (w l) (L l) (V l)).filter fun v => v.count (w l - 1) ≤ 2 ∧ ¬ passes l v).card =
      ∑ j ∈ Finset.range 3, (lastStart l).choose j * foldRow (fM l) (w l - 1) (V l - j * (w l - 1)) (lastStart l - j) := by
    rw [card_le2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← sum_bad (by omega) (jl j hj), ← card_bad w3 w4, Nat.sub_add_cancel (by omega), w5]
    refine congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
    simp only [passes, Bool.not_eq_false]
  have e3 := Finset.card_filter_add_card_filter_not (s := (wF (w l) (L l) (V l)).filter fun v => v.count (w l - 1) ≤ 2 ∧ True) (fun v => passes l v)
  rw [Finset.filter_filter, Finset.filter_filter] at e3
  simp only [and_true] at e1 e3
  have e4 : ((wF (w l) (L l) (V l)).filter fun v => takeWord l v = true) = (wF (w l) (L l) (V l)).filter fun v => v.count (w l - 1) ≤ 2 ∧ passes l v :=
    Finset.filter_congr fun v _ => takeWord_iff l v
  have hrows := skip_rows
  have : l = 0 := by omega
  subst l
  rw [e4]; omega


/-- Read the coefficients of the packed integer starting at its constant term. -/
private def unpackCoefficients (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v % base :: unpackCoefficients base n (v / base)

private theorem coefficient_at (base : ℕ) : ∀ {n j : ℕ} (_hj : j < n) (v : ℕ),
    (unpackCoefficients base n v).getD j 0 = v / base ^ j % base
  | n + 1, 0, _, v => by simp [unpackCoefficients]
  | n + 1, j + 1, hj, v => by
    simp only [unpackCoefficients, List.getD_cons_succ]
    rw [coefficient_at base (by omega : j < n), Nat.div_div_eq_div_mul, Nat.pow_succ,
      Nat.mul_comm base (base ^ j)]

private def packedRow (w n V : ℕ) : List ℕ :=
  unpackCoefficients (2 ^ 160) (V + 1) (((2 ^ (160 * w) - 1) / (2 ^ 160 - 1)) ^ n)

set_option maxRecDepth 100000 in
private theorem packed66 (n : ℕ) (hn : n ≤ 20) :
    packedRow 66 n 512 = cntRow 66 512 n := by
  have cert : ∀ j < 21, packedRow 66 j 512 = cntRow 66 512 j := by decide +kernel
  exact cert n (by omega)

private theorem coef_eq {w n V s : ℕ} (hw : 0 < w) (hs : s ≤ V)
    (h : packedRow w n V = cntRow w V n) : coef w n s = cntW w n s := by
  have e := congrArg (fun xs : List ℕ => xs.getD s 0) h
  rw [row_getD hw _ _ _ hs] at e
  unfold packedRow at e
  rw [coefficient_at _ (by omega), ← pow_mul] at e
  exact e

private theorem layer_coef {l n s : ℕ} (hl : l < 1) (hn : n ≤ L l) (hs : s ≤ V l) :
    coef (w l) n s = cntW (w l) n s := by
  interval_cases l
  · exact coef_eq (by decide) hs (packed66 n hn)

private theorem find_prefix (c : ℕ → ℕ) (extra : ℕ) :
    ∀ n d r, r < ∑ j ∈ Finset.range n, c (d + j) →
      find c (n + extra) d r = find c n d r
  | 0, d, r, h => by simp at h
  | n + 1, d, r, h => by
    rw [Finset.sum_range_succ', Nat.add_zero d,
      Finset.sum_congr rfl (fun j _ => by rw [show d + (j + 1) = d + 1 + j by omega])] at h
    rw [show n + 1 + extra = (n + extra) + 1 by omega, find, find]
    split_ifs with hd
    · rfl
    · exact find_prefix c extra n (d + 1) (r - c d) (by omega)

private theorem select_eq_find {l : ℕ} (hl : l < 1)
    {n t : ℕ} (hn : n ≤ L l) (ht : t ≤ V l) :
    ∀ fuel d r, d + fuel ≤ t →
      HT.selectDigit (w l) n t fuel d r =
        find (fun j => if j ≤ t then cntW (w l) n (t - j) else 0) fuel d r
  | 0, _, _, _ => rfl
  | fuel + 1, d, r, hd => by
    rw [HT.selectDigit, find, if_pos (by omega : d ≤ t), layer_coef hl hn (by omega)]
    split_ifs
    · rfl
    · exact select_eq_find hl hn ht fuel (d + 1) _ (by omega)

private theorem select_eq {l n t r : ℕ} (hl : l < 1)
    (hn : n ≤ L l) (ht : t ≤ V l) (hr : r < cntW (w l) (n + 1) t) :
    HT.selectDigit (w l) n t (min (w l - 1) t) 0 r = digFind (w l) n t (w l) 0 r := by
  have hw : 0 < w l := by interval_cases l; decide
  let c := fun j => if j ≤ t then cntW (w l) n (t - j) else 0
  let fuel := min (w l - 1) t
  have hft : fuel ≤ t := Nat.min_le_right _ _
  have hfw : fuel + 1 ≤ w l := by simpa [fuel] using (show min (w l - 1) t + 1 ≤ w l by omega)
  have hsum : ∑ j ∈ Finset.range (fuel + 1), c (0 + j) = cntW (w l) (n + 1) t := by
    rw [cntW]
    simp only [Nat.zero_add]
    apply Finset.sum_subset (Finset.range_mono hfw)
    intro j hj hj'
    have h1 := Finset.mem_range.mp hj
    have h2 := Nat.le_of_not_gt (fun h => hj' (Finset.mem_range.mpr h))
    have hjt : ¬ j ≤ t := by dsimp [fuel] at h2; omega
    simp [c, hjt]
  have hs : r < ∑ j ∈ Finset.range (fuel + 1), c (0 + j) := hsum ▸ hr
  rw [select_eq_find hl hn ht _ _ _ (by simp), digFind_eq]
  change find c fuel 0 r = find c (w l) 0 r
  rw [find_succ c fuel 0 r hs]
  have e := find_prefix c (w l - (fuel + 1)) (fuel + 1) 0 r hs
  rw [Nat.add_sub_of_le hfw] at e
  exact e.symm

private theorem unrank_eq {l : ℕ} (hl : l < 1) :
    ∀ {n t r : ℕ}, n ≤ L l → t ≤ V l → r < cntW (w l) n t →
      HT.unrank (w l) n t r = unrankHalf (w l) n t r
  | 0, _, _, _, _, _ => rfl
  | n + 1, t, r, hn, ht, hr => by
    rw [HT.unrank, unrankHalf, select_eq hl (by omega) ht hr]
    have h := find_spec (fun d => if d ≤ t then cntW (w l) n (t - d) else 0) (w l) 0 r
      (by simpa only [cntW, Nat.zero_add] using hr)
    rw [← digFind_eq] at h
    have hrest := h.2.2.1
    split_ifs at hrest with hd
    · dsimp only
      rw [unrank_eq hl (by omega) (by omega) hrest]
    · omega

private theorem valid_skip {l : ℕ} {ds : List ℕ}
    (h : HalfOK (w l) (L l) (V l) ds) :
    HT.validDigits l ds = true ↔ takeWord l ds = true := by
  have hlt : (ds.all fun d => decide (d < w l)) = true :=
    List.all_eq_true.mpr fun d hd => decide_eq_true (h.2.1 d hd)
  simp only [HT.validDigits, h.1, h.2.2, hlt, beq_self_eq_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq, takeWord_iff, passes, lastStart, Bool.not_eq_true']
  rfl

theorem rank_count {l : ℕ} (hl : l < 1) :
    ((Finset.range (NX l)).filter fun r => HT.validDigits l (HT.unrank (w l) (L l) (V l) r)).card = NS l := by
  have hcoef : cntW (w l) (L l) (V l) = NX l := by
    rw [← layer_coef hl le_rfl le_rfl]
    interval_cases l
    · exact count0.2.2.2.2.1
  have hwords := words_skip hl
  rw [← hwords]
  have hb := unrankHalf_bij (w l) (L l) (V l)
  rw [hcoef] at hb
  refine Finset.card_bij (fun r _ => HT.unrank (w l) (L l) (V l) r) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr, hv⟩ := Finset.mem_filter.mp hr
    have hr' := Finset.mem_range.mp hr
    have e := unrank_eq hl (n := L l) (t := V l) (r := r) le_rfl le_rfl (hcoef ▸ hr')
    have h := hb.1 hr'
    exact Finset.mem_filter.mpr ⟨(mem_wF _ _ _ _).mpr (e.symm ▸ h), (valid_skip (e.symm ▸ h)).mp hv⟩
  · intro r hr r' hr' e
    have a := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have b := Finset.mem_range.mp (Finset.mem_filter.mp hr').1
    rw [unrank_eq hl le_rfl le_rfl (hcoef ▸ a), unrank_eq hl le_rfl le_rfl (hcoef ▸ b)] at e
    exact hb.2.1 a b e
  · intro ds hds
    have ⟨hs, hv⟩ := Finset.mem_filter.mp hds
    have hok := (mem_wF _ _ _ _).mp hs
    obtain ⟨r, hr, e⟩ := hb.2.2 hok
    have he := (unrank_eq hl le_rfl le_rfl (hcoef ▸ hr)).trans e
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, by
      rw [he]; exact (valid_skip hok).mpr hv⟩, he⟩

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 (SKIP_K)
open ShrincsGolfCandidate.S2795.Budgets (zSign one_le_zSign RCache probEvent_not_uniform)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_pow qE_mono qE_add qE_one qE_div qE_mul
  pr_unif two256 V_search_cont zSign_le one_sub_pow_le)
open scoped ENNReal

def share (l : ℕ) : ℚ := ((KH * NS l : ℕ) : ℚ) / 2 ^ 144
def skq (l : ℕ) : ℚ := q_skip l / 10 ^ 7
def succFactor (l : ℕ) : ℚ := SrN l / 10 ^ 10

theorem share_nn (l : ℕ) : 0 ≤ share l := by unfold share; positivity
theorem share_le {l : ℕ} (hl : l < 4) : share l ≤ 1 := by revert l; decide +kernel

private theorem card_target {l t : ℕ} (hl : l < 4) (ht : t < CT l)
    (p : List ℕ → Prop) [DecidablePred p]
    [DecidablePred fun u : BitVec 256 => ∃ v, hit l t u = some v ∧ p v] :
    (Finset.univ.filter fun u : BitVec 256 => ∃ v, hit l t u = some v ∧ p v).card =
      KH * ((Finset.range (NX l)).filter fun r => p (HT.unrank (w l) (L l) (V l) r)).card * 2 ^ 112 := by
  have hroom : KH * CT l * NX l ≤ 2 ^ 144 := by interval_cases l <;> decide
  rw [← card_low_carry hroom ht fun r => p (HT.unrank (w l) (L l) (V l) r)]
  refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
  have hlo : S2795.hWotsX u = u.toNat % 2 ^ 144 := by
    rw [S2795.hWotsX, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [hlo]
  unfold hit
  dsimp only
  split_ifs with h <;> simp_all

theorem pr_good {l t : Nat} (hl : l < 1) (ht : t < CT l) :
    Pr[fun u => ∃ v, hit l t u = some v ∧ HT.validDigits l v = true | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = qE (share l) := by
  classical
  rw [pr_unif, card_target (l := l) (by omega) ht (fun v => HT.validDigits l v = true), rank_count hl, two256, share]
  have h := qE_div (KH * NS l) (b := 2 ^ 144) (by positivity)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.symm

theorem pr_miss {l t : Nat} (hl : l < 1) (ht : t < CT l) :
    Pr[fun u => ¬ ∃ v, hit l t u = some v ∧ HT.validDigits l v = true | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = qE (1 - share l) := by
  classical
  rw [probEvent_not_uniform, pr_good hl ht]
  refine (ENNReal.eq_sub_of_add_eq (by unfold qE; exact ENNReal.ofReal_ne_top) ?_).symm
  rw [← qE_add (sub_nonneg.mpr (share_le (by omega))) (share_nn l), sub_add_cancel, qE_one]

theorem pr_skip {l t : Nat} (hl : l < 1) (ht : t < CT l) :
    Pr[fun u => ¬ hit l t u = none ∧ ¬ (∃ v, hit l t u = some v ∧ HT.validDigits l v = true) |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      qE (skq l) * Pr[fun u => ¬ hit l t u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  classical
  have e1 : Pr[fun u => ¬ hit l t u = none ∧ ¬ (∃ v, hit l t u = some v ∧ HT.validDigits l v = true) |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((KH * (NX l - NS l) : Nat) : ℝ≥0∞) / 2 ^ 144 := by
    rw [← two256]
    have h := card_target (l := l) (by omega) ht (fun v => ¬ HT.validDigits l v = true)
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (NX l)) (fun r => HT.validDigits l (HT.unrank (w l) (L l) (V l) r) = true)
    rw [rank_count hl, Finset.card_range] at h2
    rw [show ((Finset.range (NX l)).filter fun r => ¬ HT.validDigits l (HT.unrank (w l) (L l) (V l) r) = true).card = NX l - NS l by omega] at h
    rw [← h, ← pr_unif]
    refine probEvent_ext fun u _ => ?_
    cases hit l t u <;> simp
  have e2 : Pr[fun u => ¬ hit l t u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((KH * NX l : Nat) : ℝ≥0∞) / 2 ^ 144 := by
    rw [← two256]
    have h := card_target (l := l) (by omega) ht (fun _ => True)
    rw [Finset.filter_true, Finset.card_range] at h
    rw [← h, ← pr_unif]
    refine probEvent_ext fun u _ => ?_
    cases hit l t u <;> simp
  have e3 : qE (skq l) = (q_skip l : ℝ≥0∞) / ((10 ^ 7 : Nat) : ℝ≥0∞) := by
    rw [← qE_div _ (by norm_num), skq]; push_cast; rfl
  have hn : KH * (NX l - NS l) * 10 ^ 7 ≤ q_skip l * (KH * NX l) := by
    have := Nat.mul_le_mul_left KH (show (NX l - NS l) * 10 ^ 7 ≤ q_skip l * NX l by interval_cases l; decide)
    calc _ = KH * ((NX l - NS l) * 10 ^ 7) := Nat.mul_assoc _ _ _
      _ ≤ KH * (q_skip l * NX l) := this
      _ = _ := Nat.mul_left_comm _ _ _
  rw [e1, e2, e3, ← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast hn

theorem search_ok {l : ℕ} (hl : l < 4) :
    zSign * (qE (share l) + qE (1 - share l) * qE (succFactor l)) ≤ qE (succFactor l) := by
  have hZ : 0 ≤ S2795.Sheet.ZR := by unfold S2795.Sheet.ZR; norm_num
  have hS : 0 ≤ succFactor l := by unfold succFactor; positivity
  have h1 := sub_nonneg.mpr (share_le hl)
  refine (mul_le_mul' zSign_le le_rfl).trans ?_
  rw [← qE_mul h1, ← qE_add (share_nn l) (mul_nonneg h1 hS), ← qE_mul hZ]
  apply qE_mono
  revert l
  decide +kernel

theorem miss_pow {l : Nat} (hl : l < 4) : qE (1 - share l) ^ CR l ≤ qE (1 / 2 ^ B l) := by
  rw [← qE_pow (sub_nonneg.mpr (share_le hl))]
  apply ENNReal.ofReal_le_ofReal
  have h : 2 * B l * 6931471808 * (2^144)^2 ≤
      (2 * (KH * NS l) * 2^144 + (KH * NS l)^2) * CR l * 10000000000 := by
    interval_cases l <;> decide
  have h0 : (0 : ℝ) ≤ (share l : ℝ) := by exact_mod_cast share_nn l
  have h1 : (share l : ℝ) ≤ 1 := by exact_mod_cast share_le hl
  push_cast
  rw [← one_div_pow]
  refine S2795.Budgets.SignV.one_sub_pow_le h0 h1 ?_
  have hR : 2 * (B l : ℝ) * 6931471808 * ((2 : ℝ) ^ 144) ^ 2 ≤
      (2 * ((KH * NS l : Nat) : ℝ) * 2 ^ 144 + ((KH * NS l : Nat) : ℝ) ^ 2) * (CR l : ℝ) * 10000000000 := by
    exact_mod_cast h
  have e : (share l : ℝ) = ((KH * NS l : Nat) : ℝ) / 2 ^ 144 := by unfold share; push_cast; rfl
  rw [e]
  generalize KH * NS l = num at hR ⊢
  have hA : (0 : ℝ) < 2 ^ 144 := by positivity
  generalize (2 : ℝ) ^ 144 = den at hR hA ⊢
  have e2 : ((num : ℝ) / den + ((num : ℝ) / den) ^ 2 / 2) * CR l = ((2 * num * den + num ^ 2) * CR l) / (2 * den ^ 2) := by field_simp
  rw [e2, le_div_iff₀ (by positivity)]
  nlinarith

open ShrincsGolfCandidate.S2795.Budgets (roRun roRun_bind roRun_hQuery roRun_pure
  expectedValue_ro_fresh)
open ShrincsGolfCandidate.S2795.Budgets.SignV (ev_split3_le search_succ)
open ShrincsGolfCandidate.S2795.Scheme (searchSkipM)
local notation "Moment" => ShrincsGolfCandidate.S2795.Budgets.V

def failFactor (l : ℕ) : ℚ := 1 / 2 ^ B l + skq l ^ (SKIP_K + 1)

theorem skq_nn (l : ℕ) : 0 ≤ skq l := by unfold skq; positivity

theorem combined {l : ℕ} (hl : l < 4) :
    qE (1 - share l) ^ CR l + qE (skq l) ^ (SKIP_K + 1) ≤ qE (failFactor l) := by
  rw [failFactor, qE_add (by positivity) (pow_nonneg (skq_nn _) _), qE_pow (skq_nn _)]
  exact add_le_add (miss_pow hl) le_rfl

def input (p : Pos) (roots : Node × Node) (ctr : ℕ) := asQuery (HT.wordBlock p 0 ctr roots)

theorem input_inj (p : Pos) (roots : Node × Node) (s t : ℕ) (hs : s < CR 0) (ht : t < CR 0)
    (e : input p roots s = input p roots t) : s = t := by
  have bound : CR 0 ≤ 2^24 := by decide
  exact (Address.word_injective p (l := 0) (c := s) (c' := t)
    (by decide) (hs.trans_le bound) (ht.trans_le bound) e).1 rfl

/-- Moment with separate continuations for the accepted word and the retry.
The invariant carries freshness of future layers through the counter search. -/
theorem counter_moment {γ : Type} (p : Pos) (sib : Node) (roots : Node × Node)
    (ch : RCache) (hfresh : ∀ i, i < CR 0 → ch (input p roots i) = none)
    (g : Option (ℕ × List ℕ) → OracleComp HashSpec γ) (s f : ENNReal) (R : RCache → Prop)
    (hch : R ch)
    (hR : ∀ c i u, i < CR 0 → R c → R (c.cacheQuery (input p roots i) u))
    (hs : ∀ c ctr ds, R c → HT.validDigits 0 ds = true → Moment zSign (g (some (ctr,ds))) c ≤ s)
    (hf : ∀ c, R c → Moment zSign (g none) c ≤ f) :
    Moment zSign (counterM p sib roots >>= g) ch ≤
      qE (succFactor 0) * s + (zSign ^ CR 0 * qE (failFactor 0)) * f := by
  have ht : sib.toNat % CT 0 < CT 0 := Nat.mod_lt _ (by decide)
  refine (V_search_cont zSign (qE (succFactor 0)) (qE (skq 0)) one_le_zSign
    (input p roots) (hit 0 (sib.toNat % CT 0)) (HT.validDigits 0) (CR 0)
    (fun _ _ => rfl) (input_inj p roots) g s f R hR (fun c ctr ds _ hc _ hd => hs c ctr ds hc hd)
    hf _ _ (pr_good (by decide) ht) (pr_miss (by decide) ht) (search_ok (by decide))
    (pr_skip (by decide) ht) (CR 0) 0 SKIP_K (Nat.zero_add _).le ch hch
    (fun i _ hi => hfresh i hi)).trans ?_
  rw [mul_pow, ← mul_add]
  exact add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl (combined (by decide))) le_rfl)

open ShrincsGolfCandidate.S2795.Budgets (ev_bind ev_pure)

/-- Direct failure estimate under lazy random-oracle sampling.
Charge either exhaustion of all trials or `k+1` disallowed hits before a good one. -/
theorem search_failure {β : Type} (inp : ℕ → Query)
    (dec : BitVec 256 → Option β) (ok : β → Bool) (bound : ℕ)
    (hi : ∀ s t, s < bound → t < bound → inp s = inp t → s = t)
    (m q : ENNReal)
    (hm : Pr[fun u => ¬ ∃ v, dec u = some v ∧ ok v = true |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = m)
    (hq : Pr[fun u => ¬ dec u = none ∧ ¬ (∃ v, dec u = some v ∧ ok v = true) |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      q * Pr[fun u => ¬ dec u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]) :
    ∀ fuel i k, i + fuel ≤ bound → ∀ c : RCache, (∀ s, i ≤ s → s < bound → c (inp s) = none) →
      Pr[fun x => x.1 = none | roRun (searchSkipM inp dec ok fuel i k) c] ≤
        m ^ fuel + q ^ (k + 1) := by
  classical
  let no := Pr[fun u => dec u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]
  let bad := Pr[fun u => ¬ dec u = none ∧ ¬ (∃ v, dec u = some v ∧ ok v = true) |
    ($ᵗ BitVec 256 : ProbComp (BitVec 256))]
  have split : no + bad = m := by
    rw [← hm]
    unfold no bad
    rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
    refine tsum_congr fun u => ?_
    by_cases h : dec u = none <;> simp [h]
  have step : no * q + bad ≤ q := by
    refine (add_le_add le_rfl hq).trans ?_
    rw [probEvent_not_uniform, mul_comm no, ← mul_add]
    unfold no
    rw [add_tsub_cancel_of_le probEvent_le_one, mul_one]
  intro fuel
  induction fuel with
  | zero =>
    intro i k _ c _
    rw [pow_zero]
    exact probEvent_le_one.trans le_self_add
  | succ fuel ih =>
    intro i k hb c hc
    have fresh (u : BitVec 256) (s : ℕ) (hs : i + 1 ≤ s) (hsb : s < bound) :
        (c.cacheQuery (inp i) u) (inp s) = none := by
      rw [QueryCache.cacheQuery_of_ne]
      · exact hc s (by omega) hsb
      · intro e; have := hi s i hsb (by omega) e; omega
    rw [search_succ, roRun_bind, roRun_hQuery, ← expectedValue_ite_one, ev_bind,
      expectedValue_ro_fresh _ _ (hc i le_rfl (by omega))]
    refine le_trans (ev_split3_le (fun u => dec u = none) (fun u => ∃ v, dec u = some v ∧ ok v = true)
      (m ^ fuel + q ^ (k + 1)) 0 (m ^ fuel + q ^ k) _ ?_) ?_
    · intro u
      dsimp only
      rw [expectedValue_ite_one]
      cases e : dec u with
      | none =>
        simp only [if_true]
        exact ih (i + 1) k (by omega) _ (fresh u)
      | some v =>
        cases hv : ok v with
        | true => simp [hv, roRun_pure]
        | false =>
          have h : ¬ ∃ v', some v = some v' ∧ ok v' = true := by
            rintro ⟨x, e, h⟩
            cases e
            simp [hv] at h
          simp only [reduceCtorEq, if_false, hv, Bool.false_eq_true, h]
          cases k with
          | zero =>
            rw [pow_zero]
            exact probEvent_le_one.trans le_add_self
          | succ k => exact ih (i + 1) k (by omega) _ (fresh u)
    · rw [mul_zero, add_zero]
      change no * _ + bad * _ ≤ _
      calc
        _ = (no + bad) * m ^ fuel + (no * q + bad) * q ^ k := by rw [pow_succ]; ring
        _ ≤ m * m ^ fuel + q * q ^ k := by
          rw [split]
          exact add_le_add le_rfl (mul_le_mul' step le_rfl)
        _ = _ := by rw [pow_succ' m, pow_succ' q]

theorem counter_failure (p : Pos) (sib : Node) (roots : Node × Node)
    (ch : RCache) (hfresh : ∀ i, i < CR 0 → ch (input p roots i) = none) :
    Pr[fun x => x.1 = none | roRun (counterM p sib roots) ch] ≤ qE (failFactor 0) := by
  have ht : sib.toNat % CT 0 < CT 0 := Nat.mod_lt _ (by decide)
  exact (search_failure (input p roots) (hit 0 (sib.toNat % CT 0)) (HT.validDigits 0)
    (CR 0) (input_inj p roots) _ _ (pr_miss (by decide) ht) (pr_skip (by decide) ht)
    (CR 0) 0 SKIP_K (Nat.zero_add _).le ch (fun i _ hi => hfresh i hi)).trans (combined (by decide))

end ShrincsGolfCandidate.Match.Tapered.Contest.Counter

namespace ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind compBlocks_pure compBlocks_seqM seqM)
open ShrincsGolfCandidate.S2769 (grpCalls grpLeaves nGrps fullU)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

section SavedCosts
open scoped BigOperators
open ShrincsGolfCandidate.S2769.BudU (grp_sum)

def leafBill (l : Nat) := L l * (w l - 1) + 1
def savedBill (p : Pos) (l : Nat) := grpCalls l (sibIndex p l / 12) + leafBill l

theorem saved_cost (h : Hash) (seed : Seed) (p : Pos) (l : Nat) :
    compBlocks h (saveM seed p l) = savedBill p l := by
  simp only [saveM, compBlocks_bind, coeffs_cost, buildLeaf_cost h _ _ _ _ (empty_digits _),
    compBlocks_pure, Nat.add_zero, savedBill, leafBill]

theorem saved_bound (p : Pos) (l : Nat) :
    savedBill p l ≤ L l * (w l - 1) + 1 + 13 := by
  unfold savedBill grpCalls grpLeaves leafBill
  omega

theorem sib_lt (p : Pos) {l : Nat} (hl : l < 4) : sibIndex p l < S2769.htN l := by
  have h := Path.leaf_lt p l
  have hN : N l = S2769.htN l ∧ N l % 2 = 0 := by interval_cases l <;> decide
  have hxor : ∀ i n : ℕ, n % 2 = 0 → i < n → i ^^^ 1 < n := by
    intro i n he hi
    have hd : (i ^^^ 1) / 2 = i / 2 := by simpa using Nat.xor_div_two (a := i) (b := 1)
    omega
  rw [← hN.1]
  exact hxor _ _ hN.2 h

/-- Exact conservation of calls, even when the sibling lies in a short
last group. Each coefficient block and each leaf is paid for once. -/
theorem remaining_cost (h : Hash) (seed : Seed) (p : Pos) {l : Nat} (hl : l < 3)
    (ds : List Nat) (hd : DigitsLt l ds) (s : Saved) :
    compBlocks h (remainingM seed p l ds s) + savedBill p l =
      N l * (L l * (w l - 1) + 1) + prfCalls (N l) := by
  have hp := sib_lt p (l := l) (by omega)
  have e : savedBill p l = ∑ g ∈ Finset.range (nGrps l),
      if sibIndex p l / 12 = g then grpCalls l g + leafBill l else 0 := by
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by unfold nGrps; omega))]
    rfl
  have hsum : (∑ g ∈ Finset.range (nGrps l), (grpCalls l g + grpLeaves l g * leafBill l)) =
      N l * (L l * (w l - 1) + 1) + prfCalls (N l) := by
    interval_cases l <;> decide +kernel
  rw [← hsum, remainingM, compBlocks_bind, compBlocks_pure, compBlocks_seqM, Nat.add_zero, e,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Nat.zero_add, ← grp_sum (g := g) (C := leafBill l) hp]
  have e2 (co : List Nat) :
      compBlocks h (seqM (fun j =>
        if sibIndex p l = 12*g+j then pure s.leaf else
          buildLeafM (atLeaf p l (12*g+j)) l co (if 12*g+j = HT.leaf p l then ds else []))
        (grpLeaves l g) 0) =
      ∑ j ∈ Finset.range (grpLeaves l g), if sibIndex p l = 12*g+j then 0 else leafBill l := by
    rw [compBlocks_seqM]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.zero_add]
    split
    · rfl
    · apply buildLeaf_cost
      split
      · exact hd
      · exact empty_digits _
  rw [compBlocks_bind, e2]
  split
  · rw [compBlocks_pure]; omega
  · rw [coeffs_cost]; omega

end SavedCosts

namespace Budget
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_bind onlyQueries_pure
  zSign one_le_zSign V_map V_bind_le V_of_compBlocks_le roRun_preserves_fresh RCache)
open ShrincsGolfCandidate.S2769.BudU (pl_seq)
open ShrincsGolfCandidate.S2769.Bud (askU)
open scoped ENNReal
local notation "Moment" => ShrincsGolfCandidate.S2795.Budgets.V

theorem save_plain (seed : Seed) (p : Pos) (l : Nat) :
    OnlyQueries Plain (saveM seed p l) := by
  rw [saveM]
  exact onlyQueries_bind (coeffs_plain ..) fun _ =>
    onlyQueries_bind (build_plain ..) fun _ => onlyQueries_pure _ _

theorem remaining_plain (seed : Seed) (p : Pos) (l : Nat) (ds : List Nat) (s : Saved) :
    OnlyQueries Plain (remainingM seed p l ds s) := by
  rw [remainingM]
  refine onlyQueries_bind (pl_seq (fun _ => ?_) _ _) (fun _ => onlyQueries_pure _ _)
  refine onlyQueries_bind ?_ (fun _ => pl_seq (fun _ => ?_) _ _)
  · split
    · exact onlyQueries_pure _ _
    · exact coeffs_plain ..
  · dsimp only
    split
    · exact onlyQueries_pure _ _
    · exact build_plain ..

theorem cached_uses_ask60 (seed : Seed) (p : Pos) (l : ℕ) (s : Saved) (ds : List ℕ) (above : Node) :
    cachedTreeM seed p l s ds above = (do
      let leaves ← remainingM seed p l ds s
      let ctx := context p l (leaves.map Leaf.node)
      let target := above.toNat % CT (l + 1)
      (fun
        | none => none
        | some (q, a) =>
          let i := HT.leaf p l
          let path := topPath p l q
          let opening := OpenLayer.mk (leaves.getD (i ^^^ 1) default).node path.1 path.2
            ((leaves.getD i default).chains.map Chain.cut)
          some (opening, (hit (l + 1) target a).getD [])) <$>
        askU fullU (up ctx p l) (judge (l + 1) target) (treeShape l) (ht l)) := by
  unfold cachedTreeM
  congr 1
  funext leaves
  simp only [map_eq_bind_pure_comp, askU, bind_assoc]
  congr 1
  funext pair
  cases pair with
  | none => simp
  | some q =>
    simp [up, ask, nodes, Function.comp_def]

attribute [local irreducible] cachedTreeM remainingM treeShape

/-- The cached attempt pays for one complete leaf set, including the
sibling built before the word search and all its PRF coefficients. -/
theorem cached_tree_moment (seed : Seed) (p : Pos) {l : Nat} (hl : l < 3)
    (s : Saved) (ds : List Nat) (hd : DigitsLt l ds) (above : Node) (ch : RCache)
    (hf : FreshLayer p l ch) :
    zSign ^ savedBill p l * Moment zSign (cachedTreeM seed p l s ds above) ch ≤
      ENNReal.ofReal (SrN (l+1) / 10^10) * zSign ^ (treeBase l + X_cheb4 l) := by
  let rem := fixedLeaves l - savedBill p l
  have cost (h : Hash) : compBlocks h (remainingM seed p l ds s) + savedBill p l = fixedLeaves l :=
    remaining_cost h seed p hl ds hd s
  have hnum : treeBase l + X_cheb4 l = savedBill p l + rem + Cost.signingCalls l := by
    have hb : savedBill p l ≤ fixedLeaves l := (Nat.le_add_left _ _).trans (cost (fun _ => 0)).le
    unfold rem treeBase Cost.signingCalls
    unfold fixedLeaves at hb ⊢
    omega
  rw [cached_uses_ask60, hnum, pow_add, pow_add, ← mul_assoc,
    mul_comm _ (zSign ^ savedBill p l * zSign ^ rem), mul_assoc, mul_assoc]
  refine mul_le_mul' le_rfl ((V_bind_le zSign _ _ ch _ ?_).trans
    (mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ rem (fun h => ?_) ch) le_rfl))
  · intro y hy
    rw [V_map]
    refine Cost.contest_ask60 hl p _ above y.2 ?_
    intro k i n a b
    exact roRun_preserves_fresh (remaining_plain seed p l ds s) (search_separate p l _ k i n a b)
      ch (hf k i n a b) _ hy
  · have := cost h
    unfold rem
    omega

end Budget
end ShrincsGolfCandidate.Match.Tapered.Contest

set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 100000
namespace ShrincsGolfCandidate.Match.Tapered.Contest.Offers
open Finset BigOperators ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open ShrincsGolfCandidate.Match.Cost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_hQuery)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_bind compBlocks_pure evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Budgets
open scoped ENNReal BigOperators

open ShrincsGolfCandidate.S2795 (SKIP_K)

/-- Exhaust a list of offered inputs. A failed word costs a skip,
while a miss consumes just one offer. -/
def lost {ι : Type} (A : Judge) (f : ι → Ans) : List ι → Nat → Bool
  | [], _ => true
  | i :: is, j =>
    if A (f i) then false else if A.stop j (f i) then true else lost A f is (A.left j (f i))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private theorem ex_coord {V : Type} [Fintype V] [Nonempty V] (i : ι) (φ : V → ℝ) (H : (ι → V) → ℝ) (hH : ∀ f v, H (Function.update f i v) = H f) : 𝔼 f, φ (f i) * H f = (𝔼 v, φ v) * 𝔼 f, H f := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  set e := (Equiv.funSplitAt i V).symm
  have e1 : ∀ p, e p i = p.1 := fun p => by simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have e2 : ∀ p, H (e p) = H (e (v0, p.2)) := fun p => by
    rw [← hH (e p) v0]
    congr 1
    funext j
    by_cases h : j = i
    · subst h; simp [e1]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, h]
  rw [← ex_equiv e, ← ex_equiv e H, ex_prod, ex_prod]
  simp only [e1]
  have : ∀ v, 𝔼 g, H (e (v, g)) = 𝔼 g, H (e (v0, g)) := fun v => expect_congr rfl fun g _ => e2 (v, g)
  simp only [this, ← mul_expect, ← expect_mul, Fintype.expect_const]


omit [Fintype ι] in
private theorem lost_update (A : Judge) (f : ι → Ans) (i : ι) (a : Ans) :
    ∀ I : List ι, i ∉ I → ∀ j, lost A (Function.update f i a) I j = lost A f I j
  | [], _, _ => rfl
  | x :: xs, hx, j => by
    rw [List.mem_cons, not_or] at hx
    rw [lost, lost, Function.update_of_ne (Ne.symm hx.1), lost_update A f i a xs hx.2]

noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0
noncomputable def idle (A : Judge) (a : Ans) := bit (!A a && !A.bad a)
noncomputable def declined (A : Judge) (a : Ans) := bit (!A a && A.bad a)
noncomputable def atSkip (A : Judge) (f : ι → Ans) (I : List ι) : Nat → ℝ
  | 0 => 1
  | j+1 => bit (lost A f I j)

theorem lost_bound (A : Judge) (m q : ℝ) (hm : 0 ≤ m) (hq : 0 ≤ q)
    (h1 : (𝔼 a, idle A a) + (𝔼 a, declined A a) = m)
    (h2 : (𝔼 a, idle A a) * q + (𝔼 a, declined A a) ≤ q) :
    ∀ I : List ι, I.Nodup → ∀ j : ℕ, (𝔼 f : ι → Ans, bit (lost A f I j)) ≤ m ^ I.length + q ^ (j+1)
  | [], _, _ => by
    simp only [lost, bit, if_true, Fintype.expect_const, List.length_nil, pow_zero]
    exact le_add_of_nonneg_right (by positivity)
  | i :: I, hI, j => by
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hI
    have split (f : ι → Ans) : bit (lost A f (i :: I) j) =
        idle A (f i) * bit (lost A f I j) + declined A (f i) * atSkip A f I j := by
      cases j <;> cases h : A (f i) <;> cases e : A.bad (f i) <;>
        simp [idle, declined, atSkip, lost, Judge.left, Judge.stop, h, e, bit]
    have ex1 (f : ι → Ans) (a : Ans) : bit (lost A (Function.update f i a) I j) = bit (lost A f I j) := by
      rw [lost_update _ _ _ _ _ hi]
    have ex2 (f : ι → Ans) (a : Ans) : atSkip A (Function.update f i a) I j = atSkip A f I j := by
      cases j with
      | zero => rfl
      | succ k => rw [atSkip, atSkip, lost_update _ _ _ _ _ hi]
    have hskip : (𝔼 f : ι → Ans, atSkip A f I j) ≤ m ^ I.length + q ^ j := by
      cases j with
      | zero => simp only [atSkip, Fintype.expect_const, pow_zero]; exact le_add_of_nonneg_left (by positivity)
      | succ k => exact lost_bound A m q hm hq h1 h2 I hn k
    have i0 : 0 ≤ 𝔼 a, idle A a := Finset.expect_nonneg fun a _ => by unfold idle bit; split <;> norm_num
    have d0 : 0 ≤ 𝔼 a, declined A a := Finset.expect_nonneg fun a _ => by unfold declined bit; split <;> norm_num
    simp only [split, Finset.expect_add_distrib]
    rw [ex_coord i _ _ ex1, ex_coord i _ _ ex2, List.length_cons]
    refine (add_le_add (mul_le_mul_of_nonneg_left (lost_bound A m q hm hq h1 h2 I hn j) i0)
      (mul_le_mul_of_nonneg_left hskip d0)).trans ?_
    calc
      _ = ((𝔼 a, idle A a) + (𝔼 a, declined A a)) * m ^ I.length +
          ((𝔼 a, idle A a) * q + (𝔼 a, declined A a)) * q ^ j := by rw [pow_succ]; ring
      _ ≤ _ := by
        rw [h1, pow_succ' m, pow_succ' q]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 (by positivity))
end

section
variable (h : Hash) (c : Ctx)

/-- A good tree feeds the lazy search exactly the prefix of the
discovery list that the independent table model examines. -/
private theorem try_lost (A : Judge) (rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))) {b N : Nat} {tl tr : Tr} {k : Nat} (hw : WFt (.join b N tl tr))
    (hg : Gd h c (.join b N tl tr) k 0) : ∀ (n j m : Nat) (H : Half), Flt h c b tl tr k 0 m (ta h c b tl tr k 0 m) H → m + n ≤ (D h c b tl tr k 0).length →
    evalWithAnswerFn h (S2769.tryM c A rest b tl tr k n j H) = none →
    lost A (fun p : Node × Node => h (c.ask k 0 0 p.1 p.2))
      (((D h c b tl tr k 0).drop m).take n) j = true := by
  intro n
  induction n with
  | zero =>
    intro j m H e hm _
    simp [lost]
  | succ n ih =>
    intro j m H e hm he
    obtain ⟨-, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * 0)) (next_spec h c tr (k - 1) (2 * 0 + 1)) m (tl.cap + tr.cap) H _ e
      (fun s' hs' => (((lt_tauH _ _ _ _ _).1 hs').2).le) (Nat.le_add_right _ _)
    rw [S2769.tryM, evalWithAnswerFn_bind] at he
    generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H) = y at p2 he
    obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
    rcases p2 with ⟨_, o2, s, f1, f2⟩ | ⟨_, _, _, _, f3⟩
    swap
    · have := f3 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hg.1.1 hg.1.2 hg.2.1 hg.2.2.1
      omega
    dsimp only at o2 f1
    obtain ⟨t1, t2, t3⟩ := fl_ta h c f1 o2 f2
    obtain ⟨p, q', rfl⟩ := List.exists_cons_of_ne_nil o2
    have hq := f1.q
    rw [List.drop_eq_getElem_cons (by omega), List.map_cons] at hq
    obtain ⟨hp, hq'⟩ := List.cons.inj hq
    have hD : (D h c b tl tr k 0)[m]? = some (p.1.val, p.2.val) := by
      have a : ((D h c b tl tr k 0).take (m + 1))[m]? = (D h c b tl tr k 0)[m]? := List.getElem?_take_of_lt (Nat.lt_succ_self m)
      have tk : (D h c b tl tr k 0).take (m + 1) = (disc (agree b) (E h c tl (k - 1) (2 * 0)) (E h c tr (k - 1) (2 * 0 + 1)) s).take (m + 1) := take_disc _ _ _ t1 t2
      rw [← a, tk, List.getElem?_take_of_lt (Nat.lt_succ_self m), List.getElem?_eq_getElem (by omega), ← hp]; rfl
    obtain ⟨hm', eD⟩ := List.getElem?_eq_some_iff.1 hD
    rw [List.drop_eq_getElem_cons hm', eD, List.take_succ_cons, lost]
    have fl : Flt h c b tl tr k 0 (m + 1) (ta h c b tl tr k 0 (m + 1)) ⟨l', r', xs', ys', q'⟩ := by
      rw [t3]
      exact ⟨f1.l, f1.r, f1.xs, f1.ys, hq', f1.gx, f1.gy, fun p hp => f1.gq p (List.mem_cons_of_mem _ hp), f1.lx, f1.ly, t2⟩
    dsimp only at he ⊢
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at he
    split_ifs at he ⊢
    · rw [evalWithAnswerFn_pure] at he
      cases he
    · rfl
    · exact ih _ _ _ fl (by omega) he

theorem full_lost (A : Judge) {b n : Nat} {tl tr : Tr} {k : Nat} (hw : WFt (.join b n tl tr))
    (hg : Gd h c (.join b n tl tr) k 0)
    (he : evalWithAnswerFn h (fullU c A (.join b n tl tr) k) = none) :
    lost A (orcT h c (.join b n tl tr) k 0).2
      (lst merkleNodeOf rsd (shp (.join b n tl tr)) (orcT h c (.join b n tl tr) k 0).1) SKIP_K = true := by
  obtain ⟨_, _, _, _, i0⟩ := inv_init h c (.join b n tl tr) k 0
  have eL : lst merkleNodeOf rsd (shp (.join b n tl tr)) (orcT h c (.join b n tl tr) k 0).1 = (D h c b tl tr k 0).take n := by
    rw [D, E_eq h c tl, E_eq h c tr, agree_eq]; rfl
  rw [eL]
  rw [fullU, searchU] at he
  exact try_lost h c A _ hw hg n SKIP_K 0 _ i0 (by have := hg.2.2.2; omega) he
end

section
variable {α : Type} (c : Ctx)

open Classical in
/-- The functions below the root and the message function are uniform and independent. -/
private theorem ev_orcU {t : Tr} {k : Nat} (hc : AskInjAt c t k 0) (hf : Fits t k) {c0 : RCache} (h0 : Fresh c t k c0) (h2 : ∀ x, c0 (iq c t k 0 x) = none) (Q : Finset Query)
    (hQ : ∀ x, cq c t k 0 x ∈ Q) (hQ2 : ∀ x, iq c t k 0 x ∈ Q) (F : Orc Node Ans (shp t) × (Inp Node (shp t) → Ans) → ℝ) (hF : ∀ o, 0 ≤ F o) :
    expectedValue (tableDraw Q) (fun g => ENNReal.ofReal (F (orcT (extend Q c0 g) c t k 0))) = ENNReal.ofReal (Finset.univ.expect F) := by
  rw [ev_table Q (fun g => F (orcT (extend Q c0 g) c t k 0)) fun _ => hF _]
  congr 1
  let E := (Equiv.sumArrowEquivProdArrow (Cel (shp t)) (Inp Node (shp t)) Ans).trans ((ce (shp t)).prodCongr (Equiv.refl _))
  have he : Function.Injective (Sum.elim (fun x => (⟨cq c t k 0 x, hQ x⟩ : Q)) fun x => ⟨iq c t k 0 x, hQ2 x⟩) := by
    refine Function.Injective.sumElim (fun x y e => cq_inj c t k 0 hc hf (Subtype.ext_iff.1 e)) (fun x y e => iq_inj c t k 0 hc (Subtype.ext_iff.1 e)) fun x y e => ?_
    obtain ⟨j, i', n, a, b, g, g', e1⟩ := cq_at c t k 0 hf x
    obtain ⟨n', a', b', g2, e2⟩ := iq_at c t k 0 y
    have e := Subtype.ext_iff.1 e
    simp only [e1, e2] at e
    have := (hc _ _ _ _ _ _ _ _ _ _ g' g2 e).1
    omega
  rw [← ex_equiv E F, ← ex_pull (V := Ans) id bal_id _ he fun f => F (E f)]
  refine Finset.expect_congr rfl fun g _ => congrArg F ?_
  rw [orcT_eq]
  refine Prod.ext (congrArg (ce (shp t)) (funext fun x => ?_)) (funext fun x => ?_)
  · simp [extend, h0 x, hQ x]
  · simp [extend, h2 x, hQ2 x, E]

end

open Classical in
theorem failure_from_table (A : Judge) (m q : ℝ) (hm : 0 ≤ m) (hq : 0 ≤ q)
    (h1 : (𝔼 a, idle A a) + (𝔼 a, declined A a) = m)
    (h2 : (𝔼 a, idle A a) * q + (𝔼 a, declined A a) ≤ q)
    {α : Type} (p : OracleComp HashSpec (Option α)) {c : Ctx} {t : Tr} {k : ℕ}
    (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t)
    (hg : ∀ h : Hash, Gd h c t k 0 → evalWithAnswerFn h p = none →
      lost A (orcT h c t k 0).2 (lst merkleNodeOf rsd (shp t) (orcT h c t k 0).1) SKIP_K = true)
    {ch : RCache} (h0 : ∀ j i n a b, ch (c.ask j i n a b) = none) :
    Pr[fun x => x.1 = none | roRun p ch] ≤ ENNReal.ofReal
      (errG (1 / 2 ^ 126) (shp t) + (m ^ (shp t).cap + q ^ (SKIP_K + 1))) := by
  let Q := footprint p ∪ (Finset.univ.image (cq c t k 0) ∪ Finset.univ.image (iq c t k 0))
  let F : Orc Node Ans (shp t) × (Inp Node (shp t) → Ans) → ℝ := fun o =>
    (if ¬ Goodn merkleNodeOf rsd (shp t) o.1 then 1 else 0) +
    (if Goodn merkleNodeOf rsd (shp t) o.1 then bit (lost A o.2 (lst merkleNodeOf rsd (shp t) o.1) SKIP_K) else 0)
  have ht : ∀ x, ch (iq c t k 0 x) = none := by cases t <;> intro x <;> exact h0 ..
  rw [← expectedValue_ite_one, ev_run p Q Finset.subset_union_left ch (fun x => if x = none then 1 else 0)]
  refine le_trans (expectedValue_mono _ fun g => ?_) ((ev_orcU c hc hf (fresh_of h0 _ _) ht Q
    (fun x => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
    (fun x => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
    F (fun o => by simp only [F, bit]; split_ifs <;> norm_num)).le.trans (ENNReal.ofReal_le_ofReal ?_))
  · by_cases he : evalWithAnswerFn (extend Q ch g) p = none
    · have hgood := hg (extend Q ch g)
      by_cases h : Goodn merkleNodeOf rsd (shp t) (orcT (extend Q ch g) c t k 0).1
      · simp [he, F, h, bit, hgood ((Gd_iff _ c t k 0).2 h) he]
      · simp [he, F, h]
    · simp [he]
  · simp only [F, Finset.expect_add_distrib]
    refine add_le_add (le_trans (le_of_eq ?_) (good_fail merkleNodeOf rsd (1 / 2 ^ 126)
      share_merkle (shp t) hw.shp hb.bal)) ?_
    · rw [ShrincsGolfCandidate.Match.ex_prod, pr]
      exact Finset.expect_congr rfl fun o _ => by by_cases g : Goodn merkleNodeOf rsd (shp t) o <;> simp [g]
    · rw [ShrincsGolfCandidate.Match.ex_prod]
      refine Finset.expect_le Finset.univ_nonempty ?_
      · intro o _
        by_cases h : Goodn merkleNodeOf rsd (shp t) o
        · simp only [h, if_true]
          have hx := lost_bound A m q hm hq h1 h2 _ (Goodn.nodup _ _ h) SKIP_K
          rw [Goodn.len _ _ h] at hx
          exact hx
        · simp only [h, if_false, Fintype.expect_const]
          positivity

open ShrincsGolfCandidate.S2795.Budgets.SignV (card_low_carry qE qE_mono qE_pow)
noncomputable def miss (l : ℕ) : ℝ := 1 - (Counter.share l : ℝ)
noncomputable def raw (l : ℕ) : ℝ := ((KH * NX l : ℕ) : ℝ) / 2 ^ 144

theorem miss_nn {l : ℕ} (hl : l < 4) : 0 ≤ miss l :=
  sub_nonneg.mpr (by exact_mod_cast Counter.share_le hl)

theorem raw_mean {l t : ℕ} (hl : l < 4) (ht : t < CT l) :
    (𝔼 a : Ans, if (hit l t a).isSome then (1 : ℝ) else 0) = raw l := by
  have hroom : KH * CT l * NX l ≤ 2 ^ 144 := by interval_cases l <;> decide
  have hc := card_low_carry hroom ht (fun _ => True)
  have hlo (a : Ans) : S2795.hWotsX a = a.toNat % 2 ^ 144 := by
    rw [S2795.hWotsX, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  simp only [hlo, and_true, Finset.filter_true, Finset.card_range] at hc
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  have e : (Finset.univ.filter fun a : Ans => (hit l t a).isSome = true) =
      Finset.univ.filter fun a : Ans =>
        a.toNat % 2 ^ 144 < KH * CT l * NX l ∧ a.toNat % 2 ^ 144 / NX l % CT l = t := by
    apply Finset.filter_congr
    intro a _
    unfold hit
    dsimp only
    split_ifs with h <;> simp_all
  rw [e, hc, Fintype.card_bitVec, raw]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem means {l t : ℕ} (hl : l < 4) (hl0 : 0 < l) (ht : t < CT l) :
    (𝔼 a, idle (judge l t) a) + (𝔼 a, declined (judge l t) a) = miss l ∧
    (𝔼 a, idle (judge l t) a) * (1 / 60) + (𝔼 a, declined (judge l t) a) ≤ 1 / 60 := by
  have hg : (𝔼 a : Ans, bit (judge l t a)) = (Counter.share l : ℝ) := by
    rw [show (𝔼 a : Ans, bit (judge l t a)) = _ from Cost.judge_mean hl hl0 ht, Counter.share, Tt]
    norm_num
  have hi : (𝔼 a, idle (judge l t) a) + raw l = 1 := by
    rw [← raw_mean hl ht, ← Finset.expect_add_distrib]
    refine (Finset.expect_congr rfl (g := fun _ => (1 : ℝ)) ?_).trans (Fintype.expect_const _)
    intro a _
    have he (x : Option (List ℕ)) :
        bit (!x.any (HT.validDigits l) && !x.any (fun ds => !HT.validDigits l ds)) +
          (if x.isSome then (1 : ℝ) else 0) = 1 := by
      cases x with
      | none => simp [bit]
      | some ds => cases h : HT.validDigits l ds <;> simp [bit, h]
    exact he (hit l t a)
  have hsum : (𝔼 a, idle (judge l t) a) + (𝔼 a, declined (judge l t) a) +
      (Counter.share l : ℝ) = 1 := by
    rw [← hg, ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    refine (Finset.expect_congr rfl (g := fun _ => (1 : ℝ)) ?_).trans (Fintype.expect_const _)
    intro a _
    unfold idle declined bit
    cases h : (judge l t).ok a <;> cases hx : (judge l t).bad a <;> simp
  have he : 59 * raw l ≤ 60 * (Counter.share l : ℝ) := by
    have hn : 59 * (KH * NX l) ≤ 60 * (KH * NS l) := by interval_cases l <;> decide
    unfold raw Counter.share
    push_cast
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  unfold miss
  constructor <;> linarith

theorem extra_tries {l : ℕ} (hl : l < 3) :
    miss (l+1) ^ 100 ≤ 599 / 600 := by
  have h1 : 2 ^ 144 ≤ KH * NS (l+1) * 57000 := by interval_cases l <;> decide
  have h2 : (2 : ℝ) ^ 144 ≤ ((KH * NS (l+1) : ℕ) : ℝ) * 57000 := by exact_mod_cast h1
  have hx : miss (l+1) ≤ 56999 / 57000 := by
    unfold miss Counter.share
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    linarith
  refine (pow_le_pow_left₀ (miss_nn (by omega)) hx 100).trans ?_
  norm_num

theorem err_budget {l : ℕ} (hl : l < 3) :
    errG (1 / 2 ^ 126) (Cost.tr l) ≤ (1 / 2 ^ (B (l+1) + 10)) + 1 / 2 ^ 86 := by
  have hs : (sqs (Cost.tr l) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast Cost.sqs_le l (by omega)
  refine (errG_le (by positivity) _).trans (add_le_add ?_ ?_)
  · interval_cases l
    · exact Cost.err0
    · exact Cost.err1
    · exact Cost.err2
  · exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans (by norm_num)

theorem numeric {l : ℕ} (hl : l < 3) :
    errG (1 / 2 ^ 126) (Cost.tr l) + (miss (l+1) ^ mT l + (1 / 60) ^ (SKIP_K + 1)) ≤
      1 / 2 ^ B (l+1) := by
  have hmiss : miss (l+1) ^ CR (l+1) ≤ 1 / 2 ^ B (l+1) := by
    have he := Counter.miss_pow (l := l+1) (by omega)
    unfold qE at he
    rw [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] at he
    change ENNReal.ofReal (miss (l+1)) ^ CR (l+1) ≤ ENNReal.ofReal (1 / 2 ^ B (l+1)) at he
    rw [← ENNReal.ofReal_pow (miss_nn (l := l+1) (by omega))] at he
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
  rw [mT, pow_add]
  refine (add_le_add (err_budget hl) (add_le_add (mul_le_mul hmiss (extra_tries hl)
    (pow_nonneg (miss_nn (by omega)) _) (by positivity)) le_rfl)).trans ?_
  interval_cases l <;> norm_num [B, SKIP_K]

theorem search_failure {l : ℕ} (hl : l < 3) {t : Tr} {c : Ctx} {k : ℕ}
    (ht : shp t = Cost.tr l) (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t)
    {a : ℕ} (ha : a < CT (l+1)) (ch : RCache) (h0 : ∀ j i n x y, ch (c.ask j i n x y) = none) :
    Pr[fun x => x.1 = none | roRun (fullU c (judge (l+1) a) t k) ch] ≤
      ENNReal.ofReal (1 / 2 ^ B (l+1)) := by
  obtain ⟨e1, e2⟩ := means (by omega) (by omega) ha
  obtain ⟨b, left, right, hroot⟩ := Cost.offer_root l hl
  refine (failure_from_table (judge (l+1) a) _ _ (miss_nn (by omega)) (by positivity)
    e1 e2 _ hc hf hw hb ?_ h0).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro h hg he
    cases t with
    | tip r => cases ht.trans hroot
    | join b' n tl tr => exact full_lost h c _ hw hg he
  · rw [ht, show (Cost.tr l).cap = mT l by rw [hroot]; rfl]
    exact numeric hl

/-- This bound includes exhaustion of the offers, running out of skips,
short lists and collisions. It holds for every carry and every leaf list. -/
theorem full_failure (p : Pos) {l : ℕ} (hl : l < 3) (xs : List Node) (above : Node)
    (ch : RCache) (hfresh : Budget.FreshLayer p l ch) :
    Pr[fun x => x.1 = none | roRun (fullU (up (context p l xs) p l)
      (judge (l+1) (above.toNat % CT (l+1))) (treeShape l) (ht l)) ch] ≤
        ENNReal.ofReal (1 / 2 ^ B (l+1)) := by
  obtain ⟨hf, hw, hb, -⟩ := okb_sound (Budget.wellformed l (by omega)).1
  have hct : 0 < CT (l+1) := by interval_cases l <;> decide
  exact search_failure hl (Cost.contest_shape l) (Budget.up_inj p l hl xs) hf hw hb
    (Nat.mod_lt _ hct) ch hfresh

theorem cached_failure (seed : Seed) (p : Pos) {l : ℕ} (hl : l < 3)
    (s : Saved) (ds : List ℕ) (above : Node) (ch : RCache) (hf : Budget.FreshLayer p l ch) :
    Pr[fun x => x.1 = none | roRun (cachedTreeM seed p l s ds above) ch] ≤
        ENNReal.ofReal (1 / 2 ^ B (l+1)) := by
  rw [cachedTreeM, roRun_bind]
  refine probEvent_bind_le_of_forall_le fun y hy => ?_
  have hf' : Budget.FreshLayer p l y.2 := fun k i n a b =>
    roRun_preserves_fresh (Budget.remaining_plain seed p l ds s)
      (Budget.search_separate p l [] k i n a b) ch (hf k i n a b) y hy
  rw [roRun_bind]
  refine (probEvent_bind_le_probEvent ?_).trans (full_failure p hl _ above y.2 hf')
  rintro ⟨o,c⟩ _ ho
  cases o with
  | none => exact (ho rfl).elim
  | some q =>
    dsimp only
    classical
    rw [roRun_bind]
    simp only [roRun_pure]
    aesop

private theorem blocks_map (h : Hash) {α β : Type} (g : α → β) (x : OracleComp HashSpec α) :
    compBlocks h (g <$> x) = compBlocks h x := by
  rw [map_eq_bind_pure_comp, compBlocks_bind]
  simp only [Function.comp_apply, compBlocks_pure, Nat.add_zero]

theorem cached_hard (h : Hash) (seed : Seed) (p : Pos) {l : ℕ} (hl : l < 3)
    (s : Saved) (ds : List ℕ) (hd : DigitsLt l ds) (above : Node) :
    compBlocks h (cachedTreeM seed p l s ds above) + savedBill p l ≤
      treeBase l + HB l + mT l + 1 := by
  rw [Budget.cached_uses_ask60, compBlocks_bind]
  dsimp only
  rw [blocks_map]
  have ha := Cost.hardAsk60 hl (Cost.contest_shape l) (Budget.one_up p l
    ((evalWithAnswerFn h (remainingM seed p l ds s)).map Leaf.node))
    (judge (l+1) (above.toNat % CT (l+1))) (ht l) h
  have hc := remaining_cost h seed p hl ds hd s
  unfold Cost.offerCap at ha
  unfold treeBase
  omega

section
local notation "Weight" => S2795.Budgets.V
theorem count_le {α : Type} {p : OracleComp HashSpec α} {c : RCache} {C : Nat} (hC : ∀ h : Hash, compBlocks h p ≤ C) {x : (α × Nat) × RCache}
    (hx : x ∈ support (roRun (countBlocks p) c)) : x.1.2 ≤ C := by
  obtain ⟨h, _, hh⟩ := (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support (countBlocks p) c x.1).mpr ⟨x.2, hx⟩
  rw [← hh, evalWithAnswerFn_countBlocks]
  exact hC h

open Classical in
theorem V_two {z : ℝ≥0∞} (hz : 1 ≤ z) {β γ : Type} (p : OracleComp HashSpec (Option β)) (K : Option β → OracleComp HashSpec γ) (c : RCache) {C : Nat} (hC : ∀ h : Hash, compBlocks h p ≤ C)
    {f Bs Bf : ℝ≥0∞} (hf : Pr[fun x => x.1 = none | roRun p c] ≤ f) (hs : ∀ q, ∀ x ∈ support (roRun p c), x.1 = some q → Weight z (K (some q)) x.2 ≤ Bs)
    (hn : ∀ x ∈ support (roRun p c), x.1 = none → Weight z (K none) x.2 ≤ Bf) : Weight z (p >>= K) c ≤ Weight z p c * Bs + z ^ C * f * Bf := by
  have e1 : expectedValue (roRun (countBlocks p) c) (fun x => if x.1.1 = none then (1 : ℝ≥0∞) else 0) ≤ f := by
    refine le_trans (le_of_eq ?_) hf
    set Q := footprint (countBlocks p) ∪ footprint p
    rw [ev_run (countBlocks p) Q Finset.subset_union_left c fun r => if r.1 = none then 1 else 0]
    simp only [evalWithAnswerFn_countBlocks]
    rw [← ev_run p Q Finset.subset_union_right c fun r => if r = none then 1 else 0, probEvent_eq_tsum_ite]
    unfold expectedValue
    exact tsum_congr fun x => by by_cases hx : x.1 = none <;> simp only [hx, if_true, if_false, mul_one, mul_zero]
  rw [V_bind_eq]
  refine (expectedValue_mono_of_support (h := fun x : (Option β × Nat) × RCache => z ^ x.1.2 * Bs + z ^ C * Bf * if x.1.1 = none then 1 else 0) fun x hx => ?_).trans ?_
  · have hm : (x.1.1, x.2) ∈ support (roRun p c) := mem_support_roRun_of_count _ p c x hx
    have hc : x.1.2 ≤ C := count_le hC hx
    rcases h : x.1.1 with _ | q
    · rw [if_pos rfl, mul_one]
      exact (mul_le_mul' (pow_le_pow_right₀ hz hc) (hn _ hm h)).trans le_add_self
    · exact (mul_le_mul' le_rfl (hs q _ hm h)).trans le_self_add
  · rw [expectedValue_add, expectedValue_mul_const, ev_const_mul]
    refine add_le_add le_rfl ?_
    rw [mul_right_comm (z ^ C) f]
    exact mul_le_mul' le_rfl e1

end

/-- Extend the exact cached moment through a continuation, separately
charging a retry only when this layer actually fails. -/
theorem cached_split {γ : Type} (seed : Seed) (p : Pos) {l : ℕ} (hl : l < 3)
    (s : Saved) (ds : List ℕ) (hd : DigitsLt l ds) (above : Node)
    (ch : RCache) (hfresh : Budget.FreshLayer p l ch)
    (K : Option (OpenLayer × List ℕ) → OracleComp HashSpec γ) (X Y : ENNReal)
    (hs : ∀ a, ∀ x ∈ support (roRun (cachedTreeM seed p l s ds above) ch),
      x.1 = some a → S2795.Budgets.V zSign (K (some a)) x.2 ≤ X)
    (hn : ∀ x ∈ support (roRun (cachedTreeM seed p l s ds above) ch),
      x.1 = none → S2795.Budgets.V zSign (K none) x.2 ≤ Y) :
    zSign ^ savedBill p l * S2795.Budgets.V zSign (cachedTreeM seed p l s ds above >>= K) ch ≤
      ENNReal.ofReal (SrN (l+1) / 10^10) * zSign ^ (treeBase l + X_cheb4 l) * X +
      zSign ^ (treeBase l + HB l + mT l + 1) * ENNReal.ofReal (1 / 2 ^ B (l+1)) * Y := by
  let C := treeBase l + HB l + mT l + 1
  have hc (h : Hash) := cached_hard h seed p hl s ds hd above
  have hb : savedBill p l ≤ C := (Nat.le_add_left ..).trans (hc (fun _ => 0))
  have ht (h : Hash) : compBlocks h (cachedTreeM seed p l s ds above) ≤ C - savedBill p l :=
    Nat.le_sub_of_add_le (hc h)
  refine (mul_le_mul' le_rfl (V_two one_le_zSign _ K ch ht
    (cached_failure seed p hl s ds above ch hfresh) hs hn)).trans ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc _ _ Y, ← mul_assoc _ _ (ENNReal.ofReal _), ← pow_add,
    Nat.add_sub_of_le hb]
  exact add_le_add (mul_le_mul' (Budget.cached_tree_moment seed p hl s ds hd above ch hfresh) le_rfl) le_rfl

end ShrincsGolfCandidate.Match.Tapered.Contest.Offers

namespace ShrincsGolfCandidate.Match.Tapered.Contest.Retry
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun roRun_bind roRun_pure roRun_hQuery OnlyQueries
  onlyQueries_bind onlyQueries_pure onlyQueries_hQuery onlyQueries_mono roRun_preserves_fresh
  mem_support_ro zSign one_le_zSign V_bind_le V_pure V_of_compBlocks_le)
open ShrincsGolfCandidate.S2795.Scheme (searchSkipM seqM compBlocks)
open ShrincsGolfCandidate.S2769 (searchM fullU)
open scoped ENNReal BigOperators
set_option Elab.async false
set_option exponentiation.threshold 1024
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
local notation "Weight" => S2795.Budgets.V

/-- Level d owns the word for leaf d and, for positive d, the parent
calls in the tree immediately below it. The index is the whole suffix
of the position, including all its higher leaves. -/
def key (p : Pos) (d : ℕ) := p.val / HT.span d

theorem key_next (p : Pos) (d : ℕ) : key p (d+1) = key p d / N d := by
  rw [key, HT.span, key, Nat.div_div_eq_div_mul]

theorem key_here (p : Pos) (d : ℕ) : key p d = HT.leaf p d + N d * key p (d+1) := by
  rw [key_next]
  exact (Nat.mod_add_div _ _).symm

theorem key_mono {p p' : Pos} {d d' : ℕ} (hd : d ≤ d') (e : key p d = key p' d) :
    key p d' = key p' d' := by
  induction hd with
  | refl => exact e
  | step _ ih => rw [key_next, key_next, ih]

inductive Own (p : Pos) : ℕ → Query → Prop
  | word (d n : ℕ) (a b : Node) (hd : d < 4) :
      Own p d (asQuery (HT.wordBlock p d n (a,b)))
  | parent (d i k n : ℕ) (a b : Node) (hd : d < 4) :
      Own p (d+1) (asQuery (HT.parent d (HT.tree p d) i k n (a,b)))

theorem Own.tag {p : Pos} {d : ℕ} {q : Query} (h : Own p d q) :
    q.2.toNat % 256 = 7 ∨ q.2.toNat % 256 = 8 := by
  cases h with
  | word => exact Or.inr (Budget.tag 8 _ _ _ _ _ _ _ _ _ (by decide))
  | parent => exact Or.inl (Budget.tag 7 _ _ _ _ _ _ _ _ _ (by decide))

theorem Own.not_plain {p : Pos} {d : ℕ} {q : Query} (h : Own p d q) :
    ¬ Budget.Plain q := fun hp => h.tag.elim hp.2.1 hp.2.2

/-- Only the low fields are needed for separation. There are deliberately
no bounds on the query's node index, height or nonce for the parent case. -/
private theorem word_bits (p : Pos) {d : ℕ} (hd : d < 4) (n : ℕ) (a b : Node) :
    (asQuery (HT.wordBlock p d n (a,b))).2.toNat % 2^57 =
      8 + 256 * (d + 4 * (HT.tree p d + 2^37 * HT.leaf p d)) := by
  have := Address.tree_lt p d
  have := Address.leaf_lt p d
  simp only [asQuery, HT.wordBlock, HT.block, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (show 2^57 ∣ 2^512 by decide)]
  omega

private theorem parent_bits (p : Pos) {d : ℕ} (hd : d < 4) (i k n : ℕ) (a b : Node) :
    (asQuery (HT.parent d (HT.tree p d) i k n (a,b))).2.toNat % 2^47 =
      7 + 256 * (d + 4 * HT.tree p d) := by
  have := Address.tree_lt p d
  simp only [asQuery, HT.parent, HT.block, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (show 2^47 ∣ 2^512 by decide)]
  omega

theorem Own.unique {p p' : Pos} {d d' : ℕ} {q : Query} (h : Own p d q) (h' : Own p' d' q) :
    d = d' ∧ key p d = key p' d' := by
  generalize eq : q = r at h'
  cases h <;> cases h'
  · rename_i n a b hi n' a' b' hj
    have e := congrArg (fun x : Query => x.2.toNat % 2^57) eq
    rw [word_bits p hi, word_bits p' hj] at e
    have h1 := Address.tree_lt p d
    have h2 := Address.tree_lt p' d'
    have e1 : d = d' := by omega
    subst d'
    rw [key_here p, key_here p']
    have ht : key p (d+1) = key p' (d+1) := show HT.tree p d = HT.tree p' d by omega
    have hl : HT.leaf p d = HT.leaf p' d := by omega
    rw [hl, ht]
    exact ⟨rfl,rfl⟩
  · have e := congrArg (fun x : Query => x.2.toNat % 256) eq
    simp only [HT.wordBlock, HT.parent, Budget.tag 8 _ _ _ _ _ _ _ _ _ (by decide),
      Budget.tag 7 _ _ _ _ _ _ _ _ _ (by decide)] at e
    contradiction
  · have e := congrArg (fun x : Query => x.2.toNat % 256) eq
    simp only [HT.wordBlock, HT.parent, Budget.tag 8 _ _ _ _ _ _ _ _ _ (by decide),
      Budget.tag 7 _ _ _ _ _ _ _ _ _ (by decide)] at e
    contradiction
  · rename_i i i1 k n a b hi j i2 k' n' a' b' hj
    have e := congrArg (fun x : Query => x.2.toNat % 2^47) eq
    rw [parent_bits p hi, parent_bits p' hj] at e
    change i+1 = j+1 ∧ HT.tree p i = HT.tree p' j
    omega

open Budget (Plain)
attribute [local irreducible] OnlyQueries ftsSignM cachedTreeM counterM treeShape saveM remainingM
set_option maxHeartbeats 170000

theorem wire_plain (s : Site) (a b : Node) : OnlyQueries Plain (ask (wire s a b)) := by
  apply (onlyQueries_hQuery _ _).mpr
  change 5 ≤ (wire s a b).toNat % 256 ∧ (wire s a b).toNat % 256 ≠ 7 ∧ (wire s a b).toNat % 256 ≠ 8
  rw [wire_tag]
  decide

theorem table_plain {α : Type} [Inhabited α] (f : ℕ → OracleComp HashSpec α)
    (hf : ∀ i, OnlyQueries Plain (f i)) (n : ℕ) : OnlyQueries Plain (table f n) := by
  induction n with
  | zero => exact onlyQueries_pure _ _
  | succ n ih =>
    rw [table]
    exact onlyQueries_bind ih fun _ => onlyQueries_bind (hf _) fun _ => onlyQueries_pure _ _

theorem walk_plain (s : Site) (n i : ℕ) (x : Node) :
    OnlyQueries Plain (walk ask s n i x) := by
  induction n generalizing i x with
  | zero => exact onlyQueries_pure _ _
  | succ n ih =>
    rw [walk]
    exact onlyQueries_bind (wire_plain ..) fun _ => ih _ _

theorem step_plain (s : Site) (e : Fin 7) (x : Node) :
    OnlyQueries Plain (save ask s e x) := by
  rw [save]
  exact onlyQueries_bind (walk_plain ..) fun _ =>
    onlyQueries_bind (walk_plain ..) fun _ => onlyQueries_pure _ _

theorem rounds_plain (r : Route) (seed : Seed) (n : ℕ) :
    OnlyQueries Plain (ftsRoundsM ask r seed n) := by
  induction n with
  | zero =>
    rw [ftsRoundsM]
    refine onlyQueries_bind (table_plain _ (fun _ => wire_plain ..) _) fun prf => ?_
    refine onlyQueries_bind (table_plain _ (fun i => ?_) _) fun _ => onlyQueries_pure _ _
    rw [bottomCell]
    exact onlyQueries_bind (step_plain ..) fun _ =>
      onlyQueries_bind (wire_plain ..) fun _ => onlyQueries_pure _ _
  | succ n ih =>
    rw [ftsRoundsM]
    refine onlyQueries_bind ih fun row =>
      onlyQueries_bind (table_plain _ (fun i => step_plain ..) _) fun ends =>
        onlyQueries_bind (table_plain _ (fun i => ?_) _) fun _ => onlyQueries_pure _ _
    rw [parentCell]
    exact onlyQueries_bind (wire_plain ..) fun _ => onlyQueries_pure _ _

theorem fts_plain (r : Route) (seed : Seed) : OnlyQueries Plain (ftsSignM ask r seed) := by
  rw [ftsSignM]
  exact onlyQueries_bind (rounds_plain ..) fun _ => onlyQueries_pure _ _

theorem opening_plain (t : Top) (p : Pos) (ds : List ℕ) :
    OnlyQueries Plain (openTopM t p ds) := by
  rw [openTopM]
  exact onlyQueries_bind (S2769.BudU.pl_seq (fun _ => Budget.walk_plain ..) _ _) fun _ =>
    onlyQueries_pure _ _

theorem counter_only (p : Pos) (sib : Node) (roots : Node × Node) :
    OnlyQueries (Own p 0) (counterM p sib roots) := by
  unfold counterM
  generalize CR 0 = fuel
  generalize S2795.SKIP_K = k
  suffices ∀ i, OnlyQueries (Own p 0) (searchSkipM (fun ctr => asQuery (HT.wordBlock p 0 ctr roots))
      (hit 0 (sib.toNat % CT 0)) (HT.validDigits 0) fuel i k) from this 0
  induction fuel generalizing k with
  | zero => intro i; exact onlyQueries_pure _ _
  | succ n ih =>
    intro i
    rw [S2795.Budgets.SignV.search_succ]
    refine onlyQueries_bind ((onlyQueries_hQuery ..).mpr (Own.word _ _ _ _ (by decide))) fun a => ?_
    cases hit 0 (sib.toNat % CT 0) a with
    | none => exact ih _ _
    | some ds =>
      dsimp only
      split
      · exact onlyQueries_pure _ _
      · cases k with
        | zero => exact onlyQueries_pure _ _
        | succ k => exact ih _ _

theorem up_only (p : Pos) {l : ℕ} (hl : l < 3) (xs : List Node)
    (k i n : ℕ) (a b : Node) : Own p (l+1) ((up (context p l xs) p l).ask k i n a b) := by
  simp only [up]
  split
  · exact Own.word _ _ _ _ (by omega)
  · exact Own.parent _ _ _ _ _ _ (by omega)

theorem cached_only (seed : Seed) (p : Pos) {l : ℕ} (hl : l < 3)
    (s : Saved) (ds : List ℕ) (above : Node) :
    OnlyQueries (fun q => Plain q ∨ Own p (l+1) q) (cachedTreeM seed p l s ds above) := by
  rw [cachedTreeM]
  refine onlyQueries_bind (onlyQueries_mono (fun _ => Or.inl) (Budget.remaining_plain ..))
    fun ys => ?_
  refine onlyQueries_bind (S2769.BudU.only_full (fun k i n a b => Or.inr (up_only p hl _ k i n a b)) _ _ _)
    fun res => ?_
  cases res with
  | none => exact onlyQueries_pure _ _
  | some q =>
    exact onlyQueries_bind ((onlyQueries_hQuery ..).mpr (Or.inr (Own.word _ _ _ _ (by omega))))
      fun _ => onlyQueries_pure _ _

def FreshAt (p : Pos) (d : ℕ) (c : RCache) := ∀ q, Own p d q → c q = none

/-- Query history of one attempt up to, but excluding, stage `limit`.
The reference cache already contains this trial's digest. -/
def Keep (p : Pos) (limit : ℕ) (start c : RCache) : Prop :=
  ∀ q, start q = none → ¬ Plain q → (∀ d < limit, ¬ Own p d q) → c q = none

variable {p : Pos} {j k : ℕ} {start c : RCache}

theorem Keep.refl (p : Pos) (c : RCache) : Keep p 0 c c := fun _ h _ _ => h

theorem Keep.mono (h : Keep p j start c) (hj : j ≤ k) : Keep p k start c :=
  fun q hq hp ho => h q hq hp (fun d hd => ho d (hd.trans_le hj))

theorem Keep.plain {α : Type} {a : OracleComp HashSpec α} (h : Keep p j start c)
    (ha : OnlyQueries Plain a) (x : α × RCache) (hx : x ∈ support (roRun a c)) :
    Keep p j start x.2 := fun q hq hp ho =>
  roRun_preserves_fresh ha hp c (h q hq hp ho) x hx

theorem Keep.step {α : Type} {a : OracleComp HashSpec α} (h : Keep p j start c)
    (ha : OnlyQueries (fun q => Plain q ∨ Own p j q) a)
    (x : α × RCache) (hx : x ∈ support (roRun a c)) :
    Keep p (j+1) start x.2 := fun q hq hp ho =>
  roRun_preserves_fresh ha (fun v => v.elim hp (ho j (by omega))) c
    (h.mono (Nat.le_succ j) q hq hp ho) x hx

theorem Keep.next (h : Keep p j start c) (hf : FreshAt p j start) : FreshAt p j c :=
  fun q hq => h q (hf q hq) hq.not_plain fun _ hd hdq => hd.ne (hdq.unique hq).1

theorem Keep.write (h : Keep p (j+1) start c) {q : Query} (ho : Own p j q) (a : Answer) :
    Keep p (j+1) start (c.cacheQuery q a) := by
  intro q' he hp hn
  rw [QueryCache.cacheQuery_of_ne]
  · exact h q' he hp hn
  · rintro rfl
    exact hn j (by omega) ho

theorem FreshAt.layer {l : ℕ} (hl : l < 3) (h : FreshAt p (l+1) c) :
    Budget.FreshLayer p l c := fun i n m a b => h _ (up_only p hl [] i n m a b)

def usablePos (b3 : List ℕ) (b2 : List (ℕ × ℕ)) (p : Pos) : Prop :=
  HT.leaf p 3 ∉ b3 ∧ (HT.leaf p 3, HT.leaf p 2) ∉ b2

/-- Rejected attempts only taint the low positions already tried.
A failure at level three excludes its entire top branch. A failure
at level two excludes only the corresponding pair of upper leaves. -/
structure Inv (msg : Message) (r : Salt) (trial : ℕ)
    (b3 : List ℕ) (b2 : List (ℕ × ℕ)) (old : List ℕ) (c : RCache) : Prop where
  future : ∀ i : Trial, trial ≤ i.val → c (Scan.scanQuery msg r i) = none
  lower : ∀ p, key p 1 ∉ old → ∀ d < 2, FreshAt p d c
  second : ∀ p, usablePos b3 b2 p → FreshAt p 2 c
  third : ∀ p, HT.leaf p 3 ∉ b3 → FreshAt p 3 c

theorem from_top (seed : Seed) (p : Pos) (d : ℕ) (hd : d < 4) {q : Query} (ho : Own p d q) :
    OnlyQueries (fun x => x ≠ q) (makeTopM seed) := by
  rw [makeTopM]
  refine onlyQueries_bind (onlyQueries_mono (fun x hx e => ho.not_plain (e ▸ hx))
    (Budget.leaves_plain ..)) fun ys => ?_
  refine onlyQueries_bind ?_ fun _ => onlyQueries_pure _ _
  apply S2769.BudU.only_search
  intro k i n a b e
  have hp : Own ⟨0,by decide⟩ 4 ((context ⟨0,by decide⟩ 3 (ys.map Leaf.node)).ask k i n a b) :=
    Own.parent 3 _ _ _ _ _ (by decide)
  exact hd.ne (ho.unique (e ▸ hp)).1

theorem start_fresh {sk : SecretKey} {msg : Message} {t : Top} {r : Salt}
    (h : Budget.Start sk msg t r c) (p : Pos) (d : ℕ) (hd : d < 4) : FreshAt p d c := by
  obtain ⟨ch, a, ht, ha, -⟩ := h
  intro q hq
  have htop : ch q = none :=
    roRun_preserves_fresh (from_top _ p d hd hq) (fun h => h rfl) ∅ rfl _ ht
  have hsalt : OnlyQueries (fun x => x.2.toNat % 256 = 2) (ask (saltBlock (S2795.skPrfOf sk) msg)) :=
    (onlyQueries_hQuery ..).mpr (Budget.salt_tag ..)
  exact roRun_preserves_fresh hsalt (by have := hq.tag; omega) ch htop _ ha

theorem initial {sk : SecretKey} {msg : Message} {t : Top} {r : Salt}
    (h : Budget.Start sk msg t r c) : Inv msg r 0 [] [] [] c :=
  ⟨fun i _ => h.fresh _, fun q _ d hd => start_fresh h q d (by omega),
    fun q _ => start_fresh h q 2 (by decide), fun q _ => start_fresh h q 3 (by decide)⟩

set_option maxHeartbeats 800000
variable {msg : Message} {r : Salt} {b3 : List ℕ} {b2 : List (ℕ × ℕ)} {old : List ℕ}

theorem scan_tag (msg : Message) (r : Salt) (i : Trial) :
    (Scan.scanQuery msg r i).2.toNat % 256 = 3 := Budget.msg_tag _ _

theorem Inv.advance {i : Trial} (h : Inv msg r i.val b3 b2 old c) (a : Answer) :
    Inv msg r (i.val+1) b3 b2 old (c.cacheQuery (Scan.scanQuery msg r i) a) := by
  have carry (p : Pos) (d : ℕ) (hf : FreshAt p d c) :
      FreshAt p d (c.cacheQuery (Scan.scanQuery msg r i) a) := by
    intro q ho
    rw [QueryCache.cacheQuery_of_ne]
    · exact hf q ho
    · rintro rfl
      have := ho.tag
      rw [scan_tag] at this
      omega
  refine ⟨?_, fun p hp d hd => carry p d (h.lower p hp d hd),
    fun p hp => carry p _ (h.second p hp),fun p hp => carry p _ (h.third p hp)⟩
  intro u hu
  rw [QueryCache.cacheQuery_of_ne]
  · exact h.future _ (by omega)
  · intro e
    have := Scan.scan_inj msg r e
    subst u
    omega

theorem eq_leaf {p q : Pos} {d : ℕ} (e : key p d = key q d) :
    HT.leaf p d = HT.leaf q d := congrArg (· % N d) e

theorem Inv.reject {l : ℕ} (hl : l ≤ 3) (h : Inv msg r j b3 b2 old start)
    (hk : Keep p (l+1) start c) :
    Inv msg r j (if l = 3 then HT.leaf p 3 :: b3 else b3)
      (if l = 2 then (HT.leaf p 3,HT.leaf p 2)::b2 else b2) (key p 1::old) c := by
  have next (p' : Pos) (d : ℕ) (hf : FreshAt p' d start)
      (diff : d ≤ l → key p d ≠ key p' d) : FreshAt p' d c := by
    intro q ho
    refine hk q (hf q ho) ho.not_plain ?_
    intro i hi hiq
    obtain ⟨e,he⟩ := hiq.unique ho
    subst i
    exact diff (by omega) he
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    refine hk _ (h.future i hi) ?_ ?_
    · unfold Plain
      rw [scan_tag]
      decide
    · intro d _ ho
      have := ho.tag
      rw [scan_tag] at this
      omega
  · intro p' hp d hd
    rw [List.mem_cons,not_or] at hp
    exact next p' d (h.lower p' hp.2 d hd) fun _ e => hp.1 (key_mono (by omega) e.symm)
  · intro p' hp
    have g : usablePos b3 b2 p' := by
      unfold usablePos at *
      split_ifs at hp <;> (try simp only [List.mem_cons,not_or] at hp) <;> tauto
    refine next p' 2 (h.second p' g) ?_
    intro hv he
    have h3 := eq_leaf (key_mono (show 2 ≤ 3 by decide) he)
    have h2 := eq_leaf he
    unfold usablePos at hp
    have : l = 2 ∨ l = 3 := by omega
    rcases this with rfl|rfl <;> simp [h3,h2] at hp
  · intro p' hp
    have g : HT.leaf p' 3 ∉ b3 := by
      split_ifs at hp <;> (try simp only [List.mem_cons, not_or] at hp) <;> tauto
    refine next p' 3 (h.third p' g) ?_
    intro hv he
    have : l = 3 := by omega
    simp [this,eq_leaf he] at hp

/-- The accepted query and the subsequent repeated read see the same answer. -/
theorem cached_valid (seed : Seed) (p : Pos) (l : ℕ) (s : Saved) (ds : List ℕ) (above : Node)
    {x : Option (OpenLayer × List ℕ) × RCache}
    (hx : x ∈ support (roRun (cachedTreeM seed p l s ds above) c)) (o : OpenLayer) (ys : List ℕ)
    (e : x.1 = some (o,ys)) : HT.validDigits (l+1) ys = true := by
  obtain ⟨h, _, hh⟩ := (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support
    (cachedTreeM seed p l s ds above) c x.1).mpr ⟨x.2, hx⟩
  rw [← hh, cachedTreeM, evalWithAnswerFn_bind, evalWithAnswerFn_bind] at e
  generalize eq : evalWithAnswerFn h (fullU ..) = out at e
  cases out with
  | none => cases e
  | some q =>
    obtain ⟨-,zs,hy,hok⟩ := SearchProof.up_good h _ p l _ q eq
    dsimp only at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, ask, S2795.Scheme.evalWithAnswerFn_hQuery, hy,
      Option.getD_some, Option.some.injEq, Prod.mk.injEq] at e
    exact e.2 ▸ hok

theorem counter_valid (p : Pos) (sib : Node) (roots : Node × Node)
    {x : Option (ℕ × List ℕ) × RCache} (hx : x ∈ support (roRun (counterM p sib roots) c))
    (ctr : ℕ) (ds : List ℕ) (e : x.1 = some (ctr,ds)) : HT.validDigits 0 ds = true := by
  obtain ⟨h, _, hh⟩ := (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support
    (counterM p sib roots) c x.1).mpr ⟨x.2,hx⟩
  exact (counter_spec h p sib roots (hh.trans e)).2.1

attribute [local irreducible] attemptM openTopM siblingM signLoopM

theorem attempt_exit (seed : Seed) (t : Top) (n : Nonce) (d : Digest)
    {l : ℕ} (hx : (Sum.inl l, c) ∈ support (roRun (attemptM seed t n d) start)) :
    l ≤ 3 ∧ Keep d.1 (l+1) start c := by
  rw [attemptM, roRun_bind, mem_support_bind_iff] at hx
  obtain ⟨y, hy, hx⟩ := hx
  have h0 := (Keep.refl d.1 start).plain (Budget.save_plain ..) y hy
  rw [roRun_bind, mem_support_bind_iff] at hx
  obtain ⟨z, hz, hx⟩ := hx
  have h0' := h0.plain (fts_plain ..) z hz
  rw [roRun_bind, mem_support_bind_iff] at hx
  obtain ⟨⟨v,c0⟩, hv, hx⟩ := hx
  have h1 : Keep d.1 1 start c0 := h0'.step
    (onlyQueries_mono (fun _ => Or.inr) (counter_only ..)) _ hv
  rcases v with _ | ⟨ctr,ds⟩
  · simp only [roRun_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inl.injEq] at hx
    obtain ⟨rfl,rfl⟩ := hx
    exact ⟨by decide,h1⟩
  dsimp only at hx
  rw [roRun_bind, mem_support_bind_iff] at hx
  obtain ⟨u, hu, hx⟩ := hx
  have h1' := h1.plain (Budget.save_plain ..) u hu
  rw [roRun_bind, mem_support_bind_iff] at hx
  obtain ⟨⟨v1,c1⟩, hv1, hx⟩ := hx
  have h2 : Keep d.1 2 start c1 := h1'.step (cached_only _ _ (l := 0) (by decide) ..) _ hv1
  rcases v1 with _ | ⟨a,xs⟩
  · simp only [roRun_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inl.injEq] at hx
    obtain ⟨rfl,rfl⟩ := hx
    exact ⟨by decide,h2⟩
  dsimp only at hx
  rw [roRun_bind, mem_support_bind_iff] at hx
  obtain ⟨w, hw, hx⟩ := hx
  have h2' := h2.plain (Budget.save_plain ..) w hw
  rw [roRun_bind, mem_support_bind_iff] at hx
  obtain ⟨⟨v2,c2⟩, hv2, hx⟩ := hx
  have h3 : Keep d.1 3 start c2 := h2'.step (cached_only _ _ (l := 1) (by decide) ..) _ hv2
  rcases v2 with _ | ⟨b,ys⟩
  · simp only [roRun_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inl.injEq] at hx
    obtain ⟨rfl,rfl⟩ := hx
    exact ⟨by decide,h3⟩
  dsimp only at hx
  rw [roRun_bind, mem_support_bind_iff] at hx
  obtain ⟨s, hs, hx⟩ := hx
  have hp : OnlyQueries Plain (siblingM seed t d.1 3) := by
    rw [siblingM, if_pos rfl]; exact onlyQueries_pure _ _
  have h3' := h3.plain hp s hs
  rw [roRun_bind, mem_support_bind_iff] at hx
  obtain ⟨⟨v3,c3⟩, hv3, hx⟩ := hx
  have h4 : Keep d.1 4 start c3 := h3'.step (cached_only _ _ (l := 2) (by decide) ..) _ hv3
  rcases v3 with _ | ⟨a3,zs⟩
  · simp only [roRun_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inl.injEq] at hx
    obtain ⟨rfl,rfl⟩ := hx
    exact ⟨by decide,h4⟩
  dsimp only at hx
  rw [roRun_bind, mem_support_bind_iff] at hx
  obtain ⟨_, _, hx⟩ := hx
  simp [roRun_pure] at hx

end ShrincsGolfCandidate.Match.Tapered.Contest.Retry

namespace ShrincsGolfCandidate.Match.Tapered.Contest.Retry
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun roRun_bind roRun_pure roRun_hQuery OnlyQueries
  onlyQueries_bind onlyQueries_pure onlyQueries_hQuery onlyQueries_mono roRun_preserves_fresh
  mem_support_ro zSign one_le_zSign V_bind_le V_pure V_of_compBlocks_le)
open ShrincsGolfCandidate.S2795.Scheme (searchSkipM seqM compBlocks)
open ShrincsGolfCandidate.S2769 (searchM fullU)
open scoped ENNReal BigOperators
set_option Elab.async false
set_option exponentiation.threshold 1024
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
local notation "Weight" => S2795.Budgets.V
open Budget (Plain)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono)
open ShrincsGolfCandidate.S2795 (REJ_CAP)
attribute [local irreducible] OnlyQueries ftsSignM cachedTreeM counterM treeShape saveM remainingM
  attemptM openTopM siblingM signLoopM decodeHMsgTarget
variable {p : Pos} {j : ℕ} {start c : RCache} {msg : Message} {r : Salt}
  {b3 : List ℕ} {b2 : List (ℕ × ℕ)} {old : List ℕ}

def rejected (x : (ℕ ⊕ Sig) × RCache) : Prop := ∃ l, x.1 = .inl l

noncomputable def gate (d : ℕ) := ENNReal.ofReal (1 / 2 ^ B d)

theorem bound_sum : qE (Counter.failFactor 0) + (gate 1 + (gate 2 + gate 3)) ≤
    ENNReal.ofReal (1 / 2 ^ 18) := by
  have h1 : Counter.failFactor 0 ≤ 1 / 2 ^ 19 + 1 / 2 ^ 30 := by decide +kernel
  refine (add_le_add (qE_mono h1) le_rfl).trans ?_
  unfold gate qE
  push_cast
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num [B])

theorem attempt_failure (seed : Seed) (t : Top) (n : Nonce) (d : Digest)
    (hf : ∀ i < 4, FreshAt d.1 i start) :
    Pr[rejected | roRun (attemptM seed t n d) start] ≤ ENNReal.ofReal (1 / 2 ^ 18) := by
  refine le_trans ?_ bound_sum
  rw [attemptM, roRun_bind]
  refine probEvent_bind_le_of_forall_le fun y hy => ?_
  have h0 := (Keep.refl d.1 start).plain (Budget.save_plain ..) y hy
  rw [roRun_bind]
  refine probEvent_bind_le_of_forall_le fun z hz => ?_
  have h0' := h0.plain (fts_plain ..) z hz
  have hc := Counter.counter_failure d.1 y.1.leaf.node z.1.roots z.2
    (fun i _ => h0'.next (hf 0 (by decide)) _ (Own.word _ _ _ _ (by decide)))
  rw [roRun_bind]
  refine (probEvent_bind_le_probEvent_add ?_).trans (add_le_add hc le_rfl)
  rintro ⟨v,c0⟩ hv ho
  have h1 : Keep d.1 1 start c0 := h0'.step
    (onlyQueries_mono (fun _ => Or.inr) (counter_only ..)) _ hv
  rcases v with _ | ⟨ctr,ds⟩
  · exact (ho rfl).elim
  dsimp only
  rw [roRun_bind]
  refine probEvent_bind_le_of_forall_le fun u hu => ?_
  have h1' := h1.plain (Budget.save_plain ..) u hu
  have hA := Offers.cached_failure seed d.1 (l := 0) (by decide) y.1 ds u.1.leaf.node u.2
    (FreshAt.layer (by decide) (h1'.next (hf 1 (by decide))))
  rw [roRun_bind]
  refine (probEvent_bind_le_probEvent_add ?_).trans (add_le_add hA le_rfl)
  rintro ⟨v1,c1⟩ hv1 ho1
  have h2 : Keep d.1 2 start c1 := h1'.step (cached_only _ _ (l := 0) (by decide) ..) _ hv1
  rcases v1 with _ | ⟨a,xs⟩
  · exact (ho1 rfl).elim
  dsimp only
  rw [roRun_bind]
  refine probEvent_bind_le_of_forall_le fun w hw => ?_
  have h2' := h2.plain (Budget.save_plain ..) w hw
  have hB := Offers.cached_failure seed d.1 (l := 1) (by decide) u.1 xs w.1.leaf.node w.2
    (FreshAt.layer (by decide) (h2'.next (hf 2 (by decide))))
  rw [roRun_bind]
  refine (probEvent_bind_le_probEvent_add ?_).trans (add_le_add hB le_rfl)
  rintro ⟨v2,c2⟩ hv2 ho2
  have h3 : Keep d.1 3 start c2 := h2'.step (cached_only _ _ (l := 1) (by decide) ..) _ hv2
  rcases v2 with _ | ⟨b,ys⟩
  · exact (ho2 rfl).elim
  dsimp only
  rw [roRun_bind]
  refine probEvent_bind_le_of_forall_le fun s hs => ?_
  have hp : OnlyQueries Plain (siblingM seed t d.1 3) := by
    rw [siblingM, if_pos rfl]; exact onlyQueries_pure _ _
  have h3' := h3.plain hp s hs
  have hC := Offers.cached_failure seed d.1 (l := 2) (by decide) w.1 ys s.1 s.2
    (FreshAt.layer (by decide) (h3'.next (hf 3 (by decide))))
  rw [roRun_bind]
  refine (probEvent_bind_le_probEvent ?_).trans hC
  rintro ⟨v3,c3⟩ _ ho3
  rcases v3 with _ | ⟨a3,zs⟩
  · exact (ho3 rfl).elim
  dsimp only
  rw [roRun_bind]
  simp only [roRun_pure]
  simp [rejected]

def failed (l : ℕ) (x : (ℕ ⊕ Sig) × RCache) : Prop := x.1 = .inl l

/-- The two upper layers retain their fresh rejection bounds even after a low
position has been visited. -/
theorem attempt_failure_upper (seed : Seed) (t : Top) (n : Nonce) (d : Digest)
    {l : ℕ} (hl : l = 2 ∨ l = 3) (h2fresh : FreshAt d.1 2 start)
    (h3fresh : FreshAt d.1 3 start) :
    Pr[failed l | roRun (attemptM seed t n d) start] ≤ gate l := by
  classical
  have h0ne : (0 : ℕ) ≠ l := by omega
  have h1ne : (1 : ℕ) ≠ l := by omega
  rw [attemptM, roRun_bind]
  refine probEvent_bind_le_of_forall_le fun y hy => ?_
  have h0 := (Keep.refl d.1 start).plain (Budget.save_plain ..) y hy
  rw [roRun_bind]
  refine probEvent_bind_le_of_forall_le fun z hz => ?_
  have h0' := h0.plain (fts_plain ..) z hz
  rw [roRun_bind]
  refine probEvent_bind_le_of_forall_le ?_
  rintro ⟨v,c0⟩ hv
  have h1 : Keep d.1 1 start c0 := h0'.step
    (onlyQueries_mono (fun _ => Or.inr) (counter_only ..)) _ hv
  rcases v with _ | ⟨ctr,ds⟩
  · simp [roRun_pure, probEvent_pure, failed, h0ne]
  dsimp only
  rw [roRun_bind]
  refine probEvent_bind_le_of_forall_le fun u hu => ?_
  have h1' := h1.plain (Budget.save_plain ..) u hu
  rw [roRun_bind]
  refine probEvent_bind_le_of_forall_le ?_
  rintro ⟨v1,c1⟩ hv1
  have h2 : Keep d.1 2 start c1 := h1'.step (cached_only _ _ (l := 0) (by decide) ..) _ hv1
  rcases v1 with _ | ⟨a,xs⟩
  · simp [roRun_pure, probEvent_pure, failed, h1ne]
  dsimp only
  rw [roRun_bind]
  refine probEvent_bind_le_of_forall_le fun w hw => ?_
  have h2' := h2.plain (Budget.save_plain ..) w hw
  rw [roRun_bind]
  rcases hl with rfl | rfl
  · have hB := Offers.cached_failure seed d.1 (l := 1) (by decide) u.1 xs w.1.leaf.node w.2
      (FreshAt.layer (by decide) (h2'.next h2fresh))
    refine (probEvent_bind_le_probEvent ?_).trans hB
    rintro ⟨v2,c2⟩ _ ho2
    rcases v2 with _ | ⟨b,ys⟩
    · exact (ho2 rfl).elim
    dsimp only
    rw [roRun_bind]
    apply le_antisymm ?_ zero_le
    refine probEvent_bind_le_of_forall_le fun _ _ => ?_
    rw [roRun_bind]
    refine probEvent_bind_le_of_forall_le ?_
    rintro ⟨v3,c3⟩ _
    rcases v3 with _ | ⟨a3,zs⟩
    · simp [roRun_pure, probEvent_pure, failed]
    dsimp only
    rw [roRun_bind]
    simp [roRun_pure, failed]
  · refine probEvent_bind_le_of_forall_le ?_
    rintro ⟨v2,c2⟩ hv2
    have h3 : Keep d.1 3 start c2 := h2'.step (cached_only _ _ (l := 1) (by decide) ..) _ hv2
    rcases v2 with _ | ⟨b,ys⟩
    · simp [roRun_pure, probEvent_pure, failed]
    dsimp only
    rw [roRun_bind]
    refine probEvent_bind_le_of_forall_le fun s hs => ?_
    have hp : OnlyQueries Plain (siblingM seed t d.1 3) := by
      rw [siblingM, if_pos rfl]; exact onlyQueries_pure _ _
    have h3' := h3.plain hp s hs
    have hC := Offers.cached_failure seed d.1 (l := 2) (by decide) w.1 ys s.1 s.2
      (FreshAt.layer (by decide) (h3'.next h3fresh))
    rw [roRun_bind]
    refine (probEvent_bind_le_probEvent ?_).trans hC
    rintro ⟨v3,c3⟩ _ ho3
    rcases v3 with _ | ⟨a3,zs⟩
    · exact (ho3 rfl).elim
    dsimp only
    rw [roRun_bind]
    simp [roRun_pure, failed]

def decoded (t : Pos → Carry) (a : Answer) : Prop :=
  ∃ d, decodeHMsgTarget t a = some d

def inGroup (t : Pos → Carry) (d : ℕ) (ks : List ℕ) (a : Answer) : Prop :=
  ∃ v, decodeHMsgTarget t a = some v ∧ key v.1 d ∈ ks

def mult := routes * copies
def acc : ℚ := ((positions * mult : ℕ) : ℚ) / 2^256

theorem decoded_probability (t : Pos → Carry) :
    Pr[decoded t | ($ᵗ Answer : ProbComp Answer)] = qE acc := by
  classical
  have h : (Finset.univ.filter (decoded t)) = Finset.univ.image (targetAnswer t) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, decoded, (target_bijection t).2]
  rw [S2795.Budgets.SignV.pr_unif, h, Finset.card_image_of_injective _ ((target_bijection t).1),
    Finset.card_univ, acc]
  have he := S2795.Budgets.SignV.qE_div (positions * mult) (b := 2^256) (by positivity)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at he
  rw [he]
  simp only [Digest, Pos, Fintype.card_prod, Fintype.card_fin, mult, Nat.mul_assoc]

/-- A list can contain repetitions. A suffix represents `span d` possible
positions and each position has exactly `routes * copies` accepted words. -/
theorem group_probability (t : Pos → Carry) (d : ℕ) (ks : List ℕ) :
    Pr[inGroup t d ks | ($ᵗ Answer : ProbComp Answer)] ≤
      ((ks.length * HT.span d * mult : ℕ) : ENNReal) / 2^256 := by
  classical
  let I := Fin (HT.span d) × Fin routes × Fin copies
  let f : ℕ × I → Answer := fun x =>
    targetAnswer t ((⟨(x.1 * HT.span d + x.2.1.val) % positions,
      Nat.mod_lt _ (by decide)⟩,x.2.2.1),x.2.2.2)
  have hpos : ∀ i : ℕ, 0 < HT.span i := by
    intro i
    induction i with
    | zero => exact Nat.zero_lt_one
    | succ i ih => exact Nat.mul_pos ih (by unfold N; split <;> decide)
  have sub : Finset.univ.filter (inGroup t d ks) ⊆ (ks.toFinset ×ˢ Finset.univ).image f := by
    intro a ha
    obtain ⟨⟨p,r⟩,hp,hk⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨u,hu⟩ := (target_spec t a (p,r)).mp hp
    let i : Fin (HT.span d) := ⟨p.val % HT.span d,Nat.mod_lt _ (hpos d)⟩
    refine Finset.mem_image.mpr ⟨(key p d,i,r,u),
      Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hk,Finset.mem_univ _⟩,?_⟩
    have he : (⟨(key p d * HT.span d + i.val) % positions,Nat.mod_lt _ (by decide)⟩ : Pos) = p := by
      apply Fin.ext
      change (p.val / HT.span d * HT.span d + p.val % HT.span d) % positions = p.val
      rw [Nat.div_add_mod',Nat.mod_eq_of_lt p.isLt]
    dsimp only [f]
    rw [he]
    exact hu
  rw [S2795.Budgets.SignV.pr_unif]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_univ]
  simp only [I, Fintype.card_prod, Fintype.card_fin, mult, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)

def rate : ℚ := 15 / (16 * (HMSG_T+1 : ℕ) : ℕ)
def δ : ℚ := 1 / 2^16
def κ : ℚ := (1 - rate) + rate * δ

theorem nonusable (t : Pos → Carry) (hb : b3.length + b2.length ≤ 25) :
    Pr[fun a => Scan.usable t b3 b2 a ≠ true | ($ᵗ Answer : ProbComp Answer)] ≤ qE (1 - rate) := by
  have h : qE rate ≤ Pr[fun a => Scan.usable t b3 b2 a | ($ᵗ Answer : ProbComp Answer)] := by
    have he := S2795.Budgets.SignV.qE_div 15 (b := 16 * (HMSG_T+1)) (by positivity)
    unfold rate
    norm_num only [Nat.cast_ofNat] at he
    rw [he]
    exact Scan.usable_probability _ _ _ hb
  rw [S2795.Budgets.probEvent_not_uniform (fun a => Scan.usable t b3 b2 a = true)]
  refine (tsub_le_tsub_left h _).trans ?_
  apply tsub_le_iff_right.mpr
  rw [← S2795.Budgets.SignV.qE_add (by decide +kernel : (0:ℚ) ≤ 1 - rate) (by decide +kernel),
    sub_add_cancel, S2795.Budgets.SignV.qE_one]

theorem adverse (t : Pos → Carry) (ho : old.length ≤ 25) :
    Pr[inGroup t 1 old | ($ᵗ Answer : ProbComp Answer)] +
      Pr[decoded t | ($ᵗ Answer : ProbComp Answer)] * ENNReal.ofReal (1 / 2^18) ≤
    qE rate * qE δ := by
  rw [decoded_probability]
  let upper : ℚ := ((25 * HT.span 1 * mult : ℕ) : ℚ) / 2 ^ 256
  have he : Pr[inGroup t 1 old | ($ᵗ Answer : ProbComp Answer)] ≤ qE upper := by
    refine (group_probability t 1 old).trans ?_
    have h := S2795.Budgets.SignV.qE_div (25 * HT.span 1 * mult) (b := 2^256) (by positivity)
    simp only [Nat.cast_pow,Nat.cast_ofNat] at h
    rw [show qE upper = _ from h]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ho))) _
  have h18 : ENNReal.ofReal (1 / 2^18) = qE (1 / 2^18) := by norm_num [qE]
  refine (add_le_add he le_rfl).trans ?_
  open S2795.Budgets.SignV in
    rw [h18, ← qE_mul (by decide +kernel : 0 ≤ acc), ← qE_mul (by decide +kernel : 0 ≤ rate),
      ← qE_add (by decide +kernel) (by decide +kernel)]
  apply qE_mono
  decide +kernel

open S2795.Budgets.SignV (qE_add qE_mul qE_pow qE_nat qE_one)

def retryCredits (left a b : ℕ) : ℕ := 2 * left + 1 - b - 2 * a

noncomputable def retryPotential (left a b : ℕ) : ENNReal :=
  qE (1 / 256) ^ retryCredits left a b

noncomputable def weightedTail (fuel left a b : ℕ) : ENNReal :=
  qE κ ^ fuel + retryPotential left a b

theorem retryCredits_stop {left a b l : ℕ} (h : stopRetry left a b l) :
    retryCredits left a b ≤ retryCharge l := by
  unfold stopRetry at h
  unfold retryCredits
  omega

theorem retryCredits_next {left a b l : ℕ} (h : ¬ stopRetry left a b l) :
    retryCredits left a b =
      retryCharge l + retryCredits (left-1) (if l = 3 then a+1 else a)
        (if l = 2 then b+1 else b) := by
  unfold stopRetry at h
  unfold retryCharge at h
  unfold retryCredits retryCharge
  split_ifs at * <;> omega

theorem retryPotential_cancel (k : ℕ) :
    (256 : ENNReal)^k * qE (1/256)^k = 1 := by
  rw [← mul_pow]
  have h : (256 : ENNReal) * qE (1/256) = 1 := by
    rw [show (256 : ENNReal) = qE 256 by norm_num [qE], ← qE_mul (by norm_num)]
    norm_num [qE]
  rw [h,one_pow]

theorem retryPotential_stop {left a b l : ℕ} (h : stopRetry left a b l) :
    1 ≤ (256 : ENNReal)^retryCharge l * retryPotential left a b := by
  rw [← retryPotential_cancel (retryCredits left a b)]
  exact mul_le_mul' (pow_le_pow_right₀ (by norm_num) (retryCredits_stop h)) le_rfl

theorem retryPotential_next {left a b l : ℕ} (h : ¬ stopRetry left a b l) :
    (256 : ENNReal)^retryCharge l * retryPotential left a b =
      retryPotential (left-1) (if l = 3 then a+1 else a) (if l = 2 then b+1 else b) := by
  unfold retryPotential
  rw [retryCredits_next h,pow_add,← mul_assoc,retryPotential_cancel,one_mul]

theorem final_tail : weightedTail (2 ^ CAP_POW) REJ_CAP 0 0 ≤ ENNReal.ofReal (1 / 2 ^ 402) := by
  let x := (1:ℝ) - (κ : ℝ)
  have hκ : 0 ≤ (κ : ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ κ)
  have hx : 0 ≤ x := sub_nonneg.mpr (by exact_mod_cast (by decide +kernel : κ ≤ 1))
  have hstep : (κ : ℝ) ^ (2 ^ CAP_POW) ≤ (1/2:ℝ) ^ 416 := by
    calc
      _ = (1-x) ^ (2 ^ CAP_POW) := by simp [x]
      _ ≤ _ := S2795.Budgets.SignV.one_sub_pow_le hx (by unfold x; linarith)
        (by norm_num [x,κ,rate,δ,HMSG_T,CAP_POW])
  unfold weightedTail retryPotential qE
  rw [← ENNReal.ofReal_pow hκ, ← ENNReal.ofReal_pow (by norm_num : 0 ≤ ((1/256:ℚ):ℝ)),
    ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal ((add_le_add hstep le_rfl).trans (by norm_num [retryCredits,REJ_CAP]))

theorem weighted_adverse (t : Pos → Carry) (ho : old.length ≤ 25) :
    (Pr[inGroup t 1 old | ($ᵗ Answer : ProbComp Answer)] +
      Pr[decoded t | ($ᵗ Answer : ProbComp Answer)] * ENNReal.ofReal (1 / 2^18)) * 256^2 +
      Pr[decoded t | ($ᵗ Answer : ProbComp Answer)] * (gate 2 * 256^3 + gate 3 * 256^4) ≤ qE rate := by
  rw [decoded_probability]
  let upper : ℚ := ((25 * HT.span 1 * mult : ℕ) : ℚ) / 2 ^ 256
  have he : Pr[inGroup t 1 old | ($ᵗ Answer : ProbComp Answer)] ≤ qE upper := by
    refine (group_probability t 1 old).trans ?_
    have h := S2795.Budgets.SignV.qE_div (25 * HT.span 1 * mult) (b := 2^256) (by positivity)
    simp only [Nat.cast_pow,Nat.cast_ofNat] at h
    rw [show qE upper = _ from h]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ho))) _
  have h18 : ENNReal.ofReal (1 / 2^18) = qE (1 / 2^18) := by norm_num [qE]
  have hcost : gate 2 * 256^3 + gate 3 * 256^4 = qE (5/16) := by
    have hp (n : ℕ) : (256 : ENNReal)^n = qE (256^n) := by
      rw [qE_pow (by norm_num)]
      congr 1
      norm_num [qE]
    rw [show gate 2 = qE (1/2^28) by norm_num [gate,B,qE],
      show gate 3 = qE (1/2^34) by norm_num [gate,B,qE], hp 3, hp 4,
      ← qE_mul (by norm_num), ← qE_mul (by norm_num), ← qE_add (by norm_num) (by norm_num)]
    norm_num
  have hscale : (256 : ENNReal)^2 = qE (256^2) := by
    norm_num [qE, ENNReal.ofReal_ofNat]
  rw [h18,hcost,hscale]
  refine (add_le_add (mul_le_mul' (add_le_add he le_rfl) le_rfl) le_rfl).trans ?_
  rw [← qE_mul (by decide +kernel : 0 ≤ acc), ← qE_add (by decide +kernel)
    (by decide +kernel), ← qE_mul (by decide +kernel), ← qE_mul (by decide +kernel : 0 ≤ acc),
    ← qE_add (by decide +kernel) (by decide +kernel)]
  exact qE_mono (by decide +kernel)

theorem weighted_step (fuel left a b : ℕ) (R D : ENNReal)
    (hr : R ≤ qE rate * qE δ)
    (hw : R * 256^2 + D ≤ qE rate) :
    qE (1 - rate) * weightedTail fuel left a b +
      (R * (qE κ ^ fuel + 256^2 * retryPotential left a b) +
        D * retryPotential left a b) ≤ weightedTail (fuel+1) left a b := by
  have hsum : qE (1 - rate) + qE rate = 1 := by
    rw [← qE_add (by decide +kernel) (by decide +kernel),sub_add_cancel,qE_one]
  have hk : qE (1 - rate) + qE rate * qE δ = qE κ := by
    rw [← qE_mul (by decide +kernel), ← qE_add (by decide +kernel) (by decide +kernel)]; rfl
  unfold weightedTail
  calc
    _ = (qE (1 - rate) + R) * qE κ ^ fuel +
        (qE (1 - rate) + (R * 256^2 + D)) * retryPotential left a b := by ring
    _ ≤ (qE (1 - rate) + qE rate * qE δ) * qE κ ^ fuel +
        (qE (1 - rate) + qE rate) * retryPotential left a b :=
      add_le_add (mul_le_mul' (add_le_add_right hr _) le_rfl)
        (mul_le_mul' (add_le_add_right hw _) le_rfl)
    _ = _ := by rw [hk,hsum,one_mul,pow_succ' (qE κ)]

theorem weighted_average (t : Pos → Carry) (fuel left : ℕ)
    (hb : b3.length + b2.length ≤ 25) (ho : old.length ≤ 25) (g : Answer → ENNReal)
    (hm : ∀ a, Scan.usable t b3 b2 a ≠ true → g a ≤ weightedTail fuel left b3.length b2.length)
    (hs : ∀ a d, decodeHMsgTarget t a = some d → usablePos b3 b2 d.1 →
      g a ≤ (if (key d.1 1 ∈ old) then 1 else ENNReal.ofReal (1 / 2^18)) *
        (qE κ ^ fuel + 256^2 * retryPotential left b3.length b2.length) +
        (gate 2 * 256^3 + gate 3 * 256^4) * retryPotential left b3.length b2.length) :
    expectedValue ($ᵗ Answer : ProbComp Answer) g ≤ weightedTail (fuel+1) left b3.length b2.length := by
  classical
  let C := retryPotential left b3.length b2.length
  let A := qE κ ^ fuel + 256^2 * C
  let B := ENNReal.ofReal (1 / 2^18)
  let D := gate 2 * 256^3 + gate 3 * 256^4
  let P := fun a => Scan.usable t b3 b2 a ≠ true
  have h (a : Answer) : g a ≤ (if P a then 1 else 0) * weightedTail fuel left b3.length b2.length +
      (((if inGroup t 1 old a then 1 else 0) + (if decoded t a then 1 else 0) * B) * A +
        (if decoded t a then 1 else 0) * D * C) := by
    by_cases hp : P a
    · rw [if_pos hp,one_mul]
      exact (hm a hp).trans le_self_add
    rw [if_neg hp,zero_mul,zero_add]
    unfold P Scan.usable at hp
    cases e : decodeHMsgTarget t a with
    | none => simp [e] at hp
    | some d =>
      have hu : usablePos b3 b2 d.1 := by simpa [e,usablePos] using hp
      have hd : decoded t a := ⟨d,e⟩
      rw [if_pos hd, one_mul, one_mul]
      refine (hs a d e hu).trans (add_le_add (mul_le_mul' ?_ le_rfl) le_rfl)
      split
      · rename_i he
        rw [if_pos (show inGroup t 1 old a from ⟨d,e,he⟩)]
        exact le_self_add
      · exact le_add_self
  refine (expectedValue_mono _ h).trans ?_
  simp only [expectedValue_add,expectedValue_mul_const,expectedValue_ite_one]
  rw [expectedValue_ite_one ($ᵗ Answer) P]
  refine (add_le_add (mul_le_mul' (nonusable t hb) le_rfl) le_rfl).trans ?_
  exact weighted_step _ _ _ _ _ _ (adverse t ho) (weighted_adverse t ho)

theorem Inv.fresh {d : Digest} (h : Inv msg r j b3 b2 old c)
    (hu : usablePos b3 b2 d.1) (hn : key d.1 1 ∉ old) :
    ∀ i < 4, FreshAt d.1 i c := by
  intro i hi
  by_cases hl : i < 2
  · exact h.lower d.1 hn i hl
  have : i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl
  · exact h.second _ hu
  · exact h.third _ hu.1

def step (fuel : ℕ) : Trial :=
  ⟨(2^CAP_POW - (fuel+1)) % 2^CAP_POW, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem next_step (fuel : ℕ) (hf : fuel+1 ≤ 2^CAP_POW) :
    (step fuel).val + 1 = 2^CAP_POW - fuel := by
  unfold step
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

open S2795.Budgets (expectedValue_ro_fresh)

theorem weighted_attempt {U : ProbComp ((ℕ ⊕ Sig) × RCache)}
    {K : (ℕ ⊕ Sig) × RCache → ProbComp (Option Sig × RCache)}
    {R A C : ENNReal}
    (hr : Pr[rejected | U] ≤ R)
    (h2 : Pr[failed 2 | U] ≤ gate 2)
    (h3 : Pr[failed 3 | U] ≤ gate 3)
    (hs : ∀ sig c', (.inr sig,c') ∈ support U → Pr[fun x => x.1 = none | K (.inr sig,c')] = 0)
    (hf : ∀ l c', (.inl l,c') ∈ support U →
      Pr[fun x => x.1 = none | K (.inl l,c')] ≤ A + 256^retryCharge l * C) :
    Pr[fun x => x.1 = none | U >>= K] ≤
      R * (A + 256^2 * C) + (gate 2 * 256^3 + gate 3 * 256^4) * C := by
  classical
  rw [probEvent_bind_eq_expectedValue]
  have h (x : (ℕ ⊕ Sig) × RCache) (hx : x ∈ support U) :
      Pr[fun y => y.1 = none | K x] ≤
        (if rejected x then 1 else 0) * (A + 256^2 * C) +
          ((if failed 2 x then 1 else 0) * 256^3 +
            (if failed 3 x then 1 else 0) * 256^4) * C := by
    rcases x with ⟨o,c'⟩
    cases o with
    | inr sig => rw [hs sig c' hx]; exact zero_le
    | inl l =>
      rw [if_pos (show rejected (.inl l,c') from ⟨l,rfl⟩),one_mul]
      refine (hf l c' hx).trans ?_
      by_cases e3 : l = 3
      · subst l
        simp [retryCharge, failed]
        exact add_le_add le_self_add le_rfl
      by_cases e2 : l = 2
      · subst l
        simp [retryCharge, failed]
        exact add_le_add le_self_add le_rfl
      · simp [retryCharge, failed, e3, e2]
  refine (expectedValue_mono_of_support h).trans ?_
  simp only [expectedValue_add,expectedValue_mul_const,expectedValue_ite_one]
  exact add_le_add (mul_le_mul' hr le_rfl)
    (mul_le_mul' (add_le_add (mul_le_mul' h2 le_rfl) (mul_le_mul' h3 le_rfl)) le_rfl)

theorem loop_failure (seed : Seed) (t : Top) (msg : Message) (r : Salt) :
    ∀ fuel left b3 b2 old c, fuel ≤ 2^CAP_POW → left + old.length = REJ_CAP →
      b3.length + b2.length ≤ old.length →
      Inv msg r (2^CAP_POW - fuel) b3 b2 old c →
      Pr[fun x => x.1 = none | roRun (signLoopM seed msg t r fuel left b3 b2) c] ≤ weightedTail fuel left b3.length b2.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro left b3 b2 old c _ _ _ _
    unfold weightedTail
    rw [pow_zero]
    exact probEvent_le_one.trans le_self_add
  | succ fuel ih =>
    intro left b3 b2 old c hf he hb h
    have ho : old.length ≤ 25 := by unfold REJ_CAP at he; omega
    have hmatch : (step fuel).val = 2 ^ CAP_POW - (fuel+1) := by
      have := next_step fuel hf
      omega
    rw [← hmatch] at h
    have ha (a : Answer) : Inv msg r (2^CAP_POW - fuel) b3 b2 old
        (c.cacheQuery (Scan.scanQuery msg r (step fuel)) a) := by
      rw [← next_step fuel hf]
      exact h.advance a
    rw [signLoopM, roRun_bind, ask, roRun_hQuery, probEvent_bind_eq_expectedValue]
    erw [expectedValue_ro_fresh _ _ (h.future (step fuel) le_rfl)]
    refine weighted_average (topTarget t) fuel left (hb.trans ho) ho _ ?_ ?_
    · intro a hm
      dsimp only
      unfold Scan.usable at hm
      cases e : decodeHMsgTarget (topTarget t) a with
      | none => exact ih left b3 b2 old _ (by omega) he hb (ha a)
      | some d =>
        dsimp only
        split
        · exact ih left b3 b2 old _ (by omega) he hb (ha a)
        · rename_i hh
          simp [e] at hm
          simp at hh
          exact (hh.2 (hm hh.1)).elim
    · intro a d hd hu
      have hno : ¬ (b3.contains (HT.leaf d.1 3) || b2.contains (HT.leaf d.1 3,HT.leaf d.1 2)) = true := by
        simpa [usablePos] using hu
      dsimp only
      rw [hd]
      dsimp only
      rw [if_neg hno, roRun_bind]
      have hrej : Pr[rejected | roRun (attemptM seed t (trialNonce r (step fuel)) d)
          (c.cacheQuery (Scan.scanQuery msg r (step fuel)) a)] ≤
          (if key d.1 1 ∈ old then 1 else ENNReal.ofReal (1 / 2 ^ 18)) := by
        split
        · exact probEvent_le_one
        · rename_i hn
          exact attempt_failure _ _ _ _ ((ha a).fresh (d := d) hu hn)
      have h2fresh := (ha a).second _ hu
      have h3fresh := (ha a).third _ hu.1
      refine weighted_attempt hrej (attempt_failure_upper _ _ _ _ (Or.inl rfl) h2fresh h3fresh)
        (attempt_failure_upper _ _ _ _ (Or.inr rfl) h2fresh h3fresh) ?_ ?_
      · intro sig c' _
        simp [roRun_pure,probEvent_pure]
      · intro l c' hx
        dsimp only
        obtain ⟨h3,hk⟩ := attempt_exit _ _ _ _ hx
        by_cases hstop : stopRetry left b3.length b2.length l
        · rw [if_pos hstop]
          exact probEvent_le_one.trans ((retryPotential_stop hstop).trans le_add_self)
        · rw [if_neg hstop, retryPotential_next hstop]
          have hleft : 0 < left := by
            unfold stopRetry retryCharge at hstop
            split_ifs at hstop <;> omega
          have hlen3 : (if l = 3 then HT.leaf d.1 3 :: b3 else b3).length =
              if l = 3 then b3.length + 1 else b3.length := by split <;> rfl
          have hlen2 : (if l = 2 then (HT.leaf d.1 3,HT.leaf d.1 2) :: b2 else b2).length =
              if l = 2 then b2.length + 1 else b2.length := by split <;> rfl
          have hh := ih (left - 1) _ _ (key d.1 1 :: old) c' (by omega)
            (by simp only [List.length_cons]; omega)
            (by split_ifs <;> simp only [List.length_cons] <;> omega) ((ha a).reject h3 hk)
          simpa only [weightedTail, hlen3, hlen2] using hh

end ShrincsGolfCandidate.Match.Tapered.Contest.Retry

namespace ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2795 (REJ_CAP skSeedOf)
open scoped ENNReal
/-- Every message succeeds for a single shared random oracle, including
the key generation and top-tree queries. -/
theorem ideal_completeness (sk : SecretKey) :
    1 - FAILURE ≤ Pr[= true | withRandomOracle (Completeness.allOf (Completeness.honest sk))] := by
  apply Budget.completeness_of_retries
  intro m
  refine Budget.after_bound sk m ?_
  intro t r c hs
  have h := Retry.initial hs
  exact (Retry.loop_failure (skSeedOf sk) t m r _ _ _ _ [] c le_rfl (by simp)
    (by simp) (by rw [Nat.sub_self]; exact h)).trans Retry.final_tail

end ShrincsGolfCandidate.Match.Tapered.Contest

namespace ShrincsGolfCandidate.Match.Tapered.Contest.Retry
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun roRun_bind roRun_pure roRun_hQuery OnlyQueries
  onlyQueries_bind onlyQueries_pure onlyQueries_hQuery onlyQueries_mono roRun_preserves_fresh
  mem_support_ro zSign one_le_zSign V_bind_le V_pure V_of_compBlocks_le)
open ShrincsGolfCandidate.S2795.Scheme (searchSkipM seqM compBlocks)
open ShrincsGolfCandidate.S2769 (searchM fullU)
open scoped ENNReal BigOperators
set_option Elab.async false
set_option exponentiation.threshold 1024
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
local notation "Weight" => S2795.Budgets.V
open Budget (Plain)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono)
open ShrincsGolfCandidate.S2795 (REJ_CAP)
attribute [local irreducible] OnlyQueries ftsSignM cachedTreeM counterM treeShape saveM remainingM
  attemptM openTopM siblingM signLoopM decodeHMsgTarget
variable {p : Pos} {j : ℕ} {start c : RCache} {msg : Message} {r : Salt}
  {b3 : List ℕ} {b2 : List (ℕ × ℕ)} {old : List ℕ}

set_option exponentiation.threshold 100000000
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE_mul qE_add qE_one pow_grid zSign_le)
open ShrincsGolfCandidate.S2795.Budgets (V_bind_eq mem_support_roRun_of_count ev_const_mul V_query)

def z (i : ℕ) : ℚ :=
  let x := ws.getD i (0,0,0,0)
  (x.2.2.2 : ℚ) / 10^12 * 2^x.2.1

def U (j : ℕ) : ℚ := (UNum.getD j 0 : ℚ) / 10^6

theorem row_le {i n : ℕ} (hi : i < 13) (hn : (ws.map (·.1)).getD i 0 = n) :
    zSign ^ n ≤ qE (z i) := by
  have hl : i < ws.length := hi
  have h := List.all_eq_true.mp ws_ok (ws.getD i (0, 0, 0, 0)) (by
    rw [← List.getElem_eq_getD (h := hl)]; exact List.getElem_mem hl)
  have hn' : (ws.getD i (0, 0, 0, 0)).1 = n := by
    have k : ∀ i < 13, (ws.getD i (0, 0, 0, 0)).1 = (ws.map (·.1)).getD i 0 := by decide +kernel
    exact (k i hi).trans hn
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have key := pow_grid (2 ^ 14) _ _ _ _ (10 ^ 12) (by norm_num) (by norm_num) h.1 h.2
  rw [hn'] at key
  refine key.trans (le_of_eq ?_)
  rw [qE, z]
  norm_num

theorem z_nn (i : ℕ) : 0 ≤ z i := by unfold z; dsimp; positivity
theorem U_nn (j : ℕ) : 0 ≤ U j := by unfold U; positivity

def hot (j d : ℕ) : ℚ := ((j * HT.span d * mult : ℕ) : ℚ) / 2^256
def staleAt (stale : Bool) (d : ℕ) := stale && decide (d < 2)
def good (stale : Bool) (d : ℕ) : ℚ :=
  if staleAt stale d then z (6+d) else
    Counter.succFactor d * (if d = 0 then 1 else z (d+1))
def bad (stale : Bool) (d : ℕ) : ℚ :=
  z (6+d) * (if staleAt stale d then 1 else if d = 0 then Counter.failFactor 0 else 1/2^B d)
def sibling (d : ℕ) := if d = 3 then (1 : ℚ) else z (10+d)
def layer (stale : Bool) (d : ℕ) (S X : ℚ) : ℚ :=
  good stale d * S + bad stale d * (sibling d * X)
def runCost (stale : Bool) (X : ℚ) : ℚ :=
  z 1 * layer stale 0 (layer stale 1 (layer stale 2 (layer stale 3 (z 5) X) X) X) X

def scanCost (j : ℕ) : ℚ :=
  (1-acc)*U j + (hot j 3 * U j + (acc * runCost false (U (j+1)) +
    hot j 1 * runCost true (U (j+1))))

theorem recurrence : ∀ j < 26, S2795.Sheet.ZR * scanCost j ≤ U j := by decide +kernel
theorem base_U : ∀ j < 27, 1 ≤ U j := by decide +kernel

theorem good_nn (stale : Bool) (d : ℕ) : 0 ≤ good stale d := by
  unfold good Counter.succFactor
  split
  · exact z_nn _
  exact mul_nonneg (by positivity) (by split <;> [exact zero_le_one; exact z_nn _])

theorem bad_nn (stale : Bool) (d : ℕ) : 0 ≤ bad stale d := by
  unfold bad
  apply mul_nonneg (z_nn _)
  split_ifs
  · exact zero_le_one
  · decide +kernel
  · positivity

theorem sibling_nn (d : ℕ) : 0 ≤ sibling d := by
  unfold sibling
  split
  · exact zero_le_one
  · exact z_nn _

theorem layer_nn {stale : Bool} {d : ℕ} {S X : ℚ} (hs : 0 ≤ S) (hx : 0 ≤ X) :
    0 ≤ layer stale d S X :=
  add_nonneg (mul_nonneg (good_nn ..) hs)
    (mul_nonneg (bad_nn ..) (mul_nonneg (sibling_nn _) hx))

theorem run_nn (stale : Bool) (j : ℕ) : 0 ≤ runCost stale (U j) :=
  mul_nonneg (z_nn _) (layer_nn (layer_nn (layer_nn (layer_nn (z_nn _) (U_nn _))
    (U_nn _)) (U_nn _)) (U_nn _))

def pre (p : Pos) (d : ℕ) := if d = 3 then 0 else savedBill p d

theorem pre_le (p : Pos) {d : ℕ} (hd : d < 4) : zSign ^ pre p d ≤ qE (sibling d) := by
  unfold pre sibling
  split
  · rw [pow_zero, qE_one]
  · rename_i hne
    have hd' : d < 3 := by omega
    refine (pow_le_pow_right₀ one_le_zSign (saved_bound p d)).trans (row_le (by omega) ?_)
    interval_cases d <;> first | omega | decide +kernel

theorem divide_pre {n : ℕ} {X Y : ENNReal} (h : zSign ^ n * X ≤ Y) :
    X ≤ Y / zSign ^ n := by
  have hp : 0 < zSign := lt_of_lt_of_le zero_lt_one one_le_zSign
  have ht : zSign ≠ ∞ := by rw [S2795.Budgets.zSign_eq_ofReal]; exact ENNReal.ofReal_ne_top
  rw [ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero n hp.ne')) (.inl (ENNReal.pow_ne_top ht)), mul_comm]
  exact h

/-- A saved sibling is part of the next tree on success. On failure it
has already been paid, so only this branch keeps the extra factor. -/
theorem pay (p : Pos) {d : ℕ} (hd : d < 4) {stale : Bool} {S X : ℚ}
    (hs : 0 ≤ S) (hx : 0 ≤ X) {W : ENNReal}
    (h : W ≤ qE (good stale d) * (qE S / zSign ^ pre p d) + qE (bad stale d) * qE X) :
    zSign ^ pre p d * W ≤ qE (layer stale d S X) := by
  refine (mul_le_mul' le_rfl h).trans ?_
  rw [layer, qE_add (mul_nonneg (good_nn ..) hs)
    (mul_nonneg (bad_nn ..) (mul_nonneg (sibling_nn _) hx)),
    qE_mul (good_nn ..), qE_mul (bad_nn ..), qE_mul (sibling_nn _), mul_add, mul_left_comm,
    mul_left_comm _ (qE (bad ..))]
  exact add_le_add (mul_le_mul' le_rfl ENNReal.mul_div_le)
    (mul_le_mul' le_rfl (mul_le_mul' (pre_le p hd) le_rfl))

theorem V_pre {α β : Type} (oa : OracleComp HashSpec α) (g : α → OracleComp HashSpec β)
    (c : RCache) (prior : ENNReal) {n : ℕ} (hc : ∀ h, compBlocks h oa ≤ n) {B : ENNReal}
    (hs : ∀ x ∈ support (roRun oa c), zSign ^ n * (prior * Weight zSign (g x.1) x.2) ≤ B) :
    prior * Weight zSign (oa >>= g) c ≤ B := by
  rw [V_bind_eq, ← ev_const_mul]
  refine expectedValue_le_of_support fun x hx => ?_
  have hn : x.1.2 ≤ n := Offers.count_le (p := oa) (c := c) hc hx
  have hm : (x.1.1, x.2) ∈ support (roRun oa c) := mem_support_roRun_of_count Query.blocks oa c x hx
  rw [mul_left_comm prior]
  exact (mul_le_mul' (pow_le_pow_right₀ one_le_zSign hn) (le_refl
    (prior * Weight zSign (g x.1.1) x.2))).trans (hs (x.1.1,x.2) hm)

theorem tree_stage {γ : Type} (seed : Seed) (p : Pos) {l : ℕ} (hl : l < 3)
    (s : Saved) (ds : List ℕ) (hd : HT.validDigits l ds = true) (above : Node)
    (hc : Keep p (l+1) start c) (stale : Bool)
    (hf : staleAt stale (l+1) ≠ true → FreshAt p (l+1) start)
    (K : Option (OpenLayer × List ℕ) → OracleComp HashSpec γ) {S X : ℚ}
    (hs : 0 ≤ S) (hx : 0 ≤ X)
    (hsuc : ∀ o ys c', Keep p (l+2) start c' → HT.validDigits (l+1) ys = true →
      zSign ^ pre p (l+1) * Weight zSign (K (some (o,ys))) c' ≤ qE S)
    (hn : ∀ c', Keep p (l+2) start c' → Weight zSign (K none) c' ≤ qE X) :
    zSign ^ pre p (l+1) * (zSign ^ savedBill p l *
      Weight zSign (cachedTreeM seed p l s ds above >>= K) c) ≤ qE (layer stale (l+1) S X) := by
  refine pay p (by omega) hs hx ?_
  let Z := qE S / zSign ^ pre p (l+1)
  have ko := cached_only seed p hl s ds above
  have yes : ∀ a, ∀ x ∈ support (roRun (cachedTreeM seed p l s ds above) c),
      x.1 = some a → Weight zSign (K (some a)) x.2 ≤ Z := by
    rintro ⟨o,ys⟩ x h e
    exact divide_pre (hsuc _ _ _ (hc.step ko x h) (cached_valid seed p l s ds above h o ys e))
  have no : ∀ x ∈ support (roRun (cachedTreeM seed p l s ds above) c), x.1 = none →
      Weight zSign (K none) x.2 ≤ qE X := fun x h _ => hn _ (hc.step ko x h)
  let C := treeBase l + HB l + mT l + 1
  have cap : zSign ^ C ≤ qE (z (6+(l+1))) := by
    apply row_le (by omega)
    unfold C
    interval_cases l <;> decide +kernel
  by_cases he : staleAt stale (l+1) = true
  · simp only [good, bad, he, if_true, mul_one]
    have hard (h : Hash) := Offers.cached_hard h seed p hl s ds (valid_digits_lt hd) above
    have hb : savedBill p l ≤ C := (Nat.le_add_left ..).trans (hard (fun _ => 0))
    have ht (h : Hash) : compBlocks h (cachedTreeM seed p l s ds above) ≤ C - savedBill p l :=
      Nat.le_sub_of_add_le (hard h)
    refine (mul_le_mul' le_rfl (V_bind_le zSign _ _ c (Z + qE X) ?_)).trans ?_
    · intro x h
      cases e : x.1 with
      | none => exact (no x h e).trans le_add_self
      | some a => exact (yes a x h e).trans le_self_add
    rw [← mul_assoc, ← mul_add]
    refine mul_le_mul' ((mul_le_mul' le_rfl (V_of_compBlocks_le _ one_le_zSign _ _ ht _)).trans ?_) le_rfl
    rw [← pow_add, Nat.add_sub_of_le hb]
    exact cap
  · have hT : zSign ^ (treeBase l + X_cheb4 l) ≤ qE (z (l+1+1)) := by
      apply row_le (by omega)
      interval_cases l <;> decide +kernel
    have hr : 0 ≤ Counter.succFactor (l+1) := by unfold Counter.succFactor; positivity
    simp only [good, bad, if_neg he, if_false, Nat.succ_ne_zero, qE_mul hr, qE_mul (z_nn _)]
    have ha : qE (Counter.succFactor (l+1)) = ENNReal.ofReal (SrN (l+1) / 10^10) := by
      norm_num [qE, Counter.succFactor]
    have hb : qE (1 / 2 ^ B (l+1)) = ENNReal.ofReal (1 / 2 ^ B (l+1)) := by norm_num [qE]
    rw [ha, hb]
    refine (Offers.cached_split seed p hl s ds (valid_digits_lt hd) above c
      (FreshAt.layer hl (hc.next (hf he))) K Z (qE X) yes no).trans ?_
    exact add_le_add (mul_le_mul' (mul_le_mul' le_rfl hT) le_rfl)
      (mul_le_mul' (mul_le_mul' cap le_rfl) le_rfl)

theorem counter_stage {γ : Type} (p : Pos) (sib : Node) (roots : Node × Node)
    (hc : Keep p 0 start c) (stale : Bool) (hf : staleAt stale 0 ≠ true → FreshAt p 0 start)
    (K : Option (ℕ × List ℕ) → OracleComp HashSpec γ) {S X : ℚ}
    (hs : 0 ≤ S) (hx : 0 ≤ X)
    (hsuc : ∀ ctr ds c', Keep p 1 start c' → HT.validDigits 0 ds = true →
      zSign ^ savedBill p 0 * Weight zSign (K (some (ctr,ds))) c' ≤ qE S)
    (hn : ∀ c', Keep p 1 start c' → Weight zSign (K none) c' ≤ qE X) :
    zSign ^ savedBill p 0 * Weight zSign (counterM p sib roots >>= K) c ≤
      qE (layer stale 0 S X) := by
  refine pay p (d := 0) (by decide) hs hx ?_
  let Z := qE S / zSign ^ pre p 0
  have cap : zSign ^ CR 0 ≤ qE (z (6+0)) :=
    (pow_le_pow_right₀ one_le_zSign (Nat.le_succ (CR 0))).trans (row_le (by decide) (by decide +kernel))
  have yes : ∀ c ctr ds, Keep p 1 start c → HT.validDigits 0 ds = true →
      Weight zSign (K (some (ctr,ds))) c ≤ Z := fun c ctr ds h hv => divide_pre (hsuc ctr ds c h hv)
  have hw : ∀ c i u, i < CR 0 → Keep p 1 start c →
      Keep p 1 start (c.cacheQuery (Counter.input p roots i) u) :=
    fun _ _ _ _ h => h.write (Own.word _ _ _ _ (by decide)) _
  by_cases he : staleAt stale 0 = true
  · simp only [good, bad, he, if_true, mul_one]
    rw [counterM]
    refine (S2795.Budgets.SignV.V_search_crude zSign one_le_zSign (Counter.input p roots)
      (hit 0 (sib.toNat % CT 0)) (HT.validDigits 0) (CR 0) (fun _ _ => rfl)
      K (Z + qE X) (Keep p 1 start) hw (fun c ctr ds _ h _ hv => (yes c ctr ds h hv).trans le_self_add)
      (fun c h => (hn c h).trans le_add_self) _ _ _ (Nat.zero_add _).le c (hc.mono (by decide))).trans ?_
    rw [← mul_add]
    exact mul_le_mul' cap le_rfl
  · have hp : ∀ i, i < CR 0 → c (Counter.input p roots i) = none :=
      fun _ _ => hc.next (hf he) _ (Own.word _ _ _ _ (by decide))
    simp only [good, bad, if_neg he, if_true, mul_one, qE_mul (z_nn _)]
    refine (Counter.counter_moment p sib roots c hp K Z (qE X) (Keep p 1 start)
      (hc.mono (by decide)) hw yes hn).trans ?_
    exact add_le_add le_rfl (mul_le_mul' (mul_le_mul' cap le_rfl) le_rfl)

theorem V_attempt {γ : Type} (seed : Seed) (t : Top) (n : Nonce) (d : Digest)
    (stale : Bool) (hf : ∀ i < 4, staleAt stale i ≠ true → FreshAt d.1 i start)
    (K : (ℕ ⊕ Sig) → OracleComp HashSpec γ) (X : ℚ) (hx : 0 ≤ X)
    (hs : ∀ sig c', Weight zSign (K (.inr sig)) c' ≤ 1)
    (hn : ∀ l, l ≤ 3 → ∀ c', Keep d.1 (l+1) start c' →
      Weight zSign (K (.inl l)) c' ≤ qE X) :
    Weight zSign (attemptM seed t n d >>= K) start ≤ qE (runCost stale X) := by
  rw [attemptM, bind_assoc, ← one_mul (Weight zSign _ start)]
  refine V_pre _ _ _ _ (fun h => (saved_cost h seed d.1 0).le) ?_
  intro y hy
  have h0 := (Keep.refl d.1 start).plain (Budget.save_plain ..) y hy
  rw [one_mul, bind_assoc]
  refine V_pre _ _ _ _ (fun h => (sign_compressions h d.route seed).le.trans (Nat.le_succ _)) ?_
  intro u hu
  have h0' := h0.plain (fts_plain ..) u hu
  rw [bind_assoc, runCost, qE_mul (z_nn _)]
  refine mul_le_mul' (row_le (by decide) (by decide +kernel)) ?_
  refine counter_stage d.1 _ _ h0' stale (hf 0 (by decide)) _
    (layer_nn (layer_nn (layer_nn (z_nn _) hx) hx) hx) hx ?_ ?_
  · intro ctr ds c0 h1 hd
    dsimp only
    rw [bind_assoc]
    refine V_pre _ _ _ _ (fun h => (saved_cost h seed d.1 1).le) ?_
    intro v hv
    have h1' := h1.plain (Budget.save_plain ..) v hv
    rw [bind_assoc]
    refine tree_stage seed d.1 (l := 0) (by decide) _ ds hd _ h1' stale (hf 1 (by decide)) _
      (layer_nn (layer_nn (z_nn _) hx) hx) hx ?_ ?_
    · intro a xs c1 h2 ha
      dsimp only
      rw [bind_assoc]
      refine V_pre _ _ _ _ (fun h => (saved_cost h seed d.1 2).le) ?_
      intro w hw
      have h2' := h2.plain (Budget.save_plain ..) w hw
      rw [bind_assoc]
      refine tree_stage seed d.1 (l := 1) (by decide) _ xs ha _ h2' stale (hf 2 (by decide)) _
        (layer_nn (z_nn _) hx) hx ?_ ?_
      · intro b ys c2 h3 hb
        dsimp only
        rw [siblingM, if_pos rfl, pure_bind, bind_assoc, ← one_mul (zSign ^ pre d.1 (1+1) * Weight zSign _ c2),
          ← show zSign ^ pre d.1 (2+1) = 1 from pow_zero zSign]
        refine tree_stage seed d.1 (l := 2) (by decide) _ ys hb _ h3 stale (hf 3 (by decide)) _
          (z_nn _) hx ?_ ?_
        · intro o zs c3 _ _
          dsimp only
          rw [show pre d.1 (2+1) = 0 from rfl, pow_zero, one_mul, bind_assoc]
          refine (V_bind_le zSign _ _ c3 1 ?_).trans ?_
          · intro a _
            rw [pure_bind]
            exact hs _ _
          rw [mul_one]
          exact (V_of_compBlocks_le zSign one_le_zSign _ 154
            (fun h => openTop_cost h t d.1 zs) _).trans (row_le (by decide) (by decide +kernel))
        · intro c3 hc3
          rw [pure_bind]
          exact hn 3 (by decide) c3 hc3
      · intro c2 hc2
        rw [pure_bind]
        exact hn 2 (by decide) c2 hc2
    · intro c1 hc1
      rw [pure_bind]
      exact hn 1 (by decide) c1 hc1
  · intro c0 hc0
    rw [pure_bind]
    exact hn 0 (by decide) c0 hc0

theorem hot_le (t : Pos → Carry) (d : ℕ) (ks : List ℕ) (h : ks.length ≤ j) :
    Pr[inGroup t d ks | ($ᵗ Answer : ProbComp Answer)] ≤ qE (hot j d) := by
  refine (group_probability t d ks).trans ?_
  have he := S2795.Budgets.SignV.qE_div (j * HT.span d * mult) (b := 2^256) (by positivity)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at he
  rw [show qE (hot j d) = _ from he]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))) _

theorem miss_probability (t : Pos → Carry) :
    Pr[fun a => ¬ decoded t a | ($ᵗ Answer : ProbComp Answer)] = qE (1-acc) := by
  classical
  rw [S2795.Budgets.probEvent_not_uniform, decoded_probability]
  refine (ENNReal.eq_sub_of_add_eq (by unfold qE; exact ENNReal.ofReal_ne_top) ?_).symm
  rw [← qE_add (by decide +kernel) (by decide +kernel), sub_add_cancel, qE_one]

theorem in_blocked (t : Pos → Carry) (a : Answer) (d : Digest)
    (e : decodeHMsgTarget t a = some d) (hu : ¬ usablePos b3 b2 d.1) :
    inGroup t 3 (b3 ++ b2.map Prod.fst) a := by
  have hz : key d.1 (3+1) = 0 := Nat.div_eq_of_lt d.1.isLt
  refine ⟨d,e,?_⟩
  rw [key_here, hz, Nat.mul_zero, Nat.add_zero, List.mem_append]
  by_cases h : HT.leaf d.1 3 ∈ b3
  · exact Or.inl h
  · exact Or.inr (List.mem_map_of_mem (f := Prod.fst) (show (HT.leaf d.1 3,HT.leaf d.1 2) ∈ b2 from
      by_contra fun h2 => hu ⟨h,h2⟩))

theorem pay_scan (j : ℕ) (hj : j < 26) :
    zSign * (qE (1-acc) * qE (U j) + (qE (hot j 3) * qE (U j) +
      (qE acc * qE (runCost false (U (j+1))) +
        qE (hot j 1) * qE (runCost true (U (j+1)))))) ≤ qE (U j) := by
  have h0 : 0 ≤ 1-acc := by decide +kernel
  have ha : 0 ≤ acc := by decide +kernel
  have hh (d : ℕ) : 0 ≤ hot j d := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have h1 := mul_nonneg h0 (U_nn j)
  have h2 := mul_nonneg (hh 3) (U_nn j)
  have h3 := mul_nonneg ha (run_nn false (j+1))
  have h4 := mul_nonneg (hh 1) (run_nn true (j+1))
  refine (mul_le_mul' zSign_le le_rfl).trans (le_trans ?_ (qE_mono (recurrence j hj)))
  rw [qE_mul (by decide +kernel : 0 ≤ S2795.Sheet.ZR), scanCost,
    qE_add h1 (add_nonneg h2 (add_nonneg h3 h4)), qE_add h2 (add_nonneg h3 h4), qE_add h3 h4,
    qE_mul h0, qE_mul (hh 3), qE_mul ha, qE_mul (hh 1)]

theorem V_average (t : Pos → Carry) (hb : b3.length + b2.length ≤ old.length)
    (ho : old.length < 26) (g : Answer → ENNReal)
    (hm : ∀ a, Scan.usable t b3 b2 a ≠ true → g a ≤ qE (U old.length))
    (hs : ∀ a d, decodeHMsgTarget t a = some d → usablePos b3 b2 d.1 →
      g a ≤ qE (runCost (decide (key d.1 1 ∈ old)) (U (old.length+1)))) :
    zSign * expectedValue ($ᵗ Answer : ProbComp Answer) g ≤ qE (U old.length) := by
  classical
  let ks := b3 ++ b2.map Prod.fst
  let T := qE (U old.length)
  let L := fun stale => qE (runCost stale (U (old.length+1)))
  have h (a : Answer) : g a ≤ (if ¬ decoded t a then 1 else 0) * T +
      ((if inGroup t 3 ks a then 1 else 0) * T +
      ((if decoded t a then 1 else 0) * L false + (if inGroup t 1 old a then 1 else 0) * L true)) := by
    cases e : decodeHMsgTarget t a with
    | none =>
      have hn : ¬ decoded t a := by simp [decoded, e]
      rw [if_pos hn,one_mul]
      exact (hm a (by simp [Scan.usable,e])).trans le_self_add
    | some d =>
      refine le_trans ?_ le_add_self
      by_cases hu : usablePos b3 b2 d.1
      · refine le_trans ?_ le_add_self
        refine (hs a d e hu).trans ?_
        by_cases hk : key d.1 1 ∈ old
        · rw [decide_eq_true hk, if_pos (show inGroup t 1 old a from ⟨d,e,hk⟩), one_mul]
          exact le_add_self
        · rw [decide_eq_false hk, if_pos (show decoded t a from ⟨d,e⟩), one_mul]
          exact le_self_add
      · rw [if_pos (in_blocked t a d e hu), one_mul]
        exact (hm a (by simpa [Scan.usable,e,usablePos] using hu)).trans le_self_add
  refine (mul_le_mul' le_rfl (expectedValue_mono _ h)).trans (le_trans ?_ (pay_scan _ ho))
  simp only [expectedValue_add, expectedValue_mul_const, expectedValue_ite_one,
    miss_probability, decoded_probability]
  have hk : ks.length ≤ old.length := by simpa only [ks,List.length_append,List.length_map] using hb
  exact mul_le_mul' le_rfl (add_le_add le_rfl (add_le_add (mul_le_mul' (hot_le t 3 ks hk) le_rfl)
    (add_le_add le_rfl (mul_le_mul' (hot_le t 1 old le_rfl) le_rfl))))

open S2795.Budgets (expectedValue_ro_fresh)

theorem one_U (hj : j < 27) : 1 ≤ qE (U j) := qE_one ▸ qE_mono (base_U j hj)

theorem V_loop (seed : Seed) (t : Top) (msg : Message) (r : Salt) :
    ∀ fuel left b3 b2 old c, fuel ≤ 2^CAP_POW → left + old.length = REJ_CAP →
      b3.length + b2.length ≤ old.length →
      Inv msg r (2^CAP_POW - fuel) b3 b2 old c →
      Weight zSign (signLoopM seed msg t r fuel left b3 b2) c ≤ qE (U old.length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro left b3 b2 old c _ he _ _
    rw [signLoopM, V_pure]
    exact one_U (by unfold REJ_CAP at he; omega)
  | succ fuel ih =>
    intro left b3 b2 old c hf he hb h
    have ho : old.length < 26 := by unfold REJ_CAP at he; omega
    have hmatch : (step fuel).val = 2 ^ CAP_POW - (fuel+1) := by
      have := next_step fuel hf
      omega
    rw [← hmatch] at h
    have ha (a : Answer) : Inv msg r (2^CAP_POW - fuel) b3 b2 old
        (c.cacheQuery (Scan.scanQuery msg r (step fuel)) a) := by
      rw [← next_step fuel hf]
      exact h.advance a
    rw [signLoopM, ask, V_query]
    erw [expectedValue_ro_fresh _ _ (h.future (step fuel) le_rfl)]
    erw [show (asQuery (msgBlock (trialNonce r (step fuel)) msg)).blocks = 1 from rfl, pow_one]
    refine V_average (topTarget t) hb ho _ ?_ ?_
    · intro a hm
      dsimp only
      unfold Scan.usable at hm
      cases e : decodeHMsgTarget (topTarget t) a with
      | none => exact ih left b3 b2 old _ (by omega) he hb (ha a)
      | some d =>
        dsimp only
        split
        · exact ih left b3 b2 old _ (by omega) he hb (ha a)
        · rename_i hh
          simp [e] at hm
          simp at hh
          exact (hh.2 (hm hh.1)).elim
    · intro a d hd hu
      have hno : ¬ (b3.contains (HT.leaf d.1 3) || b2.contains (HT.leaf d.1 3,HT.leaf d.1 2)) = true := by
        simpa [usablePos] using hu
      dsimp only
      rw [hd]
      dsimp only
      rw [if_neg hno]
      refine V_attempt _ _ _ _ _ ?_ _ _ (U_nn _) ?_ ?_
      · intro i hi hst
        by_cases hl : i < 2
        · have hk : key d.1 1 ∉ old := by simpa [staleAt,hl] using hst
          exact (ha a).lower _ hk _ hl
        have : i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl
        · exact (ha a).second _ hu
        · exact (ha a).third _ hu.1
      · intro sig c'
        exact (V_pure ..).le
      · intro l hl c' hk
        dsimp only
        by_cases hstop : stopRetry left b3.length b2.length l
        · rw [if_pos hstop, V_pure]
          exact one_U (by omega)
        · rw [if_neg hstop]
          have hleft : 0 < left := by
            unfold stopRetry retryCharge at hstop
            split_ifs at hstop <;> omega
          exact ih (left - 1) _ _ (key d.1 1 :: old) c' (by omega)
            (by simp only [List.length_cons]; omega)
            (by split_ifs <;> simp only [List.length_cons] <;> omega) ((ha a).reject hl hk)

end ShrincsGolfCandidate.Match.Tapered.Contest.Retry

namespace ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolf OracleComp
open S2795 (skSeedOf)
open S2795.Budgets (zSign)
open S2795.Budgets.SignV (qE qE_mono)

/-- The signing budget includes the top tree, salt, every scan query,
revisited subtrees, and the final rejected attempt when fuel expires. -/
theorem V_sign (sk : SecretKey) (m : Message) : S2795.Budgets.V zSign (signIdeal sk m) ∅ ≤ 2^16 := by
  refine Budget.sign_from_loop sk m ?_
  intro t r c hs
  have h := Retry.initial hs
  refine (Retry.V_loop (skSeedOf sk) t m r _ _ _ _ [] c le_rfl (by simp)
    (by simp) (by rw [Nat.sub_self]; exact h)).trans ?_
  refine (qE_mono (show Retry.U 0 ≤ 20121 from by decide +kernel)).trans ?_
  norm_num [qE]

theorem V_sign_program (sk : SecretKey) (m : Message) :
    S2795.Budgets.V zSign (idealProgram .sign (sk,m)) ∅ ≤ 2^16 := V_sign sk m

end ShrincsGolfCandidate.Match.Tapered.Contest
