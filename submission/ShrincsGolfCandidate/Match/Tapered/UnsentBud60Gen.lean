import Mathlib.Analysis.Complex.ExponentialBounds
import ShrincsGolfCandidate.Match.Tapered.UnsentBud60Sheet
import ShrincsGolfCandidate.Match.Tapered.SkelSign
import ShrincsGolfCandidate.Match.CostSearch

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
