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

theorem index_range {k j i n : Nat} {t : Tr}
    (hk : k ≤ 10) (hf : Fits t k) (g : At t k 0 j i n) (hj : 1 ≤ j) :
    j ≤ 10 ∧ i < 1024 := by
  obtain ⟨a,b⟩ := g.anc hf
  refine ⟨by omega, ((Nat.div_eq_zero_iff_lt (by positivity)).1 b).trans_le ?_⟩
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k - j ≤ 10)).trans (by decide)

theorem root_args {k j i n : Nat} {t : Tr}
    (hf : Fits t k) (g : At t k 0 j i n) (hj : j = k) : i = 0 := by
  have e := (g.anc hf).2
  simpa only [hj,Nat.sub_self,pow_zero,Nat.div_one] using e

/-- Transferred independently of the unrelated leaf encodings of the old scheme. -/
theorem wellformed : ∀ l < 4, okb 1 2 (treeShape l) (ht l) = true ∧
    0 < (treeShape l).hard ∧ 2 < ht l ∧ ht l ≤ 10 := by decide +kernel

theorem input_range {l j i n : Nat} (hl : l < 4) (g : At (treeShape l) (ht l) 0 j i n) :
    (1 ≤ j ∧ j ≤ 10) ∧ i < 1024 ∧ n < 128 ∧ (j = ht l → i = 0 ∧ n = 0) := by
  obtain ⟨ho,_,hm,hk⟩ := wellformed l hl
  obtain ⟨hf,_,_,ha⟩ := okb_sound ho
  obtain ⟨hj,hn,hz⟩ := ha _ _ _ _ g
  obtain ⟨hb,hi⟩ := index_range hk hf g hj
  exact ⟨⟨hj,hb⟩,hi,hn,fun eq => ⟨root_args hf g eq,hz (eq.symm ▸ hm)⟩⟩

theorem context_inj (p : Pos) (l : Nat) (hl : l < 4) (xs : List Node) :
    AskInjAt (context p l xs) (treeShape l) (ht l) 0 := by
  intro k k' i i' n n' a a' b b' g g' e
  obtain ⟨hk,hi,hn,_⟩ := input_range hl g
  obtain ⟨hk',hi',hn',_⟩ := input_range hl g'
  exact Address.parent_injective p hl hk hk' hi hi' hn hn' e

theorem up_inj (p : Pos) (l : Nat) (hl : l < 3) (xs : List Node) :
    AskInjAt (up (context p l xs) p l) (treeShape l) (ht l) 0 := by
  intro k k' i i' n n' a a' b b' g g' e
  have h : l < 4 := by omega
  obtain ⟨_,_,_,hk⟩ := input_range h g
  obtain ⟨_,_,_,hk'⟩ := input_range h g'
  simp only [up] at e
  split_ifs at e with r r' r'
  · obtain ⟨_,ea,eb⟩ := Address.word_injective p (by omega : l+1 < 4)
      (by decide : 0 < 2^24) (by decide : 0 < 2^24) e
    exact ⟨r.trans r'.symm,(hk r).1.trans (hk' r').1.symm,
      (hk r).2.trans (hk' r').2.symm,ea,eb⟩
  · apply False.elim
    apply parent_fresh p l xs k' i' n' a' b'
    rw [← e,Plain,HT.wordBlock,tag _ _ _ _ _ _ _ _ _ _ (by decide)]
    decide
  · apply False.elim
    apply parent_fresh p l xs k i n a b
    rw [e,Plain,HT.wordBlock,tag _ _ _ _ _ _ _ _ _ _ (by decide)]
    decide
  · exact context_inj p l h xs _ _ _ _ _ _ _ _ _ _ g g' e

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

end Budget

end ShrincsGolfCandidate.Match.Tapered.Contest
