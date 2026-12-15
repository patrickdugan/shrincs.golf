import ShrincsGolfCandidate.Match.Tapered.CodeWLower

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open S2795.Red (asked asked_bind asked_hQuery asked_pure)
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ftsRoundsM ftsVerifyRoundsM ftsSignM walk Route.index
  Route.sibling wire address base decode known makeTopM

variable (h : Hash) (seed : Seed) (t : Contest.Top) (adv : Adversary sizes) (n : ℕ)
  (a : Message → Answer) (f : Fibers) (v : Values) (P : Bgs4.Ext2899.R97.Prm Counter Digest)
namespace Ring
variable (r : Route)
/-- The actual query which consumes a supplied opening. At depth zero
the field bypasses the chain and enters a merge or terminal node. -/
def Consumes (i : ℕ) (x : Node) (q : Query) : Prop :=
  (0 < (r.depth i).val ∧
    q = asQuery (chainStep (chainSite r i) (6-(r.depth i).val) x)) ∨
  ((r.depth i).val = 0 ∧
    ((i = 49 ∧ q = asQuery (wire (bottom r (r.index 49)) x 0)) ∨
     (i < 49 ∧ ∃ y, let z := orient (r.branch i) y x
        q = asQuery (wire (merge r i (r.index i)) z.1 z.2))))

theorem first_step (s : Site) (x : Node) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    asQuery (chainStep s j x) ∈ asked h (walk ask s k j x) := by
  cases k with
  | zero => omega
  | succ n =>
    rw [walk,asked_bind]
    exact List.mem_append_left _ (List.mem_singleton_self _)

theorem uses_field (x : FtsFields) (m i : ℕ)
    (hm : m ≤ 49) (hi : i ≤ 49) (hlo : 49-m ≤ i) :
    ∃ q ∈ asked h (ftsVerifyRoundsM ask r x.opening m),
      Consumes r i (fieldValue x i) q := by
  induction m with
  | zero =>
    have he : i = 49 := by omega
    subst i
    rw [ftsVerifyRoundsM,asked_bind,fieldValue,if_pos rfl]
    by_cases hd : 0 < (r.depth 49).val
    · refine ⟨_, List.mem_append_left _ (first_step h _ _ hd _), Or.inl ⟨hd, ?_⟩⟩
      rw [chainSite,if_pos rfl]
    · have hz : (r.depth 49).val = 0 := by omega
      rw [hz,walk,evalWithAnswerFn_pure,asked_bind]
      refine ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _)), ?_⟩
      exact Or.inr ⟨hz,Or.inl ⟨rfl,rfl⟩⟩
  | succ m ih =>
    rw [ftsVerifyRoundsM,asked_bind]
    by_cases hl : 49-m ≤ i
    · obtain ⟨q,hq,hc⟩ := ih (by omega) hl
      exact ⟨q,List.mem_append_left _ hq,hc⟩
    have he : 48-m = i := by omega
    have hlt : i < 49 := by omega
    rw [he,fieldValue,if_neg hlt.ne,asked_bind,asked_bind]
    by_cases hd : 0 < (r.depth i).val
    · refine ⟨_, List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (first_step h _ _ hd _))), Or.inl ⟨hd, ?_⟩⟩
      rw [chainSite,if_neg hlt.ne]
    · have hz : (r.depth i).val = 0 := by omega
      rw [hz,walk,evalWithAnswerFn_pure,asked_bind]
      refine ⟨_,List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_singleton_self _)))), ?_⟩
      exact Or.inr ⟨hz,Or.inr ⟨hlt,_,rfl⟩⟩

theorem field_read (x : FtsFields) (i : ℕ) (hi : i < 50) :
    ∃ q ∈ asked h (ftsRead r x), Consumes r i (fieldValue x i) q := by
  obtain ⟨q,hq,hc⟩ := uses_field h r x 49 i le_rfl (by omega) (by omega)
  rw [ftsRead,ftsVerifyM,asked_bind]
  exact ⟨q,List.mem_append_left _ hq,hc⟩
theorem witness_read {p : Script} (hp : p ∈ support (strategies adv (rootPK h t)))
    (hm : MissingCut h t a f v seed P n p) :
    let z := shadow h t a f v seed P p [] 0
    ∃ w x c d, z.out = some w ∧ CheckedPath (base h f v) (rootPK h t) w x c d ∧
      v (lastPoint w) = some d ∧ ∃ i < 50, ∃ q ∈ externalQueries h t a f v seed P p n LIFETIME,
        q ∈ asked h (ftsRead d.route (genuine h seed d.route)) ∧
        proper h seed q ∧ Consumes d.route i (fieldValue x.2.1 i) q ∧
        HiddenSource h seed (digests a v P z.log) d i (fieldValue x.2.1 i) ∧
        Downstream h a v P z.log d.route i (fieldValue x.2.1 i) := by
  have hw := hm.1
  obtain ⟨w,x,c,d,ho,hk,hv,i,hi,hs,hd⟩ := missing_location h seed t n a f v P p hm
  obtain ⟨q,hq,hc⟩ := field_read h d.route x.2.1 i hi
  have hex := fts_probe h seed t adv n a f v P hp hw ho hk hq
  obtain ⟨_,w',x',c',d',ho',hk',_,_,he,-⟩ := hm
  cases Option.some.inj (ho'.symm.trans ho)
  cases Option.some.inj (hk'.1.symm.trans hk.1)
  cases Option.some.inj (hk'.2.1.symm.trans hk.2.1)
  rw [he] at hq
  exact ⟨w,x,c,d,ho,hk,hv,i,hi,q,hex,hq,verifier h seed d.route _ hq,hc,hs,hd⟩
open Bgs4.Ext2899.R97 (ev_const ev_const_mul)
attribute [local irreducible] tableSign pool rootPK
variable (b : Block)

/-- Reserve a fresh-answer debit only for blocks that no honest ring
computation uses, including recomputation from its own opening. -/
def Free : Prop :=
  Stable h seed b ∧
  (∀ r, asQuery b ∉ asked h (ftsSignM ask r seed)) ∧
  ∀ r, asQuery b ∉ asked h (ftsRead r (genuine h seed r))

theorem free_forward (hf : Free h seed b) (y : Answer) :
    Free (Function.update h (asQuery b) y) seed b := by
  refine ⟨(stable_update ..).mpr hf.1, fun r => ?_, fun r => ?_⟩
  · rw [unused_trace h _ _ y (hf.2.1 r)]
    exact hf.2.1 r
  · have hg : genuine (Function.update h (asQuery b) y) seed r = genuine h seed r :=
      congrArg packFts (unused_update h _ _ y (hf.2.1 r))
    rw [hg,unused_trace h _ _ y (hf.2.2 r)]
    exact hf.2.2 r

theorem free_update (y : Answer) :
    Free (Function.update h (asQuery b) y) seed b ↔ Free h seed b := by
  refine ⟨fun hf => ?_, fun hf => free_forward h seed b hf y⟩
  simpa only [Function.update_idem,Function.update_eq_self] using
    free_forward _ seed b hf (h (asQuery b))

theorem free_of_improper (hs : Stable h seed b) (hn : ¬ proper h seed (asQuery b)) :
    Free h seed b :=
  ⟨hs,fun r hm => hn (signer h seed r _ hm),fun r hm => hn (verifier h seed r _ hm)⟩

noncomputable def offer (z : Block) : RateFn := fun h t i P n f p a v =>
  unitCost (Free h i z ∧ asQuery z ∈ externalQueries h t a f v i P p n LIFETIME)

noncomputable def winning (z : Block) : RateFn := fun h t i P n f p a v =>
  unitCost ((schedule (Function.update h (asQuery z) 0) i z).hit (h (asQuery z))) *
    offer z h t i P n f p a v

theorem winning_eq (y : Answer) :
    live (Function.update h (asQuery b) y) adv seed n (winning b) =
      unitCost ((schedule (Function.update h (asQuery b) 0) seed b).hit y) *
        live h adv seed n (offer b) := by
  classical
  by_cases hs : Free h seed b
  · obtain ⟨ht,hu⟩ := stable_changes h seed b hs.1 y
    cases hz : evalWithAnswerFn h (makeTopM seed) with
    | none => rw [live,ht,hz,Option.elim_none,live,hz,Option.elim_none,mul_zero]
    | some u =>
      obtain ⟨he,hp,-⟩ := hu u
      rw [live,ht,hz,Option.elim_some,he,live,hz,Option.elim_some]
      split
      · simp only [average,he,hp,winning,offer,free_update,stable_visits h seed u n _ _ _ _ b hs.1 y,
          Function.update_idem,Function.update_self,ev_const_mul]
      · rw [mul_zero]
  · rcases live_cases h seed adv n with hz|⟨u,Q,hz⟩ <;>
      rcases live_cases (Function.update h (asQuery b) y) seed adv n with h'|⟨w,R,h'⟩ <;>
      simp only [h',hz,average,winning,offer,free_update,hs,false_and,unitCost,if_false,
        mul_zero,ev_const]

def Win (p : Script) : Prop :=
  ∃ z, Free h seed z ∧ asQuery z ∈ externalQueries h t a f v seed P p n LIFETIME ∧
    (schedule (Function.update h (asQuery z) 0) seed z).hit (h (asQuery z))

theorem win_rejoin (p : Script)
    (hr : Rejoin h (externalQueries h t a f v seed P p n LIFETIME)
      (asked h (ftsRead r (genuine h seed r)))) :
    Win h seed t n a f v P p := by
  obtain ⟨s,c,d,u,w,hs,hop,hm,hy,hn,he⟩ := hr
  obtain ⟨hst,hz⟩ := off_target h seed r s hs hop c d u w hy hn
  refine ⟨wire s c d,free_of_improper h seed _ hst ?_,hm,?_⟩
  · intro hp
    have hx := source h seed hs hp
    have hy' := source h seed hs (verifier h seed r _ hy)
    exact hn (congrArg (fun z : Node × Node => asQuery (wire s z.1 z.2)) (hx.trans hy'.symm))
  · rw [test_wire _ _ _ hs,asTest]
    dsimp only
    rw [← hz,Function.update_of_ne (Ne.symm hn)]
    exact he
open Classical in
noncomputable def reserved (xs : List Query) : Finset Block :=
  Finset.univ.filter fun z => Free h seed z ∧ asQuery z ∈ xs

theorem plain_count (xs : List Query) (s : Finset Block)
    (hs : ∀ z ∈ s, Budget.Plain (asQuery z) ∧ asQuery z ∈ xs) :
    (probes xs).card + s.card + (rootPairs t xs).card ≤ xs.length := by
  classical
  let ys := s.image asQuery
  have dis : Disjoint (probes xs) ys := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨-,k,m,he⟩ := Finset.mem_filter.mp hq
    have hg := (hs z hz).1.1
    rw [← he,Budget.salt_tag] at hg
    exact (by decide : ¬5 ≤ 2) hg
  have hcard : ((probes xs) ∪ ys).card = (probes xs).card + s.card := by
    rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ query_inj]
  rw [← hcard]
  refine separate_card xs _ _ rootWire rootWire_inj ?_ ?_ ?_
  · intro q hq
    rcases Finset.mem_union.mp hq with hm|hm
    · exact List.mem_toFinset.mp (Finset.mem_filter.mp hm).1
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hm
      exact (hs z hz).2
  · unfold rootPairs
    exact paid_mem _ rootWire (nodes t.pair) xs
  · intro r hr
    rcases Finset.mem_union.mp hr with hm|hm
    · obtain ⟨-,k,m,he⟩ := Finset.mem_filter.mp hm
      exact salt_separate r k m he
    · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hm
      exact root_plain r (hs z hz).1 he

open Classical in
theorem reserved_plain (xs : List Query) (z : Block) (hz : z ∈ reserved h seed xs) :
    Budget.Plain (asQuery z) ∧ asQuery z ∈ xs :=
  let h' := (Finset.mem_filter.mp hz).2
  ⟨h'.1.1.1,h'.2⟩

theorem reserved_count (xs : List Query) :
    (probes xs).card + (reserved h seed xs).card + (rootPairs t xs).card ≤ xs.length :=
  plain_count t xs _ (reserved_plain h seed xs)

theorem missing_consumed {p : Script} (hp : p ∈ support (strategies adv (rootPK h t)))
    (hm : MissingCut h t a f v seed P n p) :
    let xs := externalQueries h t a f v seed P p n LIFETIME
    (probes xs).card + (reserved h seed xs).card + (rootPairs t xs).card < xs.length := by
  classical
  dsimp only
  let xs := externalQueries h t a f v seed P p n LIFETIME
  obtain ⟨_,_,_,d,_,_,_,_,_,q,hx,hq,⟨s,_,rfl⟩,_⟩ :=
    witness_read h seed t adv n a f v P hp hm
  let z := wire s (wiresAt h seed s).1 (wiresAt h seed s).2
  have hn : z ∉ reserved h seed xs := by
    intro hz
    exact ((Finset.mem_filter.mp hz).2.1.2.2 d.route) hq
  have hw : ∀ b ∈ insert z (reserved h seed xs), Budget.Plain (asQuery b) ∧ asQuery b ∈ xs := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact ⟨(S2795.Budgets.onlyQueries_hQuery ..).mp (Retry.wire_plain ..),hx⟩
    · exact reserved_plain h seed xs u hu
  have ht := plain_count t xs _ hw
  rw [Finset.card_insert_of_notMem hn] at ht
  change (probes xs).card + (reserved h seed xs).card + (rootPairs t xs).card < xs.length
  omega

noncomputable def remaining : RateFn := fun h t i P n f p a v =>
  let xs := externalQueries h t a f v i P p n LIFETIME
  rate * (xs.length - (probes xs).card - (rootPairs t xs).card - (reserved h i xs).card : ℕ)

theorem free_debit (p : Script) :
    rate * aggregate Finset.univ offer h t seed P n f p a v +
      remaining h t seed P n f p a v = rootRemainder h t seed P n f p a v := by
  classical
  unfold aggregate offer remaining rootRemainder
  dsimp only
  let xs := externalQueries h t a f v seed P p n LIFETIME
  have hf : (reserved h seed xs).card ≤
      xs.length - (probes xs).card - (rootPairs t xs).card := by
    have := reserved_count h seed t xs
    omega
  rw [count_cost,← mul_add,← Nat.cast_add]
  exact congrArg (fun k : ℕ => rate * k) (Nat.add_sub_of_le hf)


theorem upper_of_no_win {p : Script} (hp : p ∈ support (strategies adv (rootPK h t)))
    (hm : Matched h seed t n a f v P p) (hn : ¬ Win h seed t n a f v P p) :
    Upper h seed t n a f v P p := by
  obtain ⟨hw,w,x,c,d,ho,hk,hn',top,hj,ha⟩ := hm
  obtain ⟨rfl,-⟩ := carry_of_ascent (base h f v) t x d.1 c top _ hj ha
  refine ⟨hw,w,x,d,top,ho,hk,hj,?_,?_⟩
  · rw [← fts_untouched h f v d.route x.2.1]
    exact ha
  · by_cases he : evalWithAnswerFn h (ftsRead d.route x.2.1) =
        (evalWithAnswerFn h (ftsSignM ask d.route seed)).roots
    · refine Or.inr ⟨?_,discrepancy h seed t w x d hk.1 (fun e => hn' ⟨rfl,e⟩)⟩
      by_contra hne
      exact hn (win_rejoin h seed t n a f v P d.route p (fts_rejoin h seed t adv n a f v P hp hw ho hk
        ((fts_untouched h f v d.route x.2.1).trans he) hne))
    · exact Or.inl he

/-- The unresolved part of the matched-path event and of missing cuts.
No probability payment is required here on traces already paid by a Win. -/
noncomputable def outstanding : RateFn := fun h t i P n f p a v =>
  unitCost ((Upper h i t n a f v P p ∨ MissingCut h t a f v i P n p) ∧
    ¬ Win h i t n a f v P p)

theorem binding_debit (D : Finset Query) :
    total adv n D matchedCost + total adv n D missingCost ≤
      total adv n D outstanding + total adv n D (aggregate Finset.univ winning) := by
  classical
  rw [← total_add,← total_add]
  apply total_mono
  intro h t seed P f p a v _ hp _
  unfold combine matchedCost missingCost
  let E := Matched h seed t n a f v P p
  let F := MissingCut h t a f v seed P n p
  have hcost : unitCost E + unitCost F = unitCost (E ∨ F) := by
    by_cases he : E
    · have hf : ¬ F := exclusive h seed t n a f v P p he
      simp only [unitCost,he,hf,if_true,if_false,true_or,add_zero]
    · simp only [unitCost,he,if_false,false_or,zero_add]
  rw [hcost]
  by_cases hh : Win h seed t n a f v P p
  · obtain ⟨z,hs,hv,ht⟩ := hh
    refine le_trans ?_ le_add_self
    have hu : unitCost (E ∨ F) ≤ 1 := by unfold unitCost;split <;> simp
    refine hu.trans (pay_single (fun z => winning z h t seed P n f p a v) z ?_)
    rw [winning,offer,unitCost,if_pos ht,unitCost,if_pos (And.intro hs hv),one_mul]
  · refine le_trans ?_ le_self_add
    unfold outstanding unitCost
    split
    · rename_i he
      apply le_of_eq
      symm
      apply if_pos
      exact ⟨he.imp_left (fun hm => upper_of_no_win h seed t adv n a f v P hp hm hh),hh⟩
    · exact zero_le


open Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr)

/-- Split the allowance for non-root ring queries. The second part
can pay for an input guess even on blocks where the output test fails. -/
noncomputable def reductionFee (r : ℕ) : ENNReal := fr (2^256 / r + 1) (2^256)
noncomputable def inputFee (s : Site) : ENNReal :=
  if s.op = 0 ∧ s.layer = 0 then 0
  else if s.op = 2 ∧ s.step = 0 then fr 1 (2^128)
  else reductionFee chainRadix

theorem split_fee (s : Site) : reductionFee (ringRadix s) + inputFee s ≤ rate := by
  rw [rate_frac,inputFee,ringRadix]
  split
  · rw [add_zero]
    exact fr_le_fr (by decide) (by decide) (by decide)
  · unfold edgeRadix
    split
    · rw [reductionFee,fr_add (by decide) (by decide)]
      exact fr_le_fr (by decide) (by decide) (by decide)
    · rw [reductionFee,fr_add (by decide) (by decide)]
      exact fr_le_fr (by decide) (by decide) (by decide)

open Classical in
noncomputable def savedFee : ENNReal :=
  if he : ∃ s, identifies b s then inputFee he.choose else 0

theorem split_schedule :
    Pr[(schedule h seed b).hit | ($ᵗ Answer : ProbComp Answer)] + savedFee b ≤ rate := by
  classical
  rw [schedule,savedFee]
  split
  · rename_i he
    apply le_trans _ (split_fee he.choose)
    refine add_le_add ?_ le_rfl
    have hl : ringRadix he.choose ≤ 2^129 := by
      unfold ringRadix edgeRadix
      split_ifs <;> decide
    have hp : 0 < ringRadix he.choose := by
      unfold ringRadix edgeRadix
      split_ifs <;> decide
    exact one_reduction _ hp hl _
  · rw [add_zero]
    exact Test.price _

noncomputable def saving (z : Block) : RateFn := scaleFee (savedFee z) (offer z)

theorem saving_price (D : Finset Query) (hd : Full D) :
    total adv n D (winning b) + total adv n D (saving b) ≤ rate * total adv n D (offer b) := by
  rw [saving,total_mul,total,onKeys_hash,total,onKeys_hash,← ev_const_mul,← ev_const_mul,
    ← expectedValue_add]
  apply expectedValue_mono_of_support
  intro k _
  rw [refresh D (asQuery b) (hd b) _,← ev_const_mul,← ev_const_mul,← expectedValue_add]
  apply expectedValue_mono_of_support
  intro g _
  simp only [winning_eq]
  rw [ev_indicator_mul,← add_mul]
  exact mul_le_mul_left (split_schedule _ _ b) _

noncomputable def allowance : RateFn := combine remaining (aggregate Finset.univ saving)

theorem split_paid (D : Finset Query) (hd : Full D) :
    total adv n D (aggregate Finset.univ winning) + total adv n D allowance ≤
      total adv n D rootRemainder := by
  have hp : total adv n D (aggregate Finset.univ winning) +
      total adv n D (aggregate Finset.univ saving) ≤
      total adv n D (scaleFee rate (aggregate Finset.univ offer)) := by
    rw [total_sum,total_sum,total_mul,total_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => saving_price adv n z D hd
  rw [allowance,total_add,← add_assoc,add_right_comm]
  refine (add_le_add_left hp _).trans ?_
  rw [← total_add]
  exact total_mono adv n D fun h t i P f p a v _ _ _ => (free_debit h i t n a f v P p).le

theorem after_split (D : Finset Query) (hd : Full D) :
    total adv n D matchedCost + total adv n D missingCost + total adv n D allowance ≤
      total adv n D outstanding + total adv n D rootRemainder := by
  refine (add_le_add_left (binding_debit adv n D) _).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (split_paid adv n D hd)

theorem below_of_split
    (hr : ∀ (a : Adversary sizes) (q : ℕ), 381547 ≤ q → q ≤ 2^127 →
      ∃ D, Covers a D ∧ Full D ∧
        total a q D outstanding + ENNReal.ofReal (1 / (2 : ℝ)^160) ≤
          total a q D allowance + ENNReal.ofReal ((q : ℝ) / (20000 * 2^127))) : BelowRoot := by
  intro a q hlo hhi
  obtain ⟨D,hc,hd,he⟩ := hr a q hlo hhi
  refine ⟨D,hc,hd,?_⟩
  have hf : total a q D allowance ≠ ∞ := by
    exact ne_of_lt (lt_of_le_of_lt (le_add_self.trans ((split_paid a q D hd).trans
      (le_add_self.trans (roots_paid a q D hd)))) (lt_top_iff_ne_top.mpr (unspent_finite a q D)))
  refine ENNReal.le_of_add_le_add_left hf ?_
  rw [← add_assoc,add_comm (total a q D allowance) (total a q D matchedCost + _)]
  refine (add_le_add (after_split a q D hd) le_rfl).trans ?_
  rw [add_right_comm,add_left_comm (total a q D allowance),← add_assoc (total a q D rootRemainder),
    add_comm (total a q D rootRemainder),add_right_comm _ (total a q D rootRemainder)]
  exact add_le_add he le_rfl


open S2795.Red (probEvent_uniform_pkRootOf_le probEvent_uniform_skSeed_le)

def halfOut (i : ℕ) (y : Answer) : Node :=
  (y.extractLsb' (128*(i%2)) 128).setWidth 129

theorem half_price (i : ℕ) (g : Node) :
    Pr[fun x => halfOut i x = g | ($ᵗ Answer : ProbComp Answer)] ≤ fr 1 (2^128) := by
  have hd : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hd with he | he
  · refine le_trans ?_ (probEvent_uniform_pkRootOf_le (g.setWidth 128))
    apply probEvent_mono
    intro x _ hx
    simp only [← hx,halfOut,he,Nat.mul_zero,S2795.pkRootOf]
    simp
  · refine le_trans ?_ (probEvent_uniform_skSeed_le (g.setWidth 128))
    apply probEvent_mono
    intro x _ hx
    simp only [← hx,halfOut,he,Nat.mul_one,S2795.skSeedOf]
    simp

theorem edge_answer (i : ℕ) (hi : i < 49) :
    ∃ q, edgeStart seed (Contest.run h) r i = reduce chainRadix (h q) := by
  have hu := r.sibling_lt i
  unfold edgeStart
  cases hk : 48-i with
  | zero =>
    have he : i = 48 := by omega
    subst i
    change r.sibling 48 < RING_M at hu
    rw [ftsRoundsM,(Contest.run h).out_bind,(Contest.run h).out_bind,(Contest.run h).out_pure]
    simp only [(Contest.run h).table_at _ hu,bottomCell,(Contest.run h).out_bind,
      (Contest.run h).out_pure]
    exact ⟨_,rfl⟩
  | succ k =>
    have he : 48-k = i+1 := by omega
    rw [ftsRoundsM,he,(Contest.run h).out_bind,(Contest.run h).out_bind,(Contest.run h).out_bind,
      (Contest.run h).out_pure]
    simp only [(Contest.run h).table_at _ hu,parentCell,(Contest.run h).out_bind,
      (Contest.run h).out_pure, Nat.succ_ne_zero,if_false]
    exact ⟨_,rfl⟩

noncomputable def fieldFee (i : ℕ) : ENNReal :=
  if i = 49 ∧ r.depth i = 6 then fr 1 (2^128) else reductionFee chainRadix

theorem priced_source (sd : List Digest) (d : Digest) (i : ℕ) (y : Node)
    (hs : HiddenSource h seed sd d i y) :
    ∃ (q : Query) (F : Answer → Node), y = F (h q) ∧
      ∀ g, Pr[fun x => F x = g | ($ᵗ Answer : ProbComp Answer)] ≤ fieldFee d.route i := by
  rcases hs with ⟨rfl,hd,hx,_⟩ | ⟨hi,_,hx,_⟩ | ⟨k,_,he,hx,_⟩
  · refine ⟨_,halfOut (d.route.index 49),hx,fun g => ?_⟩
    rw [fieldFee,if_pos ⟨rfl,hd⟩]
    exact half_price _ _
  · obtain ⟨q,hq⟩ := edge_answer h seed d.route i hi
    refine ⟨q,reduce chainRadix,hx.trans hq,fun g => ?_⟩
    rw [fieldFee,if_neg (fun h => (Nat.ne_of_lt hi) h.1)]
    exact one_reduction _ (by decide) (by decide) _
  · have hn : ¬ (i = 49 ∧ d.route.depth i = 6) := by
      rintro ⟨_,hd⟩
      rw [hd] at he
      change 6 - 6 = _ at he
      omega
    refine ⟨_,reduce (edgeRadix (chainSite d.route i) k),hx,fun g => ?_⟩
    rw [fieldFee,if_neg hn,edgeRadix]
    split
    · exact (one_reduction _ (by decide) (by decide) _).trans (fr_le_fr (by decide) (by decide) (by decide))
    · exact one_reduction _ (by decide) (by decide) _

theorem saved_wire (s : Site) (hs : s.Valid) (x y : Node) :
    savedFee (wire s x y) = inputFee s := by
  have hq : ∃ j, identifies (wire s x y) j := ⟨s,hs,x,y,rfl⟩
  obtain ⟨hj,c,d,he⟩ := hq.choose_spec
  rw [savedFee,dif_pos hq,(wire_inj hj hs he).1]

theorem funded {i : ℕ} (hi : i < 50) {x : Node} {q : Query} (hc : Consumes r i x q) :
    ∃ z, q = asQuery z ∧
      (savedFee z = fieldFee r i ∨ (i = 0 ∧ (r.depth i).val = 0)) := by
  rcases hc with ⟨hd,rfl⟩ | ⟨hd,⟨rfl,rfl⟩|⟨hl,y,rfl⟩⟩
  · let j := 6 - (r.depth i).val
    have hj : j < 6 := by unfold j; omega
    have hv : (chainSite r i).Valid := by
      rw [chainSite]
      split
      · exact ⟨le_rfl,Closure.index_lt r 49,by dsimp [terminal]; decide,by dsimp [terminal]; decide⟩
      · exact incoming_valid _ _ _ (by omega) (r.sibling_lt i)
    have hw : ({chainSite r i with step := j}).Valid :=
      ⟨hv.1,hv.2.1,hv.2.2.1,hj⟩
    refine ⟨_,rfl,Or.inl ?_⟩
    rw [chainStep,saved_wire _ hw,inputFee,fieldFee]
    have he : j = 0 ↔ r.depth i = 6 := by unfold j; omega
    by_cases hh : i = 49
    · simp [chainSite,hh,terminal,he]
    · simp [chainSite,hh,incoming]
  · have hw : (bottom r (r.index 49)).Valid :=
      ⟨le_rfl,Closure.index_lt _ _,by dsimp [bottom]; decide,by dsimp [bottom]; decide⟩
    refine ⟨_,rfl,Or.inl ?_⟩
    rw [saved_wire _ hw,inputFee,fieldFee]
    have hn : r.depth 49 ≠ 6 := by omega
    simp [bottom,hn]
  · have hw : (merge r i (r.index i)).Valid :=
      ⟨show i ≤ 49 by omega,Closure.index_lt _ _,by dsimp [merge]; decide,by dsimp [merge]; decide⟩
    refine ⟨_,rfl,?_⟩
    by_cases hh : i = 0
    · exact Or.inr ⟨hh,hd⟩
    left
    rw [saved_wire _ hw,inputFee,fieldFee]
    simp [merge,hh,Nat.ne_of_lt hl]

/-- The marginal fresh-answer statement keeps both the observed consuming
block and the actual source query. For an adaptive bound one must still
couple the view when this answer changes. -/
theorem missing_fresh {p : Script} (hp : p ∈ support (strategies adv (rootPK h t)))
    (hm : MissingCut h t a f v seed P n p) :
    let z := shadow h t a f v seed P p [] 0
    ∃ w x c d, z.out = some w ∧ CheckedPath (base h f v) (rootPK h t) w x c d ∧
      v (lastPoint w) = some d ∧ ∃ i < 50, ∃ u : Block,
        asQuery u ∈ externalQueries h t a f v seed P p n LIFETIME ∧
        asQuery u ∈ asked h (ftsRead d.route (genuine h seed d.route)) ∧
        Consumes d.route i (fieldValue x.2.1 i) (asQuery u) ∧
        HiddenSource h seed (digests a v P z.log) d i (fieldValue x.2.1 i) ∧
        Downstream h a v P z.log d.route i (fieldValue x.2.1 i) ∧
        ∃ (q : Query) (F : Answer → Node), fieldValue x.2.1 i = F (h q) ∧
          (∀ g, Pr[fun y => F y = g | ($ᵗ Answer : ProbComp Answer)] ≤ fieldFee d.route i) ∧
          (savedFee u = fieldFee d.route i ∨ (i = 0 ∧ (d.route.depth i).val = 0)) := by
  obtain ⟨w,x,c,d,ho,hk,hv,i,hi,q,hex,hq,_,hc,hs,hd⟩ :=
    witness_read h seed t adv n a f v P hp hm
  obtain ⟨u,rfl,hu⟩ := funded d.route hi hc
  obtain ⟨q,F,hy,he⟩ := priced_source h seed _ _ _ _ hs
  exact ⟨w,x,c,d,ho,hk,hv,i,hi,u,hex,hq,hc,hs,hd,q,F,hy,he,hu⟩


end Ring
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
