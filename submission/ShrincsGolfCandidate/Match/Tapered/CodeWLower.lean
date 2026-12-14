import ShrincsGolfCandidate.Match.Tapered.CodeWReplay
import ShrincsGolfCandidate.S2795.RedBillMass

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] HT.leafM HT.decodeWord HT.parentNode HT.parent HT.sibling
  HT.wordBlock HT.joinLeaf ftsVerifyM ftsSignM makeTopM decode reply base attemptM
  HT.layerM HT.pathM HT.climbM HT.topSibling HT.joinTop encode topStrip topPath
  Route.ofRank Route.unrank Route.blocks

variable (h : Hash) (seed : Seed) (t : Contest.Top) (adv : Adversary sizes) (n : ℕ)
  (a : Message → Answer) (f : Fibers) (v : Values) (P : Bgs4.Ext2899.R97.Prm Counter Digest)

/-! The top member opposite the reconstructed child is fixed by the
authenticated pair. Its high bits fix the full transmitted quotient and
HMsg carry, including for shallow leaves. -/

def side (b : Bool) (q : Node × Node) : Node := if b then q.2 else q.1

theorem orient_sides (b : Bool) (x y : Node) :
    side b (orient b x y) = x ∧ side (!b) (orient b x y) = y := by
  cases b <;> exact ⟨rfl,rfl⟩

def finalBit (p : Pos) (l : ℕ) : Bool :=
  (HT.index p l / 2).testBit (HT.pathLen p l - 2)

theorem top_opposite (p : Pos) :
    (topPath p 3 t.pair).1.getLastD 0 = side (!(finalBit p 3)) (nodes t.pair) := by
  simp only [topPath, finalBit, Nat.sub_sub, show 1+1 = 2 from rfl]
  cases (HT.index p 3 / 2).testBit (HT.pathLen p 3 - 2) <;> simp [side,nodes]

theorem climb_top (p : Pos) (s : HTFields) (top k j i : ℕ) (cur : Node) :
    let q := evalWithAnswerFn h (HT.climbM ask p s 3 top k j i cur)
    side (!(i.testBit k)) q = HT.topSibling top (side (i.testBit k) q) := by
  induction k generalizing j i cur with
  | zero =>
    simp only [HT.climbM,evalWithAnswerFn_pure,if_true]
    rw [(orient_sides ..).1,(orient_sides ..).2]
  | succ k ih =>
    simp only [HT.climbM,evalWithAnswerFn_bind,Nat.testBit_succ]
    exact ih _ _ _

theorem path_top (p : Pos) (s : HTFields) (top : ℕ) (ds : List ℕ) (sib : Node) :
    let q := evalWithAnswerFn h (HT.pathM ask p s 3 top ds sib)
    side (!(finalBit p 3)) q = HT.topSibling top (side (finalBit p 3) q) := by
  simp only [HT.pathM,evalWithAnswerFn_bind,finalBit]
  exact climb_top h p s top _ _ _ _

theorem layer_top (p : Pos) (s : HTFields) (ctr top : ℕ) (r q : Node × Node)
    (he : evalWithAnswerFn h (HT.layerM ask p s ctr top 3 r) = some q) :
    side (!(finalBit p 3)) q = HT.topSibling top (side (finalBit p 3) q) := by
  rw [HT.layerM,evalWithAnswerFn_bind] at he
  split at he
  · rw [evalWithAnswerFn_pure] at he
    cases he
  · split at he
    · rw [evalWithAnswerFn_pure] at he
      cases he
    · rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at he
      cases Option.some.inj he
      exact path_top h p s top _ _

theorem strip_join (s : HTFields) (c : Carry) (top : ℕ) (cur : Node)
    (hj : HT.joinTop s c = some top) :
    topStrip (HT.topSibling top cur) = (s.2.2.1.val,c) ∧
      (HT.topSibling top cur).toNat % 2^19 = cur.toNat % 2^19 := by
  have aux (x y z : ℕ) (hy : y < 154000) (hlt : (x * 154000 + y) * 2^19 < 135 * 2^120) :
      let w := ((x * 154000 + y) * 2^19 + z % 2^19) % 2^129
      w / 2^19 / 154000 = x ∧ w / 2^19 % 154000 = y ∧ w % 2^19 = z % 2^19 := by
    dsimp only
    have hz : z % 2^19 < 2^19 := Nat.mod_lt _ (by decide)
    have hl : (x * 154000 + y) * 2^19 + z % 2^19 < 2^129 :=
      lt_of_lt_of_le (add_lt_add hlt hz) (by decide)
    rw [Nat.mod_eq_of_lt hl, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hz,
      Nat.add_comm (_ * 2^19), Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt hz, Nat.zero_add, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hy,
      Nat.add_comm (_ * 154000), Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hy,
      Nat.zero_add]
    exact ⟨rfl,rfl,rfl⟩
  simp only [HT.joinTop] at hj
  split at hj
  · rename_i hlt
    rw [← Option.some.inj hj]
    obtain ⟨h₁,h₂,h₃⟩ := aux s.2.2.1.val c.val cur.toNat c.isLt hlt
    simp only [topStrip, HT.topSibling, BitVec.toNat_ofNat]
    exact ⟨Prod.ext h₁ (Fin.ext h₂), h₃⟩
  · cases hj

theorem carry_of_ascent (x : ParsedSig) (p : Pos) (c : Carry)
    (top : ℕ) (a₀ : Node × Node) (hj : HT.joinTop x.2.2 c = some top)
    (ha : Ascent h x p top (nodes t.pair) [0,1,2,3] a₀) :
    c = topTarget t p ∧
    x.2.2.2.2.1.val = (topStrip ((topPath p 3 t.pair).1.getLastD 0)).1 ∧
    t.pair.1.val.toNat % 2^19 = t.pair.2.val.toNat % 2^19 := by
  simp only [Ascent] at ha
  obtain ⟨_,_,_,_,r,_,q,hq,rfl⟩ := ha
  have he := layer_top h p x.2.2 _ top r (nodes t.pair) hq
  have hs := strip_join _ _ _ (side (finalBit p 3) (nodes t.pair)) hj
  rw [← he] at hs
  unfold topTarget
  rw [top_opposite,hs.1]
  refine ⟨rfl,rfl,?_⟩
  have hm := hs.2
  cases e : finalBit p 3 <;> rw [e] at hm
  · exact hm.symm
  · exact hm

/-- The nonce is fixed even when the signer cannot produce an opening.
A successful attempt differing from the forgery must differ in a counter,
an FTS field or an HT field. -/
def Discrepancy (x : ParsedSig) (d : Digest) : Prop :=
  let r : Nonce := (x.1.1,x.1.2.1)
  (∃ l < 4, evalWithAnswerFn h (attemptM seed t r d) = .inl l ∧
      failed h seed t d.1 l = true ∧ d.1 ∉ pool h seed t) ∨
  (∃ ctr ht, let proof := packFts (evalWithAnswerFn h (ftsSignM ask d.route seed))
    evalWithAnswerFn h (attemptM seed t r d) =
        .inr (encode ((r.1,r.2,ctr),proof,ht)) ∧
      d.1 ∈ pool h seed t ∧
      (ctr ≠ x.1.2.2 ∨ proof ≠ x.2.1 ∨ ht ≠ x.2.2))

theorem discrepancy (w : Forgery sizes) (x : ParsedSig) (d : Digest)
    (hx : decode w.signature = some x)
    (hne : reply h seed t (lastPoint w).1 d ≠ some w.signature) :
    Discrepancy h seed t x d := by
  let r : Nonce := (x.1.1,x.1.2.1)
  have ho := attempt_outcome h seed t r d
  rw [point_of w x hx] at hne
  change reply h seed t (nonceCounter r) d ≠ some w.signature at hne
  rw [reply,nonce_back] at hne
  unfold Discrepancy
  cases ha : evalWithAnswerFn h (attemptM seed t r d) with
  | inl l =>
    rw [ha] at ho
    refine Or.inl ⟨l,ho.1,ha,ho.2,?_⟩
    intro hm
    exact Bool.false_ne_true (((mem_pool h seed t d.1).mp hm ⟨l,ho.1⟩).symm.trans ho.2)
  | inr sig =>
    rw [ha] at ho hne
    obtain ⟨hl,ctr,ht,he⟩ := ho
    subst sig
    refine Or.inr ⟨ctr,ht,ha,hl,?_⟩
    by_contra! hsame
    obtain ⟨hc,hf,ht'⟩ := hsame
    apply hne
    dsimp only
    rw [hc,hf,ht']
    exact congrArg some (encode_decode hx)

theorem matched_discrepancy (p : Script) (hm : Matched h seed t n a f v P p) :
    let z := shadow h t a f v seed P p [] 0
    Succeeds n z ∧ ∃ w x d, z.out = some w ∧
    CheckedPath (base h f v) (rootPK h t) w x (topTarget t d.1) d ∧
    x.2.2.2.2.1.val = (topStrip ((topPath d.1 3 t.pair).1.getLastD 0)).1 ∧
    t.pair.1.val.toNat % 2^19 = t.pair.2.val.toNat % 2^19 ∧
    Discrepancy h seed t x d := by
  obtain ⟨hw,w,x,c,d,ho,hk,hn,top,hj,ha⟩ := hm
  obtain ⟨rfl,hx,ht⟩ := carry_of_ascent (base h f v) t x d.1 c top _ hj ha
  exact ⟨hw,w,x,d,ho,hk,hx,ht,
    discrepancy h seed t w x d hk.1 (fun e => hn ⟨rfl,e⟩)⟩

/-! Exact fresh-answer prices. These lemmas apply to an independently
refreshed answer, with a fixed target. They make no assumption of
independence between two paths in an adaptive history. -/
open Bgs4.Security.WaveD.Kernel (fr fr_add card_fiber_mod_le fr_le_fr)
open S2795.Red (frac_mass_le frac_red_fields probEvent_uniform_toNat_le)

theorem rate_frac : rate = fr (2^59+135) (135*2^179) := by
  rw [rate,queryCharge,fr, ENNReal.ofReal_div_of_pos (by positivity)]
  norm_num

theorem parent_nat (x : Answer) :
    (HT.parentNode x).toNat =
      (x.extractLsb' 0 120).toNat + ((x.extractLsb' 128 64).toNat % A) * 2^120 := by
  rw [HT.parentNode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have hl := (x.extractLsb' 0 120).isLt
  have hh := Nat.mod_lt (x.extractLsb' 128 64).toNat (show 0 < A by decide)
  unfold A at *
  omega

theorem one_parent (g : Node) :
    Pr[fun x => HT.parentNode x = g | ($ᵗ Answer : ProbComp Answer)] ≤ rate := by
  refine (frac_mass_le A (by decide) (by decide) 120 8 rfl (g.toNat % 2^120)
    (g.toNat / 2^120) _ ?_).trans ?_
  · intro x hx
    exact frac_red_fields A 120 x g (hx ▸ parent_nat x)
  · rw [rate_frac,fr_add (by decide) (by decide)]
    exact fr_le_fr (by decide) (by decide) (by decide)

theorem one_reduction (r : ℕ) (hp : 0 < r) (hr : r ≤ 2^129) (g : Node) :
    Pr[fun x => reduce r x = g | ($ᵗ Answer : ProbComp Answer)] ≤
      fr (2^256 / r + 1) (2^256) := by
  refine (probEvent_uniform_toNat_le 256 (fun n => n % r = g.toNat) _ ?_).trans ?_
  · intro x hx
    rw [← hx,reduce,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (lt_of_lt_of_le (Nat.mod_lt x.toNat hp) hr)]
  · exact fr_le_fr (by decide) (by decide) (Nat.mul_le_mul_right _ (card_fiber_mod_le _ _ _))

theorem one_merkle (g : Node) :
    Pr[fun x => reduce merkleRadix x = g | ($ᵗ Answer : ProbComp Answer)] ≤ rate := by
  refine (one_reduction _ (by decide) (by decide) g).trans ?_
  rw [rate_frac]
  exact fr_le_fr (by decide) (by decide) (by decide)

theorem two_chains (r u : ℕ) (hr : r = chainRadix ∨ r = guardRadix)
    (hu : u = chainRadix ∨ u = guardRadix) (x y : Node) :
    Pr[fun a => reduce r a = x | ($ᵗ Answer : ProbComp Answer)] +
    Pr[fun a => reduce u a = y | ($ᵗ Answer : ProbComp Answer)] ≤ rate := by
  have upper (d : ℕ) (hd : d = chainRadix ∨ d = guardRadix) (z : Node) :
      Pr[fun a => reduce d a = z | ($ᵗ Answer : ProbComp Answer)] ≤
        fr (2^256 / chainRadix + 1) (2^256) := by
    rcases hd with rfl|rfl
    · exact one_reduction _ (by decide) (by decide) _
    · exact (one_reduction _ (by decide) (by decide) _).trans (fr_le_fr (by decide) (by decide) (by decide))
  refine (add_le_add (upper r hr x) (upper u hu y)).trans ?_
  rw [rate_frac,fr_add (by decide) (by decide)]
  exact fr_le_fr (by decide) (by decide) (by decide)

/-! Locate a missing field in the actual signing computation. At depth six
it is either a secret PRF half or an undisclosed endpoint. At a later
cut it is the reduction of a particular last query in the chain. -/

def edgeRadix (s : Site) (j : ℕ) : ℕ :=
  if s.op = 2 ∧ j = 0 then guardRadix else chainRadix

theorem last_step (s : Site) (k : ℕ) (x : Node) :
    evalWithAnswerFn h (walk ask s (k+1) 0 x) =
      reduce (edgeRadix s k)
        (h (asQuery (chainStep s k (evalWithAnswerFn h (walk ask s k 0 x))))) := by
  have hw := (Contest.run h).walk_split s k 1 0 x
  rw [Nat.zero_add] at hw
  refine hw.symm.trans ?_
  change evalWithAnswerFn h (walk ask s 1 k (evalWithAnswerFn h (walk ask s k 0 x))) = _
  rw [walk,evalWithAnswerFn_bind,walk,evalWithAnswerFn_pure]
  rfl

def HiddenSource (sd : List Digest) (d : Digest) (i : ℕ) (y : Node) : Prop :=
  let r := d.route
  let u := Contest.run h
  let S := histAt sd d.1
  let s := chainSite r i
  let start := chainStart seed u r i
  (i = 49 ∧ r.depth i = 6 ∧ y = terminalStart seed u r ∧
    ∀ g ∈ sd, g.1 = d.1 → g.route.index 49 = r.index 49 → g.route.depth 49 < 6) ∨
  (i < 49 ∧ r.depth i = 6 ∧ y = edgeStart seed u r i ∧
    ¬ known S (i+1) (r.sibling i) ∧ ¬ cut S i (r.sibling i) 6) ∨
  (∃ k < 6, 6 - (r.depth i).val = k+1 ∧
    y = reduce (edgeRadix s k) (h (asQuery (chainStep s k (u.out (walk ask s k 0 start))))) ∧
    ∀ g ∈ sd, ∀ j < 50, s = chainSite g.route j → k+1 < 6 - (g.route.depth j).val)

theorem missing_source (sd : List Digest) (d : Digest) (i : ℕ) (hi : i < 50)
    (hu : ¬ available (histAt sd d.1) d.route i (d.route.depth i)) :
    HiddenSource h seed sd d i (chainValue seed (Contest.run h) d.route i) := by
  unfold HiddenSource
  cases hk : 6 - (d.route.depth i).val with
  | zero =>
    have hd : d.route.depth i = 6 := by
      apply Fin.ext
      change (d.route.depth i).val = 6
      omega
    have hx : chainValue seed (Contest.run h) d.route i =
        chainStart seed (Contest.run h) d.route i := by
      rw [chainValue,hk,walk,(Contest.run h).out_pure]
    by_cases he : i = 49
    · subst i
      refine Or.inl ⟨rfl,hd,by rw [hx,chainStart,if_pos rfl],?_⟩
      intro g hg hp hg'
      have heq : chainSite d.route 49 = chainSite g.route 49 := by
        simp only [chainSite,if_true,terminal,route_position,hp,hg']
      exact (missing_depth hu hg heq).trans_eq hd
    · rw [hd,available,if_neg he,not_or] at hu
      exact Or.inr (Or.inl ⟨by omega,hd,by rw [hx,chainStart,if_neg he],hu⟩)
  | succ k =>
    refine Or.inr (Or.inr ⟨k,by omega,hk,?_,?_⟩)
    · rw [chainValue,hk]
      exact last_step h _ _ _
    · intro g hg j _ heq
      have hl := missing_depth hu hg heq
      omega

theorem missing_location (p : Script) (hm : MissingCut h t a f v seed P n p) :
    let z := shadow h t a f v seed P p [] 0
    ∃ w x c d, z.out = some w ∧ CheckedPath (base h f v) (rootPK h t) w x c d ∧
      v (lastPoint w) = some d ∧ ∃ i < 50,
        HiddenSource h seed (digests a v P z.log) d i (fieldValue x.2.1 i) ∧
        Downstream h a v P z.log d.route i (fieldValue x.2.1 i) := by
  obtain ⟨w,x,c,d,ho,hk,hv,i,hi,hu,hfield,hd⟩ := strict_disclosure h t a f v seed P n p hm
  exact ⟨w,x,c,d,ho,hk,hv,i,hi,by rw [hfield]; exact missing_source h seed _ d i hi hu,hd⟩


/-! A second opening to the same FTS roots must reconverge at a
particular valid wire address. Both preimages occur in actual query
lists, even for a shortened chain of length zero. -/
open S2795.Red (asked asked_bind asked_hQuery asked_pure)
attribute [local irreducible] ftsVerifyRoundsM walk Route.index Route.sibling wire reduce address

def ringRadix (s : Site) :=
  if s.op = 0 ∧ s.layer = 0 then merkleRadix else edgeRadix s s.step

def Rejoin (xs ys : List Query) : Prop :=
  ∃ (s : Site) (a b c d : Node), s.Valid ∧ s.op ≤ 3 ∧
    asQuery (wire s a b) ∈ xs ∧ asQuery (wire s c d) ∈ ys ∧
    asQuery (wire s a b) ≠ asQuery (wire s c d) ∧
    reduce (ringRadix s) (h (asQuery (wire s a b))) =
      reduce (ringRadix s) (h (asQuery (wire s c d)))

theorem restrict_clean {xs ys xs' ys' : List Query} (hc : ¬ Rejoin h xs ys)
    (hx : xs' ⊆ xs) (hy : ys' ⊆ ys) : ¬ Rejoin h xs' ys' := by
  rintro ⟨s,a,b,c,d,hs,hop,hx',hy',hne,he⟩
  exact hc ⟨s,a,b,c,d,hs,hop,hx hx',hy hy',hne,he⟩

theorem wire_back {xs ys : List Query} (hc : ¬ Rejoin h xs ys)
    {s : Site} (hs : s.Valid) (hop : s.op ≤ 3) {a b c d : Node}
    (hx : asQuery (wire s a b) ∈ xs) (hy : asQuery (wire s c d) ∈ ys)
    (he : reduce (ringRadix s) (h (asQuery (wire s a b))) =
          reduce (ringRadix s) (h (asQuery (wire s c d)))) : a = c ∧ b = d := by
  by_cases hq : asQuery (wire s a b) = asQuery (wire s c d)
  · exact (wire_injective hs hs hq).2
  · exact (hc ⟨s,a,b,c,d,hs,hop,hx,hy,hq,he⟩).elim

theorem walk_back (s : Site) (hs : s.Valid) (hop : s.op = 1 ∨ s.op = 2)
    (k j : ℕ) (hj : j + k ≤ 6) (x y : Node)
    (hc : ¬ Rejoin h (asked h (walk ask s k j x)) (asked h (walk ask s k j y)))
    (he : evalWithAnswerFn h (walk ask s k j x) = evalWithAnswerFn h (walk ask s k j y)) :
    x = y := by
  induction k generalizing j x y with
  | zero => simpa only [walk,evalWithAnswerFn_pure] using he
  | succ k ih =>
    simp only [walk,asked_bind,ask,asked_hQuery,List.singleton_append,
      evalWithAnswerFn_bind,S2795.Scheme.evalWithAnswerFn_hQuery] at hc he
    have ht : Site.Valid {s with step := j} := ⟨hs.1,hs.2.1,hs.2.2.1,by dsimp; omega⟩
    have hh := ih (j+1) (by omega) _ _
      (restrict_clean h hc (List.subset_cons_of_subset _ (List.Subset.refl _))
        (List.subset_cons_of_subset _ (List.Subset.refl _))) he
    refine (wire_back h hc ht (by dsimp; omega) (a := x) (b := 0) (c := y) (d := 0)
      List.mem_cons_self List.mem_cons_self ?_).1
    simpa only [ringRadix,edgeRadix,show s.op ≠ 0 by omega, false_and, if_false,chainStep] using hh

theorem clean_first {xs ys us vs : List Query} (hc : ¬ Rejoin h (xs ++ us) (ys ++ vs)) :
    ¬ Rejoin h xs ys :=
  restrict_clean h hc (fun _ => List.mem_append_left _) (fun _ => List.mem_append_left _)

theorem clean_rest {xs ys us vs : List Query} (hc : ¬ Rejoin h (xs ++ us) (ys ++ vs)) :
    ¬ Rejoin h us vs :=
  restrict_clean h hc (fun _ => List.mem_append_right _) (fun _ => List.mem_append_right _)

theorem orient_back (b : Bool) {x y z w : Node}
    (he : orient b x y = orient b z w) : x = z ∧ y = w := by
  cases b <;> simp_all only [orient, Bool.false_eq_true, if_false,if_true,Prod.mk.injEq,and_comm,true_and]

theorem rounds_back (r : Route) (x y : Opening) (k : ℕ) (hk : k ≤ 49)
    (hc : ¬ Rejoin h (asked h (ftsVerifyRoundsM ask r x k)) (asked h (ftsVerifyRoundsM ask r y k)))
    (he : evalWithAnswerFn h (ftsVerifyRoundsM ask r x k) =
          evalWithAnswerFn h (ftsVerifyRoundsM ask r y k)) :
    x.privateCut = y.privateCut ∧ ∀ i, 49-k ≤ i → i < 49 → x.edge i = y.edge i := by
  induction k with
  | zero =>
    simp only [ftsVerifyRoundsM,asked_bind,ask,asked_hQuery,asked_pure,List.append_nil,
      evalWithAnswerFn_bind,evalWithAnswerFn_pure,S2795.Scheme.evalWithAnswerFn_hQuery] at hc he
    have ht : (bottom r (r.index 49)).Valid :=
      ⟨le_rfl,Closure.index_lt r 49,by dsimp [bottom]; decide,by dsimp [bottom]; decide⟩
    have hh := wire_back h (clean_rest h hc) ht (by dsimp [bottom]; decide)
      (List.mem_singleton_self _) (List.mem_singleton_self _) (by
        simpa only [ringRadix,edgeRadix,bottom,show ¬ (3:ℕ) = 2 by decide,
          show ¬ (3:ℕ) = 0 by decide,false_and,if_false] using he)
    exact ⟨walk_back h (terminal r (r.index 49))
        ⟨le_rfl,Closure.index_lt r 49,by dsimp [terminal]; decide,by dsimp [terminal]; decide⟩ (Or.inr rfl)
        (r.depth 49).val (6-(r.depth 49).val) (by omega) _ _ (clean_first h hc) hh.1,fun _ hi hj => by omega⟩
  | succ k ih =>
    simp only [ftsVerifyRoundsM,asked_bind,ask,asked_hQuery,asked_pure,List.append_nil,
      evalWithAnswerFn_bind,evalWithAnswerFn_pure,S2795.Scheme.evalWithAnswerFn_hQuery] at hc he
    let l := 48-k
    have hl : l ≤ 48 := Nat.sub_le _ _
    have ht : (merge r l (r.index l)).Valid :=
      ⟨show l ≤ 49 by omega,Closure.index_lt _ _,by dsimp [merge]; decide,by dsimp [merge]; decide⟩
    have hm := clean_rest h (clean_rest h hc)
    have hh := wire_back h (clean_rest h hm) ht (by dsimp [merge]; decide)
      (List.mem_singleton_self _) (List.mem_singleton_self _) (by
        simpa only [ringRadix,edgeRadix,merge,true_and,show ¬ (0:ℕ) = 2 by decide,
          false_and,if_false,l] using he)
    have hv := orient_back (r.branch l) (Prod.ext hh.1 hh.2)
    have hi : (incoming r (l+1) (r.index (l+1))).Valid :=
      ⟨show l+1 ≤ 49 by omega,Closure.index_lt _ _,by dsimp [incoming]; decide,by dsimp [incoming]; decide⟩
    have hq : (incoming r (l+1) (r.sibling l)).Valid :=
      ⟨show l+1 ≤ 49 by omega,lt_of_lt_of_le (r.sibling_lt _) (width_le _),by dsimp [incoming]; decide,by dsimp [incoming]; decide⟩
    have hp := walk_back h _ hi (Or.inl rfl) 6 0 (by decide) _ _
      (clean_first h (clean_rest h hc)) hv.1
    have hs := walk_back h _ hq (Or.inl rfl) (r.depth l).val (6-(r.depth l).val) (by omega)
      _ _ (clean_first h hm) hv.2
    obtain ⟨h0,hprev⟩ := ih (by omega) (clean_first h hc) hp
    refine ⟨h0,?_⟩
    intro i hlow hhigh
    by_cases hli : i = l
    · subst i; exact hs
    · exact hprev _ (by dsimp [l] at hli; omega) hhigh

theorem field_num {m : ℕ} (hm : m ≤ 2^129) {i j : Fin m}
    (hij : BitVec.ofNat 129 i.val = BitVec.ofNat 129 j.val) : i = j := by
  apply Fin.ext
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (i.isLt.trans_le hm),
    Nat.mod_eq_of_lt (j.isLt.trans_le hm)] using congrArg BitVec.toNat hij

def ftsRead (r : Route) (x : FtsFields) := ftsVerifyM ask r x.opening x.other

theorem fts_back (r : Route) (x y : FtsFields)
    (hc : ¬ Rejoin h (asked h (ftsRead r x)) (asked h (ftsRead r y)))
    (he : evalWithAnswerFn h (ftsRead r x) = evalWithAnswerFn h (ftsRead r y)) : x = y := by
  simp only [ftsRead,ftsVerifyM,asked_bind,asked_pure,List.append_nil,
    evalWithAnswerFn_bind,evalWithAnswerFn_pure] at hc he
  obtain ⟨h1,h2⟩ := orient_back r.root he
  obtain ⟨h3,h4⟩ := rounds_back h r _ _ 49 le_rfl hc h1
  refine Prod.ext (field_num (by decide) h2) (Prod.ext (field_num (by decide) h3) ?_)
  funext j
  apply field_num (by decide)
  simpa only [FtsFields.opening,dif_pos j.isLt] using h4 j.val (Nat.zero_le _) j.isLt

open S2795.Budgets (OnlyQueries onlyQueries_bind onlyQueries_pure evalWithAnswerFn_congr_of_onlyQueries)

theorem plain_none {q : Query} (hq : Budget.Plain q) : address q = none := by
  cases he : address q with
  | none => rfl
  | some p => exact False.elim (message_low p (by rw [(address_iff ..).mp he]; exact hq.1))

theorem asked_on {α : Type} {oa : OracleComp HashSpec α} {Q : Query → Prop}
    (hp : OnlyQueries Q oa) {h1 h2 : Hash} (he : ∀ q, Q q → h1 q = h2 q) :
    asked h1 oa = asked h2 oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => rw [asked_pure,asked_pure]
  | query_bind q k ih =>
    change q :: asked h1 (k (h1 q)) = q :: asked h2 (k (h2 q))
    rw [he q hp.1,ih (h2 q) (hp.2 _)]

theorem asked_plain {α : Type} {oa : OracleComp HashSpec α} (hp : OnlyQueries Budget.Plain oa) :
    asked (base h f v) oa = asked h oa :=
  asked_on hp (fun _ hq => base_none h f v (plain_none hq))

theorem fts_read_plain (r : Route) (x : FtsFields) :
    OnlyQueries Budget.Plain (ftsRead r x) := by
  have aux (k : ℕ) : OnlyQueries Budget.Plain (ftsVerifyRoundsM ask r x.opening k) := by
    induction k with
    | zero =>
      rw [ftsVerifyRoundsM]
      exact onlyQueries_bind (Retry.walk_plain ..) fun _ =>
        onlyQueries_bind (Retry.wire_plain ..) fun _ => onlyQueries_pure _ _
    | succ k ih =>
      rw [ftsVerifyRoundsM]
      exact onlyQueries_bind ih fun _ => onlyQueries_bind (Retry.walk_plain ..) fun _ =>
        onlyQueries_bind (Retry.walk_plain ..) fun _ =>
        onlyQueries_bind (Retry.wire_plain ..) fun _ => onlyQueries_pure _ _
  rw [ftsRead,ftsVerifyM]
  exact onlyQueries_bind (aux 49) fun _ => onlyQueries_pure _ _

theorem fts_untouched (r : Route) (x : FtsFields) :
    evalWithAnswerFn (base h f v) (ftsRead r x) = evalWithAnswerFn h (ftsRead r x) :=
  evalWithAnswerFn_congr_of_onlyQueries (fts_read_plain ..)
    (fun _ hq => base_none h f v (plain_none hq))

theorem fts_probe {p : Script} (hp : p ∈ support (strategies adv (rootPK h t)))
    {w : Forgery sizes} (hw : Succeeds n (shadow h t a f v seed P p [] 0))
    (ho : (shadow h t a f v seed P p [] 0).out = some w)
    {x : ParsedSig} {c : Carry} {d : Digest}
    (hk : CheckedPath (base h f v) (rootPK h t) w x c d)
    {q : Query} (hq : q ∈ asked h (ftsRead d.route x.2.1)) :
    q ∈ externalQueries h t a f v seed P p n LIFETIME := by
  have plain {α : Type} {oa : OracleComp HashSpec α} (h0 : OnlyQueries Budget.Plain oa)
      (h1 : q ∈ asked h oa) : Budget.Plain q := by
    induction oa using OracleComp.inductionOn with
    | pure x => rw [asked_pure] at h1; cases h1
    | query_bind u k ih =>
      change q ∈ u :: asked h (k (h u)) at h1
      rcases List.mem_cons.mp h1 with rfl|h1
      · exact h0.1
      · exact ih _ (h0.2 _) h1
  have hn := plain_none (plain (fts_read_plain ..) hq)
  obtain ⟨top,hj,-⟩ := hk.2.2
  apply visit_of_asked h seed t adv n a f v P hp hw ho hn
  apply checked_path_query _ _ hk hj
  rw [HT.verifyPath,asked_bind]
  apply List.mem_append_left
  rw [← asked_plain h f v (fts_read_plain ..)] at hq
  exact hq

/-- An altered opening with the honest FTS roots has a paid query
rejoining the honest path. The target uses the original oracle. -/
theorem fts_rejoin {p : Script} (hp : p ∈ support (strategies adv (rootPK h t)))
    {w : Forgery sizes} (hw : Succeeds n (shadow h t a f v seed P p [] 0))
    (ho : (shadow h t a f v seed P p [] 0).out = some w)
    {x : ParsedSig} {c : Carry} {d : Digest}
    (hk : CheckedPath (base h f v) (rootPK h t) w x c d)
    (he : evalWithAnswerFn (base h f v) (ftsRead d.route x.2.1) =
      (evalWithAnswerFn h (ftsSignM ask d.route seed)).roots)
    (hne : packFts (evalWithAnswerFn h (ftsSignM ask d.route seed)) ≠ x.2.1) :
    Rejoin h (externalQueries h t a f v seed P p n LIFETIME)
      (asked h (ftsRead d.route (packFts (evalWithAnswerFn h (ftsSignM ask d.route seed))))) := by
  by_contra hc
  rw [fts_untouched] at he
  apply hne
  symm
  apply fts_back h d.route
  · exact restrict_clean h hc (fun _ => fts_probe h seed t adv n a f v P hp hw ho hk)
      (List.Subset.refl _)
  · exact he.trans (checked_fts h seed d.route).symm


/-! Charge adaptive visits once per block. The predicate inspecting the
answer is computed with this very entry erased. The script can branch
arbitrarily after the first visit. -/
open Bgs4.Ext2899.R97 (ev_const ev_const_mul)
attribute [local irreducible] tableSign pool rootPK
variable (b : Block)

def Stable : Prop :=
  Budget.Plain (asQuery b) ∧
  (∃ (s : Site) (x y : Node), s.Valid ∧ s.op ≤ 3 ∧ wire s x y = b) ∧ ∀ u w : Answer,
    let h1 := Function.update h (asQuery b) u
    let h2 := Function.update h (asQuery b) w
    evalWithAnswerFn h1 (makeTopM seed) = evalWithAnswerFn h2 (makeTopM seed) ∧
    ∀ t, pool h1 seed t = pool h2 seed t ∧ rootPK h1 t = rootPK h2 t ∧
      ∀ i d, reply h1 seed t i d = reply h2 seed t i d

theorem stable_update (y : Answer) :
    Stable (Function.update h (asQuery b) y) seed b ↔ Stable h seed b := by
  simp only [Stable,Function.update_idem]

theorem stable_changes (hs : Stable h seed b) (y : Answer) :
    let h1 := Function.update h (asQuery b) y
    evalWithAnswerFn h1 (makeTopM seed) = evalWithAnswerFn h (makeTopM seed) ∧
    ∀ t, pool h1 seed t = pool h seed t ∧ rootPK h1 t = rootPK h t ∧
      ∀ i d, reply h1 seed t i d = reply h seed t i d := by
  simpa only [Function.update_eq_self] using hs.2.2 y (h (asQuery b))

theorem stable_visits (hs : Stable h seed b) (y : Answer) (p : Script) :
    asQuery b ∈ externalQueries (Function.update h (asQuery b) y) t a f v seed P p n LIFETIME ↔
      asQuery b ∈ externalQueries h t a f v seed P p n LIFETIME := by
  have hs' := ((stable_changes h seed b hs y).2 t).2.2
  have he : tableSign (Function.update h (asQuery b) y) t a v seed P =
      tableSign h t a v seed P := by
    funext m
    simp only [tableSign,reconstitute,reply_tree,hs']
  unfold externalQueries
  rw [he]
  apply same_visit _ _ _ (plain_none hs.1)
  intro q hq
  cases heq : address q with
  | none => rw [base_none _ _ _ heq,base_none _ _ _ heq,Function.update_of_ne hq]
  | some u => rw [← (address_iff ..).mp heq,base_at,base_at]

structure Test where
  hit : Answer → Prop
  price : Pr[hit | ($ᵗ Answer : ProbComp Answer)] ≤ rate

def parentTest (g : Node) : Test := ⟨_,one_parent g⟩
def merkleTest (g : Node) : Test := ⟨_,one_merkle g⟩
def chainTest (r u : ℕ) (hr : r = chainRadix ∨ r = guardRadix)
    (hu : u = chainRadix ∨ u = guardRadix) (x y : Node) : Test :=
  ⟨fun z => reduce r z = x ∨ reduce u z = y,
    (probEvent_or_le _ _ _).trans (two_chains _ _ hr hu x y)⟩

abbrev Tests := Hash → Seed → Block → Test
variable (tests : Tests)

noncomputable def stake (z : Block) : RateFn := fun h t i P n f p a v =>
  unitCost (Stable h i z ∧ asQuery z ∈ externalQueries h t a f v i P p n LIFETIME)

noncomputable def strike (tests : Tests) (z : Block) : RateFn := fun h t i P n f p a v =>
  unitCost ((tests (Function.update h (asQuery z) 0) i z).hit (h (asQuery z))) *
    stake z h t i P n f p a v

theorem strike_eq (y : Answer) :
    live (Function.update h (asQuery b) y) adv seed n (strike tests b) =
      unitCost ((tests (Function.update h (asQuery b) 0) seed b).hit y) *
        live h adv seed n (stake b) := by
  classical
  by_cases hs : Stable h seed b
  · obtain ⟨ht,hu⟩ := stable_changes h seed b hs y
    cases hz : evalWithAnswerFn h (makeTopM seed) with
    | none => rw [live,ht,hz,Option.elim_none,live,hz,Option.elim_none,mul_zero]
    | some u =>
      obtain ⟨he,hp,-⟩ := hu u
      rw [live,ht,hz,Option.elim_some,he,live,hz,Option.elim_some]
      split
      · simp only [average,he,hp,strike,stake,stable_update,stable_visits h seed u n _ _ _ _ b hs y,
          Function.update_idem,Function.update_self,ev_const_mul]
      · rw [mul_zero]
  · rcases live_cases h seed adv n with hz|⟨u,Q,hz⟩ <;>
      rcases live_cases (Function.update h (asQuery b) y) seed adv n with h'|⟨w,R,h'⟩ <;>
      simp only [h',hz,average,strike,stake,stable_update,hs,false_and,unitCost,if_false,
        mul_zero,ev_const]

theorem strike_price (D : Finset Query) (hd : Full D) :
    total adv n D (strike tests b) ≤ rate * total adv n D (stake b) := by
  rw [total,onKeys_hash,total,onKeys_hash,← ev_const_mul]
  apply expectedValue_mono_of_support
  intro k _
  rw [refresh D (asQuery b) (hd b) _,← ev_const_mul]
  apply expectedValue_mono_of_support
  intro g _
  simp only [strike_eq]
  rw [ev_indicator_mul]
  exact mul_le_mul_left (Test.price _) _

open Classical in
noncomputable def stableBlocks (xs : List Query) : Finset Block :=
  Finset.univ.filter fun z => Stable h seed z ∧ asQuery z ∈ xs

theorem stable_count (xs : List Query) :
    (probes xs).card + (stableBlocks h seed xs).card + (rootPairs t xs).card ≤ xs.length := by
  classical
  let ys := (stableBlocks h seed xs).image asQuery
  have dis : Disjoint (probes xs) ys := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨-,k,m,he⟩ := Finset.mem_filter.mp hq
    have hg := (Finset.mem_filter.mp hz).2.1.1.1
    rw [← he,Budget.salt_tag] at hg
    exact (by decide : ¬5 ≤ 2) hg
  have hcard : ((probes xs) ∪ ys).card = (probes xs).card + (stableBlocks h seed xs).card := by
    rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ query_inj]
  rw [← hcard]
  refine separate_card xs _ _ rootWire rootWire_inj ?_ ?_ ?_
  · intro q hq
    rcases Finset.mem_union.mp hq with hm|hm
    · exact List.mem_toFinset.mp (Finset.mem_filter.mp hm).1
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hm
      exact (Finset.mem_filter.mp hz).2.2
  · unfold rootPairs
    exact paid_mem _ rootWire (nodes t.pair) xs
  · intro r hr
    rcases Finset.mem_union.mp hr with hm|hm
    · obtain ⟨-,k,m,he⟩ := Finset.mem_filter.mp hm
      exact salt_separate r k m he
    · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hm
      exact root_plain r (Finset.mem_filter.mp hz).2.1.1 he

noncomputable def afterStable : RateFn := fun h t i P n f p a v =>
  let xs := externalQueries h t a f v i P p n LIFETIME
  rate * (xs.length - (probes xs).card - (rootPairs t xs).card - (stableBlocks h i xs).card : ℕ)

theorem stable_debit (p : Script) :
    rate * aggregate Finset.univ stake h t seed P n f p a v +
      afterStable h t seed P n f p a v = rootRemainder h t seed P n f p a v := by
  classical
  unfold aggregate stake afterStable rootRemainder
  dsimp only
  let xs := externalQueries h t a f v seed P p n LIFETIME
  have hf : (stableBlocks h seed xs).card ≤
      xs.length - (probes xs).card - (rootPairs t xs).card := by
    have := stable_count h seed t xs
    omega
  rw [count_cost,← mul_add,← Nat.cast_add]
  exact congrArg (fun k : ℕ => rate * k) (Nat.add_sub_of_le hf)

theorem stable_paid (D : Finset Query) (hd : Full D) :
    total adv n D (aggregate Finset.univ (strike tests)) + total adv n D afterStable ≤
      total adv n D rootRemainder := by
  have hp : total adv n D (aggregate Finset.univ (strike tests)) ≤
      total adv n D (scaleFee rate (aggregate Finset.univ stake)) := by
    rw [total_sum,total_mul,total_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => strike_price adv n z tests D hd
  refine (add_le_add_left hp _).trans ?_
  rw [← total_add]
  exact total_mono adv n D fun h t i P f p a v _ _ _ => (stable_debit h i t n a f v P p).le

theorem exclusive (p : Script) (hm : Matched h seed t n a f v P p) :
    ¬ MissingCut h t a f v seed P n p := by
  obtain ⟨-,w,x,c,d,ho,hk,hn,-⟩ := hm
  rintro ⟨-,w',x',c',d',ho',hk',ha,-⟩
  cases Option.some.inj (ho'.symm.trans ho)
  cases Option.some.inj (hk'.2.1.symm.trans hk.2.1)
  exact hn ha

def Hit (p : Script) : Prop :=
  ∃ z, Stable h seed z ∧ asQuery z ∈ externalQueries h t a f v seed P p n LIFETIME ∧
    (tests (Function.update h (asQuery z) 0) seed z).hit (h (asQuery z))

noncomputable def unpaid (tests : Tests) : RateFn := fun h t i P n f p a v =>
  unitCost ((Matched h i t n a f v P p ∨ MissingCut h t a f v i P n p) ∧
    ¬ Hit h i t n a f v P tests p)

theorem settle (p : Script) :
    matchedCost h t seed P n f p a v + missingCost h t seed P n f p a v ≤
      unpaid tests h t seed P n f p a v +
      aggregate Finset.univ (strike tests) h t seed P n f p a v := by
  classical
  let E := Matched h seed t n a f v P p
  let F := MissingCut h t a f v seed P n p
  have hcost : matchedCost h t seed P n f p a v + missingCost h t seed P n f p a v =
      unitCost (E ∨ F) := by
    change unitCost E + unitCost F = _
    by_cases he : E
    · have hf : ¬ F := exclusive h seed t n a f v P p he
      simp only [unitCost,he,hf,if_true,if_false,true_or,add_zero]
    · simp only [unitCost,he,if_false,false_or,zero_add]
  rw [hcost]
  by_cases hh : Hit h seed t n a f v P tests p
  · obtain ⟨z,hs,hv,ht⟩ := hh
    refine le_trans ?_ le_add_self
    have hu : unitCost (E ∨ F) ≤ 1 := by unfold unitCost;split <;> simp
    refine hu.trans (pay_single (fun z => strike tests z h t seed P n f p a v) z ?_)
    rw [strike,stake,unitCost,if_pos ht,unitCost,if_pos (And.intro hs hv),one_mul]
  · unfold unpaid
    rw [and_iff_left hh]
    exact le_self_add

theorem after_refresh (D : Finset Query) (hd : Full D) :
    total adv n D matchedCost + total adv n D missingCost + total adv n D afterStable ≤
      total adv n D (unpaid tests) + total adv n D rootRemainder := by
  have hu : total adv n D matchedCost + total adv n D missingCost ≤
      total adv n D (unpaid tests) + total adv n D (aggregate Finset.univ (strike tests)) := by
    rw [← total_add,← total_add]
    exact total_mono adv n D fun h t i P f p a v _ _ _ => settle h i t n a f v P tests p
  refine (add_le_add_left hu _).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (stable_paid adv n tests D hd)

/-- Only unsuccessful charges and the unused query allowance remain.
The tests need not be fixed across adversaries or query bounds. -/
theorem below_of_unpaid
    (hr : ∀ (a : Adversary sizes) (q : ℕ), 381547 ≤ q → q ≤ 2^127 →
      ∃ D tests, Covers a D ∧ Full D ∧
        total a q D (unpaid tests) + ENNReal.ofReal (1 / (2 : ℝ)^160) ≤
          total a q D afterStable + ENNReal.ofReal ((q : ℝ) / (20000 * 2^127))) : BelowRoot := by
  intro a q hlo hhi
  obtain ⟨D,tests,hc,hd,he⟩ := hr a q hlo hhi
  refine ⟨D,hc,hd,?_⟩
  have hf : total a q D afterStable ≠ ∞ := by
    exact ne_of_lt (lt_of_le_of_lt (le_add_self.trans ((stable_paid a q tests D hd).trans
      (le_add_self.trans (roots_paid a q D hd)))) (lt_top_iff_ne_top.mpr (unspent_finite a q D)))
  refine ENNReal.le_of_add_le_add_left hf ?_
  rw [← add_assoc,add_comm (total a q D afterStable) (total a q D matchedCost + _)]
  refine (add_le_add (after_refresh a q tests D hd) le_rfl).trans ?_
  rw [add_right_comm,add_left_comm (total a q D afterStable),← add_assoc (total a q D rootRemainder),
    add_comm (total a q D rootRemainder),add_right_comm _ (total a q D rootRemainder)]
  exact add_le_add he le_rfl


/-! Off-path FTS blocks. The HT and counter programs only use
tags below 64, including both phases of each cached search. -/
namespace OffPath
attribute [local irreducible] S2769.searchM treeShape leavesM coeffsM saveM cachedTreeM remainingM
  siblingM openTopM counterM buildLeafM HT.walkM S2769.fullU
open S2795.Budgets (OnlyQueries onlyQueries_bind onlyQueries_pure onlyQueries_mono
  onlyQueries_hQuery evalWithAnswerFn_congr_of_onlyQueries)
open S2769.BudU (pl_seq only_full only_search)
open S2795.Red (asked)
open Contest.Retry (Own)

def HTTag (q : Query) := q.2.toNat % 256 < 64

theorem ask_ht {z : Block} {k : ℕ} (ht : (asQuery z).2.toNat % 256 = k)
    (hk : k < 64) : OnlyQueries HTTag (ask z) :=
  (onlyQueries_hQuery _ _).mpr (ht.trans_lt hk)

theorem own_ht {p : Pos} {l : ℕ} {q : Query} (ho : Own p l q) : HTTag q := by
  unfold HTTag
  rcases ho.tag with hq|hq <;> rw [hq] <;> decide

theorem coeffs_ht (s : Seed) (p : Pos) (l g : ℕ) : OnlyQueries HTTag (coeffsM s p l g) := by
  rw [coeffsM]
  exact onlyQueries_bind (pl_seq (fun _ => ask_ht
    (Budget.tag 9 _ _ _ _ _ _ _ _ _ (by decide)) (by decide)) _ _) fun _ => onlyQueries_pure _ _

theorem walk_ht (p : Pos) (l j : ℕ) (es : List Node) (k st : ℕ) (x : Node) :
    OnlyQueries HTTag (HT.walkM ask p l j es k st x) := by
  induction k generalizing st x with
  | zero => rw [HT.walkM]; exact onlyQueries_pure _ _
  | succ k ih =>
    rw [HT.walkM]
    exact onlyQueries_bind (ask_ht (Budget.tag 5 _ _ _ _ _ _ _ _ _ (by decide)) (by decide))
      fun _ => ih _ _

theorem chain_ht (p : Pos) (l : ℕ) (co ds : List ℕ) (es : List Node) (j : ℕ) :
    OnlyQueries HTTag (chainM p l co ds es j) := by
  unfold chainM
  dsimp only
  split
  · unfold sparseM
    repeat' refine onlyQueries_bind (walk_ht ..) (fun _ => ?_)
    exact onlyQueries_pure _ _
  · exact onlyQueries_bind (walk_ht ..) fun _ =>
      onlyQueries_bind (walk_ht ..) fun _ => onlyQueries_pure _ _

theorem leaf_ht (p : Pos) (l : ℕ) (co ds : List ℕ) :
    OnlyQueries HTTag (buildLeafM p l co ds) := by
  rw [buildLeafM]
  exact onlyQueries_bind (pl_seq (fun _ => chain_ht ..) _ _) fun _ =>
    onlyQueries_bind (pl_seq (fun _ => chain_ht ..) _ _) fun _ =>
    onlyQueries_bind (ask_ht (Budget.tag 6 _ _ _ _ _ _ _ _ _ (by decide)) (by decide))
      fun _ => onlyQueries_pure _ _

theorem group_ht (s : Seed) (p : Pos) (l : ℕ) (ds : List ℕ) :
    OnlyQueries HTTag (leavesM s p l ds) := by
  rw [leavesM]
  exact onlyQueries_bind (pl_seq (fun _ => onlyQueries_bind (coeffs_ht ..)
    fun _ => pl_seq (fun _ => leaf_ht ..) _ _) _ _) fun _ => onlyQueries_pure _ _

theorem top_ht (s : Seed) : OnlyQueries HTTag (makeTopM s) := by
  rw [makeTopM]
  refine onlyQueries_bind (group_ht ..) fun _ => ?_
  refine onlyQueries_bind ?_ fun _ => onlyQueries_pure _ _
  apply only_search
  intro k i n a b
  exact own_ht (Own.parent (p := ⟨0,by decide⟩) 3 i (k-1) n a b (by decide))

theorem save_ht (s : Seed) (p : Pos) (l : ℕ) : OnlyQueries HTTag (saveM s p l) := by
  rw [saveM]
  exact onlyQueries_bind (coeffs_ht ..) fun _ =>
    onlyQueries_bind (leaf_ht ..) fun _ => onlyQueries_pure _ _

theorem sibling_ht (s : Seed) (t : Contest.Top) (p : Pos) (l : ℕ) :
    OnlyQueries HTTag (siblingM s t p l) := by
  rw [siblingM]
  split
  · exact onlyQueries_pure _ _
  · exact onlyQueries_bind (coeffs_ht ..) fun _ =>
      onlyQueries_bind (leaf_ht ..) fun _ => onlyQueries_pure _ _

theorem remaining_ht (s : Seed) (p : Pos) (l : ℕ) (ds : List ℕ) (cache : Contest.Saved) :
    OnlyQueries HTTag (remainingM s p l ds cache) := by
  rw [remainingM]
  refine onlyQueries_bind (pl_seq (fun _ => ?_) _ _) fun _ => onlyQueries_pure _ _
  refine onlyQueries_bind ?_ fun _ => pl_seq (fun _ => ?_) _ _
  · split
    · exact onlyQueries_pure _ _
    · exact coeffs_ht ..
  · dsimp only
    split
    · exact onlyQueries_pure _ _
    · exact leaf_ht ..

theorem cached_ht (s : Seed) (p : Pos) {l : ℕ} (hl : l < 3)
    (cache : Contest.Saved) (ds : List ℕ) (x : Node) :
    OnlyQueries HTTag (cachedTreeM s p l cache ds x) := by
  rw [cachedTreeM]
  refine onlyQueries_bind (remaining_ht ..) fun _ => ?_
  refine onlyQueries_bind (only_full (fun k i n a b =>
    own_ht (Retry.up_only p hl _ k i n a b)) _ _ _) fun res => ?_
  cases res with
  | none => exact onlyQueries_pure _ _
  | some q =>
    exact onlyQueries_bind ((onlyQueries_hQuery ..).mpr
      (own_ht (Own.word (p := p) (l+1) 0 _ _ (by omega))))
      fun _ => onlyQueries_pure _ _

theorem open_ht (t : Contest.Top) (p : Pos) (ds : List ℕ) :
    OnlyQueries HTTag (openTopM t p ds) := by
  rw [openTopM]
  exact onlyQueries_bind (pl_seq (fun _ => walk_ht ..) _ _) fun _ => onlyQueries_pure _ _

theorem counter_ht (p : Pos) (x : Node) (roots : Node × Node) :
    OnlyQueries HTTag (counterM p x roots) :=
  onlyQueries_mono (fun _ => own_ht) (Retry.counter_only ..)

variable {g : Hash}
def Agrees (h g : Hash) (seed : Seed) :=
  (∀ q, HTTag q → g q = h q) ∧ ∀ r,
    evalWithAnswerFn g (ftsSignM ask r seed) = evalWithAnswerFn h (ftsSignM ask r seed)

theorem saved (ha : Agrees h g seed) {α : Type} {oa : OracleComp HashSpec α}
    (hp : OnlyQueries HTTag oa) : evalWithAnswerFn g oa = evalWithAnswerFn h oa :=
  evalWithAnswerFn_congr_of_onlyQueries hp ha.1

theorem pool_same (ha : Agrees h g seed) : pool g seed t = pool h seed t := by
  ext p
  rw [mem_pool,mem_pool]
  refine forall_congr' fun i => ?_
  have same (l : ℕ) (hl : l < 4) : failed g seed t p l = failed h seed t p l := by
    cases l with
    | zero =>
      simp only [failed,probeM,evalWithAnswerFn_bind,evalWithAnswerFn_pure,
        saved h seed ha (save_ht ..),ha.2,saved h seed ha (counter_ht ..)]
    | succ l =>
      unfold failed
      apply saved h seed ha
      rw [probeM]
      exact onlyQueries_bind (save_ht ..) fun _ => onlyQueries_bind (sibling_ht ..) fun _ =>
        onlyQueries_bind (cached_ht _ _ (l := l) (by omega) ..) fun _ => onlyQueries_pure _ _
  rw [same i.val i.isLt]

theorem eq_bind {α β : Type} {r : OracleComp HashSpec α} {k : α → OracleComp HashSpec β}
    (he : evalWithAnswerFn g r = evalWithAnswerFn h r)
    (hk : ∀ x, evalWithAnswerFn g (k x) = evalWithAnswerFn h (k x)) :
    evalWithAnswerFn g (r >>= k) = evalWithAnswerFn h (r >>= k) := by
  rw [evalWithAnswerFn_bind,he,evalWithAnswerFn_bind,hk]

theorem reply_same (ha : Agrees h g seed) (c : Counter) (d : Digest) :
    reply g seed t c d = reply h seed t c d := by
  suffices he : evalWithAnswerFn g (attemptM seed t (counterNonce c) d) =
      evalWithAnswerFn h (attemptM seed t (counterNonce c) d) by rw [reply,reply,he]
  rw [attemptM]
  refine eq_bind h (saved h seed ha (save_ht ..)) fun _ => ?_
  refine eq_bind h (ha.2 _) fun _ => saved h seed ha ?_
  refine onlyQueries_bind (counter_ht ..) ?_
  rintro (_|⟨ctr,ds⟩)
  · exact onlyQueries_pure _ _
  refine onlyQueries_bind (save_ht ..) fun _ =>
    onlyQueries_bind (cached_ht _ _ (l := 0) (by decide) ..) ?_
  rintro (_|⟨o,u⟩)
  · exact onlyQueries_pure _ _
  refine onlyQueries_bind (save_ht ..) fun _ =>
    onlyQueries_bind (cached_ht _ _ (l := 1) (by decide) ..) ?_
  rintro (_|⟨o',v⟩)
  · exact onlyQueries_pure _ _
  refine onlyQueries_bind (sibling_ht ..) fun _ =>
    onlyQueries_bind (cached_ht _ _ (l := 2) (by decide) ..) ?_
  rintro (_|⟨o'',z⟩)
  · exact onlyQueries_pure _ _
  exact onlyQueries_bind (open_ht ..) fun _ => onlyQueries_pure _ _

theorem pk_same (ha : Agrees h g seed) : rootPK g t = rootPK h t := by
  rw [rootPK,root_value,rootPK,root_value,ha.1]
  exact own_ht (root_owner _)

theorem off_path (s : Site) (hs : s.Valid) (hop : s.op ≤ 3) (x y : Node)
    (hf : ∀ r, asQuery (wire s x y) ∉ asked h (ftsSignM ask r seed)) :
    Stable h seed (wire s x y) := by
  have hg (u : Answer) : Agrees h (Function.update h (asQuery (wire s x y)) u) seed := by
    refine ⟨?_,fun r => unused_update h _ _ u (hf r)⟩
    intro q hq
    apply Function.update_of_ne
    rintro rfl
    change (wire s x y).toNat % 256 < 64 at hq
    rw [wire_tag] at hq
    exact Nat.lt_irrefl _ hq
  refine ⟨(onlyQueries_hQuery ..).mp (Retry.wire_plain ..),⟨s,x,y,hs,hop,rfl⟩,?_⟩
  intro u w
  exact ⟨(saved h seed (hg u) (top_ht ..)).trans (saved h seed (hg w) (top_ht ..)).symm,
    fun t => ⟨(pool_same h seed t (hg u)).trans (pool_same h seed t (hg w)).symm,
      (pk_same h seed t (hg u)).trans (pk_same h seed t (hg w)).symm,
      fun i d => (reply_same h seed t (hg u) i d).trans (reply_same h seed t (hg w) i d).symm⟩⟩
end OffPath


/-! The answer that can be targeted at a given FTS address is fixed by
the secret, position and oracle. It does not depend on the path or cut. -/
namespace Ring
open S2795.Red (asked asked_bind asked_hQuery asked_pure)
attribute [local irreducible] ftsRoundsM save table
variable (r : Route)
def refRoute (p : Pos) := Digest.route (p,⟨0,by decide⟩)
def rowAt (p : Pos) (l i : ℕ) :=
  (((Contest.run h).out (ftsRoundsM ask (refRoute p) seed (49-l))).cells i).endpoint

def privateAt (p : Pos) (i : ℕ) :=
  (((Contest.run h).out (pairSeed ask (refRoute p) seed (i/2))).extractLsb' (128*(i%2)) 128).setWidth 129

def along (s : Site) (k : ℕ) (x : Node) := (Contest.run h).out (walk ask s k 0 x)

def endsAt (p : Pos) (l i : ℕ) :=
  along h (incoming (refRoute p) l i) 6 (rowAt h seed p l i)

def wiresAt (s : Site) : Node × Node :=
  let p := s.pos
  let l := s.layer
  let i := s.idx
  match s.op with
  | 0 => (endsAt h seed p (l+1) (child l i false), endsAt h seed p (l+1) (child l i true))
  | 1 => (along h (incoming (refRoute p) l i) s.step (rowAt h seed p l i),0)
  | 2 => (along h (terminal (refRoute p) i) s.step (privateAt h seed p i),0)
  | 3 => (along h (terminal (refRoute p) i) 6 (privateAt h seed p i),0)
  | _ => (seed.setWidth 129,0)

def proper (q : Query) : Prop :=
  ∃ s : Site, s.Valid ∧ q = asQuery (wire s (wiresAt h seed s).1 (wiresAt h seed s).2)

theorem source {s : Site} (hs : s.Valid) {x y : Node}
    (hp : proper h seed (asQuery (wire s x y))) : (x,y) = wiresAt h seed s := by
  obtain ⟨t,ht,he⟩ := hp
  obtain ⟨rfl,hx,hy⟩ := wire_injective hs ht he
  exact Prod.ext hx hy

theorem proper_of {s : Site} (hs : s.Valid) {x y : Node} (he : (x,y) = wiresAt h seed s) :
    proper h seed (asQuery (wire s x y)) :=
  ⟨s,hs,congrArg (fun z : Node × Node => asQuery (wire s z.1 z.2)) he⟩

theorem row_eq (k i : ℕ) (hk : k ≤ 49) (hi : i < width (49-k)) :
    (((Contest.run h).out (ftsRoundsM ask r seed k)).cells i).endpoint =
    rowAt h seed r.pos (49-k) i := by
  rw [rowAt,show 49-(49-k) = k by omega]
  exact (Contest.run h).same_row r _ (route_position (r.pos,⟨0,by decide⟩)).symm seed k hk i hi

def Sound {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  ∀ q ∈ asked h oa, proper h seed q

theorem ret {α : Type} (x : α) : Sound h seed (pure x) := by
  rw [Sound,asked_pure]
  simp

theorem seq {α β : Type} {oa : OracleComp HashSpec α} {k : α → OracleComp HashSpec β}
    (ha : Sound h seed oa) (hb : Sound h seed (k ((Contest.run h).out oa))) :
    Sound h seed (oa >>= k) := by
  rw [Sound,asked_bind]
  intro q hq
  exact (List.mem_append.mp hq).elim (ha q) (hb q)

theorem tab {α : Type} [Inhabited α] (f : ℕ → OracleComp HashSpec α) (k : ℕ)
    (hf : ∀ i < k, Sound h seed (f i)) : Sound h seed (table f k) := by
  induction k with
  | zero => rw [table]; exact ret h seed _
  | succ k ih =>
    rw [table]
    exact seq h seed (ih (fun i hi => hf i (by omega))) (seq h seed (hf k (by omega)) (ret h seed _))

theorem read {s : Site} (hs : s.Valid) {x y : Node} (he : (x,y) = wiresAt h seed s) :
    Sound h seed (ask (wire s x y)) := by
  rw [Sound,ask,asked_hQuery]
  intro q hq
  cases List.mem_singleton.mp hq
  exact proper_of h seed hs he

theorem runPath (s : Site) (hs : s.Valid) (x : Node)
    (he : ∀ j, (along h s j x,0) = wiresAt h seed {s with step := j})
    (k j : ℕ) (hk : j+k ≤ 6) :
    Sound h seed (walk ask s k j (along h s j x)) := by
  induction k generalizing j with
  | zero => rw [walk]; exact ret h seed _
  | succ k ih =>
    rw [walk]
    refine seq h seed (read h seed (s := {s with step := j}) ⟨hs.1,hs.2.1,hs.2.2.1,show j < 6 by omega⟩ (he j)) ?_
    have hw := ih (j+1) (by omega)
    unfold along at hw
    change Sound h seed (walk ask s _ _ _)
    rw [show (Contest.run h).out (walk ask s (j+1) 0 x) = _ from last_step h s j x] at hw
    exact hw

theorem savePath (s : Site) (hs : s.Valid) (x : Node)
    (he : ∀ j, (along h s j x,0) = wiresAt h seed {s with step := j}) (e : Fin 7) :
    Sound h seed (save ask s e x) := by
  rw [save]
  have hz := runPath h seed s hs x he (6-e.val) 0 (by omega)
  rw [along,walk,(Contest.run h).out_pure] at hz
  refine seq h seed hz (seq h seed ?_ (ret h seed _))
  exact runPath h seed s hs x he e.val (6-e.val) (by omega)

theorem ref_eq (p : Pos) : (refRoute p).pos = p := route_position (p,⟨0,by decide⟩)

theorem term_wire (i j : ℕ) :
    (along h (terminal r i) j (privateAt h seed r.pos i),0) =
      wiresAt h seed {(terminal r i) with step := j} := by
  change _ = (along h (terminal (refRoute r.pos) i) j (privateAt h seed r.pos i),0)
  simp only [terminal,ref_eq]

theorem in_wire (l i j : ℕ) :
    (along h (incoming r l i) j (rowAt h seed r.pos l i),0) =
      wiresAt h seed {(incoming r l i) with step := j} := by
  change _ = (along h (incoming (refRoute r.pos) l i) j (rowAt h seed r.pos l i),0)
  simp only [incoming,ref_eq]

theorem end_eq (l i : ℕ) :
    along h (incoming r l i) 6 (rowAt h seed r.pos l i) = endsAt h seed r.pos l i := by
  simp only [endsAt,incoming,ref_eq]

def seedsAt :=
  (Contest.run h).out (table (pairSeed ask r seed) ((RING_M+1)/2))

theorem bottom_ok (i : ℕ) (hi : i < RING_M) :
    Sound h seed (bottomCell ask r (seedsAt h seed r) i) := by
  have hj : i/2 < (RING_M+1)/2 := by omega
  have hz : ((seedsAt h seed r (i/2)).extractLsb' (128*(i%2)) 128).setWidth 129 =
      privateAt h seed r.pos i := by
    simp only [seedsAt,(Contest.run h).table_at _ hj,privateAt,pairSeed,seeds,ref_eq]
  rw [bottomCell]
  rw [hz]
  refine seq h seed (savePath h seed _ ⟨le_rfl,hi,by dsimp [terminal]; decide,by dsimp [terminal]; decide⟩ _ (term_wire h seed r i) _)
    (seq h seed ?_ (ret h seed _))
  rw [(Contest.run h).endpoint]
  apply read h seed ⟨le_rfl,hi,by dsimp [bottom]; decide,by dsimp [bottom]; decide⟩
  exact term_wire h seed r i 6

def savedAt (k : ℕ) (i : ℕ) :=
  save ask (incoming r (48-k+1) i) (r.depth (48-k))
    ((((Contest.run h).out (ftsRoundsM ask r seed k)).cells i).endpoint)

theorem saved_eq (k i : ℕ) (hk : k < 49) (hi : i < width (48-k+1)) :
    savedAt h seed r k i =
      save ask (incoming r (48-k+1) i) (r.depth (48-k)) (rowAt h seed r.pos (48-k+1) i) := by
  rw [savedAt,row_eq h seed r k i (by omega) (by rwa [show 49-k = 48-k+1 by omega]),
    show 49-k = 48-k+1 by omega]

def endTable (k : ℕ) :=
  (Contest.run h).out (table (savedAt h seed r k) (width (48-k+1)))

theorem cell_end (k i : ℕ) (hk : k < 49) (hi : i < width (48-k+1)) :
    (endTable h seed r k i).endpoint = endsAt h seed r.pos (48-k+1) i := by
  rw [endTable,(Contest.run h).table_at _ hi,saved_eq h seed r k i hk hi,(Contest.run h).endpoint]
  exact end_eq h seed r _ _

theorem parent_ok (k i : ℕ) (hk : k < 49) (hi : i < width (48-k)) :
    Sound h seed (parentCell ask r (48-k) (endTable h seed r k) i) := by
  rw [parentCell]
  rw [cell_end h seed r k _ hk (child_lt hi false),cell_end h seed r k _ hk (child_lt hi true)]
  refine seq h seed ?_ (ret h seed _)
  apply read h seed
  · exact ⟨show 48-k ≤ 49 by omega, hi.trans_le (width_le _),by dsimp [merge]; decide,by dsimp [merge]; decide⟩
  · rfl

theorem sign_ok (k : ℕ) (hk : k ≤ 49) : Sound h seed (ftsRoundsM ask r seed k) := by
  induction k with
  | zero =>
    rw [ftsRoundsM]
    refine seq h seed (tab h seed _ _ ?_) (seq h seed
      (tab h seed _ _ (bottom_ok h seed r)) (ret h seed _))
    intro i hi
    rw [pairSeed]
    apply read h seed
    · exact ⟨le_rfl,show i < RING_M from hi.trans_le (by decide),by dsimp [seeds]; decide,by dsimp [seeds]; decide⟩
    · rfl
  | succ k ih =>
    rw [ftsRoundsM]
    refine seq h seed (ih (by omega)) (seq h seed (tab h seed (savedAt h seed r k) _ ?_)
      (seq h seed (tab h seed _ _ (fun i => parent_ok h seed r k i (by omega))) (ret h seed _)))
    intro i hi
    rw [saved_eq h seed r k i (by omega) hi]
    refine savePath h seed _ ?_ _ (in_wire h seed r _ _) _
    exact ⟨show 48-k+1 ≤ 49 by omega,hi.trans_le (width_le _),by dsimp [incoming]; decide,by dsimp [incoming]; decide⟩

theorem signer : Sound h seed (ftsSignM ask r seed) := by
  rw [ftsSignM]
  exact seq h seed (sign_ok h seed r _ le_rfl) (ret h seed _)

def genuine := packFts ((Contest.run h).out (ftsSignM ask r seed))

theorem terminal_cut : (genuine h seed r).opening.privateCut =
    along h (terminal r (r.index 49)) (6-(r.depth 49).val) (privateAt h seed r.pos (r.index 49)) := by
  have he := field_value seed (Contest.run h) r 49 (by decide)
  simpa only [genuine,fieldValue,chainValue,chainSite,chainStart,terminalStart,if_true,
    along,privateAt,pairSeed,seeds,ref_eq] using he

theorem sibling_cut (l : ℕ) (hl : l < 49) : (genuine h seed r).opening.edge l =
    along h (incoming r (l+1) (r.sibling l)) (6-(r.depth l).val)
      (rowAt h seed r.pos (l+1) (r.sibling l)) := by
  have he := field_value seed (Contest.run h) r l (by omega)
  simp only [fieldValue,chainValue,chainSite,chainStart,edgeStart,if_neg hl.ne] at he
  rw [row_eq h seed r _ _ (by omega)
    (by rw [show 49-(48-l) = l+1 by omega]; exact r.sibling_lt l),
    show 49-(48-l) = l+1 by omega] at he
  exact he

theorem honest_row (k : ℕ) (hk : k ≤ 49) :
    (Contest.run h).out (ftsVerifyRoundsM ask r (genuine h seed r).opening k) =
      rowAt h seed r.pos (49-k) (r.index (49-k)) := by
  rw [← row_eq h seed r k _ hk (r.index_lt _)]
  apply (Contest.run h).rounds_correct _ _ _ hk
  · rw [terminal_value]
    exact field_value seed (Contest.run h) r 49 (by decide)
  · intro i hi
    by_cases hl : i < 49
    · rw [edge_value _ _ _ _ _ hk hl hi]
      simpa only [genuine,fieldValue,if_neg hl.ne] using field_value seed (Contest.run h) r i (by omega)
    · have aux (j : ℕ) :
          ((Contest.run h).out (ftsRoundsM ask r seed j)).proof.edge i = 0 := by
        induction j with
        | zero => rw [ftsRoundsM,(Contest.run h).out_bind,(Contest.run h).out_bind,
            (Contest.run h).out_pure]
        | succ j ih =>
          simp only [ftsRoundsM,(Contest.run h).out_bind,(Contest.run h).out_pure,
            if_neg (show i ≠ 48-j by omega),ih]
      simp only [aux,genuine,FtsFields.opening,dif_neg hl]

theorem resumed (s : Site) (e : Fin 7) (x : Node) :
    (Contest.run h).out (walk ask s e.val (6-e.val) (along h s (6-e.val) x)) = along h s 6 x := by
  have he := (Contest.run h).walk_split s (6-e.val) e.val 0 x
  rw [Nat.zero_add,show 6-e.val+e.val = 6 by omega] at he
  exact he

theorem verify_bottom : Sound h seed (ftsVerifyRoundsM ask r (genuine h seed r).opening 0) := by
  let i := r.index 49
  have hi : i < RING_M := r.index_lt 49
  rw [ftsVerifyRoundsM,terminal_cut]
  refine seq h seed (runPath h seed _ ?_ _ (term_wire h seed r i) _ _ (by omega))
    (seq h seed ?_ (ret h seed _))
  · exact ⟨le_rfl,hi,by dsimp [terminal]; decide,by dsimp [terminal]; decide⟩
  · rw [resumed]
    exact read h seed (s := bottom r i)
      ⟨le_rfl,hi,by dsimp [bottom]; decide,by dsimp [bottom]; decide⟩ (term_wire h seed r i 6)

theorem incoming_valid (l i : ℕ) (hl : l ≤ 49) (hi : i < width l) :
    (incoming r l i).Valid :=
  ⟨hl,hi.trans_le (width_le _),by dsimp [incoming]; decide,by dsimp [incoming]; decide⟩

theorem orient_end (l : ℕ) :
    orient (r.branch l) (endsAt h seed r.pos (l+1) (r.index (l+1)))
      (endsAt h seed r.pos (l+1) (r.sibling l)) = wiresAt h seed (merge r l (r.index l)) := by
  rw [Route.index,Route.sibling]
  cases r.branch l <;> rfl

theorem verify_next (l : ℕ) (hl : l < 49) :
    Sound h seed (do
      let a ← walk ask (incoming r (l+1) (r.index (l+1))) 6 0
        (rowAt h seed r.pos (l+1) (r.index (l+1)))
      let b ← walk ask (incoming r (l+1) (r.sibling l)) (r.depth l).val (6-(r.depth l).val)
        ((genuine h seed r).opening.edge l)
      let p := orient (r.branch l) a b
      let u ← ask (wire (merge r l (r.index l)) p.1 p.2)
      pure (reduce (if l = 0 then merkleRadix else chainRadix) u)) := by
  have hi := incoming_valid r (l+1) _ hl (r.index_lt _)
  have hj := incoming_valid r (l+1) _ hl (r.sibling_lt l)
  have hn := runPath h seed _ hi _ (in_wire h seed r _ _) 6 0 le_rfl
  rw [along,walk,(Contest.run h).out_pure] at hn
  refine seq h seed hn ?_
  rw [sibling_cut h seed r l hl]
  refine seq h seed (runPath h seed _ hj _ (in_wire h seed r _ _) _ _ (by omega))
    (seq h seed ?_ (ret h seed _))
  rw [resumed,end_eq]
  have hz : (Contest.run h).out (walk ask (incoming r (l+1) (r.index (l+1))) 6 0
      (rowAt h seed r.pos (l+1) (r.index (l+1)))) = _ := end_eq h seed r (l+1) (r.index (l+1))
  rw [hz]
  apply read h seed
  · exact ⟨hl.le,Closure.index_lt _ _,by dsimp [merge]; decide,by dsimp [merge]; decide⟩
  · exact orient_end h seed r l

theorem verifier : Sound h seed (ftsRead r (genuine h seed r)) := by
  have hv (k : ℕ) (hk : k ≤ 49) :
      Sound h seed (ftsVerifyRoundsM ask r (genuine h seed r).opening k) := by
    induction k with
    | zero => exact verify_bottom h seed r
    | succ k ih =>
      rw [ftsVerifyRoundsM]
      refine seq h seed (ih (by omega)) ?_
      rw [honest_row _ _ _ _ (by omega), show 49-k = 48-k+1 by omega]
      exact verify_next h seed r (48-k) (by omega)
  rw [ftsRead,ftsVerifyM]
  exact seq h seed (hv 49 le_rfl) (ret h seed _)

theorem unused_trace {α : Type} (oa : OracleComp HashSpec α) (q : Query) (u : Answer)
    (hu : q ∉ asked h oa) : asked (Function.update h q u) oa = asked h oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => rw [asked_pure,asked_pure]
  | query_bind z k ih =>
    change q ∉ z :: asked h (k (h z)) at hu
    have hz : z ≠ q := fun e => hu (List.mem_cons.mpr (Or.inl e.symm))
    change z :: asked (Function.update h q u) (k (Function.update h q u z)) =
      z :: asked h (k (h z))
    rw [Function.update_of_ne hz,ih _ (fun hm => hu (List.mem_cons_of_mem _ hm))]

theorem off_target (s : Site) (hs : s.Valid) (hop : s.op ≤ 3) (a b c d : Node)
    (hy : asQuery (wire s c d) ∈ asked h (ftsRead r (genuine h seed r)))
    (hne : asQuery (wire s a b) ≠ asQuery (wire s c d)) :
    Stable h seed (wire s a b) ∧
    (c,d) = wiresAt (Function.update h (asQuery (wire s a b)) 0) seed s := by
  let q := asQuery (wire s a b)
  have hn : ¬ proper h seed q := by
    intro hp
    have hx := source h seed hs hp
    have hy' := source h seed hs (verifier h seed r _ hy)
    exact hne (congrArg (fun z : Node × Node => asQuery (wire s z.1 z.2)) (hx.trans hy'.symm))
  have ha : ∀ r, q ∉ asked h (ftsSignM ask r seed) :=
    fun r hm => hn (signer h seed r q hm)
  refine ⟨OffPath.off_path h seed s hs hop a b ha,?_⟩
  have hb : q ∉ asked h (ftsRead r (genuine h seed r)) := fun hm => hn (verifier h seed r q hm)
  let g := Function.update h q 0
  have hg : genuine g seed r = genuine h seed r :=
    congrArg packFts (unused_update h _ q 0 (ha r))
  refine source g seed hs (verifier g seed r _ ?_)
  rw [hg,show asked g (ftsRead r (genuine h seed r)) = _ from unused_trace h _ q 0 hb]
  exact hy

theorem ring_price (s : Site) (x : Node) :
    Pr[fun v => reduce (ringRadix s) v = x | ($ᵗ Answer : ProbComp Answer)] ≤ rate := by
  unfold ringRadix
  split
  · exact one_merkle _
  · have hf : edgeRadix s s.step = chainRadix ∨ edgeRadix s s.step = guardRadix := by
      unfold edgeRadix
      split <;> simp
    exact le_self_add.trans (two_chains _ chainRadix hf (Or.inl rfl) x 0)

def asTest (s : Site) : Test :=
  let z := wiresAt h seed s
  let target := reduce (ringRadix s) (h (asQuery (wire s z.1 z.2)))
  ⟨_,ring_price s target⟩

def identifies (z : Block) (s : Site) : Prop :=
  s.Valid ∧ ∃ a b, wire s a b = z

open Classical in
noncomputable def schedule : Tests := fun h seed z =>
  if he : ∃ s, identifies z s then asTest h seed he.choose else merkleTest 0

theorem test_wire (s : Site) (hs : s.Valid) (a b : Node) :
    schedule h seed (wire s a b) = asTest h seed s := by
  have hq : ∃ j, identifies (wire s a b) j := ⟨s,hs,a,b,rfl⟩
  obtain ⟨hj,c,d,he⟩ := hq.choose_spec
  rw [schedule,dif_pos hq,(wire_inj hj hs he).1]

theorem paid (xs : List Query)
    (hr : Rejoin h xs (asked h (ftsRead r (genuine h seed r)))) :
    ∃ z, Stable h seed z ∧ asQuery z ∈ xs ∧
      (schedule (Function.update h (asQuery z) 0) seed z).hit (h (asQuery z)) := by
  obtain ⟨s,a,b,c,d,hs,hop,hm,hy,hn,he⟩ := hr
  obtain ⟨hst,hz⟩ := off_target h seed r s hs hop a b c d hy hn
  refine ⟨wire s a b,hst,hm,?_⟩
  rw [test_wire _ _ _ hs,asTest]
  dsimp only
  rw [← hz,Function.update_of_ne (Ne.symm hn)]
  exact he

/-- A change confined to the FTS opening, with the correct FTS roots,
is charged at the first divergent query that rejoins the honest path. -/
theorem altered {p : Script} (hp : p ∈ support (strategies adv (rootPK h t)))
    {w : Forgery sizes} (hw : Succeeds n (shadow h t a f v seed P p [] 0))
    (ho : (shadow h t a f v seed P p [] 0).out = some w)
    {x : ParsedSig} {c : Carry} {d : Digest}
    (hk : CheckedPath (base h f v) (rootPK h t) w x c d)
    (he : evalWithAnswerFn (base h f v) (ftsRead d.route x.2.1) =
      (evalWithAnswerFn h (ftsSignM ask d.route seed)).roots)
    (hne : genuine h seed d.route ≠ x.2.1) : Hit h seed t n a f v P schedule p :=
  paid h seed d.route _ (fts_rejoin h seed t adv n a f v P hp hw ho hk he hne)

def Upper (p : Script) : Prop :=
  let z := shadow h t a f v seed P p [] 0
  Succeeds n z ∧ ∃ w x, ∃ d : Digest, ∃ top, z.out = some w ∧
    CheckedPath (base h f v) (rootPK h t) w x (topTarget t d.1) d ∧
    HT.joinTop x.2.2 (topTarget t d.1) = some top ∧
    Ascent (base h f v) x d.1 top (nodes t.pair) [0,1,2,3]
      (evalWithAnswerFn h (ftsRead d.route x.2.1)) ∧
    (evalWithAnswerFn h (ftsRead d.route x.2.1) ≠
        (evalWithAnswerFn h (ftsSignM ask d.route seed)).roots ∨
      (genuine h seed d.route = x.2.1 ∧ Discrepancy h seed t x d))

theorem upper_case {p : Script} (hp : p ∈ support (strategies adv (rootPK h t)))
    (hm : Matched h seed t n a f v P p) (hn : ¬ Hit h seed t n a f v P schedule p) :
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
      exact hn (altered h seed t adv n a f v P hp hw ho hk
        ((fts_untouched h f v d.route x.2.1).trans he) hne)
    · exact Or.inl he

noncomputable def upperCost : RateFn := fun h t i P n f p a v =>
  unitCost (Upper h i t n a f v P p)

theorem remove_ring (D : Finset Query) :
    total adv n D (unpaid schedule) ≤ total adv n D upperCost + total adv n D missingCost := by
  classical
  rw [← total_add]
  apply total_mono
  intro g u i Q j p a v _ hp _
  unfold combine unpaid upperCost missingCost unitCost
  split
  · rename_i he
    rcases he with ⟨hm|hm,hn⟩
    · rw [if_pos (upper_case g i u adv n a j v Q hp hm hn)]
      exact le_self_add
    · rw [if_pos hm]
      exact le_add_self
  · exact zero_le

theorem below_of_upper
    (hu : ∀ (a : Adversary sizes) (q : ℕ), 381547 ≤ q → q ≤ 2^127 →
      ∃ D, Covers a D ∧ Full D ∧
        total a q D upperCost + total a q D missingCost + ENNReal.ofReal (1 / (2 : ℝ)^160) ≤
          total a q D afterStable + ENNReal.ofReal ((q : ℝ) / (20000 * 2^127))) : BelowRoot := by
  apply below_of_unpaid
  intro a q hlo hhi
  obtain ⟨D,hc,hf,he⟩ := hu a q hlo hhi
  exact ⟨D,schedule,hc,hf,(add_le_add (remove_ring a q D) le_rfl).trans he⟩
end Ring

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
