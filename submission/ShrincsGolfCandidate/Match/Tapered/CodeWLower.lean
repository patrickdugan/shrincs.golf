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

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
