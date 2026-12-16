import InputBudgetExact

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Contest
open S2795.Red (asked)
open scoped Classical
set_option autoImplicit false
set_option Elab.async false

variable {D : Finset Query} (seed : Seed) (adv : Adversary sizes) (n : ℕ)

/-- Equality of the ordered prefix, stopping before the first tested
query and before either budget expires. The reply at the test is not pinned. -/
theorem prior_eq_of_prefix_agrees (q : Query) (b c : Hash) (s r : Signer)
    (p : Script) (m sr : Nat) (ok : prefixAgrees q b c s r p m sr) :
    prior q b s p m sr = prior q c r p m sr := by
  induction p generalizing m sr with
  | finish => rfl
  | sign x k ih =>
    cases m with
    | zero => rfl
    | succ m =>
      cases sr with
      | zero => rfl
      | succ sr =>
        rw [prefixAgrees] at ok
        simp only [prior, ← ok.1]
        rw [ih (s x) m sr ok.2]
  | hash y k ih =>
    cases m with
    | zero => rfl
    | succ m =>
      by_cases hy : y = q
      · simp only [prior, if_pos hy]
      · rw [prefixAgrees] at ok
        have h := ok.resolve_left hy
        simp only [prior, if_neg hy, ← h.1]
        rw [ih (b y) m sr h.2]

/-- The key-summary portion of the pinned reads. This freezes the tape law
but not the result of executing a tape at a new table. -/
def liveKeyRead (b : Hash) (t : Contest.Top) (y : Query) : Prop :=
  y ∈ asked b (makeTopM seed) ∨
    (∃ p, ∃ l : Fin 4, y ∈ asked b (probeM seed t p l.val)) ∨
    y ∈ asked b (HT.rootM ask (nodes t.pair))

/-- Close the visible prefix under the oracle reads used by its sign
replies. The sign attempt is fixed by the anchor's f/p/a/v/P, which must
come from the supported tape before the auxiliary draw. -/
noncomputable def livePrefixRead (b : Hash) (t : Contest.Top) (q : Query)
    (f : Fibers) (p : Script) (a : Message → Answer) (v : Values)
    (P : Bgs4.Ext2899.R97.Prm Counter Digest) (y : Query) : Prop :=
  let xs := prior q (base b f v) (tableSign b t a v seed P) p n LIFETIME
  (Sum.inl y ∈ xs ∧ address y = none) ∨
    ∃ m, Sum.inr m ∈ xs ∧ ∃ i d, firstPair a v P m = some (i,d) ∧
      y ∈ asked b (attemptM seed t (counterNonce i) d)

noncomputable def livePrefixPinSet (u : D → Answer) (t : Contest.Top)
    (q : Query) (f : Fibers) (p : Script) (a : Message → Answer) (v : Values)
    (P : Bgs4.Ext2899.R97.Prm Counter Digest) : Finset D := by
  classical
  exact D.attach.filter fun y =>
    redrawAt runTable seed q u y.val ∧
      (liveKeyRead seed (hashAt u) t y.val ∨
        livePrefixRead seed n (hashAt u) t q f p a v P y.val)

/-- Only agreement on coordinates in the frozen redraw mask is required. -/
theorem live_prefix_pinned_read (u z : D → Answer) (t : Contest.Top) (x : D)
    (f : Fibers) (p : Script) (a : Message → Answer) (v : Values)
    (P : Bgs4.Ext2899.R97.Prm Counter Digest)
    (pin : ∀ y ∈ livePrefixPinSet seed n u t x.val f p a v P, z y = u y)
    (y : Query) (hy : liveKeyRead seed (hashAt u) t y ∨
      livePrefixRead seed n (hashAt u) t x.val f p a v P y) :
    hashAt u y = hashAt (exchange runTable seed x.val (u,z)).1 y := by
  classical
  apply exchange_agree_of_pinned_coordinate
  intro j hj hm
  subst y
  exact pin j (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hm,hy⟩)

theorem live_key_summary_of_agreement (b g : Hash) (t : Contest.Top)
    (hu : evalWithAnswerFn b (makeTopM seed) = some t)
    (agree : ∀ y, liveKeyRead seed b t y → b y = g y) :
    evalWithAnswerFn g (makeTopM seed) = some t ∧
      pool b seed t = pool g seed t ∧ rootPK b t = rootPK g t := by
  have ht := top_result_eq_on_reference_reads seed b g
    (fun q hq => agree q (Or.inl hq))
  refine ⟨ht.symm.trans hu, pool_eq_on_reference_probe_reads seed b g t
    (fun p l q hq => agree q (Or.inr (Or.inl ⟨p,l,hq⟩))), ?_⟩
  by_contra hn
  obtain ⟨y,hy,hne⟩ := changed_read_on_reference b g (HT.rootM ask (nodes t.pair)) hn
  exact hne (agree y (Or.inr (Or.inr hy)))

/-- The same script and signing data preserve the prefix up to q.
An internal base query is already fixed by f and v; sign replies must
agree on the actual attempt reads, not just on the visible message. -/
theorem live_prior_of_agreement (b g : Hash) (t : Contest.Top) (q : Query)
    (f : Fibers) (p : Script) (a : Message → Answer) (v : Values)
    (P : Bgs4.Ext2899.R97.Prm Counter Digest)
    (agree : ∀ y, livePrefixRead seed n b t q f p a v P y → b y = g y) :
    let s := tableSign b t a v seed P
    let r := tableSign g t a v seed P
    prefixAgrees q (base b f v) (base g f v) s r p n LIFETIME ∧
    prior q (base b f v) s p n LIFETIME =
      prior q (base g f v) r p n LIFETIME := by
  dsimp only
  have hp := prior_agrees q (base b f v) (base g f v)
    (tableSign b t a v seed P) (tableSign g t a v seed P) p n LIFETIME (by
      intro y hy _
      cases haddr : address y with
      | none =>
        rw [base_none _ _ _ haddr,base_none _ _ _ haddr]
        exact agree y (Or.inl ⟨hy,haddr⟩)
      | some j => rw [← (address_iff ..).mp haddr,base_at,base_at])
    (by
      intro m hm
      by_contra hn
      obtain ⟨i,d,hpair,y,hy,hne⟩ := signature_read b seed t a v P g m hn
      exact hne (agree y (Or.inr ⟨m,hm,i,d,hpair,hy⟩)))
  exact ⟨hp, prior_eq_of_prefix_agrees q _ _ _ _ p n LIFETIME hp⟩

/-- Coupling to the anchor's fixed tape is explicit. In particular, the
selector of an exchange need not equal the selector of the anchor. -/
theorem live_pinned_prefix (u z : D → Answer) (t : Contest.Top) (x : D)
    (f : Fibers) (p : Script) (a : Message → Answer) (v : Values)
    (P : Bgs4.Ext2899.R97.Prm Counter Digest)
    (hu : evalWithAnswerFn (hashAt u) (makeTopM seed) = some t)
    (hp : (pool (hashAt u) seed t).Nonempty)
    (pin : ∀ y ∈ livePrefixPinSet seed n u t x.val f p a v P, z y = u y) :
    let e := (exchange runTable seed x.val (u,z)).1
    let b := hashAt u
    let g := hashAt e
    slot (tapes seed adv n D) u = slot (tapes seed adv n D) e ∧
    prefixAgrees x.val (base b f v) (base g f v) (tableSign b t a v seed P)
      (tableSign g t a v seed P) p n LIFETIME ∧
    prior x.val (base b f v) (tableSign b t a v seed P) p n LIFETIME =
      prior x.val (base g f v) (tableSign g t a v seed P) p n LIFETIME := by
  intro e b g
  have agree := live_prefix_pinned_read seed n u z t x f p a v P pin
  obtain ⟨ht,he,hk⟩ := live_key_summary_of_agreement seed b g t hu
    (fun y hy => agree y (Or.inl hy))
  exact ⟨live_tape_slot_eq_of_key_summary seed adv n u e t hu ht hp he hk,
    live_prior_of_agreement seed n b g t x.val f p a v P (fun y hy => agree y (Or.inr hy))⟩

/-- A prefix leaf can use the vector preimage rate if it is closed under
updating each potentially charged producer coordinate. It can pin unrelated
coordinates, or the tested query itself. This does not require that wins
are closed under those updates. -/
theorem exchange_rate_on_source_closed_leaf (u : D → Answer) (x : D)
    (hd : Full D) (space wins : Finset (D → Answer)) (sub : wins ⊆ space)
    (closed : ∀ (j : D) (y : Answer) (side : Bool),
      j.val ≠ x.val →
      (∃ b : Block, asQuery b = j.val ∧ cylinder (runTable u) seed x.val side (b,y)) →
      ∀ z ∈ space, ∀ a, Function.update z j a ∈ space)
    (win : ∀ z ∈ wins, let r := runTable (exchange runTable seed x.val (u,z)).1
      ∃ t i, i < 50 ∧ Consumes t i
        (fieldValue (packFts (r.out (ftsSignM ask t seed))) i) x.val) :
    wins.card * (135*2^179) ≤ space.card * (2^59+135) := by
  let runs := fun z => runTable (exchange runTable seed x.val (u,z)).1
  have cap (b : Block) (y : Answer) (hne : asQuery b ≠ x.val)
      (hc : ∃ side, cylinder (runTable u) seed x.val side (b,y)) :
      (wins.filter fun z => (runs z).out (ask b) = y).card ≤ space.card / 2^256 := by
    obtain ⟨side,hc⟩ := hc
    let j : D := ⟨asQuery b,hd b⟩
    have hj : redrawAt runTable seed x.val u j.val := by
      obtain ⟨r,i,hi,_,he,hx⟩ := hc
      exact Or.inr ⟨r,i,_,hi,hx,congrArg asQuery he⟩
    refine table_marginal space _ j y ((Finset.filter_subset _ _).trans sub) ?_
      (closed j y side hne ⟨b,rfl,hc⟩)
    intro z hz
    have he := (Finset.mem_filter.mp hz).2
    unfold runs at he
    rw [run_lookup _ b j rfl] at he
    simpa only [exchange,if_pos hj] using he
  have h := vector_rate (runTable u) seed x.val runs wins _ cap (fun z hz =>
    ⟨exchange_away runTable seed x.val (run_local hd) u z,win z hz⟩)
  apply h.trans
  rw [Nat.mul_comm (2^59+135),← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

/-- Native successful non-tree pairs supply the consuming witness used
by the preimage rate. This uses the full event, not prefix membership. -/
theorem other_pair_consumes_on_exchange (T : Targets D) (v : Hash → Visits)
    (u z : D → Answer) (x : D)
    (hp : (x,z) ∈ otherPairs seed ((requests seed T v).raw seed) u) :
    let r := runTable (exchange runTable seed x.val (u,z)).1
    ∃ t i, i < 50 ∧ Consumes t i
      (fieldValue (packFts (r.out (ftsSignM ask t seed))) i) x.val := by
  classical
  obtain ⟨hunseen,hntree⟩ := Finset.mem_filter.mp hp
  obtain ⟨hunpaid,_⟩ := Finset.mem_filter.mp hunseen
  obtain ⟨hrow,_⟩ := Finset.mem_filter.mp hunpaid
  have he := (Finset.mem_filter.mp hrow).2
  rcases he.2 with ⟨ht,_⟩|⟨_,r,i,hi,hc,_⟩
  · exact (hntree (Finset.mem_filter.mpr ⟨Finset.mem_attach _ x,ht⟩)).elim
  · exact ⟨r,i,hi,hc⟩

/-- A cylinder is closed under updates precisely where the leaf has not
pinned the coordinate (the forward direction used by the rate). -/
theorem pin_cylinder_update_off_pins (K : Finset D) (u z : D → Answer)
    (j : D) (hj : j ∉ K) (a : Answer) (h : ∀ y ∈ K, z y = u y) :
    ∀ y ∈ K, Function.update z j a y = u y := by
  classical
  intro y hy
  have hne : y ≠ j := fun e => hj (e ▸ hy)
  rw [Function.update_of_ne hne]
  exact h y hy

/-- A coordinate cylinder, represented as a subset of the finite auxiliary
space. The reference values can be any fixed leaf assignment. -/
noncomputable def livePinLeaf (K : Finset D) (u : D → Answer) : Finset (D → Answer) := by
  classical
  exact Finset.univ.filter fun z => ∀ y ∈ K, z y = u y

/-- Direct per-query bill for actual non-tree pair multiplicity in a leaf.
For the pinned-prefix cylinder instantiate K with livePrefixPinSet; the
producer freshness premise must then be justified separately. -/
theorem other_pairs_rate_on_pin_leaf (T : Targets D) (v : Hash → Visits)
    (u pinValues : D → Answer) (x : D) (hd : Full D) (K : Finset D)
    (off : ∀ (j : D) (y : Answer) (side : Bool), j.val ≠ x.val →
      (∃ b : Block, asQuery b = j.val ∧ cylinder (runTable u) seed x.val side (b,y)) →
      j ∉ K) :
    let space := livePinLeaf K pinValues
    let wins := space.filter fun z => (x,z) ∈ otherPairs seed ((requests seed T v).raw seed) u
    wins.card * (135*2^179) ≤ space.card * (2^59+135) := by
  classical
  intro space wins
  apply exchange_rate_on_source_closed_leaf seed u x hd space wins
  · exact Finset.filter_subset _ _
  · intro j y side hne hsrc z hz a
    change z ∈ livePinLeaf K pinValues at hz
    change Function.update z j a ∈ livePinLeaf K pinValues
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      pin_cylinder_update_off_pins K pinValues z j (off j y side hne hsrc) a
        (Finset.mem_filter.mp hz).2⟩
  · intro z hz
    exact other_pair_consumes_on_exchange seed T v u z x (Finset.mem_filter.mp hz).2

#print axioms other_pairs_rate_on_pin_leaf
#print axioms other_pair_consumes_on_exchange
#print axioms pin_cylinder_update_off_pins
#print axioms prior_eq_of_prefix_agrees
#print axioms live_prefix_pinned_read
#print axioms live_key_summary_of_agreement
#print axioms live_prior_of_agreement
#print axioms live_pinned_prefix
#print axioms exchange_rate_on_source_closed_leaf

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
