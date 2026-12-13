import ShrincsGolfCandidate.Match.Tapered.SkelSign
import ShrincsGolfCandidate.Match.Tapered.CooldownGeometry
import ShrincsGolfCandidate.Match.Tapered.CodeWQShallow
import ShrincsGolfCandidate.Match.Tapered.CodeWQ10
import ShrincsGolfCandidate.S2795.BudVNum

/-! Histories of actual decoded ranks, shared incoming chains, and
the exact ring coordinates used by the cooldown and combination lemmas. -/

namespace ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1000000
abbrev geom := GateA.ring2203
abbrev combRing := GateC.ring2203
variable {S T : Set Route} {l i : ℕ} {r : Route}

def histAt (sd : List Digest) (p : Pos) : Set Route :=
  { r | ∃ c : Fin routes, (p,c) ∈ sd ∧ Route.ofRank p c = r }

def onPath (S : Set Route) (l i : ℕ) := ∃ r ∈ S, r.index l = i

/-- The wire identifies an incoming chain by its child. A disclosed cut
at depth e suffices for any remaining depth at most e. -/
def cut (S : Set Route) (l i : ℕ) (e : Fin 7) :=
  ∃ r ∈ S, r.sibling l = i ∧ e ≤ r.depth l

def knownRev (S : Set Route) : ℕ → ℕ → Prop
  | 0, i => onPath S 49 i
  | k+1, i => onPath S (48-k) i ∨
    (i < width (48-k) ∧ ∀ b, knownRev S k (child (48-k) i b) ∨ cut S (48-k) (child (48-k) i b) 0)

def known (S : Set Route) (l i : ℕ) := knownRev S (49-l) i

def covered (S : Set Route) (r : Route) : Prop :=
  (∀ l < 49, known S (l+1) (r.sibling l) ∨ cut S l (r.sibling l) (r.depth l)) ∧
  ∃ h ∈ S, h.index 49 = r.index 49 ∧ r.depth 49 ≤ h.depth 49

def covL (sd : List Digest) (d : Digest) := covered (histAt sd d.1) d.route

theorem histAt_mono {a b : List Digest} (h : ∀ d ∈ a, d ∈ b) (p : Pos) :
    histAt a p ⊆ histAt b p := by
  rintro r ⟨c,hc,rfl⟩
  exact ⟨c,h _ hc,rfl⟩

theorem cut_mono (h : S ⊆ T) {e : Fin 7} : cut S l i e → cut T l i e := by
  rintro ⟨r,hr,hc,he⟩
  exact ⟨r,h hr,hc,he⟩

theorem path_mono (h : S ⊆ T) : onPath S l i → onPath T l i := by
  rintro ⟨r,hr,hc⟩
  exact ⟨r,h hr,hc⟩

theorem knownRev_mono (h : S ⊆ T) : ∀ k i, knownRev S k i → knownRev T k i
  | 0, _, hp => path_mono h hp
  | _+1, _, .inl hp => .inl (path_mono h hp)
  | k+1, _, .inr ⟨hi,hb⟩ =>
    .inr ⟨hi,fun b => (hb b).imp (knownRev_mono h k _) (cut_mono h)⟩

theorem covered_mono (h : S ⊆ T) : covered S r → covered T r := by
  rintro ⟨ha,t,ht,hi,hd⟩
  exact ⟨fun l hl => (ha l hl).imp (knownRev_mono h _ _) (cut_mono h),t,h ht,hi,hd⟩

theorem covL_mono (a b : List Digest) (d : Digest) (h : ∀ y ∈ a, y ∈ b) :
    covL a d → covL b d := covered_mono (histAt_mono h _)

theorem covered_self (h : r ∈ S) : covered S r :=
  ⟨fun _ _ => .inr ⟨r,h,rfl,le_rfl⟩, r,h,rfl,le_rfl⟩

theorem covL_self (sd : List Digest) {d : Digest} (h : d ∈ sd) : covL sd d :=
  covered_self ⟨d.2,h,rfl⟩

theorem known_step (hl : l < 49) :
    known S l i ↔ onPath S l i ∨
      (i < width l ∧ ∀ b, known S (l+1) (child l i b) ∨ cut S l (child l i b) 0) := by
  unfold known
  rw [show 49-l = (49-(l+1))+1 by omega, knownRev, show 48-(49-(l+1)) = l by omega]

/-- The endpoint is available with probability one for every depth, including zero.
The two positions of a shared chain are addressed identically by the actual oracle. -/
theorem endpoint (h : Hash) (s : Site) (e : Fin 7) (x : Node) :
    (Contest.run h).out (walk Contest.ask s e.val (6-e.val)
        ((Contest.run h).out (save Contest.ask s e x)).cut) =
      (Contest.run h).out (walk Contest.ask s 6 0 x) :=
  ((Contest.run h).resume s e x).trans ((Contest.run h).endpoint s e x)

theorem shared_address (r t : Route) (hl : r.pos = t.pos) (l : ℕ)
    (he : r.sibling l = t.sibling l) :
    incoming r (l+1) (r.sibling l) = incoming t (l+1) (t.sibling l) := by
  simp only [incoming,hl,he]

theorem width_le (l : ℕ) : width l ≤ RING_M := by
  unfold width
  split
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : l+1 ≤ 11)).trans (by decide)
  · exact le_rfl

theorem index_lt (r : Route) (l : ℕ) : r.index l < RING_M :=
  lt_of_lt_of_le (r.index_lt l) (width_le l)

theorem known_lt (h : known S l i) : i < RING_M := by
  have aux : ∀ k i, knownRev S k i → i < RING_M := by
    intro k j hj
    cases k with
    | zero =>
      obtain ⟨r,_,rfl⟩ := (show onPath S 49 j from hj)
      exact index_lt ..
    | succ k =>
      rw [knownRev] at hj
      rcases hj with ⟨r,_,rfl⟩ | ⟨h',_⟩
      · exact index_lt ..
      · exact lt_of_lt_of_le h' (width_le _)
  exact aux _ _ h

theorem prefix_parent (hl : l < 10) (r : Route) (b : Bool) :
    child l (r.index l) b / 2 = r.index l := by
  rw [child,if_pos hl]
  cases b <;> simp
  omega

theorem prefix_known
    (base : ∀ j, known S 10 j → onPath S 10 j) :
    ∀ l ≤ 10, ∀ i, known S l i → onPath S l i := by
  refine GateC.PrimeRing3.prefix_comb_implies_ring_comb (onPath S) (known S) ?_ ?_ base
  · rintro l hl i ⟨r,hr,e⟩
    refine ⟨r,hr,?_⟩
    rw [Route.index] at e
    have h := prefix_parent hl r (r.branch l)
    rw [e] at h
    omega
  · intro l hl i h
    rw [known_step (by omega)] at h
    by_cases hn : onPath S l i
    · exact .inl hn
    have hc (b : Bool) : known S (l+1) (child l i b) := by
      rcases (h.resolve_left hn).2 b with hk | ⟨r,hr,he,_⟩
      · exact hk
      have hh := prefix_parent hl r (!r.branch l)
      unfold Route.sibling at he
      rw [he,child,if_pos hl] at hh
      exact (hn ⟨r,hr,by cases b <;> simp at hh <;> omega⟩).elim
    exact .inr ⟨by simpa [child,hl] using hc false, by simpa [child,hl] using hc true⟩

theorem xA (l : ℕ) : geom.X l = X l := by
  unfold GateA.PrimeRing.X X
  simp only [GateA.PrimeRing.powM_mod]
  by_cases hl : l ≤ 9
  · rw [if_pos hl, if_pos (by omega), Nat.mod_eq_of_lt]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9-l ≤ 9)).trans_lt (by decide)
  · rw [if_neg hl, if_neg (by omega)]; rfl

theorem xC (l : ℕ) : combRing.X l = X l := by
  have eq (a n : ℕ) : combRing.powM a n = geom.powM a n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [GateC.PrimeRing3.powM, GateC.PrimeRing3.mulM, GateA.PrimeRing.powM, ih, Nat.mul_comm]
      rfl
  rw [← xA, GateC.PrimeRing3.X, GateA.PrimeRing.X, eq, eq]
  rfl

theorem child_ring (hl : 10 ≤ l) (hi : i < RING_M) :
    child l i false = i ∧ child l i true = combRing.addM i (combRing.X l) := by
  rw [xC]
  simp only [child, if_neg (Nat.not_lt.mpr hl), Bool.toNat_false, Bool.toNat_true,
    zero_mul, one_mul, add_zero, Nat.mod_eq_of_lt hi]
  exact ⟨trivial,rfl⟩

theorem direct (hl : 10 ≤ l) (r : Route) (b : Bool) :
    combRing.DirectCoversChild l (r.index l) (child l (r.index l) b) := by
  have h := child_ring hl (index_lt r l)
  cases b
  · exact .inl h.1
  · exact .inr h.2

/-- A genuine recursive combination, even if first detected in the prefix,
forces two distinct donors at distance 2X in a ring row. -/
theorem combined {q : ℕ} (rs : Fin q → Route) (hs : S = Set.range rs)
    (h : ∃ l ≤ 48, ∃ i, known S l i ∧ ¬ onPath S l i) :
    ∃ l, 10 ≤ l ∧ l ≤ 48 ∧ ∃ v, v < combRing.M ∧ (∀ a, (rs a).index l ≠ v) ∧
      ∃ a b, a ≠ b ∧ (rs a).index l = combRing.subM v (combRing.X l) ∧
        (rs b).index l = combRing.addM v (combRing.X l) ∧
        combRing.subM ((rs b).index l) ((rs a).index l) = combRing.mulM 2 (combRing.X l) := by
  subst S
  have on (l i : ℕ) : onPath (Set.range rs) l i ↔ ∃ a, (rs a).index l = i := by
    simp only [onPath,Set.exists_range_iff]
  refine combRing.deepest_combination_dist_2X (fun a => (rs a).index) (fun a l => index_lt _ _)
    (known (Set.range rs)) (fun _ _ hk => known_lt hk) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨a,rfl⟩ := (on 49 i).mp hi
    exact ⟨a,direct (l := 48) (by decide) (rs a) _⟩
  · intro l hl hu i hi
    rcases (known_step (by omega)).mp hi with ho | ⟨hi,hb⟩
    · exact .inl ((on l i).mp ho)
    have hc (b : Bool) : known (Set.range rs) (l+1) (child l i b) ∨
        ∃ a, combRing.DirectCoversChild l ((rs a).index l) (child l i b) := by
      rcases hb b with hk | ⟨r,⟨a,rfl⟩,he,_⟩
      · exact .inl hk
      · exact .inr ⟨a,he ▸ direct hl (rs a) (!(rs a).branch l)⟩
    have he := child_ring hl (lt_of_lt_of_le hi (width_le _))
    exact .inr ⟨he.1 ▸ hc false,he.2 ▸ hc true⟩
  · exact fun l hl _ a => direct hl (rs a) _
  · obtain ⟨l,hu,i,hi,hn⟩ := h
    by_cases hl : 10 ≤ l
    · exact ⟨l,hl,hu,i,hi,fun a ha => hn ((on _ _).mpr ⟨a,ha⟩)⟩
    by_contra! hnone
    refine hn (prefix_known ?_ l (by omega) i hi)
    intro v hv
    obtain ⟨a,ha⟩ := hnone 10 le_rfl (by decide) v hv
    exact (on _ _).mpr ⟨a,ha⟩

def bit (b : Bool) : Fin 2 := ⟨b.toNat,by cases b <;> decide⟩
def bits (r : Route) (l : ℕ) := bit (r.branch l)
def ringWalk (r : Route) (l : ℕ) := geom.walkPosInt (bit r.root) (bits r) l
def delta (h r : Route) (l : ℕ) := geom.relU (bit h.root) (bit r.root) (bits h) (bits r) l

theorem walk_mod (r : Route) (l : ℕ) :
    ringWalk r l ≡ (coord l (r.index l) : ℤ) [ZMOD (RING_M : ℤ)] := by
  induction l with
  | zero =>
    change (r.root.toNat : ℤ) * (2 * (geom.X 0 : ℤ)) ≡ (coord 0 r.root.toNat : ℤ) [ZMOD _]
    cases r.root <;> decide
  | succ l ih =>
    rw [ringWalk, GateA.PrimeRing.walkPosInt, xA, Route.index]
    have h : ((coord (l+1) (child l (r.index l) (r.branch l))) : ℤ) ≡
        ((coord l (r.index l) + (r.branch l).toNat * X l : ℕ) : ℤ) [ZMOD (RING_M : ℤ)] := by
      unfold Int.ModEq
      rw [← Int.natCast_emod, ← Int.natCast_emod, coord_step]
    push_cast at h
    exact (ih.add (Int.ModEq.refl _)).trans h.symm

theorem delta_step (h r : Route) (l : ℕ) :
    delta h r (l+1) = geom.stepU (delta h r l) (bits h l) (bits r l) :=
  geom.relU_step ..

theorem delta_pos (h r : Route) (l : ℕ) :
    delta h r l =
      (((coord l (h.index l) : ℤ) - coord l (r.index l)) * geom.Xinv l) % (RING_M : ℤ) :=
  ((walk_mod h l).sub (walk_mod r l)).mul_right _

theorem coord_lt (r : Route) (l : ℕ) : coord l (r.index l) < RING_M := by
  by_cases hl : l ≤ 10
  · have hi : r.index l < 2^(l+1) := by simpa only [width,if_pos hl] using r.index_lt l
    refine (Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos (10-l))).trans_le ?_
    rw [← pow_add, show l+1+(10-l) = 11 by omega]
    decide
  · simpa only [coord, show 10-l = 0 by omega, pow_zero,mul_one] using index_lt r l

theorem delta_zero (h r : Route) (l : ℕ) : delta h r l = 0 ↔ h.index l = r.index l := by
  rw [delta_pos]
  constructor
  · intro he
    let a : ℤ := coord l (h.index l)
    let b : ℤ := coord l (r.index l)
    have hh : (a-b) * (geom.Xinv l : ℤ) ≡ 0 [ZMOD (RING_M : ℤ)] := he.trans (Int.zero_emod _).symm
    have hi : (geom.Xinv l : ℤ) * geom.X l ≡ 1 [ZMOD (RING_M : ℤ)] := by
      unfold Int.ModEq
      rw [mul_comm, ← Int.natCast_mul, ← Int.natCast_emod,
        show RING_M = geom.M from rfl, geom.X_mul_Xinv]
      decide
    have hv := hh.mul_right (geom.X l : ℤ)
    rw [zero_mul, mul_assoc] at hv
    have hw := (hi.mul_left (a-b)).symm.trans hv
    rw [mul_one] at hw
    have ha : a ≡ b [ZMOD (RING_M : ℤ)] := by
      simpa only [sub_add_cancel,zero_add] using hw.add (Int.ModEq.refl b)
    unfold Int.ModEq a b at ha
    rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt (coord_lt h l),
      Nat.mod_eq_of_lt (coord_lt r l)] at ha
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (Int.ofNat_inj.mp ha)
  · intro e
    rw [e,sub_self,zero_mul,Int.zero_emod]

theorem rejoin (h r : Route) (l : ℕ) (hne : h.index l ≠ r.index l)
    (he : h.index (l+1) = r.index (l+1)) :
    delta h r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∧ h.branch l ≠ r.branch l := by
  have hz : delta h r l % (geom.M : ℤ) = delta h r l := by
    rw [delta_pos]
    exact Int.emod_emod _ _
  have h0 := (delta_zero h r (l+1)).mpr he
  rw [delta_step] at h0
  have ha := geom.rejoin_only_via_pJoin _ _ _ (by rw [hz]; exact mt (delta_zero h r l).mp hne) h0
  exact ⟨hz.symm.trans ha.1,fun e => ha.2 (congrArg bit e)⟩

/-- The rank stores the root and the successive branch choices in low-bit
order. The residue count reads the same bits in time order, first bit high. -/
def pathBit (r : Route) : ℕ → Fin 2
  | 0 => bit r.root
  | j+1 => bits r j

theorem pathBit_rank (p : Pos) (a : Fin routes) {i : ℕ} (hi : i < 50) :
    pathBit (Route.ofRank p a) i = bit (a.val.testBit i) := by
  cases i with
  | zero => rfl
  | succ i => simp only [pathBit,bits,Route.ofRank,decide_eq_true (by omega : i < 49), Bool.true_and]

def window (n d : ℕ) (r : Route) : Fin d → Fin 2 := fun i => pathBit r (n+i.val)
def code (n d : ℕ) (r : Route) : Fin (2^d) :=
  ⟨GateA.PrimeRing.bitsVal d (window n d r),GateA.PrimeRing.bitsVal_lt d _⟩

theorem bits_inj (d : ℕ) : Function.Injective (GateA.PrimeRing.bitsVal d) := by
  induction d with
  | zero => exact fun a b _ => funext fun i => Fin.elim0 i
  | succ d ih =>
    intro a b e
    simp only [GateA.PrimeRing.bitsVal] at e
    have h := ih (a₁ := fun i => a i.castSucc) (a₂ := fun i => b i.castSucc) (by omega)
    funext i
    refine Fin.lastCases ?_ (fun j => congrFun h j) i
    omega

def rest (n d : ℕ) := 2^(50-(n+d)) * rankCount^10

theorem routes_split {n d : ℕ} (h : n+d ≤ 50) : routes = rest n d * 2^(n+d) := by
  rw [routes, rest, mul_right_comm, ← pow_add, Nat.sub_add_cancel h]

abbrev Outside (n d : ℕ) := Fin (2^n) × Fin (rest n d)

def splitRank (p : Pos) (n d : ℕ) (h : n+d ≤ 50) (a : Fin routes) :
    Fin (2^d) × Outside n d :=
  (code n d (Route.ofRank p a),
    ⟨a.val % 2^n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
    ⟨a.val / 2^(n+d),(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      (a.isLt.trans_eq (routes_split h))⟩)

theorem outside_mul {n d : ℕ} (h : n+d ≤ 50) :
    routes = 2^d * Fintype.card (Outside n d) := by
  rw [routes_split h, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add]
  ac_rfl

theorem split_bijective (p : Pos) {n d : ℕ} (h : n+d ≤ 50) :
    Function.Bijective (splitRank p n d h) := by
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  refine ⟨?_,outside_mul h⟩
  intro a b e
  have lo : a.val % 2^n = b.val % 2^n := congrArg (fun x => x.2.1.val) e
  have hi : a.val / 2^(n+d) = b.val / 2^(n+d) := congrArg (fun x => x.2.2.val) e
  have mid : window n d (Route.ofRank p a) = window n d (Route.ofRank p b) :=
    bits_inj d (congrArg (fun x => x.1.val) e)
  have hm : a.val / 2^n % 2^d = b.val / 2^n % 2^d := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
      Nat.testBit_div_two_pow, Nat.add_comm i n]
    by_cases hi : i < d
    · have he := congrFun mid ⟨i,hi⟩
      unfold window at he
      dsimp only at he
      rw [pathBit_rank _ _ (by omega),pathBit_rank _ _ (by omega)] at he
      cases ha : a.val.testBit (n+i) <;> cases hb : b.val.testBit (n+i) <;>
        simp [ha,hb,bit] at he ⊢
    · simp [hi]
  have e' : a.val / 2^n = b.val / 2^n := by
    have ht := Nat.mod_add_div (a.val / 2^n) (2^d)
    rw [hm,Nat.div_div_eq_div_mul,← pow_add,hi,pow_add,← Nat.div_div_eq_div_mul,
      Nat.mod_add_div] at ht
    exact ht.symm
  apply Fin.ext
  have ht := Nat.mod_add_div a.val (2^n)
  rw [lo,e',Nat.mod_add_div] at ht
  exact ht.symm

instance : NeZero routes := ⟨by decide +kernel⟩

theorem count_window (p : Pos) {n d : ℕ} (h : n+d ≤ 50)
    (P : ℕ → Bool) (E : Finset (Outside n d)) :
    (Finset.univ.filter fun a : Fin routes =>
      P (code n d (Route.ofRank p a)).val = true ∧ (splitRank p n d h a).2 ∈ E).card =
      ((List.range (2^d)).filter P).length * E.card := by
  let A := ((List.range (2^d)).filter P).toFinset
  have hx : A.card = ((List.range (2^d)).filter P).length :=
    List.toFinset_card_of_nodup (List.nodup_range.filter _)
  rw [← hx, ← Finset.card_product]
  refine Finset.card_bij (fun a _ => ((splitRank p n d h a).1.val,(splitRank p n d h a).2)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨_,hP,hE⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr (splitRank p n d h a).1.isLt,hP⟩),hE⟩
  · intro a _ b _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact (split_bijective p h).1 (Prod.ext (Fin.ext h₁) h₂)
  · rintro ⟨i,e⟩ hi
    obtain ⟨hi,he⟩ := Finset.mem_product.mp hi
    obtain ⟨hr,hp⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    obtain ⟨a,ha⟩ := (split_bijective p h).2 (⟨i,List.mem_range.mp hr⟩,e)
    refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · change P (splitRank p n d h a).1.val = true ∧ _
      rw [ha]
      exact ⟨hp,he⟩
    · rw [ha]

theorem pr_window (p : Pos) {n d : ℕ} (h : n+d ≤ 50) (P : ℕ → Bool) :
    Pr[fun a => P (code n d (Route.ofRank p a)).val = true | ($ᵗ (Fin routes) : ProbComp (Fin routes))] =
      (((List.range (2^d)).filter P).length : ENNReal) / 2^d := by
  have hc := count_window p h P Finset.univ
  simp only [Finset.mem_univ, and_true, Finset.card_univ] at hc
  have hn : Fintype.card (Outside n d) ≠ 0 := by
    intro he
    have hz := outside_mul h
    rw [he, mul_zero] at hz
    exact NeZero.ne routes hz
  rw [probEvent_uniformSample,hc,Fintype.card_fin, outside_mul h, Nat.cast_mul,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat, ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hn)
      (ENNReal.natCast_ne_top _)]

theorem code_next (r : Route) (n d : ℕ) :
    (code n (d+1) r).val = 2 * (code n d r).val + (pathBit r (n+d)).val := rfl

theorem code_prefix (r : Route) (l : ℕ) (hl : l ≤ 10) :
    (code 0 (l+1) r).val = r.index l := by
  induction l with
  | zero =>
    rw [code_next]
    exact Nat.zero_add _
  | succ l ih =>
    rw [code_next, ih (by omega), Route.index, child, if_pos (by omega), zero_add]
    rfl

theorem scale_x (t : ℕ) : 2^(t+1) * X (10+t) ≡ 1 [MOD RING_M] := by
  have h := geom.X_mul_Xinv (10+t)
  rw [xA, GateA.PrimeRing.Xinv, if_neg (by omega), GateA.PrimeRing.powM_mod,
    show 10+t-9 = t+1 by omega, Nat.mul_mod_mod, Nat.mul_comm] at h
  exact h.trans (by decide : 1 = 1 % RING_M)

theorem code_pos (r : Route) (t : ℕ) :
    (code 0 (11+t) r).val ≡ 2^t * r.index (10+t) [MOD RING_M] := by
  induction t with
  | zero => rw [pow_zero,one_mul,code_prefix r 10 le_rfl]
  | succ t ih =>
    rw [← Nat.add_assoc, code_next, zero_add, show 11+t = (10+t)+1 by omega, pathBit,
      show 10+(t+1) = 10+t+1 by omega, Route.index, child, if_neg (by omega)]
    rw [show 11+t = (10+t)+1 by omega] at ih
    let b := (r.branch (10+t)).toNat
    have h₁ := ih.mul_left 2
    have h₂ := (scale_x t).symm.mul_left b
    rw [mul_one] at h₂
    refine (h₁.add h₂).trans ?_
    rw [← mul_assoc 2, ← pow_succ', mul_left_comm b, ← mul_add]
    exact (Nat.mod_modEq _ _).symm.mul_left _

/-- Probability of a fixed actual ring vertex, before conditioning on history.
The marginal depends on the number of path bits, independent of the depth ranks. -/
theorem position_bound (p : Pos) (t u : ℕ) (ht : t ≤ 39) :
    Pr[fun a => (Route.ofRank p a).index (10+t) = u | ($ᵗ (Fin routes) : ProbComp (Fin routes))] ≤
      (((2^(11+t)+RING_M-1)/RING_M : ℕ) : ENNReal) / 2^(11+t) := by
  have h := pr_window p (n := 0) (d := 11+t) (by omega) (geom.posPred t u)
  refine le_trans ?_ (le_trans h.le (ENNReal.div_le_div_right
    (Nat.cast_le.mpr (geom.layer_marginal_pos_bound t u)) _))
  refine probEvent_mono fun a _ he => ?_
  exact decide_eq_true (by rw [← he]; exact code_pos (Route.ofRank p a) t)

def advance (l d : ℕ) (u : ℤ) (h r : Route) :=
  geom.iterU u d (window (l+1) d h) (window (l+1) d r)

theorem advance_eq (h r : Route) (l d : ℕ) :
    advance l d (delta h r l) h r = delta h r (l+d) := by
  induction d with
  | zero =>
    rw [Nat.add_zero, advance, GateA.PrimeRing.iterU, delta_pos]
    exact Int.emod_emod _ _
  | succ d ih =>
    rw [advance, GateA.PrimeRing.iterU]
    change geom.stepU (advance l d (delta h r l) h r)
      (pathBit h (l+1+d)) (pathBit r (l+1+d)) = _
    rw [ih, show l+1+d = (l+d)+1 by omega, pathBit, pathBit, ← delta_step, Nat.add_assoc]

theorem advance_hit (h r : Route) (l d : ℕ) (u y : ℤ) :
    advance l d u h r = y % (RING_M : ℤ) ↔
      geom.hitPred d u (code (l+1) d r).val y (code (l+1) d h).val = true := by
  rw [advance, GateA.PrimeRing.iterU_closed, GateA.PrimeRing.hitPred, decide_eq_true_eq]
  rw [← Int.dvd_iff_emod_eq_zero, ← Int.modEq_iff_dvd]
  exact eq_comm

theorem advance_probability (p : Pos) (r : Route) (l d : ℕ) (hl : l+d ≤ 49) (u y : ℤ) :
    Pr[fun a => advance l d u (Route.ofRank p a) r = y % (RING_M : ℤ) |
      ($ᵗ (Fin routes) : ProbComp (Fin routes))] =
      (geom.hitCount d u (code (l+1) d r).val y : ENNReal) / 2^d := by
  simp only [advance_hit]
  exact pr_window p (n := l+1) (d := d) (by omega) _

theorem advance_mod (h r : Route) (l d : ℕ) (u : ℤ) :
    advance l d (u % (RING_M : ℤ)) h r = advance l d u h r := by
  unfold advance
  rw [GateA.PrimeRing.iterU_closed, GateA.PrimeRing.iterU_closed]
  exact ((Int.mod_modEq _ _).mul_left _).add (Int.ModEq.refl _)

/-- Exact joint law on a fixed class of histories outside the next d
random bits. This permits conditioning without resampling the past. -/
theorem joint_hit (p : Pos) (r : Route) {l d : ℕ} (hl : l+1+d ≤ 50)
    (E : Finset (Outside (l+1) d)) (u y : ℤ)
    (hu : ∀ a, (splitRank p (l+1) d hl a).2 ∈ E →
      delta (Route.ofRank p a) r l = u % (RING_M : ℤ)) :
    Pr[fun a => delta (Route.ofRank p a) r (l+d) = y % (RING_M : ℤ) ∧
        (splitRank p (l+1) d hl a).2 ∈ E | ($ᵗ (Fin routes) : ProbComp (Fin routes))] =
      (geom.hitCount d u (code (l+1) d r).val y : ENNReal) * E.card / (routes : ENNReal) := by
  let P := geom.hitPred d u (code (l+1) d r).val y
  have he (a : Fin routes) :
      (delta (Route.ofRank p a) r (l+d) = y % (RING_M : ℤ) ∧ (splitRank p (l+1) d hl a).2 ∈ E) ↔
      (P (code (l+1) d (Route.ofRank p a)).val = true ∧ (splitRank p (l+1) d hl a).2 ∈ E) := by
    by_cases ha : (splitRank p (l+1) d hl a).2 ∈ E
    · rw [← advance_eq, hu a ha, advance_mod, advance_hit]
    · simp [ha]
  simp only [he]
  rw [probEvent_uniformSample, count_window p hl P E, Nat.cast_mul, Fintype.card_fin]
  rfl

theorem walk_sandwich (p : Pos) (r : Route) (l d : ℕ) (hl : l+d ≤ 49) (u y : ℤ) :
    let H := Pr[fun a => advance l d u (Route.ofRank p a) r = y % (RING_M : ℤ) |
      ($ᵗ (Fin routes) : ProbComp (Fin routes))]
    (((2^d / RING_M : ℕ) : ENNReal) / 2^d ≤ H) ∧
      H ≤ (((2^d+RING_M-1)/RING_M : ℕ) : ENNReal) / 2^d := by
  dsimp only
  rw [advance_probability p r l d hl]
  exact ⟨ENNReal.div_le_div_right (Nat.cast_le.mpr (geom.exact_tail_lower_bound ..)) _,
    ENNReal.div_le_div_right (Nat.cast_le.mpr (geom.exact_tail_bound ..)) _⟩

theorem cooldown (h r : Route) (l d : ℕ) (hd : d ≤ 9)
    (u : ℤ) (hu : u = 2 ∨ u = -2) (hs : delta h r l = u % (RING_M : ℤ))
    (y : ℤ) (hy : y = -3 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 3) :
    delta h r (l+d) ≠ y % (RING_M : ℤ) := by
  rw [← advance_eq,hs,advance_mod]
  intro he
  have hz := geom.zero_cooldown_pm2_and_outer d hd u hu _ (code (l+1) d r).isLt y hy
  rw [GateA.PrimeRing.hitCount, List.length_eq_zero_iff, List.filter_eq_nil_iff] at hz
  exact hz _ (List.mem_range.mpr (code (l+1) d h).isLt) ((advance_hit h r l d u y).mp he)

theorem covered_path (hc : covered S r) : ∀ l ≤ 49, known S l (r.index l) := by
  have h : ∀ k ≤ 49, known S (49-k) (r.index (49-k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨h,hh,he,_⟩ := hc.2
      exact (show onPath S 49 (r.index 49) from ⟨h,hh,he⟩)
    | succ k ih =>
      intro hk
      set m := 49-(k+1)
      have hm : m < 49 := by omega
      refine (known_step hm).mpr (.inr ⟨r.index_lt m,?_⟩)
      intro b
      by_cases hb : b = r.branch m
      · rw [hb,← Route.index,show m+1 = 49-k by omega,show m.succ = 49-k by omega]
        exact .inl (ih (by omega))
      have he : b = !r.branch m := by cases b <;> cases ht : r.branch m <;> simp [ht] at hb ⊢
      rw [he]
      exact (hc.1 m hm).imp_right (fun ⟨t,ht,e,_⟩ => ⟨t,ht,e,Fin.zero_le _⟩)
  intro j hj
  simpa only [Nat.sub_sub_self hj] using h (49-j) (by omega)

theorem one_path (t : Route) (hl : l ≤ 49) (hk : known {t} l i) : t.index l = i := by
  by_cases he : onPath {t} l i
  · obtain ⟨r,hr,e⟩ := he
    exact (show r = t from hr) ▸ e
  have hu : l ≤ 48 := by
    by_contra! hn
    have : l = 49 := by omega
    subst l
    exact he hk
  have hs : ({t} : Set Route) = Set.range (fun _ : Fin 1 => t) := by simp
  obtain ⟨_,_,_,_,_,_,a,b,hab,_⟩ := combined _ hs ⟨l,hu,i,hk,he⟩
  exact (hab (Subsingleton.elim a b)).elim

theorem child_inj (r : Route) (l : ℕ) : Function.Injective (child l (r.index l)) := by
  have h : child l (r.index l) true ≠ child l (r.index l) false := by
    by_cases hl : l < 10
    · simp [child,hl]
    have ha := child_ring (Nat.le_of_not_lt hl) (index_lt r l)
    rw [ha.2,ha.1]
    have hn := combRing.addM_kX_ne l 1 (by decide) (by decide) (index_lt r l)
    rwa [GateC.PrimeRing3.one_mulM,Nat.mod_eq_of_lt (combRing.X_lt l)] at hn
  intro a b e
  cases a <;> cases b
  · rfl
  · exact (h e.symm).elim
  · exact (h e).elim
  · rfl

theorem sibling_ne (r : Route) (l : ℕ) : r.index (l+1) ≠ r.sibling l := by
  intro h
  have he : r.branch l = !r.branch l := child_inj r l h
  cases hh : r.branch l <;> simp [hh] at he

theorem depth_unique (a b : ℕ → Fin 7) (h : ∀ i ≤ 49, a i ≤ b i)
    (n : ℕ) (hn : n ≤ 49) :
    depthSum a n ≤ depthSum b n ∧
      (depthSum a n = depthSum b n → ∀ i, 49-n ≤ i → i ≤ 49 → a i = b i) := by
  induction n with
  | zero =>
    simp only [depthSum]
    refine ⟨h 49 le_rfl,?_⟩
    intro e i hi hj
    rw [show i = 49 by omega]
    exact Fin.ext e
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have hv : (a (48-n)).val ≤ (b (48-n)).val := h _ (by omega)
    simp only [depthSum]
    refine ⟨by omega,?_⟩
    intro he i hi hj
    by_cases ht : i = 48-n
    · rw [ht]; exact Fin.ext (by omega)
    · exact h₂ (by omega) i (by omega) hj

theorem covered_one (r t : Route) (hp : r.pos = t.pos)
    (hb : ∀ i, 49 ≤ i → r.branch i = t.branch i)
    (hd : ∀ i, 50 ≤ i → r.depth i = t.depth i) (hc : covered {t} r) : r = t := by
  have he (l : ℕ) (hl : l ≤ 49) : t.index l = r.index l := one_path t hl (covered_path hc l hl)
  have hroot : r.root = t.root := by
    have ht : t.root.toNat = r.root.toNat := he 0 (by decide)
    cases hh : t.root <;> cases hl : r.root <;> simp [hh,hl] at ht ⊢
  have hbranch : r.branch = t.branch := by
    funext i
    by_cases hi : i < 49
    · have h := he (i+1) hi
      rw [Route.index,Route.index,he i (by omega)] at h
      exact child_inj r i h.symm
    · exact hb i (by omega)
  have hle (i : ℕ) (hi : i ≤ 49) : r.depth i ≤ t.depth i := by
    by_cases h : i < 49
    · rcases hc.1 i h with hk | ⟨u,hu,_,hh⟩
      · have hf := one_path t h hk
        rw [he _ h] at hf
        exact (sibling_ne r i hf).elim
      · exact (show u = t from hu) ▸ hh
    · rw [show i = 49 by omega]
      obtain ⟨u,hu,_,hh⟩ := hc.2
      exact (show u = t from hu) ▸ hh
  have hdepth : r.depth = t.depth := by
    funext i
    by_cases hi : i ≤ 49
    · exact (depth_unique _ _ hle 49 le_rfl).2 (r.total.trans t.total.symm) i (by omega) hi
    · exact hd i (by omega)
  cases r; cases t
  simp only [Route.mk.injEq]
  exact ⟨hp,hroot,hbranch,hdepth⟩

theorem singleton_coverage (a b : Digest) : covL [a] b ↔ a = b := by
  refine ⟨fun hc => ?_,fun e => covL_self _ (by simp [e])⟩
  have hs : histAt [a] b.1 ⊆ {a.route} := by
    rintro r ⟨c,hc,rfl⟩
    obtain rfl := List.mem_singleton.mp hc
    rfl
  have hp : b.1 = a.1 := by
    obtain ⟨_,⟨c,h,_⟩,_⟩ := hc.2
    have hy : (b.1,c) = a := List.mem_singleton.mp h
    have hz := congrArg Prod.fst hy
    exact hz
  have he : b.route = a.route := by
    refine covered_one _ _ hp ?_ ?_ (covered_mono hs hc)
    · intro i hi
      simp [Digest.route,Route.ofRank,Nat.not_lt.mpr hi]
    · intro i hi
      simp only [Digest.route,Route.ofRank]
      rw [List.getD_eq_default _ _ (by rw [(Route.blocks_spec _ _).1]; omega),
        List.getD_eq_default _ _ (by rw [(Route.blocks_spec _ _).1]; omega)]
  exact Prod.ext hp.symm (Route.ofRank_inj he).2.symm

/-- With one history entry there is precisely one covered rank at its position. -/
theorem one_probability (p : Pos) (c : Fin routes) :
    Pr[fun a => covL [(p,c)] (p,a) | ($ᵗ (Fin routes) : ProbComp (Fin routes))] =
      1 / (routes : ENNReal) := by
  classical
  simp only [singleton_coverage,Prod.mk.injEq,true_and]
  rw [probEvent_uniformSample, Fintype.card_fin]
  have ht : (Finset.univ.filter fun a => c = a) = {c} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_singleton, and_iff_right (Finset.mem_univ _),eq_comm]
  rw [ht,Finset.card_singleton,Nat.cast_one]

open GateC.Renewal
open S2795.Budgets.SignV (qE qE_div qE_add qE_mul qE_mono qE_one)

def rate (x : GateC.Renewal.Q) : ℚ := x.num / (x.den : ℚ)
def reset (wide : Bool) (u : ℤ) : Prop :=
  if wide then (u = 3 ∨ u = -3) ∨ (u = 4 ∨ u = -4) ∨ u = 6 ∨ u = -6 else u = 2 ∨ u = -2
def age (wide : Bool) (k : ℕ) : RealState := if wide then .rC4 k else .rC2 k
def targets (y : ℤ) := y = -1 ∨ y = 1

def hitCap (wide : Bool) (d : ℕ) : ℕ :=
  if d ≤ (if wide then 8 else 9) then 0 else (2^d + RING_M-1)/RING_M
def cost (wide : Bool) (d : ℕ) : ℚ := hitCap wide d / (2^d : ℕ)
def reserve (wide : Bool) : ℕ → ℚ
  | 0 => 1
  | d+1 => reserve wide d - (cost wide d + cost wide d)

theorem rate_mono {a b : GateC.Renewal.Q} (h : GateC.Renewal.Q.le a b) : rate a ≤ rate b := by
  rw [rate, rate,div_le_div_iff₀ (by exact_mod_cast a.den_pos) (by exact_mod_cast b.den_pos)]
  unfold GateC.Renewal.Q.le at h
  exact_mod_cast h

theorem age_bound (wide : Bool) : ∀ d < 39,
    0 ≤ reserve wide (d+1) ∧ 0 ≤ reserve wide d ∧
    cost wide d ≤ reserve wide d * rate (realHazard champHazardParams (age wide d)) := by
  cases wide <;> decide +kernel

theorem hit_cap {wide : Bool} {u y : ℤ} (hu : reset wide u) (hy : targets y)
    (d B : ℕ) (hB : B < 2^d) : geom.hitCount d u B y ≤ hitCap wide d := by
  unfold hitCap
  by_cases hd : d ≤ (if wide then 8 else 9)
  · rw [if_pos hd]
    cases wide
    · exact (geom.zero_cooldown_pm2_and_outer d hd u hu B hB y (by unfold targets at hy; omega)).le
    · have hh : y = -1 ∨ y = 0 ∨ y = 1 := by unfold targets at hy; omega
      rcases (show (u = 3 ∨ u = -3) ∨ (u = 4 ∨ u = -4) ∨ u = 6 ∨ u = -6 from hu) with h | h | h
      · exact (geom.zero_cooldown_pm3 d hd u h B hB y hh).le
      · exact (geom.zero_cooldown_pm4 d hd u h B hB y hh).le
      · exact (geom.zero_cooldown_pm6 d hd u h B hB y hh).le
  · rw [if_neg hd]; exact geom.exact_tail_bound ..

def atTarget (p : Pos) (r : Route) (l d : ℕ) (u y : ℤ) (a : Fin routes) : Prop :=
  advance l d u (Route.ofRank p a) r = y % (RING_M : ℤ)

def alive (p : Pos) (r : Route) (l d : ℕ) (u : ℤ) (a : Fin routes) : Prop :=
  ∀ j < d, ¬ (atTarget p r l j u (-1) a ∨ atTarget p r l j u 1 a)

local notation "ranks" => ($ᵗ (Fin routes) : ProbComp (Fin routes))

theorem raw_upper (p : Pos) (r : Route) {l d : ℕ} (hl : l+d ≤ 49)
    {u y : ℤ} {wide : Bool} (hu : reset wide u) (hy : targets y) :
    Pr[atTarget p r l d u y | ranks] ≤ qE (cost wide d) := by
  unfold atTarget
  rw [advance_probability p r l d hl,cost,qE_div _ (Nat.two_pow_pos _),
    Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (hit_cap hu hy _ _ (code (l+1) d r).isLt)) _

theorem survival (p : Pos) (r : Route) {l d : ℕ} (hl : l+d ≤ 49) (hd : d ≤ 39)
    {u : ℤ} {wide : Bool} (hu : reset wide u) :
    qE (reserve wide d) ≤ Pr[alive p r l d u | ranks] := by
  induction d with
  | zero =>
    rw [reserve, qE_one, show alive p r l 0 u = fun _ => True by funext; simp [alive]]
    simp
  | succ d ih =>
    have hc : 0 ≤ cost wide d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hn := (age_bound wide d hd).1
    have h : Pr[alive p r l d u | ranks] ≤ Pr[alive p r l (d+1) u | ranks] +
        qE (cost wide d + cost wide d) := by
      rw [qE_add hc hc]
      let bad := fun a => atTarget p r l d u (-1) a ∨ atTarget p r l d u 1 a
      refine le_trans ?_ ((probEvent_or_le ranks (alive p r l (d+1) u) bad).trans
        (add_le_add le_rfl ((probEvent_or_le ranks _ _).trans
        (add_le_add (raw_upper p r (by omega) hu (Or.inl rfl))
          (raw_upper p r (by omega) hu (Or.inr rfl))))))
      refine probEvent_mono fun a _ ha => ?_
      by_cases hb : bad a
      · exact .inr hb
      · refine .inl fun j hj => ?_
        by_cases he : j = d
        · exact he.symm ▸ hb
        · exact ha j (by omega)
    apply ENNReal.le_of_add_le_add_right (show qE (cost wide d + cost wide d) ≠ ∞ from
      ENNReal.ofReal_ne_top)
    rw [← qE_add hn (add_nonneg hc hc),reserve,sub_add_cancel]
    exact (ih (by omega) (by omega)).trans h

/-- Conditional upper bound as a product inequality. The target walk is
fixed. No independence between survival and the current hit is assumed. -/
theorem conditional_hit (p : Pos) (r : Route) {l d : ℕ} (hl : l+d ≤ 49) (hd : d < 39)
    {u y : ℤ} {wide : Bool} (hu : reset wide u) (hy : targets y) :
    Pr[fun a => alive p r l d u a ∧ atTarget p r l d u y a | ranks] ≤
      Pr[alive p r l d u | ranks] * qE (rate (realHazard champHazardParams (age wide d))) := by
  obtain ⟨_,hn,hc⟩ := age_bound wide d hd
  refine (probEvent_mono (fun _ _ h => h.2)).trans ((raw_upper p r hl hu hy).trans
    ((qE_mono hc).trans ?_))
  rw [qE_mul hn]
  exact mul_le_mul' (survival p r hl hd.le hu) le_rfl

theorem dom_hit (p : Pos) (r : Route) {l k s : ℕ} (hl : l+(k+s) ≤ 49) (hd : k+s < 39)
    {u y : ℤ} {wide : Bool} (hu : reset wide u) (hy : targets y)
    (state : DomState) (hdom : DomRel (age wide k) state) (hs : s < 5) :
    Pr[fun a => alive p r l (k+s) u a ∧ atTarget p r l (k+s) u y a | ranks] ≤
      Pr[alive p r l (k+s) u | ranks] * qE (rate (domHazardAt champHazardParams s state)) := by
  refine (conditional_hit p r hl hd hu hy).trans (mul_le_mul' le_rfl (qE_mono (rate_mono ?_)))
  rw [show age wide (k+s) = advReal s (age wide k) by cases wide <;> rfl]
  exact step_hazard_domination _ _ _ hdom _ hs

theorem advance_next (h r : Route) (l d : ℕ) (u : ℤ) :
    advance l (d+1) u h r = geom.stepU (advance l d u h r) (bits h (l+d)) (bits r (l+d)) := by
  rw [advance,GateA.PrimeRing.iterU]
  change geom.stepU (advance l d u h r) (pathBit h (l+1+d)) (pathBit r (l+1+d)) = _
  rw [show l+1+d = (l+d)+1 by omega,pathBit,pathBit]

theorem advance_add (h r : Route) (l j k : ℕ) (u : ℤ) :
    advance l (j+k) u h r = advance (l+j) k (advance l j u h r) h r := by
  induction k with
  | zero =>
    change advance l j u h r = advance l j u h r % (geom.M : ℤ)
    unfold advance
    rw [GateA.PrimeRing.iterU_closed, Int.emod_emod]
  | succ k ih =>
    rw [← Nat.add_assoc,advance_next,advance_next,ih,Nat.add_assoc]

/-- Any event determined by the discarded bits and depth ranks is independent
of the chosen window. This also covers a fixed prefix before a previous hit. -/
theorem independent_window (p : Pos) {n d : ℕ} (hl : n+d ≤ 50)
    (P : Fin routes → Prop) (Q : ℕ → Bool)
    (hp : ∀ a b, (splitRank p n d hl a).2 = (splitRank p n d hl b).2 → P a → P b) :
    Pr[fun a => Q (code n d (Route.ofRank p a)).val = true ∧ P a | ranks] =
      (((List.range (2^d)).filter Q).length : ENNReal) / 2^d * Pr[P | ranks] := by
  classical
  let E : Finset (Outside n d) :=
    (Finset.univ.filter P).image fun a => (splitRank p n d hl a).2
  have he (a : Fin routes) : (splitRank p n d hl a).2 ∈ E ↔ P a := by
    constructor
    · intro ha
      obtain ⟨b,hb,e⟩ := Finset.mem_image.mp ha
      exact hp b a e (Finset.mem_filter.mp hb).2
    · intro ha
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩
  have hc := count_window p hl Q E
  have hm := count_window p hl (fun _ => true) E
  simp only [he] at hc
  simp only [he, true_and, List.filter_true, List.length_range] at hm
  rw [probEvent_uniformSample,probEvent_uniformSample,hc,hm,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat, ← mul_div_assoc, ← mul_assoc,
    ENNReal.div_mul_cancel (by positivity) (by finiteness)]

theorem prefix_event (p : Pos) (r : Route) {l j k : ℕ} (hl : l+j+1+k ≤ 50)
    (u y : ℤ) (a b : Fin routes)
    (he : (splitRank p (l+j+1) k hl a).2 = (splitRank p (l+j+1) k hl b).2) :
    atTarget p r l j u y a → atTarget p r l j u y b := by
  have hv : a.val % 2^(l+j+1) = b.val % 2^(l+j+1) := congrArg (fun z => z.1.val) he
  have hw : window (l+1) j (Route.ofRank p a) = window (l+1) j (Route.ofRank p b) := by
    funext i
    have hi : l+1+i.val < l+j+1 := by omega
    have eq := congrArg (fun x : ℕ => x.testBit (l+1+i.val)) hv
    simp only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] at eq
    rw [window, window, pathBit_rank _ _ (by omega), pathBit_rank _ _ (by omega), eq]
  unfold atTarget advance
  rw [hw]
  exact id

/-- A second contact with either of ±1 needs at least ten further
steps. Before then the unreduced even difference cannot wrap to ±1. -/
theorem return_count {d B : ℕ} (hd : 0 < d) (hb : B < 2^d) {x y : ℤ}
    (hx : targets x) (hy : targets y) : geom.hitCount d x B y ≤ hitCap false d := by
  by_cases hk : d ≤ 9
  · rw [show hitCap false d = 0 by simp [hitCap,hk]]
    apply le_of_eq
    rw [GateA.PrimeRing.hitCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro A ha he
    have hA := List.mem_range.mp ha
    simp only [GateA.PrimeRing.hitPred,decide_eq_true_eq] at he
    change (_ : ℤ) % 2203 = 0 at he
    have hv : 2^d ≤ 512 := Nat.pow_le_pow_right (by decide) hk
    have hpow : (2:ℤ)^d = ((2^d : ℕ) : ℤ) := by push_cast; rfl
    rw [hpow] at he
    have hpar : 2^d = 2*2^(d-1) := by rw [← pow_succ',Nat.sub_add_cancel hd]
    rcases hx with rfl | rfl <;> simp only [mul_neg,mul_one] at he <;> unfold targets at hy <;> omega
  · rw [show hitCap false d = (2^d + RING_M - 1) / RING_M by simp [hitCap,hk]]
    exact geom.exact_tail_bound ..

theorem two_hits (p : Pos) (r : Route) {l j k : ℕ} (hl : l+(j+k) ≤ 49) (hk : 0 < k)
    {u x y : ℤ} {wide : Bool} (hu : reset wide u) (hx : targets x) (hy : targets y) :
    Pr[fun a => atTarget p r l (j+k) u y a ∧ atTarget p r l j u x a | ranks] ≤
      qE (cost false k) * qE (cost wide j) := by
  have hl' : l+j+1+k ≤ 50 := by omega
  let B := code (l+j+1) k r
  let Q := geom.hitPred k x B.val y
  have ha := independent_window p hl' (atTarget p r l j u x) Q (prefix_event p r hl' u x)
  refine le_trans ?_ (ha.le.trans (mul_le_mul' ?_ (raw_upper p r (by omega) hu hx)))
  · refine probEvent_mono fun a _ h => ⟨?_,h.2⟩
    have h1 := h.1
    have h2 := h.2
    unfold atTarget at h1 h2
    rw [advance_add,h2,advance_mod,advance_hit] at h1
    exact h1
  · rw [cost, qE_div _ (Nat.two_pow_pos _),Nat.cast_pow,Nat.cast_ofNat]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (return_count hk B.isLt hx hy)) _

def lost (wide : Bool) (d : ℕ) : ℕ → ℚ
  | 0 => 0
  | j+1 => lost wide d j +
    (cost false (d-j)*cost wide j + cost false (d-j)*cost wide j)

def floorRate (d : ℕ) : ℚ := ((2^d / RING_M : ℕ) : ℚ) / (2^d : ℕ)

theorem far_numeric (wide : Bool) : ∀ d < 39, 15 ≤ d →
    rate champHazardParams.hLoFAR + lost wide d d ≤ floorRate d := by
  cases wide <;> decide +kernel

theorem cost_nn (wide : Bool) (d : ℕ) : 0 ≤ cost wide d :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem lost_nn (wide : Bool) (d j : ℕ) : 0 ≤ lost wide d j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have h := mul_nonneg (cost_nn false (d-j)) (cost_nn wide j)
    exact add_nonneg ih (add_nonneg h h)

theorem lost_bound (p : Pos) (r : Route) {l d : ℕ} (hl : l+d ≤ 49)
    {u y : ℤ} {wide : Bool} (hu : reset wide u) (hy : targets y) :
    ∀ j ≤ d, Pr[fun a => atTarget p r l d u y a ∧ ¬ alive p r l j u a | ranks] ≤
      qE (lost wide d j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [alive,lost,qE]
  | succ j ih =>
    intro hj
    let A := atTarget p r l d u y
    let F := fun x => fun a => A a ∧ atTarget p r l j u x a
    let G := fun a => A a ∧ ¬ alive p r l j u a
    have h (x : ℤ) (hx : targets x) : Pr[F x | ranks] ≤
        qE (cost false (d-j)) * qE (cost wide j) := by
      have h1 := two_hits p r (l := l) (j := j) (k := d-j) (by omega) (by omega) hu hx hy
      rw [Nat.add_sub_of_le (by omega : j ≤ d)] at h1
      exact h1
    have hc := mul_nonneg (cost_nn false (d-j)) (cost_nn wide j)
    rw [lost,qE_add (lost_nn ..) (add_nonneg hc hc),qE_add hc hc,qE_mul (cost_nn ..)]
    refine le_trans ?_ ((probEvent_or_le ranks G (fun a => F (-1) a ∨ F 1 a)).trans
      (add_le_add (ih (by omega)) ((probEvent_or_le ranks _ _).trans
        (add_le_add (h _ (Or.inl rfl)) (h _ (Or.inr rfl))))))
    refine probEvent_mono fun a _ ha => ?_
    by_cases hs : alive p r l j u a
    · have hf : atTarget p r l j u (-1) a ∨ atTarget p r l j u 1 a := by
        by_contra hno
        exact ha.2 fun i hi => by
          by_cases he : i = j
          · subst i; exact hno
          · exact hs i (by omega)
      exact .inr (hf.imp (fun h => ⟨ha.1,h⟩) (fun h => ⟨ha.1,h⟩))
    · exact .inl ⟨ha.1,hs⟩

/-- Lower half of the two-sided far-state estimate, pointwise in the
target route. Pairwise hit bounds suffice to discount all earlier contacts. -/
theorem far_lower (p : Pos) (r : Route) {l d : ℕ} (hl : l+d ≤ 49)
    (hd : 15 ≤ d) (hD : d < 39) {u y : ℤ} {wide : Bool}
    (hu : reset wide u) (hy : targets y) :
    Pr[alive p r l d u | ranks] * qE (rate champHazardParams.hLoFAR) ≤
      Pr[fun a => alive p r l d u a ∧ atTarget p r l d u y a | ranks] := by
  refine (mul_le_mul' probEvent_le_one le_rfl).trans ?_
  rw [one_mul]
  apply ENNReal.le_of_add_le_add_right (show qE (lost wide d d) ≠ ∞ from ENNReal.ofReal_ne_top)
  rw [← qE_add (by decide +kernel) (lost_nn ..)]
  have ha : qE (floorRate d) ≤ Pr[atTarget p r l d u y | ranks] := by
    rw [floorRate, qE_div _ (Nat.two_pow_pos _),Nat.cast_pow,Nat.cast_ofNat]
    exact (walk_sandwich p r l d hl u y).1
  refine ((qE_mono (far_numeric wide d hD hd)).trans ha).trans ?_
  let E := fun a => alive p r l d u a ∧ atTarget p r l d u y a
  let F := fun a => atTarget p r l d u y a ∧ ¬ alive p r l d u a
  refine le_trans ?_ ((probEvent_or_le ranks E F).trans
    (add_le_add le_rfl (lost_bound p r hl hu hy d le_rfl)))
  exact probEvent_mono fun a _ h => by
    by_cases he : alive p r l d u a
    · exact .inl ⟨he,h⟩
    · exact .inr ⟨h,he⟩

theorem positive_survival (p : Pos) (r : Route) {l d : ℕ} (hl : l+d ≤ 49)
    (hd : d < 39) {u : ℤ} {wide : Bool} (hu : reset wide u) :
    0 < Pr[alive p r l d u | ranks] := by
  have ht : ∀ b : Bool, ∀ i < 39, 0 < reserve b i := by decide +kernel
  refine lt_of_lt_of_le ?_ (survival p r hl hd.le hu)
  rw [qE,ENNReal.ofReal_pos]
  exact_mod_cast ht wide d hd

theorem exact_ratio (A H : Fin routes → Prop) (ha : 0 < Pr[A | ranks]) :
    ∃ z : GateC.Renewal.Q, 0 ≤ rate z ∧ Pr[A | ranks] * qE (rate z) = Pr[H | ranks] := by
  classical
  let a := (Finset.univ.filter A).card
  let b := (Finset.univ.filter H).card
  have hp : 0 < a := by
    by_contra! hn
    have he : (Finset.univ.filter A).card = 0 := Nat.eq_zero_of_le_zero hn
    rw [probEvent_uniformSample,he,Nat.cast_zero,ENNReal.zero_div] at ha
    exact lt_irrefl _ ha
  refine ⟨GateC.Renewal.Q.mkQ (b : ℤ) a hp,?_,?_⟩
  · simp only [rate, GateC.Renewal.Q.mkQ, Int.cast_natCast]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp only [rate, GateC.Renewal.Q.mkQ, Int.cast_natCast]
  rw [qE_div _ hp,probEvent_uniformSample,probEvent_uniformSample,mul_comm,← mul_div_assoc,
    mul_comm _ (a : ENNReal), ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top _)]

theorem rate_le {a b : GateC.Renewal.Q} (hb : 0 ≤ rate b)
    (h : qE (rate a) ≤ qE (rate b)) : GateC.Renewal.Q.le a b := by
  have hh : rate a ≤ rate b := by
    have h' := (ENNReal.ofReal_le_ofReal_iff (p := (rate a : ℝ))
      (q := (rate b : ℝ)) (by exact_mod_cast hb)).mp h
    exact_mod_cast h'
  rw [rate,rate,div_le_div_iff₀ (by exact_mod_cast a.den_pos) (by exact_mod_cast b.den_pos)] at hh
  unfold GateC.Renewal.Q.le
  exact_mod_cast hh

/-- The rational that enters the renewal coupling is the actual VCVio
conditional probability for this target and this prefix length. -/
theorem far_sandwich (p : Pos) (r : Route) {l d : ℕ} (hl : l+d ≤ 49)
    (hd : 15 ≤ d) (hD : d < 39) {u y : ℤ} {wide : Bool}
    (hu : reset wide u) (hy : targets y) :
    ∃ z : GateC.Renewal.Q,
      Pr[alive p r l d u | ranks] * qE (rate z) =
        Pr[fun a => alive p r l d u a ∧ atTarget p r l d u y a | ranks] ∧
      GateC.Renewal.Q.le champHazardParams.hLoFAR z ∧
      GateC.Renewal.Q.le z champHazardParams.hFAR ∧
      GateC.Renewal.Q.le GateC.Renewal.Q.zero (GateC.Renewal.Q.sub z champHazardParams.hLoFAR) ∧
      GateC.Renewal.Q.le GateC.Renewal.Q.zero (GateC.Renewal.Q.sub champHazardParams.hFAR z) := by
  have hs := positive_survival p r hl hD hu
  have ht : Pr[alive p r l d u | ranks] ≠ ∞ := ne_of_lt (probEvent_le_one.trans_lt ENNReal.one_lt_top)
  obtain ⟨z,hz,he⟩ := exact_ratio _ (fun a => alive p r l d u a ∧ atTarget p r l d u y a) hs
  have hlo := far_lower p r hl hd hD hu hy
  have hhi := conditional_hit p r hl hD hu hy
  have hh : realHazard champHazardParams (age wide d) = champHazardParams.hFAR := by
    cases wide <;> simp only [age,Bool.false_eq_true,if_false,if_true,realHazard] <;>
      split_ifs <;> first | omega | rfl
  rw [← he,hh] at hhi
  rw [← he] at hlo
  have lo := rate_le hz ((ENNReal.mul_le_mul_iff_right hs.ne' ht).mp hlo)
  have hi := rate_le (by decide +kernel : 0 ≤ rate champHazardParams.hFAR)
    ((ENNReal.mul_le_mul_iff_right hs.ne' ht).mp hhi)
  have ok := sandwich_coupling_valid champHazardParams z lo hi
  exact ⟨z,he,lo,hi,ok.2.1,ok.2.2.1⟩

end ShrincsGolfCandidate.Match.Tapered.Closure

namespace ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1000000
attribute [local irreducible] known Route.blocks Route.unrank Route.ofRank
variable {S : Set Route} {r t : Route}

/-- The final coordinate belongs to the private terminal. Other coordinates
request an incoming sibling chain, possibly reconstructed by combinations. -/
def available (S : Set Route) (r : Route) (i : ℕ) (e : Fin 7) : Prop :=
  if i = 49 then ∃ h ∈ S, h.index 49 = r.index 49 ∧ e ≤ h.depth 49
  else known S (i+1) (r.sibling i) ∨ cut S i (r.sibling i) e

theorem available_down {i : ℕ} {e f : Fin 7} (he : e ≤ f) (hf : available S r i f) :
    available S r i e := by
  unfold available at *
  split at hf <;> simp only [*, if_true, if_false] at *
  · obtain ⟨h,hh,hi,hd⟩ := hf
    exact ⟨h,hh,hi,he.trans hd⟩
  · exact hf.imp_right fun ⟨h,hh,hi,hd⟩ => ⟨h,hh,hi,he.trans hd⟩

open Classical in
noncomputable def height (S : Set Route) (r : Route) (i : ℕ) : ℕ :=
  (Finset.univ.filter (available S r i)).sup fun e => e.val+1

theorem height_spec (S : Set Route) (r : Route) (i : ℕ) (e : Fin 7) :
    e.val < height S r i ↔ available S r i e := by
  classical
  unfold height
  rw [Nat.lt_iff_add_one_le,Finset.le_sup_iff (Nat.succ_pos _)]
  constructor
  · rintro ⟨f,hf,hle⟩
    exact available_down (Nat.le_of_succ_le_succ hle) (Finset.mem_filter.mp hf).2
  · exact fun h => ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,le_rfl⟩

theorem height_le (S : Set Route) (r : Route) (i : ℕ) : height S r i ≤ 7 :=
  Finset.sup_le fun e _ => e.isLt

theorem covered_iff : covered S r ↔ ∀ i < 50, available S r i (r.depth i) := by
  constructor
  · intro h i hi
    unfold available
    split
    · rename_i he
      subst i
      exact h.2
    · exact h.1 i (by omega)
  · intro h
    refine ⟨fun i hi => ?_,?_⟩
    · simpa only [available, if_neg hi.ne] using h i (by omega)
    · simpa only [available, if_true] using h 49 (by decide)

abbrev PathID := Fin (2^50)
instance : NeZero rankCount := ⟨by decide⟩
abbrev DepthID := Fin (rankCount^10)

def packChoices (p : PathID) (z : DepthID) : Fin routes :=
  ⟨p.val + 2^50 * z.val,by
    have ha := p.isLt
    have hb := Nat.mul_le_mul_left (2^50) z.isLt
    rw [Nat.mul_succ] at hb
    unfold routes
    omega⟩

def pathOf (p : Pos) (a : PathID) := Route.ofRank p (packChoices a 0)

theorem paths_same (p : Pos) (a : PathID) (z : DepthID) :
    (Route.ofRank p (packChoices a z)).branch = (pathOf p a).branch ∧
    (Route.ofRank p (packChoices a z)).root = (pathOf p a).root := by
  have ht (b : DepthID) (i : ℕ) (hi : i < 50) :
      (packChoices a b).val.testBit i = a.val.testBit i := by
    have h : (packChoices a b).val % 2^50 = a.val := by
      rw [packChoices,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]
    have hh := congrArg (fun n => n.testBit i) h
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] using hh
  unfold pathOf
  constructor
  · funext i
    simp only [Route.ofRank]
    by_cases h : i < 49
    · rw [ht _ _ (by omega), ht _ _ (by omega)]
    · simp [h]
  · simp only [Route.ofRank,ht z 0 (by decide),ht 0 0 (by decide)]

theorem index_same (hb : r.branch = t.branch) (hr : r.root = t.root) (l : ℕ) :
    r.index l = t.index l := by
  induction l with
  | zero => rw [Route.index,Route.index,hr]
  | succ l ih => rw [Route.index,Route.index,hb,ih]

theorem height_same (hb : r.branch = t.branch) (hr : r.root = t.root) :
    height S r = height S t := by
  funext i
  have he : available S r i = available S t i := by
    funext e
    simp only [available, Route.sibling, hb,index_same hb hr]
  classical
  have h : Finset.univ.filter (available S r i) = Finset.univ.filter (available S t i) := by
    exact Finset.filter_congr (fun e _ => by rw [he])
  unfold height
  rw [h]

def fit (H : ℕ → ℕ) (n z : ℕ) : Prop :=
  ∀ i < 5*n, ((Route.blocks n z).getD i 0).val < H i

theorem covered_fit (S : Set Route) (p : Pos) (a : PathID) (z : DepthID) :
    covered S (Route.ofRank p (packChoices a z)) ↔ fit (height S (pathOf p a)) 10 z.val := by
  obtain ⟨hb,hr⟩ := paths_same p a z
  rw [covered_iff,fit,← height_same hb hr]
  have hm : (packChoices a z).val / 2^50 = z.val := by
    rw [packChoices,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt a.isLt,zero_add]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [height_spec]
  have ht : (Route.ofRank p (packChoices a z)).depth i = (Route.blocks 10 z.val).getD i 0 := by
    simp only [Route.ofRank,hm]
  rw [ht]

/-- A five-dimensional cumulative count over the 1190 admissible words.
Zero denotes no disclosure, and height seven allows the entire chain. -/
def below (v : Fin 5 → ℕ) (c : Fin rankCount) : Prop :=
  ∀ j : Fin 5, ((Route.unrank c).getD j.val 0).val < v j
instance (v : Fin 5 → ℕ) (c : Fin rankCount) : Decidable (below v c) := by
  unfold below
  infer_instance

def cdf5 (v : Fin 5 → ℕ) := (Finset.univ.filter (below v)).card
def shift (H : ℕ → ℕ) (i : ℕ) := H (5+i)
def head5 (H : ℕ → ℕ) (i : Fin 5) := H i.val

def pathCount (H : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => cdf5 (head5 H) * pathCount (shift H) n

def radixSplit (n : ℕ) (z : Fin (rankCount^(n+1))) : Fin rankCount × Fin (rankCount^n) :=
  (⟨z.val%rankCount,Nat.mod_lt _ (by decide)⟩,
   ⟨z.val/rankCount,(Nat.div_lt_iff_lt_mul (by decide)).mpr (z.isLt.trans_eq (pow_succ _ _))⟩)

theorem radix_bijective (n : ℕ) : Function.Bijective (radixSplit n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,pow_succ']⟩
  intro a b e
  have hr : a.val%rankCount = b.val%rankCount := congrArg (fun x => x.1.val) e
  have hq : a.val/rankCount = b.val/rankCount := congrArg (fun x => x.2.val) e
  have h := Nat.mod_add_div a.val rankCount
  rw [hr,hq,Nat.mod_add_div] at h
  exact Fin.ext h.symm

theorem fit_step (H : ℕ → ℕ) (n : ℕ) (z : Fin (rankCount^(n+1))) :
    fit H (n+1) z.val ↔ below (head5 H) (radixSplit n z).1 ∧ fit (shift H) n (radixSplit n z).2.val := by
  let c := (radixSplit n z).1
  let xs := Route.unrank c
  let ys := Route.blocks n (z.val/rankCount)
  have hl : xs.length = 5 := (Route.unrank_spec c).1
  have he : Route.blocks (n+1) z.val = xs ++ ys := by rw [Route.blocks]; rfl
  unfold fit
  rw [he]
  constructor
  · intro h
    constructor
    · intro i
      have hc := h i.val (by omega)
      rw [List.getD_append _ _ _ _ (by omega)] at hc
      exact hc
    · intro i hi
      have hc := h (5+i) (by omega)
      rw [List.getD_append_right _ _ _ _ (by omega),hl,Nat.add_sub_cancel_left] at hc
      exact hc
  · rintro ⟨ha,hb⟩ i hi
    by_cases h : i < 5
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact ha ⟨i,h⟩
    · rw [List.getD_append_right _ _ _ _ (by omega),hl]
      have hc := hb (i-5) (by omega)
      rw [shift,Nat.add_sub_of_le (by omega : 5 ≤ i)] at hc
      exact hc

open Classical in
theorem count_fit (H : ℕ → ℕ) (n : ℕ) :
    (Finset.univ.filter fun z : Fin (rankCount^n) => fit H n z.val).card = pathCount H n := by
  induction n generalizing H with
  | zero =>
    rw [Finset.filter_true_of_mem (fun i _ => by intro j hj; omega), Finset.card_fin,
      pow_zero,pathCount]
  | succ n ih =>
    rw [pathCount, cdf5,← ih,← Finset.card_product]
    refine Finset.card_bij (fun z _ => radixSplit n z) ?_ (fun _ _ _ _ h => (radix_bijective n).1 h) ?_
    · intro z hz
      obtain ⟨h₁,h₂⟩ := (fit_step H n z).mp (Finset.mem_filter.mp hz).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂⟩⟩
    · intro w hw
      obtain ⟨z,rfl⟩ := (radix_bijective n).2 w
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hw
      exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fit_step H n z).mpr
        ⟨(Finset.mem_filter.mp h₁).2,(Finset.mem_filter.mp h₂).2⟩⟩,rfl⟩

/-- Exact 1/32-bit floor of the negative logarithm of the mass n/1190.
A zero cell has no mass and is omitted from finite bins. -/
def bin32 (n : ℕ) := Nat.log2 (rankCount^32 / n^32)

theorem cdf_le (v : Fin 5 → ℕ) : cdf5 v ≤ rankCount :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem bin32_spec {n : ℕ} (hn : 0 < n) (hu : n ≤ rankCount) :
    2^(bin32 n) * n^32 ≤ rankCount^32 ∧ rankCount^32 < 2^(bin32 n+1) * n^32 := by
  have hp : 0 < n^32 := Nat.pow_pos hn
  have h := (Nat.div_pos (Nat.pow_le_pow_left hu 32) hp).ne'
  exact ⟨(Nat.le_div_iff_mul_le hp).mp (Nat.log2_self_le h),
    (Nat.div_lt_iff_lt_mul hp).mp ((Nat.log2_lt h).mp (Nat.lt_succ_self _))⟩

def pathBin (H : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => bin32 (cdf5 (head5 H)) + pathBin (shift H) n

/-- The true fraction is at most the upper bin edge, with strictly
less than one bin of slack per nonzero five-coordinate factor. -/
theorem path_bin_spec (H : ℕ → ℕ) (n : ℕ) (hn : 0 < pathCount H n) (hn' : 0 < n) :
    2 ^ pathBin H n * (pathCount H n)^32 ≤ (rankCount^n)^32 ∧
    (rankCount^n)^32 < 2 ^ (pathBin H n+n) * (pathCount H n)^32 := by
  induction n generalizing H with
  | zero => omega
  | succ n ih =>
    rw [pathCount] at hn
    have hl := Nat.pos_of_mul_pos_right hn
    have hr := Nat.pos_of_mul_pos_left hn
    have a := bin32_spec hl (cdf_le _)
    cases n with
    | zero => simpa [pathBin,pathCount] using a
    | succ m =>
      have b := ih _ hr (Nat.succ_pos m)
      rw [pathBin,pathCount, pow_succ' rankCount, mul_pow, mul_pow,
        show ∀ x y : ℕ, x+y+((m+1)+1) = x+1+(y+(m+1)) by intros; omega,
        pow_add, pow_add 2 (_+1)]
      constructor
      · rw [mul_mul_mul_comm]
        exact Nat.mul_le_mul a.1 b.1
      · rw [mul_mul_mul_comm _ _ (cdf5 _ ^ 32)]
        exact Nat.mul_lt_mul_of_lt_of_lt a.2 b.2

theorem pack_bijective {m n k : ℕ} (f : Fin m × Fin n → Fin k)
    (hm : 0 < m) (hk : k = m*n) (hf : ∀ x, (f x).val = x.1.val + m*x.2.val) :
    Function.Bijective f := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,hk]⟩
  intro a b h
  have he := congrArg Fin.val h
  rw [hf,hf] at he
  have ht : a.1.val = b.1.val := by
    have he' := congrArg (· % m) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.1.isLt, Nat.mod_eq_of_lt b.1.isLt] at he'
    exact he'
  rw [ht] at he
  exact Prod.ext (Fin.ext ht) (Fin.ext (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel he)))

theorem choice_bijective : Function.Bijective (fun w : PathID × DepthID => packChoices w.1 w.2) :=
  pack_bijective _ (by decide) rfl (fun _ => rfl)

open Classical in
theorem count_path (sd : List Digest) (p : Pos) (a : PathID) :
    (Finset.univ.filter fun z : DepthID => covL sd (p,packChoices a z)).card =
      pathCount (height (histAt sd p) (pathOf p a)) 10 := by
  rw [← count_fit]
  exact congrArg Finset.card (Finset.filter_congr (fun z _ => covered_fit _ _ _ _))

/-- The true single-target coverage, before rounding and without an
additive combination term. Each inner count uses all ten 5D CDFs. -/
noncomputable def pathMass (sd : List Digest) (p : Pos) (a : PathID) : ℕ :=
  pathCount (height (histAt sd p) (pathOf p a)) 10

open Classical in
theorem coverage_count (sd : List Digest) (p : Pos) :
    (Finset.univ.filter fun x => covL sd (p,x)).card = ∑ a : PathID, pathMass sd p a := by
  let e : PathID × DepthID ≃ Fin routes := Equiv.ofBijective _ choice_bijective
  let f := fun x => if covL sd (p,x) then (1 : ℕ) else 0
  rw [Finset.card_filter, ← e.sum_comp f,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pathMass, ← count_path, Finset.card_filter]
  rfl

theorem coverage_probability (sd : List Digest) (p : Pos) :
    Pr[fun x => covL sd (p,x) | ($ᵗ (Fin routes) : ProbComp (Fin routes))] =
      ((∑ a : PathID, pathMass sd p a : ℕ) : ENNReal) / (routes : ENNReal) := by
  classical
  rw [probEvent_uniformSample,coverage_count,Fintype.card_fin]

/-- Evaluate the last block jointly. One bin represents 1/32 bit of
the geometric mean, hence the exponent 16 on a product of two counts. -/
def pairBin (x y : ℕ) := Nat.log2 (rankCount^32 / (x*y)^16)

theorem pair_bin_spec {x y : ℕ} (hx : x ≤ rankCount) (hy : y ≤ rankCount) (h : 0 < x*y) :
    2 ^ pairBin x y * (x*y)^16 ≤ rankCount^32 ∧
      rankCount^32 < 2 ^ (pairBin x y+1) * (x*y)^16 := by
  have hle : (x*y)^16 ≤ rankCount^32 := by
    have ht := Nat.pow_le_pow_left (Nat.mul_le_mul hx hy) 16
    rwa [← sq,← pow_mul] at ht
  have hp : 0 < (x*y)^16 := Nat.pow_pos h
  have hn := (Nat.div_pos hle hp).ne'
  exact ⟨(Nat.le_div_iff_mul_le hp).mp (Nat.log2_self_le hn),
    (Nat.div_lt_iff_lt_mul hp).mp ((Nat.log2_lt hn).mp (Nat.lt_succ_self _))⟩

/-- Both test ranks use the same complete history. This identity is
applied before averaging over histories. -/
theorem pair_probability (sd : List Digest) (p : Pos) :
    Pr[fun xy => covL sd (p,xy.1) ∧ covL sd (p,xy.2) |
      ($ᵗ (Fin routes × Fin routes) : ProbComp (Fin routes × Fin routes))] =
      ((∑ a : PathID, ∑ b : PathID, pathMass sd p a * pathMass sd p b : ℕ) : ENNReal) /
        ((routes : ENNReal)^2) := by
  classical
  rw [probEvent_uniformSample,Fintype.card_prod,Fintype.card_fin,← Finset.univ_product_univ,
    Finset.filter_product (fun a => covL sd (p,a)) (fun b => covL sd (p,b)), Finset.card_product, coverage_count]
  rw [Nat.cast_mul routes, sq, Finset.sum_mul_sum]

theorem shared_pair (histories : ProbComp (List Digest)) (p : Pos) :
    expectedValue histories (fun sd =>
      Pr[fun a => covL sd (p,a) | ($ᵗ (Fin routes) : ProbComp (Fin routes))] ^ 2) =
    expectedValue histories (fun sd =>
      Pr[fun xy => covL sd (p,xy.1) ∧ covL sd (p,xy.2) |
        ($ᵗ (Fin routes × Fin routes) : ProbComp (Fin routes × Fin routes))]) := by
  congr 1
  funext sd
  rw [pair_probability,coverage_probability, div_eq_mul_inv,mul_pow,← Finset.sum_mul_sum,Nat.cast_mul,
    div_eq_mul_inv, ENNReal.inv_pow, sq]

/-- The 46 low bits specify the root and the first 45 binary transitions. -/
abbrev Start9 := Fin (2^46)
abbrev End9 := Fin 16
def path9 (a : Start9) (b : End9) : PathID :=
  ⟨a.val + 2^46*b.val,by have := a.isLt; have := b.isLt; omega⟩

theorem path9_bijective : Function.Bijective (fun x : Start9 × End9 => path9 x.1 x.2) :=
  pack_bijective _ (by decide) (by decide) (fun _ => rfl)

theorem fixed9 (p : Pos) (a : Start9) (b : End9) {i : ℕ} (hi : i < 46) :
    pathBit (pathOf p (path9 a b)) i = bit (a.val.testBit i) := by
  rw [pathOf,pathBit_rank _ _ (by omega)]
  have hm : (packChoices (path9 a b) 0).val % 2^46 = a.val := by
    change (a.val + 2^46*b.val + 2^50*0) % 2^46 = a.val
    rw [mul_zero,add_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]
  have he := congrArg (fun n => n.testBit i) hm
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] at he
  rw [he]

theorem bit_inj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

theorem same9 (p : Pos) (a : Start9) (b c : End9) {i : ℕ} (hi : i ≤ 45) :
    (pathOf p (path9 a b)).index i = (pathOf p (path9 a c)).index i := by
  induction i with
  | zero =>
    have hr := (fixed9 p a b (i := 0) (by decide)).trans (fixed9 p a c (by decide)).symm
    rw [Route.index,Route.index,bit_inj hr]
  | succ i ih =>
    have he := (fixed9 p a b (i := i+1) (by omega)).trans (fixed9 p a c (by omega)).symm
    simp only [pathBit,bits] at he
    rw [Route.index,Route.index,ih (by omega),bit_inj he]

theorem height9 (S : Set Route) (p : Pos) (a : Start9) (b c : End9) {i : ℕ} (hi : i < 45) :
    height S (pathOf p (path9 a b)) i = height S (pathOf p (path9 a c)) i := by
  classical
  have he := (fixed9 p a b (i := i+1) (by omega)).trans (fixed9 p a c (by omega)).symm
  simp only [pathBit,bits] at he
  unfold height
  refine congrArg (fun s : Finset (Fin 7) => s.sup fun e => e.val+1) (Finset.filter_congr ?_)
  intro e _
  simp only [available,if_neg (show i ≠ 49 by omega),Route.sibling,same9 p a b c hi.le,bit_inj he]

theorem pathCount_ext {H G : ℕ → ℕ} (n : ℕ) (h : ∀ i < 5*n, H i = G i) :
    pathCount H n = pathCount G n := by
  induction n generalizing H G with
  | zero => rfl
  | succ n ih =>
    have hh : head5 H = head5 G := funext fun i => h _ (by omega)
    have ht : pathCount (shift H) n = pathCount (shift G) n := ih fun i hi => h _ (by omega)
    rw [pathCount,pathCount,hh,ht]

theorem peel_last (H : ℕ → ℕ) (n : ℕ) :
    pathCount H (n+1) = pathCount H n * cdf5 (fun i => H (5*n+i.val)) := by
  induction n generalizing H with
  | zero => simp [pathCount]; rfl
  | succ n ih =>
    have he : (fun i : Fin 5 => shift H (5*n+i.val)) = (fun i : Fin 5 => H (5*(n+1)+i.val)) := by
      funext i
      rw [shift, show 5+(5*n+i.val) = 5*(n+1)+i.val by omega]
    rw [pathCount,ih,he,← mul_assoc]
    rfl

noncomputable def caps9 (sd : List Digest) (p : Pos) (a : Start9) (b : End9) (i : Fin 5) :=
  height (histAt sd p) (pathOf p (path9 a b)) (45+i.val)

noncomputable def pre9 (sd : List Digest) (p : Pos) (a : Start9) :=
  pathCount (height (histAt sd p) (pathOf p (path9 a 0))) 9

theorem split9 (sd : List Digest) (p : Pos) (a : Start9) (b : End9) :
    pathMass sd p (path9 a b) = pre9 sd p a * cdf5 (caps9 sd p a b) := by
  unfold pathMass pre9
  rw [peel_last _ 9]
  exact congrArg (· * cdf5 (caps9 sd p a b))
    (pathCount_ext 9 fun i hi => height9 _ _ _ _ _ hi)

noncomputable def pairCount9 (sd : List Digest) (p : Pos) (a : Start9) (bc : End9 × End9) :=
  cdf5 (caps9 sd p a bc.1) * cdf5 (caps9 sd p a bc.2)

theorem pair_mass9 (sd : List Digest) (p : Pos) (a : Start9) (bc : End9 × End9) :
    pathMass sd p (path9 a bc.1) * pathMass sd p (path9 a bc.2) =
      pre9 sd p a ^ 2 * pairCount9 sd p a bc := by
  rw [split9,split9,pairCount9,sq,mul_mul_mul_comm]

/-- All 16 × 15 ordered off-diagonal pairs sharing the first 46 bits.
The input history stays fixed for both CDFs. -/
def off9 := Finset.univ.filter (fun bc : End9 × End9 => bc.1 ≠ bc.2)
theorem card_off9 : off9.card = 240 := by decide +kernel

noncomputable def pairCell9 (sd : List Digest) (p : Pos) (a : Start9) (bc : End9 × End9) :=
  pairBin (cdf5 (caps9 sd p a bc.1)) (cdf5 (caps9 sd p a bc.2))

noncomputable def H_la_pair (sd : List Digest) (p : Pos) (a : Start9) (k : ℕ) :=
  (off9.filter fun bc => 0 < pairCount9 sd p a bc ∧ pairCell9 sd p a bc = k).card

theorem cell9_upper (sd : List Digest) (p : Pos) (a : Start9) (bc : End9 × End9) :
    2^pairCell9 sd p a bc * (pairCount9 sd p a bc)^16 ≤ rankCount^32 := by
  by_cases h : 0 < pairCount9 sd p a bc
  · exact (pair_bin_spec (cdf_le _) (cdf_le _) h).1
  · simp [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt h)]

theorem cell9_lt (sd : List Digest) (p : Pos) (a : Start9) {bc : End9 × End9}
    (h : 0 < pairCount9 sd p a bc) : pairCell9 sd p a bc < 327 := by
  by_contra! hn
  have h1 : 2^327 ≤ 2^pairCell9 sd p a bc * (pairCount9 sd p a bc)^16 :=
    (Nat.pow_le_pow_right (by decide) hn).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos h))
  exact (by decide +kernel : rankCount^32 < 2^327).not_ge (h1.trans (cell9_upper ..))

/-- The last-block histogram includes every ordered pair of distinct endings
with positive coverage, without a sampling or a rare-event cutoff. -/
theorem hist9_exact (sd : List Digest) (p : Pos) (a : Start9) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range 327, H_la_pair sd p a k * f k =
      ∑ bc ∈ off9, if 0 < pairCount9 sd p a bc then f (pairCell9 sd p a bc) else 0 := by
  simp only [H_la_pair,Finset.card_filter,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun bc _ => ?_
  by_cases h : 0 < pairCount9 sd p a bc
  · simp [h,Finset.sum_ite_eq,cell9_lt sd p a h]
  · simp [h]

/-- A certified per-bin envelope can be applied after grouping. -/
theorem hist9_bound (sd : List Digest) (p : Pos) (a : Start9) (f : ℕ → ℕ)
    (hf : ∀ k < 327, ∀ m : ℕ, 2^k*m^16 ≤ rankCount^32 → m ≤ f k) :
    ∑ bc ∈ off9, pathMass sd p (path9 a bc.1) * pathMass sd p (path9 a bc.2) ≤
      pre9 sd p a ^ 2 * ∑ k ∈ Finset.range 327, H_la_pair sd p a k * f k := by
  rw [hist9_exact,Finset.mul_sum]
  refine Finset.sum_le_sum fun bc _ => ?_
  rw [pair_mass9]
  apply Nat.mul_le_mul_left
  split
  · rename_i h
    exact hf _ (cell9_lt sd p a h) _ (cell9_upper ..)
  · omega

/-- Integer upper endpoint of a bin. The cap prevents a zero exponent
from introducing an unbounded search. -/
def edge (cap den d k : ℕ) : ℕ :=
  ((Finset.range (cap+1)).filter (fun x => 2^k * x^d ≤ den)).sup id

theorem edge_upper {cap den d k x : ℕ} (hc : x ≤ cap) (hx : 2^k * x^d ≤ den) :
    x ≤ edge cap den d k :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hc),hx⟩)

theorem edge_spec {cap den d k : ℕ} (hd : 0 < d) :
    2^k * edge cap den d k ^ d ≤ den ∧ edge cap den d k ≤ cap := by
  by_cases h : edge cap den d k = 0
  · simp [h, Nat.ne_of_gt hd]
  have hp := Nat.pos_of_ne_zero h
  have ⟨x,hx,h'⟩ := (Finset.le_sup_iff hp).mp (le_refl (edge cap den d k))
  have hh := Finset.mem_filter.mp hx
  exact ⟨(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h' d)).trans hh.2,
    h'.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hh.1))⟩

def pathEdge (k : ℕ) := edge (rankCount^10) ((rankCount^10)^32) 32 k

noncomputable def pathCell (sd : List Digest) (p : Pos) (a : PathID) :=
  pathBin (height (histAt sd p) (pathOf p a)) 10

theorem pathCount_le (H : ℕ → ℕ) (n : ℕ) : pathCount H n ≤ rankCount^n := by
  induction n generalizing H with
  | zero => simp [pathCount]
  | succ n ih =>
    rw [pathCount,pow_succ']
    exact Nat.mul_le_mul (cdf_le _) (ih _)

theorem pathCell_spec (sd : List Digest) (p : Pos) {a : PathID}
    (h : 0 < pathMass sd p a) :
    pathCell sd p a < 3270 ∧ pathMass sd p a ≤ pathEdge (pathCell sd p a) := by
  have he : 2^pathCell sd p a * pathMass sd p a ^ 32 ≤ (rankCount^10)^32 :=
    (path_bin_spec _ 10 h (by decide)).1
  refine ⟨?_,edge_upper (pathCount_le _ _) he⟩
  by_contra! hn
  have h1 : 2^3270 ≤ 2^pathCell sd p a * pathMass sd p a ^ 32 :=
    (Nat.pow_le_pow_right (by decide) hn).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos h))
  exact (by decide +kernel : (rankCount^10)^32 < 2^3270).not_ge (h1.trans he)

noncomputable def H_path (sd : List Digest) (p : Pos) (k : ℕ) :=
  (Finset.univ.filter fun a : PathID => 0 < pathMass sd p a ∧ pathCell sd p a = k).card

theorem hist_exact (sd : List Digest) (p : Pos) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range 3270, H_path sd p k * f k =
      ∑ a : PathID, if 0 < pathMass sd p a then f (pathCell sd p a) else 0 := by
  simp only [H_path,Finset.card_filter,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : 0 < pathMass sd p a
  · simp [h,Finset.sum_ite_eq,(pathCell_spec sd p h).1]
  · simp [h]

noncomputable def binSum (sd : List Digest) (p : Pos) (f : ℕ → ℕ) :=
  ∑ k ∈ Finset.range 3270, H_path sd p k * f (pathEdge k)

theorem hist_bound (sd : List Digest) (p : Pos) {f : ℕ → ℕ} (hf : Monotone f) (hz : f 0 = 0) :
    ∑ a : PathID, f (pathMass sd p a) ≤ binSum sd p f := by
  unfold binSum
  rw [hist_exact sd p (fun k => f (pathEdge k))]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h : 0 < pathMass sd p a
  · rw [if_pos h]
    exact hf (pathCell_spec sd p h).2
  · rw [if_neg h,Nat.eq_zero_of_le_zero (Nat.le_of_not_gt h),hz]

/-- Integer water filling at level t/d in units of depth choices.
d can include the normalization by the number of depth choices. -/
def light (d t n : ℕ) := min (d*n) t
def heavy (d t n : ℕ) := d*n - t
def diag (d t n : ℕ) := light d t n ^ 2

theorem water_split (d t n : ℕ) : heavy d t n + light d t n = d*n := by
  unfold light heavy
  omega

theorem heavy_mono (d t : ℕ) : Monotone (heavy d t) :=
  fun _ _ h => Nat.sub_le_sub_right (Nat.mul_le_mul_left d h) t

theorem diag_mono (d t : ℕ) : Monotone (diag d t) :=
  fun _ _ h => Nat.pow_le_pow_left (min_le_min (Nat.mul_le_mul_left d h) le_rfl) 2

noncomputable def avg (histories : ProbComp (List Digest)) (f : List Digest → ℕ) (den : ℕ) :=
  expectedValue histories fun sd => (f sd : ENNReal) / (den : ENNReal)

theorem avg_mono (histories : ProbComp (List Digest)) (den : ℕ) {f g : List Digest → ℕ}
    (h : ∀ sd, f sd ≤ g sd) : avg histories f den ≤ avg histories g den := by
  refine expectedValue_mono _ fun sd => ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (Nat.cast_le.mpr (h sd)) _

theorem path_average (histories : ProbComp (List Digest)) (p : Pos)
    (den : ℕ) {f : ℕ → ℕ} (hf : Monotone f) (hz : f 0 = 0) :
    avg histories (fun sd => ∑ a : PathID, f (pathMass sd p a)) den ≤
      avg histories (fun sd => binSum sd p f) den :=
  avg_mono _ _ fun sd => hist_bound sd p hf hz

/-- Apply the bin envelope to both parts of the fractional split. Histories
can have any joint distribution. The second sum is the diagonal term only. -/
theorem path_split_bound (histories : ProbComp (List Digest)) (p : Pos) (d t : ℕ) :
    avg histories (fun sd => ∑ a : PathID, heavy d t (pathMass sd p a)) (d*routes) ≤
      avg histories (fun sd => binSum sd p (heavy d t)) (d*routes) ∧
    avg histories (fun sd => ∑ a : PathID, diag d t (pathMass sd p a)) ((d*routes)^2) ≤
      avg histories (fun sd => binSum sd p (diag d t)) ((d*routes)^2) :=
  ⟨path_average _ _ _ (heavy_mono _ _) (by simp [heavy]),
    path_average _ _ _ (diag_mono _ _) (by simp [diag,light])⟩

theorem hist_probability (histories : ProbComp (List Digest)) (p : Pos) :
    expectedValue histories (fun sd =>
      Pr[fun x => covL sd (p,x) | ($ᵗ (Fin routes) : ProbComp (Fin routes))]) ≤
      avg histories (fun sd => binSum sd p id) routes := by
  simpa only [avg, id_eq, coverage_probability] using
    path_average histories p routes (f := id) monotone_id rfl

theorem split_total (sd : List Digest) (p : Pos) (d t : ℕ) :
    (∑ a : PathID, heavy d t (pathMass sd p a)) +
    (∑ a : PathID, light d t (pathMass sd p a)) =
      d * ∑ a : PathID, pathMass sd p a := by
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => water_split d t _

section
variable {A : Type} [Fintype A] [DecidableEq A]

def unequal (A : Type) [Fintype A] [DecidableEq A] :=
  Finset.univ.filter fun x : A × A => x.1 ≠ x.2

theorem split_sq (w : A → ℕ) :
    (∑ a : A, w a)^2 = (∑ a : A, (w a)^2) + ∑ x ∈ unequal A, w x.1 * w x.2 := by
  rw [sq, Finset.sum_mul_sum, unequal, Finset.sum_filter, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : (w a)^2 = ∑ b : A, if a = b then w a*w b else 0 := by simp [sq]
  rw [he,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a = b <;> simp [h]
end

noncomputable def partial9 (w : PathID → ℕ) (a : Start9) := ∑ b : End9, w (path9 a b)

noncomputable def latePair (w : PathID → ℕ) :=
  ∑ a : Start9, ∑ bc ∈ off9, w (path9 a bc.1) * w (path9 a bc.2)

noncomputable def earlyPair (w : PathID → ℕ) :=
  ∑ ac ∈ unequal Start9, partial9 w ac.1 * partial9 w ac.2

theorem expand9 (w : PathID → ℕ) :
    ∑ a : PathID, w a = ∑ a : Start9, ∑ b : End9, w (path9 a b) := by
  let e := Equiv.ofBijective _ path9_bijective
  rw [← e.sum_comp w,Fintype.sum_prod_type]
  rfl

theorem split_pairs (w : PathID → ℕ) :
    (∑ a : PathID, w a)^2 = (∑ a : PathID, (w a)^2) + latePair w + earlyPair w := by
  rw [expand9 w,expand9 (fun x => w x ^ 2),split_sq]
  unfold latePair earlyPair partial9
  refine congrArg₂ Nat.add ?_ rfl
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact split_sq (fun b => w (path9 a b))

def pairEdge (k : ℕ) := edge (rankCount^2) (rankCount^32) 16 k

theorem pairEdge_le (sd : List Digest) (p : Pos) (a : Start9) (bc : End9 × End9) :
    pairCount9 sd p a bc ≤ pairEdge (pairCell9 sd p a bc) :=
  edge_upper (by rw [sq]; exact Nat.mul_le_mul (cdf_le _) (cdf_le _)) (cell9_upper ..)

theorem clipped_prod (d t x y : ℕ) :
    light d t x * light d t y ≤ min (d^2 * (x*y)) (t^2) := by
  rw [sq,sq,mul_mul_mul_comm d d]
  exact le_min (Nat.mul_le_mul (min_le_left _ _) (min_le_left _ _))
    (Nat.mul_le_mul (min_le_right _ _) (min_le_right _ _))

noncomputable def clipped (sd : List Digest) (p : Pos) (d t : ℕ) (a : PathID) :=
  light d t (pathMass sd p a)

noncomputable def clippedBins (sd : List Digest) (p : Pos) (d t : ℕ) :=
  ∑ a : Start9, ∑ k ∈ Finset.range 327,
    H_la_pair sd p a k * min (d^2 * (pre9 sd p a ^ 2 * pairEdge k)) (t^2)

/-- The light part is capped on both paths before summing. In particular
a zero cell gives no contribution, even if the other path is covered. -/
theorem latePair_bound (sd : List Digest) (p : Pos) (d t : ℕ) :
    latePair (clipped sd p d t) ≤ clippedBins sd p d t := by
  refine Finset.sum_le_sum fun a _ => ?_
  rw [hist9_exact sd p a (fun k => min (d^2 * (pre9 sd p a ^ 2 * pairEdge k)) (t^2))]
  refine Finset.sum_le_sum fun bc _ => ?_
  refine (clipped_prod d t _ _).trans ?_
  rw [pair_mass9]
  by_cases h : 0 < pairCount9 sd p a bc
  · rw [if_pos h]
    exact min_le_min (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pairEdge_le ..))) le_rfl
  · rw [if_neg h,Nat.eq_zero_of_le_zero (Nat.le_of_not_gt h)]
    simp

theorem light_second (sd : List Digest) (p : Pos) (d t : ℕ) :
    (∑ a : PathID, clipped sd p d t a)^2 ≤
      binSum sd p (diag d t) + clippedBins sd p d t + earlyPair (clipped sd p d t) := by
  rw [split_pairs]
  exact Nat.add_le_add_right (Nat.add_le_add
    (hist_bound sd p (diag_mono d t) (by simp [diag,light])) (latePair_bound sd p d t)) _

theorem light_second_average (histories : ProbComp (List Digest)) (p : Pos) (d t : ℕ) :
    avg histories (fun sd => (∑ a : PathID, clipped sd p d t a)^2) ((d*routes)^2) ≤
      avg histories (fun sd => binSum sd p (diag d t) + clippedBins sd p d t +
        earlyPair (clipped sd p d t)) ((d*routes)^2) :=
  avg_mono _ _ fun sd => light_second sd p d t

theorem depart (h r : Route) (i : ℕ) (ht : h.index i = r.index i)
    (hn : h.branch i ≠ r.branch i) :
    ∃ u : ℤ, (u = 2 ∨ u = -2) ∧ delta h r (i+1) = u % (RING_M : ℤ) := by
  rw [delta_step,(delta_zero h r i).mpr ht]
  cases a : h.branch i <;> cases b : r.branch i
  · exact (hn (a.trans b.symm)).elim
  · exact ⟨-2,Or.inr rfl,by rw [bits,bits,a,b]; decide +kernel⟩
  · exact ⟨2,Or.inl rfl,by rw [bits,bits,a,b]; decide +kernel⟩
  · exact (hn (a.trans b.symm)).elim

theorem separated (h r : Route) (i j : ℕ) (ht : h.index i = r.index i)
    (hn : h.branch i ≠ r.branch i) (hl : i < j) (hu : j ≤ i+10) :
    h.index j ≠ r.index j ∧
    delta h r j ≠ GateA.PrimeRing.pJoin (bits r j) % (RING_M : ℤ) := by
  obtain ⟨u,hp,he⟩ := depart h r i ht hn
  have hd := cooldown h r (i+1) (j-(i+1)) (by omega) u hp he
  rw [show i+1+(j-(i+1)) = j by omega] at hd
  constructor
  · exact fun hh => hd 0 (by simp) (by rw [Int.zero_emod]; exact (delta_zero h r j).mpr hh)
  · apply hd
    unfold GateA.PrimeRing.pJoin
    split <;> simp

/-- A split at step i cannot rejoin in any of the next eleven steps.
The eleventh step also uses the exclusion of the incoming join offset. -/
theorem no_rejoin (h r : Route) (i j : ℕ) (ht : h.index i = r.index i)
    (hn : h.branch i ≠ r.branch i) (hl : i < j) (hu : j ≤ i+11) :
    h.index j ≠ r.index j := by
  by_cases hb : j ≤ i+10
  · exact (separated h r i j ht hn hl hb).1
  rw [show j = i+10+1 by omega]
  obtain ⟨ha,hd⟩ := separated h r i (i+10) ht hn (by omega) le_rfl
  exact fun he => hd (rejoin h r _ ha he).1

theorem same_between (h r : Route) (i j : ℕ) (ht : h.index i = r.index i)
    (he : h.index j = r.index j) (hu : j ≤ i+11) :
    ∀ l, i ≤ l → l ≤ j → h.index l = r.index l := by
  intro l hi hl
  induction l,hi using Nat.le_induction with
  | base => exact ht
  | succ l hi ih =>
    have hc := ih (by omega)
    have hb : h.branch l = r.branch l := by
      by_contra hn
      exact no_rejoin h r l j hc hn hl (by omega) he
    rw [Route.index,Route.index,hc,hb]

theorem same_branches (h r : Route) (i j : ℕ) (ht : h.index i = r.index i)
    (he : h.index j = r.index j) (hu : j ≤ i+11) :
    ∀ l, i ≤ l → l < j → h.branch l = r.branch l := by
  intro l hl hj
  by_contra hn
  exact no_rejoin h r l j (same_between h r i j ht he hu l hl hj.le) hn hj (by omega) he

/-- State of the two test paths at a block boundary. A tie inside the
block counts even when both paths leave the common position before the end. -/
inductive PairState
  | PT | PC1 | PC2 | PA
  deriving DecidableEq

open PairState

def tied (h r : Route) (l w : ℕ) := ∃ i, i ≤ l ∧ l ≤ i+w ∧ h.index i = r.index i

open Classical in
noncomputable def phase (h r : Route) (l : ℕ) : PairState :=
  if h.index l = r.index l then PT else
  if tied h r l 5 then PC1 else if tied h r l 10 then PC2 else PA

theorem phase_PT (h r : Route) (l : ℕ) : phase h r l = PT ↔ h.index l = r.index l := by
  unfold phase
  split_ifs <;> simp_all

theorem phase_PC1 (h r : Route) (l : ℕ) :
    phase h r l = PC1 ↔ h.index l ≠ r.index l ∧ tied h r l 5 := by
  unfold phase
  split_ifs <;> simp_all

theorem phase_PC2 (h r : Route) (l : ℕ) :
    phase h r l = PC2 ↔ h.index l ≠ r.index l ∧ ¬tied h r l 5 ∧ tied h r l 10 := by
  unfold phase
  split_ifs <;> simp_all

theorem phase_PA (h r : Route) (l : ℕ) :
    phase h r l = PA ↔ h.index l ≠ r.index l ∧ ¬tied h r l 5 ∧ ¬tied h r l 10 := by
  unfold phase
  split_ifs <;> simp_all

theorem together_next (h r : Route) (l : ℕ) (ht : phase h r l = PT) :
    phase h r (l+5) = PT ∨ phase h r (l+5) = PC1 := by
  by_cases hh : h.index (l+5) = r.index (l+5)
  · exact Or.inl ((phase_PT ..).mpr hh)
  · exact Or.inr ((phase_PC1 ..).mpr ⟨hh,l,by omega,le_rfl,(phase_PT ..).mp ht⟩)

theorem cold_block (h r : Route) (l : ℕ) (ht : phase h r l = PC1) :
    ∀ j, l ≤ j → j ≤ l+6 → h.index j ≠ r.index j := by
  obtain ⟨hn,i,hi,hw,he⟩ := (phase_PC1 ..).mp ht
  exact fun j hj hu hh => hn (same_between h r i j he hh (by omega) l hi hj)

theorem cold_next (h r : Route) (l : ℕ) (ht : phase h r l = PC1) :
    phase h r (l+5) = PC2 := by
  have hc := cold_block h r l ht
  obtain ⟨_,i,hi,hw,he⟩ := (phase_PC1 ..).mp ht
  refine (phase_PC2 ..).mpr ⟨hc _ (by omega) (by omega),?_,i,by omega,by omega,he⟩
  rintro ⟨j,hj,hj',hh⟩
  exact hc j (by omega) (by omega) hh

theorem second_cold (h r : Route) (l : ℕ) (ht : phase h r l = PC2) :
    h.index (l+1) ≠ r.index (l+1) := by
  obtain ⟨hn,_,i,hi,hw,he⟩ := (phase_PC2 ..).mp ht
  exact fun hh => hn (same_between h r i _ he hh (by omega) l hi (by omega))

def touches (h r : Route) (l : ℕ) := ∃ j, l < j ∧ j ≤ l+5 ∧ h.index j = r.index j

theorem far_next (h r : Route) (l : ℕ) (ht : phase h r l = PC2 ∨ phase h r l = PA)
    (hn : ¬ touches h r l) : phase h r (l+5) = PA := by
  have hb : ¬tied h r l 5 := ht.elim (fun h' => ((phase_PC2 ..).mp h').2.1)
    (fun h' => ((phase_PA ..).mp h').2.1)
  have ha : ¬tied h r (l+5) 10 := by
    rintro ⟨i,hi,hw,he⟩
    by_cases hc : i ≤ l
    · exact hb ⟨i,hc,by omega,he⟩
    · exact hn ⟨i,by omega,hi,he⟩
  refine (phase_PA ..).mpr ⟨fun h' => hn ⟨l+5,by omega,le_rfl,h'⟩,?_,ha⟩
  rintro ⟨i,hi,hw,he⟩
  exact ha ⟨i,hi,by omega,he⟩

theorem merge_next (h r : Route) (l : ℕ) (ht : touches h r l) :
    phase h r (l+5) = PT ∨ phase h r (l+5) = PC1 := by
  by_cases he : h.index (l+5) = r.index (l+5)
  · exact Or.inl ((phase_PT ..).mpr he)
  obtain ⟨i,hi,hu,h'⟩ := ht
  exact Or.inr ((phase_PC1 ..).mpr ⟨he,i,hu,by omega,h'⟩)

theorem merge_detour (i j l : ℕ) (hi : i < RING_M)
    (he : i = combRing.addM j (combRing.X l)) : combRing.addM i (combRing.X l) ≠ j := by
  intro hj
  have hh := combRing.two_mul_X_ne_zero l
  change (2 * combRing.X l) % 2203 ≠ 0 at hh
  change (i + combRing.X l) % 2203 = j at hj
  change i = (j + combRing.X l) % 2203 at he
  change i < 2203 at hi
  omega

/-- If previously separated paths merge at the last transition in a block,
their two sibling disclosures use distinct addresses. -/
theorem merge_siblings (h r : Route) (l : ℕ)
    (hd : h.index l ≠ r.index l) (he : h.index (l+1) = r.index (l+1)) :
    h.sibling l ≠ r.sibling l := by
  by_cases hl : l < 10
  · have ht := congrArg (· / 2) he
    rw [Route.index,Route.index,prefix_parent hl,prefix_parent hl] at ht
    exact (hd ht).elim
  obtain ⟨ha,hb⟩ := child_ring (by omega : 10 ≤ l) (index_lt h l)
  obtain ⟨ra,rb⟩ := child_ring (by omega : 10 ≤ l) (index_lt r l)
  have hn := (rejoin h r l hd he).2
  rw [Route.index,Route.index] at he
  cases x : h.branch l <;> cases y : r.branch l <;>
    simp only [Route.sibling,x,y,Bool.not_true,Bool.not_false,ha,hb,ra,rb] at hn he ⊢
  · exact (hn rfl).elim
  · exact merge_detour _ _ _ (index_lt h l) he
  · exact Ne.symm (merge_detour _ _ _ (index_lt r l) he.symm)
  · exact (hn rfl).elim

theorem terminal9_inj (p : Pos) (a : Start9) :
    Function.Injective (fun b => (pathOf p (path9 a b)).index 49) := by
  intro b c he
  have hb := same_branches _ _ 45 49 (same9 p a b c le_rfl) he (by decide)
  have hd (v : End9) : (packChoices (path9 a v) 0).val / 2^46 = v.val := by
    change (a.val + 2^46*v.val + 2^50*0) / 2^46 = v.val
    rw [mul_zero,add_zero,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt a.isLt,zero_add]
  have hp : b.val % 2^4 = c.val % 2^4 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases hi : i < 4
    · have hg := hb (45+i) (by omega) (by omega)
      simp only [pathOf,Route.ofRank,decide_eq_true (by omega : 45+i < 49),Bool.true_and] at hg
      rw [decide_eq_true hi,Bool.true_and,Bool.true_and,← hd b,← hd c,Nat.testBit_div_two_pow,
        Nat.testBit_div_two_pow,show i+46 = 45+i+1 by omega,hg]
    · simp [hi]
  change b.val % 16 = c.val % 16 at hp
  rwa [Nat.mod_eq_of_lt b.isLt,Nat.mod_eq_of_lt c.isLt,←Fin.ext_iff] at hp

/-- A single signing path can reach at most one of the 16 terminals for
a fixed 46-bit prefix. In particular, the two terminal donor sets below
are disjoint even before any probabilistic relaxation. -/
theorem two_terminals (sd : List Digest) (p : Pos) (a : Start9) (bc : End9 × End9)
    (hu : bc ∈ off9) (h : 0 < pairCount9 sd p a bc) :
    ∃ x ∈ histAt sd p, ∃ y ∈ histAt sd p, x ≠ y ∧
      x.index 49 = (pathOf p (path9 a bc.1)).index 49 ∧
      y.index 49 = (pathOf p (path9 a bc.2)).index 49 := by
  have reach (b : End9) (hb : 0 < cdf5 (caps9 sd p a b)) :
      ∃ x ∈ histAt sd p, x.index 49 = (pathOf p (path9 a b)).index 49 := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hb
    have hc := (Finset.mem_filter.mp hz).2 (4 : Fin 5)
    have ht : (0 : Fin 7).val < height (histAt sd p) (pathOf p (path9 a b)) 49 :=
      (Nat.zero_le _).trans_lt hc
    have hh := (height_spec ..).mp ht
    rw [available,if_pos rfl] at hh
    obtain ⟨x,hx,he,_⟩ := hh
    exact ⟨x,hx,he⟩
  obtain ⟨x,hx,hx'⟩ := reach bc.1 (Nat.pos_of_mul_pos_right h)
  obtain ⟨y,hy,hy'⟩ := reach bc.2 (Nat.pos_of_mul_pos_left h)
  refine ⟨x,hx,y,hy,?_,hx',hy'⟩
  rintro rfl
  exact (Finset.mem_filter.mp hu).2 (terminal9_inj p a (hx'.symm.trans hy'))

local notation "rankDraw" => ($ᵗ (Fin routes) : ProbComp (Fin routes))

theorem end_code (h r : Route) {l d : ℕ} (ht : phase h r l = PT) (hd : d ≤ 11) :
    phase h r (l+d) = PT ↔ code (l+1) d h = code (l+1) d r := by
  have hi := (phase_PT ..).mp ht
  rw [phase_PT]
  have hw (t : Route) (i : Fin d) : window (l+1) d t i = bits t (l+i.val) := by
    rw [window,show l+1+i.val = l+i.val+1 by omega,pathBit]
  constructor
  · intro he
    have hb := same_branches h r l (l+d) hi he (by omega)
    have hh : window (l+1) d h = window (l+1) d r := by
      funext i
      rw [hw,hw,bits,bits,hb _ (by omega) (by omega)]
    exact Fin.ext (congrArg (GateA.PrimeRing.bitsVal d) hh)
  · intro he
    have hh := bits_inj d (a₁ := window (l+1) d h) (a₂ := window (l+1) d r) (congrArg Fin.val he)
    have hb : ∀ i, i < d → h.branch (l+i) = r.branch (l+i) := by
      intro i hi
      have ha := congrFun hh ⟨i,hi⟩
      rw [hw,hw] at ha
      exact bit_inj ha
    suffices ∀ j ≤ d, h.index (l+j) = r.index (l+j) from this _ le_rfl
    intro j hj
    induction j with
    | zero => exact hi
    | succ j ih =>
      rw [← Nat.add_assoc,Route.index,Route.index,ih (by omega),hb j hj]

theorem start_index (p : Pos) {l d : ℕ} (hl : l+1+d ≤ 50)
    (a b : Fin routes) (he : (splitRank p (l+1) d hl a).2 = (splitRank p (l+1) d hl b).2) :
    ∀ j ≤ l, (Route.ofRank p a).index j = (Route.ofRank p b).index j := by
  have hv : a.val % 2^(l+1) = b.val % 2^(l+1) := congrArg (fun z => z.1.val) he
  have hw (i : ℕ) (hi : i < l+1) : a.val.testBit i = b.val.testBit i := by
    have eq := congrArg (fun x : ℕ => x.testBit i) hv
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] using eq
  intro j hj
  induction j with
  | zero => simp only [Route.index,Route.ofRank,hw 0 (by omega)]
  | succ j ih =>
    rw [Route.index,Route.index,ih (by omega)]
    simp only [Route.ofRank,hw (j+1) (by omega)]

theorem code_one (n m : ℕ) (hm : m < n) :
    ((List.range n).filter fun x => decide (x = m)).length = 1 := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have he : ((List.range n).filter fun x => decide (x = m)).toFinset = {m} := by
    ext x
    simp only [List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,Finset.mem_singleton]
    exact ⟨And.right,fun h => ⟨h.symm ▸ hm,h⟩⟩
  rw [he,Finset.card_singleton]

theorem code_other (n m : ℕ) (hm : m < n) :
    ((List.range n).filter fun x => decide (x ≠ m)).length = n-1 := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have he : ((List.range n).filter fun x => decide (x ≠ m)).toFinset = (Finset.range n).erase m := by
    ext x
    simp [and_comm]
  rw [he,Finset.card_erase_of_mem (Finset.mem_range.mpr hm),Finset.card_range]

/-- The joining block can be exposed after conditioning on any event
outside its free bits, including a fixed depth word or prefix. -/
theorem stay_weight (p : Pos) (r : Route) {l d : ℕ} (hl : l+1+d ≤ 50) (hd : d ≤ 11)
    (P : Fin routes → Prop)
    (hp : ∀ a b, (splitRank p (l+1) d hl a).2 = (splitRank p (l+1) d hl b).2 → P a → P b) :
    Pr[fun a => phase (Route.ofRank p a) r (l+d) = PT ∧
      phase (Route.ofRank p a) r l = PT ∧ P a | rankDraw] =
    1 / 2^d * Pr[fun a => phase (Route.ofRank p a) r l = PT ∧ P a | rankDraw] := by
  let E := fun a => phase (Route.ofRank p a) r l = PT ∧ P a
  have he : ∀ a b, (splitRank p (l+1) d hl a).2 = (splitRank p (l+1) d hl b).2 → E a → E b := by
    intro a b hab h
    exact ⟨(phase_PT ..).mpr ((start_index p hl a b hab l le_rfl).symm.trans
      ((phase_PT ..).mp h.1)),hp _ _ hab h.2⟩
  have h := independent_window p hl E (fun x => decide (x = (code (l+1) d r).val)) he
  rw [code_one _ _ (code (l+1) d r).isLt,Nat.cast_one] at h
  refine Eq.trans ?_ h
  congr 1
  funext a
  apply propext
  simp only [E,decide_eq_true_eq,Fin.val_inj]
  by_cases ht : phase (Route.ofRank p a) r l = PT
  · rw [end_code _ _ ht hd]
  · simp [ht]

theorem split_weight (p : Pos) (r : Route) {l : ℕ} (hl : l+1+5 ≤ 50)
    (P : Fin routes → Prop)
    (hp : ∀ a b, (splitRank p (l+1) 5 hl a).2 = (splitRank p (l+1) 5 hl b).2 → P a → P b) :
    Pr[fun a => phase (Route.ofRank p a) r (l+5) = PC1 ∧
      phase (Route.ofRank p a) r l = PT ∧ P a | rankDraw] =
    31 / 2^5 * Pr[fun a => phase (Route.ofRank p a) r l = PT ∧ P a | rankDraw] := by
  let E := fun a => phase (Route.ofRank p a) r l = PT ∧ P a
  have he : ∀ a b, (splitRank p (l+1) 5 hl a).2 = (splitRank p (l+1) 5 hl b).2 → E a → E b := by
    intro a b hab h
    exact ⟨(phase_PT ..).mpr ((start_index p hl a b hab l le_rfl).symm.trans
      ((phase_PT ..).mp h.1)),hp _ _ hab h.2⟩
  have h := independent_window p hl E (fun x => decide (x ≠ (code (l+1) 5 r).val)) he
  rw [code_other _ _ (code (l+1) 5 r).isLt, show 2^5-1 = (31 : ℕ) by decide, Nat.cast_ofNat] at h
  refine Eq.trans ?_ h
  congr 1
  funext a
  apply propext
  simp only [E,decide_eq_true_eq,ne_eq,Fin.val_inj]
  by_cases ht : phase (Route.ofRank p a) r l = PT
  · rw [← end_code _ _ ht (by decide : 5 ≤ 11)]
    rcases together_next _ _ _ ht with ha | ha <;> simp [ha]
  · simp [ht]

theorem code_trunc (r : Route) (n d k : ℕ) :
    (code n (d+k) r).val / 2^k = (code n d r).val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',← Nat.div_div_eq_div_mul,← Nat.add_assoc,code_next]
    have hh := (pathBit r (n+(d+k))).isLt
    rw [show (2*(code n (d+k) r).val+(pathBit r (n+(d+k))).val) / 2 =
      (code n (d+k) r).val by omega,ih]

def meet (u : ℤ) (A B d : ℕ) :=
  geom.hitPred d u (B / 2^(5-d)) 0 (A / 2^(5-d))

theorem meet_iff (h r : Route) (l d : ℕ) (hd : d ≤ 5) (u : ℤ) (hu : delta h r l = u) :
    meet u (code (l+1) 5 h).val (code (l+1) 5 r).val d = true ↔
      h.index (l+d) = r.index (l+d) := by
  have hw (t : Route) : (code (l+1) 5 t).val / 2^(5-d) = (code (l+1) d t).val := by
    have e := congrArg (fun m => (code (l+1) m t).val / 2^(5-d)) (show 5 = d+(5-d) by omega)
    exact e.trans (code_trunc t (l+1) d (5-d))
  rw [meet,hw,hw,← advance_hit,← hu,advance_eq,Int.zero_emod,delta_zero]

def meetsBlock (u : ℤ) (A B : ℕ) :=
  (List.range 5).any fun i => meet u A B (i+1)

theorem touches_iff (h r : Route) (l : ℕ) (u : ℤ) (hu : delta h r l = u) :
    meetsBlock u (code (l+1) 5 h).val (code (l+1) 5 r).val = true ↔ touches h r l := by
  rw [meetsBlock,List.any_eq_true]
  constructor
  · rintro ⟨i,hi,he⟩
    have ht := List.mem_range.mp hi
    exact ⟨l+(i+1),by omega,by omega,(meet_iff h r l _ ht u hu).mp he⟩
  · rintro ⟨j,hj,hk,he⟩
    refine ⟨j-l-1,List.mem_range.mpr (by omega),(meet_iff h r l _ (by omega) u hu).mpr ?_⟩
    rwa [show l+(j-l-1+1) = j by omega]

/-- Exactly 32 columns per fixed reference word. The relative position at
the start is retained, so a collision need not have its marginal rate
conditional on the history. -/
def pairStep (s : PairState) (u : ℤ) (A B : ℕ) : PairState :=
  if meet u A B 5 then PT else
  if s = PT ∨ meetsBlock u A B then PC1 else if s = PC1 then PC2 else PA

theorem pairStep_eq (h r : Route) (l : ℕ) :
    phase h r (l+5) = pairStep (phase h r l) (delta h r l) (code (l+1) 5 h).val
      (code (l+1) 5 r).val := by
  have ht := touches_iff h r l _ rfl
  have hm := meet_iff h r l 5 le_rfl _ rfl
  unfold pairStep
  split
  · rename_i he
    exact (phase_PT ..).mpr (hm.mp he)
  · rename_i he
    have hn := mt (phase_PT h r (l+5)).mp (mt hm.mpr he)
    split
    · rename_i hc
      rcases hc with hc | hc
      · exact (together_next h r l hc).resolve_left hn
      · exact (merge_next h r l (ht.mp hc)).resolve_left hn
    · rename_i hc
      split
      · exact cold_next h r l (by assumption)
      · rename_i hs
        refine far_next h r l ?_ (fun hx => hc (.inr (ht.mpr hx)))
        have h0 : phase h r l ≠ PT := fun hx => hc (.inl hx)
        cases ha : phase h r l <;> simp_all

def blockCount (s t : PairState) (u : ℤ) (B : ℕ) : ℕ :=
  ((List.range 32).filter fun A => decide (pairStep s u A B = t)).length

theorem class_fixed (p : Pos) (r : Route) {l : ℕ} (hl : l+1+5 ≤ 50)
    (a b : Fin routes) (he : (splitRank p (l+1) 5 hl a).2 = (splitRank p (l+1) 5 hl b).2) :
    phase (Route.ofRank p a) r l = phase (Route.ofRank p b) r l ∧
    delta (Route.ofRank p a) r l = delta (Route.ofRank p b) r l := by
  have hi := start_index p hl a b he
  have ht (n : ℕ) : tied (Route.ofRank p a) r l n ↔ tied (Route.ofRank p b) r l n := by
    constructor
    · rintro ⟨i,hj,hw,hx⟩
      exact ⟨i,hj,hw,(hi i hj).symm.trans hx⟩
    · rintro ⟨i,hj,hw,hx⟩
      exact ⟨i,hj,hw,(hi i hj).trans hx⟩
  constructor
  · classical
    unfold phase
    exact if_congr (by rw [hi _ le_rfl]) rfl (if_congr (ht 5) rfl (if_congr (ht 10) rfl rfl))
  · rw [delta_pos,delta_pos,hi _ le_rfl]

def inClass (p : Pos) (r : Route) (l : ℕ) (s : PairState) (u : ℤ)
    (P : Fin routes → Prop) (a : Fin routes) :=
  phase (Route.ofRank p a) r l = s ∧ delta (Route.ofRank p a) r l = u ∧ P a

/-- A transition law for the real rank sampler, valid for arbitrary events
on bits outside this block. Zero-probability classes need no division. -/
theorem pair_transition (p : Pos) (r : Route) {l : ℕ} (hl : l+1+5 ≤ 50)
    (s t : PairState) (u : ℤ) (P : Fin routes → Prop)
    (hp : ∀ a b, (splitRank p (l+1) 5 hl a).2 = (splitRank p (l+1) 5 hl b).2 → P a → P b) :
    Pr[fun a => phase (Route.ofRank p a) r (l+5) = t ∧ inClass p r l s u P a | rankDraw] =
      (blockCount s t u (code (l+1) 5 r).val : ENNReal) / 2^5 *
      Pr[inClass p r l s u P | rankDraw] := by
  let Q := fun A => decide (pairStep s u A (code (l+1) 5 r).val = t)
  have hi := independent_window p hl (inClass p r l s u P) Q (by
    intro a b he ha
    obtain ⟨hs,hu⟩ := class_fixed p r hl a b he
    exact ⟨hs.symm.trans ha.1,hu.symm.trans ha.2.1,hp _ _ he ha.2.2⟩)
  refine Eq.trans ?_ hi
  congr 1
  funext a
  by_cases h : inClass p r l s u P a
  · simp only [Q,decide_eq_true_eq,pairStep_eq,h.1,h.2.1]
  · simp [h]

theorem prefix_height (p : Pos) {l : ℕ} (hl : l+1+5 ≤ 50)
    (a b : Fin routes) (he : (splitRank p (l+1) 5 hl a).2 = (splitRank p (l+1) 5 hl b).2)
    (i : ℕ) (hi : i < l) :
    height S (Route.ofRank p a) i = height S (Route.ofRank p b) i := by
  classical
  have hv : a.val % 2^(l+1) = b.val % 2^(l+1) := congrArg (fun z => z.1.val) he
  have hw := congrArg (fun x : ℕ => x.testBit (i+1)) hv
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : i+1 < l+1),Bool.true_and] at hw
  have hb : (Route.ofRank p a).branch i = (Route.ofRank p b).branch i := by
    simp only [Route.ofRank,hw]
  unfold height
  refine congrArg (fun s : Finset (Fin 7) => s.sup fun e => e.val+1) (Finset.filter_congr ?_)
  intro e _
  simp only [available,if_neg (by omega : i ≠ 49),Route.sibling,start_index p hl a b he i hi.le,hb]

/-- Both prefix masses are kept under exactly the same history. -/
def prefixEvent (sd : List Digest) (p : Pos) (r : Route) (b : ℕ) (P : ℕ → ℕ → Prop)
    (a : Fin routes) :=
  P (pathCount (height (histAt sd p) (Route.ofRank p a)) b)
    (pathCount (height (histAt sd p) r) b)

theorem pair_prefix (sd : List Digest) (p : Pos) (r : Route) (b : ℕ) (hb : b < 9)
    (s t : PairState) (u : ℤ) (P : ℕ → ℕ → Prop) :
    Pr[fun a => phase (Route.ofRank p a) r (5*b+5) = t ∧
      inClass p r (5*b) s u (prefixEvent sd p r b P) a | rankDraw] =
      (blockCount s t u (code (5*b+1) 5 r).val : ENNReal) / 2^5 *
      Pr[inClass p r (5*b) s u (prefixEvent sd p r b P) | rankDraw] := by
  refine pair_transition p r (by omega) s t u _ ?_
  intro a c he
  have hq : pathCount (height (histAt sd p) (Route.ofRank p a)) b =
      pathCount (height (histAt sd p) (Route.ofRank p c)) b :=
    pathCount_ext b (prefix_height p _ a c he)
  unfold prefixEvent
  rw [hq]
  exact id

end ShrincsGolfCandidate.Match.Tapered.Closure

namespace ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open S2795.Budgets.SignV (qE qE_div qE_add qE_mul qE_mono qE_one)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1000000
attribute [local irreducible] known Route.blocks Route.unrank Route.ofRank
variable {S : Set Route} {l v : ℕ}

def jump (l i : ℕ) := combRing.addM i (combRing.X l)
def prev (l i : ℕ) := combRing.subM i (combRing.X l)
def near (l i j : ℕ) := jump l i = j ∨ jump l j = i

theorem jump_lt (l i : ℕ) : jump l i < RING_M := combRing.addM_lt _ _
theorem prev_lt (l i : ℕ) : prev l i < RING_M := combRing.subM_lt _ _
theorem jump_prev (hv : v < RING_M) (l : ℕ) : jump l (prev l v) = v :=
  combRing.subM_addM_cancel hv _
theorem jump_inj {i j : ℕ} (hi : i < RING_M) (hj : j < RING_M) (h : jump l i = jump l j) :
    i = j := combRing.addM_right_cancel hi hj _ h

theorem twice_step (l v : ℕ) : jump (l+1) (jump (l+1) v) = jump l v := by
  unfold jump
  rw [combRing.addM_assoc,← combRing.two_mul_X_succ l]
  have h : combRing.addM (combRing.X (l+1)) (combRing.X (l+1)) =
      combRing.mulM 2 (combRing.X (l+1)) := by
    unfold GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
    congr 1
    omega
  rw [h]

theorem small_multiple_ne : ∀ l < 49, ∀ k < 13, 0 < k →
    (k * combRing.X (l+1)) % 2203 ≠ 0 := by
  decide +kernel

def move (l v k : ℕ) := combRing.addM v (combRing.mulM k (combRing.X (l+1)))

theorem move_ne (hl : l < 49) (hv : v < RING_M) (k : ℕ) (hk : k < 13) (hp : 0 < k) :
    move l v k ≠ v := by
  have hh := small_multiple_ne l hl k hk hp
  have hb := Nat.mod_lt (k * combRing.X (l+1)) (by decide : 0 < 2203)
  change v < 2203 at hv
  change (v + (k * combRing.X (l+1)) % 2203) % 2203 ≠ v
  omega

theorem move_succ (l v k : ℕ) : jump (l+1) (move l v k) = move l v (k+1) := by
  rw [jump,move,move,combRing.addM_assoc,← combRing.addM_mulM_X]
  rw [combRing.one_mulM,Nat.mod_eq_of_lt (combRing.X_lt _)]

theorem move_zero (l : ℕ) (hv : v < RING_M) : move l v 0 = v := by
  simp only [move,GateC.PrimeRing3.addM,GateC.PrimeRing3.mulM,zero_mul,Nat.zero_mod,add_zero]
  exact Nat.mod_eq_of_lt hv

theorem near_skip (hl : l < 49) (hv : v < RING_M) (k : ℕ) (hk : k < 4) (hp : 0 < k) :
    ¬ near (l+1) v (move l v (k+1)) := by
  rintro (h | h)
  · rw [← move_succ] at h
    exact move_ne hl hv k (by omega) hp (jump_inj hv (combRing.addM_lt _ _) h).symm
  · rw [move_succ] at h
    exact move_ne hl hv (k+1+1) (by omega) (by omega) h

theorem jump_skip (hl : l < 49) (hv : v < RING_M) :
    ¬ near (l+1) v (jump l v) ∧ ¬ near (l+1) v (jump l (jump l v)) := by
  have h1 := near_skip hl hv 1 (by decide) (by decide)
  have h2 := near_skip hl hv 3 (by decide) (by decide)
  rw [← move_succ,← move_succ _ _ 0,move_zero l hv,twice_step] at h1
  rw [← move_succ,← move_succ _ _ 2,← move_succ _ _ 1,← move_succ _ _ 0,
    move_zero l hv,twice_step,twice_step] at h2
  exact ⟨h1,h2⟩

theorem edge_step (h : Route) (hl : 10 ≤ l) :
    h.index (l+1) = h.index l ∨ h.index (l+1) = jump l (h.index l) := direct hl h _

def extra (S : Set Route) (l v : ℕ) := known S l v ∧ ¬onPath S l v

/-- Classify both children at an off-path parent. Either the endpoint
comes from the unique external parent or the child is itself a combination. -/
theorem extra_sources (hl : 10 ≤ l) (hu : l < 49) (he : extra S l v) :
    (onPath S l (prev l v) ∨ extra S (l+1) v) ∧
    (onPath S l (jump l v) ∨ extra S (l+1) (jump l v)) := by
  have hv := known_lt he.1
  have hs (b : Bool) : (∃ h ∈ S, combRing.DirectCoversChild l (h.index l) (child l v b)) ∨
      extra S (l+1) (child l v b) := by
    rcases ((known_step hu).mp he.1).resolve_left he.2 |>.2 b with hh | ⟨h,hh,hc,_⟩
    · by_cases ho : onPath S (l+1) (child l v b)
      · obtain ⟨h,ha,hc⟩ := ho
        exact Or.inl ⟨h,ha,hc ▸ direct hl h _⟩
      · exact Or.inr ⟨hh,ho⟩
    · exact Or.inl ⟨h,hh,hc ▸ direct hl h _⟩
  obtain ⟨ha,hb⟩ := child_ring hl hv
  have hf := hs false
  have ht := hs true
  rw [ha] at hf
  rw [hb] at ht
  constructor
  · rcases hf with ⟨h,hs',hc⟩ | h
    · rcases hc with hc | hc
      · exact (he.2 ⟨h,hs',hc.symm⟩).elim
      · exact Or.inl ⟨h,hs',jump_inj (index_lt ..) (prev_lt ..) (hc.symm.trans (jump_prev hv _).symm)⟩
    · exact Or.inr h
  · rcases ht with ⟨h,hs',hc⟩ | h
    · rcases hc with hc | hc
      · exact Or.inl ⟨h,hs',hc.symm⟩
      · exact (he.2 ⟨h,hs',jump_inj (index_lt ..) hv hc.symm⟩).elim
    · exact Or.inr h

def bothDirect (S : Set Route) (l i : ℕ) :=
  onPath S l (prev l i) ∧ onPath S l (jump l i)

theorem only_two {a b : Route} (hs : ∀ h ∈ S, h = a ∨ h = b)
    (hv : v < RING_M) (hd : bothDirect S l v) :
    ∀ h ∈ S, near l (h.index l) v := by
  obtain ⟨⟨x,hx,hl⟩,⟨y,hy,hr⟩⟩ := hd
  have hn : x ≠ y := by
    rintro rfl
    exact combRing.external_parents_ne l hv (hl.symm.trans hr)
  intro h hh
  have ht : h = x ∨ h = y := by
    rcases hs x hx with hx | hx <;> rcases hs y hy with hy | hy <;>
      rcases hs h hh with he | he <;> grind
  rcases ht with rfl | rfl
  · exact Or.inl (hl ▸ jump_prev hv l)
  · exact Or.inr hr.symm

def wideComb (S : Set Route) (l v j y : ℕ) :=
  bothDirect S l v ∧ ∃ h ∈ S, h.index j = y ∧ ¬near l (h.index l) v

def shallow (S : Set Route) (l v : ℕ) :=
  bothDirect S l v ∨
    (wideComb S (l+1) v l (jump l v) ∨ wideComb S (l+1) (jump l v) l (prev l v)) ∨
    wideComb S (l+1) (jump l v) (l+1) (prev (l+1) v)

theorem shallow_from_children (hl : 10 ≤ l) (hu : l < 49) (he : extra S l v)
    (hleft : extra S (l+1) v → bothDirect S (l+1) v)
    (hright : extra S (l+1) (jump l v) → bothDirect S (l+1) (jump l v)) : shallow S l v := by
  have hv := known_lt he.1
  obtain ⟨hx,hy⟩ := extra_sources hl hu he
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inl ⟨hx,hy⟩
  · obtain ⟨h,hh,hh'⟩ := hx
    refine Or.inr (.inl (.inr ⟨hright hy,h,hh,hh',?_⟩))
    rcases edge_step h hl with h1 | h1 <;> rw [h1,hh']
    · have hd := (jump_skip hu (prev_lt l v)).2
      rwa [jump_prev hv l] at hd
    · rw [jump_prev hv]
      exact (jump_skip hu hv).1
  · obtain ⟨h,hh,hh'⟩ := hy
    refine Or.inr (.inl (.inl ⟨hleft hx,h,hh,hh',fun hn => ?_⟩))
    have hh'' : near (l+1) v (h.index (l+1)) := Or.symm hn
    rcases edge_step h hl with h1 | h1 <;> rw [h1,hh'] at hh''
    · exact (jump_skip hu hv).1 hh''
    · exact (jump_skip hu hv).2 hh''
  · obtain ⟨⟨h,hh,hh'⟩,_⟩ := hleft hx
    refine Or.inr (.inr ⟨hright hy,h,hh,hh',?_⟩)
    have hd := near_skip hu (prev_lt (l+1) v) 2 (by decide) (by decide)
    rw [← move_succ,← move_succ _ _ 1,← move_succ _ _ 0,move_zero _ (prev_lt ..),
      jump_prev hv,twice_step] at hd
    rwa [hh']

theorem extra_two {a b : Route} (hs : ∀ h ∈ S, h = a ∨ h = b)
    (k : ℕ) (hk : k ≤ 39) (he : extra S (49-k) v) : bothDirect S (49-k) v := by
  induction k generalizing v with
  | zero => exact (he.2 ((by rw [known,Nat.sub_zero,Nat.sub_self,knownRev] :
      known S (49-0) v = onPath S 49 v) ▸ he.1)).elim
  | succ k ih =>
    let j := 49-(k+1)
    have hl : 10 ≤ j := by unfold j; omega
    have hu : j < 49 := by unfold j; omega
    have hv := known_lt he.1
    have ih' (i : ℕ) (h : extra S (j+1) i) : bothDirect S (j+1) i := by
      rw [show j+1 = 49-k by unfold j; omega] at *
      exact ih (by omega) h
    have hw (i n y : ℕ) (hi : i < RING_M) : ¬wideComb S (j+1) i n y := by
      rintro ⟨hd,h,hh,_,hn⟩
      exact hn (only_two hs hi hd h hh)
    rcases shallow_from_children hl hu he (ih' _) (ih' _) with hx | (hx | hx) | hx
    · exact hx
    · exact (hw _ _ _ hv hx).elim
    · exact (hw _ _ _ (jump_lt ..) hx).elim
    · exact (hw _ _ _ (jump_lt ..) hx).elim

abbrev Donors (q : ℕ) := Fin q → Fin routes

def draws (q : ℕ) : ProbComp (Donors q) := $ᵗ (Donors q)
def draws1 : ProbComp (Fin routes) := $ᵗ (Fin routes)

theorem donors_product (q : ℕ) (P : Fin q → Fin routes → Prop) :
    Pr[fun a => ∀ i, P i (a i) | draws q] = ∏ i, Pr[P i | draws1] := by
  classical
  let s := fun i => Finset.univ.filter (P i)
  have he : (Finset.univ.filter fun a : Donors q => ∀ i, P i (a i)) =
      Fintype.piFinset (δ := fun _ => Fin routes) s := by
    ext a
    simp [Fintype.mem_piFinset,s]
  rw [draws,probEvent_uniformSample,he,Fintype.card_piFinset,Fintype.card_pi,Nat.cast_prod,Nat.cast_prod]
  simp only [draws1,probEvent_uniformSample,s]
  exact (ENNReal.prod_div_distrib fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _)).symm

theorem donors_two {q : ℕ} (i j : Fin q) (hn : i ≠ j) (P Q : Fin routes → Prop) :
    Pr[fun a => P (a i) ∧ Q (a j) | draws q] = Pr[P | draws1] * Pr[Q | draws1] := by
  let E := fun k x => (k = i → P x) ∧ (k = j → Q x)
  have hs (a : Donors q) : (P (a i) ∧ Q (a j)) ↔ ∀ k, E k (a k) := by
    refine ⟨fun h k => ⟨fun hk => hk.symm ▸ h.1,fun hk => hk.symm ▸ h.2⟩,?_⟩
    exact fun h => ⟨(h i).1 rfl,(h j).2 rfl⟩
  have hp (k : Fin q) : Pr[E k | draws1] =
      (if k = i then Pr[P | draws1] else 1) * (if k = j then Pr[Q | draws1] else 1) := by
    by_cases hi : k = i
    · subst k
      simp [E,hn]
    by_cases hj : k = j
    · subst k
      simp [E,hi]
    simp [E,hi,hj,draws1]
  simp only [hs,donors_product q E,hp,Finset.prod_mul_distrib,Finset.prod_ite_eq',
    Finset.mem_univ,if_true]

theorem donors_union {q : ℕ} {α : Type} [DecidableEq α] (s : Finset α) (P : α → Donors q → Prop) (c : ENNReal)
    (hp : ∀ i ∈ s, Pr[P i | draws q] ≤ c) :
    Pr[fun a => ∃ i ∈ s, P i a | draws q] ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.exists_mem_insert,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm _ c]
    exact (probEvent_or_le (draws q) _ _).trans (add_le_add (hp i (Finset.mem_insert_self ..))
      (ih fun x hx => hp _ (Finset.mem_insert_of_mem hx)))

theorem unequal_card (q : ℕ) : (unequal (Fin q)).card = q * (q-1) := by
  have hh := split_sq (fun _ : Fin q => 1)
  simp only [sq,Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin,mul_one] at hh
  rw [Nat.mul_sub,mul_one,hh]
  omega

def vC (z : GateC.Q) : ℚ := z.num / (z.den : ℚ)

theorem vc_mono {a b : GateC.Q} (h : GateC.Q.le a b) : vC a ≤ vC b := by
  rw [vC,vC,div_le_div_iff₀ (by exact_mod_cast a.den_pos) (by exact_mod_cast b.den_pos)]
  unfold GateC.Q.le at h
  exact_mod_cast h

theorem vc_one : qE (vC GateC.Q.one) = 1 := by
  simp [vC,GateC.Q.one,GateC.Q.ofNat,qE_one]

theorem vc_P1 (q t : ℕ) :
    qE (vC (GateC.P1Q RING_M GateC.Q.one q t)) =
      ((q * (q-1) : ℕ) : ENNReal) * (qE (vC (GateC.pPosQ RING_M t)))^2 := by
  let n := (2^(11+t)+RING_M-1)/RING_M
  let d := (2^(11+t) : ℕ)
  have he : vC (GateC.pPosQ RING_M t) = (n : ℚ) / (d : ℚ) := by
    change ((n : ℤ) : ℚ) / (d : ℚ) = _
    rw [Int.cast_natCast]
  have hm : vC (GateC.P1Q RING_M GateC.Q.one q t) =
      ((q * (q-1) * (n*n) : ℕ) : ℚ) / ((d*d : ℕ) : ℚ) := by
    simp only [vC,GateC.P1Q,GateC.Q.mul,GateC.Q.ofNat,GateC.Q.sq,GateC.Q.one,
      GateC.pPosQ,GateC.Q.mkQ,one_mul,Nat.cast_one,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,n,d]
  have hd : 0 < d := Nat.two_pow_pos _
  rw [hm,he,qE_div _ (Nat.mul_pos hd hd),qE_div _ hd,Nat.cast_mul _ (n*n),Nat.cast_mul n,
    Nat.cast_mul d,div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv (by left; positivity) (by left; finiteness),sq]
  ac_rfl

theorem pos_le (p : Pos) (t u : ℕ) (ht : t ≤ 39) :
    Pr[fun a => (Route.ofRank p a).index (10+t) = u | draws1] ≤
      qE (vC (GateC.pPosQ RING_M t)) := by
  let n := (2^(11+t)+RING_M-1)/RING_M
  change _ ≤ qE (((n : ℤ) : ℚ) / ((2^(11+t) : ℕ) : ℚ))
  rw [Int.cast_natCast,qE_div _ (Nat.two_pow_pos _),Nat.cast_pow,Nat.cast_ofNat]
  exact position_bound p t u ht

def sampleSet {q : ℕ} (p : Pos) (a : Donors q) := Set.range fun i => Route.ofRank p (a i)

theorem sample_history {q : ℕ} (p : Pos) (a : Donors q) :
    histAt (List.ofFn fun i => (p,a i)) p = sampleSet p a := by
  ext h
  simp [histAt,sampleSet,List.mem_ofFn]

theorem direct_prob (p : Pos) (q t v : ℕ) (ht : t < 39) (hv : v < RING_M) :
    Pr[fun a => bothDirect (sampleSet p a) (10+t) v | draws q] ≤
      qE (vC (GateC.P1Q RING_M GateC.Q.one q t)) := by
  let E := fun (j : ℕ) (x : Fin routes) => (Route.ofRank p x).index (10+t) = j
  let P := fun (ij : Fin q × Fin q) (a : Donors q) =>
    E (prev (10+t) v) (a ij.1) ∧ E (jump (10+t) v) (a ij.2)
  have hb (ij : Fin q × Fin q) (hh : ij ∈ unequal (Fin q)) :
      Pr[P ij | draws q] ≤ qE (vC (GateC.pPosQ RING_M t)) ^ 2 := by
    dsimp only [P]
    rw [donors_two _ _ (Finset.mem_filter.mp hh).2,sq]
    exact mul_le_mul' (pos_le p _ _ ht.le) (pos_le p _ _ ht.le)
  have h := donors_union _ _ _ hb
  rw [unequal_card,← vc_P1] at h
  refine le_trans ?_ h
  refine probEvent_mono fun a _ ha => ?_
  obtain ⟨⟨_,⟨i,rfl⟩,hi⟩,⟨_,⟨j,rfl⟩,hj⟩⟩ := ha
  have hn : i ≠ j := by
    rintro rfl
    exact combRing.external_parents_ne _ hv (hi.symm.trans hj)
  exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,hi,hj⟩

theorem no_extra_49 (S : Set Route) (v : ℕ) : ¬ extra S 49 v := by
  intro he
  apply he.2
  simpa only [known,Nat.sub_self,knownRev] using he.1

theorem two_extra_prob (p : Pos) (t v : ℕ) (ht : t < 39) (hv : v < RING_M) :
    Pr[fun a => extra (sampleSet p a) (10+t) v | draws 2] ≤
      qE (vC (GateC.CrecQ RING_M GateC.Q.one 2 (39-t))) := by
  have hp : Pr[fun a => extra (sampleSet p a) (10+t) v | draws 2] ≤
      qE (vC (GateC.P1Q RING_M GateC.Q.one 2 t)) := by
    refine le_trans ?_ (direct_prob p 2 t v ht hv)
    refine probEvent_mono fun a _ hx => ?_
    have hs : ∀ h ∈ sampleSet p a, h = Route.ofRank p (a 0) ∨ h = Route.ofRank p (a 1) := by
      rintro _ ⟨i,rfl⟩
      fin_cases i <;> simp
    rw [show 10+t = 49-(39-t) by omega] at hx ⊢
    exact extra_two hs _ (by omega) hx
  rw [show 39-t = 38-t+1 by omega,GateC.CrecQ,GateC.crecStepQ,if_neg (by decide : ¬ 2 < 2),
    if_pos rfl, show 38-(38-t) = t by omega]
  unfold GateC.Q.minQ
  split
  · rw [vc_one]
    exact probEvent_le_one
  · exact hp

theorem two_cascade (p : Pos) (t v : ℕ) (ht : t < 39) (hv : v < RING_M) :
    Pr[fun a => extra (histAt (List.ofFn fun i => (p,a i)) p) (10+t) v | draws 2] ≤
      qE (vC (GateC.Q.mul (GateC.cascade 2) (GateC.P1Q RING_M GateC.Q.one 2 t))) := by
  simp only [sample_history]
  exact (two_extra_prob p t v ht hv).trans
    (qE_mono (vc_mono (GateC.cascade_le 2 t (by decide) (by decide) ht)))

open GateC (Q pPosQ P1Q CrecQ crecStepQ CrecQ_bounds Q_zero_le_one Q_ofNat_nonneg
  Q_mul_nonneg Q_add_nonneg pPosQ_nonneg P1Q_nonneg le_minQ_iff minQ_le_left minQ_le_right)

theorem min1 {z : ENNReal} {x : Q} (hz : z ≤ 1) (hx : z ≤ qE (vC x)) :
    z ≤ qE (vC (Q.minQ Q.one x)) := by
  unfold Q.minQ
  split
  · rw [vc_one]
    exact hz
  · exact hx

theorem add_nn_ge (x : Q) {y : Q} (hy : Q.le Q.zero y) : Q.le x (Q.add x y) :=
  Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_left x)))
    (Q.le_trans (Q.add_le_add hy (Q.le_refl _)) (Q.le_of_eqv (Q.add_comm_eqv _ _)))

theorem direct_crec (p : Pos) (q t v : ℕ) (hq : 2 ≤ q) (ht : t < 39) (hv : v < RING_M) :
    Pr[fun a => bothDirect (sampleSet p a) (10+t) v | draws q] ≤
      qE (vC (CrecQ RING_M Q.one q (39-t))) := by
  have h := direct_prob p q t v ht hv
  rw [show 39-t = 38-t+1 by omega,CrecQ,crecStepQ,if_neg (Nat.not_lt.mpr hq),
    show 38-(38-t) = t by omega]
  split
  · exact min1 probEvent_le_one h
  refine min1 probEvent_le_one (h.trans (qE_mono (vc_mono ?_)))
  have hc := (CrecQ_bounds RING_M Q.one Q_zero_le_one q (38-t)).1
  have hp := Q_mul_nonneg Q_zero_le_one (pPosQ_nonneg RING_M t)
  have hp' := Q_mul_nonneg Q_zero_le_one (pPosQ_nonneg RING_M (t+1))
  have hk := le_minQ_iff.mpr ⟨Q_zero_le_one,Q_add_nonneg (Q_mul_nonneg (Q_ofNat_nonneg q) hp') hc⟩
  exact Q.le_trans (add_nn_ge _ (Q_mul_nonneg (Q_mul_nonneg (Q_ofNat_nonneg _) hp) hc))
    (add_nn_ge _ (Q_add_nonneg
      (Q_mul_nonneg (Q_ofNat_nonneg _) (Q_mul_nonneg hp' (Q.nonneg_sq _)))
      (Q_mul_nonneg (Q_ofNat_nonneg _) (Q_mul_nonneg hc hk))))

theorem last_direct (hu : extra S 48 v) : bothDirect S 48 v := by
  obtain ⟨hx,hy⟩ := extra_sources (by decide : 10 ≤ 48) (by decide) hu
  exact ⟨hx.resolve_right (no_extra_49 _ _),hy.resolve_right (no_extra_49 _ _)⟩

theorem last_crec (p : Pos) (q v : ℕ) (hq : 2 ≤ q) (hv : v < RING_M) :
    Pr[fun a => extra (sampleSet p a) 48 v | draws q] ≤
      qE (vC (CrecQ RING_M Q.one q 1)) := by
  refine le_trans ?_ (direct_crec p q 38 v hq (by decide) hv)
  exact probEvent_mono fun _ _ he => last_direct he

theorem single_crec (p : Pos) (t v : ℕ) (ht : t < 39) :
    Pr[fun a => extra (sampleSet p a) (10+t) v | draws 1] ≤
      qE (vC (CrecQ RING_M Q.one 1 (39-t))) := by
  have hn (a : Donors 1) : ¬extra (sampleSet p a) (10+t) v := by
    have hs : sampleSet p a = {Route.ofRank p (a 0)} := by
      ext h
      simp [sampleSet,Fin.exists_fin_one,eq_comm]
    rw [hs]
    exact fun he => he.2 ⟨_,Set.mem_singleton _,one_path _ (by omega) he.1⟩
  simp [hn]

theorem donors_three {q : ℕ} (i j k : Fin q) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (P Q R : Fin routes → Prop) :
    Pr[fun a => P (a i) ∧ Q (a j) ∧ R (a k) | draws q] =
      Pr[P | draws1] * (Pr[Q | draws1] * Pr[R | draws1]) := by
  let E := fun h x => (h = i → P x) ∧ (h = j → Q x) ∧ (h = k → R x)
  have hs (a : Donors q) : (P (a i) ∧ Q (a j) ∧ R (a k)) ↔ ∀ h, E h (a h) := by
    refine ⟨fun hp h => ⟨fun he => he.symm ▸ hp.1,fun he => he.symm ▸ hp.2.1,
      fun he => he.symm ▸ hp.2.2⟩,?_⟩
    exact fun hp => ⟨(hp i).1 rfl,(hp j).2.1 rfl,(hp k).2.2 rfl⟩
  have hp (h : Fin q) : Pr[E h | draws1] = (if h = i then Pr[P | draws1] else 1) *
      ((if h = j then Pr[Q | draws1] else 1) * (if h = k then Pr[R | draws1] else 1)) := by
    by_cases hi : h = i
    · subst h
      simp [E,hij,hik]
    by_cases hj : h = j
    · subst h
      simp [E,hi,hjk]
    by_cases hk : h = k
    · subst h
      simp [E,hi,hj]
    simp [E,hi,hj,hk,draws1]
  simp only [hs,donors_product q E,hp,Finset.prod_mul_distrib,Finset.prod_ite_eq',
    Finset.mem_univ,if_true]

def distinct3 (q : ℕ) := Finset.univ.filter fun x : Fin q × Fin q × Fin q =>
  x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2

theorem card_three (q : ℕ) : (distinct3 q).card = q * (q-1) * (q-2) := by
  have hr : q * (q-1) * (q-2) = ∑ _ ∈ unequal (Fin q), (q-2) := by
    rw [Finset.sum_const,smul_eq_mul,unequal_card]
  rw [distinct3,Finset.card_filter,Fintype.sum_prod_type_right,hr]
  rw [unequal,Finset.sum_filter]
  refine Finset.sum_congr rfl fun jk _ => ?_
  by_cases hn : jk.1 ≠ jk.2
  · rw [← Finset.card_filter,if_pos hn]
    have he : (Finset.univ.filter fun i : Fin q => i ≠ jk.1 ∧ i ≠ jk.2 ∧ jk.1 ≠ jk.2) =
        (Finset.univ.erase jk.1).erase jk.2 := by ext; simp [hn,and_comm]
    rw [he,Finset.card_erase_of_mem (by simp [Ne.symm hn]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,Fintype.card_fin]
    omega
  · simp [hn]

noncomputable def posMass (t : ℕ) := qE (vC (pPosQ RING_M t))
noncomputable def tripleMass (q t t' : ℕ) : ENNReal :=
  ((q * (q-1) * (q-2) : ℕ) : ENNReal) * (posMass t' * posMass t ^ 2)

theorem wide_prob (p : Pos) (q t t' v y : ℕ) (ht : t < 39) (ht' : t' < 39) (hv : v < RING_M) :
    Pr[fun a => wideComb (sampleSet p a) (10+t) v (10+t') y | draws q] ≤
      tripleMass q t t' := by
  let E := fun (l j : ℕ) (x : Fin routes) => (Route.ofRank p x).index l = j
  let P := fun (ijk : Fin q × Fin q × Fin q) (a : Donors q) =>
    E (10+t') y (a ijk.1) ∧ E (10+t) (prev (10+t) v) (a ijk.2.1) ∧
      E (10+t) (jump (10+t) v) (a ijk.2.2)
  have hb (ijk : Fin q × Fin q × Fin q) (hh : ijk ∈ distinct3 q) :
      Pr[P ijk | draws q] ≤ posMass t' * posMass t ^ 2 := by
    obtain ⟨h1,h2,h3⟩ := (Finset.mem_filter.mp hh).2
    dsimp only [P]
    rw [donors_three _ _ _ h1 h2 h3,sq]
    exact mul_le_mul' (pos_le p _ _ ht'.le) (mul_le_mul' (pos_le p _ _ ht.le) (pos_le p _ _ ht.le))
  have h := donors_union _ _ _ hb
  rw [card_three] at h
  refine le_trans ?_ h
  refine probEvent_mono fun a _ ha => ?_
  obtain ⟨⟨⟨_,⟨j,rfl⟩,hj⟩,⟨_,⟨k,rfl⟩,hk⟩⟩,_,⟨i,rfl⟩,hi,hn⟩ := ha
  have hjk : j ≠ k := by
    rintro rfl
    exact combRing.external_parents_ne _ hv (hj.symm.trans hk)
  have hij : i ≠ j := by
    rintro rfl
    exact hn (Or.inl (by rw [hj,jump_prev hv]))
  have hik : i ≠ k := by
    rintro rfl
    exact hn (Or.inr hk.symm)
  exact ⟨(i,j,k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,hik,hjk⟩,hi,hj,hk⟩

theorem vC_nn {x : Q} (h : Q.le Q.zero x) : 0 ≤ vC x := by
  have hh := vc_mono h
  simpa [vC,Q.zero,Q.ofNat] using hh

theorem vC_add {a b : Q} (ha : Q.le Q.zero a) (hb : Q.le Q.zero b) :
    qE (vC (Q.add a b)) = qE (vC a) + qE (vC b) := by
  rw [← qE_add (vC_nn ha) (vC_nn hb)]
  congr 1
  simp only [vC,Q.add,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  rw [div_add_div _ _ (by exact_mod_cast a.den_pos.ne') (by exact_mod_cast b.den_pos.ne')]
  ring

theorem triple_nn (q t t' : ℕ) : Q.le Q.zero (triplePrice q t t') :=
  Q_mul_nonneg (Q_ofNat_nonneg _) (Q_mul_nonneg (pPosQ_nonneg ..) (Q.nonneg_sq _))

theorem triple_price (q t t' : ℕ) : qE (vC (triplePrice q t t')) = tripleMass q t t' := by
  have hm (a b : Q) : vC (Q.mul a b) = vC a * vC b := by
    simp only [vC,Q.mul,Int.cast_mul,Nat.cast_mul,div_mul_div_comm]
  have hn (n : ℕ) : vC (Q.ofNat n) = n := by simp [vC,Q.ofNat]
  rw [triplePrice,Q.sq,hm,hm,hm,hn,qE_mul (Nat.cast_nonneg _) _,
    qE_mul (vC_nn (pPosQ_nonneg ..)) _,qE_mul (vC_nn (pPosQ_nonneg ..)) _,
    S2795.Budgets.SignV.qE_nat,tripleMass,sq]
  rfl

theorem shallow_prob (p : Pos) (q t v : ℕ) (ht : t < 38) (hv : v < RING_M) :
    Pr[fun a => shallow (sampleSet p a) (10+t) v | draws q] ≤
      qE (vC (shallowPrice q t)) := by
  rw [shallowPrice,vC_add (P1Q_nonneg ..) (Q_add_nonneg
    (Q_add_nonneg (triple_nn ..) (triple_nn ..)) (triple_nn ..)),
    vC_add (Q_add_nonneg (triple_nn ..) (triple_nn ..)) (triple_nn ..),
    vC_add (triple_nn ..) (triple_nn ..),triple_price,triple_price]
  unfold shallow
  refine le_trans (probEvent_or_le _ _ _) (add_le_add (direct_prob p q t v (by omega) hv) ?_)
  refine le_trans (probEvent_or_le _ _ _) (add_le_add ?_ (wide_prob p q (t+1) (t+1) _ _
    (by omega) (by omega) (jump_lt ..)))
  exact (probEvent_or_le _ _ _).trans (add_le_add (wide_prob p q (t+1) t _ _ (by omega) (by omega) hv)
    (wide_prob p q (t+1) t _ _ (by omega) (by omega) (jump_lt ..)))

theorem bottom_bound (q t : ℕ) (ht : t < 38) :
    Q.le (bottomTwo q t) (CrecQ RING_M Q.one q (39-t)) := by
  have hp := Q_zero_le_one
  have hz : Q.le Q.zero Q.zero := Q.le_refl _
  have h0 := (CrecQ_bounds RING_M Q.one hp q (37-t)).1
  have h1 : Q.le Q.zero (crecStepQ RING_M Q.one q (t+1) Q.zero) := by
    unfold crecStepQ
    split
    · exact hz
    split
    · exact le_minQ_iff.mpr ⟨hp,P1Q_nonneg ..⟩
    have ha := Q_mul_nonneg hp (pPosQ_nonneg RING_M t.succ)
    have hb := Q_mul_nonneg hp (pPosQ_nonneg RING_M (t.succ+1))
    exact le_minQ_iff.mpr ⟨hp,Q_add_nonneg
      (Q_add_nonneg (P1Q_nonneg ..) (Q_mul_nonneg (Q_mul_nonneg (Q_ofNat_nonneg _) ha) hz))
      (Q_add_nonneg (Q_mul_nonneg (Q_ofNat_nonneg _) (Q_mul_nonneg hb (Q.nonneg_sq _)))
        (Q_mul_nonneg (Q_ofNat_nonneg _) (Q_mul_nonneg hz
          (le_minQ_iff.mpr ⟨hp,Q_add_nonneg (Q_mul_nonneg (Q_ofNat_nonneg _) hb) hz⟩))))⟩
  rw [show 39-t = (37-t)+1+1 by omega,CrecQ,CrecQ,show 38-(37-t+1) = t by omega,
    show 38-(37-t) = t+1 by omega]
  exact GateC.crecStepQ_mono RING_M Q.one hp q t h1
    (GateC.crecStepQ_mono RING_M Q.one hp q (t+1) hz h0)

theorem shallow_le_crec (q t : ℕ) (hq : q ≤ 80) (ht : t < 38) :
    Q.le (shallowPrice q t) (CrecQ RING_M Q.one q (39-t)) :=
  Q.le_trans (shallow_check q (by omega) t ht) (bottom_bound q t ht)

theorem shallow_crec (p : Pos) (q t v : ℕ) (hq : q ≤ 80) (ht : t < 38) (hv : v < RING_M) :
    Pr[fun a => shallow (sampleSet p a) (10+t) v | draws q] ≤
      qE (vC (CrecQ RING_M Q.one q (39-t))) :=
  (shallow_prob p q t v ht hv).trans (qE_mono (vc_mono (shallow_le_crec q t hq ht)))

theorem penultimate_crec (p : Pos) (q v : ℕ) (hq : q ≤ 80) (hv : v < RING_M) :
    Pr[fun a => extra (sampleSet p a) 47 v | draws q] ≤
      qE (vC (CrecQ RING_M Q.one q 2)) := by
  refine le_trans ?_ (shallow_crec p q 37 v hq (by decide) hv)
  exact probEvent_mono fun _ _ he =>
    shallow_from_children (by decide : 10 ≤ 47) (by decide) he last_direct last_direct

theorem move_lt (l v k : ℕ) : move l v k < RING_M := combRing.addM_lt _ _

theorem move_inj (hl : l < 49) {i j : ℕ} (hi : i ≤ 12) (hj : j ≤ 12)
    (he : move l v i = move l v j) : i = j := by
  have strict (a b : ℕ) (h : a < b) (hb : b ≤ 12) : move l v a ≠ move l v b := by
    have hg : move l (move l v a) (b-a) = move l v b := by
      unfold move
      rw [combRing.addM_assoc,combRing.addM_mulM_X,show a+(b-a) = b by omega]
    intro ha
    exact move_ne hl (move_lt l v a) (b-a) (by omega) (by omega) (hg.trans ha.symm)
  exact le_antisymm (le_of_not_gt fun h => strict _ _ h hi he.symm)
    (le_of_not_gt fun h => strict _ _ h hj he)

theorem move2 (l v k : ℕ) : jump l (move l v k) = move l v (k+2) := by
  rw [← twice_step,move_succ,move_succ]

theorem move4 (l v k : ℕ) : jump l (move (l+1) v k) = move (l+1) v (k+4) := by
  rw [← twice_step,move2,move2]

theorem prev1 (l v k : ℕ) (hk : 1 ≤ k) :
    prev (l+1) (move l v k) = move l v (k-1) :=
  jump_inj (prev_lt ..) (move_lt ..) (by rw [jump_prev (move_lt ..),move_succ,Nat.sub_add_cancel hk])

theorem prev2 (l v k : ℕ) (hk : 2 ≤ k) :
    prev l (move l v k) = move l v (k-2) :=
  jump_inj (prev_lt ..) (move_lt ..) (by rw [jump_prev (move_lt ..),move2,Nat.sub_add_cancel hk])

theorem source_pre {k : ℕ} (h : Route) (hl : 10 ≤ l) (hk : 2 ≤ k)
    (he : h.index (l+1) = move l v k) :
    h.index l = move l v k ∨ h.index l = move l v (k-2) := by
  rcases edge_step h hl with hx | hx
  · exact Or.inl (hx.symm.trans he)
  · exact Or.inr (jump_inj (index_lt ..) (move_lt ..)
      (by rw [← hx,he,move2,Nat.sub_add_cancel hk]))

def small (S : Set Route) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
    ∀ h ∈ S, h = x ∨ h = y ∨ h = z

theorem small_three (p : Pos) (a : Donors 3) : small (sampleSet p a) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ hij hik hjk _ ⟨n,rfl⟩
  have hi : i ≠ j := fun h => hij (by rw [h])
  have hj : i ≠ k := fun h => hik (by rw [h])
  have hk : j ≠ k := fun h => hjk (by rw [h])
  rcases (show n = i ∨ n = j ∨ n = k by omega) with h | h | h <;> simp [h]

theorem wide_support (hs : small S) (hv : v < RING_M)
    {j y : ℕ} (hw : wideComb S l v j y) :
    ∀ h ∈ S, h.index l = prev l v ∨ h.index l = jump l v ∨ h.index j = y := by
  obtain ⟨⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩,c,hc,hc',hn⟩ := hw
  have hab : a ≠ b := by
    rintro rfl
    exact combRing.external_parents_ne _ hv (ha'.symm.trans hb')
  have hac : a ≠ c := by
    rintro rfl
    exact hn (Or.inl (by rw [ha',jump_prev hv]))
  have hbc : b ≠ c := by
    rintro rfl
    exact hn (Or.inr hb'.symm)
  intro h hh
  rcases hs a ha b hb c hc hab hac hbc h hh with rfl | rfl | rfl
  · exact .inl ha'
  · exact .inr (.inl hb')
  · exact .inr (.inr hc')

def inside (l v lo hi i : ℕ) := ∃ k, lo ≤ k ∧ k ≤ hi ∧ i = move l v k
def allIn (S : Set Route) (l v lo hi : ℕ) := ∀ h ∈ S, inside l v lo hi (h.index l)
def someIn (S : Set Route) (l v lo hi : ℕ) := ∃ h ∈ S, inside l v lo hi (h.index l)

theorem inside_next (hl : 10 ≤ l) {k lo hi : ℕ} {h : Route}
    (hlo : lo+2 ≤ k) (hhi : k ≤ hi) (he : h.index (l+1) = move l v k) :
    inside l v lo hi (h.index l) := by
  rcases source_pre h hl (by omega) he with hj | hj
  · exact ⟨_,by omega,hhi,hj⟩
  · exact ⟨k-2,by omega,by omega,hj⟩

theorem wide_inside {k c j y : ℕ} (hl : 10 ≤ l) (hs : small S) (hk : 4 ≤ k)
    (hc : c = k ∨ c = k+2)
    (hw : wideComb S (l+1) (move l v c) j y)
    (hy : ∀ h : Route, h.index j = y → inside l v (k-3) (k+3) (h.index l)) :
    allIn S l v (k-3) (k+3) := by
  intro h hh
  rcases wide_support hs (move_lt ..) hw h hh with he | he | he
  · rw [prev1 _ _ _ (by omega)] at he
    exact inside_next hl (by omega) (by omega) he
  · rw [move_succ] at he
    exact inside_next hl (by omega) (by omega) he
  · exact hy h he

theorem shallow_inside (hl : 10 ≤ l) (hs : small S) {k : ℕ} (hk : 4 ≤ k)
    (hx : shallow S l (move l v k)) :
    bothDirect S l (move l v k) ∨ allIn S l v (k-3) (k+3) := by
  rcases hx with hx | (hx | hx) | hx
  · exact .inl hx
  · rw [move2] at hx
    exact .inr (wide_inside hl hs hk (.inl rfl) hx fun _ he => ⟨k+2,by omega,by omega,he⟩)
  · rw [move2,prev2 _ _ _ (by omega)] at hx
    exact .inr (wide_inside hl hs hk (.inr rfl) hx fun _ he => ⟨k-2,by omega,by omega,he⟩)
  · rw [move2,prev1 _ _ _ (by omega)] at hx
    exact .inr (wide_inside hl hs hk (.inr rfl) hx fun _ he => inside_next hl (by omega) (by omega) he)

theorem shallow_ends (hl : 10 ≤ l) {k : ℕ} (hk : 4 ≤ k)
    (hx : shallow S l (move l v k)) :
    someIn S l v (k-3) (k-1) ∧ someIn S l v (k+1) (k+3) := by
  rcases hx with ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ | (hx | hx) | hx
  · rw [prev2 _ _ _ (by omega)] at ha'
    rw [move2] at hb'
    exact ⟨⟨a,ha,k-2,by omega,by omega,ha'⟩,⟨b,hb,k+2,by omega,by omega,hb'⟩⟩
  · obtain ⟨⟨⟨a,ha,ha'⟩,_⟩,b,hb,hb',_⟩ := hx
    rw [prev1 _ _ _ (by omega)] at ha'
    rw [move2] at hb'
    exact ⟨⟨a,ha,inside_next hl (by omega) (by omega) ha'⟩,⟨b,hb,k+2,by omega,by omega,hb'⟩⟩
  · obtain ⟨⟨_,⟨b,hb,hb'⟩⟩,a,ha,ha',_⟩ := hx
    rw [prev2 _ _ _ (by omega)] at ha'
    rw [move2,move_succ] at hb'
    exact ⟨⟨a,ha,k-2,by omega,by omega,ha'⟩,⟨b,hb,inside_next hl (by omega) (by omega) hb'⟩⟩
  · obtain ⟨⟨_,⟨b,hb,hb'⟩⟩,a,ha,ha',_⟩ := hx
    rw [prev1 _ _ _ (by omega)] at ha'
    rw [move2,move_succ] at hb'
    exact ⟨⟨a,ha,inside_next hl (by omega) (by omega) ha'⟩,
      ⟨b,hb,inside_next hl (by omega) (by omega) hb'⟩⟩

theorem span_meets (hl : l < 49) {a b c d : ℕ} (hb : b ≤ 12) (hd : d ≤ 12)
    (ha : allIn S l v a b) (hc : someIn S l v c d) : a ≤ d ∧ c ≤ b := by
  obtain ⟨h,hh,j,hj,hu,he⟩ := hc
  obtain ⟨i,hi,hk,hx⟩ := ha h hh
  have heq := move_inj hl (hk.trans hb) (hu.trans hd) (hx.symm.trans he)
  omega

/-- Use the left external parent as coordinate zero. The two children
are at coordinates four and eight, in units of X at the grandchild row.
A nested combination uses three distinct donors. Their support cannot
reach the other child's far edge, even if a donor takes its other branch. -/
theorem small_step (hs : small S) (hl : 10 ≤ l) (hu : l < 48) (he : extra S l v)
    (ih : ∀ i, extra S (l+1) i → shallow S (l+1) i) : shallow S l v := by
  let z := prev l v
  have hz : z < RING_M := prev_lt ..
  have hv := known_lt he.1
  have h4 : v = move (l+1) z 4 := by
    rw [← move4 l z 0,move_zero _ hz,jump_prev hv]
  have h8 : jump l v = move (l+1) z 8 := by
    rw [← move4 l z 4,← h4]
  obtain ⟨hx,hy⟩ := extra_sources hl (by omega) he
  have lo : someIn S (l+1) z 0 4 := by
    rcases hx with ⟨h,hh,hh'⟩ | hx
    · refine ⟨h,hh,?_⟩
      rcases edge_step h hl with ha | ha
      · exact ⟨0,by decide,by decide,ha.trans (hh'.trans (move_zero _ hz).symm)⟩
      · exact ⟨4,by decide,le_rfl,by rw [ha,hh',jump_prev hv]; exact h4⟩
    · have hh := ih _ hx
      rw [h4] at hh
      obtain ⟨h,hh',k,hk,hk',hr⟩ := (shallow_ends (by omega) (by decide) hh).1
      exact ⟨h,hh',k,by omega,by omega,hr⟩
  have hi : someIn S (l+1) z 8 12 := by
    rcases hy with ⟨h,hh,hh'⟩ | hy
    · refine ⟨h,hh,?_⟩
      rcases edge_step h hl with ha | ha
      · exact ⟨8,le_rfl,by decide,ha.trans (hh'.trans h8)⟩
      · exact ⟨12,by decide,le_rfl,by rw [ha,hh',h8,move4]⟩
    · have hh := ih _ hy
      rw [h8] at hh
      obtain ⟨h,hh',k,hk,hk',hr⟩ := (shallow_ends (by omega) (by decide) hh).2
      exact ⟨h,hh',k,by omega,by omega,hr⟩
  refine shallow_from_children hl (by omega) he ?_ ?_
  · intro h
    have hh := ih _ h
    rw [h4] at hh ⊢
    rcases shallow_inside (by omega) hs (by decide) hh with hd | ha
    · exact hd
    · have := span_meets (by omega) (by decide) le_rfl ha hi
      omega
  · intro h
    have hh := ih _ h
    rw [h8] at hh ⊢
    rcases shallow_inside (by omega) hs (by decide) hh with hd | ha
    · exact hd
    · have := span_meets (by omega) (by decide) (by decide) ha lo
      omega

theorem small_shallow (hs : small S) (k : ℕ) (hk : k ≤ 38)
    (he : extra S (48-k) v) : shallow S (48-k) v := by
  induction k generalizing v with
  | zero => exact Or.inl (last_direct he)
  | succ k ih =>
    refine small_step hs (by omega) (by omega) he ?_
    rw [show 48-(k+1)+1 = 48-k by omega]
    exact fun _ h => ih (by omega) h

theorem three_extra_prob (p : Pos) (t v : ℕ) (ht : t < 39) (hv : v < RING_M) :
    Pr[fun a => extra (sampleSet p a) (10+t) v | draws 3] ≤
      qE (vC (CrecQ RING_M Q.one 3 (39-t))) := by
  by_cases h : t = 38
  · subst t
    exact last_crec p 3 v (by decide) hv
  refine le_trans ?_ (shallow_crec p 3 t v (by decide) (by omega) hv)
  refine probEvent_mono fun a _ hx => ?_
  rw [show 10+t = 48-(38-t) by omega] at hx ⊢
  exact small_shallow (small_three p a) _ (by omega) hx

/-- All q ≤ 80 on the last two ring rows, and all rows at q = 1, 2, 3.
The deeper, larger histories require an additional recursive estimate. -/
theorem cascade_sampled (p : Pos) (q t v : ℕ) (hq : 1 ≤ q) (hQ : q ≤ 80)
    (ht : t < 39) (hv : v < RING_M) (hdepth : q ≤ 3 ∨ 37 ≤ t) :
    Pr[fun a => extra (histAt (List.ofFn fun i => (p,a i)) p) (10+t) v | draws q] ≤
      qE (vC (Q.mul (GateC.cascade q) (P1Q RING_M Q.one q t))) := by
  simp only [sample_history]
  refine le_trans ?_ (qE_mono (vc_mono (GateC.cascade_le q t hq hQ ht)))
  by_cases h : q = 1
  · subst q
    exact single_crec p t v ht
  by_cases hh : q = 2
  · subst q
    exact two_extra_prob p t v ht hv
  by_cases h3 : q = 3
  · subst q
    exact three_extra_prob p t v ht hv
  rcases (show t = 37 ∨ t = 38 by omega) with rfl | rfl
  · exact penultimate_crec p q v hQ hv
  · exact last_crec p q v (by omega) hv

end ShrincsGolfCandidate.Match.Tapered.Closure
