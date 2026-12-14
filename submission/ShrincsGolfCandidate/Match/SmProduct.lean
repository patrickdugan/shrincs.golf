import ShrincsGolfCandidate.Match.J8GuessR1

section
namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open SpikeJ.Real (memo memo_none memo_some)
open J3 (checkFlag)
open scoped ENNReal
open Classical
noncomputable section

/-! The decoder identifies the ordered pair as well as the masked child. -/

abbrev Key := MergeGroup × Node × Node

instance groupFinite : Fintype MergeGroup :=
  Fintype.ofInjective (fun g : MergeGroup => (g.pos, g.r, g.t)) (by
    rintro ⟨p,r,t,h⟩ ⟨p',r',t',h'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    rfl)

def idx : RawLane → Fin 8
  | .l3 => 3 | .l4 => 4 | .l5 => 5 | .l6 => 6 | .l7 => 7

theorem idx_ge (v : RawLane) : 3 ≤ (idx v).val := by cases v <;> decide

def addr (i : Key) (v : RawLane) :=
  siteQuery (i.1.site (idx v)) [i.2.1, i.2.2]

def key (i : Key) : MergeKeyR1 :=
  ⟨i.1.pos, i.1.r, ⟨i.1.t.val, by
    have := i.1.round
    simp only [CodeW.nOwners, if_neg (show i.1.r.val + 1 ≠ 0 by omega),
      if_neg (show i.1.r.val + 1 ≠ 1 by omega)]
    exact i.1.t.isLt⟩, i.2.1, i.2.2⟩

theorem key_inj : Function.Injective key := by
  rintro ⟨⟨p,r,t,h⟩,a,b⟩ ⟨⟨p',r',t',h'⟩,a',b'⟩ e
  have E := congrArg (fun k : MergeKeyR1 => (k.pos,k.r,k.c.val,k.a,k.b)) e
  simp only [key, Prod.mk.injEq] at E
  obtain ⟨rfl,rfl,ht,rfl,rfl⟩ := E
  cases Fin.ext ht
  rfl

theorem frame_addr (i : Key) (v : RawLane) :
    frame (addr i v) = some (i.1.site (idx v), [i.2.1, i.2.2]) := by
  rw [addr, frame_site _ _ rfl, (raw_site_spec _ _ (idx_ge v)).1]
  rfl

theorem key_addr (i : Key) (v : RawLane) : mergeFrameR1 (addr i v) = some (key i) := by
  simp only [mergeFrameR1, frame_addr, MergeGroup.site, if_pos i.1.round]
  exact congrArg (fun c => some (MergeKeyR1.mk i.1.pos i.1.r c i.2.1 i.2.2))
    (Fin.ext (i.1.child_eq (idx v)))

theorem addr_inj {i j : Key} {v u : RawLane} (h : addr i v = addr j u) :
    i = j ∧ v = u := by
  have e := key_addr i v
  rw [h, key_addr] at e
  have he := frame_addr i v
  rw [h, frame_addr] at he
  have el := congrArg Site.lane (congrArg Prod.fst (Option.some.inj he))
  simp only [MergeGroup.lane_site] at el
  exact ⟨key_inj (Option.some.inj e).symm, by cases v <;> cases u <;> first | rfl | cases el⟩

def Physical (q : Query) := ∃ i v, q = addr i v

theorem physical_of_frame {q : Query} {s : Site} {xs : List Node}
    (hf : frame q = some (s, xs)) (hs : s.shared = true) : Physical q := by
  obtain ⟨j, hj⟩ := s.shared_index hs
  generalize s.group hs = g at hj
  subst s
  obtain ⟨⟨hl, hv⟩, he⟩ := S2795.Red.decodeBy_spec hf
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 from hl)
  change (g.site j).virtual = false at hv
  rw [g.virtual_site, decide_eq_false_iff_not] at hv
  obtain ⟨v,rfl⟩ : ∃ v, idx v = j := by
    exact (by decide : ∀ j : Fin 8, ¬ j.val < 3 → ∃ v, idx v = j) j hv
  exact ⟨(g,a,b),v,he.symm⟩

theorem key_iff (q : Query) (i : Key) :
    mergeFrameR1 q = some (key i) ↔ ∃ v, q = addr i v := by
  refine ⟨fun h => ?_, by rintro ⟨v,rfl⟩; exact key_addr i v⟩
  have hp : Physical q := by
    unfold mergeFrameR1 at h
    split at h
    · rename_i p r o x a b hf
      split at h
      · apply physical_of_frame hf
        have he := congrArg (fun k : MergeKeyR1 => smMasked k.r.val k.c.val) (Option.some.inj h)
        exact he.trans i.1.masked
      · cases h
    · cases h
  obtain ⟨j,v,rfl⟩ := hp
  rw [key_addr] at h
  exact ⟨v, congrArg (fun k => addr k v) (key_inj (Option.some.inj h))⟩

def states (sd : List GoodDigest) (xs : List Check) (i : Key) : GroupState :=
  ⟨fun v => memo ⟨[],[],xs⟩ (addr i v), (key i).disc sd, (key i).seenH xs⟩

def Consistent (xs : List Check) : Prop :=
  ∀ c ∈ xs, ∀ d ∈ xs, c.2.2.1 = d.2.2.1 → c.2.2.2 = d.2.2.2

theorem ans_iff {xs : List Check} (hc : Consistent xs) (sd : List GoodDigest)
    (i : Key) (v : RawLane) (y : BitVec 256) :
    (states sd xs i).ans v = some y ↔
      ∃ c ∈ xs, c.2.2.1 = addr i v ∧ c.2.2.2 = y := by
  refine ⟨fun h => memo_some (st := ⟨[],[],xs⟩) h, ?_⟩
  rintro ⟨c,hc',e,rfl⟩
  change memo ⟨[],[],xs⟩ (addr i v) = _
  cases hm : memo ⟨[],[],xs⟩ (addr i v) with
  | none => exact (memo_none hm ⟨c,hc',e⟩).elim
  | some z =>
    obtain ⟨d,hd,ed,rfl⟩ := memo_some hm
    exact congrArg some (hc d hd c hc' (ed.trans e.symm))

/-- All eight labels have the same two disclosure parents, in this order. -/
theorem parents_key (i : Key) (j : Fin 8) :
    parents (i.1.site j) = [.inr ((key i).site 0), .inr ((key i).site 1)] := by
  refine congrArg (fun c : OwnerN i.1.pos.val (i.1.r.val + 1) =>
    [topEdge i.1.pos ⟨i.1.r.val + 1, by omega⟩ c 0,
     topEdge i.1.pos ⟨i.1.r.val + 1, by omega⟩ c 1])
      (a₁ := ⟨_, Red.child_lt (i.1.owner_lt j) i.1.leaf_lt⟩)
      (a₂ := (key i).c) ?_
  exact Fin.ext (i.1.child_eq j)

theorem disc_iff (sd : List GoodDigest) (sw : Words) (xs : List Check) (i : Key) (u : Fin 2) :
    u ∈ (states sd xs i).disc ↔ Disclosed sd sw (.inr ((key i).site u)) := by
  simp only [states, MergeKeyR1.disc, Finset.mem_filter, Finset.mem_univ, true_and,
    (key i).disclosed_iff sd sw]

theorem seen_iff (sd : List GoodDigest) (xs : List Check) (i : Key) (H : Finset (Fin 2)) :
    H ∈ (states sd xs i).seenH ↔ ∃ c ∈ xs, (∃ v, c.2.2.1 = addr i v) ∧
      hiddenParents ((key i).disc c.1) = H := by
  simp only [states, MergeKeyR1.mem_seenH, key_iff]

theorem states_nil (sd : List GoodDigest) (i : Key) :
    states sd [] i = GroupState.init.disclose ((key i).disc sd) := by
  have e : (key i).seenH [] = ∅ := by ext; simp [MergeKeyR1.mem_seenH]
  unfold states
  rw [e]
  rfl

theorem states_cons (sd : List GoodDigest) (sw : Words) (xs : List Check)
    (i : Key) (v : RawLane) (y : BitVec 256) :
    states sd ((sd,sw,addr i v,y)::xs) =
      Function.update (states sd xs) i ((states sd xs i).query v y) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    unfold states GroupState.query
    rw [GroupState.mk.injEq]; refine ⟨?_,rfl,?_⟩
    · funext u
      by_cases hu : u = v
      · subst u; rw [Function.update_self]; simp [memo]
      · have hn : addr i v ≠ addr i u := fun h => hu (addr_inj h).2.symm
        rw [Function.update_of_ne hu]
        simp [memo, hn]
    · ext H
      simp [MergeKeyR1.mem_seenH, key_addr, eq_comm]
  · have ne : key i ≠ key j := fun h => hj (key_inj h).symm
    rw [Function.update_of_ne hj]
    unfold states
    rw [GroupState.mk.injEq]; refine ⟨?_,rfl,?_⟩
    · funext u
      have hn : addr i v ≠ addr j u := fun h => hj (addr_inj h).1.symm
      simp [memo, hn]
    · ext H
      simp [MergeKeyR1.mem_seenH, key_addr, ne]

theorem states_plain (sd : List GoodDigest) (sw : Words) (xs : List Check)
    {q : Query} (hp : ¬ Physical q) (y : BitVec 256) :
    states sd ((sd,sw,q,y)::xs) = states sd xs := by
  funext i
  unfold states
  rw [GroupState.mk.injEq]; refine ⟨?_,rfl,?_⟩
  · funext v
    have hn : q ≠ addr i v := fun h => hp ⟨i,v,h⟩
    simp [memo, hn]
  · have hn : mergeFrameR1 q ≠ some (key i) := fun h => hp ⟨i,(key_iff q i).mp h⟩
    ext H
    simp [MergeKeyR1.mem_seenH, hn]

end
end ShrincsGolfCandidate.J8.Shared

end

namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open SpikeJ.Real (memo memo_none memo_some)
open J3 (checkFlag)
open scoped ENNReal
open Classical
noncomputable section

structure Valid (sd : List GoodDigest) (xs : List Check) : Prop where
  consistent : Consistent xs
  groups : ∀ i, (states sd xs i).Valid

theorem valid_nil (sd : List GoodDigest) : Valid sd [] := by
  refine ⟨fun _ h => (List.not_mem_nil h).elim, fun i => ?_⟩
  rw [states_nil]
  exact GroupState.valid_init.disclose (Finset.empty_subset _)

theorem disc_mono {sd sd' : List GoodDigest} (h : ∀ g ∈ sd, g ∈ sd') (i : Key) :
    (key i).disc sd ⊆ (key i).disc sd' := by
  intro u hu
  simp only [MergeKeyR1.disc, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact PkJ.disclosed_mono h (fun _ _ h => h) _ hu

theorem Valid.reveal {sd sd' : List GoodDigest} {xs : List Check}
    (hv : Valid sd xs) (h : ∀ g ∈ sd, g ∈ sd') : Valid sd' xs :=
  ⟨hv.consistent, fun i => (hv.groups i).disclose (disc_mono h i)⟩

theorem Valid.cons {sd : List GoodDigest} {xs : List Check} (hv : Valid sd xs)
    (sw : Words) {q : Query} (hf : ¬ ∃ c ∈ xs, c.2.2.1 = q) (y : BitVec 256) :
    Valid sd ((sd,sw,q,y)::xs) := by
  constructor
  · intro c hc d hd e
    rcases List.mem_cons.mp hc with rfl | hc <;> rcases List.mem_cons.mp hd with rfl | hd
    · rfl
    · exact (hf ⟨d,hd,e.symm⟩).elim
    · exact (hf ⟨c,hc,e⟩).elim
    · exact hv.consistent c hc d hd e
  · intro j
    by_cases hp : Physical q
    · obtain ⟨i,v,rfl⟩ := hp
      rw [states_cons]
      by_cases hj : j = i
      · subst j; rw [Function.update_self]; exact (hv.groups i).query v y
      · rw [Function.update_of_ne hj]; exact hv.groups j
    · rw [states_plain _ _ _ hp]; exact hv.groups j

theorem record_fresh (st : DetSt) (W : CWords) {q : Query} (hd : hMsgFrameM q = none)
    (hm : memo st q = none) (y : BitVec 256) :
    st.record W q y = { st with checks := (st.sd,st.sw W,q,y)::st.checks } := by
  unfold DetSt.record
  rw [hd]; exact if_neg (memo_none hm)

theorem record_shared (st : DetSt) (W : CWords) (i : Key) (v : RawLane)
    (hd : hMsgFrameM (addr i v) = none) (hm : memo st (addr i v) = none) (y : BitVec 256) :
    let post := st.record W (addr i v) y
    let old := states st.sd st.checks
    (old i).ans v = none ∧ states post.sd post.checks =
      Function.update old i ((old i).query v y) := by
  rw [record_fresh st W hd hm]
  exact ⟨hm, states_cons ..⟩

theorem record_memo (st : DetSt) (W : CWords) {q : Query} (hd : hMsgFrameM q = none)
    {z : BitVec 256} (hm : memo st q = some z) (y : BitVec 256) : st.record W q y = st := by
  obtain ⟨c,hc,e,-⟩ := memo_some hm
  unfold DetSt.record
  rw [hd]; exact if_pos ⟨c,hc,e⟩

theorem call_open (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) (y : BitVec 256)
    (ho : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q = some y) :
    detCall w raw st q = pure (y,st) := by rw [detCall, ho]

theorem Valid.record {st : DetSt} (hv : Valid st.sd st.checks) (W : CWords)
    (q : Query) (y : BitVec 256) :
    Valid (st.record W q y).sd (st.record W q y).checks := by
  cases hd : hMsgFrameM q with
  | some p => obtain ⟨r,m⟩ := p; rw [DetSt.record, hd]; exact hv
  | none =>
    cases hm : memo st q with
    | some z => rw [record_memo st W hd hm]; exact hv
    | none => rw [record_fresh st W hd hm]; exact hv.cons _ (memo_none hm) y

theorem addSig_sd (st : DetSt) (x : Signed) : ∀ g ∈ st.sd, g ∈ (st.addSig x).sd := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact List.mem_map.mpr ⟨a, (PkJ.addSig_mem st x a).mpr (.inr ha),rfl⟩

theorem states_addSig (st : DetSt) (x : Signed) (i : Key) :
    let a := states st.sd st.checks i
    let b := states (st.addSig x).sd (st.addSig x).checks i
    a.disc ⊆ b.disc ∧ b = a.disclose b.disc ∧ b.ans = a.ans ∧
      b.seenH = a.seenH ∧ b.credit = a.credit := by
  rw [PkJ.addSig_checks]
  exact ⟨disc_mono (addSig_sd st x) i,rfl,rfl,rfl,rfl⟩

theorem Valid.addSig {st : DetSt} (hv : Valid st.sd st.checks) (x : Signed) :
    Valid (st.addSig x).sd (st.addSig x).checks := by
  rw [PkJ.addSig_checks]
  exact hv.reveal (addSig_sd st x)

theorem Valid.sign {st : DetSt} (hv : Valid st.sd st.checks) (w : Plant)
    (raw : CtrTab) (m : Message) (o : Option (MRVal × GoodDigest)) :
    Valid (signDone w raw st m o).2.sd (signDone w raw st m o).2.checks := by
  rcases o with _ | ⟨r,g⟩
  · exact hv
  · exact hv.addSig (m,r,g)

end
end ShrincsGolfCandidate.J8.Shared

namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open SpikeJ.Real (memo memo_none memo_some)
open J3 (checkFlag)
open scoped ENNReal
open Classical
noncomputable section

open Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr)

private theorem fresh_bound {a : Nat} (ha : a ≤ SmGrid.T / SmGrid.M + 1) :
    fr a (2 ^ 256) ≤ PkE.nC := by
  have h : (a : ℚ) / (↑(2 ^ 256 : Nat) : ℚ) ≤ SmGrid.nC :=
    (SmGrid.fresh_mass ha).trans (by decide +kernel)
  rw [PkE.nC, fr_add (by decide) (by decide)]
  apply fr_le_fr (by decide) (by decide)
  have he : SmGrid.nC = ((1 * 2 ^ 185 + CHAIN_RADIX * 1 : Nat) : ℚ) /
      ((CHAIN_RADIX * 2 ^ 185 : Nat) : ℚ) := by decide +kernel
  rw [he, div_le_div_iff₀ (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))] at h
  exact_mod_cast h

theorem smSyn_mass_fst (A : Nat → Nat) (b : BitVec 256) (x : Node) :
    Pr[fun a : BitVec 256 => smSyn A a b = x | $ᵗ BitVec 256] ≤ PkE.nC := by
  refine (S2795.Red.probEvent_uniform_toNat_le 256
    (fun z => SmGrid.syn A z b.toNat = x.toNat) _ (fun y hy => by rw [← hy, smSyn_toNat]; rfl)).trans ?_
  exact fresh_bound (SmGrid.syn_fresh A b.toNat x.toNat).1

theorem smSyn_mass_snd (A : Nat → Nat) (a : BitVec 256) (x : Node) :
    Pr[fun b : BitVec 256 => smSyn A a b = x | $ᵗ BitVec 256] ≤ PkE.nC := by
  refine (S2795.Red.probEvent_uniform_toNat_le 256
    (fun z => SmGrid.syn A a.toNat z = x.toNat) _ (fun y hy => by rw [← hy, smSyn_toNat]; rfl)).trans ?_
  exact fresh_bound (SmGrid.syn_fresh A a.toNat x.toNat).2

def synIdx : SynLane → Fin 8
  | .y0 => 0 | .y1 => 1 | .y2 => 2

/-- All candidates at one child compete with the same eight planted labels. -/
def spec (w : Plant) (i : Key) : GroupSpec Node where
  rawOut _ := mergeNodeOf
  synOut s := smSyn (smA (synIdx s).val)
  rawTarget v := labelNode w.vals (.inr (i.1.site (idx v)))
  synTarget s := labelNode w.vals (.inr (i.1.site (synIdx s)))
  raw_mass _ := PkE.mergeNodeOf_mass
  syn_mass_fst _ := smSyn_mass_fst _
  syn_mass_snd _ := smSyn_mass_snd _

def plain (xs : List Check) := xs.filter fun c => decide (¬ Physical c.2.2.1)

theorem plain_shared (sd : List GoodDigest) (sw : Words) (xs : List Check) (i : Key)
    (v : RawLane) (y : BitVec 256) :
    plain ((sd,sw,addr i v,y)::xs) = plain xs := by
  simp [plain, show Physical (addr i v) from ⟨i,v,rfl⟩]

theorem plain_cons (sd : List GoodDigest) (sw : Words) (xs : List Check) {q : Query}
    (hp : ¬ Physical q) (y : BitVec 256) :
    plain ((sd,sw,q,y)::xs) = (sd,sw,q,y)::plain xs := by simp [plain,hp]

def project (st : DetSt) := {st with checks := plain st.checks}

theorem memo_project {st : DetSt} {q : Query} (hm : memo st q = none) :
    memo (project st) q = none := by
  cases h : memo (project st) q with
  | none => rfl
  | some z =>
    obtain ⟨c,hc,e,-⟩ := memo_some h
    exact (memo_none hm ⟨c,(List.mem_filter.mp hc).1,e⟩).elim

theorem plain_record_fresh (st : DetSt) (W : CWords) {q : Query} (hd : hMsgFrameM q = none)
    (hm : memo st q = none) (y : BitVec 256) :
    plain (st.record W q y).checks =
      if Physical q then plain st.checks else ((project st).record W q y).checks := by
  rw [record_fresh st W hd hm, record_fresh _ W hd (memo_project hm)]
  split_ifs with hp
  · obtain ⟨i,v,rfl⟩ := hp; exact plain_shared ..
  · exact plain_cons _ _ _ hp _

/-- Projecting the checks commutes with every record, including repeats and message calls. -/
theorem plain_record (st : DetSt) (W : CWords) (q : Query) (y : BitVec 256) :
    plain (st.record W q y).checks =
      if Physical q then plain st.checks else ((project st).record W q y).checks := by
  cases hd : hMsgFrameM q with
  | some p =>
    obtain ⟨r,m⟩ := p
    simp only [DetSt.record,hd,project,ite_self]
  | none =>
    cases hm : memo st q with
    | none => exact plain_record_fresh st W hd hm y
    | some z =>
      rw [record_memo st W hd hm]
      split_ifs with hp
      · rfl
      obtain ⟨c,hc,e,-⟩ := memo_some hm
      have hx : ∃ a ∈ (project st).checks, a.2.2.1 = q :=
        ⟨c,List.mem_filter.mpr ⟨hc,decide_eq_true (by rw [e]; exact hp)⟩,e⟩
      unfold DetSt.record
      rw [hd]; dsimp only; rw [if_pos hx]; rfl

/-- The current disclosure affects the next price, but never the accumulated weight. -/
def weight (w : Plant) (raw : CtrTab) (xs : List Check) : ℝ≥0∞ :=
  repPkWeight w raw (plain xs) * allMergeWeight (spec w) (states [] xs)

theorem weight_eq (w : Plant) (raw : CtrTab) (sd : List GoodDigest) (xs : List Check) :
    weight w raw xs = repPkWeight w raw (plain xs) * allMergeWeight (spec w) (states sd xs) := rfl

theorem weight_total (w : Plant) (raw : CtrTab) (sd : List GoodDigest) (xs : List Check) :
    weight w raw xs = totalProdWeight w raw (plain xs) (spec w) (states sd xs) *
      rootWeight w (plain xs) := by
  rw [weight_eq w raw sd, repPkWeight, totalProdWeight, mul_right_comm]

theorem weight_le (w : Plant) (raw : CtrTab) (xs : List Check) : weight w raw xs ≤ 1 :=
  (mul_le_mul' (repPkWeight_le_one ..) (allMergeWeight_le_one ..)).trans (by simp)

theorem weight_nil (w : Plant) (raw : CtrTab) : weight w raw [] = 1 := by
  unfold weight allMergeWeight
  rw [show plain [] = [] from rfl, repPkWeight_nil, one_mul]
  apply Finset.prod_eq_one
  intro i _
  rw [states_nil, mergeWeight_disclose, mergeWeight_init]

theorem weight_sign (w : Plant) (raw : CtrTab) (st : DetSt) (m : Message)
    (o : Option (MRVal × GoodDigest)) :
    weight w raw (signDone w raw st m o).2.checks = weight w raw st.checks := by
  rw [PkJ.signDone_checks]

theorem price_addr (w : Plant) (st : DetSt) (i : Key) (v : RawLane) :
    priceR1 w st (addr i v) = (states st.sd st.checks i).guessCharge := by
  rw [priceR1, baseGuessR1, key_addr]
  rfl

private theorem scale {g p h a b sv : ℝ≥0∞} (hp : p ≤ g) (hb : b ≤ 1)
    (F : BitVec 256 → Bool) (X Y : BitVec 256 → ℝ≥0∞)
    (he : ∀ y, Y y = X y * b)
    (step : ∀ s ≤ 1, g + s * (a * (1 - h)) ≤ PkE.nS +
      s * expectedValue ($ᵗ BitVec 256) (fun y => if F y then 0 else X y))
    (hsv : sv ≤ 1) :
    p + sv * (a * b * (1 - h)) ≤ PkE.nS + sv * expectedValue ($ᵗ BitVec 256) Y := by
  rw [mul_right_comm a, mul_comm (a * (1 - h)) b, ← mul_assoc sv b]
  refine (add_le_add hp le_rfl).trans ((step (sv*b) ((mul_le_mul' hsv hb).trans (by simp))).trans ?_)
  rw [mul_assoc, mul_comm b, ← expectedValue_mul_const]
  refine add_le_add le_rfl (mul_le_mul' le_rfl (expectedValue_mono _ fun y => ?_))
  rw [he]
  split <;> simp

theorem weight_step (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (hv : Valid st.sd st.checks)
    (q : Query) (hd : hMsgFrameM q = none) (hm : memo st q = none)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    priceR1 w st q + sv * (weight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256)
        (fun y => weight w raw (st.record (wordsOf w.sr raw) q y).checks) := by
  let W := wordsOf w.sr raw
  let old := states st.sd st.checks
  by_cases hp : Physical q
  · obtain ⟨i,v,rfl⟩ := hp
    rw [price_addr, weight_total w raw st.sd]
    refine scale le_rfl (rootWeight_le_one w (plain st.checks))
      (totalFlagMerge w raw (spec w) (project st) old i v)
      (fun y => totalProdWeight w raw (plain st.checks) (spec w)
        (Function.update old i ((old i).query v y))) _ ?_
      (totalProdWeight_step_merge w raw (spec w) hh hc (project st) old i (hv.groups i)
        v hm) hsv
    intro y
    rw [weight_total w raw st.sd, record_fresh st W hd hm]
    dsimp only
    rw [plain_shared, states_cons]
  · have hm' := memo_project hm
    rw [weight_eq w raw st.sd]
    refine scale (baseGuessR1_le_baseGuess w st.checks st.sd q) (allMergeWeight_le_one (spec w) old)
      (checkFlag w raw (outOrRepOrPkChecks w raw) (project st) q)
      (fun y => repPkWeight w raw ((project st).record W q y).checks) _ ?_
      (repWeight_step w raw hh hc (project st) q hd hm') hsv
    intro y
    rw [weight_eq w raw st.sd, plain_record _ _ q, if_neg hp, record_fresh st W hd hm]
    dsimp only
    rw [states_plain _ _ _ hp]

end
end ShrincsGolfCandidate.J8.Shared
