import ShrincsGolfCandidate.Match.SmHistory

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
