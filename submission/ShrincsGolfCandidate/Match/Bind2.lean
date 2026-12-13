import ShrincsGolfCandidate.Match.SignFacts
import ShrincsGolfCandidate.Match.Bind2Wire
import ShrincsGolfCandidate.Match.Bind2Fts

/-!
# Binding of a whole signature (`Bind2.lean`)

The form of `S2795/RedHtMain.lean`. `verify_extract`: if a signature verifies under the honest public key, then a call of the verifier is a strike, or
the message hash gives a digest `g` that the signed digests cover, and the signature is `honestSig r g` byte for byte.
`forge_extract` is the strong form: a signature that the signer did not send gives a strike, or a covered digest from a new pair of salt and message.

`honestSig` is written with `mkSig`, as in `signAttemptM`. Left for the port: that the signer's search finds the values in `Vals`.
-/

namespace ShrincsGolfCandidate.S2769.Bind2

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Bind (SWords SCtrs lvls sibOf leafAt_lt leafIdx_top)
open ShrincsGolfCandidate.CodeW (covered)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wireHMsg_inj)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery ftsEdgeOff)
open ShrincsGolfCandidate.S2795.Red (asked Within within_bind within_hQuery getD_map_range)

/-! ### The honest signature -/

/-- Path node `j` above the sibling leaf, layer `l`, on the route of `p`. -/
def Vals.sib (v : Vals) (p : HTPos) (l j : Nat) : Node :=
  v.nd l (htTree l p.nat) (shallow l (p.leafAt l) + 1 + j) (leafIdx l (p.leafAt l) / 2 ^ (j + 1) ^^^ 1)

/-- Layer `l` as the signer sends it on the route of `p`. -/
def honestLayer (v : Vals) (sw : SWords) (sc : SCtrs) (p : HTPos) (l : Nat) : LayerOut where
  ctr := sc l (htTree l p.nat) (p.leafAt l)
  nonce := v.nc l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l) / 2)
  chains := (List.range (htL l)).map fun c =>
    v.cv l (htTree l p.nat) (p.leafAt l) c (htW l - 1 - ((sw l (htTree l p.nat) (p.leafAt l)).getD []).getD c 0)
  path := v.auth0 p l :: (List.range (lvls l (p.leafAt l) + 1)).map (v.sib p l)
  top := if l = 3 then (0, 0) else v.msg p (l + 1)

/-- Few-time part as the signer sends it. -/
def honestFts (v : Vals) (g : GoodDigest) : FtsOut where
  top := v.msg g.pos 0
  guard := v.gv g.pos.nat (g.owner 14) (g.ch.leaf 14) (19 - g.ch.digit 14 2)
  edges := (List.range 15).flatMap fun r => (List.range (roundL r)).map fun d =>
    v.ed g.pos.nat r (g.owner r) d (g.ch.leaf r / 2 ^ (roundL r - 1 - d) ^^^ 1) (cap r d - g.ch.digit r d)
  path := (List.range g.pos.uLog).map fun j => v.tr g.pos.nat j (g.owner 0 / 2 ^ j ^^^ 1)
  nonce := v.rn g.pos.nat (g.owner 0)

/-- **The signature of digest `g` with salt `r`.** -/
def honestSig (v : Vals) (sw : SWords) (sc : SCtrs) (r : MRVal) (g : GoodDigest) : ParsedSig :=
  mkSig r g.pos (honestFts v g) fun l => [honestLayer v sw sc g.pos 0, honestLayer v sw sc g.pos 1, honestLayer v sw sc g.pos 2,
    honestLayer v sw sc g.pos 3].getD l (honestLayer v sw sc g.pos 3)

/-- Top sibling of leaf `lf3` of the top tree, and its part that the digest must carry. -/
def Vals.topSib (v : Vals) (lf3 : Nat) : Node := v.nd 3 0 8 (leafIdx 3 lf3 / 2 ^ (lvls 3 lf3 + 1) ^^^ 1)
def carryOf (v : Vals) (lf3 : Nat) : Nat := (authTopStrip (v.topSib lf3)).2

theorem sib_top (v : Vals) (p : HTPos) : v.sib p 3 (lvls 3 (p.leafAt 3)) = v.topSib p.lf3.val := by
  unfold Vals.sib Vals.topSib
  rw [(leafIdx_top 3 (by decide) _ (leafAt_lt p 3 (by decide))).2, tree_three]; rfl

/-! ### Lists -/

theorem range_map_add {α : Type} (f : Nat → α) (a b : Nat) : (List.range a).map f ++ (List.range b).map (fun j => f (a + j)) = (List.range (a + b)).map f := by
  rw [List.range_add, List.map_append, List.map_map]; rfl
theorem range_map_five {α : Type} (f : Nat → α) (a b c d e : Nat) : (List.range a).map f ++ (List.range b).map (fun j => f (a + j)) ++
    (List.range c).map (fun j => f (a + b + j)) ++ (List.range d).map (fun j => f (a + b + c + j)) ++ (List.range e).map (fun j => f (a + b + c + d + j)) =
      (List.range (a + b + c + d + e)).map f := by simp only [range_map_add]
theorem edgeOff_list : (List.range 15).flatMap (fun r => (List.range (roundL r)).map fun d => ftsEdgeOff r + d) = List.range 46 := by decide +kernel

/-- The entries of `L` satisfy `P` at the places `a`, `a + 1`, ... -/
def At (P : Nat → Node → Prop) (a n : Nat) (L : List Node) : Prop := L.length = n ∧ ∀ i < n, P (a + i) (L.getD i 0)
theorem At.append {P : Nat → Node → Prop} {a n m : Nat} {A B : List Node} (h1 : At P a n A) (h2 : At P (a + n) m B) : At P a (n + m) (A ++ B) := by
  refine ⟨by rw [List.length_append, h1.1, h2.1], fun i hi => ?_⟩
  by_cases h : i < n
  · rw [List.getD_append _ _ _ _ (by rw [h1.1]; exact h)]; exact h1.2 i h
  · rw [List.getD_append_right _ _ _ _ (by rw [h1.1]; omega), h1.1]
    have := h2.2 (i - n) (by omega)
    rwa [show a + n + (i - n) = a + i by omega] at this
theorem At.range {P : Nat → Node → Prop} {a n : Nat} {f : Nat → Node} (h : ∀ i < n, P (a + i) (f i)) : At P a n ((List.range n).map f) :=
  ⟨by simp, fun i hi => by rw [getD_map_range f 0 hi]; exact h i hi⟩

/-! ### The parts fix the signature -/

/-- The top sibling from its matched bits: nothing else joins to it. -/
theorem top_strip {pkSum rem c t : Nat} {cur y : Node} (hc : c < HMSG_T)
    (hj : authTopJoin rem c = some t) (e : topJoin pkSum t cur = y) : authTopStrip y = (rem, c) :=
  top_strip_r5 hc hj e


section
variable {h : Hash} {v : Vals} {sd : List GoodDigest} {sw : SWords} {sc : SCtrs} {Q : Query → Prop}

/-- The path nodes of `sg` are those that the signer sends. -/
theorem sent_at {g : GoodDigest} {sg : ParsedSig} {authTop : Nat} {m : Nat → Node × Node} (hf : FtsOk v sd g sg)
    (ho : ∀ l < 4, LayerOk v sw sc g.pos sg authTop l (m l)) :
    At (fun j x => ∃ cur, sibAt g.pos sg j cur = x) 0 N_MERKLE (sentNodes (honestFts v g) fun l => [honestLayer v sw sc g.pos 0,
      honestLayer v sw sc g.pos 1, honestLayer v sw sc g.pos 2, honestLayer v sw sc g.pos 3].getD l (honestLayer v sw sc g.pos 3)) := by
  have seg : ∀ l < 4, At (fun j x => ∃ cur, sibAt g.pos sg j cur = x) (laySlot g.pos l) (layLen g.pos l) ((List.range (layLen g.pos l)).map (v.sib g.pos l)) :=
    fun l hl => At.range fun j hj => by
      have e := lvls_len l (g.pos.leafAt l)
      unfold layLen at hj
      rw [e] at hj
      have := (ho l hl).path j (by omega)
      rw [sibOf, if_neg (by rintro ⟨rfl, rfl⟩; rw [if_pos rfl] at hj; omega)] at this
      exact ⟨_, this⟩
  have low : ∀ l < 3, (honestLayer v sw sc g.pos l).path.drop 1 = (List.range (layLen g.pos l)).map (v.sib g.pos l) := fun l hl => by
    unfold layLen; rw [lvls_len, if_neg (by omega)]; rfl
  have last : ((honestLayer v sw sc g.pos 3).path.drop 1).dropLast = (List.range (layLen g.pos 3)).map (v.sib g.pos 3) := by
    unfold layLen; rw [lvls_len, if_pos rfl]
    change ((List.range (lvls 3 (g.pos.leafAt 3) + 1)).map (v.sib g.pos 3)).dropLast = _
    rw [List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat]; rfl
  have h0 : At (fun j x => ∃ cur, sibAt g.pos sg j cur = x) 0 g.pos.uLog (honestFts v g).path :=
    At.range fun j hj => by rw [Nat.zero_add]; exact ⟨_, hf.path j hj⟩
  have key := (((h0.append (by rw [Nat.zero_add]; exact seg 0 (by decide))).append (by rw [Nat.zero_add]; exact seg 1 (by decide))).append
    (by rw [Nat.zero_add]; exact seg 2 (by decide))).append (by rw [Nat.zero_add]; exact seg 3 (by decide))
  rw [show g.pos.uLog + layLen g.pos 0 + layLen g.pos 1 + layLen g.pos 2 + layLen g.pos 3 = N_MERKLE from laySlot_four g.pos, ← low 0 (by decide),
    ← low 1 (by decide), ← low 2 (by decide), ← last] at key
  exact key

/-- **All parts honest: the signature is `honestSig`.** Here the sent bits are fixed: top digits, stream, spare bit, remainders. -/
theorem sig_eq {g : GoodDigest} {sg : ParsedSig} {authTop c : Nat} {m : Nat → Node × Node} (he : Encodable sg) (hp : padOK g.pos sg = true)
    (hc : c < HMSG_T) (hj : authTopJoin sg.authTopRem c = some authTop) (hf : FtsOk v sd g sg) (ho : ∀ l < 4, LayerOk v sw sc g.pos sg authTop l (m l)) :
    sg = honestSig v sw sc sg.r g ∧ carryOf v g.pos.lf3.val = c := by
  have hst := top_strip hc hj (show topJoin (pkUnpackSum v.pk) authTop _ = v.topSib g.pos.lf3.val by
    have := (ho 3 (by decide)).path _ le_rfl
    rw [sibOf, if_pos ⟨rfl, rfl⟩] at this
    exact this.trans (sib_top v g.pos))
  refine ⟨?_, congrArg Prod.snd hst⟩
  obtain ⟨hhi, hstream⟩ := wire_back he.2.2.2.2.2.2 hp fun j hj => by have := (sent_at hf ho).2 j hj; rwa [Nat.zero_add] at this
  have hch : ∀ l < 4, (honestLayer v sw sc g.pos l).chains = (List.range (htL l)).map fun c => sg.chainLike (1 + (htChainOff l + c)) := fun l hl => by
    obtain ⟨ds, e, hc⟩ := (ho l hl).word
    refine List.map_congr_left fun c hc' => ?_
    rw [← Nat.add_assoc, hc c (List.mem_range.1 hc'), e]; rfl
  have hed : (honestFts v g).edges = (List.range 46).map fun i => sg.chainLike (1 + i) := by
    rw [← edgeOff_list, List.map_flatMap]
    change List.flatMap _ _ = _
    simp only [List.flatMap_def]
    congr 1
    refine List.map_congr_left fun r hr => ?_
    rw [List.map_map]
    refine List.map_congr_left fun d hd => ?_
    rw [Function.comp_apply, ← Nat.add_assoc, hf.edge r (List.mem_range.1 hr) d (List.mem_range.1 hd)]
  have hC : (honestFts v g).edges ++ (honestLayer v sw sc g.pos 0).chains ++ (honestLayer v sw sc g.pos 1).chains ++
      (honestLayer v sw sc g.pos 2).chains ++ (honestLayer v sw sc g.pos 3).chains = (List.range 132).map fun i => sg.chainLike (1 + i) := by
    rw [hed, hch 0 (by decide), hch 1 (by decide), hch 2 (by decide), hch 3 (by decide)]
    exact range_map_five (fun i => sg.chainLike (1 + i)) 46 21 22 21 22
  have hctr : sg.ctr = (honestSig v sw sc sg.r g).ctr := by
    funext l
    have := (ho l.val l.isLt).ctr
    rw [dif_pos l.isLt] at this
    rw [this]; fin_cases l <;> rfl
  have hnon : sg.nonce = (honestSig v sw sc sg.r g).nonce := by
    funext t
    have e : sg.nonce t = sg.non t.val := by unfold ParsedSig.non; rw [dif_pos t.isLt]
    rw [e]
    fin_cases t
    exacts [(ho 0 (by decide)).nonce, (ho 1 (by decide)).nonce, (ho 2 (by decide)).nonce, (ho 3 (by decide)).nonce, hf.nonce]
  have hrem : sg.auth0Rem = (honestSig v sw sc sg.r g).auth0Rem := by
    funext l
    have e : sg.auth0Rem l = sg.carried l.val := by unfold ParsedSig.carried; rw [dif_pos l.isLt]
    rw [e, (ho l.val l.isLt).rem]; fin_cases l <;> rfl
  have htop : sg.authTopRem = (honestSig v sw sc sg.r g).authTopRem := by
    have e : (honestLayer v sw sc g.pos 3).path.getLastD 0 = v.topSib g.pos.lf3.val := by
      unfold honestLayer
      rw [List.range_succ, List.map_append, List.map_singleton, ← List.cons_append, List.getLastD_concat, sib_top]
    change _ = (authTopStrip ((honestLayer v sw sc g.pos 3).path.getLastD 0)).1
    rw [e, hst]
  have hchains : sg.chains = (honestSig v sw sc sg.r g).chains := by
    funext i
    refine (chainLike_succ sg i).symm.trans (Eq.trans ?_ (congrArg (fun L => L.getD i.val 0) hC).symm)
    exact (getD_map_range (fun i => sg.chainLike (1 + i)) 0 i.isLt).symm
  have key : ∀ a b : ParsedSig, a.r = b.r → a.ctr = b.ctr → a.nonce = b.nonce → a.authTopRem = b.authTopRem → a.auth0Rem = b.auth0Rem → a.guard = b.guard →
      a.chains = b.chains → a.hi = b.hi → a.stream = b.stream → a = b := by
    rintro ⟨⟩ ⟨⟩ h1 h2 h3 h4 h5 h6 h7 h8 h9
    dsimp only at *
    subst h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl
  exact key _ _ rfl hctr hnon htop hrem hf.guard hchains hhi hstream

end

/-! ### The whole verifier -/

theorem verifyBody_extract
    {h : Hash} {Q : Query → Prop}
    {dec : Option ParsedSig} {qMsg : ParsedSig → Query} {decH : BitVec 256 → Option (GoodDigest × Nat)}
    {join : ParsedSig → Nat → Option Nat} {pad : GoodDigest → ParsedSig → Bool}
    {fts : GoodDigest → ParsedSig → OracleComp HashSpec (Node × Node)}
    {lay : GoodDigest → ParsedSig → Nat → Nat → Node × Node → OracleComp HashSpec (Option ((Node × Node) × PublicKey))}
    {pk : PublicKey}
    (hver : evalWithAnswerFn h (verifyBody dec qMsg decH join pad fts lay pk) = true)
    (hw : Within h Q (verifyBody dec qMsg decH join pad fts lay pk)) :
    ∃ sg gd carry authTop m0 m1 m2 m3 r1 r2 r3 m4,
      dec = some sg ∧
      Q (qMsg sg) ∧
      decH (h (qMsg sg)) = some (gd, carry) ∧
      join sg carry = some authTop ∧
      pad gd sg = true ∧
      Within h Q (fts gd sg) ∧
      evalWithAnswerFn h (fts gd sg) = m0 ∧
      Within h Q (lay gd sg authTop 0 m0) ∧
      evalWithAnswerFn h (lay gd sg authTop 0 m0) = some (m1, r1) ∧
      Within h Q (lay gd sg authTop 1 m1) ∧
      evalWithAnswerFn h (lay gd sg authTop 1 m1) = some (m2, r2) ∧
      Within h Q (lay gd sg authTop 2 m2) ∧
      evalWithAnswerFn h (lay gd sg authTop 2 m2) = some (m3, r3) ∧
      Within h Q (lay gd sg authTop 3 m3) ∧
      evalWithAnswerFn h (lay gd sg authTop 3 m3) = some (m4, pk) := by
  unfold verifyBody at hver hw
  rcases hdec : dec with _ | sg
  · rw [hdec] at hver; cases hver
  rw [hdec] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
  rw [within_bind, within_hQuery, evalWithAnswerFn_hQuery] at hw
  obtain ⟨hq, hw⟩ := hw
  rcases hm : decH (h (qMsg sg)) with _ | ⟨g, c⟩
  · rw [hm] at hver; cases hver
  rw [hm] at hver hw
  dsimp only at hver hw
  rcases hj : join sg c with _ | authTop
  · rw [hj] at hver; cases hver
  rw [hj] at hver hw
  dsimp only at hver hw
  rcases hpad : pad g sg with _ | _
  · rw [hpad] at hver; cases hver
  rw [hpad, Bool.not_true, if_neg (by decide)] at hver hw
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at hver
  rw [within_bind, within_bind] at hw
  obtain ⟨hwf, hw0, hw⟩ := hw
  generalize hm0 : evalWithAnswerFn h (fts g sg) = m0 at hver hw hw0
  rcases h0 : evalWithAnswerFn h (lay g sg authTop 0 m0) with _ | ⟨m1, r1⟩
  · rw [h0] at hver; cases hver
  rw [h0] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind] at hver
  rw [within_bind] at hw
  obtain ⟨hw1, hw⟩ := hw
  rcases h1 : evalWithAnswerFn h (lay g sg authTop 1 m1) with _ | ⟨m2, r2⟩
  · rw [h1] at hver; cases hver
  rw [h1] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind] at hver
  rw [within_bind] at hw
  obtain ⟨hw2, hw⟩ := hw
  rcases h2 : evalWithAnswerFn h (lay g sg authTop 2 m2) with _ | ⟨m3, r3⟩
  · rw [h2] at hver; cases hver
  rw [h2] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind] at hver
  rw [within_bind] at hw
  obtain ⟨hw3, _⟩ := hw
  rcases h3 : evalWithAnswerFn h (lay g sg authTop 3 m3) with _ | ⟨m4, pk'⟩
  · rw [h3] at hver; cases hver
  rw [h3] at hver
  have hpk : pk' = pk := beq_iff_eq.1 hver
  subst hpk
  exact ⟨sg, g, c, authTop, m0, m1, m2, m3, r1, r2, r3, m4,
    rfl, hq, hm, hj, hpad, hwf, hm0, hw0, h0, hw1, h1, hw2, h2, hw3, h3⟩

section
variable {h : Hash} {v : Vals} {sd : List GoodDigest} {sw : SWords} {sc : SCtrs} {Q : Query → Prop}

/-- Keep the query predicate abstract throughout the layer and signature arguments. -/
private theorem extract_within (hv : ∀ l tree lf ds, sw l tree lf = some ds → WotsOK l ds) {msg : Message} {sig : Sig}
    (hver : evalWithAnswerFn h (verifyIdeal v.pk msg sig) = true)
    (hw : Within h Q (verifyIdeal v.pk msg sig)) :
    Strike h v sd sw sc Q ∨
    ∃ r : MRVal, ∃ g, Q (wireHMsg (widen r) msg) ∧ decodeHMsgTarget (carryOf v) (h (wireHMsg (widen r) msg)) = some g ∧
      covered g.pos.U (signedAt sd g.pos) g.ch ∧ (∀ l < 4, (sw l (htTree l g.pos.nat) (g.pos.leafAt l)).isSome) ∧
      decodeSig sig = some (honestSig v sw sc r g) ∧ sig = encodeSig (honestSig v sw sc r g) := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  unfold verifyIdeal at hver hw
  obtain ⟨sg, g, c, authTop, m0, m1, m2, m3, r1, r2, r3, m4,
    hdec, hq, hm, hj, hpad, hwf, hm0, hw0, h0, hw1, h1, hw2, h2, hw3, h3⟩ :=
    verifyBody_extract hver hw
  obtain ⟨henc, hsig⟩ := encode_decode hdec
  -- from the root down
  have o3 := layer_back2 hn hv g.pos henc authTop (l := 3) (by decide) m3 hw3 h3 rfl
  have o2 := layer_back2 hn hv g.pos henc authTop (l := 2) (by decide) m2 hw2 h2 o3.pair
  have o1 := layer_back2 hn hv g.pos henc authTop (l := 1) (by decide) m1 hw1 h1 o2.pair
  have o0 := layer_back2 hn hv g.pos henc authTop (l := 0) (by decide) m0 hw0 h0 o1.pair
  have hf := fts_back hn g henc hwf (hm0.trans o0.pair)
  have ho : ∀ l < 4, LayerOk v sw sc g.pos sg authTop l ([m0, m1, m2, m3].getD l m3) := by
    intro l hl; interval_cases l
    exacts [o0, o1, o2, o3]
  have hct : c < HMSG_T := by
    unfold decodeHMsg at hm
    split_ifs at hm
    rw [← (Prod.mk.inj (Option.some.inj hm)).2]; exact Nat.mod_lt _ (by decide)
  obtain ⟨e, hcar⟩ := sig_eq henc hpad hct hj hf ho
  refine ⟨sg.r, g, hq, ?_, hf.cov, fun l hl => ?_, hdec.trans (congrArg some e), hsig.symm.trans (congrArg encodeSig e)⟩
  · unfold decodeHMsgTarget
    rw [hm]
    exact if_pos hcar.symm
  · obtain ⟨ds, e', _⟩ := (ho l hl).word
    rw [e']; rfl

/-- **Extraction.** `sw` and `sc` are the words and counters of the signed leaves, `sd` the signed digests; `covered ..` is `covL sd g`. -/
theorem verify_extract (hv : ∀ l tree lf ds, sw l tree lf = some ds → WotsOK l ds) {msg : Message} {sig : Sig}
    (hver : evalWithAnswerFn h (verifyIdeal v.pk msg sig) = true) :
    Strike h v sd sw sc (· ∈ asked h (verifyIdeal v.pk msg sig)) ∨
    ∃ r : MRVal, ∃ g, wireHMsg (widen r) msg ∈ asked h (verifyIdeal v.pk msg sig) ∧ decodeHMsgTarget (carryOf v) (h (wireHMsg (widen r) msg)) = some g ∧
      covered g.pos.U (signedAt sd g.pos) g.ch ∧ (∀ l < 4, (sw l (htTree l g.pos.nat) (g.pos.leafAt l)).isSome) ∧
      decodeSig sig = some (honestSig v sw sc r g) ∧ sig = encodeSig (honestSig v sw sc r g) := by
  exact extract_within (Q := (· ∈ asked h (verifyIdeal v.pk msg sig))) hv hver (fun _ hq => hq)

/-- **Strong form.** `log` lists what was signed: message, salt, digest. A verifying pair that the signer did not send gives a strike, or a covered
digest from a call of the message hash that no signature used. A second signature of a signed message needs another salt. -/
theorem forge_extract (hv : ∀ l tree lf ds, sw l tree lf = some ds → WotsOK l ds) {log : List (Message × MRVal × GoodDigest)}
    (hlog : ∀ x ∈ log, decodeHMsgTarget (carryOf v) (h (wireHMsg (widen x.2.1) x.1)) = some x.2.2) {msg : Message} {sig : Sig}
    (hver : evalWithAnswerFn h (verifyIdeal v.pk msg sig) = true) (hnew : ∀ x ∈ log, (x.1, encodeSig (honestSig v sw sc x.2.1 x.2.2)) ≠ (msg, sig)) :
    Strike h v sd sw sc (· ∈ asked h (verifyIdeal v.pk msg sig)) ∨
    ∃ r : MRVal, ∃ g, wireHMsg (widen r) msg ∈ asked h (verifyIdeal v.pk msg sig) ∧ decodeHMsgTarget (carryOf v) (h (wireHMsg (widen r) msg)) = some g ∧
      covered g.pos.U (signedAt sd g.pos) g.ch ∧ ∀ x ∈ log, wireHMsg (widen x.2.1) x.1 ≠ wireHMsg (widen r) msg := by
  refine (verify_extract hv hver).imp id fun ⟨r, g, hq, hd, hcov, _, _, e⟩ => ⟨r, g, hq, hd, hcov, fun x hx he => hnew x hx ?_⟩
  obtain ⟨e1, e2⟩ := wireHMsg_inj he
  replace e1 := widen_inj e1
  have e3 := hlog x hx
  rw [e1, e2, hd] at e3
  rw [e, e1, e2, Option.some.inj e3]

end

end ShrincsGolfCandidate.S2769.Bind2
