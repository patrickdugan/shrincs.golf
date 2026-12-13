import ShrincsGolfCandidate.Match.Tapered.SkelCodec
import ShrincsGolfCandidate.S2795.Scheme

/-! Interpret the tapered one-block programs in the contest oracle and
count exactly the same blocks as the base signing and verification proofs. -/

namespace ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolf OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_pure compBlocks_bind compBlocks_hQuery)

def asQuery (b : Block) : Query := ⟨0, b⟩

def ask (b : Block) : OracleComp HashSpec Answer := hQuery (asQuery b)

def run (h : Hash) : Run ask where
  out := evalWithAnswerFn h
  charge := compBlocks h
  out_pure := evalWithAnswerFn_pure h
  out_bind := evalWithAnswerFn_bind h
  charge_pure := compBlocks_pure h
  charge_bind := compBlocks_bind h
  one b := compBlocks_hQuery h (asQuery b)

theorem wire_injective {s t : Site} {a b c d : Node} (hs : s.Valid) (ht : t.Valid)
    (e : asQuery (wire s a b) = asQuery (wire t c d)) : s = t ∧ a = c ∧ b = d := by
  apply wire_inj hs ht
  exact eq_of_heq (Sigma.mk.inj e).2

private theorem out_eq (h : Hash) {α : Type} (x : OracleComp HashSpec α) :
    (run h).out x = evalWithAnswerFn h x := rfl

private theorem charge_eq (h : Hash) {α : Type} (x : OracleComp HashSpec α) :
    (run h).charge x = compBlocks h x := rfl

attribute [local irreducible] ftsSignM ftsVerifyM

theorem verify_sign (h : Hash) (r : Route) (seed : Seed) :
    let sg := evalWithAnswerFn h (ftsSignM ask r seed)
    evalWithAnswerFn h (ftsVerifyM ask r sg.proof sg.other) = sg.roots := by
  simpa only [out_eq] using (run h).verify_sign r seed

theorem roots_eq (h : Hash) (r t : Route) (hp : r.pos = t.pos) (seed : Seed) :
    (evalWithAnswerFn h (ftsSignM ask r seed)).roots =
    (evalWithAnswerFn h (ftsSignM ask t seed)).roots := by
  simpa only [out_eq] using (run h).same_roots r t hp seed

theorem sign_compressions (h : Hash) (r : Route) (seed : Seed) :
    compBlocks h (ftsSignM ask r seed) = 644385 := by
  simpa only [charge_eq, FTS_BUILD] using (run h).sign_charge r seed

theorem verify_compressions (h : Hash) (r : Route) (o : Opening) (other : Node) :
    compBlocks h (ftsVerifyM ask r o other) = 464 := by
  simpa only [charge_eq, FTS_VERIFY] using (run h).verify_charge r o other

def verifyIdeal (pk : BitVec 128) (msg : BitVec 256) (s : Sig) : OracleComp HashSpec Bool :=
  HT.verifyIdeal ask pk msg s

attribute [local irreducible] HT.verifyIdeal

theorem verify_comps (h : Hash) (pk : BitVec 128) (msg : BitVec 256) (s : Sig) :
    compBlocks h (verifyIdeal pk msg s) ≤ 2254 := by
  simpa only [charge_eq, verifyIdeal, verify_comps_le_limit.1] using
    (run h).verify_ideal_charge pk msg s

theorem verify_comps_limit (h : Hash) (pk : BitVec 128) (msg : BitVec 256) (s : Sig) :
    5024 * compBlocks h (verifyIdeal pk msg s) ≤ 4121 * SZ := by
  have hv := verify_comps h pk msg s
  unfold SZ
  omega


/-- Each accepted digest has the same number of preimages for an
arbitrary target carry chosen separately at each hypertree position. -/
theorem card_target_digest (t : Pos → Carry) (d : Digest) :
    (Finset.univ.filter (fun a : Answer => decodeHMsgTarget t a = some d)).card = copies := by
  have hn : (Finset.univ : Finset (Fin copies)).card = copies := by
    rw [Finset.card_univ, Fintype.card_fin]
  refine Eq.trans (Eq.symm ?_) hn
  apply Finset.card_bij (fun i _ => answerOf (t d.1) d i)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (target_spec _ _ _).mpr ⟨i,rfl⟩⟩
  · intro i _ j _ e
    exact (answer_inj e).2.2
  · intro a ha
    obtain ⟨i,hi⟩ := (target_spec _ _ _).mp (Finset.mem_filter.mp ha).2
    exact ⟨i, Finset.mem_univ _, hi⟩

private theorem card_filtered {α β : Type} [Fintype α] [Fintype β] (f : α → β)
    (P : β → Prop) [DecidablePred P] (h : ∀ x y, f x = f y → x = y)
    (hf : ∀ b, P b ↔ ∃ x, f x = b) :
    (Finset.univ.filter P).card = Fintype.card α := by
  rw [← Finset.card_univ]
  symm
  apply Finset.card_bij (fun x _ => f x)
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf _).mpr ⟨x,rfl⟩⟩
  · intro x _ y _ e
    exact h x y e
  · intro a ha
    obtain ⟨x,hx⟩ := (hf a).mp (Finset.mem_filter.mp ha).2
    exact ⟨x, Finset.mem_univ x, hx⟩

theorem card_target (t : Pos → Carry) :
    (Finset.univ.filter (fun a : Answer => (decodeHMsgTarget t a).isSome)).card =
      positions * routes * copies := by
  refine (card_filtered (targetAnswer t) (fun a => (decodeHMsgTarget t a).isSome)
    (target_bijection t).1 (fun a => Option.isSome_iff_exists.trans ((target_bijection t).2 a))).trans ?_
  simp only [Digest, Pos, Fintype.card_prod, Fintype.card_fin]

theorem target_rate (t : Pos → Carry) :
    2^256 ≤ (HMSG_T+1) *
      (Finset.univ.filter (fun a : Answer => (decodeHMsgTarget t a).isSome)).card := by
  rw [card_target, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact digest_mass.2.2.2.2

private theorem share_bound (k : Nat) (hk : 2^256 ≤ (HMSG_T+1) * k) :
    (1:ENNReal) / ((HMSG_T+1 : Nat) : ENNReal) ≤ (k : ENNReal) / ((2^256 : Nat) : ENNReal) := by
  have hn : ((HMSG_T+1 : Nat) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have hd : ((2^256 : Nat) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  rw [ENNReal.div_le_iff hn (ENNReal.natCast_ne_top _), mul_comm, div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
  rw [ENNReal.le_div_iff_mul_le (Or.inl hd) (Or.inl (ENNReal.natCast_ne_top _)), one_mul,
      ← Nat.cast_mul]
  exact Nat.cast_le.mpr hk

/-- One fresh answer at an arbitrary target table. The retry loop also
has to account for attempts excluded by earlier failures. -/
theorem target_probability (t : Pos → Carry) :
    (1 : ENNReal) / ((HMSG_T+1 : Nat) : ENNReal) ≤
      Pr[fun a => (decodeHMsgTarget t a).isSome | $ᵗ Answer] := by
  rw [probEvent_uniformSample, Fintype.card_bitVec]
  exact share_bound _ (target_rate t)

theorem digest_probability (t : Pos → Carry) (d : Digest) :
    Pr[fun a => decodeHMsgTarget t a = some d | $ᵗ Answer] =
    (copies : ENNReal) / ((2^256 : Nat) : ENNReal) := by
  rw [probEvent_uniformSample, Fintype.card_bitVec, card_target_digest]

end ShrincsGolfCandidate.Match.Tapered.Contest
