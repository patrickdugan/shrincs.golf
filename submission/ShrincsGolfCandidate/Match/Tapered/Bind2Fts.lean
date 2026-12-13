import ShrincsGolfCandidate.Match.Tapered.SkelCodec
import ShrincsGolfCandidate.S2795.Scheme

/-! Interpret the tapered one-block programs in the contest oracle and
count exactly the same blocks as the base signing and verification proofs. -/

namespace ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolf OracleComp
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

end ShrincsGolfCandidate.Match.Tapered.Contest
