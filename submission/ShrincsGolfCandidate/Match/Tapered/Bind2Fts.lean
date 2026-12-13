import ShrincsGolfCandidate.Match.Tapered.SkelCorrFts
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

theorem verify_sign (h : Hash) (r : Route) (seed : Seed) :
    let sg := evalWithAnswerFn h (ftsSignM ask r seed)
    evalWithAnswerFn h (ftsVerifyM ask r sg.proof sg.other) = sg.roots :=
  (run h).verify_sign r seed

theorem sign_compressions (h : Hash) (r : Route) (seed : Seed) :
    compBlocks h (ftsSignM ask r seed) = 644385 :=
  (run h).sign_charge r seed

theorem verify_compressions (h : Hash) (r : Route) (o : Opening) (other : Node) :
    compBlocks h (ftsVerifyM ask r o other) = 464 :=
  (run h).verify_charge r o other

end ShrincsGolfCandidate.Match.Tapered.Contest
