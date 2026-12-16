import CodeWLowerAdaptive
import LayerPrice

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Contest
open S2795.Red (asked)
namespace Ring
namespace Adaptive
set_option autoImplicit false
set_option Elab.async false

/-- An actual tag-8 word block encodes its layer in bits 8–9.
This is a statement about exact oracle inputs, not about their outputs. -/
theorem actual_word_query_layer (p : Pos) (l ctr : Nat) (roots : Node × Node)
    (hl : l < 4) :
    (asQuery (HT.wordBlock p l ctr roots)).2.toNat % 1024 / 256 = l := by
  change (HT.wordBlock p l ctr roots).toNat % 1024 / 256 = l
  have low (v w : Nat) :
      (8 + 256 * (l + 4 * v + 2^96 * w)) % 1024 / 256 = l := by
    have he : 8 + 256 * (l + 4 * v + 2^96 * w) =
        (8 + 256 * l) + 1024 * (v + 2^94 * w) := by ring
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show 8 + 256 * l < 1024 by omega)]
    omega
  rw [HT.wordBlock, HT.block, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (show 1024 ∣ 2^512 by decide)]
  exact low _ _

/-- A shared address among actual word witnesses is layer-consistent. -/
theorem actual_word_layer_unique (p p' : Pos) (l l' ctr ctr' : Nat)
    (roots roots' : Node × Node) (hl : l < 4) (hl' : l' < 4)
    (he : asQuery (HT.wordBlock p l ctr roots) =
      asQuery (HT.wordBlock p' l' ctr' roots')) : l = l' := by
  have h := actual_word_query_layer p l ctr roots hl
  rw [he, actual_word_query_layer p' l' ctr' roots' hl'] at h
  exact h.symm

/-- The same local sibling fixes carry. The digit equality is separate. -/
theorem word_pair_eq_of_digits_and_local_sibling {l : Nat} (hl : l < 4)
    {a b : Answer} {ds : List Nat} {ca cb : Nat} {sa sb : HTFields} {sib : Node}
    (ha : HT.decodeWord l a = some (ds,ca))
    (hb : HT.decodeWord l b = some (ds,cb))
    (hsa : HT.joinLeaf sa l ca = some sib)
    (hsb : HT.joinLeaf sb l cb = some sib) : (ds,ca) = (ds,cb) := by
  have hc := (leaf_carry hl ha hsa).1.symm.trans (leaf_carry hl hb hsb).1
  rw [hc]

/-- Reusing the address of a realized reference signing read cannot
supply a clear word. This says nothing about a separate erased evaluator. -/
theorem not_clear_of_realized_attempt_read (h : Hash) (seed : Seed) (q : Query)
    (t : Contest.Top) (ht : evalWithAnswerFn h (makeTopM seed) = some t)
    (hv : ∃ i d, q ∈ asked h (attemptM seed t (counterNonce i) d)) :
    ¬ Clear h seed q := by
  intro hc
  obtain ⟨i,d,hi⟩ := hv
  exact (hc.2.2 t ht).2 i d hi

#print axioms actual_word_query_layer
#print axioms actual_word_layer_unique
#print axioms word_pair_eq_of_digits_and_local_sibling
#print axioms not_clear_of_realized_attempt_read

end Adaptive
end Ring
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
