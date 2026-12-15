"""Compile the signer prerequisite Shape with a structural nodup proof.

Run with the pinned Lean environment, after building the imports listed in
Shape.lean. --emit prints the module with its original public declarations.
The source in submission/ is never written to.
"""
from pathlib import Path
import sys
import tempfile
from upper_signer import check
from upper_counter import CANDIDATE

BEFORE = 'theorem words_nodup : ∀ r < 15, (words r).Nodup := by decide +kernel'
AFTER = r"""private theorem cwList_nodup (cs : List Nat) (e : Nat) : (cwList cs e).Nodup := by
  induction cs generalizing e with
  | nil => rw [cwList]; split <;> simp
  | cons c cs ih =>
    rw [cwList,List.nodup_flatMap]
    constructor
    · intro x _
      exact List.Nodup.map (by intro a b h; exact (List.cons.inj h).2) (ih _)
    · apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
      intro a b hn
      apply List.disjoint_left.mpr
      intro x ha hb
      obtain ⟨u,_,hu⟩ := List.mem_map.mp ha
      obtain ⟨v,_,hv⟩ := List.mem_map.mp hb
      exact hn (List.cons.inj (hu.trans hv.symm)).1

theorem words_nodup : ∀ r < 15, (words r).Nodup := fun _ _ => cwList_nodup _ _"""


def main():
    source = (CANDIDATE / 'S2795/Shape.lean').read_text()
    if source.count(BEFORE) != 1:
        raise ValueError("Shape declaration changed")
    module = source.replace(BEFORE, AFTER)
    if '--emit' in sys.argv:
        print(module)
        return
    with tempfile.TemporaryDirectory() as tmp:
        result = check(Path(tmp), 'Shape', module + '\n#print axioms ShrincsGolfCandidate.S2795.words_nodup\n')
        if 'depends on axioms' not in result and 'does not depend on any axioms' not in result:
            raise RuntimeError("Missing axiom report")


if __name__ == '__main__':
    main()
