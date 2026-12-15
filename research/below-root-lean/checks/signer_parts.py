"""Emit SkelSign with the exhaustive path check in ranges of 64.

Use --head for SkelSignData.lean and no argument for SkelSign.lean.
Only use these files in a temporary import tree. Public declarations
are unchanged. The proof of verify_payload factors through a generic
Run and the enumeration for lane_ok is split across small intervals.
"""
import sys
from upper_counter import SIGN

s = SIGN.read_text()
start = s.index("set_option maxRecDepth 100000 in\nprivate theorem lane_ok")
end = s.index("theorem leaf_lt ", start)
new = []
sizes = [512,992,512,412]
for i,size in enumerate(sizes):
    parts = []
    for b in range(0,size,64):
        n = min(64,size-b)
        new.append(f"""set_option maxRecDepth 100000 in
private theorem part_{i}_{b} : ∀ x : Fin {n}, lane {i} ({b} + x.val) := by
  simp only [lane]
  decide +kernel
""")
        parts.append(f"""  by_cases h{b} : x.val < {b+n}
  · have e := part_{i}_{b} ⟨x.val - {b}, by omega⟩
    dsimp only at e
    rw [show {b} + (x.val - {b}) = x.val by omega] at e
    exact e
""")
    new.append(f"""private theorem row_{i} : ∀ x : Fin (N {i}), lane {i} x := by
  intro x
  have bound : x.val < {size} := x.isLt
{''.join(parts)}  omega
""")
new.append("""private theorem lane_ok : ∀ l : Fin 4, ∀ x : Fin (N l), lane l x := by
  intro l
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl|rfl|rfl|rfl
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
""")
whole = s[:start]+'\n'.join(new)+'\n'+s[end:]
a,b = whole.split('section VerifyFour\n')
header = a[a.index('namespace ShrincsGolfCandidate.'):a.index('theorem parent_eq ')]
for block in [
        'open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind compBlocks_pure)',
        'attribute [local irreducible] verifyIdeal keygenIdeal signIdeal',
        'open ShrincsGolfCandidate.S2795.Scheme (compBlocks_seqM evalWithAnswerFn_hQuery)',
        'open scoped BigOperators',
        'attribute [local irreducible] leavesM searchM makeTopM treeShape']:
    assert block in a
    header += block+'\n'
aux = r"""private theorem good_read {M : Type → Type} [Monad M]
    (dec : Option (Carry × Digest)) (join : Carry → Option Nat)
    (valid : Pos → Bool) (k : Digest → Nat → M Bool) (c : Carry)
    (d : Digest) (top : Nat) (hd : dec = some (c,d))
    (hj : join c = some top) (hp : valid d.1 = true) :
    HT.withDigest dec join valid k = k d top := by
  subst dec
  simp only [HT.withDigest,hj,hp,if_true]

private theorem verified_digest {M : Type → Type} [Monad M] {call : Block → M Answer}
    (u : Run call) (x : ParsedSig) (d : Digest) (a : Answer) (c : Carry)
    (top : Nat) (pk : PublicKey)
    (hd : decodeHMsg a = some (c,d))
    (hj : HT.joinTop x.2.2 c = some top)
    (hp : HT.padOK d.1 x.2.2 = true)
    (hv : u.out (levelsM call pk d.1 x.2.2 x.1.2.2.val top [0,1,2,3]
      (u.out (ftsVerifyM call d.route x.2.1.opening x.2.1.other))) = true) :
    u.out (HT.verifyDigest call pk x a) = true := by
  have hread := good_read (decodeHMsg a) (HT.joinTop x.2.2)
    (fun p => HT.padOK p x.2.2) (fun e => HT.verifyPath call pk x e.1 e.route)
    c d top hd hj hp
  unfold HT.verifyDigest
  unfold HT.verifyPath at hread ⊢
  exact (congrArg u.out hread).trans ((u.out_bind _ _).trans hv)

"""
proof = r"""  have hc := checked_fts h seed d.route
  dsimp only at hc
  refine verified_digest (run h) _ d _ _ _ pk hh ht (packed_padding fit) ?_
  change evalWithAnswerFn h (levelsM ask pk d.1 (packed d.1 o) (low (2^24) ctr).val
    (Path.topValue o) [0,1,2,3] (evalWithAnswerFn h (ftsVerifyM ask d.route
     (packFts (evalWithAnswerFn h (ftsSignM ask d.route seed))).opening
     (packFts (evalWithAnswerFn h (ftsSignM ask d.route seed))).other))) = true
  rw [hc,low]
  simpa only [Nat.mod_eq_of_lt hctr] using hv
"""
b = b.replace('theorem verify_payload ',aux+'theorem verify_payload ',1)
b = b[:b.index('  rw [HT.verifyDigest]')] + proof + b[b.index('\nend VerifyFour'):]
if '--head' in sys.argv:
    print(a+'end ShrincsGolfCandidate.Match.Tapered.Contest')
else:
    print('import ShrincsGolfCandidate.Match.Tapered.SkelSignData\n'+header+'\nsection VerifyFour\n'+b,end='')
