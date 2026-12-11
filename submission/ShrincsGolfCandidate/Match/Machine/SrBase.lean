import ShrincsGolfCandidate.S2795.Machine.Defs
import ShrincsGolfCandidate.Match.Machine.SrSort
import ShrincsGolfCandidate.Match.Machine.VmSafe

/-!
# Tree search `ms_search` (`match.s`): proof plan and shared predicates

**Goal.** For every table `T` of a tree, `ms_search` simulates `SearchP.searchP`: same hash calls in the same order, same result (a0 = 1 and the chosen tree in
the heap, or a0 = 0), within the own cycles counted by `bound.py`.

**Memory** (node `i` of the heap, 1 = root; depth `d` has row `d` of the table)
* state of `i`, 4 words at `MS_STATE + 32 i`: entries, half-steps made, last read entry, waiting partner + 1 (0: none). Second phase: word 1 = length of the complete list;
* entry `j` of `i`, 3 words at `ebase i + 24 j`: value, value, then four 16-bit fields: left index, right index, `nx` (next + 1 in its bucket), `us` (next + 1
  among the usable entries; a twin has bit 48);
* bucket `x` of `i`, 1 word: first + 1 (low half), last + 1 (high half). Lazy buckets (`nx`) and usable buckets (`us`) are two separate tables;
* `MS_ES`: indices of the used entries. `MS_HL`, `MS_HN`: complete list by left index. `MS_MARK`: known pairs of one left entry. `MS_SA`, `MS_SB`: sort arrays.

**Shared predicates**
* `EntAt s eb j e w`: entry `j` at base `eb` has value `e.v` and last word `w`, with `w % 2^32 = e.li + 2^16 e.ri`;
* `Chain f s eb l`: the field at bit `f` (32 or 48) of the entries in `l` leads through `l` in order and ends with 0. `Bkt f s a eb l`: the bucket word at `a` holds
  first and last of `l`;
* `LazyAt T s i st` for `st : PSt`: entries, counters, the buckets of the entries that the parent has read, and the waiting pairs `q` (the chain from word 3);
  then the same for both children;
* `DoneAt T s i es nF us`: entries `es`, complete length `nF`, and the usable list `us` in the usable buckets of `i`.

**Parts and loop invariants**
1. `ms_twins`. `SrSort` (pure), `SrSortBlk` (blocks), `SrSortRun` (loops). `so_step`: the rest of the output is the merge of the rests of two runs. `so_run`:
   output so far is a permutation with sorted runs of length `2 w`. `so_pass`: `Runs key w` of a permutation, the arrays swapped. `so_twin`: marks of a suffix.
2. Chains. `ms_link` = append to a `Bkt`; walk = `Chain` tail; `ms_base`, `ms_kids`, `ms_append`, `ms_pair`, `ms_next_pair` without its hash, `ms_read`
   (`newP` = the chain of the sibling bucket), `ms_mark` (loop over `MS_HN`).
3. Hash. `ms_hjoin` = `askP`, `ms_htip` = `tipP`, over `hash_merge_m` and `hout_nodem`.
4. Lazy phase. No stack: a node that has made an entry goes on as its parent (`ms_read` halves s0). So the statement is about `m1_look`, by induction on the tree:
   from `m1_look` at node `i` with `LazyAt i`, `SimRun` of `fillP` ends at `m1_pair` of `i` with a waiting pair, or at `m2_start`, with `LazyAt` of the new state.
   Nodes outside `i` unchanged, except that a failed node may stop anywhere below.
5. Second phase at one node. `m2_more` = `moreP`; `m2_x`, `m2_y` = `useP` over `pairsP` (invariant: rest of the left chain, rest of the right chain, `MS_ES` holds
   `out`); `ms_twins` and `m2_use` = `loneP`. Then the walk over the tree: from `m2_down` at `i` to `m2_next` at `i` is `batchP`, by induction on the tree.
6. Frame: `ms_search` entry, clearing loops, `m1_found` (twins of all nodes), `m2_root`, `ms_pick` (parents before children), `ms_ret`.

**Parallel work.** After 1 and 2: prover A takes 3 and 4, prover B takes 5, prover C takes 6. They meet in two statements about the same `LazyAt` and `DoneAt`:
* A to C and B: `SimRun` from `m1_look` at the root with `LazyAt 1 (init)` to `fillP ..`, ending at `m1_found` or `m2_start` with `LazyAt` of both children;
* B to C: `SimRun` from `m2_down` at node `i` with `LazyAt i st` to `batchP c tr k i st`, ending at `m2_next` with `DoneAt i`, children included.
B needs `ms_hjoin` and `ms_htip` only as statements, so A states part 3 first.

All statements are for any image and any base address with `CodeAt image base CODE`. The addresses in `lui` and the targets of calls come with the final images.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

/-- `ms_twins` from `slli a2,s9,3` to its return. Labels: `so_fill` 4, `so_pass` 9, `so_run` 11, `so_mid` 14, `so_end` 17, `so_step` 24, `so_left` 35, `so_right` 38,
`so_put` 40, `so_sorted` 48, `so_twin` 51, `so_ret` 65. -/
def CODE_sort : List (BitVec 32) := [
  0x003c9613#32, 0x10060063#32, 0x00050293#32, 0x00c50333#32, 0x00d2b023#32, 0x01868693#32, 0x00828293#32, 0xfe62eae3#32, 0x00800713#32, 0x08c77e63#32, 0x00000293#32, 0x00e287b3#32,
  0x00c7e463#32, 0x00060793#32, 0x00e78833#32, 0x00c86463#32, 0x00060813#32, 0x00550333#32, 0x00558e33#32, 0x00080293#32, 0x010586b3#32, 0x00f503b3#32, 0x00038793#32, 0x01050833#32,
  0x00033e83#32, 0x0003bf03#32, 0x02f37863#32, 0x0303f063#32, 0x000eb883#32, 0x000f3f83#32, 0x01f8ea63#32, 0x01f89e63#32, 0x008eb883#32, 0x008f3f83#32, 0x011fe863#32, 0x01de3023#32,
  0x00830313#32, 0x00c0006f#32, 0x01ee3023#32, 0x00838393#32, 0x008e0e13#32, 0xfade6ee3#32, 0xf8c2e2e3#32, 0x00050293#32, 0x00058513#32, 0x00028593#32, 0x00171713#32, 0xf69ff06f#32,
  0x00000893#32, 0x00c50633#32, 0xff860613#32, 0x02c57c63#32, 0x00053e83#32, 0x00853f03#32, 0x00850513#32, 0x000eb283#32, 0x000f3303#32, 0xfe6294e3#32, 0x008eb283#32, 0x008f3303#32,
  0xfc629ee3#32, 0x00100893#32, 0x011e8b23#32, 0x011f0b23#32, 0xfcdff06f#32, 0x00008067#32]

/-- Address of instruction `i` of a routine at `b`. -/
abbrev ad (b : Word) (i : Nat) : Word := b + BitVec.ofNat 64 (4 * i)

/-- The words at `a`, `a + 8`, .. are the numbers `ps`. -/
def Arr (s : MachineState) (a : Nat) (ps : List Nat) : Prop := ∀ i (h : i < ps.length), s.getMem (BitVec.ofNat 64 (a + 8 * i)) = BitVec.ofNat 64 ps[i]

/-- Value of the 24-byte entry `j` at base `eb` as one number: word 0 first, as the sort compares. -/
def keyAt (s : MachineState) (eb j : Nat) : Nat :=
  (s.getMem (BitVec.ofNat 64 (eb + 24 * j))).toNat * 2 ^ 64 + (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8))).toNat

end ShrincsGolfCandidate.S2769.Machine.Sr
