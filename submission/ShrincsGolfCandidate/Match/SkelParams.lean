import ShrincsGolfCandidate.Match.SkelSearch
import ShrincsGolfCandidate.S2795.Wire
import ShrincsGolfCandidate.S2795.FracCodec
import ShrincsGolfCandidate.Match.CodeWBase

/-!
# Parameters of S = 2,756: matched siblings, folded leaf, weighted middle words (255 ranks), no counter sent (`SkelParams.lean`)

The grouped PRF, Merkle reduction and matched-tree parameters are shared in SkelSearch. Source: `Next60Num.lean`. `SkelNum.lean` and `CovLoad.lean` compare them with the sheet of `NumParam.lean`. Names are those of `S2795/Params.lean`, `Layers.lean` and `Starts.lean`, so that 2,790 proofs port by copying; the
few-time codes are those of `CodeWBase.lean` (middle rounds: 255 ranks of weighted words), the query framing is that of `Wire.lean`. Nothing here is imported by a heavy table.
-/

namespace ShrincsGolfCandidate.S2769

open ShrincsGolf
export ShrincsGolfCandidate.S2795 (R_BITS RVal M_FTS REJ_CAP nodeLo0 nodeLo1 nodeHiBit seedNode rOfAns rAt skPrfOf skSeedOf
  START_MAX WOTS_LEAF_BLOCKS TAG_CIRCUIT TAG_PRF TAG_PRF_MSG TAG_H_MSG TAG_H_WOTS KIND_H_HT KIND_BGS_NODE KIND_BGS_MERKLE LIFETIME EARLY_CAP)
-- The few-time code with weighted middle words: `Choice` has 255 ranks in rounds 2 to 13 (`CodeW.card_choice`).
export ShrincsGolfCandidate.CodeW (ROUNDS roundL caps cap roundE roundN digitsOf nOwners child Choice owner Choice.leaf Choice.digits)

abbrev S_BYTES : Nat := 2756

/-! ### Trees and one-time codes, layer 0 at the bottom -/

/-- Leaves, deep leaves, height, first address bit. Four divides the deep and the shallow leaves. -/
def htDeep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def htHeight : Nat → Nat | 1 => 10 | _ => 9
def htBitOffset : Nat → Nat | 0 => 0 | 1 => 9 | 2 => 19 | _ => 28

/-- Chains, chain length, digit sum. -/
def htL : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def htW : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def htV : Nat → Nat | 0 => 441 | 1 => 397 | 2 => 441 | _ => 397
def htLeft (l : Nat) : Nat := (htL l + 1) / 2
def htRight (l : Nat) : Nat := htL l / 2

/-- Words with digit sum `htV l`; those that the signer takes (`skipOK`). -/
def N_HTX : Nat → Nat | 0 => 3678325644537860167151244618087285 | 1 => 3194032312224213006130468879363600 | 2 => 3678325644537860167151244618087285 | _ => 3194032312224213006130468879363600
def N_SKIP : Nat → Nat | 0 => 3651275060837418759234603033940030 | 1 => 3149627373765904546993620726510918 | 2 => 3651275060837418759234603033940030 | _ => 3149627373765904546993620726510918
/-- Carry of the counter search, and radix of the top digit of the rest of `auth0`. -/
def htCarryT : Nat → Nat | 0 => 48784 | 1 => 56181 | 2 => 48784 | _ => 56181
/-- Counter caps; a leaf has no hit with probability at most `2^-htB l`. **No layer sends a counter**: it is always 0, a digit of radix 1.
The signer tries other top pairs of the tree below instead, at most `mTop` of them. -/
def htMaxCtr : Nat → Nat | _ => 1
def htB : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
def failStrong : Nat → Nat | 0 => 614408 | 1 => 83 | 2 => 3 | _ => 1
def failWeak : Nat → Nat | 0 => 614408 | 1 => 146 | 2 => 13 | _ => 6
/-- `floor (2^24 / HI_A)`. -/
abbrev K_HIT_144 : Nat := 124275

/-! ### Node radices: chains `135*2^121`, guard step 1 `143*2^121`, Merkle nodes `135*2^120`. Nothing is hashed twice. -/

abbrev HI_1 : Nat := 143
abbrev MERKLE_RADIX : Nat := HI_A * 2 ^ 120
abbrev CHAIN_RADIX : Nat := HI_A * 2 ^ 121
abbrev STEP1_RADIX : Nat := HI_1 * 2 ^ 121
def InMerkle (x : Node) : Prop := x.toNat < MERKLE_RADIX
def InChain (x : Node) : Prop := x.toNat < CHAIN_RADIX
def InStep1 (x : Node) : Prop := x.toNat < STEP1_RADIX
instance (x : Node) : Decidable (InMerkle x) := inferInstanceAs (Decidable (x.toNat < MERKLE_RADIX))
instance (x : Node) : Decidable (InChain x) := inferInstanceAs (Decidable (x.toNat < CHAIN_RADIX))
instance (x : Node) : Decidable (InStep1 x) := inferInstanceAs (Decidable (x.toNat < STEP1_RADIX))

def chainNodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 121)
def step1NodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_1) * 2 ^ 121)
/-! ### Shared few-time merges (rounds 2 to 13)

In the middle rounds a round-`(r + 1)` owner `t` (a *child*) has eight incoming edges: owner `t / 8 + 64 * j` of round `r`, leaf `t % 8`, for the
*lanes* `j = 0 .. 7` (`CodeW.child`). All eight merge calls hash the same top pair of `t`. In a *shared* group (`smMasked r t`) the signer makes only
the five calls of lanes 3 to 7 (*raw* lanes); with `X = ans mod CHAIN_RADIX` and `Q = ans / CHAIN_RADIX`, lane `j ≥ 3` gets `X_j` (`mergeNodeOf`),
and the lanes 0, 1, 2 get the *synthesized* values `Y0 = syn A0 (H3, H4)`, `Y1 = syn A1 (H3, H5)`, `Y2 = syn A0 (H6, H7)` (`smSyn`; the same
formulas as `SmGrid.syn`, `SmGrid.output`). The verifier makes two calls on a synthesized lane. `smMasked` bounds the synthesized lanes of a path by
two in each of the blocks 2-5, 6-9, 10-13: a group is shared when fewer than two of the later lanes of its block (the top octal digits of `t`) are
synthesized. Other groups, and the rounds 0, 1 and 14, are as before (`chainNodeOf`). -/

/-- Remainder and quotient of a raw answer of a shared merge. -/
def mergeNodeOf (ans : BitVec 256) : Node := BitVec.ofNat 129 (ans.toNat % CHAIN_RADIX)
def mergeQuot (ans : BitVec 256) : Nat := ans.toNat / CHAIN_RADIX
/-- Grid constants: `CHAIN_RADIX / 2^64` and `CHAIN_RADIX / (2^135 / 135 / 2^64)`. -/
abbrev SM_B : Nat := 2 ^ 64
abbrev SM_S0 : Nat := 135 * 2 ^ 57
abbrev SM_S1 : Nat := 18225 * 2 ^ 50
def smA0 (q : Nat) : Nat := (q % SM_B) * SM_S0
def smA1 (q : Nat) : Nat := (q / SM_B) * SM_S1
/-- Offset map of a synthesized lane. -/
def smA : Nat → Nat → Nat | 1 => smA1 | _ => smA0
/-- Synthesized merge value from the raw answers `a` (hub side) and `b`. -/
def smSyn (A : Nat → Nat) (a b : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.toNat % CHAIN_RADIX + b.toNat % CHAIN_RADIX + mergeQuot b + A (mergeQuot a)) % CHAIN_RADIX)
/-- The two raw lanes behind a synthesized lane: `4 - Y0 - 3 - Y1 - 5`, `6 - Y2 - 7`. -/
def smFst : Nat → Nat | 2 => 6 | _ => 3
def smSnd : Nat → Nat | 0 => 4 | 1 => 5 | _ => 7
/-- Lane of a middle-round owner, and the owner of lane `j` above child `t`. -/
def smLane (ow : Nat) : Nat := ow / 64
def smOwner (t j : Nat) : Nat := t / 8 + 64 * j
/-- Later rounds of the block of round `r` (blocks 2-5, 6-9, 10-13). -/
def smRest (r : Nat) : Nat := 3 - (r - 2) % 4
/-- Synthesized lanes among the next `n` lanes of a path through child `t`: its octal digits from the top. -/
def smAhead (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => smAhead t n + (if t / 8 ^ (2 - n) % 8 < 3 then 1 else 0)
/-- The group above child `t` of round `r` is shared. -/
def smMasked (r t : Nat) : Bool := decide (2 ≤ r ∧ r < 14 ∧ smAhead t (smRest r) < 2)
/-- A path through owner `ow` of round `r` and its leaf `lf` pays a second merge call. -/
def smExtra (r ow lf : Nat) : Bool := smMasked r (child r ow lf) && decide (smLane ow < 3)
/-- The merge value of lane `j` of a shared group; `h j` is the raw answer of lane `j` (3 to 7). -/
def smValue (h : Nat → BitVec 256) (j : Nat) : Node :=
  if j < 3 then smSyn (smA j) (h (smFst j)) (h (smSnd j)) else mergeNodeOf (h j)

theorem mergeNodeOf_toNat (ans : BitVec 256) : (mergeNodeOf ans).toNat = ans.toNat % CHAIN_RADIX := by
  unfold mergeNodeOf; rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
theorem inChain_mergeNodeOf (ans : BitVec 256) : InChain (mergeNodeOf ans) := by
  unfold InChain; rw [mergeNodeOf_toNat]; exact Nat.mod_lt _ (by decide)
theorem smSyn_toNat (A : Nat → Nat) (a b : BitVec 256) :
    (smSyn A a b).toNat = (a.toNat % CHAIN_RADIX + b.toNat % CHAIN_RADIX + mergeQuot b + A (mergeQuot a)) % CHAIN_RADIX := by
  unfold smSyn; rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
theorem inChain_smSyn (A : Nat → Nat) (a b : BitVec 256) : InChain (smSyn A a b) := by
  unfold InChain; rw [smSyn_toNat]; exact Nat.mod_lt _ (by decide)
theorem inChain_smValue (h : Nat → BitVec 256) (j : Nat) : InChain (smValue h j) := by
  unfold smValue; split
  · exact inChain_smSyn _ _ _
  · exact inChain_mergeNodeOf _
/-- The raw lanes of a synthesized lane are raw lanes, and differ. -/
theorem smFst_snd (j : Nat) : 3 ≤ smFst j ∧ smFst j < 8 ∧ 3 ≤ smSnd j ∧ smSnd j < 8 ∧ smFst j ≠ smSnd j := by
  unfold smFst smSnd; split <;> split <;> simp_all
/-- No shared group outside the middle rounds. -/
theorem smMasked_round {r t : Nat} (h : smMasked r t = true) : 2 ≤ r ∧ r < 14 := by
  unfold smMasked at h; rw [decide_eq_true_eq] at h; exact ⟨h.1, h.2.1⟩
/-- Shared groups per round (350, 440, 512, 512 in each block): 16,326 merge calls less in one few-time build. -/
theorem smMasked_counts : (List.range 12).map (fun i => ((List.range 512).filter (smMasked (i + 2))).length) =
    [350, 440, 512, 512, 350, 440, 512, 512, 350, 440, 512, 512] := by decide +kernel
/-- The lanes that decide `smExtra` in a block: with the lanes `l 0 .. l 3` of a path in the block's four rounds, round `i` pays a second call
iff `l i < 3` and fewer than two of the later lanes are below 3. So a block pays at most two (the last two synthesized lanes). -/
theorem smExtra_lanes : ∀ l0 < 8, ∀ l1 < 8, ∀ l2 < 8, ∀ l3 < 8,
    ((List.range 4).filter fun i =>
      decide ([l0, l1, l2, l3].getD i 0 < 3) &&
        decide ((([l0, l1, l2, l3].drop (i + 1)).filter (· < 3)).length < 2)).length ≤ 2 := by
  decide +kernel

/-! ### Doubled hypertree leaves (per layer)

On a layer with `DBL l` the leaf is `H(H(fold block))`: the second call (`Scheme.Fold.wireLeaf2`, kind `KIND_WOTS_LEAF + 8`) hashes the
256-bit answer of the first, and the leaf lives in `HI_A * 2^119` values (`leafNodeOf`). A forger pays a fresh first call and a second call per
try. Every layer is off; switching one on changes numerals only. -/

/-- Doubled leaves, by layer. -/
def DBL : Nat → Bool | _ => true
/-- 1 on a doubled layer, else 0: the extra call of a leaf. -/
def dblN (l : Nat) : Nat := bif DBL l then 1 else 0
/-- Low bits of a leaf. -/
def leafLo (l : Nat) : Nat := bif DBL l then 119 else 120
def LEAF_RADIX (l : Nat) : Nat := bif DBL l then HI_A * 2 ^ 119 else MERKLE_RADIX
def InLeaf (l : Nat) (x : Node) : Prop := x.toNat < LEAF_RADIX l
/-- Radix of the top digit of the rest of `auth0`: the leaf range over the carry, rounded up (199 / 167 single, 100 / 84 doubled). -/
def htAuth0HiRadix (l : Nat) : Nat := (LEAF_RADIX l + htCarryT l * 2 ^ 104 - 1) / (htCarryT l * 2 ^ 104)
theorem htAuth0HiRadix_vals : htAuth0HiRadix 0 = 91 ∧ htAuth0HiRadix 1 = 79 ∧ htAuth0HiRadix 2 = 91 ∧ htAuth0HiRadix 3 = 79 := by decide +kernel
instance (l : Nat) (x : Node) : Decidable (InLeaf l x) := inferInstanceAs (Decidable (x.toNat < LEAF_RADIX l))
/-- The leaf node: `merkleNodeOf` on a single layer, 119 low bits on a doubled one. -/
def leafNodeOf (l : Nat) (ans : BitVec 256) : Node :=
  bif DBL l then BitVec.ofNat 129 ((ans.extractLsb' 0 119).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 119) else merkleNodeOf ans

theorem leafLo_le (l : Nat) : leafLo l ≤ 120 := by unfold leafLo; cases DBL l <;> decide
theorem leafRadix_eq (l : Nat) : LEAF_RADIX l = HI_A * 2 ^ leafLo l := by unfold LEAF_RADIX leafLo; cases DBL l <;> rfl
theorem leafRadix_le (l : Nat) : LEAF_RADIX l ≤ MERKLE_RADIX := by unfold LEAF_RADIX; cases DBL l <;> decide
theorem InLeaf.inMerkle {l : Nat} {x : Node} (h : InLeaf l x) : InMerkle x := lt_of_lt_of_le h (leafRadix_le l)
theorem inLeaf_of_single {l : Nat} (hl : DBL l = false) {x : Node} (h : InMerkle x) : InLeaf l x := by
  unfold InLeaf LEAF_RADIX; rw [hl]; exact h
theorem leafRadix_single {l : Nat} (hl : DBL l = false) : LEAF_RADIX l = MERKLE_RADIX := by unfold LEAF_RADIX; rw [hl]; rfl
theorem leafNodeOf_single {l : Nat} (h : DBL l = false) : leafNodeOf l = merkleNodeOf := by funext a; simp [leafNodeOf, h]
theorem leafLo_single {l : Nat} (h : DBL l = false) : leafLo l = 120 := by simp [leafLo, h]
theorem dblN_single {l : Nat} (h : DBL l = false) : dblN l = 0 := by simp [dblN, h]
theorem leafNodeOf_toNat (l : Nat) (ans : BitVec 256) :
    (leafNodeOf l ans).toNat = (ans.extractLsb' 0 (leafLo l)).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ leafLo l := by
  have key : ∀ k ≤ 120, (BitVec.ofNat 129 ((ans.extractLsb' 0 k).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ k)).toNat =
      (ans.extractLsb' 0 k).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ k := fun k hk => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have h1 := (ans.extractLsb' 0 k).isLt
    have h2 : (ans.extractLsb' 128 64).toNat % HI_A + 1 ≤ 135 := Nat.mod_lt _ (by decide)
    have h3 := Nat.mul_le_mul_right (2 ^ k) h2
    have h4 : 135 * 2 ^ k ≤ 135 * 2 ^ 120 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
    rw [Nat.succ_mul] at h3
    have : 135 * 2 ^ 120 < 2 ^ 129 := by decide
    omega
  unfold leafNodeOf leafLo; cases DBL l
  · exact key 120 le_rfl
  · exact key 119 (by decide)
theorem inLeaf_leafNodeOf (l : Nat) (ans : BitVec 256) : InLeaf l (leafNodeOf l ans) := by
  unfold InLeaf; rw [leafNodeOf_toNat, leafRadix_eq]
  have h1 := (ans.extractLsb' 0 (leafLo l)).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A + 1 ≤ HI_A := Nat.mod_lt _ (by decide)
  have h3 := Nat.mul_le_mul_right (2 ^ leafLo l) h2
  rw [Nat.succ_mul] at h3
  change _ < HI_A * 2 ^ leafLo l
  omega

/-! ### Chain starts: one polynomial over a prime field for up to twelve adjacent leaves. -/

def prf (n : Nat) : Nat := n / 12 * 13 + if n % 12 = 0 then 0 else n % 12 + 1

theorem prf_count : ∀ l < 4, (∑ g ∈ Finset.range (nGrps l), grpCalls l g) = prf (htN l) := by
  decide +kernel

theorem prf_bias : P_F ^ 25 * 2 ^ 126 ≤ 2 ^ (256 * 13) := by decide +kernel

theorem grp_bias (l g : Nat) :
    P_F ^ grpCoefs l g * 2 ^ 126 ≤ 2 ^ (256 * grpCalls l g) := by
  have h : ∀ m ≤ 12, P_F ^ (2 * m + 1) * 2 ^ 126 ≤ 2 ^ (256 * (m + 1)) := by decide +kernel
  exact h (grpLeaves l g) (Nat.min_le_left _ _)

/-! ### Message digest: 81 raw bits and fields of 50, 62 and 63 bits (`CodeW.Dig.p60`); the second and the third hold six middle ranks below 255 each -/

/-- Raw bits of the words 1 to 3 of the answer, above which the fields lie. -/
abbrev HMSG_R1 : Nat := 14
abbrev HMSG_R2 : Nat := 2
abbrev HMSG_R3 : Nat := 1
abbrev HMSG_BASE : Nat := 39 * 135 * 255 * 255 * 255
abbrev HMSG_MID : Nat := 255 ^ 6
abbrev HMSG_Q1 : Nat := 2 ^ 50 / HMSG_BASE
abbrev HMSG_Q2 : Nat := 2 ^ 62 / HMSG_MID
abbrev HMSG_Q3 : Nat := 2 ^ 63 / HMSG_MID
/-- Values of the part of the top sibling (without its 19 matched bits) that the digest carries. -/
abbrev HMSG_T : Nat := 108098
abbrev HMSG_K : Nat := HMSG_Q1 * HMSG_Q3 / HMSG_T
/-- Hash answers per digest and carry, for a position of weight 1. -/
abbrev HMSG_MULT : Nat := HMSG_Q2 * HMSG_K
theorem hmsg_constants : HMSG_K = 4002 ∧ HMSG_Q1 * HMSG_BASE < 2 ^ 50 ∧ HMSG_Q2 * HMSG_MID < 2 ^ 62 ∧ HMSG_Q3 * HMSG_MID < 2 ^ 63 := by
  decide +kernel

/-! ### Wire (the byte layout of the program: every field from the carries on starts on a byte)

* 1,995 bytes: low 120 bits of the guard value and of 132 chain values;
* 515 bytes containing 4,114 path bits, salt bits 88 through 91 and bit 120 of chain-like values 128 and 129.
* 52 bytes: low 104 bits of the rest of `auth0` of layers 0 to 3; 10 bytes: low 80 bits of the rest of the top sibling;
* 11 bytes: low 88 bits of the salt; 16 bytes: bit 120 of chain-like values 0 to 127;
* 157 bytes for one mixed-radix number.

The top four salt bits follow the path stream. The digit in their original position has radix one. -/

/-- 46 few-time edges, then 21, 22, 21, 22 hypertree chain values. -/
abbrev N_CHAINS : Nat := 132
abbrev N_MERKLE : Nat := 36
/-- Bits of the node stream. Every route uses the full stream. -/
abbrev STREAM_BITS : Nat := 4114
abbrev SMALL_BYTES : Nat := 157
/-! ### Salt length of the Match layer

The salt is a parameter of this layer: `SALT_BITS` bits, at most `R_BITS` (the frozen 97-bit salt field of the hash query, `S2795.Params`).
Salts of the layer are `MRVal`; the query takes them zero-extended (`widen`), which is injective, so domain separation is unchanged. -/
/-- Salt bits of the Match layer. -/
abbrev SALT_BITS : Nat := 92
theorem salt_le : SALT_BITS ≤ R_BITS := by decide
/-- Early-digest cap of the digest game: the Chernoff tail `e^-255` at `Q·q ≤ 2^(128 - SALT_BITS)` (`DetFMSalt`) needs at least
`2^(128 - SALT_BITS) + 2^(117 - SALT_BITS)` = 68,753,031,168 at 92. The last J9 window sets the cap below. -/
abbrev EARLY_CAPM : Nat := 71761947897
/-- High word of a salt in the machine (bits 64 and up), and the shift that clears the rest of that word. -/
abbrev SALT_HI : Nat := SALT_BITS - 64
abbrev SALT_SH : Nat := 128 - SALT_BITS
/-- Rate exponent of the digest game: one salt query is fresh with chance at most `2^-SALT_Q` (`DetFMSalt.detFMHyp_salt`). -/
abbrev SALT_Q : Nat := SALT_BITS - 1
/-- Sheet numerals of the early-tail weight `thE` below and above `Q = 2^96` (46 and 101 at salt 97). -/
abbrev TH_A : Nat := 46
abbrev TH_B : Nat := 100
/-- Salts of the Match layer, and the same as a residue. -/
abbrev MRVal : Type := BitVec SALT_BITS
abbrev MSalt : Type := ZMod (2 ^ SALT_BITS)
/-- First salt from an answer of the salt hash: its low `SALT_BITS` bits. -/
def rOfAnsM (ans : BitVec 256) : MRVal := ans.extractLsb' 0 SALT_BITS
/-- Salt of attempt `i`. -/
def rAtM (r0 : MRVal) (i : Nat) : MRVal := r0 + BitVec.ofNat SALT_BITS i
/-- The salt as the query's 97-bit field. -/
def widen (r : MRVal) : RVal := r.setWidth R_BITS
theorem widen_toNat (r : MRVal) : (widen r).toNat = r.toNat := by
  unfold widen; rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by decide) salt_le))
theorem widen_inj : Function.Injective widen := fun a b h => by
  have := congrArg BitVec.toNat h; rw [widen_toNat, widen_toNat] at this; exact BitVec.eq_of_toNat_eq this
theorem salt_hi_le : SALT_HI ≤ 33 := by decide
/-- The two 64-bit words of a widened salt in the message-hash query. -/
theorem widen_lo (r : MRVal) : (widen r).extractLsb' 0 64 = r.extractLsb' 0 64 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, widen_toNat]
theorem widen_hi (r : MRVal) : ((widen r).extractLsb' 64 33).setWidth 64 = (r.extractLsb' 64 SALT_HI).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, widen_toNat, Nat.shiftRight_eq_div_pow]
  have h := r.isLt
  have e : r.toNat / 2 ^ 64 < 2 ^ SALT_HI := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show SALT_HI + 64 = SALT_BITS by decide]; exact h
  rw [Nat.mod_eq_of_lt e, Nat.mod_eq_of_lt (lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) salt_hi_le))]
/-- Low bits of the salt on the wire; the top four bits follow the path stream. -/
abbrev SALT_LO : Nat := 88
/-! ### R5 public-key packing -/

/-- Residue modulus packed into the 16-byte public key: `pk = pk_sum + 5 * pk_hash`. -/
abbrev PK_R : Nat := 5

/-- Quotient modulus for the hash component of the 16-byte public key:
`PK_MOD = ⌊2^128 / 5⌋ = (2^128 - 1) / 5`. -/
abbrev PK_MOD : Nat := 2 ^ 128 / PK_R

/-- Exact divisibility identity: `5 * PK_MOD = 2^128 - 1`. -/
theorem pk_r_mul_mod : PK_R * PK_MOD = 2 ^ 128 - 1 := by decide

theorem pk_mod_pos : 0 < PK_MOD := by decide

/-- Residue of the top pair `(a, b)` packed into the public key:
symmetric sum modulo `5` of the unmatched top-sibling quotients `nd / 2^19`. -/
def pkSumOf (a b : Node) : Nat :=
  (a.toNat / 2 ^ mBit 3 1 + b.toNat / 2 ^ mBit 3 1) % PK_R

/-- Hash component of the public key (canonical full-modulus form): `ans mod PK_MOD`. -/
def pkHashOf (ans : BitVec 256) : Nat := ans.toNat % PK_MOD

/-- Pack `(pk_sum, pk_hash)` into the 16-byte public key `pk = pk_sum + 5 * pk_hash`. -/
def pkPack (sum hash : Nat) : PublicKey :=
  BitVec.ofNat 128 (sum % PK_R + PK_R * (hash % PK_MOD))

/-- Unpack the residue `pk_sum = pk mod 5`. -/
def pkUnpackSum (pk : PublicKey) : Nat := pk.toNat % PK_R

/-- Unpack the hash component `pk_hash = pk / 5`. -/
def pkUnpackHash (pk : PublicKey) : Nat := pk.toNat / PK_R

theorem pkSumOf_comm (a b : Node) : pkSumOf a b = pkSumOf b a := by
  unfold pkSumOf; rw [Nat.add_comm]

theorem pkSumOf_lt (a b : Node) : pkSumOf a b < PK_R :=
  Nat.mod_lt _ (by decide)

theorem pkHashOf_lt (ans : BitVec 256) : pkHashOf ans < PK_MOD :=
  Nat.mod_lt _ pk_mod_pos

theorem pkPack_toNat (sum hash : Nat) :
    (pkPack sum hash).toNat = sum % PK_R + PK_R * (hash % PK_MOD) := by
  unfold pkPack
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 : sum % PK_R < PK_R := Nat.mod_lt _ (by decide)
  have h2 : hash % PK_MOD + 1 ≤ PK_MOD := Nat.mod_lt _ pk_mod_pos
  have h3 : PK_R * (hash % PK_MOD + 1) ≤ PK_R * PK_MOD := Nat.mul_le_mul_left PK_R h2
  have h4 : PK_R * PK_MOD = 2 ^ 128 - 1 := pk_r_mul_mod
  rw [Nat.mul_add, Nat.mul_one] at h3
  omega

theorem pkUnpackSum_pkPack (sum hash : Nat) :
    pkUnpackSum (pkPack sum hash) = sum % PK_R := by
  unfold pkUnpackSum
  rw [pkPack_toNat, Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem pkUnpackHash_pkPack (sum hash : Nat) :
    pkUnpackHash (pkPack sum hash) = hash % PK_MOD := by
  unfold pkUnpackHash
  rw [pkPack_toNat, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]

theorem pkPack_eq_iff (a b a' b' : Node) (x x' : BitVec 256) :
    pkPack (pkSumOf a b) (pkHashOf x) = pkPack (pkSumOf a' b') (pkHashOf x') ↔
      pkSumOf a b = pkSumOf a' b' ∧ pkHashOf x = pkHashOf x' := by
  constructor
  · intro h
    have hs := congrArg pkUnpackSum h
    have hh := congrArg pkUnpackHash h
    rw [pkUnpackSum_pkPack, pkUnpackSum_pkPack,
      Nat.mod_eq_of_lt (pkSumOf_lt a b), Nat.mod_eq_of_lt (pkSumOf_lt a' b')] at hs
    rw [pkUnpackHash_pkPack, pkUnpackHash_pkPack,
      Nat.mod_eq_of_lt (pkHashOf_lt x), Nat.mod_eq_of_lt (pkHashOf_lt x')] at hh
    exact ⟨hs, hh⟩
  · rintro ⟨hs, hh⟩; rw [hs, hh]


/-- Bind the final answer to the symmetric residue of the original top pair. -/
def pkRootOf (p : Node × Node) (ans : BitVec 256) : PublicKey :=
  pkPack (pkSumOf p.1 p.2) (pkHashOf ans)

theorem pkRootOf_sum (p : Node × Node) (ans : BitVec 256) :
    pkUnpackSum (pkRootOf p ans) = pkSumOf p.1 p.2 := by
  rw [pkRootOf, pkUnpackSum_pkPack, Nat.mod_eq_of_lt (pkSumOf_lt _ _)]

/-- Radix of the top digit of the rest of the top sibling, above its low 80 bits. -/
abbrev AUTH_TOP_HI : Nat := 524
abbrev OFF_STREAM : Nat := 120 * (1 + N_CHAINS)
/-- Two bits after the stream: bit 120 of chain-like values 128 and 129. -/
abbrev OFF_BIT : Nat := OFF_STREAM + STREAM_BITS + 4
abbrev OFF_CARRY : Nat := OFF_BIT + 2
abbrev OFF_TOP : Nat := OFF_CARRY + 4 * 104
abbrev OFF_SALT : Nat := OFF_TOP + 80
abbrev OFF_MID : Nat := OFF_SALT + SALT_LO
abbrev OFF_SMALL : Nat := OFF_MID + 128
theorem wire_bits : OFF_SMALL + 8 * SMALL_BYTES = 8 * S_BYTES := by decide
/-- The carries start on byte 2,510, the mixed-radix number on byte 2,599. -/
theorem wire_bytes : OFF_CARRY = 8 * 2510 ∧ OFF_MID = 20664 ∧ OFF_SMALL = 8 * 2599 := by decide

/-- Radices: 4 counters (all of radix 1), 5 nonces, 5 top digits of carried remainders, 3 chain bits (values 130..132), a unit radix, guard, chains, path nodes. -/
def smallRad : List Nat :=
  [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3, mNonce 0, mNonce 1, mNonce 2, mNonce 3, mNonce 4, AUTH_TOP_HI,
   htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3, 2 ^ 3, 1, HI_1]
  ++ List.replicate N_CHAINS HI_A ++ List.replicate N_MERKLE HI_A
theorem smallRad_length : smallRad.length = 185 := by decide +kernel
theorem smallRad_prod : smallRad.prod ≤ 2 ^ (8 * SMALL_BYTES) := by decide +kernel
/-- Every remainder fits its low bits and top digit. -/
theorem carried_fit : MERKLE_RADIX / (PK_R * 2 ^ mBit 3 1) ≤ HMSG_T * (AUTH_TOP_HI * 2 ^ 80) ∧
    ∀ l < 4, LEAF_RADIX l ≤ htCarryT l * (htAuth0HiRadix l * 2 ^ 104) := by decide +kernel

/-! ### Budgets -/

abbrev VERIFY_COMPS : Nat := 2248 + 6 + (dblN 0 + dblN 1 + dblN 2 + dblN 3)
theorem verify_comps_le_limit : VERIFY_COMPS * 5024 ≤ 4121 * S_BYTES := by decide
/-- Compressions of `keygenIdeal` outside the search. -/
abbrev KEYGEN_LEAVES : Nat := 412 * (22 * 42 + 1 + dblN 3) + prf (htN 3)

end ShrincsGolfCandidate.S2769
