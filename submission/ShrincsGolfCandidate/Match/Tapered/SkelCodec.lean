import ShrincsGolfCandidate.Match.Tapered.SkelCorrFts

/-! Canonical mixed-radix encoding for the single-hash leaf parameters.
The first field of a pair is always least significant. -/
namespace ShrincsGolfCandidate.Match.Tapered
set_option Elab.async false

structure Radix (α : Type) where
  size : Nat
  pack : α → Fin size
  read : Fin size → α
  unpack_pack : ∀ a, read (pack a) = a
  pack_unpack : ∀ i, pack (read i) = i

namespace Radix
variable {α β : Type}

def digit (r : Nat) : Radix (Fin r) := ⟨r, id, id, fun _ => rfl, fun _ => rfl⟩

def pair {a b : Nat} (x : Fin a) (y : Fin b) : Fin (a*b) :=
  ⟨x.val + a*y.val, by
    have h := Nat.mul_le_mul_left a y.isLt
    rw [Nat.mul_succ] at h
    omega⟩

def split {a b : Nat} (z : Fin (a*b)) : Fin a × Fin b :=
  (⟨z.val % a, Nat.mod_lt (y := a) _ (by
    apply Nat.pos_of_ne_zero
    intro h
    have h0 : a*b = 0 := by simp [h]
    have := z.isLt
    omega)⟩, ⟨z.val/a, Nat.div_lt_of_lt_mul z.isLt⟩)

theorem split_pair {a b : Nat} (x : Fin a) (y : Fin b) :
    split (pair x y) = (x, y) := by
  apply Prod.ext <;> apply Fin.ext
  · exact (Nat.add_mul_mod_self_left x.val a y.val).trans (Nat.mod_eq_of_lt x.isLt)
  · change (x.val + a*y.val)/a = y.val
    rw [Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt), Nat.div_eq_of_lt x.isLt, Nat.zero_add]

theorem pair_split {a b : Nat} (z : Fin (a*b)) :
    pair (split z).1 (split z).2 = z :=
  Fin.ext (Nat.mod_add_div z.val a)

def prod (a : Radix α) (b : Radix β) : Radix (α × β) where
  size := a.size * b.size
  pack x := pair (a.pack x.1) (b.pack x.2)
  read z := (a.read (split z).1, b.read (split z).2)
  unpack_pack x := by rw [split_pair, a.unpack_pack, b.unpack_pack]
  pack_unpack z := by rw [a.pack_unpack, b.pack_unpack, pair_split]

def map (a : Radix α) (f : α → β) (g : β → α)
    (fg : ∀ y, f (g y) = y) (gf : ∀ x, g (f x) = x) : Radix β where
  size := a.size
  pack y := a.pack (g y)
  read i := f (a.read i)
  unpack_pack _ := by rw [a.unpack_pack, fg]
  pack_unpack _ := by rw [gf, a.pack_unpack]

def vec (r : Nat) : (n : Nat) → Radix (Fin n → Fin r)
  | 0 => ⟨1, fun _ => 0, fun _ => Fin.elim0, fun _ => by funext i; exact i.elim0,
      fun _ => by apply Fin.ext; omega⟩
  | n+1 => ((digit r).prod (vec r n)).map
      (fun x => Fin.cases x.1 x.2)
      (fun f => (f 0, fun i => f i.succ))
      (by intro f; funext i; cases i using Fin.cases <;> rfl)
      (by intro x; rfl)

theorem vec_size (r n : Nat) : (vec r n).size = r^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change r * (vec r n).size = r^(n+1)
    rw [ih, Nat.pow_succ']

def toBits (a : Radix α) {n : Nat} (_ : a.size ≤ 2^n) (x : α) : BitVec n :=
  BitVec.ofNat n (a.pack x).val

def fromBits (a : Radix α) {n : Nat} (s : BitVec n) : Option α :=
  if h : s.toNat < a.size then some (a.read ⟨s.toNat, h⟩) else none

theorem roundtrip (a : Radix α) {n : Nat} (h : a.size ≤ 2^n) (x : α) :
    a.fromBits (a.toBits h x) = some x := by
  have e : (a.toBits h x).toNat = (a.pack x).val := by
    rw [toBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (a.pack x).isLt h)]
  simp only [fromBits, e, dif_pos (a.pack x).isLt, a.unpack_pack]

theorem unique (a : Radix α) {n : Nat} (h : a.size ≤ 2^n) {s : BitVec n} {x : α}
    (e : a.fromBits s = some x) : a.toBits h x = s := by
  unfold fromBits at e
  split at e
  · cases e
    rw [toBits, a.pack_unpack]
    apply BitVec.eq_of_toNat_eq
    exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt s.isLt)
  · contradiction

end Radix

open Radix
local infixr:35 " ×ᵣ " => Radix.prod

abbrev FtsFields := Fin merkleRadix × Fin guardRadix × (Fin 49 → Fin chainRadix)

def ftsFields : Radix FtsFields :=
  digit merkleRadix ×ᵣ digit guardRadix ×ᵣ vec chainRadix 49

abbrev Header := Fin (2^SALT_BITS) × Fin (2^SCAN_BITS) × Fin (2^24)
def header : Radix Header :=
  digit (2^SALT_BITS) ×ᵣ digit (2^SCAN_BITS) ×ᵣ digit (2^24)

abbrev Four (r : Nat → Nat) := Fin (r 0) × Fin (r 1) × Fin (r 2) × Fin (r 3)
def four (r : Nat → Nat) : Radix (Four r) :=
  digit (r 0) ×ᵣ digit (r 1) ×ᵣ digit (r 2) ×ᵣ digit (r 3)

def authRadix (l : Nat) := CHI l * 2^104

/-- The four sibling leaves are carried separately. The last top sibling
is split between the digest and the remainder, leaving 32 stream slots. -/
def authSlots := ht 0 + ht 1 + ht 2 + ht 3 - 4 - 1
def authMatched := (mb.map List.sum).sum - 19
def streamBits := 120 * authSlots - authMatched
def htChains := L 0 + L 1 + L 2 + L 3

theorem slot_counts :
    authSlots = 32 ∧ authMatched = 173 ∧ streamBits = 3667 ∧
    authSlots + 1 = N_MERKLE ∧ htChains + 50 = N_CHAINS := by decide +kernel

abbrev HTFields := Four R_nonce × Four authRadix × Fin (THI * 2^TLO) ×
  (Fin htChains → Fin chainRadix) × (Fin authSlots → Fin A) × Fin (2^streamBits)

def htFields : Radix HTFields :=
  four R_nonce ×ᵣ four authRadix ×ᵣ digit (THI * 2^TLO) ×ᵣ
  vec chainRadix htChains ×ᵣ vec A authSlots ×ᵣ digit (2^streamBits)

abbrev ParsedSig := Header × FtsFields × HTFields
def layout : Radix ParsedSig := header ×ᵣ ftsFields ×ᵣ htFields
abbrev Sig := BitVec (8*SZ)

set_option exponentiation.threshold 30000 in
theorem wire_size : layout.size ≤ 2^(8*SZ) ∧ 2^(8*(SZ-1)) < layout.size := by
  change header.size * (ftsFields.size * htFields.size) ≤ _ ∧
    _ < header.size * (ftsFields.size * htFields.size)
  simp only [header, ftsFields, htFields, four, prod, digit, vec_size]
  decide +kernel

def encode (x : ParsedSig) : Sig := layout.toBits wire_size.1 x
def decode (s : Sig) : Option ParsedSig := layout.fromBits s

theorem decode_encode (x : ParsedSig) : decode (encode x) = some x :=
  layout.roundtrip wire_size.1 x

theorem encode_decode {s : Sig} {x : ParsedSig} (h : decode s = some x) : encode x = s :=
  layout.unique wire_size.1 h

theorem reject_high (s : Sig) : decode s = none ↔ layout.size ≤ s.toNat := by
  unfold decode fromBits
  split <;> simp_all


def Signed.toFields (s : Signed) (h : s.Encodable) : FtsFields :=
  (⟨s.other.toNat, h.1⟩, ⟨s.proof.privateCut.toNat, h.2.1⟩,
   fun j => ⟨(s.proof.edge j.val).toNat, h.2.2 _ j.isLt⟩)

def FtsFields.other (f : FtsFields) : Node := BitVec.ofNat 129 f.1.val

def FtsFields.opening (f : FtsFields) : Opening :=
  ⟨BitVec.ofNat 129 f.2.1.val, fun j =>
    if hj : j < 49 then BitVec.ofNat 129 (f.2.2 ⟨j,hj⟩).val else 0⟩

private theorem node_roundtrip (x : Node) : BitVec.ofNat 129 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

namespace Run
variable {M : Type → Type} [Monad M] {ask : Block → M Answer} (u : Run ask)

theorem verify_congr (r : Route) (x y : Opening) (hc : x.privateCut = y.privateCut)
    (he : ∀ j, j < 49 → x.edge j = y.edge j) (n : Nat) :
    u.out (ftsVerifyRoundsM ask r x n) = u.out (ftsVerifyRoundsM ask r y n) := by
  induction n with
  | zero => simp only [ftsVerifyRoundsM, hc]
  | succ n ih =>
    simp only [ftsVerifyRoundsM, u.out_bind, ih, he (48-n) (by omega)]

def signFields (r : Route) (seed : Seed) : FtsFields :=
  (u.out (ftsSignM ask r seed)).toFields (u.sign_encodable r seed)

theorem verify_fields (r : Route) (seed : Seed) :
    let f := u.signFields r seed
    u.out (ftsVerifyM ask r f.opening f.other) = (u.out (ftsSignM ask r seed)).roots := by
  let s := u.out (ftsSignM ask r seed)
  let f := u.signFields r seed
  have hc : f.opening.privateCut = s.proof.privateCut := node_roundtrip s.proof.privateCut
  have he : ∀ j, j < 49 → f.opening.edge j = s.proof.edge j := by
    intro j hj
    simp only [f, signFields, FtsFields.opening, dif_pos hj, Signed.toFields, s, node_roundtrip]
  have ho : f.other = s.other := node_roundtrip s.other
  have hs : u.out (ftsVerifyM ask r s.proof s.other) = s.roots := u.verify_sign r seed
  change u.out (ftsVerifyM ask r f.opening f.other) = s.roots
  simp only [ftsVerifyM, u.out_bind, u.out_pure] at hs ⊢
  rw [u.verify_congr r f.opening s.proof hc he, ho, hs]

end Run

variable {M : Type → Type} [Monad M]

def verifyParsed (ask : Block → M Answer) (r : Route) (p : Option ParsedSig) : M (Option (Node × Node)) :=
  match p with
  | none => pure none
  | some (_, f, _) => do
    let roots ← ftsVerifyM ask r f.opening f.other
    pure (some roots)

def verifyFtsBytes (ask : Block → M Answer) (r : Route) (s : Sig) : M (Option (Node × Node)) :=
  verifyParsed ask r (decode s)

namespace Run
variable {ask : Block → M Answer} (u : Run ask)

attribute [local irreducible] encode decode ftsVerifyM ftsSignM

private theorem verify_decoded (r : Route) (s : Sig) (h : Header) (f : FtsFields) (t : HTFields)
    (hs : decode s = some (h, f, t)) :
    u.out (verifyFtsBytes ask r s) = some (u.out (ftsVerifyM ask r f.opening f.other)) := by
  unfold verifyFtsBytes
  rw [hs]
  exact (u.out_bind _ _).trans (u.out_pure _)

theorem verify_fts_bytes (r : Route) (seed : Seed) (h : Header) (t : HTFields) :
    u.out (verifyFtsBytes ask r (encode (h, u.signFields r seed, t))) =
    some (u.out (ftsSignM ask r seed)).roots := by
  exact (u.verify_decoded r _ h (u.signFields r seed) t (decode_encode _)).trans
    (congrArg some (u.verify_fields r seed))

theorem verify_fts_bytes_charge (r : Route) (s : Sig) :
    u.charge (verifyFtsBytes ask r s) ≤ FTS_VERIFY := by
  unfold verifyFtsBytes
  cases decode s with
  | none => simp only [verifyParsed, u.charge_pure, Nat.zero_le]
  | some x =>
    rcases x with ⟨_, f, _⟩
    simp only [verifyParsed, u.charge_bind, u.verify_charge, u.charge_pure, Nat.add_zero, Nat.le_refl]

end Run

/-! Uniform digest decoding. Only full copies of the product space are
accepted. A fixed carry gives the same number of answers for every position
and every route rank. -/
abbrev Carry := Fin HMSG_T
abbrev Digest := Pos × Fin routes
def Digest.route (d : Digest) := Route.ofRank d.1 d.2
def digestLayout : Radix (Carry × Digest × Fin copies) :=
  digit HMSG_T ×ᵣ (digit positions ×ᵣ digit routes) ×ᵣ digit copies

theorem digest_layout_size :
    digestLayout.size = copies * digestSpace ∧ digestLayout.size ≤ 2^256 := by decide +kernel

def answerOf (c : Carry) (d : Digest) (i : Fin copies) : Answer :=
  digestLayout.toBits digest_layout_size.2 (c, d, i)

def decodeHMsg (a : Answer) : Option (Carry × Digest) :=
  (digestLayout.fromBits a).map fun x => (x.1, x.2.1)

def decodeHMsgTarget (target : Pos → Carry) (a : Answer) : Option Digest := do
  let (c, d) ← decodeHMsg a
  if c = target d.1 then some d else none

theorem answer_spec (a : Answer) (c : Carry) (d : Digest) :
    decodeHMsg a = some (c,d) ↔ ∃ i, answerOf c d i = a := by
  constructor
  · unfold decodeHMsg
    cases h : digestLayout.fromBits a with
    | none => simp
    | some x =>
      rcases x with ⟨c', d', i⟩
      intro e
      cases e
      exact ⟨i, digestLayout.unique digest_layout_size.2 h⟩
  · rintro ⟨i, rfl⟩
    rw [decodeHMsg, answerOf, Radix.roundtrip]
    rfl

theorem answer_inj {c c' : Carry} {d d' : Digest} {i i' : Fin copies}
    (e : answerOf c d i = answerOf c' d' i') : c = c' ∧ d = d' ∧ i = i' := by
  have h := congrArg (fun z : Answer => digestLayout.fromBits z) e
  simp only [answerOf, Radix.roundtrip, Option.some.injEq, Prod.mk.injEq] at h
  exact h

theorem target_spec (t : Pos → Carry) (a : Answer) (d : Digest) :
    decodeHMsgTarget t a = some d ↔ ∃ i, answerOf (t d.1) d i = a := by
  rw [← answer_spec]
  unfold decodeHMsgTarget
  cases hd : decodeHMsg a with
  | none => simp
  | some x =>
    rcases x with ⟨c, e⟩
    simp only [Option.bind_eq_bind, Option.bind_some]
    by_cases h : c = t e.1
    · rw [if_pos h]
      simp [h]
      rintro rfl
      rfl
    · rw [if_neg h]
      simp
      rintro _ rfl
      contradiction

/-- Exact finite preimage of a position-dependent carry test, with both
inverse laws. Counting this product does not require any independence
assumptions about the coordinates of the position. -/
def targetAnswer (t : Pos → Carry) (x : Digest × Fin copies) : Answer :=
  answerOf (t x.1.1) x.1 x.2

theorem target_bijection (t : Pos → Carry) :
    (∀ x y, targetAnswer t x = targetAnswer t y → x = y) ∧
    (∀ a, (∃ d, decodeHMsgTarget t a = some d) ↔ ∃ x, targetAnswer t x = a) := by
  constructor
  · intro x y e
    obtain ⟨_, hd, hi⟩ := answer_inj e
    exact Prod.ext hd hi
  · intro a
    constructor
    · rintro ⟨d,h⟩
      obtain ⟨i,hi⟩ := (target_spec _ _ _).mp h
      exact ⟨(d,i), hi⟩
    · rintro ⟨⟨d,i⟩,rfl⟩
      exact ⟨d,(target_spec _ _ _).mpr ⟨i,rfl⟩⟩


namespace HT

def span : Nat → Nat
  | 0 => 1
  | l+1 => span l * N l

def leaf (p : Pos) (l : Nat) : Nat := p.val / span l % N l
def tree (p : Pos) (l : Nat) : Nat := p.val / span (l+1)
def shallow (p : Pos) (l : Nat) : Nat := if deep l ≤ leaf p l then 1 else 0
def index (p : Pos) (l : Nat) : Nat :=
  if deep l ≤ leaf p l then deep l / 2 + (leaf p l - deep l) else leaf p l
def pathLen (p : Pos) (l : Nat) := ht l - shallow p l

def slotCount (p : Pos) (l : Nat) := pathLen p l - 1 - if l = 3 then 1 else 0
def startSlot (p : Pos) : Nat → Nat
  | 0 => 0
  | l+1 => startSlot p l + slotCount p l

/-- Slot 0 of each tree is adjacent to its nonce node. A shallow leaf
omits the deepest matched level. The last sibling of tree 3 travels separately. -/
def skip (p : Pos) (l j : Nat) : Nat :=
  if j = 0 then 0 else (mb.getD l []).getD (pathLen p l - j - 2) 0
def slotBits (p : Pos) : List Nat :=
  (List.range 4).flatMap fun l => (List.range (slotCount p l)).map (skip p l)
def streamOff (p : Pos) (k : Nat) := (((slotBits p).take k).map (120 - ·)).sum

def nonce (s : HTFields) : Nat → Nat
  | 0 => s.1.1.val | 1 => s.1.2.1.val | 2 => s.1.2.2.1.val | _ => s.1.2.2.2.val
def rem0 (s : HTFields) : Nat → Nat
  | 0 => s.2.1.1.val | 1 => s.2.1.2.1.val | 2 => s.2.1.2.2.1.val | _ => s.2.1.2.2.2.val
def chainOff : Nat → Nat | 0 => 0 | l+1 => chainOff l + L l
def cut (s : HTFields) (l c : Nat) : Node :=
  if h : chainOff l + c < htChains then
    BitVec.ofNat 129 (s.2.2.2.1 ⟨chainOff l + c,h⟩).val else 0
def hi (s : HTFields) (k : Nat) : Nat :=
  if h : k < authSlots then (s.2.2.2.2.1 ⟨k,h⟩).val else 0
def stream (s : HTFields) := s.2.2.2.2.2.val

def padOK (p : Pos) (s : HTFields) : Bool :=
  decide ((slotBits p).length ≤ authSlots) &&
  decide (streamOff p authSlots ≤ streamBits) &&
  decide (stream s < 2^(streamOff p authSlots)) &&
  (List.range authSlots).all (fun k => k < (slotBits p).length || hi s k == 0)

def sibling (p : Pos) (s : HTFields) (l j : Nat) (cur : Node) : Node :=
  let k := startSlot p l + j
  let b := skip p l j
  let middle := stream s / 2^(streamOff p k) % 2^(120-b)
  BitVec.ofNat 129 (hi s k * 2^120 + middle * 2^b + cur.toNat % 2^b)

def joinLeaf (s : HTFields) (l c : Nat) : Option Node :=
  let x := rem0 s l * CT l + c
  if x < merkleRadix then some (BitVec.ofNat 129 x) else none

def joinTop (s : HTFields) (c : Carry) : Option Nat :=
  let x := s.2.2.1.val * HMSG_T + c.val
  if x * 2^19 < merkleRadix then some x else none

def topSibling (x : Nat) (cur : Node) : Node :=
  BitVec.ofNat 129 (x * 2^19 + cur.toNat % 2^19)

/-- Lexicographic WOTS+C unranking. Each possible leading digit has
exactly one suffix coefficient. Leave the residual rank for that suffix. -/
def selectDigit (w n t : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, d, r => (d,r)
  | k+1, d, r =>
    let size := coef w n (t-d)
    if r < size then (d,r) else selectDigit w n t k (d+1) (r-size)

def unrank (w : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, t, r =>
    let (d,q) := selectDigit w n t (min (w-1) t) 0 r
    d :: unrank w n (t-d) q

def validDigits (l : Nat) (ds : List Nat) : Bool :=
  let a := L l - 3
  ds.length == L l && ds.sum == V l && ds.all (fun d => d < w l) &&
  decide (ds.count (w l - 1) ≤ 2) &&
  !foldBad (fM l) (ds.getD a 0) (ds.getD (a+1) 0) (ds.getD (a+2) 0)

def decodeWord (l : Nat) (a : Answer) : Option (List Nat × Nat) :=
  let x := a.toNat % 2^144
  if x < KH * CT l * NX l then
    let ds := unrank (w l) (L l) (V l) (x % NX l)
    if validDigits l ds then some (ds, x / NX l % CT l) else none
  else none

theorem decode_sum {l : Nat} {a : Answer} {ds : List Nat} {c : Nat}
    (e : decodeWord l a = some (ds,c)) : ds.sum = V l := by
  simp only [decodeWord] at e
  split at e <;> try contradiction
  split at e <;> try contradiction
  rename_i hv
  cases e
  simp only [validDigits, Bool.and_eq_true, beq_iff_eq] at hv
  exact hv.1.1.1.2

end HT
end ShrincsGolfCandidate.Match.Tapered
