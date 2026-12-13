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
end ShrincsGolfCandidate.Match.Tapered
