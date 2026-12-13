import ShrincsGolfCandidate.Match.Tapered.SkelParams

/-! Single-block oracle addresses for the tapered graph. The low byte is
reserved for domain separation from the legacy constructors. Chain addresses
name children, so a ring node shared by two parents has exactly one chain. -/

namespace ShrincsGolfCandidate.Match.Tapered

abbrev Node := BitVec 129
abbrev Pos := Fin positions
abbrev Block := BitVec 512
abbrev Answer := BitVec 256
abbrev Seed := BitVec 128

structure RingHeader where
  ctr : Fin (2 ^ 24)
  scan : Fin 4
  layer : Fin 64
  domain : Fin 256
  deriving DecidableEq

def packHeader4 (h : RingHeader) : Nat :=
  h.ctr.val + 2^24 * (h.scan.val + 4 * (h.layer.val + 64 * h.domain.val))

theorem packHeader4_injective {a b : RingHeader} (h : packHeader4 a = packHeader4 b) :
    a = b := by
  cases a; cases b; simp only [packHeader4] at h
  congr 1 <;> apply Fin.ext <;> omega

theorem domain_disjoint_legacy4 {a b : RingHeader} (ha : a.domain.val = 64)
    (hb : b.domain.val < 64) : packHeader4 a ≠ packHeader4 b := by
  intro e
  cases packHeader4_injective e
  omega

/-- Opcode 0 is a row merge, 1 an incoming chain, 2 a private chain,
3 a terminal hash and 4 a pair of private chain seeds. -/
structure Site where
  pos : Pos
  layer : Nat
  idx : Nat
  op : Nat
  step : Nat
  deriving DecidableEq

def Site.Valid (s : Site) : Prop :=
  s.layer ≤ 49 ∧ s.idx < RING_M ∧ s.op ≤ 4 ∧ s.step < 6

def Site.addr (s : Site) : Nat :=
  s.layer + 64 * (s.idx + 4096 * (s.op + 8 * (s.step + 8 * s.pos.val)))

theorem addr_lt (s : Site) (hs : s.Valid) : s.addr < 2^61 := by
  have hp : s.pos.val < 2^37 := Nat.lt_trans s.pos.isLt (by decide)
  unfold Site.addr
  unfold Site.Valid RING_M at hs
  omega

theorem addr_inj {s t : Site} (hs : s.Valid) (ht : t.Valid) (h : s.addr = t.addr) :
    s = t := by
  cases s; cases t
  simp only [Site.Valid, Site.addr, RING_M] at hs ht h
  congr 1
  · apply Fin.ext; omega
  all_goals omega

def blockNum (s : Site) (a b : Node) : Nat :=
  64 + 256 * (s.addr + 2^64 * (a.toNat + 2^129 * b.toNat))

def wire (s : Site) (a b : Node) : Block := BitVec.ofNat 512 (blockNum s a b)

theorem wire_exact {s : Site} (hs : s.Valid) (a b : Node) :
    (wire s a b).toNat = blockNum s a b := by
  rw [wire, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := addr_lt s hs
  have := a.isLt
  have := b.isLt
  unfold blockNum
  omega

theorem wire_tag (s : Site) (a b : Node) : (wire s a b).toNat % 256 = 64 := by
  rw [wire, BitVec.toNat_ofNat]
  unfold blockNum
  omega

theorem wire_inj {s t : Site} {a b c d : Node} (hs : s.Valid) (ht : t.Valid)
    (h : wire s a b = wire t c d) : s = t ∧ a = c ∧ b = d := by
  have e := congrArg BitVec.toNat h
  rw [wire_exact hs, wire_exact ht] at e
  have := addr_lt s hs
  have := addr_lt t ht
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  unfold blockNum at e
  exact ⟨addr_inj hs ht (by omega), BitVec.eq_of_toNat_eq (by omega),
    BitVec.eq_of_toNat_eq (by omega)⟩

end ShrincsGolfCandidate.Match.Tapered
