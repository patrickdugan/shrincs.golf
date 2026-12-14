import ShrincsGolfCandidate.Match.Tapered.Machine

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Digits
open Limbs Contest

/-- Little-endian order in the four registers holding the HMSG answer. -/
structure Quad where
  a : Word
  b : Word
  c : Word
  d : Word

def Quad.num (w : Quad) : ℕ :=
  w.a.toNat + (w.b.toNat + (w.c.toNat + w.d.toNat * 2^64) * 2^64) * 2^64

def words (x : Answer) : Quad := ⟨Scan.a x,b x,c x,d x⟩

theorem words_num (x : Answer) : (words x).num = x.toNat := by
  simp only [words,Quad.num,Scan.a,b,c,d,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

def regs (s : MachineState) : Quad :=
  ⟨s.getReg .x11,s.getReg .x10,s.getReg .x12,s.getReg .x13⟩

def join (r x : Word) : Word := (r <<< 32) ||| x

def part (r x p : Word) : Word × Word :=
  let h := join r (x >>> 32)
  let l := join (rv64_remu h p) (x &&& 0xffffffff)
  (join (rv64_divu h p) (rv64_divu l p),rv64_remu l p)

def divide (x : Quad) (p : Word) : Quad × Word :=
  let hi := part 0#64 x.d p
  let cm := part hi.2 x.c p
  let bm := part cm.2 x.b p
  let lo := part bm.2 x.a p
  (⟨lo.1,bm.1,cm.1,hi.1⟩,lo.2)

private theorem joined {r x : Word} (hr : r.toNat < 2^32) (hx : x.toNat < 2^32) :
    (join r x).toNat = x.toNat + r.toNat * 2^32 := by
  rw [join,BitVec.or_comm,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega),← Nat.shiftLeft_eq,nat_lor_eq_add_of_shift hx,Nat.shiftLeft_eq]

private theorem narrow {r x p : Word} (hp : 0 < p.toNat) (hs : p.toNat ≤ 2^32)
    (hr : r.toNat < p.toNat) (hx : x.toNat < 2^32) :
    (rv64_divu (join r x) p).toNat < 2^32 ∧ (rv64_remu (join r x) p).toNat < p.toNat ∧
    (rv64_remu (join r x) p).toNat + p.toNat * (rv64_divu (join r x) p).toNat =
      x.toNat + r.toNat * 2^32 := by
  have hn : p ≠ 0#64 := by intro h; rw [h] at hp; exact (by decide : ¬ 0 < (0#64).toNat) hp
  rw [rv64_divu_toNat _ _ hn,rv64_remu_toNat _ _ hn,joined (lt_of_lt_of_le hr hs) hx]
  refine ⟨?_,Nat.mod_lt _ hp,Nat.mod_add_div ..⟩
  rw [Nat.div_lt_iff_lt_mul hp,Nat.mul_comm (2^32)]; omega

private theorem part_spec (r x p : Word) (hp : 0 < p.toNat) (hs : p.toNat ≤ 2^32)
    (hr : r.toNat < p.toNat) :
    (part r x p).2.toNat < p.toNat ∧
    (part r x p).2.toNat + p.toNat * (part r x p).1.toNat =
      x.toNat + r.toNat * 2^64 := by
  have hu : (x >>> 32).toNat = x.toNat / 2^32 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have hl : (x &&& 0xffffffff).toNat = x.toNat % 2^32 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  have hx := x.isLt
  obtain ⟨uh,ur,eu⟩ := narrow (x := x >>> 32) hp hs hr (by rw [hu]; omega)
  obtain ⟨lh,lr,el⟩ := narrow (x := x &&& 0xffffffff) hp hs ur (by rw [hl]; omega)
  refine ⟨lr,?_⟩
  dsimp only [part]
  rw [joined uh lh, Nat.mul_add,← Nat.add_assoc,el,← Nat.mul_assoc,Nat.add_assoc,
    ← Nat.add_mul,eu,hu,hl]
  omega

private theorem append_spec (x : Word) (p r : Word) (n q : ℕ)
    (hp : 0 < p.toNat) (hs : p.toNat ≤ 2^32)
    (h : r.toNat < p.toNat ∧ r.toNat + p.toNat * q = n) :
    (part r x p).2.toNat < p.toNat ∧
    (part r x p).2.toNat + p.toNat * ((part r x p).1.toNat + q * 2^64) =
      x.toNat + n * 2^64 := by
  obtain ⟨hr,e⟩ := part_spec _ x _ hp hs h.1
  refine ⟨hr,?_⟩
  rw [Nat.mul_add,← Nat.add_assoc,e,← Nat.mul_assoc,Nat.add_assoc,← Nat.add_mul,h.2]

theorem divide_spec (x : Quad) (p : Word) (hp : 0 < p.toNat) (hs : p.toNat ≤ 2^32) :
    (divide x p).1.num = x.num / p.toNat ∧ (divide x p).2.toNat = x.num % p.toNat := by
  have hd := part_spec 0 x.d p hp hs hp
  rw [show (0 : Word).toNat = 0 from rfl,Nat.zero_mul,Nat.add_zero] at hd
  have hc := append_spec x.c _ _ _ _ hp hs hd
  have hb := append_spec x.b _ _ _ _ hp hs hc
  have ha := append_spec x.a _ _ _ _ hp hs hb
  rw [eq_comm,eq_comm (a := (divide x p).2.toNat),Nat.div_mod_unique hp]
  exact ha.symm


/-- 51 instructions, 96 ordinary cycles. -/
def unpackCode : List (BitVec 32) := [
  0x00001837#32, 0x41040833#32, 0x1af83023#32, 0x000017b7#32, 0x40f407b3#32,
  0x1c67b423#32, 0x0206d793#32, 0x0347f833#32, 0x02081813#32, 0x0126f6b3#32,
  0x00d86833#32, 0x0347d6b3#32, 0x02069693#32, 0x034857b3#32, 0x00f6e6b3#32,
  0x034877b3#32, 0x02079793#32, 0x02065813#32, 0x0107e7b3#32, 0x0347f833#32,
  0x02081813#32, 0x01267633#32, 0x00c86833#32, 0x0347d633#32, 0x02061613#32,
  0x034857b3#32, 0x00f66633#32, 0x034877b3#32, 0x02079793#32, 0x02055813#32,
  0x0107e7b3#32, 0x0347f833#32, 0x02081813#32, 0x01257533#32, 0x00a86833#32,
  0x0347d533#32, 0x02051513#32, 0x034857b3#32, 0x00f56533#32, 0x034877b3#32,
  0x02079793#32, 0x0205d813#32, 0x0107e7b3#32, 0x0347f833#32, 0x02081813#32,
  0x0125f5b3#32, 0x00b865b3#32, 0x0347d7b3#32, 0x02079793#32, 0x0345d5b3#32,
  0x00b7e5b3#32]

shrincs_block unpackRun := symRun {noAlias := true} unpackCode 0x1000#64 51

theorem unpack_at : CodeAt signImage 0x1468#64 unpackCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 46 instructions, 94 ordinary cycles. -/
def splitCode : List (BitVec 32) := [
  0x0206d313#32, 0x025373b3#32, 0x02039393#32, 0x0126f6b3#32, 0x00d3e3b3#32,
  0x025356b3#32, 0x02069693#32, 0x0253d333#32, 0x0066e6b3#32, 0x0253f333#32,
  0x02031313#32, 0x02065393#32, 0x00736333#32, 0x025373b3#32, 0x02039393#32,
  0x01267633#32, 0x00c3e3b3#32, 0x02535633#32, 0x02061613#32, 0x0253d333#32,
  0x00666633#32, 0x0253f333#32, 0x02031313#32, 0x02055393#32, 0x00736333#32,
  0x025373b3#32, 0x02039393#32, 0x01257533#32, 0x00a3e3b3#32, 0x02535533#32,
  0x02051513#32, 0x0253d333#32, 0x00656533#32, 0x0253f333#32, 0x02031313#32,
  0x0205d393#32, 0x00736333#32, 0x025373b3#32, 0x02039393#32, 0x0125f5b3#32,
  0x00b3e3b3#32, 0x025355b3#32, 0x02059593#32, 0x0253d333#32, 0x0065e5b3#32,
  0x0253f333#32]

shrincs_block splitRun := symRun {noAlias := true} splitCode 0x1000#64 46

theorem split_at : CodeAt signImage 0x1554#64 splitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 15 ordinary cycles. -/
def stepCode : List (BitVec 32) := [
  0x00683023#32, 0x02f30333#32, 0x00670733#32, 0x0eeeb823#32, 0x02f287b3#32,
  0x00888893#32, 0x020e0293#32, 0x00880813#32, 0xf25892e3#32]

shrincs_block stepRun := symRun {noAlias := true} stepCode 0x1000#64 9

theorem step_at : CodeAt signImage 0x160c#64 stepCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def initCode : List (BitVec 32) := [
  0x00100793#32, 0x00058837#32, 0x62080813#32, 0x00fffe37#32, 0x178e0e13#32,
  0x000e0893#32, 0x00c1feb7#32]

shrincs_block initRun := symRun {noAlias := true} initCode 0x1000#64 7

theorem init_at : CodeAt signImage 0x1534#64 initCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

private theorem unpack_quad (s : MachineState) (h20 : s.getReg .x20 = 154000)
    (h18 : s.getReg .x18 = 0xffffffff) :
    regs (unpackRun.res.st.toState s 0x1534) = (divide (regs s) 154000).1 := by
  simp only [regs,SymState.toState_getReg,unpackRun.res,RegFile.get,E.eval,BinOp.eval,h20,h18,
    divide,part,join,BitVec.zero_shiftLeft,BitVec.zero_or,show (32#64).toNat % 64 = 32 from rfl]

def save (s : MachineState) (p : Word) :=
  if p = 16769512 then s.getReg .x6 else
  if p = 16769472 then s.getReg .x15 else s.getMem p

theorem unpack_steps (s : MachineState) (x : Answer)
    (hp : s.pc = 0x1468) (h8 : s.getReg .x8 = 16773152) (hl : Scan.Loaded s x) :
    ∃ u, Steps signImage s 51 96 u ∧ u.pc = 0x1534 ∧
      regs u = (divide (words x) 154000).1 ∧
      RegsPreserved [.x10,.x11,.x12,.x13,.x15,.x16] s u ∧
      ∀ p, u.getMem p = save s p := by
  have ho : unpackRun.res.obligs s := by
    simp only [Result.obligs,unpackRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h8]
    decide
  have h := symRun_reloc unpackRun rfl unpack_at s hp ho
  obtain ⟨ha,hb,hc,hd,_,h18,h20,_⟩ := hl
  refine ⟨_,h,rfl,?_,SymState.regsPreserved rfl s _,?_⟩
  · have he : regs s = words x := by rw [regs,ha,hb,hc,hd]; rfl
    rw [← he]
    exact unpack_quad _ h20 h18
  · intro p
    simp only [SymState.toState_getMem,unpackRun.res,memEval,Addr.eval,E.eval,h8]
    rfl

theorem split_steps (s : MachineState) (hp : s.pc = 0x1554) (h18 : s.getReg .x18 = 0xffffffff) :
    ∃ u, Steps signImage s 46 94 u ∧ u.pc = 0x160c ∧
      regs u = (divide (regs s) (s.getReg .x5)).1 ∧
      u.getReg .x6 = (divide (regs s) (s.getReg .x5)).2 ∧
      RegsPreserved [.x6,.x7,.x10,.x11,.x12,.x13] s u ∧ u.mem = s.mem := by
  have h := symRun_reloc splitRun rfl split_at s hp
    (by simp only [Result.obligs,splitRun.res,Oblig.all])
  refine ⟨_,h,rfl,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  all_goals
    simp only [regs,SymState.toState_getReg,splitRun.res,RegFile.get,E.eval,BinOp.eval,h18,
      divide,part,join,BitVec.zero_shiftLeft,BitVec.zero_or,show (32#64).toNat % 64 = 32 from rfl]

/-- 1 instructions, 1 ordinary cycles. -/
def readCode : List (BitVec 32) := [
  0x0008b283#32]

shrincs_block readRun := symRun {noAlias := true} readCode 0x1000#64 1

theorem read_at : CodeAt signImage 0x1550#64 readCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def radAddr (i : ℕ) : Word := BitVec.ofNat 64 (16773496 + 8*i)
def leafAddr (i : ℕ) : Word := BitVec.ofNat 64 (362016 + 8*i)
def totalAddr : Word := 12710128

def baseRegs (s : MachineState) : Prop :=
  s.getReg .x28 = 0xfff178 ∧ s.getReg .x29 = 0xc1f000

def Radices (s : MachineState) : Prop :=
  ∀ i, i < 4 → s.getMem (radAddr i) = BitVec.ofNat 64 (N i)

theorem init_steps (s : MachineState) (hp : s.pc = 0x1534) :
    ∃ u, Steps signImage s 7 7 u ∧ u.pc = 0x1550 ∧
      u.getReg .x15 = 1 ∧ u.getReg .x16 = leafAddr 0 ∧ u.getReg .x17 = radAddr 0 ∧
      baseRegs u ∧ RegsPreserved [.x15,.x16,.x17,.x28,.x29] s u ∧ u.mem = s.mem := by
  have h := symRun_reloc initRun rfl init_at s hp (by simp only [Result.obligs,initRun.res,Oblig.all])
  exact ⟨_,h,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,SymState.regsPreserved rfl s _,rfl⟩

theorem read_steps (s : MachineState) (i : ℕ) (hi : i < 4) (hp : s.pc = 0x1550)
    (hr : s.getReg .x17 = radAddr i) (hm : Radices s) :
    ∃ u, Steps signImage s 1 1 u ∧ u.pc = 0x1554 ∧
      u.getReg .x5 = BitVec.ofNat 64 (N i) ∧ RegsPreserved [.x5] s u ∧ u.mem = s.mem := by
  have ho : readRun.res.obligs s := by
    simp only [Result.obligs,readRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hr]
    interval_cases i <;> decide
  have h := symRun_reloc readRun rfl read_at s hp ho
  refine ⟨_,h,rfl,?_,SymState.regsPreserved rfl s _,rfl⟩
  simp only [SymState.toState_getReg,readRun.res,RegFile.get,E.eval,hr]
  exact hm _ hi

def accumulate (s : MachineState) : Word := s.getReg .x14 + s.getReg .x6 * s.getReg .x15
def storeLeaf (s : MachineState) (i : ℕ) (a : Word) : Word :=
  if a = totalAddr then accumulate s else
  if a = leafAddr i then s.getReg .x6 else s.getMem a

theorem step_steps (s : MachineState) (i : ℕ) (hi : i < 4) (hp : s.pc = 0x160c)
    (h16 : s.getReg .x16 = leafAddr i) (h17 : s.getReg .x17 = radAddr i) (hb : baseRegs s) :
    ∃ u, Steps signImage s 9 15 u ∧ u.pc = (if i+1 = 4 then 0x1630 else 0x1550) ∧
      u.getReg .x14 = accumulate s ∧ u.getReg .x15 = s.getReg .x5 * s.getReg .x15 ∧
      u.getReg .x16 = leafAddr (i+1) ∧ u.getReg .x17 = radAddr (i+1) ∧
      RegsPreserved [.x5,.x6,.x14,.x15,.x16,.x17] s u ∧ ∀ p, u.getMem p = storeLeaf s i p := by
  obtain ⟨ht,hv⟩ := hb
  have ho : stepRun.res.obligs s := by
    simp only [Result.obligs,stepRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h16,hv]
    interval_cases i <;> decide
  have h := symRun_reloc stepRun rfl step_at s hp ho
  refine ⟨_,h,?_,rfl,rfl,?_,?_,SymState.regsPreserved rfl s _,?_⟩
  · simp only [SymState.toState_pc,stepRun.res,E.eval,BinOp.eval,CmpOp.eval,h17,ht]
    interval_cases i <;> decide
  · simp only [SymState.toState_getReg,stepRun.res,RegFile.get,E.eval,BinOp.eval,h16]
    interval_cases i <;> rfl
  · simp only [SymState.toState_getReg,stepRun.res,RegFile.get,E.eval,BinOp.eval,h17]
    interval_cases i <;> rfl
  · intro p
    simp only [SymState.toState_getMem,stepRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h16,hv]
    rw [show 0#64 = (0 : Word) from rfl,add_zero]
    rfl

def changed : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

theorem regs_eq {s u : MachineState} {l : List Reg} (h : RegsPreserved l s u)
    (ha : Reg.x11 ∉ l) (hb : Reg.x10 ∉ l) (hc : Reg.x12 ∉ l) (hd : Reg.x13 ∉ l) :
    regs u = regs s := by
  rw [regs,regs,h _ ha,h _ hb,h _ hc,h _ hd]

def digit (n i : ℕ) := (n / HT.span i) % N i

structure Cursor (n i : ℕ) (s : MachineState) : Prop where
  pc : s.pc = if i = 4 then 0x1630 else 0x1550
  table : Radices s
  mask : s.getReg .x18 = 0xffffffff
  base : baseRegs s
  nextLeaf : s.getReg .x16 = leafAddr i
  nextRadix : s.getReg .x17 = radAddr i
  remaining : (regs s).num = n / HT.span i
  multiple : (s.getReg .x15).toNat = HT.span i
  accumulator : (s.getReg .x14).toNat = n % HT.span i
  written : ∀ j, j < i → (s.getMem (leafAddr j)).toNat = digit n j
  total : 0 < i → (s.getMem totalAddr).toNat = n % HT.span i

theorem toNat_radix (i : ℕ) (hi : i < 4) :
    (BitVec.ofNat 64 (N i)).toNat = N i ∧ 0 < N i ∧ N i ≤ 2^32 ∧ HT.span (i+1) < 2^64 := by
  interval_cases i <;> decide

private theorem rad_disjoint (i j : ℕ) (hi : i < 4) (hj : j < 4) :
    radAddr j ≠ totalAddr ∧ radAddr j ≠ leafAddr i := by
  interval_cases i <;> interval_cases j <;> decide

private theorem leaf_disjoint (i j : ℕ) (hi : i < 4) (hj : j < i) :
    leafAddr j ≠ leafAddr i := by
  have he : j < 4 := by omega
  unfold leafAddr
  rw [ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]; omega

private theorem per_digit (n i : ℕ) (hi : i < 4) (s : MachineState)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (N i))
    (h6 : (s.getReg .x6).toNat = digit n i)
    (h14 : (s.getReg .x14).toNat = n % HT.span i)
    (h15 : (s.getReg .x15).toNat = HT.span i) :
    (accumulate s).toNat = n % HT.span (i+1) ∧
    (s.getReg .x5 * s.getReg .x15).toNat = HT.span (i+1) := by
  obtain ⟨hn,_,_,hsp⟩ := toNat_radix i hi
  have hu : n % HT.span i + digit n i * HT.span i = n % HT.span (i+1) := by
    rw [HT.span,Nat.mod_mul,Nat.mul_comm (digit n i)]; rfl
  have hv : n % HT.span (i+1) < 2^64 := lt_trans
    (Nat.mod_lt _ (show 0 < HT.span (i+1) by interval_cases i <;> decide)) hsp
  constructor
  · rw [accumulate,BitVec.toNat_add,BitVec.toNat_mul,h14,h6,h15,
      Nat.mod_eq_of_lt (show digit n i * HT.span i < 2^64 by omega),hu,Nat.mod_eq_of_lt hv]
  · rw [BitVec.toNat_mul,h5,hn,h15,Nat.mul_comm,← HT.span.eq_2,Nat.mod_eq_of_lt hsp]

def preserved (s u : MachineState) : Prop :=
  ∀ p, p ≠ totalAddr → (∀ j, j < 4 → p ≠ leafAddr j) → u.getMem p = s.getMem p

theorem round (n i : ℕ) (hi : i < 4) (s : MachineState) (h : Cursor n i s) :
    ∃ u, Steps signImage s 56 110 u ∧ Cursor n (i+1) u ∧ RegsPreserved changed s u ∧
      preserved s u := by
  have hp : s.pc = 0x1550 := h.pc.trans (if_neg (by omega))
  obtain ⟨v,hv,pv,v5,rv,mv⟩ := read_steps s i hi hp h.nextRadix h.table
  obtain ⟨w,hw,pw,ww,w6,rw',mw⟩ := split_steps v pv ((rv _ (by decide)).trans h.mask)
  have r : RegsPreserved [.x6,.x7,.x10,.x11,.x12,.x13] v w := rw'
  have w5 := (r .x5 (by decide)).trans v5
  obtain ⟨hn,hnp,hns,_⟩ := toNat_radix i hi
  have rd := divide_spec (regs v) (v.getReg .x5) (by rw [v5,hn]; exact hnp)
    (by rw [v5,hn]; exact hns)
  rw [regs_eq rv (by decide) (by decide) (by decide) (by decide),v5,hn,h.remaining] at rd
  rw [regs_eq rv (by decide) (by decide) (by decide) (by decide),v5] at ww w6
  have hd : (w.getReg .x6).toNat = digit n i := by rw [w6,rd.2]; rfl
  have hw14 : (w.getReg .x14).toNat = n % HT.span i := by
    rw [r _ (by decide),rv _ (by decide),h.accumulator]
  have hw15 : (w.getReg .x15).toNat = HT.span i := by
    rw [r _ (by decide),rv _ (by decide),h.multiple]
  have hbase : baseRegs w := by
    unfold baseRegs
    rw [r .x28 (by decide),r .x29 (by decide),rv .x28 (by decide),rv .x29 (by decide)]
    exact h.base
  obtain ⟨u,hu,pu,u14,u15,u16,u17,ru,mu⟩ := step_steps w i hi pw
    ((r _ (by decide)).trans ((rv _ (by decide)).trans h.nextLeaf))
    ((r _ (by decide)).trans ((rv _ (by decide)).trans h.nextRadix)) hbase
  have rp : RegsPreserved changed s u :=
    (rv.trans (c := changed) r (by simp [changed]) (by simp [changed])).trans ru
      (fun _ e => e) (by simp [changed])
  have mm : w.getMem = s.getMem := by unfold MachineState.getMem;rw [mw,mv]
  obtain ⟨eq,prod⟩ := per_digit n i hi w w5 hd hw14 hw15
  have stay (p : Word) (ht : p ≠ totalAddr) (hl : p ≠ leafAddr i) : u.getMem p = s.getMem p := by
    rw [mu,storeLeaf,if_neg ht,if_neg hl,mm]
  refine ⟨u,(hv.trans hw).trans hu,?_,rp,fun p ht hl => stay p ht (hl _ hi)⟩
  refine ⟨pu,?_,(rp _ (by decide)).trans h.mask,?_,u16,u17,?_,?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨ht,hl⟩ := rad_disjoint i j hi hj
    exact (stay _ ht hl).trans (h.table _ hj)
  · unfold baseRegs
    rw [rp .x28 (by decide),rp .x29 (by decide)]
    exact h.base
  · rw [regs_eq ru (by decide) (by decide) (by decide) (by decide),ww,rd.1,
      Nat.div_div_eq_div_mul,HT.span]
  · rw [u15,prod]
  · rw [u14,eq]
  · intro j hj
    have ht : leafAddr j ≠ totalAddr := by
      have : j < 4 := by omega
      interval_cases j <;> decide
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · rw [stay _ ht (leaf_disjoint _ _ hi lt),h.written j lt]
    · rw [mu,storeLeaf,if_neg ht,if_pos rfl,hd]
  · intro _
    rw [mu,storeLeaf,if_pos rfl,eq]

theorem iterate (n : ℕ) (s : MachineState) (h : Cursor n 0 s) (i : ℕ) (hi : i ≤ 4) :
    ∃ u, Steps signImage s (56*i) (110*i) u ∧ Cursor n i u ∧ RegsPreserved changed s u ∧
      preserved s u := by
  induction i with
  | zero => exact ⟨s,.refl _,h,RegsPreserved.refl _ _,fun _ _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,hv,cv,rv,mv⟩ := ih (by omega)
    obtain ⟨u,hu,cu,ru,mu⟩ := round n i hi v cv
    exact ⟨u,(hv.trans hu).of_eq (by omega) (by omega),cu,
      rv.trans ru (fun _ e => e) (fun _ e => e),
      fun p ht hl => (mu p ht hl).trans (mv p ht hl)⟩

theorem digest_exact (x : Answer) (k : Carry) (q : Digest) (hd : decodeHMsg x = some (k,q)) :
    x.toNat / HMSG_T % positions = q.1.val ∧
    x.toNat / HMSG_T / positions % routes = q.2.val := by
  have hr := Scan.fields hd
  have hh := (Scan.inRange_spec x).mp hr.1
  unfold decodeHMsg Radix.fromBits at hd
  rw [dif_pos hh,Option.map_some,Option.some.injEq] at hd
  refine ⟨(Scan.position_spec x).symm.trans hr.2.2.1,?_⟩
  rw [← Nat.mod_mul_right_div_self (x.toNat / HMSG_T) positions routes]
  exact congrArg (fun w : Carry × Digest => w.2.2.val) hd

theorem digit_exact (n : ℕ) (p : Pos) (h : n % positions = p.val) (i : ℕ) (hi : i < 4) :
    digit n i = HT.leaf p i := by
  rw [digit,HT.leaf,← h]
  interval_cases i <;> norm_num [HT.span,positions,N] <;> omega

def modified : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29]

def unaffected (p : Word) : Prop :=
  p ≠ 16769512 ∧ p ≠ 16769472 ∧ p ≠ totalAddr ∧ ∀ j, j < 4 → p ≠ leafAddr j

structure Decoded (s u : MachineState) (x : Answer) (q : Digest) : Prop where
  pc : u.pc = 0x1630
  pos : (u.getMem totalAddr).toNat = q.1.val
  leaves : ∀ j, j < 4 → (u.getMem (leafAddr j)).toNat = HT.leaf q.1 j
  rest : (regs u).num = x.toNat / HMSG_T / positions
  rank : (regs u).num % routes = q.2.val
  retries : u.getMem 16769512 = s.getReg .x6
  flag2 : u.getMem 16769472 = Scan.addr2 (Scan.bucket x)
  flag3 : u.getReg .x27 = Scan.addr3 (Scan.top x)
  kept : RegsPreserved modified s u
  frame : ∀ p, unaffected p → u.getMem p = s.getMem p

private theorem rad_save (j : ℕ) (hj : j < 4) :
    radAddr j ≠ 16769512 ∧ radAddr j ≠ 16769472 := by
  interval_cases j <;> decide

theorem decode (s : MachineState) (x : Answer) (k : Carry) (q : Digest)
    (hd : decodeHMsg x = some (k,q)) (hp : s.pc = 0x1468)
    (h8 : s.getReg .x8 = 16773152) (hl : Scan.Loaded s x) (ha : Scan.Pointers s x)
    (ht : Radices s) :
    ∃ u, Steps signImage s 282 543 u ∧ Decoded s u x q := by
  obtain ⟨v,hv,pv,dv,rv,mv⟩ := unpack_steps s x hp h8 hl
  obtain ⟨w,hw,pw,w15,w16,w17,hb,rw',mw⟩ := init_steps v pv
  have mm : ∀ p, w.getMem p = save s p := by
    intro p
    have e : w.getMem = v.getMem := by unfold MachineState.getMem; rw [mw]
    rw [e,mv]
  have hr : RegsPreserved modified s w :=
    rv.trans rw' (by simp [modified]) (by simp [modified])
  have hc : Cursor (x.toNat / HMSG_T) 0 w := by
    refine ⟨pw,?_,(hr _ (by decide)).trans hl.2.2.2.2.2.1,hb,w16,w17,?_,?_,?_,
      fun _ e => False.elim (Nat.not_lt_zero _ e),fun e => False.elim (Nat.lt_irrefl _ e)⟩
    · intro j hj
      obtain ⟨e1,e2⟩ := rad_save j hj
      rw [mm,save,if_neg e1,if_neg e2,ht _ hj]
    · rw [regs_eq rw' (by decide) (by decide) (by decide) (by decide),dv,
        (divide_spec (words x) 154000 (by decide) (by decide)).1,words_num,
        show HT.span 0 = 1 from rfl,Nat.div_one]
      rfl
    · rw [w15]; rfl
    · rw [rw' _ (by decide),rv _ (by decide),ha.1,show HT.span 0 = 1 from rfl,Nat.mod_one]; rfl
  obtain ⟨u,hu,cu,ru,mu⟩ := iterate _ w hc 4 le_rfl
  have rr : RegsPreserved modified s u :=
    hr.trans ru (fun _ e => e) (by simp [modified,changed])
  obtain ⟨he,hq⟩ := digest_exact _ _ _ hd
  have rest : (regs u).num = x.toNat / HMSG_T / positions := cu.remaining
  refine ⟨u,(hv.trans hw).trans hu,cu.pc,(cu.total (by decide)).trans he,
    fun j hj => (cu.written j hj).trans (digit_exact _ _ he j hj),rest,by rw [rest,hq],?_,?_,
    (rr _ (by decide)).trans ha.2.2,rr,?_⟩
  · rw [mu _ (by decide) (by intro j hj; interval_cases j <;> decide),mm,save,if_pos rfl]
  · rw [mu _ (by decide) (by intro j hj; interval_cases j <;> decide),mm,save,
      if_neg (by decide),if_pos rfl,ha.2.1]
  · rintro p ⟨h1,h2,h3,h4⟩
    rw [mu p h3 h4,mm,save,if_neg h1,if_neg h2]


private theorem chosen {t : Top} {bad3 : List ℕ} {bad2 : List (ℕ × ℕ)} {x : Answer}
    {q : Digest} (h : Scan.chooseDigest t bad3 bad2 x = some q) :
    ∃ k, decodeHMsg x = some (k,q) := by
  unfold Scan.chooseDigest decodeHMsgTarget at h
  cases hd : decodeHMsg x with
  | none => simp [hd] at h
  | some w =>
    rcases w with ⟨k,p⟩
    refine ⟨k,?_⟩
    rw [hd] at h
    by_cases he : k = topTarget t p.1
    · simp only [Option.bind_eq_bind,Option.bind,he,↓reduceIte] at h
      split at h
      · contradiction
      · cases h; rfl
    · simp [he] at h

theorem at_hit {s v : MachineState} {m : Answer} {r : Salt} {t : Top}
    {bad3 : List ℕ} {bad2 : List (ℕ × ℕ)} {f : ℕ} {hit : Scan.Hit} {cost : ExecCost}
    (h : Scan.ResultAt s m r t bad3 bad2 f v (some hit) cost) (ht : Radices s) :
    ∃ u, Steps signImage v 282 543 u ∧ Decoded v u hit.answer hit.digest := by
  obtain ⟨hp,_,hl,hq,⟨loaded,ptr⟩,_⟩ := h.done
  obtain ⟨k,hk⟩ := chosen hq
  refine decode v _ k _ hk hp hl.sp loaded ptr ?_
  intro j hj
  rw [← ht j hj]
  apply h.mem
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro p (rfl|rfl) <;> interval_cases j <;> decide

/-- On exhaustion the scan stops at the failure return without decoding a
digest. A hit performs the full four-layer division without further queries. -/
theorem scan_decode (s : MachineState) (m : Answer) (r : Salt) (t : Top)
    (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) (f : ℕ) (hf : f ≤ 2^26)
    (ht : Scan.ReadyTables s t bad3 bad2) (hl : Scan.Loop s r m (2^26-f))
    (hp : s.pc = if f = 0 then 0x1758 else 0x12dc) (hr : Radices s) :
    SimRun signImage s (Scan.first m r t bad3 bad2 f) (129*f+282)
      (fun u a c => c.blocks = c.calls ∧ c.calls + Scan.unused a = f ∧
        c.cycles ≤ 258*c.calls + (if a.isSome then 543 else 0) ∧
        match a with
        | none => Scan.ResultAt s m r t bad3 bad2 f u none c
        | some hit => ∃ v cost, Scan.ResultAt s m r t bad3 bad2 f v (some hit) cost ∧
            Decoded v u hit.answer hit.digest ∧ c = cost.add ⟨282,543,0,0⟩) := by
  refine (Scan.scan s m r t bad3 bad2 f hf ht hl hp).then_steps_var ?_
  intro v a c h _
  cases a with
  | none =>
    refine ⟨0,0,v,by decide,.refl _,?_⟩
    change (c.add .zero).blocks = _ ∧ _
    rw [ExecCost.add_zero]
    exact ⟨h.blocks,h.used,h.cycles,h⟩
  | some hit =>
    obtain ⟨u,hu,hd⟩ := at_hit h hr
    exact ⟨282,543,u,le_rfl,hu,h.blocks,h.used,Nat.add_le_add_right h.cycles 543,v,c,h,hd,rfl⟩

/-- 56 instructions, 56 ordinary cycles. -/
def postCode : List (BitVec 32) := [
  0x00d9b023#32, 0xfec9bc23#32, 0xfea9b823#32, 0x00058337#32, 0x62030513#32,
  0x01853603#32, 0xfeb9b423#32, 0x000592b7#32, 0xff028593#32, 0x0005bc23#32,
  0x13863693#32, 0x0016c713#32, 0x00c1f3b7#32, 0x0f838793#32, 0x00e7bc23#32,
  0xfff68693#32, 0xf646f693#32, 0x00c686b3#32, 0x00c1fe37#32, 0x118e0713#32,
  0x01053803#32, 0x00d73c23#32, 0x00c5b823#32, 0x00961613#32, 0x01060633#32,
  0x20083693#32, 0x0016c893#32, 0x0117b823#32, 0xfff68693#32, 0xf006f693#32,
  0x010686b3#32, 0x00d73823#32, 0x00c5b423#32, 0x00853503#32, 0x00561593#32,
  0x00a61613#32, 0x40b60633#32, 0x00a60633#32, 0x3c053593#32, 0x0015c693#32,
  0x00d7b423#32, 0xfff58593#32, 0xe205f593#32, 0x62033683#32, 0x00a58533#32,
  0x00a73423#32, 0xfec2b823#32, 0x2006b513#32, 0x00154593#32, 0x0eb3bc23#32,
  0xfff50513#32, 0xf0057513#32, 0x00d50533#32, 0x10ae3c23#32, 0x80040513#32,
  0x9d050513#32]

shrincs_block postRun := symRun {noAlias := true} postCode 0x1000#64 56

theorem post_at : CodeAt signImage 0x1630#64 postCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
def dest (s : MachineState) := postRun.res.st.toState s 0x1710

theorem setup_steps (s : MachineState) (hp : s.pc = 0x1630)
    (h8 : s.getReg .x8 = 16773152) (h19 : s.getReg .x19 = 16769544) :
    Steps signImage s 56 56 (dest s) ∧ (dest s).getReg .x10 = 16769520 ∧
    RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28] s (dest s) := by
  have ho : postRun.res.obligs s := by
    simp only [Result.obligs,postRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h19]
    decide
  refine ⟨symRun_reloc postRun rfl post_at s hp ho,?_,
    SymState.regsPreserved (st := postRun.res.st) rfl s _⟩
  simp only [dest,SymState.toState_getReg,postRun.res,RegFile.get,E.eval,BinOp.eval,h8]
  rfl


def treeBase (i : ℕ) := BitVec.ofNat 64 (364528 + 8*i)
def shallowBase (i : ℕ) := BitVec.ofNat 64 (12710136 + 8*i)
def indexBase (i : ℕ) := BitVec.ofNat 64 (12710168 + 8*i)
def leafWord (s : MachineState) (i : ℕ) := s.getMem (leafAddr i)
def tall (s : MachineState) (i : ℕ) : Word :=
  if BitVec.ult (leafWord s i) (BitVec.ofNat 64 (deep i)) then 1 else 0
def idx (s : MachineState) (i : ℕ) :=
  ((tall s i + 18446744073709551615#64) &&& BitVec.ofNat 64 (2^64-deep i/2)) + leafWord s i
def light (s : MachineState) (i : ℕ) := tall s i ^^^ 1#64
def t1 (s : MachineState) := (leafWord s 3 <<< 9) + leafWord s 2
def t0 (s : MachineState) := (t1 s <<< 10) - (t1 s <<< 5) + leafWord s 1

def written (s : MachineState) (p : Word) :=
  if p = indexBase 0 then idx s 0 else
  if p = shallowBase 0 then light s 0 else
  if p = treeBase 0 then t0 s else
  if p = indexBase 1 then idx s 1 else
  if p = shallowBase 1 then light s 1 else
  if p = treeBase 1 then t1 s else
  if p = indexBase 2 then idx s 2 else
  if p = shallowBase 2 then light s 2 else
  if p = treeBase 2 then leafWord s 3 else
  if p = indexBase 3 then idx s 3 else
  if p = shallowBase 3 then light s 3 else
  if p = treeBase 3 then (0 : Word) else
  if p = 16769520 then s.getReg .x11 else
  if p = 16769528 then s.getReg .x10 else
  if p = 16769536 then s.getReg .x12 else
  if p = 16769544 then s.getReg .x13 else s.getMem p

theorem dest_mem (s : MachineState) (p : Word) (h19 : s.getReg .x19 = 16769544) :
    (dest s).getMem p = written s p := by
  simp only [dest,SymState.toState_getMem,postRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h19]
  rfl

theorem index_math (s : MachineState) (p : Pos) (i : ℕ) (hi : i < 4)
    (he : (leafWord s i).toNat = HT.leaf p i) :
    (idx s i).toNat = HT.index p i ∧ (light s i).toNat = HT.shallow p i := by
  have hl : (leafWord s i).toNat < 1024 := by rw [he]; exact Address.leaf_lt _ _
  have hd : (BitVec.ofNat 64 (deep i)).toNat = deep i := by interval_cases i <;> decide
  simp only [idx,light,tall,BitVec.ult_iff_toNat_lt,hd,HT.index,HT.shallow,← he]
  split
  · rename_i h
    simp only [if_neg (Nat.not_le_of_lt h)]
    constructor
    · rw [show ((1 : Word) + 18446744073709551615#64) = 0#64 from rfl,BitVec.zero_and,
        show 0#64 = (0 : Word) from rfl,zero_add]
    · rfl
  · rename_i h
    simp only [if_pos (Nat.le_of_not_lt h)]
    constructor
    · have hmask : (((0 : Word) + 18446744073709551615#64) &&&
          BitVec.ofNat 64 (2^64-deep i/2)).toNat = 2^64-deep i/2 := by
        interval_cases i <;> decide
      rw [BitVec.toNat_add,hmask]
      interval_cases i <;> simp only [deep] at * <;> omega
    · rfl

theorem tree_math (s : MachineState) (p : Pos) (h : ∀ i, i < 4 → (leafWord s i).toNat = HT.leaf p i) :
    (t0 s).toNat = HT.tree p 0 ∧ (t1 s).toNat = HT.tree p 1 ∧
    (leafWord s 3).toNat = HT.tree p 2 ∧ 0 = HT.tree p 3 := by
  have ht : p.val < 107139301376 := p.isLt
  have h1 : (t1 s).toNat = HT.tree p 1 := by
    rw [t1,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,h 3 (by decide),h 2 (by decide)]
    norm_num [HT.leaf,HT.tree,HT.span,N]
    omega
  refine ⟨?_,h1,?_,?_⟩
  · rw [t0,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq,Nat.shiftLeft_eq,h1,h 1 (by decide)]
    norm_num [HT.leaf,HT.tree,HT.span,N]
    omega
  · rw [h 3 (by decide)]
    norm_num [HT.leaf,HT.tree,HT.span,N]
    omega
  · norm_num [HT.tree,HT.span,N]; omega

def numAt (s : MachineState) : Quad :=
  ⟨s.getMem 16769520,s.getMem 16769528,s.getMem 16769536,s.getMem 16769544⟩

def protectedAddr (p : Word) := (p.toNat < 364528 ∨ 364560 ≤ p.toNat) ∧
    (p.toNat < 12710136 ∨ 12710200 ≤ p.toNat) ∧ (p.toNat < 16769520 ∨ 16769552 ≤ p.toNat)

theorem dest_preserves (s : MachineState) (h19 : s.getReg .x19 = 16769544)
    (p : Word) (hp : protectedAddr p) : (dest s).getMem p = s.getMem p := by
  rw [dest_mem _ _ h19,written]
  repeat' first | rfl | (rw [if_neg (by intro he; rw [he] at hp; exact absurd hp (by unfold protectedAddr; decide))])

structure PathData (s : MachineState) (p : Pos) : Prop where
  pos : (s.getMem totalAddr).toNat = p.val
  leaves : ∀ i, i < 4 → (s.getMem (leafAddr i)).toNat = HT.leaf p i
  trees : ∀ i, i < 4 → (s.getMem (treeBase i)).toNat = HT.tree p i
  depths : ∀ i, i < 4 → (s.getMem (shallowBase i)).toNat = HT.shallow p i
  indices : ∀ i, i < 4 → (s.getMem (indexBase i)).toNat = HT.index p i

theorem path_data {s v : MachineState} {x : Answer} {q : Digest}
    (h : Decoded s v x q) (h19 : v.getReg .x19 = 16769544) :
    PathData (dest v) q.1 ∧ numAt (dest v) = regs v := by
  obtain ⟨e0,e1,e2,e3⟩ := tree_math v q.1 h.leaves
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [dest_preserves _ h19 _ (by unfold protectedAddr; decide),h.pos]
  · intro i hi
    rw [dest_preserves _ h19 _ (by  unfold protectedAddr; interval_cases i <;> decide),h.leaves _ hi]
  · intro i hi
    rw [dest_mem _ _ h19]
    interval_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  · intro i hi
    rw [dest_mem _ _ h19]
    have hl := (index_math v q.1 i hi (h.leaves i hi)).2
    interval_cases i <;> exact hl
  · intro i hi
    rw [dest_mem _ _ h19]
    have hl := (index_math v q.1 i hi (h.leaves i hi)).1
    interval_cases i <;> exact hl
  · simp only [numAt,dest_mem _ _ h19]
    rfl

theorem call_steps (s : MachineState) (hp : s.pc = 0x1710) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = 0x1c1c ∧ u.getReg .x1 = 0x1718 ∧
      RegsPreserved [.x1] s u ∧ u.mem = s.mem := by
  let v := execInstrBr s (.AUIPC .x1 0)
  have hf : fetch signImage s = some (.base (.AUIPC .x1 0)) := by unfold fetch;rw [hp];rfl
  have h : Steps signImage s 1 1 v := Steps.step hf rfl (.refl _)
  have pv : v.pc = 0x1714 := by change s.pc + 4 = _; rw [hp]; rfl
  have hv : fetch signImage v = some (.base (.JALR .x1 .x1 0x50c)) := by unfold fetch;rw [pv];rfl
  have h2 : Steps signImage v 1 1 (execInstrBr v (.JALR .x1 .x1 0x50c)) :=
    Steps.step hv rfl (.refl _)
  refine ⟨_,h.trans h2,?_,?_,?_,rfl⟩
  · simp only [v,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0),hp]
    rfl
  · change v.pc + 4 = _
    rw [pv]; rfl
  · intro r hr
    have ne : r ≠ .x1 := by simpa using hr
    simp only [v,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ne)]


def callClobbers : List Reg :=
  [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29]

structure RouteEntry (s u : MachineState) (x : Answer) (q : Digest) : Prop where
  pc : u.pc = 0x1c1c
  link : u.getReg .x1 = 0x1718
  arg : u.getReg .x10 = 16769520
  path : PathData u q.1
  number : (numAt u).num = x.toNat / HMSG_T / positions
  rank : (numAt u).num % routes = q.2.val
  retries : u.getMem 16769512 = s.getReg .x6
  flag2 : u.getMem 16769472 = Scan.addr2 (Scan.bucket x)
  flag3 : u.getReg .x27 = Scan.addr3 (Scan.top x)
  kept : RegsPreserved callClobbers s u
  frame : ∀ p, unaffected p → protectedAddr p → u.getMem p = s.getMem p

private theorem state_eq {u v : MachineState} (h : u.mem = v.mem) :
    u.getMem = v.getMem := by unfold MachineState.getMem;rw [h]

theorem path_steps {s v : MachineState} {x : Answer} {q : Digest}
    (h : Decoded s v x q) (h8 : s.getReg .x8 = 16773152) (h19 : s.getReg .x19 = 16769544) :
    ∃ u, Steps signImage v 58 58 u ∧ RouteEntry s u x q := by
  have sp := (h.kept _ (by decide)).trans h8
  have stack := (h.kept _ (by decide)).trans h19
  obtain ⟨hv,harg,rv⟩ := setup_steps v h.pc sp stack
  obtain ⟨path,hn⟩ := path_data h stack
  obtain ⟨u,hu,pc,link,ru,mu⟩ := call_steps (dest v) rfl
  have mem := state_eq mu
  have num : numAt u = regs v := by rw [numAt,mem]; exact hn
  have e : ∀ p, protectedAddr p → u.getMem p = v.getMem p :=
    fun p hp => (congrFun mem p).trans (dest_preserves _ stack _ hp)
  have rp := rv.trans (c := callClobbers) ru (by simp [callClobbers]) (by simp [callClobbers])
  refine ⟨u,hv.trans hu,pc,link,(ru _ (by decide)).trans harg,?_,by rw [num,h.rest],
    by rw [num,h.rank],(e 16769512 (by unfold protectedAddr;decide)).trans h.retries,
    (e 16769472 (by unfold protectedAddr;decide)).trans h.flag2,(rp _ (by decide)).trans h.flag3,
    h.kept.trans rp (by simp [modified,callClobbers]) (fun _ a => a),
    fun p a b => (e _ b).trans (h.frame _ a)⟩
  rcases path with ⟨hp,hl,ht,hd,hi⟩
  constructor <;> rw [mem] <;> assumption

theorem scan_route (s : MachineState) (m : Answer) (r : Salt) (t : Top)
    (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) (f : ℕ) (hf : f ≤ 2^26)
    (ht : Scan.ReadyTables s t bad3 bad2) (hl : Scan.Loop s r m (2^26-f))
    (hp : s.pc = if f = 0 then 0x1758 else 0x12dc) (hr : Radices s) :
    SimRun signImage s (Scan.first m r t bad3 bad2 f) (129*f+340)
      (fun u a c => c.blocks = c.calls ∧ c.calls + Scan.unused a = f ∧
        c.cycles ≤ 258*c.calls + (if a.isSome then 601 else 0) ∧
        match a with
        | none => Scan.ResultAt s m r t bad3 bad2 f u none c
        | some hit => ∃ v cost, Scan.ResultAt s m r t bad3 bad2 f v (some hit) cost ∧
            RouteEntry v u hit.answer hit.digest ∧ c = cost.add ⟨340,601,0,0⟩) := by
  have h := scan_decode s m r t bad3 bad2 f hf ht hl hp hr
  refine h.then_steps_var (M := 58) ?_
  rintro v a c ⟨hb,hc,he,ha⟩ _
  cases a with
  | none =>
    exact ⟨0,0,v,by decide,.refl _,hb,hc,he,ha⟩
  | some hit =>
    obtain ⟨w,cost,hw,hv,rfl⟩ := ha
    obtain ⟨u,hu,path⟩ := path_steps hv hw.done.2.2.1.sp hw.done.2.2.1.base
    exact ⟨58,58,u,le_rfl,hu,hb,hc,by
      change cost.cycles + 543 ≤ 258 * cost.calls + 543 at he
      change cost.cycles + 543 + 58 ≤ 258 * cost.calls + 601
      omega,w,cost,hw,path,rfl⟩

end Digits
end ShrincsGolfCandidate.Match.Tapered.Native
