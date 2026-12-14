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

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Routing
open Digits Contest

/-- 6 instructions, 6 ordinary cycles. -/
def bitCode : List (BitVec 32) := [
  0x00c5d7b3#32, 0x0017f793#32, 0x00f6b023#32, 0x00160613#32, 0x00868693#32,
  0xfee616e3#32]

shrincs_block bitRun := symRun {noAlias := true} bitCode 0x1000#64 6

theorem bit_at : CodeAt signImage 0x1c40#64 bitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem verifier_bit_at : CodeAt verifyImage 0x1e68#64 bitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- Each branch bit in the rank determines one 64-bit slot. The very
first bit selects the root. Both native programs use the same loop. -/
def cell (base : Word) (i : ℕ) := base + BitVec.ofNat 64 (8*i)

def bitWord (w : Word) (i : ℕ) : Word := (w >>> i) &&& 1

theorem low_bits (x : Quad) (q : Digest) (h : x.num % routes = q.2.val)
    (i : ℕ) (hi : i < 50) :
    (bitWord x.a i).toNat = (q.2.val.testBit i).toNat := by
  have he : q.2.val % 2^50 = x.a.toNat % 2^50 := by
    rw [← h,routes,Nat.mod_mod_of_dvd _ (dvd_mul_right (2^50) (rankCount^10)),Quad.num]
    omega
  have hb : q.2.val.testBit i = x.a.toNat.testBit i := by
    have e := congrArg (fun n => Nat.testBit n i) he
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] using e
  rw [hb,bitWord,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show (1 : Word).toNat = 1 from rfl,Nat.and_one_is_mod,Nat.testBit_eq_decide_div_mod_eq]
  have : x.a.toNat / 2^i % 2 = 0 ∨ x.a.toNat / 2^i % 2 = 1 := by omega
  rcases this with e|e <;> rw [e] <;> rfl

theorem root (x : Quad) (q : Digest) (h : x.num % routes = q.2.val) :
    (bitWord x.a 0).toNat = q.route.root.toNat := low_bits x q h 0 (by decide)

theorem branch (x : Quad) (q : Digest) (h : x.num % routes = q.2.val)
    (l : ℕ) (hl : l < 49) :
    (bitWord x.a (l+1)).toNat = (q.route.branch l).toNat := by
  rw [low_bits x q h _ (by omega)]
  simp only [Digest.route,Route.ofRank,decide_eq_true hl,Bool.true_and]

def bitTemps : List Reg := [.x12,.x13,.x15]

theorem bit_steps {img : Image} {pc : Word} (code : CodeAt img pc bitCode)
    (s : MachineState) (base w : Word) (i : ℕ) (hi : i < 50)
    (hp : s.pc = pc) (h11 : s.getReg .x11 = w) (h12 : (s.getReg .x12).toNat = i)
    (h13 : s.getReg .x13 = cell base i) (h14 : s.getReg .x14 = 50)
    (hv : accessValid (cell base i) 8 = true) :
    ∃ u, Steps img s 6 6 u ∧ u.pc = (if i+1 = 50 then pc + 24 else pc) ∧
      (u.getReg .x12).toNat = i+1 ∧ u.getReg .x13 = cell base (i+1) ∧
      RegsPreserved bitTemps s u ∧
      ∀ a, u.getMem a = if a = cell base i then bitWord w i else s.getMem a := by
  have ho : bitRun.res.obligs s := by
    simp only [Result.obligs,bitRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h13]
    rw [show 0#64 = (0 : Word) from rfl,add_zero]; exact hv
  have h := symRun_reloc bitRun rfl code s hp ho
  have hn : (s.getReg .x12 + 1#64).toNat = i+1 := by
    rw [BitVec.toNat_add,h12,show (1#64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,h,?_,hn,?_,SymState.regsPreserved rfl s _,?_⟩
  · simp only [SymState.toState_pc,bitRun.res,E.eval,CmpOp.eval,BinOp.eval,
      bne_iff_ne,ne_eq,h14]
    have he : s.getReg .x12 + 1#64 = 50 ↔ i+1 = 50 := by
      rw [BitVec.toNat_eq,hn]; rfl
    by_cases hc : i+1 = 50
    · rw [if_neg (not_not.mpr (he.mpr hc)),if_pos hc]
      exact bv_reloc_eq pc _ _ rfl
    · rw [if_pos (mt he.mp hc),if_neg hc]
      exact (bv_reloc_eq pc _ 0 rfl).trans (add_zero pc)
  · simp only [SymState.toState_getReg,bitRun.res,RegFile.get,E.eval,BinOp.eval,h13]
    rw [cell,cell,add_assoc,show 8#64 = BitVec.ofNat 64 8 from rfl,bv_ofNat_add,Nat.mul_succ]
  · intro a
    simp only [SymState.toState_getMem,bitRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h13,h12,h11,Nat.mod_eq_of_lt (show i < 64 by omega)]
    rw [show 0#64 = (0 : Word) from rfl,add_zero]
    rfl


def room (base : Word) (k : ℕ) : Prop :=
  base.toNat + 8*k ≤ MEMORY_BYTES ∧ base.toNat % 8 = 0

theorem cell_nat {base : Word} {k i : ℕ} (h : room base k) (hi : i ≤ k) :
    (cell base i).toNat = base.toNat + 8*i := by
  unfold room MEMORY_BYTES at h
  rw [cell,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem cell_valid {base : Word} {k i : ℕ} (h : room base k) (hi : i < k) :
    accessValid (cell base i) 8 = true := by
  apply accessValid_of_nat <;> rw [cell_nat h hi.le] <;> unfold room at h <;> omega

theorem cell_next (base : Word) (i : ℕ) : cell base i + 8#64 = cell base (i+1) := by
  rw [cell,cell,add_assoc,show 8#64 = BitVec.ofNat 64 8 from rfl,bv_ofNat_add,Nat.mul_succ]

theorem cell_ne {base : Word} {k i j : ℕ} (h : room base k) (hi : i ≤ k)
    (hj : j ≤ k) (hne : i ≠ j) : cell base i ≠ cell base j := by
  rw [ne_eq,BitVec.toNat_eq,cell_nat h hi,cell_nat h hj]
  omega

def outside (p base : Word) (lo hi : ℕ) :=
  p.toNat < base.toNat + 8*lo ∨ base.toNat + 8*hi ≤ p.toNat

theorem outside_ne {p base : Word} {lo hi k i : ℕ} (h : room base k)
    (ha : outside p base lo hi) (hl : lo ≤ i) (hr : i < hi) (hk : i ≤ k) :
    p ≠ cell base i := by
  unfold outside at ha
  rw [ne_eq,BitVec.toNat_eq,cell_nat h hk]
  omega

structure BitState (pc base w : Word) (i : ℕ) (s : MachineState) : Prop where
  atPC : s.pc = if i = 50 then pc + 24 else pc
  word : s.getReg .x11 = w
  index : (s.getReg .x12).toNat = i
  ptr : s.getReg .x13 = cell base i
  bound : s.getReg .x14 = 50
  stored : ∀ j, j < i → s.getMem (cell base j) = bitWord w j

theorem write_bits {img : Image} {pc : Word} (code : CodeAt img pc bitCode)
    {s : MachineState} {base w : Word} (h : BitState pc base w 0 s)
    (r : room base 50) (i : ℕ) (hi : i ≤ 50) :
    ∃ u, Steps img s (6*i) (6*i) u ∧ BitState pc base w i u ∧
      RegsPreserved bitTemps s u ∧ ∀ p, outside p base 0 50 → u.getMem p = s.getMem p := by
  induction i with
  | zero => exact ⟨s,.refl _,h,RegsPreserved.refl _ _,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,hv,cv,rv,mv⟩ := ih (by omega)
    have hp := cv.atPC
    rw [if_neg (by omega)] at hp
    obtain ⟨u,hu,pu,u12,u13,ru,mu⟩ :=
      bit_steps code v base w i hi hp cv.word cv.index cv.ptr cv.bound (cell_valid r hi)
    refine ⟨u,(hv.trans hu).of_eq (by omega) (by omega),?_,
      rv.trans ru (fun _ e => e) (fun _ e => e),?_⟩
    · refine ⟨pu,(ru _ (by decide)).trans cv.word,u12,u13,(ru _ (by decide)).trans cv.bound,?_⟩
      intro j hj
      rw [mu]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · rw [if_neg (cell_ne r (by omega) (by omega) lt.ne),cv.stored j lt]
      · rw [if_pos rfl]
    · intro p ha
      rw [mu,if_neg (outside_ne r ha (Nat.zero_le _) hi (by omega)),mv _ ha]

def Directions (s : MachineState) (base : Word) (q : Digest) : Prop :=
  (s.getMem (cell base 0)).toNat = q.route.root.toNat ∧
    ∀ l, l < 49 → (s.getMem (cell base (l+1))).toNat = (q.route.branch l).toNat

theorem directions {img : Image} {pc : Word} (code : CodeAt img pc bitCode)
    {s : MachineState} {base : Word} {x : Quad} {q : Digest}
    (h : BitState pc base x.a 0 s) (r : room base 50) (hr : x.num % routes = q.2.val) :
    ∃ u, Steps img s 300 300 u ∧ u.pc = pc + 24 ∧ Directions u base q ∧
      RegsPreserved bitTemps s u ∧ ∀ p, outside p base 0 50 → u.getMem p = s.getMem p := by
  obtain ⟨u,hu,c,ru,mu⟩ := write_bits code h r 50 (by decide)
  refine ⟨u,hu,c.atPC,⟨?_,?_⟩,ru,mu⟩
  · rw [c.stored 0 (by decide),root x q hr]
  · intro l hl
    rw [c.stored _ (by omega),branch x q hr _ hl]

/-- 7 instructions, 7 ordinary cycles. -/
def advanceCode : List (BitVec 32) := [
  0x00168693#32, 0x01d8b023#32, 0x00888893#32, 0x00878793#32, 0x00880813#32,
  0x00270713#32, 0x04668263#32]

shrincs_block advanceRun := symRun {noAlias := true} advanceCode 0x1000#64 7

/-- 3 instructions, 3 ordinary cycles. -/
def chooseCode : List (BitVec 32) := [
  0x00a6be13#32, 0x01c61e33#32, 0x00d2e663#32]

shrincs_block chooseRun := symRun {noAlias := true} chooseCode 0x1000#64 3

/-- 2 instructions, 2 ordinary cycles. -/
def denseCode : List (BitVec 32) := [
  0x001e0e93#32, 0x0100006f#32]

shrincs_block denseRun := symRun {noAlias := true} denseCode 0x1000#64 2

/-- 1 instructions, 1 ordinary cycles. -/
def halfCode : List (BitVec 32) := [
  0x00075e83#32]

/-- 2 instructions, 5 ordinary cycles. -/
def reduceRingCode : List (BitVec 32) := [
  0x01d60633#32, 0x02767eb3#32]

shrincs_block reduceRingRun := symRun {noAlias := true} reduceRingCode 0x1000#64 2

/-- 3 instructions, 3 ordinary cycles. -/
def sideCode : List (BitVec 32) := [
  0x00083f03#32, 0x000e0613#32, 0x000f0463#32]

shrincs_block sideRun := symRun {noAlias := true} sideCode 0x1000#64 3

/-- 1 instructions, 1 ordinary cycles. -/
def useRightCode : List (BitVec 32) := [
  0x000e8613#32]

shrincs_block useRightRun := symRun {noAlias := true} useRightCode 0x1000#64 1

/-- 2 instructions, 2 ordinary cycles. -/
def placeCode : List (BitVec 32) := [
  0x00c7b023#32, 0xfa0f08e3#32]

shrincs_block placeRun := symRun {noAlias := true} placeCode 0x1000#64 2

/-- 2 instructions, 2 ordinary cycles. -/
def swapCode : List (BitVec 32) := [
  0x000e0e93#32, 0xfa9ff06f#32]

shrincs_block swapRun := symRun {noAlias := true} swapCode 0x1000#64 2

structure RingCode (img : Image) (pc : Word) : Prop where
  advance : CodeAt img pc advanceCode
  choose : CodeAt img (pc + 28) chooseCode
  dense : CodeAt img (pc + 40) denseCode
  half : CodeAt img (pc + 48) halfCode
  reduceRing : CodeAt img (pc + 52) reduceRingCode
  side : CodeAt img (pc + 60) sideCode
  useRight : CodeAt img (pc + 72) useRightCode
  place : CodeAt img (pc + 76) placeCode
  swap : CodeAt img (pc + 84) swapCode

theorem sign_ring : RingCode signImage 0x1ca0 where
  advance := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  choose := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  dense := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  half := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  reduceRing := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  side := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  useRight := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  place := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  swap := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem verify_ring : RingCode verifyImage 0x1ec8 where
  advance := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  choose := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  dense := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  half := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  reduceRing := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  side := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  useRight := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  place := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
  swap := CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem width_bound (l : ℕ) : width l ≤ 2203 := by
  unfold width
  split
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (show l+1 ≤ 11 by omega)
    omega
  · exact le_rfl

theorem index_bound (r : Route) (l : ℕ) : r.index l < 2203 :=
  lt_of_lt_of_le (r.index_lt _) (width_bound _)

theorem left_spec (l : ℕ) (r : Route) (a : Word) (ha : a.toNat = r.index l) :
    (a <<< ((if l < 10 then (1 : Word) else 0).toNat % 64)).toNat =
      child l (r.index l) false := by
  have hz := index_bound r l
  rw [BitVec.toNat_shiftLeft,ha,Nat.shiftLeft_eq,child]
  split
  · change r.index l * 2 % 2^64 = 2*r.index l + 0
    omega
  · change r.index l * 1 % 2^64 = (r.index l + 0 * X l) % 2203
    omega

theorem choose_steps {img : Image} {pc : Word} (code : RingCode img pc)
    (s : MachineState) (r : Route) (l : ℕ) (hp : s.pc = pc + 28)
    (h5 : s.getReg .x5 = 9) (h12 : (s.getReg .x12).toNat = r.index l)
    (h13 : (s.getReg .x13).toNat = l) :
    ∃ u, Steps img s 3 3 u ∧ u.pc = (if l < 10 then pc + 40 else pc + 48) ∧
      (u.getReg .x28).toNat = child l (r.index l) false ∧
      RegsPreserved [.x28] s u ∧ u.mem = s.mem := by
  have h := symRun_reloc chooseRun rfl code.choose s hp (by trivial)
  refine ⟨_,h,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [SymState.toState_pc,chooseRun.res,E.eval,CmpOp.eval,
      h5,BitVec.ult_iff_toNat_lt,h13,show (9 : Word).toNat = 9 from rfl]
    split_ifs <;> first | omega | exact bv_reloc_off pc _ _ _ rfl
  · simp only [SymState.toState_getReg,chooseRun.res,RegFile.get,E.eval,BinOp.eval,
      BitVec.ult_iff_toNat_lt,h13,show (10#64).toNat = 10 from rfl]
    exact left_spec l r _ h12

theorem dense_steps {img : Image} {pc : Word} (code : RingCode img pc)
    (s : MachineState) (r : Route) (l : ℕ) (hl : l < 10) (hp : s.pc = pc + 40)
    (h28 : (s.getReg .x28).toNat = child l (r.index l) false) :
    ∃ u, Steps img s 2 2 u ∧ u.pc = pc + 60 ∧
      (u.getReg .x29).toNat = child l (r.index l) true ∧
      RegsPreserved [.x29] s u ∧ u.mem = s.mem := by
  have h := symRun_reloc denseRun rfl code.dense s hp (by trivial)
  refine ⟨_,h,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [SymState.toState_pc,denseRun.res,E.eval]; exact bv_reloc_off pc 40 _ 60 rfl
  have hz := index_bound r l
  simp only [SymState.toState_getReg,denseRun.res,RegFile.get,E.eval,BinOp.eval,
    BitVec.toNat_add,h28,child,if_pos hl,Bool.toNat_false,Bool.toNat_true,
    show (1#64).toNat = 1 from rfl]
  omega

theorem load_half {img : Image} {s : MachineState} {rd rs : Reg}
    (hf : fetch img s = some (.base (.LHU rd rs 0)))
    (hv : accessValid (s.getReg rs) 2 = true) :
    Steps img s 1 1
      ((s.setReg rd ((s.getHalfword (s.getReg rs)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LHU rd rs 0)) =
      some ((s.setReg rd ((s.getHalfword (s.getReg rs)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,show signExtend12 0#12 = (0 : Word) from rfl,
      hv,execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem sparse_steps {img : Image} {pc : Word} (code : RingCode img pc)
    (s : MachineState) (r : Route) (l : ℕ) (hl : ¬l < 10) (hp : s.pc = pc + 48)
    (h7 : s.getReg .x7 = 2203) (h12 : (s.getReg .x12).toNat = r.index l)
    (hv : accessValid (s.getReg .x14) 2 = true)
    (hx : (s.getHalfword (s.getReg .x14)).toNat = X l) :
    ∃ u, Steps img s 3 6 u ∧ u.pc = pc + 60 ∧
      (u.getReg .x29).toNat = child l (r.index l) true ∧
      RegsPreserved [.x12,.x29] s u ∧ u.mem = s.mem := by
  have hf : fetch img s = some (.base (.LHU .x29 .x14 0)) := by
    rw [CodeAt.fetch_at code.half 0 0x00075e83#32 rfl s (by simpa using hp)]
    rfl
  let v := (s.setReg .x29 ((s.getHalfword (s.getReg .x14)).zeroExtend 64)).setPC (s.pc + 4#64)
  have pv : v.pc = pc + 52 := by change s.pc + 4#64 = _;rw [hp,add_assoc];rfl
  have v7 : v.getReg .x7 = 2203 := h7
  have v12 : (v.getReg .x12).toNat = r.index l := h12
  have v29 : (v.getReg .x29).toNat = X l := by
    unfold v
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide),
      BitVec.toNat_setWidth,hx,Nat.mod_eq_of_lt (by have := (s.getHalfword (s.getReg .x14)).isLt;omega)]
  have h := symRun_reloc reduceRingRun rfl code.reduceRing v pv (by trivial)
  have hv' : Steps img s 1 1 v := load_half hf hv
  refine ⟨_,hv'.trans h,?_,?_,?_,rfl⟩
  · simp only [SymState.toState_pc,reduceRingRun.res,E.eval]; exact bv_reloc_off pc 52 _ 60 rfl
  · have hz := index_bound r l
    have := (s.getHalfword (s.getReg .x14)).isLt
    simp only [SymState.toState_getReg,reduceRingRun.res,RegFile.get,E.eval,BinOp.eval,v7,
      rv64_remu_toNat _ _ (by decide : (2203 : Word) ≠ 0#64),BitVec.toNat_add,
      v12,v29,child,if_neg hl,Bool.toNat_true,one_mul]
    rw [Nat.mod_eq_of_lt (show r.index l + X l < 2^64 by omega)]
    rfl
  · have rv : RegsPreserved [.x12,.x29] s v := by
      intro a ha
      unfold v
      rw [MachineState.getReg_setPC]
      exact setReg_regsPreserved (clob := [.x12,.x29]) (rd := .x29) (by decide) s _ a ha
    exact rv.trans (SymState.regsPreserved (clob := [.x12,.x29]) rfl v _)
      (fun _ e => e) (fun _ e => e)


theorem children {img : Image} {pc : Word} (code : RingCode img pc)
    (s : MachineState) (r : Route) (l : ℕ) (hp : s.pc = pc + 28)
    (h5 : s.getReg .x5 = 9) (h7 : s.getReg .x7 = 2203)
    (h12 : (s.getReg .x12).toNat = r.index l) (h13 : (s.getReg .x13).toNat = l)
    (hx : 10 ≤ l → accessValid (s.getReg .x14) 2 = true ∧
      (s.getHalfword (s.getReg .x14)).toNat = X l) :
    ∃ u, Steps img s (if l < 10 then 5 else 6) (if l < 10 then 5 else 9) u ∧
      u.pc = pc + 60 ∧ (u.getReg .x28).toNat = child l (r.index l) false ∧
      (u.getReg .x29).toNat = child l (r.index l) true ∧
      RegsPreserved [.x12,.x28,.x29] s u ∧ u.mem = s.mem := by
  obtain ⟨v,hv,pv,v28,rv,mv⟩ := choose_steps code s r l hp h5 h12 h13
  by_cases hl : l < 10
  · rw [if_pos hl] at pv
    rw [if_pos hl,if_pos hl]
    obtain ⟨u,hu,pu,u29,ru,mu⟩ := dense_steps code v r l hl pv v28
    exact ⟨u,hv.trans hu,pu,by rw [ru .x28 (by decide),v28],u29,
      rv.trans ru (by simp) (by simp),mu.trans mv⟩
  · rw [if_neg hl] at pv
    rw [if_neg hl,if_neg hl]
    have x := hx (by omega)
    have h14 : v.getHalfword (v.getReg .x14) = s.getHalfword (s.getReg .x14) := by
      rw [rv .x14 (by decide)]
      unfold MachineState.getHalfword MachineState.getMem
      rw [mv]
    obtain ⟨u,hu,pu,u29,ru,mu⟩ := sparse_steps code v r l hl pv
      ((rv _ (by decide)).trans h7) (by rw [rv _ (by decide),h12])
      (by rw [rv _ (by decide)];exact x.1) (by rw [h14];exact x.2)
    exact ⟨u,hv.trans hu,pu,by rw [ru .x28 (by decide),v28],u29,
      rv.trans ru (by simp) (by simp),mu.trans mv⟩

theorem side_steps {img : Image} {pc : Word} (code : RingCode img pc)
    (s : MachineState) (b : Bool) (hp : s.pc = pc + 60)
    (hv : accessValid (s.getReg .x16) 8 = true)
    (hd : (s.getMem (s.getReg .x16)).toNat = b.toNat) :
    ∃ u, Steps img s 3 3 u ∧ u.pc = (if b then pc + 72 else pc + 76) ∧
      u.getReg .x12 = s.getReg .x28 ∧ (u.getReg .x30).toNat = b.toNat ∧
      RegsPreserved [.x12,.x30] s u ∧ u.mem = s.mem := by
  have ho : sideRun.res.obligs s := by
    simp only [Result.obligs,sideRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64 = (0 : Word) from rfl,add_zero]
    exact hv
  have h := symRun_reloc sideRun rfl code.side s hp ho
  refine ⟨_,h,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [SymState.toState_pc,sideRun.res,E.eval,CmpOp.eval,beq_iff_eq,
      show 0#64 = (0 : Word) from rfl,BitVec.toNat_eq (x := s.getMem (s.getReg .x16)),hd,show (0 : Word).toNat = 0 from rfl]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,one_ne_zero,↓reduceIte,
      Bool.false_eq_true] <;> exact bv_reloc_off pc 60 _ _ rfl
  · rfl
  · simp only [SymState.toState_getReg,sideRun.res,RegFile.get,E.eval,
      show 0#64 = (0 : Word) from rfl,hd]

theorem right_steps {img : Image} {pc : Word} (code : RingCode img pc)
    (s : MachineState) (hp : s.pc = pc + 72) :
    ∃ u, Steps img s 1 1 u ∧ u.pc = pc + 76 ∧
      u.getReg .x12 = s.getReg .x29 ∧ RegsPreserved [.x12] s u ∧ u.mem = s.mem := by
  have h := symRun_reloc useRightRun rfl code.useRight s hp (by trivial)
  refine ⟨_,h,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [SymState.toState_pc,useRightRun.res,E.eval]
    exact bv_reloc_off pc 72 _ _ rfl
  · rfl

theorem place_steps {img : Image} {pc : Word} (code : RingCode img pc)
    (s : MachineState) (b : Bool) (hp : s.pc = pc + 76)
    (hv : accessValid (s.getReg .x15) 8 = true) (hd : (s.getReg .x30).toNat = b.toNat) :
    ∃ u, Steps img s 2 2 u ∧ u.pc = (if b then pc + 84 else pc) ∧
      RegsPreserved [] s u ∧
      ∀ p, u.getMem p = if p = s.getReg .x15 then s.getReg .x12 else s.getMem p := by
  have ho : placeRun.res.obligs s := by
    simp only [Result.obligs,placeRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64 = (0 : Word) from rfl,add_zero]
    exact hv
  have h := symRun_reloc placeRun rfl code.place s hp ho
  refine ⟨_,h,?_,SymState.regsPreserved rfl s _,?_⟩
  · simp only [SymState.toState_pc,placeRun.res,E.eval,CmpOp.eval,beq_iff_eq,
      show 0#64 = (0 : Word) from rfl,BitVec.toNat_eq (x := s.getReg .x30),hd,show (0 : Word).toNat = 0 from rfl]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,one_ne_zero,↓reduceIte,
      Bool.false_eq_true]
    · exact (bv_reloc_off pc 76 _ 0 rfl).trans (add_zero pc)
    · exact bv_reloc_off pc 76 _ _ rfl
  · intro p
    simp only [SymState.toState_getMem,placeRun.res,memEval,Addr.eval,E.eval,
      show 0#64 = (0 : Word) from rfl,add_zero]

theorem swap_steps {img : Image} {pc : Word} (code : RingCode img pc)
    (s : MachineState) (hp : s.pc = pc + 84) :
    ∃ u, Steps img s 2 2 u ∧ u.pc = pc ∧
      u.getReg .x29 = s.getReg .x28 ∧ RegsPreserved [.x29] s u ∧ u.mem = s.mem := by
  have h := symRun_reloc swapRun rfl code.swap s hp (by trivial)
  refine ⟨_,h,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [SymState.toState_pc,swapRun.res,E.eval]
    exact (bv_reloc_off pc 84 _ 0 rfl).trans (add_zero pc)
  · rfl


def turns (r : Route) (l : ℕ) := if r.branch l then 8 else 5

theorem follow_steps {img : Image} {pc : Word} (code : RingCode img pc)
    (s : MachineState) (r : Route) (l : ℕ) (hp : s.pc = pc + 60)
    (hv : accessValid (s.getReg .x16) 8 = true)
    (hd : (s.getMem (s.getReg .x16)).toNat = (r.branch l).toNat)
    (hi : accessValid (s.getReg .x15) 8 = true)
    (h28 : (s.getReg .x28).toNat = child l (r.index l) false)
    (h29 : (s.getReg .x29).toNat = child l (r.index l) true) :
    ∃ u, Steps img s (turns r l) (turns r l) u ∧ u.pc = pc ∧
      (u.getReg .x12).toNat = r.index (l+1) ∧ (u.getReg .x29).toNat = r.sibling l ∧
      RegsPreserved [.x12,.x29,.x30] s u ∧
      ∀ p, u.getMem p = if p = s.getReg .x15 then u.getReg .x12 else s.getMem p := by
  obtain ⟨v,hv',pv,v12,v30,rv,mv⟩ := side_steps code s _ hp hv hd
  have v15 := rv .x15 (by decide)
  have v29 := rv .x29 (by decide)
  have v28 := rv .x28 (by decide)
  unfold turns
  cases hb : r.branch l
  · rw [hb] at pv v30
    obtain ⟨u,hu,pu,ru,mu⟩ := place_steps code v false pv (by rw [v15];exact hi) v30
    refine ⟨u,hv'.trans hu,pu,?_,?_,rv.trans ru (by simp) (by simp),?_⟩
    · rw [ru .x12 (by decide),v12,h28,Route.index,hb]
    · rw [ru .x29 (by decide),v29,h29,Route.sibling,hb];rfl
    · intro p
      rw [mu,ru .x12 (by decide),v15]
      unfold MachineState.getMem;rw [mv]
  · rw [hb] at pv v30
    obtain ⟨w,hw,pw,w12,rw',mw⟩ := right_steps code v pv
    have w15 := (rw' .x15 (by decide)).trans v15
    obtain ⟨t,ht,pt,rt,mt⟩ := place_steps code w true pw (by rw [w15];exact hi)
      (by rw [rw' .x30 (by decide),v30])
    obtain ⟨u,hu,pu,u29,ru,mu⟩ := swap_steps code t pt
    have r1 : RegsPreserved [.x12,.x30] s w := rv.trans rw' (fun _ e => e) (by simp)
    have r2 : RegsPreserved [.x29] w u := rt.trans ru (by simp) (fun _ e => e)
    refine ⟨u,((hv'.trans hw).trans ht).trans hu,pu,?_,?_,
      r1.trans r2 (by simp) (by simp),?_⟩
    · rw [r2 .x12 (by decide),w12,v29,h29,Route.index,hb]
    · rw [u29,rt .x28 (by decide),rw' .x28 (by decide),v28,h28,Route.sibling,hb];rfl
    · intro p
      have hh : u.getMem p = t.getMem p := by unfold MachineState.getMem;rw [mu]
      rw [hh,mt,r2 .x12 (by decide),w15]
      unfold MachineState.getMem;rw [mw,mv]

def halfAddr (a : Word) (l : ℕ) := a + BitVec.ofNat 64 (2*l)
def advanceTemps : List Reg := [.x13,.x14,.x15,.x16,.x17]

theorem advance_steps {img : Image} {pc : Word} (code : RingCode img pc)
    (s : MachineState) (l : ℕ) (hl : l < 49) (hp : s.pc = pc)
    (h6 : s.getReg .x6 = 49) (h13 : (s.getReg .x13).toNat = l)
    (hv : accessValid (s.getReg .x17) 8 = true) :
    ∃ u, Steps img s 7 7 u ∧ u.pc = (if l+1 = 49 then pc + 92 else pc + 28) ∧
      (u.getReg .x13).toNat = l+1 ∧ u.getReg .x14 = s.getReg .x14 + 2#64 ∧
      u.getReg .x15 = s.getReg .x15 + 8#64 ∧ u.getReg .x16 = s.getReg .x16 + 8#64 ∧
      u.getReg .x17 = s.getReg .x17 + 8#64 ∧ RegsPreserved advanceTemps s u ∧
      ∀ p, u.getMem p = if p = s.getReg .x17 then s.getReg .x29 else s.getMem p := by
  have ho : advanceRun.res.obligs s := by
    simp only [Result.obligs,advanceRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64 = (0 : Word) from rfl,add_zero]
    exact hv
  have h := symRun_reloc advanceRun rfl code.advance s hp ho
  have hn : (s.getReg .x13 + 1#64).toNat = l+1 := by
    rw [BitVec.toNat_add,h13,show (1#64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,h,?_,hn,rfl,rfl,rfl,rfl,SymState.regsPreserved rfl s _,?_⟩
  · simp only [SymState.toState_pc,advanceRun.res,E.eval,CmpOp.eval,BinOp.eval,beq_iff_eq,h6,
      BitVec.toNat_eq (x := s.getReg .x13 + 1#64),hn,show (49 : Word).toNat = 49 from rfl]
    split <;> exact bv_reloc_eq pc _ _ rfl
  · intro p
    simp only [SymState.toState_getMem,advanceRun.res,memEval,Addr.eval,E.eval,
      show 0#64 = (0 : Word) from rfl,add_zero]

def Table (s : MachineState) (tab : Word) : Prop :=
  ∀ l, 10 ≤ l → l < 49 → (s.getHalfword (halfAddr tab l)).toNat = X l

structure Layout (base tab : Word) : Prop where
  space : room base 199
  bounds : tab.toNat + 98 ≤ MEMORY_BYTES
  aligned : tab.toNat % 2 = 0
  apart : base.toNat + 8*199 ≤ tab.toNat

theorem half_valid {tab : Word} {k i : ℕ} (h : tab.toNat + 2*k ≤ MEMORY_BYTES)
    (a : tab.toNat % 2 = 0) (hi : i < k) : accessValid (halfAddr tab i) 2 = true := by
  unfold MEMORY_BYTES at h
  have he : (halfAddr tab i).toNat = tab.toNat + 2*i := by
    rw [halfAddr,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  apply accessValid_of_nat <;> rw [he] <;> try unfold MEMORY_BYTES
  all_goals omega

theorem half_apart {base tab : Word} {k i : ℕ} (h : tab.toNat + 2*k ≤ MEMORY_BYTES)
    (a : base.toNat % 8 = 0) (hd : base.toNat + 8*199 ≤ tab.toNat) (hi : i < k) :
    base.toNat + 8*199 ≤ (alignToDword (halfAddr tab i)).toNat := by
  unfold MEMORY_BYTES at h
  rw [alignToDword_toNat,halfAddr,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem keep_table {s u : MachineState} {base tab : Word} (lay : Layout base tab)
    (h : Table s tab) (hm : ∀ p, base.toNat + 8*199 ≤ p.toNat → u.getMem p = s.getMem p) :
    Table u tab := by
  intro l hl hk
  unfold MachineState.getHalfword
  rw [hm _ (half_apart (k := 49) lay.bounds lay.space.2 lay.apart hk)]
  exact h l hl hk

structure Rows (s : MachineState) (base : Word) (r : Route) (n : ℕ) : Prop where
  indices : ∀ j, j ≤ n → (s.getMem (cell base (50+j))).toNat = r.index j
  siblings : ∀ j, j < n → (s.getMem (cell base (100+j))).toNat = r.sibling j

structure Progress (pc base tab : Word) (r : Route) (l : ℕ) (s : MachineState) : Prop where
  atPC : s.pc = if l = 49 then pc + 92 else pc + 28
  small : s.getReg .x5 = 9
  count : s.getReg .x6 = 49
  modulus : s.getReg .x7 = 2203
  current : (s.getReg .x12).toNat = r.index l
  level : (s.getReg .x13).toNat = l
  stride : s.getReg .x14 = halfAddr tab l
  indexPtr : s.getReg .x15 = cell base (50+(l+1))
  bitPtr : s.getReg .x16 = cell base (l+1)
  sibPtr : s.getReg .x17 = cell base (100+l)
  offsets : Table s tab
  path : ∀ j, j < 49 → (s.getMem (cell base (j+1))).toNat = (r.branch j).toNat
  rows : Rows s base r l

def loopTemps : List Reg := [.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30]
def roundN (r : Route) (l : ℕ) := (if l < 10 then 5 else 6) + turns r l + 7
def roundC (r : Route) (l : ℕ) := (if l < 10 then 5 else 9) + turns r l + 7

theorem placed {img : Image} {pc base tab : Word} (code : RingCode img pc)
    (lay : Layout base tab) {r : Route} {l : ℕ} {s : MachineState}
    (h : Progress pc base tab r l s) (hl : l < 49) :
    ∃ u, Steps img s (roundN r l) (roundC r l) u ∧
      u.pc = (if l+1 = 49 then pc+92 else pc+28) ∧
      (u.getReg .x12).toNat = r.index (l+1) ∧ (u.getReg .x13).toNat = l+1 ∧
      u.getReg .x14 = halfAddr tab (l+1) ∧ u.getReg .x15 = cell base (50+(l+1+1)) ∧
      u.getReg .x16 = cell base (l+1+1) ∧ u.getReg .x17 = cell base (100+(l+1)) ∧
      RegsPreserved loopTemps s u ∧
      (u.getMem (cell base (50+(l+1)))).toNat = r.index (l+1) ∧
      (u.getMem (cell base (100+l))).toNat = r.sibling l ∧
      ∀ p, p ≠ cell base (50+(l+1)) → p ≠ cell base (100+l) → u.getMem p = s.getMem p := by
  have hp := h.atPC
  rw [if_neg hl.ne] at hp
  have ht (hj : 10 ≤ l) : accessValid (s.getReg .x14) 2 = true ∧
      (s.getHalfword (s.getReg .x14)).toNat = X l := by
    rw [h.stride]
    exact ⟨half_valid (k := 49) lay.bounds lay.aligned hl,h.offsets l hj hl⟩
  obtain ⟨v,hv,pv,v28,v29,rv,mv⟩ :=
    children code s r l hp h.small h.modulus h.current h.level ht
  have v16 := (rv .x16 (by decide)).trans h.bitPtr
  have v15 := (rv .x15 (by decide)).trans h.indexPtr
  have vd : (v.getMem (v.getReg .x16)).toNat = (r.branch l).toNat := by
    rw [v16]; unfold MachineState.getMem;rw [mv];exact h.path l hl
  obtain ⟨w,hw,pw,w12,w29,rw',mw⟩ := follow_steps code v r l pv
    (by rw [v16]; exact cell_valid lay.space (by omega)) vd
    (by rw [v15]; exact cell_valid lay.space (by omega)) v28 v29
  have r1 : RegsPreserved [.x12,.x28,.x29,.x30] s w :=
    rv.trans rw' (by simp) (by simp)
  have w17 := (r1 .x17 (by decide)).trans h.sibPtr
  obtain ⟨u,hu,pu,u13,u14,u15,u16,u17,ru,mu⟩ :=
    advance_steps code w l hl pw ((r1 _ (by decide)).trans h.count)
      (by rw [r1 .x13 (by decide),h.level]) (by rw [w17];exact cell_valid lay.space (by omega))
  refine ⟨u,(hv.trans hw).trans hu,pu,by rw [ru .x12 (by decide),w12],u13,?_,?_,?_,?_,
    r1.trans ru (by simp [loopTemps]) (by simp [advanceTemps,loopTemps]),?_,?_,?_⟩
  · rw [u14,r1 .x14 (by decide),h.stride,halfAddr,halfAddr,add_assoc,
      show 2#64 = BitVec.ofNat 64 2 from rfl,bv_ofNat_add,Nat.mul_succ]
  · rw [u15,r1 .x15 (by decide),h.indexPtr,cell_next,Nat.add_assoc 50]
  · rw [u16,r1 .x16 (by decide),h.bitPtr,cell_next]
  · rw [u17,w17,cell_next,Nat.add_assoc 100]
  · rw [mu,w17,if_neg (cell_ne lay.space (by omega) (by omega) (by omega)),
      mw,v15,if_pos rfl,w12]
  · rw [mu,w17,if_pos rfl,w29]
  · intro p hi hs
    rw [mu,w17,if_neg hs,mw,v15,if_neg hi]
    unfold MachineState.getMem;rw [mv]


theorem round {img : Image} {pc base tab : Word} (code : RingCode img pc)
    (lay : Layout base tab) {r : Route} {l : ℕ} {s : MachineState}
    (h : Progress pc base tab r l s) (hl : l < 49) :
    ∃ u, Steps img s (roundN r l) (roundC r l) u ∧ Progress pc base tab r (l+1) u ∧
      RegsPreserved loopTemps s u ∧ ∀ p, outside p base 51 149 → u.getMem p = s.getMem p := by
  obtain ⟨u,hu,pu,u12,u13,u14,u15,u16,u17,ru,idx,sib,mu⟩ := placed code lay h hl
  have keep (p : Word) (ha : outside p base 51 149) : u.getMem p = s.getMem p :=
    mu p (outside_ne lay.space ha (by omega) (by omega) (by omega))
      (outside_ne lay.space ha (by omega) (by omega) (by omega))
  have old (j : ℕ) (hj : j ≤ 199) (hi : j ≠ 50+(l+1)) (hs : j ≠ 100+l) :
      u.getMem (cell base j) = s.getMem (cell base j) :=
    mu _ (cell_ne lay.space hj (by omega) hi) (cell_ne lay.space hj (by omega) hs)
  refine ⟨u,hu,⟨pu,(ru _ (by decide)).trans h.small,(ru _ (by decide)).trans h.count,
    (ru _ (by decide)).trans h.modulus,u12,u13,u14,u15,u16,u17,?_,?_,⟨?_,?_⟩⟩,ru,keep⟩
  · exact keep_table lay h.offsets (fun p hp => keep p (Or.inr (by omega)))
  · intro j hj
    rw [old _ (by omega) (by omega) (by omega),h.path j hj]
  · intro j hj
    rcases Nat.lt_or_eq_of_le hj with lt|rfl
    · rw [old _ (by omega) (by omega) (by omega),h.rows.indices j (by omega)]
    · exact idx
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · rw [old _ (by omega) (by omega) (by omega),h.rows.siblings j lt]
    · exact sib

/-- All right turns maximize the instruction and cycle counts. A prefix
level costs 20 cycles, whereas a ring level costs 24 in that case. -/
theorem replay_rows {img : Image} {pc base tab : Word} (code : RingCode img pc)
    (lay : Layout base tab) {r : Route} {s : MachineState}
    (h : Progress pc base tab r 0 s) (i : ℕ) (hi : i ≤ 49) :
    ∃ u n c, Steps img s n c u ∧ n + min i 10 ≤ 21*i ∧ c + 4 * min i 10 ≤ 24*i ∧
      Progress pc base tab r i u ∧ RegsPreserved loopTemps s u ∧
      ∀ p, outside p base 51 149 → u.getMem p = s.getMem p := by
  induction i with
  | zero => exact ⟨s,0,0,.refl _,by decide,by decide,h,RegsPreserved.refl _ _,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,n,c,hv,hn,hc,cv,rv,mv⟩ := ih (by omega)
    obtain ⟨u,hu,cu,ru,mu⟩ := round code lay cv hi
    refine ⟨u,_,_,hv.trans hu,?_,?_,cu,rv.trans ru (fun _ e => e) (fun _ e => e),
      fun p hp => (mu p hp).trans (mv p hp)⟩
    · unfold roundN turns;split_ifs <;> omega
    · unfold roundC turns;split_ifs <;> omega

theorem ring {img : Image} {pc base tab : Word} (code : RingCode img pc)
    (lay : Layout base tab) {r : Route} {s : MachineState} (h : Progress pc base tab r 0 s) :
    ∃ u n c, Steps img s n c u ∧ n ≤ 1019 ∧ c ≤ 1136 ∧ u.pc = pc + 92 ∧
      Rows u base r 49 ∧ RegsPreserved loopTemps s u ∧
      ∀ p, outside p base 51 149 → u.getMem p = s.getMem p := by
  obtain ⟨u,n,c,hu,hn,hc,cu,ru,mu⟩ := replay_rows code lay h 49 (by decide)
  exact ⟨u,n,c,hu,by omega,by omega,cu.atPC,cu.rows,ru,mu⟩

/-- 9 instructions, 9 ordinary cycles. -/
def signEnterCode : List (BitVec 32) := [
  0xff010113#32, 0x00113423#32, 0x00813023#32, 0x01010413#32, 0x00053583#32,
  0x00000613#32, 0x00c1f6b7#32, 0x13868693#32, 0x03200713#32]

shrincs_block signEnterRun := symRun {noAlias := true} signEnterCode 0x1000#64 9

theorem signEnter_at : CodeAt signImage 0x1c1c#64 signEnterCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 18 instructions, 18 ordinary cycles. -/
def signSetupCode : List (BitVec 32) := [
  0x00c1f737#32, 0x13873603#32, 0x00000693#32, 0x13870813#32, 0x00c1f7b7#32,
  0x2cc7b423#32, 0x00fff737#32, 0x38c70713#32, 0x2c878793#32, 0x00878793#32,
  0x00880813#32, 0x00c1f8b7#32, 0x45888893#32, 0x00900293#32, 0x03100313#32,
  0x000013b7#32, 0x89b3839b#32, 0x0200006f#32]

shrincs_block signSetupRun := symRun {noAlias := true} signSetupCode 0x1000#64 18

theorem signSetup_at : CodeAt signImage 0x1c58#64 signSetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def verifyEnterCode : List (BitVec 32) := [
  0xff010113#32, 0x00113423#32, 0x00813023#32, 0x01010413#32, 0x00053583#32,
  0x00000613#32, 0x000126b7#32, 0xdf068693#32, 0x03200713#32]

shrincs_block verifyEnterRun := symRun {noAlias := true} verifyEnterCode 0x1000#64 9

theorem verifyEnter_at : CodeAt verifyImage 0x1e44#64 verifyEnterCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 18 instructions, 18 ordinary cycles. -/
def verifySetupCode : List (BitVec 32) := [
  0x00012737#32, 0xdf073603#32, 0x00000693#32, 0xdf070813#32, 0x000127b7#32,
  0xf8c7b023#32, 0x00f91737#32, 0xd0470713#32, 0xf8078793#32, 0x00878793#32,
  0x00880813#32, 0x000128b7#32, 0x11088893#32, 0x00900293#32, 0x03100313#32,
  0x000013b7#32, 0x89b3839b#32, 0x0200006f#32]

shrincs_block verifySetupRun := symRun {noAlias := true} verifySetupCode 0x1000#64 18

theorem verifySetup_at : CodeAt verifyImage 0x1e80#64 verifySetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- The two callers supply a four-limb rank in different stack frames.
Their helper code uses identical layouts at different absolute addresses. -/
inductive Caller where
  | signer
  | verifier

def Caller.img : Caller → Image
  | .signer => signImage
  | .verifier => verifyImage

def Caller.entry : Caller → Word
  | .signer => 0x1c1c
  | .verifier => 0x1e44

def Caller.base : Caller → Word
  | .signer => 0xc1f138
  | .verifier => 0x11df0

def Caller.tab : Caller → Word
  | .signer => 0xfff38c
  | .verifier => 0xf90d04

def Caller.arg : Caller → Word
  | .signer => 16769520
  | .verifier => 16320504

def Caller.sp : Caller → Word
  | .signer => frameSP .sign
  | .verifier => frameSP .verify

def Caller.low (k : Caller) := k.sp - 16
def Caller.high (k : Caller) := k.sp - 8
def Caller.bitsPC (k : Caller) := k.entry + 36
def Caller.loopPC (k : Caller) := k.entry + 132

theorem Caller.layout (k : Caller) : Layout k.base k.tab := by
  cases k <;> constructor <;> first | decide | unfold room;decide

theorem Caller.bitsCode (k : Caller) : CodeAt k.img k.bitsPC bitCode := by
  cases k
  · exact bit_at
  · exact verifier_bit_at

theorem Caller.ringCode (k : Caller) : RingCode k.img k.loopPC := by
  cases k
  · exact sign_ring
  · exact verify_ring

def Caller.input (k : Caller) (s : MachineState) : Quad :=
  ⟨s.getMem k.arg,s.getMem (k.arg+8),s.getMem (k.arg+16),s.getMem (k.arg+24)⟩

def Caller.saved (k : Caller) (s : MachineState) (p : Word) : Word :=
  if p = k.low then s.getReg .x8 else if p = k.high then s.getReg .x1 else s.getMem p

def enterTemps : List Reg := [.x2,.x8,.x11,.x12,.x13,.x14]
def setupTemps : List Reg := [.x5,.x6,.x7,.x12,.x13,.x14,.x15,.x16,.x17]

theorem enter (k : Caller) (s : MachineState)
    (hp : s.pc = k.entry) (hs : s.getReg .x2 = k.sp) (ha : s.getReg .x10 = k.arg) :
    ∃ u, Steps k.img s 9 9 u ∧ BitState k.bitsPC k.base (k.input s).a 0 u ∧
      u.getReg .x2 = k.low ∧ RegsPreserved enterTemps s u ∧
      ∀ p, u.getMem p = k.saved s p := by
  cases k with
  | signer =>
    have ho : signEnterRun.res.obligs s := by
      simp only [Result.obligs,signEnterRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs,ha]
      decide
    have h := symRun_reloc signEnterRun rfl signEnter_at s hp ho
    refine ⟨_,h,⟨rfl,?_,rfl,rfl,rfl,by omega⟩,?_,SymState.regsPreserved rfl s _,?_⟩
    · simp only [SymState.toState_getReg,signEnterRun.res,RegFile.get,E.eval,ha];rfl
    · simp only [SymState.toState_getReg,signEnterRun.res,RegFile.get,E.eval,BinOp.eval,hs];rfl
    · intro p
      simp only [SymState.toState_getMem,signEnterRun.res,memEval,Addr.eval,E.eval,hs];rfl
  | verifier =>
    have ho : verifyEnterRun.res.obligs s := by
      simp only [Result.obligs,verifyEnterRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs,ha]
      decide
    have h := symRun_reloc verifyEnterRun rfl verifyEnter_at s hp ho
    refine ⟨_,h,⟨rfl,?_,rfl,rfl,rfl,by omega⟩,?_,SymState.regsPreserved rfl s _,?_⟩
    · simp only [SymState.toState_getReg,verifyEnterRun.res,RegFile.get,E.eval,ha];rfl
    · simp only [SymState.toState_getReg,verifyEnterRun.res,RegFile.get,E.eval,BinOp.eval,hs];rfl
    · intro p
      simp only [SymState.toState_getMem,verifyEnterRun.res,memEval,Addr.eval,E.eval,hs];rfl

theorem seed (k : Caller) (s : MachineState) (hp : s.pc = k.bitsPC + 24) :
    ∃ u, Steps k.img s 18 18 u ∧ u.pc = k.loopPC + 28 ∧
      u.getReg .x5 = 9 ∧ u.getReg .x6 = 49 ∧ u.getReg .x7 = 2203 ∧
      u.getReg .x12 = s.getMem (cell k.base 0) ∧ u.getReg .x13 = 0 ∧
      u.getReg .x14 = halfAddr k.tab 0 ∧ u.getReg .x15 = cell k.base 51 ∧
      u.getReg .x16 = cell k.base 1 ∧ u.getReg .x17 = cell k.base 100 ∧
      RegsPreserved setupTemps s u ∧
      ∀ p, u.getMem p = if p = cell k.base 50 then s.getMem (cell k.base 0) else s.getMem p := by
  cases k with
  | signer =>
    have ho : signSetupRun.res.obligs s := by
      simp only [Result.obligs,signSetupRun.res,Oblig.all]
    have h := symRun_reloc signSetupRun rfl signSetup_at s hp ho
    refine ⟨_,h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,SymState.regsPreserved rfl s _,?_⟩
    intro p
    simp only [SymState.toState_getMem,signSetupRun.res,memEval,Addr.eval,E.eval];rfl
  | verifier =>
    have ho : verifySetupRun.res.obligs s := by
      simp only [Result.obligs,verifySetupRun.res,Oblig.all]
    have h := symRun_reloc verifySetupRun rfl verifySetup_at s hp ho
    refine ⟨_,h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,SymState.regsPreserved rfl s _,?_⟩
    intro p
    simp only [SymState.toState_getMem,verifySetupRun.res,memEval,Addr.eval,E.eval];rfl


theorem Caller.slot_bounds (k : Caller) :
    k.base.toNat + 8*199 ≤ k.low.toNat ∧ k.low.toNat < k.high.toNat ∧
      k.high.toNat < k.arg.toNat ∧ k.arg.toNat + 32 ≤ k.tab.toNat := by
  cases k <;> decide

theorem start_ring (k : Caller) (s : MachineState) (q : Digest)
    (hp : s.pc = k.bitsPC + 24) (hd : Directions s k.base q) (ht : Table s k.tab) :
    ∃ u, Steps k.img s 18 18 u ∧ Progress k.loopPC k.base k.tab q.route 0 u ∧
      RegsPreserved setupTemps s u ∧
      ∀ p, p ≠ cell k.base 50 → u.getMem p = s.getMem p := by
  obtain ⟨u,hu,pu,u5,u6,u7,u12,u13,u14,u15,u16,u17,ru,mu⟩ := seed k s hp
  have keep (p : Word) (h : p ≠ cell k.base 50) : u.getMem p = s.getMem p := by rw [mu,if_neg h]
  refine ⟨u,hu,⟨pu,u5,u6,u7,by rw [u12];exact hd.1,by rw [u13];rfl,u14,u15,u16,u17,
    ?_,?_,⟨?_,?_⟩⟩,ru,keep⟩
  · apply keep_table k.layout ht
    intro p hb
    exact keep p (outside_ne k.layout.space (lo := 0) (hi := 199) (Or.inr hb)
      (by decide) (by decide) (by decide))
  · intro j hj
    rw [keep _ (cell_ne k.layout.space (by omega) (by decide) (by omega)),hd.2 j hj]
  · intro j hj
    have : j = 0 := by omega
    subst j
    rw [mu,if_pos (by rfl)]
    exact hd.1
  · intro j hj;omega

def rowTemps : List Reg := [.x2,.x5,.x6,.x7,.x8,.x11,.x12,.x13,.x14,.x15,.x16,.x17,
  .x28,.x29,.x30]

structure AtDepth (k : Caller) (s u : MachineState) (q : Digest) : Prop where
  pc : u.pc = k.loopPC + 92
  sp : u.getReg .x2 = k.low
  arg : u.getReg .x10 = k.arg
  lo : u.getReg .x11 = (k.input s).a
  bits : Directions u k.base q
  rows : Rows u k.base q.route 49
  regs : RegsPreserved rowTemps s u
  mem : ∀ p, outside p k.base 0 149 → u.getMem p = k.saved s p

/-- Through the last sibling store. No oracle or encoding restrictions. -/
theorem encode_rows (k : Caller) (s : MachineState) (q : Digest)
    (hp : s.pc = k.entry) (hs : s.getReg .x2 = k.sp) (ha : s.getReg .x10 = k.arg)
    (hr : (k.input s).num % routes = q.2.val) (ht : Table s k.tab) :
    ∃ u n c, Steps k.img s n c u ∧ n ≤ 1346 ∧ c ≤ 1463 ∧ AtDepth k s u q := by
  obtain ⟨v,hv,cv,v2,rv,mv⟩ := enter k s hp hs ha
  have rr : room k.base 50 := by
    have hh := k.layout.space
    unfold room at *
    omega
  obtain ⟨w,hw,pw,bw,rw',mw⟩ := directions k.bitsCode cv rr hr
  have tw : Table w k.tab := by
    intro l hl hk
    let p := alignToDword (halfAddr k.tab l)
    have he := k.slot_bounds
    have hb : k.base.toNat + 8*199 ≤ p.toNat :=
      half_apart (k := 49) k.layout.bounds k.layout.space.2 k.layout.apart hk
    have htab : k.high.toNat < p.toNat := by
      have hh : k.tab.toNat + 2*49 ≤ MEMORY_BYTES := k.layout.bounds
      unfold MEMORY_BYTES at hh
      unfold p
      rw [alignToDword_toNat,halfAddr,BitVec.toNat_add,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    have hm : w.getMem p = s.getMem p := by
      rw [mw p (Or.inr (by omega)),mv,Caller.saved,if_neg (by rw [BitVec.toNat_eq];omega),
        if_neg (by rw [BitVec.toNat_eq];omega)]
    unfold MachineState.getHalfword
    rw [hm]
    exact ht l hl hk
  obtain ⟨t,ht',ct,rt,mt⟩ := start_ring k w q pw bw tw
  obtain ⟨u,n,c,hu,hn,hc,pu,rows,ru,mu⟩ := ring k.ringCode k.layout ct
  have rr1 : RegsPreserved rowTemps s w :=
    rv.trans rw' (by simp [rowTemps,enterTemps]) (by simp [rowTemps,bitTemps])
  have rr2 : RegsPreserved rowTemps w u :=
    rt.trans ru (by simp [rowTemps,setupTemps]) (by simp [rowTemps,loopTemps])
  have regs := rr1.trans rr2 (c := rowTemps) (fun _ e => e) (fun _ e => e)
  have stay (j : ℕ) (hj : j < 50) : u.getMem (cell k.base j) = w.getMem (cell k.base j) := by
    rw [mu _ (Or.inl (by rw [cell_nat rr hj.le];omega)),
        mt _ (cell_ne rr hj.le (by decide) hj.ne)]
  refine ⟨u,_,_,((hv.trans hw).trans ht').trans hu,by omega,by omega,
    ⟨pu,?_,(regs _ (by decide)).trans ha,?_,⟨?_,?_⟩,rows,regs,?_⟩⟩
  · rw [ru .x2 (by decide),rt .x2 (by decide),rw' .x2 (by decide),v2]
  · rw [ru .x11 (by decide),rt .x11 (by decide),rw' .x11 (by decide),cv.word]
  · rw [stay 0 (by decide),bw.1]
  · intro j hj;rw [stay _ (by omega),bw.2 j hj]
  · intro p h
    unfold outside at h
    rw [mu _ (by unfold outside;omega),
      mt _ (outside_ne k.layout.space h (by decide) (by decide) (by decide)),
      mw _ (by unfold outside;omega),mv]

end Routing
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Routing
open Digits Contest

/-- 14 instructions, 14 ordinary cycles. -/
def shiftCode : List (BitVec 32) := [
  0x00853683#32, 0xfff00613#32, 0x02065613#32, 0x0325d593#32, 0x00e69713#32,
  0x01053783#32, 0x00b76833#32, 0x0326d693#32, 0x01853503#32, 0x00e79593#32,
  0x00d5e8b3#32, 0x0327d793#32, 0x00e51513#32, 0x00f567b3#32]

shrincs_block shiftRun := symRun {noAlias := true} shiftCode 0x1000#64 14

theorem shift_at : CodeAt signImage 0x1cfc#64 shiftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def signDepthCode : List (BitVec 32) := [
  0x00c1f737#32, 0x5e070713#32, 0x01070513#32, 0x4a600593#32, 0x00fff6b7#32,
  0x3ee68693#32, 0x1a070713#32]

shrincs_block signDepthRun := symRun {noAlias := true} signDepthCode 0x1000#64 7

theorem signDepth_at : CodeAt signImage 0x1d34#64 signDepthCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def verifyDepthCode : List (BitVec 32) := [
  0x00012737#32, 0x29870713#32, 0x01070513#32, 0x4a600593#32, 0x00f916b7#32,
  0xd6668693#32, 0x1a070713#32]

shrincs_block verifyDepthRun := symRun {noAlias := true} verifyDepthCode 0x1000#64 7

theorem verifyDepth_at : CodeAt verifyImage 0x1f5c#64 verifyDepthCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem verify_shift_at : CodeAt verifyImage 0x1f24#64 shiftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem Caller.shiftCodeAt (k : Caller) : CodeAt k.img (k.loopPC + 92) shiftCode := by
  cases k
  · exact shift_at
  · exact verify_shift_at

def shifted (lo hi : Word) : Word := (hi <<< 14) ||| (lo >>> 50)
def high (x : Quad) : Quad := ⟨shifted x.a x.b,shifted x.b x.c,shifted x.c x.d,0⟩

theorem shifted_spec (lo hi : Word) :
    (shifted lo hi).toNat = lo.toNat / 2^50 + hi.toNat % 2^50 * 2^14 := by
  have h : (lo >>> 50).toNat < 2^14 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have := lo.isLt; omega
  have e : (hi <<< 14).toNat = (hi.toNat % 2^50) <<< 14 := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
      show 2^64 = 2^50 * (2^14 : ℕ) by decide,Nat.mul_mod_mul_right]
  rw [shifted,BitVec.or_comm,BitVec.toNat_or,e,nat_lor_eq_add_of_shift h,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem high_spec (x : Quad) (h : x.num < 2^242) : (high x).num = x.num / 2^50 := by
  simp only [Quad.num,high,shifted_spec,show (0 : Word).toNat = 0 from rfl] at *
  omega

theorem high_rank {x : Quad} {q : Digest} (h : x.num < 2^242)
    (hr : x.num % routes = q.2.val) :
    (high x).num % rankCount^10 = q.2.val / 2^50 := by
  rw [high_spec x h,← hr,routes,Nat.mod_mul_right_div_self]

theorem signer_fits {s u : MachineState} {x : Answer} {q : Digest}
    (h : RouteEntry s u x q) : (Caller.signer.input u).num < 2^242 := by
  change (numAt u).num < 2^242
  rw [h.number]
  have := x.isLt
  rw [show positions = 107139301376 by decide,HMSG_T]
  omega

def rest (s : MachineState) : Quad :=
  ⟨s.getReg .x16,s.getReg .x17,s.getReg .x15,0⟩

theorem Caller.args (k : Caller) {s u : MachineState} {q : Digest} (h : AtDepth k s u q) :
    k.input u = k.input s := by
  have he : u.getMem k.arg = s.getMem k.arg ∧
      u.getMem (k.arg+8) = s.getMem (k.arg+8) ∧
      u.getMem (k.arg+16) = s.getMem (k.arg+16) ∧
      u.getMem (k.arg+24) = s.getMem (k.arg+24) := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      rw [h.mem _ (by cases k <;> unfold outside <;> decide),Caller.saved,
        if_neg (by cases k <;> decide),if_neg (by cases k <;> decide)]
  rw [Caller.input,Caller.input,he.1,he.2.1,he.2.2.1,he.2.2.2]

def shiftTemps : List Reg := [.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

theorem shift_steps (k : Caller) {s v : MachineState} {q : Digest} (h : AtDepth k s v q) :
    ∃ u, Steps k.img v 14 14 u ∧ u.pc = k.loopPC + 148 ∧
      rest u = high (k.input s) ∧ u.getReg .x12 = 0xffffffff ∧
      RegsPreserved shiftTemps v u ∧ u.mem = v.mem := by
  have ho : shiftRun.res.obligs v := by
    simp only [Result.obligs,shiftRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.arg]
    cases k <;> decide
  have hh := symRun_reloc shiftRun rfl k.shiftCodeAt v h.pc ho
  refine ⟨_,hh,?_,?_,rfl,SymState.regsPreserved rfl v _,rfl⟩
  · simp only [SymState.toState_pc,shiftRun.res,E.eval]
    exact bv_reloc_off k.loopPC 92 _ 148 rfl
  · have lo := h.lo
    rw [← k.args h] at lo ⊢
    simp only [rest,SymState.toState_getReg,shiftRun.res,RegFile.get,E.eval,BinOp.eval,
      h.arg,lo,high,shifted,Caller.input,show (14#64).toNat % 64 = 14 from rfl,
      show (50#64).toNat % 64 = 50 from rfl]
    rfl


def entryRank (x : ℕ) : Fin rankCount := ⟨x % rankCount,Nat.mod_lt _ (by decide)⟩

theorem blocks_mod (n z : ℕ) :
    Route.blocks n (z % rankCount^n) = Route.blocks n z := by
  induction n generalizing z with
  | zero => simp only [Route.blocks]
  | succ n ih =>
    have e : entryRank (z % (rankCount * rankCount^n)) = entryRank z :=
      Fin.ext (Nat.mod_mod_of_dvd _ (dvd_mul_right _ _))
    rw [Route.blocks,Route.blocks,pow_succ',Nat.mod_mul_right_div_self,ih]
    exact congrArg (fun i => Route.unrank i ++ Route.blocks n (z/rankCount)) e

theorem block_entry (z n j i : ℕ) (hj : j < n) (hi : i < 5) :
    (Route.blocks n z).getD (5*j+i) 0 =
      (Route.unrank (entryRank (z / rankCount^j))).getD i 0 := by
  induction j generalizing n z with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Route.blocks,List.getD_eq_getElem?_getD,entryRank,pow_zero,Nat.div_one,
        Nat.mul_zero,Nat.zero_add]
      rw [List.getElem?_append_left (by rw [(Route.unrank_spec _).1];exact hi)]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Route.blocks,List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [(Route.unrank_spec _).1];omega),
        (Route.unrank_spec _).1,show 5*(j+1)+i-5 = 5*j+i by omega,
        ← List.getD_eq_getElem?_getD,ih _ _ (by omega),Nat.div_div_eq_div_mul,pow_succ']

theorem depth_entry (q : Digest) (z : ℕ) (hz : z % rankCount^10 = q.2.val / 2^50)
    (j i : ℕ) (hj : j < 10) (hi : i < 5) :
    q.route.depth (5*j+i) = (Route.unrank (entryRank (z / rankCount^j))).getD i 0 := by
  change (Route.blocks 10 (q.2.val / 2^50)).getD (5*j+i) 0 = _
  rw [← hz,blocks_mod,block_entry z 10 j i hj hi]


def Caller.wordTab (k : Caller) : Word := k.tab + 98
def Caller.depthPC (k : Caller) : Word := k.loopPC + 176
def depthPtr (base : Word) (j : ℕ) := cell base (151 + 5*j)

theorem depth_init (k : Caller) (s : MachineState) (hp : s.pc = k.loopPC + 148) :
    ∃ u, Steps k.img s 7 7 u ∧ u.pc = k.depthPC ∧ u.getReg .x10 = depthPtr k.base 0 ∧
      u.getReg .x11 = 1190 ∧ u.getReg .x13 = k.wordTab ∧ u.getReg .x14 = depthPtr k.base 10 ∧
      RegsPreserved [.x10,.x11,.x13,.x14] s u ∧ u.mem = s.mem := by
  cases k with
  | signer =>
    have h := symRun_reloc signDepthRun rfl signDepth_at s hp (by trivial)
    exact ⟨_,h,rfl,rfl,rfl,rfl,rfl,SymState.regsPreserved rfl s _,rfl⟩
  | verifier =>
    have h := symRun_reloc verifyDepthRun rfl verifyDepth_at s hp (by trivial)
    exact ⟨_,h,rfl,rfl,rfl,rfl,rfl,SymState.regsPreserved rfl s _,rfl⟩

theorem start_depth (k : Caller) {s v : MachineState} {q : Digest} (h : AtDepth k s v q) :
    ∃ u, Steps k.img v 21 21 u ∧ u.pc = k.depthPC ∧ u.getReg .x10 = depthPtr k.base 0 ∧
      u.getReg .x11 = 1190 ∧ u.getReg .x12 = 0xffffffff ∧ u.getReg .x13 = k.wordTab ∧
      u.getReg .x14 = depthPtr k.base 10 ∧ rest u = high (k.input s) ∧
      RegsPreserved shiftTemps v u ∧ u.mem = v.mem := by
  obtain ⟨t,ht,pt,tr,t12,rt,mt⟩ := shift_steps k h
  obtain ⟨u,hu,pu,u10,u11,u13,u14,ru,mu⟩ := depth_init k t pt
  refine ⟨u,ht.trans hu,pu,u10,u11,(ru _ (by decide)).trans t12,u13,u14,?_,
    rt.trans ru (fun _ e => e) (by simp [shiftTemps]),mu.trans mt⟩
  rw [← tr,rest,rest,ru .x16 (by decide),ru .x17 (by decide),ru .x15 (by decide)]

/-- 29 instructions, 56 ordinary cycles. -/
def depthDivCode : List (BitVec 32) := [
  0x0207d293#32, 0x02b2f333#32, 0x02031313#32, 0x00c7f7b3#32, 0x00f36333#32,
  0x02b2d7b3#32, 0x02079793#32, 0x02b352b3#32, 0x0057e7b3#32, 0x02b372b3#32,
  0x02029293#32, 0x0208d313#32, 0x0062e2b3#32, 0x02b2f333#32, 0x02031313#32,
  0x00c8f8b3#32, 0x011368b3#32, 0x02b2d2b3#32, 0x02b8f333#32, 0x02031313#32,
  0x02085393#32, 0x00736333#32, 0x02b373b3#32, 0x02039393#32, 0x00c87833#32,
  0x0103e833#32, 0x02b873b3#32, 0x00139393#32, 0x007683b3#32]

shrincs_block depthDivRun := symRun {noAlias := true} depthDivCode 0x1000#64 29

theorem depthDiv_at : CodeAt signImage 0x1d50#64 depthDivCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def tableLoadCode : List (BitVec 32) := [
  0x0003d383#32]


theorem tableLoad_at : CodeAt signImage 0x1dc4#64 tableLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 23 instructions, 32 ordinary cycles. -/
def unpackFiveCode : List (BitVec 32) := [
  0x02029293#32, 0x02b8d8b3#32, 0x0112e8b3#32, 0x0073f293#32, 0xfe553823#32,
  0x03a39293#32, 0x03d2d293#32, 0xfe553c23#32, 0x03739293#32, 0x03d2d293#32,
  0x00553023#32, 0x03439293#32, 0x03d2d293#32, 0x00553423#32, 0x02b352b3#32,
  0x02029293#32, 0x02b85833#32, 0x03139393#32, 0x03d3d313#32, 0x00653823#32,
  0x02850513#32, 0x0102e833#32, 0xf2e518e3#32]

shrincs_block unpackFiveRun := symRun {noAlias := true} unpackFiveCode 0x1000#64 23

theorem unpackFive_at : CodeAt signImage 0x1dc8#64 unpackFiveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem verify_depthDiv_at : CodeAt verifyImage 0x1f78#64 depthDivCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem verify_tableLoad_at : CodeAt verifyImage 0x1fec#64 tableLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem verify_unpackFive_at : CodeAt verifyImage 0x1ff0#64 unpackFiveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem Caller.div_code (k : Caller) : CodeAt k.img k.depthPC depthDivCode := by
  cases k
  · exact depthDiv_at
  · exact verify_depthDiv_at

theorem Caller.load_code (k : Caller) : CodeAt k.img (k.depthPC+116) tableLoadCode := by
  cases k
  · exact tableLoad_at
  · exact verify_tableLoad_at

theorem Caller.store_code (k : Caller) : CodeAt k.img (k.depthPC+120) unpackFiveCode := by
  cases k
  · exact unpackFive_at
  · exact verify_unpackFive_at

/-- The load of the packed 15-bit word is scheduled before the final
three divisions. The partial quotient does not depend on that load. -/
def pending (s : MachineState) : Quad :=
  ⟨join (rv64_divu (s.getReg .x6) 1190) (rv64_divu (s.getReg .x16) 1190),
    join (s.getReg .x5) (rv64_divu (s.getReg .x17) 1190),s.getReg .x15,0⟩

def divTemps : List Reg := [.x5,.x6,.x7,.x15,.x16,.x17]

theorem doubled (x : Word) : (x <<< 1) = BitVec.ofNat 64 (2*x.toNat) := by
  rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,
    Nat.mul_comm 2]

theorem depth_div (k : Caller) (s : MachineState) (hp : s.pc = k.depthPC)
    (h11 : s.getReg .x11 = 1190) (h12 : s.getReg .x12 = 0xffffffff)
    (h13 : s.getReg .x13 = k.wordTab) :
    ∃ u, Steps k.img s 29 56 u ∧ u.pc = k.depthPC + 116 ∧
      (pending u).num = (rest s).num / rankCount ∧
      u.getReg .x7 = halfAddr k.wordTab (entryRank (rest s).num).val ∧
      RegsPreserved divTemps s u ∧ u.mem = s.mem := by
  have h := symRun_reloc depthDivRun rfl k.div_code s hp (by trivial)
  have he := divide_spec (rest s) 1190 (by decide) (by decide)
  have hz : part 0#64 0 1190 = (0#64,0#64) := by decide
  refine ⟨_,h,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [SymState.toState_pc,depthDivRun.res,E.eval]
    exact bv_reloc_eq k.depthPC _ 116 rfl
  · refine Eq.trans (b := (divide (rest s) 1190).1.num) ?_ he.1
    apply congrArg Quad.num
    simp only [divide,rest,hz,pending,SymState.toState_getReg,depthDivRun.res,RegFile.get,
      E.eval,BinOp.eval,h11,h12,show (32#64).toNat % 64 = 32 from rfl]
    simp only [part,join,BitVec.zero_shiftLeft,BitVec.zero_or]
    rfl
  · change _ = halfAddr k.wordTab ((rest s).num % (1190 : Word).toNat)
    rw [← he.2,halfAddr,← doubled]
    simp only [divide,rest,hz,SymState.toState_getReg,depthDivRun.res,RegFile.get,
      E.eval,BinOp.eval,h11,h12,h13,show (32#64).toNat % 64 = 32 from rfl,
      show (1#64).toNat % 64 = 1 from rfl]
    simp only [part,join,BitVec.zero_shiftLeft,BitVec.zero_or]


def field (w : Word) : ℕ → Word
  | 0 => w &&& 7
  | 1 => (w <<< 58) >>> 61
  | 2 => (w <<< 55) >>> 61
  | 3 => (w <<< 52) >>> 61
  | _ => (w <<< 49) >>> 61

def DepthTable (s : MachineState) (k : Caller) : Prop :=
  ∀ j : Fin rankCount, ∀ i : ℕ, i < 5 →
    (field ((s.getHalfword (halfAddr k.wordTab j.val)).zeroExtend 64) i).toNat =
      ((Route.unrank j).getD i 0).val

theorem Caller.tableBounds (k : Caller) :
    k.wordTab.toNat + 2*rankCount ≤ MEMORY_BYTES ∧ k.wordTab.toNat % 2 = 0 ∧
      k.base.toNat + 8*199 ≤ k.wordTab.toNat ∧ k.high.toNat + 8 ≤ k.wordTab.toNat := by
  cases k <;> decide

theorem fetch_depth (k : Caller) (s : MachineState) (j : Fin rankCount)
    (hp : s.pc = k.depthPC + 116) (h7 : s.getReg .x7 = halfAddr k.wordTab j.val)
    (ht : DepthTable s k) :
    ∃ u, Steps k.img s 1 1 u ∧ u.pc = k.depthPC + 120 ∧
      (∀ i, i < 5 → (field (u.getReg .x7) i).toNat = ((Route.unrank j).getD i 0).val) ∧
      pending u = pending s ∧ RegsPreserved [.x7] s u ∧ u.mem = s.mem := by
  have hf : fetch k.img s = some (.base (.LHU .x7 .x7 0)) := by
    rw [CodeAt.fetch_at k.load_code 0 0x0003d383#32 rfl s (by simpa using hp)]
    rfl
  have hv : accessValid (s.getReg .x7) 2 = true := by
    rw [h7]
    exact half_valid k.tableBounds.1 k.tableBounds.2.1 j.isLt
  have h := load_half hf hv
  refine ⟨_,h,?_,?_,rfl,?_,rfl⟩
  · change s.pc + 4#64 = _
    rw [hp,add_assoc];rfl
  · intro i hi
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide),h7]
    exact ht j i hi
  · intro a ha
    rw [MachineState.getReg_setPC]
    exact setReg_regsPreserved (clob := [.x7]) (rd := .x7) (by decide) s _ a ha

theorem next_ptr (base : Word) (j : ℕ) : depthPtr base j + 40#64 = depthPtr base (j+1) := by
  unfold depthPtr cell
  rw [add_assoc,show 40#64 = BitVec.ofNat 64 40 from rfl,bv_ofNat_add]
  congr 2

theorem stop_ptr (k : Caller) (j : ℕ) (hj : j < 10) :
    depthPtr k.base (j+1) = depthPtr k.base 10 ↔ j+1 = 10 := by
  cases k <;> interval_cases j <;> decide

def slot (base : Word) (j i : ℕ) := cell base (149 + (5*j+i))

theorem slots (k : Caller) (j : ℕ) (hj : j < 10) :
    depthPtr k.base j + 18446744073709551600#64 = slot k.base j 0 ∧
    depthPtr k.base j + 18446744073709551608#64 = slot k.base j 1 ∧
    depthPtr k.base j + 0#64 = slot k.base j 2 ∧
    depthPtr k.base j + 8#64 = slot k.base j 3 ∧
    depthPtr k.base j + 16#64 = slot k.base j 4 := by
  cases k <;> interval_cases j <;> decide

theorem slot_valid (k : Caller) (j i : ℕ) (hj : j < 10) (hi : i < 5) :
    accessValid (slot k.base j i) 8 = true := cell_valid k.layout.space (by omega)

def stores (k : Caller) (j : ℕ) (s : MachineState) (p : Word) : Word :=
  if p = slot k.base j 4 then field (s.getReg .x7) 4 else
  if p = slot k.base j 3 then field (s.getReg .x7) 3 else
  if p = slot k.base j 2 then field (s.getReg .x7) 2 else
  if p = slot k.base j 1 then field (s.getReg .x7) 1 else
  if p = slot k.base j 0 then field (s.getReg .x7) 0 else s.getMem p

def storeTemps : List Reg := [.x5,.x6,.x7,.x10,.x16,.x17]

theorem store_depth (k : Caller) (s : MachineState) (j : ℕ) (hj : j < 10)
    (hp : s.pc = k.depthPC + 120) (h10 : s.getReg .x10 = depthPtr k.base j)
    (h11 : s.getReg .x11 = 1190) (h14 : s.getReg .x14 = depthPtr k.base 10) :
    ∃ u, Steps k.img s 23 32 u ∧
      u.pc = (if j+1 = 10 then k.depthPC + 212 else k.depthPC) ∧
      u.getReg .x10 = depthPtr k.base (j+1) ∧ rest u = pending s ∧
      RegsPreserved storeTemps s u ∧ ∀ p, u.getMem p = stores k j s p := by
  obtain ⟨e0,e1,e2,e3,e4⟩ := slots k j hj
  have ho : unpackFiveRun.res.obligs s := by
    simp only [Result.obligs,unpackFiveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h10,e0,e1,e2,e3,e4]
    repeat' first | constructor | exact slot_valid k j _ hj (by decide)
  have h := symRun_reloc unpackFiveRun rfl k.store_code s hp ho
  refine ⟨_,h,?_,?_,?_,SymState.regsPreserved rfl s _,?_⟩
  · simp only [SymState.toState_pc,unpackFiveRun.res,E.eval,BinOp.eval,CmpOp.eval,
      bne_iff_ne,ne_eq,h10,h14,next_ptr,stop_ptr k j hj]
    by_cases hc : j+1 = 10
    · rw [if_neg (not_not.mpr hc),if_pos hc]
      exact bv_reloc_off k.depthPC 120 _ 212 rfl
    · rw [if_pos hc,if_neg hc]
      exact (bv_reloc_off k.depthPC 120 _ 0 rfl).trans (add_zero _)
  · simp only [SymState.toState_getReg,unpackFiveRun.res,RegFile.get,E.eval,BinOp.eval,h10,next_ptr]
  · simp only [rest,pending,SymState.toState_getReg,unpackFiveRun.res,RegFile.get,E.eval,
      BinOp.eval,h11,join,show (32#64).toNat % 64 = 32 from rfl]
  · intro p
    simp only [SymState.toState_getMem,unpackFiveRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h10,e0,e1,e2,e3,e4]
    rfl

theorem stores_at (k : Caller) (s : MachineState) (j i : ℕ) (hj : j < 10) (hi : i < 5) :
    stores k j s (slot k.base j i) = field (s.getReg .x7) i := by
  have hn (u : ℕ) (hu : u < 5) (hne : i ≠ u) : slot k.base j i ≠ slot k.base j u :=
    cell_ne k.layout.space (by omega) (by omega) (by omega)
  unfold stores
  split_ifs with h4 h3 h2 h1 h0
  · have : i = 4 := by_contra fun e => hn _ (by decide) e h4
    rw [this]
  · have : i = 3 := by_contra fun e => hn _ (by decide) e h3
    rw [this]
  · have : i = 2 := by_contra fun e => hn _ (by decide) e h2
    rw [this]
  · have : i = 1 := by_contra fun e => hn _ (by decide) e h1
    rw [this]
  · have : i = 0 := by_contra fun e => hn _ (by decide) e h0
    rw [this]
  · interval_cases i <;> contradiction

theorem stores_keep (k : Caller) (s : MachineState) (j : ℕ) (p : Word)
    (h : ∀ i, i < 5 → p ≠ slot k.base j i) : stores k j s p = s.getMem p := by
  rw [stores,if_neg (h 4 (by decide)),if_neg (h 3 (by decide)),
    if_neg (h 2 (by decide)),if_neg (h 1 (by decide)),if_neg (h 0 (by decide))]

theorem keep_depth_table {k : Caller} {s u : MachineState} (h : DepthTable s k)
    (hm : ∀ p, k.high.toNat + 8 ≤ p.toNat → u.getMem p = s.getMem p) :
    DepthTable u k := by
  intro j i hi
  unfold MachineState.getHalfword
  rw [hm]
  · exact h j i hi
  · have he := k.tableBounds.1
    have ha := k.tableBounds.2.2.2
    have hj := j.isLt
    have hh : k.high.toNat % 8 = 0 := by cases k <;> decide
    unfold MEMORY_BYTES at he
    rw [alignToDword_toNat,halfAddr,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

structure DepthState (k : Caller) (q : Digest) (z j : ℕ) (s : MachineState) : Prop where
  pc : s.pc = if j = 10 then k.depthPC + 212 else k.depthPC
  ptr : s.getReg .x10 = depthPtr k.base j
  div : s.getReg .x11 = 1190
  mask : s.getReg .x12 = 0xffffffff
  words : s.getReg .x13 = k.wordTab
  stop : s.getReg .x14 = depthPtr k.base 10
  value : (rest s).num = z / rankCount^j
  tab : DepthTable s k
  written : ∀ l, l < 5*j → (s.getMem (cell k.base (149+l))).toNat = (q.route.depth l).val

def depthTemps : List Reg := [.x5,.x6,.x7,.x10,.x15,.x16,.x17]

theorem depth_round {k : Caller} {q : Digest} {z j : ℕ} {s : MachineState}
    (h : DepthState k q z j s) (hz : z % rankCount^10 = q.2.val / 2^50) (hj : j < 10) :
    ∃ u, Steps k.img s 53 89 u ∧ DepthState k q z (j+1) u ∧
      RegsPreserved depthTemps s u ∧ ∀ p, outside p k.base 149 199 → u.getMem p = s.getMem p := by
  have hp := h.pc
  rw [if_neg hj.ne] at hp
  obtain ⟨v,hv,pv,dv,v7,rv,mv⟩ := depth_div k s hp h.div h.mask h.words
  have tv : DepthTable v k := keep_depth_table h.tab (by
    intro a _; unfold MachineState.getMem;rw [mv])
  obtain ⟨w,hw,pw,fw,dw,rw',mw⟩ := fetch_depth k v _ pv v7 tv
  have r1 : RegsPreserved divTemps s w :=
    rv.trans rw' (fun _ e => e) (by simp [divTemps])
  obtain ⟨u,hu,pu,u10,du,ru,mu⟩ := store_depth k w j hj pw
    ((r1 _ (by decide)).trans h.ptr) ((r1 _ (by decide)).trans h.div)
    ((r1 _ (by decide)).trans h.stop)
  have rr : RegsPreserved depthTemps s u :=
    r1.trans ru (by simp [depthTemps,divTemps]) (by simp [depthTemps,storeTemps])
  have keep (p : Word) (ha : ∀ i, i < 5 → p ≠ slot k.base j i) : u.getMem p = s.getMem p := by
    rw [mu,stores_keep _ _ _ _ ha];unfold MachineState.getMem;rw [mw,mv]
  have frame (p : Word) (ha : outside p k.base 149 199) : u.getMem p = s.getMem p := by
    apply keep
    intro i hi
    exact outside_ne k.layout.space ha (by omega) (by omega) (by omega)
  refine ⟨u,(hv.trans hw).trans hu,⟨pu,u10,(rr _ (by decide)).trans h.div,
    (rr _ (by decide)).trans h.mask,(rr _ (by decide)).trans h.words,
    (rr _ (by decide)).trans h.stop,?_,?_,?_⟩,rr,frame⟩
  · rw [du,dw,dv,h.value,Nat.div_div_eq_div_mul,pow_succ]
  · have hh := k.slot_bounds
    exact keep_depth_table h.tab (fun p ha => frame p (Or.inr (by omega)))
  · intro l hl
    by_cases old : l < 5*j
    · have ha (i : ℕ) (hi : i < 5) : cell k.base (149+l) ≠ slot k.base j i :=
        cell_ne k.layout.space (by omega) (by omega) (by omega)
      rw [keep _ ha,h.written _ old]
    · obtain ⟨i,hi,rfl⟩ : ∃ i, i < 5 ∧ l = 5*j+i := ⟨l-5*j,by omega,by omega⟩
      change (u.getMem (slot k.base j i)).toNat = _
      rw [mu,stores_at _ _ _ _ hj hi,fw _ hi,h.value,depth_entry q z hz _ _ hj hi]

theorem depths {k : Caller} {q : Digest} {z : ℕ} {s : MachineState}
    (h : DepthState k q z 0 s) (hz : z % rankCount^10 = q.2.val / 2^50)
    (j : ℕ) (hj : j ≤ 10) :
    ∃ u, Steps k.img s (53*j) (89*j) u ∧ DepthState k q z j u ∧
      RegsPreserved depthTemps s u ∧ ∀ p, outside p k.base 149 199 → u.getMem p = s.getMem p := by
  induction j with
  | zero => exact ⟨s,.refl _,h,RegsPreserved.refl _ _,fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨v,hv,cv,rv,mv⟩ := ih (by omega)
    obtain ⟨u,hu,cu,ru,mu⟩ := depth_round cv hz hj
    exact ⟨u,(hv.trans hu).of_eq (by omega) (by omega),cu,
      rv.trans ru (fun _ e => e) (fun _ e => e),fun p ha => (mu p ha).trans (mv p ha)⟩

/-- 4 instructions, 4 ordinary cycles. -/
def leaveCode : List (BitVec 32) := [
  0x00813083#32, 0x00013403#32, 0x01010113#32, 0x00008067#32]

def restoreCode := leaveCode.take 3

shrincs_block leaveRun := symRun {noAlias := true} restoreCode 0x1000#64 3

theorem leave_at : CodeAt signImage 0x1e24#64 leaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem verify_leave_at : CodeAt verifyImage 0x204c#64 leaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem Caller.leave_code (k : Caller) : CodeAt k.img (k.depthPC + 212) leaveCode := by
  cases k
  · exact leave_at
  · exact verify_leave_at

theorem Caller.restore_code (k : Caller) : CodeAt k.img (k.depthPC + 212) restoreCode := by
  cases k <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem leave_steps (k : Caller) (s v : MachineState) (hp : v.pc = k.depthPC + 212)
    (hsp : v.getReg .x2 = k.low) (h1 : v.getMem k.high = s.getReg .x1)
    (h8 : v.getMem k.low = s.getReg .x8) :
    ∃ u, Steps k.img v 4 4 u ∧ u.pc = s.getReg .x1 &&& ~~~1#64 ∧
      u.getReg .x1 = s.getReg .x1 ∧ u.getReg .x2 = k.sp ∧ u.getReg .x8 = s.getReg .x8 ∧
      RegsPreserved [.x1,.x2,.x8] v u ∧ u.mem = v.mem := by
  have ho : leaveRun.res.obligs v := by
    simp only [Result.obligs,leaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hsp]
    cases k <;> decide
  let t := leaveRun.res.st.toState v (leaveRun.res.pc.eval v + (k.depthPC+212 - 0x1000#64))
  have hv : Steps k.img v 3 3 t := symRun_reloc leaveRun rfl k.restore_code v hp ho
  have pt : t.pc = k.depthPC + 212 + BitVec.ofNat 64 (4*3) := by
    unfold t
    simp only [SymState.toState_pc,leaveRun.res,E.eval]
    exact bv_reloc_eq (k.depthPC+212) _ _ rfl
  have t1 : t.getReg .x1 = s.getReg .x1 := by
    simp only [t,SymState.toState_getReg,leaveRun.res,RegFile.get,E.eval,hsp]
    cases k <;> exact h1
  have ht := Steps.of_ret k.leave_code 3 rfl t pt
  refine ⟨_,hv.trans ht,?_,t1,?_,?_,?_,rfl⟩
  · change t.getReg .x1 &&& ~~~1#64 = _
    rw [t1]
  · rw [MachineState.getReg_setPC]
    simp only [t,SymState.toState_getReg,leaveRun.res,RegFile.get,E.eval,hsp,BinOp.eval]
    cases k <;> rfl
  · rw [MachineState.getReg_setPC]
    simp only [t,SymState.toState_getReg,leaveRun.res,RegFile.get,E.eval,hsp]
    cases k <;> exact h8
  · intro a ha
    rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (st := leaveRun.res.st) (clob := [.x1,.x2,.x8]) rfl v _ a ha

def routeTemps : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,
  .x28,.x29,.x30]

structure Routed (k : Caller) (s u : MachineState) (q : Digest) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  regs : RegsPreserved routeTemps s u
  bits : Directions u k.base q
  rows : Rows u k.base q.route 49
  depths : ∀ l, l < 50 → (u.getMem (cell k.base (149+l))).toNat = (q.route.depth l).val
  mem : ∀ p, outside p k.base 0 199 → u.getMem p = k.saved s p

theorem through_depth (k : Caller) {s v : MachineState} {q : Digest}
    (h : AtDepth k s v q) (hs : s.getReg .x2 = k.sp)
    (hfit : (k.input s).num < 2^242) (hr : (k.input s).num % routes = q.2.val)
    (ht : DepthTable s k) :
    ∃ u, Steps k.img v 555 915 u ∧ Routed k s u q := by
  obtain ⟨w,hw,pw,w10,w11,w12,w13,w14,wd,rw',mw⟩ := start_depth k h
  let z := (high (k.input s)).num
  have hh := k.slot_bounds
  have tw : DepthTable w k := by
    apply keep_depth_table ht
    intro p hp
    have mp : w.getMem p = v.getMem p := by unfold MachineState.getMem;rw [mw]
    rw [mp,h.mem _ (Or.inr (by omega)),Caller.saved,
      if_neg (by rw [BitVec.toNat_eq];omega),if_neg (by rw [BitVec.toNat_eq];omega)]
  have state : DepthState k q z 0 w :=
    ⟨pw,w10,w11,w12,w13,w14,by rw [wd,pow_zero,Nat.div_one],tw,by omega⟩
  obtain ⟨t,ht',ct,rt,mt⟩ := depths state (high_rank hfit hr) 10 (by decide)
  have same (p : Word) (ha : outside p k.base 149 199) : t.getMem p = v.getMem p := by
    rw [mt p ha];unfold MachineState.getMem;rw [mw]
  have saved (p : Word) (ha : outside p k.base 0 199) : t.getMem p = k.saved s p := by
    unfold outside at ha
    rw [same p (by unfold outside;omega),h.mem p (by unfold outside;omega)]
  have t1 : t.getMem k.high = s.getReg .x1 := by
    rw [saved _ (Or.inr (by omega)),Caller.saved,if_neg (by cases k <;> decide),if_pos rfl]
  have t8 : t.getMem k.low = s.getReg .x8 := by
    rw [saved _ (Or.inr hh.1),Caller.saved,if_pos rfl]
  have tsp : t.getReg .x2 = k.low := by rw [rt _ (by decide),rw' _ (by decide),h.sp]
  obtain ⟨u,hu,pu,u1,u2,u8,ru,mu⟩ := leave_steps k s t ct.pc tsp t1 t8
  have endMem (p : Word) : u.getMem p = t.getMem p := by unfold MachineState.getMem;rw [mu]
  have first (j : ℕ) (hj : j < 149) : u.getMem (cell k.base j) = v.getMem (cell k.base j) := by
    rw [endMem,same _ (Or.inl (by rw [cell_nat k.layout.space (by omega)];omega))]
  refine ⟨u,(hw.trans ht').trans hu,⟨pu,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩⟩
  · intro a ha
    by_cases ha1 : a = .x1
    · subst a;exact u1
    by_cases ha2 : a = .x2
    · subst a;exact u2.trans hs.symm
    by_cases ha8 : a = .x8
    · subst a;exact u8
    simp [routeTemps] at ha
    rw [ru _ (by simp [ha1,ha2,ha8]),rt _ (by simp [depthTemps];tauto),
      rw' _ (by simp [shiftTemps];tauto),h.regs _ (by simp [rowTemps];tauto)]
  · rw [first _ (by decide),h.bits.1]
  · intro j hj;rw [first _ (by omega),h.bits.2 _ hj]
  · intro j hj;rw [first _ (by omega),h.rows.indices _ hj]
  · intro j hj;rw [first _ (by omega),h.rows.siblings _ hj]
  · intro l hl;rw [endMem,ct.written l hl]
  · intro p hp;rw [endMem,saved p hp]

/-- A universal linked-code bound for the complete shared route routine.
The caller supplies the rank, immutable tables and two saved-register slots.
The proof covers every root and direction string, including all right turns. -/
theorem run_route (k : Caller) (s : MachineState) (q : Digest)
    (hp : s.pc = k.entry) (hs : s.getReg .x2 = k.sp) (ha : s.getReg .x10 = k.arg)
    (hfit : (k.input s).num < 2^242) (hr : (k.input s).num % routes = q.2.val)
    (hx : Table s k.tab) (ht : DepthTable s k) :
    ∃ u n c, Steps k.img s n c u ∧ n ≤ 1901 ∧ c ≤ 2378 ∧ Routed k s u q := by
  obtain ⟨v,n,c,hv,hn,hc,cv⟩ := encode_rows k s q hp hs ha hr hx
  obtain ⟨u,hu,cu⟩ := through_depth k cv hs hfit hr ht
  exact ⟨u,_,_,hv.trans hu,by omega,by omega,cu⟩

def Caller.dataStart : Caller → ℕ
  | .signer => 16773168
  | .verifier => 16320816

structure Tables (k : Caller) (s : MachineState) : Prop where
  ring : Table s k.tab
  depth : DepthTable s k

theorem table_above {addr : Word} {start n i : ℕ}
    (hs : start % 8 = 0) (ha : start ≤ addr.toNat)
    (he : addr.toNat + 2*n ≤ MEMORY_BYTES) (hi : i < n) :
    start ≤ (alignToDword (halfAddr addr i)).toNat := by
  unfold MEMORY_BYTES at he
  rw [alignToDword_toNat,halfAddr,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem Tables.preserve {k : Caller} {s u : MachineState} (ht : Tables k s)
    (hm : ∀ p : Word, k.dataStart ≤ p.toNat → u.getMem p = s.getMem p) : Tables k u := by
  have hs : k.dataStart % 8 = 0 := by cases k <;> decide
  constructor
  · intro l hl hk
    unfold MachineState.getHalfword
    rw [hm _ (table_above (n := 49) hs (by cases k <;> decide) k.layout.bounds hk)]
    exact ht.ring l hl hk
  · intro j i hi
    unfold MachineState.getHalfword
    rw [hm _ (table_above hs (by cases k <;> decide) k.tableBounds.1 j.isLt)]
    exact ht.depth j i hi

theorem scan_tables {s v w : MachineState} {x : Answer} {q : Digest}
    (h : Tables .signer s) (hv : Scan.saved s v) (hw : RouteEntry v w x q) :
    Tables .signer w := by
  apply h.preserve
  intro p hp
  change 16773168 ≤ p.toNat at hp
  have ha : unaffected p := by
    refine ⟨?_,?_,?_,?_⟩
    · intro e;rw [e] at hp;contradiction
    · intro e;rw [e] at hp;contradiction
    · intro e;rw [e] at hp;contradiction
    · intro j hj e
      rw [e] at hp;interval_cases j <;> contradiction
  rw [hw.frame _ ha (by unfold protectedAddr;omega)]
  apply hv
  simp;omega

/-- Replay the entire search up to exhaustion or the return to the
attempt at 0x1718. Exactly one oracle call is used per trial. The bound for
a hit includes conversion of the entire digest and the route routine. -/
theorem scan_to_attempt (s : MachineState) (m : Answer) (r : Salt) (t : Top)
    (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) (f : ℕ) (hf : f ≤ 2^26)
    (ht : Scan.ReadyTables s t bad3 bad2) (hl : Scan.Loop s r m (2^26-f))
    (hp : s.pc = if f = 0 then 0x1758 else 0x12dc) (hr : Radices s)
    (hs : s.getReg .x2 = frameSP .sign) (hx : Tables .signer s) :
    SimRun signImage s (Scan.first m r t bad3 bad2 f) (129*f+2241)
      (fun u a c => c.blocks = c.calls ∧ c.calls + Scan.unused a = f ∧
        c.cycles ≤ 258*c.calls + (if a.isSome then 2979 else 0) ∧
        match a with
        | none => Scan.ResultAt s m r t bad3 bad2 f u none c
        | some hit => u.pc = 0x1718 ∧
            ∃ v w cost n cycles, Scan.ResultAt s m r t bad3 bad2 f v (some hit) cost ∧
              RouteEntry v w hit.answer hit.digest ∧ Routed .signer w u hit.digest ∧
              n ≤ 1901 ∧ cycles ≤ 2378 ∧ c = (cost.add ⟨340,601,0,0⟩).add ⟨n,cycles,0,0⟩) := by
  have h := scan_route s m r t bad3 bad2 f hf ht hl hp hr
  refine h.then_steps_var (M := 1901) ?_
  rintro w a c ⟨hb,hc,he,ha⟩ _
  cases a with
  | none => exact ⟨0,0,w,by decide,.refl _,hb,hc,he,ha⟩
  | some hit =>
    obtain ⟨v,cost,hv,hw,rfl⟩ := ha
    have tables := scan_tables hx hv.mem hw
    have hsp := ((hw.kept .x2 (by decide)).trans (hv.regs .x2 (by decide))).trans hs
    obtain ⟨u,n,cy,hu,hn,hy,cu⟩ := run_route .signer w hit.digest hw.pc hsp hw.arg
      (signer_fits hw) hw.rank tables.ring tables.depth
    refine ⟨n,cy,u,hn,hu,hb,hc,?_,?_,v,w,cost,n,cy,hv,hw,cu,hn,hy,rfl⟩
    · change cost.cycles + 601 ≤ 258 * cost.calls + 601 at he
      change cost.cycles + 601 + cy ≤ 258 * cost.calls + 2979
      omega
    · rw [cu.pc,hw.link];rfl

end Routing
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Routing
open Digits Contest

def pack5 (w : List (Fin 7)) : ℕ :=
  (w.getD 0 0).val + 8*((w.getD 1 0).val + 8*((w.getD 2 0).val +
    8*((w.getD 3 0).val + 8*(w.getD 4 0).val)))

def packedTable := (Route.words 5 12).map pack5
def offsetTable := (List.range 39).map fun i => X (10+i)
def Caller.xOffset : Caller → ℕ
  | .signer => 880
  | .verifier => 1000

set_option maxHeartbeats 4000000 in
theorem embed_offsets (k : Caller) :
    ((k.img.data.drop k.xOffset).take 78) = offsetTable.flatMap (little 2) := by
  cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem embed_depths (k : Caller) :
    ((k.img.data.drop (k.xOffset+78)).take 2380) = packedTable.flatMap (little 2) := by
  cases k <;> decide +kernel

theorem half_bytes (s : MachineState) (a : Word) (h : a.toNat % 2 = 0) :
    (s.getHalfword a).toNat = (s.getByte a).toNat + 256 * (s.getByte (a+1)).toNat := by
  have ha : (a+1).toNat = a.toNat + 1 := by
    have := a.isLt
    rw [BitVec.toNat_add,show (1 : Word).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  have he : alignToDword (a+1) = alignToDword a := by
    rw [BitVec.toNat_eq,alignToDword_toNat,alignToDword_toNat,ha]
    omega
  have hb : byteOffset (a+1) = byteOffset a + 1 := by
    rw [byteOffset_eq,byteOffset_eq,ha];omega
  have hc : byteOffset a = 0 ∨ byteOffset a = 2 ∨ byteOffset a = 4 ∨ byteOffset a = 6 := by
    rw [byteOffset_eq];omega
  unfold MachineState.getHalfword MachineState.getByte
  rw [hb,he]
  rcases hc with e|e|e|e <;>
    simp only [e,extractHalfword,extractByte,BitVec.truncate,BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] <;> omega

theorem little_pair (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    (xs.flatMap (little 2))[2*i]? = some (BitVec.ofNat 8 xs[i]) ∧
      (xs.flatMap (little 2))[2*i+1]? = some (BitVec.ofNat 8 (xs[i] / 256)) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons a xs ih =>
    have e : little 2 a = [BitVec.ofNat 8 a, BitVec.ofNat 8 (a / 256)] := by
      change [BitVec.ofNat 8 (a >>> 0),BitVec.ofNat 8 (a >>> 8)] = _
      rw [Nat.shiftRight_zero,Nat.shiftRight_eq_div_pow]
    rw [List.flatMap_cons,e]
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      rw [Nat.mul_succ]
      exact ih i (by simpa using hi)

def dataState (a : Word) (bs : List Byte) := initialMachine.writeBytesAsWords a bs

theorem read_slice (a : Word) (bs : List Byte) (h : a.toNat % 8 = 0)
    (hb : a.toNat + bs.length + 8 < 2^64) (off count j : ℕ) (xs : List ℕ)
    (he : (bs.drop off).take count = xs.flatMap (little 2))
    (hj : j < count) (b : Byte) (hm : (xs.flatMap (little 2))[j]? = some b) :
    (dataState a bs).getByte (a + BitVec.ofNat 64 (off+j)) = b := by
  rw [← he,List.getElem?_take_of_lt hj,List.getElem?_drop] at hm
  obtain ⟨hi,hv⟩ := List.getElem?_eq_some_iff.mp hm
  exact (getByte_writeBytesAsWords_eq initialMachine a bs h hb _ hi).trans hv

theorem half_slice (a : Word) (bs : List Byte) (h : a.toNat % 8 = 0)
    (hb : a.toNat + bs.length + 8 < 2^64) (off count : ℕ) (xs : List ℕ)
    (he : (bs.drop off).take count = xs.flatMap (little 2)) (hoff : off % 2 = 0)
    (i : ℕ) (hi : i < xs.length) (hn : xs[i] < 65536) :
    ((dataState a bs).getHalfword (a + BitVec.ofNat 64 (off+2*i))).toNat = xs[i] := by
  have hh := congrArg List.length he
  rw [List.length_take,List.length_drop,flatten_length] at hh
  have ha : (a + BitVec.ofNat 64 (off+2*i)).toNat % 2 = 0 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off+2*i < 2^64 by omega),
      Nat.mod_eq_of_lt (show a.toNat + (off+2*i) < 2^64 by omega)]
    omega
  obtain ⟨p,q⟩ := little_pair xs i hi
  have h0 := read_slice a bs h hb off count _ xs he (by omega) _ p
  have h1 := read_slice a bs h hb off count (2*i+1) xs he (by omega) _ q
  rw [half_bytes _ _ ha,h0,add_assoc,show (1 : Word) = BitVec.ofNat 64 1 from rfl,
    bv_ofNat_add,Nat.add_assoc off,h1,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem pack_bound (w : List (Fin 7)) : pack5 w < 65536 := by
  unfold pack5
  omega

theorem unpack_spec (x : Word) (w : List (Fin 7)) (hx : x.toNat = pack5 w)
    (i : ℕ) (hi : i < 5) :
    (field x i).toNat = (w.getD i 0).val := by
  unfold pack5 at hx
  have hl : (x &&& 7).toNat = x.toNat % 8 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3
  interval_cases i
  · rw [field,hl];omega
  all_goals
    simp only [field,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    omega

def Caller.addr (k : Caller) := BitVec.ofNat 64 k.dataStart
def Caller.loaded (k : Caller) := dataState k.addr k.img.data

theorem Caller.data_bounds (k : Caller) :
    k.addr.toNat % 8 = 0 ∧ k.addr.toNat + k.img.data.length + 8 < 2^64 := by
  cases k
  · simp only [Caller.img,signImage,signData_length];decide
  · simp only [Caller.img,verifyImage,verifyData_length];decide

theorem Caller.offset_ptr (k : Caller) (i : ℕ) :
    halfAddr k.tab (10+i) = k.addr + BitVec.ofNat 64 (k.xOffset + 2*i) := by
  rw [halfAddr,Nat.mul_add,← bv_ofNat_add,← add_assoc,← bv_ofNat_add,← add_assoc]
  congr 1
  cases k <;> rfl

theorem Caller.packed_ptr (k : Caller) (i : ℕ) :
    halfAddr k.wordTab i = k.addr + BitVec.ofNat 64 (k.xOffset+78 + 2*i) := by
  rw [halfAddr,← bv_ofNat_add,← add_assoc]
  congr 1
  cases k <;> rfl

theorem loaded_ring (k : Caller) : Table k.loaded k.tab := by
  intro l hl hk
  obtain ⟨i,hi,rfl⟩ : ∃ i, i < 39 ∧ l = 10+i := ⟨l-10,by omega,by omega⟩
  have hh : i < offsetTable.length := by simpa [offsetTable]
  have he : offsetTable[i] = X (10+i) := by simp [offsetTable]
  have hn : offsetTable[i] < 65536 := by
    rw [he,X,if_neg (by omega)]
    exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [k.offset_ptr,← he]
  exact half_slice k.addr k.img.data k.data_bounds.1 k.data_bounds.2 k.xOffset 78
    offsetTable (embed_offsets k) (by cases k <;> decide) i hh hn

theorem loaded_depths (k : Caller) : DepthTable k.loaded k := by
  intro j i hi
  have hh : j.val < packedTable.length := by
    rw [packedTable,List.length_map,Route.word_count];exact j.isLt
  have he : packedTable[j.val] = pack5 (Route.unrank j) := by
    exact List.getElem_map pack5 (l := Route.words 5 12) (i := j.val) (h := hh)
  have hn := pack_bound (Route.unrank j)
  have h := half_slice k.addr k.img.data k.data_bounds.1 k.data_bounds.2 (k.xOffset+78) 2380
    packedTable (embed_depths k) (by cases k <;> decide) j.val hh (he.symm ▸ hn)
  rw [he] at h
  apply unpack_spec _ _ _ _ hi
  rw [k.packed_ptr,Caller.loaded,BitVec.toNat_setWidth,h,Nat.mod_eq_of_lt (by omega)]

theorem loaded_tables (k : Caller) : Tables k k.loaded := ⟨loaded_ring k,loaded_depths k⟩

def Caller.program : Caller → Program
  | .signer => .sign
  | .verifier => .verify

theorem load_preserves (k : Caller) (s : MachineState) (xs : List (ℕ × List Byte))
    (hx : ∀ x ∈ xs, x.1 + x.2.length ≤ k.dataStart)
    (a : Word) (ha : k.dataStart ≤ a.toNat) :
    (xs.foldl (fun t x => t.writeBytesAsWords (BitVec.ofNat 64 x.1) x.2) s).getMem a =
      s.getMem a := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih _ (fun y hy => hx y (by simp [hy]))]
    apply getMem_writeBytesAsWords_ne
    intro i hi
    have h := hx x (by simp)
    have h0 : k.dataStart < 2^64 := by cases k <;> decide
    rw [ne_eq,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show x.1 < 2^64 by omega),
      Nat.mod_eq_of_lt (show 8*i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem buffer_bounds (k : Caller) (i : Input candidate.sizes k.program) :
    ∀ x ∈ inputBuffers candidate.sizes candidate.layout k.program i,
      x.1 + x.2.length ≤ k.dataStart := by
  have hl {n : ℕ} (v : Bytes n) : (bytes v).length = n := by simp [bytes]
  cases k with
  | signer =>
    change Bytes 32 × Bytes 32 at i
    rcases i with ⟨a,b⟩
    simp only [Caller.program,inputBuffers,List.forall_mem_cons,hl]
    decide
  | verifier =>
    change Bytes 32 × Bytes 16 × Bytes SZ at i
    rcases i with ⟨a,b,c⟩
    simp only [Caller.program,inputBuffers,List.forall_mem_cons,hl]
    decide

theorem initial_data (k : Caller) (i : Input candidate.sizes k.program) (p : Word)
    (hp : k.dataStart ≤ p.toNat) : (initialState candidate k.program i).getMem p = k.loaded.getMem p := by
  unfold initialState
  rw [MachineState.getMem_setReg,load_preserves k _ _ (buffer_bounds k i) p hp]
  cases k <;> simp only [candidate,Caller.program,sign_base,verify_base] <;> rfl

theorem body_data (k : Caller) (i : Input candidate.sizes k.program) (p : Word)
    (hp : k.dataStart ≤ p.toNat) : (bodyStart k.program i).getMem p = k.loaded.getMem p := by
  rw [← initial_data k i p hp]
  have hs := (initial_regs k.program i).2
  have rm (u : MachineState) (a v : Word) (r : Reg) : (u.setMem a v).getReg r = u.getReg r := rfl
  simp only [bodyStart,ShrincsGolfCandidate.Match.Tapered.Native.enter,execInstrBr,
    MachineState.getMem_setReg,MachineState.getMem_setPC,MachineState.getReg_setPC,
    MachineState.getReg_setReg_eq (by decide : Reg.x2 ≠ .x0),rm,hs]
  rw [MachineState.getMem_setMem_ne,MachineState.getMem_setPC,MachineState.getMem_setMem_ne,
    MachineState.getMem_setPC,MachineState.getMem_setReg]
  all_goals
    intro he
    rw [he] at hp
    cases k <;> contradiction


theorem loaded_radices : Radices Caller.signer.loaded := by
  intro i hi
  interval_cases i <;> decide +kernel


theorem stack_data (k : Caller) (s : MachineState) (p : Word) (hp : k.dataStart ≤ p.toNat) :
    (setup k.program s).getMem p = s.getMem p := by
  have rm (u : MachineState) (a v : Word) (r : Reg) : (u.setMem a v).getReg r = u.getReg r := rfl
  cases k <;>
    simp only [Caller.program,setup,setupOps,List.foldl_cons,List.foldl_nil,station,execInstrBr,
      MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.getReg_setPC,rm,
      MachineState.getReg_setReg_eq (by decide : Reg.x2 ≠ .x0)] <;>
    repeat' first | rfl | rw [MachineState.getMem_setPC] | rw [MachineState.getMem_setReg] |
      rw [MachineState.getMem_setMem_ne (by intro he;rw [he] at hp;contradiction)]

theorem setup_data (k : Caller) (i : Input candidate.sizes k.program) (p : Word)
    (hp : k.dataStart ≤ p.toNat) :
    (setup k.program (bodyStart k.program i)).getMem p = k.loaded.getMem p :=
  (stack_data k _ p hp).trans (body_data k i p hp)

theorem at_initial (k : Caller) (i : Input candidate.sizes k.program) :
    Tables k (initialState candidate k.program i) :=
  (loaded_tables k).preserve (initial_data k i)

theorem at_setup (k : Caller) (i : Input candidate.sizes k.program) :
    Tables k (setup k.program (bodyStart k.program i)) :=
  (loaded_tables k).preserve (setup_data k i)

theorem setup_radices (i : Input candidate.sizes .sign) :
    Radices (setup .sign (bodyStart .sign i)) := by
  intro j hj
  exact (setup_data .signer i (radAddr j) (by interval_cases j <;> decide)).trans
    (loaded_radices j hj)

end Routing
end ShrincsGolfCandidate.Match.Tapered.Native
