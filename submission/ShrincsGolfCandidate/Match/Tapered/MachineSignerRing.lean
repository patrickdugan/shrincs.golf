import ShrincsGolfCandidate.Match.Tapered.MachineSignerInit
import ShrincsGolfCandidate.Match.Tapered.MachineFts


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def prfBase : Word := 12712416
def cellsBase (b : Bool) : Word := if b then 12800552 else 12747680
def ringStack (fp : Word) : Word := back fp 352
def prfAt (i : ℕ) : Word := prfBase + BitVec.ofNat 64 (32*i)
def ringAt (b : Bool) (i : ℕ) : Word := cellsBase b + BitVec.ofNat 64 (24*i)
def digitAt (i : ℕ) : Word := BitVec.ofNat 64 (1887488+24*i)
def routeBase : Word := Routing.Caller.base .signer

structure Room (fp : Word) : Prop extends LowerLeaf.Room fp where
  ringLow : 12853920 ≤ fp.toNat

def BeforeFrame (fp q : Word) : Prop := q.toNat < fp.toNat-496 ∨ fp.toNat ≤ q.toNat

structure RouteMemory (s : MachineState) (r : Route) : Prop where
  position : (s.getMem (posAddr .signer)).toNat = r.pos.val
  direction : (s.getMem routeBase).toNat = r.root.toNat
  index : (s.getMem (Routing.cell routeBase 99)).toNat = r.index 49
  sibling : ∀ l < 49, (s.getMem (Routing.cell routeBase (100+l))).toNat = r.sibling l
  depth : ∀ l < 50, (s.getMem (Routing.cell routeBase (149+l))).toNat = (r.depth l).val
  seam : Routing.Table s (Routing.Caller.tab .signer)

structure Input (s : MachineState) (r : Route) (seed : Seed) (fp dst : Word) : Prop where
  pc : s.pc = 0x5860
  sp : s.getReg .x2 = fp
  output : s.getReg .x10 = dst
  space : Room fp
  dstLow : fp.toNat ≤ dst.toNat
  dstHigh : dst.toNat+48 ≤ MEMORY_BYTES
  dstAligned : dst.toNat%8 = 0
  route : RouteMemory s r
  seed : (⟨s.getMem 339536,s.getMem 339544,0⟩ : Triple).Holds (seed.setWidth 129)

def PublicFrame (s u : MachineState) (fp dst : Word) : Prop :=
  ∀ q : Word, BeforeFrame fp q →
    (q.toNat < 1887488 ∨ 1888712 ≤ q.toNat) →
    (q.toNat < 12712416 ∨ 12853424 ≤ q.toNat) →
    (q.toNat < dst.toNat ∨ dst.toNat+48 ≤ q.toNat) → u.getMem q = s.getMem q

structure Returned (s u : MachineState) (fp dst : Word) (x : Signed) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  stack : u.getReg .x2 = fp
  regs : ∀ rr ∈ FtsVerify.preserved, u.getReg rr = s.getReg rr
  fst : NodeAt u dst x.roots.1
  snd : NodeAt u (dst+24#64) x.roots.2
  other : NodeAt u (digitAt 0) x.other
  privateCut : NodeAt u (digitAt 1) x.proof.privateCut
  edge : ∀ l < 49, NodeAt u (digitAt (l+2)) (x.proof.edge l)
  mem : PublicFrame s u fp dst

theorem prf_nat {i d : ℕ} (hi : i ≤ 1102) (hd : d < 4) :
    (prfAt i+BitVec.ofNat 64 (8*d)).toNat = 12712416+32*i+8*d := by
  simp only [prfAt,prfBase,BitVec.toNat_add,BitVec.toNat_ofNat,show (12712416:Word).toNat = 12712416 from rfl]
  omega

theorem ring_nat {b : Bool} {i d : ℕ} (hi : i < 2203) (hd : d < 3) :
    (ringAt b i+BitVec.ofNat 64 (8*d)).toNat = (cellsBase b).toNat+24*i+8*d := by
  cases b <;> simp only [ringAt,cellsBase,Bool.false_eq_true,if_false,if_true,BitVec.toNat_add,BitVec.toNat_ofNat,
    show (12747680:Word).toNat = 12747680 from rfl,show (12800552:Word).toNat = 12800552 from rfl] <;>
    omega

theorem digit_nat {i d : ℕ} (hi : i < 51) (hd : d < 3) :
    (digitAt i+BitVec.ofNat 64 (8*d)).toNat = 1887488+24*i+8*d := by
  simp only [digitAt,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem typed_site {r : Route} {l i op : ℕ} (hl : l ≤ 49) (hi : i < RING_M) (hop : op ≤ 4) :
    Site.Valid ⟨r.pos,l,i,op,0⟩ := ⟨hl,hi,hop,by change 0<6;decide⟩

theorem packet_header {r : Route} {l i op : ℕ} (hl : l ≤ 49) (hi : i < RING_M) (hop : op ≤ 4) (p : Word)
    (hp : p.toNat = r.pos.val) :
    HeaderOK ((BitVec.ofNat 64 (64+256*l+16384*i+67108864*op)) + (p <<< 32))
      ⟨r.pos,l,i,op,0⟩ := by
  have hpos := lt_trans r.pos.isLt (by decide : positions < 2^37)
  unfold HeaderOK siteTag RING_M at *
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,hp]
  omega

theorem table_sim {α : Type} [Inhabited α] {f : ℕ → OracleComp HashSpec α} {s : MachineState}
    {R : ℕ → (ℕ → α) → MachineState → Prop} {e : ℕ → ℕ} (n : ℕ)
    (init : R 0 (fun _ => default) s)
    (step : ∀ t i xs, i < n → R i xs t → Within signImage t (f i) (e i)
      (fun u x => R (i+1) (fun j => if j = i then x else xs j) u)) :
    Within signImage s (table f n) ((List.range n).map e).sum (fun u xs => R n xs u) := by
  induction n with
  | zero =>
    simpa only [table,List.range_zero,List.map_nil,List.sum_nil] using
      (Within.ret (fun _ => default) init : Within signImage s (pure (fun _ => default)) 0 (fun u xs => R 0 xs u))
  | succ n ih =>
    rw [table,List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
    refine (ih (fun t i xs hi hx => step t i xs (by omega) hx)).bind (e:=e n) ?_
    intro u xs hs
    have x := step u n xs (Nat.lt_succ_self n) hs
    have out := x.bind (e:=0) (f:=fun x => pure (fun j => if j=n then x else xs j))
      (Q:=fun w a => R (n+1) a w) (fun _ _ z => Within.ret _ z)
    simpa only [Nat.add_zero] using out

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def WordRange (q a : Word) (bytes : ℕ) : Prop := q.toNat < a.toNat ∨ a.toNat+bytes ≤ q.toNat

def replyWord (a : Answer) (j : ℕ) : Word := a.extractLsb' (64*j) 64

def AnswerAt (s : MachineState) (p : Word) (a : Answer) : Prop :=
  ∀ j < 4, s.getMem (p+BitVec.ofNat 64 (8*j)) = replyWord a j

theorem answer_at {s : MachineState} {p : Word} {a : Answer} (h : s.getReg .x12 = p) :
    AnswerAt (writeHash s a) p a := by
  intro j hj
  obtain ⟨a0,a1,a2,a3⟩ := writeHash_getMem_words s a
  rw [h] at a0 a1 a2 a3
  interval_cases j
  · simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero,replyWord,Nat.mul_zero] using a0
  · exact a1
  · exact a2
  · exact a3

theorem outside_range {a q : Word} {n j : ℕ} (hn : a.toNat+n < 2^64)
    (hj : 8*j < n) (h : WordRange q a n) : q ≠ a+BitVec.ofNat 64 (8*j) := by
  rw [ne_eq,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*j<2^64),
    Nat.mod_eq_of_lt (by omega)]
  unfold WordRange at h
  omega

theorem packet_clear {s u : MachineState} {p q : Word} {f : ℕ → Word}
    (fit : p.toNat+64 < 2^64) (h : ∀ q, u.getMem q = storeBlock s p f q) (hr : WordRange q p 64) :
    u.getMem q = s.getMem q := by
  have neq' (i : ℕ) (hi : i < 8) : q ≠ p+BitVec.ofNat 64 (8*i) := outside_range fit (by omega) hr
  rw [h,storeBlock,if_neg (neq' 7 (by decide)),if_neg (neq' 6 (by decide)),if_neg (neq' 5 (by decide)),
    if_neg (neq' 4 (by decide)),if_neg (neq' 3 (by decide)),if_neg (neq' 2 (by decide)),if_neg (neq' 1 (by decide))]
  have hq : q ≠ p := by simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using neq' 0 (by decide)
  rw [show p+0#64 = p from add_zero p,if_neg hq]

structure HashResult (s u : MachineState) (src dst : Word) (ans : Answer) : Prop where
  pc : u.pc = s.pc+4#64
  regs : ∀ rr : Reg, u.getReg rr = s.getReg rr
  words : AnswerAt u dst ans
  memory : ∀ q : Word, WordRange q dst 32 → u.getMem q = s.getMem q

theorem hash_call {s t : MachineState} {src dst : Word} {f : ℕ → Word}
    (task : fetch signImage t = some (.base .ECALL)) (sys : t.getReg .x5 = 0)
    (a0 : t.getReg .x10 = src) (a1 : t.getReg .x11 = 64) (a2 : t.getReg .x12 = dst)
    (sr : src.toNat+64 ≤ MEMORY_BYTES) (dr : dst.toNat+32 ≤ MEMORY_BYTES)
    (sa : src.toNat%8=0) (da : dst.toNat%8=0)
    (mem : ∀ q, t.getMem q = storeBlock s src f q) :
    Within signImage t (ask (S2795.Wire.packWords 8 f)) 130 (fun u ans => HashResult t u src dst ans) := by
  have valid : hashArgumentsValid t = true := by
    exact hashArgumentsValid_of _ _ _ 1 a0 a1 a2 (by decide) sa sr da dr
  have query : hashInput t = asQuery (S2795.Wire.packWords 8 f) := read_block mem sa (by unfold MEMORY_BYTES at sr;omega) a0 a1
  refine (SimRun.of_hash task sys valid query).conseq (by decide) ?_
  rintro _ ans _ ⟨rfl,rfl⟩ _
  refine ⟨⟨writeHash_pc _ _,writeHash_getReg _ _,answer_at a2,?_⟩,le_rfl⟩
  intro q hq
  have limit : dst.toNat+32 < 2^64 := by unfold MEMORY_BYTES at dr;omega
  have e0 : q ≠ dst := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using
      outside_range (j:=0) limit (by decide) hq
  rw [writeHash_getMem_ne _ _ _ (by rw [a2];exact e0)
    (by rw [a2];exact outside_range (j:=1) limit (by decide) hq)
    (by rw [a2];exact outside_range (j:=2) limit (by decide) hq)
    (by rw [a2];exact outside_range (j:=3) limit (by decide) hq)]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def halfAnswer (a : Answer) (i : ℕ) : Node :=
  ((a.extractLsb' (128*(i%2)) 128)).setWidth 129

def halfTriple (a : Answer) (i : ℕ) : Triple :=
  ⟨replyWord a (2*(i%2)),replyWord a (2*(i%2)+1),0⟩

theorem half_value (a : Answer) (i : ℕ) : (halfTriple a i).Holds (halfAnswer a i) := by
  refine ⟨?_,by change 0 < 2;decide⟩
  apply BitVec.eq_of_toNat_eq
  have small : i%2 < 2 := Nat.mod_lt _ (by decide)
  have c : i%2 = 0 ∨ i%2 = 1 := by omega
  rcases c with c|c <;>
    simp only [halfAnswer,halfTriple,c,replyWord,registers,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
      BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add,
      show (0:Word).toNat = 0 from rfl] <;> omega

theorem mod_two_word {i : ℕ} (hi : i < 2203) :
    BitVec.ofNat 64 i &&& 1#64 = BitVec.ofNat 64 (i%2) := by
  rw [BitVec.toNat_eq,BitVec.toNat_and,show (1#64).toNat = 1 from rfl,Nat.and_one_is_mod]
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega : i%2 < 2^64)]

theorem mask_five (a : Word) : a &&& 18446744073709551584#64 = (a >>> (5:ℕ)) <<< (5:ℕ) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_ofNat]
  have e : 18446744073709551584 = (2^59-1) <<< 5 := by decide
  rw [e,Nat.testBit_shiftLeft]
  by_cases b0 : b < 5
  · simp [show ¬ 5 ≤ b by omega,b0]
  · have b5 : 5 ≤ b := by omega
    have bm : b-5 < 59 := by omega
    simp only [b5,b0,decide_true,decide_false,Bool.true_and,Bool.and_true,↓reduceIte,
      show b-5+5=b by omega,Nat.testBit_two_pow_sub_one,bm]
    simp [hb,show 5+(b-5)=b by omega]

theorem prf_select_ptr {i : ℕ} (hi : i < 2203) :
    (((BitVec.ofNat 64 i <<< (4:ℕ)) &&& 18446744073709551584#64) + prfBase) = prfAt (i/2) := by
  rw [mask_five]
  let a := BitVec.ofNat 64 i <<< (4:ℕ)
  let b := a >>> (5:ℕ)
  let c := b <<< (5:ℕ)
  have a' : a.toNat = 16*i := by
    simp only [a,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    omega
  have b' : b.toNat = i/2 := by rw [show b = a >>> (5:ℕ) from rfl,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,a'];omega
  have c' : c.toNat = 32*(i/2) := by rw [show c = b <<< (5:ℕ) from rfl,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,b'];omega
  change c+prfBase = prfAt (i/2)
  rw [BitVec.toNat_eq,BitVec.toNat_add,c',prfAt,BitVec.toNat_add,BitVec.toNat_ofNat,
    show prfBase.toNat = 12712416 from rfl]
  omega

theorem bottom_head_next (i : ℕ) :
    BitVec.ofNat 64 (201339200+16384*i)+16384#64 = BitVec.ofNat 64 (201339200+16384*(i+1)) := by
  change BitVec.ofNat 64 (201339200+16384*i)+BitVec.ofNat 64 16384 = _
  rw [bv_ofNat_add,show 201339200+16384*i+16384 = 201339200+16384*(i+1) by omega]

theorem depth_split (e : Fin 7) : 6-e.val+e.val=6 := by have := e.isLt;omega

theorem depth_stop_word (e : Fin 7) : 6#64-BitVec.ofNat 64 e.val = BitVec.ofNat 64 (6-e.val) := by
  exact bv_ofNat_sub (by have := e.isLt;omega) (by decide)

theorem lower_width (l : ℕ) :
    width (l+1) = if l < 10 then 2^(l+2) else 2203 := by
  by_cases h : l < 10
  · rw [width,if_pos (by omega),if_pos h]
  · rw [width,if_neg (by omega),if_neg h]
    rfl

theorem coordinate_left {l i : ℕ} (hi : i < width l) :
    child l i false = if l < 10 then 2*i else i := by
  by_cases hl : l<10
  · simp [child,hl]
  · have wide : i < RING_M := by
      rw [width] at hi
      by_cases he : l ≤ 10
      · have e : l=10 := by omega
        subst l
        exact hi.trans (by decide)
      · rwa [if_neg he] at hi
    simp [child,hl,Nat.mod_eq_of_lt wide]

theorem coordinate_right (l i : ℕ) :
    child l i true = if l<10 then 2*i+1 else (i+X l)%2203 := by
  by_cases hl : l<10 <;> simp [child,hl,RING_M]

theorem ring_budget_geometry :
    ((List.range 49).map (fun l => width (l+1))).sum = 90009 ∧
    ((List.range 49).map width).sum = 87808 := by decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 2 instructions, 2 ordinary cycles. -/
def chooseChildCode : List (BitVec 32) := [
  0x00f71533#32, 0x012b6663#32]

shrincs_block chooseChildRun := symRun {noAlias := true} chooseChildCode 0x5d64#64 2

theorem chooseChild_at : CodeAt signImage 0x5d64#64 chooseChildCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def prefixChildCode : List (BitVec 32) := [
  0x00150593#32, 0x0140006f#32]

shrincs_block prefixChildRun := symRun {noAlias := true} prefixChildCode 0x5d6c#64 2

theorem prefixChild_at : CodeAt signImage 0x5d6c#64 prefixChildCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 1 instructions, 1 ordinary cycles. -/
def seamReadCode : List (BitVec 32) := [
  0xfea85583#32]

shrincs_block seamReadRun := symRun {noAlias := true} seamReadCode 0x5d74#64 1

theorem seamRead_at : CodeAt signImage 0x5d74#64 seamReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 6 ordinary cycles. -/
def seamChildCode : List (BitVec 32) := [
  0x00b705b3#32, 0x89ba061b#32, 0x02c5f5b3#32]

shrincs_block seamChildRun := symRun {noAlias := true} seamChildCode 0x5d78#64 3

theorem seamChild_at : CodeAt signImage 0x5d78#64 seamChildCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure MergeIndexIn (s : MachineState) (l i : ℕ) : Prop where
  pc : s.pc = 0x5d64
  levelBound : l < 49
  indexBound : i < width l
  level : s.getReg .x18 = BitVec.ofNat 64 (l+1)
  cutoff : s.getReg .x22 = 10#64
  index : s.getReg .x14 = BitVec.ofNat 64 i
  shift : s.getReg .x15 = if l < 10 then 1 else 0
  seamPtr : s.getReg .x16 = Routing.halfAddr (Routing.Caller.tab .signer) l+22#64
  seam : Routing.Table s (Routing.Caller.tab .signer)
  wide : s.getReg .x20 = 4096#64

def ChosenChildWrites : List Reg := [.x10,.x11,.x12]

structure ChosenChildren (s u : MachineState) (l i : ℕ) : Prop where
  pc : u.pc = 0x5d84
  left : u.getReg .x10 = BitVec.ofNat 64 (child l i false)
  right : u.getReg .x11 = BitVec.ofNat 64 (child l i true)
  regs : RegsPreserved ChosenChildWrites s u
  mem : u.mem = s.mem

theorem wide_node (l : ℕ) : width l ≤ 2203 := by
  unfold width
  split
  · rename_i h
    have b : 2^(l+1) ≤ 2^11 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rfl

theorem child_indices {s : MachineState} {l i : ℕ} (h : MergeIndexIn s l i) :
    ∃ u n k, Steps signImage s n k u ∧ n ≤ 6 ∧ k ≤ 9 ∧ ChosenChildren s u l i := by
  let t := chooseChildRun.res.toState s
  have ht : Steps signImage s 2 2 t := symRun_sound chooseChildRun chooseChild_at s h.pc (by trivial)
  have hl := h.levelBound
  have pc : t.pc = if l < 10 then 0x5d6c else 0x5d74 := by
    simp only [t,Result.toState,SymState.toState_pc,chooseChildRun.res,E.eval,CmpOp.eval,h.level,h.cutoff,
      BitVec.ult,decide_eq_true_eq,BitVec.toNat_ofNat,show (10#64).toNat = 10 from rfl,Nat.mod_eq_of_lt (by omega : l+1<2^64)]
    by_cases pref : l < 10
    · rw [if_neg (by omega),if_pos pref]
      rfl
    · rw [if_pos (by omega),if_neg pref]
      rfl
  have tregs : RegsPreserved [.x10] s t := SymState.regsPreserved rfl _ _
  have left : t.getReg .x10 = BitVec.ofNat 64 (child l i false) := by
    change s.getReg .x14 <<< ((s.getReg .x15).toNat%64) = _
    rw [h.index,h.shift,coordinate_left h.indexBound]
    by_cases pref : l < 10
    · rw [if_pos pref,if_pos pref,show (1:Word).toNat%64=1 by rfl,BitVec.shiftLeft_eq_mul_twoPow]
      change BitVec.ofNat 64 i * BitVec.ofNat 64 2 = _
      rw [← BitVec.ofNat_mul,Nat.mul_comm]
    · rw [if_neg pref,if_neg pref]
      rw [show (0:Word).toNat%64 = 0 from rfl,BitVec.shiftLeft_zero]
  by_cases pref : l < 10
  · let u := prefixChildRun.res.toState t
    have hu : Steps signImage t 2 2 u := symRun_sound prefixChildRun prefixChild_at t (pc.trans (if_pos pref)) (by trivial)
    have r : RegsPreserved [.x11] t u := SymState.regsPreserved rfl _ _
    refine ⟨u,4,4,ht.trans hu,by decide,by decide,rfl,left,?_,tregs.trans r (by decide) (by decide),rfl⟩
    change t.getReg .x10+1#64 = _
    rw [left,coordinate_left h.indexBound,coordinate_right,if_pos pref,if_pos pref]
    exact bv_ofNat_add _ _
  · have p : t.pc = 0x5d74 := pc.trans (if_neg pref)
    let a := Routing.halfAddr (Routing.Caller.tab .signer) l
    let w := (t.setReg .x11 ((t.getHalfword a).zeroExtend 64)).setPC 0x5d78
    let u := seamChildRun.res.toState w
    have tr : t.getReg .x16 = a+22#64 := h.seamPtr
    have ad : t.getReg .x16+18446744073709551594#64 = a := by rw [tr,add_assoc];exact add_zero _
    have va : accessValid a 2 = true := half_valid (tab:=Routing.Caller.tab .signer) (k:=49) (i:=l) (by decide) (by decide) hl
    have hf : fetch signImage t = some (.base (.LHU .x11 .x16 4074#12)) := by
      unfold fetch
      rw [p]
      rfl
    have ord : ordinaryStep t (.base (.LHU .x11 .x16 4074#12)) = some w := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,show signExtend12 (4074#12) = 18446744073709551594#64 from rfl,
        ad,va,execInstrBr,w,p]
    have hw : Steps signImage t 1 1 w := Steps.step hf ord (Steps.refl _)
    have hu : Steps signImage w 3 6 u := symRun_sound seamChildRun seamChild_at w rfl (by trivial)
    have data : (t.getHalfword a).toNat = X l := h.seam _ (by omega) hl
    have r0 : RegsPreserved [.x11] t w := by
      intro q hq
      dsimp only [w]
      rw [MachineState.getReg_setPC]
      exact setReg_regsPreserved (by decide : .x11 ∈ ([.x11] : List Reg)) t _ q hq
    have r : RegsPreserved [.x11,.x12] w u := SymState.regsPreserved rfl _ _
    refine ⟨u,6,9,(ht.trans hw).trans hu,le_rfl,le_rfl,rfl,left,?_,
      tregs.trans (r0.trans (c:=[.x11,.x12]) r (by decide) (by decide)) (by decide) (by decide),rfl⟩
    have ix : w.getReg .x14 = BitVec.ofNat 64 i := (r0 _ (by decide)).trans h.index
    have wide : w.getReg .x20 = 4096#64 := (r0 _ (by decide)).trans h.wide
    have b := h.indexBound.trans_le (wide_node l)
    have c : X l < 2203 := by unfold X;rw [if_neg pref];exact Nat.mod_lt _ (by decide)
    have y : (w.getReg .x11).toNat = X l := by
      dsimp only [w]
      rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide),BitVec.toNat_setWidth,data,
        Nat.mod_eq_of_lt (by omega)]
    have m : BitVec.signExtend 64 (wordResult WordOp.add (BitVec.truncate 32 4096#64)
        (BitVec.truncate 32 18446744073709549723#64)) = 2203#64 := rfl
    simp only [u,Result.toState,SymState.toState_getReg,seamChildRun.res,RegFile.get,E.eval,BinOp.eval,ix,wide,m,
      coordinate_right,if_neg pref]
    rw [BitVec.toNat_eq,rv64_remu_toNat _ _ (by decide),BitVec.toNat_add,y,
      show (2203#64).toNat = 2203 from rfl,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_access slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def AwayWalk (fp q : Word) : Prop := q.toNat < fp.toNat-496 ∨ fp.toNat-352 ≤ q.toNat

theorem idle_walk {fp q : Word} (sp : Room fp) (outside : AwayWalk fp q) :
    outsideFrame (ringStack fp) q := by
  intro n hn hn'
  intro eq
  have r : RingWalk.FrameOK (ringStack fp) := by
    have a : (ringStack fp).toNat = fp.toNat-352 := slot_nat sp.toRoom (by decide)
    unfold RingWalk.FrameOK
    rw [a]
    have lo := sp.ringLow
    have hi := sp.high
    have al := sp.aligned
    unfold MEMORY_BYTES
    omega
  unfold AwayWalk at outside
  rw [eq,RingWalk.back_nat r _ hn' hn,ringStack,slot_nat sp.toRoom (by decide)] at outside
  have := sp.ringLow
  omega

theorem walk_slot {fp : Word} {d : ℕ} (r : Room fp) (lo : 24 ≤ d) (hi : d ≤ 352) (al : d%8=0) :
    accessible (back fp d) ∧ freeNode (ringStack fp) (back fp d) := by
  have limb (k : ℕ) (hk : k < 3) : back fp d + BitVec.ofNat 64 (8*k) = back fp (d-8*k) :=
    slot_add (by omega) (by omega)
  have addr (k : ℕ) (hk : k < 3) : accessValid (back fp (d-8*k)) 8 = true :=
    slot_access r.toRoom (by omega) (by omega) (by omega)
  have idle (k : ℕ) (hk : k < 3) : outsideFrame (ringStack fp) (back fp (d-8*k)) := by
    apply idle_walk r
    right
    rw [slot_nat r.toRoom (by omega)]
    omega
  refine ⟨⟨addr 0 (by decide),?_,?_⟩,idle 0 (by decide),?_,?_⟩
  · rw [limb 1 (by decide)];exact addr 1 (by decide)
  · rw [limb 2 (by decide)];exact addr 2 (by decide)
  · rw [limb 1 (by decide)];exact idle 1 (by decide)
  · rw [limb 2 (by decide)];exact idle 2 (by decide)

structure WalkInput (s : MachineState) (d : Site) (i last : ℕ) (fp : Word) (src dst : ℕ) (x : Node) : Prop where
  pc : s.pc = 0x6c30
  stack : s.getReg .x2 = ringStack fp
  pos : (s.getMem (posAddr .signer)).toNat = d.pos.val
  level : (s.getReg .x11).toNat = d.layer
  index : (s.getReg .x12).toNat = d.idx
  op : (s.getReg .x13).toNat = d.op
  start : (s.getReg .x14).toNat = i
  stop : (s.getReg .x15).toNat = last
  fromReg : s.getReg .x16 = back fp src
  toReg : s.getReg .x10 = back fp dst
  input : NodeAt s (back fp src) x

structure WalkReturn (s u : MachineState) (fp : Word) (src dst : ℕ) (x : Node) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  regs : RegsPreserved RingWalk.clobbers s u
  value : NodeAt u (back fp dst) x
  mem : ∀ q : Word, AwayWalk fp q → untouched q (back fp src) → untouched q (back fp dst) →
    u.getMem q = s.getMem q

theorem local_walk {s : MachineState} {d : Site} {i n src dst : ℕ} {fp : Word} {x : Node}
    (r : Room fp) (hd : d.Valid) (hn : i+n ≤ 6)
    (hs : 24 ≤ src ∧ src ≤ 352 ∧ src%8=0) (ht : 24 ≤ dst ∧ dst ≤ 352 ∧ dst%8=0)
    (h : WalkInput s d i (i+n) fp src dst x) :
    Within signImage s (walk ask d n i x) (43+191*n)
      (fun u y => WalkReturn s u fp src dst y) := by
  have ss := walk_slot r hs.1 hs.2.1 hs.2.2
  have ds := walk_slot r ht.1 ht.2.1 ht.2.2
  have low := r.ringLow
  have high := r.high
  have al := r.aligned
  have p : (posAddr .signer).toNat = 12710128 := rfl
  have rs : (ringStack fp).toNat = fp.toNat-352 := slot_nat r.toRoom (by decide)
  have sn : RingWalk.FrameOK (ringStack fp) := by unfold RingWalk.FrameOK MEMORY_BYTES;rw [rs];omega
  have srcReg : s.getReg (nodeReg .signer) = back fp src := h.fromReg
  have clean : untouched (posAddr .signer) (back fp src) := by
    unfold untouched
    rw [slot_add (k:=8) (by omega) (by omega),slot_add (k:=16) (by omega) (by omega)]
    refine ⟨?_,?_,?_⟩ <;> rw [ne_eq,BitVec.toNat_eq,p,slot_nat r.toRoom (by omega)] <;> omega
  have call : RingWalk.Call .signer s d i (i+n) x :=
    ⟨⟨h.level,h.index,h.op,h.start,h.stop,h.pos,by rw [srcReg];exact ss.1,by rw [srcReg];exact h.input⟩,
      h.pc,by rw [h.toReg];exact ds.1,by rw [h.stack];exact sn,by rw [h.stack,srcReg];exact ss.2,
      by rw [h.stack];exact idle_walk r (Or.inl (by omega)),by rw [srcReg];exact clean⟩
  refine (RingWalk.run .signer s d i (i+n) n x hd call hn rfl).conseq (by omega) ?_
  intro u y cost z _
  refine ⟨⟨z.1.pc,z.1.regs,by rw [← h.toReg];exact z.1.output,?_⟩,?_⟩
  · intro q hv hx hy
    exact z.1.mem q (by rw [h.stack];exact idle_walk r hv) (by rw [srcReg];exact hx) (by rw [h.toReg];exact hy)
  · have e := z.2.2.2
    split_ifs at e <;> omega

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def writeNode (s : MachineState) (p : Word) (z : Triple) (q : Word) : Word :=
  if q = p+16#64 then z.high else if q = p+8#64 then z.middle else if q = p then z.low else s.getMem q

theorem written_node {s u : MachineState} {p : Word} {z : Triple} {x : Node}
    (h : ∀ q, u.getMem q = writeNode s p z q) (v : z.Holds x) :
    NodeAt u p x := by
  have a : p ≠ p+8#64 := by intro e;have e' := congrArg (fun q : Word => q-p) e;simp at e'
  have b : p ≠ p+16#64 := by intro e;have e' := congrArg (fun q : Word => q-p) e;simp at e'
  have c : p+8#64 ≠ p+16#64 := by intro e;have e' := congrArg (fun q : Word => q-p) e;simp at e'
  rw [NodeAt,h,h,h,writeNode,writeNode,writeNode,if_neg b,if_neg a,if_pos rfl,if_neg c,if_pos rfl,if_pos rfl]
  exact v

theorem written_clear {s u : MachineState} {p q : Word} {z : Triple}
    (h : ∀ q, u.getMem q = writeNode s p z q) (hq : untouched q p) :
    u.getMem q = s.getMem q := by
  rw [h,writeNode,if_neg hq.2.2,if_neg hq.2.1,if_neg hq.1]

theorem move_node {s u : MachineState} {p : Word} {x : Node}
    (eq : ∀ q, q=p ∨ q=p+8#64 ∨ q=p+16#64 → u.getMem q = s.getMem q) (h : NodeAt s p x) :
    NodeAt u p x := by
  rw [NodeAt,eq _ (Or.inl rfl),eq _ (Or.inr (Or.inl rfl)),eq _ (Or.inr (Or.inr rfl))]
  exact h

theorem aligned_away {fp q : Word} {d : ℕ} (room : Room fp)
    (lo : 24 ≤ d) (hi : d ≤ 352) (h : q.toNat < fp.toNat-d ∨ fp.toNat-(d-16) < q.toNat) :
    untouched q (back fp d) := by
  unfold untouched
  rw [LowerLeaf.slot_add (k:=8) (by omega) (by omega),LowerLeaf.slot_add (k:=16) (by omega) (by omega)]
  refine ⟨?_,?_,?_⟩ <;> rw [ne_eq,BitVec.toNat_eq,LowerLeaf.slot_nat room.toRoom (by omega)] <;> omega

def valueRegs (s : MachineState) : Triple := ⟨s.getReg .x10,s.getReg .x11,s.getReg .x12⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 15 instructions, 15 ordinary cycles. -/
def inspectMergeCode : List (BitVec 32) := [
  0x00351613#32, 0x00551513#32, 0x40c50533#32, 0x00ac0533#32, 0x00053603#32,
  0x00853283#32, 0x01053503#32, 0x00359393#32, 0x00559593#32, 0x407585b3#32,
  0x00bc05b3#32, 0x0f0bb383#32, 0x0005be03#32, 0x0085be83#32, 0x0105b583#32]

shrincs_block inspectMergeRun := symRun {noAlias := true} inspectMergeCode 0x5d84#64 15

theorem inspectMerge_at : CodeAt signImage 0x5d84#64 inspectMergeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 33 instructions, 33 ordinary cycles. -/
def emitMergeCode : List (BitVec 32) := [
  0x02039f13#32, 0x00d8efb3#32, 0x01efef33#32, 0x040f0f13#32, 0xf3e43c23#32,
  0x0203d393#32, 0x00861f13#32, 0x01e3e3b3#32, 0xf4743023#32, 0x03865613#32,
  0x00829393#32, 0x00c3e633#32, 0xf4c43423#32, 0x0382d613#32, 0x00851513#32,
  0x00c56533#32, 0x009e1613#32, 0x00a66533#32, 0xf4a43823#32, 0x037e5513#32,
  0x009e9613#32, 0x00a66533#32, 0xf4a43c23#32, 0x037ed513#32, 0x00959593#32,
  0x00a5e533#32, 0xf6a43023#32, 0xf6043423#32, 0xf6043823#32, 0xf3840513#32,
  0x04000593#32, 0xf7840613#32, 0x00000293#32]

shrincs_block emitMergeRun := symRun {noAlias := true} emitMergeCode 0x5dc0#64 33

theorem emitMerge_at : CodeAt signImage 0x5dc0#64 emitMergeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def mergeHeader (p : Word) (l i : ℕ) : Word :=
  ((p <<< 32) ||| (BitVec.ofNat 64 (256*l) ||| BitVec.ofNat 64 (16384*i)))+64#64

theorem merge_header {r : Route} {l i : ℕ} (hl : l < 49) (hi : i < 2203) (p : Word)
    (h : p.toNat = r.pos.val) : HeaderOK (mergeHeader p l i) (merge r l i) := by
  have a : ((BitVec.ofNat 64 (256*l)) ||| BitVec.ofNat 64 (16384*i)).toNat = 256*l+16384*i := by
    rw [show BitVec.ofNat 64 (16384*i) = BitVec.ofNat 64 i <<< (14:ℕ) by
      rw [BitVec.shiftLeft_eq_mul_twoPow];change _ = BitVec.ofNat 64 i * BitVec.ofNat 64 16384
      rw [← BitVec.ofNat_mul,Nat.mul_comm],
      concatenate _ _ 14 50 rfl (by rw [BitVec.toNat_ofNat];omega),BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 256*l < 2^64),Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : i < 2^50)]
    omega
  unfold mergeHeader HeaderOK merge siteTag
  dsimp only
  rw [BitVec.toNat_add,BitVec.or_comm,concatenate _ _ 32 32 rfl (by rw [a];omega),a,h,
    show (64#64).toNat = 64 from rfl]
  omega

theorem ring_offset (i : ℕ) :
    (BitVec.ofNat 64 i <<< ((5#64).toNat%64)) - (BitVec.ofNat 64 i <<< ((3#64).toNat%64)) =
      BitVec.ofNat 64 (24*i) := by
  rw [show (3#64).toNat%64 = 3 from rfl,LowerLeaf.digit_index]
  exact LowerLeaf.end_encoding i

structure MergeLoadIn (s : MachineState) (r : Route) (l i : ℕ) (fp : Word) (side : Bool) (left right : Node) : Prop where
  pc : s.pc = 0x5d84
  frame : s.getReg .x8 = fp
  lp : s.getReg .x10 = BitVec.ofNat 64 (child l i false)
  rp : s.getReg .x11 = BitVec.ofNat 64 (child l i true)
  row : s.getReg .x24 = cellsBase side
  posReg : s.getReg .x23 = 0xc1f000
  pos : (s.getMem (posAddr .signer)).toNat = r.pos.val
  indexWord : s.getReg .x13 = BitVec.ofNat 64 (16384*i)
  layerWord : s.getReg .x17 = BitVec.ofNat 64 (256*l)
  left : NodeAt s (ringAt side (child l i false)) left
  right : NodeAt s (ringAt side (child l i true)) right

def mergeLeft (s : MachineState) : Triple := ⟨s.getReg .x12,s.getReg .x5,s.getReg .x10⟩
def mergeRight (s : MachineState) : Triple := ⟨s.getReg .x28,s.getReg .x29,s.getReg .x11⟩

def MergeLoadWrites : List Reg := [.x5,.x7,.x10,.x11,.x12,.x28,.x29]

structure MergeLoaded (s u : MachineState) (r : Route) (l i : ℕ) (fp : Word) (left right : Node) : Prop where
  pc : u.pc = 0x5dc0
  frame : u.getReg .x8 = fp
  pos : (u.getReg .x7).toNat = r.pos.val
  indexWord : u.getReg .x13 = BitVec.ofNat 64 (16384*i)
  layerWord : u.getReg .x17 = BitVec.ofNat 64 (256*l)
  left : (mergeLeft u).Holds left
  right : (mergeRight u).Holds right
  regs : RegsPreserved MergeLoadWrites s u
  mem : u.mem = s.mem

theorem merge_load {s : MachineState} {r : Route} {l i : ℕ} {fp : Word} {side : Bool} {x y : Node}
    (hi : i < width l) (h : MergeLoadIn s r l i fp side x y) :
    ∃ u, Steps signImage s 15 15 u ∧ MergeLoaded s u r l i fp x y := by
  let u := inspectMergeRun.res.toState s
  have la : cellsBase side+BitVec.ofNat 64 (24*child l i false) = ringAt side (child l i false) := rfl
  have ra : cellsBase side+BitVec.ofNat 64 (24*child l i true) = ringAt side (child l i true) := rfl
  have lv (b : Bool) (d : ℕ) (hd : d < 3) : accessValid (ringAt side (child l i b)+BitVec.ofNat 64 (8*d)) 8 = true := by
    have hb := (child_lt hi b).trans_le (wide_node (l+1))
    apply accessValid_of_nat <;> rw [ring_nat hb hd] <;> (try unfold MEMORY_BYTES) <;>
      cases side <;> simp only [cellsBase,Bool.false_eq_true,if_false,if_true,
        show (12747680:Word).toNat = 12747680 from rfl,
        show (12800552:Word).toNat = 12800552 from rfl] <;> omega
  have l0 (b : Bool) : accessValid (ringAt side (child l i b)) 8 = true := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using lv b 0 (by decide)
  have ob : inspectMergeRun.res.obligs s := by
    simp only [Result.obligs,inspectMergeRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.lp,h.rp,h.row,h.posReg,
      ring_offset,la,ra,show (0#64) = (0:Word) from rfl,add_zero]
    exact ⟨lv true 2 (by decide),lv true 1 (by decide),l0 true,by decide,lv false 2 (by decide),lv false 1 (by decide),l0 false⟩
  have hs : Steps signImage s 15 15 u := symRun_sound inspectMergeRun inspectMerge_at s h.pc ob
  have pos : (u.getReg .x7).toNat = r.pos.val := by rw [show u.getReg .x7 = s.getMem (s.getReg .x23+240#64) from rfl,h.posReg];exact h.pos
  refine ⟨u,hs,rfl,h.frame,pos,h.indexWord,h.layerWord,?_,?_,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [mergeLeft,u,Result.toState,SymState.toState_getReg,inspectMergeRun.res,RegFile.get,E.eval,BinOp.eval,
      h.lp,h.row,ring_offset,la,show (0#64) = (0:Word) from rfl,add_zero]
    exact h.left
  · simp only [mergeRight,u,Result.toState,SymState.toState_getReg,inspectMergeRun.res,RegFile.get,E.eval,BinOp.eval,
      h.rp,h.row,ring_offset,ra,show (0#64) = (0:Word) from rfl,add_zero]
    exact h.right

def mergePacket (s : MachineState) (l i : ℕ) :=
  FtsVerify.payload (mergeHeader (s.getReg .x7) l i) (s.getReg .x7) (mergeLeft s) (mergeRight s)

def mergeEmitted (s : MachineState) := emitMergeRun.res.toState s

def MergeEmitWrites : List Reg := [.x5,.x7,.x10,.x11,.x12,.x30,.x31]

theorem merge_emit {s u : MachineState} {r : Route} {l i : ℕ} {fp : Word} {x y : Node}
    (room : Room fp) (h : MergeLoaded s u r l i fp x y) :
    Steps signImage u 33 33 (mergeEmitted u) ∧
      (mergeEmitted u).getReg .x10 = back fp 200 ∧ (mergeEmitted u).getReg .x11 = 64 ∧
      (mergeEmitted u).getReg .x12 = back fp 136 ∧ (mergeEmitted u).getReg .x5 = 0 ∧
      RegsPreserved MergeEmitWrites u (mergeEmitted u) ∧
      ∀ q, (mergeEmitted u).getMem q = storeBlock u (back fp 200) (mergePacket u l i) q := by
  have ob : emitMergeRun.res.obligs u := by
    simp only [Result.obligs,emitMergeRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
    exact ⟨
LowerLeaf.slot_access room.toRoom (d:=144) (by decide) (by decide) (by decide),
LowerLeaf.slot_access room.toRoom (d:=152) (by decide) (by decide) (by decide),
LowerLeaf.slot_access room.toRoom (d:=160) (by decide) (by decide) (by decide),
LowerLeaf.slot_access room.toRoom (d:=168) (by decide) (by decide) (by decide),
LowerLeaf.slot_access room.toRoom (d:=176) (by decide) (by decide) (by decide),
LowerLeaf.slot_access room.toRoom (d:=184) (by decide) (by decide) (by decide),
LowerLeaf.slot_access room.toRoom (d:=192) (by decide) (by decide) (by decide),
LowerLeaf.slot_access room.toRoom (d:=200) (by decide) (by decide) (by decide)⟩
  refine ⟨symRun_sound emitMergeRun emitMerge_at u h.pc ob,?_,rfl,?_,rfl,SymState.regsPreserved rfl _ _,?_⟩
  · change u.getReg .x8+18446744073709551416#64 = _
    rw [h.frame]
    rfl
  · change u.getReg .x8+18446744073709551480#64 = _
    rw [h.frame]
    rfl
  · intro q
    rw [mergeEmitted,Result.toState,SymState.toState_getMem]
    simp only [emitMergeRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.frame,h.indexWord,h.layerWord,mergePacket,
      mergeHeader,payload,blend,blend9,mergeLeft,mergeRight,storeBlock,back,add_assoc,
      show (32#64).toNat%64 = 32 from rfl,show (8#64).toNat%64 = 8 from rfl,
      show (9#64).toNat%64 = 9 from rfl,show (55#64).toNat%64 = 55 from rfl,show (56#64).toNat%64 = 56 from rfl]
    have tag := BitVec.or_comm (BitVec.ofNat 64 (256*l) ||| BitVec.ofNat 64 (16384*i)) (u.getReg .x7 <<< (32:ℕ))
    rw [tag,BitVec.or_comm (u.getReg .x28 <<< (9:ℕ)) (_ ||| _)]
    simp only [
      show BitVec.ofNat 64 (2^64-200)+56#64 = 18446744073709551472#64 from rfl,
      show BitVec.ofNat 64 (2^64-200)+48#64 = 18446744073709551464#64 from rfl,
      show BitVec.ofNat 64 (2^64-200)+40#64 = 18446744073709551456#64 from rfl,
      show BitVec.ofNat 64 (2^64-200)+32#64 = 18446744073709551448#64 from rfl,
      show BitVec.ofNat 64 (2^64-200)+24#64 = 18446744073709551440#64 from rfl,
      show BitVec.ofNat 64 (2^64-200)+16#64 = 18446744073709551432#64 from rfl,
      show BitVec.ofNat 64 (2^64-200)+8#64 = 18446744073709551424#64 from rfl,
      show BitVec.ofNat 64 (2^64-200)+0#64 = 18446744073709551416#64 from rfl,
      show (0:Word) = 0#64 from rfl]

structure MergeReplied (s u : MachineState) (fp : Word) (ans : Answer) : Prop where
  pc : u.pc = 0x5e48
  value : AnswerAt u (back fp 136) ans
  regs : RegsPreserved (MergeLoadWrites++MergeEmitWrites) s u
  mem : ∀ q : Word, q.toNat < fp.toNat-200 ∨ fp.toNat-104 ≤ q.toNat → u.getMem q = s.getMem q

theorem merge_hash {s : MachineState} {r : Route} {l i : ℕ} {fp : Word} {side : Bool} {x y : Node}
    (room : Room fp) (hl : l < 49) (hi : i < width l) (h : MergeLoadIn s r l i fp side x y) :
    Within signImage s (ask (wire (merge r l i) x y)) 178 (fun u a => MergeReplied s u fp a) := by
  obtain ⟨u,hu,view⟩ := merge_load hi h
  obtain ⟨hv,src,n,dst,sys,regs,mem⟩ := merge_emit room view
  have hc : fetch signImage (mergeEmitted u) = some (.base .ECALL) := by
    unfold fetch
    rw [show (mergeEmitted u).pc = 0x5e44 from rfl]
    rfl
  have A : (back fp 200).toNat = fp.toNat-200 := LowerLeaf.slot_nat room.toRoom (by decide)
  have B : (back fp 136).toNat = fp.toNat-136 := LowerLeaf.slot_nat room.toRoom (by decide)
  have lo := room.ringLow
  have hi' := room.high
  have al := room.aligned
  have ismall := hi.trans_le (wide_node l)
  have pkt : S2795.Wire.packWords 8 (mergePacket u l i) = wire (merge r l i) x y :=
    payload_correct _ _ _ _ _ _ _ (typed_site (r:=r) (l:=l) (i:=i) (op:=0) (by omega) ismall (by decide))
      rfl (merge_header hl ismall _ view.pos) view.pos view.left view.right
  have run := hash_call hc sys src n dst (by rw [A];unfold MEMORY_BYTES;omega)
    (by rw [B];unfold MEMORY_BYTES;omega) (by rw [A];omega) (by rw [B];omega) mem
  rw [pkt] at run
  refine (Within.prefix_steps (hu.trans hv) run (e:=48) le_rfl le_rfl).weaken le_rfl ?_
  intro w a hw
  have stable := view.regs.trans (c:=MergeLoadWrites++MergeEmitWrites) regs
    (fun q hq => List.mem_append_left _ hq) (fun q hq => List.mem_append_right _ hq)
  refine ⟨hw.pc.trans rfl,hw.words,fun q hr => (hw.regs q).trans (stable q hr),?_⟩
  intro q hq
  exact (hw.memory q (by unfold WordRange;rw [B];omega)).trans
    ((packet_clear (by rw [A];omega) mem (by unfold WordRange;rw [A];omega)).trans (congrFun view.mem q))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 27 instructions, 27 ordinary cycles. -/
def bottomEmitCode : List (BitVec 32) := [
  0x0f0d3503#32, 0x02051593#32, 0x00bb05b3#32, 0xee043603#32, 0xee843683#32,
  0xef043703#32, 0xf2b43c23#32, 0x02055513#32, 0x00861593#32, 0x00a5e533#32,
  0xf4a43023#32, 0x03865613#32, 0x00869513#32, 0x00c56533#32, 0xf4a43423#32,
  0x0386d693#32, 0x00871713#32, 0x00d766b3#32, 0xf4d43823#32, 0xf4043c23#32,
  0xf6043023#32, 0xf6043423#32, 0xf6043823#32, 0xf3840513#32, 0x04000593#32,
  0xf7840613#32, 0x00000293#32]

shrincs_block bottomEmitRun := symRun {noAlias := true} bottomEmitCode 0x59c4#64 27

theorem bottomEmit_at : CodeAt signImage 0x59c4#64 bottomEmitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 26 instructions, 32 ordinary cycles. -/
def bottomReadCode : List (BitVec 32) := [
  0xf8843503#32, 0xf7843583#32, 0xf8043603#32, 0xf9043683#32, 0x03b57533#32,
  0x00751513#32, 0x03965713#32, 0x00e56533#32, 0x0016d713#32, 0x00e50533#32,
  0x03f69693#32, 0x43f6d693#32, 0x0446f693#32, 0x00d50533#32, 0x03b57533#32,
  0x01567633#32, 0x03951693#32, 0x00c6e633#32, 0x00755513#32, 0xfeb4b823#32,
  0xfec4bc23#32, 0x00a4b023#32, 0x00190913#32, 0x01848493#32, 0x017b0b33#32,
  0x0b890663#32]

shrincs_block bottomReadRun := symRun {noAlias := true} bottomReadCode 0x5a34#64 26

theorem bottomRead_at : CodeAt signImage 0x5a34#64 bottomReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def bottomSource (fp : Word) := back fp 288
def bottomQuery (fp : Word) := back fp 200
def bottomAnswer (fp : Word) := back fp 136
def bottomHead (i : ℕ) : Word := BitVec.ofNat 64 (201339200+16384*i)

structure BottomInput (s : MachineState) (r : Route) (fp : Word) (i : ℕ) (x : Node) : Prop where
  pc : s.pc = 0x59c4
  frame : s.getReg .x8 = fp
  sp : s.getReg .x2 = ringStack fp
  posReg : s.getReg .x26 = 0xc1f000
  pos : (s.getMem (posAddr .signer)).toNat = r.pos.val
  head : s.getReg .x22 = bottomHead i
  input : NodeAt s (bottomSource fp) x

def bottomPacket (s : MachineState) (fp : Word) (i : ℕ) :=
  FtsVerify.payload (bottomHead i+(s.getMem (posAddr .signer) <<< 32))
    (s.getMem (posAddr .signer)) (FtsVerify.loadNode s (bottomSource fp)) zeroNode

def emitted (s : MachineState) := bottomEmitRun.res.toState s

def BottomHashWrites : List Reg := [.x5,.x10,.x11,.x12,.x13,.x14]

structure BottomReplied (s u : MachineState) (fp : Word) (a : Answer) : Prop where
  pc : u.pc = 0x5a34
  value : AnswerAt u (bottomAnswer fp) a
  regs : RegsPreserved BottomHashWrites s u
  mem : ∀ q : Word, q.toNat < fp.toNat-200 ∨ fp.toNat-104 ≤ q.toNat → u.getMem q = s.getMem q

theorem bottom_emit {s : MachineState} {r : Route} {fp : Word} {i : ℕ} {x : Node}
    (r' : Room fp) (h : BottomInput s r fp i x) :
    Steps signImage s 27 27 (emitted s) ∧
    RegsPreserved BottomHashWrites s (emitted s) ∧
    (emitted s).getReg .x10 = bottomQuery fp ∧ (emitted s).getReg .x11 = 64 ∧
    (emitted s).getReg .x12 = bottomAnswer fp ∧ (emitted s).getReg .x5 = 0 ∧
    ∀ q, (emitted s).getMem q = storeBlock s (bottomQuery fp) (bottomPacket s fp i) q := by
  have ob : bottomEmitRun.res.obligs s := by
    simp only [Result.obligs,bottomEmitRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame,h.posReg]
    exact ⟨
LowerLeaf.slot_access r'.toRoom (d:=144) (by decide) (by decide) (by decide),
LowerLeaf.slot_access r'.toRoom (d:=152) (by decide) (by decide) (by decide),
LowerLeaf.slot_access r'.toRoom (d:=160) (by decide) (by decide) (by decide),
LowerLeaf.slot_access r'.toRoom (d:=168) (by decide) (by decide) (by decide),
LowerLeaf.slot_access r'.toRoom (d:=176) (by decide) (by decide) (by decide),
LowerLeaf.slot_access r'.toRoom (d:=184) (by decide) (by decide) (by decide),
LowerLeaf.slot_access r'.toRoom (d:=192) (by decide) (by decide) (by decide),
LowerLeaf.slot_access r'.toRoom (d:=200) (by decide) (by decide) (by decide),
LowerLeaf.slot_access r'.toRoom (d:=272) (by decide) (by decide) (by decide),
LowerLeaf.slot_access r'.toRoom (d:=280) (by decide) (by decide) (by decide),
LowerLeaf.slot_access r'.toRoom (d:=288) (by decide) (by decide) (by decide),by decide⟩
  refine ⟨symRun_sound bottomEmitRun bottomEmit_at s h.pc ob,SymState.regsPreserved rfl _ _,?_,rfl,?_,rfl,?_⟩
  · change s.getReg .x8+18446744073709551416#64 = _
    rw [h.frame]
    rfl
  · change s.getReg .x8+18446744073709551480#64 = _
    rw [h.frame]
    rfl
  · intro q
    dsimp only [emitted]
    rw [Result.toState,SymState.toState_getMem]
    simp only [bottomEmitRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.frame,h.posReg,h.head,bottomQuery,bottomPacket,
      FtsVerify.payload,FtsVerify.loadNode,zeroNode,blend,blend9,storeBlock,bottomSource,back,add_assoc,
      show (12709888:Word)+240#64 = posAddr .signer from rfl,
      show (0:Word) <<< (9:ℕ) = 0 from rfl,show (0:Word) >>> (55:ℕ) = 0 from rfl,
      BitVec.zero_or,BitVec.or_zero,show (32#64).toNat%64 = 32 from rfl,show (8#64).toNat%64 = 8 from rfl]
    rw [BitVec.or_comm (s.getMem (fp+18446744073709551328#64) <<< 8)]
    simp only [show (0:Word) = 0#64 from rfl,BitVec.zero_or,BitVec.or_zero,
      show BitVec.ofNat 64 (2^64-200)+0#64 = 18446744073709551416#64 from rfl,
      show BitVec.ofNat 64 (2^64-200)+8#64 = 18446744073709551424#64 from rfl,
      show BitVec.ofNat 64 (2^64-200)+16#64 = 18446744073709551432#64 from rfl,
      show BitVec.ofNat 64 (2^64-200)+24#64 = 18446744073709551440#64 from rfl,
      show BitVec.ofNat 64 (2^64-200)+32#64 = 18446744073709551448#64 from rfl,
      show BitVec.ofNat 64 (2^64-200)+40#64 = 18446744073709551456#64 from rfl,
      show BitVec.ofNat 64 (2^64-200)+48#64 = 18446744073709551464#64 from rfl,
      show BitVec.ofNat 64 (2^64-200)+56#64 = 18446744073709551472#64 from rfl,
      show BitVec.ofNat 64 (2^64-288) = 18446744073709551328#64 from rfl,
      show (56#64).toNat%64 = 56 from rfl,
      show BitVec.ofNat 64 (2^64-288)+8#64 = 18446744073709551336#64 from rfl,
      show BitVec.ofNat 64 (2^64-288)+16#64 = 18446744073709551344#64 from rfl]
    rfl

theorem bottom_hash {s : MachineState} {r : Route} {fp : Word} {i : ℕ} {x : Node}
    (room : Room fp) (hi : i < 2203) (h : BottomInput s r fp i x) :
    Within signImage s (ask (wire (bottom r i) x 0)) 157 (fun u a => BottomReplied s u fp a) := by
  obtain ⟨hstep,regs,src,num,dst,sys,mem⟩ := bottom_emit room h
  have a : (bottomQuery fp).toNat = fp.toNat-200 := slot_nat room.toRoom (by decide)
  have b : (bottomAnswer fp).toNat = fp.toNat-136 := slot_nat room.toRoom (by decide)
  have hi' := room.high
  have lo := room.ringLow
  have al := room.aligned
  have tty : fetch signImage (emitted s) = some (.base .ECALL) := by
    unfold fetch
    rw [show (emitted s).pc = 0x5a30 from rfl]
    rfl
  have tag : HeaderOK (bottomHead i+(s.getMem (posAddr .signer) <<< 32)) (bottom r i) := by
    have q := packet_header (r:=r) (l:=49) (i:=i) (op:=3) (by decide) hi (by decide) _ h.pos
    unfold bottomHead
    rw [show 64+256*49+16384*i+67108864*3 = 201339200+16384*i by omega] at q
    exact q
  have pkt : S2795.Wire.packWords 8 (bottomPacket s fp i) = wire (bottom r i) x 0 :=
    payload_correct _ _ _ _ _ _ _ (typed_site (r:=r) (l:=49) (i:=i) (op:=3) (by decide) hi (by decide))
      rfl tag h.pos h.input empty_node
  have run := hash_call tty sys src num dst (by rw [a];unfold MEMORY_BYTES;omega)
    (by rw [b];unfold MEMORY_BYTES;omega) (by rw [a];omega) (by rw [b];omega) mem
  rw [pkt] at run
  refine (Within.prefix_steps hstep run (e:=27) le_rfl le_rfl).weaken le_rfl ?_
  intro u ans zu
  refine ⟨zu.pc.trans rfl,zu.words,fun rr hr => (zu.regs rr).trans (regs rr hr),?_⟩
  intro q hq
  exact (zu.memory q (by unfold WordRange;rw [b];omega)).trans
    (packet_clear (by rw [a];omega) mem (by unfold WordRange;rw [a];omega))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure BottomCursor (s : MachineState) (fp : Word) (i : ℕ) : Prop where
  frame : s.getReg .x8 = fp
  sp : s.getReg .x2 = ringStack fp
  counter : s.getReg .x18 = BitVec.ofNat 64 i
  stop : s.getReg .x24 = 2203#64
  target : s.getReg .x9 = ringAt false i+16#64
  highMask : s.getReg .x21 = 0x1ffffffffffffff
  modulus : s.getReg .x27 = 135
  step : s.getReg .x23 = 16384#64
  tag : s.getReg .x22 = bottomHead i

def BottomStoreWrites : List Reg := [.x9,.x10,.x11,.x12,.x13,.x14,.x18,.x22]

structure BottomStored (s u : MachineState) (fp : Word) (i : ℕ) (x : Node) : Prop where
  pc : u.pc = if i+1 = 2203 then 0x5b44 else 0x5a9c
  next : BottomCursor u fp (i+1)
  node : NodeAt u (ringAt false i) x
  regs : RegsPreserved BottomStoreWrites s u
  mem : ∀ q : Word, WordRange q (ringAt false i) 24 → u.getMem q = s.getMem q

theorem ring_word_next (b : Bool) (i : ℕ) : ringAt b i+24#64 = ringAt b (i+1) := by
  unfold ringAt
  rw [add_assoc]
  change cellsBase b + (BitVec.ofNat 64 (24*i)+BitVec.ofNat 64 24) = _
  rw [bv_ofNat_add,show 24*i+24=24*(i+1) by omega]

theorem bottom_store {v : MachineState} {fp : Word} {i : ℕ} {a : Answer}
    (room : Room fp) (iBound : i < 2203) (h : BottomCursor v fp i)
    (pc : v.pc = 0x5a34) (reply : AnswerAt v (bottomAnswer fp) a) :
    ∃ u, Steps signImage v 26 32 u ∧ BottomStored v u fp i (reduce chainRadix a) := by
  let u := bottomReadRun.res.toState v
  have addr := h.target
  have off0 : ringAt false i+16#64+18446744073709551600#64 = ringAt false i := by
    rw [add_assoc]
    exact add_zero _
  have off1 : ringAt false i+16#64+18446744073709551608#64 = ringAt false i+8#64 := by
    rw [add_assoc]
    rfl
  have p0 : (ringAt false i).toNat = 12747680+24*i := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero,Nat.mul_zero,
      show (cellsBase false).toNat = 12747680 from rfl] using ring_nat (b:=false) iBound (by decide : 0<3)
  have p1 : (ringAt false i+8#64).toNat = 12747680+24*i+8 := ring_nat iBound (by decide : 1<3)
  have p2 : (ringAt false i+16#64).toNat = 12747680+24*i+16 := ring_nat iBound (by decide : 2<3)
  have ob : bottomReadRun.res.obligs v := by
    simp only [Result.obligs,bottomReadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.frame,addr,off0,off1,
      show (0#64) = (0:Word) from rfl,add_zero]
    refine ⟨?_,?_,?_,LowerLeaf.slot_access room.toRoom (d:=112) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=128) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=136) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=120) (by decide) (by decide) (by decide)⟩ <;> apply accessValid_of_nat <;>
      (first | rw [p0] | rw [p1] | rw [p2]) <;> (try unfold MEMORY_BYTES) <;> omega
  have step : Steps signImage v 26 32 u := symRun_sound bottomReadRun bottomRead_at v pc ob
  have read (d : ℕ) (hd : d < 4) := reply d hd
  have q0 : v.getMem (fp+18446744073709551480#64) = a.extractLsb' 0 64 := by
    rw [show fp+18446744073709551480#64 = bottomAnswer fp from rfl]
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero,replyWord,Nat.mul_zero] using read 0 (by decide)
  have q1 : v.getMem (fp+18446744073709551488#64) = b a := by
    have e := read 1 (by decide)
    rw [bottomAnswer,slot_add (d:=136) (k:=8) (by decide) (by decide)] at e
    exact e
  have q2 : v.getMem (fp+18446744073709551496#64) = c a := by
    have e := read 2 (by decide)
    rw [bottomAnswer,slot_add (d:=136) (k:=16) (by decide) (by decide)] at e
    exact e
  have q3 : v.getMem (fp+18446744073709551504#64) = d a := by
    have e := read 3 (by decide)
    rw [bottomAnswer,slot_add (d:=136) (k:=24) (by decide) (by decide)] at e
    exact e
  have mem (q : Word) : u.getMem q =
      if q = ringAt false i+16#64 then (chainNode a).high else
      if q = ringAt false i+8#64 then (chainNode a).middle else
      if q = ringAt false i then (chainNode a).low else v.getMem q := by
    dsimp only [u]
    rw [Result.toState,SymState.toState_getMem]
    simp only [bottomReadRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.frame,h.modulus,h.highMask,addr,off0,off1,q0,q1,q2,q3,
      show (0#64) = (0:Word) from rfl,add_zero,chainNode,chainHigh,
      show (63#64).toNat%64=63 from rfl,parity]
    rw [add_right_comm _ (d a >>> ((1#64).toNat % 64))]
    rfl
  have data : NodeAt u (ringAt false i) (reduce chainRadix a) := by
    have ab : ringAt false i ≠ ringAt false i+8#64 := by rw [ne_eq,BitVec.toNat_eq,p0,p1];omega
    have ae : ringAt false i ≠ ringAt false i+16#64 := by rw [ne_eq,BitVec.toNat_eq,p0,p2];omega
    have be : ringAt false i+8#64 ≠ ringAt false i+16#64 := by rw [ne_eq,BitVec.toNat_eq,p1,p2];omega
    rw [NodeAt,mem,mem,mem,if_neg ae,if_neg ab,if_pos rfl,if_neg be,if_pos rfl,if_pos rfl]
    exact chain_node a
  have inc : v.getReg .x18+1#64 = BitVec.ofNat 64 (i+1) := by
    rw [h.counter,show 1#64 = BitVec.ofNat 64 1 from rfl,bv_ofNat_add]
  have eq : v.getReg .x18+1#64 = v.getReg .x24 ↔ i+1 = 2203 := by
    rw [inc,h.stop,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  refine ⟨u,step,?_,⟨h.frame,h.sp,inc,h.stop,?_,h.highMask,h.modulus,h.step,?_⟩,data,SymState.regsPreserved rfl _ _,?_⟩
  · simp only [u,Result.toState,SymState.toState_pc,bottomReadRun.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,eq]
    rfl
  · change v.getReg .x9+24#64 = _
    rw [addr,add_right_comm,ring_word_next]
  · change v.getReg .x22+v.getReg .x23 = _
    rw [h.tag,h.step]
    unfold bottomHead
    change BitVec.ofNat 64 (201339200+16384*i)+BitVec.ofNat 64 16384 = _
    rw [bv_ofNat_add,show 201339200+16384*i+16384 = 201339200+16384*(i+1) by omega]
  · intro q hq
    unfold WordRange at hq
    rw [p0] at hq
    rw [mem,if_neg (by rw [BitVec.toNat_eq,p2];omega),if_neg (by rw [BitVec.toNat_eq,p1];omega),
      if_neg (by rw [BitVec.toNat_eq,p0];omega)]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 5 instructions, 8 ordinary cycles. -/
def mergeSelectCode : List (BitVec 32) := [
  0xf8043503#32, 0xf8843603#32, 0xf9043583#32, 0x03a67633#32, 0xec0480e3#32]

shrincs_block mergeSelectRun := symRun {noAlias := true} mergeSelectCode 0x5e48#64 5

theorem mergeSelect_at : CodeAt signImage 0x5e48#64 mergeSelectCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 15 instructions, 18 ordinary cycles. -/
def mergeReduceChainCode : List (BitVec 32) := [
  0x03955293#32, 0x00761613#32, 0x00566633#32, 0x0015d293#32, 0x00560633#32,
  0x03f59593#32, 0x43f5d593#32, 0x0445f593#32, 0x00b605b3#32, 0x03a5f5b3#32,
  0x01557533#32, 0x03959613#32, 0x00a66533#32, 0x0075d593#32, 0xeb1ff06f#32]

shrincs_block mergeReduceChainRun := symRun {noAlias := true} mergeReduceChainCode 0x5e5c#64 15

theorem mergeReduceChain_at : CodeAt signImage 0x5e5c#64 mergeReduceChainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 17 ordinary cycles. -/
def mergeReduceRootCode : List (BitVec 32) := [
  0x03855293#32, 0x00861613#32, 0x00566633#32, 0x03a5f5b3#32, 0x00b605b3#32,
  0x03a5f5b3#32, 0x00851513#32, 0x00855513#32, 0x03859613#32, 0x00a66533#32,
  0x0085d593#32]

shrincs_block mergeReduceRootRun := symRun {noAlias := true} mergeReduceRootCode 0x5d18#64 11

theorem mergeReduceRoot_at : CodeAt signImage 0x5d18#64 mergeReduceRootCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 8 ordinary cycles. -/
def mergeSaveCode : List (BitVec 32) := [
  0xf7843603#32, 0xfec33823#32, 0xfea33c23#32, 0x00b33023#32, 0x00170713#32,
  0x01830313#32, 0x019686b3#32, 0xe0ed88e3#32]

shrincs_block mergeSaveRun := symRun {noAlias := true} mergeSaveCode 0x5d44#64 8

theorem mergeSave_at : CodeAt signImage 0x5d44#64 mergeSaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def MergeReduceWrites : List Reg := [.x5,.x10,.x11,.x12]

structure MergeReplyIn (s : MachineState) (fp : Word) (l : ℕ) (a : Answer) : Prop where
  pc : s.pc = 0x5e48
  frame : s.getReg .x8 = fp
  layer : s.getReg .x9 = BitVec.ofNat 64 l
  modulus : s.getReg .x26 = 135
  mask : s.getReg .x21 = 0x1ffffffffffffff
  reply : AnswerAt s (back fp 136) a

structure MergeReduced (s u : MachineState) (l : ℕ) (a : Answer) : Prop where
  pc : u.pc = 0x5d44
  mid : u.getReg .x10 = (if l=0 then rootNode a else chainNode a).middle
  high : u.getReg .x11 = (if l=0 then rootNode a else chainNode a).high
  regs : RegsPreserved MergeReduceWrites s u
  mem : u.mem = s.mem

theorem answer_limb {s : MachineState} {fp : Word} {a : Answer}
    (h : AnswerAt s (back fp 136) a) :
    s.getMem (back fp 136) = a.extractLsb' 0 64 ∧
    s.getMem (back fp 128) = b a ∧ s.getMem (back fp 120) = c a ∧ s.getMem (back fp 112) = d a := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero,replyWord,Nat.mul_zero] using h 0 (by decide)
  · have e := h 1 (by decide)
    rw [slot_add (d:=136) (k:=8) (by decide) (by decide)] at e
    exact e
  · have e := h 2 (by decide)
    rw [slot_add (d:=136) (k:=16) (by decide) (by decide)] at e
    exact e
  · have e := h 3 (by decide)
    rw [slot_add (d:=136) (k:=24) (by decide) (by decide)] at e
    exact e

theorem merge_reduce {s : MachineState} {fp : Word} {l : ℕ} {a : Answer}
    (room : Room fp) (hl : l < 49) (h : MergeReplyIn s fp l a) :
    ∃ u k cycles, Steps signImage s k cycles u ∧ k ≤ 20 ∧ cycles ≤ 26 ∧ MergeReduced s u l a := by
  let t := mergeSelectRun.res.toState s
  have ob : mergeSelectRun.res.obligs s := by
    simp only [Result.obligs,mergeSelectRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
    exact ⟨LowerLeaf.slot_access room.toRoom (d:=112) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=120) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=128) (by decide) (by decide) (by decide)⟩
  have ht : Steps signImage s 5 8 t := symRun_sound mergeSelectRun mergeSelect_at s h.pc ob
  have rs : RegsPreserved MergeReduceWrites s t := SymState.regsPreserved rfl _ _
  have eq : (s.getReg .x9 = 0#64) ↔ l = 0 := by
    rw [h.layer,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have pc : t.pc = if l=0 then 0x5d18 else 0x5e5c := by
    simp only [t,Result.toState,SymState.toState_pc,mergeSelectRun.res,E.eval,CmpOp.eval,beq_iff_eq,eq]
    rfl
  obtain ⟨lo,mid,hi,top⟩ := answer_limb h.reply
  have r10 : t.getReg .x10 = b a := (show t.getReg .x10 = s.getMem (back fp 128) by
    change s.getMem (s.getReg .x8+18446744073709551488#64) = _;rw [h.frame];rfl).trans mid
  have r11 : t.getReg .x11 = d a := (show t.getReg .x11 = s.getMem (back fp 112) by
    change s.getMem (s.getReg .x8+18446744073709551504#64) = _;rw [h.frame];rfl).trans top
  have r12 : t.getReg .x12 = rv64_remu (c a) 135 := by
    change rv64_remu (s.getMem (s.getReg .x8+18446744073709551496#64)) (s.getReg .x26) = _
    rw [h.frame,h.modulus,show fp+18446744073709551496#64 = back fp 120 from rfl,hi]
  have rm := (rs _ (by decide)).trans h.modulus
  have rk := (rs _ (by decide)).trans h.mask
  by_cases e : l=0
  · let u := mergeReduceRootRun.res.toState t
    have hu : Steps signImage t 11 17 u := symRun_sound mergeReduceRootRun mergeReduceRoot_at t (pc.trans (if_pos e)) (by trivial)
    refine ⟨u,16,25,ht.trans hu,by decide,by decide,rfl,?_,?_,rs.trans
      (SymState.regsPreserved (clob:=MergeReduceWrites) rfl _ _) (fun _ hq => hq) (fun _ hq => hq),rfl⟩
    all_goals simp only [u,Result.toState,SymState.toState_getReg,mergeReduceRootRun.res,RegFile.get,E.eval,BinOp.eval,
        r10,r11,r12,rm,e,if_true,rootNode,
        show (8#64).toNat%64=8 from rfl,show (56#64).toNat%64=56 from rfl,merge_prefix,mask_mid]
    all_goals rfl
  · let u := mergeReduceChainRun.res.toState t
    have hu : Steps signImage t 15 18 u := symRun_sound mergeReduceChainRun mergeReduceChain_at t (pc.trans (if_neg e)) (by trivial)
    refine ⟨u,20,26,ht.trans hu,le_rfl,le_rfl,rfl,?_,?_,rs.trans
      (SymState.regsPreserved (clob:=MergeReduceWrites) rfl _ _) (fun _ hq => hq) (fun _ hq => hq),rfl⟩
    all_goals simp only [u,Result.toState,SymState.toState_getReg,mergeReduceChainRun.res,RegFile.get,E.eval,BinOp.eval,
        r10,r11,r12,rm,rk,if_neg e,chainNode,chainHigh,show (63#64).toNat%64=63 from rfl,parity]
    all_goals rw [add_right_comm _ (d a >>> ((1#64).toNat % 64))]
    all_goals rfl

def MergeSaveWrites : List Reg := [.x6,.x12,.x13,.x14]

structure MergeSaveIn (s : MachineState) (fp : Word) (l i : ℕ) (lane : Bool) (a : Answer) : Prop where
  pc : s.pc = 0x5d44
  frame : s.getReg .x8 = fp
  current : s.getReg .x14 = BitVec.ofNat 64 i
  stop : s.getReg .x27 = BitVec.ofNat 64 (width l)
  dest : s.getReg .x6 = ringAt lane i+16#64
  tag : s.getReg .x13 = BitVec.ofNat 64 (16384*i)
  delta : s.getReg .x25 = 16384#64
  lo : s.getMem (back fp 136) = a.extractLsb' 0 64
  mid : s.getReg .x10 = (if l=0 then rootNode a else chainNode a).middle
  high : s.getReg .x11 = (if l=0 then rootNode a else chainNode a).high

structure MergeSaved (s u : MachineState) (l i : ℕ) (lane : Bool) (x : Node) : Prop where
  pc : u.pc = if i+1=width l then 0x5b70 else 0x5d64
  current : u.getReg .x14 = BitVec.ofNat 64 (i+1)
  dest : u.getReg .x6 = ringAt lane (i+1)+16#64
  tag : u.getReg .x13 = BitVec.ofNat 64 (16384*(i+1))
  value : NodeAt u (ringAt lane i) x
  regs : RegsPreserved MergeSaveWrites s u
  mem : ∀ q : Word, untouched q (ringAt lane i) → u.getMem q = s.getMem q

theorem merge_save {s : MachineState} {fp : Word} {l i : ℕ} {lane : Bool} {a : Answer}
    (room : Room fp) (hi : i < width l) (h : MergeSaveIn s fp l i lane a) :
    ∃ u, Steps signImage s 8 8 u ∧ MergeSaved s u l i lane (finishNode l a) := by
  let u := mergeSaveRun.res.toState s
  have bound := hi.trans_le (wide_node l)
  have p0 : (ringAt lane i).toNat = (cellsBase lane).toNat+24*i := by
    simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,Nat.mul_zero,add_zero] using ring_nat (b:=lane) bound (d:=0) (by decide)
  have p1 : (ringAt lane i+8#64).toNat = (cellsBase lane).toNat+24*i+8 := ring_nat bound (by decide : 1<3)
  have p2 : (ringAt lane i+16#64).toNat = (cellsBase lane).toNat+24*i+16 := ring_nat bound (by decide : 2<3)
  have off0 : ringAt lane i+16#64+18446744073709551600#64 = ringAt lane i := by
    rw [add_assoc]
    exact add_zero _
  have off1 : ringAt lane i+16#64+18446744073709551608#64 = ringAt lane i+8#64 := by
    rw [add_assoc]
    rfl
  have ob : mergeSaveRun.res.obligs s := by
    simp only [Result.obligs,mergeSaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame,h.dest,off0,off1,
      show 0#64 = (0:Word) from rfl,add_zero]
    refine ⟨?_,?_,?_,LowerLeaf.slot_access room.toRoom (d:=136) (by decide) (by decide) (by decide)⟩ <;>
      apply accessValid_of_nat <;> (first | rw [p0] | rw [p1] | rw [p2]) <;> (try unfold MEMORY_BYTES) <;>
      cases lane <;> simp only [show (cellsBase false).toNat = 12747680 from rfl,show (cellsBase true).toNat = 12800552 from rfl] <;> omega
  have hu : Steps signImage s 8 8 u := symRun_sound mergeSaveRun mergeSave_at s h.pc ob
  let out := if l=0 then rootNode a else chainNode a
  have lo : s.getMem (fp+18446744073709551480#64) = out.low := by
    rw [show fp+18446744073709551480#64 = back fp 136 from rfl,h.lo]
    dsimp only [out]
    split <;> rfl
  have mem (q : Word) : u.getMem q = writeNode s (ringAt lane i) out q := by
    dsimp only [u]
    rw [Result.toState,SymState.toState_getMem]
    simp only [mergeSaveRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.frame,h.dest,h.mid,h.high,off0,off1,
      show 0#64 = (0:Word) from rfl,add_zero,lo,writeNode,out]
  have val : out.Holds (finishNode l a) := by
    unfold finishNode out
    split
    · exact root_node a
    · exact chain_node a
  have inc : s.getReg .x14+1#64 = BitVec.ofNat 64 (i+1) := by
    rw [h.current,show 1#64 = BitVec.ofNat 64 1 from rfl,bv_ofNat_add]
  have eq : (s.getReg .x27 = s.getReg .x14+1#64) ↔ i+1=width l := by
    have b := wide_node l
    rw [inc,h.stop,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : width l < 2^64),Nat.mod_eq_of_lt (by omega : i+1 < 2^64),eq_comm]
  refine ⟨u,hu,?_,inc,?_,?_,written_node mem val,SymState.regsPreserved rfl _ _,fun _ hq => written_clear mem hq⟩
  · simp only [u,Result.toState,SymState.toState_pc,mergeSaveRun.res,E.eval,CmpOp.eval,BinOp.eval,beq_iff_eq,eq]
    rfl
  · change s.getReg .x6+24#64 = _
    rw [h.dest,add_right_comm,ring_word_next]
  · change s.getReg .x13+s.getReg .x25 = _
    rw [h.tag,h.delta,show 16384#64 = BitVec.ofNat 64 16384 from rfl,bv_ofNat_add,show 16384*i+16384=16384*(i+1) by omega]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure MergeCursor (s : MachineState) (fp : Word) (l i : ℕ) (lane : Bool) : Prop where
  frame : s.getReg .x8 = fp
  stack : s.getReg .x2 = ringStack fp
  below : s.getReg .x24 = cellsBase lane
  above : s.getReg .x19 = cellsBase (!lane)
  level : s.getReg .x18 = BitVec.ofNat 64 (l+1)
  layer : s.getReg .x9 = BitVec.ofNat 64 l
  modulus : s.getReg .x26 = 135
  mask : s.getReg .x21 = 0x1ffffffffffffff
  cutoff : s.getReg .x22 = 10#64
  current : s.getReg .x14 = BitVec.ofNat 64 i
  shift : s.getReg .x15 = if l < 10 then 1 else 0
  seamPtr : s.getReg .x16 = Routing.halfAddr (Routing.Caller.tab .signer) l+22#64
  wide : s.getReg .x20 = 4096#64
  posReg : s.getReg .x23 = 0xc1f000
  tag : s.getReg .x13 = BitVec.ofNat 64 (16384*i)
  layerTag : s.getReg .x17 = BitVec.ofNat 64 (256*l)
  stop : s.getReg .x27 = BitVec.ofNat 64 (width l)
  dest : s.getReg .x6 = ringAt (!lane) i+16#64
  delta : s.getReg .x25 = 16384#64

structure MergeProduced (s u : MachineState) (fp : Word) (l i : ℕ) (lane : Bool) (x : Tapered.Saved) : Prop where
  pc : u.pc = if i+1=width l then 0x5b70 else 0x5d64
  cursor : MergeCursor u fp l (i+1) lane
  value : NodeAt u (ringAt (!lane) i) x.endpoint
  memory : ∀ q : Word, (q.toNat < fp.toNat-200 ∨ fp.toNat-104 ≤ q.toNat) → untouched q (ringAt (!lane) i) →
    u.getMem q = s.getMem q

theorem merge_cell {s : MachineState} {r : Route} {fp : Word} {l i : ℕ} {lane : Bool} {ends : ℕ → Tapered.Saved}
    (room : Room fp) (hl : l < 49) (hi : i < width l) (pc : s.pc = 0x5d64)
    (h : MergeCursor s fp l i lane) (view : RouteMemory s r)
    (data : ∀ j < width (l+1), NodeAt s (ringAt lane j) (ends j).endpoint) :
    Within signImage s (parentCell ask r l ends i) 221 (fun u x => MergeProduced s u fp l i lane x) := by
  have start : MergeIndexIn s l i :=
    ⟨pc,hl,hi,h.level,h.cutoff,h.current,h.shift,h.seamPtr,view.seam,h.wide⟩
  obtain ⟨t,n,k,ht,hn,hk,chosen⟩ := child_indices start
  have cregs := chosen.regs
  have rd (j : ℕ) (hj : j < width (l+1)) : NodeAt t (ringAt lane j) (ends j).endpoint := by
    apply move_node _ (data j hj)
    intro q _
    exact congrFun chosen.mem q
  have ldata := rd _ (child_lt hi false)
  have rdata := rd _ (child_lt hi true)
  have load : MergeLoadIn t r l i fp lane (ends (child l i false)).endpoint (ends (child l i true)).endpoint :=
    ⟨chosen.pc,(cregs _ (by decide)).trans h.frame,chosen.left,chosen.right,
      (cregs _ (by decide)).trans h.below,(cregs _ (by decide)).trans h.posReg,
      (congrArg BitVec.toNat (congrFun chosen.mem _)).trans view.position,
      (cregs _ (by decide)).trans h.tag,(cregs _ (by decide)).trans h.layerTag,ldata,rdata⟩
  unfold parentCell
  have packet := Within.prefix_steps ht (merge_hash room hl hi load) (e:=9) (by omega) hk
  refine (packet.suffix_steps (e:=34) (Q:=fun u a => MergeProduced s u fp l i lane ⟨finishNode l a,0⟩) ?_).map
    (fun a => (⟨finishNode l a,0⟩ : Tapered.Saved)) (fun _ _ x => x)
  intro w a reply
  have keep (rr : Reg) (h₁ : rr ∉ ChosenChildWrites) (h₂ : rr ∉ MergeLoadWrites ++ MergeEmitWrites) :
      w.getReg rr = s.getReg rr := (reply.regs rr h₂).trans (cregs rr h₁)
  have ri : MergeReplyIn w fp l a :=
    ⟨reply.pc,(keep _ (by decide) (by decide)).trans h.frame,(keep _ (by decide) (by decide)).trans h.layer,
      (keep _ (by decide) (by decide)).trans h.modulus,(keep _ (by decide) (by decide)).trans h.mask,reply.value⟩
  obtain ⟨v,j,c,hv,hj,hc,reduced⟩ := merge_reduce room hl ri
  have live (rr : Reg) (h₁ : rr ∉ ChosenChildWrites) (h₂ : rr ∉ MergeLoadWrites ++ MergeEmitWrites)
      (h₃ : rr ∉ MergeReduceWrites) : v.getReg rr = s.getReg rr :=
    (reduced.regs rr h₃).trans (keep rr h₁ h₂)
  have lo := (congrFun reduced.mem (back fp 136)).trans (answer_limb reply.value).1
  have write : MergeSaveIn v fp l i (!lane) a :=
    ⟨reduced.pc,(live _ (by decide) (by decide) (by decide)).trans h.frame,
      (live _ (by decide) (by decide) (by decide)).trans h.current,
      (live _ (by decide) (by decide) (by decide)).trans h.stop,
      (live _ (by decide) (by decide) (by decide)).trans h.dest,
      (live _ (by decide) (by decide) (by decide)).trans h.tag,
      (live _ (by decide) (by decide) (by decide)).trans h.delta,lo,reduced.mid,reduced.high⟩
  obtain ⟨u,hu,saved⟩ := merge_save room hi write
  have regs (rr : Reg) (h₁ : rr ∉ ChosenChildWrites) (h₂ : rr ∉ MergeLoadWrites ++ MergeEmitWrites)
      (h₃ : rr ∉ MergeReduceWrites) (h₄ : rr ∉ MergeSaveWrites) : u.getReg rr = s.getReg rr :=
    (saved.regs rr h₄).trans (live rr h₁ h₂ h₃)
  refine ⟨u,_,_,hv.trans hu,by omega,by omega,saved.pc,?_,saved.value,?_⟩
  · constructor
    all_goals first | exact saved.current | exact saved.dest | exact saved.tag | exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans (by first | exact h.frame | exact h.stack | exact h.below | exact h.above | exact h.level | exact h.layer | exact h.modulus | exact h.mask | exact h.cutoff | exact h.shift | exact h.seamPtr | exact h.wide | exact h.posReg | exact h.layerTag | exact h.stop | exact h.delta)
  · intro q hq hn
    exact (saved.mem q hn).trans ((congrFun reduced.mem q).trans ((reply.mem q hq).trans (congrFun chosen.mem q)))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 24 instructions, 24 ordinary cycles. -/
def seedQCode : List (BitVec 32) := [
  0x0f07b503#32, 0x02051593#32, 0x00b705b3#32, 0xe5083603#32, 0xe5883283#32,
  0xeeb43c23#32, 0x02055513#32, 0x00861593#32, 0x00a5e533#32, 0xf0a43023#32,
  0x03865613#32, 0x00829513#32, 0x00c56533#32, 0xf0a43423#32, 0x0382d513#32,
  0xf0a43823#32, 0xf0043c23#32, 0xf2043023#32, 0xf2043423#32, 0xf2043823#32,
  0xef840513#32, 0x04000593#32, 0xf3840613#32, 0x00000293#32]

shrincs_block seedQRun := symRun {noAlias := true} seedQCode 0x58c8#64 24

theorem seedQ_at : CodeAt signImage 0x58c8#64 seedQCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def seedTag (j : ℕ) : Word := BitVec.ofNat 64 (268448064+16384*j)
def seedSrc (fp : Word) : Word := back fp 264
def seedDst (fp : Word) : Word := back fp 200

structure SeedInput (s : MachineState) (r : Route) (seed : Seed) (fp : Word) (j : ℕ) : Prop where
  pc : s.pc = if j = 1102 then 0x5958 else 0x58c8
  stack : s.getReg .x2 = ringStack fp
  frame : s.getReg .x8 = fp
  addr : s.getReg .x13 = prfAt j
  head : s.getReg .x14 = seedTag j
  posReg : s.getReg .x15 = 0xc1f000
  seedReg : s.getReg .x16 = 0x53000
  unit : s.getReg .x17 = 16384
  limit : s.getReg .x6 = prfAt 1102
  pos : (s.getMem (posAddr .signer)).toNat = r.pos.val
  key : (⟨s.getMem 339536,s.getMem 339544,0⟩ : Triple).Holds (seed.setWidth 129)

def seedPacket (s : MachineState) (j : ℕ) :=
  FtsVerify.payload (seedTag j+(s.getMem (posAddr .signer) <<< 32)) (s.getMem (posAddr .signer))
    ⟨s.getMem 339536,s.getMem 339544,0⟩ zeroNode

def seedQuery (s : MachineState) := seedQRun.res.toState s

def SeedWrites : List Reg := [.x5,.x10,.x11,.x12]

theorem seed_emit {s : MachineState} {r : Route} {seed : Seed} {fp : Word} {j : ℕ}
    (h : SeedInput s r seed fp j) (r' : Room fp) (hj : j < 1102) :
    Steps signImage s 24 24 (seedQuery s) ∧
      (seedQuery s).getReg .x10 = seedSrc fp ∧ (seedQuery s).getReg .x11 = 64 ∧
      (seedQuery s).getReg .x12 = seedDst fp ∧ (seedQuery s).getReg .x5 = 0 ∧
      RegsPreserved SeedWrites s (seedQuery s) ∧
      ∀ q, (seedQuery s).getMem q = storeBlock s (seedSrc fp) (seedPacket s j) q := by
  have ob : seedQRun.res.obligs s := by
    simp only [Result.obligs,seedQRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.frame,h.posReg,h.seedReg]
    exact ⟨LowerLeaf.slot_access r'.toRoom (d:=208) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access r'.toRoom (d:=216) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access r'.toRoom (d:=224) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access r'.toRoom (d:=232) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access r'.toRoom (d:=240) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access r'.toRoom (d:=248) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access r'.toRoom (d:=256) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access r'.toRoom (d:=264) (by decide) (by decide) (by decide),by decide,by decide,by decide⟩
  have ht := symRun_sound seedQRun seedQ_at s (h.pc.trans (if_neg hj.ne)) ob
  have mem (q : Word) : (seedQuery s).getMem q = storeBlock s (seedSrc fp) (seedPacket s j) q := by
    dsimp only [seedQuery]
    rw [Result.toState,SymState.toState_getMem]
    simp only [seedQRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.frame,h.posReg,h.seedReg,h.head,
      seedPacket,FtsVerify.payload,RingWalk.blend,FtsVerify.blend9,FtsVerify.zeroNode,
      storeBlock,seedSrc,back,add_assoc,
      show (339968:Word)+18446744073709551192#64 = 339544 from rfl,
      show (339968:Word)+18446744073709551184#64 = 339536 from rfl,
      show (12709888:Word)+240#64 = posAddr .signer from rfl,
      show (56#64).toNat%64 = 56 from rfl,show (8#64).toNat%64 = 8 from rfl,
      show (32#64).toNat%64 = 32 from rfl,
      show (0:Word) <<< (8:ℕ) = 0 from rfl,show (0:Word) <<< (9:ℕ) = 0 from rfl,
      show (0:Word) >>> (55:ℕ) = 0 from rfl,BitVec.zero_or,BitVec.or_zero]
    rw [BitVec.or_comm (s.getMem 339536 <<< 8)]
    simp only [show (0:Word) = 0#64 from rfl,BitVec.zero_or,BitVec.or_zero,
      show BitVec.ofNat 64 (2^64-264)+0#64 = 18446744073709551352#64 from rfl,
      show BitVec.ofNat 64 (2^64-264)+8#64 = 18446744073709551360#64 from rfl,
      show BitVec.ofNat 64 (2^64-264)+16#64 = 18446744073709551368#64 from rfl,
      show BitVec.ofNat 64 (2^64-264)+24#64 = 18446744073709551376#64 from rfl,
      show BitVec.ofNat 64 (2^64-264)+32#64 = 18446744073709551384#64 from rfl,
      show BitVec.ofNat 64 (2^64-264)+40#64 = 18446744073709551392#64 from rfl,
      show BitVec.ofNat 64 (2^64-264)+48#64 = 18446744073709551400#64 from rfl,
      show BitVec.ofNat 64 (2^64-264)+56#64 = 18446744073709551408#64 from rfl]
  refine ⟨ht,?_,rfl,?_,rfl,SymState.regsPreserved rfl _ _,mem⟩
  · change s.getReg .x8+18446744073709551352#64 = _
    rw [h.frame]
    rfl
  · change s.getReg .x8+18446744073709551416#64 = _
    rw [h.frame]
    rfl

structure SeedReply (s u : MachineState) (fp : Word) (a : Answer) : Prop where
  pc : u.pc = 0x592c
  words : AnswerAt u (seedDst fp) a
  regs : RegsPreserved SeedWrites s u
  mem : ∀ q : Word, q.toNat < fp.toNat-264 ∨ fp.toNat-168 ≤ q.toNat → u.getMem q = s.getMem q

theorem seed_hash {s : MachineState} {r : Route} {seed : Seed} {fp : Word} {j : ℕ}
    (h : SeedInput s r seed fp j) (r' : Room fp) (hj : j < 1102) :
    Within signImage s (pairSeed ask r seed j) 154 (fun u a => SeedReply s u fp a) := by
  obtain ⟨emit,src,num,dst,sys,rr,mm⟩ := seed_emit h r' hj
  have sh : (seedSrc fp).toNat = fp.toNat-264 := slot_nat r'.toRoom (by decide)
  have dh : (seedDst fp).toNat = fp.toNat-200 := slot_nat r'.toRoom (by decide)
  have high := r'.high
  have aln := r'.aligned
  have low := r'.ringLow
  have he : fetch signImage (seedQuery s) = some (.base .ECALL) := by
    unfold fetch
    rw [show (seedQuery s).pc = 0x5928 from rfl]
    rfl
  have fin := hash_call he sys src num dst (by rw [sh];unfold MEMORY_BYTES;omega)
    (by rw [dh];unfold MEMORY_BYTES;omega) (by rw [sh];omega) (by rw [dh];omega) mm
  have siteValid : (seeds r j).Valid := typed_site (r:=r) (l:=49) (i:=j) (op:=4) (by decide) (by unfold RING_M;omega) (by decide)
  have tag : HeaderOK (seedTag j+(s.getMem (posAddr .signer) <<< 32)) (seeds r j) := by
    have v := packet_header (r:=r) (l:=49) (i:=j) (op:=4) (by decide) (by unfold RING_M;omega) (by decide) _ h.pos
    unfold seedTag
    rw [show 64+256*49+16384*j+67108864*4 = 268448064+16384*j by omega] at v
    exact v
  have pkt : S2795.Wire.packWords 8 (seedPacket s j) = wire (seeds r j) (seed.setWidth 129) 0 :=
    payload_correct _ _ _ _ _ _ _ siteValid rfl tag h.pos h.key empty_node
  rw [pkt] at fin
  refine (Within.prefix_steps emit fin (e:=24) le_rfl le_rfl).weaken le_rfl ?_
  intro u a hu
  refine ⟨hu.pc.trans rfl,hu.words,fun q hq => (hu.regs q).trans (rr q hq),?_⟩
  intro q hq
  exact (hu.memory q (by unfold WordRange;rw [dh];omega)).trans
    (packet_clear (by rw [sh];omega) mm (by unfold WordRange;rw [sh];omega))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 4200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 15 instructions, 15 ordinary cycles. -/
def beginBottomCode : List (BitVec 32) := [
  0x00000913#32, 0x00c28a37#32, 0x3a0a0a13#32, 0x010a0493#32, 0x0c003537#32,
  0x14050b1b#32, 0xfff00513#32, 0x00755a93#32, 0x00c1fcb7#32, 0x00c1fd37#32,
  0x08700d93#32, 0x00004bb7#32, 0x00001537#32, 0x89b50c1b#32, 0x10c0006f#32]

shrincs_block beginBottomRun := symRun {noAlias := true} beginBottomCode 0x5958#64 15

theorem beginBottom_at : CodeAt signImage 0x5958#64 beginBottomCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def chooseHalfCode : List (BitVec 32) := [
  0x00197513#32, 0x00800593#32, 0x00050463#32]

shrincs_block chooseHalfRun := symRun {noAlias := true} chooseHalfCode 0x5a9c#64 3

theorem chooseHalf_at : CodeAt signImage 0x5a9c#64 chooseHalfCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def highHalfCode : List (BitVec 32) := [
  0x01800593#32]

shrincs_block highHalfRun := symRun {noAlias := true} highHalfCode 0x5aa8#64 1

theorem highHalf_at : CodeAt signImage 0x5aa8#64 highHalfCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 27 instructions, 27 ordinary cycles. -/
def initialWalkCode : List (BitVec 32) := [
  0x00491613#32, 0xfe067613#32, 0x00c206b7#32, 0x9e068693#32, 0x00c68633#32,
  0x00451513#32, 0x00a60533#32, 0x00b605b3#32, 0x00c1f637#32, 0x5e060613#32,
  0x18863603#32, 0x00053503#32, 0x0005b583#32, 0x00600693#32, 0x40c689b3#32,
  0xf6a43c23#32, 0xf8b43023#32, 0xf8043423#32, 0xf3840513#32, 0x03100593#32,
  0x00200693#32, 0xf7840813#32, 0x00090613#32, 0x00000713#32, 0x00098793#32,
  0x00001097#32, 0x120080e7#32]

shrincs_block initialWalkRun := symRun {noAlias := true} initialWalkCode 0x5aac#64 27

theorem initialWalk_at : CodeAt signImage 0x5aac#64 initialWalkCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def firstSource (fp : Word) := back fp 136
def firstTarget (fp : Word) := back fp 200

structure BottomReady (s : MachineState) (fp : Word) (i : ℕ) : Prop where
  pc : s.pc = 0x5a9c
  loop : BottomCursor s fp i
  row : s.getReg .x20 = cellsBase false
  pick : s.getReg .x25 = 0xc1f000
  posReg : s.getReg .x26 = 0xc1f000

theorem start_bottom {s : MachineState} {r : Route} {seed : Seed} {fp : Word}
    (h : SeedInput s r seed fp 1102) :
    ∃ u, Steps signImage s 15 15 u ∧ BottomReady u fp 0 ∧ u.mem = s.mem ∧
      RegsPreserved [.x10,.x9,.x18,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27] s u := by
  exact ⟨_,symRun_sound beginBottomRun beginBottom_at s h.pc (by trivial),
    ⟨rfl,⟨h.frame,h.stack,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,SymState.regsPreserved rfl _ _⟩

structure HalfSelected (s u : MachineState) (i : ℕ) : Prop where
  pc : u.pc = 0x5aac
  parity : u.getReg .x10 = BitVec.ofNat 64 (i%2)
  offset : u.getReg .x11 = BitVec.ofNat 64 (8+16*(i%2))
  regs : RegsPreserved [.x10,.x11] s u
  mem : u.mem = s.mem

theorem choose_half {s : MachineState} {fp : Word} {i : ℕ} (hi : i < 2203) (h : BottomReady s fp i) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 4 ∧ HalfSelected s u i := by
  let t := chooseHalfRun.res.toState s
  have ht : Steps signImage s 3 3 t := symRun_sound chooseHalfRun chooseHalf_at s h.pc (by trivial)
  have parity : t.getReg .x10 = BitVec.ofNat 64 (i%2) := by
    change s.getReg .x18 &&& 1#64 = _
    rw [h.loop.counter,mod_two_word hi]
  have pc : t.pc = if i%2 = 0 then 0x5aac else 0x5aa8 := by
    have eq : (BitVec.ofNat 64 (i%2) = 0#64) ↔ i%2=0 := by
      rw [BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      rfl
    simp only [t,Result.toState,SymState.toState_pc,chooseHalfRun.res,E.eval,CmpOp.eval,BinOp.eval,h.loop.counter,
      mod_two_word hi,beq_iff_eq,eq]
    rfl
  have regs : RegsPreserved [.x10,.x11] s t := SymState.regsPreserved rfl _ _
  by_cases e : i%2 = 0
  · refine ⟨t,3,ht,by decide,pc.trans (if_pos e),parity,?_ ,regs,rfl⟩
    rw [e]
    rfl
  · let u := highHalfRun.res.toState t
    have hu : Steps signImage t 1 1 u := symRun_sound highHalfRun highHalf_at t (pc.trans (if_neg e)) (by trivial)
    have rr : RegsPreserved [.x11] t u := SymState.regsPreserved rfl _ _
    refine ⟨u,4,ht.trans hu,le_rfl,rfl,parity,?_,regs.trans rr (by decide) (by decide),rfl⟩
    rw [show i%2=1 by omega]
    rfl

theorem source_table_ptr {i : ℕ} (hi : i < 2203) :
    let p := prfAt (i/2)
    let j := 2*(i%2)
    (p+(BitVec.ofNat 64 (i%2) <<< (4:ℕ)),p+BitVec.ofNat 64 (8+16*(i%2))) =
      (p+BitVec.ofNat 64 (8*j),p+BitVec.ofNat 64 (8*(j+1))) := by
  have e : i%2=0 ∨ i%2=1 := by omega
  rcases e with e|e <;> rw [e] <;> rfl

def firstWalkState (s : MachineState) := initialWalkRun.res.toState s
def InitialWrites : List Reg := [.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x19]

structure FirstCalled (s u : MachineState) (r : Route) (fp : Word) (i : ℕ) (x : Node) : Prop where
  call : WalkInput u (terminal r i) 0 (6-(r.depth 49).val) fp 136 200 x
  ret : u.getReg .x1 = 0x5b18
  stop : u.getReg .x19 = BitVec.ofNat 64 (6-(r.depth 49).val)
  regs : RegsPreserved InitialWrites s u
  mem : ∀ q : Word, untouched q (firstSource fp) → u.getMem q = s.getMem q

theorem call_first {s : MachineState} {fp : Word} {r : Route} {i : ℕ} {a : Answer}
    (h : BottomReady s fp i) (hi : i < 2203) (space : Room fp) (position : (s.getMem (posAddr .signer)).toNat = r.pos.val)
    (depth : (s.getMem (Routing.cell routeBase 198)).toNat = (r.depth 49).val)
    (value : AnswerAt s (prfAt (i/2)) a) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 31 ∧ FirstCalled s u r fp i (halfAnswer a i) := by
  obtain ⟨t,n,ht,hn,sel⟩ := choose_half hi h
  let u := firstWalkState t
  have frame := (sel.regs _ (by decide)).trans h.loop.frame
  have jidx := (sel.regs .x18 (by decide)).trans h.loop.counter
  have rprf : (BitVec.ofNat 64 i <<< ((4#64).toNat%64) &&& 18446744073709551584#64)+12712416#64 =
      prfAt (i/2) := prf_select_ptr hi
  have qa : prfAt (i/2)+(t.getReg .x10 <<< ((4#64).toNat%64)) = prfAt (i/2)+BitVec.ofNat 64 (8*(2*(i%2))) := by
    rw [sel.parity]
    exact congrArg Prod.fst (source_table_ptr hi)
  have qb : prfAt (i/2)+t.getReg .x11 = prfAt (i/2)+BitVec.ofNat 64 (8*(2*(i%2)+1)) := by
    rw [sel.offset]
    exact congrArg Prod.snd (source_table_ptr hi)
  have posD : (12711392:Word)+392#64 = Routing.cell routeBase 198 := rfl
  have aa : t.getMem (prfAt (i/2)+BitVec.ofNat 64 (8*(2*(i%2)))) = replyWord a (2*(i%2)) :=
    (congrFun sel.mem _).trans (value _ (by omega))
  have ab : t.getMem (prfAt (i/2)+BitVec.ofNat 64 (8*(2*(i%2)+1))) = replyWord a (2*(i%2)+1) :=
    (congrFun sel.mem _).trans (value _ (by omega))
  have dep : t.getMem (Routing.cell routeBase 198) = BitVec.ofNat 64 (r.depth 49).val := by
    rw [BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := (r.depth 49).isLt;omega)]
    exact (congrArg BitVec.toNat (congrFun sel.mem _)).trans depth
  have pv (d : ℕ) (hd : d < 4) : accessValid (prfAt (i/2)+BitVec.ofNat 64 (8*d)) 8 = true := by
    apply accessValid_of_nat <;> rw [prf_nat (by omega) hd] <;> (try unfold MEMORY_BYTES) <;> omega
  have ob : initialWalkRun.res.obligs t := by
    simp only [Result.obligs,initialWalkRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,frame,jidx,rprf,qa,qb,show 0#64 = (0:Word) from rfl,add_zero]
    exact ⟨LowerLeaf.slot_access space.toRoom (d:=120) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access space.toRoom (d:=128) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access space.toRoom (d:=136) (by decide) (by decide) (by decide),pv _ (by omega),pv _ (by omega)⟩
  have hu : Steps signImage t 27 27 u := symRun_sound initialWalkRun initialWalk_at t sel.pc ob
  have st : u.getReg .x19 = BitVec.ofNat 64 (6-(r.depth 49).val) := by
    simp only [u,firstWalkState,Result.toState,SymState.toState_getReg,initialWalkRun.res,RegFile.get,E.eval,BinOp.eval,posD,dep]
    rw [show 12711784#64 = Routing.cell routeBase 198 from rfl,dep]
    exact depth_stop_word (r.depth 49)
  have mem (q : Word) : u.getMem q =
      if q = back fp 120 then 0 else if q = back fp 128 then replyWord a (2*(i%2)+1) else
      if q = back fp 136 then replyWord a (2*(i%2)) else s.getMem q := by
    dsimp only [u,firstWalkState]
    rw [Result.toState,SymState.toState_getMem]
    simp only [initialWalkRun.res,memEval,Addr.eval,E.eval,BinOp.eval,frame,jidx,rprf,qa,qb,aa,ab,back]
    simp only [MachineState.getMem,sel.mem]
    rfl
  have reg : RegsPreserved InitialWrites t u := SymState.regsPreserved rfl _ _
  have same (q : Word) (hq : untouched q (firstSource fp)) : u.getMem q = s.getMem q := by
    unfold untouched firstSource at hq
    rw [LowerLeaf.slot_add (d:=136) (k:=8) (by decide) (by decide),LowerLeaf.slot_add (d:=136) (k:=16) (by decide) (by decide)] at hq
    rw [mem,if_neg hq.2.2,if_neg hq.2.1,if_neg hq.1]
  have node : NodeAt u (back fp 136) (halfAnswer a i) := by
    have neq (j k : ℕ) (hj : j ≤ 136) (hk : k ≤ 136) (hjk : j ≠ k) : back fp j ≠ back fp k := by
      rw [ne_eq,BitVec.toNat_eq,LowerLeaf.slot_nat space.toRoom (by omega),LowerLeaf.slot_nat space.toRoom (by omega)]
      have := space.ringLow
      omega
    rw [NodeAt,LowerLeaf.slot_add (d:=136) (k:=8) (by decide) (by decide),LowerLeaf.slot_add (d:=136) (k:=16) (by decide) (by decide),
      mem,mem,mem,if_neg (neq _ _ (by decide) (by decide) (by decide)),if_neg (neq _ _ (by decide) (by decide) (by decide)),
      if_pos rfl,if_neg (neq _ _ (by decide) (by decide) (by decide)),if_pos rfl,if_pos rfl]
    exact half_value a i
  have p : (posAddr .signer).toNat = 12710128 := rfl
  have hp : (u.getMem (posAddr .signer)).toNat = r.pos.val := by
    rw [same _ (aligned_away (d:=136) space (by decide) (by decide) (Or.inl (by rw [p];have := space.ringLow;omega)))]
    exact position
  have count : (u.getReg .x12).toNat = i := by
    change (t.getReg .x18).toNat = _
    rw [jidx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have stop : (u.getReg .x15).toNat = 6-(r.depth 49).val := by
    change (u.getReg .x19).toNat = _
    rw [st,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨u,_,ht.trans hu,by omega,⟨rfl,(reg _ (by decide)).trans ((sel.regs _ (by decide)).trans h.loop.sp),
    hp,rfl,count,rfl,rfl,stop,?_,?_,node⟩,rfl,st,sel.regs.trans reg (by decide) (by decide),same⟩
  · change t.getReg .x8+18446744073709551480#64 = _
    rw [frame]
    rfl
  · change t.getReg .x8+18446744073709551416#64 = _
    rw [frame]
    rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 5 instructions, 5 ordinary cycles. -/
def cutReadCode : List (BitVec 32) := [
  0xf3843503#32, 0xf4043583#32, 0x450cb683#32, 0xf4843603#32, 0xe6d916e3#32]

shrincs_block cutReadRun := symRun {noAlias := true} cutReadCode 0x5b18#64 5

theorem cutRead_at : CodeAt signImage 0x5b18#64 cutReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def privateStoreCode : List (BitVec 32) := [
  0x001cd6b7#32, 0xd0068693#32, 0x00a6bc23#32, 0x02b6b023#32, 0x02c6b423#32,
  0xe55ff06f#32]

shrincs_block privateStoreRun := symRun {noAlias := true} privateStoreCode 0x5b2c#64 6

theorem privateStore_at : CodeAt signImage 0x5b2c#64 privateStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 12 instructions, 12 ordinary cycles. -/
def privateLastCode : List (BitVec 32) := [
  0xf2a43c23#32, 0xf4b43023#32, 0xf4c43423#32, 0xee040513#32, 0x03100593#32,
  0x00200693#32, 0x00600793#32, 0xf3840813#32, 0x00090613#32, 0x00098713#32,
  0x00001097#32, 0x274080e7#32]

shrincs_block privateLastRun := symRun {noAlias := true} privateLastCode 0x5994#64 12

theorem privateLast_at : CodeAt signImage 0x5994#64 privateLastCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure CutIn (s : MachineState) (r : Route) (fp : Word) (i : ℕ) (x : Node) : Prop where
  pc : s.pc = 0x5b18
  frame : s.getReg .x8 = fp
  idx : s.getReg .x18 = BitVec.ofNat 64 i
  ptr : s.getReg .x25 = 0xc1f000
  target : (s.getMem (Routing.cell routeBase 99)).toNat = r.index 49
  value : NodeAt s (firstTarget fp) x

structure CutReady (s u : MachineState) (r : Route) (fp : Word) (i : ℕ) (x : Node) : Prop where
  pc : u.pc = 0x5994
  value : (valueRegs u).Holds x
  stored : i = r.index 49 → NodeAt u (digitAt 1) x
  regs : RegsPreserved [.x10,.x11,.x12,.x13] s u
  mem : ∀ q : Word, (i ≠ r.index 49 ∨ untouched q (digitAt 1)) → u.getMem q = s.getMem q

theorem publish_cut {s : MachineState} {r : Route} {fp : Word} {i : ℕ} {x : Node}
    (h : CutIn s r fp i x) (room : Room fp) (hi : i < 2203) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 11 ∧ CutReady s u r fp i x := by
  let t := cutReadRun.res.toState s
  have loc : (12709888:Word)+1104#64 = Routing.cell routeBase 99 := rfl
  have ob : cutReadRun.res.obligs s := by
    simp only [Result.obligs,cutReadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame,h.ptr]
    exact ⟨LowerLeaf.slot_access room.toRoom (d:=184) (by decide) (by decide) (by decide),
      by decide,LowerLeaf.slot_access room.toRoom (d:=192) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=200) (by decide) (by decide) (by decide)⟩
  have ht : Steps signImage s 5 5 t := symRun_sound cutReadRun cutRead_at s h.pc ob
  have eq : s.getReg .x18 = s.getMem (Routing.cell routeBase 99) ↔ i = r.index 49 := by
    rw [h.idx,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),h.target]
  have pc : t.pc = if i = r.index 49 then 0x5b2c else 0x5994 := by
    simp only [t,Result.toState,SymState.toState_pc,cutReadRun.res,E.eval,BinOp.eval,CmpOp.eval,h.ptr,loc,bne_iff_ne,ne_eq,eq,ite_not]
    rfl
  have out : (valueRegs t).Holds x := by
    simp only [t,valueRegs,Result.toState,SymState.toState_getReg,cutReadRun.res,RegFile.get,E.eval,h.frame]
    have e := h.value
    rw [NodeAt,firstTarget,LowerLeaf.slot_add (d:=200) (k:=8) (by decide) (by decide),
      LowerLeaf.slot_add (d:=200) (k:=16) (by decide) (by decide)] at e
    exact e
  have reg : RegsPreserved [.x10,.x11,.x12,.x13] s t := SymState.regsPreserved rfl _ _
  by_cases e : i = r.index 49
  · let u := privateStoreRun.res.toState t
    have hu : Steps signImage t 6 6 u := symRun_sound privateStoreRun privateStore_at t (pc.trans (if_pos e)) (by trivial)
    have memcpy (q : Word) : u.getMem q = writeNode t (digitAt 1) (valueRegs t) q := by
      simp only [u,Result.toState,SymState.toState_getMem,privateStoreRun.res,memEval,Addr.eval,E.eval,writeNode,valueRegs,digitAt]
      rfl
    have ru : RegsPreserved [.x13] t u := SymState.regsPreserved rfl _ _
    refine ⟨u,11,ht.trans hu,le_rfl,rfl,out,fun _ => written_node memcpy out,
      reg.trans ru (by decide) (by decide),?_⟩
    intro q hq
    exact written_clear memcpy (hq.resolve_left (by simp [e]))
  · exact ⟨t,5,ht,by decide,pc.trans (if_neg e),out,fun bad => (e bad).elim,reg,fun _ _ => rfl⟩

structure LastCalled (s u : MachineState) (r : Route) (fp : Word) (i : ℕ) (x : Node) : Prop where
  call : WalkInput u (terminal r i) (6-(r.depth 49).val) 6 fp 200 288 x
  link : u.getReg .x1 = 0x59c4
  regs : RegsPreserved [.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x16] s u
  mem : ∀ q : Word, untouched q (firstTarget fp) → u.getMem q = s.getMem q

theorem call_private_last {s : MachineState} {r : Route} {fp : Word} {i : ℕ} {x : Node}
    (room : Room fp) (pc : s.pc = 0x5994) (h : BottomCursor s fp i)
    (hd : s.getReg .x19 = BitVec.ofNat 64 (6-(r.depth 49).val))
    (hi : i < 2203) (hp : (s.getMem (posAddr .signer)).toNat = r.pos.val)
    (value : (valueRegs s).Holds x) :
    ∃ u, Steps signImage s 12 12 u ∧ LastCalled s u r fp i x := by
  let u := privateLastRun.res.toState s
  have ob : privateLastRun.res.obligs s := by
    simp only [Result.obligs,privateLastRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
    exact ⟨LowerLeaf.slot_access room.toRoom (d:=184) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=192) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=200) (by decide) (by decide) (by decide)⟩
  have st : Steps signImage s 12 12 u := symRun_sound privateLastRun privateLast_at s pc ob
  have mem (q : Word) : u.getMem q = writeNode s (firstTarget fp) (valueRegs s) q := by
    simp only [u,Result.toState,SymState.toState_getMem,privateLastRun.res,memEval,Addr.eval,E.eval,h.frame,writeNode,valueRegs,
      firstTarget,LowerLeaf.slot_add (d:=200) (k:=8) (by decide) (by decide),LowerLeaf.slot_add (d:=200) (k:=16) (by decide) (by decide)]
    rfl
  have go : (u.getMem (posAddr .signer)).toNat = r.pos.val := by
    rw [written_clear mem (aligned_away room (by decide) (by decide) (Or.inl (by change 12710128 < _;have := room.ringLow;omega)))]
    exact hp
  refine ⟨u,st,⟨rfl,h.sp,go,rfl,?_,rfl,?_,rfl,?_,?_,written_node mem value⟩,
    rfl,SymState.regsPreserved rfl _ _,fun q hq => written_clear mem hq⟩
  · change (s.getReg .x18).toNat = i
    rw [h.counter,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change (s.getReg .x19).toNat = _
    rw [hd,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change s.getReg .x8+18446744073709551416#64 = _
    rw [h.frame];rfl
  · change s.getReg .x8+18446744073709551328#64 = _
    rw [h.frame];rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify
open LowerLeaf (slot_nat slot_access)
open BuildFrame (saved saveOffset)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 15 instructions, 15 ordinary cycles. -/
def ringPushCode : List (BitVec 32) := [
  0xea010113#32, 0x14113c23#32, 0x14813823#32, 0x14913423#32, 0x15213023#32,
  0x13313c23#32, 0x13413823#32, 0x13513423#32, 0x13613023#32, 0x11713c23#32,
  0x11813823#32, 0x11913423#32, 0x11a13023#32, 0x0fb13c23#32, 0x16010413#32]

shrincs_block ringPushRun := symRun {noAlias := true} ringPushCode 0x5860#64 15

theorem ringPush_at : CodeAt signImage 0x5860#64 ringPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def ringArgsCode : List (BitVec 32) := [
  0xeaa43423#32, 0x00c206b7#32, 0x9e068693#32, 0x10003537#32, 0x1405071b#32,
  0x00c1f7b7#32, 0x00053837#32, 0x000048b7#32, 0x00009537#32, 0x9c05031b#32,
  0x00668333#32]

shrincs_block ringArgsRun := symRun {noAlias := true} ringArgsCode 0x589c#64 11

theorem ringArgs_at : CodeAt signImage 0x589c#64 ringArgsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pushed (s : MachineState) := ringPushRun.res.toState s
def preSeeds (s : MachineState) := ringArgsRun.res.toState (pushed s)

def Saved (s u : MachineState) (fp : Word) := ∀ rr ∈ saved, u.getMem (back fp (saveOffset rr)) = s.getReg rr

theorem save_word {s : MachineState} {fp : Word} (sp : s.getReg .x2 = fp) (q : Word) :
    (pushed s).getMem q =
      if q = back fp 104 then s.getReg .x27 else if q = back fp 96 then s.getReg .x26 else
      if q = back fp 88 then s.getReg .x25 else if q = back fp 80 then s.getReg .x24 else
      if q = back fp 72 then s.getReg .x23 else if q = back fp 64 then s.getReg .x22 else
      if q = back fp 56 then s.getReg .x21 else if q = back fp 48 then s.getReg .x20 else
      if q = back fp 40 then s.getReg .x19 else if q = back fp 32 then s.getReg .x18 else
      if q = back fp 24 then s.getReg .x9 else if q = back fp 16 then s.getReg .x8 else
      if q = back fp 8 then s.getReg .x1 else s.getMem q := by
  simp only [pushed,Result.toState,SymState.toState_getMem,ringPushRun.res,memEval,Addr.eval,E.eval,sp]
  rfl

structure Prepared (s u : MachineState) (r : Route) (seed : Seed) (fp dst : Word) : Prop where
  prep : SeedInput u r seed fp 0
  saved : Saved s u fp
  resultSlot : u.getMem (back fp 344) = dst
  mem : ∀ q : Word, q.toNat < fp.toNat-344 ∨ fp.toNat ≤ q.toNat → u.getMem q = s.getMem q

theorem enter {s : MachineState} {r : Route} {seed : Seed} {fp dst : Word} (h : Input s r seed fp dst) :
    ∃ u, Steps signImage s 26 26 u ∧ Prepared s u r seed fp dst := by
  let t := pushed s
  let u := preSeeds s
  have low := h.space.ringLow
  have ob : ringPushRun.res.obligs s := by
    simp only [Result.obligs,ringPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    exact ⟨      slot_access h.space.toRoom (d:=104) (by decide) (by decide) (by decide),
      slot_access h.space.toRoom (d:=96) (by decide) (by decide) (by decide),
      slot_access h.space.toRoom (d:=88) (by decide) (by decide) (by decide),
      slot_access h.space.toRoom (d:=80) (by decide) (by decide) (by decide),
      slot_access h.space.toRoom (d:=72) (by decide) (by decide) (by decide),
      slot_access h.space.toRoom (d:=64) (by decide) (by decide) (by decide),
      slot_access h.space.toRoom (d:=56) (by decide) (by decide) (by decide),
      slot_access h.space.toRoom (d:=48) (by decide) (by decide) (by decide),
      slot_access h.space.toRoom (d:=40) (by decide) (by decide) (by decide),
      slot_access h.space.toRoom (d:=32) (by decide) (by decide) (by decide),
      slot_access h.space.toRoom (d:=24) (by decide) (by decide) (by decide),
      slot_access h.space.toRoom (d:=16) (by decide) (by decide) (by decide),
      slot_access h.space.toRoom (d:=8) (by decide) (by decide) (by decide)⟩
  have ht : Steps signImage s 15 15 t := symRun_sound ringPushRun ringPush_at s h.pc ob
  have tf : t.getReg .x8 = fp := by
    simp only [t,pushed,Result.toState,SymState.toState_getReg,ringPushRun.res,RegFile.get,E.eval,BinOp.eval,h.sp]
  have of : ringArgsRun.res.obligs t := by
    simp only [Result.obligs,ringArgsRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,tf]
    exact slot_access h.space.toRoom (d:=344) (by decide) (by decide) (by decide)
  have hu : Steps signImage t 11 11 u := symRun_sound ringArgsRun ringArgs_at t rfl of
  have md : ∀ q, u.getMem q = if q = back fp 344 then dst else t.getMem q := by
    intro q
    have d : t.getReg .x10 = dst := h.output
    dsimp only [u,preSeeds]
    rw [Result.toState,SymState.toState_getMem]
    simp only [ringArgsRun.res,memEval,Addr.eval,E.eval,show pushed s = t from rfl,tf,d,back]
    rfl
  have outside (q : Word) (hq : q.toNat < fp.toNat-344 ∨ fp.toNat ≤ q.toNat) : u.getMem q = s.getMem q := by
    have ne (d : ℕ) (hd : 8 ≤ d ∧ d ≤ 344) : q ≠ back fp d := by
      rw [ne_eq,BitVec.toNat_eq,slot_nat h.space.toRoom (by omega)]
      omega
    rw [md,if_neg (ne 344 (by decide)),show t.getMem q = (pushed s).getMem q from rfl,save_word h.sp]
    repeat' rw [if_neg (ne _ (by decide))]
  have sv : Saved s u fp := by
    intro rr hr
    have ne (d e : ℕ) (hd : d ≤ 344) (he : e ≤ 344) (hn : d ≠ e) : back fp d ≠ back fp e := by
      rw [ne_eq,BitVec.toNat_eq,slot_nat h.space.toRoom (by omega),slot_nat h.space.toRoom (by omega)]
      omega
    rw [md,show t.getMem _ = (pushed s).getMem _ from rfl,save_word h.sp]
    simp only [saved,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [saveOffset]
    all_goals repeat' first | rw [if_pos rfl] | rw [if_neg (ne _ _ (by decide) (by decide) (by decide))]
    all_goals simp only [if_true]
  have sp : u.getReg .x2 = ringStack fp := by change s.getReg .x2+18446744073709551264#64 = _;rw [h.sp];rfl
  refine ⟨u,ht.trans hu,⟨rfl,sp,tf,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩,sv,?_,outside⟩
  · rw [outside _ (Or.inl (by change 12710128 < _;omega))]
    exact h.route.position
  · rw [outside _ (Or.inl (by change 339536 < _;omega)),outside _ (Or.inl (by change 339544 < _;omega))]
    exact h.seed
  · rw [md,if_pos rfl]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 11 instructions, 11 ordinary cycles. -/
def seedSaveCode : List (BitVec 32) := [
  0xf5043503#32, 0xf4843583#32, 0xf4043603#32, 0xf3843283#32, 0x00a6bc23#32,
  0x00b6b823#32, 0x00c6b423#32, 0x0056b023#32, 0x02068693#32, 0x01170733#32,
  0xf6669ae3#32]

shrincs_block seedSaveRun := symRun {noAlias := true} seedSaveCode 0x592c#64 11

theorem seedSave_at : CodeAt signImage 0x592c#64 seedSaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def savedSeed (s : MachineState) := seedSaveRun.res.toState s
def SeedSaveWrites : List Reg := [.x5,.x10,.x11,.x12,.x13,.x14]

theorem seed_ptr_next (j : ℕ) : prfAt j+32#64 = prfAt (j+1) := by
  unfold prfAt
  rw [add_assoc]
  change prfBase + (BitVec.ofNat 64 (32*j)+BitVec.ofNat 64 32) = _
  rw [bv_ofNat_add,show 32*j+32=32*(j+1) by omega]

theorem seed_tag_next (j : ℕ) : seedTag j+16384#64 = seedTag (j+1) := by
  unfold seedTag
  change BitVec.ofNat 64 (268448064+16384*j)+BitVec.ofNat 64 16384 = _
  rw [bv_ofNat_add,show 268448064+16384*j+16384=268448064+16384*(j+1) by omega]

structure SeedSaved (s u : MachineState) (j : ℕ) (a : Answer) : Prop where
  pc : u.pc = if j+1 = 1102 then 0x5958 else 0x58c8
  pointer : u.getReg .x13 = prfAt (j+1)
  tag : u.getReg .x14 = seedTag (j+1)
  value : AnswerAt u (prfAt j) a
  regs : RegsPreserved SeedSaveWrites s u
  mem : ∀ q : Word, WordRange q (prfAt j) 32 → u.getMem q = s.getMem q

theorem seed_save {s v : MachineState} {r : Route} {seed : Seed} {fp : Word} {j : ℕ} {a : Answer}
    (h : SeedInput s r seed fp j) (r' : Room fp) (hj : j < 1102) (w : SeedReply s v fp a) :
    ∃ u, Steps signImage v 11 11 u ∧ SeedSaved v u j a := by
  let u := savedSeed v
  have frame := (w.regs .x8 (by decide)).trans h.frame
  have addr := (w.regs .x13 (by decide)).trans h.addr
  have head := (w.regs .x14 (by decide)).trans h.head
  have incr := (w.regs .x17 (by decide)).trans h.unit
  have stop := (w.regs .x6 (by decide)).trans h.limit
  have p0 : (prfAt j).toNat = 12712416+32*j := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero,Nat.mul_zero] using prf_nat hj.le (by decide : 0<4)
  have p1 : (prfAt j+8#64).toNat = 12712416+32*j+8 := prf_nat hj.le (by decide : 1<4)
  have p2 : (prfAt j+16#64).toNat = 12712416+32*j+16 := prf_nat hj.le (by decide : 2<4)
  have p3 : (prfAt j+24#64).toNat = 12712416+32*j+24 := prf_nat hj.le (by decide : 3<4)
  have ob : seedSaveRun.res.obligs v := by
    simp only [Result.obligs,seedSaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,frame,addr,
      show (0#64) = (0:Word) from rfl,add_zero]
    refine ⟨?_,?_,?_,?_,LowerLeaf.slot_access r'.toRoom (d:=200) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access r'.toRoom (d:=192) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access r'.toRoom (d:=184) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access r'.toRoom (d:=176) (by decide) (by decide) (by decide)⟩ <;>
      apply accessValid_of_nat <;> (first | rw [p0] | rw [p1] | rw [p2] | rw [p3]) <;>
      (try unfold MEMORY_BYTES) <;> omega
  have hu : Steps signImage v 11 11 u := symRun_sound seedSaveRun seedSave_at v w.pc ob
  have pp (i : ℕ) (hi : i ≤ 1102) : (prfAt i).toNat = 12712416+32*i := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero,Nat.mul_zero] using prf_nat hi (by decide : 0<4)
  have test : v.getReg .x13+32#64 = v.getReg .x6 ↔ j+1 = 1102 := by
    rw [addr,stop,seed_ptr_next,BitVec.toNat_eq,pp _ (by omega),pp _ le_rfl]
    omega
  have get (d : ℕ) (hd : d < 4) : v.getMem (back fp (200-8*d)) = replyWord a d := by
    rw [← slot_add (d:=200) (by decide) (by omega)]
    exact w.words d hd
  have x0 : v.getMem (fp+18446744073709551416#64) = replyWord a 0 := get 0 (by decide)
  have x1 : v.getMem (fp+18446744073709551424#64) = replyWord a 1 := get 1 (by decide)
  have x2 : v.getMem (fp+18446744073709551432#64) = replyWord a 2 := get 2 (by decide)
  have x3 : v.getMem (fp+18446744073709551440#64) = replyWord a 3 := get 3 (by decide)
  have mem (q : Word) : u.getMem q =
     if q = prfAt j then replyWord a 0 else
     if q = prfAt j+8#64 then replyWord a 1 else
     if q = prfAt j+16#64 then replyWord a 2 else
     if q = prfAt j+24#64 then replyWord a 3 else v.getMem q := by
    dsimp only [u,savedSeed]
    rw [Result.toState,SymState.toState_getMem]
    simp only [seedSaveRun.res,memEval,Addr.eval,E.eval,BinOp.eval,addr,frame,x0,x1,x2,x3,
      show (0#64) = (0:Word) from rfl,add_zero]
  have data : AnswerAt u (prfAt j) a := by
    have ne {i k : ℕ} (hi : i < 4) (hk : k < 4) (e : i ≠ k) :
        prfAt j+BitVec.ofNat 64 (8*i) ≠ prfAt j+BitVec.ofNat 64 (8*k) := by
      rw [ne_eq,BitVec.toNat_eq,prf_nat hj.le hi,prf_nat hj.le hk]
      omega
    have a10 : prfAt j+8#64 ≠ prfAt j := by
      simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using ne (by decide : 1<4) (by decide : 0<4) (by decide)
    have a20 : prfAt j+16#64 ≠ prfAt j := by
      simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using ne (by decide : 2<4) (by decide : 0<4) (by decide)
    have a30 : prfAt j+24#64 ≠ prfAt j := by
      simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using ne (by decide : 3<4) (by decide : 0<4) (by decide)
    intro i hi
    interval_cases i
    · rw [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero,mem,if_pos rfl]
    · rw [show BitVec.ofNat 64 (8*1) = 8#64 from rfl,mem,if_neg a10,if_pos rfl]
    · rw [show BitVec.ofNat 64 (8*2) = 16#64 from rfl,mem,if_neg a20,
        if_neg (ne (by decide : 2<4) (by decide : 1<4) (by decide)),if_pos rfl]
    · rw [show BitVec.ofNat 64 (8*3) = 24#64 from rfl,mem,if_neg a30,
        if_neg (ne (by decide : 3<4) (by decide : 1<4) (by decide)),
        if_neg (ne (by decide : 3<4) (by decide : 2<4) (by decide)),if_pos rfl]
  refine ⟨u,hu,?_,?_,?_,data,SymState.regsPreserved rfl _ _,?_⟩
  · simp only [u,savedSeed,Result.toState,SymState.toState_pc,seedSaveRun.res,E.eval,BinOp.eval,CmpOp.eval,
      bne_iff_ne,ne_eq,test,ite_not]
    rfl
  · change v.getReg .x13+32#64 = _
    rw [addr,seed_ptr_next]
  · change v.getReg .x14+v.getReg .x17 = _
    rw [head,incr]
    exact seed_tag_next j
  · intro q hq
    unfold WordRange at hq
    rw [p0] at hq
    rw [mem,if_neg (by rw [BitVec.toNat_eq,p0];omega),if_neg (by rw [BitVec.toNat_eq,p1];omega),
      if_neg (by rw [BitVec.toNat_eq,p2];omega),if_neg (by rw [BitVec.toNat_eq,p3];omega)]

structure SeedTable (s u : MachineState) (r : Route) (seed : Seed) (fp : Word) (j : ℕ)
    (prf : ℕ → Answer) : Prop where
  args : SeedInput u r seed fp j
  data : ∀ i < j, AnswerAt u (prfAt i) (prf i)
  frame : ∀ q : Word, (q.toNat < fp.toNat-264 ∨ fp.toNat-168 ≤ q.toNat) →
    (q.toNat < 12712416 ∨ 12712416+32*j ≤ q.toNat) → u.getMem q = s.getMem q

theorem seed_one {o s : MachineState} {r : Route} {seed : Seed} {fp : Word} {j : ℕ} {prf : ℕ → Answer}
    (r' : Room fp) (hj : j < 1102) (h : SeedTable o s r seed fp j prf) :
    Within signImage s (pairSeed ask r seed j) 165
      (fun u a => SeedTable o u r seed fp (j+1) (fun i => if i=j then a else prf i)) := by
  refine (seed_hash h.args r' hj).suffix_steps (e:=11) ?_
  intro v a w
  obtain ⟨u,hu,done⟩ := seed_save h.args r' hj w
  have lo := r'.ringLow
  have p0 : (prfAt j).toNat = 12712416+32*j := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero,Nat.mul_zero] using prf_nat hj.le (by decide : 0<4)
  have keep (q : Word) (rq : WordRange q (prfAt j) 32) (sq : q.toNat < fp.toNat-264 ∨ fp.toNat-168 ≤ q.toNat) :
      u.getMem q = s.getMem q := (done.mem q rq).trans (w.mem q sq)
  have same (q : Word) (hq : q.toNat < 12712416) : u.getMem q = s.getMem q :=
    keep q (Or.inl (by omega)) (Or.inl (by omega))
  have reg (rr : Reg) (hp : rr ∉ SeedSaveWrites) (hw : rr ∉ SeedWrites) :
      u.getReg rr = s.getReg rr := (done.regs rr hp).trans (w.regs rr hw)
  refine ⟨u,11,11,hu,le_rfl,le_rfl,⟨done.pc,(reg _ (by decide) (by decide)).trans h.args.stack,
    (reg _ (by decide) (by decide)).trans h.args.frame,done.pointer,done.tag,
    (reg _ (by decide) (by decide)).trans h.args.posReg,(reg _ (by decide) (by decide)).trans h.args.seedReg,
    (reg _ (by decide) (by decide)).trans h.args.unit,(reg _ (by decide) (by decide)).trans h.args.limit,?_,?_⟩,?_,?_⟩
  · rw [same _ (by decide)];exact h.args.pos
  · rw [same _ (by decide),same _ (by decide)];exact h.args.key
  · intro i hi d hd
    by_cases e : i=j
    · subst i
      rw [if_pos rfl]
      exact done.value d hd
    · have lt : i < j := by omega
      have loc := prf_nat (show i ≤ 1102 by omega) hd
      rw [if_neg e,keep _ (Or.inl (by omega)) (Or.inl (by omega))]
      exact h.data i lt d hd
  · intro q hs he
    exact (keep q (by unfold WordRange;omega) hs).trans (h.frame q hs (by omega))

theorem seed_table {s : MachineState} {r : Route} {seed : Seed} {fp : Word}
    (r' : Room fp) (h : SeedInput s r seed fp 0) :
    Within signImage s (table (pairSeed ask r seed) 1102) 181830
      (fun u prf => SeedTable s u r seed fp 1102 prf) := by
  refine (table_sim (R:=fun j prf u => SeedTable s u r seed fp j prf) (e:=fun _ => 165) 1102 ⟨h,fun i z => (Nat.not_lt_zero i z).elim,fun _ _ _ => rfl⟩
    (fun _ _ _ hi v => seed_one r' hi v)).weaken ?_ (fun _ _ z => z)
  change ((List.range 1102).map (Function.const ℕ 165)).sum ≤ _
  rw [List.map_const,List.sum_replicate,List.length_range]
  decide

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify
open KeyRoot (Within)
open LowerLeaf (slot_nat)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem route_word {i : ℕ} (hi : i < 199) : (Routing.cell routeBase i).toNat = 12710200+8*i := by
  unfold Routing.cell routeBase
  simp only [Routing.Caller.base,BitVec.toNat_add,BitVec.toNat_ofNat,show (12710200:Word).toNat = 12710200 from rfl]
  omega

theorem RouteMemory.keep {s u : MachineState} {r : Route} {fp : Word} (room : Room fp)
    (h : RouteMemory s r)
    (keep : ∀ q : Word, BeforeFrame fp q →
      (q.toNat < 12712416 ∨ 12853424 ≤ q.toNat) → u.getMem q = s.getMem q) :
    RouteMemory u r := by
  have far := room.ringLow
  have high := room.high
  have fix (q : Word) (hq : q.toNat < 12712416) : u.getMem q = s.getMem q :=
    keep q (Or.inl (by omega)) (Or.inl hq)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [fix _ (by decide)];exact h.position
  · rw [fix _ (by decide)];exact h.direction
  · rw [fix _ (by decide)];exact h.index
  · intro l hl
    rw [fix _ (by rw [route_word (by omega)];omega)]
    exact h.sibling l hl
  · intro l hl
    rw [fix _ (by rw [route_word (by omega)];omega)]
    exact h.depth l hl
  · intro l hlo hhi
    have a : (Routing.halfAddr (Routing.Caller.tab .signer) l).toNat = 16774028+2*l := by
      unfold Routing.halfAddr Routing.Caller.tab
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (16774028:Word).toNat = 16774028 from rfl]
      omega
    have b : (alignToDword (Routing.halfAddr (Routing.Caller.tab .signer) l)).toNat =
      (16774028+2*l)/8*8 := by rw [alignToDword_toNat,a]; omega
    have lower : 16774024 ≤ (alignToDword (Routing.halfAddr (Routing.Caller.tab .signer) l)).toNat := by omega
    unfold MachineState.getHalfword
    rw [keep _ (Or.inr (by omega)) (Or.inr (by omega))]
    exact h.seam l hlo hhi

structure Seeded (s u : MachineState) (r : Route) (seed : Seed) (fp dst : Word) (prf : ℕ → Answer) : Prop where
  seeds : SeedInput u r seed fp 1102
  table : ∀ i < 1102, AnswerAt u (prfAt i) (prf i)
  route : RouteMemory u r
  saved : Saved s u fp
  output : u.getMem (back fp 344) = dst
  mem : ∀ q : Word, BeforeFrame fp q → (q.toNat < 12712416 ∨ 12747680 ≤ q.toNat) → u.getMem q = s.getMem q

theorem through_seeds {s : MachineState} {r : Route} {seed : Seed} {fp dst : Word} (h : Input s r seed fp dst) :
    Within signImage s (table (pairSeed ask r seed) 1102) 181856
      (fun u prf => Seeded s u r seed fp dst prf) := by
  obtain ⟨t,ht,p⟩ := enter h
  have run := Within.prefix_steps ht (seed_table h.space p.prep) (e:=26) le_rfl le_rfl
  refine run.weaken le_rfl ?_
  intro u prf w
  have frame (q : Word) (hq : BeforeFrame fp q) (h' : q.toNat < 12712416 ∨ 12747680 ≤ q.toNat) :
      u.getMem q = s.getMem q := by
    unfold BeforeFrame at hq
    exact (w.frame q (by omega) (by omega)).trans (p.mem q (by omega))
  have room := h.space.ringLow
  have sames (q : Word) (hq : fp.toNat-104 ≤ q.toNat) : u.getMem q = t.getMem q :=
    w.frame q (Or.inr (by omega)) (Or.inr (by omega))
  refine ⟨w.args,w.data,h.route.keep h.space (fun q hq e => frame q hq (by omega)),?_,?_,frame⟩
  · intro rr hr
    have b : BuildFrame.saveOffset rr ≤ 104 := by cases rr <;> decide
    exact (sames _ (by rw [slot_nat h.space.toRoom (by omega)];omega)).trans (p.saved rr hr)
  · exact (w.frame _ (Or.inl (by rw [slot_nat h.space.toRoom (by decide)];omega))
      (Or.inr (by rw [slot_nat h.space.toRoom (by decide)];omega))).trans p.resultSlot

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def CellWrites : List Reg := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x19,.x28,.x29,.x30,.x31]

theorem BottomCursor.move {s u : MachineState} {fp : Word} {i : ℕ} (h : BottomCursor s fp i)
    (e : RegsPreserved CellWrites s u) : BottomCursor u fp i :=
  ⟨(e _ (by decide)).trans h.frame,(e _ (by decide)).trans h.sp,(e _ (by decide)).trans h.counter,
    (e _ (by decide)).trans h.stop,(e _ (by decide)).trans h.target,(e _ (by decide)).trans h.highMask,
    (e _ (by decide)).trans h.modulus,(e _ (by decide)).trans h.step,(e _ (by decide)).trans h.tag⟩

def BottomQuiet (fp q : Word) : Prop :=
  q.toNat < fp.toNat-496 ∨ (fp.toNat-352 ≤ q.toNat ∧ q.toNat < fp.toNat-288) ∨ fp.toNat-104 ≤ q.toNat

theorem bottom_quiet {fp q : Word} {d : ℕ} (room : Room fp)
    (hq : BottomQuiet fp q) (hd : 136 ≤ d) (hu : d ≤ 288) :
    untouched q (back fp d) := by
  apply aligned_away room (by omega) (by omega)
  unfold BottomQuiet at hq
  have low := room.ringLow
  omega

theorem quiet_walk {s u : MachineState} {fp q : Word} {src dst : ℕ} {x : Node}
    (r : Room fp) (h : WalkReturn s u fp src dst x) (hq : BottomQuiet fp q)
    (hs : 136 ≤ src ∧ src ≤ 288) (ht : 136 ≤ dst ∧ dst ≤ 288) : u.getMem q = s.getMem q :=
  h.mem q (by unfold AwayWalk;unfold BottomQuiet at hq;omega)
    (bottom_quiet r hq hs.1 hs.2) (bottom_quiet r hq ht.1 ht.2)

theorem quiet_before {fp q : Word} (h : BeforeFrame fp q) : BottomQuiet fp q := by
  unfold BottomQuiet
  unfold BeforeFrame at h
  omega

theorem digit_limb_nat {l : ℕ} (h : l < 51) :
    (digitAt l).toNat = 1887488+24*l ∧ (digitAt l+8#64).toNat = 1887488+24*l+8 ∧
      (digitAt l+16#64).toNat = 1887488+24*l+16 := by
  have e : ∀ d < 3, (digitAt l+BitVec.ofNat 64 (8*d)).toNat = 1887488+24*l+8*d := fun _ hd => digit_nat h hd
  exact ⟨by simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero,Nat.mul_zero] using e 0 (by decide),
    e 1 (by decide),e 2 (by decide)⟩

theorem digit_untouched {q : Word} {l : ℕ} (hl : l < 51)
    (hq : q.toNat < 1887488+24*l ∨ 1887488+24*(l+1) ≤ q.toNat) : untouched q (digitAt l) := by
  obtain ⟨lo,mid,hi⟩ := digit_limb_nat hl
  refine ⟨?_,?_,?_⟩ <;> rw [ne_eq,BitVec.toNat_eq]
  · rw [lo];omega
  · rw [mid];omega
  · rw [hi];omega

structure BottomProduced (s u : MachineState) (r : Route) (fp : Word) (i : ℕ) (a : Tapered.Saved) : Prop where
  pc : u.pc = if i+1 = 2203 then 0x5b44 else 0x5a9c
  cursor : BottomCursor u fp (i+1)
  row : u.getReg .x20 = cellsBase false
  pick : u.getReg .x25 = 0xc1f000
  posReg : u.getReg .x26 = 0xc1f000
  node : NodeAt u (ringAt false i) a.endpoint
  cut : i = r.index 49 → NodeAt u (digitAt 1) a.cut
  memory : ∀ q : Word, BottomQuiet fp q → WordRange q (ringAt false i) 24 →
    (i ≠ r.index 49 ∨ untouched q (digitAt 1)) → u.getMem q = s.getMem q

theorem bottom_cell {s : MachineState} {r : Route} {fp : Word} {i : ℕ} {prf : ℕ → Answer}
    (room : Room fp) (hi : i < 2203) (h : BottomReady s fp i) (view : RouteMemory s r)
    (seed : AnswerAt s (prfAt (i/2)) (prf (i/2))) :
    Within signImage s (bottomCell ask r prf i) 1486 (fun u a => BottomProduced s u r fp i a) := by
  have far := room.ringLow
  have posQ : BottomQuiet fp (posAddr .signer) := by left;change 12710128 < _; omega
  have idxQ : BottomQuiet fp (Routing.cell routeBase 99) := by left;change 12710992 < _;omega
  have posD : untouched (posAddr .signer) (digitAt 1) := digit_untouched (by decide) (Or.inr (by decide))
  have depth : (s.getMem (Routing.cell routeBase 198)).toNat = (r.depth 49).val := view.depth 49 (by decide)
  let a := (r.depth 49).val
  have al : a < 7 := (r.depth 49).isLt
  have hv := typed_site (r:=r) (l:=49) (i:=i) (op:=2) (by decide) hi (by decide)
  obtain ⟨t,j,ht,hj,first⟩ := call_first h hi room view.position depth seed
  have fi : WalkInput t (terminal r i) 0 (0+(6-a)) fp 136 200 (halfAnswer (prf (i/2)) i) := by
    simpa only [Nat.zero_add,a] using first.call
  have run :=
    (Within.prefix_steps ht (local_walk room hv (by omega : 0+(6-a) ≤ 6)
      (src:=136) (dst:=200) (by decide) (by decide) fi) (e:=31) hj hj)
  unfold bottomCell save
  simp only [bind_assoc,pure_bind]
  refine (run.bind (e:=43+11+12+191*a+157+32) ?_).weaken (by omega) (fun _ _ p => p)
  intro v cut vwalk
  have fregs : RegsPreserved CellWrites s v :=
    first.regs.trans vwalk.regs (by decide) (by decide)
  have pcv := vwalk.pc.trans (congrArg (fun x => x &&& ~~~1#64) first.ret)
  have stable (q : Word) (hq : BottomQuiet fp q) : v.getMem q = s.getMem q :=
    (quiet_walk room vwalk hq (by decide) (by decide)).trans
      (first.mem q (bottom_quiet room hq (by decide) (by decide)))
  have prep : CutIn v r fp i cut :=
    ⟨pcv,(fregs _ (by decide)).trans h.loop.frame,(fregs _ (by decide)).trans h.loop.counter,
      (fregs _ (by decide)).trans h.pick,(congrArg BitVec.toNat (stable _ idxQ)).trans view.index,vwalk.value⟩
  obtain ⟨w,k,hw,hk,saved⟩ := publish_cut prep room hi
  have bregs : RegsPreserved CellWrites s w := fregs.trans saved.regs (by decide) (by decide)
  have stop : w.getReg .x19 = BitVec.ofNat 64 (6-a) := ((saved.regs _ (by decide)).trans (vwalk.regs _ (by decide))).trans first.stop
  have wpos : (w.getMem (posAddr .signer)).toNat = r.pos.val :=
    (congrArg BitVec.toNat ((saved.mem _ (Or.inr posD)).trans (stable _ posQ))).trans view.position
  obtain ⟨v',hv',last⟩ := call_private_last room saved.pc (h.loop.move bregs) stop hi wpos saved.value
  have li : WalkInput v' (terminal r i) (6-a) ((6-a)+a) fp 200 288 cut := by
    simpa only [show (6-a)+a = 6 by omega,a] using last.call
  have pop := local_walk room hv (by omega : (6-a)+a ≤ 6)
    (src:=200) (dst:=288) (by decide) (by decide) li
  refine Within.prefix_steps hw (Within.prefix_steps hv' (pop.bind (e:=157+32) ?_) (e:=12) le_rfl le_rfl)
    (e:=11) hk hk |>.weaken (by omega) (fun _ _ z => z)
  intro endNode endpoint ends
  have eregs : RegsPreserved CellWrites s endNode :=
    bregs.trans (last.regs.trans ends.regs (c:=CellWrites) (by decide) (by decide))
      (fun _ hq => hq) (fun _ hq => hq)
  have final (q : Word) (hq : BottomQuiet fp q) (hd : i ≠ r.index 49 ∨ untouched q (digitAt 1)) :
      endNode.getMem q = s.getMem q :=
    (quiet_walk room ends hq (by decide) (by decide)).trans
      ((last.mem q (bottom_quiet room hq (by decide) (by decide))).trans ((saved.mem q hd).trans (stable q hq)))
  have arg : BottomInput endNode r fp i endpoint :=
    ⟨ends.pc.trans (congrArg (fun x => x &&& ~~~1#64) last.link),(eregs _ (by decide)).trans h.loop.frame,
      (eregs _ (by decide)).trans h.loop.sp,(eregs _ (by decide)).trans h.posReg,
      (congrArg BitVec.toNat (final _ posQ (Or.inr posD))).trans view.position,
      (eregs _ (by decide)).trans h.loop.tag,ends.value⟩
  refine ((bottom_hash room hi arg).suffix_steps (e:=32) ?_).map
    (fun q => (⟨reduce chainRadix q,cut⟩ : Tapered.Saved)) (fun _ _ z => z)
  intro x reply got
  have more : RegsPreserved CellWrites s x := eregs.trans got.regs (fun _ z => z) (by decide)
  obtain ⟨y,hy,done⟩ := bottom_store room hi (h.loop.move more) got.pc got.value
  have after (q : Word) (hq : BottomQuiet fp q) (hr : WordRange q (ringAt false i) 24) :
      y.getMem q = w.getMem q :=
    (done.mem q hr).trans ((got.mem q (by unfold BottomQuiet at hq;omega)).trans
      ((quiet_walk room ends hq (by decide) (by decide)).trans
        (last.mem q (bottom_quiet room hq (by decide) (by decide)))))
  refine ⟨y,26,32,hy,by decide,le_rfl,done.pc,done.next,
    (done.regs _ (by decide)).trans ((more _ (by decide)).trans h.row),
    (done.regs _ (by decide)).trans ((more _ (by decide)).trans h.pick),
    (done.regs _ (by decide)).trans ((more _ (by decide)).trans h.posReg),
    done.node,?_,?_⟩
  · intro matchIndex
    apply move_node _ (saved.stored matchIndex)
    intro q hq
    have hn : q.toNat ≤ 1887528 := by
      rcases hq with hq|hq|hq <;> rw [hq] <;> decide
    exact after q (by left;omega) (Or.inl (by
      have p := ring_nat (b:=false) hi (d:=0) (by decide)
      rw [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] at p
      rw [show (cellsBase false).toNat = 12747680 from rfl] at p
      omega))
  · intro q hq hr hd
    exact (after q hq hr).trans ((saved.mem q hd).trans (stable q hq))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat)
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem ring_start_nat {b : Bool} {i : ℕ} (hi : i < 2203) :
    (ringAt b i).toNat = (cellsBase b).toNat+24*i := by
  simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero,Nat.mul_zero]
    using ring_nat (b:=b) hi (d:=0) (by decide)

theorem ring_limb_nat {b : Bool} {i : ℕ} (hi : i < 2203) :
    (ringAt b i).toNat = (cellsBase b).toNat+24*i ∧
    (ringAt b i+8#64).toNat = (cellsBase b).toNat+24*i+8 ∧
    (ringAt b i+16#64).toNat = (cellsBase b).toNat+24*i+16 :=
  ⟨ring_start_nat hi,ring_nat hi (by decide : 1<3),ring_nat hi (by decide : 2<3)⟩

theorem BottomQuiet.row {fp q : Word} (room : Room fp) {b : Bool} {j : ℕ} (hj : j < 2203)
    (hq : q = ringAt b j ∨ q = ringAt b j+8#64 ∨ q = ringAt b j+16#64) :
    BottomQuiet fp q := by
  left
  have low := room.ringLow
  obtain ⟨a,b',c⟩ := ring_limb_nat (b:=b) hj
  cases b <;>
    simp only [show (cellsBase false).toNat = 12747680 from rfl,show (cellsBase true).toNat = 12800552 from rfl] at a b' c <;>
    rcases hq with hq|hq|hq <;> rw [hq] <;> omega

theorem BottomQuiet.digit {fp q : Word} (room : Room fp) {j : ℕ} (hj : j < 51)
    (hq : q = digitAt j ∨ q = digitAt j+8#64 ∨ q = digitAt j+16#64) :
    BottomQuiet fp q := by
  left
  have low := room.ringLow
  obtain ⟨a,b,c⟩ := digit_limb_nat hj
  rcases hq with hq|hq|hq <;> rw [hq] <;> omega

theorem bottom_old_cell {s u : MachineState} {r : Route} {fp : Word} {i j : ℕ} {a : Tapered.Saved} {v : Node}
    (room : Room fp) (hi : i < 2203) (hj : j < i) (run : BottomProduced s u r fp i a)
    (node : NodeAt s (ringAt false j) v) : NodeAt u (ringAt false j) v := by
  apply move_node _ node
  intro q hq
  have b : (cellsBase false).toNat = 12747680 := rfl
  obtain ⟨p0,p1,p2⟩ := ring_limb_nat (b:=false) (by omega : j < 2203)
  have low : 12747680 ≤ q.toNat := by rcases hq with hq|hq|hq <;> rw [hq] <;> omega
  have high : q.toNat < (ringAt false i).toNat := by
    rw [ring_start_nat hi]
    rcases hq with hq|hq|hq <;> rw [hq] <;> omega
  exact run.memory q (BottomQuiet.row room (by omega) hq) (.inl high) (.inr (digit_untouched (by decide) (.inr (by omega))))

theorem RouteMemory.keep_routing {s u : MachineState} {r : Route} {fp : Word} (room : Room fp)
    (h : RouteMemory s r)
    (keep : ∀ q : Word, 12710128 ≤ q.toNat → BeforeFrame fp q →
      (q.toNat < 12712416 ∨ 12853424 ≤ q.toNat) → u.getMem q = s.getMem q) :
    RouteMemory u r := by
  have far := room.ringLow
  have high := room.high
  have fix (q : Word) (lo : 12710128 ≤ q.toNat) (hq : q.toNat < 12712416) : u.getMem q = s.getMem q :=
    keep q lo (Or.inl (by omega)) (Or.inl hq)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [fix _ (by decide) (by decide)];exact h.position
  · rw [fix _ (by decide) (by decide)];exact h.direction
  · rw [fix _ (by decide) (by decide)];exact h.index
  · intro l hl
    rw [fix _ (by rw [route_word (by omega)];omega) (by rw [route_word (by omega)];omega)]
    exact h.sibling l hl
  · intro l hl
    rw [fix _ (by rw [route_word (by omega)];omega) (by rw [route_word (by omega)];omega)]
    exact h.depth l hl
  · intro l hlo hhi
    have a : (Routing.halfAddr (Routing.Caller.tab .signer) l).toNat = 16774028+2*l := by
      unfold Routing.halfAddr Routing.Caller.tab
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (16774028:Word).toNat = 16774028 from rfl]
      omega
    have b : (alignToDword (Routing.halfAddr (Routing.Caller.tab .signer) l)).toNat =
      (16774028+2*l)/8*8 := by rw [alignToDword_toNat,a]; omega
    have lower : 16774024 ≤ (alignToDword (Routing.halfAddr (Routing.Caller.tab .signer) l)).toNat := by omega
    unfold MachineState.getHalfword
    rw [keep _ (by omega) (Or.inr (by omega)) (Or.inr (by omega))]
    exact h.seam l hlo hhi

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure BottomProgress (s u : MachineState) (r : Route) (fp : Word) (prf : ℕ → Answer)
    (i : ℕ) (xs : ℕ → Tapered.Saved) : Prop where
  pc : u.pc = if i = 2203 then 0x5b44 else 0x5a9c
  cursor : BottomCursor u fp i
  row : u.getReg .x20 = cellsBase false
  pick : u.getReg .x25 = 0xc1f000
  posReg : u.getReg .x26 = 0xc1f000
  cells : ∀ j < i, NodeAt u (ringAt false j) (xs j).endpoint
  cut : r.index 49 < i → NodeAt u (digitAt 1) (xs (r.index 49)).cut
  route : RouteMemory u r
  prfs : ∀ j < 1102, AnswerAt u (prfAt j) (prf j)
  mem : ∀ q : Word, BottomQuiet fp q → (q.toNat < 12747680 ∨ 12800552 ≤ q.toNat) →
    untouched q (digitAt 1) → u.getMem q = s.getMem q

theorem bottom_progress_step {s t : MachineState} {r : Route} {fp : Word} {prf : ℕ → Answer}
    {i : ℕ} {xs : ℕ → Tapered.Saved} (room : Room fp) (hi : i < 2203) (h : BottomProgress s t r fp prf i xs) :
    Within signImage t (bottomCell ask r prf i) 1486
      (fun u a => BottomProgress s u r fp prf (i+1) (fun j => if j=i then a else xs j)) := by
  have ready : BottomReady t fp i := ⟨h.pc.trans (if_neg (by omega)),h.cursor,h.row,h.pick,h.posReg⟩
  refine (bottom_cell room hi ready h.route (h.prfs _ (by omega))).weaken le_rfl ?_
  intro u a run
  have lo := room.ringLow
  have zone (q : Word) (hq : q.toNat < 12747680 ∨ 12800552 ≤ q.toNat) : WordRange q (ringAt false i) 24 := by
    unfold WordRange
    rw [ring_start_nat hi,show (cellsBase false).toNat = 12747680 from rfl]
    omega
  have keep (q : Word) (hq : BottomQuiet fp q) (hr : q.toNat < 12747680 ∨ 12800552 ≤ q.toNat)
      (hd : untouched q (digitAt 1)) : u.getMem q = t.getMem q :=
    run.memory q hq (zone q hr) (.inr hd)
  refine ⟨run.pc,run.cursor,run.row,run.pick,run.posReg,?_,?_,?_,?_,
    fun q hq hr hd => (keep q hq hr hd).trans (h.mem q hq hr hd)⟩
  · intro j hj
    by_cases e : j=i
    · subst j
      rw [if_pos rfl]
      exact run.node
    · rw [if_neg e]
      exact bottom_old_cell room hi (by omega : j < i) run (h.cells _ (by omega))
  · intro hj
    by_cases e : r.index 49=i
    · simpa only [if_pos e] using run.cut e.symm
    · simp only [if_neg e]
      apply move_node _ (h.cut (by omega))
      intro q hq
      have n : q.toNat < 12747680 := by rcases hq with hq|hq|hq <;> rw [hq] <;> decide
      exact run.memory q (BottomQuiet.digit room (by decide) hq) (zone q (.inl n)) (.inl (Ne.symm e))
  · apply h.route.keep_routing room
    intro q qlo hq ha
    exact keep q (quiet_before hq) (by omega) (digit_untouched (by decide) (.inr (by omega)))
  · intro j hj d hd
    have e := prf_nat (by omega : j ≤ 1102) hd
    rw [keep _ (by left;omega) (.inl (by omega)) (digit_untouched (by decide) (.inr (by omega)))]
    exact h.prfs j hj d hd

theorem table_charge_constant (n e : ℕ) : ((List.range n).map (fun _ => e)).sum = e*n := by
  change ((List.range n).map (Function.const ℕ e)).sum = _
  rw [List.map_const,List.length_range,List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_comm]

theorem bottom_table {s : MachineState} {r : Route} {fp : Word} {prf : ℕ → Answer}
    (room : Room fp) (initial : BottomProgress s s r fp prf 0 (fun _ => default)) :
    Within signImage s (table (bottomCell ask r prf) 2203) (1486*2203)
      (fun u xs => BottomProgress s u r fp prf 2203 xs) := by
  have out := table_sim (s:=s) (f:=bottomCell ask r prf) (R:=fun j ys t => BottomProgress s t r fp prf j ys) (e:=fun _ => 1486) 2203 initial
    (fun _ _ _ hi step => bottom_progress_step room hi step)
  rw [table_charge_constant] at out
  exact out

structure BottomRow (s u : MachineState) (r : Route) (fp dst : Word) (row : Row) : Prop where
  pc : u.pc = 0x5b44
  frame : u.getReg .x8 = fp
  stack : u.getReg .x2 = ringStack fp
  rowPtr : u.getReg .x20 = cellsBase false
  mask : u.getReg .x21 = 0x1ffffffffffffff
  cells : ∀ i < 2203, NodeAt u (ringAt false i) (row.cells i).endpoint
  privateCut : NodeAt u (digitAt 1) row.proof.privateCut
  route : RouteMemory u r
  saved : Saved s u fp
  output : u.getMem (back fp 344) = dst
  mem : ∀ q : Word, BeforeFrame fp q → (q.toNat < 12712416 ∨ 12800552 ≤ q.toNat) →
    untouched q (digitAt 1) → u.getMem q = s.getMem q

def bottomProgram (r : Route) (seed : Seed) : OracleComp HashSpec Row :=
  table (pairSeed ask r seed) 1102 >>= fun prf =>
    (fun xs => (⟨xs,⟨(xs (r.index 49)).cut,fun _ => 0⟩⟩ : Row)) <$> table (bottomCell ask r prf) 2203

theorem through_bottom_tabled {s : MachineState} {r : Route} {seed : Seed} {fp dst : Word} (h : Input s r seed fp dst) :
    Within signImage s (bottomProgram r seed) (181856+15+1486*2203) (fun u row => BottomRow s u r fp dst row) := by
  unfold bottomProgram
  refine ((through_seeds h).bind (e:=15+1486*2203) ?_).weaken (by omega) (fun _ _ z => z)
  intro t prf seedStep
  obtain ⟨w,hw,ready,hm,_⟩ := start_bottom seedStep.seeds
  have eq (q : Word) : w.getMem q = t.getMem q := congrFun hm q
  have start : BottomProgress w w r fp prf 0 (fun _ => default) :=
    ⟨ready.pc,ready.loop,ready.row,ready.pick,ready.posReg,fun _ e => (Nat.not_lt_zero _ e).elim,
      fun e => (Nat.not_lt_zero _ e).elim,seedStep.route.keep h.space (fun q _ _ => eq q),
      fun j hj d hd => (eq _).trans (seedStep.table j hj d hd),fun _ _ _ _ => rfl⟩
  refine Within.prefix_steps hw ((bottom_table h.space start).map
    (fun xs => (⟨xs,⟨(xs (r.index 49)).cut,fun _ => 0⟩⟩ : Row)) ?_) (e:=15) le_rfl le_rfl
  intro u xs done
  have far := h.space.ringLow
  have save (d : ℕ) (hd : d ≤ 104) : u.getMem (back fp d) = t.getMem (back fp d) := by
    have n := slot_nat h.space.toRoom (d:=d) (by omega)
    exact (done.mem _ (.inr (.inr (by omega))) (.inr (by omega)) (digit_untouched (by decide) (.inr (by omega)))).trans (eq _)
  have slot := slot_nat h.space.toRoom (d:=344) (by decide)
  refine ⟨done.pc.trans (if_pos rfl),done.cursor.frame,done.cursor.sp,done.row,done.cursor.highMask,done.cells,
    done.cut (show r.index 49 < 2203 from r.index_lt 49),done.route,?_,?_,?_⟩
  · intro rr hr
    have b : BuildFrame.saveOffset rr ≤ 104 := by cases rr <;> decide
    exact (save _ b).trans (seedStep.saved rr hr)
  · exact (done.mem _ (.inr (.inl ⟨by omega,by omega⟩)) (.inr (by omega))
      (digit_untouched (by decide) (.inr (by omega)))).trans ((eq _).trans seedStep.output)
  · intro q hq hr hd
    exact (done.mem q (quiet_before hq) (by omega) hd).trans ((eq _).trans (seedStep.mem q hq (by omega)))

theorem bottom_program_agrees (r : Route) (seed : Seed) :
    ftsRoundsM ask r seed 0 = bottomProgram r seed := by
  simp only [ftsRoundsM,bottomProgram,map_eq_bind_pure_comp,Function.comp_apply,
    show (2203+1)/2=1102 from rfl,show RING_M=2203 from rfl]
  rfl

theorem through_bottom {s : MachineState} {r : Route} {seed : Seed} {fp dst : Word} (h : Input s r seed fp dst) :
    Within signImage s (ftsRoundsM ask r seed 0) (181856+15+1486*2203) (fun u row => BottomRow s u r fp dst row) :=
  by rw [bottom_program_agrees]; exact through_bottom_tabled h

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem back_312 (fp : Word) : back fp 312 = fp+18446744073709551304#64 := rfl

theorem back_304 (fp : Word) : back fp 304 = fp+18446744073709551312#64 := rfl

theorem back_296 (fp : Word) : back fp 296 = fp+18446744073709551320#64 := rfl

theorem back_200 (fp : Word) : back fp 200 = fp+18446744073709551416#64 := rfl

theorem back_192 (fp : Word) : back fp 192 = fp+18446744073709551424#64 := rfl

theorem back_184 (fp : Word) : back fp 184 = fp+18446744073709551432#64 := rfl

theorem back_136 (fp : Word) : back fp 136 = fp+18446744073709551480#64 := rfl

theorem back_128 (fp : Word) : back fp 128 = fp+18446744073709551488#64 := rfl

theorem back_120 (fp : Word) : back fp 120 = fp+18446744073709551496#64 := rfl


/-- 15 instructions, 15 ordinary cycles. -/
def incomingFirstCode : List (BitVec 32) := [
  0x010cb503#32, 0x008cb583#32, 0x000cb603#32, 0xf8a43423#32, 0xf8b43023#32,
  0xf6c43c23#32, 0xf3840513#32, 0x00100693#32, 0xf7840813#32, 0x00090593#32,
  0x00098613#32, 0x00000713#32, 0x000a0793#32, 0x00001097#32, 0xf88080e7#32]

shrincs_block incomingFirstRun := symRun {noAlias := true} incomingFirstCode 0x5c74#64 15

theorem incomingFirst_at : CodeAt signImage 0x5c74#64 incomingFirstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def incomingBranchCode : List (BitVec 32) := [
  0x000b3503#32, 0xf6a990e3#32]

shrincs_block incomingBranchRun := symRun {noAlias := true} incomingBranchCode 0x5cb0#64 2

theorem incomingBranch_at : CodeAt signImage 0x5cb0#64 incomingBranchCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def incomingCutCode : List (BitVec 32) := [
  0xf4843503#32, 0xf4043583#32, 0xf3843603#32, 0x02abb423#32, 0x02bbb023#32,
  0x00cbbc23#32, 0xf45ff06f#32]

shrincs_block incomingCutRun := symRun {noAlias := true} incomingCutCode 0x5cb8#64 7

theorem incomingCut_at : CodeAt signImage 0x5cb8#64 incomingCutCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 15 instructions, 15 ordinary cycles. -/
def incomingLastCode : List (BitVec 32) := [
  0xf4843503#32, 0xf4043583#32, 0xf3843603#32, 0xeca43c23#32, 0xecb43823#32,
  0xecc43423#32, 0xf7840513#32, 0x00100693#32, 0x00600793#32, 0xec840813#32,
  0x00090593#32, 0x00098613#32, 0x000a0713#32, 0x00001097#32, 0xfe8080e7#32]

shrincs_block incomingLastRun := symRun {noAlias := true} incomingLastCode 0x5c14#64 15

theorem incomingLast_at : CodeAt signImage 0x5c14#64 incomingLastCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def incomingSaveCode : List (BitVec 32) := [
  0xf8843503#32, 0xf8043583#32, 0xf7843603#32, 0x00acb823#32, 0x00bcb423#32,
  0x00ccb023#32, 0x00198993#32, 0x018c8c93#32, 0x073a8263#32]

shrincs_block incomingSaveRun := symRun {noAlias := true} incomingSaveCode 0x5c50#64 9

theorem incomingSave_at : CodeAt signImage 0x5c50#64 incomingSaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def IncomingLive : List Reg := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31]

structure IncomingCursor (s : MachineState) (r : Route) (fp : Word) (lane : Bool) (l i : ℕ) : Prop where
  frame : s.getReg .x8 = fp
  stack : s.getReg .x2 = ringStack fp
  parent : s.getReg .x9 = BitVec.ofNat 64 l
  level : s.getReg .x18 = BitVec.ofNat 64 (l+1)
  current : s.getReg .x19 = BitVec.ofNat 64 i
  last : s.getReg .x21 = BitVec.ofNat 64 (width (l+1))
  stop : s.getReg .x20 = BitVec.ofNat 64 (6-(r.depth l).val)
  sibling : s.getReg .x22 = Routing.cell routeBase (100+l)
  digit : s.getReg .x23 = digitAt (l+1)
  row : s.getReg .x24 = cellsBase lane
  cell : s.getReg .x25 = ringAt lane i

theorem IncomingCursor.move {s u : MachineState} {r : Route} {fp : Word} {lane : Bool} {l i : ℕ}
    (h : IncomingCursor s r fp lane l i) (e : RegsPreserved IncomingLive s u) : IncomingCursor u r fp lane l i :=
  ⟨(e _ (by decide)).trans h.frame,(e _ (by decide)).trans h.stack,(e _ (by decide)).trans h.parent,
    (e _ (by decide)).trans h.level,(e _ (by decide)).trans h.current,(e _ (by decide)).trans h.last,
    (e _ (by decide)).trans h.stop,(e _ (by decide)).trans h.sibling,(e _ (by decide)).trans h.digit,
    (e _ (by decide)).trans h.row,(e _ (by decide)).trans h.cell⟩

theorem ring_access {b : Bool} {i d : ℕ} (hi : i < 2203) (hd : d < 3) :
    accessValid (ringAt b i+BitVec.ofNat 64 (8*d)) 8 = true := by
  apply accessValid_of_nat <;> rw [ring_nat hi hd] <;> (try unfold MEMORY_BYTES) <;>
    cases b <;> simp only [show (cellsBase false).toNat = 12747680 from rfl,show (cellsBase true).toNat = 12800552 from rfl] <;> omega

theorem writeNode_reversed (s : MachineState) (p q : Word) (z : Triple) :
    (if q=p then z.low else if q=p+8#64 then z.middle else if q=p+16#64 then z.high else s.getMem q) =
      writeNode s p z q := by
  have e0 : p ≠ p+8#64 := by intro e;have o := congrArg (fun x : Word => x-p) e;simp at o
  have e1 : p ≠ p+16#64 := by intro e;have o := congrArg (fun x : Word => x-p) e;simp at o
  have e2 : p+8#64 ≠ p+16#64 := by intro e;have o := congrArg (fun x : Word => x-p) e;simp at o
  by_cases a : q=p
  · subst q
    rw [if_pos rfl,writeNode,if_neg e1,if_neg e0,if_pos rfl]
  by_cases b : q=p+8#64
  · rw [if_neg a,if_pos b,writeNode,if_neg (b ▸ e2),if_pos b]
  by_cases c : q=p+16#64
  · rw [if_neg a,if_neg b,if_pos c,writeNode,if_pos c]
  · rw [if_neg a,if_neg b,if_neg c,writeNode,if_neg c,if_neg b,if_neg a]

structure IncomingFirst (s u : MachineState) (r : Route) (fp : Word) (l i : ℕ) (x : Node) : Prop where
  call : WalkInput u (incoming r (l+1) i) 0 (6-(r.depth l).val) fp 136 200 x
  link : u.getReg .x1 = 0x5cb0
  regs : RegsPreserved IncomingLive s u
  mem : ∀ q : Word, untouched q (back fp 136) → u.getMem q = s.getMem q

theorem incoming_first {s : MachineState} {r : Route} {fp : Word} {lane : Bool} {l i : ℕ} {x : Node}
    (room : Room fp) (hl : l < 49) (hi : i < width (l+1)) (pc : s.pc = 0x5c74)
    (h : IncomingCursor s r fp lane l i) (position : (s.getMem (posAddr .signer)).toNat = r.pos.val)
    (node : NodeAt s (ringAt lane i) x) :
    ∃ u, Steps signImage s 15 15 u ∧ IncomingFirst s u r fp l i x := by
  let u := incomingFirstRun.res.toState s
  have small := hi.trans_le (wide_node (l+1))
  have ob : incomingFirstRun.res.obligs s := by
    simp only [Result.obligs,incomingFirstRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame,h.cell,
      show 0#64 = (0:Word) from rfl,add_zero]
    exact ⟨LowerLeaf.slot_access room.toRoom (d:=136) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=128) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=120) (by decide) (by decide) (by decide),
      by simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using ring_access (b:=lane) small (d:=0) (by decide),
      ring_access small (by decide : 1<3),ring_access small (by decide : 2<3)⟩
  have step : Steps signImage s 15 15 u := symRun_sound incomingFirstRun incomingFirst_at s pc ob
  have mem (q : Word) : u.getMem q = writeNode s (back fp 136) (loadNode s (ringAt lane i)) q := by
    rw [← writeNode_reversed]
    simp only [u,Result.toState,SymState.toState_getMem,incomingFirstRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.frame,h.cell,
      show 0#64 = (0:Word) from rfl,add_zero,FtsVerify.loadNode,
      slot_add (d:=136) (k:=8) (by decide) (by decide),slot_add (d:=136) (k:=16) (by decide) (by decide),back_136,back_128,back_120]
    simp only [add_assoc,show 18446744073709551480#64+8#64 = 18446744073709551488#64 from rfl,
        show 18446744073709551480#64+16#64 = 18446744073709551496#64 from rfl]
  have pos : (u.getMem (posAddr .signer)).toNat = r.pos.val :=
    (congrArg BitVec.toNat (written_clear mem (bottom_quiet room (by left;change 12710128 < _;have := room.ringLow;omega)
      (by decide) (by decide)))).trans position
  refine ⟨u,step,⟨rfl,h.stack,pos,?_,?_,rfl,rfl,?_,?_,?_,written_node mem node⟩,rfl,
    SymState.regsPreserved rfl _ _,fun _ hq => written_clear mem hq⟩
  · change (s.getReg .x18).toNat = l+1
    rw [h.level,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change (s.getReg .x19).toNat = i
    rw [h.current,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change (s.getReg .x20).toNat = 6-(r.depth l).val
    rw [h.stop,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change s.getReg .x8+18446744073709551480#64 = _
    rw [h.frame]
    rfl
  · change s.getReg .x8+18446744073709551416#64 = _
    rw [h.frame]
    rfl

theorem digit_word_next (i : ℕ) : digitAt i+24#64 = digitAt (i+1) := by
  unfold digitAt
  change BitVec.ofNat 64 (1887488+24*i)+BitVec.ofNat 64 24 = _
  rw [bv_ofNat_add,show 1887488+24*i+24 = 1887488+24*(i+1) by omega]

structure IncomingCut (s u : MachineState) (r : Route) (l i : ℕ) (x : Node) : Prop where
  pc : u.pc = 0x5c14
  cut : NodeAt u (digitAt (l+2)) x ∨ i ≠ r.sibling l
  regs : RegsPreserved IncomingLive s u
  mem : ∀ q : Word, (i ≠ r.sibling l ∨ untouched q (digitAt (l+2))) → u.getMem q = s.getMem q

theorem incoming_cut {s : MachineState} {r : Route} {fp : Word} {lane : Bool} {l i : ℕ} {x : Node}
    (room : Room fp) (hl : l < 49) (hi : i < width (l+1)) (pc : s.pc = 0x5cb0)
    (h : IncomingCursor s r fp lane l i)
    (sibling : (s.getMem (Routing.cell routeBase (100+l))).toNat = r.sibling l)
    (node : NodeAt s (back fp 200) x) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 9 ∧ IncomingCut s u r l i x := by
  let t := incomingBranchRun.res.toState s
  have ob : incomingBranchRun.res.obligs s := by
    simp only [Result.obligs,incomingBranchRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sibling]
    have p := route_word (by omega : 100+l < 199)
    apply accessValid_of_nat <;> rw [show (0#64) = (0:Word) from rfl,add_zero,p] <;> (try unfold MEMORY_BYTES) <;> omega
  have ht : Steps signImage s 2 2 t := symRun_sound incomingBranchRun incomingBranch_at s pc ob
  have small := hi.trans_le (wide_node (l+1))
  have eq : (s.getReg .x19 = s.getMem (Routing.cell routeBase (100+l))) ↔ i = r.sibling l := by
    rw [h.current,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),sibling]
  have tp : t.pc = if i=r.sibling l then 0x5cb8 else 0x5c14 := by
    simp only [t,Result.toState,SymState.toState_pc,incomingBranchRun.res,E.eval,CmpOp.eval,BinOp.eval,h.sibling,
      show 0#64 = (0:Word) from rfl,add_zero,bne_iff_ne,ne_eq,eq,ite_not]
    rfl
  have regs : RegsPreserved IncomingLive s t := SymState.regsPreserved rfl _ _
  by_cases e : i = r.sibling l
  · let u := incomingCutRun.res.toState t
    have th := h.move regs
    have o0 : digitAt (l+1)+24#64 = digitAt (l+2) := digit_word_next (l+1)
    have o1 : digitAt (l+1)+32#64 = digitAt (l+2)+8#64 := by
      rw [← o0,add_assoc]
      rfl
    have o2 : digitAt (l+1)+40#64 = digitAt (l+2)+16#64 := by
      rw [← o0,add_assoc]
      rfl
    obtain ⟨p0,p1,p2⟩ := digit_limb_nat (by omega : l+2<51)
    have ou : incomingCutRun.res.obligs t := by
      simp only [Result.obligs,incomingCutRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,th.frame,th.digit,o0,o1,o2]
      refine ⟨?_,?_,?_,LowerLeaf.slot_access room.toRoom (d:=200) (by decide) (by decide) (by decide),
        LowerLeaf.slot_access room.toRoom (d:=192) (by decide) (by decide) (by decide),
        LowerLeaf.slot_access room.toRoom (d:=184) (by decide) (by decide) (by decide)⟩ <;>
        apply accessValid_of_nat <;> (first | rw [p0] | rw [p1] | rw [p2]) <;> (try unfold MEMORY_BYTES) <;> omega
    have hu : Steps signImage t 7 7 u := symRun_sound incomingCutRun incomingCut_at t (tp.trans (if_pos e)) ou
    have data (q : Word) : u.getMem q = writeNode t (digitAt (l+2)) (FtsVerify.loadNode t (back fp 200)) q := by
      rw [← writeNode_reversed]
      simp only [u,Result.toState,SymState.toState_getMem,incomingCutRun.res,memEval,Addr.eval,E.eval,BinOp.eval,th.frame,th.digit,
        o0,o1,o2,FtsVerify.loadNode,slot_add (d:=200) (k:=8) (by decide) (by decide),
        slot_add (d:=200) (k:=16) (by decide) (by decide),back_200,back_192,back_184,back_312,back_304,back_296]
      simp only [add_assoc,show 18446744073709551416#64+8#64 = 18446744073709551424#64 from rfl,
        show 18446744073709551416#64+16#64 = 18446744073709551432#64 from rfl]
    refine ⟨u,9,ht.trans hu,le_rfl,rfl,.inl (written_node data node),regs.trans
      (SymState.regsPreserved (clob:=IncomingLive) rfl _ _) (fun _ hq => hq) (fun _ hq => hq),?_⟩
    intro q hq
    exact written_clear data (hq.resolve_left (by simp [e]))
  · exact ⟨t,2,ht,by decide,tp.trans (if_neg e),.inr e,regs,fun _ _ => rfl⟩

structure IncomingLast (s u : MachineState) (r : Route) (fp : Word) (l i : ℕ) (x : Node) : Prop where
  call : WalkInput u (incoming r (l+1) i) (6-(r.depth l).val) 6 fp 312 136 x
  link : u.getReg .x1 = 0x5c50
  regs : RegsPreserved IncomingLive s u
  mem : ∀ q : Word, untouched q (back fp 312) → u.getMem q = s.getMem q

theorem incoming_last {s : MachineState} {r : Route} {fp : Word} {lane : Bool} {l i : ℕ} {x : Node}
    (room : Room fp) (hl : l < 49) (hi : i < width (l+1)) (pc : s.pc = 0x5c14)
    (h : IncomingCursor s r fp lane l i) (position : (s.getMem (posAddr .signer)).toNat = r.pos.val)
    (node : NodeAt s (back fp 200) x) :
    ∃ u, Steps signImage s 15 15 u ∧ IncomingLast s u r fp l i x := by
  let u := incomingLastRun.res.toState s
  have small := hi.trans_le (wide_node (l+1))
  have ob : incomingLastRun.res.obligs s := by
    simp only [Result.obligs,incomingLastRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
    exact ⟨LowerLeaf.slot_access room.toRoom (d:=312) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=304) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=296) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=200) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=192) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=184) (by decide) (by decide) (by decide)⟩
  have step : Steps signImage s 15 15 u := symRun_sound incomingLastRun incomingLast_at s pc ob
  have mem (q : Word) : u.getMem q = writeNode s (back fp 312) (FtsVerify.loadNode s (back fp 200)) q := by
    rw [← writeNode_reversed]
    simp only [u,Result.toState,SymState.toState_getMem,incomingLastRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.frame,FtsVerify.loadNode,
      slot_add (d:=312) (k:=8) (by decide) (by decide),slot_add (d:=312) (k:=16) (by decide) (by decide),
      slot_add (d:=200) (k:=8) (by decide) (by decide),slot_add (d:=200) (k:=16) (by decide) (by decide),back_200,back_192,back_184,back_312,back_304,back_296]
    simp only [add_assoc,show 18446744073709551304#64+8#64 = 18446744073709551312#64 from rfl,
        show 18446744073709551304#64+16#64 = 18446744073709551320#64 from rfl,
        show 18446744073709551416#64+8#64 = 18446744073709551424#64 from rfl,
        show 18446744073709551416#64+16#64 = 18446744073709551432#64 from rfl]
  have pos : (u.getMem (posAddr .signer)).toNat = r.pos.val :=
    (congrArg BitVec.toNat (written_clear mem (aligned_away room (by decide) (by decide)
      (by left;change 12710128 < _;have := room.ringLow;omega)))).trans position
  refine ⟨u,step,⟨rfl,h.stack,pos,?_,?_,rfl,?_,rfl,?_,?_,written_node mem node⟩,rfl,
    SymState.regsPreserved rfl _ _,fun _ hq => written_clear mem hq⟩
  · change (s.getReg .x18).toNat = l+1
    rw [h.level,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change (s.getReg .x19).toNat = i
    rw [h.current,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change (s.getReg .x20).toNat = 6-(r.depth l).val
    rw [h.stop,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change s.getReg .x8+18446744073709551304#64 = _
    rw [h.frame]
    rfl
  · change s.getReg .x8+18446744073709551480#64 = _
    rw [h.frame]
    rfl

def IncomingAdvance : List Reg := [.x10,.x11,.x12,.x19,.x25]

structure IncomingSaved (s u : MachineState) (r : Route) (fp : Word) (l i : ℕ) (lane : Bool) (x : Node) : Prop where
  pc : u.pc = if i+1=width (l+1) then 0x5cd4 else 0x5c74
  cursor : IncomingCursor u r fp lane l (i+1)
  node : NodeAt u (ringAt lane i) x
  regs : RegsPreserved IncomingAdvance s u
  mem : ∀ q : Word, untouched q (ringAt lane i) → u.getMem q = s.getMem q

theorem incoming_save {s : MachineState} {r : Route} {fp : Word} {lane : Bool} {l i : ℕ} {x : Node}
    (room : Room fp) (hi : i < width (l+1)) (pc : s.pc = 0x5c50)
    (h : IncomingCursor s r fp lane l i) (node : NodeAt s (back fp 136) x) :
    ∃ u, Steps signImage s 9 9 u ∧ IncomingSaved s u r fp l i lane x := by
  let u := incomingSaveRun.res.toState s
  have small := hi.trans_le (wide_node (l+1))
  have access0 : accessValid (ringAt lane i) 8 = true := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using ring_access (b:=lane) small (d:=0) (by decide)
  have ob : incomingSaveRun.res.obligs s := by
    simp only [Result.obligs,incomingSaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame,h.cell,
      show 0#64 = (0:Word) from rfl,add_zero]
    exact ⟨access0,ring_access small (by decide : 1<3),ring_access small (by decide : 2<3),
      LowerLeaf.slot_access room.toRoom (d:=136) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=128) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=120) (by decide) (by decide) (by decide)⟩
  have hu : Steps signImage s 9 9 u := symRun_sound incomingSaveRun incomingSave_at s pc ob
  have mem (q : Word) : u.getMem q =
      if q = ringAt lane i then (FtsVerify.loadNode s (back fp 136)).low else
      if q = ringAt lane i+8#64 then (FtsVerify.loadNode s (back fp 136)).middle else
      if q = ringAt lane i+16#64 then (FtsVerify.loadNode s (back fp 136)).high else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,incomingSaveRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.frame,h.cell,
      FtsVerify.loadNode,slot_add (d:=136) (k:=8) (by decide) (by decide),slot_add (d:=136) (k:=16) (by decide) (by decide),
      show 0#64 = (0:Word) from rfl,add_zero,back_136,back_128,back_120]
    simp only [add_assoc,show 18446744073709551480#64+8#64 = 18446744073709551488#64 from rfl,
        show 18446744073709551480#64+16#64 = 18446744073709551496#64 from rfl]
  have old := ring_limb_nat (b:=lane) small
  have data : NodeAt u (ringAt lane i) x := by
    have e0 : ringAt lane i+8#64 ≠ ringAt lane i := by rw [ne_eq,BitVec.toNat_eq,old.1,old.2.1];omega
    have e1 : ringAt lane i+16#64 ≠ ringAt lane i := by rw [ne_eq,BitVec.toNat_eq,old.1,old.2.2];omega
    have e2 : ringAt lane i+16#64 ≠ ringAt lane i+8#64 := by rw [ne_eq,BitVec.toNat_eq,old.2.1,old.2.2];omega
    rw [NodeAt,mem,mem,mem,if_pos rfl,if_neg e0,if_pos rfl,if_neg e1,if_neg e2,if_pos rfl]
    exact node
  have inc : s.getReg .x19+1#64 = BitVec.ofNat 64 (i+1) := by
    rw [h.current,show 1#64 = BitVec.ofNat 64 1 from rfl,bv_ofNat_add]
  have e : (s.getReg .x21 = s.getReg .x19+1#64) ↔ i+1=width (l+1) := by
    have b := wide_node (l+1)
    rw [inc,h.last,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : width (l+1) < 2^64),Nat.mod_eq_of_lt (by omega : i+1 < 2^64),eq_comm]
  refine ⟨u,hu,?_,⟨h.frame,h.stack,h.parent,h.level,inc,h.last,h.stop,h.sibling,h.digit,h.row,?_⟩,
    data,SymState.regsPreserved rfl _ _,?_⟩
  · simp only [u,Result.toState,SymState.toState_pc,incomingSaveRun.res,E.eval,CmpOp.eval,BinOp.eval,beq_iff_eq,e]
    rfl
  · change s.getReg .x25+24#64 = _
    rw [h.cell,ring_word_next]
  · intro q hq
    rw [mem,if_neg hq.1,if_neg hq.2.1,if_neg hq.2.2]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 11 instructions, 11 ordinary cycles. -/
def beforeRoundsCode : List (BitVec 32) := [
  0x0000d537#32, 0xe8850c1b#32, 0x018a0c33#32, 0x03100493#32, 0x03000513#32,
  0x000015b7#32, 0x89b5859b#32, 0xeab43823#32, 0x08700d13#32, 0xeb543c23#32,
  0x0100006f#32]

shrincs_block beforeRoundsRun := symRun {noAlias := true} beforeRoundsCode 0x5b44#64 11

theorem beforeRounds_at : CodeAt signImage 0x5b44#64 beforeRoundsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def enterRoundCode : List (BitVec 32) := [
  0x00048913#32, 0x000c0593#32, 0x000a0c13#32, 0x00050493#32, 0x00b00513#32,
  0x00a96663#32]

shrincs_block enterRoundRun := symRun {noAlias := true} enterRoundCode 0x5b7c#64 6

theorem enterRound_at : CodeAt signImage 0x5b7c#64 enterRoundCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def wideBelowCode : List (BitVec 32) := [
  0xeb043a83#32, 0x00c0006f#32]

shrincs_block wideBelowRun := symRun {noAlias := true} wideBelowCode 0x5b94#64 2

theorem wideBelow_at : CodeAt signImage 0x5b94#64 wideBelowCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def narrowBelowCode : List (BitVec 32) := [
  0x00200513#32, 0x01251ab3#32]

shrincs_block narrowBelowRun := symRun {noAlias := true} narrowBelowCode 0x5b9c#64 2

theorem narrowBelow_at : CodeAt signImage 0x5b9c#64 narrowBelowCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def exchangeLanesCode : List (BitVec 32) := [
  0x00c00513#32, 0xecb43023#32, 0x00a96863#32]

shrincs_block exchangeLanesRun := symRun {noAlias := true} exchangeLanesCode 0x5ba4#64 3

theorem exchangeLanes_at : CodeAt signImage 0x5ba4#64 exchangeLanesCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def wideAboveCode : List (BitVec 32) := [
  0xeb043d83#32, 0x000a9a63#32]

shrincs_block wideAboveRun := symRun {noAlias := true} wideAboveCode 0x5bb0#64 2

theorem wideAbove_at : CodeAt signImage 0x5bb0#64 wideAboveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def narrowAboveCode : List (BitVec 32) := [
  0x00200513#32, 0x00951db3#32, 0x100a8863#32]

shrincs_block narrowAboveRun := symRun {noAlias := true} narrowAboveCode 0x5bbc#64 3

theorem narrowAbove_at : CodeAt signImage 0x5bbc#64 narrowAboveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 19 instructions, 19 ordinary cycles. -/
def initIncomingCode : List (BitVec 32) := [
  0x00349b13#32, 0x00c1f537#32, 0x5e050513#32, 0x01650533#32, 0x00053503#32,
  0x00000993#32, 0x00600593#32, 0x40a58a33#32, 0x00c1f537#32, 0x45850513#32,
  0x01650b33#32, 0x00391513#32, 0x00591593#32, 0x40a585b3#32, 0x001cdbb7#32,
  0xd00b8b93#32, 0x01758bb3#32, 0x000c0c93#32, 0x0640006f#32]

shrincs_block initIncomingRun := symRun {noAlias := true} initIncomingCode 0x5bc8#64 19

theorem initIncoming_at : CodeAt signImage 0x5bc8#64 initIncomingCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure RoundStart (s : MachineState) (fp : Word) (lane : Bool) (l : ℕ) : Prop where
  pc : s.pc = 0x5b7c
  frame : s.getReg .x8 = fp
  stack : s.getReg .x2 = ringStack fp
  below : s.getReg .x20 = cellsBase lane
  spare : s.getReg .x24 = cellsBase (!lane)
  layer : s.getReg .x9 = BitVec.ofNat 64 (l+1)
  next : s.getReg .x10 = BitVec.ofNat 64 l
  modulus : s.getReg .x26 = 135
  cap : s.getMem (back fp 336) = 2203
  mask : s.getMem (back fp 328) = 0x1ffffffffffffff

theorem first_round {s u : MachineState} {r : Route} {fp dst : Word} {row : Row}
    (room : Room fp) (h : BottomRow s u r fp dst row) :
    ∃ v, Steps signImage u 11 11 v ∧ RoundStart v fp false 48 ∧
      (∀ q, q ≠ back fp 328 → q ≠ back fp 336 → v.getMem q = u.getMem q) := by
  let v := beforeRoundsRun.res.toState u
  have ob : beforeRoundsRun.res.obligs u := by
    simp only [Result.obligs,beforeRoundsRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
    exact ⟨LowerLeaf.slot_access room.toRoom (d:=328) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=336) (by decide) (by decide) (by decide)⟩
  have hv : Steps signImage u 11 11 v := symRun_sound beforeRoundsRun beforeRounds_at u h.pc ob
  have mem (q : Word) : v.getMem q =
      if q=back fp 328 then 0x1ffffffffffffff else if q=back fp 336 then 2203 else u.getMem q := by
    simp only [v,Result.toState,SymState.toState_getMem,beforeRoundsRun.res,memEval,Addr.eval,E.eval,h.frame,h.mask]
    rfl
  refine ⟨v,hv,⟨rfl,h.frame,h.stack,h.rowPtr,?_,rfl,rfl,rfl,?_,?_⟩,?_⟩
  · change u.getReg .x20+52872#64 = cellsBase true
    rw [h.rowPtr]
    rfl
  · rw [mem,if_neg (by rw [BitVec.toNat_eq,slot_nat room.toRoom (d:=336) (by decide),slot_nat room.toRoom (d:=328) (by decide)];have := room.ringLow;omega),if_pos rfl]
  · rw [mem,if_pos rfl]
  · intro q hq hq'
    rw [mem,if_neg hq,if_neg hq']

theorem width_word {l : ℕ} (hl : l ≤ 10) :
    (2#64 <<< ((BitVec.ofNat 64 l).toNat%64)) = BitVec.ofNat 64 (width l) := by
  rw [width,if_pos hl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : l < 2^64),
    Nat.mod_eq_of_lt (by omega : l<64),BitVec.shiftLeft_eq_mul_twoPow]
  rw [BitVec.toNat_eq,BitVec.toNat_mul,BitVec.toNat_twoPow_eq_ite,if_pos (by omega : l < 64),
    show (2#64).toNat=2 from rfl,BitVec.toNat_ofNat,Nat.pow_succ 2 l,Nat.mul_comm 2 (2^l)]

theorem width_pos (l : ℕ) : 0 < width l := by
  unfold width
  split
  · positivity
  · decide

def RoundStartWrites : List Reg := [.x9,.x10,.x11,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x27]

structure RoundIncoming (s u : MachineState) (r : Route) (fp : Word) (lane : Bool) (l : ℕ) : Prop where
  pc : u.pc = 0x5c74
  cursor : IncomingCursor u r fp lane l 0
  upper : u.getReg .x27 = BitVec.ofNat 64 (width l)
  other : u.getMem (back fp 320) = cellsBase (!lane)
  regs : RegsPreserved RoundStartWrites s u
  mem : ∀ q, q ≠ back fp 320 → u.getMem q = s.getMem q

structure WidthsAt (s u : MachineState) (fp : Word) (lane : Bool) (l : ℕ) : Prop where
  pc : u.pc = 0x5bc8
  frame : u.getReg .x8 = fp
  stack : u.getReg .x2 = ringStack fp
  layer : u.getReg .x9 = BitVec.ofNat 64 l
  level : u.getReg .x18 = BitVec.ofNat 64 (l+1)
  row : u.getReg .x24 = cellsBase lane
  lower : u.getReg .x21 = BitVec.ofNat 64 (width (l+1))
  upper : u.getReg .x27 = BitVec.ofNat 64 (width l)
  other : u.getMem (back fp 320) = cellsBase (!lane)
  regs : RegsPreserved RoundStartWrites s u
  mem : ∀ q, q ≠ back fp 320 → u.getMem q = s.getMem q

theorem round_widths {s : MachineState} {fp : Word} {lane : Bool} {l : ℕ} (room : Room fp) (hl : l < 49)
    (h : RoundStart s fp lane l) : ∃ u n, Steps signImage s n n u ∧ n ≤ 14 ∧ WidthsAt s u fp lane l := by
  let t := enterRoundRun.res.toState s
  have ht : Steps signImage s 6 6 t := symRun_sound enterRoundRun enterRound_at s h.pc (by trivial)
  have tr : RegsPreserved RoundStartWrites s t := SymState.regsPreserved rfl _ _
  have tn : t.getReg .x18 = BitVec.ofNat 64 (l+1) := h.layer
  have b11 : ((BitVec.ofNat 64 (l+1)).toNat < (11#64).toNat) ↔ l+1 < 11 := by
    change (BitVec.ofNat 64 (l+1)).toNat < (11#64).toNat ↔ _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have tp : t.pc = if l+1<11 then 0x5b9c else 0x5b94 := by
    simp only [t,Result.toState,SymState.toState_pc,enterRoundRun.res,E.eval,CmpOp.eval,h.layer,BitVec.ult,decide_eq_true_eq,b11]
    rfl
  have next : ∃ w, Steps signImage t 2 2 w ∧ w.pc = 0x5ba4 ∧
      w.getReg .x21 = BitVec.ofNat 64 (width (l+1)) ∧ RegsPreserved [.x10,.x21] t w ∧ w.mem = t.mem := by
    by_cases e : l+1<11
    · let w := narrowBelowRun.res.toState t
      refine ⟨w,symRun_sound narrowBelowRun narrowBelow_at t (tp.trans (if_pos e)) (by trivial),rfl,?_,SymState.regsPreserved rfl _ _,rfl⟩
      change 2#64 <<< ((t.getReg .x18).toNat%64) = _
      rw [tn]
      exact width_word (by omega)
    · let w := wideBelowRun.res.toState t
      have tf : t.getReg .x8 = fp := (tr _ (by decide)).trans h.frame
      have ob : wideBelowRun.res.obligs t := by
        simp only [Result.obligs,wideBelowRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,tf]
        exact LowerLeaf.slot_access room.toRoom (d:=336) (by decide) (by decide) (by decide)
      refine ⟨w,symRun_sound wideBelowRun wideBelow_at t (tp.trans (if_neg e)) ob,rfl,?_,SymState.regsPreserved rfl _ _,rfl⟩
      change t.getMem (t.getReg .x8+18446744073709551280#64) = _
      rw [tf,show fp+18446744073709551280#64 = back fp 336 from rfl,show t.getMem (back fp 336) = s.getMem (back fp 336) from rfl,h.cap]
      rw [width,if_neg (by omega : ¬l+1≤10)]
      rfl
  obtain ⟨w,hw,wpc,size,wr,wm⟩ := next
  let v := exchangeLanesRun.res.toState w
  have wf : w.getReg .x8 = fp := (wr _ (by decide)).trans ((tr _ (by decide)).trans h.frame)
  have wn : w.getReg .x18 = BitVec.ofNat 64 (l+1) := (wr _ (by decide)).trans tn
  have w9 : w.getReg .x9 = BitVec.ofNat 64 l := (wr _ (by decide)).trans (show t.getReg .x9 = s.getReg .x10 from rfl) |>.trans h.next
  have spare : w.getReg .x11 = cellsBase (!lane) :=
    (wr _ (by decide)).trans (show t.getReg .x11 = s.getReg .x24 from rfl) |>.trans h.spare
  have ob : exchangeLanesRun.res.obligs w := by
    simp only [Result.obligs,exchangeLanesRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,wf]
    exact LowerLeaf.slot_access room.toRoom (d:=320) (by decide) (by decide) (by decide)
  have hv : Steps signImage w 3 3 v := symRun_sound exchangeLanesRun exchangeLanes_at w wpc ob
  have vr : RegsPreserved [.x10] w v := SymState.regsPreserved rfl _ _
  have live := tr.trans (wr.trans (c:=RoundStartWrites) vr (by decide) (by decide)) (fun _ hq => hq) (fun _ hq => hq)
  have vm (q : Word) : v.getMem q = if q=back fp 320 then cellsBase (!lane) else s.getMem q := by
    simp only [v,Result.toState,SymState.toState_getMem,exchangeLanesRun.res,memEval,Addr.eval,E.eval,wf,spare,wm]
    rw [show fp+18446744073709551296#64 = back fp 320 from rfl,show w.getMem q = t.getMem q from congrFun wm q]
    rfl
  have vb : ((BitVec.ofNat 64 (l+1)).toNat < (12#64).toNat) ↔ l+1 < 12 := by
    change (BitVec.ofNat 64 (l+1)).toNat < (12#64).toNat ↔ _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have vp : v.pc = if l+1<12 then 0x5bbc else 0x5bb0 := by
    simp only [v,Result.toState,SymState.toState_pc,exchangeLanesRun.res,E.eval,CmpOp.eval,wn,BitVec.ult,decide_eq_true_eq,vb]
    rfl
  have nz : (v.getReg .x21 = 0#64) ↔ False := by
    have b := wide_node (l+1)
    have pn := width_pos (l+1)
    have vv : v.getReg .x21 = BitVec.ofNat 64 (width (l+1)) := (vr .x21 (by decide)).trans size
    rw [vv,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : width (l+1) < 2^64)]
    change (width (l+1) = 0) ↔ False
    exact iff_false_intro (Nat.ne_of_gt pn)
  have exit : ∃ u k, Steps signImage v k k u ∧ k ≤ 3 ∧ u.pc = 0x5bc8 ∧
      u.getReg .x27 = BitVec.ofNat 64 (width l) ∧ RegsPreserved [.x10,.x27] v u ∧ u.mem = v.mem := by
    by_cases e : l+1<12
    · let u := narrowAboveRun.res.toState v
      have hu : Steps signImage v 3 3 u := symRun_sound narrowAboveRun narrowAbove_at v (vp.trans (if_pos e)) (by trivial)
      refine ⟨u,3,hu,le_rfl,?_,?_,SymState.regsPreserved rfl _ _,rfl⟩
      · simp only [u,Result.toState,SymState.toState_pc,narrowAboveRun.res,E.eval,CmpOp.eval,beq_iff_eq,nz,if_false]
        rfl
      · change 2#64 <<< ((v.getReg .x9).toNat%64) = _
        rw [(vr _ (by decide)).trans w9]
        exact width_word (by omega)
    · let u := wideAboveRun.res.toState v
      have vf : v.getReg .x8 = fp := (vr _ (by decide)).trans wf
      have puo : wideAboveRun.res.obligs v := by
        simp only [Result.obligs,wideAboveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,vf]
        exact LowerLeaf.slot_access room.toRoom (d:=336) (by decide) (by decide) (by decide)
      refine ⟨u,2,symRun_sound wideAboveRun wideAbove_at v (vp.trans (if_neg e)) puo,by decide,?_,?_,
        SymState.regsPreserved rfl _ _,rfl⟩
      · simp only [u,Result.toState,SymState.toState_pc,wideAboveRun.res,E.eval,CmpOp.eval,bne_iff_ne,ne_eq,nz,not_false,if_true]
        rw [if_pos not_false]
        rfl
      · simp only [u,Result.toState,SymState.toState_getReg,wideAboveRun.res,RegFile.get,E.eval,BinOp.eval,vf]
        rw [show fp+18446744073709551280#64 = back fp 336 from rfl,vm,if_neg ?_,h.cap,width,if_neg (by omega : ¬l≤10)]
        · rfl
        · rw [BitVec.toNat_eq,slot_nat room.toRoom (d:=336) (by decide),slot_nat room.toRoom (d:=320) (by decide)]
          have := room.ringLow
          omega
  obtain ⟨u,k,hu,hk,up,upper,ur,um⟩ := exit
  have mem (q : Word) : u.getMem q = if q=back fp 320 then cellsBase (!lane) else s.getMem q := (congrFun um q).trans (vm q)
  have row : t.getReg .x24 = cellsBase lane := h.below
  exact ⟨u,_,((ht.trans hw).trans hv).trans hu,by omega,up,
    ((ur _ (by decide)).trans (vr _ (by decide))).trans wf,(live.trans ur (fun _ hq => hq) (by decide)) _ (by decide) |>.trans h.stack,
    ((ur _ (by decide)).trans (vr _ (by decide))).trans w9,
    ((ur _ (by decide)).trans (vr _ (by decide))).trans wn,
    (((ur _ (by decide)).trans (vr _ (by decide))).trans (wr _ (by decide))).trans row,
    ((ur _ (by decide)).trans (vr _ (by decide))).trans size,upper,by rw [mem,if_pos rfl],
    live.trans ur (fun _ hq => hq) (by decide),fun q hq => by rw [mem,if_neg hq]⟩

theorem init_incoming {s w : MachineState} {r : Route} {fp : Word} {lane : Bool} {l : ℕ}
    (room : Room fp) (hl : l < 49) (h : WidthsAt s w fp lane l) (view : RouteMemory s r) :
    ∃ u, Steps signImage w 19 19 u ∧ RoundIncoming s u r fp lane l := by
  let u := initIncomingRun.res.toState w
  have off : ∀ j, BitVec.ofNat 64 j <<< ((3#64).toNat%64) = BitVec.ofNat 64 (8*j) := by
    intro j
    rw [show (3#64).toNat%64=3 from rfl,BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 j*BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_mul,Nat.mul_comm]
  have dep : (BitVec.ofNat 64 l <<< ((3#64).toNat%64))+12711392#64 = Routing.cell routeBase (149+l) := by
    rw [add_comm,off,Routing.cell]
    unfold routeBase Routing.Caller.base
    change BitVec.ofNat 64 12711392+BitVec.ofNat 64 (8*l) = BitVec.ofNat 64 12710200+_
    rw [← BitVec.ofNat_add,← BitVec.ofNat_add]
    congr 1
    omega
  have sib : (BitVec.ofNat 64 l <<< ((3#64).toNat%64))+12711000#64 = Routing.cell routeBase (100+l) := by
    rw [add_comm,off,Routing.cell]
    unfold routeBase Routing.Caller.base
    change BitVec.ofNat 64 12711000+BitVec.ofNat 64 (8*l) = BitVec.ofNat 64 12710200+_
    rw [← BitVec.ofNat_add,← BitVec.ofNat_add]
    congr 1
    omega
  have o : initIncomingRun.res.obligs w := by
    simp only [Result.obligs,initIncomingRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.layer,dep]
    have e := route_word (by omega : 149+l < 199)
    apply accessValid_of_nat <;> rw [e] <;> (try unfold MEMORY_BYTES) <;> omega
  have run : Steps signImage w 19 19 u := symRun_sound initIncomingRun initIncoming_at w h.pc o
  have dm : w.getMem (Routing.cell routeBase (149+l)) = BitVec.ofNat 64 (r.depth l).val := by
    have atD := route_word (by omega : 149+l < 199)
    have atS := slot_nat room.toRoom (d:=320) (by decide)
    have far := room.ringLow
    rw [h.mem _ (by rw [ne_eq,BitVec.toNat_eq,atD,atS];omega),BitVec.toNat_eq,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := (r.depth l).isLt;omega)]
    exact view.depth l (by omega)
  have st : u.getReg .x20 = BitVec.ofNat 64 (6-(r.depth l).val) := by
    simp only [u,Result.toState,SymState.toState_getReg,initIncomingRun.res,RegFile.get,E.eval,BinOp.eval,h.layer,dep,dm]
    exact depth_stop_word _
  have digit : u.getReg .x23 = digitAt (l+1) := by
    simp only [u,Result.toState,SymState.toState_getReg,initIncomingRun.res,RegFile.get,E.eval,BinOp.eval,h.level,ring_offset]
    unfold digitAt
    change BitVec.ofNat 64 (24*(l+1))+BitVec.ofNat 64 1887488 = _
    rw [← BitVec.ofNat_add,Nat.add_comm]
  have sibReg : u.getReg .x22 = Routing.cell routeBase (100+l) := by
    simp only [u,Result.toState,SymState.toState_getReg,initIncomingRun.res,RegFile.get,E.eval,BinOp.eval,h.layer,sib]
  have rs : RegsPreserved RoundStartWrites w u := SymState.regsPreserved rfl _ _
  exact ⟨u,run,rfl,⟨h.frame,h.stack,h.layer,h.level,rfl,h.lower,st,sibReg,digit,h.row,
    (show w.getReg .x24 = ringAt lane 0 by rw [h.row];cases lane <;> rfl)⟩,
    h.upper,h.other,h.regs.trans rs (fun _ hq => hq) (fun _ hq => hq),h.mem⟩

theorem round_start {s : MachineState} {r : Route} {fp : Word} {lane : Bool} {l : ℕ}
    (room : Room fp) (hl : l < 49) (h : RoundStart s fp lane l) (view : RouteMemory s r) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 33 ∧ RoundIncoming s u r fp lane l := by
  obtain ⟨w,n,hw,hn,p⟩ := round_widths room hl h
  obtain ⟨u,hu,q⟩ := init_incoming room hl p view
  exact ⟨u,_,hw.trans hu,by omega,q⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



/-- 7 instructions, 7 ordinary cycles. -/
def loadMergeCode : List (BitVec 32) := [
  0xeb843a83#32, 0xec043983#32, 0x00001a37#32, 0x00a00b13#32, 0x00c1fbb7#32,
  0x00004cb7#32, 0xe80d82e3#32]

shrincs_block loadMergeRun := symRun {noAlias := true} loadMergeCode 0x5cd4#64 7

theorem loadMerge_at : CodeAt signImage 0x5cd4#64 loadMergeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def enterMergeCode : List (BitVec 32) := [
  0x00000693#32, 0x00000713#32, 0x00b93793#32, 0x00191813#32, 0x00fff537#32,
  0x3a050513#32, 0x00a80833#32, 0x00849893#32, 0x01098313#32, 0x0500006f#32]

shrincs_block enterMergeRun := symRun {noAlias := true} enterMergeCode 0x5cf0#64 10

theorem enterMerge_at : CodeAt signImage 0x5cf0#64 enterMergeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def nextRoundCode : List (BitVec 32) := [
  0xfff48513#32, 0x00098a13#32, 0x32048063#32]

shrincs_block nextRoundRun := symRun {noAlias := true} nextRoundCode 0x5b70#64 3

theorem nextRound_at : CodeAt signImage 0x5b70#64 nextRoundCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem merge_start {s : MachineState} {r : Route} {fp : Word} {lane : Bool} {l : ℕ}
    (room : Room fp) (hl : l < 49) (pc : s.pc = 0x5cd4)
    (h : IncomingCursor s r fp lane l (width (l+1)))
    (up : s.getReg .x27 = BitVec.ofNat 64 (width l)) (modulus : s.getReg .x26 = 135)
    (mask : s.getMem (back fp 328) = 0x1ffffffffffffff)
    (other : s.getMem (back fp 320) = cellsBase (!lane)) :
    ∃ u, Steps signImage s 17 17 u ∧ u.pc = 0x5d64 ∧ MergeCursor u fp l 0 lane ∧ u.mem = s.mem := by
  let t := loadMergeRun.res.toState s
  let u := enterMergeRun.res.toState t
  have ob : loadMergeRun.res.obligs s := by
    simp only [Result.obligs,loadMergeRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
    exact ⟨LowerLeaf.slot_access room.toRoom (d:=320) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=328) (by decide) (by decide) (by decide)⟩
  have step : Steps signImage s 7 7 t := symRun_sound loadMergeRun loadMerge_at s pc ob
  have nz : (s.getReg .x27 = 0#64) ↔ False := by
    have b := wide_node l
    have pn := width_pos l
    rw [up,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : width l < 2^64)]
    change (width l = 0) ↔ False
    exact iff_false_intro (Nat.ne_of_gt pn)
  have tp : t.pc = 0x5cf0 := by
    simp only [t,Result.toState,SymState.toState_pc,loadMergeRun.res,E.eval,CmpOp.eval,beq_iff_eq,nz,if_false]
    rfl
  have merge : Steps signImage t 10 10 u := symRun_sound enterMergeRun enterMerge_at t tp (by trivial)
  have lev : t.getReg .x18 = BitVec.ofNat 64 (l+1) := h.level
  have lyr : t.getReg .x9 = BitVec.ofNat 64 l := h.parent
  have load : s.getMem (s.getReg .x8+18446744073709551296#64) = cellsBase (!lane) := by
    rw [h.frame]
    exact other
  have m : s.getMem (s.getReg .x8+18446744073709551288#64) = 0x1ffffffffffffff := by
    rw [h.frame]
    exact mask
  have shift : u.getReg .x15 = if l<10 then 1 else 0 := by
    have eq : (BitVec.ofNat 64 (l+1)).toNat < (11#64).toNat ↔ l<10 := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : l+1 < 2^64)]
      change l+1<11 ↔ l<10
      omega
    simp only [u,Result.toState,SymState.toState_getReg,enterMergeRun.res,RegFile.get,E.eval,BinOp.eval,lev,BitVec.ult,eq,decide_eq_true_eq]
  have seam : u.getReg .x16 = Routing.halfAddr (Routing.Caller.tab .signer) l+22#64 := by
    simp only [u,Result.toState,SymState.toState_getReg,enterMergeRun.res,RegFile.get,E.eval,BinOp.eval,lev,
      show (1#64).toNat%64=1 from rfl]
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 (l+1)*BitVec.ofNat 64 2+16774048#64 = _
    unfold Routing.halfAddr Routing.Caller.tab
    rw [← BitVec.ofNat_mul,show (l+1)*2=2*l+2 by omega,BitVec.ofNat_add,add_assoc]
    change BitVec.ofNat 64 (2*l)+(2#64+16774048#64) = 16774028#64+BitVec.ofNat 64 (2*l)+22#64
    rw [add_right_comm,show 16774028#64+22#64=16774050#64 from rfl,add_comm]
    rfl
  have tag : u.getReg .x17 = BitVec.ofNat 64 (256*l) := by
    simp only [u,Result.toState,SymState.toState_getReg,enterMergeRun.res,RegFile.get,E.eval,BinOp.eval,lyr,
      show (8#64).toNat%64=8 from rfl,BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 l*BitVec.ofNat 64 256 = _
    rw [← BitVec.ofNat_mul,Nat.mul_comm]
  refine ⟨u,step.trans merge,rfl,⟨h.frame,h.stack,h.row,load,h.level,h.parent,modulus,m,rfl,rfl,shift,seam,rfl,rfl,rfl,tag,up,?_,rfl⟩,rfl⟩
  change s.getMem (s.getReg .x8+18446744073709551296#64)+16#64 = _
  rw [load]
  cases lane <;> rfl

theorem merge_advance {s : MachineState} {fp : Word} {lane : Bool} {l i : ℕ}
    (pc : s.pc = 0x5b70) (h : MergeCursor s fp (l+1) i lane) (hl : l+1 < 49)
    (cap : s.getMem (back fp 336) = 2203) (mask : s.getMem (back fp 328) = 0x1ffffffffffffff) :
    ∃ u, Steps signImage s 3 3 u ∧ RoundStart u fp (!lane) l ∧ u.mem = s.mem := by
  let u := nextRoundRun.res.toState s
  have step : Steps signImage s 3 3 u := symRun_sound nextRoundRun nextRound_at s pc (by trivial)
  have rn : (s.getReg .x9 = 0#64) ↔ False := by
    rw [h.layer,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change l+1=0 ↔ False
    exact iff_false_intro (Nat.succ_ne_zero _)
  have upc : u.pc = 0x5b7c := by
    simp only [u,Result.toState,SymState.toState_pc,nextRoundRun.res,E.eval,CmpOp.eval,beq_iff_eq,rn,if_false]
    rfl
  have next : u.getReg .x10 = BitVec.ofNat 64 l := by
    change s.getReg .x9+18446744073709551615#64 = _
    rw [h.layer,show BitVec.ofNat 64 (l+1) = BitVec.ofNat 64 l+1#64 by rw [← bv_ofNat_add],add_assoc]
    exact add_zero _
  refine ⟨u,step,⟨upc,h.frame,h.stack,h.above,?_,h.layer,next,h.modulus,cap,mask⟩,rfl⟩
  rw [Bool.not_not]
  exact h.below

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 1700000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def IncomingQuiet (fp q : Word) : Prop :=
  q.toNat < fp.toNat-496 ∨ (fp.toNat-352 ≤ q.toNat ∧ q.toNat < fp.toNat-312) ∨ fp.toNat-104 ≤ q.toNat

theorem incoming_untouched {fp q : Word} {d : ℕ} (room : Room fp) (hq : IncomingQuiet fp q)
    (hd : 136 ≤ d) (hu : d ≤ 312) : untouched q (back fp d) := by
  apply aligned_away room (by omega) (by omega)
  unfold IncomingQuiet at hq
  have := room.ringLow
  omega

theorem incoming_walk_keep {s u : MachineState} {fp q : Word} {src dst : ℕ} {x : Node}
    (room : Room fp) (h : WalkReturn s u fp src dst x) (hq : IncomingQuiet fp q)
    (hs : 136 ≤ src ∧ src ≤ 312) (ht : 136 ≤ dst ∧ dst ≤ 312) : u.getMem q = s.getMem q :=
  h.mem q (by unfold AwayWalk;unfold IncomingQuiet at hq;omega)
    (incoming_untouched room hq hs.1 hs.2) (incoming_untouched room hq ht.1 ht.2)

structure IncomingProduced (s u : MachineState) (r : Route) (fp : Word) (lane : Bool) (l i : ℕ) (a : Tapered.Saved) : Prop where
  pc : u.pc = if i+1=width (l+1) then 0x5cd4 else 0x5c74
  cursor : IncomingCursor u r fp lane l (i+1)
  node : NodeAt u (ringAt lane i) a.endpoint
  cut : i=r.sibling l → NodeAt u (digitAt (l+2)) a.cut
  regs : RegsPreserved (IncomingLive++IncomingAdvance) s u
  mem : ∀ q : Word, IncomingQuiet fp q → untouched q (ringAt lane i) →
    (i ≠ r.sibling l ∨ untouched q (digitAt (l+2))) → u.getMem q = s.getMem q

theorem incoming_cell {s : MachineState} {r : Route} {fp : Word} {lane : Bool} {l i : ℕ} {x : Node}
    (room : Room fp) (hl : l < 49) (hi : i < width (l+1)) (pc : s.pc = 0x5c74)
    (h : IncomingCursor s r fp lane l i) (view : RouteMemory s r) (node : NodeAt s (ringAt lane i) x) :
    Within signImage s (save ask (incoming r (l+1) i) (r.depth l) x) 1280
      (fun u a => IncomingProduced s u r fp lane l i a) := by
  have far := room.ringLow
  have posQ : IncomingQuiet fp (posAddr .signer) := by left;change 12710128 < _;omega
  have sibQ : IncomingQuiet fp (Routing.cell routeBase (100+l)) := by left;rw [route_word (by omega)];omega
  have posD : untouched (posAddr .signer) (digitAt (l+2)) := digit_untouched (by omega) (.inr (by change _ ≤ 12710128;omega))
  let depth := (r.depth l).val
  have dl : depth < 7 := (r.depth l).isLt
  have site := typed_site (r:=r) (l:=l+1) (i:=i) (op:=1) (by omega) (hi.trans_le (wide_node (l+1))) (by decide)
  obtain ⟨t,ht,p⟩ := incoming_first room hl hi pc h view.position node
  have inp : WalkInput t (incoming r (l+1) i) 0 (0+(6-depth)) fp 136 200 x := by
    simpa only [Nat.zero_add,depth] using p.call
  have first := local_walk room site (by omega : 0+(6-depth) ≤ 6) (by decide) (by decide) inp
  unfold save
  refine (Within.prefix_steps ht first (e:=15) le_rfl le_rfl |>.bind (e:=9+15+(43+191*depth)+9) ?_).weaken (by omega) (fun _ _ z => z)
  intro v cut reached
  have sregs : RegsPreserved IncomingLive s v := p.regs.trans reached.regs (fun _ hq => hq) (by decide)
  have keep (q : Word) (hq : IncomingQuiet fp q) : v.getMem q = s.getMem q :=
    (incoming_walk_keep room reached hq (by decide) (by decide)).trans
      (p.mem q (incoming_untouched room hq (by decide) (by decide)))
  have sibling : (v.getMem (Routing.cell routeBase (100+l))).toNat = r.sibling l :=
    (congrArg BitVec.toNat (keep _ sibQ)).trans (view.sibling l hl)
  obtain ⟨w,k,hw,hk,pub⟩ := incoming_cut room hl hi
    (reached.pc.trans (congrArg (fun y => y &&& ~~~1#64) p.link)) (h.move sregs) sibling reached.value
  have sregsw := sregs.trans pub.regs (fun _ hq => hq) (fun _ hq => hq)
  have keepcut (q : Word) (hq : IncomingQuiet fp q) (hd : i≠r.sibling l ∨ untouched q (digitAt (l+2))) :
      w.getMem q = s.getMem q := (pub.mem q hd).trans (keep q hq)
  have wpos := (congrArg BitVec.toNat (keepcut _ posQ (.inr posD))).trans view.position
  have sameCut (q : Word) (hq : q=back fp 200 ∨ q=back fp 200+8#64 ∨ q=back fp 200+16#64) : w.getMem q = v.getMem q := by
    apply pub.mem
    right
    apply digit_untouched (by omega)
    right
    rw [slot_add (d:=200) (k:=8) (by decide) (by decide),slot_add (d:=200) (k:=16) (by decide) (by decide)] at hq
    rcases hq with hq|hq|hq <;> rw [hq,slot_nat room.toRoom (by decide)] <;> omega
  obtain ⟨t',ht',last⟩ := incoming_last room hl hi pub.pc (h.move sregsw) wpos (move_node sameCut reached.value)
  have li : WalkInput t' (incoming r (l+1) i) (6-depth) ((6-depth)+depth) fp 312 136 cut := by
    simpa only [show (6-depth)+depth=6 by omega,depth] using last.call
  have loop := local_walk room site (by omega : (6-depth)+depth ≤ 6) (by decide) (by decide) li
  have tail := loop.suffix_steps (e:=9) (Q:=fun u y => IncomingProduced s u r fp lane l i ⟨y,cut⟩) ?_
  · have core := tail.map (fun x => (⟨x,cut⟩ : Tapered.Saved)) (fun _ _ z => z)
    have withCalls := Within.prefix_steps hw (Within.prefix_steps ht' core (e:=15) le_rfl le_rfl) (e:=9) hk hk
    simpa only [map_eq_bind_pure_comp,Function.comp_def,depth,incoming] using
      withCalls.weaken (e:=9+15+(43+191*depth)+9) (by omega) (fun _ _ z => z)
  · intro u y after
    have before := sregsw.trans (last.regs.trans after.regs (c:=IncomingLive) (fun _ hq => hq) (by decide))
      (fun _ hq => hq) (fun _ hq => hq)
    obtain ⟨v',hv',saved⟩ := incoming_save room hi (after.pc.trans (congrArg (fun y => y &&& ~~~1#64) last.link))
      (h.move before) after.value
    have post (q : Word) (hq : IncomingQuiet fp q) (hr : untouched q (ringAt lane i)) : v'.getMem q = w.getMem q :=
      (saved.mem q hr).trans ((incoming_walk_keep room after hq (by decide) (by decide)).trans
        (last.mem q (incoming_untouched room hq (by decide) (by decide))))
    refine ⟨v',9,9,hv',le_rfl,le_rfl,saved.pc,saved.cursor,saved.node,?_,
      before.trans saved.regs (fun _ hq => List.mem_append_left _ hq) (fun _ hq => List.mem_append_right _ hq),
      fun q hq hr hd => (post q hq hr).trans (keepcut q hq hd)⟩
    intro target
    apply move_node _ (pub.cut.resolve_right (by simp [target]))
    intro q hq
    have n : q.toNat ≤ 1888712 := by
      obtain ⟨u0,u1,u2⟩ := digit_limb_nat (by omega : l+2 < 51)
      rcases hq with hq|hq|hq <;> rw [hq] <;> omega
    have row (q' : Word) (hq' : q'.toNat ≤ 1888712) : untouched q' (ringAt lane i) := by
      obtain ⟨p0,p1,p2⟩ := ring_limb_nat (b:=lane) (hi.trans_le (wide_node (l+1)))
      have bl : 12747680 ≤ (cellsBase lane).toNat := by cases lane <;> decide
      refine ⟨?_,?_,?_⟩ <;> rw [ne_eq,BitVec.toNat_eq] <;> omega
    exact post q (.inl (by omega)) (row q n)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 1700000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem ring_disjoint {b b' : Bool} {i j : ℕ} {q : Word}
    (hi : i < 2203) (hj : j < 2203) (different : b ≠ b' ∨ i ≠ j)
    (atJ : q=ringAt b' j ∨ q=ringAt b' j+8#64 ∨ q=ringAt b' j+16#64) : untouched q (ringAt b i) := by
  obtain ⟨i0,i1,i2⟩ := ring_limb_nat (b:=b) hi
  obtain ⟨j0,j1,j2⟩ := ring_limb_nat (b:=b') hj
  have pos : q.toNat = (cellsBase b').toNat+24*j ∨ q.toNat = (cellsBase b').toNat+24*j+8 ∨
      q.toNat = (cellsBase b').toNat+24*j+16 := by rcases atJ with e|e|e <;> rw [e] <;> omega
  refine ⟨?_,?_,?_⟩ <;> rw [ne_eq,BitVec.toNat_eq] <;> cases b <;> cases b' <;>
    simp only [show (cellsBase false).toNat=12747680 from rfl,show (cellsBase true).toNat=12800552 from rfl,
      ne_eq,Bool.false_eq_true,Bool.true_eq_false,not_false,not_true,false_or,true_or] at * <;> omega

theorem ring_outside {b : Bool} {i : ℕ} {q : Word} (hi : i < 2203)
    (hq : q.toNat < (cellsBase b).toNat ∨ (cellsBase b).toNat+52872 ≤ q.toNat) : untouched q (ringAt b i) := by
  obtain ⟨a,c,d⟩ := ring_limb_nat (b:=b) hi
  refine ⟨?_,?_,?_⟩ <;> rw [ne_eq,BitVec.toNat_eq] <;> omega

theorem ring_globals {q : Word} {b : Bool} (h : q.toNat < 12747680 ∨ 12853424 ≤ q.toNat) :
    q.toNat < (cellsBase b).toNat ∨ (cellsBase b).toNat+52872 ≤ q.toNat := by
  cases b <;> simp only [show (cellsBase false).toNat=12747680 from rfl,show (cellsBase true).toNat=12800552 from rfl] <;> omega

structure IncomingProgress (s u : MachineState) (r : Route) (fp : Word) (lane : Bool) (l : ℕ)
    (old : ℕ → Tapered.Saved) (i : ℕ) (processed : ℕ → Tapered.Saved) : Prop where
  pc : u.pc = if i=width (l+1) then 0x5cd4 else 0x5c74
  cursor : IncomingCursor u r fp lane l i
  cells : ∀ j < width (l+1), NodeAt u (ringAt lane j) (if j < i then (processed j).endpoint else (old j).endpoint)
  cut : r.sibling l < i → NodeAt u (digitAt (l+2)) (processed (r.sibling l)).cut
  route : RouteMemory u r
  upper : u.getReg .x27 = s.getReg .x27
  modulus : u.getReg .x26 = s.getReg .x26
  mem : ∀ q, IncomingQuiet fp q →
    (q.toNat < (cellsBase lane).toNat ∨ (cellsBase lane).toNat+52872 ≤ q.toNat) →
    untouched q (digitAt (l+2)) → u.getMem q = s.getMem q

theorem incoming_table_step {s t : MachineState} {r : Route} {fp : Word} {lane : Bool} {l : ℕ}
    {old ys : ℕ → Tapered.Saved} {i : ℕ} (room : Room fp) (hl : l < 49)
    (hi : i < width (l+1)) (h : IncomingProgress s t r fp lane l old i ys) :
    Within signImage t (save ask (incoming r (l+1) i) (r.depth l) (old i).endpoint) 1280
      (fun u a => IncomingProgress s u r fp lane l old (i+1) (fun j => if j=i then a else ys j)) := by
  have pc := h.pc.trans (if_neg (by omega))
  have node := h.cells i hi
  rw [if_neg (by omega : ¬ i < i)] at node
  refine (incoming_cell room hl hi pc h.cursor h.route node).weaken le_rfl ?_
  intro u a ran
  have small := hi.trans_le (wide_node (l+1))
  have far := room.ringLow
  have keep (q : Word) (hq : IncomingQuiet fp q) (hr : q.toNat < (cellsBase lane).toNat ∨
      (cellsBase lane).toNat+52872 ≤ q.toNat) (hd : untouched q (digitAt (l+2))) : u.getMem q = t.getMem q :=
    ran.mem q hq (ring_outside small hr) (.inr hd)
  refine ⟨ran.pc,ran.cursor,?_,?_,?_,(ran.regs _ (by decide)).trans h.upper,(ran.regs _ (by decide)).trans h.modulus,
    fun q hq hr hd => (keep q hq hr hd).trans (h.mem q hq hr hd)⟩
  · intro j hj
    by_cases same : j=i
    · subst j
      rw [if_pos (by omega : i < i+1),if_pos rfl]
      exact ran.node
    have e : (j < i+1) ↔ j < i := by omega
    simp only [e,if_neg same]
    apply move_node _ (h.cells j hj)
    intro q hq
    have b : 12747680 ≤ (cellsBase lane).toNat := by cases lane <;> decide
    obtain ⟨p0,p1,p2⟩ := ring_limb_nat (b:=lane) (hj.trans_le (wide_node (l+1)))
    have qlo : q.toNat ≥ 12747680 := by rcases hq with eq|eq|eq <;> rw [eq] <;> omega
    have jm := hj.trans_le (wide_node (l+1))
    have qQuiet : IncomingQuiet fp q := by
      left
      have max : (cellsBase lane).toNat ≤ 12800552 := by cases lane <;> decide
      rcases hq with he|he|he <;> rw [he] <;> omega
    exact ran.mem q qQuiet
      (ring_disjoint small (hj.trans_le (wide_node (l+1))) (.inr (Ne.symm same)) hq)
      (.inr (digit_untouched (by omega) (.inr (by omega))))
  · intro hj
    by_cases e : r.sibling l=i
    · rw [if_pos e]
      exact ran.cut e.symm
    rw [if_neg e]
    apply move_node _ (h.cut (by omega))
    intro q hq
    obtain ⟨p0,p1,p2⟩ := digit_limb_nat (by omega : l+2<51)
    have qhi : q.toNat < 1888712 := by rcases hq with e|e|e <;> rw [e] <;> omega
    exact ran.mem q (.inl (by omega)) (ring_outside small (ring_globals (.inl (by omega)))) (.inl (Ne.symm e))
  · apply h.route.keep_routing room
    intro q qlo frame hr
    exact keep q (by unfold BeforeFrame at frame;unfold IncomingQuiet;omega)
      (ring_globals (by omega)) (digit_untouched (by omega) (.inr (by omega)))

theorem incoming_table {s : MachineState} {r : Route} {fp : Word} {lane : Bool} {l : ℕ}
    {old : ℕ → Tapered.Saved} (room : Room fp) (hl : l < 49)
    (h : IncomingProgress s s r fp lane l old 0 (fun _ => default)) :
    Within signImage s (table (fun i => save ask (incoming r (l+1) i) (r.depth l) (old i).endpoint) (width (l+1)))
      (1280*width (l+1)) (fun u a => IncomingProgress s u r fp lane l old (width (l+1)) a) := by
  have run := table_sim (R:=fun i pref u => IncomingProgress s u r fp lane l old i pref) (e:=fun _ => 1280)
    (f:=fun i => save ask (incoming r (l+1) i) (r.depth l) (old i).endpoint) (width (l+1)) h
    (fun _ _ _ hi h => incoming_table_step room hl hi h)
  rw [show ((List.range  (width (l+1))).map (fun _ => 1280)).sum = _ by
    change ((List.range _).map (Function.const ℕ _)).sum = _
    rw [List.map_const,List.length_range,List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_comm]] at run
  exact run

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def MergeQuiet (fp q : Word) : Prop := q.toNat < fp.toNat-200 ∨ fp.toNat-104 ≤ q.toNat

structure MergeProgress (s u : MachineState) (r : Route) (fp : Word) (lane : Bool) (l : ℕ)
    (ends : ℕ → Tapered.Saved) (i : ℕ) (made : ℕ → Tapered.Saved) : Prop where
  pc : u.pc = if i=width l then 0x5b70 else 0x5d64
  cursor : MergeCursor u fp l i lane
  children : ∀ j < width (l+1), NodeAt u (ringAt lane j) (ends j).endpoint
  parents : ∀ j < i, NodeAt u (ringAt (!lane) j) (made j).endpoint
  route : RouteMemory u r
  mem : ∀ q, MergeQuiet fp q →
    (q.toNat < (cellsBase (!lane)).toNat ∨ (cellsBase (!lane)).toNat+52872 ≤ q.toNat) → u.getMem q = s.getMem q

theorem merge_row_quiet {q : Word} {b : Bool} {i : ℕ} {fp : Word} (room : Room fp) (hi : i < 2203)
    (hq : q=ringAt b i ∨ q=ringAt b i+8#64 ∨ q=ringAt b i+16#64) : MergeQuiet fp q := by
  have small := room.ringLow
  have large : (cellsBase b).toNat ≤ 12800552 := by cases b <;> decide
  obtain ⟨a,c,d⟩ := ring_limb_nat (b:=b) hi
  left
  rcases hq with hq|hq|hq <;> rw [hq] <;> omega

theorem merge_table_step {s t : MachineState} {r : Route} {fp : Word} {lane : Bool} {l i : ℕ}
    {ends made : ℕ → Tapered.Saved} (room : Room fp) (hl : l < 49) (hi : i < width l)
    (h : MergeProgress s t r fp lane l ends i made) :
    Within signImage t (parentCell ask r l ends i) 221
      (fun u a => MergeProgress s u r fp lane l ends (i+1) (fun j => if j=i then a else made j)) := by
  have pc := h.pc.trans (if_neg (by omega))
  refine (merge_cell room hl hi pc h.cursor h.route h.children).weaken le_rfl ?_
  intro u a run
  have im := hi.trans_le (wide_node l)
  have keep (q : Word) (hq : MergeQuiet fp q)
      (hd : q.toNat < (cellsBase (!lane)).toNat ∨ (cellsBase (!lane)).toNat+52872 ≤ q.toNat) :
      u.getMem q = t.getMem q := run.memory q hq (ring_outside im hd)
  refine ⟨run.pc,run.cursor,?_,?_,?_,fun q hq hd => (keep q hq hd).trans (h.mem q hq hd)⟩
  · intro j hj
    apply move_node _ (h.children j hj)
    intro q hq
    have e : (!lane) ≠ lane := by cases lane <;> decide
    have jm := hj.trans_le (wide_node (l+1))
    exact run.memory q (merge_row_quiet room jm hq) (ring_disjoint im jm (.inl e) hq)
  · intro j hj
    by_cases e : j=i
    · subst j
      rw [if_pos rfl]
      exact run.value
    · rw [if_neg e]
      apply move_node _ (h.parents j (by omega))
      intro q hq
      have jm : j < 2203 := by omega
      exact run.memory q (merge_row_quiet room jm hq) (ring_disjoint im jm (.inr (Ne.symm e)) hq)
  · exact h.route.keep room (fun q hc hd => keep q (by unfold BeforeFrame at hc;unfold MergeQuiet;omega) (ring_globals (by omega)))

theorem merge_table {s : MachineState} {r : Route} {fp : Word} {lane : Bool} {l : ℕ}
    {ends : ℕ → Tapered.Saved} (room : Room fp) (hl : l < 49)
    (h : MergeProgress s s r fp lane l ends 0 (fun _ => default)) :
    Within signImage s (table (parentCell ask r l ends) (width l)) (221*width l)
      (fun u a => MergeProgress s u r fp lane l ends (width l) a) := by
  have out := table_sim (R:=fun i ys t => MergeProgress s t r fp lane l ends i ys) (e:=fun _ => 221)
    (f:=parentCell ask r l ends) (width l) h (fun _ _ _ hi x => merge_table_step room hl hi x)
  rw [show ((List.range  (width l)).map (fun _ => 221)).sum = _ by
    change ((List.range _).map (Function.const ℕ _)).sum = _
    rw [List.map_const,List.length_range,List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_comm]] at out
  exact out

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild

def roundCost (l : ℕ) : ℕ := 50+1280*width (l+1)+221*width l

def ringRoundCharges : ℕ → ℕ
  | 0 => 181856+15+1486*2203
  | n+1 => ringRoundCharges n + 11 + roundCost (48-n)

def buildRingCycles : ℕ := ringRoundCharges 49 + 47

theorem build_ring_cycles : buildRingCycles = 138075653 := by decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def edgeLayer (l : ℕ) (row : Row) (ends : ℕ → Tapered.Saved) (r : Route) : Opening :=
  ⟨row.proof.privateCut,fun j => if j=l then (ends (r.sibling l)).cut else row.proof.edge j⟩

def roundProgram (r : Route) (l : ℕ) (row : Row) : OracleComp HashSpec Row :=
  table (fun i => save ask (incoming r (l+1) i) (r.depth l) (row.cells i).endpoint) (width (l+1)) >>= fun ends =>
    (fun xs => ⟨xs,edgeLayer l row ends r⟩) <$> table (parentCell ask r l ends) (width l)


structure RoundData (s : MachineState) (r : Route) (l : ℕ) (lane : Bool) (row : Row) : Prop where
  cells : ∀ i < width (l+1), NodeAt s (ringAt lane i) (row.cells i).endpoint
  cut : NodeAt s (digitAt 1) row.proof.privateCut
  edges : ∀ j, l<j → j<49 → NodeAt s (digitAt (j+2)) (row.proof.edge j)
  route : RouteMemory s r

structure RoundDone (s u : MachineState) (r : Route) (fp : Word) (l : ℕ) (lane : Bool) (row : Row) : Prop where
  pc : u.pc = 0x5b70
  cursor : MergeCursor u fp l (width l) lane
  cells : ∀ i < width l, NodeAt u (ringAt (!lane) i) (row.cells i).endpoint
  cut : NodeAt u (digitAt 1) row.proof.privateCut
  edges : ∀ j, l≤j → j<49 → NodeAt u (digitAt (j+2)) (row.proof.edge j)
  route : RouteMemory u r
  mem : ∀ q, IncomingQuiet fp q → q ≠ back fp 320 →
    (q.toNat < 12747680 ∨ 12853424 ≤ q.toNat) → untouched q (digitAt (l+2)) → u.getMem q = s.getMem q

theorem round_run {s : MachineState} {r : Route} {fp : Word} {l : ℕ} {lane : Bool} {row : Row}
    (room : Room fp) (hl : l < 49) (entry : RoundStart s fp lane l) (view : RoundData s r l lane row) :
    Within signImage s (roundProgram r l row) (roundCost l) (fun u x => RoundDone s u r fp l lane x) := by
  have far := room.ringLow
  have wpos := width_pos (l+1)
  obtain ⟨t,n,ht,hn,pre⟩ := round_start room hl entry view.route
  have frame320 := slot_nat room.toRoom (d:=320) (by decide)
  have rvals : ∀ j < width (l+1), NodeAt t (ringAt lane j) (row.cells j).endpoint := by
    intro j hj
    apply move_node _ (view.cells j hj)
    intro q hq
    apply pre.mem
    rw [ne_eq,BitVec.toNat_eq,frame320]
    have wide : (cellsBase lane).toNat ≤ 12800552 := by cases lane <;> decide
    have jm := hj.trans_le (wide_node (l+1))
    obtain ⟨p0,p1,p2⟩ := ring_limb_nat (b:=lane) jm
    rcases hq with e|e|e <;> rw [e] <;> omega
  have tview : RouteMemory t r := view.route.keep room (fun q hq _ => pre.mem q
    (by unfold BeforeFrame at hq;rw [ne_eq,BitVec.toNat_eq,frame320];omega))
  have init : IncomingProgress t t r fp lane l row.cells 0 (fun _ => default) :=
    ⟨pre.pc.trans (if_neg (by omega)).symm,pre.cursor,fun j hj => by simp only [Nat.not_lt_zero,if_false];exact rvals j hj,
      fun e => (Nat.not_lt_zero _ e).elim,tview,rfl,rfl,fun _ _ _ _ => rfl⟩
  unfold roundProgram roundCost
  refine (Within.prefix_steps ht ((incoming_table room hl init).bind (e:=17+221*width l) ?_) (e:=33) hn hn).weaken
    (by omega) (fun _ _ q => q)
  intro v ends reached
  have keep (q : Word) (hq : IncomingQuiet fp q) (hf : q ≠ back fp 320)
      (hr : q.toNat < 12747680 ∨ 12853424 ≤ q.toNat) (hd : untouched q (digitAt (l+2))) :
      v.getMem q = s.getMem q := (reached.mem q hq (ring_globals hr) hd).trans (pre.mem q hf)
  have cap (d : ℕ) (hd : d = 328 ∨ d=336) : v.getMem (back fp d) = s.getMem (back fp d) := by
    have p := slot_nat room.toRoom (d:=d) (by omega)
    exact keep _ (.inr (.inl ⟨by omega,by omega⟩)) (by rw [ne_eq,BitVec.toNat_eq,p,frame320];omega)
      (.inr (by omega)) (digit_untouched (by omega) (.inr (by omega)))
  have other : v.getMem (back fp 320) = cellsBase (!lane) := by
    rw [reached.mem _ (.inr (.inl ⟨by omega,by omega⟩)) (ring_globals (.inr (by omega)))
      (digit_untouched (by omega) (.inr (by omega)))]
    exact pre.other
  have mod := reached.modulus.trans ((pre.regs _ (by decide)).trans entry.modulus)
  obtain ⟨w,hw,wpc,merge,wm⟩ := merge_start room hl (reached.pc.trans (if_pos rfl)) reached.cursor
    (reached.upper.trans pre.upper) mod ((cap _ (.inl rfl)).trans entry.mask) other
  have incomingData (j : ℕ) (hj : j < width (l+1)) : NodeAt w (ringAt lane j) (ends j).endpoint :=
    move_node (fun q _ => congrFun wm q) (by simpa only [if_pos hj] using reached.cells j hj)
  have warm : MergeProgress w w r fp lane l ends 0 (fun _ => default) :=
    ⟨wpc.trans (if_neg (by have := width_pos l;omega)).symm,merge,incomingData,fun _ e => (Nat.not_lt_zero _ e).elim,
      reached.route.keep room (fun q _ _ => congrFun wm q),fun _ _ _ => rfl⟩
  refine Within.prefix_steps hw ((merge_table room hl warm).map (fun xs => (⟨xs,edgeLayer l row ends r⟩ : Row)) ?_)
    (e:=17) le_rfl le_rfl
  intro u xs done
  have mergeKeep (q : Word) (hq : IncomingQuiet fp q) (hr : q.toNat < 12747680 ∨ 12853424 ≤ q.toNat) :
      u.getMem q = v.getMem q :=
    (done.mem q (by unfold MergeQuiet;unfold IncomingQuiet at hq;omega) (ring_globals hr)).trans (congrFun wm q)
  have digitFrame (j : ℕ) (hj : j < 51) (q : Word) (hq : q=digitAt j ∨ q=digitAt j+8#64 ∨ q=digitAt j+16#64) :
      IncomingQuiet fp q ∧ q ≠ back fp 320 ∧ q.toNat < 12747680 := by
    obtain ⟨p0,p1,p2⟩ := digit_limb_nat hj
    have qSmall : q.toNat<1888712 := by rcases hq with e|e|e <;> rw [e] <;> omega
    exact ⟨.inl (by omega),by rw [ne_eq,BitVec.toNat_eq,frame320];omega,by omega⟩
  have dist (j : ℕ) (hj : j < 51) (ne : j≠l+2) (q : Word)
      (hq : q=digitAt j ∨ q=digitAt j+8#64 ∨ q=digitAt j+16#64) : untouched q (digitAt (l+2)) := by
    obtain ⟨p0,p1,p2⟩ := digit_limb_nat hj
    apply digit_untouched (by omega)
    rcases hq with e|e|e <;> rw [e] <;> omega
  refine ⟨done.pc.trans (if_pos rfl),done.cursor,done.parents,?_,?_,done.route,
    fun q hq hf hr hd => (mergeKeep q hq hr).trans (keep q hq hf hr hd)⟩
  · apply move_node _ view.cut
    intro q hq
    obtain ⟨a,b,c⟩ := digitFrame 1 (by decide) q hq
    exact (mergeKeep q a (.inl c)).trans (keep q a b (.inl c) (dist 1 (by decide) (by omega) q hq))
  · intro j hj hj'
    unfold edgeLayer
    dsimp only
    by_cases e : j=l
    · subst j
      rw [if_pos rfl]
      apply move_node _ (reached.cut (r.sibling_lt l))
      intro q hq
      obtain ⟨a,_,c⟩ := digitFrame (l+2) (by omega) q hq
      exact mergeKeep q a (.inl c)
    · rw [if_neg e]
      apply move_node _ (view.edges j (by omega) hj')
      intro q hq
      obtain ⟨a,b,c⟩ := digitFrame (j+2) (by omega) q hq
      exact (mergeKeep q a (.inl c)).trans (keep q a b (.inl c) (dist (j+2) (by omega) (by omega) q hq))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def RingOutside (fp q : Word) : Prop :=
  BeforeFrame fp q ∧ (q.toNat < 1887488 ∨ 1888712 ≤ q.toNat) ∧ (q.toNat < 12712416 ∨ 12853424 ≤ q.toNat)

structure RingPersistent (s u : MachineState) (fp dst : Word) : Prop where
  saved : Saved s u fp
  result : u.getMem (back fp 344) = dst
  limit : u.getMem (back fp 336) = 2203
  mask : u.getMem (back fp 328) = 0x1ffffffffffffff
  mem : ∀ q, RingOutside fp q → u.getMem q = s.getMem q

structure ExecutedRow (s u : MachineState) (r : Route) (fp dst : Word) (l : ℕ) (lane : Bool) (row : Row) : Prop where
  pc : u.pc = 0x5b70
  cursor : MergeCursor u fp l (width l) lane
  cells : ∀ i < width l, NodeAt u (ringAt (!lane) i) (row.cells i).endpoint
  cut : NodeAt u (digitAt 1) row.proof.privateCut
  edges : ∀ j, l≤j → j<49 → NodeAt u (digitAt (j+2)) (row.proof.edge j)
  route : RouteMemory u r
  persist : RingPersistent s u fp dst

theorem persist_mem {s u v : MachineState} {fp dst : Word} (h : RingPersistent s u fp dst)
    (m : v.mem = u.mem) : RingPersistent s v fp dst :=
  ⟨fun q hq => (congrFun m _).trans (h.saved q hq),(congrFun m _).trans h.result,(congrFun m _).trans h.limit,
    (congrFun m _).trans h.mask,fun q hq => (congrFun m q).trans (h.mem q hq)⟩

theorem persist_round {s t u : MachineState} {r : Route} {fp dst : Word} {lane : Bool} {row : Row} {l : ℕ}
    (room : Room fp) (hl : l < 49) (h : RingPersistent s t fp dst) (p : RoundDone t u r fp l lane row) :
    ExecutedRow s u r fp dst l lane row := by
  have far := room.ringLow
  have sp320 := slot_nat room.toRoom (d:=320) (by decide)
  have slots (d : ℕ) (hd : d ≤ 104 ∨ (328 ≤ d ∧ d ≤ 344)) :
      u.getMem (back fp d) = t.getMem (back fp d) := by
    have q := slot_nat room.toRoom (d:=d) (by omega)
    exact p.mem _ (by unfold IncomingQuiet;omega) (by rw [ne_eq,BitVec.toNat_eq,q,sp320];omega)
      (.inr (by omega)) (digit_untouched (by omega) (.inr (by omega)))
  refine ⟨p.pc,p.cursor,p.cells,p.cut,p.edges,p.route,⟨?_,(slots _ (by omega)).trans h.result,
    (slots _ (by omega)).trans h.limit,(slots _ (by omega)).trans h.mask,?_⟩⟩
  · intro rr hr
    have b : BuildFrame.saveOffset rr ≤ 104 := by cases rr <;> decide
    exact (slots _ (.inl b)).trans (h.saved rr hr)
  · intro q hq
    rcases hq with ⟨frame,digits,rows⟩
    have quiet : IncomingQuiet fp q := by unfold BeforeFrame at frame;unfold IncomingQuiet;omega
    have neq : q ≠ back fp 320 := by unfold BeforeFrame at frame;rw [ne_eq,BitVec.toNat_eq,sp320];omega
    exact (p.mem q quiet neq (by omega) (digit_untouched (by omega) (by omega))).trans (h.mem q ⟨frame,digits,rows⟩)

theorem first_round_data {s u : MachineState} {r : Route} {fp dst : Word} {row : Row}
    (room : Room fp) (h : BottomRow s u r fp dst row) :
    ∃ v, Steps signImage u 11 11 v ∧ RoundStart v fp false 48 ∧ RoundData v r 48 false row ∧
      RingPersistent s v fp dst := by
  obtain ⟨v,step,entry,mem⟩ := first_round room h
  have far := room.ringLow
  have s328 := slot_nat room.toRoom (d:=328) (by decide)
  have s336 := slot_nat room.toRoom (d:=336) (by decide)
  have keep (q : Word) (hq : q.toNat < fp.toNat-336 ∨ fp.toNat-328 < q.toNat) :
      v.getMem q = u.getMem q :=
    mem q (by rw [ne_eq,BitVec.toNat_eq,s328];omega) (by rw [ne_eq,BitVec.toNat_eq,s336];omega)
  refine ⟨v,step,entry,⟨?_,?_,fun _ ha hb => (by omega : False).elim,
    h.route.keep room (fun q hq _ => keep q (by unfold BeforeFrame at hq;omega))⟩,
    ⟨?_,?_,entry.cap,entry.mask,?_⟩⟩
  · intro i hi
    have im : i < 2203 := hi
    apply move_node _ (h.cells i im)
    intro q hq
    obtain ⟨a,b,c⟩ := ring_limb_nat (b:=false) im
    have f : (cellsBase false).toNat = 12747680 := rfl
    exact keep q (.inl (by rcases hq with e|e|e <;> rw [e] <;> omega))
  · apply move_node _ h.privateCut
    intro q hq
    have qhi : q.toNat ≤ 1887528 := by rcases hq with e|e|e <;> rw [e] <;> decide
    exact keep q (.inl (by omega))
  · intro rr hr
    have b : BuildFrame.saveOffset rr ≤ 104 := by cases rr <;> decide
    exact (keep _ (.inr (by rw [slot_nat room.toRoom (by omega)];omega))).trans (h.saved rr hr)
  · exact (keep _ (.inl (by rw [slot_nat room.toRoom (d:=344) (by decide)];omega))).trans h.output
  · intro q hq
    obtain ⟨frame,digits,rows⟩ := hq
    exact (keep q (by unfold BeforeFrame at frame;omega)).trans
      (h.mem q frame (by omega) (digit_untouched (by decide) (by omega)))

theorem next_round_data {s u : MachineState} {r : Route} {fp dst : Word} {row : Row} {l : ℕ} {lane : Bool}
    (room : Room fp) (hl : l+1 < 49) (h : ExecutedRow s u r fp dst (l+1) lane row) :
    ∃ v, Steps signImage u 3 3 v ∧ RoundStart v fp (!lane) l ∧
      RoundData v r l (!lane) row ∧ RingPersistent s v fp dst := by
  obtain ⟨v,step,entry,mem⟩ := merge_advance h.pc h.cursor hl h.persist.limit h.persist.mask
  have move {p : Word} {x : Node} : NodeAt u p x → NodeAt v p x := move_node (fun _ _ => congrFun mem _)
  exact ⟨v,step,entry,⟨fun i hi => move (h.cells i hi),move h.cut,fun j hj hj' => move (h.edges j (by omega) hj'),
    h.route.keep room (fun q _ _ => congrFun mem q)⟩,persist_mem h.persist mem⟩

theorem rounds_succ (r : Route) (seed : Seed) (n : ℕ) :
    ftsRoundsM ask r seed (n+1) = (ftsRoundsM ask r seed n >>= roundProgram r (48-n)) := by
  rw [ftsRoundsM]
  congr 1
  funext row
  simp only [roundProgram,map_eq_bind_pure_comp,Function.comp_def,edgeLayer]


theorem through_rounds {s : MachineState} {r : Route} {seed : Seed} {fp dst : Word}
    (h : Input s r seed fp dst) (n : ℕ) (hn : n<49) :
    Within signImage s (ftsRoundsM ask r seed (n+1)) (ringRoundCharges (n+1))
      (fun u row => ∃ lane, ExecutedRow s u r fp dst (48-n) lane row) := by
  rw [rounds_succ,ringRoundCharges]
  cases n with
  | zero =>
    refine ((through_bottom h).bind (e:=11+roundCost 48) ?_).weaken (by rfl) (fun _ _ z => z)
    intro u row bot
    obtain ⟨v,hv,entry,view,mem⟩ := first_round_data h.space bot
    refine Within.prefix_steps hv ((round_run h.space (l:=48) (by decide) entry view).weaken le_rfl
      (fun _ _ p => ⟨false,persist_round h.space (by decide) mem p⟩)) (e:=11) le_rfl le_rfl
  | succ n =>
    have e : 48-n = (48-(n+1))+1 := by omega
    refine ((through_rounds h n (by omega)).bind (e:=11+roundCost (48-(n+1))) ?_).weaken (by omega) (fun _ _ z => z)
    intro u row post
    obtain ⟨lane,pred⟩ := post
    rw [e] at pred
    have bound : (48-(n+1))+1 < 49 := by omega
    obtain ⟨v,hv,entry,view,mem⟩ := next_round_data h.space bound pred
    refine Within.prefix_steps hv ((round_run h.space (by omega) entry view).weaken le_rfl
      (fun _ _ p => ⟨!lane,persist_round h.space (by omega) mem p⟩)) (e:=11) (by decide) (by decide)

termination_by n

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add)
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 29 instructions, 29 ordinary cycles. -/
def ringCopyCode : List (BitVec 32) := [
  0x00c1f537#32, 0x13853503#32, 0x00100593#32, 0x40a585b3#32, 0x00359513#32,
  0x00559593#32, 0x40a585b3#32, 0x00b985b3#32, 0x0005b503#32, 0x001cd637#32,
  0xd0a63023#32, 0x0085b503#32, 0xd0060613#32, 0x0105b583#32, 0x0109b683#32,
  0x0089b703#32, 0x00a63423#32, 0x00b63823#32, 0xea843783#32, 0x00d7b823#32,
  0x00e7b423#32, 0x0009b503#32, 0x0289b583#32, 0x0209b603#32, 0x0189b683#32,
  0x00a7b023#32, 0x02b7b423#32, 0x02c7b023#32, 0x00d7bc23#32]

shrincs_block ringCopyRun := symRun {noAlias := true} ringCopyCode 0x5e98#64 29

theorem ringCopy_at : CodeAt signImage 0x5e98#64 ringCopyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 15 instructions, 15 ordinary cycles. -/
def ringPopCode : List (BitVec 32) := [
  0x15813083#32, 0x15013403#32, 0x14813483#32, 0x14013903#32, 0x13813983#32,
  0x13013a03#32, 0x12813a83#32, 0x12013b03#32, 0x11813b83#32, 0x11013c03#32,
  0x10813c83#32, 0x10013d03#32, 0x0f813d83#32, 0x16010113#32, 0x00008067#32]

shrincs_block ringPopRun := symRun {noAlias := true} ringPopCode 0x5f0c#64 15

theorem ringPop_at : CodeAt signImage 0x5f0c#64 ringPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 3 instructions, 3 ordinary cycles. -/
def nextRoundExitCode : List (BitVec 32) := [
  0xfff48513#32, 0x00098a13#32, 0x32048063#32]

shrincs_block nextRoundExitRun := symRun {noAlias := true} nextRoundExitCode 0x5b70#64 3

theorem nextRoundExit_at : CodeAt signImage 0x5b70#64 nextRoundExitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def returnedState (s : MachineState) := ringPopRun.res.toState s

theorem ring_pop {s u : MachineState} {fp : Word} (room : Room fp)
    (pc : u.pc = 0x5f0c) (sp : u.getReg .x2 = ringStack fp) (old : s.getReg .x2 = fp)
    (h : Saved s u fp) :
    Steps signImage u 15 15 (returnedState u) ∧ (returnedState u).pc = s.getReg .x1 &&& ~~~1#64 ∧
      (returnedState u).getReg .x2 = fp ∧ (∀ rr ∈ FtsVerify.preserved, (returnedState u).getReg rr = s.getReg rr) ∧
      (returnedState u).mem = u.mem := by
  have stack : u.getReg .x2 = back fp 352 := sp
  have a8 : back fp 352+344#64 = back fp 8 := slot_add (d:=352) (k:=344) (by decide) (by decide)
  have a16 : back fp 352+336#64 = back fp 16 := slot_add (d:=352) (k:=336) (by decide) (by decide)
  have a24 : back fp 352+328#64 = back fp 24 := slot_add (d:=352) (k:=328) (by decide) (by decide)
  have a32 : back fp 352+320#64 = back fp 32 := slot_add (d:=352) (k:=320) (by decide) (by decide)
  have a40 : back fp 352+312#64 = back fp 40 := slot_add (d:=352) (k:=312) (by decide) (by decide)
  have a48 : back fp 352+304#64 = back fp 48 := slot_add (d:=352) (k:=304) (by decide) (by decide)
  have a56 : back fp 352+296#64 = back fp 56 := slot_add (d:=352) (k:=296) (by decide) (by decide)
  have a64 : back fp 352+288#64 = back fp 64 := slot_add (d:=352) (k:=288) (by decide) (by decide)
  have a72 : back fp 352+280#64 = back fp 72 := slot_add (d:=352) (k:=280) (by decide) (by decide)
  have a80 : back fp 352+272#64 = back fp 80 := slot_add (d:=352) (k:=272) (by decide) (by decide)
  have a88 : back fp 352+264#64 = back fp 88 := slot_add (d:=352) (k:=264) (by decide) (by decide)
  have a96 : back fp 352+256#64 = back fp 96 := slot_add (d:=352) (k:=256) (by decide) (by decide)
  have a104 : back fp 352+248#64 = back fp 104 := slot_add (d:=352) (k:=248) (by decide) (by decide)
  have ob : ringPopRun.res.obligs u := by
    simp only [Result.obligs,ringPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack,
      a8,a16,a24,a32,a40,a48,a56,a64,a72,a80,a88,a96,a104]
    exact ⟨LowerLeaf.slot_access room.toRoom (d:=104) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=96) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=88) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=80) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=72) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=64) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=56) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=48) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=40) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=32) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=24) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=16) (by decide) (by decide) (by decide),
      LowerLeaf.slot_access room.toRoom (d:=8) (by decide) (by decide) (by decide)⟩
  have e : back fp 352+352#64 = fp := by
    unfold back
    rw [add_assoc]
    exact add_zero _
  have ra : u.getMem (back fp 8) = s.getReg .x1 := h .x1 (by decide)
  refine ⟨symRun_sound ringPopRun ringPop_at u pc ob,?_,?_,?_,rfl⟩
  · change (u.getMem (u.getReg .x2+344#64)) &&& ~~~1#64 = _
    rw [stack,a8,ra]
  · change u.getReg .x2+352#64 = _
    rw [stack,e]
  · intro rr hr
    have spRet : (returnedState u).getReg .x2 = fp := by
      change u.getReg .x2+352#64 = _
      rw [stack,e]
    cases rr <;> simp only [FtsVerify.preserved,List.mem_cons,List.mem_nil_iff] at hr
    all_goals try contradiction
    all_goals try exact spRet.trans old.symm
    all_goals simp only [returnedState,Result.toState,SymState.toState_getReg,ringPopRun.res,RegFile.get,E.eval,BinOp.eval,stack,
      a8,a16,a24,a32,a40,a48,a56,a64,a72,a80,a88,a96,a104]
    · exact h .x1 (by decide)
    · exact h .x8 (by decide)
    · exact h .x9 (by decide)
    · exact h .x18 (by decide)
    · exact h .x19 (by decide)
    · exact h .x20 (by decide)
    · exact h .x21 (by decide)
    · exact h .x22 (by decide)
    · exact h .x23 (by decide)
    · exact h .x24 (by decide)
    · exact h .x25 (by decide)
    · exact h .x26 (by decide)
    · exact h .x27 (by decide)

theorem zero_layer_exit {s : MachineState} {fp : Word} {lane : Bool} {i : ℕ}
    (pc : s.pc = 0x5b70) (h : MergeCursor s fp 0 i lane) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = 0x5e98 ∧ u.getReg .x19 = cellsBase (!lane) ∧
      u.getReg .x8 = fp ∧ u.getReg .x2 = ringStack fp ∧ u.mem = s.mem := by
  let u := nextRoundExitRun.res.toState s
  have step : Steps signImage s 3 3 u := symRun_sound nextRoundExitRun nextRoundExit_at s pc (by trivial)
  refine ⟨u,step,?_,h.above,h.frame,h.stack,rfl⟩
  simp only [u,Result.toState,SymState.toState_pc,nextRoundExitRun.res,E.eval,CmpOp.eval,h.layer]
  rfl

def copyChanged (dst q : Word) : Prop :=
  q = digitAt 0 ∨ q = digitAt 0+8#64 ∨ q = digitAt 0+16#64 ∨
  q = dst ∨ q = dst+8#64 ∨ q = dst+16#64 ∨ q = dst+24#64 ∨ q = dst+32#64 ∨ q = dst+40#64

structure RingCopied (s u : MachineState) (fp dst : Word) (r : Route) (row : Row) : Prop where
  pc : u.pc = 0x5f0c
  stack : u.getReg .x2 = ringStack fp
  fst : NodeAt u dst (row.cells 0).endpoint
  snd : NodeAt u (dst+24#64) (row.cells 1).endpoint
  other : NodeAt u (digitAt 0) (row.cells (!r.root).toNat).endpoint
  mem : ∀ q, ¬copyChanged dst q → u.getMem q = s.getMem q

theorem ring_copy {s : MachineState} {r : Route} {fp dst : Word} {lane : Bool} {row : Row}
    (room : Room fp) (pc : s.pc = 0x5e98) (frame : s.getReg .x8 = fp) (stack : s.getReg .x2 = ringStack fp)
    (ptr : s.getReg .x19 = cellsBase lane) (out : s.getMem (back fp 344) = dst)
    (dir : (s.getMem routeBase).toNat = r.root.toNat)
    (data : ∀ i < 2, NodeAt s (ringAt lane i) (row.cells i).endpoint)
    (dx : fp.toNat ≤ dst.toNat) (db : dst.toNat+48 ≤ MEMORY_BYTES) (da : dst.toNat%8=0) :
    ∃ u, Steps signImage s 29 29 u ∧ RingCopied s u fp dst r row := by
  let u := ringCopyRun.res.toState s
  have rdir : s.getMem routeBase = BitVec.ofNat 64 r.root.toNat := by
    rw [BitVec.toNat_eq,dir,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by cases r.root <;> decide)]
  have pick : 1#64-BitVec.ofNat 64 r.root.toNat = BitVec.ofNat 64 (!r.root).toNat := by cases r.root <;> rfl
  have selected : (!r.root).toNat < 2 := by cases r.root <;> decide
  have off : (BitVec.ofNat 64 ((!r.root).toNat) <<< ((5#64).toNat%64)) -
      (BitVec.ofNat 64 ((!r.root).toNat) <<< ((3#64).toNat%64)) = BitVec.ofNat 64 (24*(!r.root).toNat) := by
    cases r.root <;> rfl
  have loc : 12710200#64 = routeBase := rfl
  have pp : cellsBase lane+BitVec.ofNat 64 (24*(!r.root).toNat) = ringAt lane (!r.root).toNat := rfl
  have p0 : cellsBase lane = ringAt lane 0 := by cases lane <;> rfl
  have p1 : cellsBase lane+24#64 = ringAt lane 1 := rfl
  have p2 : cellsBase lane+32#64 = ringAt lane 1+8#64 := by rw [← p1,add_assoc];rfl
  have p3 : cellsBase lane+40#64 = ringAt lane 1+16#64 := by rw [← p1,add_assoc];rfl
  have out' : s.getMem (fp+18446744073709551272#64) = dst := out
  have dv (j : ℕ) (hj : j < 6) : (dst+BitVec.ofNat 64 (8*j)).toNat = dst.toNat+8*j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at db
    omega
  have ac (j : ℕ) (hj : j < 6) : accessValid (dst+BitVec.ofNat 64 (8*j)) 8 = true := by
    apply accessValid_of_nat <;> rw [dv j hj] <;> omega
  have d0 : accessValid dst 8 = true := by
    simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using ac 0 (by decide)
  have av (i : ℕ) (hi : i < 2) (j : ℕ) (hj : j < 3) :
      accessValid (ringAt lane i+BitVec.ofNat 64 (8*j)) 8 = true := by
    apply accessValid_of_nat <;> rw [ring_nat (by omega : i<2203) hj] <;> (try unfold MEMORY_BYTES) <;>
      cases lane <;> simp only [show (cellsBase false).toNat=12747680 from rfl,show (cellsBase true).toNat=12800552 from rfl] <;> omega
  have a0 (i : ℕ) (hi : i < 2) : accessValid (ringAt lane i) 8 = true := by
    simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using av i hi 0 (by decide)
  have s1 : ringAt lane 0+24#64 = ringAt lane 1 := by rw [← p0,p1]
  have s2 : ringAt lane 0+32#64 = ringAt lane 1+8#64 := by rw [← p0,p2]
  have s3 : ringAt lane 0+40#64 = ringAt lane 1+16#64 := by rw [← p0,p3]
  have sl : ringAt lane 0+BitVec.ofNat 64 (24*(!r.root).toNat) = ringAt lane (!r.root).toNat := by rw [← p0,pp]
  have low := room.ringLow
  have laneLo : 12747680 ≤ (cellsBase lane).toNat := by cases lane <;> decide
  have laneHi : (cellsBase lane).toNat ≤ 12800552 := by cases lane <;> decide
  have fpword : (fp+18446744073709551272#64).toNat = fp.toNat-344 := slot_nat room.toRoom (d:=344) (by decide)
  obtain ⟨zero0,zero1,zero2⟩ := ring_limb_nat (b:=lane) (i:=0) (by decide)
  obtain ⟨one0,one1,one2⟩ := ring_limb_nat (b:=lane) (i:=1) (by decide)
  obtain ⟨sel0,sel1,sel2⟩ := ring_limb_nat (b:=lane) (i:=(!r.root).toNat) (by omega)
  have dn1 : (dst+8#64).toNat = dst.toNat+8 := dv 1 (by decide)
  have dn2 : (dst+16#64).toNat = dst.toNat+16 := dv 2 (by decide)
  have dn3 : (dst+24#64).toNat = dst.toNat+24 := dv 3 (by decide)
  have dn4 : (dst+32#64).toNat = dst.toNat+32 := dv 4 (by decide)
  have dn5 : (dst+40#64).toNat = dst.toNat+40 := dv 5 (by decide)
  have o : ringCopyRun.res.obligs s := by
    simp only [Result.obligs,ringCopyRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,frame,ptr,out',loc,rdir,pick,off,
      pp,p0,p1,p2,p3,s1,s2,s3,sl,show 0#64 = (0:Word) from rfl,add_zero]
    refine ⟨ac 3 (by decide),ac 4 (by decide),ac 5 (by decide),d0,?_,
      ?_,?_,?_,?_,a0 1 (by decide),
      ?_,?_,?_,?_,?_,
      av 1 (by decide) 1 (by decide),?_,?_,?_,?_,
      ?_,av 1 (by decide) 2 (by decide),?_,?_,?_,
      ?_,?_,a0 0 (by decide),ac 1 (by decide),ac 2 (by decide),
      ?_,?_,?_,LowerLeaf.slot_access room.toRoom (d:=344) (by decide) (by decide) (by decide),?_,
      av 0 (by decide) 1 (by decide),?_,av 0 (by decide) 2 (by decide),?_,av (!r.root).toNat selected 2 (by decide),
      ?_,av (!r.root).toNat selected 1 (by decide),a0 (!r.root).toNat selected⟩
    all_goals rw [ne_eq,BitVec.toNat_eq]
    all_goals simp only [zero0,zero1,zero2,one0,one1,one2,sel0,sel1,sel2,dn1,dn2,dn3,dn4,dn5,fpword,
        show (1887488#64).toNat=1887488 from rfl,show (1887496#64).toNat=1887496 from rfl,
        show (1887504#64).toNat=1887504 from rfl]
    all_goals omega
  have hu : Steps signImage s 29 29 u := symRun_sound ringCopyRun ringCopy_at s pc o
  let left := FtsVerify.loadNode s (ringAt lane 0)
  let right := FtsVerify.loadNode s (ringAt lane 1)
  let other := FtsVerify.loadNode s (ringAt lane (!r.root).toNat)
  have mem (q : Word) : u.getMem q =
    if q=dst+24#64 then right.low else if q=dst+32#64 then right.middle else
    if q=dst+40#64 then right.high else if q=dst then left.low else
    if q=dst+8#64 then left.middle else if q=dst+16#64 then left.high else
    if q=digitAt 0+16#64 then other.high else if q=digitAt 0+8#64 then other.middle else
    if q=digitAt 0 then other.low else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,ringCopyRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
      frame,ptr,out',loc,rdir,pick,off,pp,p0,p1,p2,p3,s1,s2,s3,sl,show 0#64 = (0:Word) from rfl,add_zero,
      left,right,other,FtsVerify.loadNode,digitAt]
    rfl
  have cuts (j k : ℕ) (hj : j < 6) (hk : k < 6) (hne : j ≠ k) :
      dst+BitVec.ofNat 64 (8*j) ≠ dst+BitVec.ofNat 64 (8*k) := by
    rw [ne_eq,BitVec.toNat_eq,dv j hj,dv k hk]
    omega
  have away (j k : ℕ) (hj : j < 6) (hk : k < 3) :
      digitAt 0+BitVec.ofNat 64 (8*k) ≠ dst+BitVec.ofNat 64 (8*j) := by
    rw [ne_eq,BitVec.toNat_eq,dv j hj,digit_nat (by decide : 0<51) hk]
    have lo := room.ringLow
    omega
  have leftData : left.Holds (row.cells 0).endpoint := data 0 (by decide)
  have rightData : right.Holds (row.cells 1).endpoint := data 1 (by decide)
  have selectedData : other.Holds (row.cells (!r.root).toNat).endpoint := data _ selected
  refine ⟨u,hu,rfl,stack,?_,?_,?_,?_⟩
  · rw [NodeAt,mem,mem,mem]
    simp only [if_neg,if_true,if_false,if_pos rfl,
      show dst ≠ (dst+8#64) from by simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using cuts 0 1 (by decide) (by decide) (by decide),
      show dst ≠ (dst+16#64) from by simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using cuts 0 2 (by decide) (by decide) (by decide),
      show dst ≠ (dst+24#64) from by simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using cuts 0 3 (by decide) (by decide) (by decide),
      show dst ≠ (dst+32#64) from by simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using cuts 0 4 (by decide) (by decide) (by decide),
      show dst ≠ (dst+40#64) from by simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using cuts 0 5 (by decide) (by decide) (by decide),
      show (dst+8#64) ≠ dst from by simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using cuts 1 0 (by decide) (by decide) (by decide),
      show (dst+8#64) ≠ (dst+16#64) from cuts 1 2 (by decide) (by decide) (by decide),
      show (dst+8#64) ≠ (dst+24#64) from cuts 1 3 (by decide) (by decide) (by decide),
      show (dst+8#64) ≠ (dst+32#64) from cuts 1 4 (by decide) (by decide) (by decide),
      show (dst+8#64) ≠ (dst+40#64) from cuts 1 5 (by decide) (by decide) (by decide),
      show (dst+16#64) ≠ dst from by simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using cuts 2 0 (by decide) (by decide) (by decide),
      show (dst+16#64) ≠ (dst+8#64) from cuts 2 1 (by decide) (by decide) (by decide),
      show (dst+16#64) ≠ (dst+24#64) from cuts 2 3 (by decide) (by decide) (by decide),
      show (dst+16#64) ≠ (dst+32#64) from cuts 2 4 (by decide) (by decide) (by decide),
      show (dst+16#64) ≠ (dst+40#64) from cuts 2 5 (by decide) (by decide) (by decide)]
    exact leftData
  · rw [NodeAt,add_assoc,add_assoc,show 24#64+8#64=32#64 from rfl,show 24#64+16#64=40#64 from rfl,mem,mem,mem]
    simp only [if_neg,if_true,if_false,if_pos rfl,
      show (dst+24#64) ≠ dst from by simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using cuts 3 0 (by decide) (by decide) (by decide),
      show (dst+24#64) ≠ (dst+8#64) from cuts 3 1 (by decide) (by decide) (by decide),
      show (dst+24#64) ≠ (dst+16#64) from cuts 3 2 (by decide) (by decide) (by decide),
      show (dst+24#64) ≠ (dst+32#64) from cuts 3 4 (by decide) (by decide) (by decide),
      show (dst+24#64) ≠ (dst+40#64) from cuts 3 5 (by decide) (by decide) (by decide),
      show (dst+32#64) ≠ dst from by simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using cuts 4 0 (by decide) (by decide) (by decide),
      show (dst+32#64) ≠ (dst+8#64) from cuts 4 1 (by decide) (by decide) (by decide),
      show (dst+32#64) ≠ (dst+16#64) from cuts 4 2 (by decide) (by decide) (by decide),
      show (dst+32#64) ≠ (dst+24#64) from cuts 4 3 (by decide) (by decide) (by decide),
      show (dst+32#64) ≠ (dst+40#64) from cuts 4 5 (by decide) (by decide) (by decide),
      show (dst+40#64) ≠ dst from by simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using cuts 5 0 (by decide) (by decide) (by decide),
      show (dst+40#64) ≠ (dst+8#64) from cuts 5 1 (by decide) (by decide) (by decide),
      show (dst+40#64) ≠ (dst+16#64) from cuts 5 2 (by decide) (by decide) (by decide),
      show (dst+40#64) ≠ (dst+24#64) from cuts 5 3 (by decide) (by decide) (by decide),
      show (dst+40#64) ≠ (dst+32#64) from cuts 5 4 (by decide) (by decide) (by decide)]
    exact rightData
  · rw [NodeAt,mem,mem,mem]
    simp only [if_neg,if_true,if_false,if_pos rfl,
      show digitAt 0 ≠ dst from by simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using away 0 0 (by decide) (by decide),
      show digitAt 0 ≠ (dst+8#64) from away 1 0 (by decide) (by decide),
      show digitAt 0 ≠ (dst+16#64) from away 2 0 (by decide) (by decide),
      show digitAt 0 ≠ (dst+24#64) from away 3 0 (by decide) (by decide),
      show digitAt 0 ≠ (dst+32#64) from away 4 0 (by decide) (by decide),
      show digitAt 0 ≠ (dst+40#64) from away 5 0 (by decide) (by decide),
      show (digitAt 0+8#64) ≠ dst from by simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using away 0 1 (by decide) (by decide),
      show (digitAt 0+8#64) ≠ (dst+8#64) from away 1 1 (by decide) (by decide),
      show (digitAt 0+8#64) ≠ (dst+16#64) from away 2 1 (by decide) (by decide),
      show (digitAt 0+8#64) ≠ (dst+24#64) from away 3 1 (by decide) (by decide),
      show (digitAt 0+8#64) ≠ (dst+32#64) from away 4 1 (by decide) (by decide),
      show (digitAt 0+8#64) ≠ (dst+40#64) from away 5 1 (by decide) (by decide),
      show (digitAt 0+16#64) ≠ dst from by simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using away 0 2 (by decide) (by decide),
      show (digitAt 0+16#64) ≠ (dst+8#64) from away 1 2 (by decide) (by decide),
      show (digitAt 0+16#64) ≠ (dst+16#64) from away 2 2 (by decide) (by decide),
      show (digitAt 0+16#64) ≠ (dst+24#64) from away 3 2 (by decide) (by decide),
      show (digitAt 0+16#64) ≠ (dst+32#64) from away 4 2 (by decide) (by decide),
      show (digitAt 0+16#64) ≠ (dst+40#64) from away 5 2 (by decide) (by decide),
      show digitAt 0 ≠ (digitAt 0+8#64) from by decide,
      show digitAt 0 ≠ (digitAt 0+16#64) from by decide,
      show (digitAt 0+8#64) ≠ digitAt 0 from by decide,
      show (digitAt 0+8#64) ≠ (digitAt 0+16#64) from by decide,
      show (digitAt 0+16#64) ≠ digitAt 0 from by decide,
      show (digitAt 0+16#64) ≠ (digitAt 0+8#64) from by decide]
    exact selectedData
  · intro q hq
    rw [mem,if_neg (fun e => hq (.inr (.inr (.inr (.inr (.inr (.inr (.inl e)))))))),
      if_neg (fun e => hq (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl e))))))))),
      if_neg (fun e => hq (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (e)))))))))),
      if_neg (fun e => hq (.inr (.inr (.inr (.inl e))))),
      if_neg (fun e => hq (.inr (.inr (.inr (.inr (.inl e)))))),
      if_neg (fun e => hq (.inr (.inr (.inr (.inr (.inr (.inl e))))))),
      if_neg (fun e => hq (.inr (.inr (.inl e)))),
      if_neg (fun e => hq (.inr (.inl e))),
      if_neg (fun e => hq (.inl e))]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat)
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def finishRow (r : Route) (row : Row) : Tapered.Signed :=
  ⟨((row.cells 0).endpoint,(row.cells 1).endpoint),(row.cells (!r.root).toNat).endpoint,row.proof⟩

theorem finish_row_steps {s u : MachineState} {r : Route} {seed : Seed} {fp dst : Word} {row : Row} {lane : Bool}
    (g : Input s r seed fp dst) (h : ExecutedRow s u r fp dst 0 lane row) :
    ∃ v, Steps signImage u 47 47 v ∧ Returned s v fp dst (finishRow r row) := by
  obtain ⟨w,hw,pc,ptr,frame,stack,mem⟩ := zero_layer_exit h.pc h.cursor
  have depth := g.space.ringLow
  have moved {p : Word} {x : Node} : NodeAt u p x → NodeAt w p x := move_node (fun q _ => congrFun mem q)
  have persist := persist_mem h.persist mem
  have readDir : (w.getMem routeBase).toNat = r.root.toNat := (congrArg BitVec.toNat (congrFun mem _)).trans h.route.direction
  have cells : ∀ i < 2, NodeAt w (ringAt (!lane) i) (row.cells i).endpoint := fun i hi => moved (h.cells i hi)
  obtain ⟨t,ht,p⟩ := ring_copy g.space pc frame stack ptr persist.result readDir cells g.dstLow g.dstHigh g.dstAligned
  have dLow := g.dstLow
  have dHigh := g.dstHigh
  have addr (j : ℕ) (hj : j < 6) : (dst+BitVec.ofNat 64 (8*j)).toNat = dst.toNat+8*j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at dHigh
    omega
  have apart (q : Word) (hq : q.toNat < 1887488 ∨ 1887512 ≤ q.toNat)
      (hq' : q.toNat < dst.toNat ∨ dst.toNat+48 ≤ q.toNat) : ¬copyChanged dst q := by
    unfold copyChanged
    intro e
    have d0 : (digitAt 0).toNat = 1887488 := rfl
    have d1 : (digitAt 0+8#64).toNat = 1887496 := rfl
    have d2 : (digitAt 0+16#64).toNat = 1887504 := rfl
    have a1 : (dst+8#64).toNat = dst.toNat+8 := addr 1 (by decide)
    have a2 : (dst+16#64).toNat = dst.toNat+16 := addr 2 (by decide)
    have a3 : (dst+24#64).toNat = dst.toNat+24 := addr 3 (by decide)
    have a4 : (dst+32#64).toNat = dst.toNat+32 := addr 4 (by decide)
    have a5 : (dst+40#64).toNat = dst.toNat+40 := addr 5 (by decide)
    rcases e with e|e|e|e|e|e|e|e|e <;> rw [e] at hq hq' <;> omega
  have save : Saved s t fp := by
    intro rr hr
    have b : 8 ≤ BuildFrame.saveOffset rr ∧ BuildFrame.saveOffset rr ≤ 104 := by cases rr <;> first | decide | contradiction
    have a := slot_nat g.space.toRoom (d:=BuildFrame.saveOffset rr) (by omega)
    exact (p.mem _ (apart _ (.inr (by omega)) (.inl (by omega)))).trans (persist.saved rr hr)
  obtain ⟨hpop,ret,sp,reg,popMem⟩ := ring_pop g.space p.pc p.stack g.sp save
  have moved' {p : Word} {x : Node} : NodeAt t p x → NodeAt (returnedState t) p x :=
    move_node (fun q _ => congrFun popMem q)
  have unchangedDigit (j : ℕ) (lo : 1 ≤ j) (hi : j < 51) (x : Node)
      (atOld : NodeAt u (digitAt j) x) : NodeAt (returnedState t) (digitAt j) x := by
    apply moved'
    apply move_node _ (moved atOld)
    intro q hq
    obtain ⟨a,b,c⟩ := digit_limb_nat hi
    have hd : 1887512 ≤ q.toNat ∧ q.toNat < 1888712 := by rcases hq with e|e|e <;> rw [e] <;> omega
    exact p.mem q (apart q (.inr hd.1) (.inl (by omega)))
  refine ⟨_,(hw.trans ht).trans hpop,ret,sp,reg,moved' p.fst,moved' p.snd,moved' p.other,
    unchangedDigit 1 (by decide) (by decide) _ h.cut,
    fun j hj => unchangedDigit (j+2) (by omega) (by omega) _ (h.edges j (by omega) hj),?_⟩
  intro q hq hd hr hz
  exact (congrFun popMem q).trans ((p.mem q (apart q (by omega) hz)).trans (persist.mem q ⟨hq,hd,hr⟩))

theorem fts_sign_finish (r : Route) (seed : Seed) :
    ftsSignM ask r seed = finishRow r <$> ftsRoundsM ask r seed 49 := by
  simp only [ftsSignM,map_eq_bind_pure_comp,Function.comp_def,finishRow] <;> rfl


theorem build_ring {s : MachineState} {r : Route} {seed : Seed} {fp dst : Word} (h : Input s r seed fp dst) :
    Within signImage s (ftsSignM ask r seed) buildRingCycles (fun u x => Returned s u fp dst x) := by
  rw [fts_sign_finish]
  refine ((through_rounds h 48 (by decide)).suffix_steps (e:=47)
    (Q:=fun u row => Returned s u fp dst (finishRow r row)) ?_).map (finishRow r) (fun _ _ z => z)
  intro u row post
  obtain ⟨lane,hrow⟩ := post
  obtain ⟨v,steps,done⟩ := finish_row_steps h hrow
  exact ⟨v,47,47,steps,le_rfl,le_rfl,done⟩


end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot (Within)
open LowerLeaf (slot_nat)
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 3 instructions, 3 ordinary cycles. -/
def attemptRingCallCode : List (BitVec 32) := [
  0xf6840513#32, 0x00004097#32, 0x9d0080e7#32]

shrincs_block attemptRingCallRun := symRun {noAlias := true} attemptRingCallCode 0x1e8c#64 3

theorem attemptRingCall_at : CodeAt signImage 0x1e8c#64 attemptRingCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def attemptRingState (s : MachineState) := attemptRingCallRun.res.toState s

structure AttemptRingIn (s : MachineState) (r : Route) (seed : Seed) (fp : Word) : Prop where
  pc : s.pc = 0x1e8c
  stack : s.getReg .x2 = fp
  frame : s.getReg .x8 = fp+384#64
  room : Room fp
  route : RouteMemory s r
  seed : (⟨s.getMem 339536,s.getMem 339544,0⟩ : Triple).Holds (seed.setWidth 129)

theorem attempt_ring_enter {s : MachineState} {r : Route} {seed : Seed} {fp : Word} (h : AttemptRingIn s r seed fp) :
    Steps signImage s 3 3 (attemptRingState s) ∧
    Input (attemptRingState s) r seed fp (fp+232#64) ∧ (attemptRingState s).getReg .x1 = 0x1e98 ∧
    (attemptRingState s).mem = s.mem := by
  have small := h.room.high
  have al := h.room.aligned
  have bound : (fp+232#64).toNat = fp.toNat+232 := by
    rw [BitVec.toNat_add,show (232#64).toNat=232 from rfl,Nat.mod_eq_of_lt (by omega)]
  refine ⟨symRun_sound attemptRingCallRun attemptRingCall_at s h.pc (by trivial),
    ⟨rfl,h.stack,?_,h.room,by rw [bound];omega,by rw [bound];unfold MEMORY_BYTES;omega,
      by rw [bound];omega,h.route.keep h.room (fun _ _ _ => rfl),h.seed⟩,rfl,rfl⟩
  change s.getReg .x8+18446744073709551464#64 = _
  rw [h.frame,add_assoc]
  rfl

theorem attempt_ring {s : MachineState} {r : Route} {seed : Seed} {fp : Word} (h : AttemptRingIn s r seed fp) :
    Within signImage s (ftsSignM ask r seed) (3+buildRingCycles)
      (fun u x => u.pc = 0x1e98 ∧ Returned (attemptRingState s) u fp (fp+232#64) x) := by
  obtain ⟨step,entry,link,_⟩ := attempt_ring_enter h
  refine Within.prefix_steps step ((build_ring entry).weaken le_rfl (fun _ _ p => ⟨?_,p⟩))
    (e:=3) le_rfl le_rfl
  rw [p.pc,link]
  rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.RingBuild
