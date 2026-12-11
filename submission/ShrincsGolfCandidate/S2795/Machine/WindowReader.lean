import ShrincsGolfCandidate.S2795.Machine.Base
import ShrincsGolfCandidate.M167_2832.Machine.RvTactic

namespace ShrincsGolfCandidate.S2795.Machine.WindowReader

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

def code : List (BitVec 32) := [
  0xff857293#32, 0x00351313#32, 0x0002b503#32, 0x0082b583#32, 0x0102b383#32, 0x00655533#32,
  0xfff34293#32, 0x00559e33#32, 0x001e1e13#32, 0x01c56533#32, 0x0065d5b3#32, 0x005393b3#32,
  0x00139393#32, 0x0075e5b3#32, 0x00859593#32, 0x0085d593#32, 0x00008067#32
]

private theorem slice (s : MachineState) (p : Word) :
    readBuffer s p.toNat 15 =
      (readBuffer s (alignToDword p).toNat 24).extractLsb' (8 * (p.toNat % 8)) 120 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readBuffer_getLsbD s _ 15 i hi, BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  rw [readBuffer_getLsbD _ _ 24 _ (by omega)]
  rw [alignToDword_toNat]
  have := Nat.mod_le p.toNat 8
  rw [show (8 * (p.toNat % 8) + i) / 8 = p.toNat % 8 + i / 8 by omega,
      show (8 * (p.toNat % 8) + i) % 8 = i % 8 by omega,
      show p.toNat - p.toNat % 8 + (p.toNat % 8 + i / 8) = p.toNat + i / 8 by omega]

private theorem pieces (s : MachineState) (a : Word) (ha : a.toNat % 8 = 0)
    (bound : a.toNat + 24 < 2 ^ 64) (j : Nat) (hj : j < 3) :
    s.getMem (a + BitVec.ofNat 64 (8*j)) =
      (readBuffer s a.toNat 24).extractLsb' (64*j) 64 := by
  rw [readBuffer_eq_packWords s a 3 ha bound]
  rw [BitVec.extractLsb'_cast]
  exact (Wire.unpackWord_packWords 3 (fun j => s.getMem (a + BitVec.ofNat 64 (8*j))) hj).symm

private theorem shifts (p : Word) :
    (p <<< 3).toNat % 64 = 8 * (p.toNat % 8) ∧
    ((p <<< 3) ^^^ 18446744073709551615#64).toNat % 64 = 63 - 8 * (p.toNat % 8) := by
  have h : (p <<< 3).toNat % 64 = 8 * (p.toNat % 8) := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  refine ⟨h, ?_⟩
  rw [show (p <<< 3) ^^^ 18446744073709551615#64 = ~~~(p <<< 3) from BitVec.xor_allOnes, BitVec.toNat_not]
  have := (p <<< 3).isLt
  omega

private theorem splice (v : BitVec 192) (k : Nat) (hk : k < 8) :
    let a := v.extractLsb' 0 64
    let b := v.extractLsb' 64 64
    let c := v.extractLsb' 128 64
    let lo := a >>> (8*k) ||| ((b <<< (63-8*k)) <<< 1)
    let hi := b >>> (8*k) ||| ((c <<< (63-8*k)) <<< 1)
    let buf := v.extractLsb' (8*k) 120
    lo = buf.extractLsb' 0 64 ∧
    (hi <<< 8) >>> 8 = (buf.extractLsb' 64 56).zeroExtend 64 := by
  have merge (start : Nat) :
      v.extractLsb' start 64 >>> (8*k) ||| ((v.extractLsb' (start+64) 64 <<< (63-8*k)) <<< 1) =
        v.extractLsb' (start+8*k) 64 := by
    rw [← BitVec.shiftLeft_add]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h : 8*k+i < 64
    · simp [h, show i < 63-8*k+1 by omega, Nat.add_assoc]
    · have hleft : ¬ i < 63-8*k+1 := by omega
      have hlen : i-(63-8*k+1) < 64 := by omega
      have heq : start+64+(i-(63-8*k+1)) = start+8*k+i := by omega
      simp [h, hleft, hlen, heq]
  dsimp only
  rw [merge 0, merge 64]
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < 120 by omega]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change _ = (BitVec.setWidth 64 ((v.extractLsb' (8*k) 120).extractLsb' 64 56)).getLsbD i
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases h : i < 56
    · simp [h, hi, show i+8 < 64 by omega, show i+64 < 120 by omega,
        Nat.add_comm, Nat.add_left_comm]
    · simp [h, show ¬ 8+i < 64 by omega]

def clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x28]

private def body := code.take 16
shrincs_block run := symRun {} body 0x1000#64 16

theorem spec {image : Image} {base : Word}
    (hc : CodeAt image base code) (s : MachineState) (pc : s.pc = base)
    (p : Word) (hm : p.toNat + 24 ≤ 0x1000000) (hp : s.getReg .x10 = p) :
    ∃ t : MachineState, Steps image s 17 17 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (readBuffer s p.toNat 15).extractLsb' 0 64 ∧
      t.getReg .x11 = ((readBuffer s p.toNat 15).extractLsb' 64 56).zeroExtend 64 ∧
      RegsPreserved clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  let a := alignToDword p
  have ha : a.toNat % 8 = 0 := by dsimp [a]; rw [alignToDword_toNat]; omega
  have hab : a.toNat + 24 ≤ 0x1000000 := by dsimp [a]; rw [alignToDword_toNat]; omega
  have val (n : Nat) (hn : n ≤ 16) (h8 : n % 8 = 0) : accessValid (a + BitVec.ofNat 64 n) 8 = true := by
    apply accessValid_of_nat
    all_goals rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.toNat + n < 2 ^ 64)]
    · unfold MEMORY_BYTES; omega
    · omega
  have obs : run.res.obligs s := by
    simp only [Result.obligs, run.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval, hp]
    exact ⟨val 16 (by decide) (by decide), val 8 (by decide) (by decide), val 0 (by decide) (by decide)⟩
  have sub : CodeAt image base body := by simpa [body] using CodeAt.sub hc 0 16 (by decide)
  have st := symRun_reloc run (by decide) sub s pc obs
  let u := run.res.st.toState s (run.res.pc.eval s + (base - 0x1000#64))
  have up : u.pc = base + BitVec.ofNat 64 (4*16) := by
    change 0x1040#64 + (base - 0x1000#64) = _; bv_omega
  have ret := Steps.of_ret hc 16 rfl u up
  have fr : RegsPreserved clob s u := SymState.regsPreserved (by decide : regFilePreserved clob run.res.st.regs = true) s _
  have mem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil (by rfl : run.res.st.mem = []) s _
  have w0 := pieces s a ha (by omega) 0 (by decide)
  have w1 := pieces s a ha (by omega) 1 (by decide)
  have w2 := pieces s a ha (by omega) 2 (by decide)
  let v := readBuffer s a.toNat 24
  change s.getMem (a + 0#64) = v.extractLsb' 0 64 at w0
  change s.getMem (a + 8#64) = v.extractLsb' 64 64 at w1
  change s.getMem (a + 16#64) = v.extractLsb' 128 64 at w2
  rw [BitVec.add_zero] at w0
  obtain ⟨hlo,hhi⟩ := splice v (p.toNat % 8) (by omega)
  refine ⟨_, Steps.of_eq (st.trans ret) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [fr .x1 (by decide)]
  · rw [MachineState.getReg_setPC, slice s p]
    change (run.res.st.toState s _).getReg _ = _
    rw [SymState.toState_getReg]
    simp only [run.res, RegFile.get, E.eval, BinOp.eval, hp]
    change s.getMem a >>> ((p <<< 3).toNat % 64) |||
      ((s.getMem (a + 8#64) <<< (((p <<< 3) ^^^ 18446744073709551615#64).toNat % 64)) <<< 1) = _
    rw [w0,w1,(shifts p).1,(shifts p).2]
    exact hlo
  · rw [MachineState.getReg_setPC, slice s p]
    change (run.res.st.toState s _).getReg _ = _
    rw [SymState.toState_getReg]
    simp only [run.res, RegFile.get, E.eval, BinOp.eval, hp]
    change ((s.getMem (a + 8#64) >>> ((p <<< 3).toNat % 64) |||
      ((s.getMem (a + 16#64) <<< (((p <<< 3) ^^^ 18446744073709551615#64).toNat % 64)) <<< 1)) <<< 8) >>> 8 = _
    rw [w1,w2,(shifts p).1,(shifts p).2]
    exact hhi
  · intro r hr; rw [MachineState.getReg_setPC]; exact fr r hr
  · intro b; rw [MachineState.getMem_setPC, mem]

end ShrincsGolfCandidate.S2795.Machine.WindowReader
