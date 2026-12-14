import ShrincsGolfCandidate.Match.Tapered.MachineUnpack

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace VerifyInput
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- The low digit of the remaining integer in a product encoding. -/
def Packed {α : Type} (n : ℕ) (r : Radix α) (x : α) := n % r.size = (r.pack x).val

theorem Packed.left {α β : Type} {a : Radix α} {b : Radix β}
    {n : ℕ} {x : α × β} (h : Packed n (a.prod b) x) : Packed n a x.1 := by
  change n % (a.size*b.size) = (a.pack x.1).val + a.size * (b.pack x.2).val at h
  unfold Packed
  rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right a.size b.size),h,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (a.pack x.1).isLt]

theorem Packed.right {α β : Type} {a : Radix α} {b : Radix β}
    {n : ℕ} {x : α × β} (h : Packed n (a.prod b) x) : Packed (n/a.size) b x.2 := by
  change n % (a.size*b.size) = (a.pack x.1).val + a.size * (b.pack x.2).val at h
  have ha := (a.pack x.1).isLt
  unfold Packed
  rw [← Nat.mod_mul_right_div_self,h,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt ha,Nat.zero_add]

theorem Packed.digit {n r : ℕ} {x : Fin r} (h : Packed n (Radix.digit r) x) :
    n % r = x.val := h

theorem Packed.index {n r k : ℕ} {f : Fin k → Fin r} (h : Packed n (Radix.vec r k) f)
    (i : ℕ) (hi : i < k) : n / r^i % r = (f ⟨i,hi⟩).val := by
  induction k generalizing n i with
  | zero => omega
  | succ k ih =>
    have hs : Packed n ((Radix.digit r).prod (Radix.vec r k))
        (f 0,fun j => f j.succ) := h
    cases i with
    | zero =>
      rw [pow_zero,Nat.div_one]
      exact hs.left.digit
    | succ i =>
      rw [Nat.pow_succ',← Nat.div_div_eq_div_mul]
      exact ih hs.right i (by omega)

theorem wire_packed {sig : Sig} {x : ParsedSig} (h : decode sig = some x) :
    Packed sig.toNat wireFields (partitionFields x) := by
  change Packed sig.toNat layout x
  rw [← encode_decode h,encode,Radix.toBits,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (layout.pack x).isLt wire_size.1),Packed,
    Nat.mod_eq_of_lt (layout.pack x).isLt]

theorem header_packed {n : ℕ} {x : Header} (h : Packed n header x) :
    wireNonce n = nonceNum (x.1,x.2.1) ∧ n / 2^97 % 2^24 = x.2.2.val := by
  unfold header at h
  have ha : n % 2^95 = x.1.val := h.left.digit
  have hb : n / 2^95 % 4 = x.2.1.val := h.right.left.digit
  have hc : n / 2^95 / 4 % 2^24 = x.2.2.val := h.right.right.digit
  simp only [nonceNum,wireNonce,← ha,← hb,← hc]
  constructor <;> omega


theorem Packed.next {α β : Type} {a : Radix α} {b : Radix β}
    {n v : ℕ} {x : α × β} (h : Packed n (a.prod b) x) (e : n/a.size = v) :
    Packed v b x.2 := e ▸ h.right

def highVectors :=
  (Radix.vec A 49).prod ((Radix.vec A htChains).prod (Radix.vec A authSlots))

def wideFields :=
  (Radix.digit merkleRadix).prod ((Radix.digit guardRadix).prod
    ((four R_nonce).prod ((four authRadix).prod ((Radix.digit (THI * 2^TLO)).prod highVectors))))

def highParts (x : ParsedSig) := (heads x.2.1.2.2,heads x.2.2.2.2.2.1,x.2.2.2.2.2.2.1)
def wideParts (x : ParsedSig) :=
  (x.2.1.1,x.2.1.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,highParts x)

structure PackedFront (n : ℕ) (x : ParsedSig) : Prop where
  nonce : wireNonce n = nonceNum (signedNonce x)
  ctr : n / 2^97 % 2^24 = x.1.2.2.val
  stream : wireStream n = HT.stream x.2.2
  edges : Packed (n / 2^3788) (Radix.vec (2^121) 49) (limbs x.2.1.2.2)
  cuts : Packed (n / 2^9717) (Radix.vec (2^121) htChains) (limbs x.2.2.2.2.2.1)
  large : Packed (wideInput n 0) wideFields (wideParts x)

set_option exponentiation.threshold 24000 in
theorem packed_front {n : ℕ} {x : ParsedSig} (h : Packed n wireFields (partitionFields x)) :
    PackedFront n x := by
  unfold wireFields at h
  have hp := header_packed h.left
  have h₁ := h.next (v:=n/2^121) (by rfl)
  have h₂ := h₁.next (v:=n/2^3788) (by rw [Nat.div_div_eq_div_mul];rfl)
  have h₃ := h₂.next (v:=n/2^9717) (by rw [Radix.vec_size,Nat.div_div_eq_div_mul];rfl)
  have h₄ := h₃.next (v:=wideInput n 0) (by
    rw [Radix.vec_size,Nat.div_div_eq_div_mul,wideInput,wideProd,Nat.div_one];rfl)
  exact ⟨hp.1,hp.2,h₁.left.digit,h₂.left,h₃.left,h₄⟩


theorem wide_step_eq (n j : ℕ) : wideInput n j / wideBase j = wideInput n (j+1) := by
  rw [wideInput,wideInput,wideProd,Nat.div_div_eq_div_mul _ (wideProd j)]

theorem packed_auth {n : ℕ} {z : HTFields}
    (h : Packed (wideInput n 3) (four authRadix) z.2.1) :
    ∀ l, l < 4 → wideDigit n (3+l) = HT.rem0 z l := by
  unfold four at h
  have h₁ := h.next (v:=wideInput n 4) (wide_step_eq _ 3)
  have h₂ := h₁.next (v:=wideInput n 5) (wide_step_eq _ 4)
  intro l hl
  interval_cases l
  · exact h.left.digit
  · exact h₁.left.digit
  · exact h₂.left.digit
  · have he : Packed (wideInput n 6) (Radix.digit (authRadix 3)) z.2.1.2.2.2 :=
      h₂.next (wide_step_eq _ 5)
    exact he.digit

theorem wide_auth_size (n : ℕ) :
    wideInput n 3 / (four authRadix).size = wideInput n 7 := by
  rw [wideInput,wideInput,Nat.div_div_eq_div_mul _ (wideProd 3)]
  rfl

structure PackedBack (n : ℕ) (x : ParsedSig) : Prop where
  peer : wideDigit n 0 = x.2.1.1.val
  cut : wideDigit n 1 = x.2.1.2.1.val
  salt : wideDigit n 2 = salts x.2.2 0
  rem : ∀ l, l < 4 → wideDigit n (3+l) = HT.rem0 x.2.2 l
  top : wideDigit n 7 = x.2.2.2.2.1.val
  high : Packed (wideInput n 8) highVectors (highParts x)

theorem packed_back {n : ℕ} {x : ParsedSig} (h : PackedFront n x) :
    PackedBack n x := by
  have he := h.large
  unfold wideFields at he
  have h₁ := he.next (v:=wideInput n 1) (wide_step_eq _ 0)
  have h₂ := h₁.next (v:=wideInput n 2) (wide_step_eq _ 1)
  have h₃ := h₂.next (v:=wideInput n 3) (wide_step_eq _ 2)
  have h₇ := h₃.next (wide_auth_size n)
  have h₈ := h₇.next (v:=wideInput n 8) (wide_step_eq _ 7)
  exact ⟨he.left.digit,h₁.left.digit,h₂.left,packed_auth h₃.left,h₇.left.digit,h₈⟩


theorem low_coord {k n d j : ℕ} {xs : Fin k → Fin chainRadix}
    (h : Packed (n / 2^(3788+121*d)) (Radix.vec (2^121) k) (limbs xs)) (hj : j < k) :
    headLow n (d+j) = (xs ⟨j,hj⟩).val % 2^121 := by
  have ht := h.index j hj
  rw [Nat.div_div_eq_div_mul,← pow_mul,← pow_add,
    show 3788+121*d+121*j=3788+121*(d+j) by omega] at ht
  exact ht

theorem high_coord {k n d j : ℕ} {xs : Fin k → Fin A}
    (h : Packed (headInput n d) (Radix.vec A k) xs) (hj : j < k) :
    headDigit n (d+j) = (xs ⟨j,hj⟩).val := by
  have ht := h.index j hj
  change wideInput n 8 / 135^d / 135^j % 135 = (xs ⟨j,hj⟩).val at ht
  rw [Nat.div_div_eq_div_mul _ (135^d),← pow_add] at ht
  exact ht

theorem head_coord {k n d j : ℕ} {xs : Fin k → Fin chainRadix}
    (hl : Packed (n / 2^(3788+121*d)) (Radix.vec (2^121) k) (limbs xs))
    (hh : Packed (headInput n d) (Radix.vec A k) (heads xs)) (hj : j < k) :
    headNode n (d+j) = BitVec.ofNat 129 (xs ⟨j,hj⟩).val := by
  rw [headNode,low_coord hl hj,high_coord hh hj]
  have e : (heads xs ⟨j,hj⟩).val = (xs ⟨j,hj⟩).val / 2^121 := rfl
  rw [e,Nat.mod_add_div]

structure PackedHeads (n : ℕ) (x : ParsedSig) : Prop where
  edges : ∀ j, j < 49 → headNode n j = x.2.1.opening.edge j
  cuts : ∀ l, l < 4 → ∀ j, j < L l → headNode n (49+(HT.chainOff l+j)) = HT.cut x.2.2 l j
  path : ∀ j, j < 32 → headDigit n (134+j) = HT.hi x.2.2 j

set_option exponentiation.threshold 24000 in
theorem packed_heads {n : ℕ} {x : ParsedSig} (hf : PackedFront n x) (hb : PackedBack n x) :
    PackedHeads n x := by
  have h := hb.high
  unfold highVectors at h
  have h₁ := h.next (v:=headInput n 49) (by rw [Radix.vec_size];rfl)
  have h₂ := h₁.next (v:=headInput n 134) (by
    rw [Radix.vec_size,headInput,headInput,Nat.div_div_eq_div_mul _ (135^49)];rfl)
  constructor
  · intro j hj
    have he := head_coord (n:=n) (d:=0) (xs:=x.2.1.2.2) hf.edges
      (by rw [headInput,pow_zero,Nat.div_one];exact h.left) hj
    rw [Nat.zero_add] at he
    rw [he,FtsFields.opening]
    simp only [dif_pos hj]
  · intro l hl j hj
    have he : HT.chainOff l+j < htChains := chain_bound hl hj
    rw [HT.cut,dif_pos he]
    exact head_coord (d:=49) (xs:=x.2.2.2.2.2.1) hf.cuts h₁.left he
  · intro j hj
    have he : j < authSlots := hj
    rw [HT.hi,dif_pos he]
    exact high_coord h₂ he


theorem edge_values {s : MachineState} {n : ℕ} {x : ParsedSig}
    (h : HeadData s n 166) (hp : PackedHeads n x) (j : ℕ) (hj : j < 49) :
    NodeAt s (FtsVerify.digit (j+2)) (x.2.1.opening.edge j) := by
  have he := (h j (by omega)).1 (by omega)
  rw [digitDone,if_pos (by omega),headAddr,headSlot,if_pos hj,hp.edges j hj] at he
  exact he

theorem cut_values {s : MachineState} {n : ℕ} {x : ParsedSig}
    (h : HeadData s n 166) (hp : PackedHeads n x) (l : ℕ) (hl : l < 4)
    (j : ℕ) (hj : j < L l) : NodeAt s (cutAddr l j) (HT.cut x.2.2 l j) := by
  have hb := chain_bound hl hj
  have he := (h (49+(HT.chainOff l+j)) (by omega)).1 (by omega)
  rw [digitDone,if_pos (by omega),headAddr,headSlot,if_neg (by omega),
    show 49+(HT.chainOff l+j)+8 = 57+(HT.chainOff l+j) by omega,hp.cuts l hl j hj] at he
  exact he

theorem path_values {s : MachineState} {n : ℕ} {x : ParsedSig} (h : HeadData s n 166)
    (hs : StreamWords s n) (hf : PackedFront n x) (hp : PackedHeads n x) : PackedPath s x.2.2 := by
  constructor
  · intro j hj
    have he := hs j hj
    rw [hf.stream] at he
    exact he
  · intro j hj
    have he := (h (134+j) (by omega)).1 (by omega)
    rw [digitDone,if_neg (by omega),headAddr,headSlot,if_neg (by omega),
      show 134+j+8=142+j by omega,hp.path j hj] at he
    exact he

theorem rem_values {s : MachineState} {n : ℕ} {x : ParsedSig}
    (h : WideData s n 8) (hb : PackedBack n x) (l : ℕ) (hl : l < 4) :
    remData s x.2.2 l := by
  have he := h (3+l) (by omega)
  rw [hb.rem l hl,wideAddr,wideId,if_neg (by omega),show 3+l+49=52+l by omega] at he
  exact ⟨he.low,he.mid⟩

theorem decoded_input {s : MachineState} {sig : Sig} {msg : Message} {pk : PublicKey}
    (h : ReadyWire s msg pk sig) (x : ParsedSig) (hd : decode sig = some x) :
    Unpacked s pk msg x := by
  have hf := packed_front (wire_packed hd)
  have hb := packed_back hf
  have hp := packed_heads hf hb
  have h0 := h.wide 0 (by decide)
  have h1 := h.wide 1 (by decide)
  have h2 := h.wide 2 (by decide)
  have h7 := h.wide 7 (by decide)
  rw [hb.peer] at h0
  rw [hb.cut] at h1
  rw [hb.top] at h7
  refine ⟨h.frame,h.fp,⟨h.key,h.ctr.trans hf.ctr,?_,?_,edge_values h.heads hp,?_,
    rem_values h.wide hb,cut_values h.heads hp,path_values h.heads h.path hf hp,
    h.slot,h.off,h.tables⟩,⟨h7.low,h7.mid⟩,h.nonce.trans hf.nonce,h.message⟩
  · exact h0.node (lt_of_lt_of_le x.2.1.1.isLt (by decide))
  · exact h1.node (lt_of_lt_of_le x.2.1.2.1.isLt (by decide))
  · have hx : wideDigit sig.toNat 2 < 13200 := Nat.mod_lt _ (by decide : 0 < wideBase 2)
    change (s.getMem (wideAddr 2)).toNat = _
    rw [h2.low,lo_nat,Nat.mod_eq_of_lt (by omega),hb.salt]

/-- Includes the noncanonical and all early rejection paths. -/
theorem verify_body (i : Input candidate.sizes .verify) : Body .verify i := by
  obtain ⟨msg,pk,sig⟩ := i
  obtain ⟨u,k,c,hu,hk,hc,h⟩ := unpack_native msg pk sig
  exact after_unpack msg pk sig hu h.pc h.frame h.valid (decoded_input h) (by omega) (by omega)

theorem verify_refines (i : Input candidate.sizes .verify) (h : Hash) : Refines .verify i h :=
  refinement .verify i (verify_body i) h

theorem verify_cycles (i : Input candidate.sizes .verify) (h : Hash) :
    (evalWithAnswerFn h (candidate.run .verify i)).cycles ≤ 549600 :=
  (verify_refines i h).2.2.2.2 rfl

theorem verify_compressions (i : Input candidate.sizes .verify) (h : Hash) :
    (evalWithAnswerFn h (candidate.run .verify i)).compressions ≤ 2254 :=
  (verify_refines i h).2.1.trans_le (verify_blocks h i)

end VerifyInput
end ShrincsGolfCandidate.Match.Tapered.Native
