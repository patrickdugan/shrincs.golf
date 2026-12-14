import ShrincsGolfCandidate.Match.Tapered.MachineDigits

/-!
# Signer control flow

The scan counts hash queries while the retry register counts failed signing
attempts. The two budgets are independent. The result of an unsuccessful
attempt determines which exclusion byte is changed before scanning resumes.
-/
namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf REJ_CAP)
open Contest ShrincsGolfCandidate.Match.Tapered.Native.Scan

set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

abbrev Tops := List ℕ
abbrev Pairs := List (ℕ × ℕ)

def index3 (d : Digest) : ℕ := HT.leaf d.1 3
def index2 (d : Digest) : ℕ := HT.leaf d.1 2
def id2 (d : Digest) : ℕ := 512 * index3 d + index2 d
def tag3 (i : ℕ) := addr3 (BitVec.ofNat 64 i)
def tag2 (i : ℕ) := addr2 (BitVec.ofNat 64 i)

theorem index3_lt (d : Digest) : index3 d < 412 :=
  Nat.mod_lt _ (by decide : 0 < N 3)
theorem index2_lt (d : Digest) : index2 d < 512 :=
  Nat.mod_lt _ (by decide : 0 < N 2)
theorem id2_lt (d : Digest) : id2 d < 210944 := by
  have := index3_lt d
  have := index2_lt d
  unfold id2
  omega

theorem tag3_nat {i : ℕ} (hi : i < 412) : (tag3 i).toNat = 128176 + i := by
  rw [tag3,addr3,BitVec.toNat_add,BitVec.toNat_ofNat]
  change (128176 + i % 2^64) % 2^64 = _
  omega

theorem tag2_nat {i : ℕ} (hi : i < 210944) : (tag2 i).toNat = 128588 + i := by
  rw [tag2,addr2,BitVec.toNat_add,BitVec.toNat_ofNat]
  change (128588 + i % 2^64) % 2^64 = _
  omega

theorem selected_indices {s : MachineState} {x : Answer} {t : Top} {a : Tops} {b : Pairs}
    {d : Digest} (h : chooseDigest t a b x = some d) (ptr : Pointers s x) :
    s.getReg .x27 = tag3 (index3 d) ∧ s.getReg .x15 = tag2 (id2 d) := by
  unfold chooseDigest decodeHMsgTarget at h
  cases hd : decodeHMsg x with
  | none => simp [hd] at h
  | some q =>
    rcases q with ⟨k,q⟩
    simp only [hd,Option.bind_eq_bind,Option.bind_some] at h
    by_cases he : k = topTarget t q.1
    · simp only [he,↓reduceIte] at h
      split at h
      · contradiction
      · cases h
        obtain ⟨_,_,_,ht,hb⟩ := fields hd
        rw [ptr.2.2,ptr.2.1,tag3,tag2,index3,id2,index3,index2,← hb,← ht]
        simp
    · simp [he] at h

def new3 (l : ℕ) (d : Digest) (a : Tops) : Tops :=
  if l = 3 then index3 d :: a else a

def new2 (l : ℕ) (d : Digest) (b : Pairs) : Pairs :=
  if l = 2 then (index3 d,index2 d) :: b else b

def flag (s : MachineState) (l : ℕ) (d : Digest) : MachineState :=
  if l = 3 then s.setByte (tag3 (index3 d)) 1
  else if l = 2 then s.setByte (tag2 (id2 d)) 1
  else s

def changes (s u : MachineState) : Prop :=
  MemEqOutside [(128160,339536),(16769552,16769648)] s u

theorem flag_changes (s : MachineState) (l : ℕ) (d : Digest) : changes s (flag s l d) := by
  intro w hw
  have hw' : w.toNat < 128160 ∨ 339536 ≤ w.toNat := hw (128160,339536) (by simp)
  have hi := index3_lt d
  have hj := id2_lt d
  unfold flag
  split_ifs
  · rw [getMem_setByte_ne]
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,tag3_nat hi]; omega
  · rw [getMem_setByte_ne]
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,tag2_nat hj]; omega
  · rfl

theorem flag_ready {s : MachineState} {t : Top} {a : Tops} {b : Pairs}
    (h : ReadyTables s t a b) (l : ℕ) (d : Digest) :
    ReadyTables (flag s l d) t (new3 l d a) (new2 l d b) := by
  have hi := index3_lt d
  have hj := id2_lt d
  have hz := tables_mark _ _ _ _ _ _ h l (index3 d) (index2 d) (index2_lt d)
  refine ⟨?_,?_,?_⟩
  · intro p
    rw [← h.target p,required,required,flag_changes]
    have hp : HT.leaf p 3 < 412 := Nat.mod_lt _ (by decide : 0 < N 3)
    have hv : (neededAddr (BitVec.ofNat 64 (HT.leaf p 3))).toNat =
        16769744 + HT.leaf p 3 * 8 := by
      rw [neededAddr,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
      change (16769744 + HT.leaf p 3 % 2^64 * 2^3 % 2^64) % 2^64 = _
      omega
    simp [hv]; omega
  · intro k hk
    refine Eq.trans ?_ (hz.marked3 k hk)
    change ((flag s l d).getByte (tag3 k) != 0) =
      if l = 3 ∧ k = index3 d then true else (s.getByte (tag3 k) != 0)
    by_cases h3 : l = 3
    · rw [flag,if_pos h3]
      by_cases he : k = index3 d
      · rw [if_pos ⟨h3,he⟩,he,getByte_setByte_eq]; rfl
      · rw [if_neg (by simp [he]),getByte_setByte_ne]
        rw [ne_eq,BitVec.toNat_eq,tag3_nat hi,tag3_nat hk];omega
    · rw [if_neg (by simp [h3]),flag,if_neg h3]
      split
      · rw [getByte_setByte_ne]
        rw [ne_eq,BitVec.toNat_eq,tag2_nat hj,tag3_nat hk];omega
      · rfl
  · intro k j hk hj'
    have hkj : 512*k+j < 210944 := by omega
    refine Eq.trans ?_ (hz.marked2 k j hk hj')
    change ((flag s l d).getByte (tag2 (512*k+j)) != 0) =
      if l = 2 ∧ 512*k+j = id2 d then true else (s.getByte (tag2 (512*k+j)) != 0)
    by_cases h3 : l = 3
    · rw [if_neg (by omega),flag,if_pos h3,getByte_setByte_ne]
      rw [ne_eq,BitVec.toNat_eq,tag3_nat hi,tag2_nat hkj];omega
    · rw [flag,if_neg h3]
      by_cases h2 : l = 2
      · rw [if_pos h2]
        by_cases he : 512*k+j = id2 d
        · rw [if_pos ⟨h2,he⟩,he,getByte_setByte_eq]; rfl
        · rw [if_neg (by simp [he]),getByte_setByte_ne]
          rw [ne_eq,BitVec.toNat_eq,tag2_nat hj,tag2_nat hkj];omega
      · rw [if_neg h2,if_neg (by simp [h2])]

def statusCode : List (BitVec 32) := [
  0x00400593#32, 0x06b50c63#32]

shrincs_block statusRun := symRun {noAlias := true} statusCode 0x1000#64 2

theorem status_at : CodeAt signImage 0x1720#64 statusCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def budgetCode : List (BitVec 32) := [
  0x000015b7#32, 0x40b405b3#32, 0x1c85b303#32, 0x02030263#32]

shrincs_block budgetRun := symRun {noAlias := true} budgetCode 0x1000#64 4

theorem budget_at : CodeAt signImage 0x1728#64 budgetCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def level3Code : List (BitVec 32) := [
  0x00300393#32, 0xb47508e3#32]

shrincs_block level3Run := symRun {noAlias := true} level3Code 0x1000#64 2

theorem level3_at : CodeAt signImage 0x1738#64 level3Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def level2Code : List (BitVec 32) := [
  0x000015b7#32, 0x40b405b3#32, 0x1a05bd83#32, 0x00200593#32, 0xb2b50ee3#32]

shrincs_block level2Run := symRun {noAlias := true} level2Code 0x1000#64 5

theorem level2_at : CodeAt signImage 0x1740#64 level2Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def reloadCode : List (BitVec 32) := [
  0xfff30313#32, 0x00001537#32, 0x40a40533#32, 0x1c053e03#32, 0x00001537#32,
  0x40a40533#32, 0x1b853e83#32, 0x00001537#32, 0x40a40533#32, 0x1b053f03#32,
  0x00001537#32, 0x40a40533#32, 0x1a853f83#32, 0x80040093#32, 0xab008093#32]

shrincs_block reloadRun := symRun {noAlias := true} reloadCode 0x1000#64 15

theorem reload_at : CodeAt signImage 0x1294#64 reloadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def successCode : List (BitVec 32) := [
  0x00000513#32, 0xfbdff06f#32]

shrincs_block successRun := symRun {noAlias := true} successCode 0x1000#64 2

theorem success_at : CodeAt signImage 0x179c#64 successCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- Four immutable reload slots live just above the bottom of the run frame. -/
structure Backup (s : MachineState) : Prop where
  c : s.getMem 16769504 = 0x60a3aa450eaaf4b8
  b : s.getMem 16769496 = 0x8204ddafd9ffffff
  recip : s.getMem 16769488 = 595056260442243601
  target : s.getMem 16769480 = -154000

/-- The helper calls may also need a representation invariant on the seed,
top tree and other read-only data outside the scan's scratch space. -/
structure Region where
  holds : MachineState → Prop
  stable : ∀ {s u}, holds s → changes s u → holds u
  radices : ∀ {s}, holds s → Digits.Radices s
  tables : ∀ {s}, holds s → Routing.Tables .signer s

structure Core (R : Region) (t : Top) (m : Answer) (r : Salt) (i : ℕ)
    (a : Tops) (b : Pairs) (s : MachineState) : Prop where
  mem : R.holds s
  frame : Frame .sign s
  backup : Backup s
  tables : ReadyTables s t a b
  input : message s m
  sp : s.getReg .x8 = 16773152
  trial : (s.getReg .x9).toNat = i
  salt : ((s.getReg .x21).toNat + (s.getReg .x22).toNat * 2^64) % 2^97 = r.val
  base : s.getReg .x19 = 16769544
  boundD : s.getReg .x26 = 0xffffffffffffd437
  modulus : s.getReg .x23 = 30732625
  mask : s.getReg .x18 = 0xffffffff
  target : s.getReg .x20 = 154000
  global : s.getReg .x24 = 0x1f000
  zero : s.getReg .x25 = 0

structure Ready (R : Region) (t : Top) (m : Answer) (r : Salt) (i left : ℕ)
    (a : Tops) (b : Pairs) (s : MachineState) : Prop where
  mem : R.holds s
  frame : Frame .sign s
  backup : Backup s
  tables : ReadyTables s t a b
  loop : Loop s r m i
  budget : (s.getReg .x6).toNat = left

def changed : List Reg :=
  [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x27,.x28,.x29,.x30,.x31]

section
variable {R : Region} {t : Top} {m : Answer} {r : Salt} {i left : ℕ} {a : Tops} {b : Pairs}
  {s u : MachineState}

theorem Backup.keep (h : Backup s) (hm : changes s u) : Backup u := by
  refine ⟨(hm _ (by decide)).trans h.c,(hm _ (by decide)).trans h.b,
    (hm _ (by decide)).trans h.recip,(hm _ (by decide)).trans h.target⟩

theorem Core.keep {a' : Tops} {b' : Pairs} (h : Core R t m r i a b s)
    (hr : RegsPreserved changed s u) (hm : changes s u) (ht : ReadyTables u t a' b') :
    Core R t m r i a' b' u := by
  refine ⟨R.stable h.mem hm,⟨(hr _ (by decide)).trans h.frame.1,
    (hm _ (by decide)).trans h.frame.2⟩, h.backup.keep hm,ht,?_,
    (hr _ (by decide)).trans h.sp,?_,?_,(hr _ (by decide)).trans h.base,
    (hr _ (by decide)).trans h.boundD,(hr _ (by decide)).trans h.modulus,
    (hr _ (by decide)).trans h.mask,(hr _ (by decide)).trans h.target,
    (hr _ (by decide)).trans h.global,(hr _ (by decide)).trans h.zero⟩
  · rw [message,hm 48 (by decide),hm 56 (by decide),hm 64 (by decide),hm 72 (by decide)]
    exact h.input
  · rw [hr .x9 (by decide),h.trial]
  · rw [hr .x21 (by decide),hr .x22 (by decide)]
    exact h.salt

theorem Core.same (h : Core R t m r i a b s) (hr : RegsPreserved changed s u)
    (hm : u.mem = s.mem) : Core R t m r i a b u := by
  have eq : ∀ w, u.getMem w = s.getMem w := congrFun hm
  exact h.keep hr (fun w _ => eq w) (h.tables.keep (fun w _ => eq w))

theorem Ready.keep {j : ℕ} (h : Ready R t m r i left a b s)
    (hr : RegsPreserved volatileRegs s u) (hm : saved s u) (hj : (u.getReg .x9).toNat = j) :
    Ready R t m r j left a b u := by
  have hc : changes s u := by
    apply MemEqOutside.mono hm
    simp; intros; omega
  exact ⟨R.stable h.mem hc,⟨(hr _ (by decide)).trans h.frame.1,
    (hc _ (by decide)).trans h.frame.2⟩,h.backup.keep hc,h.tables.keep hm,
    h.loop.kept hr hm hj,by rw [hr .x6 (by decide),h.budget]⟩

theorem Ready.core (h : Ready R t m r i left a b s) :
    Core R t m r i a b s :=
  ⟨h.mem,h.frame,h.backup,h.tables,h.loop.input,h.loop.sp,h.loop.trial,h.loop.salt,
   h.loop.base,h.loop.boundD,h.loop.modulus,h.loop.mask,h.loop.target,h.loop.global,h.loop.zero⟩

end

theorem status_steps (s : MachineState) (hp : s.pc = 0x1720) :
    ∃ u, Steps signImage s 2 2 u ∧
      u.pc = (if s.getReg .x10 = 4 then 0x179c else 0x1728) ∧
      RegsPreserved [.x11] s u ∧ u.mem = s.mem := by
  have h := symRun_reloc statusRun rfl status_at s hp (by trivial)
  refine ⟨_,h,?_,SymState.regsPreserved rfl s _,rfl⟩
  simp only [SymState.toState_pc,statusRun.res,E.eval,CmpOp.eval,beq_iff_eq]
  split <;> split <;> first | rfl | contradiction

theorem budget_steps (s : MachineState) (hp : s.pc = 0x1728)
    (hs : s.getReg .x8 = 16773152) :
    ∃ u, Steps signImage s 4 4 u ∧
      u.pc = (if s.getMem 16769512 = 0 then 0x1758 else 0x1738) ∧
      u.getReg .x6 = s.getMem 16769512 ∧ RegsPreserved [.x6,.x11] s u ∧ u.mem = s.mem := by
  have ho : budgetRun.res.obligs s := by
    simp only [Result.obligs,budgetRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    decide
  have h := symRun_reloc budgetRun rfl budget_at s hp ho
  refine ⟨_,h,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [SymState.toState_pc,budgetRun.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,hs]
    rw [show (16773152 : Word) + 18446744073709547976#64 = 16769512 by decide,
      show 0#64 = (0 : Word) from rfl]
    split <;> rfl
  · simp only [SymState.toState_getReg,budgetRun.res,RegFile.get,E.eval,hs]
    rfl

theorem level3_steps (s : MachineState) (hp : s.pc = 0x1738) :
    ∃ u, Steps signImage s 2 2 u ∧
      u.pc = (if s.getReg .x10 = 3 then 0x128c else 0x1740) ∧
      u.getReg .x7 = 3 ∧ RegsPreserved [.x7] s u ∧ u.mem = s.mem := by
  have h := symRun_reloc level3Run rfl level3_at s hp (by trivial)
  refine ⟨_,h,?_,rfl,SymState.regsPreserved rfl s _,rfl⟩
  simp only [SymState.toState_pc,level3Run.res,E.eval,CmpOp.eval,beq_iff_eq]
  split <;> split <;> first | rfl | contradiction

theorem level2_steps (s : MachineState) (hp : s.pc = 0x1740)
    (hs : s.getReg .x8 = 16773152) :
    ∃ u, Steps signImage s 5 5 u ∧
      u.pc = (if s.getReg .x10 = 2 then 0x128c else 0x1754) ∧
      u.getReg .x27 = s.getMem 16769472 ∧ RegsPreserved [.x11,.x27] s u ∧ u.mem = s.mem := by
  have ho : level2Run.res.obligs s := by
    simp only [Result.obligs,level2Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    decide
  have h := symRun_reloc level2Run rfl level2_at s hp ho
  refine ⟨_,h,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [SymState.toState_pc,level2Run.res,E.eval,CmpOp.eval,beq_iff_eq]
    rw [show 2#64 = (2 : Word) from rfl]
    split <;> rfl
  · simp only [SymState.toState_getReg,level2Run.res,RegFile.get,E.eval,hs]
    rfl

theorem store_step (s : MachineState) (hp : s.pc = 0x128c) (w : Word) (hw : s.getReg .x27 = w)
    (hv : accessValid w 1 = true) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = 0x1294 ∧
      RegsPreserved [.x10] s u ∧ u.mem = (s.setByte w 1).mem := by
  have hf : fetch signImage s = some (.base (.ADDI .x10 .x0 1)) := by
    unfold fetch; rw [hp]; rfl
  let v := execInstrBr s (.ADDI .x10 .x0 1)
  have sv : Steps signImage s 1 1 v := Steps.step hf rfl (.refl _)
  have pv : v.pc = 0x1290 := by change s.pc + 4#64 = _; rw [hp]; rfl
  have hg : fetch signImage v = some (.base (.SB .x27 .x10 0)) := by
    unfold fetch; rw [pv]; rfl
  have ew : v.getReg .x27 + signExtend12 0 = w := by
    change s.getReg .x27 + 0 = _; rw [hw,add_zero]
  have hu := Steps.of_sb hg (by rw [ew];exact hv)
  rw [ew,pv] at hu
  refine ⟨_,sv.trans hu,rfl,?_,rfl⟩
  intro r hr
  cases r <;> first | rfl | simp at hr

theorem skip_step (s : MachineState) (hp : s.pc = 0x1754) :
    Steps signImage s 1 1 (s.setPC 0x1294) := by
  have hf : fetch signImage s = some (.base (.JAL .x0 0x1ffb40)) := by
    unfold fetch; rw [hp]; rfl
  have hu : Steps signImage s 1 1 (execInstrBr s (.JAL .x0 0x1ffb40)) :=
    Steps.step hf rfl (.refl _)
  change Steps signImage s 1 1 (s.setPC (s.pc + signExtend21 0x1ffb40)) at hu
  rw [hp] at hu
  exact hu

section
variable {R : Region} {t : Top} {m : Answer} {r : Salt} {i left : ℕ} {a : Tops} {b : Pairs}
  {s u : MachineState}

theorem reload_steps (h : Core R t m r i a b s) (hp : s.pc = 0x1294)
    (h6 : (s.getReg .x6).toNat = left+1) (h7 : s.getReg .x7 = 3) :
    ∃ u, Steps signImage s 15 15 u ∧ u.pc = 0x12d0 ∧ Ready R t m r i left a b u := by
  have ho : reloadRun.res.obligs s := by
    simp only [Result.obligs,reloadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    decide
  let v := reloadRun.res.st.toState s 0x12d0
  have hv : Steps signImage s 15 15 v := symRun_reloc reloadRun rfl reload_at s hp ho
  have hr : RegsPreserved [.x1,.x6,.x10,.x28,.x29,.x30,.x31] s v :=
    SymState.regsPreserved (st := reloadRun.res.st) rfl s _
  have k : Core R t m r i a b v := h.same (hr.mono (by simp [changed])) rfl
  refine ⟨v,hv,rfl,k.mem,k.frame,k.backup,k.tables,
    ⟨⟨k.base,k.boundD,?_,?_,k.modulus,k.mask,k.target,?_,?_,?_⟩,
      (hr _ (by decide)).trans h7,k.sp,k.global,k.zero,k.salt,k.trial,k.input⟩,?_⟩
  all_goals simp only [v,SymState.toState_getReg,reloadRun.res,RegFile.get,E.eval,BinOp.eval,h.sp]
  · exact h.backup.c
  · exact h.backup.b
  · exact h.backup.recip
  · rfl
  · exact h.backup.target
  · rw [BitVec.toNat_add,h6,show (18446744073709551615#64).toNat = 18446744073709551615 from rfl]
    have := (s.getReg .x6).isLt
    omega

theorem mark_steps (h : Core R t m r i a b s) (d : Digest) (l : ℕ)
    (hl : (s.getReg .x10).toNat = l) (hp : s.pc = 0x1738)
    (h6 : (s.getReg .x6).toNat = left+1)
    (h3 : s.getReg .x27 = tag3 (index3 d)) (h2 : s.getMem 16769472 = tag2 (id2 d)) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 9 ∧ u.pc = 0x1294 ∧
      RegsPreserved [.x7,.x10,.x11,.x27] s u ∧
      u.mem = (flag s l d).mem ∧ u.getReg .x7 = 3 ∧ (u.getReg .x6).toNat = left+1 := by
  obtain ⟨v,sv,pv,h7,rv,mv⟩ := level3_steps s hp
  have eq3 : s.getReg .x10 = 3 ↔ l = 3 := by rw [BitVec.toNat_eq,hl]; rfl
  simp only [eq3] at pv
  by_cases e3 : l = 3
  · rw [if_pos e3] at pv
    have hv : accessValid (tag3 (index3 d)) 1 = true := by
      apply accessValid_of_nat
      · rw [tag3_nat (index3_lt d)]; have := index3_lt d; unfold MEMORY_BYTES; omega
      · omega
    obtain ⟨w,sw,pw,rw',mw⟩ := store_step v pv _ ((rv _ (by decide)).trans h3) hv
    refine ⟨w,_,sv.trans sw,by decide,pw,rv.trans rw' (by simp) (by simp),?_,
      (rw' _ (by decide)).trans h7,by rw [rw' .x6 (by decide),rv .x6 (by decide),h6]⟩
    simp only [mw,flag,e3,↓reduceIte,MachineState.setByte,MachineState.setMem,MachineState.getMem,mv]
  rw [if_neg e3] at pv
  obtain ⟨w,sw,pw,h27,rw',mw⟩ := level2_steps v pv ((rv _ (by decide)).trans h.sp)
  have eq2 : s.getReg .x10 = 2 ↔ l = 2 := by rw [BitVec.toNat_eq,hl]; rfl
  simp only [rv .x10 (by decide),eq2] at pw
  have hw : RegsPreserved [.x7,.x10,.x11,.x27] s w :=
    rv.trans rw' (by simp) (by simp)
  have ew : w.getReg .x7 = 3 := (rw' _ (by decide)).trans h7
  have e6 : (w.getReg .x6).toNat = left+1 := by rw [hw .x6 (by decide),h6]
  by_cases e2 : l = 2
  · rw [if_pos e2] at pw
    have hv : accessValid (tag2 (id2 d)) 1 = true := by
      apply accessValid_of_nat
      · rw [tag2_nat (id2_lt d)]; have := id2_lt d; unfold MEMORY_BYTES; omega
      · omega
    have htag : w.getReg .x27 = tag2 (id2 d) := h27.trans ((congrFun mv _).trans h2)
    obtain ⟨z,sz,pz,rz,mz⟩ := store_step w pw _ htag hv
    refine ⟨z,_,(sv.trans sw).trans sz,by decide,pz,hw.trans rz (fun _ k => k) (by simp),
      ?_,(rz _ (by decide)).trans ew,by rw [rz .x6 (by decide),e6]⟩
    rw [flag,if_neg e3,if_pos e2]
    simp only [mz,MachineState.setByte,MachineState.setMem,MachineState.getMem,mw,mv]
  rw [if_neg e2] at pw
  rw [flag,if_neg e3,if_neg e2]
  exact ⟨_,_,(sv.trans sw).trans (skip_step w pw),by decide,rfl,hw,mw.trans mv,ew,e6⟩

end

def Done (s : MachineState) (out : Option Sig) : Prop :=
  s.pc = finalPC .sign ∧ Frame .sign s ∧ returned .sign s = out

theorem fail_steps (s : MachineState) (hp : s.pc = 0x1758) (hf : Frame .sign s) :
    ∃ u, Steps signImage s 1 1 u ∧ Done u none := by
  have hg : fetch signImage s = some (.base (.ADDI .x10 .x0 1)) := by
    unfold fetch; rw [hp]; rfl
  let u := execInstrBr s (.ADDI .x10 .x0 1)
  have h : Steps signImage s 1 1 u := Steps.step hg rfl (.refl _)
  refine ⟨u,h,?_,hf,rfl⟩
  change s.pc + 4#64 = _
  rw [hp];rfl

theorem accept_steps (s : MachineState) (hp : s.pc = 0x1720) (hf : Frame .sign s)
    (hs : s.getReg .x10 = 4) (x : Sig) (hout : readBuffer s 80 SZ = x) :
    ∃ u, Steps signImage s 4 4 u ∧ Done u (some x) := by
  obtain ⟨v,sv,pv,rv,mv⟩ := status_steps s hp
  rw [if_pos hs] at pv
  have hu := symRun_reloc successRun rfl success_at v pv (by trivial)
  let u := successRun.res.st.toState v 0x175c
  have hm : u.mem = s.mem := mv
  have he : readBuffer u 80 SZ = readBuffer s 80 SZ := by
    unfold readBuffer MachineState.getByte MachineState.getMem
    rw [hm]
  refine ⟨u,sv.trans hu,rfl,⟨(rv _ (by decide)).trans hf.1,(congrFun hm _).trans hf.2⟩,?_⟩
  rw [sign_return,if_pos (show u.getReg .x10 = 0 from rfl),he,hout]

structure Failed (R : Region) (t : Top) (m : Answer) (r : Salt) (i left : ℕ)
    (a : Tops) (b : Pairs) (d : Digest) (s : MachineState) (l : ℕ) : Prop where
  pc : s.pc = 0x1720
  core : Core R t m r i a b s
  level : (s.getReg .x10).toNat = l
  bound : l < 4
  budget : (s.getMem 16769512).toNat = left
  topTag : s.getReg .x27 = tag3 (index3 d)
  pairTag : s.getMem 16769472 = tag2 (id2 d)

section
variable {R : Region} {t : Top} {m : Answer} {r : Salt} {i left l : ℕ} {a : Tops} {b : Pairs}
  {s u : MachineState} {d : Digest}

theorem Failed.check (h : Failed R t m r i left a b d s l) :
    ∃ u, Steps signImage s 6 6 u ∧
      u.pc = (if left = 0 then 0x1758 else 0x1738) ∧
      Core R t m r i a b u ∧
      (u.getReg .x6).toNat = left ∧ (u.getReg .x10).toNat = l ∧
      u.getReg .x27 = tag3 (index3 d) ∧ u.getMem 16769472 = tag2 (id2 d) := by
  have hne : s.getReg .x10 ≠ 4 := by
    rw [ne_eq,BitVec.toNat_eq,h.level,show (4 : Word).toNat = 4 from rfl]
    exact h.bound.ne
  obtain ⟨v,sv,pv,rv,mv⟩ := status_steps s h.pc
  rw [if_neg hne] at pv
  obtain ⟨w,sw,pw,h6,rw',mw⟩ := budget_steps v pv ((rv _ (by decide)).trans h.core.sp)
  have hv : v.getMem 16769512 = s.getMem 16769512 := congrFun mv _
  have ht : v.getMem 16769512 = 0 ↔ left = 0 := by
    rw [BitVec.toNat_eq,hv,h.budget];rfl
  simp only [ht] at pw
  have hr : RegsPreserved [.x6,.x11] s w := rv.trans rw' (by simp) (fun _ h => h)
  exact ⟨w,sv.trans sw,pw,h.core.same (hr.mono (by simp [changed])) (mw.trans mv),
    by rw [h6,hv,h.budget],by rw [hr .x10 (by decide),h.level],
    (hr _ (by decide)).trans h.topTag,(congrFun (mw.trans mv) _).trans h.pairTag⟩

theorem exhausted (h : Failed R t m r i 0 a b d s l) :
    ∃ u, Steps signImage s 7 7 u ∧ Done u none := by
  obtain ⟨v,sv,pv,hv,_⟩ := h.check
  obtain ⟨u,su,hu⟩ := fail_steps v pv hv.frame
  exact ⟨u,sv.trans su,hu⟩

theorem advance (h : Ready R t m r i left a b s) (hp : s.pc = 0x12d0) (hi : i < 2^26) :
    ∃ u, Steps signImage s 3 3 u ∧
      u.pc = (if i+1 = 2^26 then 0x1758 else 0x12dc) ∧
      Ready R t m r (i+1) left a b u := by
  obtain ⟨u,su,pu,hi',ru,mu⟩ := tick s i hi hp h.loop.trial
  exact ⟨u,su,pu,h.keep (ru.mono (by simp [volatileRegs])) (fun _ _ => congrFun mu _) hi'⟩

/-- The failed path restores constants from four frame slots and consumes
one retry and one trial. The branch for the final trial still goes to failure. -/
theorem restart (h : Failed R t m r i (left+1) a b d s l) (hi : i < 2^26) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 33 ∧
      u.pc = (if i+1 = 2^26 then 0x1758 else 0x12dc) ∧
      Ready R t m r (i+1) left (new3 l d a) (new2 l d b) u := by
  obtain ⟨v,sv,pv,hv,h6,h10,h3,h2⟩ := h.check
  obtain ⟨w,k,sw,hk,pw,rw',mw,h7,hw6⟩ := mark_steps hv d l h10 pv h6 h3 h2
  have hw : Core R t m r i (new3 l d a) (new2 l d b) w :=
    hv.keep (rw'.mono (by simp [changed]))
      (MemEqOutside.trans (flag_changes v l d) (fun _ _ => congrFun mw _))
      ((flag_ready hv.tables l d).keep (fun _ _ => congrFun mw _))
  obtain ⟨z,sz,pz,hz⟩ := reload_steps hw pw hw6 h7
  obtain ⟨u,su,pu,hu⟩ := advance hz pz hi
  exact ⟨u,_,((sv.trans sw).trans sz).trans su,by omega,pu,hu⟩

end

/-! ### Entering the real signing subroutine at 0x1e34 -/

theorem call_steps (s : MachineState) (hp : s.pc = 0x1718) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = 0x1e34 ∧ u.getReg .x1 = 0x1720 ∧
      RegsPreserved [.x1] s u ∧ u.mem = s.mem := by
  have hf : fetch signImage s = some (.base (.AUIPC .x1 0)) := by
    unfold fetch;rw [hp];rfl
  let v := execInstrBr s (.AUIPC .x1 0)
  have h : Steps signImage s 1 1 v := Steps.step hf rfl (.refl _)
  have pv : v.pc = 0x171c := by change s.pc + 4 = _;rw [hp];rfl
  have hv : fetch signImage v = some (.base (.JALR .x1 .x1 0x71c)) := by
    unfold fetch;rw [pv];rfl
  have h2 : Steps signImage v 1 1 (execInstrBr v (.JALR .x1 .x1 0x71c)) :=
    Steps.step hv rfl (.refl _)
  refine ⟨_,h.trans h2,?_,?_,?_,rfl⟩
  · simp only [v,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0),hp]
    rfl
  · change v.pc + 4 = _
    rw [pv];rfl
  · intro a ha
    have ne : a ≠ .x1 := by simpa using ha
    simp only [v,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ne)]

/-- Concrete evidence available at the callee. The memory relations expose
the saved retry slots, path digits, route row indices, depths and nonce. -/
structure AttemptEntry (R : Region) (t : Top) (m : Answer) (r : Salt) (i : Trial) (left : ℕ)
    (a : Tops) (b : Pairs) (d : Digest) (s : MachineState) : Prop where
  pc : s.pc = 0x1e34
  link : s.getReg .x1 = 0x1720
  data : ∃ v w z x, Ready R t m r i.val left a b v ∧
      (v.getMem 128160).toNat + (v.getMem 128168).toNat * 2^64 =
        nonceNum (trialNonce r i) ∧
      chooseDigest t a b x = some d ∧
      Digits.RouteEntry v w x d ∧ Routing.Routed .signer w z d ∧
      RegsPreserved [.x1] z s ∧ s.mem = z.mem

theorem route_hit {R : Region} {t : Top} {m : Answer} {r : Salt} {f left : ℕ}
    {a : Tops} {b : Pairs} {d : Digest} {s v : MachineState} {x : Answer} {fee : ExecCost}
    (h : Ready R t m r (2^26-(f+1)) left a b s)
    (he : Decision s v t a b x fee) (hd : chooseDigest t a b x = some d)
    (hi : (current (f+1)).val = 2^26-(f+1)) :
    ∃ u k c, Steps signImage v k c u ∧ k ≤ 2243 ∧ c ≤ 2981 ∧
      AttemptEntry R t m r (current (f+1)) left a b d u := by
  have elig := (choose_spec _ _ _ _).mpr ⟨_,hd⟩
  have hp : v.pc = 0x1468 := he.destination.elim And.left (fun e => (e.2 elig).elim)
  have hv := h.keep he.regs he.mem (j := 2^26-(f+1)) (by rw [he.counter,h.loop.trial])
  have hit : ResultAt s m r t a b (f+1) v (some ⟨f,x,d⟩) fee := by
    refine ⟨⟨hp,Nat.lt_succ_self _,hv.loop,hd,he.ready elig,s,h.loop,he.answerMem⟩,
      he.regs,he.mem,hv.tables,?_,?_,?_⟩
    all_goals have := he.cycles; simp only [unused,he.calls,he.blocks] <;> omega
  have hn := (hit_payload hit).2.2.2.2
  obtain ⟨p,sp,hp'⟩ := Digits.at_hit hit (R.radices h.mem)
  obtain ⟨w,sw,hw⟩ := Digits.path_steps hp' hv.loop.sp hv.loop.base
  have hs := (hw.kept .x2 (by decide)).trans hv.frame.1
  have ht := Routing.scan_tables (R.tables h.mem) he.mem hw
  obtain ⟨z,k,c,sz,hk,hc,hz⟩ := Routing.run_route .signer w d hw.pc hs hw.arg
    (Routing.signer_fits hw) hw.rank ht.ring ht.depth
  have pz : z.pc = 0x1718 := by rw [hz.pc,hw.link];rfl
  obtain ⟨u,su,pu,hu,ru,mu⟩ := call_steps z pz
  exact ⟨u,_,_,((sp.trans sw).trans sz).trans su,by omega,by omega,
    pu,hu,v,w,z,x,hi.symm ▸ hv,hn,hd,hw,hz,ru,mu⟩

/-- The subroutine produces an encoded signature or returns the failed
layer. All writes to the exclusion arrays are in the caller. -/
def AttemptResult (R : Region) (t : Top) (m : Answer) (r : Salt) (i : Trial) (left : ℕ)
    (a : Tops) (b : Pairs) (d : Digest) (s : MachineState) : ℕ ⊕ Sig → Prop
  | .inl l => Failed R t m r i.val left a b d s l
  | .inr y => s.pc = 0x1720 ∧ Frame .sign s ∧ s.getReg .x10 = 4 ∧ readBuffer s 80 SZ = y

def AttemptSpec (R : Region) (seed : Seed) (t : Top) (m : Answer) (A : ℕ) : Prop :=
  ∀ (r : Salt) (i : Trial) (left : ℕ) (a : Tops) (b : Pairs) (d : Digest) (s : MachineState),
    left ≤ REJ_CAP → AttemptEntry R t m r i left a b d s →
    SimRun signImage s (attemptM seed t (trialNonce r i) d) A
      (fun u y fee => AttemptResult R t m r i left a b d u y ∧ fee.cycles ≤ A)

/-- Fuel counts all digests including exclusions. Each retry allows a
further invocation, hence at most left + 1 attempts during a scan. -/
def limit (A f left : ℕ) : ℕ := 258 * f + (A + 3014) * (left + 1) + 1

def follow (seed : Seed) (t : Top) (m : Answer) (r : Salt) (f left : ℕ)
    (a : Tops) (b : Pairs) (d : Digest) : ℕ ⊕ Sig → OracleComp HashSpec (Option Sig)
  | .inr y => pure (some y)
  | .inl l =>
    if left = 0 then pure none else
      signLoopM seed m t r f (left-1) (new3 l d a) (new2 l d b)

def dispatch (seed : Seed) (t : Top) (m : Answer) (r : Salt) (f left : ℕ)
    (a : Tops) (b : Pairs) (x : Answer) : OracleComp HashSpec (Option Sig) :=
  match chooseDigest t a b x with
  | none => signLoopM seed m t r f left a b
  | some d => attemptM seed t (trialNonce r (current (f+1))) d >>= follow seed t m r f left a b d

theorem dispatch_eq (seed : Seed) (t : Top) (m : Answer) (r : Salt) (f left : ℕ)
    (a : Tops) (b : Pairs) :
    signLoopM seed m t r (f+1) left a b =
      ask (msgBlock (trialNonce r (current (f+1))) m) >>= dispatch seed t m r f left a b := by
  rw [signLoop_eq,first,bind_assoc]
  apply congrArg (Bind.bind (ask (msgBlock (trialNonce r (current (f+1))) m)))
  funext x
  unfold dispatch
  cases chooseDigest t a b x with
  | none => rw [signLoop_eq]
  | some d =>
    rw [pure_bind]
    unfold resume
    apply congrArg (Bind.bind (attemptM seed t (trialNonce r (current (f+1))) d))
    funext y
    cases y <;> rfl

def AtFuel (R : Region) (seed : Seed) (t : Top) (m : Answer) (r : Salt) (A f : ℕ) : Prop :=
  ∀ (left : ℕ) (a : Tops) (b : Pairs) (s : MachineState), left ≤ REJ_CAP →
    Ready R t m r (2^26-f) left a b s →
    s.pc = (if f = 0 then 0x1758 else 0x12dc) →
    SimRun signImage s (signLoopM seed m t r f left a b) (limit A f left)
      (fun u out cost => Done u out ∧ cost.cycles ≤ limit A f left)

def tailLimit (A f left : ℕ) : ℕ := 33 + 258 * f + (A + 3014) * left + 1

section
variable {R : Region} {seed : Seed} {t : Top} {m : Answer} {r : Salt}
  {A f left : ℕ} {a : Tops} {b : Pairs} {s v : MachineState} {d : Digest}

theorem after_attempt (ih : AtFuel R seed t m r A f) (hf : f+1 ≤ 2^26)
    (hi : (current (f+1)).val = 2^26-(f+1)) (hl : left ≤ REJ_CAP)
    (y : ℕ ⊕ Sig) (h : AttemptResult R t m r (current (f+1)) left a b d s y) :
    SimRun signImage s (follow seed t m r f left a b d y) (tailLimit A f left)
      (fun u out cost => Done u out ∧ cost.cycles ≤ tailLimit A f left) := by
  cases y with
  | inr sig =>
    obtain ⟨u,su,hu⟩ := accept_steps s h.1 h.2.1 h.2.2.1 sig h.2.2.2
    rw [follow]
    refine (SimRun.of_steps_val _ su).conseq (by unfold tailLimit;omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨hu,by change 4 ≤ _;unfold tailLimit;omega⟩
  | inl l =>
    rw [follow]
    cases left with
    | zero =>
      obtain ⟨u,su,hu⟩ := exhausted h
      rw [if_pos rfl]
      refine (SimRun.of_steps_val _ su).conseq (by unfold tailLimit;omega) ?_
      rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
      exact ⟨hu,by change 7 ≤ _;unfold tailLimit;omega⟩
    | succ left =>
      rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
      obtain ⟨u,k,su,hk,pu,hu⟩ := restart h (by omega)
      have hj : (current (f+1)).val + 1 = 2^26-f := by omega
      rw [hj] at hu
      have pc : u.pc = (if f = 0 then 0x1758 else 0x12dc) := by
        rw [pu]; split_ifs <;> first | rfl | omega
      have aux := ih left _ _ u (by omega) hu pc
      refine (SimRun.steps_then su aux).conseq (by unfold limit tailLimit;omega) ?_
      rintro _ _ _ ⟨fee,⟨hd,hc⟩,_,rfl⟩ _
      exact ⟨hd,by simp only [ExecCost.add];unfold tailLimit;unfold limit at hc;omega⟩

theorem trial_tail (spec : AttemptSpec R seed t m A) (ih : AtFuel R seed t m r A f)
    (hf : f+1 ≤ 2^26) (hi : (current (f+1)).val = 2^26-(f+1)) (hl : left ≤ REJ_CAP)
    (h : Ready R t m r (2^26-(f+1)) left a b s)
    (x : Answer) (fee : ExecCost) (he : Decision s v t a b x fee) :
    SimRun signImage v (dispatch seed t m r f left a b x) (3 + limit A f left)
      (fun u out cost => Done u out ∧ cost.cycles ≤ 3 + limit A f left) := by
  unfold dispatch
  cases hd : chooseDigest t a b x with
  | none =>
    have hn : ¬ eligible t a b x := by rw [choose_spec,hd];simp
    have pv : v.pc = 0x12d0 := he.destination.elim (fun e => (hn e.2).elim) And.left
    have hv := h.keep he.regs he.mem (j := 2^26-(f+1)) (by rw [he.counter,h.loop.trial])
    obtain ⟨u,su,pu,hu⟩ := advance hv pv (by omega)
    rw [show 2^26-(f+1)+1 = 2^26-f by omega] at hu
    have pc : u.pc = (if f = 0 then 0x1758 else 0x12dc) := by
      rw [pu];split_ifs <;> first | rfl | omega
    refine (SimRun.steps_then su (ih left a b u hl hu pc)).conseq le_rfl ?_
    rintro _ _ _ ⟨fee,⟨ho,hc⟩,_,rfl⟩ _
    exact ⟨ho,Nat.add_le_add_left hc 3⟩
  | some d =>
    obtain ⟨u,k,c,su,hk,hc,hu⟩ := route_hit h he hd hi
    have call := spec r (current (f+1)) left a b d u hl hu
    have full := call.bind (ideal₂ := follow seed t m r f left a b d)
      (m₂ := tailLimit A f left)
      (P₂ := fun _ _ _ w out cost => Done w out ∧ cost.cycles ≤ tailLimit A f left)
      (fun w y _ h _ => after_attempt ih hf hi hl y h.1)
    have hbound : 2981 + (A + tailLimit A f left) = limit A f left := by
      unfold tailLimit limit
      rw [Nat.mul_succ (A + 3014) left]
      omega
    refine (SimRun.steps_then su full).conseq (by omega) ?_
    rintro _ _ _ ⟨_,⟨_,_,_,_,⟨_,ha⟩,_,⟨ho,hz⟩,_,rfl⟩,_,rfl⟩ _
    exact ⟨ho,by simp only [ExecCost.add];omega⟩

/-- All oracle answers, including arbitrary sequences of ineligible digests
and failed layers. Each consumed trial pays at most 258 cycles. A routed
attempt pays at most 2,981 cycles of setup and 33 of retry control flow. -/
theorem sign_loop (spec : AttemptSpec R seed t m A) (r : Salt) (f : ℕ)
    (hf : f ≤ 2^26) : AtFuel R seed t m r A f := by
  induction f with
  | zero =>
    intro left a b s _ h hp
    obtain ⟨u,su,hu⟩ := fail_steps s hp h.frame
    rw [signLoopM]
    refine (SimRun.of_steps_val _ su).conseq (by unfold limit;omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨hu,by change 1 ≤ _;unfold limit;omega⟩
  | succ f ih =>
    intro left a b s hl h hp
    have hi : (current (f+1)).val = 2^26-(f+1) := by
      change (2^26-(f+1)) % 2^26 = _
      exact Nat.mod_eq_of_lt (by omega)
    have scanOne := trial s r m (current (f+1)) t a b h.tables (hi.symm ▸ h.loop) hp
    rw [dispatch_eq]
    refine (scanOne.bind (m₂ := 3 + limit A f left)
      (P₂ := fun _ _ _ u out cost => Done u out ∧ cost.cycles ≤ 3 + limit A f left)
      (fun _ x fee he _ => trial_tail spec (ih (by omega)) hf hi hl h x fee he)).conseq
      (by unfold limit;omega) ?_
    rintro _ _ _ ⟨_,_,_,_,he,_,⟨ho,hc⟩,_,rfl⟩ _
    have := he.cycles
    exact ⟨ho,by simp only [ExecCost.add];unfold limit at *;omega⟩

end

/-! ### Salt computation and first scan setup -/

namespace SaltSetup

def preCode : List (BitVec 32) := [
  0x00000c93#32, 0xfff00513#32, 0x02055913#32, 0x00000513#32, 0x00053583#32,
  0x00853503#32, 0x00200613#32, 0x06c9b423#32, 0x06b9b823#32, 0x06a9bc23#32,
  0x03003503#32, 0x03803583#32, 0x04003603#32, 0x04803683#32, 0x08a9b023#32,
  0x08b9b423#32, 0x08c9b823#32, 0x08d9bc23#32, 0x0a09b023#32, 0x80040513#32,
  0xa5050513#32, 0x04000593#32, 0x80040613#32, 0xa9060613#32, 0x00000293#32]

shrincs_block preRun := symRun {noAlias := true} preCode 0x1000#64 25

theorem pre_at : CodeAt signImage 0x1198#64 preCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def armCode : List (BitVec 32) := [
  0x0a89ba83#32, 0x0b09bb03#32, 0x01900313#32, 0x0001fc37#32, 0x00300393#32,
  0xffffd537#32, 0x43750d1b#32, 0x00fff537#32, 0x04853e03#32, 0x00fff537#32,
  0x06853e83#32, 0x01d4f537#32, 0x15150b9b#32, 0x00026537#32, 0x99050a1b#32,
  0x00fff537#32, 0x05053f03#32, 0xfffda537#32, 0x67050f9b#32, 0x80040093#32,
  0xab008093#32, 0x00000493#32, 0x00001537#32, 0x40a40533#32, 0x1dc53023#32,
  0x00001537#32, 0x40a40533#32, 0x1bd53c23#32, 0x00001537#32, 0x40a40533#32,
  0x1be53823#32, 0x00001537#32, 0x40a40533#32, 0x1bf53423#32, 0x0540006f#32]

shrincs_block armRun := symRun {noAlias := true} armCode 0x1000#64 35

theorem arm_at : CodeAt signImage 0x1200#64 armCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def modified (s u : MachineState) : Prop :=
  MemEqOutside [(16769480,16769512),(16769648,16769744)] s u

structure Start (R : Region) (t : Top) (prf : Seed) (m : Answer) (s : MachineState) : Prop where
  pc : s.pc = 0x1198
  fp : s.getReg .x8 = 16773152
  base : s.getReg .x19 = 16769544
  frame : Frame .sign s
  data : ∀ u, modified s u → R.holds u
  tables : ReadyTables s t [] []
  key : (s.getMem 0).toNat + (s.getMem 8).toNat * 2^64 = prf.toNat
  input : message s m
  c : s.getMem 16773192 = 0x60a3aa450eaaf4b8
  b : s.getMem 16773224 = 0x8204ddafd9ffffff
  recip : s.getMem 16773200 = 595056260442243601

theorem preserve {s u : MachineState} {t : Top} (h : ReadyTables s t [] [])
    (hm : modified s u) : ReadyTables u t [] [] := by
  have hal : ∀ r ∈ ([(16769480,16769512),(16769648,16769744)] : List (ℕ × ℕ)),
      r.1 % 8 = 0 ∧ r.2 % 8 = 0 := by simp
  refine ⟨?_,?_,?_⟩
  · intro p
    rw [← h.target p,required,required,hm]
    have hi : HT.leaf p 3 < 412 := Nat.mod_lt _ (by decide : 0 < N 3)
    have hj : (neededAddr (BitVec.ofNat 64 (HT.leaf p 3))).toNat = 16769744 + HT.leaf p 3 * 8 := by
      rw [neededAddr,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
      change (16769744 + HT.leaf p 3 % 2^64 * 2^3 % 2^64) % 2^64 = _
      omega
    simp [hj];omega
  · intro i hi
    rw [← h.marked3 i hi,excluded3,excluded3,MemEqOutside.getByte hm hal]
    have hj : (addr3 (BitVec.ofNat 64 i)).toNat = 128176+i := tag3_nat hi
    simp [hj];omega
  · intro i j hi hj
    rw [← h.marked2 i j hi hj,excluded2,excluded2,MemEqOutside.getByte hm hal]
    have hk : (addr2 (BitVec.ofNat 64 (512*i+j))).toNat = 128588+(512*i+j) :=
      tag2_nat (by omega)
    simp [hk];omega

def preState (s : MachineState) := preRun.res.st.toState s 0x11fc
def stored (s : MachineState) (x : Answer) := writeHash (preState s) x
def armed (s : MachineState) (x : Answer) := armRun.res.st.toState (stored s x) 0x12dc
def limb (s : MachineState) (i : ℕ) := (preState s).getMem (16769648 + BitVec.ofNat 64 (8*i))

section
variable {R : Region} {t : Top} {m : Answer} {prf : Seed} {s : MachineState}

theorem prepare (h : Start R t prf m s) :
    Steps signImage s 25 25 (preState s) ∧ modified s (preState s) := by
  have ho : preRun.res.obligs s := by
    simp only [Result.obligs,preRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.base]
    decide
  refine ⟨symRun_reloc preRun rfl pre_at s h.pc ho,?_⟩
  apply SymState.memEqOutside (st := preRun.res.st)
  intro kv hk z hz
  have hz' : z.toNat < 16769648 ∨ 16769744 ≤ z.toNat := hz (16769648,16769744) (by simp)
  simp only [preRun.res,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Addr.eval,E.eval,h.base] <;> intro he <;> rw [he] at hz' <;>
    exact absurd hz' (by decide)

theorem args (h : Start R t prf m s) :
    (preState s).getReg .x10 = 16769648 ∧ (preState s).getReg .x11 = 64 ∧
    (preState s).getReg .x12 = 16769712 ∧ (preState s).getReg .x5 = 0 := by
  simp only [preState,SymState.toState_getReg,preRun.res,RegFile.get,E.eval,BinOp.eval,h.fp]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem words (h : Start R t prf m s) :
    limb s 0 = 2 ∧ limb s 1 = s.getMem 0 ∧ limb s 2 = s.getMem 8 ∧
    limb s 3 = s.getMem 48 ∧ limb s 4 = s.getMem 56 ∧
    limb s 5 = s.getMem 64 ∧ limb s 6 = s.getMem 72 ∧ limb s 7 = 0 := by
  simp only [limb,preState,SymState.toState_getMem,preRun.res,memEval,Addr.eval,E.eval,h.base]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option exponentiation.threshold 1024 in
theorem query (h : Start R t prf m s) :
    hashInput (preState s) = asQuery (saltBlock prf m) := by
  obtain ⟨ha,hb,_,_⟩ := args h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := words h
  unfold hashInput
  rw [ha,hb]
  apply congrArg (fun block : Block => asQuery block)
  apply BitVec.eq_of_toNat_eq
  have he := readBuffer_eq_packWords (preState s) 16769648 8 (by decide) (by decide)
  change (readBuffer _ _ (8*8)).toNat = _
  rw [he,BitVec.toNat_cast]
  change (S2795.Wire.packWords 8 (limb s)).toNat = (BitVec.ofNat 512 (2 + 2^64 * (prf.toNat + 2^128 * m.toNat))).toNat
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (show 2 + 2^64 * (prf.toNat + 2^128 * m.toNat) < 2^512 by
      have := prf.isLt;have := m.isLt;omega)]
  simp only [S2795.Wire.packWords_toNat,Finset.sum_range_succ,Finset.sum_range_zero,
    e0,e1,e2,e3,e4,e5,e6,e7]
  have hm := h.input
  unfold message at hm
  rw [← hm,← h.key]
  norm_num [show (0 : Word).toNat = 0 from rfl,show (2 : Word).toNat = 2 from rfl]
  ring

theorem stored_mem (h : Start R t prf m s) (x : Answer) :
    modified s (stored s x) := by
  refine MemEqOutside.trans (prepare h).2 ?_
  intro w hw
  have hz : w.toNat < 16769648 ∨ 16769744 ≤ w.toNat := hw (16769648,16769744) (by simp)
  have hd := (args h).2.2.1
  apply writeHash_getMem_ne
  all_goals rw [hd];intro he;rw [he] at hz;revert hz;decide

theorem arm_steps (h : Start R t prf m s) (x : Answer) :
    Steps signImage (stored s x) 35 35 (armed s x) ∧ modified s (armed s x) := by
  have h8 : (stored s x).getReg .x8 = 16773152 := h.fp
  have h19 : (stored s x).getReg .x19 = 16769544 := h.base
  have ho : armRun.res.obligs (stored s x) := by
    simp only [Result.obligs,armRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h8,h19]
    decide
  refine ⟨symRun_reloc armRun rfl arm_at (stored s x) rfl ho,
    MemEqOutside.trans (stored_mem h x) ?_⟩
  apply SymState.memEqOutside (st := armRun.res.st)
  intro kv hk z hz
  have hz' : z.toNat < 16769480 ∨ 16769512 ≤ z.toNat := hz (16769480,16769512) (by simp)
  simp only [armRun.res,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl <;>
    simp only [Addr.eval,E.eval,h8] <;> intro he <;> rw [he] at hz' <;>
    exact absurd hz' (by decide)

private def backupWords (v : MachineState) (fp p : Word) : Word :=
  if p = fp + 18446744073709547944#64 then 18446744073709397616#64
  else if p = fp + 18446744073709547952#64 then v.getMem 16773200
  else if p = fp + 18446744073709547960#64 then v.getMem 16773224
  else if p = fp + 18446744073709547968#64 then v.getMem 16773192
  else v.getMem p

theorem arm_backup_raw (v : MachineState) (h8 : v.getReg .x8 = 16773152)
    (hc : v.getMem 16773192 = 0x60a3aa450eaaf4b8)
    (hb : v.getMem 16773224 = 0x8204ddafd9ffffff)
    (hr : v.getMem 16773200 = 595056260442243601) :
    Backup (armRun.res.st.toState v 0x12dc) := by
  have eq (p : Word) : (armRun.res.st.toState v 0x12dc).getMem p =
      backupWords v (v.getReg .x8) p := rfl
  constructor <;> rw [eq,h8]
  · exact hc
  · exact hb
  · exact hr
  · rfl

theorem arm_constants (v : MachineState) (h8 : v.getReg .x8 = 16773152)
    (h19 : v.getReg .x19 = 16769544) (h18 : v.getReg .x18 = 0xffffffff)
    (hc : v.getMem 16773192 = 0x60a3aa450eaaf4b8)
    (hb : v.getMem 16773224 = 0x8204ddafd9ffffff)
    (hr : v.getMem 16773200 = 595056260442243601) :
    Constants (armRun.res.st.toState v 0x12dc) := by
  refine ⟨h19,?_,?_,?_,?_,h18,?_,?_,?_,?_⟩
  all_goals simp only [SymState.toState_getReg,armRun.res,RegFile.get,E.eval,BinOp.eval,h8]
  · rfl
  · exact hc
  · exact hb
  · rfl
  · rfl
  · exact hr
  · rfl
  · rfl

theorem arm_salt (h : Start R t prf m s) (x : Answer) :
    (((armed s x).getReg .x21).toNat + ((armed s x).getReg .x22).toNat * 2^64) %
      2^97 = x.toNat % 2^97 := by
  have h19 : (stored s x).getReg .x19 = 16769544 := h.base
  have hd := (args h).2.2.1
  have hl : (armed s x).getReg .x21 = x.extractLsb' 0 64 := by
    have he := (writeHash_getMem_words (preState s) x).1
    rw [hd] at he
    simp only [armed,SymState.toState_getReg,armRun.res,RegFile.get,E.eval,BinOp.eval,h19]
    exact he
  have hh : (armed s x).getReg .x22 = x.extractLsb' 64 64 := by
    have he := (writeHash_getMem_words (preState s) x).2.1
    rw [hd] at he
    simp only [armed,SymState.toState_getReg,armRun.res,RegFile.get,E.eval,BinOp.eval,h19]
    exact he
  rw [hl,hh,BitVec.extractLsb'_toNat,BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  omega

theorem arm_ready (h : Start R t prf m s) (x : Answer) :
    Ready R t m (low (2^SALT_BITS) x.toNat) 0 REJ_CAP [] [] (armed s x) := by
  have hm := (arm_steps h x).2
  have hs := stored_mem h x
  have h8 : (stored s x).getReg .x8 = 16773152 := h.fp
  have hc := (hs 16773192 (by decide)).trans h.c
  have hb := (hs 16773224 (by decide)).trans h.b
  have hr := (hs 16773200 (by decide)).trans h.recip
  have hi : message (armed s x) m := by
    rw [message,hm 48 (by decide),hm 56 (by decide),hm 64 (by decide),hm 72 (by decide)]
    exact h.input
  exact ⟨h.data _ hm,⟨h.frame.1,(hm _ (by decide)).trans h.frame.2⟩,
    arm_backup_raw _ h8 hc hb hr,preserve h.tables hm,
    ⟨arm_constants _ h8 h.base rfl hc hb hr,rfl,h.fp,rfl,rfl,arm_salt h x,rfl,hi⟩,rfl⟩

theorem run (h : Start R t prf m s) :
    SimRun signImage s (ask (saltBlock prf m)) 61
      (fun u x c => u.pc = 0x12dc ∧
        Ready R t m (low (2^SALT_BITS) x.toNat) 0 REJ_CAP [] [] u ∧
        c.cycles = 190 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  obtain ⟨ha,hb,hd,hz⟩ := args h
  have hf : fetch signImage (preState s) = some (.base .ECALL) := by
    unfold fetch
    rw [show (preState s).pc = 0x11fc from rfl];rfl
  have hv : hashArgumentsValid (preState s) = true := by
    unfold hashArgumentsValid
    rw [ha,hb,hd]
    decide
  have hh := SimRun.of_hash hf hz hv (query h)
  have hu := hh.then_steps_var (M := 35)
    (Q := fun u x c => u.pc = 0x12dc ∧
      Ready R t m (low (2^SALT_BITS) x.toNat) 0 REJ_CAP [] [] u ∧
      c.cycles = 165 ∧ c.blocks = 1 ∧ c.calls = 1) (by
      rintro _ x _ ⟨rfl,rfl⟩ _
      exact ⟨35,35,_,le_rfl,(arm_steps h x).1,rfl,arm_ready h x,rfl,rfl,rfl⟩)
  refine (SimRun.steps_then (prepare h).1 hu).conseq le_rfl ?_
  rintro _ _ _ ⟨_,⟨pc,hr,hc,bl,ca⟩,_,rfl⟩ _
  exact ⟨pc,hr,by simp [ExecCost.add,hc],by simp [ExecCost.add,bl],by simp [ExecCost.add,ca]⟩

end
end SaltSetup

/-! ### Top tree call, initialization and the outer entry/exit stubs -/

def TopResult (Q : Top → MachineState → Prop) (s : MachineState) (ans : Option Top) : Prop :=
  s.pc = 0x10e0 ∧ Frame .sign s ∧
    match ans with
    | none => s.getReg .x10 = 0
    | some t => s.getReg .x10 ≠ 0 ∧ Q t s

def TopSpec (Q : Top → MachineState → Prop) (sk : SecretKey) (m : Message) (T : ℕ) : Prop :=
  SimRun signImage (innerStart .sign (sk,m)) (makeTopM (skSeedOf sk)) T
    (fun u ans cost => TopResult Q u ans ∧ cost.cycles ≤ T)

def InitSpec (Q : Top → MachineState → Prop) (R : Top → Region)
    (sk : SecretKey) (m : Message) (P : ℕ) : Prop :=
  ∀ (t : Top) (s : MachineState), TopResult Q s (some t) →
    ∃ u k c, Steps signImage s k c u ∧ k ≤ P ∧ c ≤ P ∧
      SaltSetup.Start (R t) t (skPrfOf sk) m u

def afterTop (sk : SecretKey) (m : Message) : Option Top → OracleComp HashSpec (Option Sig)
  | none => pure none
  | some t => do
    let x ← ask (saltBlock (skPrfOf sk) m)
    signLoopM (skSeedOf sk) m t (low (2^SALT_BITS) x.toNat) (2^CAP_POW) REJ_CAP [] []

theorem sign_program (sk : SecretKey) (m : Message) :
    signIdeal sk m = makeTopM (skSeedOf sk) >>= afterTop sk m := by
  rw [signIdeal]
  apply congrArg (Bind.bind (makeTopM (skSeedOf sk)))
  funext a
  cases a <;> rfl

def scanLimit (A : ℕ) := limit A (2^26) REJ_CAP

theorem run_after_top {Q : Top → MachineState → Prop} {R : Top → Region}
    {sk : SecretKey} {m : Message} {P A : ℕ} (init : InitSpec Q R sk m P)
    (att : ∀ t, AttemptSpec (R t) (skSeedOf sk) t m A)
    (s : MachineState) (a : Option Top) (h : TopResult Q s a) :
    SimRun signImage s (afterTop sk m a) (P + 190 + scanLimit A)
      (fun u out c => Done u out ∧ c.cycles ≤ P + 190 + scanLimit A) := by
  cases a with
  | none =>
    obtain ⟨v,sv,pv,hv,fv⟩ := early_fail .sign (by decide) s h.1 h.2.2 h.2.1
    have he : Done v none := by
      refine ⟨pv,fv,?_⟩
      rw [sign_return,hv]; rfl
    rw [afterTop]
    refine (SimRun.of_steps_val _ (show Steps signImage s 2 2 v from sv)).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨he,by change 2 ≤ _;omega⟩
  | some t =>
    obtain ⟨v,k,c,sv,hk,hc,hv⟩ := init t s h
    have hs := SaltSetup.run hv
    have full := hs.bind
      (ideal₂ := fun x => signLoopM (skSeedOf sk) m t (low (2^SALT_BITS) x.toNat)
        (2^CAP_POW) REJ_CAP [] [])
      (m₂ := scanLimit A)
      (P₂ := fun _ _ _ u out fee => Done u out ∧ fee.cycles ≤ scanLimit A)
      (fun u x _ hh _ => sign_loop (att t) (low (2^SALT_BITS) x.toNat) (2^26)
        le_rfl REJ_CAP [] [] u le_rfl hh.2.1 hh.1)
    rw [afterTop]
    refine (SimRun.steps_then sv full).conseq (by omega) ?_
    rintro _ _ _ ⟨_,⟨_,_,_,_,⟨_,_,hsalt,_⟩,_,⟨ho,hz⟩,_,rfl⟩,_,rfl⟩ _
    exact ⟨ho,by simp only [ExecCost.add];omega⟩

/-- The cycle envelope includes one top-tree construction, one initialization,
the salt query, 2^26 trial opportunities and at most 26 signing attempts.
The final 42 cycles cover the outer setup, restore and entry/exit stubs. -/
theorem sign_body {Q : Top → MachineState → Prop} {R : Top → Region}
    {sk : SecretKey} {m : Message} {T P A : ℕ}
    (top : TopSpec Q sk m T) (init : InitSpec Q R sk m P)
    (att : ∀ t, AttemptSpec (R t) (skSeedOf sk) t m A)
    (bound : T + P + 190 + scanLimit A + 42 < CYCLE_LIMIT) :
    Body .sign (sk,m) := by
  have full := SimRun.bind (ideal₂ := afterTop sk m) (m₂ := P + 190 + scanLimit A)
    (P₂ := fun _ _ _ u out fee => Done u out ∧ fee.cycles ≤ P + 190 + scanLimit A)
    top (fun s a _ h _ => run_after_top init att s a h.1)
  apply body_of_lockstep
  apply inner_to_body .sign (sk,m) _ (T + (P + 190 + scanLimit A))
  · change 18 + (_ + 16) ≤ CYCLE_LIMIT - 9
    omega
  rw [idealProgram,sign_program]
  refine full.conseq le_rfl ?_
  rintro u y _ ⟨_,_,_,_,⟨_,hc⟩,_,⟨⟨pu,fu,hu⟩,hz⟩,_,rfl⟩ _
  refine ⟨pu,fu,hu,?_⟩
  simp only [ExecCost.add,setupCost,restoreCost,exitSteps,reduceCtorEq,↓reduceIte]
  omega

theorem scanLimit_exact (A : ℕ) :
    scanLimit A = 17314086912 + 26 * (A + 3014) + 1 := by
  unfold scanLimit limit REJ_CAP
  ring

end ShrincsGolfCandidate.Match.Tapered.Native.Signer
