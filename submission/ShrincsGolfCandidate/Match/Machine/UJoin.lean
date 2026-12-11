import ShrincsGolfCandidate.Match.Machine.ULoop
import ShrincsGolfCandidate.Match.Machine.SrTopMain

/-!
# 2,762: parts for joining both phases of the search in trees 0 to 2 (`UJoin.lean`)

* `mN`: matching pairs among the first `a` left and the first `b` right entries. The first phase offers each of them once (`fill_cnt`), and the second phase skips at most as many (`old_le`).
* `mvStop`, `mvClean`: the detours from words 116 and 82 of `ms_search` through `u_stop` and `u_clean`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z ShrincsGolfCandidate.S2769.Machine.Sr.Top

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! ### Pairs of the first phase -/

def mN (β : Nat) (X Y : List PEnt) (a b : Nat) : Nat := ((Finset.range a ×ˢ Finset.range b).filter fun p => agree β (X.getD p.1 default).v (Y.getD p.2 default).v = true).card

/-- Offers of the first phase up to here, with those that wait. -/
def mH (β : Nat) (h : HalfP) : Nat := mN β h.l.es h.r.es ((h.s + 1) / 2) (h.s / 2)

theorem mN_congr {β : Nat} {X X' Y Y' : List PEnt} {a b : Nat} (hx : ∀ i < a, X.getD i default = X'.getD i default) (hy : ∀ i < b, Y.getD i default = Y'.getD i default) : mN β X Y a b = mN β X' Y' a b := by
  unfold mN
  congr 1
  refine Finset.filter_congr fun p hp => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
  rw [hx _ (Finset.mem_range.1 h1), hy _ (Finset.mem_range.1 h2)]

theorem range_len (q : Nat → Bool) (n : Nat) : ((List.range n).filter q).length = ((Finset.range n).filter fun j => q j = true).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range]

theorem mN_left (β : Nat) (X Y : List PEnt) (a b : Nat) : mN β X Y (a + 1) b = mN β X Y a b + ((List.range b).filter fun j => agree β (X.getD a default).v (Y.getD j default).v).length := by
  unfold mN
  rw [range_len, Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_product, Finset.sum_product, Finset.sum_range_succ]
theorem mN_right (β : Nat) (X Y : List PEnt) (a b : Nat) : mN β X Y a (b + 1) = mN β X Y a b + ((List.range a).filter fun j => agree β (X.getD j default).v (Y.getD b default).v).length := by
  unfold mN
  rw [range_len, Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_product_right, Finset.sum_product_right, Finset.sum_range_succ]

/-! ### The first phase -/

theorem next_es (c : Ctx) (t : Tr) (k i : Nat) (st : PSt) : PathInv (fun y : Bool × PSt => if y.1 = true then ∃ e, y.2.es = st.es ++ [e] else y.2.es = st.es) (nextP c t k i st) := by
  cases t with
  | tip r =>
    cases st with
    | tip es =>
      rw [nextP]
      split_ifs
      · exact PathInv.bind (path_triv _) fun e _ => by exact ⟨e, rfl⟩
      · exact rfl
    | join => simp only [nextP]; exact rfl
  | join b n tl tr =>
    cases st with
    | tip es => simp only [nextP]; exact rfl
    | join es l r s q =>
      rw [nextP]
      split_ifs
      · refine PathInv.bind (path_triv _) fun y _ => ?_
        obtain ⟨ok, h⟩ := y
        dsimp only
        split
        · exact PathInv.bind (path_triv _) fun e _ => by exact ⟨e, rfl⟩
        · exact rfl
      · exact rfl

structure CI (β : Nat) (h h' : HalfP) : Prop where
  l : h'.l.es.length = (h'.s + 1) / 2
  r : h'.r.es.length = h'.s / 2
  m : mH β h' + h.q.length = mH β h + h'.q.length
  s : h.s ≤ h'.s
  lt : h.q = [] → h'.q ≠ [] → h.s < h'.s

theorem getD_app {X : List PEnt} {Z : List PEnt} {i : Nat} (h : i < X.length) : (X ++ Z).getD i default = X.getD i default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem fill_cnt {β : Nat} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} (hl : ∀ st, PathInv (fun y : Bool × PSt => if y.1 = true then ∃ e, y.2.es = st.es ++ [e] else y.2.es = st.es) (nl st))
    (hr : ∀ st, PathInv (fun y : Bool × PSt => if y.1 = true then ∃ e, y.2.es = st.es ++ [e] else y.2.es = st.es) (nr st)) :
    ∀ (f : Nat) (h : HalfP), h.l.es.length = (h.s + 1) / 2 → h.r.es.length = h.s / 2 → PathInv (fun y => CI β h y.2) (fillP β nl nr f h)
  | 0, h, a, b => ⟨a, b, rfl, le_rfl, fun x y => absurd x y⟩
  | f + 1, h, a, b => by
    rw [fillP]
    split_ifs with h1 h2
    · exact ⟨a, b, rfl, le_rfl, fun x y => absurd x y⟩
    · have hq : h.q = [] := by simpa using h1
      refine PathInv.bind (hl h.l) fun y hy => ?_
      obtain ⟨ok, l'⟩ := y
      dsimp only at hy ⊢
      split_ifs with ho
      · rw [if_pos ho] at hy
        obtain ⟨e, he⟩ := hy
        have len : l'.es.length = h.s / 2 + 1 := by rw [he, List.length_append, a]; simp; omega
        have key : mH β ⟨l', h.r, h.s + 1, newP β l'.es h.r.es h.s⟩ = mH β h + (newP β l'.es h.r.es h.s).length := by
          have e1 : (h.s + 1 + 1) / 2 = h.s / 2 + 1 := by omega
          have e2 : (h.s + 1) / 2 = h.s / 2 := by omega
          simp only [mH, newP, if_pos h2, e1, e2, mN_left]
          rw [mN_congr (X' := h.l.es) (Y' := h.r.es) (fun i hi => by rw [he, getD_app (by omega)]) fun _ _ => rfl]
          have g : l'.es[h.s / 2]? = some (l'.es.getD (h.s / 2) default) := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem?_eq_getElem (by omega)
          rw [g]; simp only [List.length_map, b, min_self]
        refine PathInv.mono (fill_cnt hl hr f _ (by dsimp only; omega) (by dsimp only; omega)) fun y hy => ⟨hy.l, hy.r, ?_, by have := hy.s; dsimp only at this; omega, fun _ _ => by have := hy.s; dsimp only at this; omega⟩
        have := hy.m
        rw [key] at this; dsimp only at this; rw [hq]; simp only [List.length_nil]; omega
      · rw [if_neg ho] at hy
        refine ⟨by dsimp only; rw [hy]; exact a, b, ?_, le_rfl, fun x y => absurd x y⟩
        simp only [mH, hy]
    · have hq : h.q = [] := by simpa using h1
      refine PathInv.bind (hr h.r) fun y hy => ?_
      obtain ⟨ok, r'⟩ := y
      dsimp only at hy ⊢
      split_ifs with ho
      · rw [if_pos ho] at hy
        obtain ⟨e, he⟩ := hy
        have len : r'.es.length = h.s / 2 + 1 := by rw [he, List.length_append, b]; simp
        have key : mH β ⟨h.l, r', h.s + 1, newP β h.l.es r'.es h.s⟩ = mH β h + (newP β h.l.es r'.es h.s).length := by
          have e1 : (h.s + 1 + 1) / 2 = h.s / 2 + 1 := by omega
          have e2 : (h.s + 1) / 2 = h.s / 2 + 1 := by omega
          simp only [mH, newP, if_neg h2, e1, e2, mN_right]
          rw [mN_congr (X' := h.l.es) (Y' := h.r.es) (fun _ _ => rfl) fun i hi => by rw [he, getD_app (by omega)]]
          have g : r'.es[h.s / 2]? = some (r'.es.getD (h.s / 2) default) := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem?_eq_getElem (by omega)
          rw [g]; simp only [List.length_map, a, e2, min_self]
        refine PathInv.mono (fill_cnt hl hr f _ (by dsimp only; omega) (by dsimp only; omega)) fun y hy => ⟨hy.l, hy.r, ?_, by have := hy.s; dsimp only at this; omega, fun _ _ => by have := hy.s; dsimp only at this; omega⟩
        have := hy.m
        rw [key] at this; dsimp only at this; rw [hq]; simp only [List.length_nil]; omega
      · rw [if_neg ho] at hy
        refine ⟨a, by dsimp only; rw [hy]; exact b, ?_, le_rfl, fun x y => absurd x y⟩
        simp only [mH, hy]

/-! ### The second phase keeps the old entries -/

theorem tips_pre (c : Ctx) (k i : Nat) : ∀ (m : Nat) (es : List PEnt), PathInv (fun es' => es <+: es') (tipsP c k i m es)
  | 0, _ => List.prefix_rfl
  | m + 1, es => by
    rw [tipsP]
    exact PathInv.bind (path_triv _) fun e _ => PathInv.mono (tips_pre c k i m _) fun es' h => (List.prefix_append _ _).trans h

theorem more_pre (c : Ctx) (b n k i : Nat) (l r : PSt) (X Y : List PEnt) : ∀ (f : Nat) (es : List PEnt) (s : Nat) (q : List (Nat × Nat)), PathInv (fun es' => es <+: es') (moreP c b n k i l r X Y f es s q)
  | 0, _, _, _ => List.prefix_rfl
  | f + 1, es, s, q => by
    unfold moreP
    by_cases h1 : n ≤ es.length
    · rw [if_pos h1]; exact List.prefix_rfl
    · rw [if_neg h1]
      cases q with
      | cons p q' => exact PathInv.bind (path_triv _) fun e _ => PathInv.mono (more_pre c b n k i l r X Y f _ s q') fun es' h => (List.prefix_append _ _).trans h
      | nil =>
        dsimp only
        split_ifs
        · exact more_pre c b n k i l r X Y f es _ _
        · exact List.prefix_rfl

theorem use_pre (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) : ∀ (ps : List (Nat × Nat)) (es : List PEnt) (out : List Nat), PathInv (fun y : List PEnt × List Nat => es <+: y.1) (useP c k i l r F ps es out)
  | [], _, _ => List.prefix_rfl
  | p :: ps, es, out => by
    rw [useP]
    split
    · exact use_pre c k i l r F ps es _
    · exact PathInv.bind (path_triv _) fun e _ => PathInv.mono (use_pre c k i l r F ps _ _) fun y h => (List.prefix_append _ _).trans h

theorem batch_pre (c : Ctx) (t : Tr) (k i : Nat) (st : PSt) : PathInv (fun y : PSt × Nat × List Nat => st.es <+: y.1.es) (batchP c t k i st) := by
  cases t with
  | tip r =>
    cases st with
    | tip es => rw [batchP]; exact PathInv.bind (tips_pre c k i _ es) fun es' h => by exact h
    | join => simp only [batchP]; exact List.prefix_rfl
  | join b n tl tr =>
    cases st with
    | tip es => simp only [batchP]; exact List.prefix_rfl
    | join es l r s q =>
      rw [batchP]
      refine PathInv.bind (path_triv _) fun y _ => PathInv.bind (path_triv _) fun z _ => ?_
      obtain ⟨l', nl, ul⟩ := y
      obtain ⟨r', nr, ur⟩ := z
      dsimp only
      refine PathInv.bind (more_pre c b n k i l' r' _ _ _ es s q) fun F hF => PathInv.bind (use_pre c k i l' r' F _ F []) fun u hu => ?_
      obtain ⟨es', out⟩ := u
      exact hF.trans hu

/-! ### The pairs that the second phase skips -/

theorem chain_eq {f : Nat} {s : MachineState} {eb : Nat} : ∀ {L M : List Nat}, Chain f s eb L → Chain f s eb M → hd1 L = hd1 M → L = M
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [hd1] at h
  | _ :: _, [], _, _, h => by simp [hd1] at h
  | x :: L, y :: M, a, b, h => by
    obtain rfl : x = y := by simpa [hd1] using h
    rw [chain_eq a.2 b.2 (a.1.symm.trans b.1)]

theorem chain_suf {f : Nat} {s : MachineState} {eb : Nat} : ∀ (A : List Nat) {B : List Nat}, Chain f s eb (A ++ B) → Chain f s eb B
  | [], _, h => h
  | _ :: A, _, h => chain_suf A h.2

theorem chain_nodup {f : Nat} {s : MachineState} {eb : Nat} : ∀ {L : List Nat}, Chain f s eb L → L.Nodup
  | [], _ => List.nodup_nil
  | x :: L, h => by
    refine List.nodup_cons.2 ⟨fun hx => ?_, chain_nodup h.2⟩
    obtain ⟨A, B, e⟩ := List.append_of_mem hx
    have h2 : Chain f s eb (x :: B) := chain_suf A (e ▸ h.2)
    have := congrArg List.length (chain_eq h h2 rfl)
    rw [e] at this; simp at this; omega

theorem old_le {β st : Nat} {l r : PSt} {ul ur : List Nat} {X Y : List PEnt} (h1 : ul.Nodup) (h2 : ∀ w < 2 ^ β, (inB β r.es ur w).Nodup) (hX : X <+: l.es) (hY : Y <+: r.es) (lX : X.length = (st + 1) / 2)
    (lY : Y.length = st / 2) : ((pairsP β l r ul ur).filter fun p => !newI st p).length ≤ mN β X Y ((st + 1) / 2) (st / 2) := by
  have nd : (pairsP β l r ul ur).Nodup := by
    unfold pairsP
    refine List.nodup_flatMap.2 ⟨fun x _ => ?_, ?_⟩
    · refine List.Nodup.map (fun a b h => (Prod.mk.inj h).2) ?_
      have e : (ur.filter fun y => agree β (l.at' x) (r.at' y)) = inB β r.es ur ((l.at' x).toNat % 2 ^ β) := List.filter_congr fun y _ => by unfold agree; exact Bool.beq_comm
      rw [e]; exact h2 _ (Nat.mod_lt _ (Nat.two_pow_pos β))
    · refine h1.imp fun {a b} hab => ?_
      rw [Function.onFun, List.disjoint_left]
      intro p h3 h4
      simp only [List.mem_map] at h3 h4
      obtain ⟨y, -, rfl⟩ := h3
      obtain ⟨z, -, e⟩ := h4
      exact hab (Prod.mk.inj e).1.symm
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨x, y⟩ := p
  simp only [List.mem_toFinset, List.mem_filter, pairsP, List.mem_flatMap, List.mem_map, newI, Bool.not_not, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨x', -, y', ⟨-, ag⟩, e⟩, q1, q2⟩ := hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨Z1, hZ1⟩ := hX
  obtain ⟨Z2, hZ2⟩ := hY
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨q1, q2⟩, ?_⟩
  rw [PSt.at', PSt.at', ← hZ1, ← hZ2, getD_app (by omega), getD_app (by omega)] at ag
  exact ag

/-! ### The far jumps and `u_stop` -/

abbrev fP (i : Nat) : Word := SG_PC_ms_far + BitVec.ofNat 64 (4 * i)
abbrev usP (i : Nat) : Word := SG_PC_u_stop + BitVec.ofNat 64 (4 * i)
abbrev usC (i n : Nat) : List (BitVec 32) := (CODE_u_stop.drop i).take n

shrincs_block f0 := symRun {} ((CODE_SG_ms_far.drop 0).take 1) (fP 0) 60
shrincs_block f1 := symRun {} ((CODE_SG_ms_far.drop 1).take 1) (fP 1) 60
shrincs_block f2 := symRun {} ((CODE_SG_ms_far.drop 2).take 1) (fP 2) 60
shrincs_block f3 := symRun {} ((CODE_SG_ms_far.drop 3).take 1) (fP 3) 60
shrincs_block sA := symRun {} (usC 0 3) (usP 0) 60
shrincs_block sB := symRun {} (usC 3 3) (usP 3) 60
shrincs_block sC := symRun {} (usC 6 2) (usP 6) 60
shrincs_block sD := symRun {} (usC 8 4) (usP 8) 60
shrincs_block sE := symRun {} (usC 12 1) (usP 12) 60
shrincs_block sF := symRun {} (usC 13 3) (usP 13) 60

/-- Jump `i` of `ms_far`. -/
theorem far_run (i : Nat) (hi : i < 4) (s : MachineState) (hpc : s.pc = ad (SG_B_ms_search - 60#64) i) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = [SG_PC_u1_offers, SG_PC_u_stop, usP 8, SG_PC_u2_root].getD i 0 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : ∀ i < 4, ad (SG_B_ms_search - 60#64) i = fP i := by decide
  rw [e i hi] at hpc
  interval_cases i
  · exact ⟨_, symRun_sound f0 (CodeAt.sub codeAt_SG_ms_far 0 1 (by decide)) s hpc (by simp [Result.obligs, f0.res, Oblig.all]), by simp only [Result.toState_pc, f0.res, E.eval] <;> decide,
      fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_, symRun_sound f1 (CodeAt.sub codeAt_SG_ms_far 1 1 (by decide)) s hpc (by simp [Result.obligs, f1.res, Oblig.all]), by simp only [Result.toState_pc, f1.res, E.eval] <;> decide,
      fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_, symRun_sound f2 (CodeAt.sub codeAt_SG_ms_far 2 1 (by decide)) s hpc (by simp [Result.obligs, f2.res, Oblig.all]), by simp only [Result.toState_pc, f2.res, E.eval] <;> decide,
      fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_, symRun_sound f3 (CodeAt.sub codeAt_SG_ms_far 3 1 (by decide)) s hpc (by simp [Result.obligs, f3.res, Oblig.all]), by simp only [Result.toState_pc, f3.res, E.eval] <;> decide,
      fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩

/-- `u_stop`. -/
theorem stop_run (s : MachineState) (hpc : s.pc = SG_PC_u_stop) : ∃ t, t.pc = (if ub s 144 = 0#64 then ad SG_B_ms_search 69 else ufP) ∧ (∃ k ≤ 7, Steps signImage s k k t) ∧ RegsPreserved [.x5, .x27] s t ∧
    ∀ a, t.getMem a = if ub s 144 = 0#64 ∧ a = BitVec.ofNat 64 (UB + 144) then 2#64 else s.getMem a := by
  have q1 : Steps signImage s 3 3 _ := symRun_sound sA (CodeAt.sub codeAt_SG_u_stop 0 3 (by decide)) s (hpc.trans (by decide)) (by simp [Result.obligs, sA.res, Oblig.all])
  have p1 : (sA.res.toState s).pc = if ub s 144 = 0#64 then usP 3 else ufP := by
    simp only [Result.toState_pc, sA.res, E.eval, CmpOp.eval, bne_iff_ne]
    change (if ub s 144 ≠ 0#64 then _ else _) = _
    by_cases c : ub s 144 = 0#64
    · rw [if_pos c, if_neg (fun h => h c)] <;> decide
    · rw [if_neg c, if_pos c] <;> decide
  have r1 : RegsPreserved [.x5, .x27] s (sA.res.toState s) := SymState.regsPreserved rfl s _
  have e1 : (sA.res.toState s).getReg .x27 = 0x5000#64 := rfl
  have m1 : ∀ a, (sA.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize sA.res.toState s = u at *
  by_cases c : ub s 144 = 0#64
  · rw [if_pos c] at p1
    refine ⟨_, ?_, ⟨6, by decide, q1.trans (symRun_sound sB (CodeAt.sub codeAt_SG_u_stop 3 3 (by decide)) u p1 (by simp only [Result.obligs, sB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1]; decide))⟩,
      r1.trans (SymState.regsPreserved (clob := [.x5]) rfl u _) (by decide) (by decide), fun a => ?_⟩
    · rw [if_pos c]; simp only [Result.toState_pc, sB.res, E.eval] <;> decide
    · simp only [c, true_and]; rw [← m1 a]; simp only [Result.toState_getMem, sB.res, memEval, Addr.eval, E.eval, e1]; rw [show (20480#64 : Word) + 18446744073709549968#64 = BitVec.ofNat 64 (UB + 144) by decide]
  · rw [if_neg c] at p1
    exact ⟨u, by rw [if_neg c]; exact p1, ⟨3, by decide, q1⟩, r1, fun a => by rw [if_neg fun h => c h.1]; exact m1 a⟩

/-- `u_clean`. -/
theorem clean_run (s : MachineState) (hpc : s.pc = usP 8) : ∃ t, t.pc = (if ub s 144 = 2#64 then ad SG_B_ms_search 113 else ad SG_B_ms_search 83) ∧ (∃ k ≤ 8, Steps signImage s k k t) ∧
    RegsPreserved [.x5, .x6, .x27] s t ∧ ∀ a, t.getMem a = if ub s 144 = 2#64 ∧ a = BitVec.ofNat 64 (UB + 144) then 3#64 else s.getMem a := by
  have q1 : Steps signImage s 4 4 _ := symRun_sound sD (CodeAt.sub codeAt_SG_u_stop 8 4 (by decide)) s hpc (by simp [Result.obligs, sD.res, Oblig.all])
  have p1 : (sD.res.toState s).pc = if ub s 144 = 2#64 then usP 13 else usP 12 := by
    simp only [Result.toState_pc, sD.res, E.eval, CmpOp.eval, beq_iff_eq]
    change (if ub s 144 = 2#64 then _ else _) = _
    exact congrArg₂ (ite _) (by decide) (by decide)
  have r1 : RegsPreserved [.x5, .x6, .x27] s (sD.res.toState s) := SymState.regsPreserved rfl s _
  have e1 : (sD.res.toState s).getReg .x27 = 0x5000#64 := rfl
  have m1 : ∀ a, (sD.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize sD.res.toState s = u at *
  by_cases c : ub s 144 = 2#64
  · rw [if_pos c] at p1
    refine ⟨_, ?_, ⟨7, by decide, q1.trans (symRun_sound sF (CodeAt.sub codeAt_SG_u_stop 13 3 (by decide)) u p1 (by simp only [Result.obligs, sF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1]; decide))⟩,
      r1.trans (SymState.regsPreserved (clob := [.x5]) rfl u _) (by decide) (by decide), fun a => ?_⟩
    · rw [if_pos c]; simp only [Result.toState_pc, sF.res, E.eval] <;> decide
    · simp only [c, true_and]; rw [← m1 a]; simp only [Result.toState_getMem, sF.res, memEval, Addr.eval, E.eval, e1]; rw [show (20480#64 : Word) + 18446744073709549968#64 = BitVec.ofNat 64 (UB + 144) by decide]
  · rw [if_neg c] at p1
    refine ⟨_, ?_, ⟨5, by decide, q1.trans (symRun_sound sE (CodeAt.sub codeAt_SG_u_stop 12 1 (by decide)) u p1 (by simp [Result.obligs, sE.res, Oblig.all]))⟩,
      r1.trans (SymState.regsPreserved (clob := []) rfl u _) (by decide) (by decide), fun a => ?_⟩
    · rw [if_neg c]; simp only [Result.toState_pc, sE.res, E.eval] <;> decide
    · rw [if_neg fun h => c h.1, ← m1 a]; exact SymState.memEq_of_nil rfl u _ a

/-- `u_fail`. -/
theorem fail_run (s : MachineState) (hpc : s.pc = ufP) : ∃ t, t.pc = ad SG_B_ms_search 321 ∧ t.getReg .x10 = 0#64 ∧ Steps signImage s 2 2 t ∧ RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, by simp only [Result.toState_pc, sC.res, E.eval] <;> decide, rfl, symRun_sound sC (CodeAt.sub codeAt_SG_u_stop 6 2 (by decide)) s hpc (by simp [Result.obligs, sC.res, Oblig.all]),
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-! ### From `ms_search` to the next part of it -/

abbrev mvCl : List Reg := [.x5, .x6, .x9, .x10, .x27]

/-- A short way: only the state word of the block changes. -/
structure Mv (p : Nat) (s t : MachineState) : Prop where
  run : ∃ k ≤ 16, Steps signImage s k k t
  pc : t.pc = ad SG_B_ms_search p
  regs : RegsPreserved mvCl s t
  mem : MemEqOutside [(UB + 144, UB + 152)] s t

theorem stOut {s t : MachineState} {c : Prop} [Decidable c] {v : Word} (h : ∀ a, t.getMem a = if c ∧ a = BitVec.ofNat 64 (UB + 144) then v else s.getMem a) : MemEqOutside [(UB + 144, UB + 152)] s t := fun a ha => by
  rw [h a, if_neg]
  rintro ⟨-, rfl⟩
  have := ha _ (List.mem_singleton_self _)
  rw [bv_ofNat_toNat_of_lt (by decide)] at this
  dsimp only at this; omega

variable {T : Tab} {U : Up}

/-- What the detours need: the table's address in the frame, and the flag. -/
structure Flg (T : Tab) (s : MachineState) : Prop where
  env : Env T s
  tb : gm s (T.F + 104) = BitVec.ofNat 64 T.tb
  fl : T.w 0 3 = 1#64

theorem Flg.four {s : MachineState} (f : Flg T s) (hT : TabOK T) : Ok (s.getReg .x2 + 104#64) ∧ s.getMem (s.getReg .x2 + 104#64) = BitVec.ofNat 64 T.tb ∧ Ok (BitVec.ofNat 64 T.tb + 24#64) ∧
    ¬ s.getMem (BitVec.ofNat 64 T.tb + 24#64) = 0#64 := by
  have hF := hT.F
  have ht := hT.tb
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have e : s.getReg .x2 + 104#64 = BitVec.ofNat 64 (T.F + 104) := by rw [f.env.sp]; exact ad8 _ _
  have e' : BitVec.ofNat 64 T.tb + 24#64 = BitVec.ofNat 64 (T.tb + 24) := ad8 _ _
  rw [e, e']
  exact ⟨ok (by omega) (by omega), f.tb, ok (by omega) (by omega), by rw [flagM f.env, f.fl]; decide⟩

/-- Word 116: a list is full. -/
theorem mvStop (hT : TabOK T) {s : MachineState} (f : Flg T s) (hpc : s.pc = ad SG_B_ms_search 112) :
    (ub s 144 = 0#64 → ∃ t, Mv 69 s t ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ ub t 144 = 2#64) ∧ (ub s 144 ≠ 0#64 → ∃ t, Mv 321 s t ∧ t.getReg .x10 = 0#64) := by
  obtain ⟨o1, o2, o3, o4⟩ := f.four hT
  obtain ⟨s1, q1, e9, m1⟩ := goS srAtU s hpc o1 (by rw [o2]; exact o3)
  rw [o2, if_neg o4] at q1
  rw [o2] at e9
  obtain ⟨s2, q2, p2, r2, m2⟩ := far_run 1 (by decide) s1 q1.pc
  obtain ⟨s3, p3, ⟨k, hk, q3⟩, r3, m3⟩ := stop_run s2 p2
  have e : ub s2 144 = ub s 144 := (m2 _).trans (m1 _)
  simp only [e, m2, m1] at p3 m3
  have R : RegsPreserved mvCl s s3 := fun r hr => (r3 r fun h => hr (by revert h; cases r <;> decide)).trans ((r2 r).trans (q1.regs r fun h => hr (by revert h; cases r <;> decide)))
  constructor
  · intro c
    rw [if_pos c] at p3
    exact ⟨s3, ⟨⟨_, by omega, (q1.run.toSteps.trans q2).trans q3⟩, p3, R, stOut m3⟩, (r3 _ (by decide)).trans ((r2 _).trans e9), by rw [ub, m3, if_pos ⟨c, rfl⟩]⟩
  · intro c
    rw [if_neg c] at p3
    obtain ⟨s4, p4, e4, q4, r4, m4⟩ := fail_run s3 p3
    exact ⟨s4, ⟨⟨_, by omega, ((q1.run.toSteps.trans q2).trans q3).trans q4⟩, p4, fun r hr => (r4 r fun h => hr (by revert h; cases r <;> decide)).trans (R r hr), fun a ha => (m4 a).trans (stOut m3 a ha)⟩, e4⟩

/-- Word 82: no twin. -/
theorem mvClean (hT : TabOK T) {s : MachineState} (f : Flg T s) (hpc : s.pc = ad SG_B_ms_search 82) :
    (ub s 144 = 1#64 → ∃ t, Mv 83 s t ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb) ∧ (ub s 144 = 2#64 → ∃ t, Mv 113 s t ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ ub t 144 = 3#64) := by
  obtain ⟨o1, o2, o3, o4⟩ := f.four hT
  obtain ⟨s1, q1, e9, m1⟩ := goP srAtU s hpc o1 (by rw [o2]; exact o3)
  rw [o2, if_neg o4] at q1
  rw [o2] at e9
  obtain ⟨s2, q2, p2, r2, m2⟩ := far_run 2 (by decide) s1 q1.pc
  obtain ⟨s3, p3, ⟨k, hk, q3⟩, r3, m3⟩ := clean_run s2 p2
  have e : ub s2 144 = ub s 144 := (m2 _).trans (m1 _)
  simp only [e, m2, m1] at p3 m3
  have R : RegsPreserved mvCl s s3 := fun r hr => (r3 r fun h => hr (by revert h; cases r <;> decide)).trans ((r2 r).trans (q1.regs r fun h => hr (by revert h; cases r <;> decide)))
  have e9' := (r3 _ (by decide)).trans ((r2 _).trans e9)
  constructor
  · intro c
    rw [if_neg (by rw [c]; decide)] at p3
    exact ⟨s3, ⟨⟨_, by omega, (q1.run.toSteps.trans q2).trans q3⟩, p3, R, stOut m3⟩, e9'⟩
  · intro c
    rw [if_pos c] at p3
    exact ⟨s3, ⟨⟨_, by omega, (q1.run.toSteps.trans q2).trans q3⟩, p3, R, stOut m3⟩, e9', by rw [ub, m3, if_pos ⟨c, rfl⟩]⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
