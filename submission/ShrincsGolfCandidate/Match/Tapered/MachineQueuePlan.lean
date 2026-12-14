import ShrincsGolfCandidate.Match.Tapered.MachineQueueWorld
import ShrincsGolfCandidate.Match.Tapered.MachineBatchRoot

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

namespace Search
open Init (word rowAddr row_offset row_valid row_nat)
namespace Fill

def remainingCount (r : Option (ℕ × List ℕ)) : ℕ :=
  match r with
  | none => 0
  | some (_,ys) => ys.length

def visited (s : MachineState) (t x : ℕ) (ys : List ℕ) :=
  ys.length - remainingCount (firstMatch s t x ys)

theorem remaining_le (s : MachineState) (t x : ℕ) (ids : List ℕ) :
    remainingCount (firstMatch s t x ids) ≤ ids.length := by
  induction ids with
  | nil => exact Nat.le_refl 0
  | cons j ids ih =>
    rw [firstMatch]
    split
    · exact Nat.le_succ _
    · exact ih.trans (Nat.le_succ _)

theorem visited_some {s : MachineState} {t x y : ℕ} {ids ys : List ℕ}
    (h : firstMatch s t x ids = some (y,ys)) :
    visited s t x ids = ids.length-ys.length := by simp [visited,h,remainingCount]

theorem visited_none {s : MachineState} {t x : ℕ} {ids : List ℕ}
    (h : firstMatch s t x ids = none) : visited s t x ids = ids.length := by
  simp [visited,h,remainingCount]

private theorem cursor_stable {s u : MachineState} {t : ℕ} {z : Word}
    (hm : u.mem = (s.setMem (rowAddr t 8) z).mem) : CursorStable s u t := by
  intro q hq
  have hne : q ≠ rowAddr t 8 := by
    intro he
    subst q
    omega
  exact (congrFun hm q).trans (MachineState.getMem_setMem_ne hne)

private theorem cursor_off {s u : MachineState} {t : ℕ} (h : CursorStable s u t)
    (ht : t < 1024) : u.getMem (rowAddr t 9) = s.getMem (rowAddr t 9) := by
  apply h
  rw [row_nat ht (by decide),row_nat ht (by decide)]
  omega

private theorem cursor_links {s u : MachineState} {t : ℕ} {ys : List ℕ}
    (h : CursorStable s u t) (ht : t < 1024) (hl : Links s nextBase ys) : Links u nextBase ys := by
  apply Stable.links h roomNext _ hl
  right
  rw [row_nat ht (by decide)]
  unfold nextBase
  omega

private theorem cursor_match {s u : MachineState} {t x y : ℕ} (h : CursorStable s u t)
    (ht : t < 1024) (hx : x < 160000) (hy : y < 160000) :
    matchBits u t x y = matchBits s t x y := by
  have hv (i : ℕ) (hi : i < 160000) : u.getMem (valPtr i) = s.getMem (valPtr i) := by
    apply h
    right
    rw [row_nat ht (by decide),valPtr,cell_nat val_room (by omega)]
    change 1246360 + 112*t + 8*8 + 8 ≤ 1361064 + 8*(3*i)
    omega
  unfold matchBits
  rw [hv x hx,hv y hy,h _ (by rw [row_nat ht (by decide),row_nat ht (by decide)];omega)]

private theorem cursor_first {s u : MachineState} {t x : ℕ} {ys : List ℕ}
    (h : CursorStable s u t) (ht : t < 1024) (hx : x < 160000)
    (hl : Links s nextBase ys) : firstMatch u t x ys = firstMatch s t x ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [firstMatch,firstMatch,cursor_match h ht hx hl.2.1,ih hl.2.2.2]

theorem scan_measured {s : MachineState} {p : Word} {t x : ℕ} {ys : List ℕ}
    (h : Control s p t) (ht : t < 1024) (hx : x < 160000)
    (hp : s.pc = loopPC (headId ys))
    (ha : s.getReg .x13 = word (headId ys))
    (hc : s.getMem (rowAddr t 8) = word (headId ys))
    (hs : s.getMem (rowAddr t 9) = word x) (hl : Links s nextBase ys) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 23*visited s t x ys ∧
      scanOutput s u p t x (firstMatch s t x ys) := by
  induction ys generalizing s with
  | nil => exact ⟨s,0,Steps.refl _,by simp [visited,firstMatch,remainingCount],fun _ _ => rfl,h,⟨rfl,fun _ _ => rfl⟩,hp,ha,hc⟩
  | cons y ys ih =>
    have hy : 0 < y := hl.1
    have hp' : s.pc = 0x222c := by simpa [headId,loopPC,hy.ne'] using hp
    obtain ⟨v,j,hj,hjb,hvp,hva,hvt,hvm,hpres⟩ := compare_one (y:=y) h ht hx hp' ha hs hl
    have hvs := cursor_stable hvm
    have hvc : v.getMem (rowAddr t 8) = word (headId ys) :=
      (congrFun hvm _).trans MachineState.getMem_setMem_eq
    by_cases he : matchBits s t x y = 0
    · unfold visited
      rw [firstMatch,if_pos he]
      refine ⟨v,j,hj,by simp [remainingCount]; omega,hvs,hvt.1,pair_preserved hpres,?_,hvt,hvc⟩
      simpa only [comparePC,if_pos he] using hvp
    · have hu : v.pc = loopPC (headId ys) := by
        simpa only [comparePC,if_neg he] using hvp
      obtain ⟨u,k,hk,hkb,hout⟩ :=
        ih hvt.1 hu hva hvc ((cursor_off hvs ht).trans hs) (cursor_links hvs ht hl.2.2.2)
      have hsame := cursor_first hvs ht hx hl.2.2.2
      rw [hsame] at hout
      unfold visited at hkb ⊢
      rw [hsame] at hkb
      rw [firstMatch,if_neg he]
      have hsuf := remaining_le s t x ys
      exact ⟨u,j+k,hj.trans hk,by simp only [List.length_cons];omega,hvs.trans hout.1,hout.2.1,
        ⟨hout.2.2.1.1.trans (pair_preserved hpres).1,
          fun r hr => (hout.2.2.1.2 r hr).trans ((pair_preserved hpres).2 r hr)⟩,hout.2.2.2⟩

end Fill

namespace Queue
namespace Plan
open World
open S2769 (St Half VT Tr nextM fillM)

private theorem links_member {s : MachineState} {ys : List ℕ} {y : ℕ}
    (hl : Links s Fill.nextBase ys) (hy : y ∈ ys) : 0 < y ∧ y < 160000 := by
  induction ys with
  | nil => simp at hy
  | cons a ys ih =>
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨hl.1,hl.2.1⟩
    · exact ih hl.2.2.2 hy

private theorem cursor_count {s u : MachineState} {t : ℕ}
    (h : Fill.CursorStable s u t) (ht : t < 1024) :
    u.getMem (rowAddr t 6) = s.getMem (rowAddr t 6) := by
  apply h
  left
  rw [row_nat ht (by decide),row_nat ht (by decide)]
  omega

private theorem pair_zero : PairBound 0 := by unfold PairBound;decide

private theorem nonzero_pair {s : MachineState} {t x y : ℕ}
    (hx : 0 < x ∧ x < 160000) (hy : 0 < y ∧ y < 160000) :
    firstId (pairAt s t x y) ≠ 0 := by
  unfold pairAt
  split
  · rw [(Fill.pair_ids hy.2 hx.2).1]
    omega
  · rw [(Fill.pair_ids hx.2 hy.2).1]
    omega

theorem found_measured {entry s : MachineState} {p : Word} {t x : ℕ} {ids : List ℕ}
    {h : Half} {pick : Pick} (f : Frame entry s p t) (ht : t < 1024)
    (b : Bucket s t x ids h pick) (he : h.q ≠ []) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 23*Fill.visited s t x ids+21 ∧
      Returned entry u (packFill pick (true,h)) ∧ Fill.CursorStable s u t ∧
      ∃ y ys, Fill.firstMatch s t x ids = some (y,ys) ∧
        u.getMem (rowAddr t 8) = word (headId ys) := by
  have hh := head_matches s t x ids
  rw [← b.queue] at hh
  cases hq : h.q with
  | nil => exact absurd hq he
  | cons a as =>
    rw [hq] at hh
    have hpc : s.pc = Fill.loopPC (headId ids) := by
      rcases b.pc with hpc | ⟨hz,_⟩
      · exact hpc
      · rw [hz] at hh
        cases hh
    obtain ⟨v,k,hv,hk,hb⟩ := Fill.scan_measured f.control ht b.limit hpc b.pos b.cursor b.off b.links
    cases hp : Fill.firstMatch s t x ids with
    | none => simp [hp] at hh
    | some r =>
      rcases r with ⟨y,ys⟩
      have hmem := first_member hp
      have hy := links_member b.links hmem
      have hxp := b.active (by intro eq; rw [eq] at hmem; cases hmem)
      have hnon := nonzero_pair (t:=t) (s:=s) ⟨hxp,b.limit⟩ hy
      simp only [hp,Option.map_some] at hh
      rw [hp] at hb
      have hpair : pick h a = pairAt s t x y := Option.some.inj hh
      have hpack : packFill pick (true,h) = pairAt s t x y := by
        rw [packFill,hq]
        change packedHead pick h a = pairAt s t x y
        unfold packedHead
        rw [hpair,if_neg hnon]
      have hf := f.move ht hb.2.2.1 hb.1
      obtain ⟨u,hu,hup,hret,hum,hr⟩ := Fill.finish_pair hb.2.2.2.2.1 ht b.limit hy.2 hb.2.2.2.1
      have hf' := hf.withMemory (hf.control.move hr) (fun r hr' =>
        hr.2 r (by cases r <;> simp [Fill.callee] at hr' ⊢)) hum
      have hout : u.getReg .x10 = packFill pick (true,h) := by
        rw [hpack]
        exact hret.trans (by
          unfold pairAt
          rw [cursor_count hb.1 ht])
      obtain ⟨hrun,hret',hmem⟩ := hf'.pop hup hout
      refine ⟨_,k+8+13,(hv.trans hu).trans hrun,by omega,hret',?_,y,ys,rfl,?_⟩
      · exact hb.1.trans (fun q _ => congrFun (hmem.trans hum) q)
      · exact (congrFun (hmem.trans hum) _).trans hb.2.2.2.2.2



/-- Fuel zero still clears the physical cursor and checks the selected
child's capacity before returning the sentinel. -/
theorem fuel_zero_cursor {entry s : MachineState} {p : Word} {t x : ℕ} {ids : List ℕ}
    {h : Half} {pick : Pick} (f : Frame entry s p t) (ht : t < 512)
    (b : Bucket s t x ids h pick) (he : h.q = [])
    (hh : Balanced h) (hn : h.xs.length+h.ys.length < 2^64)
    (hcount : s.getMem (rowAddr t 6) = word (h.xs.length+h.ys.length))
    (hcap : ∀ u, Called entry u p t h → Fill.CursorStable s u t →
      ¬ More.available u (Queue.selected t h)) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 23*ids.length+32 ∧
      Returned entry u 0 ∧ Fill.CursorStable s u t ∧ u.getMem (rowAddr t 8) = word 0 := by
  obtain ⟨v,k,hv,hk,hcall,hm⟩ := dispatch f (by omega) b he hh hn hcount
  obtain ⟨r,hr,hf,hpc,hzero,hrm⟩ := exhausted_child hcall ht (hcap v hcall hm)
  obtain ⟨u,hu,hret,hum⟩ := reject_return hf hpc hzero
  have hmem := hum.trans hrm
  exact ⟨u,k+11+14,(hv.trans hr).trans hu,by omega,hret,
    hm.trans (fun q _ => congrFun hmem q),(congrFun hmem _).trans hcall.cursor⟩

theorem cursor_stopped {s u : MachineState} {t off : ℕ} {ids : List ℕ} {h : Half} {pick : Pick}
    (hc : CursorMemory s t off ids h pick) (ht : t < 1024) (he : h.q = [])
    (hm : Fill.CursorStable s u t) (hcur : u.getMem (rowAddr t 8) = word 0) :
    CursorMemory u t off [] h pick := by
  have hkeep (j : ℕ) (hj : j = 6 ∨ j = 9) :
      u.getMem (rowAddr t j) = s.getMem (rowAddr t j) := by
    apply hm
    rw [row_nat ht (by omega),row_nat ht (by decide)]
    omega
  exact ⟨(hkeep 9 (Or.inr rfl)).trans hc.offWord,hcur,
    (hkeep 6 (Or.inl rfl)).trans hc.count,hc.bound,fun h => absurd rfl h,trivial,by rw [he];rfl⟩

/-- A child returning none leaves the parent queue empty. Only the three
parent queue slots need preservation across that recursive call. -/
theorem cursor_child_none {before child u : MachineState} {t off : ℕ} {ids : List ℕ}
    {h : Half} {a : St} {pick : Pick}
    (hb : CursorMemory before t off ids h pick) (ht : t < 1024) (he : h.q = [])
    (hslot : ∀ j, j = 6 ∨ j = 8 ∨ j = 9 → u.getMem (rowAddr t j) = child.getMem (rowAddr t j))
    (hm : Fill.CursorStable before child t) (hc : child.getMem (rowAddr t 8) = 0) :
    CursorMemory u t off [] (reject h a) pick := by
  have hcur := cursor_stopped hb ht he hm hc
  have hq : (reject h a).q = [] := by
    by_cases hx : h.xs.length = h.ys.length <;> simp [reject,hx,he]
  have hcnt : (reject h a).xs.length+(reject h a).ys.length = h.xs.length+h.ys.length := by
    by_cases hx : h.xs.length = h.ys.length <;> simp [reject,hx]
  refine ⟨(hslot 9 (Or.inr (Or.inr rfl))).trans hcur.offWord,
    (hslot 8 (Or.inr (Or.inl rfl))).trans hcur.cursor,?_,hb.bound,fun h => absurd rfl h,trivial,?_⟩
  · rw [hcnt,hslot 6 (Or.inl rfl),hcur.count]
  · rw [hq];rfl

/-- The queue uses the visits charged by the executed scan. On a match,
the unvisited suffix remains available to a later call. -/
structure NativeMeasured (World : Type) (entry : MachineState) (p : Word) (t b : ℕ)
    (pick : Pick) (nl nr : St → OracleComp HashSpec (Option VT × St)) where
  tree : t < 512
  state : World → ℕ → Half → MachineState → Prop
  reply : World → ℕ → Half → (Option VT × St) → MachineState → ℕ → Prop
  final : World → (Bool × Half) → MachineState → ℕ → Prop
  bound : World → ℕ → Half → ℕ
  scanBound : World → ℕ → Half → ℕ
  view : ∀ w n h s, state w n h s → View entry s p t (scanBound w n h) h pick
  dispatchEnough : ∀ w n h s, state w (n+1) h s → h.q = [] →
    23*scanBound w (n+1) h+7 ≤ bound w (n+1) h
  child : ∀ w n h s u d, state w (n+1) h s → h.q = [] →
    Called entry u p t h → Fill.CursorStable s u t →
    bound w (n+1) h ≤ d+23*scanBound w (n+1) h+7 →
    Reserves keygenImage u (request nl nr h) d
      (fun v a r => ∃ w', reply w' n h a v r ∧ ∃ id, Delivery entry v p t id h a)
  noChild : ∀ w h s u, state w 0 h s → h.q = [] →
    Called entry u p t h → Fill.CursorStable s u t →
    ¬ More.available u (selected t h)
  onFound : ∀ w n h s u x ids y ys, state w n h s → h.q ≠ [] →
    Bucket s t x ids h pick → Fill.firstMatch s t x ids = some (y,ys) →
    Returned entry u (packFill pick (true,h)) → Fill.CursorStable s u t →
    u.getMem (rowAddr t 8) = word (headId ys) →
    ∃ r, final w (true,h) u r ∧ 23*(ids.length-ys.length)+21+r ≤ bound w n h
  onZero : ∀ w h s u, state w 0 h s → h.q = [] →
    Returned entry u 0 → Fill.CursorStable s u t → u.getMem (rowAddr t 8) = word 0 →
    ∃ w' r, final w' (false,h) u r ∧ 23*scanBound w 0 h+32+r ≤ bound w 0 h
  onReject : ∀ w n h a s u d, reply w n h (none,a) s d →
    Delivery entry s p t 0 h (none,a) → Returned entry u 0 → u.mem = s.mem →
    ∃ r, final w (false,reject h a) u r ∧ 14+r ≤ d
  onAppend : ∀ w n h x a s u id d, reply w n h (some x,a) s d →
    Delivery entry s p t id h (some x,a) →
    u.pc = Fill.loopPC (nextHead s t id h) →
    u.getReg .x13 = word (nextHead s t id h) → Fill.Control u p t →
    Fill.paused s u → u.mem = (enqueueChild s t id h).mem →
    state w n (accept b h x a) u ∧ 50+bound w n (accept b h x a) ≤ d

def NativeMeasured.driver {World : Type} {entry : MachineState} {p : Word}
    {t b : ℕ} {pick : Pick} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeMeasured World entry p t b pick nl nr) : RelativeDriver World b nl nr where
  loop := D.state
  call w n h u d := ∃ s, D.state w (n+1) h s ∧ h.q = [] ∧ Called entry u p t h ∧
    Fill.CursorStable s u t ∧ D.bound w (n+1) h ≤ d+23*D.scanBound w (n+1) h+7
  reply w n h a u r := D.reply w n h a u r ∧ ∃ id, Delivery entry u p t id h a
  finish w a u r := D.final w a u r ∧ Returned entry u (packFill pick a) ∧ PairBound (packFill pick a)
  bound := D.bound
  found := by
    intro w n h s hs he
    have hv := D.view w n h s hs
    obtain ⟨x,ids,hb,hlen⟩ := hv.bucket
    obtain ⟨u,k,hk,hkb,hret,hm,y,ys,hfirst,hcur⟩ := found_measured hv.frame (by have := D.tree; omega) hb he
    rw [Fill.visited_some hfirst] at hkb
    obtain ⟨r,hf,hd⟩ := D.onFound w n h s u x ids y ys hs he hb hfirst hret hm hcur
    exact ⟨u,k,r,hk,by omega,hf,hret,pack_bound hb true⟩
  exhausted := by
    intro w h s hs he
    have hv := D.view w 0 h s hs
    obtain ⟨x,ids,hb,hlen⟩ := hv.bucket
    obtain ⟨u,k,hk,hkb,hret,hm,hcur⟩ := fuel_zero_cursor hv.frame D.tree hb he hv.balance hv.countBound hv.count
      (fun v hc hm => D.noChild w h s v hs he hc hm)
    obtain ⟨w',r,hf,hd⟩ := D.onZero w h s u hs he hret hm hcur
    exact ⟨u,w',k,r,hk,by omega,hf,hret,pair_zero⟩
  dispatch := by
    intro w n h s hs he
    have hv := D.view w (n+1) h s hs
    obtain ⟨x,ids,hb,hlen⟩ := hv.bucket
    obtain ⟨u,k,hk,hkb,hcall,hm⟩ := Queue.dispatch hv.frame (by have := D.tree;omega)
      hb he hv.balance hv.countBound hv.count
    have hd := D.dispatchEnough w n h s hs he
    exact ⟨u,k,hk,by omega,s,hs,he,hcall,hm,by omega⟩
  child := by
    rintro w n h u d ⟨s,hs,he,hcall,hm,hd⟩
    exact D.child w n h s u d hs he hcall hm hd
  rejected := by
    rintro w n h s a d ⟨hreply,id,hd⟩
    have hz : id = 0 := hd.zero.mpr rfl
    subst id
    obtain ⟨u,hu,hret,hm⟩ := reject_return hd.frame hd.pc hd.reg
    obtain ⟨r,hf,hc⟩ := D.onReject w n h a s u d hreply hd hret hm
    exact ⟨u,14,r,hu,hc,hf,hret,pair_zero⟩
  appended := by
    rintro w n h s a x d ⟨hreply,id,hd⟩
    have hn : id ≠ 0 := by intro h; have := hd.zero.mp h; cases this
    have ht := D.tree
    have hc : selected t h < 1024 := by unfold selected; split <;> omega
    have ho : opposite t h < 1024 := by unfold opposite; split <;> omega
    obtain ⟨u,k,hk,hkb,hpc,hpos,hctl,hm,hpause⟩ :=
      accept_return hd.frame.control hd.pc (by omega) hc ho hd.side (select_opposite (by omega))
        hd.reg hd.limit hn (hd.own hn) (hd.other hn) (hd.tail hn) (hd.next hn)
    obtain ⟨hf,hbudget⟩ := D.onAppend w n h x a s u id d hreply hd hpc hpos hctl hpause hm
    exact ⟨u,k,hk,by omega,hf⟩

theorem native_measured {World : Type} {entry s : MachineState} {p : Word}
    {t b n : ℕ} {h : Half} {pick : Pick} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeMeasured World entry p t b pick nl nr) {w : World} (hs : D.state w n h s) :
    Reserves keygenImage s (fillM b nl nr n h) (D.bound w n h)
      (fun u a r => ∃ w', D.final w' a u r ∧ Returned entry u (packFill pick a) ∧
        PairBound (packFill pick a)) := run_relative D.driver hs

/-- Comparisons remaining in one join, including the unvisited part
of its current bucket. A newly delivered item adds at most the
opposite prefix length of candidates. -/
def comparisonReserve (lcap rcap left right pending : ℕ) :=
  23 * (lcap*rcap - left*right + pending)

theorem comparison_reserve_initial (lcap rcap : ℕ) :
    comparisonReserve lcap rcap 0 0 0 = 23*(lcap*rcap) := by
  simp [comparisonReserve]

theorem comparison_reserve_scan {lcap rcap left right old tail : ℕ} (ht : tail ≤ old) :
    23*(old-tail) + comparisonReserve lcap rcap left right tail =
      comparisonReserve lcap rcap left right old := by
  unfold comparisonReserve
  omega

theorem comparison_reserve_left {lcap rcap left right width : ℕ}
    (hl : left < lcap) (hr : right ≤ rcap) (hw : width ≤ right) :
    comparisonReserve lcap rcap (left+1) right width ≤ comparisonReserve lcap rcap left right 0 := by
  have hm := Nat.mul_le_mul (show left+1 ≤ lcap by omega) hr
  simp only [comparisonReserve,Nat.add_mul,one_mul,Nat.add_zero] at *
  omega

theorem comparison_reserve_right {lcap rcap left right width : ℕ}
    (hl : left ≤ lcap) (hr : right < rcap) (hw : width ≤ left) :
    comparisonReserve lcap rcap left (right+1) width ≤ comparisonReserve lcap rcap left right 0 := by
  have hm := Nat.mul_le_mul hl (show right+1 ≤ rcap by omega)
  simp only [comparisonReserve,Nat.mul_add,Nat.mul_one,Nat.add_zero] at *
  omega

theorem found_residual {s : MachineState} {t off y lcap rcap : ℕ} {ids ys : List ℕ} {h : Half} {extra : ℕ}
    (hm : Fill.firstMatch s t off ids = some (y,ys))
    (hfee : 21 ≤ extra) :
    23*Fill.visited s t off ids+21 +
      (comparisonReserve lcap rcap h.xs.length h.ys.length ys.length+(extra-21)) ≤
    comparisonReserve lcap rcap h.xs.length h.ys.length ids.length+extra := by
  have htail : ys.length ≤ ids.length := by
    have hh := Fill.remaining_le s t off ids
    simpa [hm,Fill.remainingCount] using hh
  have hsplit := comparison_reserve_scan (lcap:=lcap) (rcap:=rcap)
    (left:=h.xs.length) (right:=h.ys.length) htail
  rw [Fill.visited_some hm]
  omega

theorem stalled_residual {s : MachineState} {t off lcap rcap : ℕ} {ids : List ℕ} {h : Half} {extra : ℕ}
    (hm : Fill.firstMatch s t off ids = none)
    (hfee : 32 ≤ extra) :
    23*Fill.visited s t off ids+32 +
      (comparisonReserve lcap rcap h.xs.length h.ys.length 0+(extra-32)) ≤
    comparisonReserve lcap rcap h.xs.length h.ys.length ids.length+extra := by
  have hsplit := comparison_reserve_scan (lcap:=lcap) (rcap:=rcap)
    (left:=h.xs.length) (right:=h.ys.length) (show 0 ≤ ids.length from Nat.zero_le _)
  rw [Fill.visited_none hm]
  omega

/-- The globally measured reserve credits only evaluations and scans that
remain available. Ordinary call overhead and the fallback reserve stay
available as separate additive terms. -/
structure Residual where
  comparisons : ℕ
  seen : ℕ
  map : ℕ
  ordinary : ℕ
  fallback : ℕ

def Residual.total (r : Residual) :=
  r.comparisons+r.seen+r.map+r.ordinary+r.fallback

def Residual.ofProfile (profile : Budget.Profile) (rootPairs : ℕ) : Residual :=
  ⟨Budget.scanBudget profile rootPairs,Budget.seenBudget profile,Budget.mapBudget profile,
    8000*profile.values,0⟩

theorem Residual.ofProfile_total (profile : Budget.Profile) (rootPairs : ℕ) :
    (Residual.ofProfile profile rootPairs).total = Budget.total profile rootPairs := by
  simp only [Residual.ofProfile,Residual.total,Budget.total,Nat.add_zero]
  omega

theorem Residual.spend {r r' : Residual} {a b c d e : ℕ}
    (ha : a+r'.comparisons ≤ r.comparisons) (hb : b+r'.seen ≤ r.seen)
    (hc : c+r'.map ≤ r.map) (hd : d+r'.ordinary ≤ r.ordinary)
    (he : e+r'.fallback ≤ r.fallback) :
    a+b+c+d+e+r'.total ≤ r.total := by
  unfold Residual.total
  omega

theorem spent_seen_next (total localCount future allocation : ℕ)
    (h : Budget.seenSpent (total+1) (localCount+1) future ≤ allocation) :
    Budget.seenCharge total localCount future +
      (allocation - Budget.seenSpent (total+1) (localCount+1) future) =
    allocation - Budget.seenSpent total localCount future := by
  rw [Budget.seen_next] at *
  omega

theorem spent_map_next (usedPrefix count allocation : ℕ)
    (h : Budget.pairsSpent usedPrefix (count+1) ≤ allocation) :
    Budget.localLimit usedPrefix count +
      (allocation - Budget.pairsSpent usedPrefix (count+1)) =
    allocation - Budget.pairsSpent usedPrefix count := by
  rw [Budget.pairs_next] at *
  omega


/-- Enter fill from more, using the measured scan rather than charging
the unvisited suffix. The postcondition keeps the insertion or failure
reserve actually left by the recursive calls. -/
theorem fill_measured_for_more {W : Type} {s entry : MachineState} {p : Word}
    {t b n d cur : ℕ} {h : Half} {pick : Pick}
    {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeMeasured W entry (fillStack p) t b pick nl nr) {w : W}
    {F : MachineState → Bool × Half → ℕ → Prop}
    (he : More.FillEntry s entry p t) (hr : room p 4) (ha : 1361160 ≤ p.toNat)
    (hc : entry.getMem (rowAddr t 8) = word cur) (hb : cur < 160000)
    (boot : ∀ u, Entered entry u (fillStack p) t cur → D.state w n h u)
    (tail : ∀ u a w' r, D.final w' a u r →
      KeepsAbove (p.toNat+8) entry u ∧ F u a r ∧
      (if firstId (packFill pick a) = 0 then 8 else 24) ≤ r)
    (fee : 33 + D.bound w n h ≤ d) :
    Reserves keygenImage entry (fillM b nl nr n h) d
      (fun v a r => More.FillReturn entry v p (packFill pick a) ∧ F v a r ∧
        (if firstId (packFill pick a) = 0 then 8 else 24) ≤ r) := by
  obtain ⟨u,hs,hf,hpc,hhead,hm⟩ := setup_from_more he (by have := D.tree;omega) hr ha hc
  obtain ⟨v,k,hv,hk,hentry⟩ := enter_dispatch hf hpc hhead hb hm
  have hc := Reserves.prefix_steps (e:=33) (hs.trans hv)
    (native_measured D (boot v hentry)) (by omega) (by omega)
  refine hc.spend fee ?_
  rintro u a r ⟨w',hworld,hreturn,hbounded⟩
  obtain ⟨hsaved,hf,hallow⟩ := tail u a w' r hworld
  exact ⟨r,⟨returned_to_more hr he.link hreturn hbounded hsaved,hf,hallow⟩,by omega⟩

structure MeasuredJoinFill (entry : MachineState) (p : Word) (a : Init.Args) (j : Insert.Join)
    (lo d : ℕ) (xs : List Leaf) (pick : Pick) (F : Insert.FillEffect) where
  W : Type
  w : W
  cur : ℕ
  driver : NativeMeasured W entry (fillStack p) a.t j.b pick
    (nextM (ctx xs) j.tl (a.k-1) (2*a.i)) (nextM (ctx xs) j.tr (a.k-1) (2*a.i+1))
  cursor : entry.getMem (rowAddr a.t 8) = word cur
  bound : cur < 160000
  boot : ∀ u, Entered entry u (fillStack p) a.t cur →
    driver.state w (j.tl.cap+j.tr.cap) j.h u
  tail : ∀ u z w' r, driver.final w' z u r →
    KeepsAbove (p.toNat+8) entry u ∧ Insert.Primed a j lo pick F u z r
  fits : 33+driver.bound w (j.tl.cap+j.tr.cap) j.h ≤ d

theorem measured_fill_spec {s : MachineState} {p : Word} {a : Init.Args} {j : Insert.Join}
    {lo d : ℕ} {xs : List Leaf} {pick : Pick} {F : Insert.FillEffect}
    (hp : ChildStack p)
    (plan : j.es.length < j.n → ∀ u, More.FillEntry s u (cell (insertStack p) 20) a.t →
      Nonempty (MeasuredJoinFill u (cell (insertStack p) 20) a j lo (d-19) xs pick F)) :
    Insert.FillSpec s (insertStack p) a j lo d xs pick F := by
  intro he u hu
  obtain ⟨P⟩ := plan he u hu
  have hlo : 1361160 ≤ (cell (insertStack p) 20).toNat := by
    rw [cell_nat hp.insert le_rfl]
    have := hp.low
    omega
  have hres := fill_measured_for_more P.driver hu hp.more hlo P.cursor P.bound P.boot
    (F:=Insert.Primed a j lo pick F) (fun v z w' r h => by
      obtain ⟨hm,hp⟩ := P.tail v z w' r h
      exact ⟨hm,hp,primed_fee hp⟩) P.fits
  refine hres.spend le_rfl ?_
  rintro u z r ⟨hret,hp,_⟩
  exact ⟨r,⟨hret,hp⟩,le_rfl⟩

private theorem root_program (xs : List Leaf) :
    fillM 19 (nextM (ctx xs) (subTree 0) 8 0) (nextM (ctx xs) (subTree 1) 8 1)
      rootFuel rootHalf = lazyTop xs := rfl

attribute [local irreducible] fillM lazyTop

private theorem root_status (xs : List Leaf) :
    PathInv (fun a => a.1 = !a.2.q.isEmpty) (lazyTop xs) := by
  rw [← root_program]
  exact fill_status 19 rootFuel (nextM (ctx xs) (subTree 0) 8 0)
    (nextM (ctx xs) (subTree 1) 8 1) rootHalf

structure MeasuredRootPlan (R : Search.Reserve) (budget : ℕ) (s : MachineState) (xs : List Leaf) where
  W : Type
  pick : Pick
  w : W
  driver : NativeMeasured W s rootFrame 1 19 pick
    (nextM (ctx xs) (subTree 0) 8 0) (nextM (ctx xs) (subTree 1) 8 1)
  boot : ∀ u, Entered s u rootFrame 1 0 → driver.state w rootFuel rootHalf u
  fits : 33 + driver.bound w rootFuel rootHalf ≤ budget
  tail : ∀ u a w' d, driver.final w' a u d → KeepsAbove 16776704 s u ∧
    (match a.2.q with
      | p :: _ => PairValues u (packFill pick a) p
      | [] => R u xs a.2 d)

theorem measured_root {R : Search.Reserve} {budget : ℕ} {s : MachineState} {xs : List Leaf}
    (P : MeasuredRootPlan R budget s xs) (hs : FillStart s) (hi : Init.Ready s xs) :
    Reserves keygenImage s (lazyTop xs) (21+budget) (Remaining R xs) := by
  obtain ⟨u,hu,hf,hpc,hhead,hm⟩ := setup_root hs hi
  obtain ⟨v,k,hv,hk,he⟩ := enter_dispatch hf hpc hhead (by decide) hm
  have hcore := native_measured P.driver (P.boot v he)
  have hrun := Reserves.prefix_steps (e:=33) (hu.trans hv) hcore (by omega) (by omega)
  rw [root_program] at hrun
  have hv := SimRun.inv (image:=keygenImage) (ideal:=lazyTop xs) hrun (root_status xs)
  have hfits := P.fits
  refine SimRun.conseq (image:=keygenImage) (ideal:=lazyTop xs) hv (by omega) ?_
  rintro u a c ⟨⟨d,⟨w',hf,hret,hb⟩,hs',hc⟩,hstat⟩ _
  obtain ⟨hm,hvalues⟩ := P.tail u a w' d hf
  exact ⟨21+d,returned_to_root hs hret hb hm hstat hvalues,by omega,by omega⟩

theorem shared_lazy_measured {R : Search.Reserve} {budget : ℕ}
    (solve : ∀ s xs, FillStart s → Init.Ready s xs → Nonempty (MeasuredRootPlan R budget s xs)) :
    SharedLazy R budget := by
  intro s xs hs hi
  obtain ⟨P⟩ := solve s xs hs hi
  exact measured_root P hs hi


/-- The tip result distinguishes capacity exhaustion from publication.
A duplicate still publishes the record and consumes the publication
reserve before the zero sentinel is returned. -/
def TipTransition (s u : MachineState) (a : Init.Args) (vs : List Node)
    (lo fee budget : ℕ) (z : Option VT × St) (r : ℕ) : Prop :=
  if vs.length < 12 then
    ∃ x, Publication s u a.t (lo+vs.length) x ∧
      z = Insert.tipOut vs (.inserted none x) ∧ r = budget-(fee+323)
  else u.mem = s.mem ∧ r = budget-11 ∧ z = (none,.tip vs)

theorem tip_transition {s u : MachineState} {p : Word} {a : Init.Args} {vs : List Node}
    {lo fee budget r : ℕ} {z : Option VT × St}
    (hp : ChildStack p) (ht : a.t < 1024) (hi : lo+vs.length < 160000)
    (h : Insert.TipEffect s (insertStack p) a vs lo fee budget u z r) :
    TipTransition s u a vs lo fee budget z r := by
  unfold TipTransition
  by_cases he : vs.length < 12
  · rw [if_pos he]
    exact tip_publication hp ht hi h he
  · rw [if_neg he]
    simpa only [if_neg he] using h.2

def localSeenFee (whole : Tr) (root : Init.Args) (counts : ℕ → ℕ) (lo n : ℕ) : ℕ :=
  let pool := recordPool whole root (fun r => counts r.tree)
  Budget.seenCharge pool.length
    (pool.filter (fun i => decide (lo ≤ i ∧ i < lo+n))).length
    (pool.filter (fun i => decide (lo+n ≤ i))).length

/-- Keep the native return register in the recursive postcondition, so
selection can recover the exact chronological record rather than only
knowing that some nonzero ID was returned. -/
def withExactReturn (M : RecursiveState) : RecursiveState where
  W := M.W
  pre := M.pre
  post tr a w w' st s z u d := M.post tr a w w' st s z u d ∧
    u.getReg .x10 = word (returnedId z (Init.base tr a+(Replay.seen st).length))

/-- The tip invocation is reconstructed from the actual row, the indexed
history, and the exact allocation ranges. Only the caller's storage effect
and its reserve inequality are left to the recursive world. -/
def tip_invocation {M : RecursiveState} {xs : List Leaf} {s : MachineState} {p : Word}
    {a root : Init.Args} {whole : Tr} {w : M.W} {st : St} {vs : List Node}
    {d t : ℕ} {h : Half} {marks : TableMarks} {counts : ℕ → ℕ}
    (hp : ChildStack p)
    (hstate : st = .tip vs) (ha : Init.layout (.tip 12) a = true)
    (hin : SubtreeAt whole root (.tip 12) a) (hh : Insert.Horizontal a)
    (hr : NodeRows s (.tip 12) a vs.length) (hkeys : KeyEnvironment s xs)
    (htables : Tables s (recordOwner whole root) marks)
    (hused : marks.seen = RecordsUsed whole root (fun r => counts r.tree))
    (hpair : ∀ i, marks.pairs i → marks.seen i)
    (hcounts : counts a.t = vs.length) (hcapacity : vs.length < 24)
    (hv : RecordPrefix s (Init.base (.tip 12) a) vs)
    (hu : ∀ i, Init.base (.tip 12) a ≤ i → i < Init.base (.tip 12) a+vs.length →
      marks.seen i ∧ recordOwner whole root i = a.t)
    (hi : Init.base (.tip 12) a+vs.length < 160000)
    (hentry : 11 ≤ d)
    (hbudget : vs.length < 12 → localSeenFee whole root counts (Init.base (.tip 12) a) vs.length+323 ≤ d)
    (hfinish : ∀ u z r, TipTransition s u a vs (Init.base (.tip 12) a)
        (localSeenFee whole root counts (Init.base (.tip 12) a) vs.length) d z r →
      Insert.TipEffect s (insertStack p) a vs (Init.base (.tip 12) a)
        (localSeenFee whole root counts (Init.base (.tip 12) a) vs.length) d u z r →
      u.getReg .x10 = word (returnedId z (Init.base (.tip 12) a+vs.length)) →
      (∃ w', M.post (.tip 12) a w w' st s z u r) ∧
        (z.1.isSome → BucketAccess u t (Init.base (.tip 12) a+vs.length) h)) :
    TipInvocation M xs (recordOwner whole root) s p a w st d t h marks := by
  let lo := Init.base (.tip 12) a
  let fee := localSeenFee whole root counts lo vs.length
  obtain ⟨hok,ht,_,hne⟩ := Init.layout_tip.mp ha
  have hlo : 0 < lo := by
    have hid := (Init.ok_iff.mp hok).2.2.2.2.2.2.1
    unfold lo Init.base Init.before
    rw [if_neg hne]
    omega
  have hrange : ownRange (.tip 12) a ∈ recordRanges whole root := hin.ranges (own_range_mem hne)
  have hbase : (ownRange (.tip 12) a).first = lo := (if_neg hne).symm
  have ⟨howner,hfresh⟩ := hin.next_record (count:=counts) hne (by simpa [hcounts,Tr.cap] using hcapacity)
  rw [hcounts] at howner
  rw [hcounts,← hused] at hfresh
  have hduplicates : Insert.Buckets s a.t lo (lo+vs.length) fee := by
    have hs := htables.seen
    rw [hused] at hs
    exact hs.duplicates_for_ranges (by omega)
  refine ⟨vs,lo,fee,hstate,TipMemory.of_rows ha hh hr hkeys htables.seen hv hu hi hduplicates,
    hlo,hentry,hbudget,howner,hfresh,(fun h => hfresh (hpair _ h)),?_⟩
  intro u z r he
  exact hfinish u z r (tip_transition hp (Init.Args.tree hok) hi he) he he.1.val


theorem pack_zero_of_status {pick : Pick} {z : Bool × Half}
    (hs : z.1 = !z.2.q.isEmpty) :
    firstId (packFill pick z) = 0 ↔ z.2.q = [] := by
  rcases z with ⟨ok,h⟩
  cases he : h.q with
  | nil =>
    have ho : ok = false := by simpa [he] using hs
    subst ok
    simp [packFill,firstId]
  | cons hd tl =>
    have ho : ok = true := by simpa [he] using hs
    subst ok
    rw [packFill,he]
    change firstId (packedHead pick h hd) = 0 ↔ hd :: tl = []
    simp [packed_head_nonzero]

/-- The residual of a stalled join is the fill reserve after exactly the
eight-cycle failure continuation. Exhaustion at the capacity check instead
uses the eleven-cycle child path, without entering fill. -/
theorem stalled_join {s u : MachineState} {p : Word} {a : Init.Args} {j : Insert.Join}
    {lo budget r : ℕ} {pick : Pick} {F : Insert.FillEffect} {z : Option VT × St}
    (h : Insert.JoinEffect s p a j lo budget pick F u z r)
    (hs : ∀ s b d, F s b d → b.1 = !b.2.q.isEmpty) :
    (¬ j.es.length < j.n ∧ u.mem = s.mem ∧ r = budget-11 ∧ z = (none,Insert.joined j.es j.h)) ∨
    (∃ v b, F v b (8+r) ∧ b.2.q = [] ∧ u.mem = v.mem ∧ z = (none,Insert.joined j.es b.2)) ∨
    (∃ w b x, Insert.JoinContinuation p a j lo pick F (some b) w x r ∧
      u.mem = w.mem ∧ z = Insert.joinOut j (.inserted (some b) x)) := by
  by_cases he : j.es.length < j.n
  · rcases if_pos he ▸ h.2 with ⟨v,b,hF,hzero,hmem,heq⟩ | h'
    · exact Or.inr (Or.inl ⟨v,b,hF,(pack_zero_of_status (hs v b _ hF)).mp hzero,hmem,heq⟩)
    · exact Or.inr (Or.inr h')
  · exact Or.inl ⟨he,by simpa only [if_neg he] using h.2⟩

/-- Use exactly the remaining reserve on either resume branch.
The memory transfer applies to the residual's storage predicate after
the wrapper has restored its caller registers. -/
theorem stalled_handoff {s u : MachineState} {p : Word} {a : Init.Args} {j : Insert.Join}
    {lo budget r : ℕ} {pick : Pick} {F : Insert.FillEffect} {z : Option VT × St}
    {R : MachineState → Half → ℕ → Prop}
    (h : Insert.JoinEffect s p a j lo budget pick F u z r)
    (hmove : ∀ v u, u.mem = v.mem → ∀ b d, R v b d → R u b d)
    (hfull : ¬ j.es.length < j.n → R s j.h (budget-11))
    (hstop : ∀ v b d, F v b d → firstId (packFill pick b) = 0 → R v b.2 (d-8)) :
    (∃ b, z = (none,Insert.joined j.es b) ∧ R u b r) ∨
    (∃ w b x, Insert.JoinContinuation p a j lo pick F (some b) w x r ∧
      u.mem = w.mem ∧ z = Insert.joinOut j (.inserted (some b) x)) := by
  by_cases he : j.es.length < j.n
  · rcases if_pos he ▸ h.2 with ⟨v,b,hF,hzero,hm,hout⟩ | h'
    · have hr : 8+r-8 = r := by omega
      exact Or.inl ⟨b.2,hout,hmove v u hm _ r (hr ▸ hstop v b (8+r) hF hzero)⟩
    · exact Or.inr h'
  · obtain ⟨hm,hr,hz⟩ := if_neg he ▸ h.2
    exact Or.inl ⟨j.h,hz,hmove s u hm _ r (hr.symm ▸ hfull he)⟩


structure LoopData (W : Type) where
  world : W
  off : ℕ
  ids : List ℕ
  remaining : ℕ

def LoopData.budget {W : Type} (w : LoopData W) (lcap rcap : ℕ) (h : Half) :=
  comparisonReserve lcap rcap h.xs.length h.ys.length w.ids.length+w.remaining

structure PhysicalLoop {W : Type} (entry s : MachineState) (p : Word)
    (t lcap rcap : ℕ) (h : Half) (pick : Pick) (w : LoopData W) : Prop where
  frame : Frame entry s p t
  pc : s.pc = Fill.loopPC (headId w.ids) ∨ w.ids = [] ∧ s.pc = 0x214c
  pos : s.getReg .x13 = word (headId w.ids)
  memory : CursorMemory s t w.off w.ids h pick
  balance : Balanced h
  countBound : h.xs.length+h.ys.length < 2^64
  left : h.xs.length ≤ lcap
  right : h.ys.length ≤ rcap
  overhead : 32 ≤ w.remaining

theorem PhysicalLoop.view {W : Type} {entry s : MachineState} {p : Word}
    {t lcap rcap : ℕ} {h : Half} {pick : Pick} {w : LoopData W}
    (hv : PhysicalLoop entry s p t lcap rcap h pick w) :
    View entry s p t w.ids.length h pick :=
  ⟨hv.frame,hv.balance,hv.countBound,hv.memory.count,w.off,w.ids,
    ⟨hv.pc,hv.pos,hv.memory.cursor,hv.memory.offWord,hv.memory.bound,hv.memory.active,
      hv.memory.links,hv.memory.queue⟩,le_rfl⟩

private theorem cursor_unique {s : MachineState} {t i : ℕ} {ids ys : List ℕ} {h : Half} {pick : Pick}
    {off : ℕ} (b : Bucket s t i ids h pick) (c : CursorMemory s t off ys h pick) :
    ids = ys ∧ i = off := by
  have hc := b.cursor.symm.trans c.cursor
  have ho := b.off.symm.trans c.offWord
  have h₁ := head_bounded b.links
  have h₂ := head_bounded c.links
  rw [word,word,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hc
  have h₃ := b.limit
  have h₄ := c.bound
  rw [word,word,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at ho
  exact ⟨Insert.chains_unique b.links c.links (congrArg (BitVec.ofNat 32) hc),ho⟩

/-- The cursor supplies its own amortized reserve. Each successful match
pays for the part of the bucket visited, and an append creates no more
pending comparisons than a newly exposed row of the child product. -/
structure LoopPolicy (W : Type) (entry : MachineState) (p : Word) (t b lcap rcap lo ro : ℕ)
    (nl nr : St → OracleComp HashSpec (Option VT × St)) where
  tree : t < 512
  state : LoopData W → ℕ → Half → MachineState → Prop
  reply : LoopData W → ℕ → Half → (Option VT × St) → MachineState → ℕ → Prop
  final : LoopData W → (Bool × Half) → MachineState → ℕ → Prop
  physical : ∀ w n h s, state w n h s →
    PhysicalLoop entry s p t lcap rcap h (contiguousPick lo ro) w
  child : ∀ w n h s u d, state w (n+1) h s → h.q = [] →
    Called entry u p t h → Fill.CursorStable s u t →
    comparisonReserve lcap rcap h.xs.length h.ys.length 0+(w.remaining-7) ≤ d →
    Reserves keygenImage u (request nl nr h) d
      (fun v a r => ∃ w', reply w' n h a v r ∧ ∃ id, Delivery entry v p t id h a)
  noChild : ∀ w h s u, state w 0 h s → h.q = [] →
    Called entry u p t h → Fill.CursorStable s u t → ¬ More.available u (selected t h)
  found : ∀ w n h s u y ys hd tl, state w n h s → h.q = hd :: tl →
    Fill.firstMatch s t w.off w.ids = some (y,ys) →
    Returned entry u (packFill (contiguousPick lo ro) (true,h)) →
    Fill.CursorStable s u t →
    CursorMemory u t w.off ys {h with q := tl} (contiguousPick lo ro) →
    final w (true,h) u
      (comparisonReserve lcap rcap h.xs.length h.ys.length ys.length+(w.remaining-21))
  zero : ∀ w h s u, state w 0 h s → h.q = [] →
    Returned entry u 0 → Fill.CursorStable s u t →
    CursorMemory u t w.off [] h (contiguousPick lo ro) →
    final w (false,h) u (comparisonReserve lcap rcap h.xs.length h.ys.length 0+(w.remaining-32))
  rejected : ∀ w n h a s u d, reply w n h (none,a) s d →
    Delivery entry s p t 0 h (none,a) → Returned entry u 0 → u.mem = s.mem →
    14 ≤ d ∧ final w (false,reject h a) u (d-14)
  appended : ∀ w n h x a s u id d, reply w n h (some x,a) s d →
    Delivery entry s p t id h (some x,a) →
    u.pc = Fill.loopPC (nextHead s t id h) →
    u.getReg .x13 = word (nextHead s t id h) → Fill.Control u p t →
    Fill.paused s u → u.mem = (enqueueChild s t id h).mem →
    state w n (accept b h x a) u ∧
      w.ids.length ≤ (if h.xs.length = h.ys.length then h.ys.length else h.xs.length) ∧
      50+comparisonReserve lcap rcap h.xs.length h.ys.length 0+w.remaining ≤ d

def LoopPolicy.driver {W : Type} {entry : MachineState} {p : Word}
    {t b lcap rcap lo ro : ℕ} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : LoopPolicy W entry p t b lcap rcap lo ro nl nr) :
    NativeMeasured (LoopData W) entry p t b (contiguousPick lo ro) nl nr where
  tree := D.tree
  state := D.state
  reply := D.reply
  final := D.final
  bound w _ h := w.budget lcap rcap h
  scanBound w _ _ := w.ids.length
  view := fun w n h s hs => (D.physical w n h s hs).view
  dispatchEnough := by
    intro w n h s hs _
    have hv := (D.physical w (n+1) h s hs).overhead
    unfold LoopData.budget comparisonReserve
    omega
  child := by
    intro w n h s u d hs he hc hm hd
    have hv := (D.physical w (n+1) h s hs).overhead
    refine D.child w n h s u d hs he hc hm ?_
    unfold LoopData.budget at hd
    unfold comparisonReserve at hd ⊢
    omega
  noChild := D.noChild
  onFound := by
    intro w n h s u x ids y ys hs he hb hf hret hm hcur
    have hv := D.physical w n h s hs
    obtain ⟨rfl,rfl⟩ := cursor_unique hb hv.memory
    cases hq : h.q with
    | nil => exact absurd hq he
    | cons hd tl =>
      have ht : t < 1024 := by have := D.tree;omega
      have hmem := CursorMemory.found_tail ht hb hv.memory.count hq hf hm hcur
      have hfin := D.found w n h s u y ys hd tl hs hq hf hret hm hmem
      have hfee := found_residual (lcap:=lcap) (rcap:=rcap) (h:=h) hf
        (show 21 ≤ w.remaining by have := hv.overhead;omega)
      rw [Fill.visited_some hf] at hfee
      exact ⟨_,hfin,hfee⟩
  onZero := by
    intro w h s u hs he hu hm hcur
    have hv := D.physical w 0 h s hs
    have ht : t < 1024 := by have := D.tree;omega
    have hzero := D.zero w h s u hs he hu hm (cursor_stopped hv.memory ht he hm hcur)
    refine ⟨w,_,hzero,?_⟩
    unfold LoopData.budget comparisonReserve
    have := hv.overhead
    omega
  onReject := by
    intro w n h a s u d hs hd hret hm
    obtain ⟨hle,hf⟩ := D.rejected w n h a s u d hs hd hret hm
    exact ⟨_,hf,by omega⟩
  onAppend := by
    intro w n h x a s u id d hrep hd hpc hpos hctl hpause hm
    obtain ⟨hs,hw,hb⟩ := D.appended w n h x a s u id d hrep hd hpc hpos hctl hpause hm
    have hv := D.physical w n (accept b h x a) u hs
    refine ⟨hs,?_⟩
    unfold LoopData.budget
    by_cases he : h.xs.length = h.ys.length
    · have hl := hv.left
      have hr := hv.right
      simp only [Queue.accept,if_pos he,List.length_append,List.length_singleton] at hl hr ⊢
      have hc := comparison_reserve_left (lcap:=lcap) (rcap:=rcap) (left:=h.xs.length)
        (right:=h.ys.length) (width:=w.ids.length) (by omega) hr (by simpa only [if_pos he] using hw)
      omega
    · have hl := hv.left
      have hr := hv.right
      simp only [Queue.accept,if_neg he,List.length_append,List.length_singleton] at hl hr ⊢
      have hc := comparison_reserve_right (lcap:=lcap) (rcap:=rcap) (left:=h.xs.length)
        (right:=h.ys.length) (width:=w.ids.length) hl (by omega) (by simpa only [if_neg he] using hw)
      omega


def MeasuredJoinFill.keep_outer {s entry : MachineState} {p : Word}
    {a : Init.Args} {j : Insert.Join} {lo d : ℕ} {xs : List Leaf} {pick : Pick} {F : Insert.FillEffect}
    (hp : ChildStack p) (he : More.FillEntry s entry (cell (insertStack p) 20) a.t)
    (P : MeasuredJoinFill entry (cell (insertStack p) 20) a j lo d xs pick F) :
    MeasuredJoinFill entry (cell (insertStack p) 20) a j lo d xs pick
      (fun u z r => F u z r ∧ KeepsAbove p.toNat s u) := by
  refine ⟨P.W,P.w,P.cur,P.driver,P.cursor,P.bound,P.boot,?_,P.fits⟩
  intro u z w' r hw
  obtain ⟨hu,hprimed⟩ := P.tail u z w' r hw
  have hs := congrArg BitVec.toNat hp.outside
  rw [cell_nat hp.more le_rfl] at hs
  have hsave : KeepsAbove p.toNat s entry := fun q hq => he.mem q (Or.inr (by omega))
  exact ⟨hu,⟨hprimed.1,hsave.trans (hu.raise (by omega))⟩,hprimed.2⟩

/-- The join child uses the measured fill plan. The actual leftover reserve
passes to its continuation after either publication or the failure return. -/
theorem measured_join_child {entry s : MachineState} {p : Word} {t lo d : ℕ}
    {h : Half} {a : Init.Args} {j : Insert.Join} {xs : List Leaf} {pick : Pick} {F : Insert.FillEffect}
    {owner : ℕ → ℕ} {marks : TableMarks} {P : MachineState → Option VT × St → ℕ → Prop}
    (hm : JoinMemory s a j lo) (hc : Queue.Called entry s p t h)
    (ht : a.t = Queue.selected t h) (hp : ChildStack p) (htree : t < 512) (hlo : 0 < lo)
    (hd : 11 ≤ d) (he : j.es.length < j.n → 19 ≤ d)
    (plan : j.es.length < j.n → ∀ u, More.FillEntry s u (cell (insertStack p) 20) a.t →
      Nonempty (MeasuredJoinFill u (cell (insertStack p) 20) a j lo (d-19) xs pick F))
    (htables : World.Tables s owner marks) (ho : owner (lo+j.es.length) = a.t)
    (hnew : ¬ marks.seen (lo+j.es.length)) (hnew' : ¬ marks.pairs (lo+j.es.length))
    (hfill : ∀ v z r, F v z r → ∃ now, World.Tables v owner now ∧ TableFillDelta owner a.t marks now)
    (hout : ∀ u z r, Insert.JoinEffect s (insertStack p) a j lo d pick F u z r →
      P u z r ∧ (z.1.isSome → BucketAccess u t (lo+j.es.length) h)) :
    Reserves keygenImage s (nextM (ctx xs) j.tree a.k a.i (Insert.joined j.es j.h)) d
      (fun u z r => P u z r ∧ ∃ now,
        World.Tables u owner now ∧ TableDelta owner (Queue.selected t h) marks now ∧
          ∃ id, Delivery entry u p t id h z) := by
  have ha := Init.ok_iff.mp hm.ok
  have hb := Init.Args.tree hm.ok
  have hlim : 0 < lo+j.es.length ∧ lo+j.es.length < 160000 := ⟨by omega,hm.limit⟩
  let G : Insert.FillEffect := fun u z r => F u z r ∧ KeepsAbove p.toNat s u
  have hplan : j.es.length < j.n → ∀ u, More.FillEntry s u (cell (insertStack p) 20) a.t →
      Nonempty (MeasuredJoinFill u (cell (insertStack p) 20) a j lo (d-19) xs pick G) := by
    intro he u hu
    obtain ⟨J⟩ := plan he u hu
    exact ⟨J.keep_outer hp hu⟩
  refine (Insert.next_join (hm.call hc ht hp) hd he (measured_fill_spec hp hplan)).spend le_rfl ?_
  intro u z r heff
  have heffect := join_effect_weaken heff (fun _ _ _ h => h.1)
  obtain ⟨hP,haccess⟩ := hout u z r heffect
  have hkeep := join_keeps hp hm.limit heff (fun _ _ _ h => h.2)
  obtain ⟨ns,hseen,hds⟩ := htables.seen.join_return hp hb hlim ho heffect
    (fun v z r h => by
      obtain ⟨now,htables,hdelta⟩ := hfill v z r h
      exact ⟨now.seen,htables.seen,hdelta.seen.node,hdelta.seen.fresh (by omega) ho hnew⟩)
  obtain ⟨np,hpair,hdp⟩ := htables.pairs.join_return hp hb hlim ho (by omega) hnew' heffect
    (fun v z r h => by
      obtain ⟨now,htables,hdelta⟩ := hfill v z r h
      exact ⟨now.pairs,htables.pairs,hdelta.pairs⟩)
  exact ⟨r,⟨hP,⟨ns,np⟩,⟨hseen,hpair⟩,⟨ht ▸ hds,ht ▸ hdp⟩,_,
    delivery_of_next htree hc heffect.1 hkeep hlim haccess⟩,le_rfl⟩

structure MeasuredJoinInvocation (M : RecursiveState) (xs : List Leaf) (owner : ℕ → ℕ)
    (s : MachineState) (p : Word) (tr : Tr) (a : Init.Args) (w : M.W)
    (st : St) (d t : ℕ) (h : Half) (marks : TableMarks) where
  j : Insert.Join
  lo : ℕ
  pick : Pick
  F : Insert.FillEffect
  shape : j.tree = tr
  state : st = Insert.joined j.es j.h
  memory : JoinMemory s a j lo
  positive : 0 < lo
  room : 11 ≤ d
  budget : j.es.length < j.n → 19 ≤ d
  belongs : owner (lo+j.es.length) = a.t
  newSeen : ¬ marks.seen (lo+j.es.length)
  newPair : ¬ marks.pairs (lo+j.es.length)
  fill : j.es.length < j.n → ∀ u, More.FillEntry s u (cell (insertStack p) 20) a.t →
    Nonempty (MeasuredJoinFill u (cell (insertStack p) 20) a j lo (d-19) xs pick F)
  indexes : ∀ v z r, F v z r →
    ∃ now, World.Tables v owner now ∧ TableFillDelta owner a.t marks now
  finish : ∀ u z r, Insert.JoinEffect s (insertStack p) a j lo d pick F u z r →
    (∃ w', M.post tr a w w' st s z u r) ∧
      (z.1.isSome → BucketAccess u t (lo+j.es.length) h)

/-- Local join metadata and allocation obligations follow directly from
the checked layout and its runtime counts. The fill body carries the
remaining budget and the concrete effects for its recursive children. -/
def join_invocation {M : RecursiveState} {xs : List Leaf} {s : MachineState} {p : Word}
    {a root : Init.Args} {whole : Tr} {w : M.W} {st : St} {j : Insert.Join}
    {d t : ℕ} {h : Half} {marks : TableMarks} {counts : ℕ → ℕ} {pick : Pick} {F : Insert.FillEffect}
    (hstate : st = Insert.joined j.es j.h)
    (ha : Init.layout j.tree a = true) (hin : SubtreeAt whole root j.tree a)
    (ht : a.t ≠ 1) (hr : NodeRows s j.tree a j.es.length)
    (hused : marks.seen = RecordsUsed whole root (fun r => counts r.tree))
    (hpair : ∀ i, marks.pairs i → marks.seen i)
    (hcounts : counts a.t = j.es.length) (hcapacity : j.es.length < 2*j.n)
    (hcap : j.n < 160000) (hi : Init.base j.tree a+j.es.length < 160000)
    (hentry : 11 ≤ d) (hbudget : j.es.length < j.n → 19 ≤ d)
    (hfill : j.es.length < j.n → ∀ u, More.FillEntry s u (cell (insertStack p) 20) a.t →
      Nonempty (MeasuredJoinFill u (cell (insertStack p) 20) a j
        (Init.base j.tree a) (d-19) xs pick F))
    (hindexes : ∀ v z r, F v z r →
      ∃ now, World.Tables v (recordOwner whole root) now ∧ TableFillDelta (recordOwner whole root) a.t marks now)
    (hfinish : ∀ u z r, Insert.JoinEffect s (insertStack p) a j (Init.base j.tree a) d pick F u z r →
      (∃ w', M.post j.tree a w w' st s z u r) ∧
        (z.1.isSome → BucketAccess u t (Init.base j.tree a+j.es.length) h)) :
    MeasuredJoinInvocation M xs (recordOwner whole root) s p j.tree a w st d t h marks := by
  have hs : counts a.t < 2*j.tree.cap := by simpa only [hcounts,Insert.Join.tree,Tr.cap] using hcapacity
  obtain ⟨howner,hfresh⟩ := hin.next_record ht hs
  rw [hcounts] at howner
  rw [hcounts,← hused] at hfresh
  have hlo : 0 < Init.base j.tree a := by
    have ha' := (Init.layout_join.mp ha).1
    have := (Init.ok_iff.mp ha').2.2.2.2.2.2.1
    rw [Init.base,if_neg ht,Init.before]
    omega
  exact ⟨j,Init.base j.tree a,pick,F,rfl,hstate,JoinMemory.of_rows ha hr hcap hi,hlo,hentry,hbudget,
    howner,hfresh,(fun he => hfresh (hpair _ he)),hfill,hindexes,hfinish⟩

theorem recursive_measured (M : RecursiveState) (xs : List Leaf) (owner : ℕ → ℕ)
    (tip : ∀ s p a w st d t h marks, Init.layout (.tip 12) a = true →
      M.pre (.tip 12) a w st s d → a.t = Queue.selected t h →
      (∃ entry, Called entry s p t h) → ChildStack p → t < 512 → World.Tables s owner marks → Nonempty (TipInvocation M xs owner s p a w st d t h marks))
    (join : ∀ s p b n l r a w st d t h marks, Init.layout (.join b n l r) a = true →
      M.pre (.join b n l r) a w st s d → a.t = Queue.selected t h →
      (∃ entry, Called entry s p t h) → ChildStack p → t < 512 → World.Tables s owner marks →
      RecursiveNext M xs owner l (Init.left a b) → RecursiveNext M xs owner r (Init.right a b l) →
      Nonempty (MeasuredJoinInvocation M xs owner s p (.join b n l r) a w st d t h marks))
    {tr : Tr} {a : Init.Args} (ha : Init.layout tr a = true) :
    RecursiveNext M xs owner tr a := by
  induction tr generalizing a with
  | tip n =>
    have hn := (Init.layout_tip.mp ha).2.2.1
    subst n
    intro entry s p t d h st w marks hp hc ht hstk htree htables
    obtain ⟨A⟩ := tip s p a w st d t h marks ha hp ht ⟨entry,hc⟩ hstk htree htables
    have hrun := tip_child_tables A.memory hc ht hstk htree A.positive A.room A.budget htables
      A.belongs A.newSeen A.newPair A.finish
    rw [← A.state] at hrun
    refine hrun.spend le_rfl ?_
    rintro u z r ⟨⟨w',hpost⟩,now,hT,hD,id,hdel⟩
    exact ⟨r,⟨w',now,hpost,hT,hD,id,hdel⟩,le_rfl⟩
  | join b n l r ihl ihr =>
    obtain ⟨_,_,_,_,hleft,hright⟩ := Init.layout_join.mp ha
    intro entry s p t d h st w marks hp hc ht hstk htree htables
    obtain ⟨A⟩ := join s p b n l r a w st d t h marks ha hp ht ⟨entry,hc⟩ hstk htree htables (ihl hleft) (ihr hright)
    have hrun := measured_join_child A.memory hc ht hstk htree A.positive A.room A.budget A.fill
      htables A.belongs A.newSeen A.newPair A.indexes A.finish
    rw [A.shape,← A.state] at hrun
    exact hrun.spend le_rfl (fun u z r ⟨⟨w',hpost⟩,now,hT,hD,id,hdel⟩ =>
      ⟨r,⟨w',now,hpost,hT,hD,id,hdel⟩,le_rfl⟩)


/-- Data used to construct the pair insertion continuation. The chosen
record addresses come from the delivered prefixes and need no additional
oracle query or lookup. -/
structure PrimingMemory (v : MachineState) (a : Init.Args) (j : Insert.Join)
    (lo loLeft loRight : ℕ) (z : Bool × Half) (r : ℕ) : Prop where
  status : z.1 = !z.2.q.isEmpty
  emptyFee : z.2.q = [] → 8 ≤ r
  members : QueueMembers z.2
  leftNodup : (Replay.values z.2.xs).Nodup
  rightNodup : (Replay.values z.2.ys).Nodup
  leftRoom : 0 < loLeft ∧ loLeft+z.2.xs.length ≤ 160000
  rightRoom : 0 < loRight ∧ loRight+z.2.ys.length ≤ 160000
  leftValues : RecordPrefix v loLeft (Replay.values z.2.xs)
  rightValues : RecordPrefix v loRight (Replay.values z.2.ys)
  insertion : z.2.q ≠ [] → ∃ fee, PairMemory v a lo j.es.length fee (j.es.map Prod.snd) ∧ fee+332 ≤ r

theorem PrimingMemory.prime {v : MachineState} {a : Init.Args} {j : Insert.Join}
    {lo ll rl : ℕ} {z : Bool × Half} {r : ℕ} {F : Insert.FillEffect}
    (h : PrimingMemory v a j lo ll rl z r) (hf : F v z r) :
    Insert.Primed a j lo (contiguousPick ll rl) F v z r := by
  rcases z with ⟨ok,h'⟩
  by_cases he : h'.q = []
  · exact primed_empty hf he (h.emptyFee he)
  · have hq := h.status
    have ht : ok = true := by cases hz : h'.q <;> simp_all
    subst ok
    cases hz : h'.q with
    | nil => exact absurd hz he
    | cons hd tl =>
      obtain ⟨fee,hm,hfee⟩ := h.insertion he
      obtain ⟨hb,hvals⟩ := packed_values hz h.members h.leftNodup h.rightNodup
        h.leftRoom h.rightRoom h.leftValues h.rightValues
      exact primed_pair hf hz hm hb hvals hfee

/-- Form a measured join fill directly from a cursor policy. Its return
memory supplies the insertion continuation, while the saved frame and
the return PC are discharged by the native proof. -/
def measured_join_fill_from_loop {W : Type} {entry : MachineState} {p : Word}
    {a : Init.Args} {j : Insert.Join} {lo ll rl d cur : ℕ}
    {xs : List Leaf} {F : Insert.FillEffect}
    (D : LoopPolicy W entry (fillStack p) a.t j.b j.tl.cap j.tr.cap ll rl
      (nextM (ctx xs) j.tl (a.k-1) (2*a.i)) (nextM (ctx xs) j.tr (a.k-1) (2*a.i+1)))
    (w : LoopData W)
    (hcur : entry.getMem (rowAddr a.t 8) = word cur) (hbound : cur < 160000)
    (hboot : ∀ u, Entered entry u (fillStack p) a.t cur →
      D.state w (j.tl.cap+j.tr.cap) j.h u)
    (hfinish : ∀ u z w' r, D.final w' z u r →
      KeepsAbove (p.toNat+8) entry u ∧ F u z r ∧ PrimingMemory u a j lo ll rl z r)
    (hfee : 33+w.budget j.tl.cap j.tr.cap j.h ≤ d) :
    MeasuredJoinFill entry p a j lo d xs (contiguousPick ll rl) F := by
  refine ⟨LoopData W,w,cur,D.driver,hcur,hbound,hboot,?_,hfee⟩
  intro u z w' r h
  obtain ⟨hm,hF,hp⟩ := hfinish u z w' r h
  exact ⟨hm,hp.prime hF⟩

theorem root_initial_loop {W : Type} {s u : MachineState} {xs : List Leaf}
    {w : W} {rest lo ro : ℕ}
    (hi : Init.Ready s xs) (he : Entered s u rootFrame 1 0) (hr : 32 ≤ rest) :
    PhysicalLoop s u rootFrame 1 (subTree 0).cap (subTree 1).cap rootHalf
      (contiguousPick lo ro) ⟨w,0,[],rest⟩ := by
  have hv : View s u rootFrame 1 0 rootHalf (contiguousPick lo ro) := root_view hi he
  have hf := hi.forest
  rw [root_shape] at hf
  have hm (j : ℕ) (hj : j = 8 ∨ j = 9) : u.getMem (rowAddr 1 j) = word 0 := by
    rw [he.stable _ (Or.inl (by
      rw [row_nat (by decide : 1 < 1024) (by omega),show rootFrame.toNat = 16776608 from rfl]
      omega))]
    rcases hj with rfl | rfl
    · exact hf.1 8 (by decide)
    · exact hf.1 9 (by decide)
  exact ⟨hv.frame,Or.inr ⟨rfl,he.pc⟩,he.head,CursorMemory.initial
    (hm 9 (Or.inr rfl)) (hm 8 (Or.inl rfl)) hv.count rfl,
    hv.balance,hv.countBound,Nat.zero_le _,Nat.zero_le _,hr⟩

/-- Instantiate the root's physical frame and its initial comparison budget
from the compiled layout. No native setup or return steps are assumptions. -/
def measured_root_from_loop {W : Type} {R : Search.Reserve} {budget : ℕ}
    {s : MachineState} {xs : List Leaf} {lo ro rest : ℕ}
    (hi : Init.Ready s xs) (hr : 32 ≤ rest)
    (D : LoopPolicy W s rootFrame 1 19 (subTree 0).cap (subTree 1).cap lo ro
      (nextM (ctx xs) (subTree 0) 8 0) (nextM (ctx xs) (subTree 1) 8 1))
    (w : W)
    (boot : ∀ u, PhysicalLoop s u rootFrame 1 (subTree 0).cap (subTree 1).cap rootHalf
      (contiguousPick lo ro) ⟨w,0,[],rest⟩ → D.state ⟨w,0,[],rest⟩ rootFuel rootHalf u)
    (tail : ∀ u z w' r, D.final w' z u r → KeepsAbove 16776704 s u ∧
      (match z.2.q with
        | p :: _ => PairValues u (packFill (contiguousPick lo ro) z) p
        | [] => R u xs z.2 r))
    (fits : 33+23*((subTree 0).cap*(subTree 1).cap)+rest ≤ budget) :
    MeasuredRootPlan R budget s xs :=
  ⟨LoopData W,contiguousPick lo ro,⟨w,0,[],rest⟩,D.driver,
    fun u he => boot u (root_initial_loop hi he hr),
    by simpa [LoopPolicy.driver,LoopData.budget,rootHalf,comparisonReserve,Nat.add_assoc] using fits,tail⟩


private theorem append_bucket_bounds {s : MachineState} {c d a b m n lo hi len cap : ℕ} {v : Word}
    (h1 : BucketTable s c a m lo len) (h2 : BucketTable s d b n hi cap)
    (hd : a+2^m ≤ b ∨ b+2^n ≤ a) :
    let x := Fill.bucket s c v
    let y := Fill.bucket s d v
    x < 8110 ∧ y < 8110 ∧ y ≠ x ∧ Fill.TailBound s x := by
  dsimp only
  obtain ⟨hl,hr⟩ := h1.bucket_range v
  obtain ⟨hl',hr'⟩ := h2.bucket_range v
  exact ⟨hr.trans_le h1.room,hr'.trans_le h2.room,by omega,(h1.lists _ hl hr).tail_bound⟩

private theorem append_low_row {s : MachineState} {t id b opp j : ℕ}
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110) (hTail : Fill.TailBound s b)
    (hj : j < 6) :
    (Fill.enqueue s t id b opp).getMem (rowAddr t j) = s.getMem (rowAddr t j) := by
  rw [enqueue_row ht hi hb ht (by omega) hTail]
  simp only [true_and]
  rw [if_neg (by omega : j ≠ 8),if_neg (by omega : j ≠ 9),if_neg (by omega : j ≠ 6)]

private theorem append_count {s : MachineState} {t id b opp cnt : ℕ}
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110) (hTail : Fill.TailBound s b)
    (h : s.getMem (rowAddr t 6) = word cnt) :
    (Fill.enqueue s t id b opp).getMem (rowAddr t 6) = word (cnt+1) := by
  rw [enqueue_row ht hi hb ht (by decide : 6 < 14) hTail,
    if_neg (by omega : ¬ (t = t ∧ (6:ℕ) = 8)),if_neg (by omega : ¬ (t = t ∧ (6:ℕ) = 9)),
    if_pos ⟨rfl,rfl⟩,h]
  exact Init.word_next _


def inChild (lo ro : ℕ) (h : Half) (i : ℕ) :=
  (lo ≤ i ∧ i < lo+h.xs.length) ∨ (ro ≤ i ∧ i < ro+h.ys.length)

/-- When comparisons remain, the two operands are in the delivered
child prefixes. An empty chain does not dereference the offset. -/
def Pending (lo ro : ℕ) (h : Half) (off : ℕ) (ids : List ℕ) :=
  ids ≠ [] → inChild lo ro h off ∧ ∀ i ∈ ids, inChild lo ro h i

theorem Pending.tail {lo ro off : ℕ} {ids ys : List ℕ} {h : Half} (p : Pending lo ro h off ids)
    (hs : ys <:+ ids) : Pending lo ro h off ys := by
  intro ne
  have nn : ids ≠ [] := by
    intro eq
    have := hs.length_le
    rw [eq] at this
    exact ne (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero this))
  exact ⟨(p nn).1,fun i hi => (p nn).2 i (hs.subset hi)⟩

private theorem match_tail {s : MachineState} {t i j : ℕ} {ids tail : List ℕ}
    (h : Fill.firstMatch s t i ids = some (j,tail)) : tail <:+ ids := by
  induction ids with
  | nil => simp [Fill.firstMatch] at h
  | cons r ids ih =>
    rw [Fill.firstMatch] at h
    split at h
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact List.suffix_cons _ _
    · exact (ih h).trans (List.suffix_cons _ _)


/-- A delivered left record extends its own bucket partition and prepares
the opposite cursor from the freshly accepted ideal queue. -/
theorem append_left_memory {s : MachineState} {t b lo ro baseL baseR mL mR : ℕ}
    {h : Half} {a : St} {x : VT} (ht : 0 < t ∧ t < 512) (he : h.xs.length = h.ys.length)
    (hl : BucketTable s (2*t) baseL mL lo h.xs.length)
    (hr : BucketTable s (2*t+1) baseR mR ro h.ys.length)
    (hBuckets : baseL+2^mL ≤ baseR ∨ baseR+2^mR ≤ baseL)
    (hRecords : lo+h.xs.length < ro ∨ ro+h.ys.length ≤ lo)
    (hi : lo+h.xs.length < 160000) (hm : mR ≤ b) (hb : b ≤ 64)
    (hMask : s.getMem (rowAddr t 1) = word (2^b-1))
    (hCount : s.getMem (rowAddr t 6) = word (h.xs.length+h.ys.length))
    (hCountBound : h.xs.length+h.ys.length+1 < 2^64)
    (hx : (KeyRoot.stored s (lo+h.xs.length)).Holds x.val)
    (hy : ∀ j (hj : j < h.ys.length), (KeyRoot.stored s (ro+j)).Holds h.ys[j].val)
    (hNodupL : (Replay.values (h.xs ++ [x])).Nodup) (hNodupR : (Replay.values h.ys).Nodup) :
    let id := lo+h.xs.length
    let own := Fill.bucket s (2*t) (s.getMem (valPtr id))
    let opp := Fill.bucket s (2*t+1) (s.getMem (valPtr id))
    let u := Fill.enqueue s t id own opp
    BucketTable u (2*t) baseL mL lo (h.xs.length+1) ∧
      BucketTable u (2*t+1) baseR mR ro h.ys.length ∧
      ∃ ids, CursorMemory u t id ids (accept b h x a) (contiguousPick lo ro) ∧ ids.length ≤ h.ys.length ∧
        Pending lo ro (accept b h x a) id ids := by
  dsimp only
  let id := lo+h.xs.length
  let own := Fill.bucket s (2*t) (s.getMem (valPtr id))
  let opp := Fill.bucket s (2*t+1) (s.getMem (valPtr id))
  let u := Fill.enqueue s t id own opp
  have ht' : t < 1024 := by omega
  have hc : 2*t < 1024 := by omega
  have ho : 2*t+1 < 1024 := by omega
  have hn : 2*t+1 ≠ t := by omega
  have hd' : 2*t ≠ t := by omega
  obtain ⟨hown,_,hne,hTail⟩ := append_bucket_bounds (v:=s.getMem (valPtr id)) hl hr hBuckets
  have hOwn := hl.append_store (opp:=opp) ht' hc hd' hi
  have hOther := hl.other_store (opp:=opp) hr ht' ho hn hi hBuckets hRecords
  have hmask := (append_low_row (opp:=opp) ht' hi hown hTail (j:=1) (by decide)).trans hMask
  have hcount := append_count (opp:=opp) ht' hi hown hTail hCount
  have hX : (KeyRoot.stored u id).Holds x.val := by
    change (KeyRoot.stored (Fill.enqueue s t id own opp) id).Holds x.val
    rw [enqueue_stored ht' hi hown hi hTail]
    exact hx
  have hY (j : ℕ) (hj : j < h.ys.length) : (KeyRoot.stored u (ro+j)).Holds h.ys[j].val := by
    have hb' := hr.count
    change (KeyRoot.stored (Fill.enqueue s t id own opp) (ro+j)).Holds h.ys[j].val
    rw [enqueue_stored ht' hi hown (by omega : ro+j < 160000) hTail]
    exact hy j hj
  have hqueue := (fifo_accept_left (a:=a) he hOther hm hb hmask hcount hCountBound hX hY hNodupL hNodupR).symm
  have hpos : 0 < id := by have := hl.first; omega
  have hcur := CursorMemory.of_append (a:=a) (x:=x) ht' ho hn ⟨hpos,hi⟩ hown hTail hne
    hr hCount hOther hqueue
  refine ⟨hOwn,hOther,_,hcur,?_,?_⟩
  · unfold partition
    exact (List.length_filter_le _ _).trans (by simp)
  intro _
  simp only [inChild,accept,if_pos he,List.length_append,List.length_singleton]
  refine ⟨by omega,?_⟩
  intro j hj
  have := mem_partition.mp hj
  omega


/-- A delivered right record extends its own bucket partition and prepares
the opposite cursor from the freshly accepted ideal queue. -/
theorem append_right_memory {s : MachineState} {t b lo ro baseL baseR mL mR : ℕ}
    {h : Half} {a : St} {x : VT} (ht : 0 < t ∧ t < 512) (he : h.xs.length = h.ys.length+1)
    (hl : BucketTable s (2*t) baseL mL lo h.xs.length)
    (hr : BucketTable s (2*t+1) baseR mR ro h.ys.length)
    (hBuckets : baseL+2^mL ≤ baseR ∨ baseR+2^mR ≤ baseL)
    (hRecords : lo+h.xs.length ≤ ro ∨ ro+h.ys.length < lo)
    (hi : ro+h.ys.length < 160000) (hm : mL ≤ b) (hb : b ≤ 64)
    (hMask : s.getMem (rowAddr t 1) = word (2^b-1))
    (hCount : s.getMem (rowAddr t 6) = word (h.xs.length+h.ys.length))
    (hCountBound : h.xs.length+h.ys.length+1 < 2^64)
    (hx : (KeyRoot.stored s (ro+h.ys.length)).Holds x.val)
    (hy : ∀ j (hj : j < h.xs.length), (KeyRoot.stored s (lo+j)).Holds h.xs[j].val)
    (hNodupL : (Replay.values h.xs).Nodup) (hNodupR : (Replay.values (h.ys ++ [x])).Nodup) :
    let id := ro+h.ys.length
    let own := Fill.bucket s (2*t+1) (s.getMem (valPtr id))
    let opp := Fill.bucket s (2*t) (s.getMem (valPtr id))
    let u := Fill.enqueue s t id own opp
    BucketTable u (2*t) baseL mL lo h.xs.length ∧
      BucketTable u (2*t+1) baseR mR ro (h.ys.length+1) ∧
      ∃ ids, CursorMemory u t id ids (accept b h x a) (contiguousPick lo ro) ∧ ids.length ≤ h.xs.length ∧
        Pending lo ro (accept b h x a) id ids := by
  dsimp only
  let id := ro+h.ys.length
  let own := Fill.bucket s (2*t+1) (s.getMem (valPtr id))
  let opp := Fill.bucket s (2*t) (s.getMem (valPtr id))
  let u := Fill.enqueue s t id own opp
  have ht' : t < 1024 := by omega
  have hc : 2*t+1 < 1024 := by omega
  have ho : 2*t < 1024 := by omega
  have hn : 2*t ≠ t := by omega
  have hd' : 2*t+1 ≠ t := by omega
  obtain ⟨hown,_,hne,hTail⟩ := append_bucket_bounds (v:=s.getMem (valPtr id)) hr hl (hBuckets.elim Or.inr Or.inl)
  have hOwn := hr.append_store (opp:=opp) ht' hc hd' hi
  have hOther := hr.other_store (opp:=opp) hl ht' ho hn hi (hBuckets.elim Or.inr Or.inl) (hRecords.elim Or.inr Or.inl)
  have hmask := (append_low_row (opp:=opp) ht' hi hown hTail (j:=1) (by decide)).trans hMask
  have hcount := append_count (opp:=opp) ht' hi hown hTail hCount
  have hX : (KeyRoot.stored u id).Holds x.val := by
    change (KeyRoot.stored (Fill.enqueue s t id own opp) id).Holds x.val
    rw [enqueue_stored ht' hi hown hi hTail]
    exact hx
  have hY (j : ℕ) (hj : j < h.xs.length) : (KeyRoot.stored u (lo+j)).Holds h.xs[j].val := by
    have hb' := hl.count
    change (KeyRoot.stored (Fill.enqueue s t id own opp) (lo+j)).Holds h.xs[j].val
    rw [enqueue_stored ht' hi hown (by omega : lo+j < 160000) hTail]
    exact hy j hj
  have hqueue := (fifo_accept_right (a:=a) he hOther hm hb hmask hcount hCountBound hX hY hNodupL hNodupR).symm
  have hpos : 0 < id := by have := hr.first; omega
  have hcur := CursorMemory.of_append (a:=a) (x:=x) ht' ho hn ⟨hpos,hi⟩ hown hTail hne
    hl hCount hOther hqueue
  refine ⟨hOther,hOwn,_,hcur,?_,?_⟩
  · unfold partition
    exact (List.length_filter_le _ _).trans (by simp)
  intro _
  simp only [inChild,accept,if_neg (by omega : h.xs.length ≠ h.ys.length),List.length_append,List.length_singleton]
  refine ⟨by omega,?_⟩
  intro j hj
  have := mem_partition.mp hj
  omega


theorem accept_balanced {b : ℕ} {h : Half} {x : VT} {a : St} (hb : Balanced h) :
    Balanced (accept b h x a) := by
  unfold accept Balanced
  by_cases he : h.xs.length = h.ys.length
  · simp [he]
  · have he' : h.xs.length = h.ys.length+1 := by unfold Balanced at hb;omega
    simp [he']

/-- The append return restores the working registers and preserves the
saved caller slots. The post-append cursor identifies the actual reentry
PC and candidate list. -/
theorem physical_after_append {W : Type} {entry s u : MachineState} {p : Word}
    {t b lcap rcap lo ro id : ℕ} {h : Half} {x : VT} {a : St} {w : LoopData W}
    (ht : t < 1024) (hp : 7313504 ≤ p.toNat+8)
    (hdel : Delivery entry s p t id h (some x,a))
    (hpc : u.pc = Fill.loopPC (nextHead s t id h))
    (hpos : u.getReg .x13 = word (nextHead s t id h)) (hctl : Fill.Control u p t)
    (hkeep : Fill.paused s u) (hm : u.mem = (enqueueChild s t id h).mem)
    (hcursor : CursorMemory u t w.off w.ids (accept b h x a) (contiguousPick lo ro))
    (hb : Balanced h) (hn : (accept b h x a).xs.length+(accept b h x a).ys.length < 2^64)
    (hl : (accept b h x a).xs.length ≤ lcap) (hr : (accept b h x a).ys.length ≤ rcap)
    (hroom : 32 ≤ w.remaining) :
    PhysicalLoop entry u p t lcap rcap (accept b h x a) (contiguousPick lo ro) w := by
  have hne : id ≠ 0 := by intro he; have := hdel.zero.mp he; cases this
  have hmem := append_keeps hdel ht hne hp hm
  have hf := frame_keeps hdel.frame hctl
    (fun r he => hkeep.2 r (by cases r <;> simp [Fill.callee] at he ⊢)) hmem
  have hcur : u.getMem (rowAddr t 8) = word (nextHead s t id h) := by
    rw [show u.getMem (rowAddr t 8) = (enqueueChild s t id h).getMem (rowAddr t 8) from congrFun hm _]
    unfold enqueueChild
    rw [enqueue_row ht hdel.limit (hdel.own hne) ht (by decide : 8 < 14) (hdel.tail hne),if_pos ⟨rfl,rfl⟩]
    rfl
  have hj := hcur.symm.trans hcursor.cursor
  have hab := hdel.next hne
  have hbb := head_bounded hcursor.links
  rw [word,word,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hj
  exact ⟨hf,Or.inl (hpc.trans (congrArg Fill.loopPC hj)),hpos.trans (congrArg word hj),
    hcursor,accept_balanced hb,hn,hl,hr,hroom⟩


/-- Reserve a caller's continuation while giving the recursive child only
its own budget. Unspent child cycles return to the caller's common reserve. -/
theorem carry_child_reserve {α : Type} {s : MachineState} {prog : OracleComp HashSpec α}
    {child caller total : ℕ} {P : MachineState → α → ℕ → Prop}
    (h : Reserves keygenImage s prog child P) (hbudget : child+caller ≤ total) :
    Reserves keygenImage s prog total
      (fun u z d => ∃ r, d = caller+r ∧ P u z r) := by
  refine h.spend (by omega) ?_
  intro u z r hr
  exact ⟨caller+r,⟨r,rfl,hr⟩,by omega⟩

theorem dispatch_child_reserve {α : Type} {entry s : MachineState} {prog : OracleComp HashSpec α}
    {k child caller total : ℕ} {P : MachineState → α → ℕ → Prop}
    (hdispatch : Steps keygenImage entry k k s) (hcall : Reserves keygenImage s prog child P)
    (hbudget : k+child+caller ≤ total) :
    Reserves keygenImage entry prog total
      (fun u z d => ∃ r, d = caller+r ∧ P u z r) := by
  refine carry_child_reserve (Reserves.prefix_steps hdispatch hcall le_rfl le_rfl) ?_
  omega

/-- The fallback can spend precisely the reserve left by lazy search. The
successful pair still takes the fixed root continuation. -/
theorem shared_search_measured {R : Search.Reserve} {budget : ℕ}
    (rootPlan : ∀ s xs, FillStart s → Init.Ready s xs → Nonempty (MeasuredRootPlan R budget s xs))
    (batch : SharedBatch R) : SearchSpec (425914+(21+budget)) :=
  shared_search (shared_lazy_measured rootPlan) batch


theorem keygen_measured {R : Search.Reserve}
    (rootPlan : ∀ s xs, FillStart s → Init.Ready s xs →
      Nonempty (MeasuredRootPlan R Budget.traversal s xs))
    (batch : SharedBatch R) (sk : SecretKey) : Body .keygen sk :=
  keygen_shared (shared_lazy_measured rootPlan) batch Budget.fits sk

theorem runtime_stack {s u : MachineState} {tr : Tr} {a : Init.Args} {count : ℕ → ℕ}
    {lo hi : ℕ} (h : RuntimeForest s count tr a) (ha : Init.layout tr a = true)
    (hm : Stable s u lo hi) (hl : 1361064 ≤ lo) : RuntimeForest u count tr a := by
  have hrow (t j : ℕ) (ht : t < 1024) (hj : j < 14) :
      u.getMem (rowAddr t j) = s.getMem (rowAddr t j) := hm _ (Or.inl (by rw [row_nat ht hj];omega))
  have hlocal {tr : Tr} {a : Init.Args} (h : NodeRows s tr a (count a.t)) (ht : a.t < 1024) :
      NodeRows u tr a (count a.t) :=
    ⟨fun j hj hk => (hrow _ _ ht hj).trans (h.header j hj hk),
      (hrow _ _ ht (by decide)).trans h.countWord⟩
  induction tr generalizing a with
  | tip n => exact hlocal h (Init.Args.tree (Init.layout_tip.mp ha).1)
  | join b n l r ihl ihr =>
    obtain ⟨hok,_,_,_,hl,hr⟩ := Init.layout_join.mp ha
    exact ⟨hlocal h.1 (Init.Args.tree hok),ihl h.2.1 hl,ihr h.2.2 hr⟩

private theorem environment_stack {s u : MachineState} {xs : List Leaf} {lo hi : ℕ}
    (he : KeyEnvironment s xs) (hm : Stable s u lo hi) (hl : 82056 ≤ lo) (hh : hi ≤ 16776888) :
    KeyEnvironment u xs := by
  refine ⟨⟨he.leaves.len,?_⟩,?_,(hm 16776888 (Or.inr (by exact hh))).trans he.deep⟩
  · intro i hi
    rw [leafWords,hm _ (Or.inl (by rw [leaf_addr hi.le];omega)),
      hm _ (Or.inl (by rw [leaf_mid hi];omega))]
    exact he.leaves.data i hi
  · rw [MachineState.getByte,hm _ (Or.inl (by change 82048 < lo;omega))]
    exact he.level

def rootLeftArgs := Init.left Init.root 19
def rootRightArgs := Init.right Init.root 19 (subTree 0)
def rootLeftRecord := Init.base (subTree 0) rootLeftArgs
def rootRightRecord := Init.base (subTree 1) rootRightArgs

private theorem child_layouts :
    Init.layout (subTree 0) rootLeftArgs = true ∧ Init.layout (subTree 1) rootRightArgs = true := by
  have h := Init.top_layout
  rw [root_shape] at h
  exact ⟨(Init.layout_join.mp h).2.2.2.2.1,(Init.layout_join.mp h).2.2.2.2.2⟩

private theorem forest_row {s : MachineState} {tr : Tr} {a : Init.Args} (h : Init.Forest s tr a) :
    Init.Row s tr a := by cases tr <;> first | exact h | exact h.1

private theorem child_initial_buckets {s u : MachineState} {xs : List Leaf} {tr : Tr} {a : Init.Args}
    (hi : Init.Ready s xs) (he : Entered s u rootFrame 1 0)
    (hrow : Init.Row s tr a) (ha : a.ok = true)
    (hm : a.slots = 2^10) (hbase : 0 < Init.base tr a ∧ Init.base tr a ≤ 160000) :
    BucketTable u a.t a.bid 10 (Init.base tr a) 0 := by
  have h := Init.ok_iff.mp ha
  have hcap : a.bid+2^10 ≤ 8110 := by rw [← hm];exact h.2.2.2.2.2.2.2.2
  have hstatic (j : ℕ) (hj : j < 14) : u.getMem (rowAddr a.t j) = word (Init.header tr a j) := by
    exact (he.stable _ (Or.inl (by
      rw [row_nat (Init.Args.tree ha) hj,show rootFrame.toNat = 16776608 from rfl]
      omega))).trans (hrow j hj)
  refine ⟨hstatic 12 (by decide),?_,le_rfl,hcap,hbase.1,by omega,?_⟩
  · simp only [Init.header,hm] at hstatic
    simpa only [Init.header,hm] using hstatic 13 (by decide)
  · intro b _ hb
    exact entered_root_bucket hi he (by omega)

set_option maxHeartbeats 3200000 in
theorem root_record_limits :
    (0 < rootLeftRecord ∧ rootLeftRecord+(subTree 0).cap ≤ rootRightRecord) ∧
    (0 < rootRightRecord ∧ rootRightRecord+(subTree 1).cap ≤ 160000) ∧
    rootLeftArgs.bid+2^10 ≤ rootRightArgs.bid := by decide +kernel

theorem root_buckets {s u : MachineState} {xs : List Leaf}
    (hi : Init.Ready s xs) (he : Entered s u rootFrame 1 0) :
    BucketTable u 2 rootLeftArgs.bid 10 rootLeftRecord 0 ∧
    BucketTable u 3 rootRightArgs.bid 10 rootRightRecord 0 := by
  have hforest := hi.forest
  rw [root_shape] at hforest
  have hlo := root_record_limits
  refine ⟨child_initial_buckets hi he (forest_row hforest.2.1) ?_ (by decide) ⟨hlo.1.1,?_⟩,
    child_initial_buckets hi he (forest_row hforest.2.2) ?_ (by decide) ⟨hlo.2.1.1,?_⟩⟩
  · cases ht : subTree 0 with
    | tip n => exact (Init.layout_tip.mp (ht ▸ child_layouts.1)).1
    | join b n l r => exact (Init.layout_join.mp (ht ▸ child_layouts.1)).1
  · change rootLeftRecord ≤ 160000
    have hl := hlo.1.2
    have hr := hlo.2.1.2
    omega
  · cases ht : subTree 1 with
    | tip n => exact (Init.layout_tip.mp (ht ▸ child_layouts.2)).1
    | join b n l r => exact (Init.layout_join.mp (ht ▸ child_layouts.2)).1
  · change rootRightRecord ≤ 160000
    have hr := hlo.2.1.2
    omega

/-- All static and table components needed by the root loop are obtained
from the actual machine setup and its proven frame entry. -/
theorem root_entered_storage {s u : MachineState} {xs : List Leaf}
    (hi : Init.Ready s xs) (he : Entered s u rootFrame 1 0) :
    RuntimeForest u (fun _ => 0) (treeShape 3) Init.root ∧
    World.Tables u (recordOwner (treeShape 3) Init.root)
      ⟨RecordsUsed (treeShape 3) Init.root (fun _ => 0),fun _ => False⟩ ∧
    KeyEnvironment u xs ∧ BucketTable u 2 rootLeftArgs.bid 10 rootLeftRecord 0 ∧
      BucketTable u 3 rootRightArgs.bid 10 rootRightRecord 0 := by
  obtain ⟨hforest,htables,henv⟩ := root_runtime hi
  exact ⟨runtime_stack hforest Init.top_layout he.stable (by decide),
    ⟨htables.seen.stack he.stable (by decide),htables.pairs.stack he.stable (by decide)⟩,
    environment_stack henv he.stable (by decide) (by decide),root_buckets hi he⟩

def rootComparisonBudget := 23*((subTree 0).cap*(subTree 1).cap)

def rootExtraBudget := Budget.traversal-(33+rootComparisonBudget)

theorem root_extra_fee : 32 ≤ rootExtraBudget ∧
    33+rootComparisonBudget+rootExtraBudget = Budget.traversal := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := Budget.top_numbers
  unfold rootExtraBudget
  rw [h]
  decide +kernel

/-- A root settlement names the represented head on success and keeps the
actual reserve with the fallback state on exhaustion or a stalled child. -/
structure RootSettlement (R : Search.Reserve) (s u : MachineState) (xs : List Leaf)
    (a : Bool × Half) (r : ℕ) : Prop where
  saved : KeepsAbove 16776704 s u
  shape : a.1 = !a.2.q.isEmpty
  members : QueueMembers a.2
  leftNodup : (Replay.values a.2.xs).Nodup
  rightNodup : (Replay.values a.2.ys).Nodup
  leftLength : a.2.xs.length ≤ (subTree 0).cap
  rightLength : a.2.ys.length ≤ (subTree 1).cap
  leftValues : RecordPrefix u rootLeftRecord (Replay.values a.2.xs)
  rightValues : RecordPrefix u rootRightRecord (Replay.values a.2.ys)
  fallback : a.2.q = [] → R u xs a.2 r

theorem RootSettlement.result {R : Search.Reserve} {s u : MachineState} {xs : List Leaf}
    {a : Bool × Half} {r : ℕ} (h : RootSettlement R s u xs a r) :
    KeepsAbove 16776704 s u ∧
      (match a.2.q with
        | p :: _ => PairValues u (packFill (contiguousPick rootLeftRecord rootRightRecord) a) p
        | [] => R u xs a.2 r) := by
  refine ⟨h.saved,?_⟩
  rcases a with ⟨ok,h'⟩
  cases he : h'.q with
  | nil => exact h.fallback he
  | cons p ps =>
    have ht : ok = true := by simpa [he] using h.shape
    subst ok
    have hb := root_record_limits
    have hleft := h.leftLength
    have hright := h.rightLength
    have hl : 0 < rootLeftRecord ∧ rootLeftRecord+h'.xs.length ≤ 160000 := by
      have := hb.1.2
      have := hb.2.1.2
      exact ⟨hb.1.1,by change h'.xs.length ≤ (subTree 0).cap at hleft;omega⟩
    have hr : 0 < rootRightRecord ∧ rootRightRecord+h'.ys.length ≤ 160000 := by
      have := hb.2.1.2
      exact ⟨hb.2.1.1,by change h'.ys.length ≤ (subTree 1).cap at hright;omega⟩
    exact (packed_values he h.members h.leftNodup h.rightNodup hl hr h.leftValues h.rightValues).2

/-- Remaining root obligations after discharging initial storage, frame,
queue, and budget setup. The root loop uses the concrete contiguous
records and initialized bucket geometry. -/
structure RootLoopModel (R : Search.Reserve) (s : MachineState) (xs : List Leaf) where
  W : Type
  w : W
  policy : LoopPolicy W s rootFrame 1 19 (subTree 0).cap (subTree 1).cap rootLeftRecord rootRightRecord
    (nextM (ctx xs) (subTree 0) 8 0) (nextM (ctx xs) (subTree 1) 8 1)
  boot : ∀ u, PhysicalLoop s u rootFrame 1 (subTree 0).cap (subTree 1).cap rootHalf
      (contiguousPick rootLeftRecord rootRightRecord) ⟨w,0,[],rootExtraBudget⟩ →
    RuntimeForest u (fun _ => 0) (treeShape 3) Init.root →
    World.Tables u (recordOwner (treeShape 3) Init.root)
      ⟨RecordsUsed (treeShape 3) Init.root (fun _ => 0),fun _ => False⟩ →
    KeyEnvironment u xs → BucketTable u 2 rootLeftArgs.bid 10 rootLeftRecord 0 →
      BucketTable u 3 rootRightArgs.bid 10 rootRightRecord 0 →
    policy.state ⟨w,0,[],rootExtraBudget⟩ rootFuel rootHalf u
  ready : ∀ u z w' r, policy.final w' z u r → RootSettlement R s u xs z r

def root_measured_plan {R : Search.Reserve} {s : MachineState} {xs : List Leaf}
    (M : RootLoopModel R s xs) (hi : Init.Ready s xs) :
    MeasuredRootPlan R Budget.traversal s xs := by
  refine ⟨LoopData M.W,contiguousPick rootLeftRecord rootRightRecord,
    ⟨M.w,0,[],rootExtraBudget⟩,M.policy.driver,?_,?_,?_⟩
  · intro u he
    obtain ⟨hf,ht,henv,hl,hr⟩ := root_entered_storage hi he
    exact M.boot u (root_initial_loop hi he root_extra_fee.1) hf ht henv hl hr
  · exact le_of_eq (by simpa [LoopPolicy.driver,LoopData.budget,rootHalf,comparisonReserve,rootComparisonBudget,
      Nat.add_assoc] using root_extra_fee.2)
  · intro u z w r h
    exact (M.ready u z w r h).result

theorem shared_lazy_from_model {R : Search.Reserve}
    (model : ∀ s xs, FillStart s → Init.Ready s xs → Nonempty (RootLoopModel R s xs)) :
    SharedLazy R Budget.traversal := by
  apply shared_lazy_measured
  intro s xs hs hi
  obtain ⟨M⟩ := model s xs hs hi
  exact ⟨root_measured_plan M hi⟩

structure SeenAllowance where
  tree : ℕ
  capacity : ℕ
  laterLazy : ℕ
  deriving DecidableEq

def seenAllowances : Tr → Init.Args → ℕ → List SeenAllowance
  | .tip n,a,later => [⟨a.t,n,later⟩]
  | .join b n l r,a,later =>
    seenAllowances l (Init.left a b) (later+n+(Budget.profile r true).lazySlots) ++
    seenAllowances r (Init.right a b l) (later+n) ++ [⟨a.t,2*n,later⟩]

def rootSeenAllowances :=
  seenAllowances (subTree 0) (Init.left Init.root 19) (Budget.profile (subTree 1) true).lazySlots ++
  seenAllowances (subTree 1) (Init.right Init.root 19 (subTree 0)) 0

def countSum (rows : List SeenAllowance) (count : ℕ → ℕ) :=
  (rows.map fun a => count a.tree).sum

def seenRowSpent (row : SeenAllowance) (n : ℕ) :=
  11*Budget.tri n+n*row.laterLazy

def seenDebit (rows : List SeenAllowance) (count : ℕ → ℕ) :=
  5*Budget.tri (countSum rows count)+(rows.map fun a => seenRowSpent a (count a.tree)).sum

def seenAllocation (rows : List SeenAllowance) :=
  5*Budget.tri (rows.map SeenAllowance.capacity).sum +
    (rows.map fun a => seenRowSpent a a.capacity).sum

def seenRemaining (rows : List SeenAllowance) (count : ℕ → ℕ) :=
  seenAllocation rows - seenDebit rows count

private theorem sum_le_map {α : Type} {xs : List α} {f g : α → ℕ}
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem seenLedger_fits {rows : List SeenAllowance} {count : ℕ → ℕ}
    (h : ∀ a ∈ rows, count a.tree ≤ a.capacity) :
    seenDebit rows count ≤ seenAllocation rows := by
  have hc : countSum rows count ≤ (rows.map SeenAllowance.capacity).sum := sum_le_map h
  unfold seenDebit seenAllocation
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (Budget.tri_mono hc)) (sum_le_map ?_)
  intro a ha
  unfold seenRowSpent
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Budget.tri_mono (h a ha)))
    (Nat.mul_le_mul_right _ (h a ha))

private theorem increment_sum {rows : List SeenAllowance} {count : ℕ → ℕ}
    {chosen : SeenAllowance} {f : SeenAllowance → ℕ → ℕ} {price : ℕ}
    (hn : (rows.map SeenAllowance.tree).Nodup) (hm : chosen ∈ rows)
    (hf : f chosen (count chosen.tree+1) = f chosen (count chosen.tree)+price) :
    (rows.map fun a => f a (if a.tree = chosen.tree then count a.tree+1 else count a.tree)).sum =
      (rows.map fun a => f a (count a.tree)).sum+price := by
  induction rows with
  | nil => cases hm
  | cons a rows ih =>
    obtain ⟨hn',hn⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [if_pos rfl,hf]
      have he : (rows.map fun a' => f a' (if a'.tree = chosen.tree then
          count a'.tree+1 else count a'.tree)).sum = (rows.map fun a => f a (count a.tree)).sum := by
        congr 1
        apply List.map_congr_left
        intro a' ha'
        have hne : a'.tree ≠ chosen.tree := fun h => hn' (List.mem_map.mpr ⟨a',ha',h⟩)
        rw [if_neg hne]
      rw [he]
      omega
    · have hne : a.tree ≠ chosen.tree := fun h => hn' (List.mem_map.mpr ⟨chosen,hm,h.symm⟩)
      rw [if_neg hne,ih hn hm]
      omega

theorem seen_debit_step {rows : List SeenAllowance} {count : ℕ → ℕ} {a : SeenAllowance}
    (hn : (rows.map SeenAllowance.tree).Nodup) (hm : a ∈ rows) :
    seenDebit rows (fun t => if t = a.tree then count t+1 else count t) =
      seenDebit rows count + Budget.seenCharge (countSum rows count) (count a.tree) a.laterLazy := by
  have hc := increment_sum (count:=count) (f:=fun _ n => n) (price:=1) hn hm rfl
  have hr : seenRowSpent a (count a.tree+1) =
      seenRowSpent a (count a.tree)+(11*count a.tree+a.laterLazy) := by
    simp only [seenRowSpent,Budget.tri_succ,Nat.mul_add,Nat.add_mul,one_mul]
    omega
  have hsum := increment_sum hn hm hr
  unfold seenDebit countSum
  rw [hc,Budget.tri_succ,hsum]
  unfold Budget.seenCharge
  omega

/-- Each insertion charges the current global record count, local prefix,
and the fixed bound on allocations in later rows. Its reserve is exactly
the drop in the global seen ledger. -/
theorem seen_remaining_step {rows : List SeenAllowance} {count : ℕ → ℕ} {a : SeenAllowance}
    (hn : (rows.map SeenAllowance.tree).Nodup) (hm : a ∈ rows)
    (hcount : ∀ r ∈ rows, (if r.tree = a.tree then count r.tree+1 else count r.tree) ≤ r.capacity) :
    Budget.seenCharge (countSum rows count) (count a.tree) a.laterLazy +
      seenRemaining rows (fun t => if t = a.tree then count t+1 else count t) =
    seenRemaining rows count := by
  have hfit := seenLedger_fits (rows:=rows) (count:=fun t => if t = a.tree then count t+1 else count t) hcount
  have hs := seen_debit_step (count:=count) hn hm
  unfold seenRemaining
  rw [hs]
  omega

theorem seen_remaining_initial (rows : List SeenAllowance) :
    seenRemaining rows (fun _ => 0) = seenAllocation rows := by
  have htri : Budget.tri 0 = 0 := rfl
  have hr : ∀ a, seenRowSpent a 0 = 0 := by intro a; simp [seenRowSpent,htri]
  simp [seenRemaining,seenDebit,countSum,htri,hr]


private theorem allowance_subtree {tr : Tr} {a : Init.Args} {later : ℕ} {r : SeenAllowance}
    (h : r ∈ seenAllowances tr a later) : Init.Below a.t r.tree := by
  induction tr generalizing a later with
  | tip _ =>
    obtain rfl := List.mem_singleton.mp h
    exact Init.Below.self a.t
  | join b n l v ihl ihr =>
    rw [seenAllowances,List.mem_append,List.mem_append] at h
    rcases h with (hl | hr) | he
    · exact (ihl hl).parent (Or.inl rfl)
    · exact (ihr hr).parent (Or.inr rfl)
    · obtain rfl := List.mem_singleton.mp he
      exact Init.Below.self a.t

private theorem allowance_unique (tr : Tr) (a : Init.Args) (later : ℕ) (ht : 0 < a.t) :
    ((seenAllowances tr a later).map SeenAllowance.tree).Nodup := by
  induction tr generalizing a later with
  | tip _ => simp [seenAllowances]
  | join b n l r ihl ihr =>
    unfold List.Nodup
    rw [seenAllowances,List.map_append,List.map_append,List.pairwise_append,List.pairwise_append]
    refine ⟨⟨ihl _ _ (by change 0 < 2*a.t;omega),ihr _ _ (by change 0 < 2*a.t+1;omega),?_⟩,by simp,?_⟩
    · intro x hx y hy
      obtain ⟨xr,hxr,rfl⟩ := List.mem_map.mp hx
      obtain ⟨yr,hyr,rfl⟩ := List.mem_map.mp hy
      have hx' : Init.Below (2*a.t) xr.tree := allowance_subtree hxr
      have hy' : Init.Below (2*a.t+1) yr.tree := allowance_subtree hyr
      intro he
      exact Init.Below.disjoint ht hx' (he.symm ▸ hy')
    · intro x hx y hy
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at hy
      subst y
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨xr,hxr,rfl⟩ := List.mem_map.mp hx
        have hx' : Init.Below (2*a.t) xr.tree := allowance_subtree hxr
        have := hx'.le
        omega
      · obtain ⟨xr,hxr,rfl⟩ := List.mem_map.mp hx
        have hx' : Init.Below (2*a.t+1) xr.tree := allowance_subtree hxr
        have := hx'.le
        omega

theorem root_seen_unique : (rootSeenAllowances.map SeenAllowance.tree).Nodup := by
  unfold rootSeenAllowances List.Nodup
  rw [List.map_append,List.pairwise_append]
  refine ⟨allowance_unique _ _ _ (by decide),allowance_unique _ _ _ (by decide),?_⟩
  intro x hx y hy
  obtain ⟨xr,hxr,rfl⟩ := List.mem_map.mp hx
  obtain ⟨yr,hyr,rfl⟩ := List.mem_map.mp hy
  have hx' : Init.Below 2 xr.tree := allowance_subtree hxr
  have hy' : Init.Below 3 yr.tree := allowance_subtree hyr
  intro he
  exact Init.Below.disjoint (t:=1) (by decide) hx' (he.symm ▸ hy')

private theorem allowance_values (tr : Tr) (a : Init.Args) (later : ℕ) (side : Bool) :
    ((seenAllowances tr a later).map SeenAllowance.capacity).sum = (Budget.profile tr side).values := by
  induction tr generalizing a later side with
  | tip n => simp [seenAllowances,Budget.profile]
  | join b n l r ihl ihr =>
    simp only [seenAllowances,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,Budget.profile,Budget.append,Budget.record]
    rw [ihl (side:=false),ihr (side:=true)]

private theorem allowance_spent (tr : Tr) (a : Init.Args) (later : ℕ) (side : Bool) :
    ((seenAllowances tr a later).map fun r => seenRowSpent r r.capacity).sum =
      11*(Budget.profile tr side).localSeen+(Budget.profile tr side).later+(Budget.profile tr side).values*later := by
  induction tr generalizing a later side with
  | tip n => simp [seenAllowances,Budget.profile,seenRowSpent]
  | join b n l r ihl ihr =>
    simp only [seenAllowances,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero]
    rw [ihl (side:=false),ihr (side:=true)]
    simp only [Budget.profile,Budget.append,Budget.record,seenRowSpent,Nat.add_zero,Nat.add_mul,Nat.mul_add]
    omega

theorem root_seen_allocation : seenAllocation rootSeenAllowances = Budget.seenBudget Budget.top := by
  unfold seenAllocation rootSeenAllowances Budget.seenBudget Budget.top
  simp only [List.map_append,List.sum_append,Budget.append]
  rw [allowance_values (side:=false),allowance_values (side:=true),
    allowance_spent (side:=false),allowance_spent (side:=true)]
  simp only [Nat.mul_zero,Nat.add_zero]
  omega

theorem root_seen_initial :
    seenRemaining rootSeenAllowances (fun _ => 0) = Budget.seenBudget Budget.top := by
  rw [seen_remaining_initial,root_seen_allocation]

/-- A local duplicate scan costs no more than the current global ledger
charge. Local visits are bounded by the number of slots in the current
record prefix, with the future component supplied by traversal order. -/
theorem buckets_seen_charge {s : MachineState} {owner : ℕ → ℕ} {used : ℕ → Prop}
    {row : SeenAllowance} {rows : List SeenAllowance} {count : ℕ → ℕ} {lo : ℕ} {pool : List ℕ}
    (h : SeenPartition s owner used) (hall : ∀ i, used i → i ∈ pool)
    (hpool : pool.length ≤ countSum rows count)
    (hfuture : (pool.filter fun i => decide (lo+count row.tree ≤ i)).length ≤ row.laterLazy) :
    Insert.Buckets s row.tree lo (lo+count row.tree)
      (Budget.seenCharge (countSum rows count) (count row.tree) row.laterLazy) := by
  apply h.duplicates (by omega)
  intro ids hnd hu
  have hs : ids ⊆ pool := by intro i hi; exact hall i (hu i hi)
  have ht := (hnd.length_le_of_subset hs).trans hpool
  let localIds := ids.filter (fun i => decide (lo ≤ i ∧ i < lo+count row.tree))
  have hl : localIds.length ≤ count row.tree := by
    have hsub : localIds ⊆ (List.range (count row.tree)).map (lo+·) := by
      intro i hi
      have hh := of_decide_eq_true (List.mem_filter.mp hi).2
      apply List.mem_map.mpr
      exact ⟨i-lo,List.mem_range.mpr (by omega),by omega⟩
    have hlen := (hnd.filter _).length_le_of_subset hsub
    simpa only [List.length_map,List.length_range] using hlen
  have hf := ((hnd.filter _).length_le_of_subset
    (List.filter_subset (fun i => decide (lo+count row.tree ≤ i)) hs)).trans hfuture
  unfold Budget.seenCharge
  unfold localIds at hl
  omega

theorem seen_insertion_credit {rows : List SeenAllowance} {count : ℕ → ℕ} {a : SeenAllowance}
    {pre post : Residual} {ordinary : ℕ}
    (hn : (rows.map SeenAllowance.tree).Nodup) (ha : a ∈ rows)
    (hcount : ∀ r ∈ rows, (if r.tree = a.tree then count r.tree+1 else count r.tree) ≤ r.capacity)
    (hpre : pre.seen = seenRemaining rows count)
    (hpost : post.seen = seenRemaining rows (fun t => if t = a.tree then count t+1 else count t))
    (ho : ordinary+post.ordinary ≤ pre.ordinary)
    (hc : post.comparisons ≤ pre.comparisons) (hm : post.map ≤ pre.map) (hf : post.fallback ≤ pre.fallback) :
    Budget.seenCharge (countSum rows count) (count a.tree) a.laterLazy+ordinary+post.total ≤ pre.total := by
  have hseen := seen_remaining_step hn ha hcount
  rw [← hpre,← hpost] at hseen
  unfold Residual.total
  omega

def ChildPre (M : RecursiveState) (l r : Tr) (a : Init.Args) (b : ℕ) (w : M.W)
    (h : Half) (s : MachineState) (d : ℕ) : Prop :=
  if h.xs.length = h.ys.length then M.pre l (Init.left a b) w h.l s d
  else M.pre r (Init.right a b l) w h.r s d

def ChildPost (M : RecursiveState) (l r : Tr) (a : Init.Args) (b : ℕ) (w w' : M.W)
    (h : Half) (s u : MachineState) (z : Option VT × St) (d : ℕ) : Prop :=
  if h.xs.length = h.ys.length then M.post l (Init.left a b) w w' h.l s z u d
  else M.post r (Init.right a b l) w w' h.r s z u d

/-- At a live cursor, the selected child's old history length equals the
number already consumed, so its return word identifies the append slot. -/
theorem child_return_word {M : RecursiveState} {l r : Tr} {a : Init.Args} {b : ℕ}
    {w w' : M.W} {h : Half} {v u : MachineState} {z : Option VT × St} {d : ℕ}
    {es : List Replay.Entry} (hc : Replay.Cursor b l r es true h)
    (hp : ChildPost (withExactReturn M) l r a b w w' h v u z d) :
    u.getReg .x10 = word (returnedId z (if h.xs.length = h.ys.length then
      Init.base l (Init.left a b)+h.xs.length else Init.base r (Init.right a b l)+h.ys.length)) := by
  by_cases he : h.xs.length = h.ys.length
  · rw [ChildPost,if_pos he] at hp
    have h := congrArg List.length (hc.x.all rfl)
    simp only [Replay.values,List.length_map] at h
    rw [if_pos he,h]
    exact hp.2
  · rw [ChildPost,if_neg he] at hp
    have h := congrArg List.length (hc.y.all rfl)
    simp only [Replay.values,List.length_map] at h
    rw [if_neg he,h]
    exact hp.2

/-- The physical child selected by fill is exactly the left or right
recursive contract of the checked layout. -/
theorem recursive_request {M : RecursiveState} {xs : List Leaf} {owner : ℕ → ℕ}
    {entry s : MachineState} {p : Word} {a : Init.Args} {l r : Tr} {h : Half}
    {b d : ℕ} {w : M.W} {marks : TableMarks}
    (hl : RecursiveNext M xs owner l (Init.left a b)) (hr : RecursiveNext M xs owner r (Init.right a b l))
    (hc : Called entry s p a.t h) (hp : ChildStack p) (ht : a.t < 512)
    (hpre : ChildPre M l r a b w h s d) (hm : World.Tables s owner marks) :
    Reserves keygenImage s
      (request (nextM (ctx xs) l (a.k-1) (2*a.i)) (nextM (ctx xs) r (a.k-1) (2*a.i+1)) h) d
      (fun u z rem => ∃ w' now, ChildPost M l r a b w w' h s u z rem ∧ World.Tables u owner now ∧
        TableDelta owner (Queue.selected a.t h) marks now ∧ ∃ id, Delivery entry u p a.t id h z) := by
  by_cases he : h.xs.length = h.ys.length
  · have ha : (Init.left a b).t = Queue.selected a.t h := by simp [Init.left,Queue.selected,he]
    have hpre' : M.pre l (Init.left a b) w h.l s d := by simpa [ChildPre,he] using hpre
    rw [request,if_pos he]
    have hrun := hl hpre' hc ha hp ht hm
    refine hrun.spend le_rfl ?_
    rintro u z d ⟨w',now,hpost,hm,hdelta,id,hdel⟩
    exact ⟨d,⟨w',now,by simpa [ChildPost,he] using hpost,hm,hdelta,id,hdel⟩,le_rfl⟩
  · have ha : (Init.right a b l).t = Queue.selected a.t h := by simp [Init.right,Queue.selected,he]
    have hpre' : M.pre r (Init.right a b l) w h.r s d := by simpa [ChildPre,he] using hpre
    rw [request,if_neg he]
    have hrun := hr hpre' hc ha hp ht hm
    refine hrun.spend le_rfl ?_
    rintro u z d ⟨w',now,hpost,hm,hdelta,id,hdel⟩
    exact ⟨d,⟨w',now,by simpa [ChildPost,he] using hpost,hm,hdelta,id,hdel⟩,le_rfl⟩

/-- Child reserve and queue credit compose directly. The machine returns
the selected child's actual residual, which is added back to the credit
protected for scan, append, or failure return. -/
theorem recursive_request_with_credit {M : RecursiveState} {xs : List Leaf} {owner : ℕ → ℕ}
    {entry s : MachineState} {p : Word} {a : Init.Args} {l r : Tr} {h : Half}
    {b child credit d : ℕ} {w : M.W} {marks : TableMarks}
    (hl : RecursiveNext M xs owner l (Init.left a b)) (hr : RecursiveNext M xs owner r (Init.right a b l))
    (hc : Called entry s p a.t h) (hp : ChildStack p) (ht : a.t < 512)
    (hpre : ChildPre M l r a b w h s child) (hm : World.Tables s owner marks)
    (hbudget : child+credit ≤ d) :
    Reserves keygenImage s
      (request (nextM (ctx xs) l (a.k-1) (2*a.i)) (nextM (ctx xs) r (a.k-1) (2*a.i+1)) h) d
      (fun u z rem => ∃ q w' now, rem = credit+q ∧ ChildPost M l r a b w w' h s u z q ∧
        World.Tables u owner now ∧ TableDelta owner (Queue.selected a.t h) marks now ∧
          ∃ id, Delivery entry u p a.t id h z) := by
  refine (carry_child_reserve (recursive_request hl hr hc hp ht hpre hm) hbudget).spend le_rfl ?_
  rintro u z d ⟨q,hq,w',now,hpost,hm,hdelta,id,hdel⟩
  exact ⟨d,⟨q,w',now,hq,hpost,hm,hdelta,id,hdel⟩,le_rfl⟩

/-- Allocate the measured dispatch fee, the selected child's budget and
the append allowance. The comparison potential for the untouched part
of the child product remains reserved while the child runs. -/
theorem recursive_loop_request {M : RecursiveState} {xs : List Leaf} {owner : ℕ → ℕ}
    {entry s : MachineState} {p : Word} {a : Init.Args} {l r : Tr} {h : Half}
    {b child rest d : ℕ} {w : M.W} {marks : TableMarks}
    (hl : RecursiveNext M xs owner l (Init.left a b))
    (hr : RecursiveNext M xs owner r (Init.right a b l))
    (hc : Called entry s p a.t h) (hp : ChildStack p) (ht : a.t < 512)
    (hpre : ChildPre M l r a b w h s child) (hm : World.Tables s owner marks)
    (hbudget : comparisonReserve l.cap r.cap h.xs.length h.ys.length 0 +
      ((7+child+50+rest)-7) ≤ d) :
    Reserves keygenImage s
      (request (nextM (ctx xs) l (a.k-1) (2*a.i)) (nextM (ctx xs) r (a.k-1) (2*a.i+1)) h) d
      (fun u z rem => ∃ q w' now,
        rem = comparisonReserve l.cap r.cap h.xs.length h.ys.length 0+50+rest+q ∧
          ChildPost M l r a b w w' h s u z q ∧ World.Tables u owner now ∧
          TableDelta owner (Queue.selected a.t h) marks now ∧ ∃ id, Delivery entry u p a.t id h z) := by
  exact recursive_request_with_credit (credit:=comparisonReserve l.cap r.cap h.xs.length h.ys.length 0+50+rest)
    hl hr hc hp ht hpre hm (by omega)

theorem append_credit {b lcap rcap pending returned rest : ℕ} {h : Half} {x : VT} {a : St}
    (hleft : (accept b h x a).xs.length ≤ lcap) (hright : (accept b h x a).ys.length ≤ rcap)
    (hwidth : pending ≤ (if h.xs.length = h.ys.length then h.ys.length else h.xs.length)) :
    50+(comparisonReserve lcap rcap (accept b h x a).xs.length (accept b h x a).ys.length pending+rest+returned) ≤
      comparisonReserve lcap rcap h.xs.length h.ys.length 0+50+rest+returned := by
  by_cases he : h.xs.length = h.ys.length
  · simp only [accept,if_pos he,List.length_append,List.length_singleton] at hleft hright ⊢
    have h := comparison_reserve_left (lcap:=lcap) (rcap:=rcap) (width:=pending)
      (left:=h.xs.length) (right:=h.ys.length) (by omega) hright (by simpa only [if_pos he] using hwidth)
    omega
  · simp only [accept,if_neg he,List.length_append,List.length_singleton] at hleft hright ⊢
    have h := comparison_reserve_right (lcap:=lcap) (rcap:=rcap) (width:=pending)
      (left:=h.xs.length) (right:=h.ys.length) hleft (by omega) (by simpa only [if_neg he] using hwidth)
    omega

theorem rejected_credit {lcap rcap returned rest : ℕ} {h : Half} :
    (comparisonReserve lcap rcap h.xs.length h.ys.length 0+50+rest+returned)-14 =
      comparisonReserve lcap rcap h.xs.length h.ys.length 0+36+rest+returned := by
  omega


/-- The initial comparison allocation partitions into the measured lazy
visits and a separate allowance for fallback traversal. -/
theorem scan_budget_partition (profile : Budget.Profile) (rootPairs : ℕ) :
    Budget.scanBudget profile rootPairs =
      23*(rootPairs+profile.products)+(32*(rootPairs+profile.products)+40*profile.products) := by
  unfold Budget.scanBudget
  omega

def rootPairs := (subTree 0).cap*(subTree 1).cap

def fallbackComparisons := 32*(rootPairs+Budget.top.products)+40*Budget.top.products

def rootBudget : Residual :=
  ⟨23*(rootPairs+Budget.top.products),
    seenRemaining rootSeenAllowances (fun _ => 0),Budget.mapBudget Budget.top,
    8000*Budget.top.values,fallbackComparisons⟩

theorem root_budget_total : rootBudget.total = Budget.traversal := by
  unfold rootBudget Residual.total fallbackComparisons Budget.traversal Budget.total
  rw [root_seen_initial,scan_budget_partition]
  change 23*(rootPairs+Budget.top.products)+Budget.seenBudget Budget.top+Budget.mapBudget Budget.top+
      8000*Budget.top.values+(32*(rootPairs+Budget.top.products)+40*Budget.top.products) =
    Budget.seenBudget Budget.top+Budget.mapBudget Budget.top+
      (23*(rootPairs+Budget.top.products)+(32*(rootPairs+Budget.top.products)+40*Budget.top.products))+
      8000*Budget.top.values
  omega

/-- The root prologue is paid out of ordinary steps. The loop's other
credit still includes all child comparisons, shared tables, and fallback. -/
theorem root_extra_parts :
    rootExtraBudget = 23*Budget.top.products + rootBudget.seen + rootBudget.map +
      (rootBudget.ordinary-33) + rootBudget.fallback := by
  have h := root_extra_fee.2
  have hsum := root_budget_total
  have ho : 33 ≤ rootBudget.ordinary := by
    change 33 ≤ 8000*Budget.top.values
    have hv := Budget.top_numbers.1
    omega
  unfold Residual.total at hsum
  have hc : rootBudget.comparisons = rootComparisonBudget+23*Budget.top.products := by
    change 23*(rootPairs+Budget.top.products) = 23*rootPairs+23*Budget.top.products
    omega
  omega


structure BucketGeometry where
  leftStart : ℕ
  rightStart : ℕ
  leftBits : ℕ
  rightBits : ℕ
  leftRecords : ℕ
  rightRecords : ℕ
  leftCap : ℕ
  rightCap : ℕ

structure LocalBuckets (s : MachineState) (t : ℕ) (g : BucketGeometry) (h : Half) : Prop where
  left : BucketTable s (2*t) g.leftStart g.leftBits g.leftRecords h.xs.length
  right : BucketTable s (2*t+1) g.rightStart g.rightBits g.rightRecords h.ys.length

theorem bucket_table_mem {s u : MachineState} {c bid m lo n : ℕ}
    (h : BucketTable s c bid m lo n) (hm : u.mem = s.mem) : BucketTable u c bid m lo n := by
  refine ⟨(congrFun hm _).trans h.offset,(congrFun hm _).trans h.size,h.bits,h.room,h.first,h.count,?_⟩
  intro b hl hh
  have hpart : partition u c lo n b = partition s c lo n b := by
    simp only [partition,Fill.bucket,Fill.bucketWord,MachineState.getMem,hm]
  rw [hpart]
  obtain ⟨hlinks,hhead,htail⟩ := h.lists b hl hh
  refine ⟨?_,?_,?_⟩
  · generalize hids : partition s c lo n b = ids at hlinks ⊢
    clear hhead htail hids
    induction ids with
    | nil => trivial
    | cons i ids ih =>
      have hread :
          u.getWord32 (ptr32 Fill.nextBase i) = s.getWord32 (ptr32 Fill.nextBase i) := by
        simp only [MachineState.getWord32,MachineState.getMem,hm]
      exact ⟨hlinks.1,hlinks.2.1,hread.trans hlinks.2.2.1,ih hlinks.2.2.2⟩
  · simpa only [nativeHead,MachineState.getWord32,MachineState.getMem,hm] using hhead
  · intro he
    simpa only [Fill.tailId,MachineState.getWord32,MachineState.getMem,hm] using htail he

/-- The storage evidence needed from the chosen child is its new record
and the delivered prefixes. No append, cursor or comparison claim is
assumed in this contract. -/
structure AppendInputs (s : MachineState) (t b : ℕ) (g : BucketGeometry) (h : Half)
    (a : St) (x : VT) (id : ℕ) : Prop where
  buckets : LocalBuckets s t g h
  bucketSeparation : g.leftStart+2^g.leftBits ≤ g.rightStart ∨ g.rightStart+2^g.rightBits ≤ g.leftStart
  recordSeparation : g.leftRecords+g.leftCap ≤ g.rightRecords ∨ g.rightRecords+g.rightCap ≤ g.leftRecords
  leftBits : g.leftBits ≤ b
  rightBits : g.rightBits ≤ b
  maskBits : b ≤ 64
  mask : s.getMem (rowAddr t 1) = word (2^b-1)
  count : s.getMem (rowAddr t 6) = word (h.xs.length+h.ys.length)
  countBound : h.xs.length+h.ys.length+1 < 2^64
  left : (accept b h x a).xs.length ≤ g.leftCap
  right : (accept b h x a).ys.length ≤ g.rightCap
  selected : id = if h.xs.length = h.ys.length then g.leftRecords+h.xs.length else g.rightRecords+h.ys.length
  stored : (KeyRoot.stored s id).Holds x.val
  leftPrefix : ∀ j (hj : j < h.xs.length), (KeyRoot.stored s (g.leftRecords+j)).Holds h.xs[j].val
  rightPrefix : ∀ j (hj : j < h.ys.length), (KeyRoot.stored s (g.rightRecords+j)).Holds h.ys[j].val
  leftUnique : (Replay.values (accept b h x a).xs).Nodup
  rightUnique : (Replay.values (accept b h x a).ys).Nodup

theorem AppendInputs.memory {s u : MachineState} {t b id : ℕ} {g : BucketGeometry} {h : Half}
    {a : St} {x : VT} (happ : AppendInputs s t b g h a x id)
    (ht : 0 < t ∧ t < 512) (hi : id < 160000) (hbalance : Balanced h)
    (hm : u.mem = (enqueueChild s t id h).mem) :
    LocalBuckets u t g (accept b h x a) ∧ ∃ ids,
      CursorMemory u t id ids (accept b h x a) (contiguousPick g.leftRecords g.rightRecords) ∧
      ids.length ≤ (if h.xs.length = h.ys.length then h.ys.length else h.xs.length) ∧
      Pending g.leftRecords g.rightRecords (accept b h x a) id ids := by
  obtain ⟨⟨hL,hR⟩,hsep,hrecords,hl,hr,hb,hmask,hcount,hbound,hcapL,hcapR,hid,hn,hvsL,hvsR,huL,huR⟩ := happ
  by_cases he : h.xs.length = h.ys.length
  · have hsep' : g.leftRecords+h.xs.length < g.rightRecords ∨ g.rightRecords+h.ys.length ≤ g.leftRecords := by
      simp only [accept,if_pos he,List.length_append,List.length_singleton] at hcapL hcapR
      rcases hrecords with hl | hr
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    simp only [if_pos he] at hid
    subst id
    simp only [accept,if_pos he] at huL huR
    obtain ⟨vL,vR,ids,hcursor,hw,hpending⟩ := append_left_memory (a:=a) ht he hL hR hsep hsep' hi hr hb
      hmask hcount hbound hn hvsR huL huR
    have hm' : u.mem = (Fill.enqueue s t (g.leftRecords+h.xs.length)
        (Fill.bucket s (2*t) (s.getMem (valPtr (g.leftRecords+h.xs.length))))
        (Fill.bucket s (2*t+1) (s.getMem (valPtr (g.leftRecords+h.xs.length))))).mem := by
      simpa [enqueueChild,bucketHere,bucketThere,Queue.selected,Queue.opposite,he] using hm
    exact ⟨⟨by simpa [accept,he] using bucket_table_mem vL hm',
        by simpa [accept,he] using bucket_table_mem vR hm'⟩,
      ids,hcursor.memEq hm',(by simpa [he] using hw),hpending⟩
  · have he' : h.xs.length = h.ys.length+1 := by unfold Balanced at hbalance;omega
    have hsep' : g.leftRecords+h.xs.length ≤ g.rightRecords ∨ g.rightRecords+h.ys.length < g.leftRecords := by
      simp only [accept,if_neg he,List.length_append,List.length_singleton] at hcapL hcapR
      rcases hrecords with hl | hr
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    simp only [if_neg he] at hid
    subst id
    simp only [accept,if_neg he] at huL huR
    obtain ⟨vL,vR,ids,hcursor,hw,hpending⟩ := append_right_memory (a:=a) ht he' hL hR hsep hsep' hi hl hb
      hmask hcount hbound hn hvsL huL huR
    have hm' : u.mem = (Fill.enqueue s t (g.rightRecords+h.ys.length)
        (Fill.bucket s (2*t+1) (s.getMem (valPtr (g.rightRecords+h.ys.length))))
        (Fill.bucket s (2*t) (s.getMem (valPtr (g.rightRecords+h.ys.length))))).mem := by
      simpa [enqueueChild,bucketHere,bucketThere,Queue.selected,Queue.opposite,he] using hm
    exact ⟨⟨by simpa [accept,he] using bucket_table_mem vL hm',
        by simpa [accept,he] using bucket_table_mem vR hm'⟩,
      ids,hcursor.memEq hm',(by simpa [he] using hw),hpending⟩

/-- The complete physical append transition, including the stored bucket
world, frame, accepted queue and the remaining comparison credit. -/
theorem AppendInputs.physical {W : Type} {entry s u : MachineState} {p : Word}
    {t b id rest returned : ℕ} {g : BucketGeometry} {h : Half} {a : St} {x : VT} {w : W}
    (ha : AppendInputs s t b g h a x id) (ht : 0 < t ∧ t < 512) (hp : 7313504 ≤ p.toNat+8)
    (hdel : Delivery entry s p t id h (some x,a))
    (hpc : u.pc = Fill.loopPC (nextHead s t id h))
    (hpos : u.getReg .x13 = word (nextHead s t id h)) (hctl : Fill.Control u p t)
    (hkeep : Fill.paused s u) (hm : u.mem = (enqueueChild s t id h).mem)
    (hbalance : Balanced h) (hroom : 32 ≤ rest+returned) :
    LocalBuckets u t g (accept b h x a) ∧ ∃ ids,
      PhysicalLoop entry u p t g.leftCap g.rightCap (accept b h x a)
        (contiguousPick g.leftRecords g.rightRecords) ⟨w,id,ids,rest+returned⟩ ∧
      50+(LoopData.budget (⟨w,id,ids,rest+returned⟩ : LoopData W) g.leftCap g.rightCap (accept b h x a)) ≤
        comparisonReserve g.leftCap g.rightCap h.xs.length h.ys.length 0+50+rest+returned := by
  obtain ⟨hb,ids,hcursor,hw,_⟩ := ha.memory ht hdel.limit hbalance hm
  have hc : (accept b h x a).xs.length+(accept b h x a).ys.length < 2^64 := by
    have hlim := ha.countBound
    unfold accept
    split <;> simp only [List.length_append,List.length_singleton] <;> omega
  have hf := physical_after_append (w:=(⟨w,id,ids,rest+returned⟩ : LoopData W))
    (by omega) hp hdel hpc hpos hctl hkeep hm hcursor hbalance hc ha.left ha.right hroom
  have hcredit := append_credit (returned:=returned) (rest:=rest) ha.left ha.right hw
  refine ⟨hb,ids,hf,?_⟩
  dsimp only [LoopData.budget]
  omega

/-- The reserve is a native fallback child plan at the precise machine
state produced by the root's failure continuation. -/
def BatchReserve : Search.Reserve :=
  fun s xs h d => Nonempty (BatchRoot.Children (toBatch s) xs h d)

theorem batch_reserve_shared : SharedBatch BatchReserve :=
  BatchRoot.shared (fun _ _ _ _ h _ _ => h)

theorem shared_search_from_model
    (model : ∀ s xs, FillStart s → Init.Ready s xs → Nonempty (RootLoopModel BatchReserve s xs)) :
    SearchSpec (425914+(21+Budget.traversal)) :=
  shared_search (shared_lazy_from_model model) batch_reserve_shared

theorem keygen_from_model
    (model : ∀ s xs, FillStart s → Init.Ready s xs → Nonempty (RootLoopModel BatchReserve s xs))
    (sk : SecretKey) : Body .keygen sk :=
  keygen_shared (shared_lazy_from_model model) batch_reserve_shared Budget.fits sk

theorem fill_members {l r : St → OracleComp HashSpec (Option VT × St)} {b n : ℕ} {h : Half}
    (hm : QueueMembers h) : PathInv (fun a => QueueMembers a.2) (fillM b l r n h) := by
  induction n generalizing h with
  | zero =>
    rw [fillM]
    exact hm
  | succ n ih =>
    by_cases he : h.q = []
    · rw [fill_request b n l r h he]
      refine PathInv.bind (Out.all _) ?_
      rintro ⟨_ | x,u⟩ _
      · change QueueMembers (reject h u)
        apply QueueMembers.initial
        by_cases hl : h.xs.length = h.ys.length <;> simp [reject,hl,he]
      · exact ih (QueueMembers.accept b h u x)
    · rw [fillM,if_pos (by simp [he])]
      exact hm

private theorem root_member_path (xs : List Leaf) :
    PathInv (fun a => QueueMembers a.2) (lazyTop xs) := by
  rw [← root_program]
  exact fill_members (b:=19) (n:=rootFuel) (l:=nextM (ctx xs) (subTree 0) 8 0)
    (r:=nextM (ctx xs) (subTree 1) 8 1) (h:=rootHalf) (QueueMembers.initial rfl)

private theorem seen_capacity {tr : Tr} {live : Bool} {st : St} (h : Replay.Well tr live st) :
    (Replay.seen st).length ≤ tr.cap := by
  cases tr <;> cases st
  · exact h
  · cases h
  · cases h
  · simpa [Replay.seen,Tr.cap] using h.1

private theorem cursor_lengths {b : ℕ} {l r : Tr} {es : List Replay.Entry} {live : Bool}
    {h : Half} (hc : Replay.Cursor b l r es live h) :
    h.xs.length ≤ l.cap ∧ h.ys.length ≤ r.cap := by
  have hl := hc.x.incl.length_le
  have hr := hc.y.incl.length_le
  simp only [Replay.values,List.length_map] at hl hr
  exact ⟨hl.trans (seen_capacity hc.left),hr.trans (seen_capacity hc.right)⟩

/-- Root storage needed after the measured loop. Queue membership, order,
and both length bounds come from the ideal computation's path invariants. -/
structure RootPost (R : Search.Reserve) (s u : MachineState) (xs : List Leaf)
    (a : Bool × Half) (r : ℕ) : Prop where
  saved : KeepsAbove 16776704 s u
  left : RecordPrefix u rootLeftRecord (Replay.values a.2.xs)
  right : RecordPrefix u rootRightRecord (Replay.values a.2.ys)
  fallback : a.2.q = [] →
    Replay.Cursor 19 (subTree 0) (subTree 1) [] false a.2 → R u xs a.2 r

structure RootPostModel (R : Search.Reserve) (s : MachineState) (xs : List Leaf) where
  W : Type
  w : W
  policy : LoopPolicy W s rootFrame 1 19 (subTree 0).cap (subTree 1).cap rootLeftRecord rootRightRecord
    (nextM (ctx xs) (subTree 0) 8 0) (nextM (ctx xs) (subTree 1) 8 1)
  boot : ∀ u, Entered s u rootFrame 1 0 → PhysicalLoop s u rootFrame 1 (subTree 0).cap (subTree 1).cap rootHalf
      (contiguousPick rootLeftRecord rootRightRecord) ⟨w,0,[],rootExtraBudget⟩ →
    RuntimeForest u (fun _ => 0) (treeShape 3) Init.root →
    World.Tables u (recordOwner (treeShape 3) Init.root)
      ⟨RecordsUsed (treeShape 3) Init.root (fun _ => 0),fun _ => False⟩ →
    KeyEnvironment u xs → BucketTable u 2 rootLeftArgs.bid 10 rootLeftRecord 0 →
      BucketTable u 3 rootRightArgs.bid 10 rootRightRecord 0 →
    policy.state ⟨w,0,[],rootExtraBudget⟩ rootFuel rootHalf u
  ready : ∀ u z w' r, policy.final w' z u r → RootPost R s u xs z r

theorem measured_root_from_post {R : Search.Reserve} {s : MachineState} {xs : List Leaf}
    (M : RootPostModel R s xs) (hs : FillStart s) (hi : Init.Ready s xs) :
    Reserves keygenImage s (lazyTop xs) (21+Budget.traversal) (Remaining R xs) := by
  obtain ⟨u,hu,hf,hpc,hhead,hm⟩ := setup_root hs hi
  obtain ⟨v,k,hv,hk,he⟩ := enter_dispatch hf hpc hhead (by decide) hm
  obtain ⟨hforest,htables,henv,hl,hr⟩ := root_entered_storage hi he
  have hcore := native_measured M.policy.driver
    (M.boot v he (root_initial_loop hi he root_extra_fee.1) hforest htables henv hl hr)
  have hrun := Reserves.prefix_steps (e:=33) (hu.trans hv) hcore (by omega) (by omega)
  rw [root_program] at hrun
  have hfits :
      33 + M.policy.driver.bound ⟨M.w,0,[],rootExtraBudget⟩ rootFuel rootHalf = Budget.traversal := by
    simpa [LoopPolicy.driver,LoopData.budget,rootHalf,comparisonReserve,rootComparisonBudget,
      Nat.add_assoc] using root_extra_fee.2
  rw [hfits] at hrun
  have h₁ := SimRun.inv (image:=keygenImage) (ideal:=lazyTop xs) hrun (root_status xs)
  have h₂ := SimRun.inv (image:=keygenImage) (ideal:=lazyTop xs) h₁ (Replay.lazy_order xs)
  have h₃ := SimRun.inv (image:=keygenImage) (ideal:=lazyTop xs) h₂ (root_member_path xs)
  refine SimRun.conseq (image:=keygenImage) (ideal:=lazyTop xs) h₃ (by omega) ?_
  rintro u a c ⟨⟨⟨⟨d,⟨w',hf,hret,hb⟩,hs',hc⟩,hstat⟩,hcursor⟩,hm⟩ _
  have hx := M.ready u a w' d hf
  obtain ⟨hl,hr⟩ := cursor_lengths hcursor
  have hsettle : RootSettlement R s u xs a d :=
    ⟨hx.saved,hstat,hm,hcursor.order.left,hcursor.order.right,hl,hr,hx.left,hx.right,
      (fun hq => hx.fallback hq hcursor.stop)⟩
  exact ⟨21+d,returned_to_root hs hret hb hsettle.saved hstat hsettle.result.2,by omega,by omega⟩

theorem shared_lazy_from_post {R : Search.Reserve}
    (model : ∀ s xs, FillStart s → Init.Ready s xs → Nonempty (RootPostModel R s xs)) :
    SharedLazy R Budget.traversal := by
  intro s xs hs hi
  obtain ⟨M⟩ := model s xs hs hi
  exact measured_root_from_post M hs hi

theorem shared_search_from_post
    (model : ∀ s xs, FillStart s → Init.Ready s xs → Nonempty (RootPostModel BatchReserve s xs)) :
    SearchSpec (425914+(21+Budget.traversal)) :=
  shared_search (shared_lazy_from_post model) batch_reserve_shared

theorem keygen_from_post
    (model : ∀ s xs, FillStart s → Init.Ready s xs → Nonempty (RootPostModel BatchReserve s xs))
    (sk : SecretKey) : Body .keygen sk :=
  keygen_shared (shared_lazy_from_post model) batch_reserve_shared Budget.fits sk

/-- A successful request consumes one unit of fuel and delivers one record. -/
def FuelLedger (l r : Tr) (n : ℕ) (h : Half) : Prop :=
  l.cap+r.cap ≤ n+h.xs.length+h.ys.length

theorem FuelLedger.initial (l r : Tr) (h : Half) : FuelLedger l r (l.cap+r.cap) h := by
  unfold FuelLedger
  omega

theorem FuelLedger.accept {b n : ℕ} {l r : Tr} {h : Half} {a : St} {x : VT}
    (hf : FuelLedger l r (n+1) h) : FuelLedger l r n (Queue.accept b h x a) := by
  unfold FuelLedger at *
  by_cases he : h.xs.length = h.ys.length <;> simp [Queue.accept,he] <;> omega

theorem unavailable_of_capacity {s : MachineState} {a : Init.Args} {tr : Tr}
    (h : NodeRows s tr a tr.cap) : ¬ More.available s a.t := by
  unfold More.available
  rw [h.countWord,h.header 0 (by decide) (Or.inl (by decide))]
  exact Nat.lt_irrefl _

/-- On fuel exhaustion the live cursor has delivered both child capacities.
The memory effect of dispatch leaves both capacity checks unchanged. -/
theorem no_child_at_zero {s u : MachineState} {t b : ℕ} {l r : Tr}
    {al ar : Init.Args} {es : List Replay.Entry} {h : Half}
    (ht : t < 512) (hal : al.t = 2*t) (har : ar.t = 2*t+1)
    (hl : NodeRows s l al (Replay.seen h.l).length)
    (hr : NodeRows s r ar (Replay.seen h.r).length)
    (hc : Replay.Cursor b l r es true h) (hf : FuelLedger l r 0 h)
    (hm : Fill.CursorStable s u t) : ¬ More.available u (selected t h) := by
  have hxl : h.xs.length = (Replay.seen h.l).length := by
    simpa only [Replay.values,List.length_map] using congrArg List.length (hc.x.all rfl)
  have hyl : h.ys.length = (Replay.seen h.r).length := by
    simpa only [Replay.values,List.length_map] using congrArg List.length (hc.y.all rfl)
  have hcl := seen_capacity hc.left
  have hcr := seen_capacity hc.right
  unfold FuelLedger at hf
  have hlcap : (Replay.seen h.l).length = l.cap := by omega
  have hrcap : (Replay.seen h.r).length = r.cap := by omega
  have hsL := NodeRows.cursor hl (by omega : t < 1024) (by omega : al.t < 1024) hm
  have hsR := NodeRows.cursor hr (by omega : t < 1024) (by omega : ar.t < 1024) hm
  rw [hlcap] at hsL
  rw [hrcap] at hsR
  by_cases he : h.xs.length = h.ys.length
  · rw [selected,if_pos he,Nat.add_zero,← hal]
    exact unavailable_of_capacity hsL
  · rw [selected,if_neg he,← har]
    exact unavailable_of_capacity hsR

/-- The selected request alone determines the order and delivered prefixes
in the live or stalled successor. -/
theorem request_cursor {b : ℕ} {l r : Tr} {es : List Replay.Entry} {h : Half}
    {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (hl : Replay.Advance l nl) (hr : Replay.Advance r nr)
    (hc : Replay.Cursor b l r es true h) (he : h.q = []) :
    PathInv (fun a => match a.1 with
      | none => Replay.Cursor b l r es false (reject h a.2)
      | some x => Replay.Cursor b l r es true (accept b h x a.2)) (request nl nr h) := by
  have ho := hc.order
  rw [he] at ho
  by_cases hb : h.xs.length = h.ys.length
  · rw [request,if_pos hb]
    refine PathInv.mono (hl _ hc.left) ?_
    rintro ⟨_ | x,u⟩ hu
    · change Replay.Well l false u ∧ Replay.seen h.l <+: Replay.seen u at hu
      simpa only [reject,if_pos hb] using
        (show Replay.Cursor b l r es false {h with l := u} from
          ⟨hc.order,⟨hc.x.incl.trans hu.2,by simp⟩,hc.stop.y,hu.1,hc.stop.right⟩)
    · change Replay.Well l true u ∧ Replay.seen u = Replay.seen h.l ++ [x.val] ∧
        x.val ∉ Replay.seen h.l at hu
      have hx : Replay.values (h.xs++[x]) = Replay.seen u := by
        rw [hu.2.1,← hc.x.all rfl]
        simp [Replay.values]
      change Replay.Cursor b l r es true (accept b h x u)
      rw [accept,if_pos hb]
      exact ⟨ho.extendX hb (by rw [hc.x.all rfl];exact hu.2.2),
        ⟨hx ▸ List.prefix_rfl,fun _ => hx⟩,hc.y,hu.1,hc.right⟩
  · rw [request,if_neg hb]
    refine PathInv.mono (hr _ hc.right) ?_
    rintro ⟨_ | x,u⟩ hu
    · change Replay.Well r false u ∧ Replay.seen h.r <+: Replay.seen u at hu
      simpa only [reject,if_neg hb] using
        (show Replay.Cursor b l r es false {h with r := u} from
          ⟨hc.order,hc.stop.x,⟨hc.y.incl.trans hu.2,by simp⟩,hc.stop.left,hu.1⟩)
    · change Replay.Well r true u ∧ Replay.seen u = Replay.seen h.r ++ [x.val] ∧
        x.val ∉ Replay.seen h.r at hu
      have hy : Replay.values (h.ys++[x]) = Replay.seen u := by
        rw [hu.2.1,← hc.y.all rfl]
        simp [Replay.values]
      change Replay.Cursor b l r es true (accept b h x u)
      rw [accept,if_neg hb]
      exact ⟨ho.extendY (ho.balance.resolve_left hb) (by rw [hc.y.all rfl];exact hu.2.2),
        hc.x,⟨hy ▸ List.prefix_rfl,fun _ => hy⟩,hc.left,hu.1⟩

/-- Bucket and record geometry for the actual pair of child rows. -/
def loopGeometry (a : Init.Args) (b : ℕ) (l r : Tr) : BucketGeometry :=
  ⟨(Init.left a b).bid,(Init.right a b l).bid,min b 10,min b 10,
    Init.base l (Init.left a b),Init.base r (Init.right a b l),l.cap,r.cap⟩

/-- A local storage contract for recursive queue execution. The recursive
call, its comparison credit, and the append mechanics are composed by
`RecursiveLoop.policy`. -/
structure RecursiveLoop (M : RecursiveState) (xs : List Leaf) (owner : ℕ → ℕ)
    (entry : MachineState) (p : Word) (a : Init.Args) (b : ℕ) (l r : Tr)
    (es : List Replay.Entry) where
  tree : 0 < a.t ∧ a.t < 512
  stack : ChildStack p
  above : 7313504 ≤ p.toNat+8
  storage : M.W → Bool → Half → MachineState → ℕ → Prop
  allocation : M.W → Half → MachineState → ℕ → ℕ → Prop
  arrived : M.W → Half → (Option VT × St) → MachineState → ℕ → Prop
  rows : ∀ w h s d, storage w true h s d →
    NodeRows s l (Init.left a b) (Replay.seen h.l).length ∧
      NodeRows s r (Init.right a b l) (Replay.seen h.r).length
  stable : ∀ w live h s u d, storage w live h s d → Fill.CursorStable s u a.t → storage w live h u d
  stop : ∀ w h s d, storage w true h s d → storage w false h s d
  split : ∀ w n h s u, storage w.world true h s w.remaining → PhysicalLoop entry s p a.t l.cap r.cap h
      (contiguousPick (loopGeometry a b l r).leftRecords (loopGeometry a b l r).rightRecords) w →
    Replay.Cursor b l r es true h → FuelLedger l r (n+1) h → h.q = [] →
    Called entry u p a.t h → Fill.CursorStable s u a.t →
    ∃ child rest marks, child+57+rest = w.remaining ∧ 32 ≤ rest ∧
      allocation w.world h u child rest ∧ ChildPre M l r a b w.world h u child ∧ Tables u owner marks
  lift : ∀ w' (w : LoopData M.W) h s u v z d marks now id child rest,
    storage w.world true h s w.remaining → Called entry u p a.t h → Fill.CursorStable s u a.t →
    PhysicalLoop entry s p a.t l.cap r.cap h
      (contiguousPick (loopGeometry a b l r).leftRecords (loopGeometry a b l r).rightRecords) w →
    Replay.Cursor b l r es true h → h.q = [] →
    child+57+rest = w.remaining → 32 ≤ rest → allocation w.world h u child rest → ChildPre M l r a b w.world h u child →
    Tables u owner marks → ChildPost M l r a b w.world w' h u v z d →
    Tables v owner now → TableDelta owner (Queue.selected a.t h) marks now → Delivery entry v p a.t id h z →
    arrived w' h z v (rest+d)
  inputs : ∀ w h x st v id d, arrived w h (some x,st) v d → Delivery entry v p a.t id h (some x,st) →
    Replay.Cursor b l r es true (accept b h x st) → AppendInputs v a.t b (loopGeometry a b l r) h st x id
  appendStorage : ∀ w h x st v u id d, arrived w h (some x,st) v d →
    Delivery entry v p a.t id h (some x,st) → u.mem = (enqueueChild v a.t id h).mem →
    LocalBuckets u a.t (loopGeometry a b l r) (accept b h x st) →
    Replay.Cursor b l r es true (accept b h x st) → storage w true (accept b h x st) u d
  rejectStorage : ∀ w h st v u d, arrived w h (none,st) v d → u.mem = v.mem →
    storage w false (reject h st) u d ∧ ∃ off, CursorMemory u a.t off [] (reject h st)
      (contiguousPick (loopGeometry a b l r).leftRecords (loopGeometry a b l r).rightRecords)

structure RecursiveLoop.State {M : RecursiveState} {xs : List Leaf} {owner : ℕ → ℕ}
    {entry : MachineState} {p : Word} {a : Init.Args} {b : ℕ} {l r : Tr} {es : List Replay.Entry}
    (L : RecursiveLoop M xs owner entry p a b l r es) (w : LoopData M.W) (n : ℕ) (h : Half)
    (s : MachineState) : Prop where
  storage : L.storage w.world true h s w.remaining
  physical : PhysicalLoop entry s p a.t l.cap r.cap h
    (contiguousPick (loopGeometry a b l r).leftRecords (loopGeometry a b l r).rightRecords) w
  order : Replay.Cursor b l r es true h
  fuel : FuelLedger l r n h
  pending : Pending (loopGeometry a b l r).leftRecords (loopGeometry a b l r).rightRecords h w.off w.ids

private def loopReplyOrder (b : ℕ) (l r : Tr) (es : List Replay.Entry) (h : Half)
    (z : Option VT × St) : Prop :=
  match z.1 with
  | none => Replay.Cursor b l r es false (reject h z.2)
  | some x => Replay.Cursor b l r es true (accept b h x z.2)

structure RecursiveLoop.Reply {M : RecursiveState} {xs : List Leaf} {owner : ℕ → ℕ}
    {entry : MachineState} {p : Word} {a : Init.Args} {b : ℕ} {l r : Tr} {es : List Replay.Entry}
    (L : RecursiveLoop M xs owner entry p a b l r es) (w : LoopData M.W) (n : ℕ) (h : Half)
    (z : Option VT × St) (s : MachineState) (d : ℕ) : Prop where
  storage : L.arrived w.world h z s w.remaining
  empty : h.q = []
  order : loopReplyOrder b l r es h z
  fuel : FuelLedger l r (n+1) h
  balanced : Balanced h
  budget : d = comparisonReserve l.cap r.cap h.xs.length h.ys.length 0+50+w.remaining
  appendRoom : 32 ≤ w.remaining
  cursor : ∀ x, z.1 = some x → ∃ id, Delivery entry s p a.t id h z ∧ w.off = id ∧
    CursorMemory (enqueueChild s a.t id h) a.t id w.ids (accept b h x z.2)
      (contiguousPick (loopGeometry a b l r).leftRecords (loopGeometry a b l r).rightRecords) ∧
    w.ids.length ≤ (if h.xs.length = h.ys.length then h.ys.length else h.xs.length) ∧
    Pending (loopGeometry a b l r).leftRecords (loopGeometry a b l r).rightRecords (accept b h x z.2) id w.ids

/-- The buffer advances beyond a returned pair while the pure caller still
receives the pair as the head of its queue. -/
def afterReturn (z : Bool × Half) : Half :=
  if z.1 then {z.2 with q := z.2.q.tail} else z.2

structure RecursiveLoop.Final {M : RecursiveState} {xs : List Leaf} {owner : ℕ → ℕ}
    {entry : MachineState} {p : Word} {a : Init.Args} {b : ℕ} {l r : Tr} {es : List Replay.Entry}
    (L : RecursiveLoop M xs owner entry p a b l r es) (w : LoopData M.W)
    (z : Bool × Half) (s : MachineState) (d : ℕ) : Prop where
  storage : L.storage w.world z.1 z.2 s w.remaining
  status : z.1 = !z.2.q.isEmpty
  order : Replay.Cursor b l r es z.1 z.2
  cursor : ∃ off ids, CursorMemory s a.t off ids (afterReturn z)
    (contiguousPick (loopGeometry a b l r).leftRecords (loopGeometry a b l r).rightRecords) ∧
    comparisonReserve l.cap r.cap z.2.xs.length z.2.ys.length ids.length + (w.remaining-32) ≤ d ∧
    Pending (loopGeometry a b l r).leftRecords (loopGeometry a b l r).rightRecords z.2 off ids

private theorem delivered_id {entry s : MachineState} {p : Word} {t i j : ℕ}
    {h : Half} {z : Option VT × St} (hi : Delivery entry s p t i h z)
    (hj : Delivery entry s p t j h z) : i = j := by
  have hs := hi.reg.symm.trans hj.reg
  have hb := hi.limit
  have hc := hj.limit
  rw [word,word,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hs
  exact hs

/-- Only the storage world and two descendant simulations are supplied.
The queue selects the correct child, reserves continuation credit, derives
order at each reply, follows the native return path and updates the cursor. -/
def RecursiveLoop.policy {M : RecursiveState} {xs : List Leaf} {owner : ℕ → ℕ}
    {entry : MachineState} {p : Word} {a : Init.Args} {b : ℕ} {l r : Tr} {es : List Replay.Entry}
    (L : RecursiveLoop M xs owner entry p a b l r es)
    (hl : RecursiveNext M xs owner l (Init.left a b))
    (hr : RecursiveNext M xs owner r (Init.right a b l)) :
    LoopPolicy M.W entry p a.t b l.cap r.cap (loopGeometry a b l r).leftRecords
      (loopGeometry a b l r).rightRecords
      (nextM (ctx xs) l (a.k-1) (2*a.i)) (nextM (ctx xs) r (a.k-1) (2*a.i+1)) where
  tree := L.tree.2
  state := L.State
  reply := L.Reply
  final w z s d := L.Final w z s d
  physical _ _ _ _ h := h.physical
  child := by
    intro w n h s u d hs he hc hm hd
    obtain ⟨child,rest,marks,hbudget,hrest,halloc,hpre,htables⟩ := L.split w n h s u
      hs.storage hs.physical hs.order hs.fuel he hc hm
    have hrun := recursive_loop_request (rest:=rest) hl hr hc L.stack L.tree.2 hpre htables
      (show comparisonReserve l.cap r.cap h.xs.length h.ys.length 0 +
          ((7+child+50+rest)-7) ≤ d by omega)
    have ho := request_cursor (Replay.advance (ctx xs) l (a.k-1) (2*a.i))
      (Replay.advance (ctx xs) r (a.k-1) (2*a.i+1)) hs.order he
    have hinv := SimRun.inv (image:=keygenImage) hrun ho
    refine SimRun.conseq (image:=keygenImage) hinv le_rfl ?_
    rintro v ⟨_ | x,st⟩ _ ⟨⟨d',⟨q,w',now,hcredit,hpost,htab,hdelta,id,hdel⟩,hv,hcost⟩,hord⟩ _
    · let wd : LoopData M.W := ⟨w',0,[],rest+q⟩
      have ha := L.lift w' w h s u v (none,st) q marks now id child rest hs.storage hc hm hs.physical hs.order he hbudget hrest halloc hpre htables hpost htab hdelta hdel
      refine ⟨d',⟨wd,⟨ha,he,hord,hs.fuel,hs.physical.balance,?_,by dsimp [wd];omega,?_⟩,id,hdel⟩,hv,hcost⟩
      · dsimp only [wd];omega
      · intro x hx;cases hx
    · have ha := L.lift w' w h s u v (some x,st) q marks now id child rest hs.storage hc hm hs.physical hs.order he hbudget hrest halloc hpre htables hpost htab hdelta hdel
      have hinputs := L.inputs w' h x st v id (rest+q) ha hdel hord
      obtain ⟨_,ids,hcur,hw,hpend⟩ := hinputs.memory L.tree hdel.limit hs.physical.balance rfl
      let wd : LoopData M.W := ⟨w',id,ids,rest+q⟩
      refine ⟨d',⟨wd,⟨ha,he,hord,hs.fuel,hs.physical.balance,?_,by dsimp [wd];omega,?_⟩,id,hdel⟩,hv,hcost⟩
      · dsimp only [wd];omega
      · intro y hy
        cases hy
        exact ⟨id,hdel,rfl,hcur,hw,hpend⟩
  noChild := by
    intro w h s u hs _ _ hm
    obtain ⟨hL,hR⟩ := L.rows w.world h s _ hs.storage
    exact no_child_at_zero L.tree.2 rfl rfl hL hR hs.order hs.fuel hm
  found := by
    intro w n h s u y ys hd tl hs hq hmatch _ hm hmem
    exact ⟨L.stable _ _ _ _ _ _ hs.storage hm,by simp [hq],hs.order,w.off,ys,
      by simpa [afterReturn,hq] using hmem, Nat.add_le_add_left (Nat.sub_le_sub_left (by decide : 21 ≤ 32) _) _,
      hs.pending.tail (match_tail hmatch)⟩
  zero := by
    intro w h s u hs he _ hm hmem
    exact ⟨L.stable _ _ _ _ _ _ (L.stop _ _ _ _ hs.storage) hm,by simp [he],hs.order.stop,w.off,[],by simpa [afterReturn] using hmem,le_rfl,fun ne => False.elim (ne rfl)⟩
  rejected := by
    intro w n h st s u d hs _ _ hm
    obtain ⟨hstore,off,hcur⟩ := L.rejectStorage w.world h st s u _ hs.storage hm
    have hd := hs.budget
    refine ⟨by omega,⟨hstore,?_,hs.order,off,[],by simpa [afterReturn] using hcur,?_,fun ne => False.elim (ne rfl)⟩⟩
    · dsimp [reject]; split <;> simp [hs.empty]
    · dsimp [reject];split <;> dsimp <;> omega
  appended := by
    intro w n h x st s u id d hs hdel hpc hpos hctl hkeep hm
    obtain ⟨id',hdel',hoff,hcur,hw,hpend⟩ := hs.cursor x rfl
    rw [delivered_id hdel' hdel] at hoff hcur hpend
    have ha := L.inputs w.world h x st s id _ hs.storage hdel hs.order
    obtain ⟨hb,_,_,_⟩ := ha.memory L.tree hdel.limit hs.balanced hm
    have hcur' := hcur.memEq hm
    have hn : (accept b h x st).xs.length+(accept b h x st).ys.length < 2^64 := by
      have hlim := ha.countBound
      unfold accept
      split <;> simp only [List.length_append,List.length_singleton] <;> omega
    have hf := physical_after_append (w:=w) (by have := L.tree.2;omega) L.above hdel hpc hpos hctl
      hkeep hm (hoff.symm ▸ hcur') hs.balanced hn ha.left ha.right hs.appendRoom
    exact ⟨⟨L.appendStorage _ _ _ _ _ _ _ _ hs.storage hdel hm hb hs.order,hf,hs.order,hs.fuel.accept,hoff.symm ▸ hpend⟩,hw,
      by have := hs.budget;omega⟩

/-- Supply the global storage at the checked root entry and project it at
return. The policy wires both actual descendant calls. -/
def RootPostModel.of_recursive_loop {M : RecursiveState} {R : Search.Reserve} {s : MachineState}
    {xs : List Leaf}
    (L : RecursiveLoop M xs (recordOwner (treeShape 3) Init.root) s rootFrame Init.root 19
      (subTree 0) (subTree 1) []) (w : M.W)
    (hl : RecursiveNext M xs (recordOwner (treeShape 3) Init.root) (subTree 0) rootLeftArgs)
    (hr : RecursiveNext M xs (recordOwner (treeShape 3) Init.root) (subTree 1) rootRightArgs)
    (boot : ∀ u, Entered s u rootFrame 1 0 → RuntimeForest u (fun _ => 0) (treeShape 3) Init.root →
      World.Tables u (recordOwner (treeShape 3) Init.root)
        ⟨RecordsUsed (treeShape 3) Init.root (fun _ => 0),fun _ => False⟩ →
      KeyEnvironment u xs → BucketTable u 2 rootLeftArgs.bid 10 rootLeftRecord 0 →
      BucketTable u 3 rootRightArgs.bid 10 rootRightRecord 0 → L.storage w true rootHalf u rootExtraBudget)
    (finish : ∀ u z w' r, L.Final w' z u r → RootPost R s u xs z r) : RootPostModel R s xs where
  W := M.W
  w := w
  policy := L.policy hl hr
  boot u hentry hp hf ht he hL hR := ⟨boot u hentry hf ht he hL hR,hp,
    Replay.cursor_init _ _ _,FuelLedger.initial _ _ _,fun ne => False.elim (ne rfl)⟩
  ready := finish

/-- The same policy handles non-root resumptions. A fresh invocation has
a full allotment of fuel even when the two delivered prefixes are nonempty. -/
def measured_join_fill_of_recursive_loop {M : RecursiveState} {xs : List Leaf} {owner : ℕ → ℕ}
    {entry : MachineState} {p : Word} {a : Init.Args} {j : Insert.Join}
    {lo d cur : ℕ} {F : Insert.FillEffect}
    (L : RecursiveLoop M xs owner entry (fillStack p) a j.b j.tl j.tr j.es)
    (hl : RecursiveNext M xs owner j.tl (Init.left a j.b))
    (hr : RecursiveNext M xs owner j.tr (Init.right a j.b j.tl))
    (w : LoopData M.W)
    (hcur : entry.getMem (rowAddr a.t 8) = word cur) (hbound : cur < 160000)
    (horder : Replay.Cursor j.b j.tl j.tr j.es true j.h)
    (hpending : Pending (loopGeometry a j.b j.tl j.tr).leftRecords
      (loopGeometry a j.b j.tl j.tr).rightRecords j.h w.off w.ids)
    (hboot : ∀ u, Entered entry u (fillStack p) a.t cur →
      L.storage w.world true j.h u w.remaining ∧ PhysicalLoop entry u (fillStack p) a.t j.tl.cap j.tr.cap j.h
        (contiguousPick (loopGeometry a j.b j.tl j.tr).leftRecords (loopGeometry a j.b j.tl j.tr).rightRecords) w)
    (hfinish : ∀ u z w' r, L.Final w' z u r → KeepsAbove (p.toNat+8) entry u ∧ F u z r ∧
      PrimingMemory u a j lo (loopGeometry a j.b j.tl j.tr).leftRecords
        (loopGeometry a j.b j.tl j.tr).rightRecords z r)
    (hfee : 33+w.budget j.tl.cap j.tr.cap j.h ≤ d) :
    MeasuredJoinFill entry p a j lo d xs
      (contiguousPick (loopGeometry a j.b j.tl j.tr).leftRecords (loopGeometry a j.b j.tl j.tr).rightRecords) F :=
  measured_join_fill_from_loop (L.policy hl hr) w hcur hbound
    (fun u he => by
      obtain ⟨hs,hp⟩ := hboot u he
      exact ⟨hs,hp,horder,FuelLedger.initial _ _ _,hpending⟩) hfinish hfee

end Plan
end Queue
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
