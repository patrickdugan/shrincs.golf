import WordMass
import CodeWLowerSplit
import ReadUniform
import ZeroPaid
import ResidualSplit

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open S2795.Red (asked asked_bind asked_hQuery asked_pure)
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ftsRoundsM ftsVerifyRoundsM ftsSignM walk Route.index
  Route.sibling wire address base decode known makeTopM

variable (h : Hash) (seed : Seed) (t : Contest.Top) (adv : Adversary sizes) (n : ℕ)
  (a : Message → Answer) (f : Fibers) (v : Values) (P : Bgs4.Ext2899.R97.Prm Counter Digest)
namespace Ring
variable (r : Route)
open Bgs4.Security.WaveD.Kernel (fr fr_add fr_eq_coe fr_le_fr fr_ne_top)
open S2795.Red (card_range_mul_filter card_true probEvent_uniform_toNat toNat_extract)
open Bgs4.Ext2899.R97 (ev_const ev_const_mul)

abbrev fresh := ($ᵗ Answer : ProbComp Answer)

theorem exact_low_half (g : Node) (hg : g.toNat < 2^128) :
    Pr[fun x => halfOut 0 x = g | fresh] = fr 1 (2^128) := by
  have he : (fun x => halfOut 0 x = g) = fun x : Answer => x.toNat % 2^128 = g.toNat ∧ True := by
    funext x
    simp only [halfOut,Nat.zero_mod,Nat.mul_zero,and_true]
    rw [← BitVec.toNat_inj]
    have ht := (x.extractLsb' 0 128).isLt
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (lt_of_lt_of_le ht (by decide)),toNat_extract]
    simp
  rw [he,probEvent_uniform_toNat 256 (fun n => n % 2^128 = g.toNat ∧ True)]
  have hc := card_range_mul_filter (2^128) (fun i => i = g.toNat) (fun _ => True) (2^128)
  rw [← pow_add,card_true] at hc
  have hf : ((Finset.range (2^128)).filter (fun i => i = g.toNat)) = {g.toNat} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    exact ⟨And.right,fun h => ⟨h.symm ▸ hg,h⟩⟩
  rw [hc,hf,Finset.card_singleton,one_mul]
  exact le_antisymm (fr_le_fr (by decide) (by decide) (by decide))
    (fr_le_fr (by decide) (by decide) (by decide))

/-- Visits to a second, distinct cut value after a first test with unequal downstream output.
A consistent response equals the target when the first cut is genuine. Otherwise the answer
at the distinct input is independent and uniform. -/
def second (target : Node) (x y : Answer) :=
  (if halfOut 0 x = 0 then target else reduce guardRadix y) ≠ target

def twoDraws : ProbComp (Answer × Answer) := fresh >>= fun x => Prod.mk x <$> fresh

theorem joint_independent (P Q : Answer → Prop) :
    Pr[fun z => P z.1 ∧ Q z.2 | twoDraws] = Pr[P | fresh] * Pr[Q | fresh] := by
  classical
  rw [twoDraws,probEvent_bind_eq_expectedValue,← ev_indicator_mul]
  apply expectedValue_congr_of_support
  intro x _
  rw [probEvent_map]
  by_cases hx : P x
  · simp only [Function.comp_def,hx,true_and,unitCost,if_true,one_mul]
  · simp only [Function.comp_def,hx,false_and,unitCost,if_false,zero_mul]
    exact probEvent_eq_zero_iff.mpr (fun _ _ hf => hf)

theorem next_price (target : Node) :
    Pr[fun z => second target z.1 z.2 | twoDraws] < Pr[fun y => reduce guardRadix y ≠ target | fresh] := by
  have he : (fun z : Answer × Answer => second target z.1 z.2) =
      fun z => halfOut 0 z.1 ≠ 0 ∧ reduce guardRadix z.2 ≠ target := by
    funext z
    by_cases h : halfOut 0 z.1 = 0 <;> simp [second,h]
  have hp : Pr[fun y => reduce guardRadix y ≠ target | fresh] ≠ 0 := by
    apply ne_of_gt
    rw [probEvent_pos_iff]
    by_cases ht : target = 0
    · exact ⟨1,by simp [fresh], by rw [ht]; decide⟩
    · exact ⟨0,by simp [fresh],Ne.symm ht⟩
  have hx : Pr[fun x => halfOut 0 x ≠ 0 | fresh] < 1 := by
    refine lt_of_le_of_ne probEvent_le_one ?_
    intro h
    exact (probEvent_eq_one_iff.mp h).2 0 (by simp [fresh]) rfl
  rw [he,joint_independent (fun x => halfOut 0 x ≠ 0) (fun y => reduce guardRadix y ≠ target)]
  simpa only [one_mul] using ENNReal.mul_lt_mul_left hp (ne_of_lt (lt_of_le_of_lt probEvent_le_one
    ENNReal.one_lt_top)) hx

/-- The input fee by itself cannot be multiplied by the probability of
visiting a candidate block. The second visit conditions the initial half
on a failed first test. This concerns only that proposed intermediate
estimate, without any claim about the full game. -/
theorem conditional_gap (target : Node) :
    let b := chainStep (terminal r 0) 0 1
    savedFee b * Pr[fun z => second target z.1 z.2 | twoDraws] <
      Pr[fun z => second target z.1 z.2 ∧ halfOut 0 z.1 = 1 | twoDraws] := by
  have hv : (terminal r 0).Valid :=
    ⟨le_rfl,show 0 < RING_M by decide,by dsimp [terminal]; decide,by dsimp [terminal]; decide⟩
  have hf : savedFee (chainStep (terminal r 0) 0 1) = fr 1 (2^128) := by
    change savedFee (wire (terminal r 0) 1 0) = _
    rw [saved_wire _ hv]
    rfl
  have he : (fun z : Answer × Answer => second target z.1 z.2 ∧ halfOut 0 z.1 = 1) =
      fun z => halfOut 0 z.1 = 1 ∧ reduce guardRadix z.2 ≠ target := by
    funext z
    by_cases h : halfOut 0 z.1 = 1
    · simp [second,h]
    · simp only [h,and_false,false_and]
  dsimp only
  rw [he,joint_independent (fun x => halfOut 0 x = 1) (fun y => reduce guardRadix y ≠ target),exact_low_half _ (by decide),hf]
  exact ENNReal.mul_lt_mul_right (by unfold fr; norm_num) (by unfold fr; finiteness)
    (next_price target)

theorem fr_product {a b c d : ℕ} (hb : b ≠ 0) :
    fr a b * fr c d = fr (a*c) (b*d) := by
  unfold fr
  rw [Nat.cast_mul,Nat.cast_mul,ENNReal.mul_div_mul_comm
    (Or.inl (by exact_mod_cast hb)) (Or.inl (by finiteness))]

theorem exclusions {F : Answer → Node} {p : ENNReal}
    (hp : ∀ g, Pr[fun x => F x = g | fresh] ≤ p)
    (S : Finset Node) {m : ℕ} (hs : S.card ≤ m) :
    1 ≤ m * p + Pr[fun x => F x ∉ S | fresh] := by
  have hq := probEvent_compl fresh (fun x => F x ∈ S)
  rw [show Pr[⊥ | fresh] = 0 from probFailure_uniformSample _,tsub_zero] at hq
  refine hq.ge.trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ ((probEvent_exists_finset_le_sum S fresh (fun g x => F x = g)).trans ?_)
  · exact probEvent_mono (fun x _ hx => ⟨_,hx,rfl⟩)
  refine (Finset.sum_le_sum (s := S) (fun g _ => hp g)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr hs) _

theorem charge_on_reached {F : Answer → Node} {d : ℕ} {S : Finset Node}
    {p w : ENNReal} (x y : Node)
    (hp : Pr[fun a => F a = x | fresh] ≤ Pr[fun a => F a ∉ S | fresh] * p)
    (hw : Pr[fun a => reduce d a = y | fresh] ≤ w) :
    Pr[fun z => F z.1 ∉ S ∧ (F z.1 = x ∨ reduce d z.2 = y) | twoDraws] ≤
      (p+w) * Pr[fun a => F a ∉ S | fresh] := by
  rw [mul_comm, mul_add]
  refine le_trans ?_ ((probEvent_or_le twoDraws
      (fun z => F z.1 = x ∧ True)
      (fun z => F z.1 ∉ S ∧ reduce d z.2 = y)).trans ?_)
  · apply probEvent_mono
    rintro z _ ⟨h,h'|h'⟩
    · exact Or.inl ⟨h',trivial⟩
    · exact Or.inr ⟨h,h'⟩
  rw [joint_independent (fun a => F a = x) (fun _ => True),
    joint_independent (fun a => F a ∉ S) (fun a => reduce d a = y)]
  refine add_le_add ?_ (mul_le_mul_right hw _)
  exact (mul_le_of_le_one_right' probEvent_le_one).trans hp

theorem survive {F : Answer → Node} {a b m k d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hp : ∀ g, Pr[fun x => F x = g | fresh] ≤ fr a b)
    (S : Finset Node) (hs : S.card ≤ m) (hkd : m*a*d + b*k ≤ b*d) :
    fr k d ≤ Pr[fun x => F x ∉ S | fresh] := by
  have he := exclusions hp S hs
  have hm : m * fr a b = fr (m*a) b := by
    simpa [fr] using (fr_product (a := m) (b := 1) (c := a) (d := b) (by decide))
  rw [hm] at he
  apply ENNReal.le_of_add_le_add_left (fr_ne_top (m*a) hb)
  refine le_trans ?_ he
  rw [fr_add hb hd]
  simpa [fr] using (fr_le_fr (a := m*a*d+b*k) (b := b*d) (c := 1) (d := 1)
    (Nat.mul_ne_zero hb hd) (by decide) (by simpa only [Nat.mul_one,Nat.one_mul] using hkd))

/-- Up to 2^118 excluded terminal halves, the slack in the guard
alphabet absorbs the correction to the conditional input mass. -/
theorem terminal_adjusted (i : ℕ) (S : Finset Node) (hs : S.card ≤ 2^118) (x y : Node) :
    Pr[fun z => halfOut i z.1 ∉ S ∧
       (halfOut i z.1 = x ∨ reduce guardRadix z.2 = y) | twoDraws] ≤
      rate * Pr[fun a => halfOut i a ∉ S | fresh] := by
  have hd := survive (k := 1023) (d := 1024) (by decide) (by decide) (half_price i) S hs (by decide)
  refine le_trans (charge_on_reached (p := fr 1024 (1023*2^128)) x y ?_
    (one_reduction guardRadix (by decide) (by decide) y)) ?_
  · refine (half_price i x).trans (le_trans ?_ (mul_le_mul_left hd _))
    rw [fr_product (by decide)]
    exact fr_le_fr (by decide) (by decide) (by decide)
  · apply mul_le_mul_left
    rw [rate_frac,fr_add (by decide) (by decide)]
    exact fr_le_fr (by decide) (by decide) (by decide)

/-- Chain inputs can be chain or guard reductions. With up to 2^113
excluded values the correction costs less than half the per-query
residual allowance of BelowRoot. -/
theorem chain_adjusted {d : ℕ} (hd : d = chainRadix ∨ d = guardRadix)
    (S : Finset Node) (hs : S.card ≤ 2^113) (x y : Node) :
    Pr[fun z => reduce d z.1 ∉ S ∧
      (reduce d z.1 = x ∨ reduce chainRadix z.2 = y) | twoDraws] ≤
      (rate + fr 1 (40000 * 2^127)) * Pr[fun a => reduce d a ∉ S | fresh] := by
  have hp (z : Node) : Pr[fun a => reduce d a = z | fresh] ≤
      fr (2^256 / chainRadix + 1) (2^256) := by
    rcases hd with rfl|rfl
    · exact one_reduction _ (by decide) (by decide) _
    · exact (one_reduction _ (by decide) (by decide) _).trans
        (fr_le_fr (by decide) (by decide) (by decide))
  have hc := survive (k := 32767) (d := 32768) (by decide) (by decide) hp S hs (by decide)
  refine le_trans (charge_on_reached (p := fr (32768*(2^256 / chainRadix + 1)) (32767*2^256))
    x y ?_ (one_reduction chainRadix (by decide) (by decide) y)) ?_
  · refine (hp x).trans (le_trans ?_ (mul_le_mul_left hc _))
    rw [fr_product (by decide)]
    exact fr_le_fr (by decide) (by decide) (by decide)
  · apply mul_le_mul_left
    rw [rate_frac,fr_add (by decide) (by decide),fr_add (by decide) (by decide)]
    exact fr_le_fr (by decide) (by decide) (by decide)

/-- A finite adaptive process. After any nonmatching answer the next
candidate and the decision to stop may depend on the full answer. -/
inductive Inspection where
  | done
  | test (x : Node) (k : Answer → Inspection)

namespace Inspection

inductive FreshUntil (m : ℕ) : Finset Node → Inspection → Prop where
  | done (S) : FreshUntil m S .done
  | test {S x k} (hx : x ∉ S) (hm : S.card ≤ m)
      (hk : ∀ a, FreshUntil m (insert x S) (k a)) : FreshUntil m S (.test x k)

variable (F : Answer → Node) (d : ℕ) (target : Node)

/-- The same initial source answer u is used throughout this process.
A step ends on a genuine input or a matching reduction at a distinct input.
Count either the stopping event (true), or visited nodes (false). -/
noncomputable def play (win : Bool) (u : Answer) : Inspection → ENNReal
  | .done => 0
  | .test x k =>
    expectedValue fresh fun a =>
      let hit := F u = x ∨ reduce d a = target
      (if win then (if hit then 1 else 0) else 1) +
        if hit then 0 else play win u (k a)

/-- Unnormalised mass after excluding a prefix of inputs. -/
noncomputable def weighed (win : Bool) (S : Finset Node) (s : Inspection) :=
  expectedValue fresh fun u => if F u ∈ S then 0 else play F d target win u s

theorem step (win : Bool) (S : Finset Node) (x : Node) (k : Answer → Inspection) :
    weighed F d target win S (.test x k) =
    (if win then Pr[fun z => F z.1 ∉ S ∧ (F z.1 = x ∨ reduce d z.2 = target) | twoDraws]
      else Pr[fun u => F u ∉ S | fresh]) +
      expectedValue fresh (fun a => if reduce d a = target then 0
        else weighed F d target win (insert x S) (k a)) := by
  let A := fun (u a : Answer) =>
    if win then
      (if F u ∉ S ∧ (F u = x ∨ reduce d a = target) then (1 : ENNReal) else 0)
    else (if F u ∉ S then 1 else 0)
  let B := fun (u a : Answer) =>
    if reduce d a = target then 0
    else if F u ∈ insert x S then 0 else play F d target win u (k a)
  have he : weighed F d target win S (.test x k) =
      expectedValue fresh (fun u => expectedValue fresh fun a => A u a + B u a) := by
    unfold weighed
    apply expectedValue_congr_of_support
    intro u _
    by_cases hs : F u ∈ S
    · simp only [A,B,hs,Finset.mem_insert,or_true,not_true_eq_false,false_and,if_true,if_false,
        ite_self,zero_add,ev_const]
    rw [if_neg hs,play]
    apply expectedValue_congr_of_support
    intro a _
    dsimp [A,B]
    simp only [Finset.mem_insert,hs,or_false,not_false_eq_true,true_and]
    split_ifs <;> simp_all only [or_true,not_true_eq_false,or_false,
      not_false_eq_true,zero_add,add_zero]
  rw [he]
  simp only [expectedValue_add]
  congr 1
  · cases win
    · simp only [A,Bool.false_eq_true,if_false,ev_const,expectedValue_ite_one]
    · rw [if_pos rfl,← expectedValue_ite_one,twoDraws,expectedValue_bind]
      simp only [expectedValue_map,A,if_true]
  · rw [S2795.Red.Gen.ev_swap fresh fresh B]
    apply expectedValue_congr_of_support
    intro a _
    by_cases h : reduce d a = target <;> simp only [B,h,if_true,if_false,ev_const,weighed]

theorem adaptive {m : ℕ} {price : ENNReal}
    (ht : ∀ S : Finset Node, S.card ≤ m → ∀ x,
      Pr[fun z => F z.1 ∉ S ∧ (F z.1 = x ∨ reduce d z.2 = target) | twoDraws] ≤
        price * Pr[fun a => F a ∉ S | fresh])
    {S : Finset Node} {s : Inspection} (hs : FreshUntil m S s) :
    weighed F d target true S s ≤ price * weighed F d target false S s := by
  induction hs with
  | done S => simp only [weighed,play,ite_self,ev_const,mul_zero,le_refl]
  | @test S x k _ hm _ ih =>
    rw [step,step,if_pos rfl,if_neg (by decide : ¬false = true),mul_add]
    apply add_le_add (ht S hm x)
    rw [← ev_const_mul]
    apply expectedValue_mono_of_support
    intro a _
    by_cases ha : reduce d a = target
    · rw [if_pos ha,if_pos ha,mul_zero]
    · rw [if_neg ha,if_neg ha]
      exact ih a

theorem terminal (i : ℕ) {s : Inspection} (hs : FreshUntil (2^118) ∅ s) :
    expectedValue fresh (fun u => play (halfOut i) guardRadix target true u s) ≤
      rate * expectedValue fresh (fun u => play (halfOut i) guardRadix target false u s) := by
  simpa only [weighed,Finset.notMem_empty,if_false] using
    adaptive (halfOut i) guardRadix target (fun S hm x => terminal_adjusted i S hm x target) hs

theorem chain (hd : d = chainRadix ∨ d = guardRadix)
    {s : Inspection} (hs : FreshUntil (2^113) ∅ s) :
    expectedValue fresh (fun u => play (reduce d) chainRadix target true u s) ≤
      (rate + fr 1 (40000 * 2^127)) *
        expectedValue fresh (fun u => play (reduce d) chainRadix target false u s) := by
  simpa only [weighed,Finset.notMem_empty,if_false] using
    adaptive (reduce d) chainRadix target (fun S hm x => chain_adjusted hd S hm x target) hs

end Inspection

theorem frac_strict {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hne : a*d < c*b) : fr a b < fr c d := by
  rw [fr_eq_coe a hb,fr_eq_coe c hd,ENNReal.coe_lt_coe,
    div_lt_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hb)
      (by exact_mod_cast Nat.pos_of_ne_zero hd)]
  exact_mod_cast hne

def lowInterval (m : ℕ) := (Finset.range m).image (BitVec.ofNat 129)

theorem mem_low (m : ℕ) (g : Node) :
    g ∈ lowInterval m ↔ g.toNat < m := by
  rw [lowInterval,Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le ..) (Finset.mem_range.mp hi)
  · intro h
    exact ⟨g.toNat, Finset.mem_range.mpr h,by simp⟩

theorem mass_low {m : ℕ} (hm : m ≤ 2^128) :
    Pr[fun a => halfOut 0 a ∈ lowInterval m | fresh] = fr m (2^128) := by
  have he : (fun a => halfOut 0 a ∈ lowInterval m) =
      fun a : Answer => a.toNat % 2^128 < m ∧ True := by
    funext x
    simp only [mem_low m,halfOut,Nat.zero_mod,Nat.mul_zero,and_true]
    have ht := (x.extractLsb' 0 128).isLt
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (lt_of_lt_of_le ht (by decide)),toNat_extract]
    simp
  rw [he,probEvent_uniform_toNat 256 (fun n => n % 2^128 < m ∧ True)]
  have hc := card_range_mul_filter (2^128) (fun i => i < m) (fun _ => True) (2^128)
  rw [← pow_add,card_true] at hc
  have hf : ((Finset.range (2^128)).filter (fun i => i < m)) = Finset.range m := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun h => ⟨h.trans_le hm,h⟩⟩
  rw [hc,hf,Finset.card_range]
  have hf' : (m*2^128)*2^128 = m * 2^(128+128) := by rw [mul_assoc,pow_add]
  exact le_antisymm (fr_le_fr (by decide) (by decide) hf'.le)
    (fr_le_fr (by decide) (by decide) hf'.ge)

theorem mass_remaining {m : ℕ} (hm : m ≤ 2^128) :
    Pr[fun a => halfOut 0 a ∉ lowInterval m | fresh] =
      fr (2^128-m) (2^128) := by
  have hk := probEvent_compl fresh (fun x => halfOut 0 x ∈ lowInterval m)
  rw [show Pr[⊥ | fresh] = 0 from probFailure_uniformSample _,tsub_zero,mass_low hm] at hk
  have hf := fr_ne_top m (by decide : 2^128 ≠ 0)
  have he : fr m (2^128) + fr (2^128-m) (2^128) = 1 := by
    rw [fr,fr,← ENNReal.add_div,← Nat.cast_add,Nat.add_sub_of_le hm]
    exact ENNReal.div_self (by norm_num) (by finiteness)
  exact le_antisymm (ENNReal.le_of_add_le_add_left hf (hk.trans he.symm).le)
    (ENNReal.le_of_add_le_add_left hf (hk.trans he.symm).ge)

/-- Even after assigning the entire per-query residual to the next
visit, a uniform charge on that visit alone cannot reach the proposed
2^127 limit. This example uses only the genuine-input part of the
immediate stopping event. -/
theorem no_uniform_step (target : Node) :
    ∃ (S : Finset Node) (x : Node), S.card < 2^127 ∧ x ∉ S ∧
      (rate + fr 1 (20000 * 2^127)) * Pr[fun a => halfOut 0 a ∉ S | fresh] <
        Pr[fun z => halfOut 0 z.1 ∉ S ∧
          (halfOut 0 z.1 = x ∨ reduce guardRadix z.2 = target) | twoDraws] := by
  let m := 31 * 2^122
  let x := BitVec.ofNat 129 m
  have hm : m ≤ 2^128 := by unfold m; decide
  have hx : x ∉ lowInterval m := by rw [mem_low m]; unfold x m; decide
  refine ⟨lowInterval m,x,lt_of_le_of_lt Finset.card_image_le ?_,hx,?_⟩
  · rw [Finset.card_range]; unfold m; decide
  have h1 : Pr[fun _ => True | fresh] = 1 :=
    probEvent_eq_one_iff.mpr ⟨probFailure_uniformSample _,fun _ _ => trivial⟩
  refine lt_of_lt_of_le ?_ (probEvent_mono (p := fun z => halfOut 0 z.1 = x ∧ True)
      (fun z _ h => ⟨h.1.symm ▸ hx,Or.inl h.1⟩))
  rw [joint_independent (fun u => halfOut 0 u = x) (fun _ => True),
    h1,mul_one,exact_low_half _ (by unfold x m; decide),mass_remaining hm,
    rate_frac,fr_add (by decide) (by decide),fr_product (by decide)]
  exact frac_strict (by decide) (by decide) (by unfold m; decide)


/-- Pointwise operations on all nine arguments of the live rate.
The isolated charge is removed before any of the averages. -/
noncomputable def withoutIsolated : RateFn := fun h t i P n f p a v =>
  outstanding h t i P n f p a v - ZeroMerge.isolatedFee h t i P n f p a v

theorem below_of_residual
    (hr : ∀ (a : Adversary sizes) (q : ℕ), 381547 ≤ q → q ≤ 2^127 →
      ∃ D, Covers a D ∧ Full D ∧
        total a q D withoutIsolated ≤
          total a q D allowance + ENNReal.ofReal ((q : ℝ) / (30000 * 2^127))) :
    BelowRoot := by
  let _ : Sub RateFn := ⟨fun g j b t i P q f p y v => g b t i P q f p y v - j b t i P q f p y v⟩
  let _ : Add RateFn := ⟨combine⟩
  let _ : Preorder RateFn := {
    le := fun g j => ∀ b t i P q f p y v, g b t i P q f p y v ≤ j b t i P q f p y v
    le_refl := fun _ _ _ _ _ _ _ _ _ _ => le_rfl
    le_trans := fun _ _ _ e d b t i P q f p y v => (e b t i P q f p y v).trans (d b t i P q f p y v) }
  refine residual_split Covers Full total outstanding allowance ZeroMerge.isolatedFee
    BelowRoot below_of_split ZeroMerge.isolated_paid ?_ total_add ?_ hr
  · intro a q D g j h
    exact total_mono a q D fun b t i P f p y v _ _ _ => h b t i P q f p y v
  · intro b t i P q f p y v
    exact le_tsub_add

#print axioms below_of_residual

namespace Adaptive
open scoped Classical
open S2795.Budgets (tableDraw)
variable {D : Finset Query}

noncomputable def runTable (g : D → Answer) : Run ask :=
  Contest.run (S2795.Budgets.extend D ∅ g)

theorem run_lookup (g : D → Answer) (b : Block) (a : D) (ha : a.val = asQuery b) :
    (runTable g).out (ask b) = g a := by
  change evalWithAnswerFn _ (S2795.Scheme.hQuery _) = _
  rw [S2795.Scheme.evalWithAnswerFn_hQuery, ← ha]
  change (if h : a.val ∈ D then g ⟨a.val,h⟩ else 0) = _
  exact dif_pos a.property

theorem run_local (hd : Full D) (u v : D → Answer) (b : Block)
    (he : ∀ a : D, a.val = asQuery b → u a = v a) :
    (runTable u).out (ask b) = (runTable v).out (ask b) := by
  let a : D := ⟨asQuery b,hd b⟩
  exact (run_lookup u b a rfl).trans ((he a rfl).trans (run_lookup v b a rfl).symm)

/-- Convert integer bills on the finite domain to the exact draw used by replay.
The budget can depend on every entry of the sampled hash. -/
theorem draw_bill (E : Hash → Prop) (bill : Hash → Nat) (den : Nat)
    (hd : den ≠ 0)
    (hc : (Finset.univ.filter fun g : D → Answer => E (S2795.Budgets.extend D ∅ g)).card * den ≤
      ∑ g : D → Answer, bill (S2795.Budgets.extend D ∅ g)) :
    Pr[E | drawHash D] ≤ expectedValue (drawHash D) fun h => fr (bill h) den := by
  let _ := S2795.Budgets.tableSampler D
  rw [drawHash,probEvent_bind_eq_expectedValue,expectedValue_bind]
  simp only [probEvent_pure,expectedValue_pure]
  simp only [tableDraw,expectedValue_def,
    tsum_fintype,probOutput_uniformSample,← Finset.mul_sum]
  apply mul_le_mul_right
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp only [fr,div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum]
  rw [← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hd))
    (Or.inl (ENNReal.natCast_ne_top _))).mpr
  exact_mod_cast hc

#print axioms run_lookup
#print axioms run_local
#print axioms draw_bill

noncomputable abbrev hashAt (u : D → Answer) := S2795.Budgets.extend D ∅ u

theorem hash_update (u : D → Answer) (a : D) (y : Answer) :
    hashAt (Function.update u a y) = Function.update (hashAt u) a.val y := by
  funext z
  by_cases h : z = a.val
  · subst z
    simp [hashAt,S2795.Budgets.extend,a.property]
  · rw [Function.update_of_ne h]
    by_cases hz : z ∈ D
    · have ha : (⟨z,hz⟩ : D) ≠ a := fun e => h (congrArg Subtype.val e)
      simp [hashAt,S2795.Budgets.extend,hz,Function.update_of_ne ha]
    · simp [hashAt,S2795.Budgets.extend,hz]

/-- The address, the reserved wires and the bill can all vary with the hash. -/
structure Redraw (D : Finset Query) where
  event : Hash → D → Prop
  upper : Hash → D → Finset Answer
  paid : Hash → Finset D
  seen : Hash → Finset D
  fee : Hash → D → Nat
  free : Hash → Nat
  rem : Nat

namespace Redraw
variable (c : Redraw D)

def hit (h : Hash) := ∃ a, c.event h a

def numerator (h : Hash) :=
  (∑ a ∈ c.paid h, c.fee h a) * 135 +
    (c.free h + c.rem / 28445) * ((2^59+135)*2^77)

noncomputable def rowsOf (e : Hash → D → Prop) (u : D → Answer) :=
  referenceRow runTable seed Finset.univ (fun g => e (hashAt g)) u

noncomputable def row (u : D → Answer) := rowsOf seed c.event u

structure Valid : Prop where
  targets : ∀ h (a : D), treeAddress a.val →
    ∃ t : UpperShape, ∀ y ∈ c.upper h a, t.passes y
  classify : ∀ h (a : D), c.event h a → treeAddress a.val ∨
    ∃ r i, i < 50 ∧ Consumes r i (fieldValue (genuine h seed r) i) a.val
  stable : ∀ h (a : D), treeAddress a.val → c.event h a →
    ∀ y, h a.val ∈ c.upper (Function.update h a.val y) a
  saved : ∀ u z, z ∈ Redraw.rowsOf seed c.event u → z.1 ∈ c.paid (hashAt u) →
    proper (hashAt (exchange runTable seed z.1.val (u,z.2)).1) seed z.1.val ∧
    ∃ r i x, i < 50 ∧ Consumes r i x z.1.val ∧
      (if i = 49 ∧ (r.depth i).val = 6 then 2^128 else chainCount) ≤ c.fee (hashAt u) z.1
  room : ∀ u,
    let h := hashAt u
    let rest := (Redraw.rowsOf seed c.event u).filter fun z => z.1 ∉ c.paid h
    let used := ((rest.filter fun z => z.1 ∈ c.seen h).image Prod.fst).card
    used ≤ c.free h ∧
    (rest.filter fun z => z.1 ∉ c.seen h).card * (135*2^179) ≤
      (c.free h - used + c.rem / 28445) * ((Finset.univ : Finset (D → Answer)).card * (2^59+135))

/-- The draw in onKeys_hash. Both proper-wire obligations are discharged
on the exchanged hash using the full split and the genuine verifier. -/
theorem funded_draw (hd : Full D) (hc : c.Valid seed) :
    Pr[c.hit | drawHash D] ≤
      expectedValue (drawHash D) fun h => fr (c.numerator h) (135*2^256) := by
  apply draw_bill _ _ _ (by decide)
  unfold hit numerator
  have eqFilter : (Finset.univ.filter fun u : D → Answer => c.hit (hashAt u)) =
      (Finset.univ.filter fun u : D → Answer => ∃ a, c.event (hashAt u) a) := by
    ext; simp only [Finset.mem_filter,hit]
  unfold hit hashAt at eqFilter
  rw [eqFilter]
  refine (funded_average (D := D) (call := ask) runTable seed Finset.univ (run_local hd) run_lookup
    (fun u => c.event (hashAt u)) (fun _ => Finset.mem_univ _) hd
    (fun u => c.upper (hashAt u)) (fun u => c.paid (hashAt u))
    (fun u => c.seen (hashAt u)) (fun u => c.fee (hashAt u))
    (fun u => c.free (hashAt u)) c.rem
    (fun u => proper (hashAt u) seed) ?_ ?_ (fun u => hc.targets (hashAt u))
    (fun u => hc.classify (hashAt u)) ?_ (by exact hc.saved) (by exact hc.room))
  · intro u s hs x y b d h₁ h₂
    exact (Ring.source _ _ hs h₁).trans (Ring.source _ _ hs h₂).symm
  · intro u r i hi
    obtain ⟨z,hz,hcons⟩ := field_read (hashAt u) r (genuine (hashAt u) seed r) i hi
    exact ⟨z,verifier (hashAt u) seed r z hz,hcons⟩
  · intro u a ht he y
    have h₁ : hashAt u a.val = u a := by
      change (if h : a.val ∈ D then u ⟨a.val,h⟩ else 0) = _
      exact dif_pos a.property
    rw [hash_update,← h₁]
    exact hc.stable _ a ht he y

#print axioms hash_update
#print axioms funded_draw
end Redraw

open Bgs4.Ext2899.R97 (ev_swap)

/-- Sampling the plan before the hash lets the strategy, fibres and values
be functions of the hash and common randomness. Only the distribution
of the plans must be fixed at a given key. -/
theorem plan_price (plans : ProbComp (Redraw D)) (hd : Full D)
    (valid : ∀ c ∈ support plans, Redraw.Valid seed c)
    (left right : Hash → ENNReal)
    (cover : ∀ h ∈ support (drawHash D),
      left h + expectedValue plans (fun c => fr (c.numerator h) (135*2^256)) ≤
      right h + Pr[fun c => c.hit h | plans]) :
    expectedValue (drawHash D) left ≤ expectedValue (drawHash D) right := by
  have hprice :
      (expectedValue (drawHash D) fun h => Pr[fun c => c.hit h | plans]) ≤
      expectedValue (drawHash D) fun h =>
        expectedValue plans fun c => fr (c.numerator h) (135*2^256) := by
    simp only [← expectedValue_ite_one]
    rw [ev_swap,ev_swap (drawHash D) plans]
    apply expectedValue_mono_of_support
    intro c hc
    rw [expectedValue_ite_one]
    exact Redraw.funded_draw seed c hd (valid c hc)
  have finite : (expectedValue (drawHash D) fun h => Pr[fun c => c.hit h | plans]) ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    rw [← ev_const (drawHash D) 1]
    exact expectedValue_mono_of_support fun _ _ => probEvent_le_one
  apply ENNReal.le_of_add_le_add_right finite
  refine (add_le_add le_rfl hprice).trans ?_
  rw [← expectedValue_add,← expectedValue_add]
  exact expectedValue_mono_of_support cover

/-- A sufficient condition on the actual two live terms. The residual
is available once, across all the charged addresses together. -/
def PlanBound (adv : Adversary sizes) (q : Nat) (D : Finset Query) (seed : Seed) : Prop :=
  ∃ plans : ProbComp (Redraw D),
    (∀ c ∈ support plans, Redraw.Valid seed c) ∧
    ∀ h ∈ support (drawHash D),
      live h adv seed q withoutIsolated +
        expectedValue plans (fun c => fr (c.numerator h) (135*2^256)) ≤
      (live h adv seed q allowance + ENNReal.ofReal ((q : ℝ) / (30000 * 2^127))) +
        Pr[fun c => c.hit h | plans]

theorem below_of_plans
    (cert : ∀ (adv : Adversary sizes) (q : Nat), 381547 ≤ q → q ≤ 2^127 →
      ∃ D, Covers adv D ∧ Full D ∧ ∀ seed, PlanBound adv q D seed) : BelowRoot := by
  apply below_of_residual
  intro a q hlo hhi
  obtain ⟨D,hc,hd,plans⟩ := cert a q hlo hhi
  refine ⟨D,hc,hd,?_⟩
  rw [total,total,onKeys_hash,onKeys_hash]
  let ε := ENNReal.ofReal ((q : ℝ) / (30000 * 2^127))
  let keys := ($ᵗ SecretKey : ProbComp SecretKey)
  change (expectedValue keys fun k => expectedValue (drawHash D) fun h =>
    live h a (S2795.skSeedOf k) q withoutIsolated) ≤
    (expectedValue keys fun k => expectedValue (drawHash D) fun h =>
    live h a (S2795.skSeedOf k) q allowance) + ε
  rw [← ev_const keys ε,← expectedValue_add]
  apply expectedValue_mono_of_support
  intro k _
  obtain ⟨m,hv,he⟩ := plans (S2795.skSeedOf k)
  rw [← ev_const (drawHash D) ε,← expectedValue_add]
  exact plan_price (S2795.skSeedOf k) m hd hv _ _ he

#print axioms plan_price
#print axioms below_of_plans
/-- A genuine external input outside the isolated merge case. Keep the
downstream property for comparing earlier signatures after a redraw. -/
theorem residual_contact {p : Script} (hp : p ∈ support (strategies adv (rootPK h t)))
    (hit : withoutIsolated h t seed P n f p a v ≠ 0) :
    ¬ Win h seed t n a f v P p ∧
    (Upper h seed t n a f v P p ∨
      ∃ (d : Digest) (i : Nat) (b : Block), i < 50 ∧
        asQuery b ∈ externalQueries h t a f v seed P p n LIFETIME ∧
        proper h seed (asQuery b) ∧
        Consumes d.route i (fieldValue (genuine h seed d.route) i) (asQuery b) ∧
        Downstream h a v P (shadow h t a f v seed P p [] 0).log d.route i
          (fieldValue (genuine h seed d.route) i) ∧
        savedFee b = fr (if i = 49 ∧ (d.route.depth i).val = 6 then 2^128 else chainCount)
          (2^256)) := by
  classical
  let z := shadow h t a f v seed P p [] 0
  let sd := digests a v P z.log
  have hw : (Upper h seed t n a f v P p ∨ MissingCut h t a f v seed P n p) ∧
      ¬ Win h seed t n a f v P p := by
    by_contra hn
    apply hit
    rw [withoutIsolated,outstanding,unitCost,if_neg hn,zero_tsub]
  refine ⟨hw.2,hw.1.imp_right ?_⟩
  intro hm
  have hn : ¬ ZeroMerge.isolated sd := by
    intro hs
    apply hit
    have hi : Succeeds n z ∧ ZeroMerge.isolated sd := ⟨hm.1,hs⟩
    unfold sd z at hi
    simp only [withoutIsolated,outstanding,ZeroMerge.isolatedFee,unitCost,
      if_pos hw,if_pos hi,tsub_self]
  obtain ⟨hs,w,x,c,d,ho,hk,_,hv,hx,hm⟩ := hm
  have choose : ∃ i < 50, ¬available (histAt sd d.1) d.route i (d.route.depth i) ∧
      ¬(i = 0 ∧ (d.route.depth i).val = 0) := by
    by_contra hf
    obtain ⟨i,hi,hu⟩ := hm
    have he : i = 0 ∧ (d.route.depth i).val = 0 := by
      by_contra hne
      exact hf ⟨i,hi,hu,hne⟩
    obtain ⟨rfl,hd⟩ := he
    rw [show d.route.depth 0 = 0 from Fin.ext hd] at hu
    apply hn
    refine ⟨d,hu,?_⟩
    intro j hj hj'
    by_contra hbad
    exact hf ⟨j,hj',hbad,fun h => (Nat.ne_of_gt hj) h.1⟩
  obtain ⟨i,hi,hu,hne⟩ := choose
  obtain ⟨q,hq,hc⟩ := field_read h d.route x.2.1 i hi
  have hex := fts_probe h seed t adv n a f v P hp hs ho hk hq
  obtain ⟨b,rfl,hb⟩ := funded d.route hi hc
  have hx' : x.2.1 = genuine h seed d.route := hx
  rw [hx'] at hq hc
  refine ⟨d,i,b,hi,hex,verifier h seed d.route _ hq,hc,?_,?_⟩
  · have con : Consistent (tableSign h t a v seed P) z.log :=
      trace_consistent (base h f v) _ p [] 0 (by simp [Consistent])
    intro e he sig he'
    obtain ⟨g,hg,y,hy,hg'⟩ := signed_fields h t a v seed P z.log con e he sig he'
    refine ⟨g,hg,y,hy,?_⟩
    intro j hj hsame
    have hlt := missing_depth hu hg hsame
    refine ⟨hlt,?_⟩
    rw [hg' j hj,genuine,field_value seed (Contest.run h) d.route i hi]
    exact (forward_chain seed (Contest.run h) hj hsame.symm hlt.le).symm
  · rw [hb.resolve_right hne,fieldFee]
    by_cases h0 : i = 49 ∧ d.route.depth i = 6
    · rw [if_pos h0,if_pos (show i = 49 ∧ (d.route.depth i).val = 6 by
        exact ⟨h0.1,by rw [h0.2]; rfl⟩)]
      apply le_antisymm <;> exact fr_le_fr (by decide) (by decide) (by decide)
    · rw [if_neg h0,if_neg (show ¬(i = 49 ∧ (d.route.depth i).val = 6) from
        fun e => h0 ⟨e.1,Fin.ext e.2⟩)]
      rfl

#print axioms residual_contact

/-- A test is retained if the entire answer fibre of requested hits
can be covered by one upper shape. The witness may depend on all other
answers. No regularity of the request as a function of the hash is needed. -/
def Fits (want : Hash → D → Prop) (h : Hash) (a : D) : Prop :=
  ∃ t : UpperShape, ∀ y, want (Function.update h a.val y) a → t.passes y

noncomputable def fibre (want : Hash → D → Prop) (h : Hash) (a : D) : Finset Answer :=
  Finset.univ.filter fun y => Fits want h a ∧ want (Function.update h a.val y) a

theorem fibre_shape (want : Hash → D → Prop) (h : Hash) (a : D) :
    ∃ t : UpperShape, ∀ y ∈ fibre want h a, t.passes y := by
  by_cases hf : Fits want h a
  · obtain ⟨t,ht⟩ := hf
    exact ⟨t,fun y hy => ht y (Finset.mem_filter.mp hy).2.2⟩
  exact ⟨.leaf 0,fun _ hy => (hf (Finset.mem_filter.mp hy).2.1).elim⟩

theorem fibre_stable (want : Hash → D → Prop) (h : Hash) (a : D) (y : Answer) :
    h a.val ∈ fibre want (Function.update h a.val y) a ↔ Fits want h a ∧ want h a := by
  simp only [fibre,Finset.mem_filter,Finset.mem_univ,true_and,Fits,
    Function.update_idem,Function.update_eq_self]

#print axioms fibre_shape
#print axioms fibre_stable

namespace Redraw

/-- Exact successful auxiliary mass, rounded up once per reference
table. Even a single address can have many successful auxiliary tables. -/
private theorem affordable (D : Finset Query) (k : Nat) :
    ∃ n : Nat, k * (135*2^179) ≤
      n * ((Finset.univ : Finset (D → Answer)).card * (2^59+135)) := by
  refine ⟨k * (135*2^179),Nat.le_mul_of_pos_right _ ?_⟩
  exact Nat.mul_pos (Finset.card_pos.mpr Finset.univ_nonempty) (by decide)

noncomputable def units (D : Finset Query) (k : Nat) : Nat :=
  Nat.find (affordable D k)

theorem units_iff (k n : Nat) :
    units D k ≤ n ↔ k * (135*2^179) ≤
      n * ((Finset.univ : Finset (D → Answer)).card * (2^59+135)) :=
  ⟨fun hn => (Nat.find_spec (affordable D k)).trans (Nat.mul_le_mul_right _ hn),
   fun h => Nat.find_min' (affordable D k) h⟩

variable (c : Redraw D)

noncomputable def unpaid (u : D → Answer) :=
  (Redraw.rowsOf seed c.event u).filter fun z => z.1 ∉ c.paid (hashAt u)

noncomputable def observed (u : D → Answer) :=
  ((c.unpaid seed u).filter fun z => z.1 ∈ c.seen (hashAt u)).image Prod.fst

noncomputable def unseen (u : D → Answer) :=
  (c.unpaid seed u).filter fun z => z.1 ∉ c.seen (hashAt u)

noncomputable def settle : Redraw D :=
  { c with rem := 0, free := fun h =>
      let u : D → Answer := fun a => h a.val
      (c.observed seed u).card + units D (c.unseen seed u).card }

theorem settle_free (u : D → Answer) :
    (c.settle seed).free (hashAt u) =
      (c.observed seed u).card + units D (c.unseen seed u).card := by
  have ht : (fun a : D => hashAt u a.val) = u := by
    funext a
    exact dif_pos a.property
  simp only [settle,ht]

theorem settle_room (u : D → Answer) :
    (c.observed seed u).card ≤ (c.settle seed).free (hashAt u) ∧
    (c.unseen seed u).card * (135*2^179) ≤
      ((c.settle seed).free (hashAt u) - (c.observed seed u).card + 0 / 28445) *
        ((Finset.univ : Finset (D → Answer)).card * (2^59+135)) := by
  rw [settle_free,Nat.add_sub_cancel_left,Nat.zero_div,Nat.add_zero]
  exact ⟨Nat.le_add_right _ _,(units_iff _ _).mp le_rfl⟩

#print axioms units_iff
#print axioms settle_room
end Redraw

/-- The mass charge never exceeds one unit per distinct unseen
address, even for a choice of addresses depending on the auxiliary table. -/
theorem Redraw.subset_le (c : Redraw D) (hd : Full D) (hc : c.Valid seed)
    (u : D → Answer) (s : Finset (D × (D → Answer))) (hs : s ⊆ c.unseen seed u) :
    Redraw.units D s.card ≤ (s.image Prod.fst).card := by
  rw [Redraw.units_iff]
  refine mixed_count (D := D) (call := ask) runTable seed u Finset.univ
    (c.upper (hashAt u)) (run_local hd) run_lookup (fun _ b _ _ _ => hd b)
    (fun _ _ _ _ => Finset.mem_univ _) ?_ _ _ (fun z hz => Finset.mem_image_of_mem _ hz)
    (fun _ _ => Finset.mem_univ _) ?_
  · intro a ht
    obtain ⟨target,pass⟩ := hc.targets _ a ht
    exact upper_shape_price target _ pass
  · rintro ⟨a,v⟩ hz
    have he : c.event (hashAt (exchange runTable seed a.val (u,v)).1) a :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hs hz)).1).1).2
    rcases hc.classify _ a he with ht|hi
    · refine Or.inl ⟨ht,?_⟩
      have hh := hc.stable _ a ht he (u a)
      rw [tree_exchange runTable seed a ht,hash_update,Function.update_self,
        Function.update_idem] at hh
      have ha : hashAt u a.val = u a := dif_pos a.property
      rwa [← ha,Function.update_eq_self] at hh
    · exact Or.inr hi

#print axioms Redraw.subset_le

theorem Redraw.unseen_le (c : Redraw D) (hd : Full D) (hc : c.Valid seed)
    (u : D → Answer) :
    Redraw.units D (c.unseen seed u).card ≤ ((c.unseen seed u).image Prod.fst).card :=
  Redraw.subset_le seed c hd hc u _ (fun _ hz => hz)

#print axioms Redraw.unseen_le

theorem Redraw.settle_valid (c : Redraw D)
    (targets : ∀ h (a : D), treeAddress a.val →
      ∃ t : UpperShape, ∀ y ∈ c.upper h a, t.passes y)
    (classify : ∀ h (a : D), c.event h a → treeAddress a.val ∨
      ∃ r i, i < 50 ∧ Consumes r i (fieldValue (genuine h seed r) i) a.val)
    (stable : ∀ h (a : D), treeAddress a.val → c.event h a →
      ∀ y, h a.val ∈ c.upper (Function.update h a.val y) a)
    (saved : ∀ u z, z ∈ Redraw.rowsOf seed c.event u → z.1 ∈ c.paid (hashAt u) →
      proper (hashAt (exchange runTable seed z.1.val (u,z.2)).1) seed z.1.val ∧
      ∃ r i x, i < 50 ∧ Consumes r i x z.1.val ∧
        (if i = 49 ∧ (r.depth i).val = 6 then 2^128 else chainCount) ≤ c.fee (hashAt u) z.1)
    : (c.settle seed).Valid seed := by
  refine ⟨targets,classify,stable,?_,?_⟩
  · intro u z hz hp
    rw [show (c.settle seed).event = c.event from rfl] at hz
    exact saved u z hz hp
  · intro u
    rw [show (c.settle seed).event = c.event from rfl]
    have hr := c.settle_room seed u
    unfold Redraw.observed Redraw.unseen Redraw.unpaid at hr
    exact hr

#print axioms Redraw.settle_valid

/-- A deterministic trace can request any hash-dependent family of
successful addresses and reserve any of the visited non-tree cells. -/
structure Trace (D : Finset Query) where
  want : Hash → D → Prop
  seen : Hash → Finset D
  reserve : Hash → Finset D

namespace Trace
variable (p : Trace D)

noncomputable def wireCost (a : Query) : Nat :=
  if ∃ b, asQuery b = a ∧ savedFee b = fr (2^128) (2^256) then 2^128 else chainCount

theorem wire_le (b : Block) (x : Prop) [Decidable x]
    (he : savedFee b = fr (if x then 2^128 else chainCount) (2^256)) :
    (if x then 2^128 else chainCount) ≤ wireCost (asQuery b) := by
  unfold wireCost
  by_cases hx : x
  · rw [if_pos hx] at he ⊢
    rw [if_pos (show ∃ z, asQuery z = asQuery b ∧ savedFee z = fr (2^128) (2^256)
      from ⟨b,rfl,he⟩)]
  · rw [if_neg hx]
    split <;> decide

noncomputable def raw : Redraw D where
  event h a := p.want h a ∧ ((treeAddress a.val ∧ Fits p.want h a) ∨
    (proper h seed a.val ∧ ∃ r i, i < 50 ∧
      Consumes r i (fieldValue (genuine h seed r) i) a.val ∧
      (if i = 49 ∧ (r.depth i).val = 6 then 2^128 else chainCount) ≤ wireCost a.val))
  upper := fibre p.want
  paid h := (p.reserve h).filter fun a => ¬ treeAddress a.val
  seen := p.seen
  fee _ a := wireCost a.val
  free _ := 0
  rem := 0

noncomputable def plan := (p.raw seed).settle seed

theorem valid : (p.plan seed).Valid seed := by
  refine Redraw.settle_valid seed (p.raw seed) (fun h a _ => fibre_shape p.want h a) ?_ ?_ ?_
  · intro h a he
    rcases he.2 with ⟨ht,_⟩|⟨_,r,i,hi,hc,_⟩
    · exact Or.inl ht
    · exact Or.inr ⟨r,i,hi,hc⟩
  · intro h a ht he y
    apply (fibre_stable p.want h a y).mpr
    rcases he with ⟨hw,⟨_,hf⟩|⟨_,r,i,_,hc,_⟩⟩
    · exact ⟨hf,hw⟩
    · exact (tree_not_input ht hc).elim
  · intro u z hz hp
    have he : (p.raw seed).event (hashAt (exchange runTable seed z.1.val (u,z.2)).1) z.1 :=
      (Finset.mem_filter.mp hz).2
    rcases he.2 with ⟨ht,_⟩|⟨hproper,r,i,hi,hc,hcost⟩
    · exact ((Finset.mem_filter.mp hp).2 ht).elim
    · exact ⟨hproper,r,i,_,hi,hc,hcost⟩

#print axioms wire_le
#print axioms valid
end Trace

/-- A strategy outcome retains its whole external list even in a losing
run. This is the reference list used after an exchange. -/
abbrev Visits := List Query × Bool × Option Query
abbrev Targets (D : Finset Query) := Hash → D → UpperShape

def treeTest (T : Targets D) (h : Hash) (a : D) : Prop :=
  (T (Function.update h a.val 0) a).passes (h a.val)

def opportunity (T : Targets D) (h : Hash) (xs : List Query) :=
  ∃ a : D, a.val ∈ xs ∧ treeAddress a.val ∧ treeTest T h a

/-- Exclude addresses that already have a probe, root or reserved
payment. Any successful exchange outside this list still enters unseen. -/
noncomputable def availableVisits (D : Finset Query) (xs : List Query) :=
  D.attach.filter fun a => a.val ∈ xs ∧ a.val ∉ probes xs ∧
    a.val ∉ (reserved h seed xs).image asQuery ∧ ∀ r, rootWire r ≠ a.val

theorem available_count (xs : List Query) :
    (availableVisits h seed D xs).card ≤
      xs.length - (probes xs).card - (rootPairs t xs).card - (reserved h seed xs).card := by
  let ys := (reserved h seed xs).image asQuery
  let zs := (availableVisits h seed D xs).image Subtype.val
  have hd : Disjoint (probes xs) ys := by
    rw [Finset.disjoint_left]
    intro q hq hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    have hg := (reserved_plain h seed xs z hz).1.1
    obtain ⟨-,k,m,he⟩ := Finset.mem_filter.mp hq
    rw [← he,Budget.salt_tag] at hg
    exact (by decide : ¬5 ≤ 2) hg
  have hd' : Disjoint (probes xs ∪ ys) zs := by
    rw [Finset.disjoint_left]
    intro q hq hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_,_,hp,hr,_⟩ := Finset.mem_filter.mp ha
    exact (Finset.mem_union.mp hq).elim hp hr
  have hc : (probes xs ∪ ys ∪ zs).card + (rootPairs t xs).card ≤ xs.length := by
    refine separate_card xs _ _ rootWire rootWire_inj ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_union.mp hi with hy|hz
      · rcases Finset.mem_union.mp hy with hp|hy
        · exact List.mem_toFinset.mp (Finset.mem_filter.mp hp).1
        · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
          exact (reserved_plain h seed xs z hz).2
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp ha).2.1
    · unfold rootPairs
      exact paid_mem _ rootWire (nodes t.pair) xs
    · intro r hr
      rcases Finset.mem_union.mp hr with hy|hz
      · rcases Finset.mem_union.mp hy with hp|hy
        · obtain ⟨-,k,m,he⟩ := Finset.mem_filter.mp hp
          exact salt_separate r k m he
        · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hy
          exact root_plain r (reserved_plain h seed xs z hz).1 he
      · obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp ha).2.2.2.2 r he.symm
  rw [Finset.card_union_of_disjoint hd',Finset.card_union_of_disjoint hd] at hc
  unfold ys zs at hc
  rw [Finset.card_image_of_injective _ query_inj,
    Finset.card_image_of_injective _ Subtype.val_injective] at hc
  omega

#print axioms available_count

noncomputable def requests (T : Targets D) (v : Hash → Visits) : Trace D where
  want h a := (v h).2.1 = true ∧ a.val ∈ (v h).1 ∧
    (treeAddress a.val → treeTest T h a ∧ (v h).2.2 = none) ∧
    (¬treeAddress a.val → (v h).2.2 = some a.val)
  seen h := availableVisits h seed D (v h).1
  reserve h := D.attach.filter fun a => ∃ b ∈ reserved h seed (v h).1,
    asQuery b = a.val ∧ savedFee b = fr (Trace.wireCost a.val) (2^256)

theorem requests_fit (T : Targets D) (v : Hash → Visits) (a : D)
    (ht : treeAddress a.val) : Fits (requests seed T v).want h a := by
  refine ⟨T (Function.update h a.val 0) a,?_⟩
  intro y hy
  simpa only [treeTest,Function.update_idem,Function.update_self] using (hy.2.2.1 ht).1

def contact (T : Targets D) (h : Hash) (w : Visits) :=
  w.2.1 = true ∧ ((w.2.2 = none ∧ opportunity T h w.1) ∨
    ∃ a : D, w.2.2 = some a.val ∧ a.val ∈ w.1 ∧ proper h seed a.val ∧ ∃ r i, i < 50 ∧
      Consumes r i (fieldValue (genuine h seed r) i) a.val ∧
      (if i = 49 ∧ (r.depth i).val = 6 then 2^128 else chainCount) ≤ Trace.wireCost a.val)

theorem requests_hit (T : Targets D) (v : Hash → Visits)
    (hc : contact seed T h (v h)) : ((requests seed T v).plan seed).hit h := by
  rcases hc with ⟨ha,⟨hn,a,hx,ht,hy⟩|⟨a,hs,hx,hp,r,i,hi,hc,hw⟩⟩
  · exact ⟨a,⟨ha,hx,fun _ => ⟨hy,hn⟩,fun hf => (hf ht).elim⟩,
      Or.inl ⟨ht,requests_fit h seed T v a ht⟩⟩
  · exact ⟨a,⟨ha,hx,fun ht => (tree_not_input ht hc).elim,fun _ => hs⟩,
      Or.inr ⟨hp,r,i,hi,hc,hw⟩⟩

/-- Select only one genuine downstream input on a residual run.
An upper event never requests an input, even when some genuine
fields were also visited during its execution. -/
def Eligible (p : Script) (q : Query) :=
  ∃ (d : Digest) (i : Nat) (b : Block), q = asQuery b ∧ i < 50 ∧
    asQuery b ∈ externalQueries h t a f v seed P p n LIFETIME ∧
    proper h seed (asQuery b) ∧
    Consumes d.route i (fieldValue (genuine h seed d.route) i) (asQuery b) ∧
    Downstream h a v P (shadow h t a f v seed P p [] 0).log d.route i
      (fieldValue (genuine h seed d.route) i) ∧
    savedFee b = fr (if i = 49 ∧ (d.route.depth i).val = 6 then 2^128 else chainCount)
      (2^256)

noncomputable def selectInput (p : Script) : Option Query :=
  if Upper h seed t n a f v P p then none
  else if he : ∃ q, Eligible h seed t n a f v P p q then some he.choose else none

noncomputable def visits (p : Script) : Visits :=
  (externalQueries h t a f v seed P p n LIFETIME,
    decide (withoutIsolated h t seed P n f p a v ≠ 0), selectInput h seed t n a f v P p)

noncomputable def missed (T : Targets D) : RateFn := fun h t i P n f p a v =>
  unitCost (withoutIsolated h t i P n f p a v ≠ 0 ∧ Upper h i t n a f v P p ∧
    ¬ opportunity T h (externalQueries h t a f v i P p n LIFETIME))

theorem visits_cover (T : Targets D) (hd : Full D) {p : Script}
    (hp : p ∈ support (strategies adv (rootPK h t))) :
    withoutIsolated h t seed P n f p a v ≤
      missed T h t seed P n f p a v + unitCost (contact seed T h (visits h seed t n a f v P p)) := by
  have hone : withoutIsolated h t seed P n f p a v ≤ 1 := by
    apply le_trans tsub_le_self
    unfold outstanding unitCost
    split <;> simp
  by_cases ha : withoutIsolated h t seed P n f p a v = 0
  · rw [ha]; exact zero_le
  have active : (visits h seed t n a f v P p).2.1 = true := decide_eq_true ha
  by_cases hm : Upper h seed t n a f v P p ∧
      ¬ opportunity T h (externalQueries h t a f v seed P p n LIFETIME)
  · apply hone.trans
    unfold missed unitCost
    rw [if_pos (And.intro ha hm)]
    exact le_self_add
  have hit : contact seed T h (visits h seed t n a f v P p) := by
    refine ⟨active,?_⟩
    by_cases hu : Upper h seed t n a f v P p
    · refine Or.inl ⟨?_,by_contra fun hn => hm ⟨hu,hn⟩⟩
      simp only [visits,selectInput,if_pos hu]
    obtain ⟨d,i,b,hi,hx,hpr,hc,hs,hw⟩ :=
      (residual_contact h seed t adv n a f v P hp ha).2.resolve_left hu
    have hex : ∃ q, Eligible h seed t n a f v P p q :=
      ⟨_,d,i,b,rfl,hi,hx,hpr,hc,hs,hw⟩
    obtain ⟨r,j,c,he,hj,hy,hp',hc',_,hw'⟩ := hex.choose_spec
    refine Or.inr ⟨⟨asQuery c,hd c⟩,?_,hy,hp',r.route,j,hj,hc',Trace.wire_le c _ hw'⟩
    simp only [visits,selectInput,if_neg hu,dif_pos hex,he]
  apply hone.trans
  rw [unitCost,if_pos hit]
  exact le_add_self

#print axioms requests_fit
#print axioms requests_hit
#print axioms visits_cover



noncomputable def sampleAt : ProbComp Visits :=
  fiberDraw (pool h seed t) (topTarget t) >>= fun f =>
  strategies adv (rootPK h t) >>= fun p =>
  salts >>= fun a =>
  valueDraw (pool h seed t) (topTarget t) >>= fun v =>
  pure (visits h seed t n a f v P p)

theorem sample_price (T : Targets D) :
    Pr[contact seed T h | sampleAt h seed t adv n P] =
      average h t adv seed (fun f p a v =>
        unitCost (contact seed T h (visits h seed t n a f v P p))) := by
  simp only [sampleAt,average,probEvent_bind_eq_expectedValue,probEvent_pure,unitCost]

theorem at_cover (T : Targets D) (hd : Full D) :
    average h t adv seed (withoutIsolated h t seed P n) ≤
      average h t adv seed (missed T h t seed P n) +
        Pr[contact seed T h | sampleAt h seed t adv n P] := by
  rw [sample_price,← average_add]
  unfold average
  refine expectedValue_mono_of_support fun f _ =>
    expectedValue_mono_of_support fun p hs =>
    expectedValue_mono_of_support fun a _ =>
    expectedValue_mono_of_support fun v _ => ?_
  exact visits_cover h seed t adv n a f v P T hd hs

/-- Use the same active average for every factor. The representation
is selected before the choice of upper targets. -/
def Represents (u : Contest.Top) (params : Bgs4.Ext2899.R97.Prm Counter Digest) :=
  ∀ g : RateFn, live h adv seed n g = average h u adv seed (g h u seed params n)

noncomputable def sampleVisits : ProbComp Visits :=
  if hp : ∃ u params, Represents h seed adv n u params then
    sampleAt h seed hp.choose adv n hp.choose_spec.choose
  else pure ([],false,none)

theorem sample_cover (T : Targets D) (hd : Full D) :
    live h adv seed n withoutIsolated ≤ live h adv seed n (missed T) +
      Pr[contact seed T h | sampleVisits h seed adv n] := by
  by_cases hp : ∃ u params, Represents h seed adv n u params
  · have he := hp.choose_spec.choose_spec
    rw [he withoutIsolated,he (missed T),sampleVisits,dif_pos hp]
    exact at_cover h seed _ adv n _ T hd
  · have hz := (live_cases h seed adv n).resolve_right hp
    rw [hz]
    exact zero_le

theorem tab_event {I B : Type} [Finite I] [DecidableEq I] [Inhabited B]
    (m : I → ProbComp B) (i : I) (e : B → Prop) :
    Pr[fun w => e (w i) | S2795.Security.Proj.tab m] = Pr[e | m i] := by
  have he := marginal m i (fun x => pure x)
  rw [bind_pure] at he
  rw [← probEvent_evalSPMF (p := e) (mx := m i),← he,probEvent_evalSPMF,
    ← map_eq_pure_bind,probEvent_map]
  rfl

theorem drawn {h : Hash} (hx : h ∈ support (drawHash D)) :
    hashAt (D := D) (fun a => h a.val) = h := by
  obtain ⟨u,_,hu⟩ := support_bind_exists hx
  change h ∈ support (pure (hashAt u) : ProbComp Hash) at hu
  simp only [support_pure,Set.mem_singleton_iff] at hu
  subst h
  apply congrArg (hashAt (D := D))
  funext a
  exact dif_pos a.property

#print axioms sample_cover
#print axioms tab_event
#print axioms drawn

/-- Keep the strategy, fibre, salts and values fixed inside a sampled
function. The replay itself still runs against its argument hash. -/
abbrev Tape := Hash → Visits

noncomputable def tapeAt : ProbComp Tape :=
  fiberDraw (pool h seed t) (topTarget t) >>= fun f =>
  strategies adv (rootPK h t) >>= fun p =>
  salts >>= fun a =>
  valueDraw (pool h seed t) (topTarget t) >>= fun v =>
  pure (fun g => visits g seed t n a f v P p)

noncomputable def tape : ProbComp Tape :=
  if hp : ∃ u params, Represents h seed adv n u params then
    tapeAt h seed hp.choose adv n hp.choose_spec.choose
  else pure (fun _ => ([],false,none))

theorem tape_eval :
    (fun w : Tape => w h) <$> tape h seed adv n = sampleVisits h seed adv n := by
  unfold tape sampleVisits
  split
  · simp only [tapeAt,sampleAt,map_eq_pure_bind,bind_assoc,pure_bind]
  · simp

/-- Hashes with the same tape law use one common coordinate. -/
noncomputable def slot {I : Type} (m : I → ProbComp Tape) (i : I) :=
  Classical.choose (show ∃ j, 𝒮[m j] = 𝒮[m i] from ⟨i,rfl⟩)

theorem slot_law {I : Type} (m : I → ProbComp Tape) (i : I) :
    𝒮[m (slot m i)] = 𝒮[m i] :=
  Classical.choose_spec (show ∃ j, 𝒮[m j] = 𝒮[m i] from ⟨i,rfl⟩)

theorem slot_same {I : Type} (m : I → ProbComp Tape) (i j : I)
    (he : 𝒮[m i] = 𝒮[m j]) : slot m i = slot m j := by
  unfold slot
  have same (p q : I → Prop) (hp : ∃ x, p x) (hq : ∃ x, q x) (eq : p = q) :
      hp.choose = hq.choose := by subst q; rfl
  apply same
  funext x
  rw [he]

noncomputable def tapes (D : Finset Query) (u : D → Answer) :=
  tape (hashAt u) seed adv n

noncomputable def replayTape (w : (D → Answer) → Tape) (g : Hash) : Visits :=
  w (slot (tapes seed adv n D) (fun a => g a.val)) g

theorem replay_event {g : Hash} (hg : g ∈ support (drawHash D)) (e : Visits → Prop) :
    Pr[fun w => e (replayTape seed adv n w g) | S2795.Security.Proj.tab (tapes seed adv n D)] =
      Pr[e | sampleVisits g seed adv n] := by
  let m := tapes seed adv n D
  let i := fun a : D => g a.val
  have hm : m i = tape g seed adv n := by unfold m tapes i; rw [drawn hg]
  rw [← tape_eval,probEvent_map,← hm]
  refine (tab_event m (slot m i) (fun w => e (w g))).trans ?_
  rw [← probEvent_evalSPMF,slot_law,probEvent_evalSPMF]
  rfl

#print axioms tape_eval
#print axioms slot_same
#print axioms replay_event

/-- One joint distribution over deterministic traces of every finite
table. The marginal at each sampled hash agrees with its replay. -/
noncomputable def visitPlans (T : Targets D) : ProbComp (Redraw D) :=
  (fun w : (D → Answer) → Tape =>
    (requests seed T (replayTape seed adv n w)).plan seed) <$>
    S2795.Security.Proj.tab (tapes seed adv n D)

theorem visitPlans_valid (T : Targets D) :
    ∀ c ∈ support (visitPlans seed adv n T), c.Valid seed := by
  intro c hc
  rw [visitPlans,support_map,Set.mem_image] at hc
  obtain ⟨w,_,rfl⟩ := hc
  exact Trace.valid seed _

theorem visitPlans_cover (T : Targets D) (hd : Full D) (hx : h ∈ support (drawHash D)) :
    live h adv seed n withoutIsolated ≤ live h adv seed n (missed T) +
      Pr[fun c => c.hit h | visitPlans seed adv n T] := by
  refine (sample_cover h seed adv n T hd).trans (add_le_add le_rfl ?_)
  rw [← replay_event seed adv n hx,visitPlans,probEvent_map]
  exact probEvent_mono fun w _ hw =>
    requests_hit h seed T (replayTape seed adv n w) hw

#print axioms visitPlans_valid
#print axioms visitPlans_cover

noncomputable def visitCharge (T : Targets D) :=
  live h adv seed n (missed T) +
    expectedValue (visitPlans seed adv n T) (fun c => fr (c.numerator h) (135*2^256))

/-- Price the residual on a full domain for any target assignment.
Only the two terms of visitCharge remain to be budgeted. -/
theorem visit_price (T : Targets D) (hd : Full D) :
    (expectedValue (drawHash D) fun g => live g adv seed n withoutIsolated) ≤
      expectedValue (drawHash D) fun g => visitCharge g seed adv n T := by
  apply plan_price seed (visitPlans seed adv n T) hd (visitPlans_valid seed adv n T)
  intro g hg
  unfold visitCharge
  rw [add_right_comm (live g adv seed n (missed T))]
  exact add_le_add (visitPlans_cover g seed adv n T hd hg) le_rfl

theorem plans_of_charge (T : Targets D) (hd : Full D)
    (budget : ∀ g ∈ support (drawHash D), visitCharge g seed adv n T ≤
      live g adv seed n allowance + ENNReal.ofReal ((n : ℝ) / (30000 * 2^127))) :
    PlanBound adv n D seed := by
  refine ⟨visitPlans seed adv n T,visitPlans_valid seed adv n T,?_⟩
  intro g hg
  refine (add_le_add (visitPlans_cover g seed adv n T hd hg) le_rfl).trans ?_
  rw [add_right_comm]
  exact add_le_add (budget g hg) le_rfl

/-- An averaged alternative to PlanBound. No pointwise budget on a
particular hash or seed is needed. -/
theorem visit_total (T : Seed → Targets D) (hd : Full D) :
    total adv n D withoutIsolated ≤ onKeys D (fun g i => visitCharge g i adv n (T i)) := by
  rw [total,onKeys_hash,onKeys_hash]
  exact expectedValue_mono_of_support fun k _ =>
    visit_price (S2795.skSeedOf k) adv n _ hd

theorem below_of_visit_charge
    (budget : ∀ (a : Adversary sizes) (q : Nat), 381547 ≤ q → q ≤ 2^127 →
      ∃ (D : Finset Query) (T : Seed → Targets D), Covers a D ∧ Full D ∧
      onKeys D (fun g i => visitCharge g i a q (T i)) ≤
        total a q D allowance + ENNReal.ofReal ((q : ℝ) / (30000 * 2^127))) :
    BelowRoot := by
  apply below_of_residual
  intro a q hlo hhi
  obtain ⟨D,T,hc,hd,hb⟩ := budget a q hlo hhi
  exact ⟨D,hc,hd,(visit_total a q T hd).trans hb⟩

#print axioms plans_of_charge
#print axioms visit_total
#print axioms below_of_visit_charge

theorem split_numerator (k j : Nat) :
    fr (k * 135 + j * ((2^59+135)*2^77)) (135*2^256) =
      fr k (2^256) + rate * j := by
  have a : fr (k * 135) (135*2^256) = fr k (2^256) := by
    apply le_antisymm <;> apply fr_le_fr (by decide) (by decide) <;> apply le_of_eq <;> ring
  have b : fr (j * ((2^59+135)*2^77)) (135*2^256) = rate * j := by
    rw [rate_frac,show (j : ENNReal) = fr j 1 by simp [fr],fr_product (by decide)]
    apply le_antisymm <;> apply fr_le_fr (by decide) (by decide) <;> apply le_of_eq <;> ring
  rw [← a,← b]
  simp only [fr,Nat.cast_add,div_eq_mul_inv,add_mul]

noncomputable def credit (D : Finset Query) (w : Visits) :=
  rate * (availableVisits h seed D w.1).card +
    ∑ b ∈ reserved h seed w.1, savedFee b

theorem credit_allowance (D : Finset Query) (p : Script) :
    credit h seed D (visits h seed t n a f v P p) ≤ allowance h t seed P n f p a v := by
  unfold credit allowance combine remaining
  dsimp only [visits]
  refine add_le_add (mul_le_mul_right (Nat.cast_le.mpr (available_count h seed t _)) _) ?_
  simp only [reserved,Finset.sum_filter,aggregate,saving,scaleFee,offer,unitCost,
    mul_ite,mul_one,mul_zero]
  exact le_rfl

theorem paid_cost (T : Targets D) (w : Hash → Visits) :
    let c := (requests seed T w).raw seed
    fr (∑ a ∈ c.paid h, c.fee h a) (2^256) ≤ ∑ b ∈ reserved h seed (w h).1, savedFee b := by
  dsimp only
  let s := ((requests seed T w).raw seed).paid h
  have saved (a : D) (ha : a ∈ s) :
      ∃ b ∈ reserved h seed (w h).1, asQuery b = a.val ∧
        savedFee b = fr (Trace.wireCost a.val) (2^256) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  choose! b hb he hv using saved
  have hi : Set.InjOn b s := by
    intro x hx y hy hxy
    exact Subtype.ext ((he x hx).symm.trans ((congrArg asQuery hxy).trans (he y hy)))
  calc
    _ = ∑ z ∈ s.image b, savedFee z := by
      rw [Finset.sum_image hi]
      simp only [fr,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
      exact Finset.sum_congr rfl fun a ha => (hv a ha).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      exact hb a ha) (fun _ _ _ => zero_le)

#print axioms split_numerator
#print axioms credit_allowance
#print axioms paid_cost

/-- A credited cell with no successful auxiliary pair releases one
unit. Use it against the entire unseen mass before charging excess. -/
noncomputable def Redraw.deficit (c : Redraw D) (u : D → Answer) :=
  Redraw.units D (c.unseen seed u).card -
    ((c.seen (hashAt u)).card - (c.observed seed u).card)

noncomputable def extra (T : Targets D) (w : Hash → Visits) :=
  rate * (((requests seed T w).raw seed).deficit seed (fun a : D => h a.val))

theorem Redraw.obs_le (c : Redraw D) (u : D → Answer) :
    (c.observed seed u).card ≤ (c.seen (hashAt u)).card := by
  apply Finset.card_le_card
  intro a ha
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
  exact (Finset.mem_filter.mp hz).2

theorem num_allowance (k j r x y z : Nat) (hf : j = x+y) (hr : r = 0) (ho : x ≤ z) :
    fr (k * 135 + (j + r / 28445) * ((2^59+135)*2^77)) (135*2^256) ≤
      (rate * z + fr k (2^256)) + rate * (y - (z-x) : Nat) := by
  rw [split_numerator,hr,hf,Nat.zero_div,Nat.add_zero,
    add_comm (rate * _ : ENNReal) (fr _ _),add_assoc,← mul_add,← Nat.cast_add]
  have le : x+y ≤ z+(y-(z-x)) := by omega
  exact add_le_add le_rfl (mul_le_mul_right (Nat.cast_le.mpr le) _)

theorem Redraw.price_at (c : Redraw D) (u : D → Answer) :
    fr ((c.settle seed).numerator (hashAt u)) (135*2^256) ≤
      (rate * (c.seen (hashAt u)).card +
        fr (∑ a ∈ c.paid (hashAt u), c.fee (hashAt u) a) (2^256)) +
        rate * c.deficit seed u := by
  unfold Redraw.numerator Redraw.deficit
  exact num_allowance (∑ a ∈ c.paid (hashAt u), c.fee (hashAt u) a) _ (c.settle seed).rem
    _ _ _ (c.settle_free seed u) rfl (c.obs_le seed u)

theorem Redraw.settle_price (c : Redraw D) (hx : h ∈ support (drawHash D)) :
    fr ((c.settle seed).numerator h) (135*2^256) ≤
      (rate * (c.seen h).card + fr (∑ a ∈ c.paid h, c.fee h a) (2^256)) +
        rate * c.deficit seed (fun a : D => h a.val) := by
  have he := c.price_at seed (fun a : D => h a.val)
  rw [drawn hx] at he
  exact he

theorem Redraw.deficit_le (c : Redraw D) (u : D → Answer) (k : Nat) :
    c.deficit seed u ≤ k ↔
      (c.unseen seed u).card * (135*2^179) ≤
        (k + ((c.seen (hashAt u)).card - (c.observed seed u).card)) *
          ((Finset.univ : Finset (D → Answer)).card * (2^59+135)) := by
  rw [Redraw.deficit,Nat.sub_le_iff_le_add,Redraw.units_iff]

#print axioms Redraw.deficit_le

theorem bill_split (T : Targets D) (w : Hash → Visits) (hx : h ∈ support (drawHash D)) :
    fr (((requests seed T w).plan seed).numerator h) (135*2^256) ≤
      credit h seed D (w h) + extra h seed T w := by
  refine (Redraw.settle_price h seed ((requests seed T w).raw seed) hx).trans ?_
  exact add_le_add (add_le_add le_rfl (paid_cost h seed T w)) le_rfl

#print axioms bill_split

theorem sample_credit (D : Finset Query) :
    expectedValue (sampleVisits h seed adv n) (credit h seed D) ≤ live h adv seed n allowance := by
  by_cases hp : ∃ u params, Represents h seed adv n u params
  · rw [hp.choose_spec.choose_spec allowance,sampleVisits,dif_pos hp]
    simp only [sampleAt,expectedValue_bind,expectedValue_pure,average]
    refine expectedValue_mono_of_support fun f _ =>
      expectedValue_mono_of_support fun p _ =>
      expectedValue_mono_of_support fun a _ =>
      expectedValue_mono_of_support fun v _ => ?_
    exact credit_allowance h seed _ n a f v _ D p
  · rw [sampleVisits,dif_neg hp,expectedValue_pure]
    have ha : availableVisits h seed D [] = ∅ := by
      ext; simp [availableVisits]
    have hr : reserved h seed [] = ∅ := by ext; simp [reserved]
    simp [credit,ha,hr]

theorem tab_value {I B : Type} [Finite I] [DecidableEq I] [Inhabited B]
    (m : I → ProbComp B) (i : I) (e : B → ENNReal) :
    (expectedValue (S2795.Security.Proj.tab m) fun w => e (w i)) = expectedValue (m i) e := by
  have he := marginal m i (fun x => pure x)
  rw [bind_pure] at he
  simpa only [expectedValue_bind,expectedValue_pure] using ev_same he e

#print axioms sample_credit
#print axioms tab_value

theorem replay_value {g : Hash} (hg : g ∈ support (drawHash D)) (e : Visits → ENNReal) :
    (expectedValue (S2795.Security.Proj.tab (tapes seed adv n D))
      fun w => e (replayTape seed adv n w g)) =
      expectedValue (sampleVisits g seed adv n) e := by
  let m := tapes seed adv n D
  let i := fun a : D => g a.val
  have hm : m i = tape g seed adv n := by unfold m tapes i; rw [drawn hg]
  rw [← tape_eval,expectedValue_map,← hm]
  exact (tab_value m (slot m i) (fun w => e (w g))).trans (ev_same (slot_law m i) _)

#print axioms replay_value

noncomputable def excess (T : Targets D) :=
  live h adv seed n (missed T) +
    expectedValue (S2795.Security.Proj.tab (tapes seed adv n D))
      (fun w => extra h seed T (replayTape seed adv n w))

theorem charge_le (T : Targets D) (hx : h ∈ support (drawHash D)) :
    visitCharge h seed adv n T ≤ live h adv seed n allowance + excess h seed adv n T := by
  have hc := sample_credit h seed adv n D
  rw [← replay_value seed adv n hx] at hc
  rw [visitCharge,visitPlans,expectedValue_map,excess,add_left_comm (live h adv seed n allowance)]
  apply add_le_add le_rfl
  refine le_trans ?_ (add_le_add hc le_rfl)
  rw [← expectedValue_add]
  exact expectedValue_mono_of_support fun w _ =>
    bill_split h seed T (replayTape seed adv n w) hx

#print axioms charge_le

/-- The only additional budget in this reduction is for missed upper
events and successful auxiliary pairs outside the reference credits. -/
theorem below_of_excess
    (budget : ∀ (a : Adversary sizes) (q : Nat), 381547 ≤ q → q ≤ 2^127 →
      ∃ (D : Finset Query) (T : Seed → Targets D), Covers a D ∧ Full D ∧
      onKeys D (fun g i => excess g i a q (T i)) ≤
        ENNReal.ofReal ((q : ℝ) / (30000 * 2^127))) : BelowRoot := by
  apply below_of_visit_charge
  intro a q hlo hhi
  obtain ⟨D,T,hc,hd,hb⟩ := budget a q hlo hhi
  refine ⟨D,T,hc,hd,le_trans ?_ (add_le_add le_rfl hb)⟩
  rw [total,← onKeys_add,onKeys_hash,onKeys_hash]
  exact expectedValue_mono_of_support fun k _ =>
    expectedValue_mono_of_support fun g hg =>
      charge_le g (S2795.skSeedOf k) a q _ hg

#print axioms below_of_excess

/-- The concrete excess calculation can use a bound on the number of
distinct unpaid addresses over successful exchanges. -/
theorem Trace.excess_count (p : Trace D) (hd : Full D) (u : D → Answer) :
    Redraw.units D ((p.raw seed).unseen seed u).card ≤
      (((p.raw seed).unseen seed u).image Prod.fst).card := by
  have hv := Redraw.unseen_le seed (p.plan seed) hd (p.valid seed) u
  unfold Redraw.unseen Redraw.unpaid at hv ⊢
  rw [show (p.plan seed).event = (p.raw seed).event from rfl,
    show (p.plan seed).seen = (p.raw seed).seen from rfl,
    show (p.plan seed).paid = (p.raw seed).paid from rfl] at hv
  exact hv

#print axioms Trace.excess_count

theorem Represents.unique {t' : Contest.Top} {P' : Bgs4.Ext2899.R97.Prm Counter Digest}
    (ht : Represents h seed adv n t P) (ht' : Represents h seed adv n t' P') :
    t = t' ∧ P = P' := by
  let g : RateFn := fun _ u _ params _ _ _ _ _ => unitCost (t = u ∧ P = params)
  have he := (ht g).symm.trans (ht' g)
  simp only [g,average,ev_const] at he
  by_contra hn
  simp only [unitCost,true_and,if_true,if_neg hn] at he
  exact one_ne_zero he

theorem tape_of_rep (hr : Represents h seed adv n t P) :
    tape h seed adv n = tapeAt h seed t adv n P := by
  have ex : ∃ u params, Represents h seed adv n u params := ⟨t,P,hr⟩
  have eq := Represents.unique h seed t adv n P hr ex.choose_spec.choose_spec
  unfold tape
  exact (dif_pos ex).trans (congrArg₂ (fun u params => tapeAt h seed u adv n params)
    eq.1.symm eq.2.symm)

theorem tape_active (ht : evalWithAnswerFn h (makeTopM seed) = some t)
    (hp : (pool h seed t).Nonempty) :
    tape h seed adv n = tapeAt h seed t adv n (det hp (topTarget t) (pure false)) :=
  tape_of_rep h seed t adv n (det hp (topTarget t) (pure false)) (live_eq h t adv seed n ht hp)

theorem det_same {x y : Finset Pos} (hx : x.Nonempty) (hy : y.Nonempty) (he : x = y) :
    det hx (topTarget t) (pure false) = det hy (topTarget t) (pure false) := by
  subst y
  rfl

theorem tapeAt_same (g : Hash) (he : pool h seed t = pool g seed t)
    (hk : rootPK h t = rootPK g t) :
    tapeAt h seed t adv n P = tapeAt g seed t adv n P := by
  unfold tapeAt
  rw [he,hk]

theorem same_tape (g : Hash)
    (ht : evalWithAnswerFn h (makeTopM seed) = some t)
    (hg : evalWithAnswerFn g (makeTopM seed) = some t)
    (hp : (pool h seed t).Nonempty) (he : pool h seed t = pool g seed t)
    (hk : rootPK h t = rootPK g t) :
    tape h seed adv n = tape g seed adv n := by
  have hp' : (pool g seed t).Nonempty := he ▸ hp
  have hd := det_same t hp hp' he
  exact (tape_active h seed t adv n ht hp).trans
    ((congrArg (tapeAt h seed t adv n) hd).trans
      ((tapeAt_same h seed t adv n _ g he hk).trans
        (tape_active g seed t adv n hg hp').symm))

#print axioms Represents.unique
#print axioms tape_active
#print axioms same_tape

/-- Equality of all visible responses up to the first test of q. The
continuation is chosen by the reference table. A sign request with no
signatures left stops the run. -/
def prefixAgrees (q : Query) (b c : Hash) (s r : Signer) : Script → Nat → Nat → Prop
  | .finish _, _, _ => True
  | .hash _ _, 0, _ => True
  | .hash y k, m+1, sr => y = q ∨
      (b y = c y ∧ prefixAgrees q b c s r (k (b y)) m sr)
  | .sign _ _, 0, _ => True
  | .sign _ _, _+1, 0 => True
  | .sign x k, m+1, sr+1 =>
      s x = r x ∧ prefixAgrees q b c s r (k (s x)) m sr

theorem prefix_visit (q : Query) (b c : Hash) (s r : Signer) (p : Script) (m sr : Nat)
    (ha : address q = none) (ok : prefixAgrees q b c s r p m sr) :
    q ∈ others b s p m sr ↔ q ∈ others c r p m sr := by
  induction p generalizing m sr with
  | finish => simp only [other_fin]
  | sign x k ih =>
    cases m with
    | zero => rfl
    | succ m =>
      cases sr with
      | zero => rfl
      | succ sr =>
        rw [prefixAgrees] at ok
        rw [other_sign,other_sign,← ok.1]
        exact ih _ m sr ok.2
  | hash y k ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [prefixAgrees] at ok
      rw [other_hash,other_hash]
      rcases ok with rfl|⟨he,ok⟩
      · simp [ha]
      rw [← he]
      have h₁ := ih (b y) m sr ok
      cases address y <;> simp only [Option.elim_none,Option.elim_some,List.mem_cons,h₁]

theorem selected_support {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D))) (u : D → Answer) :
    w (slot (tapes seed adv n D) u) ∈ support (tape (hashAt u) seed adv n) := by
  let m := tapes seed adv n D
  change w (slot m u) ∈ support (m u)
  rw [mem_support_iff,← probOutput_evalSPMF,← slot_law m u,probOutput_evalSPMF,← mem_support_iff]
  exact S2795.Security.Proj.mem_support_tab hw _

theorem tape_script {τ : Tape} (hτ : τ ∈ support (tapeAt h seed t adv n P)) :
    ∃ (f : Fibers) (p : Script) (a : Message → Answer) (v : Values),
      p ∈ support (strategies adv (rootPK h t)) ∧
      ∀ g, τ g = visits g seed t n a f v P p := by
  unfold tapeAt at hτ
  obtain ⟨f,_,h₁⟩ := support_bind_exists hτ
  obtain ⟨p,hp,h₂⟩ := support_bind_exists h₁
  obtain ⟨a,_,h₃⟩ := support_bind_exists h₂
  obtain ⟨v,_,h₄⟩ := support_bind_exists h₃
  simp only [support_pure,Set.mem_singleton_iff] at h₄
  exact ⟨f,p,a,v,hp,fun g => congrFun h₄ g⟩

#print axioms prefix_visit
#print axioms selected_support
#print axioms tape_script

theorem tape_at_table (u : D → Answer) (w : (D → Answer) → Tape) :
    replayTape seed adv n w (hashAt u) =
      w (slot (tapes seed adv n D) u) (hashAt u) := by
  have eq : (fun a : D => hashAt u a.val) = u := by
    funext a
    exact dif_pos a.property
  rw [replayTape,eq]

/-- There is a common supported script and common response data.
This does not assume that the signatures themselves agree. -/
theorem shared_script (u z : D → Answer) {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)))
    (hu : evalWithAnswerFn (hashAt u) (makeTopM seed) = some t)
    (hz : evalWithAnswerFn (hashAt z) (makeTopM seed) = some t)
    (hp : (pool (hashAt u) seed t).Nonempty)
    (he : pool (hashAt u) seed t = pool (hashAt z) seed t)
    (hk : rootPK (hashAt u) t = rootPK (hashAt z) t) :
    let params := det hp (topTarget t) (pure false)
    ∃ (f : Fibers) (p : Script) (a : Message → Answer) (v : Values),
      p ∈ support (strategies adv (rootPK (hashAt u) t)) ∧
      replayTape seed adv n w (hashAt u) = visits (hashAt u) seed t n a f v params p ∧
      replayTape seed adv n w (hashAt z) = visits (hashAt z) seed t n a f v params p := by
  have ht := same_tape (hashAt u) seed t adv n (hashAt z) hu hz hp he hk
  have eq : slot (tapes seed adv n D) u = slot (tapes seed adv n D) z := by
    apply slot_same
    unfold tapes
    rw [ht]
  have hs := selected_support seed adv n hw u
  rw [tape_active (hashAt u) seed t adv n hu hp] at hs
  obtain ⟨f,p,a,v,hp',hτ⟩ := tape_script (hashAt u) seed t adv n _ hs
  refine ⟨f,p,a,v,hp',?_,?_⟩
  · rw [tape_at_table]
    exact hτ _
  · rw [tape_at_table,← eq]
    exact hτ _

#print axioms shared_script

/-- Reference requests before the first test of q. Keep the two kinds
of visible answers separate. Both budgets stop this list. -/
noncomputable def prior (q : Query) (b : Hash) (s : Signer) :
    Script → Nat → Nat → List (Query ⊕ Message)
  | .finish _, _, _ => []
  | .hash _ _, 0, _ => []
  | .hash y k, m+1, sr => if y = q then [] else
      Sum.inl y :: prior q b s (k (b y)) m sr
  | .sign _ _, 0, _ => []
  | .sign _ _, _+1, 0 => []
  | .sign x k, m+1, sr+1 => Sum.inr x :: prior q b s (k (s x)) m sr

theorem prior_agrees (q : Query) (b c : Hash) (s r : Signer) (p : Script) (m sr : Nat)
    (hb : ∀ y, Sum.inl y ∈ prior q b s p m sr → y ≠ q → b y = c y)
    (hs : ∀ x, Sum.inr x ∈ prior q b s p m sr → s x = r x) :
    prefixAgrees q b c s r p m sr := by
  induction p generalizing m sr with
  | finish => simp [prefixAgrees]
  | sign x k ih =>
    cases m with
    | zero => trivial
    | succ m =>
      cases sr with
      | zero => trivial
      | succ sr =>
        rw [prefixAgrees]
        simp only [prior] at hb hs
        exact ⟨hs x List.mem_cons_self, ih _ m sr
          (fun y hy => hb y (List.mem_cons_of_mem _ hy))
          (fun y hy => hs y (List.mem_cons_of_mem _ hy))⟩
  | hash y k ih =>
    cases m with
    | zero => trivial
    | succ m =>
      rw [prefixAgrees]
      by_cases hy : y = q
      · exact Or.inl hy
      simp only [prior,if_neg hy] at hb hs
      exact Or.inr ⟨hb y List.mem_cons_self hy, ih _ m sr
        (fun z hz => hb z (List.mem_cons_of_mem _ hz))
        (fun z hz => hs z (List.mem_cons_of_mem _ hz))⟩

theorem external_address (q : Query) (b : Hash) (s : Signer) (p : Script) (m sr : Nat)
    (hq : q ∈ others b s p m sr) : address q = none := by
  induction p generalizing m sr with
  | finish => simp [other_fin] at hq
  | sign x k ih =>
    cases m with
    | zero => exact (List.not_mem_nil hq).elim
    | succ m =>
      cases sr with
      | zero => exact (List.not_mem_nil hq).elim
      | succ sr => exact ih (s x) m sr hq
  | hash y k ih =>
    cases m with
    | zero => exact (List.not_mem_nil hq).elim
    | succ m =>
      rw [other_hash] at hq
      cases he : address y with
      | none =>
        rw [he,Option.elim_none,List.mem_cons] at hq
        rcases hq with rfl|h₁
        · exact he
        · exact ih _ m sr h₁
      | some z =>
        rw [he,Option.elim_some] at hq
        exact ih _ m sr hq

def diverges (g : Hash) (q : Query) (p : Script) :=
  let s := tableSign h t a v seed P
  let xs := prior q (base h f v) s p n LIFETIME
  (∃ y, Sum.inl y ∈ xs ∧ y ≠ q ∧ address y = none ∧ h y ≠ g y) ∨
    ∃ x, Sum.inr x ∈ xs ∧ s x ≠ tableSign g t a v seed P x

theorem new_external (g : Hash) (q : Query) (p : Script)
    (hf : q ∉ externalQueries h t a f v seed P p n LIFETIME)
    (hg : q ∈ externalQueries g t a f v seed P p n LIFETIME) :
    diverges h seed t n a f v P g q p := by
  by_contra hn
  have ha := external_address q (base g f v) (tableSign g t a v seed P) p n LIFETIME hg
  apply hf
  refine (prefix_visit q (base h f v) (base g f v) (tableSign h t a v seed P)
    (tableSign g t a v seed P) p n LIFETIME ha ?_).mpr hg
  apply prior_agrees
  · intro y hy hne
    cases he : address y with
    | none =>
      rw [base_none _ _ _ he,base_none _ _ _ he]
      exact by_contra fun hchange => hn (Or.inl ⟨y,hy,hne,he,hchange⟩)
    | some z => rw [← (address_iff ..).mp he,base_at,base_at]
  · intro x hx
    exact by_contra fun hchange => hn (Or.inr ⟨x,hx,hchange⟩)

#print axioms new_external

/-- A changed hash response away from the tested query can only
come from one of the producer wires selected on the original table. -/
theorem producer_change (u z : D → Answer) (q y : Query)
    (hne : y ≠ q)
    (hy : hashAt u y ≠ hashAt (exchange runTable seed q (u,z)).1 y) :
    ∃ r i x, i < 50 ∧ Consumes r i x q ∧
      asQuery (producerWire (runTable u) r seed i) = y := by
  by_contra hn
  have no : ¬ redrawAt runTable seed q u y := fun h => h.elim hne hn
  apply hy
  by_cases hm : y ∈ D
  · simp only [hashAt,S2795.Budgets.extend,dif_pos hm,exchange,if_neg no]
  · simp only [hashAt,S2795.Budgets.extend,dif_neg hm]

/-- A changed signature in the reference prefix or an earlier query
at one of the producer sites. All data refer to the same script. -/
def sensitive (u z : D → Answer) (q : Query) :=
  let b := hashAt u
  let g := hashAt (exchange runTable seed q (u,z)).1
  ∃ (f : Fibers) (p : Script) (a : Message → Answer) (v : Values),
    p ∈ support (strategies adv (rootPK b t)) ∧
    let s := tableSign b t a v seed P
    let xs := prior q (base b f v) s p n LIFETIME
    (∃ y, Sum.inl y ∈ xs ∧ y ≠ q ∧ address y = none ∧ b y ≠ g y ∧
      ∃ r i x, i < 50 ∧ Consumes r i x q ∧
        asQuery (producerWire (runTable u) r seed i) = y) ∨
    ∃ x, Sum.inr x ∈ xs ∧ s x ≠ tableSign g t a v seed P x

theorem new_sensitive (u z : D → Answer) (q : Query)
    {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)))
    (hu : evalWithAnswerFn (hashAt u) (makeTopM seed) = some t)
    (hp : (pool (hashAt u) seed t).Nonempty) :
    let b := hashAt u
    let g := hashAt (exchange runTable seed q (u,z)).1
    evalWithAnswerFn g (makeTopM seed) = some t →
    pool b seed t = pool g seed t → rootPK b t = rootPK g t →
    q ∉ (replayTape seed adv n w b).1 → q ∈ (replayTape seed adv n w g).1 →
    sensitive seed t adv n (det hp (topTarget t) (pure false)) u z q := by
  intro b g hg he hk hf hx
  obtain ⟨f,p,a,v,hs,hr,hg'⟩ :=
    shared_script seed t adv n u (exchange runTable seed q (u,z)).1 hw hu hg hp he hk
  unfold b at hf
  unfold g at hx
  rw [hr] at hf
  rw [hg'] at hx
  refine ⟨f,p,a,v,hs,?_⟩
  rcases new_external b seed t n a f v (det hp (topTarget t) (pure false)) g q p hf hx with
    ⟨y,hy,hn,ha,hc⟩|hsig
  · exact Or.inl ⟨y,hy,hn,ha,hc,producer_change seed u z q y hn hc⟩
  · exact Or.inr hsig

#print axioms producer_change
#print axioms new_sensitive

theorem tree_signature (u z : D → Answer) (q : Query) (ht : treeAddress q)
    (hs : sensitive seed t adv n P u z q) :
    let b := hashAt u
    let g := hashAt (exchange runTable seed q (u,z)).1
    ∃ (f : Fibers) (p : Script) (a : Message → Answer) (v : Values),
      p ∈ support (strategies adv (rootPK b t)) ∧
      ∃ x, Sum.inr x ∈ prior q (base b f v) (tableSign b t a v seed P) p n LIFETIME ∧
        tableSign b t a v seed P x ≠ tableSign g t a v seed P x := by
  obtain ⟨f,p,a,v,hp,hc⟩ := hs
  refine ⟨f,p,a,v,hp,?_⟩
  rcases hc with ⟨_,_,_,_,_,_,_,_,_,hw,_⟩|hchange
  · exact (tree_not_input ht hw).elim
  · exact hchange

/-- Exclude auxiliary tables that neither alter the active context
nor change the visible reference prefix. A visit already in the
reference list is charged only if both reference credits exclude it. -/
def exposed (u : D → Answer) (hp : (pool (hashAt u) seed t).Nonempty)
    (w : (D → Answer) → Tape) (T : Targets D) (x : D) :=
  let b := hashAt u
  let v := replayTape seed adv n w
  let c := requests seed T v
  x ∉ c.seen b ∧ x ∉ (c.raw seed).paid b ∧
    ∃ z : D → Answer, let g := hashAt (exchange runTable seed x.val (u,z)).1
      c.want g x ∧
      (x.val ∈ (v b).1 ∨ evalWithAnswerFn g (makeTopM seed) ≠ some t ∨
       pool b seed t ≠ pool g seed t ∨ rootPK b t ≠ rootPK g t ∨
       sensitive seed t adv n (det hp (topTarget t) (pure false)) u z x.val)

theorem unseen_exposed (u : D → Answer) (hp : (pool (hashAt u) seed t).Nonempty)
    (hu : evalWithAnswerFn (hashAt u) (makeTopM seed) = some t)
    {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D))) (T : Targets D) :
    let c := (requests seed T (replayTape seed adv n w)).raw seed
    (c.unseen seed u).image Prod.fst ⊆ D.attach.filter (exposed seed t adv n u hp w T) := by
  intro c x hx
  obtain ⟨⟨x,z⟩,hz,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hf,hr⟩ := Finset.mem_filter.mp hz
  obtain ⟨hv,hn⟩ := Finset.mem_filter.mp hf
  let b := hashAt u
  let g := hashAt (exchange runTable seed x.val (u,z)).1
  have he : c.event g x := (Finset.mem_filter.mp hv).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hr,hn,z,he.1,?_⟩
  by_cases hx : x.val ∈ (replayTape seed adv n w b).1
  · exact Or.inl hx
  right
  by_cases hg : evalWithAnswerFn g (makeTopM seed) = some t
  · right
    by_cases hpool : pool b seed t = pool g seed t
    · right
      by_cases hk : rootPK b t = rootPK g t
      · exact Or.inr (new_sensitive seed t adv n u z x.val hw hu hp hg hpool hk hx he.1.2.1)
      · exact Or.inl hk
    · exact Or.inl hpool
  · exact Or.inl hg

theorem excess_exposed (u : D → Answer) (hp : (pool (hashAt u) seed t).Nonempty)
    (hu : evalWithAnswerFn (hashAt u) (makeTopM seed) = some t)
    {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D))) (T : Targets D)
    (hd : Full D) :
    Redraw.units D ((((requests seed T (replayTape seed adv n w)).raw seed).unseen seed u).card) ≤
      (D.attach.filter (exposed seed t adv n u hp w T)).card :=
  (Trace.excess_count seed (requests seed T (replayTape seed adv n w)) hd u).trans
    (Finset.card_le_card (unseen_exposed seed t adv n u hp hu hw T))

#print axioms tree_signature
#print axioms unseen_exposed
#print axioms excess_exposed

/-- For a changed result, some read on the original run differs.
This also covers exchanges at multiple producer sites. -/
theorem changed_read_on_reference (g : Hash) {α : Type} (p : OracleComp HashSpec α)
    (hc : evalWithAnswerFn h p ≠ evalWithAnswerFn g p) :
    ∃ y ∈ asked h p, h y ≠ g y := by
  induction p using OracleComp.inductionOn with
  | pure x => exact (hc rfl).elim
  | query_bind y k ih =>
    by_cases he : h y = g y
    · change evalWithAnswerFn h (k (h y)) ≠ evalWithAnswerFn g (k (g y)) at hc
      rw [← he] at hc
      obtain ⟨z,hz,hne⟩ := ih (h y) hc
      exact ⟨z,List.mem_cons_of_mem _ hz,hne⟩
    · exact ⟨y,List.mem_cons_self,he⟩

theorem signature_read (g : Hash) (x : Message)
    (hc : tableSign h t a v seed P x ≠ tableSign g t a v seed P x) :
    ∃ i d, firstPair a v P x = some (i,d) ∧
      ∃ y ∈ asked h (attemptM seed t (counterNonce i) d), h y ≠ g y := by
  unfold tableSign reconstitute at hc
  cases he : firstPair a v P x with
  | none => rw [he] at hc; exact (hc rfl).elim
  | some z =>
    obtain ⟨i,d⟩ := z
    refine ⟨i,d,rfl,changed_read_on_reference h g _ ?_⟩
    rw [he] at hc
    change reply (treeHash h) seed t i d ≠ reply (treeHash g) seed t i d at hc
    rw [reply_tree,reply_tree] at hc
    intro eq
    apply hc
    unfold reply
    rw [eq]

/-- For an upper-tree query the exchange changes no producer.
A new visit on a common live context forces the tested address
itself into the signing reads of a prior reference message. -/
theorem tree_prior_read (u z : D → Answer) (q : Query) (ht : treeAddress q)
    (hs : sensitive seed t adv n P u z q) :
    let b := hashAt u
    ∃ (f : Fibers) (p : Script) (a : Message → Answer) (v : Values),
      p ∈ support (strategies adv (rootPK b t)) ∧
      ∃ x, Sum.inr x ∈ prior q (base b f v) (tableSign b t a v seed P) p n LIFETIME ∧
        ∃ i d, firstPair a v P x = some (i,d) ∧
          q ∈ asked b (attemptM seed t (counterNonce i) d) := by
  obtain ⟨f,p,a,v,hp,x,hx,hchange⟩ := tree_signature seed t adv n P u z q ht hs
  obtain ⟨i,d,hfirst,y,hy,hne⟩ := signature_read (hashAt u) seed t a v P _ x hchange
  have he : y = q := by
    by_contra hn
    obtain ⟨_,_,_,_,hw,_⟩ := producer_change seed u z q y hn hne
    exact tree_not_input ht hw
  exact ⟨f,p,a,v,hp,x,hx,i,d,hfirst,he ▸ hy⟩

#print axioms signature_read
#print axioms tree_prior_read

/-- One full rate per 28445 queries fits the exact margin left by
the isolated-merge payment. -/
theorem deficit_room (k : Nat) (hk : k ≤ n / 28445) :
    rate * k ≤ ENNReal.ofReal ((n : ℝ) / (30000 * 2^127)) := by
  have hn : 28445*k ≤ n := by omega
  have h : 28445 * (k : ℝ) ≤ n := by exact_mod_cast hn
  rw [rate,queryCharge,← ENNReal.ofReal_natCast k,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (28445 / (30000 * (2:ℝ)^127)) * k :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (28445 * k : ℝ) / (30000 * 2^127) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)

/-- Only supported live runs need a passing upper opportunity. -/
def UpperCover (T : Targets D) : Prop :=
  ∀ t P, Represents h seed adv n t P →
    ∀ f ∈ support (fiberDraw (pool h seed t) (topTarget t)),
    ∀ p ∈ support (strategies adv (rootPK h t)),
    ∀ a ∈ support salts, ∀ v ∈ support (valueDraw (pool h seed t) (topTarget t)),
      withoutIsolated h t seed P n f p a v ≠ 0 → Upper h seed t n a f v P p →
        opportunity T h (externalQueries h t a f v seed P p n LIFETIME)

theorem missed_zero (T : Targets D) (hc : UpperCover h seed adv n T) :
    live h adv seed n (missed T) = 0 := by
  rcases live_cases h seed adv n with hz|⟨u,params,hl⟩
  · exact hz _
  rw [hl,average]
  rw [← ev_const (fiberDraw (pool h seed u) (topTarget u)) 0]
  apply expectedValue_congr_of_support
  intro f hf
  rw [← ev_const (strategies adv (rootPK h u)) 0]
  apply expectedValue_congr_of_support
  intro p hp
  rw [← ev_const salts 0]
  apply expectedValue_congr_of_support
  intro a ha
  rw [← ev_const (valueDraw (pool h seed u) (topTarget u)) 0]
  apply expectedValue_congr_of_support
  intro v hv
  unfold missed unitCost
  exact if_neg fun hn => hn.2.2 (hc u params hl f hf p hp a ha v hv hn.1 hn.2.1)

/-- A deterministic sufficient check on the actual finite tables.
It retains spare observed visits and charges only successful unseen
pairs. The averaged alternative below_of_excess is often weaker. -/
def PairRoom (T : Targets D) (u : D → Answer) : Prop :=
  ∀ w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)),
    let c := (requests seed T (replayTape seed adv n w)).raw seed
    (c.unseen seed u).card * (135*2^179) ≤
      (n / 28445 + ((c.seen (hashAt u)).card - (c.observed seed u).card)) *
        ((Finset.univ : Finset (D → Answer)).card * (2^59+135))

theorem plans_of_pairs (T : Targets D) (hd : Full D)
    (cover : ∀ g ∈ support (drawHash D), UpperCover g seed adv n T)
    (room : ∀ u, PairRoom seed adv n T u) : PlanBound adv n D seed := by
  apply plans_of_charge seed adv n T hd
  intro g hg
  refine (charge_le g seed adv n T hg).trans (add_le_add le_rfl ?_)
  rw [excess,missed_zero g seed adv n T (cover g hg),zero_add]
  rw [← ev_const (S2795.Security.Proj.tab (tapes seed adv n D))
    (ENNReal.ofReal ((n : ℝ) / (30000 * 2^127)))]
  apply expectedValue_mono_of_support
  intro w hw
  let c := (requests seed T (replayTape seed adv n w)).raw seed
  let u := fun a : D => g a.val
  exact deficit_room n _ ((c.deficit_le seed u _).mpr (room u w hw))

#print axioms deficit_room
#print axioms missed_zero
#print axioms plans_of_pairs

/-- On live tables the counted set can be replaced by the
reference exposure set. The spare credits are kept on that table. -/
theorem room_of_exposed (u : D → Answer) (hp : (pool (hashAt u) seed t).Nonempty)
    (hu : evalWithAnswerFn (hashAt u) (makeTopM seed) = some t)
    (T : Targets D) (hd : Full D)
    (hcount : ∀ w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)),
      let c := (requests seed T (replayTape seed adv n w)).raw seed
      (D.attach.filter (exposed seed t adv n u hp w T)).card ≤
        n / 28445 + ((c.seen (hashAt u)).card - (c.observed seed u).card)) :
    PairRoom seed adv n T u := by
  intro w hw
  exact (Redraw.units_iff ..).mp
    ((excess_exposed seed t adv n u hp hu hw T hd).trans (hcount w hw))

/-- Finite pointwise sufficient conditions over the full large-query range. -/
theorem below_of_pairs
    (check : ∀ (adv : Adversary sizes) (q : Nat), 381547 ≤ q → q ≤ 2^127 →
      ∃ D, Covers adv D ∧ Full D ∧ ∀ seed, ∃ T : Targets D,
        (∀ g ∈ support (drawHash D), UpperCover g seed adv q T) ∧
        ∀ u, PairRoom seed adv q T u) : BelowRoot := by
  apply below_of_plans
  intro a q hlo hhi
  obtain ⟨D,hc,hd,hh⟩ := check a q hlo hhi
  refine ⟨D,hc,hd,?_⟩
  intro seed
  obtain ⟨T,cover,room⟩ := hh seed
  exact plans_of_pairs seed a q T hd cover room

#print axioms room_of_exposed
#print axioms below_of_pairs

/-- The exact lookup required by treeTest can use a reference
computation whenever the original run avoids the tested address. -/
theorem erase_stable {α : Type} (p : OracleComp HashSpec α)
    (x : Query) (hx : x ∉ asked h p) (y : Answer) :
    evalWithAnswerFn (Function.update h x y) p = evalWithAnswerFn h p := by
  by_contra hn
  obtain ⟨a,ha,he⟩ := changed_read_on_reference h _ p (Ne.symm hn)
  exact he (Function.update_of_ne (fun e : a = x => hx (e ▸ ha)) y h).symm

noncomputable def readTargets (f : D → OracleComp HashSpec UpperShape) : Targets D :=
  fun g x => evalWithAnswerFn g (f x)

theorem read_test (f : D → OracleComp HashSpec UpperShape) (x : D)
    (hx : x.val ∉ asked h (f x)) :
    treeTest (readTargets f) h x ↔ (evalWithAnswerFn h (f x)).passes (h x.val) := by
  rw [treeTest,readTargets,erase_stable h (f x) x.val hx]

/-- A tree exchange leaves every other address unchanged. -/
theorem tree_read (u z : D → Answer) (x : Query) (ht : treeAddress x)
    {α : Type} (p : OracleComp HashSpec α)
    (hne : evalWithAnswerFn (hashAt u) p ≠
      evalWithAnswerFn (hashAt (exchange runTable seed x (u,z)).1) p) :
    x ∈ asked (hashAt u) p := by
  obtain ⟨y,hy,he⟩ := changed_read_on_reference (hashAt u) _ p hne
  by_cases eq : y = x
  · exact eq ▸ hy
  obtain ⟨_,_,_,_,hc,_⟩ := producer_change seed u z x y eq he
  exact (tree_not_input ht hc).elim

/-- A change in pool membership must change a probe on the
original table, even when a whole position disappears. -/
theorem pool_probe (g : Hash) (he : pool h seed t ≠ pool g seed t) :
    ∃ p, ∃ l : Fin 4, failed h seed t p l.val ≠ failed g seed t p l.val := by
  by_contra hn
  apply he
  ext p
  rw [mem_pool,mem_pool]
  apply forall_congr'
  intro l
  rw [show failed h seed t p l.val = failed g seed t p l.val from
    by_contra fun hne => hn ⟨p,l,hne⟩]

#print axioms erase_stable
#print axioms read_test
#print axioms tree_read
#print axioms pool_probe

/-- Every exposed tree site on a live reference is a visit or an
actual read in key generation, pool selection, public key evaluation,
or an attempt on the reference. No auxiliary table occurs on the right. -/
theorem exposed_tree_read (u : D → Answer) (hp : (pool (hashAt u) seed t).Nonempty)
    (hu : evalWithAnswerFn (hashAt u) (makeTopM seed) = some t)
    (w : (D → Answer) → Tape) (T : Targets D) (x : D) (ht : treeAddress x.val)
    (hx : exposed seed t adv n u hp w T x) :
    let b := hashAt u
    x.val ∈ (replayTape seed adv n w b).1 ∨
    x.val ∈ asked b (makeTopM seed) ∨
    (∃ p, ∃ l : Fin 4, x.val ∈ asked b (probeM seed t p l.val)) ∨
    x.val ∈ asked b (HT.rootM ask (nodes t.pair)) ∨
    ∃ i d, x.val ∈ asked b (attemptM seed t (counterNonce i) d) := by
  obtain ⟨_,_,z,_,hx'⟩ := hx
  rcases hx' with hv|hkey|hpool|hpk|hs
  · exact Or.inl hv
  · exact Or.inr (Or.inl (tree_read seed u z x.val ht (makeTopM seed)
      (fun he => hkey (he.symm.trans hu))))
  · obtain ⟨p,l,hf⟩ := pool_probe (hashAt u) seed t _ hpool
    exact Or.inr (Or.inr (Or.inl ⟨p,l,tree_read seed u z x.val ht
      (probeM seed t p l.val) hf⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (tree_read seed u z x.val ht
      (HT.rootM ask (nodes t.pair)) hpk))))
  · obtain ⟨_,_,_,_,_,_,_,i,d,_,ha⟩ := tree_prior_read seed t adv n _ u z x.val ht hs
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,d,ha⟩)))

#print axioms exposed_tree_read

theorem rep_live (hr : Represents h seed adv n t P) :
    ∃ u, evalWithAnswerFn h (makeTopM seed) = some u ∧ (pool h seed u).Nonempty := by
  have hm := hr (fun _ _ _ _ _ _ _ _ _ => 1)
  simp only [average,ev_const] at hm
  cases ht : evalWithAnswerFn h (makeTopM seed) with
  | none =>
    rw [live,ht,Option.elim_none] at hm
    exact (zero_ne_one hm).elim
  | some v =>
    refine ⟨v,rfl,?_⟩
    by_contra hn
    rw [live,ht,Option.elim_some,dif_neg hn] at hm
    exact (zero_ne_one hm).elim

#print axioms rep_live

/-- A nonempty replay at a tabulated coordinate forces an actual
top and nonempty pool on that very table. -/
theorem visit_live (u : D → Answer) {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)))
    (hv : (replayTape seed adv n w (hashAt u)).2.1 = true) :
    ∃ t, evalWithAnswerFn (hashAt u) (makeTopM seed) = some t ∧
      (pool (hashAt u) seed t).Nonempty := by
  have hs := selected_support seed adv n hw u
  rw [tape_at_table] at hv
  unfold tape at hs
  split at hs
  next he =>
    obtain ⟨t,P,hr⟩ := he
    exact rep_live (hashAt u) seed t adv n P hr
  next =>
    simp only [support_pure,Set.mem_singleton_iff] at hs
    rw [hs] at hv
    exact Bool.false_ne_true hv |>.elim

/-- If the reference table is inactive, an unseen tree success
requires a reference key or pool read. No adversarial visit or
signing attempt on the inactive table is assumed. -/
theorem inactive_tree_read (u : D → Answer)
    (hi : ∀ t, evalWithAnswerFn (hashAt u) (makeTopM seed) = some t →
      ¬ (pool (hashAt u) seed t).Nonempty)
    {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)))
    (T : Targets D) (x : D) (ht : treeAddress x.val)
    (hx : x ∈ (((requests seed T (replayTape seed adv n w)).raw seed).unseen seed u).image Prod.fst) :
    let b := hashAt u
    x.val ∈ asked b (makeTopM seed) ∨
    ∃ t, evalWithAnswerFn b (makeTopM seed) = some t ∧
      ∃ p, ∃ l : Fin 4, x.val ∈ asked b (probeM seed t p l.val) := by
  obtain ⟨⟨x,z⟩,hz,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hf,_⟩ := Finset.mem_filter.mp hz
  obtain ⟨hv,_⟩ := Finset.mem_filter.mp hf
  let v := (exchange runTable seed x.val (u,z)).1
  have hit : (replayTape seed adv n w (hashAt v)).2.1 = true :=
    (Finset.mem_filter.mp hv).2.1.1
  obtain ⟨t,he,hp⟩ := visit_live seed adv n v hw hit
  by_cases hc : evalWithAnswerFn (hashAt u) (makeTopM seed) = some t
  · have hn : pool (hashAt u) seed t ≠ pool (hashAt v) seed t :=
      fun e => hi t hc (e.symm ▸ hp)
    obtain ⟨p,l,hn⟩ := pool_probe (hashAt u) seed t _ hn
    exact Or.inr ⟨t,hc,p,l,tree_read seed u z x.val ht (probeM seed t p l.val) hn⟩
  · exact Or.inl (tree_read seed u z x.val ht (makeTopM seed) fun e => hc (e.trans he))

#print axioms visit_live
#print axioms inactive_tree_read

/-- Construct the common erased-table target by collecting successes
over the whole one-answer fibre, before sampling a strategy tape. -/
noncomputable def selectTargets (need : Hash → D → Prop) : Targets D :=
  fun g x => (fibre_shape need g x).choose

theorem select_passes (need : Hash → D → Prop) (x : D)
    (hf : Fits need h x) (hw : need h x) : treeTest (selectTargets need) h x :=
  (fibre_shape need (Function.update h x.val 0) x).choose_spec _
    ((fibre_stable need h x 0).mpr ⟨hf,hw⟩)

/-- Requiring consistency only across *successful* replacements
permits arbitrary changes to the reference on all other answers. -/
def Coherent (need : Hash → D → Prop) (target : Targets D) (x : D) :=
  ∀ y, let g := Function.update h x.val y
    need g x → (target g x).passes y ∧
      ∀ z, let j := Function.update h x.val z
        need j x → target g x = target j x

theorem coherent_fits (need : Hash → D → Prop) (target : Targets D) (x : D)
    (hc : Coherent h need target x) : Fits need h x := by
  by_cases he : ∃ y, need (Function.update h x.val y) x
  · obtain ⟨y,hy⟩ := he
    refine ⟨target (Function.update h x.val y) x,?_⟩
    intro z hz
    rw [(hc y hy).2 z hz]
    exact (hc z hz).1
  exact ⟨.leaf 0,fun y hy => (he ⟨y,hy⟩).elim⟩

/-- One avoiding evaluation on the original table establishes
stability for all replacements at that address. -/
theorem read_fits (f : D → OracleComp HashSpec UpperShape) (x : D)
    (hx : x.val ∉ asked h (f x)) :
    Fits (fun g a => (readTargets f g a).passes (g a.val)) h x := by
  refine ⟨readTargets f h x,?_⟩
  intro y hy
  simp only [readTargets,erase_stable h (f x) x.val hx,Function.update_self] at hy
  exact hy

#print axioms select_passes
#print axioms coherent_fits
#print axioms read_fits

/-- An unmasked hash in the stopped reference prefix really occurs in
the full external list, even when the script later loses. -/
theorem prior_external (x y : Query) (b : Hash) (s : Signer) (p : Script) (m sr : Nat)
    (hy : Sum.inl y ∈ prior x b s p m sr) (ha : address y = none) :
    y ∈ others b s p m sr := by
  induction p generalizing m sr with
  | finish => simp [prior] at hy
  | sign z k ih =>
    cases m with
    | zero => simp [prior] at hy
    | succ m =>
      cases sr with
      | zero => simp [prior] at hy
      | succ sr =>
        simp only [prior,List.mem_cons,reduceCtorEq,false_or] at hy
        rw [other_sign]
        exact ih _ m sr hy
  | hash z k ih =>
    cases m with
    | zero => simp [prior] at hy
    | succ m =>
      by_cases he : z = x
      · simp [prior,he] at hy
      simp only [prior,if_neg he,List.mem_cons,Sum.inl.injEq] at hy
      rw [other_hash]
      rcases hy with rfl|hrest
      · simp [ha]
      have hh := ih (b z) m sr hrest
      cases address z <;> simp [hh]

theorem changed_site (u z : D → Answer) (x y : Query)
    (he : hashAt u y ≠ hashAt (exchange runTable seed x (u,z)).1 y) :
    redrawAt runTable seed x u y := by
  by_cases hxy : y = x
  · exact Or.inl hxy
  exact Or.inr (producer_change seed u z x y hxy he)

/-- In a common context every new address can be traced to the
actual external list or a reference signing attempt. This includes
multi-cell input exchanges, where the earlier read may be a producer. -/
theorem new_read (u z : D → Answer) (x : Query)
    {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)))
    (hu : evalWithAnswerFn (hashAt u) (makeTopM seed) = some t)
    (hp : (pool (hashAt u) seed t).Nonempty) :
    let b := hashAt u
    let g := hashAt (exchange runTable seed x (u,z)).1
    evalWithAnswerFn g (makeTopM seed) = some t →
    pool b seed t = pool g seed t → rootPK b t = rootPK g t →
    x ∉ (replayTape seed adv n w b).1 → x ∈ (replayTape seed adv n w g).1 →
    ∃ y, redrawAt runTable seed x u y ∧
      (y ∈ (replayTape seed adv n w b).1 ∨
        ∃ i d, y ∈ asked b (attemptM seed t (counterNonce i) d)) := by
  intro b g hg he hk hf hx
  obtain ⟨f,p,a,v,_,hr,hg'⟩ :=
    shared_script seed t adv n u (exchange runTable seed x (u,z)).1 hw hu hg hp he hk
  unfold b at hf
  unfold g at hx
  rw [hr] at hf
  rw [hg'] at hx
  let params := det hp (topTarget t) (pure false)
  rcases new_external b seed t n a f v params g x p hf hx with
    ⟨y,hy,_,ha,hc⟩|⟨m,_,hs⟩
  · refine ⟨y,changed_site seed u z x y hc,Or.inl ?_⟩
    unfold b
    rw [hr]
    exact prior_external x y (base (hashAt u) f v) (tableSign (hashAt u) t a v seed params)
      p n LIFETIME hy ha
  · obtain ⟨i,d,_,y,hy,hne⟩ := signature_read b seed t a v params g m hs
    exact ⟨y,changed_site seed u z x y hne,Or.inr ⟨i,d,hy⟩⟩

#print axioms prior_external
#print axioms changed_site
#print axioms new_read

/-- Only original-table data enter this set. Inactive tables have no
signing reads. A probe can enter only at the actual top. -/
def referenceRead (u : D → Answer) (w : (D → Answer) → Tape) (y : Query) :=
  let b := hashAt u
  y ∈ (replayTape seed adv n w b).1 ∨ y ∈ asked b (makeTopM seed) ∨
    ∃ t, evalWithAnswerFn b (makeTopM seed) = some t ∧
      ((∃ p, ∃ l : Fin 4, y ∈ asked b (probeM seed t p l.val)) ∨
        ((pool b seed t).Nonempty ∧
         (y ∈ asked b (HT.rootM ask (nodes t.pair)) ∨
           ∃ i d, y ∈ asked b (attemptM seed t (counterNonce i) d))))

/-- Uniform localization for tree and input tests, including exchanges
that create a live run from an inactive reference. -/
theorem unseen_reference (u : D → Answer)
    {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)))
    (T : Targets D) (x : D)
    (hx : x ∈ (((requests seed T (replayTape seed adv n w)).raw seed).unseen seed u).image Prod.fst) :
    ∃ y, redrawAt runTable seed x.val u y ∧ referenceRead seed adv n u w y := by
  obtain ⟨⟨x,z⟩,hz,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hf,_⟩ := Finset.mem_filter.mp hz
  obtain ⟨hv,_⟩ := Finset.mem_filter.mp hf
  let v := (exchange runTable seed x.val (u,z)).1
  let b := hashAt u
  let g := hashAt v
  have hit : (replayTape seed adv n w g).2.1 = true :=
    (Finset.mem_filter.mp hv).2.1.1
  have visit : x.val ∈ (replayTape seed adv n w g).1 :=
    (Finset.mem_filter.mp hv).2.1.2.1
  obtain ⟨t,hg,hp⟩ := visit_live seed adv n v hw hit
  by_cases ht : evalWithAnswerFn b (makeTopM seed) = some t
  · by_cases he : pool b seed t = pool g seed t
    · have hu : (pool b seed t).Nonempty := he.symm ▸ hp
      by_cases hk : rootPK b t = rootPK g t
      · by_cases ho : x.val ∈ (replayTape seed adv n w b).1
        · exact ⟨x.val,Or.inl rfl,Or.inl ho⟩
        obtain ⟨y,hy,ha⟩ := new_read seed t adv n u z x.val hw ht hu hg he hk ho visit
        refine ⟨y,hy,?_⟩
        rcases ha with ha | ha
        · exact Or.inl ha
        · exact Or.inr (Or.inr ⟨t,ht,Or.inr ⟨hu,Or.inr ha⟩⟩)
      · obtain ⟨y,hy,hne⟩ := changed_read_on_reference b g (HT.rootM ask (nodes t.pair)) hk
        exact ⟨y,changed_site seed u z x.val y hne,
          Or.inr (Or.inr ⟨t,ht,Or.inr ⟨hu,Or.inl hy⟩⟩)⟩
    · obtain ⟨p,l,hf⟩ := pool_probe b seed t g he
      obtain ⟨y,hy,hne⟩ := changed_read_on_reference b g (probeM seed t p l.val) hf
      exact ⟨y,changed_site seed u z x.val y hne,Or.inr (Or.inr ⟨t,ht,Or.inl ⟨p,l,hy⟩⟩)⟩
  · obtain ⟨y,hy,hne⟩ := changed_read_on_reference b g (makeTopM seed)
      (fun e => ht (e.trans hg))
    exact ⟨y,changed_site seed u z x.val y hne,Or.inr (Or.inl hy)⟩

#print axioms unseen_reference

/-- This test can be evaluated on the reference alone. In particular
it never enumerates the second uniform table. -/
noncomputable def candidates (u : D → Answer) (w : (D → Answer) → Tape) (T : Targets D) :=
  let c := (requests seed T (replayTape seed adv n w)).raw seed
  D.attach.filter fun x =>
    x ∉ c.paid (hashAt u) ∧ x ∉ c.seen (hashAt u) ∧
    ∃ y, redrawAt runTable seed x.val u y ∧ referenceRead seed adv n u w y

theorem room_of_reads (u : D → Answer) (T : Targets D) (hd : Full D)
    (small : ∀ w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)),
      (candidates seed adv n u w T).card ≤ n / 28445) :
    PairRoom seed adv n T u := by
  intro w hw
  let tr := requests seed T (replayTape seed adv n w)
  have hs : ((tr.raw seed).unseen seed u).image Prod.fst ⊆
      candidates seed adv n u w T := by
    intro x hx
    have hr := unseen_reference seed adv n u hw T x hx
    obtain ⟨⟨x,z⟩,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hf,hn⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,(Finset.mem_filter.mp hf).2,hn,hr⟩
  exact (Redraw.units_iff ..).mp (((tr.excess_count seed hd u).trans
    (Finset.card_le_card hs)).trans ((small w hw).trans (Nat.le_add_right _ _)))

/-- The assignment at a successful replacement may be hash-dependent.
Only those replacements asking for the same test must agree. -/
def Witnesses (need : Hash → D → Prop) (target : Targets D) : Prop :=
  ∀ t P, Represents h seed adv n t P →
    ∀ f ∈ support (fiberDraw (pool h seed t) (topTarget t)),
    ∀ p ∈ support (strategies adv (rootPK h t)),
    ∀ a ∈ support salts, ∀ v ∈ support (valueDraw (pool h seed t) (topTarget t)),
      withoutIsolated h t seed P n f p a v ≠ 0 → Upper h seed t n a f v P p →
        ∃ x : D, x.val ∈ externalQueries h t a f v seed P p n LIFETIME ∧
          treeAddress x.val ∧ need h x ∧ Coherent h need target x

theorem witnesses_cover (need : Hash → D → Prop) (target : Targets D)
    (hw : Witnesses h seed adv n need target) :
    UpperCover h seed adv n (selectTargets need) := by
  intro t P hr f hf p hp a ha v hv hn hu
  obtain ⟨x,hx,ht,hneed,hco⟩ := hw t P hr f hf p hp a ha v hv hn hu
  exact ⟨x,hx,ht,select_passes h need x (coherent_fits h need target x hco) hneed⟩

/-- Fix the covering domain and construct the plan distribution
from the requested fibres. Witness coverage and the pair estimate remain. -/
theorem below_of_witnesses
    (check : ∀ (adv : Adversary sizes) (q : Nat), 381547 ≤ q → q ≤ 2^127 →
      let D := (full_domain adv).choose
      ∀ seed, ∃ (need : Hash → D → Prop) (target : Targets D),
        (∀ g ∈ support (drawHash D), Witnesses g seed adv q need target) ∧
        ∀ u, PairRoom seed adv q (selectTargets need) u) : BelowRoot := by
  apply below_of_pairs
  intro a q hlo hhi
  refine ⟨(full_domain a).choose,(full_domain a).choose_spec.1,
    (full_domain a).choose_spec.2,?_⟩
  intro seed
  obtain ⟨need,target,hw,hc⟩ := check a q hlo hhi seed
  exact ⟨selectTargets need,fun g hg => witnesses_cover g seed a q need target (hw g hg),hc⟩

#print axioms room_of_reads
#print axioms witnesses_cover
#print axioms below_of_witnesses

/-- The four tree tags lie outside the message address space. -/
theorem tree_none {x : Query} (hx : treeAddress x) : address x = none := by
  have ht : TreeTag x := by
    obtain ⟨tag,l,tr,idx,c,st,ctr,a,b,d,hlo,hhi,rfl⟩ := hx
    rw [TreeTag,Budget.tag _ _ _ _ _ _ _ _ _ _ (by omega)]
    exact hlo
  cases he : address x with
  | none => rfl
  | some p => exact (message_low p ((address_iff ..).mp he ▸ ht)).elim

theorem word_tree (p : Pos) (l ctr : Nat) (r : Node × Node) :
    treeAddress (asQuery (HT.wordBlock p l ctr r)) :=
  ⟨8,l,HT.tree p l,HT.leaf p l,0,0,if l = 0 then ctr else 0,r.1,r.2,0,
    by decide,by decide,rfl⟩

theorem word_range {l : Nat} {y : Answer} {ds : List Nat} {c : Nat}
    (hd : HT.decodeWord l y = some (ds,c)) :
    y.toNat % 2^144 < KH * (CT l * NX l) := by
  rw [← Nat.mul_assoc]
  simp only [HT.decodeWord] at hd
  split at hd
  · assumption
  · contradiction

/-- Every successful layer in the replayed ascent has a real verifier
word query. This includes the counter-bearing bottom word. -/
theorem ascent_word (x : ParsedSig) (p : Pos) (top : Nat) (pk : PublicKey)
    (last : Node × Node) (ls : List Nat) (start : Node × Node)
    (ha : Ascent h x p top last ls start) (l : Nat) (hl : l ∈ ls) :
    ∃ r ds c, let q := asQuery (HT.wordBlock p l x.1.2.2.val r)
      q ∈ asked h (HT.levelsM ask pk p x.2.2 x.1.2.2.val top ls start) ∧
      HT.decodeWord l (h q) = some (ds,c) := by
  induction ls generalizing start with
  | nil => cases hl
  | cons i is ih =>
    rw [Ascent] at ha
    obtain ⟨b,he,hr⟩ := ha
    rw [HT.levelsM,asked_bind,he]
    rcases List.mem_cons.mp hl with rfl|hs
    · rw [HT.layerM,evalWithAnswerFn_bind,ask,S2795.Scheme.evalWithAnswerFn_hQuery] at he
      cases hd : HT.decodeWord l (h (asQuery (HT.wordBlock p l x.1.2.2.val start))) with
      | none => rw [hd] at he; contradiction
      | some pair =>
        obtain ⟨ds,c⟩ := pair
        refine ⟨start,ds,c,?_,hd⟩
        apply List.mem_append_left
        rw [HT.layerM,asked_bind,ask,asked_hQuery]
        exact List.mem_append_left _ List.mem_cons_self
    · obtain ⟨r,ds,c,hq,hd⟩ := ih b hr hs
      exact ⟨r,ds,c,List.mem_append_right _ hq,hd⟩

#print axioms tree_none
#print axioms word_tree
#print axioms word_range
#print axioms ascent_word

/-- Each of the four actual layer words is externally visited on
Upper. Its packed answer satisfies the rejection cutoff. -/
theorem upper_words {p : Script} (hp : p ∈ support (strategies adv (rootPK h t)))
    (hu : Upper h seed t n a f v P p) (l : Nat) (hl : l < 4) :
    ∃ (pos : Pos) (ctr : Nat) (r : Node × Node), ∃ ds c,
      let q := asQuery (HT.wordBlock pos l ctr r)
      q ∈ externalQueries h t a f v seed P p n LIFETIME ∧
        HT.decodeWord l (h q) = some (ds,c) ∧
        (h q).toNat % 2^144 < KH * (CT l * NX l) := by
  obtain ⟨hw,w,x,d,top,ho,hk,hj,ha,_⟩ := hu
  rw [← fts_untouched h f v d.route x.2.1] at ha
  have hm : l ∈ [0,1,2,3] := by simp; omega
  obtain ⟨r,ds,c,hq,hd⟩ :=
    ascent_word (base h f v) x d.1 top (rootPK h t) _ _ _ ha l hm
  have hn := tree_none (word_tree d.1 l x.1.2.2.val r)
  rw [base_none h f v hn] at hd
  refine ⟨d.1,x.1.2.2.val,r,ds,c,?_,hd,word_range hd⟩
  apply visit_of_asked h seed t adv n a f v P hp hw ho hn
  apply checked_path_query _ _ hk hj
  rw [HT.verifyPath,asked_bind]
  exact List.mem_append_right _ hq

#print axioms upper_words

/-- A decoded word including its carry determines the packed
residue on every level, even when the two answers differ. -/
theorem decoded_passes {l : Nat} (hl : l < 4) {u y : Answer} {ds : List Nat} {c : Nat}
    (hu : HT.decodeWord l u = some (ds,c)) (hy : HT.decodeWord l y = some (ds,c)) :
    (UpperShape.word l (u.toNat % 2^144 % (CT l * NX l))).passes y := by
  refine ⟨word_range hy,?_⟩
  have hn : 0 < NX l := by interval_cases l <;> decide
  simp only [HT.decodeWord] at hu hy
  split_ifs at hu with h₁ h₂
  split_ifs at hy with h₃ h₄
  obtain ⟨h₅,h₆⟩ := Prod.mk.inj (Option.some.inj hu)
  obtain ⟨h₇,h₈⟩ := Prod.mk.inj (Option.some.inj hy)
  have eq := word_injective hl (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (h₇.trans h₅.symm)
  rw [Nat.mul_comm (CT l),Nat.mod_mul,Nat.mod_mul,h₆,h₈,eq]

/-- Each address selects one fixed reference computation. It may
compute the honest word at another counter or another pair of roots. -/
noncomputable def wordTargets (spec : D → Nat × OracleComp HashSpec Answer) :
    Targets D := fun b x =>
  let l := (spec x).1
  .word l ((evalWithAnswerFn b (spec x).2).toNat % 2^144 % (CT l * NX l))

theorem word_opportunity (spec : D → Nat × OracleComp HashSpec Answer)
    (xs : List Query) (x : D) (hx : x.val ∈ xs) (ht : treeAddress x.val)
    (hl : (spec x).1 < 4) (hf : x.val ∉ asked h (spec x).2)
    {ds : List Nat} {c : Nat}
    (hr : HT.decodeWord (spec x).1 (evalWithAnswerFn h (spec x).2) = some (ds,c))
    (hy : HT.decodeWord (spec x).1 (h x.val) = some (ds,c)) :
    opportunity (wordTargets spec) h xs := by
  refine ⟨x,hx,ht,?_⟩
  simp only [treeTest,wordTargets,erase_stable h (spec x).2 x.val hf]
  exact decoded_passes hl hr hy

#print axioms word_injective
#print axioms decoded_passes
#print axioms word_opportunity

/-- Exchange a table coordinate with an independent answer. This is
an exact marginal identity, including when the accepted set is empty. -/
theorem answer_count (x : D) (s : Finset Answer) :
    ((Finset.univ : Finset (D → Answer)).filter fun g => g x ∈ s).card * 2^256 =
    (Finset.univ : Finset (D → Answer)).card * s.card := by
  let all := (Finset.univ : Finset (D → Answer))
  let answers := (Finset.univ : Finset Answer)
  have hc : answers.card = 2^256 := by simp [answers,Answer]
  let flip := fun p : (D → Answer) × Answer => (Function.update p.1 x p.2,p.1 x)
  have inv : Function.Involutive flip := by
    rintro ⟨g,y⟩
    simp [flip]
  rw [← hc,← Finset.card_product,← Finset.card_product]
  apply Finset.card_bij' (fun p _ => flip p) (fun p _ => flip p)
  · intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2⟩
  · intro p hp
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
      Finset.mem_univ _⟩
    simpa only [flip,Function.update_self] using (Finset.mem_product.mp hp).2
  · exact fun p _ => inv p
  · exact fun p _ => inv p

/-- Keep successful answers, including the actual replay, at an
unpaid tree coordinate. A passing shape alone need not cause a hit. -/
noncomputable def accepted (c : Redraw D) (u : D → Answer) (x : D) :=
  (Finset.univ : Finset Answer).filter fun y =>
    c.event (Function.update (hashAt u) x.val y) x ∧
    x ∉ c.paid (hashAt u) ∧ x ∉ c.seen (hashAt u)

theorem tree_unseen_iff (c : Redraw D) (u z : D → Answer) (x : D)
    (ht : treeAddress x.val) :
    (x,z) ∈ c.unseen seed u ↔ z x ∈ accepted c u x := by
  simp only [Redraw.unseen,Redraw.unpaid,Redraw.rowsOf,referenceRow,
    Finset.mem_filter,Finset.mem_product,Finset.mem_attach,Finset.mem_univ,
    accepted,tree_exchange runTable seed x ht,hash_update,true_and,and_assoc]

theorem tree_unseen_count (c : Redraw D) (u : D → Answer) (x : D)
    (ht : treeAddress x.val) :
    ((c.unseen seed u).filter fun p => p.1 = x).card * 2^256 =
      (Finset.univ : Finset (D → Answer)).card * (accepted c u x).card := by
  rw [← answer_count x]
  apply congrArg (fun k : Nat => k * 2^256)
  refine Finset.card_bij' (fun p _ => p.2) (fun z _ => (x,z)) ?_ ?_ ?_ ?_
  · rintro ⟨a,z⟩ hp
    simp only [Finset.mem_filter] at hp
    change (a,z) ∈ c.unseen seed u ∧ a = x at hp
    obtain ⟨hm,rfl⟩ := hp
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (tree_unseen_iff seed c u z a ht).mp hm
  · intro z hz
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hz
    simp only [Finset.mem_filter,and_true]
    exact (tree_unseen_iff seed c u z x ht).mpr hz
  · intro p hp
    exact Prod.ext (Finset.mem_filter.mp hp).2.symm rfl
  · exact fun _ _ => rfl

#print axioms answer_count
#print axioms tree_unseen_iff
#print axioms tree_unseen_count

noncomputable def treeCells (D : Finset Query) :=
  D.attach.filter fun x => treeAddress x.val

noncomputable def treeMass (c : Redraw D) (u : D → Answer) : Nat :=
  ∑ x ∈ treeCells D, (accepted c u x).card

noncomputable def otherPairs (c : Redraw D) (u : D → Answer) :=
  (c.unseen seed u).filter fun z => z.1 ∉ treeCells D

theorem unseen_split_count (c : Redraw D) (u : D → Answer) :
    (c.unseen seed u).card * 2^256 =
      (Finset.univ : Finset (D → Answer)).card * treeMass c u +
        (otherPairs seed c u).card * 2^256 := by
  have e := Finset.card_filter_add_card_filter_not
    (s := c.unseen seed u) (fun z => z.1 ∈ treeCells D)
  rw [← e,Nat.add_mul]
  apply congrArg (fun k : Nat => k + (otherPairs seed c u).card * 2^256)
  rw [← Finset.sum_card_fiberwise_eq_card_filter (c.unseen seed u) (treeCells D) Prod.fst,
    Finset.sum_mul,treeMass,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => tree_unseen_count seed c u x (Finset.mem_filter.mp hx).2

#print axioms unseen_split_count

theorem Trace.other_le (p : Trace D) (hd : Full D) (u : D → Answer) :
    Redraw.units D (otherPairs seed (p.raw seed) u).card ≤
      ((otherPairs seed (p.raw seed) u).image Prod.fst).card := by
  apply Redraw.subset_le seed (p.plan seed) hd (p.valid seed) u
  have he : (p.plan seed).unseen seed u = (p.raw seed).unseen seed u := by
    unfold Redraw.unseen Redraw.unpaid
    rw [show (p.plan seed).event = (p.raw seed).event from rfl,
      show (p.plan seed).seen = (p.raw seed).seen from rfl,
      show (p.plan seed).paid = (p.raw seed).paid from rfl]
  rw [he]
  exact Finset.filter_subset _ _

private theorem combine_counts {x y z m a b h k d : Nat}
    (ha : 0 < a) (eq : x*a = m*y + z*a)
    (hz : z*b ≤ d*(m*h)) (hs : y*b + d*(a*h) ≤ k*(a*h)) :
    x*b ≤ k*(m*h) := by
  apply Nat.le_of_mul_le_mul_right _ ha
  calc
    x*b*a = x*a*b := by ac_rfl
    _ = m*y*b + z*b*a := by rw [eq,Nat.add_mul]; ac_rfl
    _ ≤ m*y*b + d*(m*h)*a := Nat.add_le_add_left (Nat.mul_le_mul_right a hz) _
    _ = m*(y*b + d*(a*h)) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ m*(k*(a*h)) := Nat.mul_le_mul_left m hs
    _ = k*(m*h)*a := by ac_rfl

theorem room_of_tree_mass (T : Targets D) (u : D → Answer) (hd : Full D)
    (bound : ∀ w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)),
      let c := (requests seed T (replayTape seed adv n w)).raw seed
      treeMass c u * (135*2^179) +
        ((otherPairs seed c u).image Prod.fst).card * (2^256*(2^59+135)) ≤
        (n / 28445 + ((c.seen (hashAt u)).card - (c.observed seed u).card)) *
          (2^256*(2^59+135))) : PairRoom seed adv n T u := by
  intro w hw
  let p := requests seed T (replayTape seed adv n w)
  exact combine_counts (by positivity : 0 < (2:Nat)^256)
    (unseen_split_count seed (p.raw seed) u)
    ((Redraw.units_iff ..).mp (p.other_le seed hd u)) (bound w hw)

#print axioms Trace.other_le
#print axioms room_of_tree_mass

/-- Visits at non-root tree addresses never consume a probe or FTS reserve. -/
theorem tree_available (xs : List Query) (x : D) (hx : x.val ∈ xs)
    (ht : treeAddress x.val) (hr : ∀ r, rootWire r ≠ x.val) :
    x ∈ availableVisits h seed D xs := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hx,?_,?_,hr⟩
  · intro hp
    obtain ⟨-,k,m,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨tag,l,tr,idx,c,st,ctr,a,b,d,hlo,hhi,hq⟩ := ht
    have htag : TreeTag x.val := by
      rw [TreeTag,hq,Budget.tag _ _ _ _ _ _ _ _ _ _ (by omega)]
      exact hlo
    rw [TreeTag,← he,Budget.salt_tag] at htag
    exact (by decide : ¬5 ≤ 2) htag
  · intro hs
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hs
    obtain ⟨s,u,v,_,_,rfl⟩ := (Finset.mem_filter.mp hz).2.1.1.2.1
    obtain ⟨tag,l,tr,idx,c,st,ctr,a,b,d,hlo,hhi,hq⟩ := ht
    have e := query_inj (he.trans hq)
    have hf := wire_tag s u v
    rw [e,HT.block,BitVec.toNat_ofNat] at hf
    omega

/-- Test freshness only at the realized top. The attempt condition also
covers messages that appear for the first time on an exchanged run. -/
def Clear (q : Query) : Prop :=
  (∀ r, rootWire r ≠ q) ∧ q ∉ asked h (makeTopM seed) ∧
  ∀ z, evalWithAnswerFn h (makeTopM seed) = some z →
    (∀ p, ∀ l : Fin 4, q ∉ asked h (probeM seed z p l.val)) ∧
    ∀ i d, q ∉ asked h (attemptM seed z (counterNonce i) d)

theorem clear_update (q : Query) (y : Answer) (hc : Clear h seed q) :
    Clear (Function.update h q y) seed q := by
  refine ⟨hc.1,?_,?_⟩
  · rw [unused_trace h _ q y hc.2.1]
    exact hc.2.1
  · intro z hz
    rw [erase_stable h _ q hc.2.1] at hz
    obtain ⟨hp,ha⟩ := hc.2.2 z hz
    constructor
    · intro p l
      rw [unused_trace h _ q y (hp p l)]
      exact hp p l
    · intro i d
      rw [unused_trace h _ q y (ha i d)]
      exact ha i d

/-- The out-of-range word residue has an empty passing set. -/
noncomputable def screened (T : Targets D) : Targets D := fun g x =>
  if Clear g seed x.val then T g x else .word 0 (CT 0 * NX 0)

theorem screened_test (T : Targets D) (x : D) :
    treeTest (screened seed T) h x ↔ Clear h seed x.val ∧ treeTest T h x := by
  unfold treeTest screened
  by_cases hc : Clear h seed x.val
  · rw [if_pos (clear_update h seed _ 0 hc),and_iff_right hc]
  · have hn : ¬ Clear (Function.update h x.val 0) seed x.val := by
      intro he
      apply hc
      simpa only [Function.update_idem, Function.update_eq_self] using
        clear_update _ seed _ (h x.val) he
    rw [if_neg hn]
    exact iff_of_false (fun h => Nat.ne_of_lt (Nat.mod_lt _ (by decide : 0 < CT 0 * NX 0)) h.2)
      (fun h => hc h.1)

#print axioms tree_available
#print axioms clear_update
#print axioms screened_test

/-- On a supported replay tape every successful screened tree visit was
already available on the original table, even for an inactive reference. -/
theorem screened_seen (u : D → Answer) {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)))
    (T : Targets D) (x : D) (ht : treeAddress x.val) :
    let c := (requests seed (screened seed T) (replayTape seed adv n w)).raw seed
    x ∉ (c.unseen seed u).image Prod.fst := by
  intro c hx
  obtain ⟨y,hy,hr⟩ := unseen_reference seed adv n u hw (screened seed T) x hx
  have eq : y = x.val := by
    rcases hy with he | ⟨r,i,v,_,hcon,_⟩
    · exact he
    exact (tree_not_input ht hcon).elim
  subst y
  obtain ⟨⟨x,z⟩,hz,rfl⟩ := Finset.mem_image.mp hx
  have ha := (tree_unseen_iff seed c u z x ht).mp hz
  have ev := (Finset.mem_filter.mp ha).2.1
  have test : treeTest (screened seed T) (Function.update (hashAt u) x.val (z x)) x :=
    (ev.1.2.2.1 ht).1
  have hc : Clear (hashAt u) seed x.val := by
    have hb := ((screened_test _ seed T x).mp test).1
    simpa only [Function.update_idem,Function.update_eq_self] using
      clear_update _ seed _ (hashAt u x.val) hb
  rcases hr with hv | hm | ⟨t,he,hp⟩
  · exact (Finset.mem_filter.mp ha).2.2.2
      (tree_available (hashAt u) seed _ x hv ht hc.1)
  · exact hc.2.1 hm
  rcases hp with ⟨p,l,hp⟩ | ⟨_,hk | ⟨i,d,hd⟩⟩
  · exact (hc.2.2 t he).1 p l hp
  · simp only [HT.rootM,asked_bind,ask,asked_hQuery,asked_pure,List.append_nil,
      List.mem_singleton] at hk
    exact hc.1 _ hk.symm
  · exact (hc.2.2 t he).2 i d hd

theorem screened_mass (u : D → Answer) {w : (D → Answer) → Tape}
    (hw : w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)))
    (T : Targets D) :
    let c := (requests seed (screened seed T) (replayTape seed adv n w)).raw seed
    treeMass c u = 0 := by
  intro c
  apply Finset.sum_eq_zero
  intro x hx
  have ht : treeAddress x.val := (Finset.mem_filter.mp hx).2
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  let z := Function.update u x y
  have hv : (x,z) ∈ c.unseen seed u := by
    apply (tree_unseen_iff seed c u z x ht).mpr
    simpa only [z,Function.update_self] using hy
  exact screened_seen seed adv n u hw T x ht (Finset.mem_image_of_mem Prod.fst hv)

#print axioms screened_seen
#print axioms screened_mass

/-- An option-valued replay can select every coordinate on single-cell
changes of one reference table. This tests uniqueness alone, without
assuming the extra properties of the actual replay. -/
theorem varying_selection (m : Nat) :
    ∃ pick : (Fin m → Answer) → Option (Fin m), pick (fun _ => 0) = none ∧
      ∀ i, pick (fun j => if j = i then 1 else 0) = some i := by
  classical
  let pick := fun g : Fin m → Answer =>
    if h : ∃ i, g i ≠ 0 then some h.choose else none
  refine ⟨pick,by simp [pick],?_⟩
  intro i
  have h : ∃ j : Fin m, (if j = i then (1 : Answer) else 0) ≠ 0 :=
    ⟨i,by simp⟩
  have e : h.choose = i := by
    apply Classical.byContradiction
    intro hn
    exact h.choose_spec (if_neg hn)
  simp only [pick,dif_pos h,e]

/-- Even a successful decode cannot by itself fix the packed residue.
The same valid digit list admits carries zero and one. -/
theorem two_word_residues {l : Nat} (hl : l < 4) {a : Answer} {ds : List Nat} {c : Nat}
    (ha : HT.decodeWord l a = some (ds,c)) :
    ∃ x y : Answer, HT.decodeWord l x = some (ds,0) ∧ HT.decodeWord l y = some (ds,1) ∧
      x.toNat % 2^144 % (CT l * NX l) ≠ y.toNat % 2^144 % (CT l * NX l) := by
  have bounds : 0 < NX l ∧ 1 < CT l ∧ 2*NX l ≤ CT l * NX l ∧
      CT l * NX l ≤ 2^144 ∧ CT l * NX l ≤ KH * CT l * NX l := by
    have h : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨hn,hc,hlo,hhi,hkh⟩ := bounds
  let r := a.toNat % 2^144 % NX l
  have hr : r < NX l := Nat.mod_lt _ hn
  have low (z : Nat) (hz : z < CT l * NX l) :
      (BitVec.ofNat 256 z).toNat % 2^144 = z := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show z < 2^256 by omega),
      Nat.mod_eq_of_lt (show z < 2^144 by omega)]
  have h₀ : r < CT l * NX l := by omega
  have h₁ : r+NX l < CT l * NX l := by omega
  simp only [HT.decodeWord] at ha
  split at ha <;> try contradiction
  split at ha <;> try contradiction
  rename_i hv
  obtain ⟨he,_⟩ := Prod.mk.inj (Option.some.inj ha)
  have hd : (r+NX l) / NX l = 1 := by
    rw [Nat.add_div_right _ hn,Nat.div_eq_of_lt hr]
  refine ⟨BitVec.ofNat 256 r,BitVec.ofNat 256 (r+NX l),?_,?_,?_⟩
  · rw [HT.decodeWord,low _ h₀,if_pos (Nat.lt_of_lt_of_le h₀ hkh)]
    simp only [Nat.mod_eq_of_lt hr,Nat.div_eq_of_lt hr,Nat.zero_mod]
    rw [if_pos hv,he]
  · rw [HT.decodeWord,low _ h₁,if_pos (Nat.lt_of_lt_of_le h₁ hkh)]
    simp only [Nat.add_mod_right,Nat.mod_eq_of_lt hr,hd,Nat.mod_eq_of_lt hc]
    rw [if_pos hv,he]
  · rw [low _ h₀,low _ h₁,Nat.mod_eq_of_lt h₀,Nat.mod_eq_of_lt h₁]
    omega

#print axioms varying_selection
#print axioms two_word_residues

/-- Uniqueness is local to the hash on which the replay is evaluated. -/
theorem input_unique (T : Targets D) (v : Hash → Visits) (x y : D)
    (hx : ¬treeAddress x.val) (hy : ¬treeAddress y.val)
    (ex : ((requests seed T v).raw seed).event h x)
    (ey : ((requests seed T v).raw seed).event h y) : x = y :=
  Subtype.ext (Option.some.inj ((ex.1.2.2.2 hx).symm.trans (ey.1.2.2.2 hy)))

theorem upper_no_input {p : Script} (hu : Upper h seed t n a f v P p) :
    (visits h seed t n a f v P p).2.2 = none := by
  simp only [visits,selectInput,if_pos hu]

/-- The selected input in a non-tree pair belongs to the exchanged run.
The table depends on both coordinates of the pair. -/
theorem other_selected (T : Targets D) (v : Hash → Visits) (u : D → Answer)
    (x : D) (z : D → Answer)
    (hx : (x,z) ∈ otherPairs seed ((requests seed T v).raw seed) u) :
    (v (hashAt (exchange runTable seed x.val (u,z)).1)).2.2 = some x.val := by
  obtain ⟨hu,ht⟩ := Finset.mem_filter.mp hx
  obtain ⟨hp,_⟩ := Finset.mem_filter.mp hu
  obtain ⟨hr,_⟩ := Finset.mem_filter.mp hp
  have hn : ¬treeAddress x.val := fun htree =>
    ht (Finset.mem_filter.mpr ⟨Finset.mem_attach _ x,htree⟩)
  exact (Finset.mem_filter.mp hr).2.1.2.2.2 hn

/-- A menu of possible downstream choices across exchanges suffices.
It may depend on the original table and tape. No bound on the number
of auxiliary tables per choice is needed. -/
def InputBudget (T : Targets D) (u : D → Answer) : Prop :=
    ∀ w ∈ support (S2795.Security.Proj.tab (tapes seed adv n D)),
      let v := replayTape seed adv n w
      let c := (requests seed (screened seed T) v).raw seed
      ∃ s : Finset D,
        s.card ≤ n / 28445 + ((c.seen (hashAt u)).card - (c.observed seed u).card) ∧
        ∀ (x : D) (z : D → Answer),
          (v (hashAt (exchange runTable seed x.val (u,z)).1)).2.2 = some x.val →
          x ∉ c.paid (hashAt u) → x ∉ c.seen (hashAt u) → x ∈ s

theorem screened_room_of_choices (T : Targets D) (u : D → Answer) (hd : Full D)
    (choices : InputBudget seed adv n T u) :
    PairRoom seed adv n (screened seed T) u := by
  apply room_of_tree_mass seed adv n (screened seed T) u hd
  intro w hw c
  let v := replayTape seed adv n w
  obtain ⟨s,hs,hmem⟩ := choices w hw
  have sub : (otherPairs seed c u).image Prod.fst ⊆ s := by
    intro x hx
    obtain ⟨⟨x,z⟩,hz,rfl⟩ := Finset.mem_image.mp hx
    have sel := other_selected seed (screened seed T) v u x z hz
    obtain ⟨hp,hseen⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
    exact hmem x z sel (Finset.mem_filter.mp hp).2 hseen
  have zero : treeMass c u = 0 := screened_mass seed adv n u hw T
  rw [zero,Nat.zero_mul,Nat.zero_add]
  exact Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans hs)

/-- A missing screened opportunity supplies a failing external word
at *each* layer. The decode cutoff is automatic. Clearance and the
reference residue are the two tests still capable of failing. -/
theorem missed_layer (T : Targets D) (hd : Full D) {p : Script}
    (hp : p ∈ support (strategies adv (rootPK h t)))
    (hu : Upper h seed t n a f v P p)
    (miss : ¬ opportunity (screened seed T) h (externalQueries h t a f v seed P p n LIFETIME))
    (l : Nat) (hl : l < 4) :
    ∃ (pos : Pos) (ctr : Nat) (r : Node × Node), ∃ ds c,
      let b := HT.wordBlock pos l ctr r
      let x : D := ⟨asQuery b,hd b⟩
      x.val ∈ externalQueries h t a f v seed P p n LIFETIME ∧
      HT.decodeWord l (h x.val) = some (ds,c) ∧
      ¬ (Clear h seed x.val ∧
        ∃ y : Answer, HT.decodeWord l y = some (ds,c) ∧
          T (Function.update h x.val 0) x = .word l (y.toNat % 2^144 % (CT l * NX l))) := by
  obtain ⟨pos,ctr,r,ds,c,hx,hy,_⟩ := upper_words h seed t adv n a f v P hp hu l hl
  let b := HT.wordBlock pos l ctr r
  let x : D := ⟨asQuery b,hd b⟩
  refine ⟨pos,ctr,r,ds,c,hx,hy,?_⟩
  rintro ⟨hc,y,href,he⟩
  apply miss
  refine ⟨x,hx,word_tree pos l ctr r,(screened_test h seed T x).mpr ⟨hc,?_⟩⟩
  unfold treeTest
  rw [he]
  exact decoded_passes hl href hy

#print axioms input_unique
#print axioms upper_no_input
#print axioms other_selected
#print axioms screened_room_of_choices
#print axioms missed_layer

/-- Reference agreement must hold for a single assignment fixed before
the supported table and the replay draws. The matching layer can vary. -/
def ReferenceWords (spec : D → Nat × OracleComp HashSpec Answer) : Prop :=
  ∀ t P, Represents h seed adv n t P →
    ∀ f ∈ support (fiberDraw (pool h seed t) (topTarget t)),
    ∀ p ∈ support (strategies adv (rootPK h t)),
    ∀ a ∈ support salts, ∀ v ∈ support (valueDraw (pool h seed t) (topTarget t)),
      withoutIsolated h t seed P n f p a v ≠ 0 → Upper h seed t n a f v P p →
      ∃ x : D, ∃ ds c, x.val ∈ externalQueries h t a f v seed P p n LIFETIME ∧
        treeAddress x.val ∧ Clear h seed x.val ∧ (spec x).1 < 4 ∧
        HT.decodeWord (spec x).1 (evalWithAnswerFn (Function.update h x.val 0) (spec x).2) =
          some (ds,c) ∧ HT.decodeWord (spec x).1 (h x.val) = some (ds,c)

theorem cover_of_reference_words (spec : D → Nat × OracleComp HashSpec Answer)
    (matchRef : ReferenceWords h seed adv n spec) :
    UpperCover h seed adv n (screened seed (wordTargets spec)) := by
  intro t P ht f hf p hp a ha v hv hr hu
  obtain ⟨x,ds,c,hx,htree,hc,hl,he,hy⟩ := matchRef t P ht f hf p hp a ha v hv hr hu
  refine ⟨x,hx,htree,(screened_test h seed (wordTargets spec) x).mpr ⟨hc,?_⟩⟩
  exact decoded_passes hl he hy

theorem below_of_screened_words
    (check : ∀ (adv : Adversary sizes) (q : Nat), 381547 ≤ q → q ≤ 2^127 →
      let D := (full_domain adv).choose
      ∀ seed, ∃ spec : D → Nat × OracleComp HashSpec Answer,
        (∀ g ∈ support (drawHash D), ReferenceWords g seed adv q spec) ∧
        ∀ u, InputBudget seed adv q (wordTargets spec) u) : BelowRoot := by
  apply below_of_plans
  intro a q hlo hhi
  obtain ⟨hc,hd⟩ := (full_domain a).choose_spec
  refine ⟨(full_domain a).choose,hc,hd,?_⟩
  intro seed
  obtain ⟨spec,hw,hb⟩ := check a q hlo hhi seed
  exact plans_of_pairs seed a q (screened seed (wordTargets spec)) hd
    (fun g hg => cover_of_reference_words g seed a q spec (hw g hg))
    (fun u => screened_room_of_choices seed a q (wordTargets spec) u hd (hb u))

#print axioms cover_of_reference_words
#print axioms below_of_screened_words

end Adaptive

end Ring
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay
