import ShrincsGolfCandidate.Match.Tapered.SkelParams
import ShrincsGolfCandidate.Match.Tapered.Unsent60Roots
import ShrincsGolfCandidate.Match.Tapered.SkelSign
import ShrincsGolfCandidate.Match.CostSearch
import ShrincsGolfCandidate.Match.BudSearch
import ShrincsGolfCandidate.S2795.BudVSkip
import ShrincsGolfCandidate.Match.UnsentPlantCalls
import ShrincsGolfCandidate.Match.UnsentBudCost

/-! FRAMEUP-04 rational witnesses regenerated for the 12-leaf PRF, sparse
top opening, and the matched-tree tables of Unsent60Tab1. -/
set_option maxRecDepth 200000
set_option exponentiation.threshold 100000000
namespace ShrincsGolfCandidate.Match.Tapered

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace Q
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by omega) : Q := ⟨n, d, hd⟩
def red (x : Q) : Q :=
  let g := Nat.gcd x.num.natAbs x.den
  if hg : 0 < g then
    ⟨x.num / (g : Int), x.den / g, Nat.div_pos (Nat.le_of_dvd x.den_pos (Nat.gcd_dvd_right _ _)) hg⟩
  else x
def add (a b : Q) : Q := red ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def sub (a b : Q) : Q := red ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def mul (a b : Q) : Q := red ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def powQ (a : Q) : Nat → Q
  | 0 => ofNat 1
  | n + 1 => mul a (powQ a n)
def le (a b : Q) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
def lt (a b : Q) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))
end Q

def treeBase (l : Nat) : Nat := N l * (L l * (w l - 1) + 1) + prfCalls (N l) + (N l - 2)
def keygenBase : Nat := treeBase 3 + 1

theorem keygen_ok_cheb4 :
    keygenBase + XK_cheb4 + 937 = BUDGET_KEYGEN ∧
    (List.range 4).all (fun l => decide (HB l ≤ BUDGET_KEYGEN)) = true ∧
    (List.range 3).all (fun l => decide (mT l + HB l ≤ 2 ^ 21)) = true := by decide +kernel

def cCharge : Q := Q.mkQ (2 ^ 59 + A : Nat) (A * 2 ^ 179) (by decide)

theorem matched_charge_LMAX :
    let base := Q.mkQ 1 (A * 2 ^ 120) (by decide)
    let tail := Q.mkQ 1 (2 ^ 184) (by decide)
    let fac  := Q.add (Q.ofNat 1) (Q.mkQ (LMAX * LMAX : Nat) (A * 2 ^ 120) (by decide))
    let s    := Q.add base tail
    Q.le (Q.add (Q.add (Q.mul base fac) tail) (Q.mul s s)) cCharge = true := by decide +kernel

/-! ### 4. Complete Signing Exponential Moment (`Next60Num` + `cheb4` + Tapered Ring `M = 2203`) -/

def ZR : Q := Q.mkQ (10 ^ 13 + 29613885) (10 ^ 13) (by decide)
def accLo : Q := Q.mkQ 1 (HMSG_T + 1) (by decide)
def opC : Nat := L 3 * 7
def sibC (l : Nat) : Nat := L l * (w l - 1) + 1 + 13

def rows : List Nat :=
  [treeBase 3 + X_cheb4 3, FTS_BUILD + 1,
   treeBase 0 + X_cheb4 0, treeBase 1 + X_cheb4 1, treeBase 2 + X_cheb4 2, opC,
   CR 0 + 1, treeBase 0 + HB 0 + mT 0 + 1, treeBase 1 + HB 1 + mT 1 + 1, treeBase 2 + HB 2 + mT 2 + 1,
   sibC 0, sibC 1, sibC 2]

def ws : List (Nat × Nat × Nat × Nat) := [(394293, 1, 11216, 1607223220167), (644386, 2, 12339, 1685425424003), (698929, 2, 16156, 1980801049937), (954836, 4, 1302, 1056628166538), (601398, 2, 9329, 1483903189181), (154, 0, 11, 1000465478113), (753677, 3, 3605, 1164759210075), (1700007, 7, 4310, 1200022556001), (2027471, 8, 10848, 1582394563860), (2038484, 8, 11619, 1634860434644), (1314, 0, 92, 1003899768260), (938, 0, 66, 1002796120741), (1127, 0, 79, 1003347792754)]
def kNum : List Nat := [16220832184270, 628595, 2023007819149931, 14446423293835, 67417016961]
def UNum : List Nat := [20120003828, 20212015413, 20304872393, 20398586476, 20493169584, 20588633863, 20684991685, 20782255657, 20880438621, 20979553666, 21079614129, 21180633603, 21282625943, 21385605272, 21489585988, 21594582771, 21700610588, 21807684703, 21915820681, 22025034399, 22135342051, 22246760158, 22359305572, 22472994770, 22587609691, 22628923836, 1000000]

theorem ws_n : ws.map (·.1) = rows ∧ ws.length = 13 := by decide +kernel

theorem ws_ok :
    ws.all (fun x =>
      decide (16 * x.1 * 2 ^ 14 ≤ (2 ^ 14 * x.2.1 + x.2.2.1) * BUDGET_SIGN) &&
      decide (2 ^ x.2.2.1 * (10 ^ 12) ^ (2 ^ 14) ≤ x.2.2.2 ^ (2 ^ 14))) = true := by decide +kernel

def zRow (i : Nat) : Q :=
  let x := ws.getD i (0, 0, 0, 0)
  Q.mul (Q.mkQ x.2.2.2 (10 ^ 12) (by decide)) (Q.ofNat (2 ^ x.2.1))

def Sr (l : Nat) : Q := Q.mkQ (SrN l) (10 ^ 10) (by decide)
def pL (l : Nat) : Q := Q.add (Q.mkQ 1 (2 ^ B l) (Nat.pow_pos (by decide))) (Q.powQ (Q.mkQ (q_skip l) (10 ^ 7) (by decide)) 14)
def zT (l : Nat) : Q := zRow (2 + l)
def zC (l : Nat) : Q := zRow (6 + l)
def sibQ : Nat → Q | 3 => Q.ofNat 1 | l => zRow (10 + l)
def fFail (l : Nat) : Q := Q.mul (sibQ l) (Q.mul (zC l) (pL l))
def kQ (i : Nat) : Q := Q.mkQ (kNum.getD i 0) (10 ^ 10) (by decide)
def Uq (j : Nat) : Q := Q.mkQ (UNum.getD j 0) (10 ^ 6) (by decide)

theorem Sr_ok :
    (List.range 4).all (fun l =>
      let x := Q.mkQ (KH * NS l) (2 ^ 144) (by decide)
      let den := Q.sub (Q.ofNat 1) (Q.mul ZR (Q.sub (Q.ofNat 1) x))
      Q.lt (Q.ofNat 0) den && Q.le (Q.mul ZR x) (Q.mul (Sr l) den) && Q.le x (Q.ofNat 1)) = true := by
  decide +kernel

theorem affine_ok :
    Q.le (Q.mul (Sr 0) (Q.mul (Sr 1) (Q.mul (zT 0) (Q.mul (Sr 2) (Q.mul (zT 1) (Q.mul (Sr 3) (Q.mul (zT 2) (zT 3)))))))) (kQ 0) = true ∧
    Q.le (Q.add (Q.mul (Sr 0) (Q.add (Q.mul (Sr 1) (Q.mul (zT 0) (Q.add (Q.mul (Sr 2) (Q.mul (zT 1) (fFail 3))) (fFail 2)))) (fFail 1))) (fFail 0)) (kQ 1) = true ∧
    Q.le (Q.mul (zC 0) (Q.mul (zC 1) (Q.mul (Sr 2) (Q.mul (zT 1) (Q.mul (Sr 3) (Q.mul (zT 2) (zT 3))))))) (kQ 2) = true ∧
    Q.le (Q.mul (zC 0) (Q.add (Q.mul (zC 1) (Q.add (Q.add (Q.mul (Sr 2) (Q.mul (zT 1) (fFail 3))) (fFail 2)) (sibQ 1))) (sibQ 0))) (kQ 3) = true ∧
    Q.le (zRow 1) (kQ 4) = true := by
  decide +kernel

theorem level_ok :
    UNum.getD 26 0 = 10 ^ 6 ∧
    (List.range 26).all (fun j =>
      let p3 := Q.mkQ j (N 3) (by decide)
      let p1 := Q.mkQ j (N 3 * N 2 * N 1) (by decide)
      let t1 := Q.mul (Q.sub (Q.ofNat 1) accLo) (Uq j)
      let t2 := Q.mul accLo (Q.add (Q.add (Q.mul p3 (Uq j))
                  (Q.mul (kQ 4) (Q.add (kQ 0) (Q.mul (kQ 1) (Uq (j + 1))))))
                  (Q.mul p1 (Q.mul (zRow 1) (Q.add (kQ 2) (Q.mul (kQ 3) (Uq (j + 1)))))))
      Q.le (Q.mul ZR (Q.add t1 t2)) (Uq j)) = true := by
  decide +kernel

/-- Numerical last step of the moment bound, conditional on the per-row estimates. -/
theorem moment_ok : Q.le (Q.mul (zRow 0) (Q.mul ZR (Uq 0))) (Q.ofNat (2 ^ 16)) = true := by
  decide +kernel

/-! ### 5. All-`2^256`-Message Completeness Fuel & Universal Finite Termination -/

theorem completeness_fuel_certified :
    25 * 16 ≤ N 3 ∧
    408 * 16 * (HMSG_T + 1) ≤ 2 ^ CAP_POW * 15 ∧
    2 ^ 584 * 10 ^ 408 ≤ 27 ^ 408 ∧
    256 + 128 < 584 := by
  decide +kernel

end ShrincsGolfCandidate.Match.Tapered

namespace ShrincsGolfCandidate.Match.Tapered

/-- Leaf-chain and PRF calls are charged before the tree search. -/
def leafCalls (l : Nat) : Nat := N l * (L l * (w l - 1) + 1) + prfCalls (N l)

/-- The signing sheet uses the matched-search moment on each tree, and
charges one repeat of the accepted message call in the deterministic caps. -/
theorem ht_search_rows :
    rows.getD 0 0 = leafCalls 3 + (N 3 - 2 + X_cheb4 3) ∧
    (∀ l < 3, rows.getD (2 + l) 0 = leafCalls l + (N l - 2 + X_cheb4 l)) ∧
    (∀ l < 3, leafCalls l + (mT l + HB l + 1) ≤ rows.getD (7 + l) 0) := by
  decide +kernel

/-- Key generation charges the leaves, the top-tree search, and the final
public-key hash. -/
theorem keygen_search_row :
    leafCalls 3 + (N 3 - 2 + XK_cheb4) + 1 + 937 = BUDGET_KEYGEN := by
  decide +kernel

end ShrincsGolfCandidate.Match.Tapered


set_option Elab.async false
set_option maxHeartbeats 800000

/-! Joint search with message offers. The probability and call-count arguments
from Unsent3, UnsentBudJoint, and UnsentTab2 only need the search and cost
models here. -/
namespace ShrincsGolfCandidate.Match.Tapered.Cost

open Finset BigOperators ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open ShrincsGolfCandidate.Match.Cost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_hQuery)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_bind compBlocks_pure evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Budgets
open scoped ENNReal BigOperators

/-! ### Number of tries -/

/-- Mean of `F` over `min (Geom x) C`. -/
private noncomputable def geo (x : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, F => F 0
  | C + 1, F => x * F 1 + (1 - x) * geo x C fun m => F (m + 1)

private theorem geo_mono {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ (C : ℕ) {F G : ℕ → ℝ}, (∀ m ≤ C, F m ≤ G m) → geo x C F ≤ geo x C G
  | 0, _, _, h => h 0 le_rfl
  | C + 1, _, _, h => add_le_add (mul_le_mul_of_nonneg_left (h 1 (by omega)) h0)
      (mul_le_mul_of_nonneg_left (geo_mono h0 h1 C fun m hm => h (m + 1) (by omega)) (by linarith))

private theorem geo_lin {ι : Type*} (x a : ℝ) (S : Finset ι) (d : ι → ℝ) : ∀ (C : ℕ) (p : ι → ℕ → ℝ),
    geo x C (fun m => a + ∑ s ∈ S, p s m * d s) = a + ∑ s ∈ S, geo x C (p s) * d s
  | 0, _ => rfl
  | C + 1, p => by
    simp only [geo]
    rw [geo_lin x a S d C fun s m => p s (m + 1)]
    simp only [add_mul, sum_add_distrib, mul_add, mul_sum, mul_assoc]
    ring

private theorem geo_ex {Ω : Type*} [Fintype Ω] (x : ℝ) : ∀ (C : ℕ) (F : Ω → ℕ → ℝ), 𝔼 o, geo x C (F o) = geo x C fun m => 𝔼 o, F o m
  | 0, _ => rfl
  | C + 1, F => by
    simp only [geo]
    rw [expect_add_distrib, ← mul_expect, ← mul_expect, geo_ex x C fun o m => F o (m + 1)]

private theorem geo_smul (x c : ℝ) : ∀ (C : ℕ) (F : ℕ → ℝ), geo x C (fun m => c * F m) = c * geo x C F
  | 0, _ => rfl
  | C + 1, F => by simp only [geo]; rw [geo_smul x c C fun m => F (m + 1)]; ring

private theorem geo_zero (x : ℝ) : ∀ C : ℕ, geo x C (fun _ => 0) = 0
  | 0 => rfl
  | C + 1 => by simp [geo, geo_zero x C]

/-- **The tilt**: the weight `z ^ m` is the factor `x z / y` and a smaller success chance `y`. Equality but for the last term. -/
private theorem geo_tilt {x z y : ℝ} (hx : x ≤ 1) (hz : 1 ≤ z) (hy : y = 1 - (1 - x) * z) (y0 : 0 < y) : ∀ (C : ℕ) (F : ℕ → ℝ), (∀ m, 0 ≤ F m) →
    geo x C (fun m => z ^ m * F m) ≤ x * z / y * geo y C F
  | 0, F, h => by
    have : 1 ≤ x * z / y := by rw [le_div_iff₀ y0]; nlinarith
    simpa [geo] using le_mul_of_one_le_left (h 0) this
  | C + 1, F, h => by
    have ih := geo_tilt hx hz hy y0 C (fun m => F (m + 1)) fun m => h _
    have e : (fun m => z ^ (m + 1) * F (m + 1)) = fun m => z * (z ^ m * F (m + 1)) := funext fun m => by ring
    simp only [geo]
    rw [e, geo_smul]
    have e2 : (1 - x) * z = 1 - y := by linarith
    have e3 : x * z / y * (y * F 1) = x * z * F 1 := by field_simp
    have h1 : 0 ≤ (1 - x) * z := mul_nonneg (by linarith) (by linarith)
    calc x * (z ^ 1 * F 1) + (1 - x) * (z * geo x C fun m => z ^ m * F (m + 1))
        = x * z * F 1 + (1 - x) * z * geo x C fun m => z ^ m * F (m + 1) := by ring
      _ ≤ x * z * F 1 + (1 - x) * z * (x * z / y * geo y C fun m => F (m + 1)) := by gcongr
      _ = _ := by rw [mul_add, e3, e2]; ring

/-- Pairs used until the first accepted answer. -/
private def tries {ι V : Type*} (A : V → Bool) (f : ι → V) : List ι → ℕ
  | [] => 0
  | i :: I => if A (f i) then 1 else tries A f I + 1

private theorem tries_congr {ι V : Type*} (A : V → Bool) {f g : ι → V} : ∀ {I : List ι}, (∀ i ∈ I, f i = g i) → tries A f I = tries A g I
  | [], _ => rfl
  | i :: I, h => by rw [tries, tries, h i (by simp), tries_congr A fun j hj => h j (by simp [hj])]

private theorem tries_le {ι V : Type*} (A : V → Bool) (f : ι → V) : ∀ I : List ι, tries A f I ≤ I.length
  | [] => le_rfl
  | i :: I => by have := tries_le A f I; rw [tries, List.length_cons]; split_ifs <;> omega

section
variable {V ι : Type} [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq ι]

/-- One coordinate is independent of the others. -/
private theorem ex_coord (i : ι) (φ : V → ℝ) (H : (ι → V) → ℝ) (hH : ∀ f v, H (Function.update f i v) = H f) : 𝔼 f, φ (f i) * H f = (𝔼 v, φ v) * 𝔼 f, H f := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  set e := (Equiv.funSplitAt i V).symm
  have e1 : ∀ p, e p i = p.1 := fun p => by simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have e2 : ∀ p, H (e p) = H (e (v0, p.2)) := fun p => by
    rw [← hH (e p) v0]
    congr 1
    funext j
    by_cases h : j = i
    · subst h; simp [e1]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, h]
  rw [← ex_equiv e, ← ex_equiv e H, ex_prod, ex_prod]
  simp only [e1]
  have : ∀ v, 𝔼 g, H (e (v, g)) = 𝔼 g, H (e (v0, g)) := fun v => expect_congr rfl fun g _ => e2 (v, g)
  simp only [this, ← mul_expect, ← expect_mul, Fintype.expect_const]

/-- **The tries of a search** over different inputs. -/
private theorem ex_tries (A : V → Bool) {x : ℝ} (hx : (𝔼 v, if A v then (1 : ℝ) else 0) = x) : ∀ (I : List ι), I.Nodup → ∀ F : ℕ → ℝ, 𝔼 f : ι → V, F (tries A f I) = geo x I.length F
  | [], _, F => by simp only [tries, geo, List.length_nil, Fintype.expect_const]
  | i :: I, h, F => by
    obtain ⟨hi, hI⟩ := List.nodup_cons.1 h
    have hc : ∀ f v, F (tries A (Function.update f i v) I + 1) = F (tries A f I + 1) := fun f v => by
      rw [tries_congr A (f := Function.update f i v) (g := f) fun j hj => Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) v f]
    have e : ∀ f : ι → V, F (tries A f (i :: I)) = (if A (f i) then (1 : ℝ) else 0) * F 1 + (1 - if A (f i) then (1 : ℝ) else 0) * F (tries A f I + 1) := fun f => by
      rw [tries]; split_ifs <;> simp
    rw [expect_congr rfl fun f _ => e f, expect_add_distrib, ex_coord i (fun v => if A v then (1 : ℝ) else 0) (fun _ => F 1) fun _ _ => rfl,
      ex_coord i (fun v => 1 - if A v then (1 : ℝ) else 0) _ hc, expect_sub_distrib, hx, Fintype.expect_const, Fintype.expect_const, ex_tries A hx I hI fun m => F (m + 1)]
    rfl
end

/-! ### One tree -/

section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (A : V → Bool)

/-- Message calls and list calls of the search on a good tree. -/
private def lzyU (s : Shp) (p : Orc N V s × (Inp N s → V)) : ℕ := tries A p.2 (lst π res s p.1) + lzy π res s (tries A p.2 (lst π res s p.1)) p.1

open Classical in
/-- Moment of `lzyU` on good trees. -/
private noncomputable def MoU (z : ℝ) (s : Shp) : ℝ := 𝔼 p : Orc N V s × (Inp N s → V), if Goodn π res s p.1 then z ^ lzyU π res A s p else 0

/-- **Exact moment.** -/
private theorem MoU_eq [Nonempty V] {x : ℝ} (hx : (𝔼 v, if A v then (1 : ℝ) else 0) = x) (z : ℝ) (s : Shp) :
    MoU π res A z s = geo x s.cap fun m => z ^ m * Mo π res z s m := by
  classical
  have e : ∀ o : Orc N V s, (𝔼 f : Inp N s → V, if Goodn π res s o then z ^ lzyU π res A s (o, f) else 0) =
      geo x s.cap fun m => z ^ m * if Goodn π res s o then z ^ lzy π res s m o else 0 := fun o => by
    by_cases h : Goodn π res s o
    · simp only [h, if_true, lzyU]
      rw [ex_tries A hx _ h.nodup fun m => z ^ (m + lzy π res s m o), h.len]
      simp only [pow_add]
    · simp only [h, if_false, mul_zero, geo_zero, Fintype.expect_const]
  rw [MoU, ex_prod, expect_congr rfl fun o _ => e o, geo_ex]
  simp only [← mul_expect, Mo]

/-- Mean of `(1 - y) ^ (equal pairs)`: no pair of two lists of `n` and `m` uniform residues is accepted. -/
private noncomputable def sv (R : Type*) [Fintype R] [DecidableEq R] (y : ℝ) (n m : ℕ) : ℝ := 𝔼 p : (Fin n → R) × (Fin m → R), (1 - y) ^ cnt p.1 p.2

private theorem geo_ind {y : ℝ} (h1 : y ≤ 1) : ∀ C k : ℕ, geo y C (fun T => if k < T then 1 else 0) ≤ (1 - y) ^ k
  | 0, k => by simpa [geo] using pow_nonneg (by linarith) k
  | C + 1, 0 => by
    have : ∀ C, geo y C (fun _ => 1) = 1 := fun C => by
      induction C with
      | zero => rfl
      | succ C ih => simp only [geo, ih]; ring
    simp [geo, this]
  | C + 1, k + 1 => by
    have := mul_le_mul_of_nonneg_left (geo_ind h1 C k) (by linarith : 0 ≤ 1 - y)
    simpa [geo, pow_succ'] using this

private theorem geo_pT {R : Type*} [Fintype R] [DecidableEq R] {y : ℝ} (h1 : y ≤ 1) (n m C : ℕ) : geo y C (pT R n m) ≤ sv R y n m := by
  classical
  have e : geo y C (pT R n m) = 𝔼 p : (Fin n → R) × (Fin m → R), geo y C fun T => if cnt p.1 p.2 < T then 1 else 0 := by
    rw [geo_ex]; congr 1; funext T; exact expect_congr rfl fun p _ => by congr
  rw [e]
  exact ex_le_ex fun p => geo_ind h1 C _

/-- **Closed formula for `sv`**: with `r` residues, `exp (- y n m / r)` times a factor close to 1. -/
private theorem sv_le {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (n m : ℕ) (hm : 0 < m) {r : ℝ} (hr : r = Fintype.card R) :
    sv R y n m ≤ Real.exp (-(y * n * m / r)) * (1 + (Real.exp (y ^ 2 * n / (2 * r) * m ^ 2) - 1) / m ^ 2 * (m + m * (m - 1) / r)) := by
  classical
  have r0 : 0 < r := by rw [hr]; exact_mod_cast Fintype.card_pos
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  set lam := y ^ 2 * n / (2 * r)
  have lam0 : 0 ≤ lam := by positivity
  let d : (Fin m → R) → R → ℕ := fun g a => #{j | g j = a}
  let S : (Fin m → R) → ℝ := fun g => ∑ a, (d g a : ℝ) ^ 2
  have d1 : ∀ g, ∑ a, (d g a : ℝ) = m := fun g => by
    have := card_eq_sum_card_fiberwise (f := g) (s := univ) (t := univ) fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  have S0 : ∀ g, 0 ≤ S g := fun g => sum_nonneg fun _ _ => by positivity
  have S1 : ∀ g, S g ≤ m ^ 2 := fun g => by
    rw [← d1 g]; exact sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.cast_nonneg _
  -- the left list, for a fixed right list
  have left : ∀ g : Fin m → R, 𝔼 f : Fin n → R, (1 - y) ^ cnt f g ≤ Real.exp (-(y * n * m / r)) * Real.exp (lam * S g) := fun g => by
    have e1 : ∀ f : Fin n → R, (1 - y) ^ cnt f g = ∏ i, (1 - y) ^ d g (f i) := fun f => by
      rw [prod_pow_eq_pow_sum]
      congr 1
      rw [cnt, card_filter, ← univ_product_univ, sum_product]
      exact sum_congr rfl fun i _ => by
        change _ = #{j | g j = f i}
        rw [card_filter]; exact sum_congr rfl fun j _ => by simp only [eq_comm]
    have e2 : 𝔼 f : Fin n → R, (1 - y) ^ cnt f g = (𝔼 a, (1 - y) ^ d g a) ^ n := by
      rw [expect_congr rfl fun f _ => e1 f, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow, Fintype.sum_pow]
      simp
    have e3 : 𝔼 a, (1 - y) ^ d g a ≤ Real.exp (-(y * m / r) + y ^ 2 * S g / (2 * r)) := by
      refine (ex_le_ex fun a => Cost.bonf y h0 h1 (d g a)).trans (le_trans (le_of_eq ?_) (Real.add_one_le_exp _))
      rw [Fintype.expect_eq_sum_div_card, ← hr, sum_add_distrib, sum_sub_distrib, ← sum_mul, d1, ← sum_div, ← sum_mul]
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ← hr]
      field_simp
      ring
    rw [e2, ← Real.exp_add]
    refine (pow_le_pow_left₀ (expect_nonneg fun a _ => pow_nonneg (by linarith) _) e3 n).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [lam]
    ring
  -- the exponential lies below its chord
  have chord : ∀ g, Real.exp (lam * S g) ≤ 1 + (Real.exp (lam * m ^ 2) - 1) / m ^ 2 * S g := fun g => by
    have t0 : 0 ≤ S g / m ^ 2 := div_nonneg (S0 g) (by positivity)
    have t1 : S g / m ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (S1 g)
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (lam * m ^ 2)) (sub_nonneg.2 t1) t0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
    rw [show S g / m ^ 2 * (lam * m ^ 2) = lam * S g by field_simp] at this
    refine this.trans (le_of_eq ?_)
    ring
  have mean : 𝔼 g, S g = m + m * (m - 1) / r := by
    have a1 : ∀ g, S g = ∑ i : Fin m, ∑ j : Fin m, if g i = g j then (1 : ℝ) else 0 := fun g => by
      have : ∀ a, (d g a : ℝ) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, if g i = a ∧ g j = a then (1 : ℝ) else 0 := fun a => by
        simp only [d, card_filter]
        push_cast
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp_all
      simp only [S, this]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_eq_single (g i)]
      · simp only [true_and, eq_comm]
      · intro a _ ha; rw [if_neg fun h => ha h.1.symm]
      · simp
    have a2 : ∀ i j : Fin m, (𝔼 g : Fin m → R, if g i = g j then (1 : ℝ) else 0) = if i = j then 1 else 1 / r := fun i j => by
      by_cases h : i = j
      · simp [h]
      rw [if_neg h]
      have he : Function.Injective ![i, j] := by
        intro a b; fin_cases a <;> fin_cases b <;> simp [h, Ne.symm h]
      refine Eq.trans (expect_congr rfl fun g _ => ?_) ((ex_pull (V := R) (R := R) id (fun a => by simp [filter_eq']) ![i, j] he fun f => if f 0 = f 1 then (1 : ℝ) else 0).trans ?_)
      · rfl
      rw [← ex_equiv (finTwoArrowEquiv R).symm, ex_prod]
      have : ∀ a : R, (𝔼 b : R, if (finTwoArrowEquiv R).symm (a, b) 0 = (finTwoArrowEquiv R).symm (a, b) 1 then (1 : ℝ) else 0) = 1 / r := fun a => by
        simp [finTwoArrowEquiv, Fintype.expect_eq_sum_div_card, hr]
      simp only [this, Fintype.expect_const]
    simp only [a1]
    rw [expect_sum_comm]
    simp only [expect_sum_comm, a2]
    have : ∀ i : Fin m, (∑ j : Fin m, if i = j then (1 : ℝ) else 1 / r) = 1 + (m - 1) / r := fun i => by
      rw [← add_sum_erase _ _ (mem_univ i), if_pos rfl, sum_congr rfl fun j hj => if_neg (ne_of_mem_erase hj).symm, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hm]
      push_cast; ring
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have c0 : 0 ≤ (Real.exp (lam * m ^ 2) - 1) / m ^ 2 := div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) (by positivity)
  rw [sv, ex_prod, expect_comm]
  refine (ex_le_ex fun g => (left g).trans (mul_le_mul_of_nonneg_left (chord g) (Real.exp_pos _).le)).trans (le_of_eq ?_)
  rw [← mul_expect, expect_add_distrib, ← mul_expect, mean, Fintype.expect_const]

/-- **Cost of one tree**: the message calls alone, times the lists for the success chance `y`. `Al`, `Ar` bound the moments of the two halves, `q s` the chance of
no accepted pair after `s` half-steps. -/
private theorem MoU_le [Nonempty V] {x z y : ℝ} (hx : (𝔼 v, if A v then (1 : ℝ) else 0) = x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz : 1 ≤ z) (hy : y = 1 - (1 - x) * z) (y0 : 0 < y) (b C : ℕ) (l r : Shp)
    (hb : Bal fun v => res b (π v)) (hc : l.cap = r.cap) (Al Ar : ℕ → ℝ) (hA : ∀ j ≤ l.cap, Mo π res z l j ≤ Al j) (hB : ∀ j ≤ l.cap, Mo π res z r j ≤ Ar j) (q : ℕ → ℝ)
    (hq : ∀ s < l.cap + l.cap, sv (Fin (2 ^ b)) y ((s + 1) / 2) (s / 2) ≤ q s)
    (hG : ∀ s < l.cap + l.cap, z ^ s * (Al ((s + 1) / 2) * Ar (s / 2)) ≤ z ^ (s + 1) * (Al ((s + 1 + 1) / 2) * Ar ((s + 1) / 2))) :
    MoU π res A z (join b C l r) ≤ x * z / y * (Al 0 * Ar 0 + ∑ s ∈ range (l.cap + l.cap), q s *
      (z ^ (s + 1) * (Al ((s + 1 + 1) / 2) * Ar ((s + 1) / 2)) - z ^ s * (Al ((s + 1) / 2) * Ar (s / 2)))) := by
  classical
  have y1 : y ≤ 1 := by rw [hy]; nlinarith
  rw [MoU_eq π res A hx]
  refine (geo_tilt hx1 hz hy y0 _ _ fun m => expect_nonneg fun o _ => by split_ifs <;> positivity).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (geo_mono y0.le y1 _ fun m _ => Mo_join π res z hz b C m l r hb hc Al Ar hA hB (fun s => pT (Fin (2 ^ b)) ((s + 1) / 2) (s / 2) m) (fun _ _ => le_rfl) hG).trans ?_
  rw [geo_lin y _ _ _ _ fun s m => pT (Fin (2 ^ b)) ((s + 1) / 2) (s / 2) m]
  refine add_le_add_right (sum_le_sum fun s hs => mul_le_mul_of_nonneg_right ((geo_pT y1 _ _ _).trans (hq s (mem_range.1 hs))) (sub_nonneg.2 (hG s (mem_range.1 hs)))) _
end

section
variable {V N : Type} [Fintype V] [DecidableEq V] [Fintype N] [DecidableEq N] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {Acc : V → Bool}

private theorem MoU_tab [Nonempty V] {x z y M : ℝ} (hx : (𝔼 v, if Acc v then (1 : ℝ) else 0) = x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz : 1 ≤ z) (hy : y = 1 - (1 - x) * z) (y0 : 0 < y) {b C : ℕ}
    {l r : Shp} (hb : Bal fun v => res b (π v)) (hc : l.cap = r.cap) {A B : List ℕ} (mA : Mon A) (mB : Mon B) (lA : l.cap < A.length) (lB : l.cap < B.length) (bA : Bd π res z l A)
    (bB : Bd π res z r B) (q : ℕ → ℝ) (hq : ∀ s < l.cap + l.cap, sv (Fin (2 ^ b)) y ((s + 1) / 2) (s / 2) ≤ q s)
    (hM : x * z / y * (cost z A B 0 + ∑ s ∈ range (l.cap + l.cap), q s * (cost z A B (s + 1) - cost z A B s)) ≤ M) : MoU π res Acc z (join b C l r) ≤ M := by
  refine (MoU_le π res Acc hx hx0 hx1 hz hy y0 b C l r hb hc (fun j => (A.getD j 0 : ℝ) / S) (fun j => (B.getD j 0 : ℝ) / S) bA (fun j hj => bB j (hc ▸ hj)) q hq
    fun s hs => cost_mono hz mA mB lA lB s (by omega)).trans (le_trans (le_of_eq ?_) hM)
  simp only [cost, pow_zero, one_mul, Nat.zero_add, show (0 + 1) / 2 = 0 from rfl]
end
/-- More entries, less chance that no pair is accepted. -/
private theorem sv_anti {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') : sv R y n' m' ≤ sv R y n m := by
  classical
  have pull : ∀ {a a' : ℕ} (h : a ≤ a') (F : (Fin a → R) → ℝ), (𝔼 g : Fin a' → R, F fun i => g (Fin.castLE h i)) = 𝔼 g, F g := fun h F =>
    ex_pull (V := R) (R := R) id (fun a => by simp [filter_eq']) _ (Fin.castLE_injective h) F
  unfold sv
  rw [ex_prod, ex_prod, ← pull hn]
  refine ex_le_ex fun f => ?_
  rw [← pull hm]
  refine ex_le_ex fun g => pow_le_pow_of_le_one (by linarith) (by linarith) ?_
  refine card_le_card_of_injOn (fun p => (Fin.castLE hn p.1, Fin.castLE hm p.2)) (fun p hp => ?_) fun p _ q _ h => ?_
  · simpa using hp
  · exact Prod.ext (Fin.castLE_injective hn (congrArg Prod.fst h)) (Fin.castLE_injective hm (congrArg Prod.snd h))

section
variable {V N : Type} [Fintype V] [DecidableEq V] [Fintype N] [DecidableEq N] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {Acc : V → Bool}

/-- **The checker is sound**: `A` and `D` bound the moments of the two halves, as `kind_ok` gives them. -/
private theorem MoU_rt [Nonempty V] {za zn : ℕ} {J : Jn} {A D : List ℕ} (h : rtU za zn J A D = true) {z : ℝ} (hz : 1 ≤ z) (ha : za ≤ z * S) (hn : z * S ≤ zn)
    (hx : (𝔼 v, if Acc v then (1 : ℝ) else 0) = (J.B : ℝ) / Tt) {C : ℕ} {l r : Shp} (hb : Bal fun v => res J.b (π v)) (hc : l.cap = r.cap) (hC : l.cap ≤ J.C) (mA : Mon A) (mD : Mon D)
    (bA : Bd π res z l A) (bD : Bd π res z r D) : MoU π res Acc z (join J.b C l r) ≤ J.R / S := by
  have g := J.good (Bool.and_eq_true_iff.1 h).1 hz ha hn rfl rfl
  have x0 : (0 : ℝ) ≤ (J.B : ℝ) / Tt := by positivity
  have anti : ∀ s t, s ≤ t → sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((t + 1) / 2) (t / 2) ≤ sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((s + 1) / 2) (s / 2) :=
    fun s t h => sv_anti g.y0.le g.y1 (by omega) (by omega)
  have s1 : ∀ n m, 0 ≤ sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) n m := fun n m => expect_nonneg fun _ _ => pow_nonneg (by linarith [g.y1]) _
  obtain ⟨⟨lA, lD⟩, key⟩ := rtU_ok h hz ha hn rfl rfl mA mD (P := fun s => sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((s + 1) / 2) (s / 2))
    (le_of_eq (by simp [sv, cnt])) anti fun s hs => (sv_le g.y0.le g.y1 _ _ hs (r := ((2 ^ J.b : ℕ) : ℝ)) (by rw [Fintype.card_fin])).trans (le_of_eq rfl)
  refine MoU_tab hx x0 g.x1 hz rfl g.y0 hb hc mA mD (by omega) (by omega) bA bD _ (fun s _ => le_rfl) (le_trans ?_ key)
  refine mul_le_mul_of_nonneg_left (add_le_add_right (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun s hs _ => ?_) _) (div_nonneg (mul_nonneg x0 (by linarith)) g.y0.le)
  exact mul_nonneg (s1 _ _) (sub_nonneg.2 (cost_mono hz mA mD lA lD s (mem_range.1 hs)))
end


attribute [local irreducible] merkleNodeOf

section
variable (h : Hash) (c : Ctx)

private theorem qs_blocks (h1 : One c) : ∀ (L : Lt) (k i : Nat), ((L.qs c k i).map Query.blocks).sum = L.sz
  | .tip l, k, i => by
    have : ∀ n : Nat, (c.ask k i n (c.lv k i).1 (c.lv k i).2).blocks = 1 := fun n => h1 ..
    simp [Lt.qs, Lt.sz, Function.comp_def, this]
  | .join J a b, k, i => by
    have : ∀ p : Node × Node, (c.ask k i 0 p.1 p.2).blocks = 1 := fun n => h1 ..
    simp [Lt.qs, Lt.sz, Function.comp_def, this, qs_blocks h1 a, qs_blocks h1 b]

/-- Calls of the search from a state with `m` used pairs, and what the state has already cost: at most the model, which does not stop at refused words. -/
private theorem try_blocks (h1 : One c) (A : Judge) (rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))) {b N : Nat} {tl tr : Tr} {k : Nat} (hw : WFt (.join b N tl tr))
    (hg : Gd h c (.join b N tl tr) k 0) : ∀ (n j m : Nat) (H : Half), Flt h c b tl tr k 0 m (ta h c b tl tr k 0 m) H → m + n ≤ (D h c b tl tr k 0).length →
    compBlocks h (S2769.tryM c A rest b tl tr k n j H) + ((lt H.l).sz + (lt H.r).sz) ≤
      (fun T => T + (((ta h c b tl tr k 0 (m + T) + 1) / 2 + lzy merkleNodeOf rsd (shp tl) ((ta h c b tl tr k 0 (m + T) + 1) / 2) (orcT h c tl (k - 1) (2 * 0)).1) +
        (ta h c b tl tr k 0 (m + T) / 2 + lzy merkleNodeOf rsd (shp tr) (ta h c b tl tr k 0 (m + T) / 2) (orcT h c tr (k - 1) (2 * 0 + 1)).1)))
      (tries A (fun p : Node × Node => h (c.ask k 0 0 p.1 p.2)) (((D h c b tl tr k 0).drop m).take n)) := by
  -- the cost of a state
  have st : ∀ {m s : Nat} {H : Half}, Flt h c b tl tr k 0 m s H → (lt H.l).sz + (lt H.r).sz =
      ((s + 1) / 2 + lzy merkleNodeOf rsd (shp tl) ((s + 1) / 2) (orcT h c tl (k - 1) (2 * 0)).1) + (s / 2 + lzy merkleNodeOf rsd (shp tr) (s / 2) (orcT h c tr (k - 1) (2 * 0 + 1)).1) :=
    fun e => by rw [e.l.lt, e.r.lt, sz_Lz h c e.l, sz_Lz h c e.r]
  intro n
  induction n with
  | zero =>
    intro j m H e _
    simp only [S2769.tryM, compBlocks_pure, List.take_zero, tries, Nat.add_zero, Nat.zero_add]
    exact (st e).le
  | succ n ih =>
    intro j m H e hm
    obtain ⟨p1, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * 0)) (next_spec h c tr (k - 1) (2 * 0 + 1)) m (tl.cap + tr.cap) H _ e
      (fun s' hs' => (((lt_tauH _ _ _ _ _).1 hs').2).le) (Nat.le_add_right _ _)
    rw [S2769.tryM, compBlocks_bind, compBlocks_asked h (fillM _ _ _ _ _)]
    have p3 := (p1.map Query.blocks).sum_eq
    simp only [List.map_append, List.sum_append, qs_blocks c h1] at p3
    generalize (List.map Query.blocks (asked h (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H))).sum = K at p3 ⊢
    generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H) = y at p2 p3 ⊢
    obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
    rcases p2 with ⟨_, o2, s, f1, f2⟩ | ⟨_, _, _, _, f3⟩
    swap
    · have := f3 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hg.1.1 hg.1.2 hg.2.1 hg.2.2.1
      omega
    dsimp only at o2 f1 p3
    obtain ⟨t1, t2, t3⟩ := fl_ta h c f1 o2 f2
    obtain ⟨p, q', rfl⟩ := List.exists_cons_of_ne_nil o2
    have hq := f1.q
    rw [List.drop_eq_getElem_cons (by omega), List.map_cons] at hq
    obtain ⟨hp, hq'⟩ := List.cons.inj hq
    have hD : (D h c b tl tr k 0)[m]? = some (p.1.val, p.2.val) := by
      have a : ((D h c b tl tr k 0).take (m + 1))[m]? = (D h c b tl tr k 0)[m]? := List.getElem?_take_of_lt (Nat.lt_succ_self m)
      have tk : (D h c b tl tr k 0).take (m + 1) = (disc (agree b) (E h c tl (k - 1) (2 * 0)) (E h c tr (k - 1) (2 * 0 + 1)) s).take (m + 1) := take_disc _ _ _ t1 t2
      rw [← a, tk, List.getElem?_take_of_lt (Nat.lt_succ_self m), List.getElem?_eq_getElem (by omega), ← hp]; rfl
    obtain ⟨hm', eD⟩ := List.getElem?_eq_some_iff.1 hD
    rw [List.drop_eq_getElem_cons hm', eD, List.take_succ_cons, tries]
    have fl : Flt h c b tl tr k 0 (m + 1) (ta h c b tl tr k 0 (m + 1)) ⟨l', r', xs', ys', q'⟩ := by
      rw [t3]
      exact ⟨f1.l, f1.r, f1.xs, f1.ys, hq', f1.gx, f1.gy, fun p hp => f1.gq p (List.mem_cons_of_mem _ hp), f1.lx, f1.ly, t2⟩
    have s1 := st fl
    have b1 : (c.ask k 0 0 p.1.val p.2.val).blocks = 1 := h1 ..
    have bq : compBlocks h (hQuery (c.ask k 0 0 p.1.val p.2.val)) = 1 := by rw [compBlocks_asked]; simp [b1]
    dsimp only
    rw [compBlocks_bind, bq, evalWithAnswerFn_hQuery]
    by_cases hA : A (h (c.ask k 0 0 p.1.val p.2.val)) = true
    · simp only [hA, if_true, compBlocks_pure]
      dsimp only at s1
      omega
    · simp only [hA, if_false, Bool.false_eq_true]
      have := ih (A.left j (h (c.ask k 0 0 p.1.val p.2.val))) (m + 1) _ fl (by omega)
      dsimp only at this ⊢
      rw [show m + (tries A (fun p : Node × Node => h (c.ask k 0 0 p.1 p.2)) (((D h c b tl tr k 0).drop (m + 1)).take n) + 1) =
        m + 1 + tries A (fun p : Node × Node => h (c.ask k 0 0 p.1 p.2)) (((D h c b tl tr k 0).drop (m + 1)).take n) by omega]
      split_ifs
      · rw [compBlocks_pure]; omega
      · omega

/-- **On a good hash the calls are at most those of the model.** -/
private theorem searchU_lazy (h1 : One c) (A : Judge) (rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))) {b n : Nat} {tl tr : Tr} {k : Nat} (hw : WFt (.join b n tl tr))
    (hg : Gd h c (.join b n tl tr) k 0) :
    compBlocks h (searchU c A rest (.join b n tl tr) k) ≤ lzyU merkleNodeOf rsd A (shp (.join b n tl tr)) (orcT h c (.join b n tl tr) k 0) := by
  obtain ⟨_, _, _, _, i0⟩ := inv_init h c (.join b n tl tr) k 0
  have key := try_blocks h c h1 A rest hw hg n SKIP_K 0 _ i0 (by have := hg.2.2.2; omega)
  have z2 : ∀ t : Tr, (lt (St.init t)).sz = 0 := by
    intro t
    induction t with
    | tip r => rfl
    | join b n l r hl hr => simp [St.init, lt, Lt.sz, hl, hr]
  have eL : lst merkleNodeOf rsd (shp (.join b n tl tr)) (orcT h c (.join b n tl tr) k 0).1 = (D h c b tl tr k 0).take n := by
    rw [D, E_eq h c tl, E_eq h c tr, agree_eq]; rfl
  have eT : ∀ T, ta h c b tl tr k 0 T = tauH (eqr (rsd b)) (vls merkleNodeOf rsd (shp tl) (orcT h c tl (k - 1) (2 * 0))) (vls merkleNodeOf rsd (shp tr) (orcT h c tr (k - 1) (2 * 0 + 1))) T :=
    fun T => by rw [ta, E_eq h c tl, E_eq h c tr, agree_eq]
  have eZ : ∀ T, lzy merkleNodeOf rsd (shp (.join b n tl tr)) T (orcT h c (.join b n tl tr) k 0).1 = ta h c b tl tr k 0 T +
      lzy merkleNodeOf rsd (shp tl) ((ta h c b tl tr k 0 T + 1) / 2) (orcT h c tl (k - 1) (2 * 0)).1 +
      lzy merkleNodeOf rsd (shp tr) (ta h c b tl tr k 0 T / 2) (orcT h c tr (k - 1) (2 * 0 + 1)).1 := fun T => by rw [eT]; rfl
  simp only [z2, List.drop_zero, Nat.zero_add, Nat.add_zero] at key
  obtain ⟨T, hT⟩ : ∃ T, tries A (fun p : Node × Node => h (c.ask k 0 0 p.1 p.2)) ((D h c b tl tr k 0).take n) = T := ⟨_, rfl⟩
  have hT' : tries A (orcT h c (.join b n tl tr) k 0).2 (lst merkleNodeOf rsd (shp (.join b n tl tr)) (orcT h c (.join b n tl tr) k 0).1) = T := by rw [eL]; exact hT
  rw [hT] at key
  rw [searchU, lzyU, hT', eZ]
  omega
end

section
variable {α : Type} (c : Ctx)

open Classical in
/-- The functions below the root and the message function are uniform and independent. -/
private theorem ev_orcU {t : Tr} {k : Nat} (hc : AskInjAt c t k 0) (hf : Fits t k) {c0 : RCache} (h0 : Fresh c t k c0) (h2 : ∀ x, c0 (iq c t k 0 x) = none) (Q : Finset Query)
    (hQ : ∀ x, cq c t k 0 x ∈ Q) (hQ2 : ∀ x, iq c t k 0 x ∈ Q) (F : Orc Node Ans (shp t) × (Inp Node (shp t) → Ans) → ℝ) (hF : ∀ o, 0 ≤ F o) :
    expectedValue (tableDraw Q) (fun g => ENNReal.ofReal (F (orcT (extend Q c0 g) c t k 0))) = ENNReal.ofReal (Finset.univ.expect F) := by
  rw [ev_table Q (fun g => F (orcT (extend Q c0 g) c t k 0)) fun _ => hF _]
  congr 1
  let E := (Equiv.sumArrowEquivProdArrow (Cel (shp t)) (Inp Node (shp t)) Ans).trans ((ce (shp t)).prodCongr (Equiv.refl _))
  have he : Function.Injective (Sum.elim (fun x => (⟨cq c t k 0 x, hQ x⟩ : Q)) fun x => ⟨iq c t k 0 x, hQ2 x⟩) := by
    refine Function.Injective.sumElim (fun x y e => cq_inj c t k 0 hc hf (Subtype.ext_iff.1 e)) (fun x y e => iq_inj c t k 0 hc (Subtype.ext_iff.1 e)) fun x y e => ?_
    obtain ⟨j, i', n, a, b, g, g', e1⟩ := cq_at c t k 0 hf x
    obtain ⟨n', a', b', g2, e2⟩ := iq_at c t k 0 y
    have e := Subtype.ext_iff.1 e
    simp only [e1, e2] at e
    have := (hc _ _ _ _ _ _ _ _ _ _ g' g2 e).1
    omega
  rw [← ex_equiv E F, ← ex_pull (V := Ans) id bal_id _ he fun f => F (E f)]
  refine Finset.expect_congr rfl fun g _ => congrArg F ?_
  rw [orcT_eq]
  refine Prod.ext (congrArg (ce (shp t)) (funext fun x => ?_)) (funext fun x => ?_)
  · simp [extend, h0 x, hQ x]
  · simp [extend, h2 x, hQ2 x, E]

open Classical in
/-- **Cost of one tree without a sent counter**, for any program that does no worse than the model on a good hash and never makes more than `C` calls. -/
private theorem V_unsent_le (A : Ans → Bool) (p : OracleComp HashSpec α) {t : Tr} {k C : Nat} (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t)
    (hg : ∀ h : Hash, Gd h c t k 0 → compBlocks h p ≤ lzyU merkleNodeOf rsd A (shp t) (orcT h c t k 0)) (hh : ∀ h : Hash, compBlocks h p ≤ C) {c0 : RCache}
    (h0 : Fresh c t k c0) (h2 : ∀ x, c0 (iq c t k 0 x) = none) (z : ℝ) (hz : 1 ≤ z) :
    S2795.Budgets.V (ENNReal.ofReal z) p c0 ≤ ENNReal.ofReal (MoU merkleNodeOf rsd A z (shp t) + errG (1 / 2 ^ 126) (shp t) * z ^ C) := by
  have z0 : 0 ≤ z := by linarith
  set Q := footprint (countBlocks p) ∪ (Finset.univ.image (cq c t k 0) ∪ Finset.univ.image (iq c t k 0))
  set N : Orc Node Ans (shp t) × (Inp Node (shp t) → Ans) → ℝ := fun o => (if Goodn merkleNodeOf rsd (shp t) o.1 then z ^ lzyU merkleNodeOf rsd A (shp t) o else 0) +
    (if ¬ Goodn merkleNodeOf rsd (shp t) o.1 then 1 else 0) * z ^ C
  unfold S2795.Budgets.V
  rw [ev_run (countBlocks p) Q Finset.subset_union_left c0 fun r => ENNReal.ofReal z ^ r.2]
  refine le_trans (expectedValue_mono _ fun g => ?_) ((ev_orcU c hc hf h0 h2 Q (fun x => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
    (fun x => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))) N fun o => by
      simp only [N]; split_ifs <;> positivity).le.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [evalWithAnswerFn_countBlocks, ← ENNReal.ofReal_pow z0]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [N]
    by_cases g1 : Goodn merkleNodeOf rsd (shp t) (orcT (extend Q c0 g) c t k 0).1
    · simp only [g1, if_true, not_true, if_false, zero_mul, add_zero]
      exact pow_le_pow_right₀ hz (hg _ ((Gd_iff _ c t k 0).2 g1))
    · simp only [g1, if_false, not_false_iff, if_true, one_mul, zero_add]
      exact pow_le_pow_right₀ hz (hh _)
  · simp only [N]
    rw [Finset.expect_add_distrib, ← Finset.expect_mul]
    refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_)
      (good_fail merkleNodeOf rsd (1 / 2 ^ 126) share_merkle (shp t) hw.shp hb.bal)) (by positivity))
    · rw [MoU]
    · rw [ShrincsGolfCandidate.Match.ex_prod, pr]
      exact Finset.expect_congr rfl fun o _ => by by_cases g : Goodn merkleNodeOf rsd (shp t) o <;> simp [g]

end

/-- Own calls only, read on one hash. -/
private theorem asked_only {α : Type} {P : Query → Prop} (h : Hash) (p : OracleComp HashSpec α) : OnlyQueries P p → ∀ q ∈ asked h p, P q := by
  induction p using OracleComp.inductionOn with
  | pure a => exact fun _ q hq => absurd hq List.not_mem_nil
  | query_bind q k ih =>
    intro hp r hr
    obtain ⟨h1, h2⟩ : P q ∧ ∀ u, OnlyQueries P (k u) := hp
    rcases List.mem_cons.1 (show r ∈ q :: asked h (k (h q)) from hr) with rfl | hr
    exacts [h1, ih (h q) (h2 _) r hr]

end ShrincsGolfCandidate.Match.Tapered.Cost

namespace ShrincsGolfCandidate.Match.Tapered.Cost
open ShrincsGolfCandidate.Match (Shp errF)
open ShrincsGolfCandidate.Match.Caps

private theorem tail0_0 :
    jt (1 / 2 ^ 126) 6 7667 908393 ≤ 1 / 2 ^ 40 :=
  S2769.Signer.jt_small 6 7667 908393 40 (by norm_num) (by norm_num)
    (Num.check_sound 6 7667 908392 _ _ _ 40 cap0_0)

private theorem tail0_1 :
    jt (1 / 2 ^ 126) 8 1473 7667 ≤ 1 / 2 ^ 40 :=
  S2769.Signer.jt_small 8 1473 7667 40 (by norm_num) (by norm_num)
    (Num.check_sound 8 1473 7666 _ _ _ 40 cap0_1)

private theorem tail0_2 :
    jt (1 / 2 ^ 126) 9 966 1473 ≤ 1 / 2 ^ 40 :=
  S2769.Signer.jt_small 9 966 1473 40 (by norm_num) (by norm_num)
    (Num.check_sound 9 966 1472 _ _ _ 40 cap0_2)

private theorem tail0_3 :
    jt (1 / 2 ^ 126) 7 405 966 ≤ 1 / 2 ^ 40 :=
  S2769.Signer.jt_small 7 405 966 40 (by norm_num) (by norm_num)
    (Num.check_sound 7 405 965 _ _ _ 40 cap0_3)

private theorem tail0_4 :
    jt (1 / 2 ^ 126) 6 201 405 ≤ 1 / 2 ^ 40 :=
  S2769.Signer.jt_small 6 201 405 40 (by norm_num) (by norm_num)
    (Num.check_sound 6 201 404 _ _ _ 40 cap0_4)

private theorem tail0_5 :
    jt (1 / 2 ^ 126) 5 112 201 ≤ 1 / 2 ^ 40 :=
  S2769.Signer.jt_small 5 112 201 40 (by norm_num) (by norm_num)
    (Num.check_sound 5 112 200 _ _ _ 40 cap0_5)

private theorem tail0_6 :
    jt (1 / 2 ^ 126) 5 92 112 ≤ 1 / 2 ^ 40 :=
  S2769.Signer.jt_small 5 92 112 40 (by norm_num) (by norm_num)
    (Num.check_sound 5 92 111 _ _ _ 40 cap0_6)

private theorem tail0_zero92 : jt (1 / 2 ^ 126) 0 11 92 ≤ 1 / 2 ^ 200 :=
  jt_zero _ (by positivity) le_rfl 11 92 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem err0 : errF (1 / 2 ^ 126) (tr 0) ≤ 1 / 2 ^ 33 := by
  refine (errF_le (1 / 2 ^ 126)
    [(6, 7667, 908393, 1461501637330902918203684832716283019655932542976),
     (8, 1473, 7667, 1461501637330902918203684832716283019655932542976),
     (9, 966, 1473, 1461501637330902918203684832716283019655932542976),
     (7, 405, 966, 1461501637330902918203684832716283019655932542976),
     (6, 201, 405, 1461501637330902918203684832716283019655932542976),
     (5, 112, 201, 1461501637330902918203684832716283019655932542976),
     (5, 92, 112, 1461501637330902918203684832716283019655932542976),
     (0, 11, 92, 1)] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨tail0_0.trans (by norm_num),
        tail0_1.trans (by norm_num),
        tail0_2.trans (by norm_num),
        tail0_3.trans (by norm_num),
        tail0_4.trans (by norm_num),
        tail0_5.trans (by norm_num),
        tail0_6.trans (by norm_num),
        (tail0_zero92.trans (by norm_num))⟩) _ 185610707941024670611867973754967943496303432958080 (by decide +kernel)).trans ?_
  norm_num

private theorem tail1_0 :
    jt (1 / 2 ^ 126) 6 7859 953929 ≤ 1 / 2 ^ 46 :=
  S2769.Signer.jt_small 6 7859 953929 46 (by norm_num) (by norm_num)
    (Num.check_sound 6 7859 953928 _ _ _ 46 cap1_0)

private theorem tail1_1 :
    jt (1 / 2 ^ 126) 8 1495 7859 ≤ 1 / 2 ^ 46 :=
  S2769.Signer.jt_small 8 1495 7859 46 (by norm_num) (by norm_num)
    (Num.check_sound 8 1495 7858 _ _ _ 46 cap1_1)

private theorem tail1_2 :
    jt (1 / 2 ^ 126) 9 979 1495 ≤ 1 / 2 ^ 46 :=
  S2769.Signer.jt_small 9 979 1495 46 (by norm_num) (by norm_num)
    (Num.check_sound 9 979 1494 _ _ _ 46 cap1_2)

private theorem tail1_3 :
    jt (1 / 2 ^ 126) 7 411 979 ≤ 1 / 2 ^ 46 :=
  S2769.Signer.jt_small 7 411 979 46 (by norm_num) (by norm_num)
    (Num.check_sound 7 411 978 _ _ _ 46 cap1_3)

private theorem tail1_4 :
    jt (1 / 2 ^ 126) 6 206 411 ≤ 1 / 2 ^ 46 :=
  S2769.Signer.jt_small 6 206 411 46 (by norm_num) (by norm_num)
    (Num.check_sound 6 206 410 _ _ _ 46 cap1_4)

private theorem tail1_5 :
    jt (1 / 2 ^ 126) 5 116 206 ≤ 1 / 2 ^ 46 :=
  S2769.Signer.jt_small 5 116 206 46 (by norm_num) (by norm_num)
    (Num.check_sound 5 116 205 _ _ _ 46 cap1_5)

private theorem tail1_6 :
    jt (1 / 2 ^ 126) 4 72 116 ≤ 1 / 2 ^ 46 :=
  S2769.Signer.jt_small 4 72 116 46 (by norm_num) (by norm_num)
    (Num.check_sound 4 72 115 _ _ _ 46 cap1_6)

private theorem tail1_7 :
    jt (1 / 2 ^ 126) 4 63 72 ≤ 1 / 2 ^ 46 :=
  S2769.Signer.jt_small 4 63 72 46 (by norm_num) (by norm_num)
    (Num.check_sound 4 63 71 _ _ _ 46 cap1_7)

private theorem tail1_zero63 : jt (1 / 2 ^ 126) 0 10 63 ≤ 1 / 2 ^ 200 :=
  jt_zero _ (by positivity) le_rfl 10 63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem tail1_zero72 : jt (1 / 2 ^ 126) 0 10 72 ≤ 1 / 2 ^ 200 :=
  jt_zero _ (by positivity) le_rfl 10 72 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem err1 : errF (1 / 2 ^ 126) (tr 1) ≤ 1 / 2 ^ 38 := by
  refine (errF_le (1 / 2 ^ 126)
    [(6, 7859, 953929, 22835963083295358096932575511191922182123945984),
     (8, 1495, 7859, 22835963083295358096932575511191922182123945984),
     (9, 979, 1495, 22835963083295358096932575511191922182123945984),
     (7, 411, 979, 22835963083295358096932575511191922182123945984),
     (6, 206, 411, 22835963083295358096932575511191922182123945984),
     (5, 116, 206, 22835963083295358096932575511191922182123945984),
     (4, 72, 116, 22835963083295358096932575511191922182123945984),
     (4, 63, 72, 22835963083295358096932575511191922182123945984),
     (0, 10, 63, 1),
     (0, 10, 72, 1)] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨tail1_0.trans (by norm_num),
        tail1_1.trans (by norm_num),
        tail1_2.trans (by norm_num),
        tail1_3.trans (by norm_num),
        tail1_4.trans (by norm_num),
        tail1_5.trans (by norm_num),
        tail1_6.trans (by norm_num),
        tail1_7.trans (by norm_num),
        (tail1_zero63.trans (by norm_num)),
        (tail1_zero72.trans (by norm_num))⟩) _ 5640482881573953449942346151264404778984614658296 (by decide +kernel)).trans ?_
  norm_num

private theorem tail2_0 :
    jt (1 / 2 ^ 126) 5 6594 1342794 ≤ 1 / 2 ^ 51 :=
  S2769.Signer.jt_small 5 6594 1342794 51 (by norm_num) (by norm_num)
    (Num.check_sound 5 6594 1342793 _ _ _ 51 cap2_0)

private theorem tail2_1 :
    jt (1 / 2 ^ 126) 9 1947 6594 ≤ 1 / 2 ^ 51 :=
  S2769.Signer.jt_small 9 1947 6594 51 (by norm_num) (by norm_num)
    (Num.check_sound 9 1947 6593 _ _ _ 51 cap2_1)

private theorem tail2_2 :
    jt (1 / 2 ^ 126) 9 1108 1947 ≤ 1 / 2 ^ 51 :=
  S2769.Signer.jt_small 9 1108 1947 51 (by norm_num) (by norm_num)
    (Num.check_sound 9 1108 1946 _ _ _ 51 cap2_2)

private theorem tail2_3 :
    jt (1 / 2 ^ 126) 7 436 1108 ≤ 1 / 2 ^ 51 :=
  S2769.Signer.jt_small 7 436 1108 51 (by norm_num) (by norm_num)
    (Num.check_sound 7 436 1107 _ _ _ 51 cap2_3)

private theorem tail2_4 :
    jt (1 / 2 ^ 126) 6 213 436 ≤ 1 / 2 ^ 51 :=
  S2769.Signer.jt_small 6 213 436 51 (by norm_num) (by norm_num)
    (Num.check_sound 6 213 435 _ _ _ 51 cap2_4)

private theorem tail2_5 :
    jt (1 / 2 ^ 126) 5 119 213 ≤ 1 / 2 ^ 51 :=
  S2769.Signer.jt_small 5 119 213 51 (by norm_num) (by norm_num)
    (Num.check_sound 5 119 212 _ _ _ 51 cap2_5)

private theorem tail2_6 :
    jt (1 / 2 ^ 126) 4 75 119 ≤ 1 / 2 ^ 51 :=
  S2769.Signer.jt_small 4 75 119 51 (by norm_num) (by norm_num)
    (Num.check_sound 4 75 118 _ _ _ 51 cap2_6)

private theorem tail2_zero75 : jt (1 / 2 ^ 126) 0 10 75 ≤ 1 / 2 ^ 200 :=
  jt_zero _ (by positivity) le_rfl 10 75 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem err2 : errF (1 / 2 ^ 126) (tr 2) ≤ 1 / 2 ^ 44 := by
  refine (errF_le (1 / 2 ^ 126)
    [(5, 6594, 1342794, 713623846352979940529142984724747568191373312),
     (9, 1947, 6594, 713623846352979940529142984724747568191373312),
     (9, 1108, 1947, 713623846352979940529142984724747568191373312),
     (7, 436, 1108, 713623846352979940529142984724747568191373312),
     (6, 213, 436, 713623846352979940529142984724747568191373312),
     (5, 119, 213, 713623846352979940529142984724747568191373312),
     (4, 75, 119, 713623846352979940529142984724747568191373312),
     (0, 10, 75, 1)] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨tail2_0.trans (by norm_num),
        tail2_1.trans (by norm_num),
        tail2_2.trans (by norm_num),
        tail2_3.trans (by norm_num),
        tail2_4.trans (by norm_num),
        tail2_5.trans (by norm_num),
        tail2_6.trans (by norm_num),
        (tail2_zero75.trans (by norm_num))⟩) _ 90630228486828452447201159060042941160304410752 (by decide +kernel)).trans ?_
  norm_num

private theorem tail3_0 : jt (1 / 2 ^ 126) 19 7183 1 ≤ 1 / 2 ^ 140 :=
  S2769.Signer.jt_big 19 7183 1 140 (by norm_num) (by norm_num) (ckRoot_sound 19 7183 18195737869231482528 140 (by decide +kernel))
    (ckRoot_sound 19 7181 18195807280661565945 100 (by decide +kernel))
private theorem tail3_1 : jt (1 / 2 ^ 126) 8 1492 7183 ≤ 1 / 2 ^ 140 :=
  S2769.Signer.jt_big 8 1492 7183 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1492 7182 44451 3642 52 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 8 1490 7182 44220 3645 52 100 (by decide +kernel))
private theorem tail3_2 : jt (1 / 2 ^ 126) 7 543 1492 ≤ 1 / 2 ^ 140 :=
  S2769.Signer.jt_big 7 543 1492 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 543 1491 35657 3319 47 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 7 541 1491 35387 3323 47 100 (by decide +kernel))
private theorem tail3_3 : jt (1 / 2 ^ 126) 6 274 543 ≤ 1 / 2 ^ 140 :=
  S2769.Signer.jt_big 6 274 543 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 274 542 38640 3129 49 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 6 272 542 38261 3131 49 100 (by decide +kernel))
private theorem tail3_4 : jt (1 / 2 ^ 126) 4 134 274 ≤ 1 / 2 ^ 140 :=
  S2769.Signer.jt_big 4 134 274 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 134 273 78615 3381 71 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 132 273 77554 3378 70 100 (by decide +kernel))
private theorem tail3_5 : jt (1 / 2 ^ 126) 4 115 134 ≤ 1 / 2 ^ 140 :=
  S2769.Signer.jt_big 4 115 134 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 115 133 65591 3172 64 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 113 133 64557 3166 63 100 (by decide +kernel))
private theorem tail3_6 : jt (1 / 2 ^ 126) 4 112 115 ≤ 1 / 2 ^ 140 :=
  S2769.Signer.jt_big 4 112 115 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 112 114 63478 3123 62 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 110 114 62446 3117 62 100 (by decide +kernel))

private theorem tail3_zero112 : jt (1 / 2 ^ 126) 0 12 112 ≤ 1 / 2 ^ 200 :=
  jt_zero _ (by positivity) le_rfl 12 112 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem tail3_zero115 : jt (1 / 2 ^ 126) 0 12 115 ≤ 1 / 2 ^ 200 :=
  jt_zero _ (by positivity) le_rfl 12 115 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem err3 : errF (1 / 2 ^ 126) (tr 3) ≤ 1 / 2 ^ 132 := by
  refine (errF_le (1 / 2 ^ 126)
    [(19, 7183, 1, 1152921504606846976),
     (8, 1492, 7183, 1152921504606846976),
     (7, 543, 1492, 1152921504606846976),
     (6, 274, 543, 1152921504606846976),
     (4, 134, 274, 1152921504606846976),
     (4, 115, 134, 1152921504606846976),
     (4, 112, 115, 1152921504606846976),
     (0, 12, 112, 1),
     (0, 12, 115, 1)] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨tail3_0.trans (by norm_num),
        tail3_1.trans (by norm_num),
        tail3_2.trans (by norm_num),
        tail3_3.trans (by norm_num),
        tail3_4.trans (by norm_num),
        tail3_5.trans (by norm_num),
        tail3_6.trans (by norm_num),
        (tail3_zero112.trans (by norm_num)),
        (tail3_zero115.trans (by norm_num))⟩) _ 117597993469898391655 (by decide +kernel)).trans ?_
  norm_num

end ShrincsGolfCandidate.Match.Tapered.Cost

namespace ShrincsGolfCandidate.Match.Tapered.Cost

open ShrincsGolf OracleComp OracleSpec Finset
open ShrincsGolfCandidate.S2769 (Tr VT Ctx Judge fullU merkleNodeOf searchM)
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2769.Bud (askU)
open ShrincsGolfCandidate.S2769.BudU (only_full)
open ShrincsGolfCandidate.S2795.Budgets (zSign one_le_zSign V V_pure V_bind_le V_of_compBlocks_le RCache)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind compBlocks_pure compBlocks_hQuery)
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.Match (Shp errF errG BalAt Mo)
open ShrincsGolfCandidate.Match.Cost
open scoped BigOperators ENNReal

local notation "zS" => zR 3744996

private theorem zSign_eq : zSign = ENNReal.ofReal zS := by
  rw [ShrincsGolfCandidate.S2795.Budgets.zSign_eq_ofReal, zR] <;> norm_num [ShrincsGolf.BUDGET_SIGN]

theorem sqs_le (l : ℕ) (hl : l < 4) : sqs (tr l) ≤ 2 ^ 40 := by
  interval_cases l <;> decide +kernel

private theorem errF_offers (l : ℕ) (hl : l < 3) : errF (1 / 2 ^ 126) (tr l) ≤ 1 / 2 ^ 33 := by
  interval_cases l
  · exact err0
  · exact err1.trans (by norm_num)
  · exact err2.trans (by norm_num)

/-- Contribution of short lists and twins at the signing rate. -/
theorem offer_error (l : ℕ) (hl : l < 3) :
    errG (1 / 2 ^ 126) (tr l) * zS ^ offerCap l ≤ (2 ^ 40 + 1 : ℕ) / (S : ℝ) := by
  have hs : (sqs (tr l) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast sqs_le l (by omega)
  have hE : errG (1 / 2 ^ 126) (tr l) ≤ 1 / 2 ^ 33 + 1 / 2 ^ 86 := by
    refine (errG_le (by positivity) _).trans (add_le_add (errF_offers l hl) ?_)
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans (by norm_num)
  have hpow : zS ^ 2097152 ≤ (2 : ℝ) ^ 9 := by
    rw [zR, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 9]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine (mul_le_mul hE ((pow_le_pow_right₀ (zR_one _) (offerCap_le l hl)).trans hpow)
    (pow_nonneg (zero_le_one.trans (zR_one _)) _) (by positivity)).trans ?_
  norm_num [S]

/-- The lazy phase charges list calls and message offers jointly. -/
theorem offer_moment (l : ℕ) (hl : l < 3) (hb : BalAt merkleNodeOf rsd (tr l)) (A : Judge)
    (hA : (𝔼 v : BitVec 256, if A v then (1 : ℝ) else 0) = ((KH * NS (l + 1) : ℕ) : ℝ) / Tt) :
    MoU merkleNodeOf rsd A zS (tr l) ≤ (J l).R / S := by
  rw [← (offer_payment l hl).1] at hA
  have hmon := F_mon (zR_one 3744996) zS_rate.1
  have bound {a d : ℕ}
      (hfit : fits rules (J l).b a d (J l).C (tr l) = true)
      (hcheck : rtU 18446798701602677371 18446798701602677395 (J l) (F a) (F d) = true) :
      MoU merkleNodeOf rsd A zS (tr l) ≤ (J l).R / S := by
    obtain ⟨n, left, right, hroot, hleft, hright, hcap, hC⟩ := fits_ok hfit
    rw [hroot] at hb ⊢
    have hk := kind_ok (π := merkleNodeOf) (res := rsd) (zR_one 3744996)
      F rfl hmon rules (rules_ok (zR_one 3744996) zS_rate.1)
    exact MoU_rt hcheck (zR_one _) zS_rate.2 zS_rate.1 hA hb.1 hcap hC (hmon _)
      (hmon _) (hk _ _ hb.2.1 hleft) (hk _ _ hb.2.2 hright)
  interval_cases l
  · exact bound fit0 j0
  · exact bound fit1 j1
  · exact bound fit2 j2

private theorem hard_at : ∀ t : Tr, hardAt (shp t) = t.hardAt
  | .tip _ => rfl
  | .join _ n l r => by
    change 2 * n + hardAt (shp l) + hardAt (shp r) = 2 * n + l.hardAt + r.hardAt
    rw [hard_at l, hard_at r]

theorem hard_of_shape {l : ℕ} (hl : l < 4) {t : Tr} (ht : shp t = tr l) :
    t.hard = HB l := by
  rw [← hard_eq_HB l hl, ← ht]
  cases t with
  | tip r => rfl
  | join b n left right =>
    change left.hardAt + right.hardAt = hardAt (shp left) + hardAt (shp right)
    rw [hard_at, hard_at]

/-- Hard cap on the search including all attempted offers. -/
theorem hard60 {l : ℕ} (hl : l < 3) {t : Tr} (ht : shp t = tr l)
    {c : Ctx} (h1 : One c) (A : Judge) (k : ℕ) (h : Hash) :
    compBlocks h (fullU c A t k) ≤ offerCap l := by
  obtain ⟨b, left, right, hj⟩ := offer_root l hl
  have hshape := ht.trans hj
  have hhard := hard_of_shape (by omega) ht
  have e : compBlocks h (fullU c A t k) = (asked h (fullU c A t k)).length := by
    rw [compBlocks_asked, List.map_congr_left (g := fun _ => 1)
      (asked_only h _ (only_full (P := fun q => q.blocks = 1) h1 A _ _))]
    simp
  rw [e]
  cases t with
  | tip r => cases hshape
  | join bits n tl tr' =>
    obtain ⟨-, hn, -, -⟩ := Shp.join.inj hshape
    exact (fullU_calls h c A bits n tl tr' k).trans (by rw [hhard, hn]; exact le_rfl)

/-- Charge one repeat of the message call on success. -/
theorem hardAsk60 {l : ℕ} (hl : l < 3) {t : Tr} (ht : shp t = tr l)
    {c : Ctx} (h1 : One c) (A : Judge) (k : ℕ) (h : Hash) :
    compBlocks h (askU fullU c A t k) ≤ offerCap l + 1 := by
  unfold askU
  rw [compBlocks_bind]
  refine Nat.add_le_add (hard60 hl ht h1 A k h) ?_
  cases evalWithAnswerFn h (fullU c A t k) with
  | none => exact Nat.zero_le _
  | some q =>
    dsimp only
    rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
    exact (h1 ..).le

/-- The real oracle search, or a program with the same call bounds, before
the repeat of the accepting message call. -/
theorem joint60 {l : ℕ} (hl : l < 3) {t : Tr} (ht : shp t = tr l)
    {c : Ctx} {k : ℕ} (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t)
    (hb : Bits t) (h1 : One c) (A : Judge)
    (hA : (𝔼 v : BitVec 256, if A v then (1 : ℝ) else 0) = ((KH * NS (l + 1) : ℕ) : ℝ) / Tt)
    {β : Type} (P : OracleComp HashSpec β)
    (hP : ∀ h, Gd h c t k 0 → compBlocks h P ≤ compBlocks h (fullU c A t k))
    (hh : ∀ h, compBlocks h P ≤ offerCap l) (ch : RCache)
    (h0 : ∀ k i n a b, ch (c.ask k i n a b) = none) :
    S2795.Budgets.V zSign P ch ≤ ENNReal.ofReal (SrN (l + 1) / 10 ^ 10) * zSign ^ (signingCalls l - 1) := by
  obtain ⟨-, -, hx, hn⟩ := offer_payment l hl
  have z0 : 0 ≤ zS := zero_le_one.trans (zR_one _)
  have hM : MoU merkleNodeOf rsd A zS (shp t) ≤ (J l).R / S := by
    rw [ht]
    exact offer_moment l hl (ht ▸ hb.bal) A hA
  have hE : errG (1 / 2 ^ 126) (shp t) * zS ^ offerCap l ≤ (2 ^ 40 + 1 : ℕ) / (S : ℝ) := by
    rw [ht]
    exact offer_error l hl
  have hn' : (((J l).R : ℝ) + ((2 ^ 40 + 1 : ℕ) : ℝ)) * 10 ^ 10 ≤
      SrN (l + 1) * (pwL 18446798701602677371 16 (signingCalls l - 1) : ℕ) := by exact_mod_cast hn
  have g := hn'.trans (mul_le_mul_of_nonneg_left (pwL_le z0 zS_rate.2 16 _ hx) (Nat.cast_nonneg _))
  have g5 : ((J l).R : ℝ) / S + (2 ^ 40 + 1 : ℕ) / (S : ℝ) ≤
      SrN (l + 1) / 10 ^ 10 * zS ^ (signingCalls l - 1) := by
    rw [← add_div, div_le_iff₀ S_pos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [zSign_eq, ← ENNReal.ofReal_pow z0, ← ENNReal.ofReal_mul (by positivity)]
  cases t with
  | tip r =>
    obtain ⟨_, _, _, hroot⟩ := offer_root l hl
    cases ht.trans hroot
  | join b n tl tr' =>
    exact (V_unsent_le c A P hc hf hw hb
      (fun h hg => (hP h hg).trans (searchU_lazy h _ h1 _ _ hw hg)) hh
      (fresh_of h0 _ _) (fun _ => h0 ..) zS (zR_one _)).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- The full search including the second hash of the accepting pair. -/
theorem ask60 {l : ℕ} (hl : l < 3) {t : Tr} (ht : shp t = tr l)
    {c : Ctx} {k : ℕ} (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t)
    (hb : Bits t) (h1 : One c) (A : Judge)
    (hA : (𝔼 v : BitVec 256, if A v then (1 : ℝ) else 0) = ((KH * NS (l + 1) : ℕ) : ℝ) / Tt)
    (ch : RCache) (h0 : ∀ k i n a b, ch (c.ask k i n a b) = none) :
    S2795.Budgets.V zSign (askU fullU c A t k) ch ≤ ENNReal.ofReal (SrN (l + 1) / 10 ^ 10) * zSign ^ signingCalls l := by
  have e : signingCalls l = signingCalls l - 1 + 1 := by
    have := (offer_payment l hl).2.1
    omega
  rw [e, pow_succ zSign, ← mul_assoc]
  refine (V_bind_le zSign _ _ ch zSign fun x _ => ?_).trans
    (mul_le_mul' (joint60 hl ht hc hf hw hb h1 A hA _ (fun _ _ => le_rfl) (hard60 hl ht h1 A k) ch h0) le_rfl)
  obtain ⟨o, c'⟩ := x
  cases o with
  | none => dsimp only; rw [V_pure]; exact one_le_zSign
  | some q =>
    refine (V_of_compBlocks_le zSign one_le_zSign _ 1 (fun h => ?_) _).trans (pow_one _).le
    rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
    exact (h1 ..).le

section
variable {P : Ctx → Tr → Nat → OracleComp HashSpec (Option (VT × VT))} (hP : Like P)
  {t : Tr} (ht : shp t = tr 3) {c : Ctx} {k : ℕ} (hc : AskInjAt c t k 0)
  (hf : Fits t k) (hw : WFt t) (hb : Bits t) (h1 : One c)
include hP ht hc hf hw hb h1

/-- The layer-3 search at the signing rate. -/
theorem top60 : Pays P (ENNReal.ofReal zS) c t k (signingCalls 3) := by
  have hhard := hard_of_shape (l := 3) (by decide) ht
  have hR : Mo merkleNodeOf rsd zS (shp t) 1 ≤ (19156326309960749625 : ℕ) / S := by
    rw [ht]
    exact top_moment (zR_one _) zS_rate.1 (ht ▸ hb.bal)
  exact cost_of hP (by rw [hhard]; decide) hc hf hw hb h1 (zR_one _) (zR_pow (by decide))
    (by rw [hhard]; decide) (by rw [ht]; exact sqs_le 3 (by decide))
    (by rw [ht]; exact weak err3 (by decide)) hR zS_rate.2 (by decide) (Nat.ble_eq_true_of_le pays3)

/-- The layer-3 search at the key-generation rate. -/
theorem key60 : Pays P (ENNReal.ofReal (zR 395263)) c t k keygenCalls := by
  have hhard := hard_of_shape (l := 3) (by decide) ht
  have hR : Mo merkleNodeOf rsd (zR 395263) (shp t) 1 ≤ (26401308025754382810 : ℕ) / S := by
    rw [ht]
    exact key_moment (zR_one _) zK_rate.1 (ht ▸ hb.bal)
  exact cost_of hP (by rw [hhard]; decide) hc hf hw hb h1 (zR_one _) (zR_pow (by decide))
    (by rw [hhard]; decide) (by rw [ht]; exact sqs_le 3 (by decide))
    (by rw [ht]; exact weak err3 (by decide)) hR zK_rate.2 (by decide) (Nat.ble_eq_true_of_le pays4)
end

end ShrincsGolfCandidate.Match.Tapered.Cost

namespace ShrincsGolfCandidate.Match.Tapered.Cost

open Finset BigOperators
open ShrincsGolfCandidate.S2769 (htL htW htV htCarryT skipOK N_HTX N_SKIP K_HIT_144)
open ShrincsGolfCandidate.S2795 (cntW digFind unrankHalf)
open ShrincsGolfCandidate.S2795.Scheme.Counts (cntRow)
open ShrincsGolfCandidate.S2795.Budgets.SignV (card_low_carry row_getD mem_wF wF wG wG_eq)
open ShrincsGolfCandidate.S2795.WotsCode (HalfOK find find_succ digFind_eq find_spec unrankHalf_bij)
open ShrincsGolfCandidate.Match.Cost (Tt)

/-! Count accepted words using the legacy folded-word count, with the
list lemmas supplied by the cost models' Mathlib imports. -/
private theorem skipOK_iff (l : Nat) (v : List Nat) : skipOK l v = true ↔ v.count (htW l - 1) ≤ 2 ∧ S2769.Fold.FoldOK l v := by
  unfold skipOK S2769.startsOf; exact decide_eq_true_iff

private theorem foldBad_lt {m d0 d1 d2 : Nat} (hm : 6 ≤ m) (h : foldBad m d0 d1 d2 = true) : d0 < m ∧ d1 < m ∧ d2 < m := by
  unfold foldBad at h
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  omega

/-- `foldRow`: bad 3-chain triples convolved with `cntRow u V k`. -/
private def foldRow (m u V k : Nat) : Nat :=
  ((List.range (3 * m)).map fun a => if a ≤ V then badCnt m a * (cntRow u V k).getD (V - a) 0 else 0).sum

private theorem list_range_sum (n : Nat) (f : Nat → Nat) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Finset.sum_range_succ, ih]

private theorem badCnt_eq (m a : Nat) : badCnt m a =
    ((Finset.range m ×ˢ Finset.range m).filter fun p => p.1 + p.2 ≤ a ∧ a - p.1 - p.2 < m ∧ foldBad m p.1 p.2 (a - p.1 - p.2) = true).card := by
  unfold badCnt
  rw [list_range_sum]
  simp only [list_range_sum, Finset.card_filter, Finset.sum_product]

private theorem badCnt_zero {m a : Nat} (h : 3 * m ≤ a) : badCnt m a = 0 := by
  rw [badCnt_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range] at hp
  omega

private theorem card_badCnt (m a : Nat) :
    ((wF m 3 a).filter fun q => foldBad m (q.getD 0 0) (q.getD 1 0) (q.getD 2 0) = true).card = badCnt m a := by
  rw [badCnt_eq]
  refine Finset.card_bij' (fun q _ => (q.getD 0 0, q.getD 1 0)) (fun p _ => [p.1, p.2, a - p.1 - p.2]) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, mem_wF, HalfOK, Finset.mem_product, Finset.mem_range] at hq ⊢
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hq
    rcases q with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩⟩ <;> simp at h1
    simp only [List.sum_cons, List.sum_nil, add_zero, List.getD_cons_zero, List.getD_cons_succ] at h3 h4 ⊢
    have a0 := h2 d0 (by simp); have a1 := h2 d1 (by simp); have a2 := h2 d2 (by simp)
    refine ⟨⟨a0, a1⟩, by omega, by omega, ?_⟩
    rwa [show a - d0 - d1 = d2 by omega]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_wF, HalfOK] at hp ⊢
    obtain ⟨⟨h0, h1⟩, h2, h3, h4⟩ := hp
    refine ⟨⟨rfl, fun d hd => ?_, by simp; omega⟩, h4⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  · intro q hq
    simp only [Finset.mem_filter, mem_wF, HalfOK] at hq
    obtain ⟨⟨h1, _, h3⟩, _⟩ := hq
    rcases q with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩⟩ <;> simp at h1
    simp only [List.sum_cons, List.sum_nil, add_zero, List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true, true_and] at h3 ⊢
    omega
  · intro p _; rfl

private theorem foldRow_eq {m u : Nat} (hu : 0 < u) (V k : Nat) :
    foldRow m u V k = ∑ a ∈ Finset.range (V + 1), badCnt m a * cntW u k (V - a) := by
  unfold foldRow
  rw [list_range_sum]
  have h1 : ∑ a ∈ Finset.range (3 * m), (if a ≤ V then badCnt m a * (cntRow u V k).getD (V - a) 0 else 0) =
      ∑ a ∈ Finset.range (min (3 * m) (V + 1)), badCnt m a * cntW u k (V - a) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _))]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a ≤ V := by have := Finset.mem_range.mp ha; omega
      rw [if_pos ha', row_getD hu V k (V - a) (Nat.sub_le _ _)]
    · intro a ha hb
      have : ¬ a ≤ V := by
        have := Finset.mem_range.mp ha
        have : ¬ a < min (3 * m) (V + 1) := fun h => hb (Finset.mem_range.mpr h)
        omega
      rw [if_neg this]
  rw [h1]
  refine Finset.sum_subset (Finset.range_mono (Nat.min_le_right _ _)) fun a ha hb => ?_
  have : 3 * m ≤ a := by
    have := Finset.mem_range.mp ha
    have : ¬ a < min (3 * m) (V + 1) := fun h => hb (Finset.mem_range.mpr h)
    omega
  rw [badCnt_zero this, Nat.zero_mul]

private theorem check_skip_rows_0 : N_SKIP 0 + ∑ j ∈ Finset.range 3, (S2769.Fold.foldA 0).choose j * foldRow (S2769.Fold.foldM 0) (htW 0 - 1) (htV 0 - j * (htW 0 - 1)) (S2769.Fold.foldA 0 - j) =
    ∑ j ∈ Finset.range 3, (htL 0).choose j * (cntRow (htW 0 - 1) (htV 0) (htL 0 - j)).getD (htV 0 - j * (htW 0 - 1)) 0 := by decide +kernel
private theorem check_skip_rows_1 : N_SKIP 1 + ∑ j ∈ Finset.range 3, (S2769.Fold.foldA 1).choose j * foldRow (S2769.Fold.foldM 1) (htW 1 - 1) (htV 1 - j * (htW 1 - 1)) (S2769.Fold.foldA 1 - j) =
    ∑ j ∈ Finset.range 3, (htL 1).choose j * (cntRow (htW 1 - 1) (htV 1) (htL 1 - j)).getD (htV 1 - j * (htW 1 - 1)) 0 := by decide +kernel
private theorem check_skip_rows_2 : N_SKIP 2 + ∑ j ∈ Finset.range 3, (S2769.Fold.foldA 2).choose j * foldRow (S2769.Fold.foldM 2) (htW 2 - 1) (htV 2 - j * (htW 2 - 1)) (S2769.Fold.foldA 2 - j) =
    ∑ j ∈ Finset.range 3, (htL 2).choose j * (cntRow (htW 2 - 1) (htV 2) (htL 2 - j)).getD (htV 2 - j * (htW 2 - 1)) 0 := by decide +kernel
private theorem check_skip_rows_3 : N_SKIP 3 + ∑ j ∈ Finset.range 3, (S2769.Fold.foldA 3).choose j * foldRow (S2769.Fold.foldM 3) (htW 3 - 1) (htV 3 - j * (htW 3 - 1)) (S2769.Fold.foldA 3 - j) =
    ∑ j ∈ Finset.range 3, (htL 3).choose j * (cntRow (htW 3 - 1) (htV 3) (htL 3 - j)).getD (htV 3 - j * (htW 3 - 1)) 0 := by decide +kernel

/-- The sheet's numbers, from rows of `cntW`. -/
private theorem skip_rows : ∀ l < 4, N_SKIP l + ∑ j ∈ Finset.range 3, (S2769.Fold.foldA l).choose j * foldRow (S2769.Fold.foldM l) (htW l - 1) (htV l - j * (htW l - 1)) (S2769.Fold.foldA l - j) =
    ∑ j ∈ Finset.range 3, (htL l).choose j * (cntRow (htW l - 1) (htV l) (htL l - j)).getD (htV l - j * (htW l - 1)) 0 := by
  intro l h
  interval_cases l
  · exact check_skip_rows_0
  · exact check_skip_rows_1
  · exact check_skip_rows_2
  · exact check_skip_rows_3

/-- Words of `k + 3` digits with `j` largest digits `u` and the last 3 digits failing `FoldOK`. -/
private theorem card_bad {m u : Nat} (hm6 : 6 ≤ m) (hm : m ≤ u) (j k V : Nat) :
    ((wF (u + 1) (k + 3) V).filter fun v => v.count u = j ∧ foldBad m (v.getD k 0) (v.getD (k + 1) 0) (v.getD (k + 2) 0) = true).card =
      ∑ a ∈ Finset.range (V + 1), badCnt m a * wG u j k (V - a) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v : List Nat => (v.drop k).sum) (t := Finset.range (V + 1))]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha := Finset.mem_range.mp ha
    rw [← card_badCnt, wG, ← Finset.card_product]
    refine Finset.card_bij' (fun v _ => (v.drop k, v.take k)) (fun x _ => x.2 ++ x.1) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, mem_wF, HalfOK] at hv
      obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩ := hv
      have l3 : (v.drop k).length = 3 := by rw [List.length_drop]; omega
      have g0 : (v.drop k).getD 0 0 = v.getD k 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have g1 : (v.drop k).getD 1 0 = v.getD (k + 1) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have g2 : (v.drop k).getD 2 0 = v.getD (k + 2) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hbad : foldBad m ((v.drop k).getD 0 0) ((v.drop k).getD 1 0) ((v.drop k).getD 2 0) = true := by rwa [g0, g1, g2]
      obtain ⟨b0, b1, b2⟩ := foldBad_lt hm6 hbad
      have lo : ∀ d ∈ v.drop k, d < m := fun d hd => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · rwa [List.getD_eq_getElem _ _ hi] at b0
        · rwa [List.getD_eq_getElem _ _ hi] at b1
        · rwa [List.getD_eq_getElem _ _ hi] at b2
      have e := List.take_append_drop k v
      have es : (v.take k).sum + (v.drop k).sum = V := by rw [← List.sum_append, e, h3]
      have ec : (v.take k).count u + (v.drop k).count u = j := by rw [← List.count_append, e, h4]
      have c0 : (v.drop k).count u = 0 := List.count_eq_zero.mpr fun h => by have := lo _ h; omega
      simp only [Finset.mem_product, Finset.mem_filter, mem_wF, HalfOK]
      exact ⟨⟨⟨l3, lo, h6⟩, hbad⟩, ⟨by rw [List.length_take]; omega, fun d hd => h2 d (List.mem_of_mem_take hd), by omega⟩, by omega⟩
    · rintro ⟨q, p⟩ hx
      simp only [Finset.mem_product, Finset.mem_filter, mem_wF, HalfOK] at hx
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, ⟨h5, h6, h7⟩, h8⟩ := hx
      simp only [Finset.mem_filter, mem_wF, HalfOK]
      have g : ∀ i, (p ++ q).getD (k + i) 0 = q.getD i 0 := fun i => by
        rw [List.getD_append_right _ _ _ _ (by omega), h5, Nat.add_sub_cancel_left]
      refine ⟨⟨⟨by rw [List.length_append]; omega, fun d hd => ?_, by rw [List.sum_append]; omega⟩, ?_, ?_⟩, ?_⟩
      · rcases List.mem_append.mp hd with h | h
        · exact h6 d h
        · have := h2 d h; omega
      · rw [List.count_append, h8, List.count_eq_zero.mpr fun h => by have := h2 _ h; omega, Nat.add_zero]
      · have g0 : (p ++ q).getD k 0 = q.getD 0 0 := by simpa using g 0
        rw [g0, g 1, g 2]; exact h4
      · rw [← h5, List.drop_left]; exact h3
    · intro v _; exact List.take_append_drop k v
    · rintro ⟨q, p⟩ hx
      simp only [Finset.mem_product, Finset.mem_filter, mem_wF, HalfOK] at hx
      obtain ⟨-, ⟨h5, -, -⟩, -⟩ := hx
      simp only [← h5, List.drop_left, List.take_left]
  · intro v hv
    have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
    rw [mem_wF, HalfOK] at h
    have es : (v.take k).sum + (v.drop k).sum = V := by rw [← List.sum_append, List.take_append_drop, h.2.2]
    simp only [Finset.coe_range, Set.mem_Iio]; omega

private theorem sum_bad {m u j k V : Nat} (hu : 0 < u) (hj : j * u ≤ V) :
    ∑ a ∈ Finset.range (V + 1), badCnt m a * wG u j k (V - a) = k.choose j * foldRow m u (V - j * u) (k - j) := by
  rw [foldRow_eq hu, Finset.mul_sum]
  symm
  refine (Finset.sum_congr rfl fun a ha => ?_).trans (Finset.sum_subset (Finset.range_mono (by omega)) fun a ha hb => ?_)
  · have ha := Finset.mem_range.mp ha
    rw [wG_eq, if_pos (by omega), Nat.sub_right_comm]
    ring
  · have ha := Finset.mem_range.mp ha
    have hb : ¬ a < V - j * u + 1 := fun h => hb (Finset.mem_range.mpr h)
    rw [wG_eq u, if_neg (by omega), Nat.mul_zero]

/-- A class of words by its number of largest digits. -/
private theorem card_le2 {S : Finset (List Nat)} {u : Nat} (P : List Nat → Prop) [DecidablePred P] :
    (S.filter fun v => v.count u ≤ 2 ∧ P v).card = ∑ j ∈ Finset.range 3, (S.filter fun v => v.count u = j ∧ P v).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v : List Nat => v.count u) (t := Finset.range 3)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr fun v _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by omega, h.2⟩, h.1⟩⟩)
  · intro v hv
    have := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.1
    simp only [Finset.coe_range, Set.mem_Iio]; omega

/-- Words that the signer takes. -/
private theorem words_skip {l : Nat} (hl : l < 4) : ((wF (htW l) (htL l) (htV l)).filter fun v => skipOK l v = true).card = N_SKIP l := by
  have hw : 2 ≤ htW l ∧ 2 * (htW l - 1) ≤ htV l ∧ 6 ≤ S2769.Fold.foldM l ∧ S2769.Fold.foldM l ≤ htW l - 1 ∧ S2769.Fold.foldA l + 3 = htL l := by interval_cases l <;> decide
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw
  have jl : ∀ j ∈ Finset.range 3, j * (htW l - 1) ≤ htV l := fun j hj => (Nat.mul_le_mul_right _ (by have := Finset.mem_range.mp hj; omega)).trans w2
  have e1 : ((wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ True).card =
      ∑ j ∈ Finset.range 3, (htL l).choose j * (cntRow (htW l - 1) (htV l) (htL l - j)).getD (htV l - j * (htW l - 1)) 0 := by
    rw [card_le2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [row_getD (by omega) _ _ _ (Nat.sub_le _ _), ← (wG_eq (htW l - 1) (htL l) j (htV l)).trans (if_pos (jl j hj)), wG, Nat.sub_add_cancel (by omega)]
    simp only [and_true]
  have e2 : ((wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ ¬ S2769.Fold.FoldOK l v).card =
      ∑ j ∈ Finset.range 3, (S2769.Fold.foldA l).choose j * foldRow (S2769.Fold.foldM l) (htW l - 1) (htV l - j * (htW l - 1)) (S2769.Fold.foldA l - j) := by
    rw [card_le2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← sum_bad (by omega) (jl j hj), ← card_bad w3 w4, Nat.sub_add_cancel (by omega), w5]
    refine congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
    unfold S2769.Fold.FoldOK foldBad
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    tauto
  have e3 := Finset.card_filter_add_card_filter_not (s := (wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ True) (fun v => S2769.Fold.FoldOK l v)
  rw [Finset.filter_filter, Finset.filter_filter] at e3
  simp only [and_true] at e1 e3
  have e4 : ((wF (htW l) (htL l) (htV l)).filter fun v => skipOK l v = true) = (wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ S2769.Fold.FoldOK l v :=
    Finset.filter_congr fun v _ => skipOK_iff l v
  have := skip_rows l hl
  rw [e4]; omega


/-- Read the coefficients of the packed integer starting at its constant term. -/
private def unpackCoefficients (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v % base :: unpackCoefficients base n (v / base)

private theorem coefficient_at (base : ℕ) : ∀ {n j : ℕ} (hj : j < n) (v : ℕ),
    (unpackCoefficients base n v).getD j 0 = v / base ^ j % base
  | n + 1, 0, _, v => by simp [unpackCoefficients]
  | n + 1, j + 1, hj, v => by
    simp only [unpackCoefficients, List.getD_cons_succ]
    rw [coefficient_at base (by omega : j < n), Nat.div_div_eq_div_mul, Nat.pow_succ,
      Nat.mul_comm base (base ^ j)]

private def packedRow (w n V : ℕ) : List ℕ :=
  unpackCoefficients (2 ^ 160) (V + 1) (((2 ^ (160 * w) - 1) / (2 ^ 160 - 1)) ^ n)

set_option maxRecDepth 100000 in
private theorem packed43 (n : ℕ) (hn : n ≤ 22) :
    packedRow 43 n 397 = cntRow 43 397 n := by
  have cert : ∀ j < 23, packedRow 43 j 397 = cntRow 43 397 j := by decide +kernel
  exact cert n (by omega)

set_option maxRecDepth 100000 in
private theorem packed54 (n : ℕ) (hn : n ≤ 21) :
    packedRow 54 n 441 = cntRow 54 441 n := by
  have cert : ∀ j < 22, packedRow 54 j 441 = cntRow 54 441 j := by decide +kernel
  exact cert n (by omega)

private theorem coef_eq {w n V s : ℕ} (hw : 0 < w) (hs : s ≤ V)
    (h : packedRow w n V = cntRow w V n) : coef w n s = cntW w n s := by
  have e := congrArg (fun xs : List ℕ => xs.getD s 0) h
  rw [row_getD hw _ _ _ hs] at e
  unfold packedRow at e
  rw [coefficient_at _ (by omega), ← pow_mul] at e
  exact e

private theorem layer_coef {l n s : ℕ} (hl : l < 4) (hl0 : 0 < l) (hn : n ≤ L l) (hs : s ≤ V l) :
    coef (w l) n s = cntW (w l) n s := by
  interval_cases l
  · exact coef_eq (by decide) hs (packed43 n hn)
  · exact coef_eq (by decide) hs (packed54 n hn)
  · exact coef_eq (by decide) hs (packed43 n hn)

private theorem find_prefix (c : ℕ → ℕ) (extra : ℕ) :
    ∀ n d r, r < ∑ j ∈ Finset.range n, c (d + j) →
      find c (n + extra) d r = find c n d r
  | 0, d, r, h => by simp at h
  | n + 1, d, r, h => by
    rw [Finset.sum_range_succ', Nat.add_zero d,
      Finset.sum_congr rfl (fun j _ => by rw [show d + (j + 1) = d + 1 + j by omega])] at h
    rw [show n + 1 + extra = (n + extra) + 1 by omega, find, find]
    split_ifs with hd
    · rfl
    · exact find_prefix c extra n (d + 1) (r - c d) (by omega)

private theorem select_eq_find {l : ℕ} (hl : l < 4) (hl0 : 0 < l)
    {n t : ℕ} (hn : n ≤ L l) (ht : t ≤ V l) :
    ∀ fuel d r, d + fuel ≤ t →
      HT.selectDigit (w l) n t fuel d r =
        find (fun j => if j ≤ t then cntW (w l) n (t - j) else 0) fuel d r
  | 0, _, _, _ => rfl
  | fuel + 1, d, r, hd => by
    rw [HT.selectDigit, find, if_pos (by omega : d ≤ t), layer_coef hl hl0 hn (by omega)]
    split_ifs
    · rfl
    · exact select_eq_find hl hl0 hn ht fuel (d + 1) _ (by omega)

private theorem select_eq {l n t r : ℕ} (hl : l < 4) (hl0 : 0 < l)
    (hn : n ≤ L l) (ht : t ≤ V l) (hr : r < cntW (w l) (n + 1) t) :
    HT.selectDigit (w l) n t (min (w l - 1) t) 0 r = digFind (w l) n t (w l) 0 r := by
  have hw : 0 < w l := by interval_cases l <;> decide
  let c := fun j => if j ≤ t then cntW (w l) n (t - j) else 0
  let fuel := min (w l - 1) t
  have hft : fuel ≤ t := Nat.min_le_right _ _
  have hfw : fuel + 1 ≤ w l := by simpa [fuel] using (show min (w l - 1) t + 1 ≤ w l by omega)
  have hsum : ∑ j ∈ Finset.range (fuel + 1), c (0 + j) = cntW (w l) (n + 1) t := by
    rw [cntW]
    simp only [Nat.zero_add]
    apply Finset.sum_subset (Finset.range_mono hfw)
    intro j hj hj'
    have h1 := Finset.mem_range.mp hj
    have h2 := Nat.le_of_not_gt (fun h => hj' (Finset.mem_range.mpr h))
    have hjt : ¬ j ≤ t := by dsimp [fuel] at h2; omega
    simp [c, hjt]
  have hs : r < ∑ j ∈ Finset.range (fuel + 1), c (0 + j) := hsum ▸ hr
  rw [select_eq_find hl hl0 hn ht _ _ _ (by simpa using hft), digFind_eq]
  change find c fuel 0 r = find c (w l) 0 r
  rw [find_succ c fuel 0 r hs]
  have e := find_prefix c (w l - (fuel + 1)) (fuel + 1) 0 r hs
  rw [Nat.add_sub_of_le hfw] at e
  exact e.symm

private theorem unrank_eq {l : ℕ} (hl : l < 4) (hl0 : 0 < l) :
    ∀ {n t r : ℕ}, n ≤ L l → t ≤ V l → r < cntW (w l) n t →
      HT.unrank (w l) n t r = unrankHalf (w l) n t r
  | 0, _, _, _, _, _ => rfl
  | n + 1, t, r, hn, ht, hr => by
    rw [HT.unrank, unrankHalf, select_eq hl hl0 (by omega) ht hr]
    have h := find_spec (fun d => if d ≤ t then cntW (w l) n (t - d) else 0) (w l) 0 r
      (by simpa only [cntW, Nat.zero_add] using hr)
    rw [← digFind_eq] at h
    have hrest := h.2.2.1
    split_ifs at hrest with hd
    · dsimp only
      rw [unrank_eq hl hl0 (by omega) (by omega) hrest]
    · omega

private theorem layer_params (l : ℕ) (hl : l < 4) (hl0 : 0 < l) :
    htW l = w l ∧ htL l = L l ∧ htV l = V l ∧ N_HTX l = NX l ∧ N_SKIP l = NS l := by
  interval_cases l <;> decide +kernel

private theorem valid_skip {l : ℕ} (hl : l < 4) (hl0 : 0 < l) {ds : List ℕ}
    (h : HalfOK (w l) (L l) (V l) ds) :
    HT.validDigits l ds = true ↔ skipOK l ds = true := by
  obtain ⟨hw, -, -, -, -⟩ := layer_params l hl hl0
  have ha : S2769.Fold.foldA l = L l - 3 := by interval_cases l <;> decide
  have hm : S2769.Fold.foldM l = fM l := by interval_cases l <;> decide
  have hlt : (ds.all fun d => decide (d < w l)) = true :=
    List.all_eq_true.mpr fun d hd => decide_eq_true (h.2.1 d hd)
  simp only [HT.validDigits, h.1, h.2.2, hlt, beq_self_eq_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq, skipOK_iff, hw, S2769.Fold.FoldOK, ha, hm, foldBad,
    Bool.not_not, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] <;> tauto

private theorem rank_count {l : ℕ} (hl : l < 4) (hl0 : 0 < l) :
    ((Finset.range (NX l)).filter fun r => HT.validDigits l (HT.unrank (w l) (L l) (V l) r)).card = NS l := by
  obtain ⟨hw, hn, ht, hx, hs⟩ := layer_params l hl hl0
  have hwpos : 0 < w l := by interval_cases l <;> decide
  have hcoef : cntW (w l) (L l) (V l) = NX l := by
    rw [← layer_coef hl hl0 le_rfl le_rfl]
    interval_cases l
    · exact count1.2.2.2.2.1
    · exact count2.2.2.2.2.1
    · exact count3.2.2.2.2.1
  have hwords := words_skip hl
  rw [hw, hn, ht, hs] at hwords
  rw [← hwords]
  have hb := unrankHalf_bij (w l) (L l) (V l)
  rw [hcoef] at hb
  refine Finset.card_bij (fun r _ => HT.unrank (w l) (L l) (V l) r) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr, hv⟩ := Finset.mem_filter.mp hr
    have hr' := Finset.mem_range.mp hr
    have e := unrank_eq hl hl0 (n := L l) (t := V l) (r := r) le_rfl le_rfl (hcoef ▸ hr')
    have h := hb.1 hr'
    exact Finset.mem_filter.mpr ⟨(mem_wF _ _ _ _).mpr (e.symm ▸ h), (valid_skip hl hl0 (e.symm ▸ h)).mp hv⟩
  · intro r hr r' hr' e
    have a := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have b := Finset.mem_range.mp (Finset.mem_filter.mp hr').1
    rw [unrank_eq hl hl0 le_rfl le_rfl (hcoef ▸ a), unrank_eq hl hl0 le_rfl le_rfl (hcoef ▸ b)] at e
    exact hb.2.1 a b e
  · intro ds hds
    have ⟨hs, hv⟩ := Finset.mem_filter.mp hds
    have hok := (mem_wF _ _ _ _).mp hs
    obtain ⟨r, hr, e⟩ := hb.2.2 hok
    have he := (unrank_eq hl hl0 le_rfl le_rfl (hcoef ▸ hr)).trans e
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, by
      rw [he]; exact (valid_skip hl hl0 hok).mpr hv⟩, he⟩

/-- Exact hit probability of the judge in the actual matched search. -/
theorem judge_mean {l target : ℕ} (hl : l < 4) (hl0 : 0 < l) (ht : target < CT l) :
    (𝔼 a : BitVec 256, if Contest.judge l target a then (1 : ℝ) else 0) =
      ((KH * NS l : ℕ) : ℝ) / Tt := by
  classical
  have hroom : KH * CT l * NX l ≤ 2 ^ 144 := by interval_cases l <;> decide
  have hcount := card_low_carry hroom ht (fun r => HT.validDigits l (HT.unrank (w l) (L l) (V l) r) = true)
  have hlo (a : BitVec 256) : S2795.hWotsX a = a.toNat % 2 ^ 144 := by
    rw [S2795.hWotsX, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  simp only [hlo, rank_count hl hl0] at hcount
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  have hset : (Finset.univ.filter fun a : BitVec 256 => (Contest.judge l target a : Bool) = true) =
      Finset.univ.filter fun a : BitVec 256 =>
        a.toNat % 2 ^ 144 < KH * CT l * NX l ∧
        a.toNat % 2 ^ 144 / NX l % CT l = target ∧
        HT.validDigits l (HT.unrank (w l) (L l) (V l) (a.toNat % 2 ^ 144 % NX l)) = true := by
    apply Finset.filter_congr
    intro a _
    change (Contest.hit l target a).any (HT.validDigits l) = true ↔ _
    unfold Contest.hit
    dsimp only
    split_ifs with h <;> simp_all
  rw [hset, hcount, Fintype.card_bitVec, Tt]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

end ShrincsGolfCandidate.Match.Tapered.Cost

namespace ShrincsGolfCandidate.Match.Tapered.Cost

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 (Tr Ctx Node fullU searchM)
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2769.Bud (askU)
open ShrincsGolfCandidate.S2795.Budgets (V zSign RCache)
open ShrincsGolfCandidate.Match.Tapered.Contest (asQuery treeShape context up judge)
open scoped ENNReal

private theorem shape_eq (l nd : ℕ) : ∀ h d i,
    shp (Contest.shape l nd h d i) = shape l nd h d i
  | 0, _, _ => rfl
  | h + 1, d, i => by
    by_cases short : h = 0 ∧ nd ≤ 2 * i
    · simp only [Contest.shape, shape, if_pos short, shp]
    · simp only [Contest.shape, shape, if_neg short, shp, shape_eq l nd h]

theorem contest_shape (l : ℕ) : shp (treeShape l) = tr l := shape_eq l (deep l / 2) _ _ _

private theorem contest_check (l : ℕ) (hl : l < 4) : okb 1 2 (treeShape l) (ht l) = true := by
  interval_cases l <;> decide +kernel

private theorem block_inj {tag tag' addr addr' : ℕ} {a a' b b' : Node}
    (ht : tag < 256) (ht' : tag' < 256) (ha : addr < 2 ^ 96) (ha' : addr' < 2 ^ 96)
    (he : asQuery (BitVec.ofNat 512 (tag + 256 * (addr + 2 ^ 96 * (a.toNat + 2 ^ 129 * b.toNat)))) =
      asQuery (BitVec.ofNat 512 (tag' + 256 * (addr' + 2 ^ 96 * (a'.toNat + 2 ^ 129 * b'.toNat))))) :
    tag = tag' ∧ addr = addr' ∧ a = a' ∧ b = b' := by
  have h := congrArg BitVec.toNat (eq_of_heq (Sigma.mk.inj he).2)
  have h1 := a.isLt
  have h2 := a'.isLt
  have h3 := b.isLt
  have h4 := b'.isLt
  simp only [BitVec.toNat_ofNat] at h
  norm_num at ha ha' h1 h2 h3 h4 h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact ⟨by omega, by omega, BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

private theorem parent_bounds (p : Pos) (l : ℕ) (hl : l < 4) :
    HT.tree p l < 2 ^ 37 := by
  have hp := p.isLt
  have room : positions < 2 ^ 37 := by decide
  exact (Nat.div_le_self _ _).trans_lt (hp.trans room)

private theorem parent_inj {p : Pos} {l k k' i i' n n' : ℕ} {a a' b b' : Node}
    (hl : l < 4) (hk : 1 ≤ k) (hk' : 1 ≤ k') (hK : k ≤ 10) (hK' : k' ≤ 10)
    (hi : i < 1024) (hi' : i' < 1024) (hn : n < 128) (hn' : n' < 128)
    (e : asQuery (HT.parent l (HT.tree p l) i (k - 1) n (a,b)) =
      asQuery (HT.parent l (HT.tree p l) i' (k' - 1) n' (a',b'))) :
    k = k' ∧ i = i' ∧ n = n' ∧ a = a' ∧ b = b' := by
  have htree := parent_bounds p l hl
  unfold HT.parent HT.block at e
  simp only [Prod.fst, Prod.snd, Nat.mul_zero, Nat.add_zero, BitVec.toNat_zero] at e
  obtain ⟨-, eAddr, ea, eb⟩ := block_inj (by decide) (by decide)
    (by norm_num at htree ⊢; omega) (by norm_num at htree ⊢; omega) e
  norm_num at eAddr
  exact ⟨by omega, by omega, by omega, ea, eb⟩

private theorem word_addr_bounds (p : Pos) {l : ℕ} (hl : l < 4) :
    l + 4 * (HT.tree p l + 2 ^ 37 * HT.leaf p l) < 2 ^ 96 := by
  have htree := parent_bounds p l hl
  have hN : 0 < N l ∧ N l ≤ 992 := by interval_cases l <;> decide
  have hi : HT.leaf p l < N l := Nat.mod_lt _ hN.1
  norm_num at htree ⊢
  omega

private theorem word_inj {p : Pos} {l : ℕ} {a a' b b' : Node} (hl : l < 4)
    (e : asQuery (HT.wordBlock p l 0 (a,b)) = asQuery (HT.wordBlock p l 0 (a',b'))) : a = a' ∧ b = b' := by
  unfold HT.wordBlock HT.block at e
  simp only [ite_self, Prod.fst, Prod.snd, Nat.mul_zero, Nat.add_zero, BitVec.toNat_zero] at e
  exact (block_inj (by decide) (by decide) (word_addr_bounds p hl) (word_addr_bounds p hl) e).2.2

private theorem word_parent_ne {p : Pos} {l k i n : ℕ} {a a' b b' : Node}
    (hl : l < 3) (hk : k ≤ 10) (hi : i < 1024) (hn : n < 128) :
    asQuery (HT.wordBlock p (l + 1) 0 (a,b)) ≠
      asQuery (HT.parent l (HT.tree p l) i (k - 1) n (a',b')) := by
  intro e
  have htree := parent_bounds p l (by omega)
  unfold HT.wordBlock HT.parent HT.block at e
  simp only [ite_self, Prod.fst, Prod.snd, Nat.mul_zero, Nat.add_zero, BitVec.toNat_zero] at e
  have he := (block_inj (by decide) (by decide) (word_addr_bounds p (by omega))
    (by norm_num at htree ⊢; omega) e).1
  omega

private theorem contest_site {l j i n : ℕ} (hl : l < 4)
    (h : At (treeShape l) (ht l) 0 j i n) :
    1 ≤ j ∧ j ≤ 10 ∧ i < 1024 ∧ n < 128 :=
  have hcheck := okb_sound (contest_check l hl)
  have ⟨hj, hn, _⟩ := hcheck.2.2.2 0 j i n h
  have hk : ht l ≤ 10 := by interval_cases l <;> decide
  have ⟨hj', hi⟩ := h.anc hcheck.1
  have hi' := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hi
  have hpow : 2 ^ (ht l - j) ≤ 1024 :=
    (Nat.pow_le_pow_right (by decide) (show ht l - j ≤ 10 by omega)).trans (by decide)
  ⟨hj, hj'.trans hk, hi'.trans_le hpow, hn⟩

private theorem root_site {l i n : ℕ} (hl : l < 3)
    (h : At (treeShape l) (ht l) 0 (ht l) i n) : i = 0 ∧ n = 0 := by
  obtain ⟨b, n', left, right, he⟩ : ∃ b n' left right, treeShape l = .join b n' left right := by
    interval_cases l <;> exact ⟨_, _, _, _, rfl⟩
  have hf := (okb_sound (contest_check l (by omega))).1
  rw [he] at h hf
  simp only [At] at h
  rcases h with ⟨-, rfl, rfl⟩ | h | h
  · simp
  · have := (h.anc hf.2.1).1
    have hk := hf.1
    omega
  · have := (h.anc hf.2.2).1
    have hk := hf.1
    omega

theorem context_inj (p : Pos) (l : ℕ) (hl : l < 4) (leaves : List Node) :
    AskInjAt (context p l leaves) (treeShape l) (ht l) 0 := by
  intro j j' i i' n n' a a' b b' h h' e
  obtain ⟨hj, hj', hi, hn⟩ := contest_site hl h
  obtain ⟨hk, hk', hi', hn'⟩ := contest_site hl h'
  exact parent_inj hl hj hk hj' hk' hi hi' hn hn' e

theorem up_inj (p : Pos) (l : ℕ) (hl : l < 3) (leaves : List Node) :
    AskInjAt (up (context p l leaves) p l) (treeShape l) (ht l) 0 := by
  intro j j' i i' n n' a a' b b' h h' e
  have hl4 : l < 4 := by omega
  simp only [up] at e
  split_ifs at e with hj hk
  · subst j
    subst j'
    obtain ⟨rfl, rfl⟩ := root_site hl h
    obtain ⟨rfl, rfl⟩ := root_site hl h'
    have ⟨ha, hb⟩ := word_inj (by omega) e
    exact ⟨rfl, rfl, rfl, ha, hb⟩
  · obtain ⟨-, hK, hi, hn⟩ := contest_site hl4 h'
    exact (word_parent_ne hl hK hi hn e).elim
  · obtain ⟨-, hK, hi, hn⟩ := contest_site hl4 h
    exact (word_parent_ne hl hK hi hn e.symm).elim
  · exact context_inj p l hl4 leaves _ _ _ _ _ _ _ _ _ _ h h' e

private theorem one_context (p : Pos) (l : ℕ) (leaves : List Node) : One (context p l leaves) :=
  fun _ _ _ _ _ => rfl

private theorem one_up (p : Pos) (l : ℕ) (leaves : List Node) :
    One (up (context p l leaves) p l) := by
  intro k i n a b
  unfold up
  dsimp only
  split_ifs <;> rfl

theorem contest_joint60 {l : ℕ} (hl : l < 3) (p : Pos) (leaves : List Node) (above : Node)
    (ch : RCache) (h0 : ∀ k i n a b, ch ((up (context p l leaves) p l).ask k i n a b) = none) :
    S2795.Budgets.V zSign (fullU (up (context p l leaves) p l)
        (judge (l + 1) (above.toNat % CT (l + 1))) (treeShape l) (ht l)) ch ≤
      ENNReal.ofReal (SrN (l + 1) / 10 ^ 10) * zSign ^ (signingCalls l - 1) := by
  obtain ⟨hf, hw, hb, -⟩ := okb_sound (contest_check l (by omega))
  have hCt : 0 < CT (l + 1) := by interval_cases l <;> decide
  exact joint60 hl (contest_shape l) (up_inj p l hl leaves) hf hw hb (one_up p l leaves) _
    (judge_mean (by omega) (by omega) (Nat.mod_lt _ hCt)) _
    (fun _ _ => le_rfl) (hard60 hl (contest_shape l) (one_up p l leaves) _ (ht l)) ch h0

theorem contest_ask60 {l : ℕ} (hl : l < 3) (p : Pos) (leaves : List Node) (above : Node)
    (ch : RCache) (h0 : ∀ k i n a b, ch ((up (context p l leaves) p l).ask k i n a b) = none) :
    S2795.Budgets.V zSign (askU fullU (up (context p l leaves) p l)
        (judge (l + 1) (above.toNat % CT (l + 1))) (treeShape l) (ht l)) ch ≤
      ENNReal.ofReal (SrN (l + 1) / 10 ^ 10) * zSign ^ signingCalls l := by
  have hl4 : l < 4 := by omega
  obtain ⟨hf, hw, hb, -⟩ := okb_sound (contest_check l hl4)
  have hCt : 0 < CT (l + 1) := by interval_cases l <;> decide
  exact ask60 hl (contest_shape l) (up_inj p l hl leaves) hf hw hb (one_up p l leaves) _
    (judge_mean (by omega) (by omega) (Nat.mod_lt _ hCt)) ch h0

/-- The search and the repeated word query are exactly the oracle program
that runs after generating the leaves of a signing tree. -/
theorem signTreeM_uses_ask60 (seed : Seed) (p : Pos) (l : ℕ) (ds : List ℕ) (above : Node) :
    Contest.signTreeM seed p l ds above = (do
      let leaves ← Contest.leavesM seed p l ds
      let ctx := context p l (leaves.map Contest.Leaf.node)
      let target := above.toNat % CT (l + 1)
      (fun
        | none => none
        | some (q, a) =>
          let i := HT.leaf p l
          let path := Contest.topPath p l q
          let opening := Contest.OpenLayer.mk (leaves.getD (i ^^^ 1) default).node path.1 path.2
            ((leaves.getD i default).chains.map Contest.Chain.cut)
          some (opening, (Contest.hit (l + 1) target a).getD [])) <$>
        askU fullU (up ctx p l) (judge (l + 1) target) (treeShape l) (ht l)) := by
  unfold Contest.signTreeM
  congr 1
  funext leaves
  simp only [map_eq_bind_pure_comp, askU, bind_assoc]
  congr 1
  funext pair
  cases pair with
  | none => simp
  | some q =>
    simp [up, Contest.ask, Contest.nodes, Function.comp_def]

theorem contest_top60 (p : Pos) (leaves : List Node) :
    Pays searchM zSign (context p 3 leaves) (treeShape 3) (ht 3) (signingCalls 3) := by
  rw [zSign_eq]
  obtain ⟨hf, hw, hb, -⟩ := okb_sound (contest_check 3 (by decide))
  exact top60 like_searchM (contest_shape 3) (context_inj p 3 (by decide) leaves) hf hw hb (one_context p 3 leaves)

theorem contest_key60 (p : Pos) (leaves : List Node) :
    Pays searchM ((2 : ℝ≥0∞) ^ ((ShrincsGolf.COMPRESSION_TAIL_PARAMETER : ℝ) /
      ShrincsGolf.BUDGET_KEYGEN)) (context p 3 leaves) (treeShape 3) (ht 3) keygenCalls := by
  have hz : ((2 : ℝ≥0∞) ^ ((ShrincsGolf.COMPRESSION_TAIL_PARAMETER : ℝ) /
      ShrincsGolf.BUDGET_KEYGEN)) = ENNReal.ofReal (zR 395263) := by
    rw [zR, ← ENNReal.ofReal_rpow_of_pos (by norm_num)] <;>
      norm_num [ShrincsGolf.COMPRESSION_TAIL_PARAMETER, ShrincsGolf.BUDGET_KEYGEN]
  rw [hz]
  obtain ⟨hf, hw, hb, -⟩ := okb_sound (contest_check 3 (by decide))
  exact key60 like_searchM (contest_shape 3) (context_inj p 3 (by decide) leaves) hf hw hb (one_context p 3 leaves)

end ShrincsGolfCandidate.Match.Tapered.Cost
