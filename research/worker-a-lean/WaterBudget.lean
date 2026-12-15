import ShrincsGolfCandidate.Match.Tapered.CodeWCovFrontier

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open GateC.Renewal (activeCaps over80 massTable)
open scoped ENNReal BigOperators
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000

def mass (q : ℕ) := 1001 * (massTable false).getD (q-1) 0
def base : ℕ := 1000 * 2^180

theorem load_eq (q : ℕ) (hq : 0 < q) :
    maxLoad q = tierFrac (mass q) base := by
  rw [maxLoad,if_neg hq.ne',show ENNReal.ofReal (1001/1000) = tierFrac 1001 1000 by
    simpa only [Nat.cast_ofNat] using frac_real 1001 (by decide : 0 < 1000),rowWeight,frac_mult]
  rfl

theorem frac_eq {a b d e : ℕ} (hd : 0 < d) (he : 0 < e) (h : a*e = b*d) :
    tierFrac a d = tierFrac b e :=
  le_antisymm (frac_order hd he h.le) (frac_order he hd h.ge)

theorem same_den {a b d : ℕ} :
    tierFrac a d + tierFrac b d = tierFrac (a+b) d := by
  simp only [tierFrac,Nat.cast_add,div_eq_mul_inv,add_mul]

def pathD : ℕ := base * 10^42
def high (q : ℕ) : ℕ := mass q * activeCaps.getD (q-1) 0
def tail : ℕ := 2738324025861844620756988198916230512549613940629606848125848242
def pathRoom : ℕ := 22394602844338732656319903046348840098797707663181468838274151758

theorem high_sum : (∑ q ∈ Finset.Ico 33 81, high q) + 1000 * over80 false = tail := by
  have fold (n : ℕ) : (List.range n).foldl (fun a i => a + high (33+i)) 0 =
      ∑ q ∈ Finset.Ico 33 (33+n), high q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.foldl_append, Nat.add_succ,
        Finset.sum_Ico_succ_top (by omega),ih]
      rfl
  rw [show 81 = 33+48 by decide,← fold]
  decide +kernel

theorem high_price :
    (∑ q ∈ Finset.Ico 33 81, maxLoad q * pathRow origin 1 waterCut q) +
      tierFrac (over80 false) (2^180 * 10^42) = tierFrac tail pathD := by
  have hh : (∑ q ∈ Finset.Ico 33 81, maxLoad q * pathRow origin 1 waterCut q) =
      ∑ q ∈ Finset.Ico 33 81, tierFrac (high q) pathD := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_Ico] at hq
    rw [load_eq q (by omega),pathRow,if_neg (by omega),rowCap,frac_mult]
    rfl
  rw [hh, show tierFrac (over80 false) (2^180 * 10^42) =
    tierFrac (1000 * over80 false) pathD from
      frac_eq (by decide) (by decide) (by decide +kernel),← high_sum]
  simp only [tierFrac,Nat.cast_sum,Nat.cast_add,div_eq_mul_inv,Finset.sum_mul,add_mul]

def pairD : ℕ := base * routes^2
def pairRoom : ℕ := 405 * pairD - mass 1 * 10^59

theorem path_residual : PathRest 1 waterCut ↔
    (∑ q ∈ Finset.Ico 2 33, maxLoad q * rowAvg origin q (pathUpper 1 waterCut)) ≤
      tierFrac pathRoom pathD := by
  have he : tierFrac 164 (10^37) = tierFrac pathRoom pathD + tierFrac tail pathD := by
    rw [same_den]
    exact frac_eq (by decide) (by decide) (by decide +kernel)
  have hf : tierFrac tail pathD ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (by decide))
  rw [at_waterCut.1, ← Finset.sum_Ico_consecutive _ (by decide : 2 ≤ 33) (by decide : 33 ≤ 81),
    add_assoc, high_price, he, ENNReal.add_le_add_iff_right hf]
  have ha : (∑ q ∈ Finset.Ico 2 33, maxLoad q * pathRow origin 1 waterCut q) =
      ∑ q ∈ Finset.Ico 2 33, maxLoad q * rowAvg origin q (pathUpper 1 waterCut) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_Ico] at hq
    rw [pathRow,if_pos (by omega)]
  rw [ha]

theorem pair_residual : PairRest 1 waterCut ↔
    (∑ q ∈ Finset.Ico 2 33, maxLoad q * rowAvg origin q (pairUpper 1 waterCut)) ≤
      tierFrac pairRoom (pairD * 10^59) := by
  have he : tierFrac 405 (10^59) =
      tierFrac pairRoom (pairD * 10^59) + tierFrac (mass 1) pairD := by
    rw [show tierFrac (mass 1) pairD = tierFrac (mass 1 * 10^59) (pairD * 10^59) from
      frac_eq (by decide) (by decide) (by decide +kernel), same_den]
    exact frac_eq (by decide) (by decide) (by decide +kernel)
  have hf : tierFrac (mass 1) pairD ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (by decide))
  rw [at_waterCut.2, load_eq 1 (by decide), frac_mult, Nat.mul_one, add_comm, he]
  exact ENNReal.add_le_add_iff_right hf

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
