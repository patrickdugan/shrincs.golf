import WaterScores
import WaterRoots

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000

theorem test {d : ℕ} (hd : 0 < d) (c k x : ℕ) :
    x ≤ edge c (c^d) d k ↔ 2^k * x^d ≤ c^d := by
  constructor
  · intro h
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h d)).trans (edge_spec hd).1
  · intro h
    have hx : x^d ≤ c^d := (Nat.le_mul_of_pos_left _ (by positivity)).trans h
    exact edge_upper ((Nat.pow_le_pow_iff_left hd.ne').mp hx) h

theorem from_bounds {d x c k : ℕ} (hd : 0 < d)
    (h : 2^k * x^d ≤ c^d ∧ c^d < 2^k * (x+1)^d) :
    x = edge c (c^d) d k := by
  apply le_antisymm ((test hd c k x).mpr h.1)
  by_contra! hn
  exact h.2.not_ge ((test hd c k (x+1)).mp hn)

/-- Shifting a bin by d bits of exponent divides its integer endpoint by two.
All divisions are Euclidean, so repeated truncation introduces no extra loss. -/
theorem shift_edge {d : ℕ} (hd : 0 < d) (c k : ℕ) :
    edge c (c^d) d (k%d) / 2^(k/d) = edge c (c^d) d k := by
  suffices h : ∀ x : ℕ, x ≤ edge c (c^d) d (k%d) / 2^(k/d) ↔ x ≤ edge c (c^d) d k from
    le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
  intro x
  rw [Nat.le_div_iff_mul_le (by positivity), test hd, test hd, mul_pow, ← pow_mul,
    mul_comm (x^d), ← mul_assoc, ← pow_add, Nat.mul_comm (k/d) d, Nat.mod_add_div]

def pathFast (k : ℕ) := pathRoots.getD (k%32) 0 / 2^(k/32)
def pairFast (k : ℕ) := pairRoots.getD (k%16) 0 / 2^(k/16)

theorem pathFast_eq (k : ℕ) : pathFast k = pathEdge k := by
  have hx := from_bounds (d:=32) (c:=1190^10) (k:=k%32) (x:=pathRoots.getD (k%32) 0)
    (by decide) (path_bounds ⟨k%32,Nat.mod_lt k (by decide)⟩)
  rw [pathFast,hx]
  exact shift_edge (by decide : 0 < 32) (1190^10) k

theorem pairFast_eq (k : ℕ) : pairFast k = pairEdge k := by
  have hx := from_bounds (d:=16) (c:=1190^2) (k:=k%16) (x:=pairRoots.getD (k%16) 0)
    (by decide) (pair_bounds ⟨k%16,Nat.mod_lt k (by decide)⟩)
  rw [pairFast,hx]
  rw [pairEdge, show rankCount^32 = (1190^2)^16 by decide +kernel]
  exact shift_edge (by decide : 0 < 16) (1190^2) k

theorem path_anti : Antitone pathEdge := by
  intro i j hij
  have h := edge_spec (cap := rankCount^10) (den := (rankCount^10)^32)
    (k := j) (by decide : 0 < 32)
  exact edge_upper h.2 ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hij)).trans h.1)

theorem heavy_zero (k : ℕ) (hk : 764 ≤ k) : heavy 1 waterCut (pathEdge k) = 0 := by
  rw [heavy,one_mul,← waterCut_eq,Nat.sub_eq_zero_of_le (path_anti hk)]

theorem path_short (sd : List Digest) (p : Pos) :
    binSum sd p (heavy 1 waterCut) =
      ∑ k ∈ Finset.range 764, H_path sd p k * (pathFast k - waterCut) := by
  rw [binSum,← Finset.sum_range_add_sum_Ico _ (by decide : 764 ≤ 3270)]
  have hz : (∑ k ∈ Finset.Ico 764 3270, H_path sd p k * heavy 1 waterCut (pathEdge k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [heavy_zero k (Finset.mem_Ico.mp hk).1,mul_zero]
  rw [hz,add_zero]
  simp only [pathFast_eq,heavy,one_mul]


theorem water_transition (k : ℕ) : 0 < heavy 1 waterCut (pathEdge k) ↔ k < 764 := by
  constructor
  · intro h
    by_contra! hk
    rw [heavy_zero k hk] at h
    exact (lt_irrefl 0) h
  · intro h
    have he : waterCut < pathEdge 763 := by
      rw [← pathFast_eq]
      decide +kernel
    rw [heavy,one_mul]
    exact Nat.sub_pos_of_lt (he.trans_le (path_anti (show k ≤ 763 by omega)))

noncomputable section
def fastPath : Scores := fun _ a =>
  let sd := localTape origin (List.ofFn a)
  ∑ k ∈ Finset.range 764, H_path sd origin k * (pathFast k - waterCut)

def fastPair : Scores := fun _ a =>
  let sd := localTape origin (List.ofFn a)
  (∑ k ∈ Finset.range 3270, H_path sd origin k * min (pathFast k) waterCut ^ 2) +
    (∑ s : Start9, ∑ k ∈ Finset.range 327, H_la_pair sd origin s k *
      min (pre9 sd origin s ^ 2 * pairFast k) (waterCut^2)) +
    earlyPair (clipped sd origin 1 waterCut)

theorem fastPath_eq : fastPath = pathScore := by
  funext q a
  exact (path_short _ _).symm

theorem fastPair_eq : fastPair = pairScore := by
  funext q a
  simp only [fastPair,pairScore,binSum,diag,light,clippedBins,pathFast_eq,pairFast_eq,
    one_pow,one_mul]

theorem fast_path_iff : PathRest 1 waterCut ↔
    total fastPath * pathD ≤ pathRoom * denom routes := by
  rw [fastPath_eq,path_iff]

theorem fast_pair_iff : PairRest 1 waterCut ↔
    total fastPair * (pairD * 10^59) ≤ pairRoom * denom (routes^2) := by
  rw [fastPair_eq,pair_iff]

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
