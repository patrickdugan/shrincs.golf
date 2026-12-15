"""Emit the Lean specialization of the three overlap tests.

By default check just the arithmetic, including the current rankRate sources.
Use --linked to generate a module importing MeanRankRate in the full build.
Redirect stdout to a temporary .lean file and run lean -j1 -DautoImplicit=false.
"""
import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FRONT = "ShrincsGolfCandidate.Match.Tapered.Closure.Frontier"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--linked", action="store_true")
args = parser.parse_args()


def include(module, *names):
    source = (ROOT / (module + ".lean")).read_text()
    for name in names:
        start = source.index("\ndef " + name + " ") + 1
        end = source.index("\n\n", start)
        print(source[start:end], end="\n\n")


print("import MeanDoubleRate")
if args.linked:
    print("import MeanRankRate")
else:
    print("import ShrincsGolfCandidate.Match.Tapered.SkelParams")
    print("import Mathlib.Data.Fintype.Prod")
print("set_option Elab.async false\nset_option maxHeartbeats 650000")
print("open ShrincsGolfCandidate.Match.Tapered")
print("open scoped BigOperators")
print("namespace", FRONT)
if not args.linked:
    print("namespace Mean")
    include("CodeWMean", "convWeightedStep", "wordProdDP", "e1NumVal", "e2NumVal")
    include("CodeWMeanExactCov", "pUpExt", "fnaExtNat")
    print("end Mean\nnamespace MeanJoint\nvariable {q : ℕ}\nopen Classical")
    include("MeanRankRate", "pairMask", "pairRate", "allRates", "rankRate")
    print("end MeanJoint")

print("""
namespace MeanJoint.Window.Overlap
variable {q : ℕ}
open Classical

theorem rows : TableOK Mean.pUpExt := by
  unfold TableOK
  decide +kernel

theorem same_price (m : Fin 5 → Bool) (c : Fin 5 → ℕ) :
    Mean.fnaExtNat m c = price Mean.pUpExt m c := by rfl

theorem rate_nn (m : Fin 5 → Bool) (D : Fin 5 → Finset (Fin q)) :
    0 ≤ rankRate m D := by
  apply Finset.le_min'
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact zero_le_one
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact div_nonneg (Nat.cast_nonneg _) (by decide +kernel)
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp ha
  unfold pairRate
  dsimp only
  split <;> exact div_nonneg (Nat.cast_nonneg _) (by decide +kernel)

theorem fifteen_rank (m : Fin 10 → Fin 5 → Bool) (D : Fin 10 → Fin 5 → Finset (Fin q))
    (h : 1 / (10:ℚ)^10 < ∏ b, rankRate (m b) (D b)) :
    15 ≤ ∑ b, count (fun i => !(ordinary (m b) (fun u => (D b u).card) i)) :=
  fifteen_of_min rows m (fun b i => (D b i).card)
    (fun b => Finset.univ.image fun ab : Fin q × Fin q =>
      pairRate (m b) (D b) ab.1 ab.2)
    (fun b => rate_nn (m b) (D b)) h

theorem forty_two_rank (m : Fin 10 → Fin 5 → Bool) (D : Fin 10 → Fin 5 → Finset (Fin q))
    (h : 1 / (10:ℚ)^10 < ∏ b, rankRate (m b) (D b)) :
    42 ≤ 150 - ∑ b, score (fun i => band (m b i) (D b i).card) := by
  have hd : DoubleOK Mean.pUpExt := ⟨rows, by decide +kernel⟩
  refine forty_two hd m (fun b i => (D b i).card) _
    (fun b => rate_nn (m b) (D b)) ?_ h
  intro b
  rw [← same_price]
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))

theorem seven_rank (m : Fin 10 → Fin 5 → Bool) (D : Fin 10 → Fin 5 → Finset (Fin q))
    (h : 1 / (10:ℚ)^10 < ∏ b, rankRate (m b) (D b)) :
    7 ≤ (Finset.univ.filter fun b => ¬ ∃ d, ∀ u, m b u = false ∧ D b u = {d}).card := by
  let single := fun b => decide (∃ d, ∀ u, m b u = false ∧ D b u = {d})
  have hw (b : Fin 10) (hb : single b = true) : rankRate (m b) (D b) ≤ 1/1190 := by
    obtain ⟨d,hd⟩ := of_decide_eq_true hb
    have he : pairMask (m b) (D b) d d = fun _ => false := by
      funext u
      simp [pairMask,(hd u).1,(hd u).2]
    have hle : rankRate (m b) (D b) ≤ pairRate (m b) (D b) d d :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(d,d),Finset.mem_univ _,rfl⟩)))
    refine hle.trans ?_
    rw [pairRate,if_pos rfl,he]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    decide +kernel
  simpa only [single,decide_eq_false_iff_not] using
    seven single _ (fun b => rate_nn (m b) (D b))
      (fun _ => Finset.min'_le _ 1 (Finset.mem_insert_self ..)) hw h

#print axioms rows
#print axioms same_price
#print axioms rate_nn
#print axioms fifteen_rank
#print axioms forty_two_rank
#print axioms seven_rank
end MeanJoint.Window.Overlap
""")
print("end", FRONT)
