import ShrincsGolfCandidate.Match.CodeWMeanA
import ShrincsGolfCandidate.Match.CodeWMeanB
import ShrincsGolfCandidate.Match.CodeWMeanC
import ShrincsGolfCandidate.Match.CodeWMeanD
import ShrincsGolfCandidate.Match.CodeWMeanE
import ShrincsGolfCandidate.Match.CodeWMeanH
import ShrincsGolfCandidate.Match.CodeWCen
import ShrincsGolfCandidate.Match.CodeWSplitAll

section
/-! # The mean tables, weighted middle code (`CodeWMeanTables.lean`)

Tables at loads 1 to 40, 44, 48, 56, 64 and 128. At every other load the sheet holds the value of the next load with a table, which bounds
it by `MeanLe.T_mono`: the mean grows with the number of signatures. -/

namespace ShrincsGolfCandidate.CodeW
/-- One more signature: a table bound at `q + 1` holds at `q`, for any `f` that grows with the set. -/
theorem T_avgSig_succ {f : Set Choice → ℚ} (hf : ∀ {S T : Set Choice}, S ⊆ T → f S ≤ f T) (q : ℕ) : avgSig q f ≤ avgSig (q + 1) f := by
  unfold avgSig
  rw [← umean_equiv (Fin.consEquiv (fun _ : Fin (q + 1) => Choice)), umean_prod]
  refine le_trans (le_of_eq (umean_const Choice _).symm) (umean_mono fun a => umean_mono fun H => hf ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨i.succ, by simp [Fin.consEquiv]⟩
theorem T_avgSig_mono {f : Set Choice → ℚ} (hf : ∀ {S T : Set Choice}, S ⊆ T → f S ≤ f T) {q q' : ℕ} (h : q ≤ q') : avgSig q f ≤ avgSig q' f := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (T_avgSig_succ hf _)
theorem MeanLe.T_mono {U q q' : ℕ} {m : ℚ} (h : q ≤ q') (H : MeanLe U q' m) : MeanLe U q m := (T_avgSig_mono (Cen.covDir_mono (U := U)) h).trans H
end ShrincsGolfCandidate.CodeW

namespace ShrincsGolfCandidate.CodeW.Mean
open Sheet

theorem mean_zero (U : ℕ) (m : ℚ) (hm : 0 ≤ m) : MeanLe U 0 m := by
  classical
  unfold MeanLe avgSig covDir
  refine le_trans (le_of_eq ?_) hm
  have h : ∀ (H : Fin 0 → Choice) (t : Choice), ¬ coveredD U (Set.range H) t := fun H t c => by
    rcases (c.1 0 (by norm_num)).2 with ⟨_, ⟨i, _⟩, _⟩ | ⟨_, ⟨i, _⟩, _⟩ <;> exact i.elim0
  simp only [h, if_false, umean_const]

theorem three {q : ℕ} {f : ℕ → ℚ} (h : MeanLe 16 q (f 0) ∧ MeanLe 32 q (f 1) ∧ MeanLe 64 q (f 2)) (k : ℕ) (hk : k < 3) : MeanLe (own k) q (f k) := by
  interval_cases k; exacts [h.1, h.2.1, h.2.2]

/-- The three classes at load `q` and column `j` from load `q' ≥ q` and column `j'` with the same values. -/
theorem upLoad {t : List (List ℕ)} {q q' j j' : ℕ} (h : q ≤ q') (e : ∀ k < 3, at2 t k j = at2 t k j')
    (H : MeanLe 16 q' (at2 t 0 j' / 2 ^ 200) ∧ MeanLe 32 q' (at2 t 1 j' / 2 ^ 200) ∧ MeanLe 64 q' (at2 t 2 j' / 2 ^ 200)) :
    MeanLe 16 q (at2 t 0 j / 2 ^ 200) ∧ MeanLe 32 q (at2 t 1 j / 2 ^ 200) ∧ MeanLe 64 q (at2 t 2 j / 2 ^ 200) := by
  rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num)]
  exact ⟨H.1.T_mono h, H.2.1.T_mono h, H.2.2.T_mono h⟩

theorem table_mean_proof : ∀ k < 3, ∀ q ≤ 64, MeanLe (Sheet.own k) q (Sheet.at2 Sheet.Mt k q / 2 ^ 200) := by
  intro k hk q hq
  revert k
  interval_cases q
  · exact fun k _ => mean_zero _ _ (by positivity)
  exacts [three (f := fun k => at2 Mt k 1 / 2 ^ 200) Q1.ok, three (f := fun k => at2 Mt k 2 / 2 ^ 200) Q2.ok,
    three (f := fun k => at2 Mt k 3 / 2 ^ 200) Q3.ok, three (f := fun k => at2 Mt k 4 / 2 ^ 200) Q4.ok,
    three (f := fun k => at2 Mt k 5 / 2 ^ 200) Q5.ok, three (f := fun k => at2 Mt k 6 / 2 ^ 200) Q6.ok,
    three (f := fun k => at2 Mt k 7 / 2 ^ 200) Q7.ok, three (f := fun k => at2 Mt k 8 / 2 ^ 200) Q8.ok,
    three (f := fun k => at2 Mt k 9 / 2 ^ 200) Q9.ok, three (f := fun k => at2 Mt k 10 / 2 ^ 200) Q10.ok,
    three (f := fun k => at2 Mt k 11 / 2 ^ 200) Q11.ok, three (f := fun k => at2 Mt k 12 / 2 ^ 200) Q12.ok,
    three (f := fun k => at2 Mt k 13 / 2 ^ 200) Q13.ok, three (f := fun k => at2 Mt k 14 / 2 ^ 200) Q14.ok,
    three (f := fun k => at2 Mt k 15 / 2 ^ 200) Q15.ok, three (f := fun k => at2 Mt k 16 / 2 ^ 200) Q16.ok,
    three (f := fun k => at2 Mt k 17 / 2 ^ 200) Q17.ok, three (f := fun k => at2 Mt k 18 / 2 ^ 200) Q18.ok,
    three (f := fun k => at2 Mt k 19 / 2 ^ 200) Q19.ok, three (f := fun k => at2 Mt k 20 / 2 ^ 200) Q20.ok,
    three (f := fun k => at2 Mt k 21 / 2 ^ 200) Q21.ok, three (f := fun k => at2 Mt k 22 / 2 ^ 200) Q22.ok,
    three (f := fun k => at2 Mt k 23 / 2 ^ 200) Q23.ok, three (f := fun k => at2 Mt k 24 / 2 ^ 200) Q24.ok,
    three (f := fun k => at2 Mt k 25 / 2 ^ 200) Q25.ok, three (f := fun k => at2 Mt k 26 / 2 ^ 200) Q26.ok,
    three (f := fun k => at2 Mt k 27 / 2 ^ 200) Q27.ok, three (f := fun k => at2 Mt k 28 / 2 ^ 200) Q28.ok,
    three (f := fun k => at2 Mt k 29 / 2 ^ 200) Q29.ok, three (f := fun k => at2 Mt k 30 / 2 ^ 200) Q30.ok,
    three (f := fun k => at2 Mt k 31 / 2 ^ 200) Q31.ok, three (f := fun k => at2 Mt k 32 / 2 ^ 200) Q32.ok,
    three (f := fun k => at2 Mt k 33 / 2 ^ 200) Q33.ok, three (f := fun k => at2 Mt k 34 / 2 ^ 200) Q34.ok,
    three (f := fun k => at2 Mt k 35 / 2 ^ 200) Q35.ok, three (f := fun k => at2 Mt k 36 / 2 ^ 200) Q36.ok,
    three (f := fun k => at2 Mt k 37 / 2 ^ 200) Q37.ok, three (f := fun k => at2 Mt k 38 / 2 ^ 200) Q38.ok,
    three (f := fun k => at2 Mt k 39 / 2 ^ 200) Q39.ok, three (f := fun k => at2 Mt k 40 / 2 ^ 200) Q40.ok,
    three (f := fun k => at2 Mt k 41 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q44.ok), three (f := fun k => at2 Mt k 42 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q44.ok),
    three (f := fun k => at2 Mt k 43 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q44.ok), three (f := fun k => at2 Mt k 44 / 2 ^ 200) Q44.ok,
    three (f := fun k => at2 Mt k 45 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q48.ok), three (f := fun k => at2 Mt k 46 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q48.ok),
    three (f := fun k => at2 Mt k 47 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q48.ok), three (f := fun k => at2 Mt k 48 / 2 ^ 200) Q48.ok,
    three (f := fun k => at2 Mt k 49 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q56.ok), three (f := fun k => at2 Mt k 50 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q56.ok),
    three (f := fun k => at2 Mt k 51 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q56.ok), three (f := fun k => at2 Mt k 52 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q56.ok),
    three (f := fun k => at2 Mt k 53 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q56.ok), three (f := fun k => at2 Mt k 54 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q56.ok),
    three (f := fun k => at2 Mt k 55 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q56.ok), three (f := fun k => at2 Mt k 56 / 2 ^ 200) Q56.ok,
    three (f := fun k => at2 Mt k 57 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q64.ok), three (f := fun k => at2 Mt k 58 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q64.ok),
    three (f := fun k => at2 Mt k 59 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q64.ok), three (f := fun k => at2 Mt k 60 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q64.ok),
    three (f := fun k => at2 Mt k 61 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q64.ok), three (f := fun k => at2 Mt k 62 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q64.ok),
    three (f := fun k => at2 Mt k 63 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q64.ok), three (f := fun k => at2 Mt k 64 / 2 ^ 200) Q64.ok]

theorem table_far_proof : ∀ k < 3, ∀ i < 3, MeanLe (Sheet.own k) ([80, 96, 128].getD i 0) (Sheet.at2 Sheet.Mf k i / 2 ^ 200) := by
  intro k hk i hi
  revert k
  interval_cases i
  exacts [three (f := fun k => at2 Mf k 0 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q128.ok),
    three (f := fun k => at2 Mf k 1 / 2 ^ 200) (upLoad (by norm_num) (by decide) Q128.ok),
    three (f := fun k => at2 Mf k 2 / 2 ^ 200) Q128.ok]

end ShrincsGolfCandidate.CodeW.Mean

end

/-! # The coverage tables for the weighted middle code (`CodeWTables.lean`)

`tableFacts` is the weighted version of `S2795.tableFacts`. It holds for every choice of gate numbers (`CodeWGate.lean`), which no table imports.
Paths and pairs are bounded jointly by the fractional split (`SplitLe`) at the tables of `CodeWSheetSplit.lean` (`PWK.table_split_all`). -/
namespace ShrincsGolfCandidate.CodeW
/-- Bounds of `CodeWSheet.lean` for means, and of `CodeWSheetSplit.lean` for the joint path/pair split. -/
structure TableFacts : Prop where
  mean : ∀ k < 3, ∀ q ≤ 64, MeanLe (Sheet.own k) q (Sheet.at2 Sheet.Mt k q / 2 ^ 200)
  far : ∀ k < 3, ∀ i < 3, MeanLe (Sheet.own k) ([80, 96, 128].getD i 0) (Sheet.at2 Sheet.Mf k i / 2 ^ 200)
  split16 : ∀ q ≤ 28, SplitLe 16 q (Sheet.at2 SheetSplit.Hc 0 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 0 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 0 q / 2 ^ 320)
  split32 : ∀ q ≤ 28, SplitLe 32 q (Sheet.at2 SheetSplit.Hc 1 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 1 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 1 q / 2 ^ 320)
  split64 : ∀ q ≤ 28, SplitLe 64 q (Sheet.at2 SheetSplit.Hc 2 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 2 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 2 q / 2 ^ 320)
/-- **All coverage tables.** -/
theorem tableFacts : TableFacts :=
  ⟨Mean.table_mean_proof, Mean.table_far_proof, PWK.table_split_all.1, PWK.table_split_all.2.1, PWK.table_split_all.2.2⟩
end ShrincsGolfCandidate.CodeW
