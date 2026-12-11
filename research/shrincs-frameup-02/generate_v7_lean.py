#!/usr/bin/env python3
"""
Generate `Unsent60V7Fourth.lean` (outside `submission/`):
  - Defines `cells4` and `lev4` using the verified `cheb4` bound (drop-in replacement for `cheb` for b >= 3).
  - Emits the regenerated 1,038-cell `v7_fourth` (all 958 tail cells T > 80 strictly tightened).
  - Emits `decide +kernel` proofs for:
      * `c7_fourth`: `lev4 18446798701602677395 8 1455 (full 200 v6) (full 200 v6) v7_fourth = true`
      * `j0_fourth`: `rtU 18446798701602677371 18446798701602677395 J0_fourth (full 200 v7_fourth) (full 200 v7_fourth) = true`
      * `pays0_fourth`: conditional minimum `X0 = 32,802` passes `pays` while `32,801` fails!
  - Also writes `v7_fourth_receipt.json` with exact checksums and diffs.
"""
import json
import hashlib
from pathlib import Path
from unsent_v7_probe import (
    S, W, ZA, ZN, M_ROOM, SRN1, NODES0,
    J0_b, J0_C, J0_B, J0_yn, J0_yu, J0_E0, J0_E1, J0_R0_OLD, J0_R_OLD,
    parse_nat_list, full, grid, thin, dropP, fourth_bound_p, run1_pts, eval_root_J0
)


def main():
    out_dir = Path(__file__).resolve().parent
    match_dir = out_dir.parents[1] / "submission" / "ShrincsGolfCandidate" / "Match"

    v6 = parse_nat_list(match_dir / "Unsent60Tab1.lean", "v6")
    v7_old = parse_nat_list(match_dir / "Unsent60Tab1.lean", "v7")

    F6 = full(200, v6)
    G = grid(lambda a, b: a * b, ZN, 1455, F6, F6)
    gE = G[-1][1]
    cs = thin(48, G, 2, 2)
    l = G
    c = 1 << 8
    D = 200
    M = 0

    T = 1
    pv = S
    v7_new = []
    for v_old in v7_old:
        X = (T - 1) * c
        thr = X + (X // 8) + (16 * c + M)
        l = dropP(X, l)
        cs = dropP(thr, cs)
        if T <= 80:
            v7_new.append(v_old)
            pv = v_old
        else:
            raw = run1_pts(lambda p: fourth_bound_p(X, c, p), gE, cs, l)
            val = max(pv, (raw + W - 1) // W)
            v7_new.append(val)
            pv = val
        T = T + (1 if T < D else T // D)

    R0_new, R_new, X0_new = eval_root_J0(v7_new)
    assert X0_new == 32802, f"Expected X0=32802, got {X0_new}"
    assert len(v7_new) == 1038
    assert sum(1 for a, b in zip(v7_old[80:], v7_new[80:]) if b < a) == 958

    v6_str = ", ".join(str(x) for x in v6)
    v7_str = ", ".join(str(x) for x in v7_new)
    lean_code = f"""import ShrincsGolfCandidate.Match.UnsentTab1
import ShrincsGolfCandidate.Match.CostLevel

/-!
# Kernel Verification of Fourth-Moment Regenerated `Unsent60Tab1.v7` (SHRINCS-FRAMEUP-02)

Independent research artifact (outside `submission/`). Uses the drop-in fourth-moment
pair-collision bound `cheb4` (formalized and proved sound in `PairFourthMoment.lean`
with the bipartite `C₄` term preserved) to regenerate all 958 tail cells (`T > 80`)
of `Unsent60Tab1.v7` and kernel-verify:
  1. `c7_fourth`   : `lev4` passes on all 1,038 cells of `v7_fourth` (`decide +kernel`)
  2. `j0_fourth`   : `rtU` passes with `R0 = {R0_new}`, `R = {R_new}` (`decide +kernel`)
  3. `pays0_fourth`: conditional minimum `X0 = 32,802` passes `pays` (`32,801` fails),
                     lowering `Next60.X 0` from `32,834` to `32,802` (`-32` calls).
-/

set_option maxRecDepth 1000000

namespace ShrincsGolfCandidate.Match.FourthMomentV7

open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost

/-- Drop-in Cantelli + Fourth-Moment bound as a pure function of `p = n * m` (proved in `PairFourthMoment.cheb4_ok`). -/
noncomputable def cheb4 (X c p : ℕ) : ℕ :=
  cond (Nat.ble p X) W
    (fn (Nat.mul p (Nat.pred c)) fun v =>
     fn (Nat.sub p X) fun d =>
     fn (Nat.mul d d) fun d2 =>
     fn (Nat.succ (Nat.div (Nat.mul v W) (Nat.add v d2))) fun b2 =>
     fn (Nat.add (Nat.mul 3 (Nat.mul v v))
          (Nat.mul v (Nat.add (Nat.sub (Nat.mul c c) (Nat.mul 6 (Nat.pred c))) (Nat.mul 6 p)))) fun num4 =>
     fn (Nat.succ (Nat.div (Nat.mul num4 W) (Nat.mul d2 d2))) fun b4 =>
     cond (Nat.ble b2 b4) b2 b4)

/-- Identical to `CostEval.cells`, replacing `cheb X (Nat.pred c)` with `cheb4 X c`. -/
noncomputable def cells4 (c gE D M : ℕ) (rs : List ℕ) (G : Pl) (vs : List ℕ) : ℕ → ℕ → Pl → Pl → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Pl → Pl → Bool) (fun _ _ _ _ => true)
    (fun v _ ih T pv l cs => fn (Nat.mul (Nat.pred T) c) fun X => fn (Nat.add X (Nat.add (Nat.div X 8) (Nat.add (Nat.mul 16 c) M))) fun thr =>
      (fun (l cs : Pl) => fn (headP cs) fun pc =>
        cond (Nat.ble pv v) (cond (Nat.ble
          (cond (Nat.ble T 80) (run0 (cheb4 X c) gE pc (Nat.pred T) cs rs G W 0) (run1 (cheb4 X c) gE pc cs l W 0))
          (Nat.mul v W)) (fn (Nat.add T (cond (Nat.blt T D) 1 (Nat.div T D))) fun T => ih T v l cs) false) false)
        (dropP X l) (dropP thr cs)) vs

/-- Identical to `CostEval.lev`, using `cells4`. -/
noncomputable def lev4 (z b C : ℕ) (A B vs : List ℕ) : Bool :=
  Nat.blt C A.length && Nat.blt C B.length && Nat.blt 0 C &&
    (fun G => fn (lastG G 0) fun gE => cells4 (2 ^ b) gE 200 (match b with | 4 => 2026 | 3 => 901 | 2 => 401 | _ => 0)
      (prow b) G vs 1 S G (thin 48 G 2 2)) (grid Nat.mul z C A B)

/-- Exact copy of `Next60.Cost.v6` from `Unsent60Tab1.lean` at pinned `77365c7`. -/
def v6_ref : List ℕ := [{v6_str}]

def v7_fourth : List ℕ := [{v7_str}]

theorem c7_fourth : lev4 {ZN} 8 1455 (full 200 v6_ref) (full 200 v6_ref) v7_fourth = true := by decide +kernel

/-- Verbatim copy of `UnsentTab1.uv` and `UnsentTab1.rtU` at pinned `77365c7` (`n ≤ 8191`, `pwU E1 39`, `pwU E0 26`). -/
noncomputable def uv_77365c7 (r E0 E1 s : ℕ) : ℕ :=
  fn ((s + 1) / 2) fun n => fn (s / 2) fun m => cond (Nat.blt 0 m && Nat.ble n 8191)
    (fn (pwU E1 39 (n * (m * m))) fun K => fn (fa S K r m) fun F => up (pwU E0 26 (n * m)) F / W + 1) W

noncomputable def rtU_77365c7 (za zn : ℕ) (J : Jn) (A D : List ℕ) : Bool :=
  J.ok za zn && (Nat.blt J.C A.length && Nat.blt J.C D.length && Nat.blt 0 J.C &&
    (fun G => Nat.ble (run (uv_77365c7 (2 ^ J.b) J.E0 J.E1) (lastG G 0) (thin 400 G 2 2) W 0) (J.R0 * W)) (grid Nat.add zn J.C A D))

def J0_fourth : Jn := ⟨{J0_b}, {J0_C}, {J0_B}, {J0_yn}, {J0_yu}, {J0_E0}, {J0_E1}, {R0_new}, {R_new}⟩

theorem j0_fourth : rtU_77365c7 {ZA} {ZN} J0_fourth (full 200 v7_fourth) (full 200 v7_fourth) = true := by decide +kernel

/-- Conditional minimum `X0` drops from `32,834` to `32,802` (`-32` calls); `32,801` does not satisfy `pays`. -/
theorem pays0_fourth :
    (J0_fourth.R + ({M_ROOM})) * 10 ^ 10 ≤ {SRN1} * pwL {ZA} 16 ({NODES0} + 32802 - 1) ∧
    ¬ ((J0_fourth.R + ({M_ROOM})) * 10 ^ 10 ≤ {SRN1} * pwL {ZA} 16 ({NODES0} + 32801 - 1)) := by decide +kernel

end ShrincsGolfCandidate.Match.FourthMomentV7

#print axioms ShrincsGolfCandidate.Match.FourthMomentV7.c7_fourth
#print axioms ShrincsGolfCandidate.Match.FourthMomentV7.j0_fourth
#print axioms ShrincsGolfCandidate.Match.FourthMomentV7.pays0_fourth
"""
    lean_path = out_dir / "Unsent60V7Fourth.lean"
    lean_path.write_text(lean_code, encoding='utf-8')

    receipt = {
        "old_tail_cells_matched": 958,
        "total_cells": len(v7_new),
        "tail_cells_strictly_tightened": 958,
        "old_R0": J0_R0_OLD,
        "old_R": J0_R_OLD,
        "old_X0": 32834,
        "new_R0": R0_new,
        "new_R": R_new,
        "new_X0": X0_new,
        "delta_X0": X0_new - 32834,
        "v7_fourth_sha256": hashlib.sha256(v7_str.encode()).hexdigest(),
    }
    (out_dir / "v7_fourth_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding='utf-8')
    print(f"Wrote {lean_path} ({len(lean_code)} bytes) and v7_fourth_receipt.json")
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
