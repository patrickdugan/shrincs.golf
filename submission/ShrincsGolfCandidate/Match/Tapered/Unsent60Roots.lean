import ShrincsGolfCandidate.Match.SearchNum
import ShrincsGolfCandidate.Match.Tapered.Unsent60Tab5
import ShrincsGolfCandidate.Match.Tapered.SkelParams

/-! Root checks against the actual two child tables, including the two partially filled trees. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace ShrincsGolfCandidate.Match.Tapered.Cost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost

def J0 : Jn := ⟨6, 7667, 391419941874757787577632215787144334450, 269148052981727, 269148052981752, 18446739868272182521, 18446744073740231435, 20295999603972039943, 24415396660587248467⟩
theorem j0 : rtU 18446798701602677371 18446798701602677395 J0 (full 200 v7) (full 200 v7) = true := by decide +kernel
theorem pays0 :
    J0.B = KH * NS 1 ∧
    (J0.R + (2^40 + 1)) * 10^10 ≤ SrN 1 * pwL 18446798701602677371 16 (N 0 - 2 + X_cheb4 0 - 1) := by decide +kernel

def J1 : Jn := ⟨6, 7859, 453762208185570216303880292042897228250, 320716519730230, 320716519730255, 18446739062515292160, 18446744073753114134, 20531721460291285942, 24028905473651410173⟩
theorem j1 : rtU 18446798701602677371 18446798701602677395 J1 (full 200 v15) (full 200 v22) = true := by decide +kernel
theorem pays1 :
    J1.B = KH * NS 2 ∧
    (J1.R + (2^40 + 1)) * 10^10 ≤ SrN 2 * pwL 18446798701602677371 16 (N 1 - 2 + X_cheb4 1 - 1) := by decide +kernel

def J2 : Jn := ⟨5, 6594, 391419941874757787577632215787144334450, 269148052981727, 269148052981752, 18446735662836730915, 18446744073770911254, 20188894072705308630, 24286552352277920352⟩
theorem j2 : rtU 18446798701602677371 18446798701602677395 J2 (full 200 v29) (full 200 v29) = true := by decide +kernel
theorem pays2 :
    J2.B = KH * NS 3 ∧
    (J2.R + (2^40 + 1)) * 10^10 ≤ SrN 3 * pwL 18446798701602677371 16 (N 2 - 2 + X_cheb4 2 - 1) := by decide +kernel

theorem rt3 : rt 18446798701602677395 19 7183 (full 200 v36) (full 200 v46) 19156326309960749625 = true := by decide +kernel
theorem pays3 : 19156326309960749625 + 1 ≤ pwL 18446798701602677371 15 (N 3 - 2 + X_cheb4 3) := by decide +kernel

theorem rt4 : rt 18447261662779191468 19 7183 (full 200 vk7) (full 200 vk17) 26401308025754382810 = true := by decide +kernel
theorem pays4 : 26401308025754382810 + 1 ≤ pwL 18447261662779191444 15 (N 3 - 2 + XK_cheb4) := by decide +kernel

def shape (t nd : Nat) : Nat → Nat → Nat → Shp
  | 0, _, _ => .tip (R_nonce t)
  | m + 1, d, i => if m = 0 ∧ nd ≤ 2 * i then .tip (R_nonce t)
    else .join (if m = 0 ∨ m = 1 ∧ nd ≤ 4 * i then 0 else (mb.getD t []).getD d 0)
      (if d = 0 then (if t < 3 then mT t else 1) else (ls.getD t []).getD (d - 1) 1)
      (shape t nd m (d + 1) (2 * i)) (shape t nd m (d + 1) (2 * i + 1))

def tr (i : Nat) : Shp := shape i (deep i / 2) (ht i - 1) 0 0
def hardAt : Shp → Nat | .tip r => r | .join _ n l r => 2 * n + hardAt l + hardAt r
def hard2 : Shp → Nat | .tip _ => 0 | .join _ _ l r => hardAt l + hardAt r
theorem hard : (List.range 4).all (fun i => hard2 (tr i) == HB i) = true := by decide +kernel

def fits (rs : List Rl) (b i j C : ℕ) : Shp → Bool
  | .tip _ => false
  | .join b' _ l r => b' == b && kind rs l == some i && kind rs r == some j && l.cap == r.cap && Nat.ble l.cap C

def rules : List Rl := [
  (0, 0, 0, 10, 63, 8),
  (0, 0, 0, 10, 72, 16),
  (0, 0, 0, 10, 75, 23),
  (0, 0, 0, 11, 92, 1),
  (0, 0, 0, 12, 112, 30),
  (0, 0, 0, 12, 115, 37),
  (4, 8, 8, 63, 72, 9),
  (4, 9, 9, 72, 116, 10),
  (4, 16, 16, 72, 116, 17),
  (4, 23, 23, 75, 119, 24),
  (5, 1, 1, 92, 112, 2),
  (4, 30, 30, 112, 115, 31),
  (5, 2, 2, 112, 201, 3),
  (4, 31, 31, 115, 134, 32),
  (4, 31, 37, 115, 134, 38),
  (4, 37, 37, 115, 134, 41),
  (5, 10, 10, 116, 206, 11),
  (5, 17, 17, 116, 206, 18),
  (5, 24, 24, 119, 213, 25),
  (4, 32, 32, 134, 274, 33),
  (4, 32, 38, 134, 274, 39),
  (4, 41, 41, 134, 274, 42),
  (6, 3, 3, 201, 405, 4),
  (6, 11, 11, 206, 411, 12),
  (6, 18, 18, 206, 411, 19),
  (6, 25, 25, 213, 436, 26),
  (6, 33, 33, 274, 543, 34),
  (6, 33, 39, 274, 543, 40),
  (6, 42, 42, 274, 543, 43),
  (7, 4, 4, 405, 966, 5),
  (7, 12, 12, 411, 979, 13),
  (7, 12, 19, 411, 979, 20),
  (7, 26, 26, 436, 1108, 27),
  (7, 34, 34, 543, 1492, 35),
  (7, 40, 43, 543, 1492, 44),
  (7, 43, 43, 543, 1492, 45),
  (9, 5, 5, 966, 1473, 6),
  (9, 13, 13, 979, 1495, 14),
  (9, 13, 20, 979, 1495, 21),
  (9, 27, 27, 1108, 1947, 28),
  (8, 6, 6, 1473, 7667, 7),
  (8, 35, 35, 1492, 7183, 36),
  (8, 44, 45, 1492, 7183, 46),
  (8, 14, 14, 1495, 7859, 15),
  (8, 14, 21, 1495, 7859, 22),
  (9, 28, 28, 1947, 6594, 29)]

def rulesk : List Rl := [
  (0, 0, 0, 12, 112, 1),
  (0, 0, 0, 12, 115, 8),
  (4, 1, 1, 112, 115, 2),
  (4, 2, 2, 115, 134, 3),
  (4, 2, 8, 115, 134, 9),
  (4, 8, 8, 115, 134, 12),
  (4, 3, 3, 134, 274, 4),
  (4, 3, 9, 134, 274, 10),
  (4, 12, 12, 134, 274, 13),
  (6, 4, 4, 274, 543, 5),
  (6, 4, 10, 274, 543, 11),
  (6, 13, 13, 274, 543, 14),
  (7, 5, 5, 543, 1492, 6),
  (7, 11, 14, 543, 1492, 15),
  (7, 14, 14, 543, 1492, 16),
  (8, 6, 6, 1492, 7183, 7),
  (8, 15, 16, 1492, 7183, 17)]
theorem fit0 : fits rules 6 7 7 7667 (tr 0) = true := by decide +kernel
theorem fit1 : fits rules 6 15 22 7859 (tr 1) = true := by decide +kernel
theorem fit2 : fits rules 5 29 29 6594 (tr 2) = true := by decide +kernel
theorem fit3 : fits rules 19 36 46 7183 (tr 3) = true := by decide +kernel
theorem fit4 : fits rulesk 19 7 17 7183 (tr 3) = true := by decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Cost

/-! SearchNum witnesses for the 22 internal levels of trees 0, 1 and 2. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace ShrincsGolfCandidate.Match.Tapered.Cost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
theorem cap0_0 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 0 []).getD 0 0) ((ls.getD 0 []).getD 0 0)
    (mT 0 - 1) 932307 4074 543 40 = true := by decide +kernel
theorem cap0_1 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 0 []).getD 1 0) ((ls.getD 0 []).getD 1 0)
    ((ls.getD 0 []).getD 0 0 - 1) 36530 3780 40 40 = true := by decide +kernel
theorem cap0_2 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 0 []).getD 2 0) ((ls.getD 0 []).getD 2 0)
    ((ls.getD 0 []).getD 1 0 - 1) 10433 3418 40 40 = true := by decide +kernel
theorem cap0_3 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 0 []).getD 3 0) ((ls.getD 0 []).getD 3 0)
    ((ls.getD 0 []).getD 2 0 - 1) 22680 3345 40 40 = true := by decide +kernel
theorem cap0_4 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 0 []).getD 4 0) ((ls.getD 0 []).getD 4 0)
    ((ls.getD 0 []).getD 3 0 - 1) 24442 3168 40 40 = true := by decide +kernel
theorem cap0_5 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 0 []).getD 5 0) ((ls.getD 0 []).getD 5 0)
    ((ls.getD 0 []).getD 4 0 - 1) 30106 3048 40 40 = true := by decide +kernel
theorem cap0_6 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 0 []).getD 6 0) ((ls.getD 0 []).getD 6 0)
    ((ls.getD 0 []).getD 5 0 - 1) 24730 2770 40 40 = true := by decide +kernel
theorem cap1_0 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 0 0) ((ls.getD 1 []).getD 0 0)
    (mT 1 - 1) 1056250 4071 613 46 = true := by decide +kernel
theorem cap1_1 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 1 0) ((ls.getD 1 []).getD 1 0)
    ((ls.getD 1 []).getD 0 0 - 1) 37076 3782 40 46 = true := by decide +kernel
theorem cap1_2 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 2 0) ((ls.getD 1 []).getD 2 0)
    ((ls.getD 1 []).getD 1 0 - 1) 10573 3413 40 46 = true := by decide +kernel
theorem cap1_3 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 3 0) ((ls.getD 1 []).getD 3 0)
    ((ls.getD 1 []).getD 2 0 - 1) 23016 3343 40 46 = true := by decide +kernel
theorem cap1_4 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 4 0) ((ls.getD 1 []).getD 4 0)
    ((ls.getD 1 []).getD 3 0 - 1) 25050 3162 40 46 = true := by decide +kernel
theorem cap1_5 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 5 0) ((ls.getD 1 []).getD 5 0)
    ((ls.getD 1 []).getD 4 0 - 1) 31181 3048 40 46 = true := by decide +kernel
theorem cap1_6 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 6 0) ((ls.getD 1 []).getD 6 0)
    ((ls.getD 1 []).getD 5 0 - 1) 38707 3052 41 46 = true := by decide +kernel
theorem cap1_7 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 1 []).getD 7 0) ((ls.getD 1 []).getD 7 0)
    ((ls.getD 1 []).getD 6 0 - 1) 33869 2839 40 46 = true := by decide +kernel
theorem cap2_0 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 2 []).getD 0 0) ((ls.getD 2 []).getD 0 0)
    (mT 2 - 1) 1772467 4081 1015 51 = true := by decide +kernel
theorem cap2_1 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 2 []).getD 1 0) ((ls.getD 2 []).getD 1 0)
    ((ls.getD 2 []).getD 0 0 - 1) 22585 3695 40 51 = true := by decide +kernel
theorem cap2_2 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 2 []).getD 2 0) ((ls.getD 2 []).getD 2 0)
    ((ls.getD 2 []).getD 1 0 - 1) 12853 3393 40 51 = true := by decide +kernel
theorem cap2_3 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 2 []).getD 3 0) ((ls.getD 2 []).getD 3 0)
    ((ls.getD 2 []).getD 2 0 - 1) 24416 3379 40 51 = true := by decide +kernel
theorem cap2_4 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 2 []).getD 4 0) ((ls.getD 2 []).getD 4 0)
    ((ls.getD 2 []).getD 3 0 - 1) 25901 3179 40 51 = true := by decide +kernel
theorem cap2_5 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 2 []).getD 5 0) ((ls.getD 2 []).getD 5 0)
    ((ls.getD 2 []).getD 4 0 - 1) 31987 3058 40 51 = true := by decide +kernel
theorem cap2_6 : ShrincsGolfCandidate.Match.Num.check
    ((mb.getD 2 []).getD 6 0) ((ls.getD 2 []).getD 6 0)
    ((ls.getD 2 []).getD 5 0 - 1) 40320 3059 42 51 = true := by decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Cost
