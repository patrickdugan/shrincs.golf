import ShrincsGolfCandidate.Match.Tapered.CodeWMeanTables

/-!
# Universal Tier Projection & Partial-Sum Compression (`CodeWMeanProj`)

Provides ONE universal, `q`-parametric, `states`-parametric projection (`tierProj`) and
intermediate convolution compressor (`tierPStep`) matching `run_all30_witnesses.py`, with:
- Fast `O(6)` base-4 hash-bucket LUT (`StateLUT`, zero lookup-soundness proof burden via verified
  array indexing `tryState`).
- Universal proofs proved ONCE for ALL 30 `meanLoads`:
  - `tierPStep_sum` : `(tierPStep lut v).sum = v.sum`
  - `tierPStep_le`  : `VecLe v.toStateVec (tierPStep lut v).toStateVec`
  - `tierProj_lt`   : `v.sum = q → tierProj states lut v < states.size`
  - `tierProj_le`   : `v.sum = q → VecLe v.toStateVec (states[tierProj states lut v]).toStateVec`
  - `seamDirectExact_le_of_tierWitness`: one-shot wrapper combining `checkStatesHeader`,
    `dpCheckNat`, and `seamCheckNat` into `seamDirectExact q ≤ dirCapNat / S_Y`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanTables
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Mean
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanChain
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanDP
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanSingleDom

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

/-! ### 1. Elementary `VecLe` Mass-Transport Lemmas -/

/-- Move `k` units from `s1` to `s2` on a `StateVec` (`s1 ≠ s2`, `k ≤ v s1`). -/
private def stateMoveK (v : StateVec) (s1 s2 : RState) (k : ℕ) : StateVec :=
  if s1 = s2 then v
  else fun s => if s = s2 then v s + k else if s = s1 then v s - k else v s

private theorem vecLe_stateMoveK (v : StateVec) (s1 s2 : RState) (hle : RStateLe s1 s2) :
    ∀ k : ℕ, k ≤ v s1 → VecLe v (stateMoveK v s1 s2 k) := by
  by_cases h12 : s1 = s2
  · intro k _; simp only [stateMoveK, if_pos h12]; exact vecLe_refl v
  · intro k
    induction k with
    | zero =>
      intro _
      have heq : stateMoveK v s1 s2 0 = v := by
        funext s; simp only [stateMoveK, if_neg h12]; split_ifs <;> omega
      rw [heq]; exact vecLe_refl v
    | succ k ih =>
      intro hk
      have ih1 := ih (by omega)
      have hpos : 0 < stateMoveK v s1 s2 k s1 := by
        have hval : stateMoveK v s1 s2 k s1 = v s1 - k := by
          unfold stateMoveK; rw [if_neg h12, if_neg h12, if_pos rfl]
        omega
      have hstep : VecStep (stateMoveK v s1 s2 k) (stateMoveK v s1 s2 (k + 1)) := by
        have htr := VecStep.promote (stateMoveK v s1 s2 k) s1 s2 hle hpos
        convert htr using 1
        funext s
        simp only [stateMoveK, if_neg h12]
        by_cases hs2 : s = s2
        · subst hs2; simp only [↓reduceIte, if_neg (Ne.symm h12)]; omega
        · by_cases hs1 : s = s1
          · subst hs1; simp only [if_neg hs2, ↓reduceIte]; omega
          · simp only [if_neg hs2, if_neg hs1]
      exact vecLe_trans ih1 (.single hstep)

/-- Clear a single slot of `Vec17` to `0`. -/
def Vec17.clearSlot (v : Vec17) (s : RState) : Vec17 :=
  match s with
  | .ON_0  => { v with nON0  := 0 }
  | .FAR   => { v with nFAR  := 0 }
  | .S1_a  => { v with nS1a  := 0 }
  | .S1_b  => { v with nS1b  := 0 }
  | .ON_W  => { v with nONW  := 0 }
  | .S1_W  => { v with nS1W  := 0 }
  | .W1_a  => { v with nW1a  := 0 }
  | .W1_b  => { v with nW1b  := 0 }
  | .W1_W  => { v with nW1W  := 0 }
  | .W2L   => { v with nW2L  := 0 }
  | .W2    => { v with nW2   := 0 }
  | .C4_1  => { v with nC41  := 0 }
  | .C4_2  => { v with nC42  := 0 }
  | .MAX   => { v with nMAX  := 0 }
  | .ON_P  => { v with nONP  := 0 }
  | .ADJ1  => { v with nADJ  := 0 }
  | .C4_1W => { v with nC41W := 0 }

private theorem Vec17.clearSlot_get (v : Vec17) (s r : RState) :
    (v.clearSlot s).get r = if r = s then 0 else v.get r := by
  cases s <;> cases r <;> rfl

private theorem Vec17.clearSlot_sum (v : Vec17) (s : RState) :
    (v.clearSlot s).sum + v.get s = v.sum := by
  cases s <;> (simp only [clearSlot, get, sum]; omega)

private theorem Vec17.addSlot_sum (v : Vec17) (s : RState) (n : ℕ) :
    (v.addSlot s n).sum = v.sum + n := by
  cases s <;> (simp only [addSlot, sum]; omega)

private theorem Vec17.addSlot_get (v : Vec17) (s r : RState) (n : ℕ) :
    (v.addSlot s n).get r = if r = s then v.get r + n else v.get r := by
  cases s <;> cases r <;> rfl

/-- Move ALL `v.get s1` units from `s1` to `s2`. -/
def Vec17.moveAll (v : Vec17) (s1 s2 : RState) : Vec17 :=
  if s1 = s2 then v
  else (v.clearSlot s1).addSlot s2 (v.get s1)

private theorem Vec17.moveAll_toStateVec (v : Vec17) (s1 s2 : RState) :
    (v.moveAll s1 s2).toStateVec = stateMoveK v.toStateVec s1 s2 (v.get s1) := by
  by_cases h12 : s1 = s2
  · subst h12; simp [Vec17.moveAll, stateMoveK]
  · funext r
    simp only [Vec17.moveAll, if_neg h12, stateMoveK, Vec17.toStateVec,
      Vec17.addSlot_get, Vec17.clearSlot_get]
    by_cases hr2 : r = s2
    · subst hr2; simp only [↓reduceIte, if_neg (Ne.symm h12)]
    · by_cases hr1 : r = s1
      · subst hr1; simp only [if_neg hr2, ↓reduceIte, Nat.sub_self]
      · simp only [if_neg hr2, if_neg hr1]

theorem Vec17.moveAll_vecLe (v : Vec17) (s1 s2 : RState) (hle : RStateLe s1 s2) :
    VecLe v.toStateVec (v.moveAll s1 s2).toStateVec := by
  rw [Vec17.moveAll_toStateVec]
  exact vecLe_stateMoveK v.toStateVec s1 s2 hle (v.get s1) le_rfl

theorem Vec17.moveAll_sum (v : Vec17) (s1 s2 : RState) :
    (v.moveAll s1 s2).sum = v.sum := by
  by_cases h12 : s1 = s2
  · subst h12; simp [Vec17.moveAll]
  · simp only [Vec17.moveAll, if_neg h12, Vec17.addSlot_sum, Vec17.clearSlot_sum]

theorem Vec17.moveAll_nFAR (v : Vec17) (s1 s2 : RState)
    (h1 : s1 ≠ .FAR) (h2 : s2 ≠ .FAR) :
    (v.moveAll s1 s2).nFAR = v.nFAR := by
  have h := congrFun (v.moveAll_toStateVec s1 s2) .FAR
  simp only [Vec17.toStateVec, Vec17.get, stateMoveK] at h
  by_cases h12 : s1 = s2
  · rw [if_pos h12] at h; exact h
  · rw [if_neg h12, if_neg (Ne.symm h2), if_neg (Ne.symm h1)] at h; exact h

/-- Apply a list of `RState` promotions `(s1, s2)` sequentially. -/
def Vec17.applyMoves (v : Vec17) : List (RState × RState) → Vec17
  | [] => v
  | (s1, s2) :: rest => (v.moveAll s1 s2).applyMoves rest

theorem Vec17.applyMoves_sum (v : Vec17) (ms : List (RState × RState)) :
    (v.applyMoves ms).sum = v.sum := by
  induction ms generalizing v with
  | nil => rfl
  | cons hd tl ih =>
    simp only [Vec17.applyMoves, ih, Vec17.moveAll_sum]

theorem Vec17.applyMoves_vecLe (v : Vec17) (ms : List (RState × RState))
    (hms : ∀ e ∈ ms, RStateLe e.1 e.2) :
    VecLe v.toStateVec (v.applyMoves ms).toStateVec := by
  induction ms generalizing v with
  | nil => exact vecLe_refl _
  | cons hd tl ih =>
    simp only [Vec17.applyMoves]
    exact vecLe_trans (v.moveAll_vecLe hd.1 hd.2 (hms hd List.mem_cons_self))
      (ih _ fun e he => hms e (List.mem_cons_of_mem _ he))

theorem Vec17.applyMoves_nFAR (v : Vec17) (ms : List (RState × RState))
    (hms : ∀ e ∈ ms, e.1 ≠ .FAR ∧ e.2 ≠ .FAR) :
    (v.applyMoves ms).nFAR = v.nFAR := by
  induction ms generalizing v with
  | nil => rfl
  | cons hd tl ih =>
    simp only [Vec17.applyMoves]
    have h0 := hms hd List.mem_cons_self
    rw [ih _ (fun e he => hms e (List.mem_cons_of_mem _ he)), v.moveAll_nFAR hd.1 hd.2 h0.1 h0.2]

/-! ### 2. Named Canonical Promotions (Exact Match to `run_all30_witnesses.py`) -/

private theorem rstateLe_far_max : RStateLe .FAR .MAX :=
  rstateLe_trans rstateLe_far_w2l (rstateLe_trans rstateLe_w2l_w2 rstateLe_w2_max)

private theorem rstateLe_w2l_max : RStateLe .W2L .MAX :=
  rstateLe_trans rstateLe_w2l_w2 rstateLe_w2_max

private theorem rstateLe_w1a_max : RStateLe .W1_a .MAX :=
  rstateLe_trans rstateLe_w1a_w1W rstateLe_w1W_max

private theorem rstateLe_w1b_max : RStateLe .W1_b .MAX :=
  rstateLe_trans rstateLe_w1b_w1W rstateLe_w1W_max

private theorem rstateLe_s1a_max : RStateLe .S1_a .MAX :=
  rstateLe_trans rstateLe_s1a_s1W rstateLe_s1W_max

private theorem rstateLe_s1b_max : RStateLe .S1_b .MAX :=
  rstateLe_trans rstateLe_s1b_s1W rstateLe_s1W_max

/-- Direct closed-form `O(1)` promotion helpers, each proved equal to an `applyMoves` chain! -/
def Vec17.toNoW2L (v : Vec17) : Vec17 :=
  { v with nW2L := 0, nW2 := v.nW2 + v.nW2L }

def Vec17.toKeepW1W (v : Vec17) : Vec17 :=
  { v with nW2L := 0, nW2 := 0, nW1a := 0, nW1b := 0,
           nW1W := v.nW1W + v.nW1a + v.nW1b + v.nW2 + v.nW2L }

def Vec17.toS1W (v : Vec17) : Vec17 :=
  { v with nS1a := 0, nS1b := 0, nS1W := v.nS1W + v.nS1a + v.nS1b }

def Vec17.toMix (v : Vec17) : Vec17 :=
  { v with nS1a := 0, nS1b := 0, nS1W := v.nS1W + v.nS1a + v.nS1b,
           nW1a := 0, nW1b := 0, nW1W := v.nW1W + v.nW1a + v.nW1b,
           nW2L := 0, nW2 := v.nW2 + v.nW2L }

def Vec17.toMixW1 (v : Vec17) : Vec17 :=
  { v with nS1a := 0, nS1b := 0, nS1W := v.nS1W + v.nS1a + v.nS1b,
           nW1a := 0, nW1b := 0, nW2L := 0, nW2 := 0,
           nW1W := v.nW1W + v.nW1a + v.nW1b + v.nW2 + v.nW2L }

def Vec17.toMixS1 (v : Vec17) : Vec17 :=
  { v with nS1a := 0, nS1b := 0, nW1a := 0, nW1b := 0, nW1W := 0, nW2L := 0, nW2 := 0,
           nS1W := v.nS1W + v.nS1a + v.nS1b + v.nW1W + v.nW1a + v.nW1b + v.nW2 + v.nW2L }

def Vec17.toOnW (v : Vec17) : Vec17 :=
  { v with nON0 := 0, nONW := v.nONW + v.nON0 }

def Vec17.toC41W (v : Vec17) : Vec17 :=
  { v with nC41 := 0, nC41W := v.nC41W + v.nC41 }

/-- `nFAR`-preserving Tier-3 collapse: all ON-like → `ON_P`, all active non-ON → `MAX`, `nFAR` intact! -/
def Vec17.collapseTier3 (v : Vec17) : Vec17 :=
  let onAll := v.nON0 + v.nONW + v.nONP + v.nADJ
  let mAll := v.nS1a + v.nS1b + v.nS1W + v.nW1a + v.nW1b + v.nW1W +
              v.nW2L + v.nW2 + v.nC41 + v.nC42 + v.nC41W + v.nMAX
  { Vec17.zero with nFAR := v.nFAR, nMAX := mAll, nONP := onAll }

/-- Full Tier-3 collapse: ALSO promotes `nFAR → MAX` (giving `Vec17.maxOnP v.sum onAll`). -/
def Vec17.collapseFullTier3 (v : Vec17) : Vec17 :=
  let onAll := v.nON0 + v.nONW + v.nONP + v.nADJ
  { Vec17.zero with nMAX := v.sum - onAll, nONP := onAll }

private theorem Vec17.ext_all {u v : Vec17}
    (h1 : u.nON0 = v.nON0) (h2 : u.nFAR = v.nFAR) (h3 : u.nS1a = v.nS1a) (h4 : u.nS1b = v.nS1b)
    (h5 : u.nONW = v.nONW) (h6 : u.nS1W = v.nS1W) (h7 : u.nW1a = v.nW1a) (h8 : u.nW1b = v.nW1b)
    (h9 : u.nW1W = v.nW1W) (h10 : u.nW2L = v.nW2L) (h11 : u.nW2 = v.nW2) (h12 : u.nC41 = v.nC41)
    (h13 : u.nC42 = v.nC42) (h14 : u.nMAX = v.nMAX) (h15 : u.nONP = v.nONP) (h16 : u.nADJ = v.nADJ)
    (h17 : u.nC41W = v.nC41W) : u = v := by
  cases u; cases v; simp only at *; subst_vars; rfl

theorem Vec17.toNoW2L_sound (v : Vec17) :
    v.toNoW2L.sum = v.sum ∧ VecLe v.toStateVec v.toNoW2L.toStateVec ∧ v.toNoW2L.nFAR = v.nFAR := by
  have heq : v.toNoW2L = v.applyMoves [(.W2L, .W2)] := by
    apply Vec17.ext_all <;> simp [toNoW2L, applyMoves, moveAll, clearSlot, get, addSlot]
  rw [heq]
  exact ⟨v.applyMoves_sum _, v.applyMoves_vecLe _ (by simp [rstateLe_w2l_w2]),
         v.applyMoves_nFAR _ (by simp)⟩

theorem Vec17.toKeepW1W_sound (v : Vec17) :
    v.toKeepW1W.sum = v.sum ∧ VecLe v.toStateVec v.toKeepW1W.toStateVec ∧ v.toKeepW1W.nFAR = v.nFAR := by
  have heq : v.toKeepW1W = v.applyMoves [(.W1_a, .W1_W), (.W1_b, .W1_W), (.W2L, .W2), (.W2, .W1_W)] := by
    apply Vec17.ext_all <;> (simp [toKeepW1W, applyMoves, moveAll, clearSlot, get, addSlot]; try omega)
  rw [heq]
  refine ⟨v.applyMoves_sum _, v.applyMoves_vecLe _ ?_, v.applyMoves_nFAR _ (by simp)⟩
  intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact rstateLe_w1a_w1W
  · exact rstateLe_w1b_w1W
  · exact rstateLe_w2l_w2
  · exact rstateLe_w2_w1W

theorem Vec17.toS1W_sound (v : Vec17) :
    v.toS1W.sum = v.sum ∧ VecLe v.toStateVec v.toS1W.toStateVec ∧ v.toS1W.nFAR = v.nFAR := by
  have heq : v.toS1W = v.applyMoves [(.S1_a, .S1_W), (.S1_b, .S1_W)] := by
    apply Vec17.ext_all <;> simp [toS1W, applyMoves, moveAll, clearSlot, get, addSlot]
  rw [heq]
  refine ⟨v.applyMoves_sum _, v.applyMoves_vecLe _ ?_, v.applyMoves_nFAR _ (by simp)⟩
  intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact rstateLe_s1a_s1W
  · exact rstateLe_s1b_s1W

theorem Vec17.toMix_sound (v : Vec17) :
    v.toMix.sum = v.sum ∧ VecLe v.toStateVec v.toMix.toStateVec ∧ v.toMix.nFAR = v.nFAR := by
  have heq : v.toMix = v.applyMoves [(.S1_a, .S1_W), (.S1_b, .S1_W), (.W1_a, .W1_W), (.W1_b, .W1_W), (.W2L, .W2)] := by
    apply Vec17.ext_all <;> simp [toMix, applyMoves, moveAll, clearSlot, get, addSlot]
  rw [heq]
  refine ⟨v.applyMoves_sum _, v.applyMoves_vecLe _ ?_, v.applyMoves_nFAR _ (by simp)⟩
  intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact rstateLe_s1a_s1W
  · exact rstateLe_s1b_s1W
  · exact rstateLe_w1a_w1W
  · exact rstateLe_w1b_w1W
  · exact rstateLe_w2l_w2

theorem Vec17.toMixW1_sound (v : Vec17) :
    v.toMixW1.sum = v.sum ∧ VecLe v.toStateVec v.toMixW1.toStateVec ∧ v.toMixW1.nFAR = v.nFAR := by
  have heq : v.toMixW1 = v.toMix.moveAll .W2 .W1_W := by
    apply Vec17.ext_all <;> (simp [toMixW1, toMix, moveAll, clearSlot, get, addSlot]; try omega)
  rw [heq]
  have h1 := v.toMix_sound
  exact ⟨by rw [Vec17.moveAll_sum, h1.1],
         vecLe_trans h1.2.1 (v.toMix.moveAll_vecLe .W2 .W1_W rstateLe_w2_w1W),
         by rw [Vec17.moveAll_nFAR _ _ _ (by decide) (by decide), h1.2.2]⟩

theorem Vec17.toMixS1_sound (v : Vec17) :
    v.toMixS1.sum = v.sum ∧ VecLe v.toStateVec v.toMixS1.toStateVec ∧ v.toMixS1.nFAR = v.nFAR := by
  have heq : v.toMixS1 = v.toMixW1.moveAll .W1_W .S1_W := by
    apply Vec17.ext_all <;> (simp [toMixS1, toMixW1, moveAll, clearSlot, get, addSlot]; try omega)
  rw [heq]
  have h1 := v.toMixW1_sound
  exact ⟨by rw [Vec17.moveAll_sum, h1.1],
         vecLe_trans h1.2.1 (v.toMixW1.moveAll_vecLe .W1_W .S1_W rstateLe_w1W_s1W),
         by rw [Vec17.moveAll_nFAR _ _ _ (by decide) (by decide), h1.2.2]⟩

theorem Vec17.toOnW_sound (v : Vec17) :
    v.toOnW.sum = v.sum ∧ VecLe v.toStateVec v.toOnW.toStateVec ∧ v.toOnW.nFAR = v.nFAR := by
  have heq : v.toOnW = v.moveAll .ON_0 .ON_W := by
    apply Vec17.ext_all <;> simp [toOnW, moveAll, clearSlot, get, addSlot]
  rw [heq]
  exact ⟨v.moveAll_sum _ _, v.moveAll_vecLe _ _ rstateLe_on0_onW,
         v.moveAll_nFAR _ _ (by decide) (by decide)⟩

theorem Vec17.toC41W_sound (v : Vec17) :
    v.toC41W.sum = v.sum ∧ VecLe v.toStateVec v.toC41W.toStateVec ∧ v.toC41W.nFAR = v.nFAR := by
  have heq : v.toC41W = v.moveAll .C4_1 .C4_1W := by
    apply Vec17.ext_all <;> simp [toC41W, moveAll, clearSlot, get, addSlot]
  rw [heq]
  exact ⟨v.moveAll_sum _ _, v.moveAll_vecLe _ _ rstateLe_c41_c41W,
         v.moveAll_nFAR _ _ (by decide) (by decide)⟩

theorem Vec17.collapseTier3_sound (v : Vec17) :
    v.collapseTier3.sum = v.sum ∧ VecLe v.toStateVec v.collapseTier3.toStateVec ∧
      v.collapseTier3.nFAR = v.nFAR := by
  have heq : v.collapseTier3 = v.applyMoves
      [(.ON_0, .ON_P), (.ON_W, .ON_P), (.ADJ1, .ON_P),
       (.S1_a, .MAX), (.S1_b, .MAX), (.S1_W, .MAX), (.W1_a, .MAX), (.W1_b, .MAX),
       (.W1_W, .MAX), (.W2L, .MAX), (.W2, .MAX), (.C4_1, .MAX), (.C4_2, .MAX), (.C4_1W, .MAX)] := by
    apply Vec17.ext_all <;> simp [collapseTier3, zero, applyMoves, moveAll, clearSlot, get, addSlot] <;> omega
  rw [heq]
  refine ⟨v.applyMoves_sum _, v.applyMoves_vecLe _ ?_, v.applyMoves_nFAR _ (by simp)⟩
  intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rstateLe_on0_onP
  · exact rstateLe_onW_onP
  · exact rstateLe_adj1_onP
  · exact rstateLe_s1a_max
  · exact rstateLe_s1b_max
  · exact rstateLe_s1W_max
  · exact rstateLe_w1a_max
  · exact rstateLe_w1b_max
  · exact rstateLe_w1W_max
  · exact rstateLe_w2l_max
  · exact rstateLe_w2_max
  · exact rstateLe_c41_max
  · exact rstateLe_c42_max
  · exact rstateLe_c41W_max

theorem Vec17.collapseFullTier3_sound (v : Vec17) :
    v.collapseFullTier3.sum = v.sum ∧ VecLe v.toStateVec v.collapseFullTier3.toStateVec := by
  have heq : v.collapseFullTier3 = v.collapseTier3.moveAll .FAR .MAX := by
    apply Vec17.ext_all <;> (simp [collapseFullTier3, collapseTier3, zero, moveAll, clearSlot, get, addSlot, sum]; try omega)
  rw [heq]
  have h1 := v.collapseTier3_sound
  exact ⟨by rw [Vec17.moveAll_sum, h1.1],
         vecLe_trans h1.2.1 (v.collapseTier3.moveAll_vecLe .FAR .MAX rstateLe_far_max)⟩

theorem Vec17.collapseFullTier3_eq_maxOnP (v : Vec17) {q : ℕ} (hq : v.sum = q) :
    v.collapseFullTier3 = Vec17.maxOnP q (v.nON0 + v.nONW + v.nONP + v.nADJ) := by
  simp only [collapseFullTier3, Vec17.maxOnP, hq]

/-! ### 3. Fast Pure-`ℕ` Hash-Bucket `StateLUT` (Zero Invariant Proof Burden!) -/

/-- Zero out `nFAR` so partial vectors and full `q`-vectors share the exact same key! -/
def Vec17.stripFar (v : Vec17) : Vec17 :=
  { v with nFAR := 0 }

/-- Fast pure-`ℕ` polynomial hash on the 16 non-FAR slots of `Vec17` (`< 4^6 = 4096`). -/
def vec17Key (v : Vec17) : ℕ :=
  let h := v.nON0 + 37 * v.nS1a + 131 * v.nS1b + 257 * v.nONW + 521 * v.nS1W +
           1031 * v.nW1a + 2053 * v.nW1b + 73 * v.nW1W + 193 * v.nW2L + 389 * v.nW2 +
           769 * v.nC41 + 1543 * v.nC42 + 3079 * v.nMAX + 617 * v.nONP +
           1237 * v.nADJ + 2477 * v.nC41W
  h % 4096

/-- Base-4 depth-6 lookup trie mapping `v.stripFar` to its index in `states`. -/
inductive StateLUT where
  | empty : StateLUT
  | leaf (entries : List (Vec17 × ℕ)) : StateLUT
  | node (c0 c1 c2 c3 : StateLUT) : StateLUT

def StateLUT.insertAt : ℕ → ℕ → Vec17 → ℕ → StateLUT → StateLUT
  | 0, _, k, idx, .empty => .leaf [(k, idx)]
  | 0, _, k, idx, .leaf es => .leaf ((k, idx) :: es)
  | 0, _, _, _, t => t
  | d + 1, h, k, idx, t =>
    let q := h / 4
    let r := h % 4
    match t with
    | .empty =>
      match r with
      | 0 => .node (insertAt d q k idx .empty) .empty .empty .empty
      | 1 => .node .empty (insertAt d q k idx .empty) .empty .empty
      | 2 => .node .empty .empty (insertAt d q k idx .empty) .empty
      | _ => .node .empty .empty .empty (insertAt d q k idx .empty)
    | .node c0 c1 c2 c3 =>
      match r with
      | 0 => .node (insertAt d q k idx c0) c1 c2 c3
      | 1 => .node c0 (insertAt d q k idx c1) c2 c3
      | 2 => .node c0 c1 (insertAt d q k idx c2) c3
      | _ => .node c0 c1 c2 (insertAt d q k idx c3)
    | .leaf es => .leaf ((k, idx) :: es)

def StateLUT.findAt : ℕ → ℕ → Vec17 → StateLUT → Option ℕ
  | _, _, _, .empty => none
  | _, _, k, .leaf es => (es.find? fun e => e.1 == k).map Prod.snd
  | 0, _, _, .node _ _ _ _ => none
  | d + 1, h, k, .node c0 c1 c2 c3 =>
    match h % 4 with
    | 0 => findAt d (h / 4) k c0
    | 1 => findAt d (h / 4) k c1
    | 2 => findAt d (h / 4) k c2
    | _ => findAt d (h / 4) k c3

def StateLUT.ofArray (states : Array Vec17) : StateLUT :=
  (List.range states.size).foldl (fun acc i =>
    let v := (states.getD i Vec17.zero).stripFar
    StateLUT.insertAt 6 (vec17Key v) v i acc) .empty

def StateLUT.find (lut : StateLUT) (v : Vec17) : Option ℕ :=
  let vs := v.stripFar
  StateLUT.findAt 6 (vec17Key vs) vs lut

/-- Checked full-state lookup: ONLY succeeds if `idx < states.size ∧ states[idx] = c`! -/
def tryState (states : Array Vec17) (lut : StateLUT) (c : Vec17) : Option ℕ :=
  match lut.find c with
  | some idx =>
    if idx < states.size && states.getD idx Vec17.zero == c then some idx else none
  | none => none

theorem tryState_spec (states : Array Vec17) (lut : StateLUT) (c : Vec17) (idx : ℕ)
    (h : tryState states lut c = some idx) :
    ∃ hlt : idx < states.size, states[idx]'hlt = c := by
  unfold tryState at h
  cases hf : lut.find c with
  | none => rw [hf] at h; cases h
  | some i =>
    rw [hf] at h
    dsimp only at h
    split_ifs at h with hc
    · simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      refine ⟨hc.1, ?_⟩
      have hg := hc.2
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc.1, Option.getD_some] at hg
      exact hg

/-- Checked `nFAR`-ignoring membership test for partial-sum `tierPStep`. -/
def hasStripState (lut : StateLUT) (c : Vec17) : Bool :=
  (lut.find c).isSome

/-! ### 4. Universal Candidate Cascade, `tierPStep`, and `tierProj` -/

/-- Ordered list of `nFAR`-preserving `VecLe`-dominating candidates matching `run_all30_witnesses.py`! -/
def tierCandidates (v : Vec17) : List Vec17 :=
  let totC := v.nC41 + v.nC41W + v.nC42
  if v.nMAX == 0 && v.nONP == 0 then
    if v.nADJ > 0 then
      let c1 := v.toMixS1
      let c2 := c1.toOnW
      let c3 := c2.toC41W
      [v, c1, c2, c3, v.collapseTier3]
    else if totC == 0 then
      let cNoW2L := v.toNoW2L
      let cKeepW := v.toKeepW1W
      let cS1W := v.toS1W
      let cMix := v.toMix
      let cMixW1 := v.toMixW1
      let cMixOnW := cMix.toOnW
      let cMixW1OnW := cMixW1.toOnW
      let cMixS1 := v.toMixS1
      let cMixS1OnW := cMixS1.toOnW
      [v, cNoW2L, cKeepW, cS1W, cMix, cMixW1, cMixOnW, cMixW1OnW, cMixS1, cMixS1OnW, v.collapseTier3]
    else
      let cKeepW := v.toKeepW1W
      let cS1 := v.toMixS1
      let cKeepWOnWC4 := (cKeepW.toOnW).toC41W
      let cS1OnW := cS1.toOnW
      let cS1OnWC4 := cS1OnW.toC41W
      [v, cKeepW, cS1, cKeepWOnWC4, cS1OnW, cS1OnWC4, v.collapseTier3]
  else
    [v, v.collapseTier3]

theorem tierCandidates_sound (v : Vec17) :
    ∀ c ∈ tierCandidates v, c.sum = v.sum ∧ VecLe v.toStateVec c.toStateVec := by
  have hT3 := v.collapseTier3_sound
  have hMixS1 := v.toMixS1_sound
  have hKeepW := v.toKeepW1W_sound
  have hNoW2L := v.toNoW2L_sound
  have hS1W := v.toS1W_sound
  have hMix := v.toMix_sound
  have hMixW1 := v.toMixW1_sound
  unfold tierCandidates
  dsimp only
  split_ifs
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, vecLe_refl _⟩
    · exact ⟨hMixS1.1, hMixS1.2.1⟩
    · have h2 := v.toMixS1.toOnW_sound
      exact ⟨h2.1.trans hMixS1.1, vecLe_trans hMixS1.2.1 h2.2.1⟩
    · have h2 := v.toMixS1.toOnW_sound
      have h3 := v.toMixS1.toOnW.toC41W_sound
      exact ⟨h3.1.trans (h2.1.trans hMixS1.1), vecLe_trans hMixS1.2.1 (vecLe_trans h2.2.1 h3.2.1)⟩
    · exact ⟨hT3.1, hT3.2.1⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, vecLe_refl _⟩
    · exact ⟨hNoW2L.1, hNoW2L.2.1⟩
    · exact ⟨hKeepW.1, hKeepW.2.1⟩
    · exact ⟨hS1W.1, hS1W.2.1⟩
    · exact ⟨hMix.1, hMix.2.1⟩
    · exact ⟨hMixW1.1, hMixW1.2.1⟩
    · have h2 := v.toMix.toOnW_sound
      exact ⟨h2.1.trans hMix.1, vecLe_trans hMix.2.1 h2.2.1⟩
    · have h2 := v.toMixW1.toOnW_sound
      exact ⟨h2.1.trans hMixW1.1, vecLe_trans hMixW1.2.1 h2.2.1⟩
    · exact ⟨hMixS1.1, hMixS1.2.1⟩
    · have h2 := v.toMixS1.toOnW_sound
      exact ⟨h2.1.trans hMixS1.1, vecLe_trans hMixS1.2.1 h2.2.1⟩
    · exact ⟨hT3.1, hT3.2.1⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, vecLe_refl _⟩
    · exact ⟨hKeepW.1, hKeepW.2.1⟩
    · exact ⟨hMixS1.1, hMixS1.2.1⟩
    · have h2 := v.toKeepW1W.toOnW_sound
      have h3 := v.toKeepW1W.toOnW.toC41W_sound
      exact ⟨h3.1.trans (h2.1.trans hKeepW.1), vecLe_trans hKeepW.2.1 (vecLe_trans h2.2.1 h3.2.1)⟩
    · have h2 := v.toMixS1.toOnW_sound
      exact ⟨h2.1.trans hMixS1.1, vecLe_trans hMixS1.2.1 h2.2.1⟩
    · have h2 := v.toMixS1.toOnW_sound
      have h3 := v.toMixS1.toOnW.toC41W_sound
      exact ⟨h3.1.trans (h2.1.trans hMixS1.1), vecLe_trans hMixS1.2.1 (vecLe_trans h2.2.1 h3.2.1)⟩
    · exact ⟨hT3.1, hT3.2.1⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨rfl, vecLe_refl _⟩
    · exact ⟨hT3.1, hT3.2.1⟩

/-- Universal `pStep` for partial convolution vectors: picks the first candidate whose non-FAR
    projection is in `lut`, falling back to `v.collapseTier3`. Always preserves `v.sum` and `VecLe`! -/
def tierPStep (lut : StateLUT) (v : Vec17) : Vec17 :=
  match (tierCandidates v).find? (hasStripState lut) with
  | some c => c
  | none => v.collapseTier3

theorem tierPStep_sum (lut : StateLUT) (v : Vec17) :
    (tierPStep lut v).sum = v.sum := by
  unfold tierPStep
  cases hf : (tierCandidates v).find? (hasStripState lut) with
  | none => exact v.collapseTier3_sound.1
  | some c => exact (tierCandidates_sound v c (List.mem_of_find?_eq_some hf)).1

theorem tierPStep_le (lut : StateLUT) (v : Vec17) :
    VecLe v.toStateVec (tierPStep lut v).toStateVec := by
  unfold tierPStep
  cases hf : (tierCandidates v).find? (hasStripState lut) with
  | none => exact v.collapseTier3_sound.2.1
  | some c => exact (tierCandidates_sound v c (List.mem_of_find?_eq_some hf)).2

/-- Check that `states` has `sum = q` for every entry AND stores `Vec17.maxOnP q nu` at index `nu`
    for all `nu ∈ {0, ..., q}` (giving `O(1)` fallback with zero lookup!). -/
def checkStatesHeader (q : ℕ) (states : Array Vec17) : Bool :=
  q + 1 ≤ states.size &&
  states.toList.all (fun v => v.sum == q) &&
  (List.range (q + 1)).all fun nu => states.getD nu Vec17.zero == Vec17.maxOnP q nu

theorem checkStatesHeader_sum {q : ℕ} {states : Array Vec17}
    (h : checkStatesHeader q states = true) :
    ∀ i : Fin states.size, (states[i]).sum = q := by
  unfold checkStatesHeader at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  intro i
  exact h.1.2 (states[i]) (Array.mem_toList_iff.mpr (Array.getElem_mem i.isLt))

private def firstStateIdx (states : Array Vec17) (lut : StateLUT) : List Vec17 → Option ℕ
  | [] => none
  | c :: rest =>
    match tryState states lut c with
    | some idx => some idx
    | none => firstStateIdx states lut rest

private theorem firstStateIdx_spec (states : Array Vec17) (lut : StateLUT) (cs : List Vec17)
    (idx : ℕ) (h : firstStateIdx states lut cs = some idx) :
    ∃ c ∈ cs, ∃ hlt : idx < states.size, states[idx]'hlt = c := by
  induction cs with
  | nil => cases h
  | cons c rest ih =>
    unfold firstStateIdx at h
    cases ht : tryState states lut c with
    | some i =>
      rw [ht] at h; simp only [Option.some.injEq] at h; subst h
      obtain ⟨hlt, heq⟩ := tryState_spec states lut c i ht
      exact ⟨c, List.mem_cons_self, hlt, heq⟩
    | none =>
      rw [ht] at h
      obtain ⟨c', hc', hlt, heq⟩ := ih h
      exact ⟨c', List.mem_cons_of_mem _ hc', hlt, heq⟩

/-- Universal `proj : Vec17 → ℕ` matching `run_all30_witnesses.py` with `O(1)` fallback at index `onAll`! -/
def tierProj (states : Array Vec17) (lut : StateLUT) (v : Vec17) : ℕ :=
  match firstStateIdx states lut (tierCandidates v) with
  | some idx => idx
  | none => v.nON0 + v.nONW + v.nONP + v.nADJ

theorem tierProj_lt {q : ℕ} {states : Array Vec17} (lut : StateLUT)
    (hhdr : checkStatesHeader q states = true)
    (v : Vec17) (hv : v.sum = q) :
    tierProj states lut v < states.size := by
  unfold tierProj
  cases hf : firstStateIdx states lut (tierCandidates v) with
  | some idx =>
    dsimp only
    obtain ⟨_, _, hlt, _⟩ := firstStateIdx_spec states lut _ idx hf
    exact hlt
  | none =>
    dsimp only
    unfold checkStatesHeader at hhdr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
    have hon : v.nON0 + v.nONW + v.nONP + v.nADJ ≤ q := by
      rw [← hv]; simp only [Vec17.sum]; omega
    omega

theorem tierProj_le {q : ℕ} {states : Array Vec17} (lut : StateLUT)
    (hhdr : checkStatesHeader q states = true)
    (v : Vec17) (hv : v.sum = q) :
    VecLe v.toStateVec (states[tierProj states lut v]'(tierProj_lt lut hhdr v hv)).toStateVec := by
  cases hf : firstStateIdx states lut (tierCandidates v) with
  | some idx =>
    obtain ⟨c, hc, hlt, heq⟩ := firstStateIdx_spec states lut _ idx hf
    have hidx : tierProj states lut v = idx := by simp only [tierProj, hf]
    have hget : states[tierProj states lut v]'(tierProj_lt lut hhdr v hv) = c := by
      simpa only [hidx] using heq
    rw [hget]
    exact (tierCandidates_sound v c hc).2
  | none =>
    have hhdr' := hhdr
    unfold checkStatesHeader at hhdr'
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hhdr'
    set onAll := v.nON0 + v.nONW + v.nONP + v.nADJ
    have hon : onAll ≤ q := by
      dsimp only [onAll]; rw [← hv]; simp only [Vec17.sum]; omega
    have hlt : onAll < states.size := by omega
    have hg := hhdr'.2 onAll (List.mem_range.mpr (by omega))
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some] at hg
    have hidx : tierProj states lut v = onAll := by simp only [tierProj, hf, onAll]
    have hget : states[tierProj states lut v]'(tierProj_lt lut hhdr v hv) = Vec17.maxOnP q onAll := by
      simpa only [hidx] using hg
    rw [hget, ← v.collapseFullTier3_eq_maxOnP hv]
    exact v.collapseFullTier3_sound.2

/-! ### 5. One-Shot Per-Load Certification Wrapper -/

/-- One-shot certification wrapper: any per-load witness `(states, yNat, dirCapNat)` satisfying
    `checkStatesHeader`, `dpCheckNat`, and `seamCheckNat` immediately certifies
    `seamDirectExact q ≤ dirCapNat / S_Y` (with ZERO per-load algebraic proofs)! -/
theorem seamDirectExact_le_of_tierWitness
    (S_Y q k_jump : ℕ) (fastPred : Vec17 → Bool)
    (fastSeamPred : ℕ → ℕ → ℕ → ℕ → Bool)
    (states : Array Vec17) (yNat : Array (Array ℕ)) (dirCapNat : ℕ)
    (hhdr : checkStatesHeader q states = true)
    (hdp : dpCheckNat S_Y q k_jump (tierPStep (StateLUT.ofArray states)) fastPred
      states (tierProj states (StateLUT.ofArray states)) yNat = true)
    (hseam : seamCheckNat S_Y q k_jump (tierPStep (StateLUT.ofArray states)) fastSeamPred
      (tierProj states (StateLUT.ofArray states)) (yNat.getD 6 #[]) dirCapNat = true) :
    seamDirectExact q ≤ (dirCapNat : ℚ) / (S_Y : ℚ) := by
  let lut := StateLUT.ofArray states
  have hdp_all := ringMultiVal_le_of_dpCheckNat S_Y q k_jump
    (tierPStep lut) fastPred states (tierProj states lut) yNat
    (tierPStep_sum lut) (tierPStep_le lut) (checkStatesHeader_sum hhdr)
    (tierProj_lt lut hhdr) (tierProj_le lut hhdr) hdp
  have hy6_sz : (yNat.getD 6 #[]).size = states.size := by
    unfold dpCheckNat at hdp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdp
    obtain ⟨⟨⟨⟨_, _⟩, hySize⟩, hrowSizes⟩, _, _⟩ := hdp
    have hy7 : 6 < yNat.size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hy7, Option.getD_some]
    exact hrowSizes (yNat[6]'hy7) (Array.mem_toList_iff.mpr (Array.getElem_mem hy7))
  exact seamDirectExact_le_of_seamCheckNat S_Y q k_jump
    (tierPStep lut) fastSeamPred (tierProj states lut) (yNat.getD 6 #[]) dirCapNat
    (tierPStep_sum lut) (tierPStep_le lut)
    (fun v hv => by rw [hy6_sz]; exact tierProj_lt lut hhdr v hv)
    (fun sts => hdp_all ⟨6, by decide⟩ sts)
    hseam

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanTables
