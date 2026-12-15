import UpperLayer

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024

variable (h : Block → Answer) (p : Pos) (s : HTFields) (ctr top : Nat)

/-- Reachable prefixes of the actual four verifier layers. -/
inductive Reached (start : Node × Node) : Nat → Node × Node → Prop where
  | base : Reached start 0 start
  | next {i : Nat} {r q : Node × Node} (hi : i < 4) (hr : Reached start i r)
      (he : HT.layerM (M:=Id) h p s ctr top i r = some q) : Reached start (i+1) q

def rootQuery (r : Node × Node) := HT.parent 3 0 0 8 0 r

theorem root_inj {r t : Node × Node} (he : rootQuery r = rootQuery t) : r = t :=
  (parent_fields (by decide : 0 < 128) (by decide) he).2

theorem word_inj {i j : Nat} {r t : Node × Node}
    (he : HT.wordBlock p i j r = HT.wordBlock p i j t) : r = t :=
  Prod.ext (lanes he).1 (lanes he).2.1

theorem peel (pk : BitVec 128) (i : Nat) (is : List Nat) (r : Node × Node)
    (he : HT.levelsM (M:=Id) h pk p s ctr top (i::is) r = true) :
    ∃ q, HT.layerM (M:=Id) h p s ctr top i r = some q ∧
      HT.levelsM (M:=Id) h pk p s ctr top is q = true := by
  rw [HT.levelsM] at he
  simp only [Bind.bind,Pure.pure] at he
  split at he <;> try contradiction
  exact ⟨_,by assumption,he⟩

/-- The first boundary when descending from the root to the FTS.
A changed input pair must be on an actual verifier prefix. Its word
query differs even if the reference counter is set to the verifier's.
The layer has precisely the matching output needed by layer_match. -/
theorem boundary (start : Node × Node) (ref : Nat → Node × Node)
    (he : HT.levelsM (M:=Id) h (HT.rootM (M:=Id) h (ref 4)) p s ctr top [0,1,2,3] start = true)
    (hne : start ≠ ref 0) :
    (∃ r, Reached h p s ctr top start 4 r ∧ rootQuery r ≠ rootQuery (ref 4) ∧
      HT.rootM (M:=Id) h r = HT.rootM (M:=Id) h (ref 4)) ∨
    (∃ i < 4, ∃ r, Reached h p s ctr top start i r ∧ r ≠ ref i ∧
      HT.wordBlock p i ctr r ≠ HT.wordBlock p i ctr (ref i) ∧
      HT.layerM (M:=Id) h p s ctr top i r = some (ref (i+1))) := by
  obtain ⟨a,h0,ha⟩ := peel h p s ctr top _ _ _ _ he
  obtain ⟨b,h1,hb⟩ := peel h p s ctr top _ _ _ _ ha
  obtain ⟨c,h2,hc⟩ := peel h p s ctr top _ _ _ _ hb
  obtain ⟨d,h3,hd⟩ := peel h p s ctr top _ _ _ _ hc
  have r0 : Reached h p s ctr top start 0 start := .base
  have r1 := Reached.next (by decide : 0 < 4) r0 h0
  have r2 := Reached.next (by decide : 1 < 4) r1 h1
  have r3 := Reached.next (by decide : 2 < 4) r2 h2
  have r4 := Reached.next (by decide : 3 < 4) r3 h3
  by_cases hd' : d = ref 4
  · right
    by_cases hc' : c = ref 3
    · by_cases hb' : b = ref 2
      · by_cases ha' : a = ref 1
        · exact ⟨0,by decide,start,r0,hne,fun e => hne (word_inj p e),ha' ▸ h0⟩
        exact ⟨1,by decide,a,r1,ha',fun e => ha' (word_inj p e),hb' ▸ h1⟩
      exact ⟨2,by decide,b,r2,hb',fun e => hb' (word_inj p e),hc' ▸ h2⟩
    exact ⟨3,by decide,c,r3,hc',fun e => hc' (word_inj p e),hd' ▸ h3⟩
  simp only [HT.levelsM,Bind.bind,Pure.pure] at hd
  exact Or.inl ⟨d,r4,fun e => hd' (root_inj e),eq_of_beq hd⟩

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
