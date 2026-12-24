/-!
# Track 2 Module 2a: Pure-Kernel Finite Geometry Certificates (`outer_geometry`, `gate_edges`, `depth11_recycle`)

Zero Mathlib/VCVio imports, pure top-level structural `def`s + kernel-primitive `Nat` ops
(`+`, `-`, `*`, `/`, `%`, `^`, `Nat.ble`, `Nat.beq`) verified by `decide +kernel`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2GeomNum

set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

def M : Nat := 2203

def arcDisjoint (s1 l1 s2 l2 : Nat) : Bool :=
  match Nat.ble l1 ((s2 + M - s1) % M) with
  | false => false
  | true => Nat.ble l2 ((s1 + M - s2) % M)

def allDisjointFrom (s l : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (s', l') :: rest =>
    match arcDisjoint s l s' l' with
    | false => false
    | true => allDisjointFrom s l rest

def checkOuterGeomLoop (x : Nat) : Nat → List (Nat × Nat) → Bool
  | 0, _ => true
  | k' + 1, arcs =>
    let idx := 9 - k'
    let w := 2 ^ idx
    let bit := Nat.beq ((x / w) % 2) 1
    let xm := x % w
    let near := match bit with | true => w - 1 - xm | false => xm
    let lo := w - near
    let halfW := w / 2
    let off := match Nat.ble 1 halfW with | true => halfW | false => 1
    let start := lo + off
    let stop := lo + w + 1
    let len := stop - start
    let s := match bit with | true => (M + 2 - stop % M) % M | false => start % M
    match allDisjointFrom s len arcs with
    | false => false
    | true => checkOuterGeomLoop x k' ((s, len) :: arcs)

def checkOuterGeomOne (x : Nat) : Bool :=
  checkOuterGeomLoop x 10 [(0, 2)]

def checkOuterGeomAll : Nat → Bool
  | 0 => true
  | n' + 1 => match checkOuterGeomOne n' with | false => false | true => checkOuterGeomAll n'

theorem outer_geometry_ok : checkOuterGeomAll 1024 = true := by
  decide +kernel

def checkGateEdgesLoop (x : Nat) : Nat → List (Nat × Nat) → Bool
  | 0, _ => true
  | k' + 1, arcs =>
    let idx := 9 - k'
    let w := 2 ^ idx
    let bit := Nat.beq ((x / w) % 2) 1
    let xm := x % w
    let lo := w - xm
    let s := match bit with | true => (M - (w + xm) % M) % M | false => (lo + 1) % M
    match allDisjointFrom s w arcs with
    | false => false
    | true => checkGateEdgesLoop x k' ((s, w) :: arcs)

def checkGateEdgesOne (x : Nat) : Bool :=
  checkGateEdgesLoop x 10 [(0, 2)]

def checkGateEdgesAll : Nat → Bool
  | 0 => true
  | n' + 1 => match checkGateEdgesOne n' with | false => false | true => checkGateEdgesAll n'

theorem gate_edges_ok : checkGateEdgesAll 1024 = true := by
  decide +kernel

def depth11LoopX (span nowLen : Nat) : Nat → Bool
  | 0 => true
  | x' + 1 =>
    let p := (x' + 1101) % M
    let s := (p * span) % M
    match arcDisjoint 1101 nowLen s span with
    | false => false
    | true => depth11LoopX span nowLen x'

def depth11LoopJ (k nowLen : Nat) : Nat → Bool
  | 0 => true
  | j' + 1 =>
    match Nat.beq k 10 && Nat.ble j' 2 with
    | true => depth11LoopJ k nowLen j'
    | false =>
      let span := 2 ^ (k - j')
      let np := 2 ^ j' + 1
      match depth11LoopX span nowLen np with
      | false => false
      | true => depth11LoopJ k nowLen j'

def depth11LoopK : Nat → Bool
  | 0 => true
  | rem' + 1 =>
    let k := 10 - rem'
    let nw := 2 ^ k + 1
    match depth11LoopJ k nw k with
    | false => false
    | true => depth11LoopK rem'

theorem depth11_recycle_ok : depth11LoopK 10 = true := by
  decide +kernel

#print axioms outer_geometry_ok
#print axioms gate_edges_ok
#print axioms depth11_recycle_ok

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2GeomNum
