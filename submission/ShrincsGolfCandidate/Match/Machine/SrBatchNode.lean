import ShrincsGolfCandidate.Match.Machine.SrBatchPairs
import ShrincsGolfCandidate.Match.Machine.SrBatchFull

/-!
# Tree search, second phase at one node: the two statements for the walk over the tree (`SrWalk`)

* `TipStmt`: `m2_tip` (122) to `m2_next` (304) at a nonce node. `JoinStmt`: `m2_join` (137) to `m2_next` at a join below the root, after both children.
* `ListsStmt` (`mnum`, SrUse): `m2_lists` (271) to `m2_next`, for both kinds of nodes. I have not begun it, nor `TipStmt`. Ready to use: the blocks `u122` to `u136` and `u273` to
  `u303` in SrBatchUBlk, and the loops `fillES`, `ztS` in SrBatchLoop. `LinkSpecB` is in SrBatchNeed.
* `MoreStmt` (`pkek`, SrMore): `m2_join` (137) to `m2_full` (168). Proved there as `MoreStmtB`, with `st < 2 ^ 64`. Blocks `u137` to `u167` are in SrBatchUBlk; the steps of `MoreI` in SrBatch.
* The walk does the rest: `m2_down` (118 to 121) and `m2_next` (304 to 311).

**What `batchP` at a node needs besides `LazyAt` and `Even`** (so `BatchTop` in SrTop needs it too):
* `MarkZ`: `MS_MARK` is 0. `ms_search` does not clear it; every part leaves it 0, so it must be 0 before the search.
* `Lim`: a child list below depth 1 has room in `MS_HL` and `MS_MARK` (4,096), a complete list in `MS_HN` and `MS_ES`.
* `Pd` (SrBatchPairs): different index pairs. `top_pd` proves it for the result of the first phase.
* Cycles for clearing the usable buckets of node `i`: `3 * zW T i`. They depend on the match bits of `i` with its sibling, so a bound `W t` by the subtree alone is not enough.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.Specs

/-! ### Predicates -/

/-- `MS_MARK` is clear. -/
def MarkZ (s : MachineState) : Prop := Wds s aMK 4096 fun _ => 0

/-- Limits of the work arrays. -/
structure Lim (T : Tab) : Prop where
  kid : ∀ i, T.Nd i → 4 ≤ i → T.room i ≤ 4096
  cap : ∀ i, T.Nd i → i < T.tip0 → T.cap i ≤ 8704

/-- Usable entries (the same as `UseAt` in SrTop). -/
def UseB (T : Tab) (s : MachineState) (i : Nat) (es : List PEnt) (us : List Nat) : Prop :=
  if i % 2 = 0 then Bkt 48 s (T.ub i) (T.eb i) us else Bkts 48 s (T.ub i) (T.eb i) (T.bt i) es us

/-- The same as `ChgW` in SrTop: only scratch memory, the work arrays and the nodes in `S` changed. -/
def ChgB (T : Tab) (S : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ (0x118000 ≤ a ∧ a < 0x190000) → (∀ j, 1 ≤ j → j < 2 * T.tip0 → S j → ¬ Own T j a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

/-- The same as `Wr` in SrTop. -/
abbrev WrB (T : Tab) : List (Nat × Nat) := [(0x1000, 0x1060), (0x110000, srTabHi), (T.F + 112, T.F + 144)]

/-- Node `i` after its second phase: entries `es`, complete list of length `nF`, usable entries `us`; the parent has read `rd` entries. The lazy buckets are gone at nodes 2 and 3,
which have one table for both kinds. -/
structure NodeD (T : Tab) (s : MachineState) (i rd : Nat) (es : List PEnt) (nF : Nat) (us : List Nat) : Prop where
  cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length
  full : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF
  room : es.length ≤ T.room i
  rdl : rd ≤ nF
  le : nF ≤ es.length
  ents : EntsAt s (T.eb i) es
  lt : ∀ j ∈ us, j < es.length
  nodup : us.Nodup
  use : UseB T s i es us
  nx : 4 ≤ i → ∀ j < es.length, rd ≤ j → fld 32 s (T.eb i) j = 0
  bk : 4 ≤ i → Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)

/-- `NodeL` without the `us` fields. -/
structure NodeK (T : Tab) (s : MachineState) (i rd : Nat) (es : List PEnt) : Prop where
  cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length
  room : es.length ≤ T.room i
  le : rd ≤ es.length
  ents : EntsAt s (T.eb i) es
  nx : ∀ j < es.length, rd ≤ j → fld 32 s (T.eb i) j = 0
  bk : Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)

/-- After the second phase at `i`. `S`: nodes whose memory changed. -/
structure PostB (T : Tab) (b : Word) (i : Nat) (S : Nat → Prop) (s u : MachineState) (rd : Nat) (es : List PEnt) (nF : Nat) (us : List Nat) : Prop where
  env : Env T u
  regs : RegsPreserved allClob s u
  mem : MemEqOutside (WrB T) s u
  chg : ChgB T S s u
  pc : u.pc = ad b 282
  at_ : AtN T u i
  mark : MarkZ u
  node : NodeD T u i rd es nF us

/-! ### Own cycles -/

/-- For every entry made (hash and control). -/
abbrev cEnt : Nat := 130
/-- For every half-step (read and link, or only count). -/
abbrev cHlf : Nat := 110
/-- Buckets to clear. -/
def zW (T : Tab) (i : Nat) : Nat := if i % 2 = 0 then 1 else 2 ^ T.bt i
/-- `m2_lists` to `m2_next` with `m` entries and `u` used ones, without `3 * zW`. -/
def tailC (m u : Nat) : Nat := Nat.clog 2 m * (16 * m + 21) + 36 * m + 50 * u + 60
def wTip (R : Nat) : Nat := 4 * R + tailC R R + 20
/-- `n`: limit of the node; `a`: limit of both children. -/
def wJoin (n a : Nat) : Nat := 140 * a + 110 * n + tailC (2 * n) n + 120

/-! ### The statements -/

/-- **`m2_lists` to `m2_next`**: `MS_ES` holds the used entries `out`; those without a twin go to the usable buckets. -/
def ListsStmt (image : Image) (b : Word) : Prop :=
  ∀ (T : Tab) (i rd nF : Nat) (es : List PEnt) (out : List Nat) (s : MachineState), TabOK T → Lim T → Env T s → T.Nd i → s.pc = ad b 251 → AtS T s i es.length → MarkZ s →
    NodeL T s i rd es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF → rd ≤ nF → nF ≤ es.length →
    s.getReg .x26 = BitVec.ofNat 64 out.length → Arr s aES out → out.Nodup → (∀ j ∈ out, j < es.length) → es.length ≤ 17408 → out.length ≤ 8704 →
    ∃ t, Run image s t (tailC es.length out.length + 3 * zW T i) ∧ PostB T b i (fun j => j = i) s t rd es nF (loneP es out)

/-- Ranges that `m2_more` writes. -/
abbrev MR (T : Tab) (i : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (T.F + 112, T.F + 144), (Tab.sa i, Tab.sa i + 32), (T.eb i, T.eb i + 24 * T.room i), (T.eb (2 * i), T.eb (2 * i) + 24 * T.room (2 * i)),
    (T.lb (2 * i), T.lb (2 * i) + 8 * 2 ^ T.bt (2 * i)), (T.eb (2 * i + 1), T.eb (2 * i + 1) + 24 * T.room (2 * i + 1)), (T.lb (2 * i + 1), T.lb (2 * i + 1) + 8 * 2 ^ T.bt (2 * i + 1))]

/-- Not used, and false for `st ≥ 2 ^ 64`: `MoreStmtB` (SrMore) has the bound. **`m2_join` to `m2_full`**: the complete list `F` of node `i`. The children keep their values, indices and `us` fields. -/
def MoreStmt (image : Image) (b : Word) : Prop :=
  ∀ (T : Tab) (c : Ctx) (i k x rd : Nat) (l r : PSt) (nl nr : Nat) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState),
    TabOK T → Env T s → T.Nd i → i < T.tip0 → IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.pc = ad b 133 → AtN T s i →
    NodeL T s i rd es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st q → MoreI (T.cap i) nl nr es st q →
    s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) = BitVec.ofNat 64 nl → s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) = BitVec.ofNat 64 nr → nl ≤ l.es.length → nr ≤ r.es.length →
    NodeK T s (2 * i) (min ((st + 1) / 2) nl) l.es → NodeK T s (2 * i + 1) (min (st / 2) nr) r.es →
    Amt image s (moreP c (T.bt (2 * i)) (T.cap i) k x l r (l.es.take nl) (r.es.take nr) (T.cap i + nl + nr) es st q) (cEnt * (T.cap i - es.length) + cHlf * (nl + nr - st) + 20) fun u F _ m =>
      u.pc = ad b 164 ∧ Env T u ∧ RegsPreserved allClob s u ∧ MemEqOutside (MR T i) s u ∧ AtS T u i F.length ∧ NodeL T u i rd F ∧ (∃ st' q', MoreI (T.cap i) nl nr F st' q') ∧
      F.length = es.length + m ∧ EntsAt u (T.eb (2 * i)) l.es ∧ SameF 48 s u (T.eb (2 * i)) l.es.length ∧ EntsAt u (T.eb (2 * i + 1)) r.es ∧ SameF 48 s u (T.eb (2 * i + 1)) r.es.length

/-- The calls at a join after both children: the rest of `batchP`. -/
def nodeP (c : Ctx) (b n k x : Nat) (l r : PSt) (nl nr : Nat) (ul ur : List Nat) (es : List PEnt) (s : Nat) (q : List (Nat × Nat)) : OracleComp HashSpec (List PEnt × Nat × List Nat) := do
  let F ← moreP c b n k x l r (l.es.take nl) (r.es.take nr) (n + nl + nr) es s q
  let (es', out) ← useP c k x l r F ((pairsP b l r ul ur).take n) F []
  pure (es', F.length, loneP es' out)

theorem batchP_join (c : Ctx) (b n k x s : Nat) (tl tr : Tr) (es : List PEnt) (l r : PSt) (q : List (Nat × Nat)) : batchP c (.join b n tl tr) k x (.join es l r s q) =
    (batchP c tl (k - 1) (2 * x) l >>= fun L => batchP c tr (k - 1) (2 * x + 1) r >>= fun R =>
      nodeP c b n k x L.1 R.1 L.2.1 R.2.1 L.2.2 R.2.2 es s q >>= fun y => pure (.join y.1 L.1 R.1 s q, y.2.1, y.2.2)) := by
  rw [batchP]; simp only [nodeP, bind_assoc, pure_bind]

/-- **A nonce node.** -/
def TipStmt (image : Image) (b : Word) : Prop :=
  ∀ (T : Tab) (c : Ctx) (i k x : Nat) (es : List PEnt) (s : MachineState), TabOK T → Lim T → Env T s → T.Nd i → Fits T c (.tip T.R) i k x → s.pc = ad b 118 → AtN T s i → MarkZ s →
    NodeL T s i es.length es → es.length ≤ T.R →
    Amt image s (tipsP c k x (T.R - es.length) es) (cEnt * (T.R - es.length) + wTip T.R + 3 * zW T i) fun u es' _ m =>
      m = T.R - es.length ∧ es'.length = T.R ∧ PostB T b i (fun j => j = i) s u es.length es' T.R (loneP es' (List.range es'.length))

/-- **A join below the root**, when both children are done. `a`: limit of the children. The last line is for the parent: `m` calls, one for each new entry. -/
def JoinStmt (image : Image) (b : Word) : Prop :=
  ∀ (T : Tab) (c : Ctx) (i k x a : Nat) (l r : PSt) (nl nr : Nat) (ul ur : List Nat) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState),
    TabOK T → Lim T → Env T s → T.Nd i → i < T.tip0 → IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.pc = ad b 133 → AtN T s i → MarkZ s →
    NodeL T s i es.length es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st q → MoreI (T.cap i) nl nr es st q →
    NodeD T s (2 * i) (min ((st + 1) / 2) nl) l.es nl ul → NodeD T s (2 * i + 1) (min (st / 2) nr) r.es nr ur →
    nl ≤ a → nr ≤ a → l.es.length ≤ 2 * a → ul.length ≤ a → st < 2 ^ 64 →
    Amt image s (nodeP c (T.bt (2 * i)) (T.cap i) k x l r nl nr ul ur es st q)
      (cEnt * (2 * T.cap i - es.length) + cHlf * (nl + nr - st) + wJoin (T.cap i) a + 3 * zW T i) fun u y _ m =>
      PostB T b i (fun j => j = i ∨ j = 2 * i ∨ j = 2 * i + 1) s u es.length y.1 y.2.1 y.2.2 ∧ EntsAt u (T.eb (2 * i)) l.es ∧ EntsAt u (T.eb (2 * i + 1)) r.es ∧
      es.length ≤ y.2.1 ∧ y.2.1 ≤ T.cap i ∧ y.2.2.length ≤ T.cap i ∧ y.1.length = es.length + m ∧ y.1.length ≤ 2 * T.cap i

end ShrincsGolfCandidate.S2769.Machine.Sr
