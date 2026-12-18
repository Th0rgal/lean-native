import LeanNative.Transform.CertifiedGate

/-!
# Checked linear recurrences and 2D wavefronts (`LeanNative.Dataflow.Recurrence`)

An untrusted solver proposes either a companion matrix for an order `L` linear recurrence over a
semiring or an integer skew `U = [[a, b], [c, e]]` for a rectangular dynamic program. The
checkers compare the proposal against the source recurrence and its complete dependency set;
`CertifiedGate.withFallback` keeps the sequential definition whenever a check fails.

Each gate takes the proposal itself as its witness and bounds its list shape against a budget
derived from the source (`recBudget`, `waveBudget`) before any check runs. The size is measured
by `cellsCap`, which stops scanning once the budget is exceeded, so an oversize proposal costs
`O(budget)` list steps to reject.
-/

namespace LeanNative.Dataflow
open Lean.Grind

variable {α : Type}

/-- `f 0 + ⋯ + f (n - 1)`, accumulated left to right (`n` additions). -/
def sumN [Semiring α] (f : Nat → α) : Nat → α
  | 0 => 0
  | n + 1 => sumN f n + f n

def tabulate {β : Type} (n : Nat) (f : Nat → β) : List β := (List.range n).map f

abbrev Mat (α : Type) := List (List α)

/-- List cells of a list of rows: one per row plus one per entry. -/
def cells {β : Type} (m : List (List β)) : Nat := (m.map (·.length + 1)).sum

/-- `(min (cells m) (cap + 1), visits)`, scanning at most `cap` entries of each row and stopping
once the running total exceeds `cap`; `visits` counts the rows and entries read (an operation
count, not a timing). -/
def cellsCapScan {β : Type} : Nat → List (List β) → Nat × Nat
  | _, [] => (0, 0)
  | cap, row :: rest =>
    let k := (row.take cap).length + 1
    if k ≤ cap then let r := cellsCapScan (cap - k) rest; (k + r.1, k + r.2) else (cap + 1, k)

def cellsCap {β : Type} (cap : Nat) (m : List (List β)) : Nat := (cellsCapScan cap m).1

def cellsCapVisits {β : Type} (cap : Nat) (m : List (List β)) : Nat := (cellsCapScan cap m).2

namespace Mat
variable [Semiring α]

def entry (A : Mat α) (i j : Nat) : α := (A.getD i []).getD j 0

def ident (L : Nat) : Mat α := tabulate L fun i => tabulate L fun j => if i = j then 1 else 0

/-- `L × L` product: `L³` multiplications and `L³` additions. -/
def mul (L : Nat) (A B : Mat α) : Mat α :=
  tabulate L fun i => tabulate L fun j => sumN (fun k => A.entry i k * B.entry k j) L

/-- Matrix-vector product: `L²` multiplications and `L²` additions. -/
def apply (L : Nat) (A : Mat α) (v : List α) : List α :=
  tabulate L fun i => sumN (fun k => A.entry i k * v.getD k 0) L

end Mat

/-- Semiring operations performed by one `Mat.mul` of size `L`. -/
def matMulOps (L : Nat) : Nat := 2 * L ^ 3

/-- `C ^ k` by binary powering, paired with the semiring operations it performs. -/
def binPow [Semiring α] (L : Nat) (C : Mat α) : Nat → Mat α × Nat
  | 0 => (Mat.ident L, 0)
  | 1 => (C, 0)
  | k + 2 =>
    let half := binPow L C ((k + 2) / 2)
    let sq := Mat.mul L half.1 half.1
    if (k + 2) % 2 = 0 then (sq, half.2 + matMulOps L)
    else (Mat.mul L C sq, half.2 + 2 * matMulOps L)
termination_by k => k
decreasing_by omega

/-- Source recurrence: `a n = init[n]` for `n < L` and
`a n = coeffs[0] * a (n - 1) + ⋯ + coeffs[L - 1] * a (n - L)` for `n ≥ L`, with `L = coeffs.length`. -/
structure LinRec (α : Type) where
  coeffs : List α
  init : List α
  deriving Repr

namespace LinRec
variable [Semiring α] (r : LinRec α)

def order : Nat := r.coeffs.length

/-- `f` is a solution of the source recurrence (for example a recursive Lean definition). -/
def Satisfies (f : Nat → α) : Prop :=
  (∀ n, n < r.order → f n = r.init.getD n 0) ∧
  ∀ n, r.order ≤ n → f n = sumN (fun j => r.coeffs.getD j 0 * f (n - 1 - j)) r.order

/-- One sequential step on the state `[a (k + L - 1), …, a k]`. -/
def step (s : List α) : List α :=
  sumN (fun j => r.coeffs.getD j 0 * s.getD j 0) r.order :: s.dropLast

/-- Sequential evaluation: `n + 1 - L` window steps, `2 L` operations each. -/
def seqTerm (n : Nat) : α :=
  if n < r.order then r.init.getD n 0 else (Nat.repeat r.step (n + 1 - r.order) r.init.reverse).getD 0 0

def seqOps (n : Nat) : Nat := if n < r.order then 0 else (n + 1 - r.order) * (2 * r.order)

end LinRec

/-- Companion matrix acting on `[a (k + L - 1), …, a k]`. -/
def companion [Semiring α] (c : List α) : Mat α :=
  tabulate c.length fun i => tabulate c.length fun j =>
    if i = 0 then c.getD j 0 else if j + 1 = i then 1 else 0

/-- Untrusted solver output for a linear recurrence. -/
structure RecProposal (α : Type) where
  order : Nat
  matrix : Mat α
  window : List α
  deriving DecidableEq, Repr

inductive RecReject where
  | zeroOrder | orderMismatch | windowMismatch | shapeMismatch | coeffMismatch
  deriving DecidableEq, Repr

section
variable [Semiring α] [DecidableEq α]

/-- The first failed check, or `none` when the proposal is the source companion system. -/
def recReject? (r : LinRec α) (p : RecProposal α) : Option RecReject :=
  if p.order = 0 then some .zeroOrder
  else if p.order ≠ r.order then some .orderMismatch
  else if r.init.length ≠ r.order ∨ p.window ≠ r.init then some .windowMismatch
  else if p.matrix.length ≠ p.order ∨ p.matrix.any (·.length != p.order) then some .shapeMismatch
  else if p.matrix ≠ companion r.coeffs then some .coeffMismatch
  else none

def checkRec (r : LinRec α) (p : RecProposal α) : Bool := (recReject? r p).isNone

end

def solveRec [Semiring α] (r : LinRec α) : RecProposal α := ⟨r.order, companion r.coeffs, r.init⟩

/-- Term `n` with its semiring operation count: the window for `n < L`, otherwise
`C ^ (n + 1 - L)` applied to the reversed window. -/
def RecProposal.termOps [Semiring α] (p : RecProposal α) (n : Nat) : α × Nat :=
  if n < p.order then (p.window.getD n 0, 0) else
    let P := binPow p.order p.matrix (n + 1 - p.order)
    ((Mat.apply p.order P.1 p.window.reverse).getD 0 0, P.2 + 2 * p.order ^ 2)

def RecProposal.term [Semiring α] (p : RecProposal α) (n : Nat) : α := (p.termOps n).1

section
variable [Semiring α] [DecidableEq α]

/-- Witness budget: the window and `L` matrix rows of `L` entries, `(L + 1) ^ 2` list cells. -/
def recBudget (r : LinRec α) : Nat := (r.order + 1) ^ 2

/-- Capped list cells of the window and the matrix rows. -/
def recWitnessSize (cap : Nat) (p : RecProposal α) : Nat := cellsCap cap (p.window :: p.matrix)

/-- The proposal is its own witness: its shape is bounded by `recBudget r` before `checkRec` runs,
and the candidate must be that witness. -/
def recGate (r : LinRec α) :
    Transform.CertifiedGate (Option (RecProposal α)) (Option (RecProposal α)) :=
  ⟨recBudget r, fun w => w.elim 0 (recWitnessSize (recBudget r)),
   fun _ w cand => cand == w && cand.all (checkRec r)⟩

def checkedRec (r : LinRec α) (cand : Option (RecProposal α)) : Option (RecProposal α) :=
  (recGate r).withFallback none cand cand

end

def execRec [Semiring α] (r : LinRec α) : Option (RecProposal α) → Nat → α
  | none => r.seqTerm
  | some p => p.term

/-- Rectangular dynamic program: cell `(i, j)` reads `(i - di, j - dj)` for each `(di, dj)` in
`deps` that stays in the grid, and `boundary` otherwise. -/
structure GridDP (α : Type) where
  rows : Nat
  cols : Nat
  deps : List (Nat × Nat)
  boundary : α
  cell : Nat → Nat → List α → α

namespace GridDP
variable (g : GridDP α)

/-- Inputs of cell `(i, j)` read from table `t`. -/
def inputs (t : Nat → Nat → α) (i j : Nat) : List α :=
  g.deps.map fun d => if 0 < d.1 + d.2 ∧ d.1 ≤ i ∧ d.2 ≤ j then t (i - d.1) (j - d.2) else g.boundary

/-- The sequential source definition. -/
def val (i j : Nat) : α :=
  g.cell i j (g.deps.map fun d =>
    if _h : 0 < d.1 + d.2 ∧ d.1 ≤ i ∧ d.2 ≤ j then val (i - d.1) (j - d.2) else g.boundary)
termination_by i + j
decreasing_by omega

/-- Read a table of computed cells, most recent wave first. -/
def look (t : List ((Nat × Nat) × α)) (i j : Nat) : α :=
  ((t.find? (·.1 == (i, j))).map (·.2)).getD g.boundary

/-- Compute every cell of one wave from the table of the earlier waves. -/
def waveStep (cells : List (Nat × Nat)) (t : List ((Nat × Nat) × α)) : List ((Nat × Nat) × α) :=
  cells.map (fun c => (c, g.cell c.1 c.2 (g.inputs (g.look t) c.1 c.2))) ++ t

end GridDP

/-- Untrusted skew `[[a, b], [c, e]]`: row `[a, b]` is the wavefront time, row `[c, e]` the
position within a wave. `deps` lists the dependences the solver scheduled. -/
structure WaveProposal where
  skew : List (List Int)
  deps : List (Nat × Nat)
  deriving DecidableEq, Repr

inductive WaveReject where
  | shape | notUnimodular | missingDep (d : Nat × Nat)
  | backward (d : Nat × Nat) | sameWave (d : Nat × Nat)
  deriving DecidableEq, Repr

/-- `[lo, hi]` over the integers. -/
def intRange (lo hi : Int) : List Int := (List.range (hi + 1 - lo).toNat).map fun k : Nat => lo + k

/-- Bounds of `c * x` over `0 ≤ x ≤ n`. -/
def linSpan (c : Int) (n : Nat) : Int × Int := (min 0 (c * n), max 0 (c * n))

namespace WaveProposal
variable (p : WaveProposal)

def entry (i j : Nat) : Int := (p.skew.getD i []).getD j 0
def det : Int := p.entry 0 0 * p.entry 1 1 - p.entry 0 1 * p.entry 1 0
def time (i j : Int) : Int := p.entry 0 0 * i + p.entry 0 1 * j
def pos (i j : Int) : Int := p.entry 1 0 * i + p.entry 1 1 * j

/-- The first failed check: shape `2 × 2`, `det = ±1`, every source dependence scheduled, and
every scheduled dependence advancing strictly in time. -/
def reject? (deps : List (Nat × Nat)) : Option WaveReject :=
  if p.skew.length ≠ 2 ∨ p.skew.any (·.length != 2) then some .shape
  else if p.det ≠ 1 ∧ p.det ≠ -1 then some .notUnimodular
  else match deps.find? (!p.deps.contains ·) with
  | some d => some (.missingDep d)
  | none => match p.deps.find? (fun d => p.time d.1 d.2 ≤ 0) with
    | some d => some (if p.time d.1 d.2 < 0 then .backward d else .sameWave d)
    | none => none

def span (c e : Int) (rows cols : Nat) : Int × Int :=
  ((linSpan c (rows - 1)).1 + (linSpan e (cols - 1)).1,
   (linSpan c (rows - 1)).2 + (linSpan e (cols - 1)).2)

/-- Grid cells of wave `t`, recovered through the integral inverse `det • [[e, -b], [-c, a]]`. -/
def waveCells (rows cols : Nat) (t : Int) : List (Nat × Nat) :=
  let s := span (p.entry 1 0) (p.entry 1 1) rows cols
  (intRange s.1 s.2).filterMap fun q =>
    let i := p.det * (p.entry 1 1 * t - p.entry 0 1 * q)
    let j := p.det * (p.entry 0 0 * q - p.entry 1 0 * t)
    if 0 ≤ i ∧ i < rows ∧ 0 ≤ j ∧ j < cols then some (i.toNat, j.toNat) else none

def times (rows cols : Nat) : List Int :=
  let s := span (p.entry 0 0) (p.entry 0 1) rows cols
  intRange s.1 s.2

/-- Wavefront execution: waves in increasing time, each computed from the previous table. -/
def run (g : GridDP α) : Nat → Nat → α :=
  g.look <| (p.times g.rows g.cols).foldl (fun t w => g.waveStep (p.waveCells g.rows g.cols w) t) []

/-- `(waves, cells computed, position probes)` performed by `run`. -/
def runOps (rows cols : Nat) : Nat × Nat × Nat :=
  let ts := p.times rows cols
  let s := span (p.entry 1 0) (p.entry 1 1) rows cols
  (ts.length, (ts.map fun t => (p.waveCells rows cols t).length).sum,
   ts.length * (intRange s.1 s.2).length)

end WaveProposal

def checkWave (g : GridDP α) (p : WaveProposal) : Bool := (p.reject? g.deps).isNone

/-- Witness budget: the `2 × 2` skew (6 list cells) and at most as many scheduled dependences as
the source has. -/
def waveBudget (g : GridDP α) : Nat := 6 + g.deps.length

/-- Capped list cells of the skew plus the capped length of the scheduled dependences. -/
def waveWitnessSize (cap : Nat) (p : WaveProposal) : Nat :=
  cellsCap cap p.skew + (p.deps.take (cap + 1)).length

/-- The proposal is its own witness: its shape is bounded by `waveBudget g` before `checkWave`
runs, and the candidate must be that witness. -/
def waveGate (g : GridDP α) : Transform.CertifiedGate (Option WaveProposal) (Option WaveProposal) :=
  ⟨waveBudget g, fun w => w.elim 0 (waveWitnessSize (waveBudget g)),
   fun _ w cand => cand == w && cand.all (checkWave g)⟩

def checkedWave (g : GridDP α) (cand : Option WaveProposal) : Option WaveProposal :=
  (waveGate g).withFallback none cand cand

def execWave (g : GridDP α) : Option WaveProposal → Nat → Nat → α
  | none => g.val
  | some p => p.run g

/-- Untrusted anti-diagonal solver: time `i + j`, position `j`. -/
def solveAntiDiagonal (g : GridDP α) : WaveProposal := ⟨[[1, 1], [0, 1]], g.deps⟩

end LeanNative.Dataflow
