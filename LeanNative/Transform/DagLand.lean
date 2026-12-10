import LeanNative.Transform.DagEmbed

/-!
# Certified DAG Rewrite Landing (`LeanNative.Transform.DagLand`)

Closes the `LNIR0 → CongruenceDag → LNIR0` loop for the straight-line `i64` fragment of
`LeanNative.Transform.DagEmbed`:

1. `produce` is an **untrusted** producer: hash-consing congruence closure over the embedded DAG
   (`cong`, `add_zero`, `band_idem`, `xor_self`, `xor_cancel`, `trans`), emitting extra nodes, a
   bounded trace and a target root.
2. `landCodeWith` runs the candidate through `dagRewriteGate` via `CertifiedGate.withAdmission`:
   the trace is checked only when the external admission (the Wave 3 benchmark gate) holds, and
   any rejection returns the original code unchanged.
3. `backMap` is the inverse of `embed`: it re-emits the nodes live from a root as `letLit` /
   `letOp` bindings to fresh variables `base + k`. It accepts only DAGs in the embeddable
   fragment (no `freeze`, shift amounts of the embedded `y & 63` form, var leaves among the
   given inputs) and returns `none` otherwise.

Soundness (`backMap_sound`, `backMap_embed_roundtrip`, `landCodeWith_sound`) is proved against
`OmniEval` in `LeanNative.Proofs.Passes.DagLandProofs`.
-/

namespace LeanNative.Transform.DagLand

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.TargetIR
open LeanNative.Transform
open LeanNative.Transform.CongruenceDag
open LeanNative.Transform.DagEmbed

/-! ## Back-map: `Dag → Code` -/

/-- The `LNIR0` variable holding node `k`: the input itself for a `var x` leaf, `base + k` otherwise. -/
def nodeVar (dag : Dag) (base k : Nat) : Nat :=
  match dag.nodes[k]? with
  | some ⟨.var x, _, _⟩ => x
  | _ => base + k

def isLive (live : Array Bool) (k : Nat) : Bool := live.getD k false

/-- The unmasked amount `y` of a masked shift amount node `m = y & 63` (the form `embed` emits). -/
def shiftSrc? (dag : Dag) (m : Nat) : Option Nat :=
  match nodeAt dag m with
  | some ⟨.band, y, kc⟩ => if opAt dag kc == some (.const ScalarTy.i64.shiftMask64) then some y else none
  | _ => none

def isShift : DagOp → Bool
  | .shl | .lshr => true
  | _ => false

/-- The operand nodes `backNode` reads for node `n`: a shift reads the unmasked amount. -/
def readArgs (dag : Dag) (n : DagNode) : List Nat :=
  if n.op.arity < 1 then []
  else if n.op.arity < 2 then [n.lhs]
  else if isShift n.op then [n.lhs, (shiftSrc? dag n.rhs).getD n.rhs]
  else [n.lhs, n.rhs]

/-- Nodes reachable from `root` through `readArgs` (backward sweep; operands precede users). -/
def liveMask (dag : Dag) (root : Nat) : Array Bool :=
  let init := (Array.replicate dag.nodes.size false).set! root true
  (List.range dag.nodes.size).foldr (init := init) fun k live =>
    match dag.nodes[k]? with
    | some n => if isLive live k then (readArgs dag n).foldl (fun l j => l.set! j true) live else live
    | none => live

/-- The `i64` `PrimOp` of a binary DAG operator (inverse of `embedOp`). -/
def binOp? : DagOp → Option PrimOp
  | .add => some (.add .i64)
  | .sub => some (.sub .i64)
  | .mul => some (.mul .i64)
  | .band => some (.band .i64)
  | .bor => some (.bor .i64)
  | .bxor => some (.bxor .i64)
  | .shl => some (.shl .i64)
  | .lshr => some (.lshr .i64)
  | _ => none

/-- Emit node `k` in front of `tail`, or skip it when it is dead. A masked shift `op x (y & 63)` is
emitted as `op x y`, since `LNIR0` shifts mask their amount themselves. -/
def backNode (dag : Dag) (inputs : List VarId) (base : Nat) (live : Array Bool) (k : Nat)
    (n : DagNode) (tail : Code) : Option Code :=
  if !isLive live k then some tail
  else match n.op with
    | .var x => if x < base && inputs.contains x then some tail else none
    | .const c => some (.letLit (base + k) (.scalar .i64) (.word .i64 c) tail)
    | op =>
      match binOp? op with
      | some pop =>
        let b := if isShift op then shiftSrc? dag n.rhs else some n.rhs
        match b with
        | some b =>
          if n.lhs < k && n.rhs < k && b < k && isLive live n.lhs && isLive live b then
            some (.letOp (base + k) (.scalar .i64) pop [nodeVar dag base n.lhs, nodeVar dag base b] tail)
          else none
        | none => none
      | none => none

/-- Emit the live nodes of `l` (node ids from `k`), then return `root`. -/
def backFrom (dag : Dag) (inputs : List VarId) (base : Nat) (live : Array Bool) (root : Nat) :
    Nat → List DagNode → Option Code
  | _, [] => some (.ret (nodeVar dag base root))
  | k, n :: rest => (backFrom dag inputs base live root (k + 1) rest).bind (backNode dag inputs base live k n)

/-- Inverse of `embed`: straight-line `LNIR0` computing node `root` of `dag`, binding fresh
variables `base + k`; `none` outside the embeddable fragment. -/
def backMap (dag : Dag) (inputs : List VarId) (base root : Nat) : Option Code :=
  let live := liveMask dag root
  if dag.width = .i64 ∧ root < dag.nodes.size ∧ isLive live root = true then
    backFrom dag inputs base live root 0 dag.nodes.toList
  else none

/-! ## Untrusted producer -/

/-- A producer's proposal for the embedded root: extra nodes, a trace, and the target node. -/
structure Candidate where
  extra : Array DagNode := #[]
  steps : List DagStep := []
  tgt : Nat

structure ProdState where
  nodes : Array DagNode
  base : Nat
  rep : Array Nat := #[]
  repFact : Array Nat := #[]
  steps : Array DagStep := #[]

namespace ProdState

/-- Push a step; returns the index of the fact it derives. -/
def push (s : ProdState) (st : DagStep) : ProdState × Nat :=
  ({ s with steps := s.steps.push st }, s.steps.size)

/-- First node structurally equal to `n`, appending it when absent. -/
def findOrAdd (s : ProdState) (n : DagNode) : ProdState × Nat :=
  match s.nodes.findIdx? (· == n) with
  | some j => (s, j)
  | none => ({ s with nodes := s.nodes.push n }, s.nodes.size)

def repOf (s : ProdState) (a : Nat) : Nat × Nat := (s.rep.getD a a, s.repFact.getD a 0)

/-- Algebraic simplification of node `c = op a b` (operands already canonical): the rewritten
node and the step deriving `c ≡ it`. Context facts exist only for embedded nodes (`< base`). -/
def simplify (s : ProdState) (c : Nat) (n : DagNode) : ProdState × Option (Nat × DagStep) :=
  match n.op with
  | .add =>
    if (s.nodes[n.rhs]?).map (·.op) == some (.const 0) then (s, some (n.lhs, .add_zero c)) else (s, none)
  | .band => if n.lhs == n.rhs then (s, some (n.lhs, .band_idem c)) else (s, none)
  | .bxor =>
    if n.lhs == n.rhs && n.lhs < s.base then
      let (s, z) := s.findOrAdd ⟨.const 0, 0, 0⟩
      (s, some (z, .xor_self .eqExact c z))
    else match s.nodes[n.lhs]? with
      | some ⟨.bxor, x, y⟩ =>
        if y == n.rhs && y < s.base then (s, some (x, .xor_cancel .eqExact c)) else (s, none)
      | _ => (s, none)
  | _ => (s, none)

/-- Canonicalize node `k`: hash-cons it over the representatives of its operands, then simplify. -/
def step (s : ProdState) (k : Nat) : ProdState :=
  match s.nodes[k]? with
  | none => s
  | some n =>
    let (a, fa) := s.repOf n.lhs
    let (b, fb) := s.repOf n.rhs
    let canon : DagNode :=
      if n.op.arity ≥ 2 then ⟨n.op, a, b⟩ else if n.op.arity ≥ 1 then ⟨n.op, a, 0⟩ else n
    let (s, c) := s.findOrAdd canon
    let (s, fc) := if c == k then s.push (.refl k) else s.push (.cong .eqExact k c fa fb)
    let (s, r, f) :=
      match s.nodes[c]? with
      | some cn =>
        match s.simplify c cn with
        | (s, some (t, st)) =>
          let (s, fr) := s.push st
          let (s, ft) := s.push (.trans fc fr)
          (s, t, ft)
        | (s, none) => (s, c, fc)
      | none => (s, c, fc)
    { s with rep := s.rep.push r, repFact := s.repFact.push f }

end ProdState

/-- Hash-consing congruence-closure producer over nodes `0 .. root` (untrusted). -/
def produce (e : Embedded) : Candidate :=
  let s0 : ProdState := { nodes := e.dag.nodes, base := e.dag.nodes.size }
  let s := (List.range (e.root + 1)).foldl ProdState.step s0
  { extra := s.nodes.extract e.dag.nodes.size s.nodes.size
    steps := s.steps.toList
    tgt := s.rep.getD e.root e.root }

/-- Witness budget: three steps per processed node. -/
def maxSteps (e : Embedded) : Nat := 3 * (e.root + 1) + 3

/-- Non-leaf nodes live from `root`: the cost model, used only to skip non-improving candidates. -/
def liveCost (dag : Dag) (root : Nat) : Nat :=
  let live := liveMask dag root
  (List.range dag.nodes.size).countP fun k =>
    isLive live k && match dag.nodes[k]? with
      | some ⟨.var _, _, _⟩ => false
      | _ => true

/-- `root` is a node id and every node's operands are topologically earlier node ids, so
`liveMask` / `liveCost` never index out of range on untrusted producer output. -/
def inBounds (dag : Dag) (root : Nat) : Bool :=
  root < dag.nodes.size && (List.range dag.nodes.size).all fun k => (nodeAt dag k).isSome

/-! ## Landing -/

/-- Result of landing one straight-line body. -/
structure LandResult where
  code : Code
  embedded : Bool
  /-- The certificate checked and its target differs from the original root. -/
  certified : Bool
  landed : Bool

/-- Land `producer`'s candidate for `c` when `allowed` holds AND the trace checks AND it lowers
back to `LNIR0` with fewer live nodes; otherwise return `c` unchanged. -/
def landWith (producer : Embedded → Candidate) (allowed : Bool) (c : Code) : LandResult :=
  match embed c with
  | none => ⟨c, false, false, false⟩
  | some e =>
    let cand := producer e
    let tgt := (dagRewriteGate (e.extend cand.extra) e.ctx .eqExact (maxSteps e)).withAdmission
      allowed e.root cand.steps cand.tgt
    if tgt == e.root || liveCost (e.extend cand.extra) tgt ≥ liveCost e.dag e.root then
      ⟨c, true, tgt != e.root, false⟩
    else match backMap (e.extend cand.extra) e.inputs (c.maxVar + 1) tgt with
      | some c' => ⟨c', true, true, true⟩
      | none => ⟨c, true, true, false⟩

/-- The producer's candidate lowered back to `LNIR0` **without** checking its certificate: what
the benchmark measures before the gate decides whether `landWith` may check and land it. -/
def proposeCode (producer : Embedded → Candidate) (c : Code) : Code :=
  match embed c with
  | none => c
  | some e =>
    let cand := producer e
    if !inBounds (e.extend cand.extra) cand.tgt || cand.tgt == e.root ||
        liveCost (e.extend cand.extra) cand.tgt ≥ liveCost e.dag e.root then c
    else (backMap (e.extend cand.extra) e.inputs (c.maxVar + 1) cand.tgt).getD c

def proposeModule (producer : Embedded → Candidate) (m : Module) : Module :=
  { m with decls := m.decls.map fun d => { d with body := proposeCode producer d.body } }

def landCodeWith (producer : Embedded → Candidate) (allowed : Bool) (c : Code) : Code :=
  (landWith producer allowed c).code

/-- Land the default producer's rewrites in every declaration body. -/
def landModule (producer : Embedded → Candidate) (allowed : Bool) (m : Module) : Module :=
  { m with decls := m.decls.map fun d => { d with body := landCodeWith producer allowed d.body } }

end LeanNative.Transform.DagLand
