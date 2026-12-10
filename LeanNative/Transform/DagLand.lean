import LeanNative.Transform.DagEmbed

/-!
# Certified DAG Rewrite Landing (`LeanNative.Transform.DagLand`)

Closes the `LNIR0 → CongruenceDag → LNIR0` loop for the straight-line `i64` fragment of
`LeanNative.Transform.DagEmbed`:

1. `produce` is an **untrusted** producer: hash-consing congruence closure over the embedded DAG
   (`cong`, `add_zero`, `band_idem`, `xor_self`, `xor_cancel`, `trans`, plus the guarded
   `CtxFact` rules `shift_mask_elim` (`x ⊙ ((y & 63) & 63)` ⟶ `x ⊙ (y & 63)`) and `band_lowmask`
   (`y & (2^j - 1)` ⟶ `y` when `dischargeCtx` proves `y < 2^j`; never for `j = 6`)), emitting
   extra nodes, a bounded trace and a target root.
2. `landWith` runs the candidate through `dagRewriteGate` via `CertifiedGate.withAdmission`:
   the trace is checked only when the external admission (the Wave 3 benchmark gate) holds, and
   any rejection returns the original code unchanged.
3. `backMap` is the inverse of `embed`: it re-emits the nodes live from a root as `letLit` /
   `letOp` bindings to fresh variables `base + k`. It accepts only DAGs in the embeddable
   fragment (no `freeze`, shift amounts of the embedded `y & 63` form, var leaves among the
   given inputs) and returns `none` otherwise.
4. `landSubConesWith` applies `landWith` to every maximal straight-line `i64` sub-cone of a body
   (`jp` bodies, `guard` branches, `cases` alternatives, tails after calls / heap code);
   `landDagModule` applies it to every non-skipped declaration of a module, which is what the
   `optimize` driver lands. `proposeSubCones` / `subCones` are the uncertified proposal and the
   sub-cone list FastCheck samples.

Soundness (`backMap_sound`, `backMap_embed_roundtrip`, `landWith_sound`,
`landSubConesWith_sound_prog`, `landDagModule_sound`, `landDagModule_refinesOn`) is proved against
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

/-- `some j` when node `k` is a constant low mask `2^j - 1` with `j ≤ 64`. -/
def lowMaskBits? (dag : Dag) (k : Nat) : Option Nat :=
  match opAt dag k with
  | some (.const c) =>
    let j := Nat.log2 (c.toNat + 1)
    if j ≤ 64 && 2 ^ j == c.toNat + 1 then some j else none
  | _ => none

/-- Algebraic simplification of node `c = op a b` (operands already canonical): the rewritten
node and the step deriving `c ≡ it`. Context facts exist only for embedded nodes (`< base`).
`band_lowmask` and `shift_mask_elim` fire only when `dischargeCtx` proves their guard
structurally. A `& 63` mask is never folded by `band_lowmask`: it may be the shift-amount mask
`embed` emits (`x << (3 & 63)`), and `backMap` only lowers shifts whose amount keeps that form; a
doubly shift-masked amount `(y & 63) & 63` is left to `shift_mask_elim` at its shift, which lowers
back to `x ⊙ (y & 63)`. -/
def simplify (s : ProdState) (c : Nat) (n : DagNode) : ProdState × Option (Nat × DagStep) :=
  match n.op with
  | .add =>
    if (s.nodes[n.rhs]?).map (·.op) == some (.const 0) then (s, some (n.lhs, .add_zero c)) else (s, none)
  | .band =>
    if n.lhs == n.rhs then (s, some (n.lhs, .band_idem c))
    else
      let dag : Dag := ⟨.i64, s.nodes⟩
      match lowMaskBits? dag n.rhs with
      | some j =>
        if j == 6 then (s, none)
        else if dischargeCtx dag (.bitsLt n.lhs (2 ^ j)) then (s, some (n.lhs, .band_lowmask c j))
        else (s, none)
      | none => (s, none)
  | .bxor =>
    if n.lhs == n.rhs && n.lhs < s.base then
      let (s, z) := s.findOrAdd ⟨.const 0, 0, 0⟩
      (s, some (z, .xor_self .eqExact c z))
    else match s.nodes[n.lhs]? with
      | some ⟨.bxor, x, y⟩ =>
        if y == n.rhs && y < s.base then (s, some (x, .xor_cancel .eqExact c)) else (s, none)
      | _ => (s, none)
  | .shl | .lshr =>
    let dag : Dag := ⟨.i64, s.nodes⟩
    match nodeAt dag n.rhs with
    | some ⟨.band, y, k⟩ =>
      if opAt dag k == some (.const ScalarTy.i64.shiftMask64) && (shiftSrc? dag y).isSome &&
          dischargeCtx dag (.shiftLt y) then
        let (s, b) := s.findOrAdd ⟨n.op, n.lhs, y⟩
        (s, some (b, .shift_mask_elim c b))
      else (s, none)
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

/-! ## Sub-cone landing

A declaration whose body is not a straight-line `i64` cone (it has join points, `cases`, guards,
calls, heap code, or non-`i64` parameters) still contains straight-line `i64` tails: the
continuation after the last non-scalar binding, a `cases` alternative, a `guard` branch, a join
point body. `landSubConesWith` lands each maximal embeddable tail through `landWith`. -/

/-- The embedded root is a bare `.var` leaf (the cone just returns an input): nothing to land. -/
def rootIsVar (e : Embedded) : Bool :=
  match e.dag.nodes[e.root]? with
  | some ⟨.var _, _, _⟩ => true
  | _ => false

/-- `landWith` on `c` when it embeds, otherwise the structural recursion `rec`. A cone whose root
is a bare input leaf is returned as is: `landWith` could not lower its cost (`liveCost = 0`). -/
def landOr (producer : Embedded → Candidate) (allowed : Bool) (c : Code) (rec : Unit → LandResult) :
    LandResult :=
  match embed c with
  | some e => if rootIsVar e then ⟨c, true, false, false⟩ else landWith producer allowed c
  | none => rec ()

/-- Rebuild a node around one landed sub-result. -/
def LandResult.wrap (r : LandResult) (f : Code → Code) : LandResult :=
  ⟨f r.code, r.embedded, r.certified, r.landed⟩

/-- Rebuild a node around two landed sub-results. -/
def LandResult.combine (r s : LandResult) (f : Code → Code → Code) : LandResult :=
  ⟨f r.code s.code, r.embedded || s.embedded, r.certified || s.certified, r.landed || s.landed⟩

mutual

/-- Land every maximal straight-line `i64` sub-cone of `c` (the whole of `c` when it embeds). -/
def landSubConesWith (producer : Embedded → Candidate) (allowed : Bool) : Code → LandResult
  | .letLit dst ty lit k =>
    landOr producer allowed (.letLit dst ty lit k) fun _ =>
      (landSubConesWith producer allowed k).wrap (.letLit dst ty lit ·)
  | .letOp dst ty op args k =>
    landOr producer allowed (.letOp dst ty op args k) fun _ =>
      (landSubConesWith producer allowed k).wrap (.letOp dst ty op args ·)
  | .alloc dst tag objs scalars k =>
    (landSubConesWith producer allowed k).wrap (.alloc dst tag objs scalars ·)
  | .reuse dst slot tag objs scalars k =>
    (landSubConesWith producer allowed k).wrap (.reuse dst slot tag objs scalars ·)
  | .rcInc src n k => (landSubConesWith producer allowed k).wrap (.rcInc src n ·)
  | .rcDec src n k => (landSubConesWith producer allowed k).wrap (.rcDec src n ·)
  | .call dst ty fn args k => (landSubConesWith producer allowed k).wrap (.call dst ty fn args ·)
  | .cases scrut alts default? =>
    let t := landSubConesAlts producer allowed alts
    match default? with
    | some d =>
      let r := landSubConesWith producer allowed d
      ⟨.cases scrut t.1 (some r.code), t.2.1 || r.embedded, t.2.2.1 || r.certified, t.2.2.2 || r.landed⟩
    | none => ⟨.cases scrut t.1 none, t.2.1, t.2.2.1, t.2.2.2⟩
  | .jp id params body k =>
    (landSubConesWith producer allowed body).combine (landSubConesWith producer allowed k) (.jp id params)
  | .guard cond fast refFallback =>
    (landSubConesWith producer allowed fast).combine (landSubConesWith producer allowed refFallback)
      (.guard cond)
  | .jmp id args => ⟨.jmp id args, false, false, false⟩
  | .ret x => ⟨.ret x, false, false, false⟩
  | .unreachable => ⟨.unreachable, false, false, false⟩

/-- `landSubConesWith` on every alternative body: the new alternatives and the or-ed
`embedded` / `certified` / `landed` flags. -/
def landSubConesAlts (producer : Embedded → Candidate) (allowed : Bool) :
    List (Alt Code) → List (Alt Code) × Bool × Bool × Bool
  | [] => ([], false, false, false)
  | .ctorAlt tag ob sb body :: rest =>
    let r := landSubConesWith producer allowed body
    let t := landSubConesAlts producer allowed rest
    (.ctorAlt tag ob sb r.code :: t.1, r.embedded || t.2.1, r.certified || t.2.2.1, r.landed || t.2.2.2)
  | .litAlt lit body :: rest =>
    let r := landSubConesWith producer allowed body
    let t := landSubConesAlts producer allowed rest
    (.litAlt lit r.code :: t.1, r.embedded || t.2.1, r.certified || t.2.2.1, r.landed || t.2.2.2)

end

/-- The module with `landSubConesWith` applied to every declaration body not in `skip`: the
transformation the `optimize` driver performs. -/
def landDagModule (producer : Embedded → Candidate) (skip : List String) (allowed : Bool) (m : Module) :
    Module :=
  { m with decls := m.decls.map fun d =>
      if skip.contains d.name then d else { d with body := (landSubConesWith producer allowed d.body).code } }

mutual

/-- `proposeCode` on every maximal straight-line `i64` sub-cone of `c` (uncertified: what the
benchmark measures before `landSubConesWith` may check and land it). -/
def proposeSubCones (producer : Embedded → Candidate) : Code → Code
  | .letLit dst ty lit k =>
    if (embed (.letLit dst ty lit k)).isSome then proposeCode producer (.letLit dst ty lit k)
    else .letLit dst ty lit (proposeSubCones producer k)
  | .letOp dst ty op args k =>
    if (embed (.letOp dst ty op args k)).isSome then proposeCode producer (.letOp dst ty op args k)
    else .letOp dst ty op args (proposeSubCones producer k)
  | .alloc dst tag objs scalars k => .alloc dst tag objs scalars (proposeSubCones producer k)
  | .reuse dst slot tag objs scalars k => .reuse dst slot tag objs scalars (proposeSubCones producer k)
  | .rcInc src n k => .rcInc src n (proposeSubCones producer k)
  | .rcDec src n k => .rcDec src n (proposeSubCones producer k)
  | .call dst ty fn args k => .call dst ty fn args (proposeSubCones producer k)
  | .cases scrut alts default? =>
    match default? with
    | some d => .cases scrut (proposeSubConesAlts producer alts) (some (proposeSubCones producer d))
    | none => .cases scrut (proposeSubConesAlts producer alts) none
  | .jp id params body k => .jp id params (proposeSubCones producer body) (proposeSubCones producer k)
  | .guard cond fast refFallback =>
    .guard cond (proposeSubCones producer fast) (proposeSubCones producer refFallback)
  | .jmp id args => .jmp id args
  | .ret x => .ret x
  | .unreachable => .unreachable

def proposeSubConesAlts (producer : Embedded → Candidate) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .ctorAlt tag ob sb body :: rest =>
    .ctorAlt tag ob sb (proposeSubCones producer body) :: proposeSubConesAlts producer rest
  | .litAlt lit body :: rest => .litAlt lit (proposeSubCones producer body) :: proposeSubConesAlts producer rest

end

mutual

/-- The maximal straight-line `i64` sub-cones of `c` that `landSubConesWith` hands to `landWith`
(the whole of `c` when it embeds). -/
def subCones : Code → List Code
  | .letLit dst ty lit k =>
    if (embed (.letLit dst ty lit k)).isSome then [.letLit dst ty lit k] else subCones k
  | .letOp dst ty op args k =>
    if (embed (.letOp dst ty op args k)).isSome then [.letOp dst ty op args k] else subCones k
  | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => subCones k
  | .cases _ alts default? =>
    match default? with
    | some d => subConesAlts alts ++ subCones d
    | none => subConesAlts alts
  | .jp _ _ body k => subCones body ++ subCones k
  | .guard _ fast refFallback => subCones fast ++ subCones refFallback
  | .jmp .. | .ret _ | .unreachable => []

def subConesAlts : List (Alt Code) → List Code
  | [] => []
  | .ctorAlt _ _ _ body :: rest => subCones body ++ subConesAlts rest
  | .litAlt _ body :: rest => subCones body ++ subConesAlts rest

end

end LeanNative.Transform.DagLand
