import LeanNative.Backend.VeIRValidator
import LeanNative.Transform.CertifiedGate

/-!
# Two-Polarity E-Graph DAG Congruence Checker (`LeanNative.Transform.CongruenceDag`)

Hash-consed, topologically ordered (`arg < nodeId`) expression DAGs over poison-aware
`VeIRWord`s, plus an `O(|E|)` checker for e-graph rewrite traces under Alive2's two
polarities: `eqExact` (`src = tgt`) and `refines` (`src = .poison ∨ tgt = src`).

A trace is a list of `DagStep`s. Each step derives one `Fact` `(pol, lhs, rhs)` from earlier
facts, from the DAG structure, and from assumed contextual `CtxFact`s. `.symm` is only accepted
at `.eqExact`. `.cong` at `.refines` is only accepted through poison-monotone operators, so it is
rejected under `freeze`; `.cong` of two distinct `freeze` nodes additionally needs `nonPoison` of
the operand, since each `freeze` may independently choose a value for poison. Soundness is proved in `LeanNative.Proofs.Passes.CongruenceDagProofs`.
-/

namespace LeanNative.Transform.CongruenceDag

open LeanNative.Backend.TargetIR
open LeanNative.Backend.VeIRValidator

/-- `src` refines `tgt` iff `src` is poison or both are equal. -/
def wordRefines (src tgt : VeIRWord) : Prop :=
  src = .poison ∨ tgt = src

inductive Polarity where
  | eqExact
  | refines
  deriving DecidableEq, Repr

/-- Polarity of a composite step: exact only if both parts are exact. -/
def Polarity.join : Polarity → Polarity → Polarity
  | .eqExact, q => q
  | .refines, _ => .refines

def Polarity.le (p q : Polarity) : Bool := p.join q == q

def polarityRel : Polarity → VeIRWord → VeIRWord → Prop
  | .eqExact, src, tgt => src = tgt
  | .refines, src, tgt => wordRefines src tgt

/-- Node operators. `var`/`const` are leaves, `freeze` is unary, the rest are binary. `shl` and
`lshr` are LLVM shifts (poison on overshift); `LeanNative.Transform.DagEmbed` encodes LNIR0's
masked shifts as `shl x (y & (width - 1))`. -/
inductive DagOp where
  | var (i : Nat)
  | const (c : BitVec 64)
  | add
  | band
  | bxor
  | shl
  | freeze
  | mul
  | sub
  | bor
  | lshr
  deriving DecidableEq, Repr

def DagOp.arity : DagOp → Nat
  | .var _ | .const _ => 0
  | .freeze => 1
  | .add | .band | .bxor | .shl | .mul | .sub | .bor | .lshr => 2

/-- Poison in an operand yields poison in the result. False for `freeze` (`poison ↦ 0`). -/
def DagOp.isPoisonMonotone : DagOp → Bool
  | .freeze => false
  | .var _ | .const _ | .add | .band | .bxor | .shl | .mul | .sub | .bor | .lshr => true

structure DagNode where
  op : DagOp
  lhs : Nat := 0
  rhs : Nat := 0
  deriving DecidableEq, Repr

/-- Hash-consed nodes at one bit width; node `k`'s operands must have ids `< k`. -/
structure Dag where
  width : IntWidth
  nodes : Array DagNode

def evalBin (w : IntWidth) (f : BitVec 64 → BitVec 64 → BitVec 64) : VeIRWord → VeIRWord → VeIRWord
  | .bits _ a, .bits _ b => .bits w (clampWidth w (f a b))
  | _, _ => .poison

/-- LLVM `shl`: poison when the clamped shift amount reaches the width. -/
def evalShl (w : IntWidth) : VeIRWord → VeIRWord → VeIRWord
  | .bits _ a, .bits _ b =>
    if (clampWidth w b).ult (widthBound64 w) then .bits w (clampWidth w (a <<< clampWidth w b))
    else .poison
  | _, _ => .poison

/-- LLVM `lshr`: poison when the clamped shift amount reaches the width, like `evalShl`. -/
def evalLshr (w : IntWidth) : VeIRWord → VeIRWord → VeIRWord
  | .bits _ a, .bits _ b =>
    if (clampWidth w b).ult (widthBound64 w) then .bits w (clampWidth w (clampWidth w a >>> clampWidth w b))
    else .poison
  | _, _ => .poison

/-- LLVM `freeze` (choosing `0`): `.poison ↦ .bits w 0`, defined words unchanged. -/
def evalFreeze (w : IntWidth) : VeIRWord → VeIRWord
  | .poison => .bits w 0
  | .bits w' b => .bits w' b

def evalOp (env : Nat → VeIRWord) (w : IntWidth) : DagOp → VeIRWord → VeIRWord → VeIRWord
  | .var i, _, _ => evalBin w (fun a _ => a) (env i) (.bits w 0)
  | .const c, _, _ => .bits w (clampWidth w c)
  | .add, x, y => evalBin w (· + ·) x y
  | .band, x, y => evalBin w (· &&& ·) x y
  | .bxor, x, y => evalBin w (· ^^^ ·) x y
  | .shl, x, y => evalShl w x y
  | .freeze, x, _ => evalFreeze w x
  | .mul, x, y => evalBin w (· * ·) x y
  | .sub, x, y => evalBin w (· - ·) x y
  | .bor, x, y => evalBin w (· ||| ·) x y
  | .lshr, x, y => evalLshr w x y

/-- Evaluate nodes `k, k+1, …` in order, each reading earlier values from `vals`. -/
def evalFrom (env : Nat → VeIRWord) (w : IntWidth) (vals : Nat → VeIRWord) (k : Nat) :
    List DagNode → Nat → VeIRWord
  | [] => vals
  | n :: rest =>
    let v := evalOp env w n.op (vals n.lhs) (vals n.rhs)
    evalFrom env w (fun i => if i = k then v else vals i) (k + 1) rest

/-- Value of node `id` (`.poison` for out-of-range ids). -/
def evalDag (env : Nat → VeIRWord) (dag : Dag) : Nat → VeIRWord :=
  evalFrom env dag.width (fun _ => .poison) 0 dag.nodes.toList

/-- Node `a`, provided its operands are topologically earlier (`arg < a`). -/
def nodeAt (dag : Dag) (a : Nat) : Option DagNode :=
  dag.nodes[a]?.filter fun n => (n.op.arity < 1 || n.lhs < a) && (n.op.arity < 2 || n.rhs < a)

def opAt (dag : Dag) (a : Nat) : Option DagOp := (nodeAt dag a).map (·.op)

/-- Contextual assumptions discharged by the caller on the concrete environment. -/
inductive CtxFact where
  | nonPoison (nodeId : Nat)
  deriving DecidableEq, Repr

def CtxFact.Holds (env : Nat → VeIRWord) (dag : Dag) : CtxFact → Prop
  | .nonPoison n => evalDag env dag n ≠ .poison

/-- Derived judgment `polarityRel pol (evalDag lhs) (evalDag rhs)`. -/
structure Fact where
  pol : Polarity
  lhs : Nat
  rhs : Nat
  deriving DecidableEq, Repr

inductive DagStep where
  | refl (a : Nat)
  | symm (i : Nat)
  | trans (i j : Nat)
  /-- Nodes `a`, `b` share an operator; facts `i`, `j` relate their operands at `≤ p`. Two
  distinct `freeze`s may pick different values for a poison operand, so merging them needs
  `nonPoison` of the operand. -/
  | cong (p : Polarity) (a b i j : Nat)
  /-- `a = x + 0` ⟶ `x`. -/
  | add_zero (a : Nat)
  /-- `a = x ^ x` ⟶ `b = 0`; exact only under `nonPoison x`. -/
  | xor_self (p : Polarity) (a b : Nat)
  /-- `a = x & x` ⟶ `x`. -/
  | band_idem (a : Nat)
  /-- `a = freeze (x << (y & k))` ⟶ the `shl`, when `k < width` and `x`, `y` are non-poison. -/
  | shl_masked_nonPoison (a : Nat)
  /-- `a = freeze x` ⟶ `x` under `nonPoison x`. -/
  | freeze_nonPoison (a : Nat)

def factAt (facts : Array Fact) (i a b : Nat) (p : Polarity) : Bool :=
  match facts[i]? with
  | some f => f.lhs == a && f.rhs == b && f.pol.le p
  | none => false

/-- Check one step against earlier `facts` in `O(1)` lookups; `none` rejects it. -/
def checkDagStep (dag : Dag) (ctx : List CtxFact) (facts : Array Fact) : DagStep → Option Fact
  | .refl a => some ⟨.eqExact, a, a⟩
  | .symm i => do
    let some ⟨.eqExact, a, b⟩ := facts[i]? | none
    some ⟨.eqExact, b, a⟩
  | .trans i j => do
    let some f := facts[i]? | none
    let some g := facts[j]? | none
    if f.rhs = g.lhs then some ⟨f.pol.join g.pol, f.lhs, g.rhs⟩ else none
  | .cong p a b i j => do
    let some na := nodeAt dag a | none
    let some nb := nodeAt dag b | none
    if na.op = nb.op ∧ (p = .eqExact ∨ na.op.isPoisonMonotone) ∧
        (na.op.isPoisonMonotone ∨ a = b ∨ .nonPoison na.lhs ∈ ctx) ∧
        (na.op.arity < 1 ∨ factAt facts i na.lhs nb.lhs p) ∧
        (na.op.arity < 2 ∨ factAt facts j na.rhs nb.rhs p) then some ⟨p, a, b⟩ else none
  | .add_zero a => do
    let some ⟨.add, x, z⟩ := nodeAt dag a | none
    if opAt dag z = some (.const 0) then some ⟨.eqExact, a, x⟩ else none
  | .xor_self p a b => do
    let some ⟨.bxor, x, y⟩ := nodeAt dag a | none
    if x = y ∧ opAt dag b = some (.const 0) ∧ (p = .refines ∨ .nonPoison x ∈ ctx) then
      some ⟨p, a, b⟩ else none
  | .band_idem a => do
    let some ⟨.band, x, y⟩ := nodeAt dag a | none
    if x = y then some ⟨.eqExact, a, x⟩ else none
  | .shl_masked_nonPoison a => do
    let some ⟨.freeze, s, _⟩ := nodeAt dag a | none
    let some ⟨.shl, x, m⟩ := nodeAt dag s | none
    let some ⟨.band, y, k⟩ := nodeAt dag m | none
    let some (.const c) := opAt dag k | none
    if (clampWidth dag.width c).ult (widthBound64 dag.width) ∧ .nonPoison x ∈ ctx ∧
        .nonPoison y ∈ ctx then some ⟨.eqExact, a, s⟩ else none
  | .freeze_nonPoison a => do
    let some ⟨.freeze, x, _⟩ := nodeAt dag a | none
    if .nonPoison x ∈ ctx then some ⟨.eqExact, a, x⟩ else none

/-- Run the trace, appending each derived fact. -/
def runTrace (dag : Dag) (ctx : List CtxFact) : Array Fact → List DagStep → Option (Array Fact)
  | facts, [] => some facts
  | facts, s :: rest => (checkDagStep dag ctx facts s).bind fun f => runTrace dag ctx (facts.push f) rest

/-- Accept iff every step checks and the last fact relates `src` to `tgt` at polarity `≤ p`. -/
def checkDagTrace (dag : Dag) (ctx : List CtxFact) (steps : List DagStep) (p : Polarity)
    (src tgt : Nat) : Bool :=
  match runTrace dag ctx #[] steps with
  | some facts => factAt facts (facts.size - 1) src tgt p
  | none => false

/-- Checked producer: candidate root `tgt` for root `src`, witnessed by a bounded trace. -/
def dagRewriteGate (dag : Dag) (ctx : List CtxFact) (p : Polarity) (maxSteps : Nat) :
    CertifiedGate Nat (List DagStep) where
  maxWitnessSize := maxSteps
  witnessSize := List.length
  check src steps tgt := checkDagTrace dag ctx steps p src tgt

end LeanNative.Transform.CongruenceDag
