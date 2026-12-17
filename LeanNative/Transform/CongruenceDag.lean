import LeanNative.Backend.VeIRValidator
import LeanNative.Transform.CertifiedGate

/-!
# Two-Polarity E-Graph DAG Congruence Checker (`LeanNative.Transform.CongruenceDag`)

Hash-consed, topologically ordered (`arg < nodeId`) expression DAGs over poison-aware
`VeIRWord`s, plus an `O(|E|)` checker for e-graph rewrite traces under Alive2's two
polarities: `eqExact` (`src = tgt`) and `refines` (`src = .poison ∨ tgt = src`).

A trace is a list of `DagStep`s. Each step derives one `Fact` `(pol, lhs, rhs)` from earlier
facts, from the DAG structure, and from contextual `CtxFact`s, each either assumed by the caller or
discharged structurally by `dischargeCtx` (`shiftLt` / `bitsLt` guard the shift and low-mask
rewrites). `.symm` is only accepted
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

/-- Contextual guard facts. Each is either discharged structurally by `dischargeCtx` (for every
environment) or assumed by the caller on the concrete environment. `shiftLt` and `bitsLt` only
constrain the node's *defined* value (a poison node satisfies them vacuously). -/
inductive CtxFact where
  | nonPoison (nodeId : Nat)
  /-- The node's defined value is a valid shift amount: `< width`. -/
  | shiftLt (nodeId : Nat)
  /-- The node's defined value is `< bound`. -/
  | bitsLt (nodeId : Nat) (bound : Nat)
  deriving DecidableEq, Repr

def CtxFact.Holds (env : Nat → VeIRWord) (dag : Dag) : CtxFact → Prop
  | .nonPoison n => evalDag env dag n ≠ .poison
  | .shiftLt n => ∀ w b, evalDag env dag n = .bits w b → b.toNat < (widthBound64 dag.width).toNat
  | .bitsLt n u => ∀ w b, evalDag env dag n = .bits w b → b.toNat < u

/-- Structural inclusive upper bound on node `n`'s defined value: a constant, or `y & const`. -/
def bitsUpper (dag : Dag) (n : Nat) : Option Nat :=
  match nodeAt dag n with
  | some ⟨.const c, _, _⟩ => some (clampWidth dag.width c).toNat
  | some ⟨.band, _, k⟩ =>
    match opAt dag k with
    | some (.const c) => some (clampWidth dag.width c).toNat
    | _ => none
  | _ => none

/-- Discharge a guard fact from the DAG structure alone; `true` means it holds in every
environment. Undischargeable facts must stay caller assumptions. -/
def dischargeCtx (dag : Dag) : CtxFact → Bool
  | .nonPoison n =>
    match opAt dag n with
    | some (.const _) => true
    | _ => false
  | .shiftLt n =>
    match bitsUpper dag n with
    | some u => decide (u < (widthBound64 dag.width).toNat)
    | none => false
  | .bitsLt n b =>
    match bitsUpper dag n with
    | some u => decide (u < b)
    | none => false

/-- A guard is available if it is assumed in `ctx` or discharged structurally. -/
def ctxHolds (dag : Dag) (ctx : List CtxFact) (c : CtxFact) : Bool :=
  decide (c ∈ ctx) || dischargeCtx dag c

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
  /-- `a = x ⊙ (y & (width - 1))` ⟶ `b = x ⊙ y` for a shift `⊙ ∈ {shl, lshr}`, under
  `shiftLt y`. -/
  | shift_mask_elim (a b : Nat)
  /-- `a = freeze (x ⊙ y)` ⟶ the shift `⊙ ∈ {shl, lshr}`, under `nonPoison x`, `nonPoison y`
  and `shiftLt y`. -/
  | freeze_shift (a : Nat)
  /-- `a = y & k` ⟶ `y` when `k = 2^j - 1`, under `bitsLt y (2^j)`. `j > 64` is rejected
  before `2^j` is computed, so an untrusted `j` cannot force unbounded work. -/
  | band_lowmask (a j : Nat)
  /-- `a = (x ^ y) ^ y` ⟶ `x`; exact only under `nonPoison y`. -/
  | xor_cancel (p : Polarity) (a : Nat)
  /-- `a = x - x` ⟶ `b = 0`; exact only under `nonPoison x`. -/
  | sub_self (p : Polarity) (a b : Nat)
  /-- `a = x - 0` ⟶ `x`. -/
  | sub_zero (a : Nat)
  /-- `a = x | 0` ⟶ `x`. -/
  | or_zero (a : Nat)
  /-- `a = x | x` ⟶ `x`. -/
  | or_idem (a : Nat)
  /-- `a = x * 1` ⟶ `x`. -/
  | mul_one (a : Nat)
  /-- `a = x << 0` ⟶ `x`. -/
  | shl_zero (a : Nat)
  /-- `a = x >>> 0` ⟶ `x`. -/
  | lshr_zero (a : Nat)
  /-- `a = (x + c1) + c2` ⟶ `b = x + (c1 + c2)`: an associative constant fold that exposes
  `add_zero` when the constants sum to `0`. -/
  | add_assoc_const (a b : Nat)
  /-- `a = 0 & y` ⟶ `b = 0` when `y` is a constant or `nonPoison y ∈ ctx`. -/
  | band_zero_lhs (a b : Nat)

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
  | .shift_mask_elim a b => do
    let some ⟨op, x, m⟩ := nodeAt dag a | none
    let some ⟨op', x', y'⟩ := nodeAt dag b | none
    let some ⟨.band, y, k⟩ := nodeAt dag m | none
    let some (.const c) := opAt dag k | none
    if (op = .shl ∨ op = .lshr) ∧ op' = op ∧ x' = x ∧ y' = y ∧
        (clampWidth dag.width c).toNat + 1 = (widthBound64 dag.width).toNat ∧
        ctxHolds dag ctx (.shiftLt y) then some ⟨.eqExact, a, b⟩ else none
  | .freeze_shift a => do
    let some ⟨.freeze, s, _⟩ := nodeAt dag a | none
    let some ⟨op, x, y⟩ := nodeAt dag s | none
    if (op = .shl ∨ op = .lshr) ∧ ctxHolds dag ctx (.nonPoison x) ∧
        ctxHolds dag ctx (.nonPoison y) ∧ ctxHolds dag ctx (.shiftLt y) then
      some ⟨.eqExact, a, s⟩ else none
  | .band_lowmask a j => do
    let some ⟨.band, y, k⟩ := nodeAt dag a | none
    let some (.const c) := opAt dag k | none
    if j ≤ 64 then
      if (clampWidth dag.width c).toNat + 1 = 2 ^ j ∧ ctxHolds dag ctx (.bitsLt y (2 ^ j)) then
        some ⟨.eqExact, a, y⟩ else none
    else none
  | .xor_cancel p a => do
    let some ⟨.bxor, s, y⟩ := nodeAt dag a | none
    let some ⟨.bxor, x, y'⟩ := nodeAt dag s | none
    if y' = y ∧ (p = .refines ∨ .nonPoison y ∈ ctx) then some ⟨p, a, x⟩ else none
  | .sub_self p a b => do
    let some ⟨.sub, x, y⟩ := nodeAt dag a | none
    if x = y ∧ opAt dag b = some (.const 0) ∧ (p = .refines ∨ .nonPoison x ∈ ctx) then
      some ⟨p, a, b⟩ else none
  | .sub_zero a => do
    let some ⟨.sub, x, z⟩ := nodeAt dag a | none
    if opAt dag z = some (.const 0) then some ⟨.eqExact, a, x⟩ else none
  | .or_zero a => do
    let some ⟨.bor, x, z⟩ := nodeAt dag a | none
    if opAt dag z = some (.const 0) then some ⟨.eqExact, a, x⟩ else none
  | .or_idem a => do
    let some ⟨.bor, x, y⟩ := nodeAt dag a | none
    if x = y then some ⟨.eqExact, a, x⟩ else none
  | .mul_one a => do
    let some ⟨.mul, x, o⟩ := nodeAt dag a | none
    if opAt dag o = some (.const 1) then some ⟨.eqExact, a, x⟩ else none
  | .shl_zero a => do
    let some ⟨.shl, x, z⟩ := nodeAt dag a | none
    if opAt dag z = some (.const 0) then some ⟨.eqExact, a, x⟩ else none
  | .lshr_zero a => do
    let some ⟨.lshr, x, z⟩ := nodeAt dag a | none
    if opAt dag z = some (.const 0) then some ⟨.eqExact, a, x⟩ else none
  | .add_assoc_const a b => do
    let some ⟨.add, s, c2⟩ := nodeAt dag a | none
    let some ⟨.add, x, c1⟩ := nodeAt dag s | none
    let some (.const v1) := opAt dag c1 | none
    let some (.const v2) := opAt dag c2 | none
    let some ⟨.add, x', k⟩ := nodeAt dag b | none
    if x' = x ∧ opAt dag k = some (.const (clampWidth dag.width v1 + clampWidth dag.width v2)) then
      some ⟨.eqExact, a, b⟩ else none
  | .band_zero_lhs a b => do
    let some ⟨.band, x, y⟩ := nodeAt dag a | none
    if opAt dag x = some (.const 0) ∧ opAt dag b = some (.const 0) ∧
        ctxHolds dag ctx (.nonPoison y) then
      some ⟨.eqExact, a, b⟩ else none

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
