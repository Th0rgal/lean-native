/-!
# Straight-line LCNF evaluator (`LeanNative.Certs.LCNFSem`)

Fuel-indexed evaluator for a private straight-line fragment of impure LCNF.
This file does not import `Lean.Compiler.LCNF` and does not claim agreement
with `LeanNative.IR.LCNFIngest`.

Modelled on the Counting Immutable Beans appendix only as far as scalars: a
scalar value carries no refcount. Constructor nodes, `inc`/`dec`, and
refcount rules are left for a later change.

Covered: `let` of a literal, `let` of a scalar primitive, a nullary immediate
constructor, and `return`. `rejected` names the forms this fragment refuses:
`unreach`, `pap`, indirect apply, `sset`/`uset`/`oset`, `reset`/`reuse`, and
`case`.
-/

namespace LeanNative.Certs.LCNFSem

/-- Local variable. -/
abbrev Var := Nat

/-- Nullary constructor tag, stored as an immediate. -/
abbrev CtorTag := Nat

/-- Scalar primitive. Width is not tracked: the value is a `Nat`. -/
inductive Prim where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Right-hand side of a straight-line `let`, or a rejected form. -/
inductive LetRhs where
  | lit : Nat → LetRhs
  | prim : Prim → Var → Var → LetRhs
  | ctorImm : CtorTag → LetRhs
  | unreach
  | pap
  | indirectApply
  | sset
  | uset
  | oset
  | reset
  | reuse
  | case
  deriving DecidableEq, Repr

/-- Straight-line code. Join points, calls, and refcount ops are absent. -/
inductive LCode where
  | let_ : Var → LetRhs → LCode → LCode
  | ret : Var → LCode
  deriving DecidableEq, Repr

/-- Environment: an association list. Lookup is the first binding. -/
abbrev LEnv := List (Var × Nat)

/-- Value. Only scalars, which carry no refcount. -/
inductive LVal where
  | scalar : Nat → LVal
  deriving DecidableEq, Repr

/-- Result of a fuel-indexed run. -/
inductive LResult where
  | val : LVal → LResult
  | trap : LResult
  | timeout : LResult
  deriving DecidableEq, Repr

def lookup? (env : LEnv) (x : Var) : Option Nat :=
  match env with
  | [] => none
  | (y, v) :: rest => if x == y then some v else lookup? rest x

def evalPrim (p : Prim) (a b : Nat) : Nat :=
  match p with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b

/-- True when this binding is one of the forms the fragment refuses. -/
def rejectedRhs (rhs : LetRhs) : Bool :=
  match rhs with
  | .lit _ | .prim _ _ _ | .ctorImm _ => false
  | .unreach | .pap | .indirectApply | .sset | .uset | .oset | .reset | .reuse | .case => true

/-- True when the code contains a refused form. `return` is not refused. -/
def rejected : LCode → Bool
  | .let_ _ rhs k => rejectedRhs rhs || rejected k
  | .ret _ => false

/-- `unreach` written as a binding, the form `rejected` is specified to catch. -/
def unreachCode : LCode := .let_ 0 .unreach (.ret 0)

def evalLCNF : Nat → LEnv → LCode → LResult
  | 0, _, _ => .timeout
  | _ + 1, _, .let_ _ .unreach _ => .trap
  | _ + 1, _, .let_ _ .pap _ => .trap
  | _ + 1, _, .let_ _ .indirectApply _ => .trap
  | _ + 1, _, .let_ _ .sset _ => .trap
  | _ + 1, _, .let_ _ .uset _ => .trap
  | _ + 1, _, .let_ _ .oset _ => .trap
  | _ + 1, _, .let_ _ .reset _ => .trap
  | _ + 1, _, .let_ _ .reuse _ => .trap
  | _ + 1, _, .let_ _ .case _ => .trap
  | fuel + 1, env, .let_ x (.lit n) k =>
    evalLCNF fuel ((x, n) :: env) k
  | fuel + 1, env, .let_ x (.prim p a b) k =>
    match lookup? env a, lookup? env b with
    | some va, some vb => evalLCNF fuel ((x, evalPrim p va vb) :: env) k
    | _, _ => .trap
  | fuel + 1, env, .let_ x (.ctorImm tag) k =>
    evalLCNF fuel ((x, tag) :: env) k
  | _ + 1, env, .ret x =>
    match lookup? env x with
    | some v => .val (.scalar v)
    | none => .trap

/-- `let x := 2; let y := 3; return y`, with `x` unused. -/
def twoLetLit : LCode :=
  .let_ 0 (.lit 2) (.let_ 1 (.lit 3) (.ret 1))

/-- At fuel 4 the two-let program returns the scalar 3 and does not time out.
`rejected` is true for `unreach`. -/
theorem evalLCNF_twoLetLit_fuel4 :
    evalLCNF 4 [] twoLetLit = .val (.scalar 3) ∧
    evalLCNF 4 [] twoLetLit ≠ .timeout ∧
    rejected unreachCode = true := by
  decide

end LeanNative.Certs.LCNFSem
