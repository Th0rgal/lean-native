import Lean

/-!
# Wave 4B Mirrored `LeanNative.Semantics.ExprDenote` Model

This module contains an exact, byte-synchronized slice of `LeanNative/Semantics/ExprDenote.lean`
(`ExprVal`, `lookup`, `unfoldApps`, `valMatchesTypeExpr`, `isSupportedValueType`), so the
upstream `digama0/lean4lean` kernel anchor in `Lean4LeanBridge.Agreement` is stated over
the same first-order `ExprVal` domain the `LeanNative` compiler uses.

Enforced byte-for-byte against the root `LeanNative` compiler by `scripts/check_lean4lean_bridge_sync.py`.
-/

namespace LeanNative.Semantics.ExprDenote

open Lean

-- BEGIN MIRRORED SLICE: LeanNative/Semantics/ExprDenote.lean
/-- First-order result values produced by evaluating pure kernel `Lean.Expr` terms. -/
inductive ExprVal where
  | u64 (v : UInt64)
  | u32 (v : UInt32)
  | bool (b : Bool)
  deriving DecidableEq, Repr

/-- Peels an application spine into `(head, args)` in source order using pure `List` recursion. -/
def lookup (env : List (Lean.Name × Lean.Expr)) (n : Lean.Name) : Option Lean.Expr :=
  match env with
  | [] => none
  | (k, v) :: rest =>
    match decide (k = n) with
    | true => some v
    | false => lookup rest n

def unfoldApps : Lean.Expr → List Lean.Expr → Lean.Expr × List Lean.Expr
  | .app f a, acc => unfoldApps f (a :: acc)
  | h, acc => (h, acc)

/-- Checks whether a value matches a supported first-order binder domain type expression. -/
def valMatchesTypeExpr : Lean.Expr → ExprVal → Bool
  | .const `UInt64 .nil, .u64 _ => true
  | .const `UInt32 .nil, .u32 _ => true
  | .const `Bool .nil, .bool _ => true
  | _, _ => false

/-- Checks whether `ty` is a supported first-order value type (`UInt64`, `UInt32`, `Bool`). -/
def isSupportedValueType : Lean.Expr → Bool
  | .const `UInt64 .nil => true
  | .const `UInt32 .nil => true
  | .const `Bool .nil => true
  | _ => false


-- END MIRRORED SLICE: LeanNative/Semantics/ExprDenote.lean

end LeanNative.Semantics.ExprDenote
