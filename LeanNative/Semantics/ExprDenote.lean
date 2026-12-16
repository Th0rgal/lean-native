import Lean

/-!
# Pure-Kernel Lean `Expr` Operational Evaluator (`ExprDenote`)

Fuel-bounded, structurally recursive, single-threaded operational evaluator for first-order
pure Lean 4 kernel `Lean.Expr` terms in the fragment emitted by `UInt64`/`UInt32`/`Bool`
elaboration (`lam`, `letE`, de Bruijn `bvar`, `mdata`, typeclass `HAdd`/`HSub`/`HXor`/
`HAnd`/`HOr`/`HShiftLeft`/`HShiftRight`/`BEq`, `OfNat.ofNat`, `ite` + `decidableEq` +
`instDecidableEqBool`, and first-order `env`-bound definition calls).

All compile-time constants (`UInt64`, `UInt32`, `Bool`, `HAdd.hAdd`, …) are matched by
`Lean.Name` literal `match` directly on pure `Lean.Expr.app` spines (`unfoldApps`),
rather than `Expr.getAppFn`/`getAppArgs` (`Array` primitives), so symbolic reduction in the
Lean kernel proceeds by definitional unfolding (`simp`/`dsimp`).
-/

namespace LeanNative.Semantics.ExprDenote

open Lean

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

/-- Binary `UInt64` operator helper (reduces definitionally for concrete `some` operands). -/
def binU64 (f : UInt64 → UInt64 → UInt64) : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u64 x), some (.u64 y) => some (.u64 (f x y))
  | _, _ => none

/-- Binary `UInt32` operator helper. -/
def binU32 (f : UInt32 → UInt32 → UInt32) : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u32 x), some (.u32 y) => some (.u32 (f x y))
  | _, _ => none

/-- Binary `BEq` helper on `UInt64`/`UInt32`/`Bool`. -/
def binBeq : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u64 x), some (.u64 y) => some (.bool (x == y))
  | some (.u32 x), some (.u32 y) => some (.bool (x == y))
  | some (.bool x), some (.bool y) => some (.bool (x == y))
  | _, _ => none

/-- Binary `UInt64` `add` helper. -/
def binU64Add : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u64 x), some (.u64 y) => some (.u64 (x + y))
  | _, _ => none

/-- Binary `UInt64` `sub` helper. -/
def binU64Sub : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u64 x), some (.u64 y) => some (.u64 (x - y))
  | _, _ => none

/-- Binary `UInt32` `add` helper. -/
def binU32Add : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u32 x), some (.u32 y) => some (.u32 (x + y))
  | _, _ => none

/-- Binary `UInt32` `sub` helper. -/
def binU32Sub : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u32 x), some (.u32 y) => some (.u32 (x - y))
  | _, _ => none

/-- `ite` helper: evaluates the decision then the selected branch. -/
def evalIte (dec t f : Option ExprVal) : Option ExprVal :=
  match dec with
  | some (.bool true) => t
  | some (.bool false) => f
  | _ => none

/-- `OfNat` literal helper for `UInt64`/`UInt32`. -/
def binAdd : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u64 x), some (.u64 y) => some (.u64 (x + y))
  | some (.u32 x), some (.u32 y) => some (.u32 (x + y))
  | _, _ => none

/-- Binary `UInt64`/`UInt32` `sub` helper chosen by head name. -/
def binSub : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u64 x), some (.u64 y) => some (.u64 (x - y))
  | some (.u32 x), some (.u32 y) => some (.u32 (x - y))
  | _, _ => none

/-- Binary `UInt64`/`UInt32` `xor` helper. -/
def binXor : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u64 x), some (.u64 y) => some (.u64 (x ^^^ y))
  | some (.u32 x), some (.u32 y) => some (.u32 (x ^^^ y))
  | _, _ => none

/-- Binary `UInt64`/`UInt32` `and` helper. -/
def binAnd : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u64 x), some (.u64 y) => some (.u64 (x &&& y))
  | some (.u32 x), some (.u32 y) => some (.u32 (x &&& y))
  | _, _ => none

/-- Binary `UInt64`/`UInt32` `or` helper. -/
def binOr : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u64 x), some (.u64 y) => some (.u64 (x ||| y))
  | some (.u32 x), some (.u32 y) => some (.u32 (x ||| y))
  | _, _ => none

/-- Binary `UInt64`/`UInt32` shift-left helper. -/
def binShl : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u64 x), some (.u64 y) => some (.u64 (x <<< y))
  | some (.u32 x), some (.u32 y) => some (.u32 (x <<< y))
  | _, _ => none

/-- Binary `UInt64`/`UInt32` shift-right helper. -/
def binShr : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u64 x), some (.u64 y) => some (.u64 (x >>> y))
  | some (.u32 x), some (.u32 y) => some (.u32 (x >>> y))
  | _, _ => none

/-- `OfNat` literal helper for `UInt64`/`UInt32`. -/
def ofNatVal (ty : Lean.Name) (n : Nat) : Option ExprVal :=
  if ty = ``UInt64 then some (.u64 (UInt64.ofNat n))
  else if ty = ``UInt32 then some (.u32 (UInt32.ofNat n))
  else none

@[simp] theorem binU64_some (f : UInt64 → UInt64 → UInt64) (x y : UInt64) :
    binU64 f (some (.u64 x)) (some (.u64 y)) = some (.u64 (f x y)) := rfl

@[simp] theorem binU32_some (f : UInt32 → UInt32 → UInt32) (x y : UInt32) :
    binU32 f (some (.u32 x)) (some (.u32 y)) = some (.u32 (f x y)) := rfl

@[simp] theorem binBeq_someU64 (x y : UInt64) :
    binBeq (some (.u64 x)) (some (.u64 y)) = some (.bool (x == y)) := rfl

@[simp] theorem binBeq_someU32 (x y : UInt32) :
    binBeq (some (.u32 x)) (some (.u32 y)) = some (.bool (x == y)) := rfl

@[simp] theorem binBeq_someBool (x y : Bool) :
    binBeq (some (.bool x)) (some (.bool y)) = some (.bool (x == y)) := rfl

@[simp] theorem binU64Add_some (x y : UInt64) :
    binU64Add (some (.u64 x)) (some (.u64 y)) = some (.u64 (x + y)) := rfl

@[simp] theorem binU64Sub_some (x y : UInt64) :
    binU64Sub (some (.u64 x)) (some (.u64 y)) = some (.u64 (x - y)) := rfl

@[simp] theorem binU32Add_some (x y : UInt32) :
    binU32Add (some (.u32 x)) (some (.u32 y)) = some (.u32 (x + y)) := rfl

@[simp] theorem binU32Sub_some (x y : UInt32) :
    binU32Sub (some (.u32 x)) (some (.u32 y)) = some (.u32 (x - y)) := rfl

@[simp] theorem binAdd_someU64 (x y : UInt64) :
    binAdd (some (.u64 x)) (some (.u64 y)) = some (.u64 (x + y)) := rfl

@[simp] theorem binAdd_someU32 (x y : UInt32) :
    binAdd (some (.u32 x)) (some (.u32 y)) = some (.u32 (x + y)) := rfl

@[simp] theorem binSub_someU64 (x y : UInt64) :
    binSub (some (.u64 x)) (some (.u64 y)) = some (.u64 (x - y)) := rfl

@[simp] theorem binSub_someU32 (x y : UInt32) :
    binSub (some (.u32 x)) (some (.u32 y)) = some (.u32 (x - y)) := rfl

@[simp] theorem binXor_someU64 (x y : UInt64) :
    binXor (some (.u64 x)) (some (.u64 y)) = some (.u64 (x ^^^ y)) := rfl

@[simp] theorem binXor_someU32 (x y : UInt32) :
    binXor (some (.u32 x)) (some (.u32 y)) = some (.u32 (x ^^^ y)) := rfl

@[simp] theorem binAnd_someU64 (x y : UInt64) :
    binAnd (some (.u64 x)) (some (.u64 y)) = some (.u64 (x &&& y)) := rfl

@[simp] theorem binAnd_someU32 (x y : UInt32) :
    binAnd (some (.u32 x)) (some (.u32 y)) = some (.u32 (x &&& y)) := rfl

@[simp] theorem binOr_someU64 (x y : UInt64) :
    binOr (some (.u64 x)) (some (.u64 y)) = some (.u64 (x ||| y)) := rfl

@[simp] theorem binOr_someU32 (x y : UInt32) :
    binOr (some (.u32 x)) (some (.u32 y)) = some (.u32 (x ||| y)) := rfl

@[simp] theorem binShl_someU64 (x y : UInt64) :
    binShl (some (.u64 x)) (some (.u64 y)) = some (.u64 (x <<< y)) := rfl

@[simp] theorem binShl_someU32 (x y : UInt32) :
    binShl (some (.u32 x)) (some (.u32 y)) = some (.u32 (x <<< y)) := rfl

@[simp] theorem binShr_someU64 (x y : UInt64) :
    binShr (some (.u64 x)) (some (.u64 y)) = some (.u64 (x >>> y)) := rfl

@[simp] theorem binShr_someU32 (x y : UInt32) :
    binShr (some (.u32 x)) (some (.u32 y)) = some (.u32 (x >>> y)) := rfl

@[simp] theorem evalIte_true (t f : Option ExprVal) :
    evalIte (some (.bool true)) t f = t := rfl

@[simp] theorem evalIte_false (t f : Option ExprVal) :
    evalIte (some (.bool false)) t f = f := rfl

@[simp] theorem ofNatVal_u64 (n : Nat) :
    ofNatVal ``UInt64 n = some (.u64 (UInt64.ofNat n)) := by
  simp [ofNatVal]

@[simp] theorem ofNatVal_u32 (n : Nat) :
    ofNatVal ``UInt32 n = some (.u32 (UInt32.ofNat n)) := by
  simp [ofNatVal]


mutual
/-- Two-argument first-order entry evaluator: peels `fun a0 => fun a1 => body` and binds
    de Bruijn `0 ↦ a1`, `1 ↦ a0`. -/
def evalPureExpr2 (env : List (Lean.Name × Lean.Expr)) (fuel : Nat) (fnExpr : Lean.Expr)
    (a0 a1 : ExprVal) : Option ExprVal :=
  match fnExpr with
  | .lam _ _ (.lam _ _ body _) _ =>
    evalKernelExpr env fuel [a1, a0] body
  | _ => none

/-- Evaluates a fuel-bounded first-order pure kernel `Lean.Expr`. -/
def evalKernelExpr (env : List (Lean.Name × Lean.Expr)) (fuel : Nat) (bvars : List ExprVal)
    (e : Lean.Expr) : Option ExprVal :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match e with
    | .bvar idx => bvars[idx]?
    | .letE _ _ val body _ => do
      let v ← evalKernelExpr env fuel bvars val
      evalKernelExpr env fuel (v :: bvars) body
    | .lam _ _ _ _ => none
    | .mdata _ inner => evalKernelExpr env fuel bvars inner
    | .const nm _ =>
      match nm with
      | `Bool.true => some (.bool true)
      | `Bool.false => some (.bool false)
      | _ => none
    | .app _ _ =>
      let (head, args) := unfoldApps e []
      match head with
      | .const nm _ =>
        match nm with
        | ``OfNat.ofNat =>
          match args with
          | .const ty .nil :: .lit (.natVal n) :: _ => ofNatVal ty n
          | _ => none
        | ``HAnd.hAnd =>
          match args with
          | _ :: _ :: _ :: _ :: a :: b :: _ => binAnd (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _ => none
        | ``HAdd.hAdd =>
          match args with
          | _ :: _ :: _ :: _ :: a :: b :: _ => binAdd (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _ => none
        | ``HSub.hSub =>
          match args with
          | _ :: _ :: _ :: _ :: a :: b :: _ => binSub (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _ => none
        | ``HXor.hXor =>
          match args with
          | _ :: _ :: _ :: _ :: a :: b :: _ => binXor (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _ => none
        | ``HOr.hOr =>
          match args with
          | _ :: _ :: _ :: _ :: a :: b :: _ => binOr (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _ => none
        | ``HShiftLeft.hShiftLeft =>
          match args with
          | _ :: _ :: _ :: _ :: a :: b :: _ => binShl (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _ => none
        | ``HShiftRight.hShiftRight =>
          match args with
          | _ :: _ :: _ :: _ :: a :: b :: _ => binShr (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _ => none
        | ``BEq.beq =>
          match args with
          | _ :: _ :: a :: b :: _ => binBeq (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _ => none
        | ``ite =>
          match args with
          | _ :: _ :: d :: t :: f :: _ =>
            match evalKernelExpr env fuel bvars d with
            | some (.bool true) => evalKernelExpr env fuel bvars t
            | some (.bool false) => evalKernelExpr env fuel bvars f
            | _ => none
          | _ => none
        | ``Eq =>
          match args with
          | _ :: a :: b :: _ => binBeq (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _ => none
        | ``instDecidableEqBool =>
          match args with
          | a :: b :: _ => binBeq (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _ => none
        | ``UInt64.add =>
          match args with
          | a :: b :: _ => binU64Add (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _ => none
        | ``UInt64.sub =>
          match args with
          | a :: b :: _ => binU64Sub (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _ => none
        | ``UInt32.add =>
          match args with
          | a :: b :: _ => binU32Add (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _ => none
        | ``UInt32.sub =>
          match args with
          | a :: b :: _ => binU32Sub (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _ => none
        | nm =>
          match lookup env nm with
          | some callee =>
            match args with
            | a :: b :: _ =>
              match evalKernelExpr env fuel bvars a, evalKernelExpr env fuel bvars b with
              | some va, some vb => evalPureExpr2 env fuel callee va vb
              | _, _ => none
            | _ => none
          | none => none
      | _ => none
    | _ => none
end

end LeanNative.Semantics.ExprDenote
