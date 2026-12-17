import Lean

/-!
# Pure-Kernel Lean `Expr` Operational Evaluator (`ExprDenote`)

Fuel-bounded, structurally recursive, single-threaded operational evaluator for first-order
pure Lean 4 kernel `Lean.Expr` terms in the fragment emitted by `UInt64`/`UInt32`/`Bool`
elaboration (`lam`, `letE`, de Bruijn `bvar`, `mdata`, canonical typeclass `HAdd`/`HSub`/`HXor`/
`HAnd`/`HOr`/`HShiftLeft`/`HShiftRight`/`BEq`, `OfNat.ofNat`, `ite` with canonical `Decidable`
equality spines, and first-order `env`-bound definition calls).

All compile-time constants (`UInt64`, `UInt32`, `Bool`, `HAdd.hAdd`, …) and canonical
typeclass instances are matched with exact application arities directly on pure `Lean.Expr.app`
spines (`unfoldApps`), rather than `Expr.getAppFn`/`getAppArgs` (`Array` primitives), so
symbolic reduction in the Lean kernel proceeds by definitional unfolding (`simp`/`dsimp`) while
over-applied terms, wrong/custom typeclass instances, mismatched binder types, and raw `Prop`
expressions fail closed to `none`.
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

/-- Checks canonical homogeneous `BEq` instances for `UInt64`, `UInt32`, and `Bool`. -/
def isCanonicalBeqInst : Lean.Expr → Lean.Expr → Bool
  | .const `UInt64 .nil,
    .app (.app (.const `Std.PreorderPackage.toBEq [.zero]) (.const `UInt64 .nil))
      (.app (.app (.const `Std.LinearPreorderPackage.toPreorderPackage [.zero]) (.const `UInt64 .nil))
        (.app (.app (.const `Std.LinearOrderPackage.toLinearPreorderPackage [.zero]) (.const `UInt64 .nil))
          (.const `instLinearOrderPackageUInt64 .nil))) => true
  | .const `UInt64 .nil,
    .app (.app (.const `instBEqOfDecidableEq [.zero]) (.const `UInt64 .nil))
      (.const `instDecidableEqUInt64 .nil) => true
  | .const `UInt64 .nil, .const `instBEqUInt64 .nil => true
  | .const `UInt32 .nil,
    .app (.app (.const `Std.PreorderPackage.toBEq [.zero]) (.const `UInt32 .nil))
      (.app (.app (.const `Std.LinearPreorderPackage.toPreorderPackage [.zero]) (.const `UInt32 .nil))
        (.app (.app (.const `Std.LinearOrderPackage.toLinearPreorderPackage [.zero]) (.const `UInt32 .nil))
          (.const `instLinearOrderPackageUInt32 .nil))) => true
  | .const `UInt32 .nil,
    .app (.app (.const `instBEqOfDecidableEq [.zero]) (.const `UInt32 .nil))
      (.const `instDecidableEqUInt32 .nil) => true
  | .const `UInt32 .nil, .const `instBEqUInt32 .nil => true
  | .const `Bool .nil,
    .app (.app (.const `instBEqOfDecidableEq [.zero]) (.const `Bool .nil))
      (.const `instDecidableEqBool .nil) => true
  | .const `Bool .nil, .const `instBEqBool .nil => true
  | _, _ => false

/-- Checks canonical `OfNat.ofNat` arguments (`[ty, natLit, ty.instOfNat natLit]`). -/
def matchCanonicalOfNat : List Lean.Level → List Lean.Expr → Option ExprVal
  | [.zero], [.const `UInt64 .nil, .lit (.natVal n), .app (.const `UInt64.instOfNat .nil) (.lit (.natVal m))] =>
    if n = m then some (.u64 (UInt64.ofNat n)) else none
  | [.zero], [.const `UInt32 .nil, .lit (.natVal n), .app (.const `UInt32.instOfNat .nil) (.lit (.natVal m))] =>
    if n = m then some (.u32 (UInt32.ofNat n)) else none
  | _, _ => none

/-- Supported canonical homogeneous binary operator kinds. -/
inductive HBinKind where
  | u64Add | u64Sub | u64And | u64Or | u64Xor | u64Shl | u64Shr
  | u32Add | u32Sub | u32And | u32Or | u32Xor | u32Shl | u32Shr
  deriving DecidableEq, Repr

/-- Recognizes an exact 6-argument canonical homogeneous `HAdd`/`HSub`/`HAnd`/`HOr`/`HXor`/
    `HShiftLeft`/`HShiftRight` application and returns `(kind, lhs, rhs)`.
    Rejects over-applied spines, mismatched types, and custom/non-canonical instances. -/
def matchCanonicalHBin : Lean.Name → List Lean.Level → List Lean.Expr →
    Option (HBinKind × Lean.Expr × Lean.Expr)
  | ``HAdd.hAdd, [.zero, .zero, .zero],
    [.const `UInt64 .nil, .const `UInt64 .nil, .const `UInt64 .nil,
     .app (.app (.const `instHAdd [.zero]) (.const `UInt64 .nil)) (.const `instAddUInt64 .nil), a, b] =>
    some (.u64Add, a, b)
  | ``HAdd.hAdd, [.zero, .zero, .zero],
    [.const `UInt32 .nil, .const `UInt32 .nil, .const `UInt32 .nil,
     .app (.app (.const `instHAdd [.zero]) (.const `UInt32 .nil)) (.const `instAddUInt32 .nil), a, b] =>
    some (.u32Add, a, b)
  | ``HSub.hSub, [.zero, .zero, .zero],
    [.const `UInt64 .nil, .const `UInt64 .nil, .const `UInt64 .nil,
     .app (.app (.const `instHSub [.zero]) (.const `UInt64 .nil)) (.const `instSubUInt64 .nil), a, b] =>
    some (.u64Sub, a, b)
  | ``HSub.hSub, [.zero, .zero, .zero],
    [.const `UInt32 .nil, .const `UInt32 .nil, .const `UInt32 .nil,
     .app (.app (.const `instHSub [.zero]) (.const `UInt32 .nil)) (.const `instSubUInt32 .nil), a, b] =>
    some (.u32Sub, a, b)
  | ``HAnd.hAnd, [.zero, .zero, .zero],
    [.const `UInt64 .nil, .const `UInt64 .nil, .const `UInt64 .nil,
     .app (.app (.const `instHAndOfAndOp [.zero]) (.const `UInt64 .nil)) (.const `instAndOpUInt64 .nil), a, b] =>
    some (.u64And, a, b)
  | ``HAnd.hAnd, [.zero, .zero, .zero],
    [.const `UInt32 .nil, .const `UInt32 .nil, .const `UInt32 .nil,
     .app (.app (.const `instHAndOfAndOp [.zero]) (.const `UInt32 .nil)) (.const `instAndOpUInt32 .nil), a, b] =>
    some (.u32And, a, b)
  | ``HOr.hOr, [.zero, .zero, .zero],
    [.const `UInt64 .nil, .const `UInt64 .nil, .const `UInt64 .nil,
     .app (.app (.const `instHOrOfOrOp [.zero]) (.const `UInt64 .nil)) (.const `instOrOpUInt64 .nil), a, b] =>
    some (.u64Or, a, b)
  | ``HOr.hOr, [.zero, .zero, .zero],
    [.const `UInt32 .nil, .const `UInt32 .nil, .const `UInt32 .nil,
     .app (.app (.const `instHOrOfOrOp [.zero]) (.const `UInt32 .nil)) (.const `instOrOpUInt32 .nil), a, b] =>
    some (.u32Or, a, b)
  | ``HXor.hXor, [.zero, .zero, .zero],
    [.const `UInt64 .nil, .const `UInt64 .nil, .const `UInt64 .nil,
     .app (.app (.const `instHXorOfXorOp [.zero]) (.const `UInt64 .nil)) (.const `instXorOpUInt64 .nil), a, b] =>
    some (.u64Xor, a, b)
  | ``HXor.hXor, [.zero, .zero, .zero],
    [.const `UInt32 .nil, .const `UInt32 .nil, .const `UInt32 .nil,
     .app (.app (.const `instHXorOfXorOp [.zero]) (.const `UInt32 .nil)) (.const `instXorOpUInt32 .nil), a, b] =>
    some (.u32Xor, a, b)
  | ``HShiftLeft.hShiftLeft, [.zero, .zero, .zero],
    [.const `UInt64 .nil, .const `UInt64 .nil, .const `UInt64 .nil,
     .app (.app (.const `instHShiftLeftOfShiftLeft [.zero]) (.const `UInt64 .nil)) (.const `instShiftLeftUInt64 .nil), a, b] =>
    some (.u64Shl, a, b)
  | ``HShiftLeft.hShiftLeft, [.zero, .zero, .zero],
    [.const `UInt32 .nil, .const `UInt32 .nil, .const `UInt32 .nil,
     .app (.app (.const `instHShiftLeftOfShiftLeft [.zero]) (.const `UInt32 .nil)) (.const `instShiftLeftUInt32 .nil), a, b] =>
    some (.u32Shl, a, b)
  | ``HShiftRight.hShiftRight, [.zero, .zero, .zero],
    [.const `UInt64 .nil, .const `UInt64 .nil, .const `UInt64 .nil,
     .app (.app (.const `instHShiftRightOfShiftRight [.zero]) (.const `UInt64 .nil)) (.const `instShiftRightUInt64 .nil), a, b] =>
    some (.u64Shr, a, b)
  | ``HShiftRight.hShiftRight, [.zero, .zero, .zero],
    [.const `UInt32 .nil, .const `UInt32 .nil, .const `UInt32 .nil,
     .app (.app (.const `instHShiftRightOfShiftRight [.zero]) (.const `UInt32 .nil)) (.const `instShiftRightUInt32 .nil), a, b] =>
    some (.u32Shr, a, b)
  | _, _, _ => none

/-- Structural level equality without relying on opaque `BEq` instances. -/
def levelEq : Lean.Level → Lean.Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelEq a b
  | .max a1 b1, .max a2 b2 => levelEq a1 a2 && levelEq b1 b2
  | .imax a1 b1, .imax a2 b2 => levelEq a1 a2 && levelEq b1 b2
  | .param n1, .param n2 => decide (n1 = n2)
  | .mvar n1, .mvar n2 => decide (n1.name = n2.name)
  | _, _ => false

/-- Structural level-list equality. -/
def levelsEq : List Lean.Level → List Lean.Level → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEq a b && levelsEq as bs
  | _, _ => false

/-- Structural literal equality. -/
def litEq : Lean.Literal → Lean.Literal → Bool
  | .natVal n1, .natVal n2 => decide (n1 = n2)
  | .strVal s1, .strVal s2 => decide (s1 = s2)
  | _, _ => false

/-- Structural `Expr` equality on the first-order fragment (unfolds cleanly in the kernel). -/
def exprEq : Lean.Expr → Lean.Expr → Bool
  | .bvar i, .bvar j => decide (i = j)
  | .const n1 u1, .const n2 u2 => decide (n1 = n2) && levelsEq u1 u2
  | .lit l1, .lit l2 => litEq l1 l2
  | .app f1 a1, .app f2 a2 => exprEq f1 f2 && exprEq a1 a2
  | .mdata _ e1, .mdata _ e2 => exprEq e1 e2
  | _, _ => false

/-- Supported canonical equality decision kinds for `ite`. -/
inductive DecEqKind where
  | bool | u64 | u32
  deriving DecidableEq, Repr

/-- Recognizes a canonical `(propExpr, decExpr)` pair for `ite` without evaluating bare `Prop`
    terms directly. Accepts:
    - `@Eq Bool a b` with `instDecidableEqBool a b`
    - `@Eq UInt64 a b` with `instDecidableEqUInt64 a b` or `UInt64.decEq a b`
    - `@Eq UInt32 a b` with `instDecidableEqUInt32 a b` or `UInt32.decEq a b` -/
def matchIteDecidable : Lean.Expr → Lean.Expr → Option (DecEqKind × Lean.Expr × Lean.Expr)
  | .app (.app (.app (.const `Eq [.succ .zero]) (.const `Bool .nil)) pa) pb,
    .app (.app (.const `instDecidableEqBool .nil) da) db =>
    if exprEq pa da && exprEq pb db then some (.bool, da, db) else none
  | .app (.app (.app (.const `Eq [.succ .zero]) (.const `UInt64 .nil)) pa) pb,
    .app (.app (.const `instDecidableEqUInt64 .nil) da) db =>
    if exprEq pa da && exprEq pb db then some (.u64, da, db) else none
  | .app (.app (.app (.const `Eq [.succ .zero]) (.const `UInt64 .nil)) pa) pb,
    .app (.app (.const `UInt64.decEq .nil) da) db =>
    if exprEq pa da && exprEq pb db then some (.u64, da, db) else none
  | .app (.app (.app (.const `Eq [.succ .zero]) (.const `UInt32 .nil)) pa) pb,
    .app (.app (.const `instDecidableEqUInt32 .nil) da) db =>
    if exprEq pa da && exprEq pb db then some (.u32, da, db) else none
  | .app (.app (.app (.const `Eq [.succ .zero]) (.const `UInt32 .nil)) pa) pb,
    .app (.app (.const `UInt32.decEq .nil) da) db =>
    if exprEq pa da && exprEq pb db then some (.u32, da, db) else none
  | _, _ => none

/-- Evaluates a canonical homogeneous binary operation. -/
def evalHBin (k : HBinKind) : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.u64 x), some (.u64 y) =>
    match k with
    | .u64Add => some (.u64 (x + y))
    | .u64Sub => some (.u64 (x - y))
    | .u64And => some (.u64 (x &&& y))
    | .u64Or => some (.u64 (x ||| y))
    | .u64Xor => some (.u64 (x ^^^ y))
    | .u64Shl => some (.u64 (x <<< y))
    | .u64Shr => some (.u64 (x >>> y))
    | _ => none
  | some (.u32 x), some (.u32 y) =>
    match k with
    | .u32Add => some (.u32 (x + y))
    | .u32Sub => some (.u32 (x - y))
    | .u32And => some (.u32 (x &&& y))
    | .u32Or => some (.u32 (x ||| y))
    | .u32Xor => some (.u32 (x ^^^ y))
    | .u32Shl => some (.u32 (x <<< y))
    | .u32Shr => some (.u32 (x >>> y))
    | _ => none
  | _, _ => none

/-- Evaluates a type-restricted equality comparison (`DecEqKind`). -/
def evalDecEq (k : DecEqKind) : Option ExprVal → Option ExprVal → Option Bool
  | some (.bool x), some (.bool y) => if k == .bool then some (x == y) else none
  | some (.u64 x), some (.u64 y) => if k == .u64 then some (x == y) else none
  | some (.u32 x), some (.u32 y) => if k == .u32 then some (x == y) else none
  | _, _ => none

/-- Evaluates a type-restricted `BEq` comparison. -/
def evalBeqByType : Lean.Expr → Option ExprVal → Option ExprVal → Option ExprVal
  | .const `UInt64 .nil, some (.u64 x), some (.u64 y) => some (.bool (x == y))
  | .const `UInt32 .nil, some (.u32 x), some (.u32 y) => some (.bool (x == y))
  | .const `Bool .nil, some (.bool x), some (.bool y) => some (.bool (x == y))
  | _, _, _ => none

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

/-- Binary `Bool` `instDecidableEqBool` helper (strictly `.bool` operands). -/
def binBoolDecEq : Option ExprVal → Option ExprVal → Option ExprVal
  | some (.bool x), some (.bool y) => some (.bool (x == y))
  | _, _ => none

/-- `ite` helper checking the branch value matches `resTy`. -/
def checkResultType (resTy : Lean.Expr) : Option ExprVal → Option ExprVal
  | some v => if valMatchesTypeExpr resTy v then some v else none
  | none => none

/-- Direct simp lemmas for canonical recognizers (avoiding kernel reduction blowup on `Expr`). -/
@[simp] theorem valMatchesTypeExpr_u64 (x : UInt64) :
    valMatchesTypeExpr (.const `UInt64 .nil) (.u64 x) = true := rfl

@[simp] theorem valMatchesTypeExpr_u32 (x : UInt32) :
    valMatchesTypeExpr (.const `UInt32 .nil) (.u32 x) = true := rfl

@[simp] theorem valMatchesTypeExpr_bool (b : Bool) :
    valMatchesTypeExpr (.const `Bool .nil) (.bool b) = true := rfl

@[simp] theorem isSupportedValueType_u64 : isSupportedValueType (.const `UInt64 .nil) = true := rfl
@[simp] theorem isSupportedValueType_u32 : isSupportedValueType (.const `UInt32 .nil) = true := rfl
@[simp] theorem isSupportedValueType_bool : isSupportedValueType (.const `Bool .nil) = true := rfl

@[simp] theorem matchCanonicalOfNat_u64 (n : Nat) :
    matchCanonicalOfNat [.zero]
      [.const `UInt64 .nil, .lit (.natVal n), .app (.const `UInt64.instOfNat .nil) (.lit (.natVal n))] =
      some (.u64 (UInt64.ofNat n)) := by
  simp [matchCanonicalOfNat]

@[simp] theorem matchCanonicalOfNat_u32 (n : Nat) :
    matchCanonicalOfNat [.zero]
      [.const `UInt32 .nil, .lit (.natVal n), .app (.const `UInt32.instOfNat .nil) (.lit (.natVal n))] =
      some (.u32 (UInt32.ofNat n)) := by
  simp [matchCanonicalOfNat]

@[simp] theorem matchCanonicalHBin_u64Add (a b : Lean.Expr) :
    matchCanonicalHBin ``HAdd.hAdd [.zero, .zero, .zero]
      [.const `UInt64 .nil, .const `UInt64 .nil, .const `UInt64 .nil,
       .app (.app (.const `instHAdd [.zero]) (.const `UInt64 .nil)) (.const `instAddUInt64 .nil), a, b] =
      some (.u64Add, a, b) := rfl

@[simp] theorem matchCanonicalHBin_u64Sub (a b : Lean.Expr) :
    matchCanonicalHBin ``HSub.hSub [.zero, .zero, .zero]
      [.const `UInt64 .nil, .const `UInt64 .nil, .const `UInt64 .nil,
       .app (.app (.const `instHSub [.zero]) (.const `UInt64 .nil)) (.const `instSubUInt64 .nil), a, b] =
      some (.u64Sub, a, b) := rfl

@[simp] theorem matchCanonicalHBin_u64And (a b : Lean.Expr) :
    matchCanonicalHBin ``HAnd.hAnd [.zero, .zero, .zero]
      [.const `UInt64 .nil, .const `UInt64 .nil, .const `UInt64 .nil,
       .app (.app (.const `instHAndOfAndOp [.zero]) (.const `UInt64 .nil)) (.const `instAndOpUInt64 .nil), a, b] =
      some (.u64And, a, b) := rfl

@[simp] theorem matchCanonicalHBin_u64Or (a b : Lean.Expr) :
    matchCanonicalHBin ``HOr.hOr [.zero, .zero, .zero]
      [.const `UInt64 .nil, .const `UInt64 .nil, .const `UInt64 .nil,
       .app (.app (.const `instHOrOfOrOp [.zero]) (.const `UInt64 .nil)) (.const `instOrOpUInt64 .nil), a, b] =
      some (.u64Or, a, b) := rfl

@[simp] theorem matchCanonicalHBin_u64Xor (a b : Lean.Expr) :
    matchCanonicalHBin ``HXor.hXor [.zero, .zero, .zero]
      [.const `UInt64 .nil, .const `UInt64 .nil, .const `UInt64 .nil,
       .app (.app (.const `instHXorOfXorOp [.zero]) (.const `UInt64 .nil)) (.const `instXorOpUInt64 .nil), a, b] =
      some (.u64Xor, a, b) := rfl

@[simp] theorem matchCanonicalHBin_u64Shl (a b : Lean.Expr) :
    matchCanonicalHBin ``HShiftLeft.hShiftLeft [.zero, .zero, .zero]
      [.const `UInt64 .nil, .const `UInt64 .nil, .const `UInt64 .nil,
       .app (.app (.const `instHShiftLeftOfShiftLeft [.zero]) (.const `UInt64 .nil)) (.const `instShiftLeftUInt64 .nil), a, b] =
      some (.u64Shl, a, b) := rfl

@[simp] theorem matchCanonicalHBin_u64Shr (a b : Lean.Expr) :
    matchCanonicalHBin ``HShiftRight.hShiftRight [.zero, .zero, .zero]
      [.const `UInt64 .nil, .const `UInt64 .nil, .const `UInt64 .nil,
       .app (.app (.const `instHShiftRightOfShiftRight [.zero]) (.const `UInt64 .nil)) (.const `instShiftRightUInt64 .nil), a, b] =
      some (.u64Shr, a, b) := rfl

@[simp] theorem matchCanonicalHBin_u32Add (a b : Lean.Expr) :
    matchCanonicalHBin ``HAdd.hAdd [.zero, .zero, .zero]
      [.const `UInt32 .nil, .const `UInt32 .nil, .const `UInt32 .nil,
       .app (.app (.const `instHAdd [.zero]) (.const `UInt32 .nil)) (.const `instAddUInt32 .nil), a, b] =
      some (.u32Add, a, b) := rfl

@[simp] theorem matchCanonicalHBin_u32Sub (a b : Lean.Expr) :
    matchCanonicalHBin ``HSub.hSub [.zero, .zero, .zero]
      [.const `UInt32 .nil, .const `UInt32 .nil, .const `UInt32 .nil,
       .app (.app (.const `instHSub [.zero]) (.const `UInt32 .nil)) (.const `instSubUInt32 .nil), a, b] =
      some (.u32Sub, a, b) := rfl

@[simp] theorem matchCanonicalHBin_u32And (a b : Lean.Expr) :
    matchCanonicalHBin ``HAnd.hAnd [.zero, .zero, .zero]
      [.const `UInt32 .nil, .const `UInt32 .nil, .const `UInt32 .nil,
       .app (.app (.const `instHAndOfAndOp [.zero]) (.const `UInt32 .nil)) (.const `instAndOpUInt32 .nil), a, b] =
      some (.u32And, a, b) := rfl

@[simp] theorem matchCanonicalHBin_u32Or (a b : Lean.Expr) :
    matchCanonicalHBin ``HOr.hOr [.zero, .zero, .zero]
      [.const `UInt32 .nil, .const `UInt32 .nil, .const `UInt32 .nil,
       .app (.app (.const `instHOrOfOrOp [.zero]) (.const `UInt32 .nil)) (.const `instOrOpUInt32 .nil), a, b] =
      some (.u32Or, a, b) := rfl

@[simp] theorem matchCanonicalHBin_u32Xor (a b : Lean.Expr) :
    matchCanonicalHBin ``HXor.hXor [.zero, .zero, .zero]
      [.const `UInt32 .nil, .const `UInt32 .nil, .const `UInt32 .nil,
       .app (.app (.const `instHXorOfXorOp [.zero]) (.const `UInt32 .nil)) (.const `instXorOpUInt32 .nil), a, b] =
      some (.u32Xor, a, b) := rfl

@[simp] theorem matchCanonicalHBin_u32Shl (a b : Lean.Expr) :
    matchCanonicalHBin ``HShiftLeft.hShiftLeft [.zero, .zero, .zero]
      [.const `UInt32 .nil, .const `UInt32 .nil, .const `UInt32 .nil,
       .app (.app (.const `instHShiftLeftOfShiftLeft [.zero]) (.const `UInt32 .nil)) (.const `instShiftLeftUInt32 .nil), a, b] =
      some (.u32Shl, a, b) := rfl

@[simp] theorem matchCanonicalHBin_u32Shr (a b : Lean.Expr) :
    matchCanonicalHBin ``HShiftRight.hShiftRight [.zero, .zero, .zero]
      [.const `UInt32 .nil, .const `UInt32 .nil, .const `UInt32 .nil,
       .app (.app (.const `instHShiftRightOfShiftRight [.zero]) (.const `UInt32 .nil)) (.const `instShiftRightUInt32 .nil), a, b] =
      some (.u32Shr, a, b) := rfl

@[simp] theorem isCanonicalBeqInst_u64_lin :
    isCanonicalBeqInst (.const `UInt64 .nil)
      (.app (.app (.const `Std.PreorderPackage.toBEq [.zero]) (.const `UInt64 .nil))
        (.app (.app (.const `Std.LinearPreorderPackage.toPreorderPackage [.zero]) (.const `UInt64 .nil))
          (.app (.app (.const `Std.LinearOrderPackage.toLinearPreorderPackage [.zero]) (.const `UInt64 .nil))
            (.const `instLinearOrderPackageUInt64 .nil)))) = true := rfl

@[simp] theorem isCanonicalBeqInst_u32_lin :
    isCanonicalBeqInst (.const `UInt32 .nil)
      (.app (.app (.const `Std.PreorderPackage.toBEq [.zero]) (.const `UInt32 .nil))
        (.app (.app (.const `Std.LinearPreorderPackage.toPreorderPackage [.zero]) (.const `UInt32 .nil))
          (.app (.app (.const `Std.LinearOrderPackage.toLinearPreorderPackage [.zero]) (.const `UInt32 .nil))
            (.const `instLinearOrderPackageUInt32 .nil)))) = true := rfl

@[simp] theorem exprEq_bvar (i : Nat) : exprEq (.bvar i) (.bvar i) = true := by simp [exprEq]
@[simp] theorem exprEq_const_nil (n : Lean.Name) : exprEq (.const n []) (.const n []) = true := by
  simp [exprEq, levelsEq]
@[simp] theorem exprEq_const_zero (n : Lean.Name) : exprEq (.const n [.zero]) (.const n [.zero]) = true := by
  simp [exprEq, levelsEq, levelEq]
@[simp] theorem exprEq_lit_nat (k : Nat) : exprEq (.lit (.natVal k)) (.lit (.natVal k)) = true := by
  simp [exprEq, litEq]
@[simp] theorem exprEq_app (f a : Lean.Expr) (hf : exprEq f f = true) (ha : exprEq a a = true) :
    exprEq (.app f a) (.app f a) = true := by
  simp [exprEq, hf, ha]

theorem matchIteDecidable_bool_same (a b : Lean.Expr) (ha : exprEq a a = true) (hb : exprEq b b = true) :
    matchIteDecidable
      (.app (.app (.app (.const `Eq [.succ .zero]) (.const `Bool .nil)) a) b)
      (.app (.app (.const `instDecidableEqBool .nil) a) b) = some (.bool, a, b) := by
  simp [matchIteDecidable, ha, hb]

/-- Specialized `matchIteDecidable` lemma for `ite` on `BEq.beq UInt64/UInt32 ... == true`. -/
@[simp] theorem matchIteDecidable_bool_beq_u64 (a b : Lean.Expr) :
    matchIteDecidable
      (.app (.app (.app (.const `Eq [.succ .zero]) (.const `Bool .nil))
        (.app (.app (.app (.app (.const `BEq.beq [.zero]) (.const `UInt64 .nil))
          (.app (.app (.const `Std.PreorderPackage.toBEq [.zero]) (.const `UInt64 .nil))
            (.app (.app (.const `Std.LinearPreorderPackage.toPreorderPackage [.zero]) (.const `UInt64 .nil))
              (.app (.app (.const `Std.LinearOrderPackage.toLinearPreorderPackage [.zero]) (.const `UInt64 .nil))
                (.const `instLinearOrderPackageUInt64 .nil)))))
          a) b)) (.const `Bool.true .nil))
      (.app (.app (.const `instDecidableEqBool .nil)
        (.app (.app (.app (.app (.const `BEq.beq [.zero]) (.const `UInt64 .nil))
          (.app (.app (.const `Std.PreorderPackage.toBEq [.zero]) (.const `UInt64 .nil))
            (.app (.app (.const `Std.LinearPreorderPackage.toPreorderPackage [.zero]) (.const `UInt64 .nil))
              (.app (.app (.const `Std.LinearOrderPackage.toLinearPreorderPackage [.zero]) (.const `UInt64 .nil))
                (.const `instLinearOrderPackageUInt64 .nil)))))
          a) b)) (.const `Bool.true .nil)) =
    if exprEq a a && exprEq b b then
      some (.bool,
        .app (.app (.app (.app (.const `BEq.beq [.zero]) (.const `UInt64 .nil))
          (.app (.app (.const `Std.PreorderPackage.toBEq [.zero]) (.const `UInt64 .nil))
            (.app (.app (.const `Std.LinearPreorderPackage.toPreorderPackage [.zero]) (.const `UInt64 .nil))
              (.app (.app (.const `Std.LinearOrderPackage.toLinearPreorderPackage [.zero]) (.const `UInt64 .nil))
                (.const `instLinearOrderPackageUInt64 .nil)))))
          a) b,
        .const `Bool.true .nil)
    else none := by
  simp [matchIteDecidable, exprEq, levelsEq, levelEq]

@[simp] theorem matchIteDecidable_bool_beq_u32 (a b : Lean.Expr) :
    matchIteDecidable
      (.app (.app (.app (.const `Eq [.succ .zero]) (.const `Bool .nil))
        (.app (.app (.app (.app (.const `BEq.beq [.zero]) (.const `UInt32 .nil))
          (.app (.app (.const `Std.PreorderPackage.toBEq [.zero]) (.const `UInt32 .nil))
            (.app (.app (.const `Std.LinearPreorderPackage.toPreorderPackage [.zero]) (.const `UInt32 .nil))
              (.app (.app (.const `Std.LinearOrderPackage.toLinearPreorderPackage [.zero]) (.const `UInt32 .nil))
                (.const `instLinearOrderPackageUInt32 .nil)))))
          a) b)) (.const `Bool.true .nil))
      (.app (.app (.const `instDecidableEqBool .nil)
        (.app (.app (.app (.app (.const `BEq.beq [.zero]) (.const `UInt32 .nil))
          (.app (.app (.const `Std.PreorderPackage.toBEq [.zero]) (.const `UInt32 .nil))
            (.app (.app (.const `Std.LinearPreorderPackage.toPreorderPackage [.zero]) (.const `UInt32 .nil))
              (.app (.app (.const `Std.LinearOrderPackage.toLinearPreorderPackage [.zero]) (.const `UInt32 .nil))
                (.const `instLinearOrderPackageUInt32 .nil)))))
          a) b)) (.const `Bool.true .nil)) =
    if exprEq a a && exprEq b b then
      some (.bool,
        .app (.app (.app (.app (.const `BEq.beq [.zero]) (.const `UInt32 .nil))
          (.app (.app (.const `Std.PreorderPackage.toBEq [.zero]) (.const `UInt32 .nil))
            (.app (.app (.const `Std.LinearPreorderPackage.toPreorderPackage [.zero]) (.const `UInt32 .nil))
              (.app (.app (.const `Std.LinearOrderPackage.toLinearPreorderPackage [.zero]) (.const `UInt32 .nil))
                (.const `instLinearOrderPackageUInt32 .nil)))))
          a) b,
        .const `Bool.true .nil)
    else none := by
  simp [matchIteDecidable, exprEq, levelsEq, levelEq]

@[simp] theorem exprEq_app_refl (f a : Lean.Expr) :
    exprEq (.app f a) (.app f a) = (exprEq f f && exprEq a a) := rfl

@[simp] theorem evalHBin_u64Add (x y : UInt64) :
    evalHBin .u64Add (some (.u64 x)) (some (.u64 y)) = some (.u64 (x + y)) := rfl

@[simp] theorem evalHBin_u64Sub (x y : UInt64) :
    evalHBin .u64Sub (some (.u64 x)) (some (.u64 y)) = some (.u64 (x - y)) := rfl

@[simp] theorem evalHBin_u64And (x y : UInt64) :
    evalHBin .u64And (some (.u64 x)) (some (.u64 y)) = some (.u64 (x &&& y)) := rfl

@[simp] theorem evalHBin_u64Or (x y : UInt64) :
    evalHBin .u64Or (some (.u64 x)) (some (.u64 y)) = some (.u64 (x ||| y)) := rfl

@[simp] theorem evalHBin_u64Xor (x y : UInt64) :
    evalHBin .u64Xor (some (.u64 x)) (some (.u64 y)) = some (.u64 (x ^^^ y)) := rfl

@[simp] theorem evalHBin_u64Shl (x y : UInt64) :
    evalHBin .u64Shl (some (.u64 x)) (some (.u64 y)) = some (.u64 (x <<< y)) := rfl

@[simp] theorem evalHBin_u64Shr (x y : UInt64) :
    evalHBin .u64Shr (some (.u64 x)) (some (.u64 y)) = some (.u64 (x >>> y)) := rfl

@[simp] theorem evalHBin_u32Add (x y : UInt32) :
    evalHBin .u32Add (some (.u32 x)) (some (.u32 y)) = some (.u32 (x + y)) := rfl

@[simp] theorem evalHBin_u32Sub (x y : UInt32) :
    evalHBin .u32Sub (some (.u32 x)) (some (.u32 y)) = some (.u32 (x - y)) := rfl

@[simp] theorem evalHBin_u32And (x y : UInt32) :
    evalHBin .u32And (some (.u32 x)) (some (.u32 y)) = some (.u32 (x &&& y)) := rfl

@[simp] theorem evalHBin_u32Or (x y : UInt32) :
    evalHBin .u32Or (some (.u32 x)) (some (.u32 y)) = some (.u32 (x ||| y)) := rfl

@[simp] theorem evalHBin_u32Xor (x y : UInt32) :
    evalHBin .u32Xor (some (.u32 x)) (some (.u32 y)) = some (.u32 (x ^^^ y)) := rfl

@[simp] theorem evalHBin_u32Shl (x y : UInt32) :
    evalHBin .u32Shl (some (.u32 x)) (some (.u32 y)) = some (.u32 (x <<< y)) := rfl

@[simp] theorem evalHBin_u32Shr (x y : UInt32) :
    evalHBin .u32Shr (some (.u32 x)) (some (.u32 y)) = some (.u32 (x >>> y)) := rfl

@[simp] theorem evalDecEq_bool (x y : Bool) :
    evalDecEq .bool (some (.bool x)) (some (.bool y)) = some (x == y) := rfl

@[simp] theorem evalDecEq_u64 (x y : UInt64) :
    evalDecEq .u64 (some (.u64 x)) (some (.u64 y)) = some (x == y) := rfl

@[simp] theorem evalDecEq_u32 (x y : UInt32) :
    evalDecEq .u32 (some (.u32 x)) (some (.u32 y)) = some (x == y) := rfl

@[simp] theorem evalBeqByType_u64 (x y : UInt64) :
    evalBeqByType (.const `UInt64 .nil) (some (.u64 x)) (some (.u64 y)) = some (.bool (x == y)) := rfl

@[simp] theorem evalBeqByType_u32 (x y : UInt32) :
    evalBeqByType (.const `UInt32 .nil) (some (.u32 x)) (some (.u32 y)) = some (.bool (x == y)) := rfl

@[simp] theorem evalBeqByType_bool (x y : Bool) :
    evalBeqByType (.const `Bool .nil) (some (.bool x)) (some (.bool y)) = some (.bool (x == y)) := rfl

@[simp] theorem binU64Add_some (x y : UInt64) :
    binU64Add (some (.u64 x)) (some (.u64 y)) = some (.u64 (x + y)) := rfl

@[simp] theorem binU64Sub_some (x y : UInt64) :
    binU64Sub (some (.u64 x)) (some (.u64 y)) = some (.u64 (x - y)) := rfl

@[simp] theorem binU32Add_some (x y : UInt32) :
    binU32Add (some (.u32 x)) (some (.u32 y)) = some (.u32 (x + y)) := rfl

@[simp] theorem binU32Sub_some (x y : UInt32) :
    binU32Sub (some (.u32 x)) (some (.u32 y)) = some (.u32 (x - y)) := rfl

@[simp] theorem binBoolDecEq_some (x y : Bool) :
    binBoolDecEq (some (.bool x)) (some (.bool y)) = some (.bool (x == y)) := rfl

@[simp] theorem checkResultType_u64 (x : UInt64) :
    checkResultType (.const `UInt64 .nil) (some (.u64 x)) = some (.u64 x) := rfl

@[simp] theorem checkResultType_u32 (x : UInt32) :
    checkResultType (.const `UInt32 .nil) (some (.u32 x)) = some (.u32 x) := rfl

@[simp] theorem checkResultType_bool (b : Bool) :
    checkResultType (.const `Bool .nil) (some (.bool b)) = some (.bool b) := rfl

/-- Evaluates a fuel-bounded first-order pure kernel `Lean.Expr`.
    Every application arm enforces exact argument-list arity and canonical type/typeclass
    instances; unknown instances, over-applications, mismatched binder types, and bare `Prop`
    expressions (including `@Eq α a b`) fail closed to `none`. -/
def evalKernelExpr (env : List (Lean.Name × Lean.Expr)) (fuel : Nat) (bvars : List ExprVal)
    (e : Lean.Expr) : Option ExprVal :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match e with
    | .bvar idx => bvars[idx]?
    | .letE _ ty val body _ =>
      match evalKernelExpr env fuel bvars val with
      | some v =>
        if valMatchesTypeExpr ty v then
          evalKernelExpr env fuel (v :: bvars) body
        else
          none
      | none => none
    | .lam _ _ _ _ => none
    | .mdata _ inner => evalKernelExpr env fuel bvars inner
    | .const nm us =>
      match nm, us with
      | `Bool.true, .nil => some (.bool true)
      | `Bool.false, .nil => some (.bool false)
      | _, _ => none
    | .app _ _ =>
      let (head, args) := unfoldApps e []
      match head with
      | .const nm us =>
        match nm with
        | ``OfNat.ofNat => matchCanonicalOfNat us args
        | ``HAdd.hAdd | ``HSub.hSub | ``HAnd.hAnd | ``HOr.hOr | ``HXor.hXor
        | ``HShiftLeft.hShiftLeft | ``HShiftRight.hShiftRight =>
          match matchCanonicalHBin nm us args with
          | some (k, a, b) =>
            evalHBin k (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | none => none
        | ``BEq.beq =>
          match us, args with
          | [.zero], [ty, inst, a, b] =>
            if isCanonicalBeqInst ty inst then
              evalBeqByType ty (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
            else none
          | _, _ => none
        | ``ite =>
          match us, args with
          | [.succ .zero], [resTy, p, d, t, f] =>
            if isSupportedValueType resTy then
              match matchIteDecidable p d with
              | some (k, da, db) =>
                match evalDecEq k (evalKernelExpr env fuel bvars da) (evalKernelExpr env fuel bvars db) with
                | some true => checkResultType resTy (evalKernelExpr env fuel bvars t)
                | some false => checkResultType resTy (evalKernelExpr env fuel bvars f)
                | none => none
              | none => none
            else none
          | _, _ => none
        | ``instDecidableEqBool =>
          match us, args with
          | .nil, [a, b] =>
            binBoolDecEq (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _, _ => none
        | ``UInt64.add =>
          match us, args with
          | .nil, [a, b] =>
            binU64Add (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _, _ => none
        | ``UInt64.sub =>
          match us, args with
          | .nil, [a, b] =>
            binU64Sub (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _, _ => none
        | ``UInt32.add =>
          match us, args with
          | .nil, [a, b] =>
            binU32Add (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _, _ => none
        | ``UInt32.sub =>
          match us, args with
          | .nil, [a, b] =>
            binU32Sub (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _, _ => none
        | nm =>
          match us, args with
          | .nil, [a, b] =>
            match lookup env nm with
            | some (.lam _ ty0 (.lam _ ty1 body _) _) =>
              match evalKernelExpr env fuel bvars a, evalKernelExpr env fuel bvars b with
              | some va, some vb =>
                if valMatchesTypeExpr ty0 va && valMatchesTypeExpr ty1 vb then
                  evalKernelExpr env fuel [vb, va] body
                else
                  none
              | _, _ => none
            | _ => none
          | _, _ => none
      | _ => none
    | _ => none

/-- Two-argument first-order entry evaluator: checks both lambda binder domain types against the
    supplied `ExprVal` arguments (`UInt64`/`UInt32`/`Bool`), peels `fun a0 => fun a1 => body`,
    and binds de Bruijn `0 ↦ a1`, `1 ↦ a0`. -/
def evalPureExpr2 (env : List (Lean.Name × Lean.Expr)) (fuel : Nat) (fnExpr : Lean.Expr)
    (a0 a1 : ExprVal) : Option ExprVal :=
  match fnExpr with
  | .lam _ ty0 (.lam _ ty1 body _) _ =>
    if valMatchesTypeExpr ty0 a0 && valMatchesTypeExpr ty1 a1 then
      evalKernelExpr env fuel [a1, a0] body
    else
      none
  | _ => none

/-- One-step unfolding lemmas for `evalKernelExpr` on concrete constructors (prevents `simp` loops). -/
theorem evalKernelExpr_bvar (env : List (Lean.Name × Lean.Expr)) (fuel : Nat)
    (bvars : List ExprVal) (idx : Nat) :
    evalKernelExpr env (fuel + 1) bvars (.bvar idx) = bvars[idx]? := rfl

theorem evalKernelExpr_letE (env : List (Lean.Name × Lean.Expr)) (fuel : Nat)
    (bvars : List ExprVal) (n : Lean.Name) (ty val body : Lean.Expr) (nondep : Bool) :
    evalKernelExpr env (fuel + 1) bvars (.letE n ty val body nondep) =
      match evalKernelExpr env fuel bvars val with
      | some v => if valMatchesTypeExpr ty v then evalKernelExpr env fuel (v :: bvars) body else none
      | none => none := rfl

theorem evalKernelExpr_true (env : List (Lean.Name × Lean.Expr)) (fuel : Nat)
    (bvars : List ExprVal) :
    evalKernelExpr env (fuel + 1) bvars (.const `Bool.true .nil) = some (.bool true) := rfl

theorem evalKernelExpr_false (env : List (Lean.Name × Lean.Expr)) (fuel : Nat)
    (bvars : List ExprVal) :
    evalKernelExpr env (fuel + 1) bvars (.const `Bool.false .nil) = some (.bool false) := rfl

theorem evalKernelExpr_app (env : List (Lean.Name × Lean.Expr)) (fuel : Nat)
    (bvars : List ExprVal) (fn arg : Lean.Expr) :
    evalKernelExpr env (fuel + 1) bvars (.app fn arg) =
      let (head, args) := unfoldApps (.app fn arg) []
      match head with
      | .const nm us =>
        match nm with
        | ``OfNat.ofNat => matchCanonicalOfNat us args
        | ``HAdd.hAdd | ``HSub.hSub | ``HAnd.hAnd | ``HOr.hOr | ``HXor.hXor
        | ``HShiftLeft.hShiftLeft | ``HShiftRight.hShiftRight =>
          match matchCanonicalHBin nm us args with
          | some (k, a, b) =>
            evalHBin k (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | none => none
        | ``BEq.beq =>
          match us, args with
          | [.zero], [ty, inst, a, b] =>
            if isCanonicalBeqInst ty inst then
              evalBeqByType ty (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
            else none
          | _, _ => none
        | ``ite =>
          match us, args with
          | [.succ .zero], [resTy, p, d, t, f] =>
            if isSupportedValueType resTy then
              match matchIteDecidable p d with
              | some (k, da, db) =>
                match evalDecEq k (evalKernelExpr env fuel bvars da) (evalKernelExpr env fuel bvars db) with
                | some true => checkResultType resTy (evalKernelExpr env fuel bvars t)
                | some false => checkResultType resTy (evalKernelExpr env fuel bvars f)
                | none => none
              | none => none
            else none
          | _, _ => none
        | ``instDecidableEqBool =>
          match us, args with
          | .nil, [a, b] =>
            binBoolDecEq (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _, _ => none
        | ``UInt64.add =>
          match us, args with
          | .nil, [a, b] =>
            binU64Add (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _, _ => none
        | ``UInt64.sub =>
          match us, args with
          | .nil, [a, b] =>
            binU64Sub (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _, _ => none
        | ``UInt32.add =>
          match us, args with
          | .nil, [a, b] =>
            binU32Add (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _, _ => none
        | ``UInt32.sub =>
          match us, args with
          | .nil, [a, b] =>
            binU32Sub (evalKernelExpr env fuel bvars a) (evalKernelExpr env fuel bvars b)
          | _, _ => none
        | nm =>
          match us, args with
          | .nil, [a, b] =>
            match lookup env nm with
            | some (.lam _ ty0 (.lam _ ty1 body _) _) =>
              match evalKernelExpr env fuel bvars a, evalKernelExpr env fuel bvars b with
              | some va, some vb =>
                if valMatchesTypeExpr ty0 va && valMatchesTypeExpr ty1 vb then
                  evalKernelExpr env fuel [vb, va] body
                else
                  none
              | _, _ => none
            | _ => none
          | _, _ => none
      | _ => none := rfl

end LeanNative.Semantics.ExprDenote
