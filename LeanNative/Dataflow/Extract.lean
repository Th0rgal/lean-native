import Lean.Expr
import LeanNative.Dataflow.Algebra
import LeanNative.IR.LNIR0
import LeanNative.Dataflow.Syntax

namespace LeanNative.Dataflow
open Lean

namespace Extract

inductive Producer where
  | range
  | map (f : ScalarFn1)
  | zipWith (l r : ScalarFn1) (zip : ReduceOp)

inductive Kernel where
  | map (f : ScalarFn1)
  | foldl (xs : Producer) (seed : Expr) (step : ReduceOp)
  | scanl (seed : Expr) (step : ReduceOp)
  | pair (l r : Kernel)
  | unsupported (body : Expr)

inductive Value where
  | scalar (x : UInt64)
  | vector (xs : List UInt64)
  | pair (l r : Value)
  deriving DecidableEq

def words (n : UInt64) := (List.range n.toNat).map UInt64.ofNat

def literal? : Expr → Option UInt64
  | .app (.app (.app (.const `OfNat.ofNat [.zero]) (.const `UInt64 [])) (.lit (.natVal n)))
      (.app (.const `UInt64.instOfNat []) (.lit (.natVal m))) =>
    if n = m ∧ n < UInt64.size then some (UInt64.ofNat n) else none
  | _ => none

/-- Specialization closes the plan over its one runtime argument. -/
def extract : Kernel → Option (UInt64 → DataflowPlan)
  | .map f => some fun n => .rangeMap n f
  | .foldl xs seed op => do
    let z ← literal? seed
    return fun n => match xs with
      | .range => .rangeReduce n z op
      | .map f => .fusedMapReduce n z f op
      | .zipWith l r zip => .zipMapReduce n z l r zip op
  | .scanl seed op => do
    let z ← literal? seed
    return fun n => .prefixScan n z op
  | .pair l r => do
    let a ← extract l
    let b ← extract r
    return fun n => .taskPair (a n) (b n)
  | .unsupported _ => none

def stripMeta : Expr → Expr
  | .mdata _ e => stripMeta e
  | e => e

def isNatTy (e : Expr) : Bool := match stripMeta e with
  | .const `Nat [] => true
  | _ => false

def isRange : Expr → Bool
  | .app (.const `List.range []) (.app (.const `UInt64.toNat []) (.bvar 0)) => true
  | _ => false

def isIndex : Expr → Bool
  | .app (.const `UInt64.ofNat []) (.bvar 0) => true
  | _ => false

-- Sparse matches lower to Nat.hasNotBit, which uses nonconstructive bitwise recursion
-- in Lean 4.37. Use ordinary cases only for the matchers reachable from Certified.
set_option backward.match.sparseCases false in
/-- Peels an application spine into `(head, args)`. Proved equal to
`Semantics.ExprDenote.unfoldApps` in `ExtractProofs`. -/
def spine : Expr → List Expr → Expr × List Expr
  | .app f a, acc => spine f (a :: acc)
  | h, acc => (h, acc)

/-- The canonical `UInt64` word operators that extraction recognizes. -/
inductive WordBin where
  | u64Add | u64Sub | u64Xor
  deriving DecidableEq

set_option backward.match.sparseCases false in
/-- Canonical homogeneous `UInt64` `+`, `-`, `^^^` with the standard instances only. Proved to
agree with `Semantics.ExprDenote.matchCanonicalHBin` in `ExtractProofs`. -/
def canonicalBin : Name → List Level → List Expr → Option (WordBin × Expr × Expr)
  | `HAdd.hAdd, [.zero, .zero, .zero],
    [.const `UInt64 [], .const `UInt64 [], .const `UInt64 [],
     .app (.app (.const `instHAdd [.zero]) (.const `UInt64 [])) (.const `instAddUInt64 []), a, b] =>
    some (.u64Add, a, b)
  | `HSub.hSub, [.zero, .zero, .zero],
    [.const `UInt64 [], .const `UInt64 [], .const `UInt64 [],
     .app (.app (.const `instHSub [.zero]) (.const `UInt64 [])) (.const `instSubUInt64 []), a, b] =>
    some (.u64Sub, a, b)
  | `HXor.hXor, [.zero, .zero, .zero],
    [.const `UInt64 [], .const `UInt64 [], .const `UInt64 [],
     .app (.app (.const `instHXorOfXorOp [.zero]) (.const `UInt64 [])) (.const `instXorOpUInt64 []),
     a, b] =>
    some (.u64Xor, a, b)
  | _, _, _ => none

set_option backward.match.sparseCases false in
def mulArgs? (e : Expr) : Option (Expr × Expr) := match spine e [] with
  | (.const `HMul.hMul [.zero,.zero,.zero], [.const `UInt64 [], .const `UInt64 [],
      .const `UInt64 [], .app (.app (.const `instHMul [.zero]) (.const `UInt64 []))
        (.const `instMulUInt64 []), x, y]) => some (x, y)
  | _ => none

def isSquare (e : Expr) : Bool := match mulArgs? e with
  | some (x, y) => isIndex x && isIndex y
  | none => false

set_option backward.match.sparseCases false in
def binary? (e : Expr) : Option (WordBin × Expr × Expr) := match spine e [] with
  | (.const name us, args) => canonicalBin name us args
  | _ => none

/-- A syntax view only: keep the callback bodies and seed as raw expressions.
Products do not introduce a binder. -/
inductive Body where
  | map (term : Expr)
  | foldl (rhs seed : Expr)
  | pipeline (xs rhs seed : Expr)
  | scanl (rhs seed : Expr)
  | pair (left right : Body)
  | invalid

def isWord (e : Expr) : Bool := match stripMeta e with
  | .const `UInt64 [] => true
  | _ => false

def viewList (e : Expr) : Body := match spine e [] with
  | (.const `List.map [.zero,.zero], [t, .const `UInt64 [], .lam _ i term _, xs]) =>
    if isNatTy t && isNatTy i && isRange xs then .map term else .invalid
  | (.const name [.zero,.zero], [.const `UInt64 [], t,
      .lam _ (.const `UInt64 []) (.lam _ i rhs _) _, z, xs]) =>
    if isWord t then
      if name = `List.foldl ∧ isWord i then .pipeline xs rhs z else .invalid
    else if isNatTy t && isNatTy i && isRange xs then
      match name with
      | `List.foldl => .foldl rhs z
      | `List.scanl => .scanl rhs z
      | _ => .invalid
    else .invalid
  | _ => .invalid

def viewBody : Expr → Body
  | .mdata _ e => viewBody e
  | .app (.app (.app (.app (.const `Prod.mk [.zero,.zero]) _) _) l) r =>
    .pair (viewBody l) (viewBody r)
  | e => viewList e

def view (e : Expr) : Body := match stripMeta e with
  | .lam _ (.const `UInt64 []) body _ => viewBody body
  | _ => .invalid

def recognizeTerm (e : Expr) : Option ScalarFn1 :=
  if isIndex e then some .index else if isSquare e then some .square else
  match binary? e with
  | some (.u64Add, x, c) => if isSquare x then (literal? c).map ScalarFn1.squarePlus else none
  | _ => none

def recognizeStep (e : Expr) : Option (ReduceOp × Expr) := match binary? e with
  | some (.u64Add, .bvar 1, t) => some (.u64Add, t)
  | some (.u64Sub, .bvar 1, t) => some (.u64Sub, t)
  | _ => none

def producer : ScalarFn1 → Producer
  | .index => .range
  | f => .map f

set_option backward.match.sparseCases false in
/-- The meaning of a two-binder reducer callback, built only from the core recognizers above
(`.bvar 1` is the accumulator, `.bvar 0` the element). Unknown heads, noncanonical instances
and effects such as `dbgTrace` have no meaning. `ExtractProofs.callback_sound` relates it to
the ExprDenote source interpreter, so the core imports no semantics. -/
def callback : Nat → Expr → Option (UInt64 → UInt64 → UInt64)
  | 0, _ => none
  | fuel+1, e => match e with
    | .bvar 1 => some fun a _ => a
    | .bvar 0 => some fun _ b => b
    | _ => match binary? e with
      | some (k, x, y) => do
        let l ← callback fuel x
        let r ← callback fuel y
        match k with
        | .u64Add => return fun a b => l a b + r a b
        | .u64Sub => return fun a b => l a b - r a b
        | .u64Xor => return fun a b => ConstructiveBitwise.wXor (l a b) (r a b)
      | none => do
        let (x, y) ← mulArgs? e
        let l ← callback fuel x
        let r ← callback fuel y
        return fun a b => l a b * r a b

/-- A lookup is certified when every reducer it returns is the meaning of the callback. -/
def Certified (lookup : Expr → Option (UserMonoid UInt64)) : Prop :=
  ∀ e m, lookup e = some m → callback 8 e = some m.apply

/-- User reducers. `UserMonoid` carries the algebraic laws and `certified` ties each returned
reducer to the callback it replaces, so the public extractor cannot be handed an unsound
extension. -/
structure Reducers where
  lookup : Expr → Option (UserMonoid UInt64)
  certified : Certified lookup

def noExtensions : Reducers := ⟨fun _ => none, fun _ _ h => nomatch h⟩

def reducer (ext : Reducers) (e : Expr) : Option ReduceOp :=
  match ext.lookup e with
  | some m => some (.custom m.toCustomOp)
  | none => match binary? e with
    | some (.u64Add, .bvar 1, .bvar 0) => some .u64Add
    | some (.u64Sub, .bvar 1, .bvar 0) => some .u64Sub
    | some (.u64Xor, .bvar 1, .bvar 0) => some .u64Xor
    | none => match mulArgs? e with
      | some (.bvar 1, .bvar 0) => some .u64Mul
      | _ => none
    | _ => none

def recognizeMap (e : Expr) : Option ScalarFn1 := match spine e [] with
  | (.const `List.map [.zero,.zero], [t, .const `UInt64 [], .lam _ i term _, xs]) =>
    if isNatTy t && isNatTy i && isRange xs then recognizeTerm term else none
  | _ => none

def recognizeProducer (ext : Reducers) (e : Expr) : Option Producer :=
  match spine e [] with
  | (.const `List.zipWith [.zero,.zero,.zero], [.const `UInt64 [], .const `UInt64 [],
      .const `UInt64 [], .lam _ (.const `UInt64 []) (.lam _ (.const `UInt64 []) rhs _) _, l, r]) =>
    do return .zipWith (← recognizeMap l) (← recognizeMap r) (← reducer ext rhs)
  | _ => (recognizeMap e).map Producer.map

def recognizeBody (ext : Reducers) : Body → Option Kernel
  | .invalid => none
  | .pipeline xs rhs z => do
    let p ← recognizeProducer ext xs
    let op ← reducer ext rhs
    let _ ← literal? z
    return .foldl p z op
  | .map t => (recognizeTerm t).map Kernel.map
  | .foldl rhs z => do
    let (op, t) ← recognizeStep rhs
    let f ← recognizeTerm t
    let _ ← literal? z
    return .foldl (producer f) z op
  | .scanl rhs z => do
    let (op, t) ← recognizeStep rhs
    let _ ← literal? z
    if isIndex t then some (.scanl z op) else none
  | .pair l r => do return .pair (← recognizeBody ext l) (← recognizeBody ext r)

def recognize? (e : Expr) (ext := noExtensions) := recognizeBody ext (view e)

def extractExpr? (body : Expr) (n : UInt64) (ext := noExtensions) : Option DataflowPlan := do
  return (← extract (← recognize? body ext)) n

end Extract

/-- Original entry point used by G10 and the native demonstrator. User reducers must be
`Extract.Reducers`, which carry their `Certified` proof. -/
def extract (body : Expr) (n : UInt64) (ext := Extract.noExtensions) :=
  Extract.extractExpr? body n ext

open IR.LNIR0

/-- There is no closed LNIR0 lowering for arbitrary scalar closures.
Keep the original sequential program on both extraction success and failure. -/
def reify (original : Code) (_candidate : Option DataflowPlan) : Code := original

end LeanNative.Dataflow
