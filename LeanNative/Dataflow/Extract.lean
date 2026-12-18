import Lean.Expr
import LeanNative.Dataflow.Algebra
import LeanNative.IR.LNIR0
import LeanNative.Dataflow.Syntax
import LeanNative.Semantics.ExprDenote

namespace LeanNative.Dataflow
open Lean

namespace Extract

/-- Only the scalar leaves use Lean expressions. The range argument is binder zero. -/
abbrev Env := Expr → Option UInt64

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

def Producer.values (xs : List UInt64) : Producer → List UInt64
  | .range => xs
  | .map f => xs.map f.eval
  | .zipWith l r zip => List.zipWith zip.eval (xs.map l.eval) (xs.map r.eval)

/-- Materializing source semantics, before any elimination of producers. -/
def SourceEval : Kernel → Env → Option Value
  | .map f, e => do return .vector ((words (← e (.bvar 0))).map f.eval)
  | .foldl xs z op, e => do
    return .scalar ((xs.values (words (← e (.bvar 0)))).foldl op.eval (← e z))
  | .scanl z op, e => do return .vector ((words (← e (.bvar 0))).scanl op.eval (← e z))
  | .pair l r, e => do return .pair (← SourceEval l e) (← SourceEval r e)
  | .unsupported _, _ => none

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

open Semantics.ExprDenote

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

def mulArgs? (e : Expr) : Option (Expr × Expr) := match unfoldApps e [] with
  | (.const `HMul.hMul [.zero,.zero,.zero], [.const `UInt64 [], .const `UInt64 [],
      .const `UInt64 [], .app (.app (.const `instHMul [.zero]) (.const `UInt64 []))
        (.const `instMulUInt64 []), x, y]) => some (x, y)
  | _ => none

def isSquare (e : Expr) : Bool := match mulArgs? e with
  | some (x, y) => isIndex x && isIndex y
  | none => false

def binary? (e : Expr) : Option (HBinKind × Expr × Expr) := match unfoldApps e [] with
  | (.const name us, args) => matchCanonicalHBin name us args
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

def viewList (e : Expr) : Body := match unfoldApps e [] with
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

/-- Source-side primitive interpretation. Only ExprDenote's canonical
application and instance checks are shared with recognition. -/
def sourceStrip : Expr → Expr
  | .mdata _ e => sourceStrip e
  | e => e

def sourceIndex : Expr → Bool
  | .app (.const `UInt64.ofNat []) (.bvar 0) => true
  | _ => false

def sourceMul (e : Expr) : Option (Expr × Expr) := match unfoldApps e [] with
  | (.const `HMul.hMul [.zero,.zero,.zero], [.const `UInt64 [], .const `UInt64 [],
      .const `UInt64 [], .app (.app (.const `instHMul [.zero]) (.const `UInt64 []))
        (.const `instMulUInt64 []), x, y]) => some (x, y)
  | _ => none

def sourceBin (e : Expr) : Option (HBinKind × Expr × Expr) := match unfoldApps e [] with
  | (.const name us, args) => matchCanonicalHBin name us args
  | _ => none

def sourceWord (e : Expr) : Bool := match sourceStrip e with
  | .const `UInt64 [] => true
  | _ => false

abbrev Binary := UInt64 → UInt64 → UInt64

/-- A pure word expression under two binders. Both operands must denote
even for an empty input. Unknown calls and noncanonical instances fail. -/
def scalar : Nat → Expr → Option Binary
  | 0, _ => none
  | fuel+1, e => match e with
    | .bvar 1 => some fun a _ => a
    | .bvar 0 => some fun _ b => b
    | _ => match sourceBin e with
      | some (kind, x, y) => do
        let l ← scalar fuel x
        let r ← scalar fuel y
        match kind with
        | .u64Add => return fun a b => l a b + r a b
        | .u64Sub => return fun a b => l a b - r a b
        | .u64Xor => return fun a b => l a b ^^^ r a b
        | _ => none
      | none => do
        let (x,y) ← sourceMul e
        let l ← scalar fuel x
        let r ← scalar fuel y
        return fun a b => l a b * r a b

/-- Extensions prove the callback's meaning in addition to the algebraic laws.
No declaration-name oracle or trusted registration flag. -/
structure Reducers where
  lookup : Expr → Option (UserMonoid UInt64)
  sound : ∀ e m, lookup e = some m → scalar 8 e = some m.apply

def noExtensions : Reducers := ⟨fun _ => none, by intros; contradiction⟩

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

def recognizeMap (e : Expr) : Option ScalarFn1 := match unfoldApps e [] with
  | (.const `List.map [.zero,.zero], [t, .const `UInt64 [], .lam _ i term _, xs]) =>
    if isNatTy t && isNatTy i && isRange xs then recognizeTerm term else none
  | _ => none

def recognizeProducer (ext : Reducers) (e : Expr) : Option Producer :=
  match unfoldApps e [] with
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

/-- Interpret the two operands of canonical multiplication under the index binder. -/
def evalMul (e : Expr) : Option (UInt64 → UInt64) := match sourceMul e with
  | some (x, y) => if sourceIndex x && sourceIndex y then some (fun i => i * i) else none
  | none => none

def evalTerm (e : Expr) (env : Env) : Option (UInt64 → UInt64) :=
  if sourceIndex e then some id else match evalMul e with
  | some f => some f
  | none => match sourceBin e with
    | some (.u64Add, x, c) => do
      let f ← evalMul x
      let k ← env c
      return fun i => f i + k
    | _ => none

/-- The left operand must read the outer (accumulator) binder, not the index. -/
def evalStep (e : Expr) : Option ((UInt64 → UInt64 → UInt64) × Expr) :=
  match sourceBin e with
  | some (.u64Add, .bvar 1, t) => some ((· + ·), t)
  | some (.u64Sub, .bvar 1, t) => some ((· - ·), t)
  | _ => none

def evalRange (xs : Expr) (env : Env) : Option (List Nat) := match xs with
  | .app (.const `List.range []) (.app (.const `UInt64.toNat []) arg) => do
    return List.range (← env arg).toNat
  | _ => none

def evalMap (e : Expr) (env : Env) : Option (List UInt64) := match unfoldApps e [] with
  | (.const `List.map [.zero,.zero], [_, _, .lam _ _ term _, xs]) => do
    let f ← evalTerm term env
    return (← evalRange xs env).map fun i => f (UInt64.ofNat i)
  | _ => none

def evalProducer (e : Expr) (env : Env) : Option (List UInt64) :=
  match unfoldApps e [] with
  | (.const `List.zipWith [.zero,.zero,.zero], [_, _, _,
      .lam _ _ (.lam _ _ rhs _) _, l, r]) =>
    do return List.zipWith (← scalar 8 rhs) (← evalMap l env) (← evalMap r env)
  | _ => evalMap e env

def evalPipeline (xs rhs z : Expr) (env : Env) : Option Value := do
  return .scalar ((← evalProducer xs env).foldl (← scalar 8 rhs) (← env z))

/-- Execute the callback on each range element, without factoring a producer out of it. -/
def evalBody : Body → Env → Option Value
  | .invalid, _ => none
  | .pipeline xs rhs z, env => evalPipeline xs rhs z env
  | .map t, env => do
    let f ← evalTerm t env
    return .vector ((List.range (← env (.bvar 0)).toNat).map fun i => f (UInt64.ofNat i))
  | .foldl rhs z, env => do
    let (op, t) ← evalStep rhs
    let f ← evalTerm t env
    return .scalar ((List.range (← env (.bvar 0)).toNat).foldl
      (fun a i => op a (f (UInt64.ofNat i))) (← env z))
  | .scanl rhs z, env => do
    let (op, t) ← evalStep rhs
    let f ← evalTerm t env
    return .vector (((List.range (← env (.bvar 0)).toNat).map UInt64.ofNat).scanl
      (fun a i => op a (f i)) (← env z))
  | .pair l r, env => do return .pair (← evalBody l env) (← evalBody r env)

/-- Source interpretation of list applications. ExprDenote supplies the application
spine, scalar environment and canonical arithmetic. This extension supplies
List operations and UInt64 multiplication outside ExprDenote's scalar fragment. -/
def evalList (e : Expr) (env : Env) : Option Value := match unfoldApps e [] with
  | (.const `List.map [.zero,.zero], [_, _, .lam _ _ term _, xs]) => do
    let f ← evalTerm term env
    return .vector ((← evalRange xs env).map fun i => f (UInt64.ofNat i))
  | (.const name [.zero,.zero], [_, t, .lam _ _ (.lam _ _ rhs _) _, z, xs]) =>
    match name with
    | `List.foldl => if sourceWord t then evalPipeline xs rhs z env else do
      let (op, t) ← evalStep rhs
      let f ← evalTerm t env
      return .scalar ((← evalRange xs env).foldl
        (fun a i => op a (f (UInt64.ofNat i))) (← env z))
    | `List.scanl => do
      let (op, t) ← evalStep rhs
      let f ← evalTerm t env
      return .vector (((← evalRange xs env).map UInt64.ofNat).scanl
        (fun a i => op a (f i)) (← env z))
    | _ => none
  | _ => none

def evalRaw (env : Env) : Expr → Option Value
  | .mdata _ e => evalRaw env e
  | .app (.app (.app (.app (.const `Prod.mk [.zero,.zero]) _) _) l) r => do
    return .pair (← evalRaw env l) (← evalRaw env r)
  | e => evalList e env

def evalRecognizedExpr (e : Expr) (env : Env) := match sourceStrip e with
  | .lam _ (.const `UInt64 []) body _ => evalRaw env body
  | _ => none

def extractExpr? (body : Expr) (n : UInt64) (ext := noExtensions) : Option DataflowPlan := do
  return (← extract (← recognize? body ext)) n

end Extract

/-- Original entry point used by G10 and the native demonstrator. -/
def extract (body : Expr) (n : UInt64) (ext := Extract.noExtensions) :=
  Extract.extractExpr? body n ext

open IR.LNIR0

/-- There is no closed LNIR0 lowering for arbitrary scalar closures.
Keep the original sequential program on both extraction success and failure. -/
def reify (original : Code) (_candidate : Option DataflowPlan) : Code := original

end LeanNative.Dataflow
