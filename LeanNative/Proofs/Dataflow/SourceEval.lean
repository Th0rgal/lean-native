import LeanNative.Dataflow.Extract
import LeanNative.Semantics.ExprDenote

/-! Source semantics of the extracted fragment. The core extractor in
`LeanNative.Dataflow.Extract` only recognizes syntax; everything that interprets a source
expression lives here, outside the compiler's import closure. -/

namespace LeanNative.Dataflow.Extract
open Lean Semantics.ExprDenote

/-- Only the scalar leaves use Lean expressions. The range argument is binder zero. -/
abbrev Env := Expr → Option UInt64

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

/-- Source-side primitive interpretation. Application spines and canonical arithmetic are
ExprDenote's own; `ExtractProofs` relates the core recognizer's copies to them. -/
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

/-- An extension is sound when every reducer it returns is the meaning of the callback.
No declaration-name oracle or trusted registration flag: soundness theorems take this proof. -/
def Reducers.Sound (ext : Reducers) : Prop :=
  ∀ e m, ext.lookup e = some m → scalar 8 e = some m.apply

theorem noExtensions_sound : noExtensions.Sound := fun _ _ h => nomatch h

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

end LeanNative.Dataflow.Extract
