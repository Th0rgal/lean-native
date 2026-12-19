import Lean

/-!
Per-call elaborated-declaration observer.

Snapshot and stale-check only. A hit records what `runFrontend` elaborated
(module, binder 0, binder-shape `Nat → UInt64 → UInt64` with default
nondependent binders, full body and type, transitive local safe definitions
including `noinline`). It is not a compatibility or semantic claim.
Comparison is `Expr.equal` (binder names and `binderInfo`), never `BEq`.

Imported constants are recorded as opaque external names under a pinned
environment assumption. Their bodies are not read and no proof is claimed.
-/

namespace LeanNative.Countdown.Source

open Lean

def maxDeps : Nat := 64
def maxNodes : Nat := 4096
def maxDepth : Nat := 256

inductive Status where
  | ok
  | missing
  | partialDecl
  | opaqueDecl
  | unsafeDecl
  | notADefinition
  | binderMissing
  | typeMismatch
  | unresolvedMeta
  | freeVar
  | budgetDeps
  | budgetNodes
  | budgetDepth
  | cycle
  deriving BEq, Repr

def Status.isReject : Status → Bool
  | .ok => false
  | _ => true

inductive DepKind where
  | local
  | imported
  deriving BEq, Repr

/-- One recorded constant. Local safe defs carry the elaborated type and body.
Imported names are opaque external references: `body? = none` is an environment
assumption, not a proof that the constant has no value. -/
structure Dep where
  name : Name
  kind : DepKind
  noinline : Bool
  type? : Option Expr
  body? : Option Expr
  deriving Repr

structure Snapshot where
  module : Name
  decl : Name
  binderIndex : Nat
  binderName : Name
  binderInfo : BinderInfo
  binderType : Expr
  typeOk : Bool
  elaboratedType : Expr
  elaboratedBody : Expr
  rootNoinline : Bool
  deps : Array Dep
  status : Status
  deriving Repr

structure Budgets where
  deps : Nat := maxDeps
  nodes : Nat := maxNodes
  depth : Nat := maxDepth

def moduleOf (env : Environment) (decl : Name) : Name :=
  match env.getModuleIdxFor? decl with
  | some idx =>
    if h : idx.toNat < env.header.modules.size then
      env.header.modules[idx.toNat].module
    else
      env.mainModule
  | none => env.mainModule

def forallBinder0? (type : Expr) : Option (Name × BinderInfo × Expr) :=
  match type with
  | .forallE n d _ bi => some (n, bi, d)
  | _ => none

/-- Shape of `Nat → UInt64 → UInt64`: two default, nondependent binders.
Binder names are not part of the shape (hygienic renames stay accepted). -/
def typeShapeOk (type : Expr) : Bool :=
  match type with
  | .forallE _ d1 (.forallE _ d2 body .default) .default =>
    !d1.hasLooseBVars && !d2.hasLooseBVars
      && Expr.equal d1 (mkConst ``Nat)
      && Expr.equal d2 (mkConst ``UInt64)
      && Expr.equal body (mkConst ``UInt64)
  | _ => false

private def classify : ConstantInfo → Status
  | .defnInfo v =>
    match v.safety with
    | .safe => .ok
    | .partial => .partialDecl
    | .unsafe => .unsafeDecl
  | .opaqueInfo _ => .opaqueDecl
  | _ => .notADefinition

structure Walk where
  deps : Array Dep := #[]
  seen : NameSet := {}
  stack : NameSet := {}
  nodes : Nat := 0
  status : Status := .ok

def Walk.note (w : Walk) (s : Status) : Walk :=
  if w.status.isReject then w else { w with status := s }

/-- All syntactic nodes consume budget, including metadata and projections.
A recursive dependency consumes depth just like a syntactic child. -/
private def walkExpr (env : Environment) (budgets : Budgets) :
    Nat → Expr → Walk → Walk
  | 0, _, w => w.note .budgetDepth
  | depth + 1, e, w =>
    if w.status.isReject then w
    else if w.nodes >= budgets.nodes then w.note .budgetNodes
    else
      let w := { w with nodes := w.nodes + 1 }
      let visit := walkExpr env budgets depth
      match e with
      | .mvar _ => w.note .unresolvedMeta
      | .fvar _ => w.note .freeVar
      | .bvar _ | .sort _ | .lit _ => w
      | .app f a | .lam _ f a _ | .forallE _ f a _ => visit a (visit f w)
      | .letE _ t v b _ => visit b (visit v (visit t w))
      | .mdata _ b => visit b w
      | .proj n _ b => visit b (visit (mkConst n) w)
      | .const n _ =>
        if w.stack.contains n then w.note .cycle
        else if w.seen.contains n then w
        else if w.deps.size >= budgets.deps then w.note .budgetDeps
        else
          match env.find? n with
          | none => w.note .missing
          | some ci =>
            let noinline := Compiler.hasNoInlineAttribute env n
            let seen := w.seen.insert n
            if (env.getModuleIdxFor? n).isSome then
              { w with seen, deps := w.deps.push ⟨n, .imported, noinline, none, none⟩ }
            else
              match ci with
              | .defnInfo v =>
                if v.safety != .safe then w.note (classify ci)
                else if v.value.hasMVar || v.type.hasMVar then w.note .unresolvedMeta
                else if v.value.hasFVar || v.type.hasFVar then w.note .freeVar
                else
                  let localDep : Dep := ⟨n, .local, noinline, some v.type, some v.value⟩
                  let start := { w with seen, stack := w.stack.insert n, deps := w.deps.push localDep }
                  let result := visit v.value (visit v.type start)
                  { result with stack := w.stack }
              | _ => w.note (classify ci)

private def exprOptionEq : Option Expr → Option Expr → Bool
  | some p, some q => Expr.equal p q
  | none, none => true
  | _, _ => false

private def depEqual (x y : Dep) : Bool :=
  x.name == y.name && x.kind == y.kind && x.noinline == y.noinline &&
    exprOptionEq x.type? y.type? && exprOptionEq x.body? y.body?

def observe (env : Environment) (decl : Name) (budgets : Budgets := {}) : Snapshot :=
  let module := moduleOf env decl
  let fail (status : Status) : Snapshot := {
    module, decl
    binderIndex := 0
    binderName := .anonymous
    binderInfo := .default
    binderType := mkConst ``Nat
    typeOk := false
    elaboratedType := mkConst ``Unit
    elaboratedBody := mkConst ``Unit
    rootNoinline := false
    deps := #[]
    status
  }
  match env.find? decl with
  | none => fail .missing
  | some ci =>
    let status0 := if (env.getModuleIdxFor? decl).isSome then Status.notADefinition
                   else if budgets.deps == 0 then Status.budgetDeps else classify ci
    let rootNoinline := Compiler.hasNoInlineAttribute env decl
    match ci with
    | .defnInfo v =>
      let body := v.value
      match forallBinder0? v.type with
      | none =>
        { fail (if status0.isReject then status0 else .binderMissing) with
          elaboratedType := v.type
          elaboratedBody := body
          rootNoinline }
      | some (bname, binfo, btype) =>
        let openStatus : Status :=
          if body.hasMVar || v.type.hasMVar then .unresolvedMeta
          else if body.hasFVar || v.type.hasFVar then .freeVar
          else .ok
        let seed : Walk := {
          deps := #[{
            name := decl
            kind := .local
            noinline := rootNoinline
            type? := some v.type
            body? := some body
          }]
          seen := NameSet.empty.insert decl
          stack := NameSet.empty.insert decl
          nodes := 0
          status := .ok
        }
        let walked :=
          let w := walkExpr env budgets budgets.depth v.type seed
          let w := walkExpr env budgets budgets.depth body w
          { w with stack := w.stack.erase decl }
        let status :=
          if status0.isReject then status0
          else if openStatus.isReject then openStatus
          else walked.status
        let typeOk := typeShapeOk v.type
        let status :=
          if status.isReject then status
          else if typeOk then .ok
          else .typeMismatch
        {
          module, decl
          binderIndex := 0
          binderName := bname
          binderInfo := binfo
          binderType := btype
          typeOk
          elaboratedType := v.type
          elaboratedBody := body
          rootNoinline
          deps := if status matches .ok then walked.deps else #[]
          status
        }
    | _ =>
      fail (if status0.isReject then status0 else .notADefinition)

def sameSnapshot (a b : Snapshot) : Bool :=
  a.status == .ok && b.status == .ok
    && a.module == b.module
    && a.decl == b.decl
    && a.binderIndex == b.binderIndex
    && a.binderName == b.binderName
    && a.binderInfo == b.binderInfo
    && Expr.equal a.binderType b.binderType
    && a.typeOk == b.typeOk
    && Expr.equal a.elaboratedType b.elaboratedType
    && Expr.equal a.elaboratedBody b.elaboratedBody
    && a.rootNoinline == b.rootNoinline
    && a.deps.size == b.deps.size
    && (a.deps.zip b.deps).all fun (x, y) => depEqual x y

end LeanNative.Countdown.Source
