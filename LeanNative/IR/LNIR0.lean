import LeanNative.IR.Types

/-!
# Clean-Room `LNIR0` Intermediate Representation (`LeanNative.IR.LNIR0`)

Compact ANF compiler IR corresponding 1-to-1 with impure LCNF (`Lean.Compiler.LCNF`) plus
entry / loop-header read-only pre-mutation `guard`:
1. `letLit` — scalar words, tagged immediates (nullary constructors), and erased `unit`
2. `letOp` — pure scalar arithmetic/bitwise/comparison/cast/select, box/unbox, and `HeapObj` projections
3. `alloc` — allocate a fresh reference-counted `HeapObj` (`rc = 1`)
4. `reuse` — Perceus conditional in-place `HeapObj` reuse when `rc == 1` (falling back to `rcDec` + `alloc` when shared)
5. `rcInc` — increment reference count on heap objects (no-op on scalars/immediates)
6. `rcDec` — decrement reference count on heap objects (freeing and dropping children at `0`)
7. `call` — direct ANF function or runtime-shim call
8. `cases` — native LCNF multi-way constructor / literal switch with optional `default?`
9. `jp` — lexically scoped LCNF join-point declaration (including loop headers)
10. `jmp` — tail jump to an in-scope join point
11. `guard` — read-only pre-mutation guard (`if cond then fast else refFallback`, zero rollback)
12. `ret` / `unreachable` — ANF block terminators

Zero EVM `U256` / `storage*` constructors and zero GPU stencil bloat.
-/

namespace LeanNative.IR.LNIR0

open LeanNative.IR

/-- Scalar or tagged-immediate literal in `LNIR0`. -/
inductive Lit where
  | word (ty : ScalarTy) (bits : BitVec 64)
  | imm (tag : Nat)
  | unit
  deriving Repr, DecidableEq, Inhabited, BEq

namespace Lit

def normalized : Lit → Lit
  | .word ty bits => .word ty (ty.clamp bits)
  | .imm tag => .imm tag
  | .unit => .unit

end Lit

/-- Pure primitive operations in `LNIR0` (scalar ALU, casts, boxing, and read-only `HeapObj` queries). -/
inductive PrimOp where
  | copy
  | add (ty : ScalarTy)
  | sub (ty : ScalarTy)
  | mul (ty : ScalarTy)
  | udiv (ty : ScalarTy)
  | urem (ty : ScalarTy)
  | sdiv (ty : ScalarTy)
  | srem (ty : ScalarTy)
  | band (ty : ScalarTy)
  | bor (ty : ScalarTy)
  | bxor (ty : ScalarTy)
  | shl (ty : ScalarTy)
  | lshr (ty : ScalarTy)
  | ashr (ty : ScalarTy)
  | eq (ty : ScalarTy)
  | ne (ty : ScalarTy)
  | ult (ty : ScalarTy)
  | ule (ty : ScalarTy)
  | slt (ty : ScalarTy)
  | sle (ty : ScalarTy)
  | not (ty : ScalarTy)
  | neg (ty : ScalarTy)
  | zext (fromTy toTy : ScalarTy)
  | sext (fromTy toTy : ScalarTy)
  | trunc (fromTy toTy : ScalarTy)
  | select (ty : ScalarTy)
  /-- Immediate scalar boxing (`ty.bits ≤ 32` on 64-bit platforms; 64-bit boxing lowers to `.alloc`). -/
  | box (ty : ScalarTy)
  /-- Immediate scalar unboxing (`ty.bits ≤ 32` on 64-bit platforms; 64-bit unboxing lowers to `.projScalar`). -/
  | unbox (ty : ScalarTy)
  | projObj (idx : Nat)
  /-- Read scalar `ty` at byte offset `byteOff` from `m_objs[0]` (`objs.length * 8 + scalarOffset`). -/
  | projScalar (byteOff : Nat) (ty : ScalarTy)
  | ctorTag
  | isShared
  /-- Address of the C function `sym` as a `lean_object*`-sized pointer (closure code pointer for `.pap`).
      `sym` must be a local declaration or appear in `Module.externSigs`. -/
  | fnAddr (sym : String)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Pure, read-only pre-mutation guard condition evaluated on `(VarEnv, Heap)` via `evalGuard : Option Bool`.
    Never mutates heap state (zero rollback on `false`); unbound, ill-typed, or dangling operands return `none`
    (requiring caller-proved `(evalGuard cond env h).isSome = true` in `RefinesOn.guard_intro`). -/
inductive GuardCond where
  | constBool (b : Bool)
  | varTrue (v : VarId)
  | wordEq (ty : ScalarTy) (a b : VarId)
  | wordUlt (ty : ScalarTy) (a b : VarId)
  | nonZero (ty : ScalarTy) (v : VarId)
  | hasTag (v : VarId) (tag : Nat)
  | isUniqueObj (v : VarId)
  | ptrDisjoint (a b : VarId)
  | conj (g1 g2 : GuardCond)
  deriving Repr, DecidableEq, Inhabited, BEq

namespace GuardCond

/-- Canonical exhaustive variable collector for `GuardCond` (zero catch-all wildcards). -/
def readVars : GuardCond → List VarId
  | .constBool _ => []
  | .varTrue v => [v]
  | .wordEq _ a b => [a, b]
  | .wordUlt _ a b => [a, b]
  | .nonZero _ v => [v]
  | .hasTag v _ => [v]
  | .isUniqueObj v => [v]
  | .ptrDisjoint a b => [a, b]
  | .conj g1 g2 => g1.readVars ++ g2.readVars

def renameVars (ρ : VarId → VarId) : GuardCond → GuardCond
  | .constBool b => .constBool b
  | .varTrue v => .varTrue (ρ v)
  | .wordEq ty a b => .wordEq ty (ρ a) (ρ b)
  | .wordUlt ty a b => .wordUlt ty (ρ a) (ρ b)
  | .nonZero ty v => .nonZero ty (ρ v)
  | .hasTag v tag => .hasTag (ρ v) tag
  | .isUniqueObj v => .isUniqueObj (ρ v)
  | .ptrDisjoint a b => .ptrDisjoint (ρ a) (ρ b)
  | .conj g1 g2 => .conj (g1.renameVars ρ) (g2.renameVars ρ)

end GuardCond

/-- Parameter of a top-level `LNIR0` declaration or scoped join point. -/
structure Param where
  id     : VarId
  name   : String := ""
  ty     : LNIRType
  borrow : Bool := false
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Case alternative in `LNIR0.Code.cases`.
    - `ctorAlt`: matches constructor tag `tag` (binding `objBinds` to `HeapObj.objs` and
      `scalarBinds` to `HeapObj.scalars` when non-empty, or leaving projections explicit in `body`).
    - `litAlt`: matches scalar/immediate literal `lit`. -/
inductive Alt (Code : Type) where
  | ctorAlt (tag : Nat) (objBinds : List VarId) (scalarBinds : List (VarId × ScalarTy)) (body : Code)
  | litAlt (lit : Lit) (body : Code)
  deriving Repr, Inhabited

/-- Clean-room `LNIR0` ANF code representation. -/
inductive Code where
  | letLit (dst : VarId) (ty : LNIRType) (lit : Lit) (k : Code)
  | letOp  (dst : VarId) (ty : LNIRType) (op : PrimOp) (args : List VarId) (k : Code)
  | alloc  (dst : VarId) (tag : Nat) (objs : List VarId) (scalars : List (VarId × ScalarTy)) (k : Code)
  | reuse  (dst : VarId) (slot : VarId) (tag : Nat) (objs : List VarId) (scalars : List (VarId × ScalarTy)) (k : Code)
  | rcInc  (src : VarId) (n : Nat) (k : Code)
  | rcDec  (src : VarId) (n : Nat) (k : Code)
  | call   (dst : VarId) (ty : LNIRType) (callee : String) (args : List VarId) (k : Code)
  | cases  (scrut : VarId) (alts : List (Alt Code)) (default? : Option Code)
  | jp     (id : JoinPointId) (params : List Param) (body : Code) (k : Code)
  | jmp    (id : JoinPointId) (args : List VarId)
  | guard  (cond : GuardCond) (fast : Code) (refFallback : Code)
  | ret    (src : VarId)
  | unreachable
  deriving Repr, Inhabited

namespace Code

mutual

def exactEqAlt : Alt Code → Alt Code → Bool
  | .ctorAlt t1 ob1 sb1 b1, .ctorAlt t2 ob2 sb2 b2 =>
    t1 == t2 && ob1 == ob2 && sb1 == sb2 && exactEq b1 b2
  | .litAlt l1 b1, .litAlt l2 b2 =>
    l1 == l2 && exactEq b1 b2
  | .ctorAlt .., .litAlt .. => false
  | .litAlt .., .ctorAlt .. => false

def exactEqAltList : List (Alt Code) → List (Alt Code) → Bool
  | [], [] => true
  | a1 :: r1, a2 :: r2 => exactEqAlt a1 a2 && exactEqAltList r1 r2
  | [], _ :: _ => false
  | _ :: _, [] => false

def exactEqOpt : Option Code → Option Code → Bool
  | none, none => true
  | some c1, some c2 => exactEq c1 c2
  | none, some _ => false
  | some _, none => false

/-- Exact structural equality on `LNIR0.Code` preserving all type annotations and parameter borrow flags. -/
def exactEq : Code → Code → Bool
  | .letLit d1 t1 l1 k1, .letLit d2 t2 l2 k2 =>
    d1 == d2 && t1 == t2 && l1 == l2 && exactEq k1 k2
  | .letOp d1 t1 o1 a1 k1, .letOp d2 t2 o2 a2 k2 =>
    d1 == d2 && t1 == t2 && o1 == o2 && a1 == a2 && exactEq k1 k2
  | .alloc d1 tg1 ob1 sc1 k1, .alloc d2 tg2 ob2 sc2 k2 =>
    d1 == d2 && tg1 == tg2 && ob1 == ob2 && sc1 == sc2 && exactEq k1 k2
  | .reuse d1 s1 tg1 ob1 sc1 k1, .reuse d2 s2 tg2 ob2 sc2 k2 =>
    d1 == d2 && s1 == s2 && tg1 == tg2 && ob1 == ob2 && sc1 == sc2 && exactEq k1 k2
  | .rcInc s1 n1 k1, .rcInc s2 n2 k2 =>
    s1 == s2 && n1 == n2 && exactEq k1 k2
  | .rcDec s1 n1 k1, .rcDec s2 n2 k2 =>
    s1 == s2 && n1 == n2 && exactEq k1 k2
  | .call d1 t1 fn1 a1 k1, .call d2 t2 fn2 a2 k2 =>
    d1 == d2 && t1 == t2 && fn1 == fn2 && a1 == a2 && exactEq k1 k2
  | .cases sc1 al1 df1, .cases sc2 al2 df2 =>
    sc1 == sc2 && exactEqAltList al1 al2 && exactEqOpt df1 df2
  | .jp j1 p1 b1 k1, .jp j2 p2 b2 k2 =>
    j1 == j2 && p1 == p2 && exactEq b1 b2 && exactEq k1 k2
  | .jmp j1 a1, .jmp j2 a2 =>
    j1 == j2 && a1 == a2
  | .guard c1 f1 r1, .guard c2 f2 r2 =>
    c1 == c2 && exactEq f1 f2 && exactEq r1 r2
  | .ret v1, .ret v2 => v1 == v2
  | .unreachable, .unreachable => true
  | .letLit .., _ | .letOp .., _ | .alloc .., _ | .reuse .., _
  | .rcInc .., _ | .rcDec .., _ | .call .., _ | .cases .., _
  | .jp .., _ | .jmp .., _ | .guard .., _ | .ret .., _ | .unreachable, _ => false

end

instance : BEq Code := ⟨exactEq⟩

mutual

def calleesAlt : Alt Code → List String
  | .ctorAlt _ _ _ body => callees body
  | .litAlt _ body => callees body

def calleesAltList : List (Alt Code) → List String
  | [] => []
  | a :: rest => calleesAlt a ++ calleesAltList rest

/-- Canonical exhaustive call collector over every `Code` constructor (zero catch-all wildcards). -/
def callees : Code → List String
  | .letLit _ _ _ k => callees k
  | .letOp _ _ _ _ k => callees k
  | .alloc _ _ _ _ k => callees k
  | .reuse _ _ _ _ _ k => callees k
  | .rcInc _ _ k => callees k
  | .rcDec _ _ k => callees k
  | .call _ _ fn _ k => fn :: callees k
  | .cases _ alts default? =>
    calleesAltList alts ++ (match default? with | some d => callees d | none => [])
  | .jp _ _ body k => callees body ++ callees k
  | .jmp _ _ => []
  | .guard _ fast refFallback => callees fast ++ callees refFallback
  | .ret _ => []
  | .unreachable => []

end

mutual

def maxVarAlt : Alt Code → Nat
  | .ctorAlt _ ob sb body =>
    let mOb := ob.foldl max 0
    let mSb := sb.foldl (fun acc (v, _) => max acc v) 0
    max (max mOb mSb) (maxVar body)
  | .litAlt _ body => maxVar body

def maxVarAltList : List (Alt Code) → Nat
  | [] => 0
  | a :: rest => max (maxVarAlt a) (maxVarAltList rest)

/-- Highest `VarId` appearing anywhere in `Code` (used for capture-free fresh renaming). -/
def maxVar : Code → Nat
  | .letLit dst _ _ k => max dst (maxVar k)
  | .letOp dst _ _ args k => max dst (max (args.foldl max 0) (maxVar k))
  | .alloc dst _ objs scalars k =>
    let m1 := max dst (objs.foldl max 0)
    let m2 := scalars.foldl (fun acc (v, _) => max acc v) m1
    max m2 (maxVar k)
  | .reuse dst slot _ objs scalars k =>
    let m1 := max (max dst slot) (objs.foldl max 0)
    let m2 := scalars.foldl (fun acc (v, _) => max acc v) m1
    max m2 (maxVar k)
  | .rcInc src _ k => max src (maxVar k)
  | .rcDec src _ k => max src (maxVar k)
  | .call dst _ _ args k => max dst (max (args.foldl max 0) (maxVar k))
  | .cases scrut alts default? =>
    let md := match default? with | some d => maxVar d | none => 0
    max scrut (max (maxVarAltList alts) md)
  | .jp _ params body k =>
    let mp := params.foldl (fun acc p => max acc p.id) 0
    max mp (max (maxVar body) (maxVar k))
  | .jmp _ args => args.foldl max 0
  | .guard cond fast refFallback =>
    max (cond.readVars.foldl max 0) (max (maxVar fast) (maxVar refFallback))
  | .ret src => src
  | .unreachable => 0

end

mutual

def maxJpAlt : Alt Code → Nat
  | .ctorAlt _ _ _ body => maxJp body
  | .litAlt _ body => maxJp body

def maxJpAltList : List (Alt Code) → Nat
  | [] => 0
  | a :: rest => max (maxJpAlt a) (maxJpAltList rest)

/-- Highest `JoinPointId` appearing anywhere in `Code`. -/
def maxJp : Code → Nat
  | .letLit _ _ _ k => maxJp k
  | .letOp _ _ _ _ k => maxJp k
  | .alloc _ _ _ _ k => maxJp k
  | .reuse _ _ _ _ _ k => maxJp k
  | .rcInc _ _ k => maxJp k
  | .rcDec _ _ k => maxJp k
  | .call _ _ _ _ k => maxJp k
  | .cases _ alts default? =>
    max (maxJpAltList alts) (match default? with | some d => maxJp d | none => 0)
  | .jp id _ body k => max id (max (maxJp body) (maxJp k))
  | .jmp id _ => id
  | .guard _ fast refFallback => max (maxJp fast) (maxJp refFallback)
  | .ret _ => 0
  | .unreachable => 0

end

mutual

def usesVarAlt (x : VarId) : Alt Code → Bool
  | .ctorAlt _ ob sb body =>
    if ob.contains x || sb.any (·.1 == x) then false else usesVar x body
  | .litAlt _ body => usesVar x body

def usesVarAltList (x : VarId) : List (Alt Code) → Bool
  | [] => false
  | a :: rest => usesVarAlt x a || usesVarAltList x rest

/-- Conservative free-variable occurrence check in `Code` (exhaustively matching all constructors). -/
def usesVar (x : VarId) : Code → Bool
  | .letLit dst _ _ k => if dst == x then false else usesVar x k
  | .letOp dst _ _ args k => args.contains x || (if dst == x then false else usesVar x k)
  | .alloc dst _ objs scalars k =>
    objs.contains x || scalars.any (·.1 == x) || (if dst == x then false else usesVar x k)
  | .reuse dst slot _ objs scalars k =>
    slot == x || objs.contains x || scalars.any (·.1 == x) || (if dst == x then false else usesVar x k)
  | .rcInc src _ k => src == x || usesVar x k
  | .rcDec src _ k => src == x || usesVar x k
  | .call dst _ _ args k => args.contains x || (if dst == x then false else usesVar x k)
  | .cases scrut alts default? =>
    scrut == x || usesVarAltList x alts || (match default? with | some d => usesVar x d | none => false)
  | .jp _ params body k =>
    let shadowed := params.any (·.id == x)
    (if shadowed then false else usesVar x body) || usesVar x k
  | .jmp _ args => args.contains x
  | .guard cond fast refFallback =>
    cond.readVars.contains x || usesVar x fast || usesVar x refFallback
  | .ret src => src == x
  | .unreachable => false

end

def isCallFree (c : Code) : Bool :=
  c.callees.isEmpty

end Code

/-- Top-level `LNIR0` function declaration. -/
structure Decl where
  name      : String
  params    : List Param
  retTy     : LNIRType
  body      : Code
  recursive : Bool := false
  deriving Repr, Inhabited, BEq

namespace Decl

def maxVar (d : Decl) : Nat :=
  max (d.params.foldl (fun acc p => max acc p.id) 0) d.body.maxVar

/-- Deterministic 64-bit FNV-1a structural fingerprint of an `LNIR0.Decl` (used as pre-filter;
    exact admission always pairs hash check with `Decl.exactEq`). -/
def structuralHash (d : Decl) : UInt64 :=
  let prime : UInt64 := 1099511628211
  let offset : UInt64 := 14695981039346656037
  (reprStr d).toUTF8.foldl (fun acc b => (acc ^^^ b.toUInt64) * prime) offset

def exactEq (d1 d2 : Decl) : Bool :=
  d1.name == d2.name && d1.params == d2.params && d1.retTy == d2.retTy &&
  d1.recursive == d2.recursive && Code.exactEq d1.body d2.body

end Decl

/-- Complete `LNIR0` compilation unit. -/
structure Module where
  moduleName : String
  decls      : List Decl
  /-- C-ABI signatures `(symbol, params, ret)` of callees defined outside `decls`: sibling declarations
      left in `stock.o` and imported Lean functions (all `LEAN_EXPORT` in `EmitC` output). -/
  externSigs : List (String × List LNIRType × LNIRType) := []
  /-- Nullary constant reads `(wrapperSym, cType, cExpr)`: `BuildExe` appends
      `LEAN_EXPORT cType wrapperSym(void) { return cExpr; }` to `stock.c`, where `cExpr` is the
      `EmitC.emitLeanFunReference` expression for the constant (a data global or once-cell). -/
  constReads : List (String × String × String) := []
  deriving Repr, Inhabited, BEq

namespace Module

def findDecl? (m : Module) (name : String) : Option Decl :=
  m.decls.find? (·.name == name)

end Module

end LeanNative.IR.LNIR0
