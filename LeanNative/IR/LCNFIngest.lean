import Lean.Compiler.LCNF.Basic
import Lean.Compiler.LCNF.ToImpureType
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.NameMangling
import Lean.Compiler.ExternAttr
import Lean.Compiler.ExportAttr
import Lean.Compiler.ModPkgExt
import Lean.Compiler.ClosedTermCache
import Lean.Compiler.LCNF.SimpleGroundExpr
import LeanNative.IR.Types
import LeanNative.IR.LNIR0

/-!
# Direct 1-to-1 `Lean.Compiler.LCNF → LNIR0` Ingest (`LeanNative.IR.LCNFIngest`)

Deterministic, fuel-bounded (zero `partial`) 1-to-1 lowering from upstream
`Lean.Compiler.LCNF.Decl .impure` into clean-room `LNIR0.Decl`:
- `LitValue` → `LNIR0.Code.letLit`
- `LetValue.{oproj,uproj,sproj,box,unbox,isShared}` → `LNIR0.Code.letOp`
- `LetValue.ctor` → `LNIR0.Code.letLit (.imm cidx)` (nullary) or `LNIR0.Code.alloc`
- `LetValue.reset` → `isUniqueObj` guard: field release + token `x`, or `rcDec x` + token `box(0)`, merged by a `jp`
- `LetValue.reuse` → `isUniqueObj` guard on the token: in-place `ctor_set`(+`set_tag` iff `upd`), or `alloc`, merged by a `jp`
- `LetValue.fap` → scalar `LNIR0.Code.letOp` for primitive word intrinsics, else `LNIR0.Code.call`
  (toolchain `@[extern]` callees through `lean_native_rt_*` shims, project FFI directly);
  a nullary non-extern callee is a C data global or once-cell, read through the
  `__lnir_const_<sym>` wrapper recorded in `Module.constReads`
- `Code.{inc,dec,del}` → `LNIR0.Code.{rcInc,rcDec}`
- `Code.cases` → `LNIR0.Code.cases`
- `Code.{jp,jmp}` → `LNIR0.Code.{jp,jmp}`
- `Code.{return,unreach}` → `LNIR0.Code.{ret,unreachable}`
- `LetValue.pap` → `PrimOp.fnAddr` + `lean_native_rt_alloc_closure` + `lean_native_rt_closure_set`
- `LetValue.fvar` → `.copy` (no arguments) or `lean_native_rt_apply_{1..16}`
- `Code.{oset,uset,sset,setTag}` → `lean_native_rt_ctor_set{,_usize,_uint*,_tag}` (no implicit decrement)
- `lcVoid` world tokens → `.unit`, erased from parameters and `call` / `jmp` arguments as in `EmitC`
  (`Wave1Specs.eraseWorldDecl`)
-/

namespace LeanNative.IR.LCNFIngest

open Lean
open Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.LNIR0

/-- C-ABI view of an impure LCNF callee, read from `getImpureSignature?` in `CoreM`. -/
structure CalleeInfo where
  /-- C symbol: `@[export]` name, `getSymbolStem`, or the standard `@[extern]` C name. -/
  sym      : String
  /-- Per impure parameter: passed at the C call site (`EmitC` drops `lcVoid`, and for `@[extern]` also erased). -/
  keep     : List Bool
  /-- Types of the kept parameters. -/
  params   : List LNIRType
  retTy    : LNIRType
  /-- Impure parameter count (`lean_alloc_closure` arity for `.pap`). -/
  arity    : Nat
  /-- Standard `@[extern]`: call through `lean_native_rt_<sym without "lean_">`. -/
  isExtern : Bool
  /-- `@[extern]` declared outside the Lean toolchain (`Init`/`Std`/`Lean`/`Lake`): a project FFI
      symbol exported from C, called directly with its impure signature exactly as `EmitC` calls it.
      Toolchain externs (often `static inline` in `lean.h`) go through `lean_native_rt_*` shims. -/
  directExtern : Bool := false
  /-- Nullary non-extern callee: `(cType, cExpr)` reading the constant as `EmitC` does. -/
  constRead? : Option (String × String) := none
  deriving Inhabited, Repr

/-- Bidirectional symbol table mapping LCNF `FVarId`s to `LNIR0` `VarId`s and `JoinPointId`s. -/
structure IngestCtx where
  vars     : List (FVarId × VarId × LNIRType) := []
  jps      : List (FVarId × JoinPointId) := []
  resetMap : List (FVarId × VarId) := []
  nextVar  : VarId := 0
  nextJp   : JoinPointId := 0
  pkgPfx   : String := ""
  callees  : List (Lean.Name × CalleeInfo) := []
  deriving Inhabited

namespace IngestCtx

def allocVar (ctx : IngestCtx) (fv : FVarId) (ty : LNIRType) : VarId × IngestCtx :=
  let id := ctx.nextVar
  (id, { ctx with vars := (fv, id, ty) :: ctx.vars, nextVar := id + 1 })

def allocTemp (ctx : IngestCtx) : VarId × IngestCtx :=
  let id := ctx.nextVar
  (id, { ctx with nextVar := id + 1 })

/-- A join point with no LCNF counterpart (the `reset`/`reuse` merge). -/
def allocJpTemp (ctx : IngestCtx) : JoinPointId × IngestCtx :=
  let id := ctx.nextJp
  (id, { ctx with nextJp := id + 1 })

def allocJp (ctx : IngestCtx) (fv : FVarId) : JoinPointId × IngestCtx :=
  let id := ctx.nextJp
  (id, { ctx with jps := (fv, id) :: ctx.jps, nextJp := id + 1 })

def recordReset (ctx : IngestCtx) (resetFv : FVarId) (srcVar : VarId) : IngestCtx :=
  { ctx with resetMap := (resetFv, srcVar) :: ctx.resetMap }

def lookupVar? (ctx : IngestCtx) (fv : FVarId) : Option (VarId × LNIRType) :=
  match ctx.vars.find? (fun (k, _, _) => k == fv) with
  | some (_, id, ty) => some (id, ty)
  | none => none

def lookupResetSlot? (ctx : IngestCtx) (fv : FVarId) : Option VarId :=
  match ctx.resetMap.find? (fun (k, _) => k == fv) with
  | some (_, srcVar) => some srcVar
  | none => (ctx.lookupVar? fv).map (·.1)

def lookupCallee? (ctx : IngestCtx) (fn : Lean.Name) : Option CalleeInfo :=
  (ctx.callees.find? (·.1 == fn)).map (·.2)

def lookupJp? (ctx : IngestCtx) (fv : FVarId) : Option JoinPointId :=
  match ctx.jps.find? (fun (k, _) => k == fv) with
  | some (_, id) => some id
  | none => none

end IngestCtx

/-- Map an LCNF `Expr` impure type annotation to an `LNIRType`, failing closed on `Float`/`Float32`
    (XMM/FP calling convention), mapping the `lcVoid` world token to `.unit` (erased from signatures and
    call sites, as `EmitC` does), and `Unit`/`PUnit`/`lcErased`/`tagged` to `.obj` (`lean_box(0)`). -/
def classifyImpureType? (e : Lean.Expr) : Except String LNIRType :=
  let classifyHead (n : Lean.Name) : Except String LNIRType :=
    if n == `UInt8 || n == ``Bool then .ok (.scalar .i8)
    else if n == `UInt16 then .ok (.scalar .i16)
    else if n == `UInt32 then .ok (.scalar .i32)
    else if n == `UInt64 then .ok (.scalar .i64)
    else if n == `USize then .ok (.scalar .usize)
    else if n == `Float || n == `Float32 then .error "Float/Float32 C-ABI delegated to stock backend"
    else if n == ``lcVoid then .ok .unit
    else .ok .obj
  match e with
  | .const n _ => classifyHead n
  | _ =>
    match e.getAppFn with
    | .const n _ => classifyHead n
    | _ => .ok .obj

def scalarTyOfSizeBytes : Nat → Option ScalarTy
  | 1 => some .i8
  | 2 => some .i16
  | 4 => some .i32
  | 8 => some .i64
  | _ => none

/-- Extract the return `LNIRType` of an impure LCNF function signature. -/
def returnTypeOfExpr? : Nat → Lean.Expr → Except String LNIRType
  | 0, e => classifyImpureType? e
  | fuel + 1, .forallE _ _ body _ => returnTypeOfExpr? fuel body
  | _, e => classifyImpureType? e

/-- C symbol mangling matching stock Lean 4.36 (`_lean_main` for `main`, else `Name.mangle pkgPfx`). -/
def mangleDeclName (pkgPfx : String) (n : Lean.Name) : String :=
  if n == `main then "_lean_main"
  else if pkgPfx.isEmpty then n.mangle "l_"
  else n.mangle pkgPfx

/-- Recognize canonical Lean fixed-width scalar primitive operations. -/
def matchScalarPrimOp? (fn : Lean.Name) : Option (PrimOp × LNIRType) :=
  let mkBin (ty : ScalarTy) (op : ScalarTy → PrimOp) : Option (PrimOp × LNIRType) :=
    some (op ty, .scalar ty)
  let mkCmp (ty : ScalarTy) (op : ScalarTy → PrimOp) : Option (PrimOp × LNIRType) :=
    some (op ty, .scalar .i1)
  if fn == ``UInt64.add then mkBin .i64 .add
  else if fn == ``UInt64.sub then mkBin .i64 .sub
  else if fn == ``UInt64.mul then mkBin .i64 .mul
  else if fn == ``UInt64.div then mkBin .i64 .udiv
  else if fn == ``UInt64.mod then mkBin .i64 .urem
  else if fn == ``UInt64.land then mkBin .i64 .band
  else if fn == ``UInt64.lor then mkBin .i64 .bor
  else if fn == ``UInt64.xor then mkBin .i64 .bxor
  else if fn == ``UInt64.shiftLeft then mkBin .i64 .shl
  else if fn == ``UInt64.shiftRight then mkBin .i64 .lshr
  else if fn == ``UInt64.complement then mkBin .i64 .not
  else if fn == ``UInt64.decEq then mkCmp .i64 .eq
  else if fn == ``UInt64.decLt then mkCmp .i64 .ult
  else if fn == ``UInt64.decLe then mkCmp .i64 .ule
  else if fn == ``UInt32.add then mkBin .i32 .add
  else if fn == ``UInt32.sub then mkBin .i32 .sub
  else if fn == ``UInt32.mul then mkBin .i32 .mul
  else if fn == ``UInt32.div then mkBin .i32 .udiv
  else if fn == ``UInt32.mod then mkBin .i32 .urem
  else if fn == ``UInt32.land then mkBin .i32 .band
  else if fn == ``UInt32.lor then mkBin .i32 .bor
  else if fn == ``UInt32.xor then mkBin .i32 .bxor
  else if fn == ``UInt32.shiftLeft then mkBin .i32 .shl
  else if fn == ``UInt32.shiftRight then mkBin .i32 .lshr
  else if fn == ``UInt32.decEq then mkCmp .i32 .eq
  else if fn == ``UInt32.decLt then mkCmp .i32 .ult
  else if fn == ``UInt32.decLe then mkCmp .i32 .ule
  else if fn == ``UInt16.add then mkBin .i16 .add
  else if fn == ``UInt16.sub then mkBin .i16 .sub
  else if fn == ``UInt16.mul then mkBin .i16 .mul
  else if fn == ``UInt16.land then mkBin .i16 .band
  else if fn == ``UInt16.lor then mkBin .i16 .bor
  else if fn == ``UInt16.xor then mkBin .i16 .bxor
  else if fn == ``UInt16.decEq then mkCmp .i16 .eq
  else if fn == ``UInt16.decLt then mkCmp .i16 .ult
  else if fn == ``UInt16.decLe then mkCmp .i16 .ule
  else if fn == ``UInt8.add then mkBin .i8 .add
  else if fn == ``UInt8.sub then mkBin .i8 .sub
  else if fn == ``UInt8.mul then mkBin .i8 .mul
  else if fn == ``UInt8.land then mkBin .i8 .band
  else if fn == ``UInt8.lor then mkBin .i8 .bor
  else if fn == ``UInt8.xor then mkBin .i8 .bxor
  else if fn == ``UInt8.decEq then mkCmp .i8 .eq
  else if fn == ``UInt8.decLt then mkCmp .i8 .ult
  else if fn == ``UInt8.decLe then mkCmp .i8 .ule
  else if fn == ``USize.add then mkBin .usize .add
  else if fn == ``USize.sub then mkBin .usize .sub
  else if fn == ``USize.mul then mkBin .usize .mul
  else if fn == ``USize.div then mkBin .usize .udiv
  else if fn == ``USize.mod then mkBin .usize .urem
  else if fn == ``USize.land then mkBin .usize .band
  else if fn == ``USize.lor then mkBin .usize .bor
  else if fn == ``USize.xor then mkBin .usize .bxor
  else if fn == ``USize.shiftLeft then mkBin .usize .shl
  else if fn == ``USize.shiftRight then mkBin .usize .lshr
  else if fn == ``USize.decEq then mkCmp .usize .eq
  else if fn == ``USize.decLt then mkCmp .usize .ult
  else if fn == ``USize.decLe then mkCmp .usize .ule
  else if fn == ``UInt8.toUInt64 then some (.zext .i8 .i64, .scalar .i64)
  else if fn == ``UInt16.toUInt64 then some (.zext .i16 .i64, .scalar .i64)
  else if fn == ``UInt32.toUInt64 then some (.zext .i32 .i64, .scalar .i64)
  else if fn == ``USize.toUInt64 then some (.zext .usize .i64, .scalar .i64)
  else if fn == ``UInt64.toUSize then some (.zext .i64 .usize, .scalar .usize)
  else if fn == ``UInt64.toUInt32 then some (.trunc .i64 .i32, .scalar .i32)
  else if fn == ``UInt64.toUInt16 then some (.trunc .i64 .i16, .scalar .i16)
  else if fn == ``UInt64.toUInt8 then some (.trunc .i64 .i8, .scalar .i8)
  else if fn == ``UInt32.toUInt8 then some (.trunc .i32 .i8, .scalar .i8)
  else none

/-- Map `Init` runtime functions (`p5_lane4_coverage_and_lto.json` graduated shims) to their exact
    `RuntimeAbi`-validated `lean_native_rt_*` C shim symbols and `LNIRType` return slots. -/
def matchRuntimeShimFap? (fn : Lean.Name) (runtimeArity : Nat) : Option (String × LNIRType) :=
  if fn == ``Nat.add && runtimeArity == 2 then some ("lean_native_rt_nat_add", .obj)
  else if (fn == ``Nat.beq || fn == ``Nat.decEq) && runtimeArity == 2 then some ("lean_native_rt_nat_dec_eq", .scalar .i8)
  else if (fn == ``Nat.ble || fn == ``Nat.decLe) && runtimeArity == 2 then some ("lean_native_rt_nat_dec_le", .scalar .i8)
  else if fn == ``Array.size && runtimeArity == 1 then some ("lean_native_rt_array_get_size", .obj)
  else if fn == ``Array.usize && runtimeArity == 1 then some ("lean_native_rt_array_size", .scalar .usize)
  else if fn == ``Array.uget && runtimeArity == 2 then some ("lean_native_rt_array_uget", .obj)
  else if fn == ``Array.ugetBorrowed && runtimeArity == 2 then some ("lean_native_rt_array_uget_borrowed", .obj)
  else if fn == ``Array.toList && runtimeArity == 1 then some ("lean_native_rt_array_to_list", .obj)
  else if (fn == ``Array.mkEmpty || fn == ``Array.emptyWithCapacity) && runtimeArity == 1 then
    some ("lean_native_rt_mk_empty_array_with_capacity", .obj)
  else none

/-- Resolve only non-erased runtime `.fvar` arguments for C `@[extern]` runtime-shim calls. -/
def resolveNonErasedFvars (ctx : IngestCtx) : List (Lean.Compiler.LCNF.Arg .impure) → Except String (List VarId)
  | [] => .ok []
  | .erased :: rest => resolveNonErasedFvars ctx rest
  | .fvar fv :: rest => do
    let some (vid, ty) := ctx.lookupVar? fv
      | .error s!"unbound LCNF runtime-shim argument {repr fv}"
    let tail ← resolveNonErasedFvars ctx rest
    if ty == .unit then .ok tail else .ok (vid :: tail)

/-- Drop `.unit` (world-token) arguments, as `EmitC` does for `lcVoid`. -/
def stripWorldArgs (ctx : IngestCtx) (ids : List VarId) : List VarId :=
  ids.filter fun vid => !(ctx.vars.any fun (_, id, ty) => id == vid && ty == .unit)

/-- Keep the arguments whose callee parameter is passed at the C call site. -/
def keepArgs : List Bool → List VarId → List VarId
  | true :: ks, a :: as => a :: keepArgs ks as
  | false :: ks, _ :: as => keepArgs ks as
  | _, _ => []

/-- The `stock.c` wrapper reading nullary constant `sym`. -/
def constReadSym (sym : String) : String := "__lnir_const_" ++ sym

/-- True iff C symbol `sym` is a Lean module initializer or static closed-constant helper. -/
def isInitOrClosedSym (sym : String) : Bool :=
  sym.startsWith "initialize_" ||
  sym.startsWith "runtime_initialize_" ||
  sym.startsWith "meta_initialize_" ||
  sym.startsWith "_init_l_" ||
  sym.startsWith "_init_lp_" ||
  (sym.splitOn "_closed_").length > 1 ||
  (sym.splitOn "___init_").length > 1

/-- The `lean_native_rt_*` shim forwarding to the standard `@[extern]` C function `cName`. -/
def externShimSym (cName : String) : String :=
  "lean_native_rt_" ++ (if cName.startsWith "lean_" then (cName.drop 5).toString else cName)

/-- Resolve an array of LCNF impure `Arg`s into `LNIR0` `VarId`s, materializing erased args as `lean_box(0)` (`.imm 0`). -/
def resolveArgs (ctx : IngestCtx) (args : List (Lean.Compiler.LCNF.Arg .impure)) :
    Except String (List VarId × IngestCtx × (Code → Code)) :=
  match args with
  | [] => .ok ([], ctx, id)
  | a :: rest => do
    match a with
    | .fvar fv =>
      let some (vid, _) := ctx.lookupVar? fv
        | .error s!"unbound LCNF variable {repr fv}"
      let (restIds, ctx', wrapRest) ← resolveArgs ctx rest
      .ok (vid :: restIds, ctx', wrapRest)
    | .erased =>
      let (tmp, ctx1) := ctx.allocTemp
      let (restIds, ctx2, wrapRest) ← resolveArgs ctx1 rest
      .ok (tmp :: restIds, ctx2, fun k => .letLit tmp .obj (.imm 0) (wrapRest k))

/-- Partition constructor arguments into boxed object fields (`cinfo.size`) and unboxed scalar fields. -/
def splitCtorArgs (ctx : IngestCtx) (cinfo : Lean.Compiler.LCNF.CtorInfo)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) :
    Except String (List VarId × List (VarId × ScalarTy) × IngestCtx × (Code → Code)) := do
  let (allVars, ctx', wrap) ← resolveArgs ctx args
  let objVars := allVars.take cinfo.size
  let scalarVarsRaw := allVars.drop cinfo.size
  let scalarVars ← scalarVarsRaw.mapM fun vid => do
    let tyEntry := ctx'.vars.find? (fun (_, id, _) => id == vid)
    match tyEntry with
    | some (_, _, .scalar sTy) => .ok (vid, sTy)
    | _ => .error s!"constructor {cinfo.name} non-scalar argument {vid} in scalar slot"
  .ok (objVars, scalarVars, ctx', wrap)

/-- Slot types reserving `n` bytes, largest word first. -/
def scalarPaddingTys : Nat → Nat → List ScalarTy
  | 0, _ => []
  | fuel + 1, n =>
    if n == 0 then []
    else
      let s : ScalarTy := if n ≥ 8 then .i64 else if n ≥ 4 then .i32 else if n ≥ 2 then .i16 else .i8
      s :: scalarPaddingTys fuel (n - s.byteSize)

/-- Zero-valued scalar fields of types `tys`, bound to fresh temporaries. -/
def zeroScalars : List ScalarTy → IngestCtx → List (VarId × ScalarTy) × IngestCtx × (Code → Code)
  | [], ctx => ([], ctx, id)
  | s :: rest, ctx =>
    let (v, c1) := ctx.allocTemp
    let (vs, c2, wrap) := zeroScalars rest c1
    ((v, s) :: vs, c2, fun k => .letLit v (.scalar s) (.word s 0#64) (wrap k))

/-- Scalar slots a constructor must still reserve. Impure LCNF allocates a constructor with its object
    fields only and fills the `usize * 8 + ssize` scalar bytes afterwards by `uset` / `sset`, so the
    allocation reserves them up front: one `.usize` slot per `uset` field, then the `sset` area. -/
def ctorPaddingTys (cinfo : Lean.Compiler.LCNF.CtorInfo) (haveBytes : Nat) : List ScalarTy :=
  if haveBytes == 0 then List.replicate cinfo.usize .usize ++ scalarPaddingTys cinfo.ssize cinfo.ssize
  else
    let need := cinfo.usize * 8 + cinfo.ssize
    scalarPaddingTys need (need - haveBytes)

/-- `splitCtorArgs` plus zero padding up to the constructor's full scalar area. -/
def ctorFields (ctx : IngestCtx) (cinfo : Lean.Compiler.LCNF.CtorInfo)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) :
    Except String (List VarId × List (VarId × ScalarTy) × IngestCtx × (Code → Code)) := do
  let (objVars, scalarVars, ctx1, wrap) ← splitCtorArgs ctx cinfo args
  let haveBytes := scalarVars.foldl (fun acc (_, s) => acc + s.byteSize) 0
  let (pad, ctx2, wrapPad) := zeroScalars (ctorPaddingTys cinfo haveBytes) ctx1
  .ok (objVars, scalarVars ++ pad, ctx2, fun k => wrap (wrapPad k))

/-- Bind parameters. `lcVoid` parameters are not `LNIR0` parameters: their `FVarId` is bound to a fresh
    `.unit` variable defined by the returned prefix, so later uses still resolve. -/
def bindParams (ctx : IngestCtx) (ps : List (Lean.Compiler.LCNF.Param .impure)) :
    Except String (List LNIR0.Param × IngestCtx × (Code → Code)) :=
  ps.foldlM (init := ([], ctx, id)) fun (acc, c, wrap) p => do
    let ty ← classifyImpureType? p.type
    let (vid, c') := c.allocVar p.fvarId ty
    if ty == .unit then
      .ok (acc, c', fun k => wrap (.letLit vid .unit .unit k))
    else
      let lp : LNIR0.Param := { id := vid, name := p.binderName.toString, ty := ty, borrow := p.borrow }
      .ok (acc ++ [lp], c', wrap)

/-- `lean_ctor_release(x, i)` for each `i` in `is`: read field `i`, drop it, store `lean_box(0)`. -/
def releaseFieldsCode (x : VarId) : List Nat → IngestCtx → (Code → Code) × IngestCtx
  | [], ctx => (id, ctx)
  | i :: is, ctx =>
    let (f, c1) := ctx.allocTemp
    let (iv, c2) := c1.allocTemp
    let (z, c3) := c2.allocTemp
    let (u, c4) := c3.allocTemp
    let (w, c5) := releaseFieldsCode x is c4
    ((fun k => .letOp f .obj (.projObj i) [x] (.rcDec f 1
      (.letLit iv (.scalar .i32) (.word .i32 (BitVec.ofNat 64 i)) (.letLit z .obj (.imm 0)
      (.call u .unit "lean_native_rt_ctor_set" [x, iv, z] (w k)))))), c5)

/-- `lean_ctor_set(x, i, y)` for each `(y, i)`. -/
def ctorSetCode (x : VarId) : List (VarId × Nat) → IngestCtx → (Code → Code) × IngestCtx
  | [], ctx => (id, ctx)
  | (y, i) :: rest, ctx =>
    let (iv, c1) := ctx.allocTemp
    let (u, c2) := c1.allocTemp
    let (w, c3) := ctorSetCode x rest c2
    ((fun k => .letLit iv (.scalar .i32) (.word .i32 (BitVec.ofNat 64 i))
      (.call u .unit "lean_native_rt_ctor_set" [x, iv, y] (w k))), c3)

/-- `lean_ctor_set_tag(x, t)` when a tag is given. -/
def setTagCode (x : VarId) : Option Nat → IngestCtx → (Code → Code) × IngestCtx
  | none, ctx => (id, ctx)
  | some t, ctx =>
    let (tv, c1) := ctx.allocTemp
    let (u, c2) := c1.allocTemp
    ((fun k => .letLit tv (.scalar .i8) (.word .i8 (BitVec.ofNat 64 t))
      (.call u .unit "lean_native_rt_ctor_set_tag" [x, tv] k)), c2)

/-- `lean_native_rt_ctor_set*` shim and `.scalar` width for an `sset` of LCNF type `ty`. -/
def ssetShim? (ty : Lean.Expr) : Except String (String × ScalarTy) := do
  match ← classifyImpureType? ty with
  | .scalar .i8 => .ok ("lean_native_rt_ctor_set_uint8", .i8)
  | .scalar .i16 => .ok ("lean_native_rt_ctor_set_uint16", .i16)
  | .scalar .i32 => .ok ("lean_native_rt_ctor_set_uint32", .i32)
  | .scalar .i64 => .ok ("lean_native_rt_ctor_set_uint64", .i64)
  | _ => .error "sset of a non-word scalar type delegated to stock backend"

/-- Fuel-bounded, total 1-to-1 lowering of `Lean.Compiler.LCNF.Code .impure` into `LNIR0.Code`. -/
def lowerImpureCode : Nat → IngestCtx → Lean.Compiler.LCNF.Code .impure → Except String (LNIR0.Code × IngestCtx)
  | 0, _, _ => .error "LCNF->LNIR0 lowering fuel exhausted"
  | fuel + 1, ctx, code =>
    match code with
    | .return fv =>
      match ctx.lookupVar? fv with
      | some (vid, _) => .ok (.ret vid, ctx)
      | none => .error s!"unbound return variable {repr fv}"
    | .unreach _ =>
      .ok (.unreachable, ctx)
    | .inc fv n _ _ k => do
      let some (vid, _) := ctx.lookupVar? fv
        | .error s!"unbound inc variable {repr fv}"
      let (k', ctx') ← lowerImpureCode fuel ctx k
      .ok (.rcInc vid n k', ctx')
    | .dec fv n _ _ _ k => do
      let some (vid, _) := ctx.lookupVar? fv
        | .error s!"unbound dec variable {repr fv}"
      let (k', ctx') ← lowerImpureCode fuel ctx k
      .ok (.rcDec vid n k', ctx')
    | .del fv k => do
      let some (vid, _) := ctx.lookupVar? fv
        | .error s!"unbound del variable {repr fv}"
      let (k', ctx') ← lowerImpureCode fuel ctx k
      .ok (.rcDec vid 1 k', ctx')
    | .jp funDecl k =>
      match funDecl with
      | .mk jpFv _ params _ jpBody => do
        let (jpId, ctx1) := ctx.allocJp jpFv
        let (lnParams, ctxBody, wrapBody) ← bindParams ctx1 params.toList
        let (lnBody, ctx2) ← lowerImpureCode fuel ctxBody jpBody
        let ctxK : IngestCtx := { ctx1 with nextVar := ctx2.nextVar, nextJp := ctx2.nextJp }
        let (lnK, ctx3) ← lowerImpureCode fuel ctxK k
        .ok (.jp jpId lnParams (wrapBody lnBody) lnK, ctx3)
    | .jmp jpFv args => do
      let some jpId := ctx.lookupJp? jpFv
        | .error s!"unbound join point {repr jpFv}"
      let (argIds, ctx', wrap) ← resolveArgs ctx args.toList
      .ok (wrap (.jmp jpId (stripWorldArgs ctx' argIds)), ctx')
    | .cases (.mk _ _ scrutFv alts) => do
      let some (scrutId, scrutTy) := ctx.lookupVar? scrutFv
        | .error s!"unbound cases scrutinee {repr scrutFv}"
      let rec lowerAlts (as : List (Lean.Compiler.LCNF.Alt .impure)) (c : IngestCtx)
          (accAlts : List (LNIR0.Alt LNIR0.Code)) (def? : Option LNIR0.Code) :
          Except String (List (LNIR0.Alt LNIR0.Code) × Option LNIR0.Code × IngestCtx) :=
        match as with
        | [] => .ok (accAlts, def?, c)
        | alt :: rest =>
          match alt with
          | .ctorAlt cinfo body _ => do
            -- Note: in impure LCNF (`Lean.Compiler.LCNF.Alt .impure`), `ctorAlt` carries NO field binder
            -- parameters (`Alt.ctorAlt (info : CtorInfo) (k : Code .impure)`): `toImpure` already lowered
            -- all payload reads into explicit `LetValue.oproj` / `uproj` / `sproj` bindings inside `body`.
            let (b', cAfter) ← lowerImpureCode fuel c body
            let cNext : IngestCtx := { c with nextVar := cAfter.nextVar, nextJp := cAfter.nextJp }
            let lnAlt : LNIR0.Alt LNIR0.Code :=
              match scrutTy with
              | .scalar sTy => .litAlt (.word sTy (BitVec.ofNat 64 cinfo.cidx)) b'
              | _ => .ctorAlt cinfo.cidx [] [] b'
            lowerAlts rest cNext (accAlts ++ [lnAlt]) def?
          | .default body => do
            let (b', cAfter) ← lowerImpureCode fuel c body
            let cNext : IngestCtx := { c with nextVar := cAfter.nextVar, nextJp := cAfter.nextJp }
            lowerAlts rest cNext accAlts (some b')
      let (lnAlts, lnDef?, ctx') ← lowerAlts alts.toList ctx [] none
      .ok (.cases scrutId lnAlts lnDef?, ctx')
    | .let letDecl k => do
      let dstTy ← classifyImpureType? letDecl.type
      match letDecl.value with
      | .lit lv =>
        let (litVal, inferredTy) ←
          match lv with
          | .uint8 v  => .ok (Lit.word .i8 (BitVec.ofNat 64 v.toNat), LNIRType.scalar .i8)
          | .uint16 v => .ok (Lit.word .i16 (BitVec.ofNat 64 v.toNat), LNIRType.scalar .i16)
          | .uint32 v => .ok (Lit.word .i32 (BitVec.ofNat 64 v.toNat), LNIRType.scalar .i32)
          | .uint64 v => .ok (Lit.word .i64 v.toBitVec, LNIRType.scalar .i64)
          | .usize v  => .ok (Lit.word .usize v.toBitVec, LNIRType.scalar .usize)
          | .nat n    =>
            if n < 2 ^ 31 then .ok (Lit.imm n, LNIRType.obj)
            else .error "large Nat literal requires stock/runtime shim"
          | .str _    => .error "string literal requires stock/runtime constant"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId inferredTy
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        .ok (.letLit dst inferredTy litVal k', ctx2)
      | .erased =>
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId .obj
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        .ok (.letLit dst .obj (.imm 0) k', ctx2)
      | .oproj idx srcFv _ =>
        let some (srcId, _) := ctx.lookupVar? srcFv
          | .error s!"unbound oproj source {repr srcFv}"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId .obj
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        .ok (.letOp dst .obj (.projObj idx) [srcId] k', ctx2)
      | .uproj idx srcFv _ =>
        let some (srcId, _) := ctx.lookupVar? srcFv
          | .error s!"unbound uproj source {repr srcFv}"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId (.scalar .usize)
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        .ok (.letOp dst (.scalar .usize) (.projScalar (idx * 8) .usize) [srcId] k', ctx2)
      | .sproj n offset srcFv _ =>
        let some (srcId, _) := ctx.lookupVar? srcFv
          | .error s!"unbound sproj source {repr srcFv}"
        let sTy ← match dstTy with
          | .scalar s => .ok s
          | _ => .error "sproj destination lacks scalar type"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId (.scalar sTy)
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        .ok (.letOp dst (.scalar sTy) (.projScalar (n * 8 + offset) sTy) [srcId] k', ctx2)
      | .ctor cinfo args _ =>
        if cinfo.name == ``Bool.false then
          let (dst, ctx1) := ctx.allocVar letDecl.fvarId (.scalar .i8)
          let (k', ctx2) ← lowerImpureCode fuel ctx1 k
          .ok (.letLit dst (.scalar .i8) (.word .i8 0#64) k', ctx2)
        else if cinfo.name == ``Bool.true then
          let (dst, ctx1) := ctx.allocVar letDecl.fvarId (.scalar .i8)
          let (k', ctx2) ← lowerImpureCode fuel ctx1 k
          .ok (.letLit dst (.scalar .i8) (.word .i8 1#64) k', ctx2)
        else if cinfo.size == 0 && cinfo.usize == 0 && cinfo.ssize == 0 then
          let (dst, ctx1) := ctx.allocVar letDecl.fvarId .obj
          let (k', ctx2) ← lowerImpureCode fuel ctx1 k
          .ok (.letLit dst .obj (.imm cinfo.cidx) k', ctx2)
        else
          let (objVars, scalarVars, ctx1, wrap) ← ctorFields ctx cinfo args.toList
          let (dst, ctx2) := ctx1.allocVar letDecl.fvarId .obj
          let (k', ctx3) ← lowerImpureCode fuel ctx2 k
          .ok (wrap (.alloc dst cinfo.cidx objVars scalarVars k'), ctx3)
      | .reset n srcFv _ =>
        -- `EmitC.emitReset`: `if (lean_is_exclusive(x)) { lean_ctor_release(x, i) for i < n; z = x }
        -- else { lean_dec_ref(x); z = lean_box(0) }`; both arms jump to the continuation `jp`.
        let some (srcId, _) := ctx.lookupVar? srcFv
          | .error s!"unbound reset source {repr srcFv}"
        let (rel, ctx1) := releaseFieldsCode srcId (List.range n) ctx
        let (zt, ctx2) := ctx1.allocTemp
        let (jpId, ctx3) := ctx2.allocJpTemp
        let (tok, ctx4) := ctx3.allocVar letDecl.fvarId .obj
        let (k', ctx5) ← lowerImpureCode fuel ctx4 k
        .ok (.jp jpId [{ id := tok, ty := .obj }] k'
          (.guard (.isUniqueObj srcId) (rel (.jmp jpId [srcId]))
            (.rcDec srcId 1 (.letLit zt .obj (.imm 0) (.jmp jpId [zt])))), ctx5)
      | .reuse slotFv cinfo upd args _ =>
        -- `EmitC.emitReuse`: a scalar token (`lean_box(0)`, shared path) allocates; an exclusive token
        -- is overwritten in place: `lean_ctor_set` of each object field, tag written iff `upd`,
        -- scalar area kept.
        let some (slotId, _) := ctx.lookupVar? slotFv
          | .error s!"unbound reuse slot {repr slotFv}"
        let (objVars, scalarVars, ctx1, wrap) ← ctorFields ctx cinfo args.toList
        let (sets, ctx2) := ctorSetCode slotId (objVars.zip (List.range objVars.length)) ctx1
        let (tagCode, ctx3) := setTagCode slotId (if upd then some cinfo.cidx else none) ctx2
        let (dIn, ctx4) := ctx3.allocTemp
        let (dAl, ctx5) := ctx4.allocTemp
        let (jpId, ctx6) := ctx5.allocJpTemp
        let (dst, ctx7) := ctx6.allocVar letDecl.fvarId .obj
        let (k', ctx8) ← lowerImpureCode fuel ctx7 k
        .ok (wrap (.jp jpId [{ id := dst, ty := .obj }] k'
          (.guard (.isUniqueObj slotId)
            (sets (tagCode (.letOp dIn .obj .copy [slotId] (.jmp jpId [dIn]))))
            (.alloc dAl cinfo.cidx objVars scalarVars (.jmp jpId [dAl])))), ctx8)
      | .box boxExpr srcFv _ =>
        let some (srcId, srcTy) := ctx.lookupVar? srcFv
          | .error s!"unbound box source {repr srcFv}"
        let sTy ← match srcTy with
          | .scalar s => .ok s
          | _ =>
            match classifyImpureType? boxExpr with
            | .ok (.scalar s) => .ok s
            | _ => .error "box operand lacks scalar type"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId .obj
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        if sTy.bits ≤ 32 then
          .ok (.letOp dst .obj (.box sTy) [srcId] k', ctx2)
        else
          -- On 64-bit Lean (`lean_box_uint64` / `lean_box_usize`), 64-bit scalars box into a `tag=0` `HeapObj` (`rc = 1`):
          .ok (.alloc dst 0 [] [(srcId, sTy)] k', ctx2)
      | .unbox srcFv _ =>
        let some (srcId, _) := ctx.lookupVar? srcFv
          | .error s!"unbound unbox source {repr srcFv}"
        let sTy ← match dstTy with
          | .scalar s => .ok s
          | _ => .error "unbox destination lacks scalar type"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId (.scalar sTy)
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        if sTy.bits ≤ 32 then
          .ok (.letOp dst (.scalar sTy) (.unbox sTy) [srcId] k', ctx2)
        else
          -- On 64-bit Lean (`lean_unbox_uint64` / `lean_unbox_usize`), 64-bit scalars unbox via `projScalar 0`:
          .ok (.letOp dst (.scalar sTy) (.projScalar 0 sTy) [srcId] k', ctx2)
      | .isShared srcFv _ =>
        let some (srcId, _) := ctx.lookupVar? srcFv
          | .error s!"unbound isShared source {repr srcFv}"
        let (dst, ctx1) := ctx.allocVar letDecl.fvarId (.scalar .i8)
        let (k', ctx2) ← lowerImpureCode fuel ctx1 k
        .ok (.letOp dst (.scalar .i8) .isShared [srcId] k', ctx2)
      | .fap fn args _ =>
        let (argIds, ctx1, wrap) ← resolveArgs ctx args.toList
        match matchScalarPrimOp? fn with
        | some (op, opTy) =>
          if opTy == .scalar .i1 then
            let (cmpBit, ctx1b) := ctx1.allocTemp
            let (dst, ctx2) := ctx1b.allocVar letDecl.fvarId (.scalar .i8)
            let (k', ctx3) ← lowerImpureCode fuel ctx2 k
            .ok (wrap (.letOp cmpBit (.scalar .i1) op argIds
                  (.letOp dst (.scalar .i8) (.zext .i1 .i8) [cmpBit] k')), ctx3)
          else
            let (dst, ctx2) := ctx1.allocVar letDecl.fvarId opTy
            let (k', ctx3) ← lowerImpureCode fuel ctx2 k
            .ok (wrap (.letOp dst opTy op argIds k'), ctx3)
        | none =>
          match ctx.lookupCallee? fn with
          | some info =>
            if info.arity == 0 && !info.isExtern then
              -- A nullary constant is data in `EmitC` output, never a function: read it via its wrapper.
              let (dst, ctx2) := ctx.allocVar letDecl.fvarId dstTy
              let (k', ctx3) ← lowerImpureCode fuel ctx2 k
              .ok (.call dst dstTy (constReadSym info.sym) [] k', ctx3)
            else
            let callSym :=
              if info.isExtern && !info.directExtern then externShimSym info.sym else info.sym
            let (dst, ctx2) := ctx1.allocVar letDecl.fvarId dstTy
            let (k', ctx3) ← lowerImpureCode fuel ctx2 k
            .ok (wrap (.call dst dstTy callSym (keepArgs info.keep argIds) k'), ctx3)
          | none =>
          let rtArgIds ← resolveNonErasedFvars ctx args.toList
          match matchRuntimeShimFap? fn rtArgIds.length with
          | some (shimSym, shimRetTy) =>
            let (dst, ctx2) := ctx.allocVar letDecl.fvarId shimRetTy
            let (k', ctx3) ← lowerImpureCode fuel ctx2 k
            .ok (.call dst shimRetTy shimSym rtArgIds k', ctx3)
          | none =>
            let calleeSym := mangleDeclName ctx.pkgPfx fn
            let (dst, ctx2) := ctx1.allocVar letDecl.fvarId dstTy
            let (k', ctx3) ← lowerImpureCode fuel ctx2 k
            .ok (wrap (.call dst dstTy calleeSym (stripWorldArgs ctx1 argIds) k'), ctx3)
      | .pap fn args _ =>
        let some info := ctx.lookupCallee? fn
          | .error s!"pap target {fn} has no impure signature"
        if info.isExtern then .error s!"pap of @[extern] {fn} delegated to stock backend"
        else
        let (argIds, ctx1, wrap) ← resolveArgs ctx args.toList
        let (fnPtr, c1) := ctx1.allocTemp
        let (arV, c2) := c1.allocTemp
        let (nfV, c3) := c2.allocTemp
        let (dst, c4) := c3.allocVar letDecl.fvarId .obj
        let (sets, c5) := argIds.zipIdx.foldl (init := ((id : Code → Code), c4)) fun (acc, c) (a, i) =>
          let (idxV, cA) := c.allocTemp
          let (unitV, cB) := cA.allocTemp
          (fun k => acc (.letLit idxV (.scalar .i32) (.word .i32 (BitVec.ofNat 64 i))
            (.call unitV .unit "lean_native_rt_closure_set" [dst, idxV, a] k)), cB)
        let (k', c6) ← lowerImpureCode fuel c5 k
        .ok (wrap (.letOp fnPtr .obj (.fnAddr info.sym) []
          (.letLit arV (.scalar .i32) (.word .i32 (BitVec.ofNat 64 info.arity))
          (.letLit nfV (.scalar .i32) (.word .i32 (BitVec.ofNat 64 argIds.length))
          (.call dst .obj "lean_native_rt_alloc_closure" [fnPtr, arV, nfV] (sets k'))))), c6)
      | .fvar fv args =>
        let some (fId, _) := ctx.lookupVar? fv
          | .error s!"unbound applied closure {repr fv}"
        if args.isEmpty then
          let (dst, ctx1) := ctx.allocVar letDecl.fvarId dstTy
          let (k', ctx2) ← lowerImpureCode fuel ctx1 k
          .ok (.letOp dst dstTy .copy [fId] k', ctx2)
        else if dstTy != .obj then .error "closure application with an unboxed result"
        else if args.size > 16 then .error "closure application beyond lean_apply_16 (lean_apply_m)"
        else
          let (argIds, ctx1, wrap) ← resolveArgs ctx args.toList
          let (dst, ctx2) := ctx1.allocVar letDecl.fvarId .obj
          let (k', ctx3) ← lowerImpureCode fuel ctx2 k
          .ok (wrap (.call dst .obj s!"lean_native_rt_apply_{argIds.length}" (fId :: argIds) k'), ctx3)
    | .oset xFv i y k => do
      let some (xId, _) := ctx.lookupVar? xFv
        | .error s!"unbound oset target {repr xFv}"
      let (yIds, ctx1, wrap) ← resolveArgs ctx [y]
      let (idxV, ctx2) := ctx1.allocTemp
      let (unitV, ctx3) := ctx2.allocTemp
      let (k', ctx4) ← lowerImpureCode fuel ctx3 k
      .ok (wrap (.letLit idxV (.scalar .i32) (.word .i32 (BitVec.ofNat 64 i))
        (.call unitV .unit "lean_native_rt_ctor_set" (xId :: idxV :: yIds) k')), ctx4)
    | .uset xFv i yFv k => do
      let some (xId, _) := ctx.lookupVar? xFv
        | .error s!"unbound uset target {repr xFv}"
      let some (yId, _) := ctx.lookupVar? yFv
        | .error s!"unbound uset value {repr yFv}"
      let (idxV, ctx1) := ctx.allocTemp
      let (unitV, ctx2) := ctx1.allocTemp
      let (k', ctx3) ← lowerImpureCode fuel ctx2 k
      .ok (.letLit idxV (.scalar .i32) (.word .i32 (BitVec.ofNat 64 i))
        (.call unitV .unit "lean_native_rt_ctor_set_usize" [xId, idxV, yId] k'), ctx3)
    | .sset xFv i offset yFv ty k => do
      let some (xId, _) := ctx.lookupVar? xFv
        | .error s!"unbound sset target {repr xFv}"
      let some (yId, _) := ctx.lookupVar? yFv
        | .error s!"unbound sset value {repr yFv}"
      let (shim, _) ← ssetShim? ty
      let (offV, ctx1) := ctx.allocTemp
      let (unitV, ctx2) := ctx1.allocTemp
      let (k', ctx3) ← lowerImpureCode fuel ctx2 k
      -- `EmitC.offsetExpression`: `sizeof(void*) * i + offset` on 64-bit targets.
      .ok (.letLit offV (.scalar .i32) (.word .i32 (BitVec.ofNat 64 (8 * i + offset)))
        (.call unitV .unit shim [xId, offV, yId] k'), ctx3)
    | .setTag xFv cidx k => do
      let some (xId, _) := ctx.lookupVar? xFv
        | .error s!"unbound setTag target {repr xFv}"
      let (tagV, ctx1) := ctx.allocTemp
      let (unitV, ctx2) := ctx1.allocTemp
      let (k', ctx3) ← lowerImpureCode fuel ctx2 k
      .ok (.letLit tagV (.scalar .i8) (.word .i8 (BitVec.ofNat 64 cidx))
        (.call unitV .unit "lean_native_rt_ctor_set_tag" [xId, tagV] k'), ctx3)

/-- Pure 1-to-1 lowering of one `Lean.Compiler.LCNF.Decl .impure` into `LNIR0.Decl`. -/
def lowerImpureDecl (decl : Lean.Compiler.LCNF.Decl .impure)
    (pkgPfx : String := "") (fuel : Nat := 16384)
    (callees : List (Lean.Name × CalleeInfo) := []) : Except String LNIR0.Decl := do
  if !decl.safe then
    .error "unsafe declaration excluded by policy"
  match decl.value with
  | .extern _ =>
    .error "extern declaration has no Lean body"
  | .code code =>
    let ctx0 : IngestCtx := { pkgPfx := pkgPfx, callees := callees }
    let (params, ctx1, wrapBody) ← bindParams ctx0 decl.params.toList
    let retTy ← returnTypeOfExpr? (decl.params.size + 4) decl.type
    let (body, _) ← lowerImpureCode fuel ctx1 code
    .ok {
      name := mangleDeclName pkgPfx decl.name
      params := params
      retTy := retTy
      body := wrapBody body
      recursive := decl.recursive
    }

/-- Every `fap` / `pap` target in `code` (fuel-bounded). -/
def collectCalleeNames : Nat → Lean.Compiler.LCNF.Code .impure → List Lean.Name
  | 0, _ => []
  | fuel + 1, code =>
    match code with
    | .let decl k =>
      let here := match decl.value with
        | .fap fn _ _ | .pap fn _ _ => [fn]
        | _ => []
      here ++ collectCalleeNames fuel k
    | .jp funDecl k =>
      match funDecl with
      | .mk _ _ _ _ body => collectCalleeNames fuel body ++ collectCalleeNames fuel k
    | .cases (.mk _ _ _ alts) =>
      alts.toList.foldl (init := []) fun acc alt => acc ++ collectCalleeNames fuel alt.getCode
    | .inc _ _ _ _ k | .dec _ _ _ _ _ k | .del _ k | .oset _ _ _ k | .uset _ _ _ k
    | .sset _ _ _ _ _ k | .setTag _ _ k => collectCalleeNames fuel k
    | .return _ | .jmp _ _ | .unreach _ => []

/-- C type of a nullary constant of type `ty` (`EmitC` `toCType`). -/
def constCType? : LNIRType → Option String
  | .obj => some "lean_object*"
  | .scalar .i8 => some "uint8_t"
  | .scalar .i16 => some "uint16_t"
  | .scalar .i32 => some "uint32_t"
  | .scalar .i64 => some "uint64_t"
  | .scalar .usize => some "size_t"
  | _ => none

/-- `EmitC.closedTermReadOpName` for a closed term of type `ty`. -/
def closedTermReadOp? : LNIRType → Option String
  | .obj => some "lean_obj_once"
  | .scalar .i8 => some "lean_uint8_once"
  | .scalar .i16 => some "lean_uint16_once"
  | .scalar .i32 => some "lean_uint32_once"
  | .scalar .i64 => some "lean_uint64_once"
  | .scalar .usize => some "lean_usize_once"
  | _ => none

/-- `(cType, cExpr)` reading nullary constant `fn` with C name `sym`, as `EmitC.emitLeanFunReference`
    does: a simple ground value is a `const lean_object*`, a closed term is read through its once-cell,
    and any other constant is the global `sym` set by the module initializer. -/
def constReadOf? (env : Lean.Environment) (fn : Lean.Name) (sym : String) (retTy : LNIRType) :
    Option (String × String) := do
  let cTy ← constCType? retTy
  if Lean.Compiler.LCNF.isSimpleGroundDecl env fn then
    return (cTy, s!"((lean_object*)({sym}))")
  else if Lean.isClosedTermName env fn then
    let op ← closedTermReadOp? retTy
    return (cTy, s!"{op}(&{sym}, &{sym}_once, _init_{sym})")
  else
    return (cTy, sym)

def lowerableExtern (e : Option Lean.ExternEntry) : Bool :=
  match e with
  | none => true
  | some (.standard ..) => true
  | some .opaque => true
  | some (.inline ..) => false
  | some (.adhoc ..) => false

/-- C-ABI view of callee `fn` (`none` when it has no impure signature or uses `Float`). -/
def calleeInfo? (pkgPfx : String) (localNames : List Lean.Name) (fn : Lean.Name) :
    Lean.CoreM (Option CalleeInfo) := do
  let env ← getEnv
  if !lowerableExtern (Lean.getExternAttrData? env fn |>.bind (Lean.getExternEntryFor · `c)) then
    return none
  let some sig ← Lean.Compiler.LCNF.getImpureSignature? fn | return none
  let ext? := Lean.getExternNameFor env `c fn
  let isExtern := ext?.isSome
  let keep := sig.params.toList.map fun p =>
    !(p.type.isVoid || (isExtern && p.type.isErased))
  let kept := (sig.params.toList.zip keep).filterMap fun (p, k) => if k then some p.type else none
  let some params := (kept.mapM classifyImpureType?).toOption | return none
  let some retTy := (classifyImpureType? sig.type).toOption | return none
  let sym :=
    match ext? with
    | some c => c
    | none =>
      if localNames.contains fn then mangleDeclName pkgPfx fn
      else match Lean.getExportNameFor? env fn with
        | some (.str .anonymous s) => s
        | _ => Lean.getSymbolStem env fn
  let arity := sig.params.size
  let fromToolchain := match env.getModuleIdxFor? fn with
    | some idx => [`Init, `Std, `Lean, `Lake].contains (env.header.moduleNames[idx.toNat]!).getRoot
    | none => false
  if isExtern && !fromToolchain then
    return some { sym, keep, params, retTy, arity, isExtern, directExtern := true }
  if arity == 0 && !isExtern then
    let some constRead := constReadOf? env fn sym retTy | return none
    return some { sym, keep, params, retTy, arity, isExtern, constRead? := some constRead }
  return some { sym, keep, params, retTy, arity, isExtern }

/-- Extract and lower all local impure LCNF declarations in the current `CoreM` environment,
    recording both accepted `LNIR0.Decl`s and explicit per-declaration fallback reasons. -/
def ingestLocalImpureModule (moduleName : String := "LeanNative.Ingested")
    (pkgPfx : String := "") : Lean.CoreM (LNIR0.Module × List (String × String)) := do
  let env ← getEnv
  let impureDecls := (Lean.Compiler.LCNF.impureExt.getState env).toList.map Prod.snd
  let localNames := impureDecls.map (·.name)
  let mut calleeNames : List Lean.Name := []
  for d in impureDecls do
    if let .code code := d.value then
      for n in collectCalleeNames 16384 code do
        if !calleeNames.contains n && (matchScalarPrimOp? n).isNone then
          calleeNames := calleeNames ++ [n]
  let mut callees : List (Lean.Name × CalleeInfo) := []
  for n in calleeNames do
    if let some info ← calleeInfo? pkgPfx localNames n then
      callees := callees ++ [(n, info)]
  let mut accepted : List LNIR0.Decl := []
  let mut fallbacks : List (String × String) := []
  for d in impureDecls do
    let sym := mangleDeclName pkgPfx d.name
    -- `@[extern]` declarations have no Lean body to compile.
    if let .extern _ := d.value then continue
    if d.params.isEmpty then
      -- Compiler-synthesized ground values and closed terms are data cells, not functions;
      -- native code reads them through `constReads`, so they are not fallbacks.
      let synthesized := Lean.Compiler.LCNF.isSimpleGroundDecl env d.name ||
        Lean.isClosedTermName env d.name || isInitOrClosedSym sym
      if !synthesized then
        fallbacks := fallbacks ++ [(sym, "nullary_or_closed_const")]
    else
      match lowerImpureDecl d pkgPfx (callees := callees) with
      | .ok lnDecl => accepted := accepted ++ [lnDecl]
      | .error reason => fallbacks := fallbacks ++ [(sym, reason)]
  -- Nullary callees are data in `EmitC` output: they resolve to their `constReadSym` wrapper.
  let externSigs := callees.filterMap fun (_, info) =>
    if info.isExtern then
      if info.directExtern then some (info.sym, info.params, info.retTy) else none
    else if info.arity == 0 then
      if info.constRead?.isSome then some (constReadSym info.sym, [], info.retTy) else none
    else some (info.sym, info.params, info.retTy)
  let constReads := callees.filterMap fun (_, info) =>
    info.constRead?.map fun (cTy, cExpr) => (constReadSym info.sym, cTy, cExpr)
  return ({ moduleName := moduleName, decls := accepted, externSigs := externSigs,
            constReads := constReads }, fallbacks)

end LeanNative.IR.LCNFIngest
