import Lean
import Lean.Compiler.LCNF
import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.IR.BridgeHelpers.MutualScc
import LeanNative.IR.BridgeHelpers.WholeModuleClosure

/-!
H3.4 real-lowering driver for the pinned con-leche `exe_closure`
(invoked by `scripts/h3_con_leche_lowering.py`; not part of the Lake build).

Arguments: `<con-leche oleans dir> <skip file> <module>...`.

Every non-auxiliary impure LCNF declaration of the named modules is passed to
`LeanNative.IR.ingestLCNFImpureDecl` (the same entry, local-callee table and
`allowRcAdt := true` as `scripts/lcnf_coverage.py`). The group is the whole
module list, so a call to another con-leche declaration is a local call.

stdout, one line per declaration:
  `D\t<module>\t<name>\t<status>\t<reason>\t<calls_self>\t<local_callees_csv>\t<uses_trusted_prepass>\t<shim_families_csv>` with status
  `proved` | `proved_nat` | `proved_arr` | `proved_closure` | `proved_str` | `proved_lib` | `lowered_unproved` |
  `rejected` | `mutual_cycle` | `skipped`.
Provenance columns (aligned with `#608` strict `fully_proved` accounting):
  - `calls_self`: `true` iff `d.name` appears in its own body (`collectLocalCalleesInto` before self-filtering).
  - `local_callees_csv`: sorted comma-separated non-self in-closure callees (including `pap F._boxed` aliases).
  - `uses_trusted_prepass`: `true` iff `PtrEqFusion`, `PanicNullaryFusion`, or `JpOutline` rewrote/outlined `d`.
  - `shim_families_csv`: sorted comma-separated runtime shim families (`arr`, `ba`, `closure`, `int`, `lib`, `nat`, `str`).
`proved_nat` = no local callee, but admitted `Nat` operation/conversion calls: covered by
`lowerRealLCNFDecl_sound_nat` (the `Nat` reference/shim tables), not by `lowerRealLCNFDecl_sound`.
`proved_arr` = no local callee, but admitted `Array` operation or `ByteArray` read (H3.2-BA) calls
(and possibly `Nat` ones): covered by `lowerRealLCNFDecl_sound_nat_arr` (the `Nat` + `Array` tables),
or `lowerRealLCNFDecl_sound_nat_arr_ba` when a `ByteArray` read is called.
`proved_closure` = no local callee, but closure applications (`lean_apply_n`), possibly with `Nat`
and `Array` calls: covered by `lowerRealLCNFDecl_sound_nat_arr_closure`. A `pap` of a local
declaration names a local callee, so it stays `lowered_unproved`. Since H3.2-C1b, `pap F._boxed`
of a local `F` names `F` (the closure reuses `F`'s `funId`, its code is the `F___boxed` wrapper);
a closure is not a call, so the `mutual_cycle` graph keeps the call edges only.
`proved_str` = no local callee, but admitted `String` (H3.2-X 10a′) or `mixHash` (10b) calls, possibly
with the families above: covered by `lowerRealLCNFDecl_sound_rt_all` (every runtime shim table); with an
H3.2-REPR-NAME shim call, by `lowerRealLCNFDecl_sound_rt_rn` (every table plus REPR-NAME); with an
H3.2-CONV-BA-EMPTY shim call, by `lowerRealLCNFDecl_sound_rt_cb` (every table plus CONV-BA-EMPTY); with an
H3.2-PANIC `panicCore` call, by `lowerRealLCNFDecl_sound_rt_panic` (every table plus PANIC); with an
H3.2-EXPRDATA shim call, by `lowerRealLCNFDecl_sound_rt_exprdata` (every table plus EXPRDATA). A
`ByteArray` read next to a closure application is also `proved_str`: covered by
`lowerRealLCNFDecl_sound_rt_ba` (every runtime shim table, `ptrEq` and `ByteArray`).
`proved_lib` = no local callee, but calls copied library constants (H3.2-X 10a: `leanBody` closure
under private `_lean_native_lib_*` symbols), possibly with runtime shims: covered by
`lowerRealLCNFDecl_sound_lib_rt` (`lowerRealLCNFDecl_sound_lib_rt_ba` with `ByteArray` reads,
`lowerRealLCNFDecl_sound_lib_rt_rn` with H3.2-REPR-NAME shims, e.g. the `Nat.reprFast` closure,
`lowerRealLCNFDecl_sound_lib_rt_cb` with H3.2-CONV-BA-EMPTY shims, `lowerRealLCNFDecl_sound_lib_rt_panic`
with the H3.2-PANIC shim, `lowerRealLCNFDecl_sound_lib_rt_exprdata` with H3.2-EXPRDATA shims). A library closure that does not fully lower is not copied, so its
caller is rejected (fail-closed).
stderr carries `L\t<module>\t<name>` (flushed) before each lowering so the Python
watchdog can name a declaration whose lowering does not return.
Names listed in the skip file (already recorded, or timed out) are not lowered.
-/

open Lean Lean.Compiler.LCNF LeanNative.IR

/-- Local callees of `c`. With `boxedAlias`, `pap F._boxed` of a local `F` names `F` (H3.2-C1b). -/
partial def collectLocalCalleesInto (localSet : Std.HashSet Name) (acc : Std.HashSet Name)
    (c : Code .impure) (boxedAlias : Bool := false) : Std.HashSet Name :=
  match c with
  | .let d k =>
    let acc := match d.value with
      | .pap (.str f "_boxed") _ _ =>
        if boxedAlias && localSet.contains f then acc.insert f
        else if localSet.contains (.str f "_boxed") then acc.insert (.str f "_boxed") else acc
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ => if localSet.contains fn then acc.insert fn else acc
      | _ => acc
    collectLocalCalleesInto localSet acc k boxedAlias
  | .fun d k _ | .jp d k =>
    collectLocalCalleesInto localSet (collectLocalCalleesInto localSet acc d.value boxedAlias) k boxedAlias
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectLocalCalleesInto localSet acc k boxedAlias
  | .cases cs => cs.alts.foldl (fun a alt => collectLocalCalleesInto localSet a alt.getCode boxedAlias) acc
  | .jmp _ _ | .return _ | .unreach _ => acc

/-- H3.2-N1: does the body call or partially apply an admitted `Nat` operation/conversion? -/
partial def callsNatRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .const fn _ _ _ => (LeanNative.Runtime.natRuntimeCalleeShim? fn).isSome
      | .pap fn _ _ => (LeanNative.Runtime.natRuntimeCalleeShim? (RealLCNFBridge.stripBoxedSuffix fn)).isSome
      | _ => false) || callsNatRuntime k
  | .fun d k _ | .jp d k => callsNatRuntime d.value || callsNatRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsNatRuntime k
  | .cases cs => cs.alts.any (fun alt => callsNatRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

/-- H3.2-A1: does the body call an admitted `Array` operation (a bridge shim callee)? -/
partial def callsArrRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ => (LeanNative.Runtime.arrRuntimeCalleeShim? fn).isSome
      | _ => false) || callsArrRuntime k
  | .fun d k _ | .jp d k => callsArrRuntime d.value || callsArrRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsArrRuntime k
  | .cases cs => cs.alts.any (fun alt => callsArrRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

/-- H3.2-BA: does the body call an admitted `ByteArray` read (a bridge shim callee)? -/
partial def callsBaRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ => (LeanNative.Runtime.baRuntimeCalleeShim? fn).isSome
      | _ => false) || callsBaRuntime k
  | .fun d k _ | .jp d k => callsBaRuntime d.value || callsBaRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsBaRuntime k
  | .cases cs => cs.alts.any (fun alt => callsBaRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

/-- H3.2-INT: does the body call one of the six admitted `Int` operations (a bridge shim callee)? -/
partial def callsIntRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ => (LeanNative.Runtime.intRuntimeCalleeShim? fn).isSome
      | _ => false) || callsIntRuntime k
  | .fun d k _ | .jp d k => callsIntRuntime d.value || callsIntRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsIntRuntime k
  | .cases cs => cs.alts.any (fun alt => callsIntRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

/-- H3.2-X 10a′/10b, H3.2-P1, H3.2-REPR-NAME, H3.2-PAP-LIB: does the body call (or partially apply,
    stripping `._boxed`) an admitted `String` operation, `mixHash`, fused `ptrEq`, `Int` (in `pap`),
    H3.2-REPR-NAME, H3.2-CONV-BA-EMPTY, H3.2-PANIC (nullary default included), or H3.2-EXPRDATA shim? -/
partial def callsStrRuntime (c : Code .impure) : Bool :=
  let isStrShim (fn : Name) : Bool :=
    (LeanNative.Runtime.strSymOfLCNFName? fn).isSome || (LeanNative.Runtime.mixHashCalleeShim? fn).isSome ||
      (LeanNative.Runtime.ptrEqCalleeShim? fn).isSome ||
      (LeanNative.Runtime.reprNameRuntimeCalleeShim? fn).isSome ||
      (LeanNative.Runtime.convBaEmptyRuntimeCalleeShim? fn).isSome ||
      (LeanNative.Runtime.panicRuntimeCalleeShim? fn).isSome ||
      (LeanNative.Runtime.panicNullaryCalleeShim? fn).isSome ||
      (LeanNative.Runtime.exprDataRuntimeCalleeShim? fn).isSome ||
      (LeanNative.Runtime.baStrRuntimeCalleeShim? fn).isSome ||
      (LeanNative.Runtime.strExtRuntimeCalleeShim? fn).isSome ||
      (LeanNative.Runtime.hostedIoFsRuntimeCalleeShim? fn).isSome ||
      (LeanNative.Runtime.waveBRuntimeCalleeShim? fn).isSome
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .const fn _ _ _ => isStrShim fn
      | .pap fn _ _ =>
        let base := RealLCNFBridge.stripBoxedSuffix fn
        isStrShim base || (LeanNative.Runtime.intRuntimeCalleeShim? base).isSome
      | _ => false) || callsStrRuntime k
  | .fun d k _ | .jp d k => callsStrRuntime d.value || callsStrRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsStrRuntime k
  | .cases cs => cs.alts.any (fun alt => callsStrRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

/-- H3.2-C1a: does the body apply a closure or build a partial application (a closure shim callee)? -/
partial def callsClosureRuntime (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fvar _ args => !args.isEmpty
      | .pap _ _ _ => true
      | _ => false) || callsClosureRuntime k
  | .fun d k _ | .jp d k => callsClosureRuntime d.value || callsClosureRuntime k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsClosureRuntime k
  | .cases cs => cs.alts.any (fun alt => callsClosureRuntime alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

/-- True iff `c` contains a call to a `PtrEqFusion` or `PanicNullaryFusion` synthetic shim. -/
partial def callsTrustedFusionShim (c : Code .impure) : Bool :=
  match c with
  | .let d k =>
    (match d.value with
      | .fap fn _ _ | .const fn _ _ _ =>
        (LeanNative.Runtime.ptrEqCalleeShim? fn).isSome ||
        (LeanNative.Runtime.panicNullaryCalleeShim? fn).isSome
      | .pap fn _ _ =>
        let base := RealLCNFBridge.stripBoxedSuffix fn
        (LeanNative.Runtime.ptrEqCalleeShim? base).isSome ||
        (LeanNative.Runtime.panicNullaryCalleeShim? base).isSome
      | _ => false) || callsTrustedFusionShim k
  | .fun d k _ | .jp d k => callsTrustedFusionShim d.value || callsTrustedFusionShim k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => callsTrustedFusionShim k
  | .cases cs => cs.alts.any (fun alt => callsTrustedFusionShim alt.getCode)
  | .jmp _ _ | .return _ | .unreach _ => false

def sortStrings (xs : List String) : List String :=
  (xs.toArray.qsort (· < ·)).toList

def csvStrings (xs : List String) : String :=
  ",".intercalate (sortStrings xs)

def declRawCallees (localSet : Std.HashSet Name) (d : Decl .impure) : Std.HashSet Name :=
  match d.value with
  | .code c => collectLocalCalleesInto localSet {} c (boxedAlias := true)
  | _ => {}

def declCallsSelf (localSet : Std.HashSet Name) (d : Decl .impure) : Bool :=
  (declRawCallees localSet d).contains d.name

def declLocalCalleesCsv (localSet : Std.HashSet Name) (d : Decl .impure) : String :=
  let raw := declRawCallees localSet d
  csvStrings ((raw.toList.filter (· != d.name)).map Name.toString)

def declUsesTrustedFusion (d : Decl .impure) : Bool :=
  match d.value with
  | .code c =>
    let cFused := LeanNative.IR.PanicNullaryFusion.fusePanicNullaryCode {}
      (LeanNative.IR.PtrEqFusion.fusePtrEqCode c)
    callsTrustedFusionShim cFused
  | _ => false

def declShimFamilies (d : Decl .impure) (ld? : Option LNIRDecl) (copies : List LNIRDecl) :
    Bool × Bool × Bool × Bool × Bool × Bool × Bool × List String :=
  let cFused? : Option (Code .impure) := match d.value with
    | .code c =>
      some (LeanNative.IR.PanicNullaryFusion.fusePanicNullaryCode {}
        (LeanNative.IR.PtrEqFusion.fusePtrEqCode c))
    | _ => none
  let usesNat := match d.value with | .code c => callsNatRuntime c | _ => false
  let usesArr := match d.value with | .code c => callsArrRuntime c | _ => false
  let usesBa := match d.value, ld? with
    | .code c, some ld =>
      callsBaRuntime c &&
      (let r := toString (repr ld)
       LeanNative.Runtime.BaSym.all.any fun b => r.contains s!"\"{b.shim}\"")
    | _, _ => false
  let usesInt := match d.value with | .code c => callsIntRuntime c | _ => false
  let usesClosure := match d.value with | .code c => callsClosureRuntime c | _ => false
  let usesStr := match cFused? with | some cf => callsStrRuntime cf | none => false
  let usesLib := copies.any (fun h => !LeanNative.IR.JpOutline.isJpHelperSymbol h.name)
  let fams : List String :=
    (if usesArr then ["arr"] else []) ++
    (if usesBa then ["ba"] else []) ++
    (if usesClosure then ["closure"] else []) ++
    (if usesInt then ["int"] else []) ++
    (if usesLib then ["lib"] else []) ++
    (if usesNat then ["nat"] else []) ++
    (if usesStr then ["str"] else [])
  (usesNat, usesArr, usesBa, usesInt, usesClosure, usesStr, usesLib, fams)

def formatRow (m : Name) (d : Decl .impure) (st reason : String)
    (localSet : Std.HashSet Name) (usesJpOutline : Bool) (fams : List String) : String :=
  let callsSelf := declCallsSelf localSet d
  let calleesCsv := declLocalCalleesCsv localSet d
  let usesPrepass := usesJpOutline || declUsesTrustedFusion d
  s!"D\t{m}\t{d.name}\t{st}\t{reason}\t{callsSelf}\t{calleesCsv}\t{usesPrepass}\t{csvStrings fams}"

partial def declInMutualCycle (declMap : Std.HashMap Name (List Name)) (target : Name) : Bool :=
  let rec reaches (visited : Std.HashSet Name) (frontier : Array Name) : Bool :=
    match frontier.back? with
    | none => false
    | some cur =>
      let rest := frontier.pop
      if cur == target then true
      else if visited.contains cur then reaches visited rest
      else reaches (visited.insert cur) ((declMap.getD cur []).foldl (·.push ·) rest)
  reaches {} (declMap.getD target []).toArray

def runCoreOnEnv (env : Environment) (x : CoreM α) : IO (Except String α) := do
  let ctx : Core.Context := { fileName := "<h3.4>", fileMap := default, maxHeartbeats := 0 }
  let res ← (x.run' ctx { env := env }).toIO'
  match res with
  | .ok v => return .ok v
  | .error e => return .error (← e.toMessageData.toString)

def toImpureDecls (env : Environment) (decls : Array (Decl .pure)) : IO (Array (Decl .impure)) := do
  let res ← runCoreOnEnv env (CompilerM.run (phase := .mono) do
    let decls ← decls.mapM (fun d => d.internalize)
    let mut impDecls : Array (Decl .impure) ← toImpure.run decls
    for p in builtinPassManager.impurePasses do
      if h : p.phase.toPurity = .impure ∧ p.phaseOut.toPurity = .impure then
        let declsCast : Array (Decl p.phase.toPurity) := h.1.symm ▸ impDecls
        let next ← (withPhase .impure (p.run declsCast) : CompilerM _)
        impDecls := h.2 ▸ next
    return impDecls)
  match res with
  | .ok d => return d
  | .error e => throw (IO.userError s!"module toImpure conversion failed: {e}")

def clean (s : String) : String :=
  ((s.splitOn "\n").headD "").replace "\t" " "

/-- Namespace-safe deterministic symbol for `WholeModuleClosure.HetEntry` closure checking.
    Never starts with `"lean_"`, satisfying `WholeModuleClosure.isSafeLocalSym`. -/
def mkClosureLocalSym (n : Name) : String :=
  "cl_" ++ String.ofList (n.toString.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')

private def addUniqueExprLocal (xs : List Expr) (e : Expr) : List Expr :=
  if xs.contains e then xs else xs ++ [e]

private def addUniqueNameLocal (xs : List Name) (n : Name) : List Name :=
  if xs.contains n then xs else xs ++ [n]

private partial def collectCodeTypeExprsLocal (acc : List Expr) (code : Code .impure) : List Expr :=
  match code with
  | .let decl k => collectCodeTypeExprsLocal (addUniqueExprLocal acc decl.type) k
  | .jp decl k | .fun decl k _ =>
    let acc1 := decl.params.foldl (fun a p => addUniqueExprLocal a p.type) (addUniqueExprLocal acc decl.type)
    collectCodeTypeExprsLocal (collectCodeTypeExprsLocal acc1 decl.value) k
  | .cases c =>
    c.alts.foldl (fun a alt =>
      let a1 := match alt with
        | .alt _ ps _ _ => ps.foldl (fun s p => addUniqueExprLocal s p.type) a
        | _ => a
      collectCodeTypeExprsLocal a1 alt.getCode) (addUniqueExprLocal acc c.resultType)
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectCodeTypeExprsLocal acc k
  | .jmp _ _ | .return _ | .unreach _ => acc

private def collectLetValueCtorAndCalleeNamesLocal (ctors callees : List Name)
    (lv : LetValue .impure) : List Name × List Name :=
  match lv with
  | .ctor info _ _ | .reuse _ info _ _ _ => (addUniqueNameLocal ctors info.name, callees)
  | .fap fn _ _ | .pap fn _ _ => (ctors, addUniqueNameLocal callees fn)
  | _ => (ctors, callees)

private partial def collectCodeCtorAndCalleeNamesLocal (ctors callees : List Name)
    (code : Code .impure) : List Name × List Name :=
  match code with
  | .let decl k =>
    let (c1, f1) := collectLetValueCtorAndCalleeNamesLocal ctors callees decl.value
    collectCodeCtorAndCalleeNamesLocal c1 f1 k
  | .jp decl k | .fun decl k _ =>
    let (c1, f1) := collectCodeCtorAndCalleeNamesLocal ctors callees decl.value
    collectCodeCtorAndCalleeNamesLocal c1 f1 k
  | .cases c =>
    c.alts.foldl (fun (cs, fs) alt =>
      let cs' := match alt with
        | .ctorAlt info _ _ => addUniqueNameLocal cs info.name
        | .alt cname _ _ _ => addUniqueNameLocal cs cname
        | .default _ => cs
      collectCodeCtorAndCalleeNamesLocal cs' fs alt.getCode) (ctors, callees)
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectCodeCtorAndCalleeNamesLocal ctors callees k
  | .jmp _ _ | .return _ | .unreach _ => (ctors, callees)

/-- True iff `n` is a synthetic closure runtime callee (matching `ClosureBridge.closureSymOfCallee?`). -/
def isClosureSyntheticCallee (n : Name) : Bool :=
  if n == RealLCNFBridge.closureAllocCallee then true
  else if n == RealLCNFBridge.closureSetCallee then true
  else match n with
    | .num p k => p == `_lean_native.closure.apply && (LeanNative.Runtime.ClosureRtSym.applyOfArity? k).isSome
    | _ => false

/-- Exact 17 non-closure H3.2 runtime-shim families admitted by
    `WholeModuleClosure.RtNoClosuresCalleesWF` (strictly excluding closures and `"lib"`). -/
def isAdmittedRtNoClosuresCallee (n : Name) : Bool :=
  !isClosureSyntheticCallee n &&
  ((LeanNative.Runtime.natRuntimeCalleeShim? n).isSome ||
   (LeanNative.Runtime.arrRuntimeCalleeShim? n).isSome ||
   (LeanNative.Runtime.strRuntimeCalleeShim? n).isSome ||
   (LeanNative.Runtime.mixHashCalleeShim? n).isSome ||
   (LeanNative.Runtime.ptrEqCalleeShim? n).isSome ||
   (LeanNative.Runtime.baRuntimeCalleeShim? n).isSome ||
   (LeanNative.Runtime.intRuntimeCalleeShim? n).isSome ||
   (LeanNative.Runtime.reprNameRuntimeCalleeShim? n).isSome ||
   (LeanNative.Runtime.convBaEmptyRuntimeCalleeShim? n).isSome ||
   (LeanNative.Runtime.panicRuntimeCalleeShim? n).isSome ||
   (LeanNative.Runtime.exprDataRuntimeCalleeShim? n).isSome ||
   (LeanNative.Runtime.panicNullaryCalleeShim? n).isSome ||
   (LeanNative.Runtime.baStrRuntimeCalleeShim? n).isSome ||
   (LeanNative.Runtime.strExtRuntimeCalleeShim? n).isSome ||
   (LeanNative.Runtime.hostedIoFsRuntimeCalleeShim? n).isSome ||
   (LeanNative.Runtime.waveBRuntimeCalleeShim? n).isSome ||
   (LeanNative.Runtime.mtStTasksRuntimeCalleeShim? n).isSome)

/-- Build a per-declaration `RealBridgeCtx` for `WholeModuleClosure.lowerHetModule` with
    deterministic local symbols (`mkClosureLocalSym`) and zero trusted pre-passes. -/
def buildHetBridgeCtxM (d : Decl .impure) (localCallees : List Name) :
    CoreM (Option RealLCNFBridge.RealBridgeCtx) := do
  match d.value with
  | .code c =>
    try
      let env ← getEnv
      let mut paramTypeMap : List (FVarId × LNIRType) := []
      for p in d.params do
        paramTypeMap := paramTypeMap ++ [(p.fvarId, LeanNative.IR.lowerImpureType p.type (some env))]
      let initState : LeanNative.IR.BridgeState := {
        selfDeclName := d.name
        localDeclNames := localCallees.toArray
        arch := .x86_64
        allowStage1DHeap := true
        allowClosures := false
      }
      let action : LeanNative.IR.BridgeM RealLCNFBridge.RealBridgeCtx := do
        let knownCtors ← LeanNative.IR.collectKnownFVarCtorsM d c true
        let typeExprs := d.type :: (d.params.toList.map (·.type) ++ collectCodeTypeExprsLocal [] c)
        let (ctors, callees) := collectCodeCtorAndCalleeNamesLocal [] [] c
        LeanNative.IR.buildRealBridgeCtxM typeExprs (ctors ++ knownCtors.toList.map Prod.snd)
          callees paramTypeMap knownCtors.toList
      let (ctx0, _) ← action.run initState
      let localSet : Std.HashSet Name := localCallees.foldl (·.insert ·) {}
      let mappedLocalCallees := ctx0.localCallees.map fun (fn, sym) =>
        if localSet.contains fn then (fn, mkClosureLocalSym fn) else (fn, sym)
      return some { ctx0 with localCallees := mappedLocalCallees }
    catch _ =>
      return none
  | .extern _ => return none

/-- Per-declaration metadata tracked for `WholeModuleClosure` graduation (`L4-W3`). -/
structure ClosureDeclInfo where
  decl         : Decl .impure
  callees      : List Name
  usesPrepass  : Bool
  usesLib      : Bool
  callsSelf    : Bool
  usesClosure  : Bool
  ctx?         : Option RealLCNFBridge.RealBridgeCtx

/-- Helper: if an optional expected shim symbol is `some expected`, it must equal `sym`. -/
private def optShimMatches (o : Option String) (sym : String) : Bool :=
  match o with
  | none => true
  | some expected => expected == sym

/-- Executable boolean mirror of `WholeModuleClosure.RtNoClosuresCalleesWF`
    (`LeanNative/Proofs/H3/WholeModuleClosure.lean:436-456`):
    every local callee `(fn, _)` resolved by `e.ctx.findLocalCallee? fn = some sym` must:
    1. NOT be a synthetic closure callee (`!isClosureSyntheticCallee fn`); and
    2. Agree with the exact runtime shim symbol required by every one of the 17 non-closure
       H3.2 runtime-shim families (`nat`, `arr`, `str`, `mixHash`, `ptrEq`, `ba`, `int`, `rn`,
       `cb`, `panic`, `exprData`, `panicNull`, `baStr`, `strExt`, `hostedIoFs`, `waveB`,
       `mtStTasks`). -/
def checkEntryRtNoClosuresCalleesWF (e : LeanNative.IR.WholeModuleClosure.HetEntry) : Bool :=
  e.ctx.localCallees.all fun (fn, _) =>
    match e.ctx.findLocalCallee? fn with
    | none => true
    | some sym =>
      !isClosureSyntheticCallee fn &&
      optShimMatches (LeanNative.Runtime.natRuntimeCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.arrRuntimeCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.strRuntimeCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.mixHashCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.ptrEqCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.baRuntimeCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.intRuntimeCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.reprNameRuntimeCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.convBaEmptyRuntimeCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.panicRuntimeCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.exprDataRuntimeCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.panicNullaryCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.baStrRuntimeCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.strExtRuntimeCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.hostedIoFsRuntimeCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.waveBRuntimeCalleeShim? fn) sym &&
      optShimMatches (LeanNative.Runtime.mtStTasksRuntimeCalleeShim? fn) sym

/-- Whole-module `RtNoClosuresCalleesWF` shim-symbol agreement check over every entry. -/
def checkHetRtNoClosuresCalleesWF (entries : List LeanNative.IR.WholeModuleClosure.HetEntry) : Bool :=
  entries.all checkEntryRtNoClosuresCalleesWF

/-- Phase 5 Lane 4 (`L4-W3`): sound whole-module `FuncsRel` graduation gate matching
    `WholeModuleClosure.wholeModuleHet_pure_sound` and `wholeModuleHet_rt_no_closures_sound`.
    Requires every declaration in `Reach*(root)` to:
    1. Be lowered with `usesPrepass = false`, `usesLib = false`, `callsSelf = false`,
       `usesClosure = false` (no `"lib"` copies, no self-recursion, no closure-table assumption);
    2. Have a valid `RealBridgeCtx` on `.x86_64`;
    3. Satisfy `checkHetModuleCallees entries`, `checkHetClosedOver isAdmittedRtNoClosuresCallee entries`,
       AND `checkHetRtNoClosuresCalleesWF entries` (exact shim-symbol agreement for all 17
       non-closure H3.2 runtime-shim families + zero synthetic closure callees);
    4. Actually succeed under `WholeModuleClosure.lowerHetModule entries` with
       `checkHetLoweredMatchesFuels entries ds = true`. -/
partial def checkClosureFuncsRel
    (lowered : Std.HashMap Name ClosureDeclInfo) (root : Name) : Bool :=
  let rec collect (visited : Std.HashSet Name) (order : List Name) (frontier : List Name) :
      Option (List Name) :=
    match frontier with
    | [] => some order
    | cur :: rest =>
      if visited.contains cur then collect visited order rest
      else
        match lowered.get? cur with
        | none => none
        | some info =>
          if info.usesPrepass || info.usesLib || info.callsSelf || info.usesClosure then none
          else collect (visited.insert cur) (cur :: order) (info.callees ++ rest)
  match collect {} [] [root] with
  | none => false
  | some names =>
    let entries : List LeanNative.IR.WholeModuleClosure.HetEntry := names.filterMap fun nm =>
      match lowered.get? nm with
      | none => none
      | some info =>
        match info.ctx? with
        | none => none
        | some ctx =>
          some {
            fuel := LeanNative.IR.WholeModuleClosure.recordedDeclFuel info.decl
            ctx := ctx
            decl := info.decl
            sym := mkClosureLocalSym info.decl.name
            usesTrustedPrepass := info.usesPrepass
          }
    entries.length == names.length &&
      entries.all (fun e => e.ctx.arch == .x86_64) &&
      LeanNative.IR.WholeModuleClosure.checkHetModuleCallees entries &&
      LeanNative.IR.WholeModuleClosure.checkHetClosedOver isAdmittedRtNoClosuresCallee entries &&
      checkHetRtNoClosuresCalleesWF entries &&
      (match LeanNative.IR.WholeModuleClosure.lowerHetModule entries with
       | .ok ds => LeanNative.IR.WholeModuleClosure.checkHetLoweredMatchesFuels entries ds
       | .error _ => false)

/-- Executable `--self-test` for `checkClosureFuncsRel` exercising real `Decl .impure` +
    `WholeModuleClosure.lowerHetModule` + `checkHetModuleCallees` + `checkHetClosedOver` +
    `checkHetRtNoClosuresCalleesWF` + `checkHetLoweredMatchesFuels` on concrete multi-declaration
    pure and runtime-shim cones, plus fail-closed rejection of 6 adversarial mutants. -/
def runClosureFuncsRelSelfTest : IO Unit := do
  let mkFVar (n : Nat) : FVarId := { name := .num `_st n }
  let u64Ty : Expr := .const ``UInt64 []
  let objTy : Expr := .const `lcAny []
  -- 1. Pure 2-decl cone: callerPure(x : UInt64) -> leafPure(x : UInt64)
  let leafPureName : Name := `SelfTest.leafPure
  let callerPureName : Name := `SelfTest.callerPure
  let leafPureDecl : Decl .impure := {
    name := leafPureName, levelParams := [], type := u64Ty
    params := #[⟨mkFVar 1, `x, u64Ty, false⟩]
    value := .code (.return (mkFVar 1))
    inlineAttr? := none
  }
  let callerPureDecl : Decl .impure := {
    name := callerPureName, levelParams := [], type := u64Ty
    params := #[⟨mkFVar 2, `x, u64Ty, false⟩]
    value := .code (.let ⟨mkFVar 3, `r, u64Ty, .fap leafPureName #[.fvar (mkFVar 2)] rfl⟩ (.return (mkFVar 3)))
    inlineAttr? := none
  }
  let leafPureCtx : RealLCNFBridge.RealBridgeCtx := {
    arch := .x86_64, allowStage1DHeap := true
    paramTypeMap := [(mkFVar 1, .i64)]
    localCallees := []
    retIsHeapPtr := false
  }
  let callerPureCtx : RealLCNFBridge.RealBridgeCtx := {
    arch := .x86_64, allowStage1DHeap := true
    paramTypeMap := [(mkFVar 2, .i64)]
    localCallees := [(leafPureName, mkClosureLocalSym leafPureName)]
    calleeParamAbi := [(leafPureName, [(false, false)])]
    retIsHeapPtr := false
  }
  let pureMap : Std.HashMap Name ClosureDeclInfo :=
    ({} : Std.HashMap Name ClosureDeclInfo)
      |>.insert leafPureName {
        decl := leafPureDecl, callees := [], usesPrepass := false,
        usesLib := false, callsSelf := false, usesClosure := false, ctx? := some leafPureCtx
      }
      |>.insert callerPureName {
        decl := callerPureDecl, callees := [leafPureName], usesPrepass := false,
        usesLib := false, callsSelf := false, usesClosure := false, ctx? := some callerPureCtx
      }
  if !checkClosureFuncsRel pureMap callerPureName then
    throw (IO.userError "[h3.4-lowering-lean] FAIL: pure 2-decl cone unexpectedly rejected")

  -- 2. Runtime-shim (no-closures) 2-decl cone: callerNat(a, b) -> leafNat(a, b) -> Nat.add(a, b)
  let leafNatName : Name := `SelfTest.leafNat
  let callerNatName : Name := `SelfTest.callerNat
  let leafNatDecl : Decl .impure := {
    name := leafNatName, levelParams := [], type := objTy
    params := #[⟨mkFVar 10, `a, objTy, true⟩, ⟨mkFVar 11, `b, objTy, true⟩]
    value := .code (.let ⟨mkFVar 12, `s, objTy, .fap ``Nat.add #[.fvar (mkFVar 10), .fvar (mkFVar 11)] rfl⟩ (.return (mkFVar 12)))
    inlineAttr? := none
  }
  let callerNatDecl : Decl .impure := {
    name := callerNatName, levelParams := [], type := objTy
    params := #[⟨mkFVar 20, `a, objTy, true⟩, ⟨mkFVar 21, `b, objTy, true⟩]
    value := .code (.let ⟨mkFVar 22, `r, objTy, .fap leafNatName #[.fvar (mkFVar 20), .fvar (mkFVar 21)] rfl⟩ (.return (mkFVar 22)))
    inlineAttr? := none
  }
  let leafNatCtx : RealLCNFBridge.RealBridgeCtx := {
    arch := .x86_64, allowStage1DHeap := true
    paramTypeMap := [(mkFVar 10, .taggedPtr), (mkFVar 11, .taggedPtr)]
    localCallees := [(``Nat.add, "lean_native_rt_nat_add")]
    calleeParamAbi := [(``Nat.add, [(true, true), (true, true)])]
    retIsHeapPtr := true
  }
  let callerNatCtx : RealLCNFBridge.RealBridgeCtx := {
    arch := .x86_64, allowStage1DHeap := true
    paramTypeMap := [(mkFVar 20, .taggedPtr), (mkFVar 21, .taggedPtr)]
    localCallees := [(leafNatName, mkClosureLocalSym leafNatName)]
    calleeParamAbi := [(leafNatName, [(true, true), (true, true)])]
    retIsHeapPtr := true
  }
  let rtNatMap : Std.HashMap Name ClosureDeclInfo :=
    ({} : Std.HashMap Name ClosureDeclInfo)
      |>.insert leafNatName {
        decl := leafNatDecl, callees := [], usesPrepass := false,
        usesLib := false, callsSelf := false, usesClosure := false, ctx? := some leafNatCtx
      }
      |>.insert callerNatName {
        decl := callerNatDecl, callees := [leafNatName], usesPrepass := false,
        usesLib := false, callsSelf := false, usesClosure := false, ctx? := some callerNatCtx
      }
  if !checkClosureFuncsRel rtNatMap callerNatName then
    throw (IO.userError "[h3.4-lowering-lean] FAIL: rt_nat 2-decl cone unexpectedly rejected")

  -- 3. Mutant: wrong shim symbol for Nat.add ("lean_native_rt_nat_sub" instead of "lean_native_rt_nat_add")
  let badShimCtx : RealLCNFBridge.RealBridgeCtx := {
    leafNatCtx with localCallees := [(``Nat.add, "lean_native_rt_nat_sub")]
  }
  let badShimMap := rtNatMap.insert leafNatName {
    decl := leafNatDecl, callees := [], usesPrepass := false,
    usesLib := false, callsSelf := false, usesClosure := false, ctx? := some badShimCtx
  }
  if checkClosureFuncsRel badShimMap callerNatName then
    throw (IO.userError "[h3.4-lowering-lean] FAIL: wrong runtime shim symbol was NOT rejected")

  -- 4. Mutant: "lib" copy dependency in cone
  let libMap := pureMap.insert leafPureName {
    decl := leafPureDecl, callees := [], usesPrepass := false,
    usesLib := true, callsSelf := false, usesClosure := false, ctx? := some leafPureCtx
  }
  if checkClosureFuncsRel libMap callerPureName then
    throw (IO.userError "[h3.4-lowering-lean] FAIL: usesLib=true leaf was NOT rejected")

  -- 5. Mutant: calls_self direct recursion in cone
  let selfRecMap := pureMap.insert leafPureName {
    decl := leafPureDecl, callees := [], usesPrepass := false,
    usesLib := false, callsSelf := true, usesClosure := false, ctx? := some leafPureCtx
  }
  if checkClosureFuncsRel selfRecMap callerPureName then
    throw (IO.userError "[h3.4-lowering-lean] FAIL: callsSelf=true leaf was NOT rejected")

  -- 6. Mutant: closure-table dependency (both flag and synthetic closure callee in ctx.localCallees)
  let closureFlagMap := pureMap.insert leafPureName {
    decl := leafPureDecl, callees := [], usesPrepass := false,
    usesLib := false, callsSelf := false, usesClosure := true, ctx? := some leafPureCtx
  }
  let closureCtx : RealLCNFBridge.RealBridgeCtx := {
    leafPureCtx with localCallees := [(RealLCNFBridge.closureAllocCallee, "lean_native_rt_alloc_closure")]
  }
  let closureCalleeMap := pureMap.insert leafPureName {
    decl := leafPureDecl, callees := [], usesPrepass := false,
    usesLib := false, callsSelf := false, usesClosure := false, ctx? := some closureCtx
  }
  if checkClosureFuncsRel closureFlagMap callerPureName || checkClosureFuncsRel closureCalleeMap callerPureName then
    throw (IO.userError "[h3.4-lowering-lean] FAIL: closure-table dependency was NOT rejected")

  -- 7. Mutant: trusted pre-pass taint in cone
  let prepassMap := pureMap.insert leafPureName {
    decl := leafPureDecl, callees := [], usesPrepass := true,
    usesLib := false, callsSelf := false, usesClosure := false, ctx? := some leafPureCtx
  }
  if checkClosureFuncsRel prepassMap callerPureName then
    throw (IO.userError "[h3.4-lowering-lean] FAIL: usesPrepass=true leaf was NOT rejected")

  IO.println "[h3.4-lowering-lean] self-test OK: verified_cones=2 (pure_2decl, rt_nat_2decl), mutants_rejected=6 (wrong_shim, lib, self_rec, closure_flag, closure_callee, prepass)"

unsafe def main (args : List String) : IO Unit := do
  if args == ["--self-test"] then
    runClosureFuncsRelSelfTest
    return
  let oleanDir :: skipFile :: modArgs := args
    | throw (IO.userError "usage: <oleans> <skip file> <module>... | --self-test")
  enableInitializersExecution
  initSearchPath (← findSysroot) [oleanDir]
  let mods := modArgs.toArray.map String.toName
  let mut skip : Std.HashSet String := {}
  for l in (← IO.FS.lines skipFile) do
    if !l.isEmpty then skip := skip.insert l
  let env ← importModules (mods.map (fun m => { module := m })) {} (loadExts := true)
  let err ← IO.getStderr
  let mut group : Array (Name × Decl .impure) := #[]
  for m in mods do
    let some idx := env.getModuleIdx? m
      | throw (IO.userError s!"module `{m}` not found in the imported environment")
    for d in (← toImpureDecls env (monoExt.getModuleEntries env idx)) do
      if !isCompilerGeneratedAuxDecl env d.name then group := group.push (m, d)
  let mut localSet : Std.HashSet Name := {}
  for (_, d) in group do localSet := localSet.insert d.name
  let mut callGraph : Std.HashMap Name (List Name) := {}
  let mut calleeMap : Std.HashMap Name (List Name) := {}
  for (_, d) in group do
    if let .code c := d.value then
      callGraph := callGraph.insert d.name ((collectLocalCalleesInto localSet {} c).toList.filter (· != d.name))
      calleeMap := calleeMap.insert d.name
        ((collectLocalCalleesInto localSet {} c (boxedAlias := true)).toList.filter (· != d.name))
  err.putStrLn s!"G\t{group.size}"; err.flush
  let mut handledMutual : Std.HashSet Name := {}
  let mut loweredInfo : Std.HashMap Name ClosureDeclInfo := {}
  let mut pendingClosure : Array Name := #[]
  for (m, d) in group do
    let n := d.name.toString
    if skip.contains n || handledMutual.contains d.name then continue
    if declInMutualCycle callGraph d.name then
      let scc := LeanNative.IR.MutualScc.collectMutualSccEntries callGraph group d.name
      for (_, dm) in scc do
        handledMutual := handledMutual.insert dm.name
      if scc.any (fun (_, dm) => skip.contains dm.name.toString) then
        let msg := "[lean-native] mutual SCC atomic rejection: sibling timed out"
        for (m2, dm) in scc do
          let n2 := dm.name.toString
          if !skip.contains n2 then
            IO.println (formatRow m2 dm "rejected" msg localSet false [])
        (← IO.getStdout).flush
        continue
      match ← runCoreOnEnv env (scc.toList.mapM fun (_, dm) =>
          LeanNative.IR.MutualScc.readSccMemberSpecM dm .x86_64) with
      | .error e =>
        let msg := clean s!"[lean-native] mutual SCC atomic rejection: precheck error: {e}"
        for (m2, dm) in scc do
          IO.println (formatRow m2 dm "rejected" msg localSet false [])
      | .ok specs =>
        match LeanNative.IR.MutualScc.sccAtomicPrecheck specs with
        | .error rej =>
          let msg := clean rej.describe
          for (m2, dm) in scc do
            IO.println (formatRow m2 dm "rejected" msg localSet false [])
        | .ok () =>
          let sccNames := scc.map (·.2.name)
          let mut results : List (Name × Except String Unit) := []
          let mut sccMeta : Std.HashMap Name (Bool × List String) := {}
          for (m2, dm) in scc do
            let n2 := dm.name.toString
            err.putStrLn s!"L\t{m2}\t{n2}"; err.flush
            let callees := LeanNative.IR.MutualScc.buildSccMemberCallees sccNames
              (calleeMap.getD dm.name []).toArray
            match ← runCoreOnEnv env (ingestImpureDeclWithLibM dm callees .x86_64 true true) with
            | .ok (ld, copies) =>
              let usesJp := copies.any (fun h => LeanNative.IR.JpOutline.isJpHelperSymbol h.name)
              let (_, _, _, _, _, _, _, fams) := declShimFamilies dm (some ld) copies
              sccMeta := sccMeta.insert dm.name (usesJp, fams)
              results := results ++ [(dm.name, .ok ())]
            | .error e => results := results ++ [(dm.name, .error (clean e))]
          let outcome := LeanNative.IR.MutualScc.sccAtomicFinalize results
          let st := LeanNative.IR.MutualScc.mutualSccOutcomeStatus outcome
          match outcome with
          | .ok _ =>
            for (m2, dm) in scc do
              let (usesJp, fams) := sccMeta.getD dm.name (false, [])
              let usesPre := usesJp || declUsesTrustedFusion dm
              let usesLib := fams.contains "lib"
              let usesClo := fams.contains "closure"
              let callsSelf := declCallsSelf localSet dm
              let memCallees := (LeanNative.IR.MutualScc.buildSccMemberCallees sccNames
                (calleeMap.getD dm.name []).toArray).toList
              let ctx? ←
                if !usesPre && !usesLib && !callsSelf && !usesClo then
                  match ← runCoreOnEnv env (buildHetBridgeCtxM dm memCallees) with
                  | .ok c? => pure c?
                  | .error _ => pure none
                else pure none
              loweredInfo := loweredInfo.insert dm.name {
                decl := dm, callees := memCallees, usesPrepass := usesPre,
                usesLib := usesLib, callsSelf := callsSelf, usesClosure := usesClo, ctx? := ctx?
              }
              if st == "lowered_unproved" && !usesPre && !usesLib && !callsSelf && !usesClo then
                pendingClosure := pendingClosure.push dm.name
              IO.println (formatRow m2 dm st "" localSet usesJp fams)
          | .error rej =>
            let msg := clean rej.describe
            for (m2, dm) in scc do
              IO.println (formatRow m2 dm st msg localSet false [])
      (← IO.getStdout).flush
      continue
    err.putStrLn s!"L\t{m}\t{n}"; err.flush
    let callees := (calleeMap.getD d.name []).toArray
    match ← runCoreOnEnv env (ingestImpureDeclWithLibM d callees .x86_64 true true) with
    | .ok (ld, copies) =>
      let (usesNat, usesArr, usesBa, usesInt, usesClosure, usesStr, usesLib, fams) :=
        declShimFamilies d (some ld) copies
      let usesJpOutline := copies.any (fun h => LeanNative.IR.JpOutline.isJpHelperSymbol h.name)
      let usesPrepass := usesJpOutline || declUsesTrustedFusion d
      let callsSelf := declCallsSelf localSet d
      let ctx? ←
        if !usesPrepass && !usesLib && !callsSelf && !usesClosure then
          match ← runCoreOnEnv env (buildHetBridgeCtxM d callees.toList) with
          | .ok c? => pure c?
          | .error _ => pure none
        else pure none
      loweredInfo := loweredInfo.insert d.name {
        decl := d, callees := callees.toList, usesPrepass := usesPrepass,
        usesLib := usesLib, callsSelf := callsSelf, usesClosure := usesClosure, ctx? := ctx?
      }
      let st :=
        if !callees.isEmpty && !usesPrepass && !usesLib && !callsSelf && !usesClosure then
          if checkClosureFuncsRel loweredInfo d.name then "proved_closure_funcsrel"
          else "lowered_unproved"
        else if !callees.isEmpty || usesJpOutline then "lowered_unproved"
        else if !copies.isEmpty then "proved_lib"
        else if usesStr || (usesBa && usesClosure) then "proved_str"
        else if usesClosure then "proved_closure"
        else if usesArr || usesBa then "proved_arr"
        else if usesNat || usesInt then "proved_nat" else "proved"
      if st == "lowered_unproved" && !callees.isEmpty && !usesPrepass && !usesLib && !callsSelf && !usesClosure then
        pendingClosure := pendingClosure.push d.name
      IO.println (formatRow m d st "" localSet usesJpOutline fams)
    | .error e => IO.println (formatRow m d "rejected" (clean e) localSet false [])
    (← IO.getStdout).flush
  for nm in pendingClosure do
    if checkClosureFuncsRel loweredInfo nm then
      IO.println s!"U\t{nm}\tproved_closure_funcsrel"
  (← IO.getStdout).flush
  err.putStrLn "DONE"; err.flush
