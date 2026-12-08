import LeanNative.IR.LCNFIngest
import LeanNative.Backend.RuntimeAbi
import LeanNative.Backend.LLVMLower
import LeanNative.Backend.LLVMAst.PP
import LeanNative.Backend.LLVMAst.Parse
import LeanNative.Proofs.IngestAndLoweringProofs
import LeanNative.Proofs.LLVMAst.ModuleRoundtripProofs
import LeanNative.Semantics.Wave1Specs

/-!
# Wave 1 Rows 3 and 4: slice shims and world-token erasure

Kernel theorems connecting `LCNFIngest` / `RuntimeAbi` / `LLVMLower` to `Wave1Specs`:

* `externShimSym` sends every canonical `ByteArray` / `Array` C name that has a shim to a
  registered `lean_native_rt_*` symbol that `validateRuntimeShimCall` accepts.
* `sliceExtCall` models the lowered `byte_array_uget`, `array_uget` and `array_push`
  calls as `ProgEnv.extCall`, matching `runtime/lean_native_rt.c`: `uget` is the length-1
  slice at `i` (`array_uget` also increments the element, as `lean_array_uget` does), and
  `push` is `arrayCowPush`. `byteUget_extCall_iff` / `arrayUget_extCall_iff` show each
  `uget` answers exactly in bounds with `payload[i]`; `arrayPush_extCall_contract` shows
  the push meets `arrayCowPushContract`. Concrete lowered declarations run under `OmniEval`.
* Each lowered declaration's `lowerDeclToFn` result is checked in the kernel (lowering
  only), the assembled modules are `WellFormed`, and they print and parse back to
  themselves by `ppModule_roundtrip`. That `lowerModuleChecked` assembles exactly these
  modules is not proved here: it ends in the parser-backed `verifyModuleRoundtrip`.
* `classifyImpureType? (.const \`lcVoid []) = .ok .unit`; `keepArgs` drops a `false`
  slot and `stripWorldArgs` drops a `.unit` variable. `lowerImpureDecl` on an internal
  `IO` pair and on a `.jp` / `.jmp` carrying an `lcVoid` parameter yields `.unit`-free
  declarations (up to `Name`-derived names) with `WorldProgAligned = true`.
* Two-sided mutants: the lowered push run against an unincremented runtime returns a
  result `CowPushPost` rejects, and a call that keeps the omitted `.unit` argument is
  neither `WorldProgAligned` nor accepted by `lowerModuleChecked`.
-/

namespace LeanNative.Proofs.Wave1SliceWorldLoweringProofs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.RuntimeAbi
open LeanNative.Backend.LLVMLower
open LeanNative.Semantics
open LeanNative.Semantics.Wave1Specs

/-! ## Row 3. Shim symbols -/

def byteArrayCNames : List String :=
  [ "lean_byte_array_push"
  , "lean_byte_array_size"
  , "lean_byte_array_uget"
  , "lean_byte_array_uset"
  , "lean_mk_empty_byte_array"
  , "lean_byte_array_data" ]

def arrayCNames : List String :=
  [ "lean_array_push"
  , "lean_array_uset"
  , "lean_array_fget"
  , "lean_array_fset"
  , "lean_array_uget"
  , "lean_array_get_size" ]

def shimValidated (c : String) : Bool :=
  let sym := externShimSym c
  match lookupRuntimeShim? sym with
  | some abi => validateRuntimeShimCall sym abi.paramTys abi.retTy
  | none => false

private def byteArrayUgetAbi : RuntimeShimAbi :=
  { symbol := "lean_native_rt_byte_array_uget", paramTys := [.ptr 0, .int .i64], retTy := .int .i8 }

private def arrayUgetAbi : RuntimeShimAbi :=
  { symbol := "lean_native_rt_array_uget", paramTys := [.ptr 0, .int .i64], retTy := .ptr 0 }

private def arrayPushAbi : RuntimeShimAbi :=
  { symbol := "lean_native_rt_array_push", paramTys := [.ptr 0, .ptr 0], retTy := .ptr 0 }

/-- Every canonical `ByteArray` / `Array` C name with a registered shim maps through
`externShimSym` to a `lean_native_rt_*` symbol whose ABI `validateRuntimeShimCall`
accepts. (`lean_byte_array_data` has no shim and is not listed.) -/
theorem externShimSym_byteArray_array_validated :
    shimValidated "lean_byte_array_push" = true ∧
    shimValidated "lean_byte_array_size" = true ∧
    shimValidated "lean_byte_array_uget" = true ∧
    shimValidated "lean_byte_array_uset" = true ∧
    shimValidated "lean_mk_empty_byte_array" = true ∧
    shimValidated "lean_array_push" = true ∧
    shimValidated "lean_array_uset" = true ∧
    shimValidated "lean_array_fget" = true ∧
    shimValidated "lean_array_fset" = true ∧
    shimValidated "lean_array_uget" = true ∧
    shimValidated "lean_array_get_size" = true := by
  have hAll : ((byteArrayCNames.erase "lean_byte_array_data") ++ arrayCNames).all shimValidated =
      true := by
    decide +kernel
  simpa [byteArrayCNames, arrayCNames, List.all_cons, List.all_nil] using hAll

/-- `lean_byte_array_data` has no registered shim, so it is not validated. -/
theorem byteArrayData_not_validated : shimValidated "lean_byte_array_data" = false := by
  decide +kernel

/-! ## Row 3. The lowered runtime calls as `ProgEnv.extCall` -/

/-- `lean_native_rt_byte_array_uget(a, i)`: the byte at `i`, read as the length-1 slice
`byteSliceStep h a i 1`, as an `i8` word. The heap is unchanged. -/
def byteUgetQuery (h : Heap) (args : List Val) (Q : Val → Heap → Prop) : Prop :=
  match args with
  | [.ptr base, .word .i64 i] =>
    ∃ b, byteSliceStep h base i.toNat 1 = some ([b], h) ∧ Q (.word .i8 b) h
  | _ => False

/-- `lean_native_rt_array_uget(a, i)` (`lean_array_uget`): element `i`, read as the
length-1 slice `arraySliceStep h a i 1`, gains the reference the caller now owns. -/
def arrayUgetQuery (h : Heap) (args : List Val) (Q : Val → Heap → Prop) : Prop :=
  match args with
  | [.ptr base, .word .i64 i] =>
    ∃ v h', arraySliceStep h base i.toNat 1 = some ([v], h) ∧ heapRcInc h v 1 = some h' ∧
      Q v h'
  | _ => False

/-- `lean_native_rt_array_push(a, v)` (`lean_array_push`): copy-on-write push. -/
def arrayPushQuery (h : Heap) (args : List Val) (Q : Val → Heap → Prop) : Prop :=
  match args with
  | [.ptr base, v] => ∃ r h', arrayCowPush h base v = some (r, h') ∧ Q r h'
  | _ => False

/-- `ProgEnv.extCall` for the three lowered runtime calls this row certifies. -/
def sliceExtCall (fn : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  match fn with
  | "lean_native_rt_byte_array_uget" => byteUgetQuery h args Q
  | "lean_native_rt_array_uget" => arrayUgetQuery h args Q
  | "lean_native_rt_array_push" => arrayPushQuery h args Q
  | _ => False

/-- A length-1 window at `n` is in bounds exactly when `l[n]?` is defined, and holds it. -/
private theorem take_one_drop_iff {α : Type} (l : List α) (n : Nat) (b : α) :
    (n + 1 ≤ l.length ∧ [b] = (l.drop n).take 1) ↔ l[n]? = some b := by
  by_cases hn : n < l.length
  · rw [List.drop_eq_getElem_cons hn, List.getElem?_eq_getElem hn]
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true, Option.some.injEq]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨by omega, rfl⟩
  · rw [List.getElem?_eq_none (by omega)]
    simp only [reduceCtorEq, iff_false, not_and]
    intro h; omega

/-- The lowered byte `uget` answers exactly when `i` is inside the live payload
(`byteSliceContract` at `len = 1`), with the byte stored there, heap unchanged. -/
theorem byteUget_extCall_iff (h : Heap) (base : Addr) (i : BitVec 64) (Q : Val → Heap → Prop) :
    byteUgetQuery h [.ptr base, .word .i64 i] Q ↔
      ∃ payload b, bytePayload? h base = some payload ∧ payload[i.toNat]? = some b ∧
        Q (.word .i8 b) h := by
  simp only [byteUgetQuery]
  constructor
  · rintro ⟨b, hStep, hQ⟩
    obtain ⟨payload, hp, hLe, hb, _⟩ := (byteSliceContract_posWitness h base _ 1 [b] h).mp hStep
    exact ⟨payload, b, hp, (take_one_drop_iff payload _ b).mp ⟨hLe, hb⟩, hQ⟩
  · rintro ⟨payload, b, hp, hb, hQ⟩
    obtain ⟨hLe, hTake⟩ := (take_one_drop_iff payload _ b).mpr hb
    exact ⟨b, (byteSliceContract_posWitness h base _ 1 [b] h).mpr ⟨payload, hp, hLe, hTake, rfl⟩, hQ⟩

/-- The lowered array `uget` answers exactly when `i` is inside the live payload
(`arraySliceContract` at `len = 1`), returning that element with one more reference. -/
theorem arrayUget_extCall_iff (h : Heap) (base : Addr) (i : BitVec 64) (Q : Val → Heap → Prop) :
    arrayUgetQuery h [.ptr base, .word .i64 i] Q ↔
      ∃ payload v h', arrayPayload? h base = some payload ∧ payload[i.toNat]? = some v ∧
        heapRcInc h v 1 = some h' ∧ Q v h' := by
  simp only [arrayUgetQuery]
  constructor
  · rintro ⟨v, h', hStep, hInc, hQ⟩
    obtain ⟨payload, hp, hLe, hv, _⟩ := (arraySliceContract_posWitness h base _ 1 [v] h).mp hStep
    exact ⟨payload, v, h', hp, (take_one_drop_iff payload _ v).mp ⟨hLe, hv⟩, hInc, hQ⟩
  · rintro ⟨payload, v, h', hp, hv, hInc, hQ⟩
    obtain ⟨hLe, hTake⟩ := (take_one_drop_iff payload _ v).mpr hv
    exact ⟨v, h', (arraySliceContract_posWitness h base _ 1 [v] h).mpr ⟨payload, hp, hLe, hTake, rfl⟩,
      hInc, hQ⟩

/-- Every answer of the lowered push is admissible (`CowPushPost`), and the push answers
whenever some admissible result exists (`arrayCowPushContract`). -/
theorem arrayPush_extCall_contract (h : Heap) (base : Addr) (v : Val) :
    (∀ Q, arrayPushQuery h [.ptr base, v] Q → ∃ r h', CowPushPost h base v r h' ∧ Q r h') ∧
    ((∃ r h', CowPushPost h base v r h') → arrayPushQuery h [.ptr base, v] (fun _ _ => True)) := by
  refine ⟨fun Q ⟨r, h', hRun, hQ⟩ => ⟨r, h', (arrayCowPushContract_posWitness h base v).1 r h' hRun, hQ⟩,
    fun hPost => ?_⟩
  obtain ⟨⟨r, h'⟩, hRun⟩ := Option.isSome_iff_exists.mp
    ((arrayCowPushContract_posWitness h base v).2 hPost)
  exact ⟨r, h', hRun, trivial⟩

/-! ## Row 3. Concrete lowered declarations -/

def byteUgetDecl : LNIR0.Decl :=
  { name := "l_byte_uget"
    params :=
      [ { id := 0, name := "a", ty := .obj }
      , { id := 1, name := "i", ty := .scalar .i64 } ]
    retTy := .scalar .i8
    body := .call 2 (.scalar .i8) "lean_native_rt_byte_array_uget" [0, 1] (.ret 2) }

def arrayUgetDecl : LNIR0.Decl :=
  { name := "l_array_uget"
    params :=
      [ { id := 0, name := "a", ty := .obj }
      , { id := 1, name := "i", ty := .scalar .i64 } ]
    retTy := .obj
    body := .call 2 .obj "lean_native_rt_array_uget" [0, 1] (.ret 2) }

def arrayPushDecl : LNIR0.Decl :=
  { name := "l_array_push"
    params :=
      [ { id := 0, name := "a", ty := .obj }
      , { id := 1, name := "v", ty := .obj } ]
    retTy := .obj
    body := .call 2 .obj "lean_native_rt_array_push" [0, 1] (.ret 2) }

def sliceProg : ProgEnv :=
  { decls := [byteUgetDecl, arrayUgetDecl, arrayPushDecl]
    extCall := sliceExtCall }

/-- `uget` at `0` on `bytesHeap` (`[1, 2]`) returns the byte `1`. -/
theorem byteUget_omniEval :
    OmniEval sliceProg [(1, .word .i64 0#64), (0, .ptr 0)] [] bytesHeap byteUgetDecl.body
      (fun v h => v = .word .i8 1#64 ∧ h = bytesHeap) := by
  refine OmniEval.callExtern (Qmid := fun v h => v = .word .i8 1#64 ∧ h = bytesHeap)
    (argVals := [.ptr 0, .word .i64 0#64]) (by simp [VarEnv.lookup?]) (by decide) ?_ ?_
  · refine ⟨1#64, ?_, rfl, rfl⟩
    simp [byteSliceStep, bytePayload?, bytesHeap, Heap.lookup?, readI8s]
  · rintro v hMid ⟨rfl, rfl⟩
    exact OmniEval.ret (by simp [VarEnv.bind, VarEnv.lookup?]) (by decide) ⟨rfl, rfl⟩

/-- `uget` at `0` on the shared `arrHeap` (`[.imm 1, .imm 2]`) returns `.imm 1`. -/
theorem arrayUget_omniEval :
    OmniEval sliceProg [(1, .word .i64 0#64), (0, .ptr 0)] [] arrHeap arrayUgetDecl.body
      (fun v h => v = .imm 1 ∧ h = arrHeap) := by
  refine OmniEval.callExtern (Qmid := fun v h => v = .imm 1 ∧ h = arrHeap)
    (argVals := [.ptr 0, .word .i64 0#64]) (by simp [VarEnv.lookup?]) (by decide) ?_ ?_
  · refine ⟨.imm 1, arrHeap, ?_, by simp [heapRcInc], rfl, rfl⟩
    simp [arraySliceStep, arrayPayload?, arrHeap, Heap.lookup?]
  · rintro v hMid ⟨rfl, rfl⟩
    exact OmniEval.ret (by simp [VarEnv.bind, VarEnv.lookup?]) (by decide) ⟨rfl, rfl⟩

/-- Push `.imm 3` onto the shared `arrHeap`: the copy lands at address `1` (`arrAfterCow`). -/
theorem arrayPush_omniEval :
    OmniEval sliceProg [(1, .imm 3), (0, .ptr 0)] [] arrHeap arrayPushDecl.body
      (fun v h => v = .ptr 1 ∧ h = arrAfterCow) := by
  refine OmniEval.callExtern (Qmid := fun v h => v = .ptr 1 ∧ h = arrAfterCow)
    (argVals := [.ptr 0, .imm 3]) (by simp [VarEnv.lookup?]) (by decide) ?_ ?_
  · exact ⟨.ptr 1, arrAfterCow, arrayCowPush_posWitness.1, rfl, rfl⟩
  · rintro v hMid ⟨rfl, rfl⟩
    exact OmniEval.ret (by simp [VarEnv.bind, VarEnv.lookup?]) (by decide) ⟨rfl, rfl⟩

def sliceModule : LNIR0.Module :=
  { moduleName := "wave1_slice"
    decls := [byteUgetDecl, arrayUgetDecl, arrayPushDecl] }

/-! ## Row 4. Classification, `keepArgs`, `stripWorldArgs` -/

theorem classifyImpureType_lcVoid :
    classifyImpureType? (.const `lcVoid []) = .ok .unit := by
  unfold classifyImpureType?
  simp

theorem keepArgs_length :
    keepArgs [true, false, true] [0, 1, 2] = [0, 2] ∧
    (keepArgs [true, false, true] [0, 1, 2]).length =
      ([true, false, true].filter id).length := by
  decide

def unitCtx : IngestCtx :=
  { vars := [({ name := `_w }, 1, .unit), ({ name := `_x }, 0, .obj)] }

theorem stripWorldArgs_omits_unit :
    stripWorldArgs unitCtx [0, 1, 2] = [0, 2] := by
  decide

/-! ## Row 4. Concrete impure `IO` / join-point declarations -/

def fv (n : Nat) : Lean.FVarId := { name := .num `_w n }

def pObj (n : Nat) (nm : Lean.Name) : Lean.Compiler.LCNF.Param .impure :=
  { fvarId := fv n, binderName := nm, type := .const `obj [], borrow := false }

def pVoid (n : Nat) : Lean.Compiler.LCNF.Param .impure :=
  { fvarId := fv n, binderName := `«_y.1», type := .const `lcVoid [], borrow := false }

def argFv (n : Nat) : Lean.Compiler.LCNF.Arg .impure := .fvar (fv n)

def ioCalleeLcnf : Lean.Compiler.LCNF.Decl .impure :=
  { name := `ioCallee
    levelParams := []
    type := .const `obj []
    params := #[pObj 0 `x, pVoid 1]
    value := .code (.return (fv 0))
    recursive := false
    inlineAttr? := none }

def ioCalleeInfo : CalleeInfo :=
  { sym := "l_ioCallee"
    keep := [true, false]
    params := [.obj]
    retTy := .obj
    arity := 2
    isExtern := false }

def ioCallerLcnf : Lean.Compiler.LCNF.Decl .impure :=
  { name := `ioCaller
    levelParams := []
    type := .const `obj []
    params := #[pObj 0 `x, pVoid 1]
    value := .code
      (.let
        { fvarId := fv 2, binderName := `r, type := .const `obj [],
          value := .fap `ioCallee #[argFv 0, argFv 1] }
        (.return (fv 2)))
    recursive := false
    inlineAttr? := none }

def ioJpLcnf : Lean.Compiler.LCNF.Decl .impure :=
  { name := `ioJp
    levelParams := []
    type := .const `obj []
    params := #[pObj 0 `x, pVoid 1]
    value := .code
      (.jp
        (.mk (fv 5) `jp #[pObj 3 `y, pVoid 4] (.const `obj []) (.return (fv 3)))
        (.jmp (fv 5) #[argFv 0, argFv 1]))
    recursive := false
    inlineAttr? := none }

/-- Body `lowerImpureDecl` produces for the internal `IO` callee. -/
def expectedIoCallee : LNIR0.Decl :=
  { name := "l_ioCallee"
    params := [{ id := 0, name := "x", ty := .obj }]
    retTy := .obj
    body := .letLit 1 .unit .unit (.ret 0) }

/-- Body `lowerImpureDecl` produces for the internal `IO` caller. -/
def expectedIoCaller : LNIR0.Decl :=
  { name := "l_ioCaller"
    params := [{ id := 0, name := "x", ty := .obj }]
    retTy := .obj
    body := .letLit 1 .unit .unit (.call 2 .obj "l_ioCallee" [0] (.ret 2)) }

/-- Body `lowerImpureDecl` produces for the `.jp` / `.jmp` carrying `lcVoid`
(`lowerImpureDecl_io_jp` checks it up to parameter names). -/
def expectedIoJp : LNIR0.Decl :=
  { name := "l_ioJp"
    params := [{ id := 0, name := "x", ty := .obj }]
    retTy := .obj
    body := .letLit 1 .unit .unit
      (.jp 0 [{ id := 2, name := "y", ty := .obj }]
        (.letLit 3 .unit .unit (.ret 2))
        (.jmp 0 [0])) }

/-- What world erasure changes: parameter ids and types, return type, and body. The
declaration and parameter names come from `Name.mangle` / `Name.toString` and are left out. -/
def declShape (d : LNIR0.Decl) : List (VarId × LNIRType) × LNIRType × Code :=
  (d.params.map fun p => (p.id, p.ty), d.retTy, d.body)

/-- The internal `IO` pair lowers without its `lcVoid` parameter: the callee keeps only `x`,
and the caller passes only `x` (the world argument `_y.1` is stripped from the call). -/
theorem lowerImpureDecl_io_pair :
    (lowerImpureDecl ioCalleeLcnf).map declShape = .ok (declShape expectedIoCallee) ∧
    (lowerImpureDecl ioCallerLcnf (callees := [(`ioCallee, ioCalleeInfo)])).map declShape =
      .ok (declShape expectedIoCaller) ∧
    (expectedIoCallee.params.filter (·.ty == .unit)) = [] ∧
    (expectedIoCaller.params.filter (·.ty == .unit)) = [] ∧
    jpWorldIds expectedIoCallee.body = [] ∧
    jpWorldIds expectedIoCaller.body = [] :=
  ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- A join point with an `lcVoid` parameter lowers to a one-parameter join point, and the
`jmp` passes only `x`. -/
theorem lowerImpureDecl_io_jp :
    (∃ d ps, lowerImpureDecl ioJpLcnf = .ok d ∧
      d.params.map (fun p => (p.id, p.ty)) = [(0, .obj)] ∧
      d.body = .letLit 1 .unit .unit (.jp 0 ps (.letLit 3 .unit .unit (.ret 2)) (.jmp 0 [0])) ∧
      ps.map (fun p => (p.id, p.ty)) = [(2, .obj)]) ∧
    (expectedIoJp.params.filter (·.ty == .unit)) = [] ∧
    jpWorldIds expectedIoJp.body = [] :=
  ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, by decide, by decide⟩

def loweredIoModule : LNIR0.Module :=
  { moduleName := "wave1_io"
    decls := [expectedIoCallee, expectedIoCaller, expectedIoJp] }

set_option maxRecDepth 8192 in
theorem loweredIo_worldProgAligned :
    WorldProgAligned loweredIoModule.decls = true := by
  decide

/-! ## Lowered modules: acceptance without running the parser -/

/-- `lowerModuleChecked` ends in `verifyModuleRoundtrip`. On a `WellFormed` module that
check passes by `ppModule_roundtrip`, without evaluating the parser. -/
private theorem validIdent_iff (s : String) :
    ValidIdent s ↔ (s.toList ≠ [] ∧ s.toList.all isIdentChar = true) := by
  simp [ValidIdent, List.all_eq_true]

private theorem validHeaderStr_iff (s : String) :
    ValidHeaderStr s ↔ s.toList.all (fun c => c != '"' && c != '\n') = true := by
  simp [ValidHeaderStr, List.all_eq_true]

theorem verifyModuleRoundtrip_of_wellFormed {ll : LLVMModule} (hwf : WellFormed ll) :
    verifyModuleRoundtrip ll = some ll := by
  simp [verifyModuleRoundtrip, ppModule_roundtrip ll hwf]

open LeanNative.Backend.TargetIR in
/-- The LLVM module `lowerModuleChecked sliceModule` produces: three leaf functions, each
one call to its registered runtime shim. -/
def sliceLL : LLVMModule :=
  { dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
    triple := "x86_64-unknown-linux-gnu",
    globals := [],
    externs := [{ name := "lean_native_rt_byte_array_uget",
                  retTy := LLVMType.int (IntWidth.i8),
                  paramTys := [LLVMType.ptr 0,
                               LLVMType.int (IntWidth.i64)] },
                { name := "lean_native_rt_array_uget",
                  retTy := LLVMType.ptr 0,
                  paramTys := [LLVMType.ptr 0,
                               LLVMType.int (IntWidth.i64)] },
                { name := "lean_native_rt_array_push",
                  retTy := LLVMType.ptr 0,
                  paramTys := [LLVMType.ptr 0, LLVMType.ptr 0] }],
    fns := [{ name := "l_byte_uget",
              retTy := LLVMType.int (IntWidth.i8),
              params := [{ name := "v0_0", ty := LLVMType.ptr 0, attrs := [] },
                         { name := "v1_1",
                           ty := LLVMType.int (IntWidth.i64),
                           attrs := [] }],
              cc := CallingConv.ccc,
              blocks := [{ label := "entry",
                           phis := [],
                           body := [LLVMInstr.call
                                      (some "v2_2")
                                      (LLVMType.int (IntWidth.i8))
                                      "lean_native_rt_byte_array_uget"
                                      [(LLVMType.ptr 0,
                                        Operand.reg "v0_0"),
                                       (LLVMType.int
                                          (IntWidth.i64),
                                        Operand.reg "v1_1")]
                                      (CallingConv.ccc)],
                           term := Terminator.ret
                                     (some (LLVMType.int
                                         (IntWidth.i8),
                                       Operand.reg "v2_2")) }] },
            { name := "l_array_uget",
              retTy := LLVMType.ptr 0,
              params := [{ name := "v0_0", ty := LLVMType.ptr 0, attrs := [] },
                         { name := "v1_1",
                           ty := LLVMType.int (IntWidth.i64),
                           attrs := [] }],
              cc := CallingConv.ccc,
              blocks := [{ label := "entry",
                           phis := [],
                           body := [LLVMInstr.call
                                      (some "v2_2")
                                      (LLVMType.ptr 0)
                                      "lean_native_rt_array_uget"
                                      [(LLVMType.ptr 0,
                                        Operand.reg "v0_0"),
                                       (LLVMType.int
                                          (IntWidth.i64),
                                        Operand.reg "v1_1")]
                                      (CallingConv.ccc)],
                           term := Terminator.ret
                                     (some (LLVMType.ptr 0,
                                       Operand.reg "v2_2")) }] },
            { name := "l_array_push",
              retTy := LLVMType.ptr 0,
              params := [{ name := "v0_0", ty := LLVMType.ptr 0, attrs := [] },
                         { name := "v1_1", ty := LLVMType.ptr 0, attrs := [] }],
              cc := CallingConv.ccc,
              blocks := [{ label := "entry",
                           phis := [],
                           body := [LLVMInstr.call
                                      (some "v2_2")
                                      (LLVMType.ptr 0)
                                      "lean_native_rt_array_push"
                                      [(LLVMType.ptr 0,
                                        Operand.reg "v0_0"),
                                       (LLVMType.ptr 0,
                                        Operand.reg "v1_1")]
                                      (CallingConv.ccc)],
                           term := Terminator.ret
                                     (some (LLVMType.ptr 0,
                                       Operand.reg "v2_2")) }] }] }

theorem sliceLL_wellFormed : WellFormed sliceLL := by
  simp only [WellFormed, sliceLL, WellFormedExtern, WellFormedFn, WellFormedParam,
    WellFormedBlock, WellFormedPhi, WellFormedInstr, WellFormedOp, WellFormedTerm,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and,
    ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq, forall_eq', List.cons_ne_nil]
  repeat' constructor
  all_goals first
    | exact (validIdent_iff _).mpr (by decide +kernel)
    | exact (validHeaderStr_iff _).mpr (by decide +kernel)
    | decide

/-- Signatures `lowerModuleChecked sliceModule` passes to each declaration. -/
def sliceSigs : List (String × List LNIRType × LNIRType) :=
  sliceModule.decls.map fun d => (d.name, d.params.map (·.ty), d.retTy)

set_option maxRecDepth 200000 in
/-- Each slice declaration lowers to its function in `sliceLL` and calls exactly its shim.
(`decide +kernel` evaluates the lowering only; no parser runs.) -/
theorem sliceDecls_lowerDeclToFn :
    lowerDeclToFn sliceSigs byteUgetDecl =
      some (sliceLL.fns[0]!, ["lean_native_rt_byte_array_uget"]) ∧
    lowerDeclToFn sliceSigs arrayUgetDecl =
      some (sliceLL.fns[1]!, ["lean_native_rt_array_uget"]) ∧
    lowerDeclToFn sliceSigs arrayPushDecl =
      some (sliceLL.fns[2]!, ["lean_native_rt_array_push"]) ∧
    sliceLL.fns = [sliceLL.fns[0]!, sliceLL.fns[1]!, sliceLL.fns[2]!] ∧
    sliceLL.externs = [toLLVMExtern byteArrayUgetAbi, toLLVMExtern arrayUgetAbi,
      toLLVMExtern arrayPushAbi] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl⟩

/-- `sliceLL` prints and parses back to itself. -/
theorem sliceLL_roundtrip : parseModule (PP.ppModule sliceLL) = some sliceLL :=
  ppModule_roundtrip _ sliceLL_wellFormed

open LeanNative.Backend.TargetIR in
/-- The LLVM module `lowerModuleChecked loweredIoModule` produces. -/
def loweredIoLL : LLVMModule :=
  { dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
    triple := "x86_64-unknown-linux-gnu",
    globals := [],
    externs := [],
    fns := [{ name := "l_ioCallee",
              retTy := LLVMType.ptr 0,
              params := [{ name := "v0_0", ty := LLVMType.ptr 0, attrs := [] }],
              cc := CallingConv.ccc,
              blocks := [{ label := "entry",
                           phis := [],
                           body := [],
                           term := Terminator.ret
                                     (some (LLVMType.ptr 0,
                                       Operand.reg "v0_0")) }] },
            { name := "l_ioCaller",
              retTy := LLVMType.ptr 0,
              params := [{ name := "v0_0", ty := LLVMType.ptr 0, attrs := [] }],
              cc := CallingConv.ccc,
              blocks := [{ label := "entry",
                           phis := [],
                           body := [LLVMInstr.call
                                      (some "v2_1")
                                      (LLVMType.ptr 0)
                                      "l_ioCallee"
                                      [(LLVMType.ptr 0,
                                        Operand.reg "v0_0")]
                                      (CallingConv.ccc)],
                           term := Terminator.ret
                                     (some (LLVMType.ptr 0,
                                       Operand.reg "v2_1")) }] },
            { name := "l_ioJp",
              retTy := LLVMType.ptr 0,
              params := [{ name := "v0_0", ty := LLVMType.ptr 0, attrs := [] }],
              cc := CallingConv.ccc,
              blocks := [{ label := "entry",
                           phis := [],
                           body := [],
                           term := Terminator.br "jp0" },
                         { label := "jp0",
                           phis := [{ dst := "jphi0_2",
                                      ty := LLVMType.ptr 0,
                                      incomings := [(Operand.reg "v0_0", "entry")] }],
                           body := [],
                           term := Terminator.ret
                                     (some (LLVMType.ptr 0,
                                       Operand.reg "jphi0_2")) }] }] }

theorem loweredIoLL_wellFormed : WellFormed loweredIoLL := by
  simp only [WellFormed, loweredIoLL, WellFormedExtern, WellFormedFn, WellFormedParam,
    WellFormedBlock, WellFormedPhi, WellFormedInstr, WellFormedOp, WellFormedTerm,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and,
    ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq, forall_eq', List.cons_ne_nil]
  repeat' constructor
  all_goals first
    | exact (validIdent_iff _).mpr (by decide +kernel)
    | exact (validHeaderStr_iff _).mpr (by decide +kernel)
    | decide

/-- Signatures `lowerModuleChecked loweredIoModule` passes to each declaration. -/
def loweredIoSigs : List (String × List LNIRType × LNIRType) :=
  loweredIoModule.decls.map fun d => (d.name, d.params.map (·.ty), d.retTy)

set_option maxRecDepth 200000 in
/-- Each world-erased declaration lowers to its function in `loweredIoLL` and calls no
runtime shim. -/
theorem loweredIoDecls_lowerDeclToFn :
    lowerDeclToFn loweredIoSigs expectedIoCallee = some (loweredIoLL.fns[0]!, []) ∧
    lowerDeclToFn loweredIoSigs expectedIoCaller = some (loweredIoLL.fns[1]!, []) ∧
    lowerDeclToFn loweredIoSigs expectedIoJp = some (loweredIoLL.fns[2]!, []) ∧
    loweredIoLL.fns = [loweredIoLL.fns[0]!, loweredIoLL.fns[1]!, loweredIoLL.fns[2]!] ∧
    loweredIoLL.externs = [] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl⟩

/-- `loweredIoLL` prints and parses back to itself. -/
theorem loweredIoLL_roundtrip : parseModule (PP.ppModule loweredIoLL) = some loweredIoLL :=
  ppModule_roundtrip _ loweredIoLL_wellFormed

/-! ## Two-sided lowered-IR mutants -/

/-- The lowered push run against a runtime whose copy skips `heapIncEach`. -/
def unincrementedPushProg : ProgEnv :=
  { decls := [arrayPushDecl]
    extCall := fun fn args h Q =>
      match fn, args with
      | "lean_native_rt_array_push", [.ptr base, v] =>
        ∃ r h', unincrementedCowPushMutant h base v = some (r, h') ∧ Q r h'
      | _, _ => False }

/-- The same lowered declaration, against the unincremented runtime, pushes onto
`cowHeap` (shared array holding live `.ptr 1`) and returns a result that `CowPushPost`
rejects, while the reference runtime's answers always satisfy it
(`arrayPush_extCall_contract`). -/
theorem unincrementedPush_lowered_not_post :
    OmniEval unincrementedPushProg [(1, .imm 3), (0, .ptr 0)] [] cowHeap arrayPushDecl.body
      (fun v h => v = .ptr 2 ∧ h = cowUnincAfter) ∧
    ¬ CowPushPost cowHeap 0 (.imm 3) (.ptr 2) cowUnincAfter := by
  constructor
  · refine OmniEval.callExtern (Qmid := fun v h => v = .ptr 2 ∧ h = cowUnincAfter)
      (argVals := [.ptr 0, .imm 3]) (by simp [VarEnv.lookup?]) (by decide) ?_ ?_
    · exact ⟨.ptr 2, cowUnincAfter, unincrementedCowPushMutant_corrupts_observe.1, rfl, rfl⟩
    · rintro v hMid ⟨rfl, rfl⟩
      exact OmniEval.ret (by simp [VarEnv.bind, VarEnv.lookup?]) (by decide) ⟨rfl, rfl⟩
  · rintro ⟨o, hLook, hb⟩
    rw [show cowHeap.lookup? 0 =
        some { rc := 2, tag := 0, objs := [.ptr 1, .imm 2], scalars := [] } by decide] at hLook
    cases hLook
    rcases hb with ⟨hRc, _⟩ | ⟨_, _, _, _, hIncEq, hDecEq, hAlloc⟩
    · exact absurd hRc (by decide)
    · simp [heapIncEach, heapRcInc, cowHeap, Heap.lookup?, Heap.writeCell] at hIncEq
      subst hIncEq
      simp [heapRcDec, heapRcDecAux, Heap.lookup?, Heap.writeCell] at hDecEq
      subst hDecEq
      simp [heapAlloc, valWellFormed, Heap.isLive, Heap.lookup?, Heap.writeCell,
        cowUnincAfter] at hAlloc

/-- `keepArgs` that keeps the argument at a `false` (omitted `.unit`) slot. -/
def keepArgsRetainUnit : List Bool → List VarId → List VarId
  | _ :: ks, a :: as => a :: keepArgsRetainUnit ks as
  | _, _ => []

def retainedWorldCaller : LNIR0.Decl :=
  { name := "l_ioCaller"
    params := [{ id := 0, name := "x", ty := .obj }]
    retTy := .obj
    body := .call 2 .obj "l_ioCallee" (keepArgsRetainUnit [true, false] [0, 1]) (.ret 2) }

def erasedWorldCallee : LNIR0.Decl :=
  { name := "l_ioCallee"
    params := [{ id := 0, name := "x", ty := .obj }]
    retTy := .obj
    body := .ret 0 }

def retainedWorldModule : LNIR0.Module :=
  { moduleName := "mut"
    decls := [erasedWorldCallee, retainedWorldCaller] }

theorem retainedWorld_not_aligned_and_rejected :
    keepArgs [true, false] [0, 1] = [0] ∧
    keepArgsRetainUnit [true, false] [0, 1] = [0, 1] ∧
    WorldProgAligned retainedWorldModule.decls = false ∧
    lowerModuleChecked retainedWorldModule = none := by
  refine ⟨rfl, rfl, by decide, by decide⟩

end LeanNative.Proofs.Wave1SliceWorldLoweringProofs
