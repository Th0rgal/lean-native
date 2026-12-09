import LeanNative
import LeanNative.Driver.BuildExe
import LeanNative.Driver.Wave1Rows

/-!
# Wave 1 coverage regressions (`LeanNative.Tests.Wave1CoverageTests`)

Compile-time `#guard`s for the Wave 1 coverage changes. Executing the R1-R4 row binaries and
comparing their output with `lean --run` happens in `lean-native self-test` (`Wave1Rows`).

1. Nullary constants: `constReadSym`, the `EmitC` C type / once-cell read op tables, and the
   `stock.c` wrappers `constReadWrappers` emits (only for constants a native declaration reads).
2. `closeNativeCone`: a declaration reading a constant through its wrapper stays native with zero
   fallbacks; a call to an unregistered shim falls back; a `lowerDeclToFn` rejection falls back
   without discarding its well-formed siblings; `assembleModule` acceptance agrees with
   `lowerModuleChecked` on these modules.
3. Runtime shims added for `lean-sys` / `lean-ui`, at the ABI `LCNFIngest` lowers their callees to.
4. `optimizeModuleCore` returns the module `optimizeModule` does.
5. The row table covers R1-R4 and each expected output ends in a newline.
-/

namespace LeanNative.Tests.Wave1Coverage

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Transform
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.RuntimeAbi
open LeanNative.Backend.LLVMLower
open LeanNative.Driver.BuildExe

/-! ## 1. Nullary constants -/

#guard constReadSym "l_greet___closed__0" == "__lnir_const_l_greet___closed__0"
#guard constCType? .obj == some "lean_object*"
#guard constCType? (.scalar .i8) == some "uint8_t"
#guard constCType? (.scalar .usize) == some "size_t"
#guard constCType? .unit == none
#guard closedTermReadOp? .obj == some "lean_obj_once"
#guard closedTermReadOp? (.scalar .i64) == some "lean_uint64_once"
#guard isInitOrClosedSym "l_main___closed__3"
#guard isInitOrClosedSym "_init_l_foo"
#guard !isInitOrClosedSym "l_closedForm"

/-- Reads constant `l_k` (an object) and returns it. -/
def readsConst : Decl :=
  { name := "l_readsK", params := [{ id := 0, name := "u", ty := .obj }], retTy := .obj
    body := .call 1 .obj "__lnir_const_l_k" [] (.ret 1) }

def constMod : Module :=
  { moduleName := "consts", decls := [readsConst]
    externSigs := [("__lnir_const_l_k", [], .obj), ("__lnir_const_l_unused", [], .obj)]
    constReads := [("__lnir_const_l_k", "lean_object*", "lean_obj_once(&l_k, &l_k_once, _init_l_k)"),
                   ("__lnir_const_l_unused", "lean_object*", "l_unused")] }

#guard constReadWrappers constMod ==
  "\nLEAN_EXPORT lean_object* __lnir_const_l_k(void) { return lean_obj_once(&l_k, &l_k_once, _init_l_k); }\n"
#guard constReadWrappers { constMod with decls := [] } == ""

/-! ## 2. `closeNativeCone` -/

def cone (m : Module) (moduleOk : Module → Bool := fun m => (lowerModuleChecked m).isSome) :
    List String × List (String × String) :=
  let (ds, fbs) := closeNativeCone .x86_64 m.externSigs moduleOk (m.decls.length + 1) m.decls []
  (ds.map (·.name), fbs)

#guard cone constMod == (["l_readsK"], [])

/-- Calls a `lean_native_rt_*` symbol with no registered ABI. -/
def callsMissingShim : Decl :=
  { name := "l_missing", params := [{ id := 0, name := "s", ty := .obj }], retTy := .obj
    body := .call 1 .obj "lean_native_rt_no_such_shim" [0] (.ret 1) }

/-- Returns an unbound variable: `lowerDeclToFn` rejects it. -/
def unboundRet : Decl :=
  { name := "l_unbound", params := [{ id := 0, name := "x", ty := .obj }], retTy := .obj
    body := .ret 7 }

def mixedMod : Module :=
  { constMod with decls := [readsConst, callsMissingShim, unboundRet] }

#guard cone mixedMod ==
  (["l_readsK"], [("l_missing", "calls_fallback_or_entry"), ("l_unbound", "llvm_decl_lower_rejected")])
#guard cone mixedMod (fun m => (assembleModule m).isSome) == cone mixedMod

/-! ## 3. Runtime shims for `lean-sys` / `lean-ui` -/

def hasAbi (sym : String) (ps : List LLVMType) (r : LLVMType) : Bool :=
  validateRuntimeShimCall sym ps r

#guard hasAbi "lean_native_rt_string_append" [.ptr 0, .ptr 0] (.ptr 0)
#guard hasAbi "lean_native_rt_string_dec_eq" [.ptr 0, .ptr 0] (.int .i8)
#guard hasAbi "lean_native_rt_string_push" [.ptr 0, .int .i32] (.ptr 0)
#guard hasAbi "lean_native_rt_byte_array_copy_slice" [.ptr 0, .ptr 0, .ptr 0, .ptr 0, .ptr 0, .int .i8] (.ptr 0)
#guard hasAbi "lean_native_rt_int_ediv" [.ptr 0, .ptr 0] (.ptr 0)
#guard hasAbi "lean_native_rt_int_dec_le" [.ptr 0, .ptr 0] (.int .i8)
#guard hasAbi "lean_native_rt_int64_of_int" [.ptr 0] (.int .i64)
#guard hasAbi "lean_native_rt_uint64_mix_hash" [.int .i64, .int .i64] (.int .i64)
#guard hasAbi "lean_native_rt_st_ref_put" [.ptr 0, .ptr 0] (.ptr 0)
#guard hasAbi "lean_native_rt_st_ref_ptr_eq" [.ptr 0, .ptr 0] (.int .i8)
#guard hasAbi "lean_native_rt_io_getenv" [.ptr 0] (.ptr 0)
#guard hasAbi "lean_native_rt_get_stdout" [] (.ptr 0)
-- Wrong ABIs are rejected.
#guard !hasAbi "lean_native_rt_string_append" [.ptr 0] (.ptr 0)
#guard !hasAbi "lean_native_rt_int_dec_le" [.ptr 0, .ptr 0] (.ptr 0)
-- `ByteArray.data` stays unshimmed (`Wave1SliceWorldLoweringProofs.byteArrayData_not_validated`).
#guard (lookupRuntimeShim? "lean_native_rt_byte_array_data").isNone

/-! ## 4. Receipt-free optimizer -/

#guard optimizeModuleCore constMod == (optimizeModule constMod).1
#guard optimizeModuleCore mixedMod == (optimizeModule mixedMod).1

/-! ## 5. Row table -/

#guard LeanNative.Driver.Wave1Rows.all.map (·.name) == ["R1", "R2", "R3", "R4"]
#guard LeanNative.Driver.Wave1Rows.all.all fun r => r.expected.endsWith "\n" && !r.requiredCalls.isEmpty

#guard lowerableExtern none
#guard lowerableExtern (some (.standard `c "lean_nat_add"))
#guard lowerableExtern (some .opaque)
#guard !lowerableExtern (some (.inline `c "#1 + #2"))
#guard !lowerableExtern (some (.adhoc `c))
#guard !lowerableExtern (some (.adhoc `all))

@[extern c inline "lean_native_inline_probe(#1)"]
def inlineProbe (x : UInt32) : UInt32 := x

@[extern "lean_native_standard_probe"]
def standardProbe (x : UInt32) : UInt32 := x

def adhocProbe (x : UInt32) : UInt32 := x

@[extern inline "lean_native_inline_backend_probe(#1)"]
def inlineBackendProbe (x : UInt32) : UInt32 := x

run_cmd do
  let env ← Lean.getEnv
  let inlineN := `LeanNative.Tests.Wave1Coverage.inlineProbe
  let adhocN := `LeanNative.Tests.Wave1Coverage.adhocProbe
  let standardN := `LeanNative.Tests.Wave1Coverage.standardProbe
  let inlineBackendN := `LeanNative.Tests.Wave1Coverage.inlineBackendProbe
  let entryIn (e : Lean.Environment) (n : Lean.Name) : Option Lean.ExternEntry :=
    Lean.getExternAttrData? e n |>.bind (Lean.getExternEntryFor · `c)
  let entry := entryIn env
  for n in [inlineN, adhocN, standardN, inlineBackendN] do
    unless (env.find? n).isSome do
      throwError s!"{n}: declaration absent, rejection would be vacuous"
    unless (← Lean.Elab.Command.liftCoreM (Lean.Compiler.LCNF.getImpureSignature? n)).isSome do
      throwError s!"{n}: absent impure signature would make the rejection vacuous"
  unless entry inlineN == some (.inline `c "lean_native_inline_probe(#1)") do
    throwError "inline probe: expected an inline entry for the C backend"
  unless entry standardN == some (.standard `all "lean_native_standard_probe") do
    throwError "standard probe: expected a standard entry"
  unless (entry adhocN).isNone do
    throwError "adhoc probe: expected no extern entry before the adhoc rewrite"
  unless (entry inlineBackendN).isNone do
    throwError "inline-backend probe: `@[extern inline ...]` names a backend, not an inline entry"
  unless (Lean.getExternNameFor env `c inlineN).isNone do
    throwError "inline probe: pre-fix classifier reported a C name"
  unless (Lean.getExternNameFor env `c standardN) == some "lean_native_standard_probe" do
    throwError "standard probe: expected a C name"
  unless !lowerableExtern (entry inlineN) do
    throwError "inline entry must be rejected"
  unless lowerableExtern (entry standardN) do
    throwError "standard entry must stay lowerable"
  let inlineInfo : Option CalleeInfo ← Lean.Elab.Command.liftCoreM (calleeInfo? "" [] inlineN)
  let stdInfo : Option CalleeInfo ← Lean.Elab.Command.liftCoreM (calleeInfo? "" [] standardN)
  let backendInfo : Option CalleeInfo ← Lean.Elab.Command.liftCoreM (calleeInfo? "" [] inlineBackendN)
  unless inlineInfo.isNone do
    throwError "inline probe: ingestion must reject"
  let some std := stdInfo | throwError "standard probe: ingestion must accept"
  unless std.isExtern && std.sym == "lean_native_standard_probe" do
    throwError "standard probe: expected a direct extern"
  let some backend := backendInfo | throwError "inline-backend probe: ingestion must accept"
  unless !backend.isExtern do
    throwError "inline-backend probe: expected an ordinary Lean callee"
  let adhocEnv ← match Lean.externAttr.setParam env adhocN { entries := [.adhoc `c] } with
    | .ok e => pure e
    | .error msg => throwError "adhoc probe: {msg}"
  unless entryIn adhocEnv adhocN == some (.adhoc `c) do
    throwError "adhoc probe: expected an adhoc entry for the C backend"
  unless (Lean.getExternNameFor adhocEnv `c adhocN).isNone do
    throwError "adhoc probe: pre-fix classifier reported a C name"
  unless !lowerableExtern (entryIn adhocEnv adhocN) do
    throwError "adhoc entry must be rejected"
  Lean.modifyEnv fun _ => adhocEnv
  let adhocInfo : Option CalleeInfo ← Lean.Elab.Command.liftCoreM (calleeInfo? "" [] adhocN)
  Lean.modifyEnv fun _ => env
  unless adhocInfo.isNone do
    throwError "adhoc probe: ingestion must reject"

end LeanNative.Tests.Wave1Coverage
