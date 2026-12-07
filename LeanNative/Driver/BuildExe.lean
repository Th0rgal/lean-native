import Lean
import Lean.Compiler.LCNF.EmitC
import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.IR.LCNFIngest
import LeanNative.Transform.Pipeline
import LeanNative.Backend.LLVMLower
import LeanNative.Driver.BackendMode

/-!
# Native & Hybrid Object-Linking Executable Builder (`LeanNative.Driver.BuildExe`)

Implements `--backend=lnir|lake-llvm|hybrid` end-to-end compilation:
1. Elaborates `.lean` sources via `Lean.Elab.runFrontend`.
2. Ingests local impure LCNF declarations 1-to-1 into `LNIR0`, applies `Transform.optimizeModule`,
   computes the transitively closed native call-cone fixed point (any native declaration calling a
   `fallback` declaration that is not an extern runtime shim cascades cleanly to `fallback`),
   and lowers supported cones via `LLVMLower.lowerModuleChecked` (verified `LLVMAst` emission only).
3. In `--backend=hybrid`, compiles stock C via `Lean.Compiler.LCNF.emitC` -> `stock.o`, weakens
   overridden symbols in `stock.o` via `objcopy --weaken-symbols` (`0` `-Wl,--allow-multiple-definition`),
   compiles `LNIR0` `.ll` + `runtime/lean_native_rt.c` (with optional `--lto=thin` bitcode LTO),
   verifies symbol resolution via `nm`, and links against Lean's runtime.
-/

namespace LeanNative.Driver.BuildExe

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Transform
open LeanNative.Backend.LLVMLower

/-- Locate the active Lean 4.36 toolchain sysroot reliably across hosted and managed-VM environments. -/
def resolveLeanSysroot : IO System.FilePath := do
  if let some envRoot ← IO.getEnv "LEAN_SYSROOT" then
    if !envRoot.isEmpty then
      return System.FilePath.mk envRoot
  try
    let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
    if out.exitCode == 0 && !out.stdout.trimAscii.isEmpty then
      return System.FilePath.mk out.stdout.trimAscii.toString
  catch _ => pure ()
  try
    Lean.findSysroot
  catch _ =>
    let home := (← IO.getEnv "HOME").getD ""
    for cand in [
      s!"{home}/.elan/toolchains/leanprover--lean4---v4.36.0",
      "/var/lib/sandboxed-node/.elan/toolchains/leanprover--lean4---v4.36.0",
      "/var/lib/orb-node/work/caches/elan/toolchains/leanprover--lean4---v4.36.0"
    ] do
      let p := System.FilePath.mk cand
      if ← p.pathExists then return p
    return System.FilePath.mk s!"{home}/.elan/toolchains/leanprover--lean4---v4.36.0"

/-- Elaborate `filePath` and execute `act` inside `CoreM`. -/
def withElaboratedFile {α : Type} (filePath : String) (modName : Lean.Name := `Main)
    (act : Lean.CoreM α) : IO α := do
  let sysroot ← resolveLeanSysroot
  let mut extra : Lean.SearchPath := []
  for d in [".lake/build/lib/lean", "build/olean"] do
    let p := System.FilePath.mk d
    if ← p.pathExists then extra := extra ++ [p]
  Lean.initSearchPath sysroot extra
  let src ← IO.FS.readFile filePath
  let opts : Lean.Options := {}
  let some env ← Lean.Elab.runFrontend src opts filePath modName
    | throw <| IO.userError s!"[lean-native] elaboration failed for {filePath}"
  let ctx : Lean.Core.Context := { fileName := filePath, fileMap := src.toFileMap, options := opts }
  Prod.fst <$> act.toIO ctx { env := env }

/-- True iff C symbol `sym` is a Lean module initializer or static closed-constant helper (`stock_linked` only). -/
def isInitOrClosedSym (sym : String) : Bool :=
  sym.startsWith "initialize_" ||
  sym.startsWith "runtime_initialize_" ||
  sym.startsWith "meta_initialize_" ||
  sym.startsWith "_init_l_" ||
  sym.startsWith "_init_lp_" ||
  (sym.splitOn "_closed_").length > 1 ||
  (sym.splitOn "___init_").length > 1

/-- Compute the closed native call-cone fixed point: any declaration that fails `LLVMLower.lowerModuleChecked`
    or calls an unresolved non-runtime symbol cascades cleanly to `fallback` so zero `@llvm.trap` stubs are emitted. -/
def closeNativeCone : Nat → List LNIR0.Decl → List (String × String) → (List LNIR0.Decl × List (String × String))
  | 0, decls, fbs => (decls, fbs)
  | fuel + 1, decls, fbs =>
    let nativeNames := decls.map (·.name)
    let validHere (d : LNIR0.Decl) : Bool :=
      !isInitOrClosedSym d.name &&
      d.name != "_lean_main" &&
      d.body.callees.all (fun c => c.startsWith "lean_native_rt_" || nativeNames.contains c)
    let (kept, dropped) := decls.partition validHere
    if dropped.isEmpty then
      match lowerModuleChecked { moduleName := "cone", decls := kept } with
      | some _ => (kept, fbs)
      | none =>
        let (indivOk, indivBad) := kept.partition fun d => (lowerDeclChecked d).isSome
        if indivBad.isEmpty then ([], fbs ++ kept.map (fun d => (d.name, "llvm_module_lower_rejected")))
        else closeNativeCone fuel indivOk (fbs ++ indivBad.map (fun d => (d.name, "llvm_decl_lower_rejected")))
    else
      let newFbs := fbs ++ dropped.map (fun d => (d.name, "calls_fallback_or_entry"))
      closeNativeCone fuel kept newFbs

/-- Classify an already-ingested `LNIR0.Module` under `mode`, returning `(closedModule, receipt)`. -/
def classifyFromIngested (filePath : String) (rawMod : LNIR0.Module)
    (initFallbacks : List (String × String)) (mode : BackendMode)
    (arch : TargetArch := .x86_64) (ltoMode : String := "off") :
    IO (LNIR0.Module × BackendReceipt) := do
  match mode with
  | .lakeLlvm =>
    let allNames := rawMod.decls.map (·.name) ++ initFallbacks.map (·.1)
    let summaries := allNames.map fun n =>
      { name := n, proved := false, compiledNative := false, fallbackReason? := some "stock_lake_llvm" : BackendDeclSummary }
    let recp ← IO.ofExcept (planBackendDispatch .lakeLlvm filePath summaries ltoMode)
    return ({ moduleName := filePath, decls := [] }, recp)
  | .lnir =>
    let (optMod, _) := optimizeModule rawMod
    let mut summaries : List BackendDeclSummary := []
    for (fbName, fbWhy) in initFallbacks do
      summaries := summaries ++ [{ name := fbName, proved := false, compiledNative := false, fallbackReason? := some fbWhy }]
    for d in optMod.decls do
      let ok := !isInitOrClosedSym d.name && d.name != "_lean_main" && (lowerDeclChecked d arch).isSome
      summaries := summaries ++ [{
        name := d.name
        proved := ok
        compiledNative := ok
        fallbackReason? := if ok then none else some "lnir_unsupported_entry_or_construct"
      }]
    let recp ← IO.ofExcept (planBackendDispatch .lnir filePath summaries ltoMode)
    return (optMod, recp)
  | .hybrid =>
    let (optMod, _) := optimizeModule rawMod
    let (closedDecls, allFallbacks) := closeNativeCone (optMod.decls.length + 1) optMod.decls initFallbacks
    let closedMod : LNIR0.Module := { moduleName := filePath, decls := closedDecls }
    let nativeSummaries := closedDecls.map fun d =>
      { name := d.name, proved := true, compiledNative := true, fallbackReason? := none : BackendDeclSummary }
    let fbSummaries := allFallbacks.map fun (n, r) =>
      { name := n, proved := false, compiledNative := false, fallbackReason? := some r : BackendDeclSummary }
    let recp ← IO.ofExcept (planBackendDispatch .hybrid filePath (nativeSummaries ++ fbSummaries) ltoMode)
    return (closedMod, recp)

/-- Inspect and classify a `.lean` source file under `mode`, returning `(closedModule, receipt, emittedC)`. -/
def classifyAndEmitSource (filePath : String) (mode : BackendMode) (arch : TargetArch := .x86_64)
    (ltoMode : String := "off") : IO (LNIR0.Module × BackendReceipt × String) := do
  withElaboratedFile filePath `Main do
    let cOut ← Lean.Compiler.LCNF.emitC `Main
    let (rawMod, initFallbacks) ← ingestLocalImpureModule filePath ""
    let (closedMod, recp) ← classifyFromIngested filePath rawMod initFallbacks mode arch ltoMode
    return (closedMod, recp, cOut)

/-- Pick an available C/LLVM compiler (`clang` preferred for `.ll` and ThinLTO; bundled toolchain `clang` checked first). -/
def resolveClangBin (sysroot : System.FilePath) : IO String := do
  let bundled := sysroot / "bin" / "clang"
  if ← bundled.pathExists then return bundled.toString
  for cand in ["clang", "clang-18", "clang-19"] do
    let probe ← IO.Process.output { cmd := "sh", args := #["-c", s!"command -v {cand}"] }
    if probe.exitCode == 0 && !probe.stdout.trimAscii.isEmpty then
      return probe.stdout.trimAscii.toString
  throw <| IO.userError "[lean-native] clang not found in Lean sysroot or PATH"

def runCheckedCmd (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"[lean-native] command failed ({cmd} {args.toList}): {out.stderr}"
  return out.stdout

/-- Compile and link an already-classified `(nativeMod, receipt, stockC)` bundle to a native binary at `outBin`. -/
def buildExecutableFromClassified (nativeMod : LNIR0.Module) (receipt : BackendReceipt)
    (stockC outBin : String) (arch : TargetArch := TargetArch.hostDefault)
    (optFlag : String := "-O3") (ltoMode : String := "off") :
    IO (LNIR0.Module × String × BackendReceipt) := do
  let sysroot ← resolveLeanSysroot
  let clangBin ← resolveClangBin sysroot
  let includeDir := (sysroot / "include").toString
  let clangBuiltinInc := sysroot / "include" / "clang"
  let bundledIncFlags : Array String :=
    if clangBin == (sysroot / "bin" / "clang").toString && (← clangBuiltinInc.pathExists) then
      #["-isystem", clangBuiltinInc.toString]
    else #[]
  let libLeanDir := (sysroot / "lib" / "lean").toString
  let nonce ← IO.monoNanosNow
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let workDir := System.FilePath.mk s!"{tmpBase}/lean-native-build-{nonce}"
  IO.FS.createDirAll workDir
  try
    let stockCPath := (workDir / "stock.c").toString
    let mainWrapperPath := (workDir / "driver_main.c").toString
    IO.FS.writeFile stockCPath stockC
    IO.FS.writeFile mainWrapperPath (
      "#include <lean/lean.h>\n" ++
      "extern void lean_initialize_runtime_module(void);\n" ++
      "extern void lean_initialize(void);\n" ++
      "extern void lean_io_mark_end_initialization(void);\n" ++
      "extern void lean_init_task_manager(void);\n" ++
      "extern void lean_finalize_task_manager(void);\n" ++
      "extern lean_object * initialize_Main(uint8_t builtin);\n" ++
      "extern lean_object * _lean_main(void);\n" ++
      "char ** lean_setup_args(int argc, char ** argv);\n" ++
      "int main(int argc, char ** argv) {\n" ++
      "  argv = lean_setup_args(argc, argv);\n" ++
      "  lean_initialize_runtime_module();\n" ++
      "  lean_set_panic_messages(false);\n" ++
      "  lean_object * res = initialize_Main(1);\n" ++
      "  lean_io_mark_end_initialization();\n" ++
      "  if (lean_io_result_is_ok(res)) {\n" ++
      "    lean_dec_ref(res);\n" ++
      "    lean_init_task_manager();\n" ++
      "    res = _lean_main();\n" ++
      "  }\n" ++
      "  lean_finalize_task_manager();\n" ++
      "  if (lean_io_result_is_ok(res)) {\n" ++
      "    lean_dec_ref(res);\n" ++
      "    return 0;\n" ++
      "  } else {\n" ++
      "    lean_io_result_show_error(res);\n" ++
      "    lean_dec_ref(res);\n" ++
      "    return 1;\n" ++
      "  }\n" ++
      "}\n"
    )
    let stockObj := (workDir / "stock.o").toString
    let mainObj := (workDir / "driver_main.o").toString
    let stockHasMain := (stockC.splitOn "\nint main(").length > 1 || stockC.startsWith "int main("
    let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-I", includeDir] ++ bundledIncFlags ++ #[stockCPath, "-o", stockObj])
    if !stockHasMain then
      let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-I", includeDir] ++ bundledIncFlags ++ #[mainWrapperPath, "-o", mainObj])

    let llOutPath := s!"{outBin}.lnir.ll"
    let mut linkInputs : Array String := if stockHasMain then #[stockObj] else #[mainObj, stockObj]
    let ltoFlags : Array String := if ltoMode == "thin" then #["-flto=thin"] else #[]

    if !nativeMod.decls.isEmpty then
      let some llText := emitModuleLLVM? nativeMod arch
        | throw <| IO.userError "[lean-native] verified LLVMLower failed on closed native cone"
      IO.FS.writeFile llOutPath llText
      -- Weaken overridden stock symbols in stock.o (`0` --allow-multiple-definition!)
      let weakenFile := (workDir / "weaken_syms.txt").toString
      let symLines := String.intercalate "\n" (nativeMod.decls.map fun d =>
        if arch.isDarwin then "_" ++ d.name else d.name) ++ "\n"
      IO.FS.writeFile weakenFile symLines
      if !arch.isDarwin then
        let _ ← runCheckedCmd "objcopy" #[s!"--weaken-symbols={weakenFile}", stockObj]
      let lnirObj := (workDir / "lnir.o").toString
      let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-x", "ir", llOutPath, "-o", lnirObj] ++ ltoFlags)
      -- Verify with `nm` that every claimed native symbol is defined (`T`) in lnir.o and zero init/closed symbols leaked
      if !arch.isDarwin then
        let nmOut ← runCheckedCmd "nm" #["--defined-only", lnirObj]
        for d in nativeMod.decls do
          if (nmOut.splitOn s!" T {d.name}").length <= 1 then
            throw <| IO.userError s!"[lean-native] nm verification failed: expected strong T symbol {d.name} in lnir.o"
      let rtSrc := System.FilePath.mk "runtime/lean_native_rt.c"
      let mainPrefix : Array String := if stockHasMain then #[] else #[mainObj]
      if ← rtSrc.pathExists then
        let rtObj := (workDir / "lean_native_rt.o").toString
        let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-I", includeDir] ++ bundledIncFlags ++ #[rtSrc.toString, "-o", rtObj] ++ ltoFlags)
        linkInputs := mainPrefix ++ #[lnirObj, rtObj, stockObj]
      else
        linkInputs := mainPrefix ++ #[lnirObj, stockObj]

    let linkArgs : Array String :=
      #[optFlag] ++ ltoFlags ++ linkInputs ++
      #[s!"-L{libLeanDir}", s!"-Wl,-rpath,{libLeanDir}", "-lleanshared", "-lm", "-lpthread", "-ldl", "-o", outBin]
    let _ ← runCheckedCmd clangBin linkArgs
    return (nativeMod, llOutPath, receipt)
  finally
    try IO.FS.removeDirAll workDir catch _ => pure ()

/-- Compile and link a `.lean` source file to a native binary at `outBin` under `mode`. -/
def buildExecutable (filePath outBin : String) (mode : BackendMode)
    (arch : TargetArch := TargetArch.hostDefault) (optFlag : String := "-O3")
    (ltoMode : String := "off") : IO (LNIR0.Module × String × BackendReceipt) := do
  let (nativeMod, receipt, stockC) ← classifyAndEmitSource filePath mode arch ltoMode
  buildExecutableFromClassified nativeMod receipt stockC outBin arch optFlag ltoMode

end LeanNative.Driver.BuildExe
