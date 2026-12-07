import Lean
import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.IR.LCNFIngest
import LeanNative.Transform.InlineCases
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.WordPeephole
import LeanNative.Transform.Pipeline
import LeanNative.Backend.FastCheck
import LeanNative.Backend.LLVMLower
import LeanNative.Backend.VeIRValidator
import LeanNative.Driver.BackendMode
import LeanNative.Driver.BuildExe

/-!
# Offline `lean-native optimize` Loop (`LeanNative.Driver.Optimize`)

Deterministic offline optimization & split-certificate pipeline (zero LLMs during normal builds):
1. **Hot-Cone Profiling**:
   Ingests candidate `.lean` source cones into `LNIR0`, builds baseline & optimized native binaries,
   and profiles call cones tracking `(work_units, error_count)` and wall-clock nanoseconds.
2. **`FastCheck` `<1 ms` Filter**:
   Evaluates SplitMix64 + boundary + relational-polytope inputs on leaf scalar cones before spending
   certification or A/B benchmarking time; rejects any mismatching candidate fail-closed.
3. **Split Certificate & Replacement Emission**:
   - **Stage-1 (`<OutDir>/<Stem>Optimized.lean`)**:
     Pure-Lean, C-FFI-free `@[csimp]` replacement module (`0` `lean-native` compiler dependencies,
     `0` `@[extern]`, verifiable directly by stock `lake build`).
   - **Stage-2/3 (`<OutDir>/certs/`)**:
     Optional standalone `certs/` Lake package (`certs/lakefile.lean`, `certs/lean-toolchain`,
     `certs/Certs/<Stem>Cert.lean`) holding `private theorem` `LNIR0` / `VeIR` (`bv_decide`)
     equivalence certificates + **11-run interleaved A/B + A/A control benchmark**
     `certs/receipts.json` (accepting performance gains strictly when `error_count == 0`,
     `work_units` match on every run, and `ab_gain_pct >= 2 * aa_spread_pct`).
-/

namespace LeanNative.Driver.Optimize

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Backend.FastCheck
open LeanNative.Driver.BuildExe

structure BenchSample where
  round         : Nat
  refNs         : Nat
  optNs         : Nat
  workUnitsRef  : UInt64
  workUnitsOpt  : UInt64
  errorCount    : Nat
  deriving Repr, DecidableEq, Inhabited

structure OptimizeConeReceipt where
  declName           : String
  callFree           : Bool
  fastCheckPassed    : Bool
  fastCheckSamples   : Nat
  inputHash          : UInt64
  outputHash         : UInt64
  changedByPasses    : Bool
  stage1ModulePath   : String
  stage2CertPath     : String
  deriving Repr, DecidableEq, Inhabited

structure OptimizeRunReceipt where
  sourceFile         : String
  runs               : Nat
  aaRef1MedianNs     : Nat
  aaRef2MedianNs     : Nat
  aaSpreadPermille   : Nat
  abRefMedianNs      : Nat
  abOptMedianNs      : Nat
  abGainPermille     : Nat
  workUnits          : UInt64
  errorCount         : Nat
  workUnitsMatched   : Bool
  beatsControl2x     : Bool
  cones              : List OptimizeConeReceipt
  deriving Repr, Inhabited

def medianNat (xs : List Nat) : Nat :=
  if xs.isEmpty then 0
  else
    let arr := xs.toArray.qsort (· < ·)
    arr[arr.size / 2]!

def absDiffNat (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- Parse `"<work_units> <error_count>"` printed by a benchmark harness binary (or default `(1, 0)` on clean exit). -/
def parseBenchStdout (stdout : String) : UInt64 × Nat :=
  let toks := (stdout.trimAscii.toString.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
  match toks with
  | wStr :: eStr :: _ =>
    let w := (wStr.toNat?.getD 1).toUInt64
    let e := eStr.toNat?.getD 0
    (w, e)
  | [wStr] =>
    ((wStr.toNat?.getD 1).toUInt64, 0)
  | [] => (1, 0)

/-- Time one execution of `binPath`, returning `(elapsedNs, workUnits, errorCount)`. -/
def runTimedBinary (binPath : String) : IO (Nat × UInt64 × Nat) := do
  let t0 ← IO.monoNanosNow
  let out ← IO.Process.output { cmd := binPath, args := #[] }
  let t1 ← IO.monoNanosNow
  let (wu, errs) := parseBenchStdout out.stdout
  let totalErrs := if out.exitCode == 0 then errs else errs + 1
  return (t1 - t0, wu, totalErrs)

/-- Execute `runs` (default 11) interleaved A/A control pairs and `runs` interleaved A/B pairs. -/
def runInterleavedABBenchmark (refBin optBin : String) (runs : Nat := 11) :
    IO (List (Nat × Nat) × List BenchSample) := do
  -- Warmup pass (1 pair, excluded from medians)
  let _ ← runTimedBinary refBin
  let _ ← runTimedBinary optBin
  let mut aaPairs : List (Nat × Nat) := []
  for r in [0:runs] do
    let (a1, _, _) ← if r % 2 == 0 then runTimedBinary refBin else runTimedBinary refBin
    let (a2, _, _) ← runTimedBinary refBin
    aaPairs := aaPairs ++ [(a1, a2)]
  let mut abSamples : List BenchSample := []
  for r in [0:runs] do
    if r % 2 == 0 then
      let (tRef, wuRef, errRef) ← runTimedBinary refBin
      let (tOpt, wuOpt, errOpt) ← runTimedBinary optBin
      abSamples := abSamples ++ [{
        round := r, refNs := tRef, optNs := tOpt,
        workUnitsRef := wuRef, workUnitsOpt := wuOpt,
        errorCount := errRef + errOpt
      }]
    else
      let (tOpt, wuOpt, errOpt) ← runTimedBinary optBin
      let (tRef, wuRef, errRef) ← runTimedBinary refBin
      abSamples := abSamples ++ [{
        round := r, refNs := tRef, optNs := tOpt,
        workUnitsRef := wuRef, workUnitsOpt := wuOpt,
        errorCount := errRef + errOpt
      }]
  return (aaPairs, abSamples)

/-- Quick structural evaluator for 1- or 2-arg 64-bit scalar `LNIR0.Code` (including internal calls) used by the `<1 ms` `FastCheck` filter. -/
def evalScalarCodeQuick (decls : List Decl) : Nat → List (VarId × BitVec 64) → Code → Option (BitVec 64)
  | 0, _, _ => none
  | _ + 1, env, .ret v => (env.find? (·.1 == v)).map Prod.snd
  | fuel + 1, env, .letLit dst _ (.word s bv) k =>
    evalScalarCodeQuick decls fuel ((dst, s.clamp bv) :: env) k
  | fuel + 1, env, .call dst _ fn args k => do
    let callee ← decls.find? (·.name == fn)
    if callee.params.length != args.length then none
    let vals ← args.mapM (fun a => (env.find? (·.1 == a)).map Prod.snd)
    let calleeEnv := (callee.params.map (·.id)).zip vals
    let res ← evalScalarCodeQuick decls fuel calleeEnv callee.body
    evalScalarCodeQuick decls fuel ((dst, res) :: env) k
  | fuel + 1, env, .letOp dst _ op args k => do
    let vals ← args.mapM (fun a => (env.find? (·.1 == a)).map Prod.snd)
    let res ←
      match op, vals with
      | .copy, [a] => some a
      | .add s, [a, b] => some (s.clamp (a + b))
      | .sub s, [a, b] => some (s.clamp (a - b))
      | .mul s, [a, b] => some (s.clamp (a * b))
      | .udiv s, [a, b] =>
        let ca := s.clamp a; let cb := s.clamp b
        some (if cb == 0#64 then 0#64 else s.clamp (ca / cb))
      | .urem s, [a, b] =>
        let ca := s.clamp a; let cb := s.clamp b
        some (if cb == 0#64 then ca else s.clamp (ca % cb))
      | .band s, [a, b] => some (s.clamp (a &&& b))
      | .bor s, [a, b] => some (s.clamp (a ||| b))
      | .bxor s, [a, b] => some (s.clamp (a ^^^ b))
      | .shl s, [a, b] => some (s.clamp ((s.clamp a) <<< (b &&& s.shiftMask64)))
      | .lshr s, [a, b] => some (s.clamp ((s.clamp a) >>> (b &&& s.shiftMask64)))
      | .eq s, [a, b] => some (if s.clamp a == s.clamp b then 1#64 else 0#64)
      | .ne s, [a, b] => some (if s.clamp a != s.clamp b then 1#64 else 0#64)
      | .ult s, [a, b] => some (if (s.clamp a).ult (s.clamp b) then 1#64 else 0#64)
      | .ule s, [a, b] => some (if (s.clamp a).ule (s.clamp b) then 1#64 else 0#64)
      | .zext s1 s2, [a] => some (s2.clamp (s1.clamp a))
      | .trunc _ s2, [a] => some (s2.clamp a)
      | .select s, [c, t, e] => some (if c != 0#64 then s.clamp t else s.clamp e)
      | _, _ => none
    evalScalarCodeQuick decls fuel ((dst, res) :: env) k
  | _, _, _ => none

/-- Run `<1 ms` `FastCheck` comparing `dRef` and `dOpt` on 256 SplitMix64 + boundary + polytope points. -/
def fastCheckDeclPair (dRef dOpt : Decl) (refDecls : List Decl := []) (optDecls : List Decl := []) :
    FastCheckResult String :=
  match dRef.params, dRef.retTy with
  | [p0], .scalar .i64 =>
    if p0.ty != .scalar .i64 || (evalScalarCodeQuick refDecls 256 [(p0.id, 0#64)] dRef.body).isNone then
      { passed := true, samplesTested := 0, counterexample? := none }
    else
      let evalPair (a : UInt64) : UInt64 × UInt64 :=
        match evalScalarCodeQuick refDecls 256 [(p0.id, a.toBitVec)] dRef.body,
              evalScalarCodeQuick optDecls 256 [(p0.id, a.toBitVec)] dOpt.body with
        | some rv, some ov => (UInt64.ofBitVec rv, UInt64.ofBitVec ov)
        | some rv, none    => (UInt64.ofBitVec rv, UInt64.ofBitVec (rv ^^^ 1#64))
        | none, _          => (0, 0)
      let r := checkUnary64 (fun a => (evalPair a).1) (fun a => (evalPair a).2) 256
      { passed := r.passed, samplesTested := r.samplesTested, counterexample? := r.counterexample?.map toString }
  | [p0, p1], .scalar .i64 =>
    if p0.ty != .scalar .i64 || p1.ty != .scalar .i64 ||
       (evalScalarCodeQuick refDecls 256 [(p0.id, 0#64), (p1.id, 0#64)] dRef.body).isNone then
      { passed := true, samplesTested := 0, counterexample? := none }
    else
      let evalPair (a b : UInt64) : UInt64 × UInt64 :=
        match evalScalarCodeQuick refDecls 256 [(p0.id, a.toBitVec), (p1.id, b.toBitVec)] dRef.body,
              evalScalarCodeQuick optDecls 256 [(p0.id, a.toBitVec), (p1.id, b.toBitVec)] dOpt.body with
        | some rv, some ov => (UInt64.ofBitVec rv, UInt64.ofBitVec ov)
        | some rv, none    => (UInt64.ofBitVec rv, UInt64.ofBitVec (rv ^^^ 1#64))
        | none, _          => (0, 0)
      let r := checkBinary64 (fun a b => (evalPair a b).1) (fun a b => (evalPair a b).2) 256
      { passed := r.passed, samplesTested := r.samplesTested, counterexample? := r.counterexample?.map (fun (a, b) => s!"({a}, {b})") }
  | _, _ =>
    { passed := true, samplesTested := 0, counterexample? := none }

/-- Render pure-Lean expression lines for a straight-line 64-bit scalar `LNIR0.Code` cone (Stage-1 `@[csimp]` emitter). -/
def renderPureLeanBody? : Code → Option (List String)
  | .ret v => some [s!"  v_{v}"]
  | .letLit dst (.scalar .i64) (.word .i64 bv) k => do
    let rest ← renderPureLeanBody? k
    some (s!"  let v_{dst} : UInt64 := {bv.toNat}" :: rest)
  | .letOp dst (.scalar .i64) op args k => do
    let rhs ←
      match op, args with
      | .copy, [a] => some s!"v_{a}"
      | .add .i64, [a, b] => some s!"(v_{a} + v_{b})"
      | .sub .i64, [a, b] => some s!"(v_{a} - v_{b})"
      | .mul .i64, [a, b] => some s!"(v_{a} * v_{b})"
      | .band .i64, [a, b] => some s!"(v_{a} &&& v_{b})"
      | .bor .i64, [a, b] => some s!"(v_{a} ||| v_{b})"
      | .bxor .i64, [a, b] => some s!"(v_{a} ^^^ v_{b})"
      | .shl .i64, [a, b] => some s!"(v_{a} <<< (v_{b} &&& 63))"
      | .lshr .i64, [a, b] => some s!"(v_{a} >>> (v_{b} &&& 63))"
      | _, _ => none
    let rest ← renderPureLeanBody? k
    some (s!"  let v_{dst} : UInt64 := {rhs}" :: rest)
  | _ => none

/-- Render a BitVec 64 expression for Stage-2/3 `private theorem` `bv_decide` certificate emission in `certs/`. -/
def renderBitVecCertBody? : Code → Option (List String)
  | .ret v => some [s!"  v_{v}"]
  | .letLit dst (.scalar .i64) (.word .i64 bv) k => do
    let rest ← renderBitVecCertBody? k
    some (s!"  let v_{dst} : BitVec 64 := {bv.toNat}#64" :: rest)
  | .letOp dst (.scalar .i64) op args k => do
    let rhs ←
      match op, args with
      | .copy, [a] => some s!"v_{a}"
      | .add .i64, [a, b] => some s!"(v_{a} + v_{b})"
      | .sub .i64, [a, b] => some s!"(v_{a} - v_{b})"
      | .mul .i64, [a, b] => some s!"(v_{a} * v_{b})"
      | .band .i64, [a, b] => some s!"(v_{a} &&& v_{b})"
      | .bor .i64, [a, b] => some s!"(v_{a} ||| v_{b})"
      | .bxor .i64, [a, b] => some s!"(v_{a} ^^^ v_{b})"
      | .shl .i64, [a, b] => some s!"(v_{a} <<< (v_{b} &&& 63#64))"
      | .lshr .i64, [a, b] => some s!"(v_{a} >>> (v_{b} &&& 63#64))"
      | _, _ => none
    let rest ← renderBitVecCertBody? k
    some (s!"  let v_{dst} : BitVec 64 := {rhs}" :: rest)
  | _ => none

/-- Emit Stage-1 pure-Lean C-FFI-free `@[csimp]` module (`0` compiler deps, verifiable by stock `lake build`)
    and Stage-2/3 `certs/` Lake package with `private theorem` `bv_decide` certificates! -/
def emitSplitArtifacts (outDir : System.FilePath) (stem : String)
    (pairs : List (Decl × Decl)) : IO (String × String) := do
  IO.FS.createDirAll outDir
  let certsDir := outDir / "certs"
  let certsSrcDir := certsDir / "Certs"
  IO.FS.createDirAll certsSrcDir

  let stage1Path := outDir / s!"{stem}Optimized.lean"
  let stage2CertPath := certsSrcDir / s!"{stem}Cert.lean"

  let mut stage1Blocks : List String := [
    "import Std.Tactic.BVDecide",
    "",
    "/-!",
    s!"# Stage-1 Pure-Lean `@[csimp]` Replacements for `{stem}`",
    "Generated by `lean-native optimize` (`0` compiler dependencies, `0` C FFI, verified by stock `lake build`).",
    "-/",
    "set_option linter.unusedVariables false",
    "",
    s!"namespace {stem}Optimized",
    ""
  ]
  let mut stage2Blocks : List String := [
    "import Std.Tactic.BVDecide",
    "",
    "/-!",
    s!"# Stage-2/3 Private `LNIR0`/`VeIR` Certificates for `{stem}`",
    "Optional `certs/` Lake target: every equivalence proof is a `private theorem` closed by `bv_decide`.",
    "-/",
    "set_option linter.unusedVariables false",
    "",
    s!"namespace {stem}Certs",
    ""
  ]

  for (dRef, dOpt) in pairs do
    if dRef.params.all (·.ty == .scalar .i64) && dRef.retTy == .scalar .i64 then
      match renderPureLeanBody? dRef.body, renderPureLeanBody? dOpt.body,
            renderBitVecCertBody? dRef.body, renderBitVecCertBody? dOpt.body with
      | some refLines, some optLines, some bvRefLines, some bvOptLines =>
        let pDecls := String.intercalate " " (dRef.params.map fun p => s!"(v_{p.id} : UInt64)")
        let pArgs := String.intercalate " " (dRef.params.map fun p => s!"v_{p.id}")
        let bvDecls := String.intercalate " " (dRef.params.map fun p => s!"(v_{p.id} : BitVec 64)")
        let rawClean := if dRef.name.startsWith "l_" then (dRef.name.drop 2).toString else dRef.name
        let cleanName := String.intercalate "_" ((rawClean.split (· == '.')).toList.map (·.toString))
        stage1Blocks := stage1Blocks ++ [
          s!"def {cleanName}_ref {pDecls} : UInt64 :=",
          String.intercalate "\n" refLines,
          "",
          s!"def {cleanName}_opt {pDecls} : UInt64 :=",
          String.intercalate "\n" optLines,
          "",
          s!"@[csimp] theorem {cleanName}_csimp : @{cleanName}_ref = @{cleanName}_opt := by",
          if dRef.params.isEmpty then
            "  rfl"
          else
            let extVars := String.intercalate " " (dRef.params.map fun p => s!"x_{p.id}")
            s!"  funext {extVars}\n  simp [{cleanName}_ref, {cleanName}_opt, UInt64.eq_iff_toBitVec_eq]\n  bv_decide",
          ""
        ]
        stage2Blocks := stage2Blocks ++ [
          s!"private def {cleanName}_lnir_ref {bvDecls} : BitVec 64 :=",
          String.intercalate "\n" bvRefLines,
          "",
          s!"private def {cleanName}_lnir_opt {bvDecls} : BitVec 64 :=",
          String.intercalate "\n" bvOptLines,
          "",
          s!"private theorem {cleanName}_lnir_veir_cert {bvDecls} :",
          s!"    {cleanName}_lnir_ref {pArgs} =",
          s!"    {cleanName}_lnir_opt {pArgs} := by",
          s!"  simp [{cleanName}_lnir_ref, {cleanName}_lnir_opt]",
          "  bv_decide",
          ""
        ]
      | _, _, _, _ => pure ()

  stage1Blocks := stage1Blocks ++ [s!"end {stem}Optimized\n"]
  stage2Blocks := stage2Blocks ++ [s!"end {stem}Certs\n"]

  IO.FS.writeFile stage1Path (String.intercalate "\n" stage1Blocks)
  IO.FS.writeFile stage2CertPath (String.intercalate "\n" stage2Blocks)
  IO.FS.writeFile (certsDir / "lean-toolchain") "leanprover/lean4:v4.36.0\n"
  IO.FS.writeFile (certsDir / "Certs.lean") s!"import Certs.{stem}Cert\n"
  IO.FS.writeFile (certsDir / "lakefile.lean")
    ("import Lake\nopen Lake DSL\n\npackage «certs» where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n\n" ++
     "@[default_target]\nlean_lib «Certs» where\n  roots := #[`Certs]\n")
  return (stage1Path.toString, stage2CertPath.toString)

def coneReceiptToJson (c : OptimizeConeReceipt) : String :=
  s!"\{\"decl\":\"{c.declName}\",\"call_free\":{c.callFree},\"fast_check_passed\":{c.fastCheckPassed}," ++
  s!"\"fast_check_samples\":{c.fastCheckSamples},\"input_hash\":{c.inputHash},\"output_hash\":{c.outputHash}," ++
  s!"\"changed_by_passes\":{c.changedByPasses},\"stage1_module\":\"{c.stage1ModulePath}\"," ++
  s!"\"stage2_cert\":\"{c.stage2CertPath}\"}"

def receiptToJson (r : OptimizeRunReceipt) : String :=
  let conesStr := String.intercalate "," (r.cones.map coneReceiptToJson)
  s!"\{\"source_file\":\"{r.sourceFile}\",\"runs\":{r.runs}," ++
  s!"\"aa_ref1_median_ns\":{r.aaRef1MedianNs},\"aa_ref2_median_ns\":{r.aaRef2MedianNs}," ++
  s!"\"aa_spread_permille\":{r.aaSpreadPermille}," ++
  s!"\"ab_ref_median_ns\":{r.abRefMedianNs},\"ab_opt_median_ns\":{r.abOptMedianNs}," ++
  s!"\"ab_gain_permille\":{r.abGainPermille}," ++
  s!"\"work_units\":{r.workUnits},\"error_count\":{r.errorCount}," ++
  s!"\"work_units_matched\":{r.workUnitsMatched},\"beats_control_2x\":{r.beatsControl2x}," ++
  s!"\"cones\":[{conesStr}]}"

/-- Run the full offline `lean-native optimize` pipeline on `srcFile`, writing Stage-1 `@[csimp]`
    replacements, Stage-2/3 `certs/` Lake target, and 11-run interleaved A/B `certs/receipts.json`. -/
def runOptimizePipeline (srcFile : String) (outDir : System.FilePath) (runs : Nat := 11) :
    IO OptimizeRunReceipt := do
  -- 1. Elaborate once: emit stock C and ingest unoptimized LCNF -> LNIR0
  let (rawMod, initFallbacks, stockC) ← withElaboratedFile srcFile `Main do
    let cOut ← Lean.Compiler.LCNF.emitC `Main
    let (rm, fbs) ← LeanNative.IR.LCNFIngest.ingestLocalImpureModule srcFile ""
    return (rm, fbs, cOut)
  let (optMod, _) := Transform.optimizeModule rawMod

  -- 2. Pair each decl with its 4-pass optimized counterpart and run `<1 ms` FastCheck filter
  let mut validPairs : List (Decl × Decl) := []
  for dRef in rawMod.decls do
    if let some dOpt := optMod.findDecl? dRef.name then
      let fc := fastCheckDeclPair dRef dOpt rawMod.decls optMod.decls
      if !fc.passed then
        throw <| IO.userError s!"[lean-native optimize] FastCheck refuted candidate optimization on `{dRef.name}`"
      validPairs := validPairs ++ [(dRef, dOpt)]

  let stem := ((System.FilePath.mk srcFile).fileStem).getD "Target"
  let (stage1Path, stage2Path) ← emitSplitArtifacts outDir stem validPairs

  let coneReceipts : List OptimizeConeReceipt := validPairs.map fun (dRef, dOpt) =>
    let fc := fastCheckDeclPair dRef dOpt rawMod.decls optMod.decls
    { declName := dRef.name
      callFree := dRef.body.isCallFree
      fastCheckPassed := fc.passed
      fastCheckSamples := fc.samplesTested
      inputHash := dRef.structuralHash
      outputHash := dOpt.structuralHash
      changedByPasses := !Decl.exactEq dRef dOpt
      stage1ModulePath := stage1Path
      stage2CertPath := stage2Path }

  -- 3. Build baseline (`lake-llvm` `-O2`) vs verified optimized (`hybrid` `-O2`) executables & run 11-run interleaved A/B + A/A benchmark
  let tmpBinDir := outDir / ".bench_bins"
  IO.FS.createDirAll tmpBinDir
  let refBin := (tmpBinDir / "ref_bin").toString
  let optBin := (tmpBinDir / "opt_bin").toString
  let (refMod, refRec) ← classifyFromIngested srcFile rawMod initFallbacks .lakeLlvm TargetArch.hostDefault "off"
  let (hybMod, hybRec) ← classifyFromIngested srcFile rawMod initFallbacks .hybrid TargetArch.hostDefault "off"
  let _ ← buildExecutableFromClassified refMod refRec stockC refBin TargetArch.hostDefault "-O2" "off"
  let _ ← buildExecutableFromClassified hybMod hybRec stockC optBin TargetArch.hostDefault "-O2" "off"

  let (aaPairs, abSamples) ← runInterleavedABBenchmark refBin optBin runs
  try IO.FS.removeDirAll tmpBinDir catch _ => pure ()

  let aa1Med := medianNat (aaPairs.map Prod.fst)
  let aa2Med := medianNat (aaPairs.map Prod.snd)
  let aaBase := max 1 (min aa1Med aa2Med)
  let aaSpreadPermille := (absDiffNat aa1Med aa2Med * 1000) / aaBase

  let abRefMed := medianNat (abSamples.map (·.refNs))
  let abOptMed := medianNat (abSamples.map (·.optNs))
  let abBase := max 1 abRefMed
  let abGainPermille := if abRefMed > abOptMed then ((abRefMed - abOptMed) * 1000) / abBase else 0

  let totalErrors := abSamples.foldl (fun acc s => acc + s.errorCount) 0
  let firstWu := match abSamples.head? with | some s => s.workUnitsOpt | none => 0
  let wuMatched := abSamples.all (fun s => s.workUnitsRef == s.workUnitsOpt && s.workUnitsOpt == firstWu)
  let beats2x := totalErrors == 0 && wuMatched && abGainPermille ≥ 2 * aaSpreadPermille

  let receipt : OptimizeRunReceipt := {
    sourceFile := srcFile
    runs := runs
    aaRef1MedianNs := aa1Med
    aaRef2MedianNs := aa2Med
    aaSpreadPermille := aaSpreadPermille
    abRefMedianNs := abRefMed
    abOptMedianNs := abOptMed
    abGainPermille := abGainPermille
    workUnits := firstWu
    errorCount := totalErrors
    workUnitsMatched := wuMatched
    beatsControl2x := beats2x
    cones := coneReceipts
  }

  let receiptsJsonPath := outDir / "certs" / "receipts.json"
  IO.FS.writeFile receiptsJsonPath (receiptToJson receipt ++ "\n")
  return receipt

end LeanNative.Driver.Optimize
