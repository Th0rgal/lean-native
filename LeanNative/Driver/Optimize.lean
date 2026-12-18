import Lean
import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.IR.LCNFIngest
import LeanNative.Transform.InlineCases
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.WordPeephole
import LeanNative.Transform.Pipeline
import LeanNative.Transform.DagLand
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
   and profiles call cones tracking `(work_units, error_count, digest)` and wall-clock nanoseconds.
2. **`FastCheck` `<1 ms` Filter**:
   Evaluates SplitMix64 + boundary + relational-polytope inputs on scalar cones (including internal
   call cones and full 64-bit arithmetic/shift/comparison `PrimOp`s) before spending certification or
   A/B benchmarking time; rejects any mismatching or stuck candidate fail-closed.
3. **Split Certificate & Replacement Emission**:
   - **Stage-1 (`<OutDir>/<Stem>Optimized.lean`)**:
     Pure-Lean, C-FFI-free `@[csimp]` replacement module (`0` `lean-native` compiler dependencies,
     `0` `@[extern]`, verifiable directly by stock `lake build`).
   - **Stage-2/3 (`<OutDir>/certs/`)**:
     Optional standalone `certs/` Lake package (`certs/lakefile.lean`, `certs/lean-toolchain`,
     `certs/Certs/<Stem>Cert.lean`) holding `private theorem` `LNIR0` / `VeIR` equivalence
     certificates (`simp only` over general kernel-checked `BitVec` lemmas) + **11-run interleaved
     A/B + A/A control benchmark**
     `certs/receipts.json` (accepting performance gains strictly when `error_count == 0`,
     `work_units` and `digest` match across all runs, `ab_gain_permille > 0`, and
     `ab_gain_permille >= 2 * aa_spread_permille`).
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
  digestRef     : UInt64
  digestOpt     : UInt64
  errorCount    : Nat
  deriving Repr, DecidableEq, Inhabited

structure OptimizeConeReceipt where
  declName           : String
  callFree           : Bool
  fastCheckStatus    : String
  fastCheckPassed    : Bool
  fastCheckSamples   : Nat
  certified          : Bool
  inputHash          : UInt64
  outputHash         : UInt64
  changedByPasses    : Bool
  stage1ModulePath   : String
  stage2CertPath     : String
  certCandidate      : Bool := false
  dagProposed        : Bool := false
  dagLanded          : Bool := false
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
  digest             : UInt64
  errorCount         : Nat
  workUnitsMatched   : Bool
  digestsMatched     : Bool
  certifiedConeCount : Nat
  beatsControl2x     : Bool
  gateRunsOk         : Bool := false
  gateBeatsControl2x : Bool := false
  gatePassed         : Bool := false
  certCandidateCount : Nat := 0
  certsEmitted       : Bool := false
  gateReason         : String := ""
  dagProposedCount   : Nat := 0
  dagLandedCount     : Nat := 0
  cones              : List OptimizeConeReceipt
  deriving Repr, Inhabited

/-- Minimum interleaved A/A and A/B pair count required by Wave 3 acceptance gate (2). -/
def minBenchmarkRuns : Nat := 11

/-- Aggregated benchmark statistics consumed by the pure Wave 3 proof-admission gate. -/
structure BenchGateInput where
  runs             : Nat
  aaPairCount      : Nat
  abSampleCount    : Nat
  errorCount       : Nat
  workUnitsMatched : Bool
  digestsMatched   : Bool
  abGainPermille   : Nat
  aaSpreadPermille : Nat
  deriving Repr, DecidableEq, Inhabited

structure BenchGateDecision where
  runsOk         : Bool
  beatsControl2x : Bool
  passed         : Bool
  reason         : String
  deriving Repr, DecidableEq, Inhabited

/-- Wave 3 acceptance gate (2): a rewrite reaches proof/certificate emission only with
    `N ≥ 11` interleaved pairs, `error_count = 0`, matching `work_units`/`digest`,
    `ab_gain_permille > 0`, and `ab_gain_permille ≥ 2 * aa_spread_permille`. -/
def benchmarkGate (g : BenchGateInput) : BenchGateDecision :=
  let runsOk := g.runs ≥ minBenchmarkRuns && g.aaPairCount ≥ minBenchmarkRuns && g.abSampleCount ≥ minBenchmarkRuns
  let beats := g.errorCount == 0 && g.workUnitsMatched && g.digestsMatched &&
    g.abGainPermille > 0 && g.abGainPermille ≥ 2 * g.aaSpreadPermille
  let reason :=
    if !runsOk then s!"runs {g.runs} < {minBenchmarkRuns}"
    else if g.errorCount != 0 then s!"error_count {g.errorCount} != 0"
    else if !g.workUnitsMatched then "work_units mismatch"
    else if !g.digestsMatched then "digest mismatch"
    else if g.abGainPermille == 0 then "ab_gain_permille = 0"
    else if g.abGainPermille < 2 * g.aaSpreadPermille then
      s!"ab_gain_permille {g.abGainPermille} < 2 * aa_spread_permille {g.aaSpreadPermille}"
    else "ok"
  { runsOk := runsOk, beatsControl2x := beats, passed := runsOk && beats, reason := reason }

/-- A cone is a certificate candidate only if FastCheck actually sampled it (`"skipped"` never counts),
    every sample agreed, the passes changed it, and it has a scalar `i64` signature. -/
def coneCertEligible (dRef dOpt : Decl) (fc : FastCheckResult String) : Bool :=
  fc.passed && fc.samplesTested > 0 && !Decl.exactEq dRef dOpt &&
  !dRef.params.isEmpty && dRef.params.all (·.ty == .scalar .i64) && dRef.retTy == .scalar .i64

/-- Cones handed to certificate emission: none unless the benchmark gate passed. -/
def selectCertCandidates (gate : BenchGateDecision)
    (checkedTriples : List (Decl × Decl × FastCheckResult String)) :
    List (Decl × Decl × FastCheckResult String) :=
  if gate.passed then checkedTriples.filter fun (dRef, dOpt, fc) => coneCertEligible dRef dOpt fc else []

private def escJson (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else acc.push c

def medianNat (xs : List Nat) : Nat :=
  if xs.isEmpty then 0
  else
    let arr := xs.toArray.qsort (· < ·)
    arr[arr.size / 2]!

def absDiffNat (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- Parse `"<work_units> <error_count> [<digest>]"` printed by a benchmark harness binary,
    failing closed (`errorCount + 1`) on empty or non-numeric stdout. -/
def parseBenchStdout (stdout : String) : UInt64 × Nat × UInt64 :=
  let toks := (stdout.trimAscii.toString.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
  match toks with
  | wStr :: eStr :: dStr :: _ =>
    match wStr.toNat?, eStr.toNat?, dStr.toNat? with
    | some w, some e, some d => (w.toUInt64, e, d.toUInt64)
    | _, _, _ => (0, 1, 0)
  | [wStr, eStr] =>
    match wStr.toNat?, eStr.toNat? with
    | some w, some e => (w.toUInt64, e, 0)
    | _, _ => (0, 1, 0)
  | _ => (0, 1, 0)

/-- Time one execution of `binPath`, returning `(elapsedNs, workUnits, errorCount, digest)`. -/
def runTimedBinary (binPath : String) : IO (Nat × UInt64 × Nat × UInt64) := do
  let t0 ← IO.monoNanosNow
  let out ← IO.Process.output { cmd := binPath, args := #[] }
  let t1 ← IO.monoNanosNow
  let (wu, errs, dig) := parseBenchStdout out.stdout
  let totalErrs := if out.exitCode == 0 then errs else errs + 1
  return (t1 - t0, wu, totalErrs, dig)

/-- Execute `runs` (default 11) interleaved A/A control pairs and `runs` interleaved A/B pairs. -/
def runInterleavedABBenchmark (refBin optBin : String) (runs : Nat := 11) :
    IO (List (Nat × Nat) × Nat × List BenchSample) := do
  -- Warmup pass (1 pair, excluded from medians)
  let _ ← runTimedBinary refBin
  let _ ← runTimedBinary optBin
  let mut aaPairs : List (Nat × Nat) := []
  let mut aaErrors : Nat := 0
  for _ in [0:runs] do
    let (a1, wu1, e1, d1) ← runTimedBinary refBin
    let (a2, wu2, e2, d2) ← runTimedBinary refBin
    let mismatchErr := if wu1 == wu2 && d1 == d2 then 0 else 1
    aaErrors := aaErrors + e1 + e2 + mismatchErr
    aaPairs := aaPairs ++ [(a1, a2)]
  let mut abSamples : List BenchSample := []
  for r in [0:runs] do
    if r % 2 == 0 then
      let (tRef, wuRef, errRef, digRef) ← runTimedBinary refBin
      let (tOpt, wuOpt, errOpt, digOpt) ← runTimedBinary optBin
      abSamples := abSamples ++ [{
        round := r, refNs := tRef, optNs := tOpt,
        workUnitsRef := wuRef, workUnitsOpt := wuOpt,
        digestRef := digRef, digestOpt := digOpt,
        errorCount := errRef + errOpt
      }]
    else
      let (tOpt, wuOpt, errOpt, digOpt) ← runTimedBinary optBin
      let (tRef, wuRef, errRef, digRef) ← runTimedBinary refBin
      abSamples := abSamples ++ [{
        round := r, refNs := tRef, optNs := tOpt,
        workUnitsRef := wuRef, workUnitsOpt := wuOpt,
        digestRef := digRef, digestOpt := digOpt,
        errorCount := errRef + errOpt
      }]
  return (aaPairs, aaErrors, abSamples)

/-- Quick structural evaluator for scalar `LNIR0.Code` (including internal calls and all scalar `PrimOp`s)
    used by the `<1 ms` `FastCheck` filter. -/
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
      | .sdiv s, [a, b] =>
        let ca := s.clamp a; let cb := s.clamp b
        if cb == 0#64 then some 0#64
        else if ca == s.intMin64 && cb == s.mask64 then some s.intMin64
        else some (s.clamp (BitVec.sdiv (s.signExtendTo64 ca) (s.signExtendTo64 cb)))
      | .srem s, [a, b] =>
        let ca := s.clamp a; let cb := s.clamp b
        if cb == 0#64 then some ca
        else if ca == s.intMin64 && cb == s.mask64 then some 0#64
        else some (s.clamp (BitVec.srem (s.signExtendTo64 ca) (s.signExtendTo64 cb)))
      | .band s, [a, b] => some (s.clamp (a &&& b))
      | .bor s, [a, b] => some (s.clamp (a ||| b))
      | .bxor s, [a, b] => some (s.clamp (a ^^^ b))
      | .shl s, [a, b] => some (s.clamp ((s.clamp a) <<< (b &&& s.shiftMask64)))
      | .lshr s, [a, b] => some (s.clamp ((s.clamp a) >>> (b &&& s.shiftMask64)))
      | .ashr s, [a, b] => some (s.clamp ((s.signExtendTo64 a).sshiftRight' (b &&& s.shiftMask64)))
      | .eq s, [a, b] => some (if s.clamp a == s.clamp b then 1#64 else 0#64)
      | .ne s, [a, b] => some (if s.clamp a != s.clamp b then 1#64 else 0#64)
      | .ult s, [a, b] => some (if (s.clamp a).ult (s.clamp b) then 1#64 else 0#64)
      | .ule s, [a, b] => some (if (s.clamp a).ule (s.clamp b) then 1#64 else 0#64)
      | .slt s, [a, b] => some (if (s.signExtendTo64 a).slt (s.signExtendTo64 b) then 1#64 else 0#64)
      | .sle s, [a, b] => some (if (s.signExtendTo64 a).sle (s.signExtendTo64 b) then 1#64 else 0#64)
      | .not s, [a] => some (s.clamp (~~~a))
      | .neg s, [a] => some (s.clamp (-a))
      | .zext s1 s2, [a] => some (s2.clamp (s1.clamp a))
      | .sext s1 s2, [a] => some (s2.clamp (s1.signExtendTo64 a))
      | .trunc _ s2, [a] => some (s2.clamp a)
      | .select s, [c, t, e] => some (if c != 0#64 then s.clamp t else s.clamp e)
      | _, _ => none
    evalScalarCodeQuick decls fuel ((dst, res) :: env) k
  | _, _, _ => none

/-- Run `<1 ms` `FastCheck` comparing `dRef` and `dOpt` across 256+ SplitMix64 + boundary + polytope points.
    Fails closed (`passed := false`) if `dRef` enters sampling and either `dRef` or `dOpt` returns `none` on any sample;
    returns `samplesTested := 0` (`"skipped"`) for non-scalar/IO driver functions outside the scalar quick-eval subset. -/
def fastCheckDeclPair (dRef dOpt : Decl) (refDecls : List Decl := []) (optDecls : List Decl := []) :
    FastCheckResult String :=
  if dRef.params.isEmpty || !dRef.params.all (·.ty == .scalar .i64) || dRef.retTy != .scalar .i64 then
    { passed := true, samplesTested := 0, counterexample? := none }
  else
    let zeroEnv := dRef.params.map fun p => (p.id, 0#64)
    if (evalScalarCodeQuick refDecls 256 zeroEnv dRef.body).isNone then
      { passed := true, samplesTested := 0, counterexample? := none }
    else
      match dRef.params with
      | [p0] =>
        let evalPair (a : UInt64) : UInt64 × UInt64 :=
          match evalScalarCodeQuick refDecls 256 [(p0.id, a.toBitVec)] dRef.body,
                evalScalarCodeQuick optDecls 256 [(p0.id, a.toBitVec)] dOpt.body with
          | some rv, some ov => (UInt64.ofBitVec rv, UInt64.ofBitVec ov)
          | some rv, none    => (UInt64.ofBitVec rv, UInt64.ofBitVec (rv ^^^ 1#64))
          | none, _          => (0, 1)
        let r := checkUnary64 (fun a => (evalPair a).1) (fun a => (evalPair a).2) 256
        { passed := r.passed, samplesTested := r.samplesTested, counterexample? := r.counterexample?.map toString }
      | [p0, p1] =>
        let evalPair (a b : UInt64) : UInt64 × UInt64 :=
          match evalScalarCodeQuick refDecls 256 [(p0.id, a.toBitVec), (p1.id, b.toBitVec)] dRef.body,
                evalScalarCodeQuick optDecls 256 [(p0.id, a.toBitVec), (p1.id, b.toBitVec)] dOpt.body with
          | some rv, some ov => (UInt64.ofBitVec rv, UInt64.ofBitVec ov)
          | some rv, none    => (UInt64.ofBitVec rv, UInt64.ofBitVec (rv ^^^ 1#64))
          | none, _          => (0, 1)
        let r := checkBinary64 (fun a b => (evalPair a b).1) (fun a b => (evalPair a b).2) 256
        { passed := r.passed, samplesTested := r.samplesTested, counterexample? := r.counterexample?.map (fun (a, b) => s!"({a}, {b})") }
      | params => Id.run do
        let mut seed : UInt64 := 0x9E3779B97F4A7C15
        for idx in [0:256] do
          let mut env : List (VarId × BitVec 64) := []
          for p in params do
            let (w, sNext) := splitMix64 seed
            seed := sNext
            let v := if idx == 0 then 0#64 else if idx == 1 then 1#64 else w.toBitVec
            env := env ++ [(p.id, v)]
          match evalScalarCodeQuick refDecls 256 env dRef.body,
                evalScalarCodeQuick optDecls 256 env dOpt.body with
          | some rv, some ov =>
            if rv != ov then
              return { passed := false, samplesTested := idx + 1, counterexample? := some s!"sample_{idx}" }
          | _, _ =>
            return { passed := false, samplesTested := idx + 1, counterexample? := some s!"eval_none_sample_{idx}" }
        return { passed := true, samplesTested := 256, counterexample? := none }

/-- Render pure-Lean `UInt64` `let` bindings + final return variable for a 64-bit scalar `LNIR0.Code` cone
    (expanding non-recursive internal calls with disjoint prefix `pfx` for Stage-1 `@[csimp]` emission). -/
def renderPureLeanSteps? (decls : List Decl) : Nat → String → Code → Option (List String × String)
  | 0, _, _ => none
  | _ + 1, pfx, .ret v => some ([], s!"v_{pfx}{v}")
  | fuel + 1, pfx, .letLit dst (.scalar .i64) (.word .i64 bv) k => do
    let (rest, retV) ← renderPureLeanSteps? decls fuel pfx k
    some (s!"  let v_{pfx}{dst} : UInt64 := {bv.toNat}" :: rest, retV)
  | fuel + 1, pfx, .call dst (.scalar .i64) fn args k => do
    let callee ← decls.find? (fun d => d.name == fn && !d.recursive &&
      d.params.length == args.length && d.params.all (·.ty == .scalar .i64) && d.retTy == .scalar .i64)
    let subPfx := s!"{pfx}c{dst}_"
    let argBinds := (callee.params.zip args).map fun (p, a) =>
      s!"  let v_{subPfx}{p.id} : UInt64 := v_{pfx}{a}"
    let (calSteps, calRet) ← renderPureLeanSteps? (decls.filter (·.name != fn)) fuel subPfx callee.body
    let dstBind := s!"  let v_{pfx}{dst} : UInt64 := {calRet}"
    let (rest, retV) ← renderPureLeanSteps? decls fuel pfx k
    some (argBinds ++ calSteps ++ [dstBind] ++ rest, retV)
  | fuel + 1, pfx, .letOp dst (.scalar .i64) op args k => do
    let rhs ←
      match op, args with
      | .copy, [a] => some s!"v_{pfx}{a}"
      | .add .i64, [a, b] => some s!"(v_{pfx}{a} + v_{pfx}{b})"
      | .sub .i64, [a, b] => some s!"(v_{pfx}{a} - v_{pfx}{b})"
      | .mul .i64, [a, b] => some s!"(v_{pfx}{a} * v_{pfx}{b})"
      | .udiv .i64, [a, b] => some s!"(v_{pfx}{a} / v_{pfx}{b})"
      | .urem .i64, [a, b] => some s!"(v_{pfx}{a} % v_{pfx}{b})"
      | .band .i64, [a, b] => some s!"(v_{pfx}{a} &&& v_{pfx}{b})"
      | .bor .i64, [a, b] => some s!"(v_{pfx}{a} ||| v_{pfx}{b})"
      | .bxor .i64, [a, b] => some s!"(v_{pfx}{a} ^^^ v_{pfx}{b})"
      | .shl .i64, [a, b] => some s!"(v_{pfx}{a} <<< (v_{pfx}{b} &&& 63))"
      | .lshr .i64, [a, b] => some s!"(v_{pfx}{a} >>> (v_{pfx}{b} &&& 63))"
      | .not .i64, [a] => some s!"(~~~v_{pfx}{a})"
      | .neg .i64, [a] => some s!"(-v_{pfx}{a})"
      | _, _ => none
    let (rest, retV) ← renderPureLeanSteps? decls fuel pfx k
    some (s!"  let v_{pfx}{dst} : UInt64 := {rhs}" :: rest, retV)
  | _, _, _ => none

def renderPureLeanBody? (c : Code) (decls : List Decl := []) : Option (List String) := do
  let (steps, retV) ← renderPureLeanSteps? decls 64 "" c
  some (steps ++ [s!"  {retV}"])

/-- Render `BitVec 64` `let` bindings + final return variable for Stage-2/3 `private theorem` emission. -/
def renderBitVecCertSteps? (decls : List Decl) : Nat → String → Code → Option (List String × String)
  | 0, _, _ => none
  | _ + 1, pfx, .ret v => some ([], s!"v_{pfx}{v}")
  | fuel + 1, pfx, .letLit dst (.scalar .i64) (.word .i64 bv) k => do
    let (rest, retV) ← renderBitVecCertSteps? decls fuel pfx k
    some (s!"  let v_{pfx}{dst} : BitVec 64 := {bv.toNat}#64" :: rest, retV)
  | fuel + 1, pfx, .call dst (.scalar .i64) fn args k => do
    let callee ← decls.find? (fun d => d.name == fn && !d.recursive &&
      d.params.length == args.length && d.params.all (·.ty == .scalar .i64) && d.retTy == .scalar .i64)
    let subPfx := s!"{pfx}c{dst}_"
    let argBinds := (callee.params.zip args).map fun (p, a) =>
      s!"  let v_{subPfx}{p.id} : BitVec 64 := v_{pfx}{a}"
    let (calSteps, calRet) ← renderBitVecCertSteps? (decls.filter (·.name != fn)) fuel subPfx callee.body
    let dstBind := s!"  let v_{pfx}{dst} : BitVec 64 := {calRet}"
    let (rest, retV) ← renderBitVecCertSteps? decls fuel pfx k
    some (argBinds ++ calSteps ++ [dstBind] ++ rest, retV)
  | fuel + 1, pfx, .letOp dst (.scalar .i64) op args k => do
    let rhs ←
      match op, args with
      | .copy, [a] => some s!"v_{pfx}{a}"
      | .add .i64, [a, b] => some s!"(v_{pfx}{a} + v_{pfx}{b})"
      | .sub .i64, [a, b] => some s!"(v_{pfx}{a} - v_{pfx}{b})"
      | .mul .i64, [a, b] => some s!"(v_{pfx}{a} * v_{pfx}{b})"
      | .udiv .i64, [a, b] => some s!"(v_{pfx}{a} / v_{pfx}{b})"
      | .urem .i64, [a, b] => some s!"(v_{pfx}{a} % v_{pfx}{b})"
      | .band .i64, [a, b] => some s!"(v_{pfx}{a} &&& v_{pfx}{b})"
      | .bor .i64, [a, b] => some s!"(v_{pfx}{a} ||| v_{pfx}{b})"
      | .bxor .i64, [a, b] => some s!"(v_{pfx}{a} ^^^ v_{pfx}{b})"
      | .shl .i64, [a, b] => some s!"(v_{pfx}{a} <<< (v_{pfx}{b} &&& 63#64))"
      | .lshr .i64, [a, b] => some s!"(v_{pfx}{a} >>> (v_{pfx}{b} &&& 63#64))"
      | .not .i64, [a] => some s!"(~~~v_{pfx}{a})"
      | .neg .i64, [a] => some s!"(-v_{pfx}{a})"
      | _, _ => none
    let (rest, retV) ← renderBitVecCertSteps? decls fuel pfx k
    some (s!"  let v_{pfx}{dst} : BitVec 64 := {rhs}" :: rest, retV)
  | _, _, _ => none

def renderBitVecCertBody? (c : Code) (decls : List Decl := []) : Option (List String) := do
  let (steps, retV) ← renderBitVecCertSteps? decls 64 "" c
  some (steps ++ [s!"  {retV}"])

/-- General `BitVec 64` lemmas emitted once at the top of every Stage-1/2 file, each proved from
core `BitVec` / `Nat` lemmas and checked by the kernel. They cover the `WordPeephole` / `DagLand`
identities core states only for `allOnes`, for arbitrary associativity, or not at all: literal
reassociation (including subtraction of a literal after call expansion), the all-ones literal, xor left-commutation and
cancellation, constant shifts as the multiplication / division by `2^k` they strength-reduce from,
and `x % 2^k → x &&& (2^k - 1)`; `simp` discharges their side conditions on literals with the `Nat`
simprocs. -/
def certHelperLemmas : List String := [
  "private theorem lnir_add_lit_assoc (x : BitVec 64) (a b : Nat) :",
  "    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + (BitVec.ofNat 64 a + BitVec.ofNat 64 b) :=",
  "  BitVec.add_assoc _ _ _",
  "",
  -- Call expansion can fold (x + a) + b before the outer subtraction is visited.
  -- Normalize even when a + b wraps to zero and the inner addition disappears.
  "private theorem lnir_sub_lit (x : BitVec 64) (a : Nat) :",
  "    x - BitVec.ofNat 64 a = x + -(BitVec.ofNat 64 a) :=",
  "  BitVec.sub_eq_add_neg _ _",
  "",
  "private theorem lnir_and_lit_assoc (x : BitVec 64) (a b : Nat) :",
  "    x &&& BitVec.ofNat 64 a &&& BitVec.ofNat 64 b = x &&& (BitVec.ofNat 64 a &&& BitVec.ofNat 64 b) :=",
  "  BitVec.and_assoc _ _ _",
  "",
  "private theorem lnir_and_ones (x : BitVec 64) : x &&& 18446744073709551615#64 = x :=",
  "  BitVec.and_allOnes",
  "",
  "private theorem lnir_ones_and (x : BitVec 64) : 18446744073709551615#64 &&& x = x :=",
  "  BitVec.allOnes_and",
  "",
  "private theorem lnir_or_ones (x : BitVec 64) :",
  "    x ||| 18446744073709551615#64 = 18446744073709551615#64 :=",
  "  BitVec.or_allOnes",
  "",
  "private theorem lnir_ones_or (x : BitVec 64) :",
  "    18446744073709551615#64 ||| x = 18446744073709551615#64 :=",
  "  BitVec.allOnes_or",
  "",
  "private theorem lnir_xor_left_comm (x y z : BitVec 64) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by",
  "  rw [← BitVec.xor_assoc, BitVec.xor_comm x y, BitVec.xor_assoc]",
  "",
  "private theorem lnir_xor_cancel_left (x y : BitVec 64) : x ^^^ (x ^^^ y) = y := by",
  "  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]",
  "",
  "private theorem lnir_shiftLeft_lit (x : BitVec 64) (k : Nat) :",
  "    x <<< k = x * BitVec.ofNat 64 (2 ^ k) := by",
  "  rw [BitVec.shiftLeft_eq_mul_twoPow]",
  "  congr 1",
  "  apply BitVec.eq_of_toNat_eq",
  "  rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]",
  "",
  "private theorem lnir_ushiftRight_lit (x : BitVec 64) (k : Nat) (hk : k < 64) :",
  "    x >>> k = x / BitVec.ofNat 64 (2 ^ k) := by",
  "  rw [← BitVec.udiv_twoPow_eq_of_lt hk]",
  "  congr 1",
  "  apply BitVec.eq_of_toNat_eq",
  "  rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]",
  "",
  "private theorem lnir_umod_pow2 (x : BitVec 64) (c : Nat) (h : c &&& (c - 1) = 0) (h0 : 0 < c)",
  "    (hc : c < 2 ^ 64) : x % BitVec.ofNat 64 c = x &&& BitVec.ofNat 64 (c - 1) := by",
  "  obtain ⟨k, rfl⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt h0)).mp h",
  "  apply BitVec.eq_of_toNat_eq",
  "  have hc1 : 2 ^ k - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hc",
  "  rw [BitVec.toNat_umod, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,",
  "    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc1, Nat.and_two_pow_sub_one_eq_mod]",
  ""
]

/-- `simp only` set that normalizes both `let`-inlined `BitVec 64` endpoints of a cone to a common
form: the `WordPeephole` / `DagLand` identities, literal folding (`BitVec` / `Nat` simprocs), constant
shifts turned into the multiplication / division they strength-reduce from, and xor / mul
commutation. -/
def certBitVecSimpLemmas : String :=
  "BitVec.add_zero, BitVec.zero_add, BitVec.sub_zero, BitVec.sub_self, BitVec.add_sub_cancel, " ++
  "BitVec.mul_one, BitVec.one_mul, BitVec.mul_zero, BitVec.zero_mul, BitVec.mul_comm, " ++
  "BitVec.udiv_one, BitVec.umod_one, " ++
  "BitVec.and_self, BitVec.and_zero, BitVec.zero_and, BitVec.or_self, BitVec.or_zero, BitVec.zero_or, " ++
  "BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor, BitVec.xor_assoc, BitVec.xor_comm, " ++
  "BitVec.not_not, BitVec.neg_neg, " ++
  "BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.shiftLeft_zero, BitVec.ushiftRight_zero, " ++
  "lnir_shiftLeft_lit, lnir_ushiftRight_lit, lnir_add_lit_assoc, lnir_sub_lit, lnir_and_lit_assoc, " ++
  "lnir_and_ones, lnir_ones_and, lnir_or_ones, lnir_ones_or, " ++
  "lnir_xor_left_comm, lnir_xor_cancel_left, lnir_umod_pow2, " ++
  "BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceDiv, BitVec.reduceMod, " ++
  "BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceNot, BitVec.reduceNeg, " ++
  "BitVec.reduceHShiftLeft, BitVec.reduceHShiftLeft', BitVec.reduceHShiftRight, BitVec.reduceHShiftRight', " ++
  "BitVec.reduceShiftLeft, BitVec.reduceUShiftRight, BitVec.reduceToNat, BitVec.reduceOfNat, " ++
  "Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceAnd, Nat.reduceLT, Nat.reduceEqDiff"

/-- `UInt64` → `BitVec 64` transport lemmas for the Stage-1 `@[csimp]` proof. -/
def certUInt64SimpLemmas : String :=
  "UInt64.toBitVec_add, UInt64.toBitVec_sub, UInt64.toBitVec_mul, UInt64.toBitVec_div, " ++
  "UInt64.toBitVec_mod, UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_xor, " ++
  "UInt64.toBitVec_not, UInt64.toBitVec_neg, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, " ++
  "UInt64.toBitVec_ofNat"

/-- Lowercase hex rendering of a structural fingerprint. -/
def hexOfUInt64 (n : UInt64) : String :=
  String.mk (Nat.toDigits 16 n.toNat)

/-- The Stage-1/Stage-2 identifier a declaration's cones are emitted under. -/
def cleanNameOf (d : Decl) : String :=
  let rawClean := if d.name.startsWith "l_" then (d.name.drop 2).toString else d.name
  String.intercalate "_" ((rawClean.split (· == '.')).toList.map (·.toString))

/-- Canonical Stage-2 certificate section for one cone, rendered FROM the compiler's ingested
`LNIR0.Decl` pair. The leading fingerprint line binds the section to the ingested terms'
structural hashes (the same values the run receipt records per cone), so a certificate file
whose endpoints drift from the ingested declarations is detectable byte-for-byte. Returns
`none` exactly when either endpoint body has no `BitVec 64` rendering.

The fingerprint check built on this render is regenerate-and-readback, not authentication: the
fingerprint is a non-cryptographic FNV-1a hash, and the pipeline only compares the file it reads
back against the section it just rendered. It catches drift, not a deliberate forgery. -/
def renderCertEndpoints (dRef dOpt : Decl) (refDecls optDecls : List Decl) :
    Option (List String) := do
  let bvRefLines ← renderBitVecCertBody? dRef.body refDecls
  let bvOptLines ← renderBitVecCertBody? dOpt.body optDecls
  let cleanName := cleanNameOf dRef
  let pArgs := String.intercalate " " (dRef.params.map fun p => s!"v_{p.id}")
  let bvDecls := String.intercalate " " (dRef.params.map fun p => s!"(v_{p.id} : BitVec 64)")
  some [
    s!"-- lnir_decl_fingerprints ref={hexOfUInt64 dRef.structuralHash} opt={hexOfUInt64 dOpt.structuralHash}",
    s!"private def {cleanName}_lnir_ref {bvDecls} : BitVec 64 :=",
    String.intercalate "\n" bvRefLines,
    "",
    s!"private def {cleanName}_lnir_opt {bvDecls} : BitVec 64 :=",
    String.intercalate "\n" bvOptLines,
    "",
    s!"private theorem {cleanName}_lnir_veir_cert {bvDecls} :",
    s!"    {cleanName}_lnir_ref {pArgs} =",
    s!"    {cleanName}_lnir_opt {pArgs} := by",
    s!"  simp only [{cleanName}_lnir_ref, {cleanName}_lnir_opt, {certBitVecSimpLemmas}]",
    ""
  ]

/-- `true` when `sect` occurs verbatim inside `text` (the repository's substring idiom). -/
def containsSection (text : String) (sect : String) : Bool :=
  (text.splitOn sect).length > 1

def certFingerprintPrefix : String := "-- lnir_decl_fingerprints "

/-- The cone name declared by a line that declares some `<name>_lnir_ref` (a `def`, `abbrev`,
`theorem`, `opaque`, `axiom`, `instance` or `structure` keyword followed by that identifier, in
any layout), paired with whether the line has the canonical rendered form
`private def <name>_lnir_ref ` at column 0. A namespace-qualified identifier is reduced to its last
component. A name wrapped in guillemets, a `{` or `[` directly after the name, and a declaration
whose body continues on the next line are recognized and reported as non-canonical, so the precheck
fails closed on them. What a line-based scanner still treats as absent is a declaration whose
keyword and identifier are split across separate lines. -/
def certRefDeclName? (line : String) : Option (String × Bool) :=
  let toks := (line.split (fun c =>
    c == ' ' || c == '\t' || c == '«' || c == '»' || c == '{' || c == '[' || c == '\n')).toList.map toString |>.filter (!·.isEmpty)
  let suffix := "_lnir_ref"
  let rec go : List String → Option String
    | kw :: tok :: rest =>
      let ident := ((tok.splitOn "(").headD "").splitOn ":" |>.headD ""
      let ident := (ident.splitOn ".").getLastD ""
      if ["def", "abbrev", "theorem", "opaque", "axiom", "instance", "structure"].contains kw &&
          ident.endsWith suffix && ident.length > suffix.length then
        some (toString (ident.take (ident.length - suffix.length)))
      else go (tok :: rest)
    | _ => none
  (go toks).map fun n => (n, line.startsWith s!"private def {n}{suffix} ")

/-- Per-cone sections of a Stage-2 certificate file: each `<name>_lnir_ref` declaration paired with
the fingerprint line directly above it. The fingerprint is `none` (so the precheck fails closed)
when there is no fingerprint line directly above, or when the declaration line is not in the
canonical rendered form (indented, extra spaces, not `private`, another keyword, a guillemet
name, a `{` or `[` directly after the name, or a declaration whose body continues on the next
line). A declaration whose keyword and identifier are split across separate lines is not seen. -/
def certFingerprintsByName (text : String) : List (String × Option String) := Id.run do
  let mut out : Array (String × Option String) := #[]
  let mut prev : String := ""
  for line in text.splitOn "\n" do
    if let some (n, canonical) := certRefDeclName? line then
      out := out.push (n, if canonical && prev.startsWith certFingerprintPrefix then some prev else none)
    prev := line
  return out.toList

/-- Pre-write check: the cones (by exact name) whose section in `existing` carries a fingerprint
line other than the canonical one, has no fingerprint line directly above its declaration, or
declares `<name>_lnir_ref` in a non-canonical form. Cones absent from `existing` are not reported. -/
def certPrecheckMismatches (existing : String) (sections : List (String × String)) : List String :=
  let onDisk := certFingerprintsByName existing
  sections.filterMap fun (cleanName, sect) =>
    let fpLine := (sect.splitOn "\n").headD ""
    if onDisk.any (fun (n, fp) => n == cleanName && fp != some fpLine) then some cleanName else none

private def writeSplitArtifacts (outDir : System.FilePath) (stem : String)
    (refDecls optDecls : List Decl) (checkedTriples : List (Decl × Decl × FastCheckResult String)) :
    IO (String × String × List String) := do
  IO.FS.createDirAll outDir
  let certsDir := outDir / "certs"
  let certsSrcDir := certsDir / "Certs"
  IO.FS.createDirAll certsSrcDir

  let stage1Path := outDir / s!"{stem}Optimized.lean"
  let stage2CertPath := certsSrcDir / s!"{stem}Cert.lean"

  let mut stage1Blocks : List String := [
    "/-!",
    s!"# Stage-1 Pure-Lean `@[csimp]` Replacements for `{stem}`",
    "Generated by `lean-native optimize` (`0` compiler dependencies, `0` C FFI, verified by stock `lake build`).",
    "-/",
    "set_option linter.unusedVariables false",
    "set_option linter.unusedSimpArgs false",
    "",
    s!"namespace {stem}Optimized",
    ""
  ] ++ certHelperLemmas
  let mut stage2Blocks : List String := [
    "/-!",
    s!"# Stage-2/3 Private `LNIR0`/`VeIR` Certificates for `{stem}`",
    "Optional `certs/` Lake target: every equivalence proof is a `private theorem` closed by `simp only`",
    "over general kernel-checked `BitVec` lemmas.",
    "-/",
    "set_option linter.unusedVariables false",
    "set_option linter.unusedSimpArgs false",
    "",
    s!"namespace {stem}Certs",
    ""
  ] ++ certHelperLemmas
  let mut renderedNames : List String := []

  let mut certSections : List (String × String) := []

  for (dRef, dOpt, fc) in checkedTriples do
    if coneCertEligible dRef dOpt fc then
      match renderPureLeanBody? dRef.body refDecls, renderPureLeanBody? dOpt.body optDecls,
            renderCertEndpoints dRef dOpt refDecls optDecls with
      | some refLines, some optLines, some certSection =>
        let pDecls := String.intercalate " " (dRef.params.map fun p => s!"(v_{p.id} : UInt64)")
        let cleanName := cleanNameOf dRef
        renderedNames := renderedNames ++ [dRef.name]
        certSections := certSections ++ [(cleanName, String.intercalate "\n" certSection)]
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
            s!"  funext {extVars}\n  apply UInt64.toBitVec_inj.mp\n" ++
            s!"  simp only [{cleanName}_ref, {cleanName}_opt, {certUInt64SimpLemmas}, {certBitVecSimpLemmas}]",
          ""
        ]
        stage2Blocks := stage2Blocks ++ certSection
      | _, _, _ =>
        throw <| IO.userError
          s!"[lean-native optimize] fail-closed: cannot render eligible cone `{dRef.name}`"

  stage1Blocks := stage1Blocks ++ [s!"end {stem}Optimized\n"]
  stage2Blocks := stage2Blocks ++ [s!"end {stem}Certs\n"]

  -- Pre-write check, defensive only: in the `optimize` pipeline `clearStaleOptimizeArtifacts`
  -- deletes the certificate file before this function runs, so stale files are cleared, not
  -- refused, and this branch does not fire there. It only matters for a caller that invokes
  -- `emitSplitArtifacts` over an existing file. Soundness of the emitted certificate rests on the
  -- post-write readback below.
  if ← stage2CertPath.pathExists then
    let existing ← IO.FS.readFile stage2CertPath
    for cleanName in certPrecheckMismatches existing certSections do
      throw <| IO.userError
        s!"[lean-native optimize] fail-closed: existing certificate for `{cleanName}` does not match the ingested declaration fingerprints"

  IO.FS.writeFile stage1Path (String.intercalate "\n" stage1Blocks)
  IO.FS.writeFile stage2CertPath (String.intercalate "\n" stage2Blocks)

  -- Statement-origin binding, post-write: the file on disk must contain every cone's canonical
  -- section exactly as rendered from the ingested declarations.
  let written ← IO.FS.readFile stage2CertPath
  for (cleanName, sect) in certSections do
    unless containsSection written sect do
      throw <| IO.userError
        s!"[lean-native optimize] fail-closed: certificate endpoints for `{cleanName}` do not match the canonical render of the ingested declarations"
  IO.FS.writeFile (certsDir / "lean-toolchain") "leanprover/lean4:v4.36.0\n"
  IO.FS.writeFile (certsDir / "Certs.lean") s!"import Certs.{stem}Cert\n"
  IO.FS.writeFile (certsDir / "lakefile.lean")
    ("import Lake\nopen Lake DSL\n\npackage «certs» where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n\n" ++
     "@[default_target]\nlean_lib «Certs» where\n  roots := #[`Certs]\n")
  return (stage1Path.toString, stage2CertPath.toString, renderedNames)

def coneReceiptToJson (c : OptimizeConeReceipt) : String :=
  s!"\{\"decl\":\"{escJson c.declName}\",\"call_free\":{c.callFree}," ++
  s!"\"fast_check_status\":\"{escJson c.fastCheckStatus}\",\"fast_check_passed\":{c.fastCheckPassed}," ++
  s!"\"fast_check_samples\":{c.fastCheckSamples},\"certified\":{c.certified}," ++
  s!"\"input_hash\":{c.inputHash},\"output_hash\":{c.outputHash}," ++
  s!"\"changed_by_passes\":{c.changedByPasses},\"stage1_module\":\"{escJson c.stage1ModulePath}\"," ++
  s!"\"stage2_cert\":\"{escJson c.stage2CertPath}\",\"cert_candidate\":{c.certCandidate}," ++
  s!"\"dag_proposed\":{c.dagProposed},\"dag_landed\":{c.dagLanded}}"

def receiptToJson (r : OptimizeRunReceipt) : String :=
  let conesStr := String.intercalate "," (r.cones.map coneReceiptToJson)
  s!"\{\"source_file\":\"{escJson r.sourceFile}\",\"runs\":{r.runs}," ++
  s!"\"aa_ref1_median_ns\":{r.aaRef1MedianNs},\"aa_ref2_median_ns\":{r.aaRef2MedianNs}," ++
  s!"\"aa_spread_permille\":{r.aaSpreadPermille}," ++
  s!"\"ab_ref_median_ns\":{r.abRefMedianNs},\"ab_opt_median_ns\":{r.abOptMedianNs}," ++
  s!"\"ab_gain_permille\":{r.abGainPermille}," ++
  s!"\"work_units\":{r.workUnits},\"digest\":{r.digest},\"error_count\":{r.errorCount}," ++
  s!"\"work_units_matched\":{r.workUnitsMatched},\"digests_matched\":{r.digestsMatched}," ++
  s!"\"certified_cone_count\":{r.certifiedConeCount},\"beats_control_2x\":{r.beatsControl2x}," ++
  s!"\"gate_runs_ok\":{r.gateRunsOk},\"gate_beats_control_2x\":{r.gateBeatsControl2x}," ++
  s!"\"gate_passed\":{r.gatePassed},\"cert_candidate_count\":{r.certCandidateCount}," ++
  s!"\"certs_emitted\":{r.certsEmitted},\"gate_reason\":\"{escJson r.gateReason}\"," ++
  s!"\"dag_proposed_count\":{r.dagProposedCount},\"dag_landed_count\":{r.dagLandedCount}," ++
  s!"\"cones\":[{conesStr}]}"

/-- Fixed Stage-1/2 artifact and receipt paths that `optimize` owns under `outDir` for source stem `stem`.
    `receipts.json` comes first, so a failure part-way through deletion never leaves a stale receipt
    beside missing certificates. -/
def optimizeArtifactPaths (outDir : System.FilePath) (stem : String) : List System.FilePath :=
  [outDir / "certs" / "receipts.json", outDir / s!"{stem}Optimized.lean",
   outDir / "certs" / "Certs" / s!"{stem}Cert.lean", outDir / "certs" / "Certs.lean",
   outDir / "certs" / "lakefile.lean", outDir / "certs" / "lean-toolchain"]

/-- Remove every `optimizeArtifactPaths` entry left by a previous run (regular files and symlinks,
    including dangling ones, via `symlinkMetadata`). All paths are inspected before anything is deleted:
    if any path is a directory the run fails and nothing is removed. Only `NotFound` counts as absent;
    any other IO error (e.g. permission denied) propagates as a failure. -/
def clearStaleOptimizeArtifacts (outDir : System.FilePath) (stem : String) : IO Unit := do
  let mut present : List System.FilePath := []
  for stale in optimizeArtifactPaths outDir stem do
    let md? ← try some <$> stale.symlinkMetadata catch e =>
      match e with
      | .noFileOrDirectory .. => pure none
      | _ => throw e
    match md? with
    | none => pure ()
    | some md =>
      if md.type == .dir then
        throw <| IO.userError s!"[lean-native optimize] refusing to run: `{stale}` is a directory; no artifact was deleted"
      present := present ++ [stale]
  for stale in present do
    IO.FS.removeFile stale

/-- Return certified names only after stock Lean accepts both files on disk. -/
def emitSplitArtifacts (outDir : System.FilePath) (stem : String)
    (refDecls optDecls : List Decl) (checkedTriples : List (Decl × Decl × FastCheckResult String)) :
    IO (String × String × List String) := do
  try
    let (stage1, stage2, names) ← writeSplitArtifacts outDir stem refDecls optDecls checkedTriples
    let lean ← IO.FS.realPath ((← BuildExe.resolveLeanSysroot) / "bin" / "lean")
    for file in [stage1, stage2] do
      let path ← IO.FS.realPath file
      let r ← IO.Process.output { cmd := lean.toString, args := #[path.toString] }
      unless r.exitCode == 0 do
        throw <| IO.userError
          s!"[lean-native optimize] fail-closed: Lean rejected {path} (exit {r.exitCode})\n{r.stdout}{r.stderr}"
    return (stage1, stage2, names)
  catch e =>
    clearStaleOptimizeArtifacts outDir stem
    throw e

def optimizeSourceStem (srcFile : String) : String :=
  ((System.FilePath.mk srcFile).fileStem).getD "Target"

/-- Interleaved A/A + A/B benchmark result `(aaPairs, aaErrors, abSamples)`. -/
abbrev BenchOutcome := List (Nat × Nat) × Nat × List BenchSample

/-- A DAG proposal is kept only when FastCheck passed on at least one sample: an unsampled
    (`samplesTested = 0`) proposal is dropped like a refuted one and never reaches the benchmark. -/
def proposalSampled (fc : FastCheckResult String) : Bool := fc.passed && fc.samplesTested > 0

/-- The ingested module with the producer's DAG rewrites proposed on every maximal straight-line
    `i64` sub-cone (the whole body when it embeds) of every declaration not in `skip`
    (uncertified: this is what FastCheck and the benchmark measure). -/
def proposeDagModule (producer : DagEmbed.Embedded → DagLand.Candidate) (skip : List String)
    (m : Module) : Module :=
  { m with decls := m.decls.map fun d =>
      if skip.contains d.name then d else { d with body := DagLand.proposeSubCones producer d.body } }

/-- A declaration FastCheck samples as a whole: non-empty `i64` parameters and an `i64` result. -/
def wholeScalarDecl (d : Decl) : Bool :=
  !d.params.isEmpty && d.params.all (·.ty == .scalar .i64) && d.retTy == .scalar .i64

/-- A declaration `fastCheckDeclPair` actually samples as a whole (`samplesTested > 0`): a
    `wholeScalarDecl` whose body evaluates in the scalar quick-eval subset. An `i64`-signature
    declaration with join points, `cases`, guards or RC code is not, and its proposals are checked
    by `fastCheckSubCones` instead. -/
def wholeSampledDecl (refDecls : List Decl) (d : Decl) : Bool :=
  wholeScalarDecl d && (evalScalarCodeQuick refDecls 256 (d.params.map fun p => (p.id, 0#64)) d.body).isSome

/-- `<1 ms` FastCheck of the producer's proposal on each straight-line `i64` sub-cone of `body`,
    sampling the sub-cone's free `i64` inputs directly (so declarations with `obj` / `ByteArray` /
    `Nat` parameters are checked too). Fails closed when a changed sub-cone does not evaluate. -/
def fastCheckSubCones (producer : DagEmbed.Embedded → DagLand.Candidate) (body : Code) :
    FastCheckResult String := Id.run do
  let mut tested := 0
  for c in DagLand.subCones body do
    let c' := DagLand.proposeCode producer c
    if Code.exactEq c c' then continue
    let inputs : List VarId := match DagEmbed.embed c with | some e => e.inputs | none => []
    let mut seed : UInt64 := 0xD1B54A32D192ED03
    for idx in [0:256] do
      let mut env : List (VarId × BitVec 64) := []
      for x in inputs do
        let (w, sNext) := splitMix64 seed
        seed := sNext
        let v := if idx == 0 then 0#64 else if idx == 1 then 1#64 else w.toBitVec
        env := env ++ [(x, v)]
      match evalScalarCodeQuick [] 256 env c, evalScalarCodeQuick [] 256 env c' with
      | some rv, some ov =>
        if rv != ov then
          return { passed := false, samplesTested := tested + idx + 1, counterexample? := some s!"subcone_sample_{idx}" }
      | _, _ =>
        return { passed := false, samplesTested := tested + idx + 1, counterexample? := some s!"subcone_eval_none_{idx}" }
    tested := tested + 256
  return { passed := true, samplesTested := tested, counterexample? := none }

/-- Wave 3 gated `optimize` pipeline with injectable ingestion, benchmark and DAG producer
    (`runOptimizePipeline` supplies elaboration + real binaries; tests supply pure fakes):
    1. stale Stage-1/2 artifacts and `receipts.json` are removed before anything else (or the run fails
       before deleting anything if one of those paths is a directory or cannot be inspected), so once
       clearing succeeds a rejected `runs`, ingestion failure, FastCheck refutation or gate failure leaves
       none of the six `optimizeArtifactPaths` from a previous run;
    2. `runs < 11` is rejected before ingestion;
    3. every maximal straight-line `i64` sub-cone of every ingested declaration (the whole body when
       it embeds; declarations with `obj` / `ByteArray` / `Nat` / `Int` parameters included) is
       embedded into the congruence DAG and the untrusted `producer` proposes a rewrite; a proposal
       FastCheck refutes or leaves unsampled is dropped (that declaration keeps its code);
    4. FastCheck refutation of the passes throws before benchmarking; only changed, sampled scalar
       cones (and sampled sub-cone proposals) are benchmarked, and `bench` (given the proposed
       module) runs only if one exists; Stage-1/2 certificates stay scoped to whole scalar cones;
    5. DAG rewrites land strictly after `benchmarkGate` passes and only when their certificate checks
       (`CertifiedGate.withAdmission`), and a declaration lands only when its landed body is exactly
       the benchmarked one; certificates are emitted only for candidate cones whose landed code is
       exactly the benchmarked code.
    `certs/receipts.json` is written on completion; a failed gate reports `certified_cone_count = 0`,
    which makes the CLI's existing success condition (`Main.lean`) fail. -/
def runOptimizeWith (srcFile : String) (outDir : System.FilePath) (runs : Nat)
    (ingest : IO (Module × List (String × String) × String))
    (bench : Module → List (String × String) → String → Nat → IO BenchOutcome)
    (producer : DagEmbed.Embedded → DagLand.Candidate := DagLand.produce) :
    IO OptimizeRunReceipt := do
  let stem := optimizeSourceStem srcFile
  clearStaleOptimizeArtifacts outDir stem
  if runs < minBenchmarkRuns then
    throw <| IO.userError s!"[lean-native optimize] --runs {runs} rejected: Wave 3 gate requires N >= {minBenchmarkRuns} interleaved A/A + A/B pairs"
  -- 1. Ingest unoptimized LNIR0 (+ stock C for benchmarking)
  let (rawMod, initFallbacks, stockC) ← ingest

  -- 2. Feed every ingested declaration into the congruence DAG: the producer's proposals are
  --    FastChecked through the 4 passes; a refuted proposal is dropped, never fatal.
  --    Declarations with non-`i64` parameters or results (`obj` / `ByteArray` / `Nat` / `Int`) are
  --    proposed too, on their internal straight-line `i64` sub-cones, which FastCheck samples directly.
  let proposed0 := proposeDagModule producer [] rawMod
  let opt0 := Transform.optimizeModuleCore proposed0
  let dagNames := rawMod.decls.filterMap fun d =>
    match proposed0.findDecl? d.name with
    | some p => if Code.exactEq p.body d.body then none else some d.name
    | none => none
  let refuted := dagNames.filter fun n =>
    match rawMod.findDecl? n, opt0.findDecl? n with
    | some dRef, some dOpt =>
      if wholeSampledDecl rawMod.decls dRef then
        !proposalSampled (fastCheckDeclPair dRef dOpt rawMod.decls opt0.decls)
      else !proposalSampled (fastCheckSubCones producer dRef.body)
    | _, _ => true
  let candRaw := if refuted.isEmpty then proposed0 else proposeDagModule producer refuted rawMod
  let optMod := if refuted.isEmpty then opt0 else Transform.optimizeModuleCore candRaw

  -- 3. Pair each decl with its proposed + 4-pass counterpart and run `<1 ms` FastCheck once per decl
  let mut checkedTriples : List (Decl × Decl × FastCheckResult String) := []
  for dRef in rawMod.decls do
    if let some dOpt := optMod.findDecl? dRef.name then
      let fc := fastCheckDeclPair dRef dOpt rawMod.decls optMod.decls
      if !fc.passed then
        throw <| IO.userError s!"[lean-native optimize] FastCheck refuted candidate optimization on `{dRef.name}`"
      checkedTriples := checkedTriples ++ [(dRef, dOpt, fc)]

  IO.FS.createDirAll (outDir / "certs")
  let candidates := checkedTriples.filter fun (dRef, dOpt, fc) => coneCertEligible dRef dOpt fc
  let dagProposedNames := dagNames.filter (!refuted.contains ·)
  -- Sub-cone proposals inside declarations that are not whole `i64` cones: benchmarked and landed
  -- like candidates, never certified by Stage-1/2 (which only covers whole scalar cones).
  let subConeNames := rawMod.decls.filterMap fun d =>
    if dagProposedNames.contains d.name && !wholeSampledDecl rawMod.decls d then some d.name else none
  let benchmarked := !candidates.isEmpty || !subConeNames.isEmpty

  -- 4. Only fast-checked, changed scalar cones and sub-cones reach benchmarking: build baseline
  --    (`lake-llvm` `-O2`) vs proposed (`hybrid` `-O2`) executables & run `runs`-pair interleaved
  --    A/B + A/A benchmark
  let (aaPairs, aaErrors, abSamples) ←
    if !benchmarked then pure ([], 0, []) else bench candRaw initFallbacks stockC runs

  let aa1Med := medianNat (aaPairs.map Prod.fst)
  let aa2Med := medianNat (aaPairs.map Prod.snd)
  let aaBase := max 1 (min aa1Med aa2Med)
  let aaSpreadPermille := (absDiffNat aa1Med aa2Med * 1000) / aaBase

  let abRefMed := medianNat (abSamples.map (·.refNs))
  let abOptMed := medianNat (abSamples.map (·.optNs))
  let abBase := max 1 abRefMed
  let abGainPermille := if abRefMed > abOptMed then ((abRefMed - abOptMed) * 1000) / abBase else 0

  let abErrors := abSamples.foldl (fun acc s => acc + s.errorCount) 0
  let firstWu := match abSamples.head? with | some s => s.workUnitsOpt | none => 0
  let firstDigest := match abSamples.head? with | some s => s.digestOpt | none => 0
  let wuMatched := !abSamples.isEmpty && abSamples.all (fun s => s.workUnitsRef == s.workUnitsOpt && s.workUnitsOpt == firstWu)
  let digestsMatched := !abSamples.isEmpty && abSamples.all (fun s => s.digestRef == s.digestOpt && s.digestOpt == firstDigest)
  let totalErrors :=
    if !benchmarked then 0 else aaErrors + abErrors + (if digestsMatched then 0 else 1)
  let gate := benchmarkGate {
    runs := runs, aaPairCount := aaPairs.length, abSampleCount := abSamples.length,
    errorCount := totalErrors, workUnitsMatched := wuMatched, digestsMatched := digestsMatched,
    abGainPermille := abGainPermille, aaSpreadPermille := aaSpreadPermille }
  let gateReason :=
    if !benchmarked then "not_benchmarked: no fast-checked changed scalar cone" else gate.reason

  -- 5. Only a benchmark win reaches proof. DAG rewrites land through `withAdmission` (their
  --    certificate is checked only once the gate holds, and a failed check leaves the ingested code),
  --    only in candidate cones. Stage-1/2 certificates are emitted for candidate cones whose landed
  --    code is exactly the benchmarked code. When the gate fails nothing lands, no certificate is
  --    written and `certified_cone_count = 0`, so `Main.lean`'s exit condition reports failure.
  --    Landing is skipped in every declaration whose proposal did not change it, was refuted or left
  --    unsampled (`!dagProposedNames.contains`), so `dag_landed_count ≤ dag_proposed_count`.
  let candNames := candidates.map (·.1.name)
  let landSkip := rawMod.decls.filterMap fun d =>
    if refuted.contains d.name || !dagProposedNames.contains d.name ||
        (wholeSampledDecl rawMod.decls d && !candNames.contains d.name) then some d.name
    else none
  -- A declaration lands only with exactly the benchmarked body: one whose certified landing is
  -- neither its ingested code nor its proposal in `candRaw` (some sub-cone certificate failed) keeps
  -- its ingested code.
  let landed0 := DagLand.landDagModule producer landSkip (gate.passed && benchmarked) rawMod
  let unmeasured := landed0.decls.filterMap fun d =>
    match rawMod.findDecl? d.name, candRaw.findDecl? d.name with
    | some r, some p => if Code.exactEq r.body d.body || Code.exactEq p.body d.body then none else some d.name
    | _, _ => some d.name
  let landedRaw := if unmeasured.isEmpty then landed0
    else DagLand.landDagModule producer (landSkip ++ unmeasured) (gate.passed && benchmarked) rawMod
  let landedOpt := Transform.optimizeModuleCore landedRaw
  let landedCands := candidates.filter fun (dRef, dOpt, _) =>
    match landedOpt.findDecl? dRef.name with
    | some dLand => Decl.exactEq dLand dOpt
    | none => false
  let dagLandedNames := landedRaw.decls.filterMap fun d =>
    match rawMod.findDecl? d.name with
    | some r => if Code.exactEq r.body d.body then none else some d.name
    | none => none
  let certTriples := selectCertCandidates gate landedCands
  let (stage1Path, stage2Path, certifiedNames) ←
    if certTriples.isEmpty then pure ("", "", [])
    else emitSplitArtifacts outDir stem rawMod.decls landedOpt.decls certTriples

  let coneReceipts : List OptimizeConeReceipt := checkedTriples.map fun (dRef, dOpt, fc) =>
    let isCert := certifiedNames.contains dRef.name
    let status := if !fc.passed then "failed" else if fc.samplesTested > 0 then "passed" else "skipped"
    { declName := dRef.name
      callFree := dRef.body.isCallFree
      fastCheckStatus := status
      fastCheckPassed := fc.passed && fc.samplesTested > 0
      fastCheckSamples := fc.samplesTested
      certified := isCert
      inputHash := dRef.structuralHash
      outputHash := dOpt.structuralHash
      changedByPasses := !Decl.exactEq dRef dOpt
      stage1ModulePath := if isCert then stage1Path else ""
      stage2CertPath := if isCert then stage2Path else ""
      certCandidate := coneCertEligible dRef dOpt fc
      dagProposed := dagProposedNames.contains dRef.name
      dagLanded := dagLandedNames.contains dRef.name }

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
    digest := firstDigest
    errorCount := totalErrors
    workUnitsMatched := wuMatched
    digestsMatched := digestsMatched
    certifiedConeCount := certifiedNames.length
    beatsControl2x := gate.beatsControl2x
    gateRunsOk := if !benchmarked then runs ≥ minBenchmarkRuns else gate.runsOk
    gateBeatsControl2x := gate.beatsControl2x
    gatePassed := gate.passed && benchmarked
    certCandidateCount := candidates.length
    certsEmitted := !certifiedNames.isEmpty
    gateReason := gateReason
    dagProposedCount := dagProposedNames.length
    dagLandedCount := dagLandedNames.length
    cones := coneReceipts
  }

  let receiptsJsonPath := outDir / "certs" / "receipts.json"
  IO.FS.writeFile receiptsJsonPath (receiptToJson receipt ++ "\n")
  if !gate.passed || !benchmarked then
    IO.eprintln s!"[lean-native optimize] Wave 3 gate rejected proof emission: {gateReason}"
  return receipt

/-- Build baseline (`lake-llvm` `-O2`) vs optimized (`hybrid` `-O2`) executables and run the
    `runs`-pair interleaved A/A + A/B benchmark. The hybrid build uses ThinLTO: `lnir.o` and the
    runtime shim are bitcode and are optimized together at link time, while `stock.o` is compiled
    without `-flto`, so calls between stock C and native declarations stay cross-module. -/
def realOptimizeBench (srcFile : String) (outDir : System.FilePath) (rawMod : Module)
    (initFallbacks : List (String × String)) (stockC : String) (runs : Nat) : IO BenchOutcome := do
  let tmpBinDir := outDir / ".bench_bins"
  IO.FS.createDirAll tmpBinDir
  let refBin := (tmpBinDir / "ref_bin").toString
  let optBin := (tmpBinDir / "opt_bin").toString
  let (refMod, refRec) ← classifyFromIngested srcFile rawMod initFallbacks .lakeLlvm TargetArch.hostDefault "off"
  let (hybMod, hybRec) ← classifyFromIngested srcFile rawMod initFallbacks .hybrid TargetArch.hostDefault "thin"
  let _ ← buildExecutableFromClassified refMod refRec stockC refBin TargetArch.hostDefault "-O2" "off"
  let _ ← buildExecutableFromClassified hybMod hybRec stockC optBin TargetArch.hostDefault "-O2" "thin"
  let res ← runInterleavedABBenchmark refBin optBin runs
  try IO.FS.removeDirAll tmpBinDir catch _ => pure ()
  pure res

/-- Run the full offline `lean-native optimize` pipeline on `srcFile` (see `runOptimizeWith` for the
    Wave 3 gate order): stale cleanup -> `runs ≥ 11` -> elaborate + ingest -> FastCheck -> benchmark ->
    `benchmarkGate` -> certificate emission. -/
def runOptimizePipeline (srcFile : String) (outDir : System.FilePath) (runs : Nat := 11) :
    IO OptimizeRunReceipt :=
  runOptimizeWith srcFile outDir runs
    (withElaboratedFile srcFile `Main do
      let cOut ← Lean.Compiler.LCNF.emitC `Main
      let (rm, fbs) ← LeanNative.IR.LCNFIngest.ingestLocalImpureModule srcFile ""
      return (rm, fbs, cOut))
    (realOptimizeBench srcFile outDir)

end LeanNative.Driver.Optimize
