import LeanNative
import LeanNative.Driver.Optimize
import LeanNative.Driver.BuildExe
import LeanNative.IR.LCNFIngest
import LeanNative.Transform.InlineCases
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.WordPeephole

/-!
# Allocation and RC stress workload suite (`LeanNative.Tests.AllocRcBenchTests`)

Build-time checks cover:
1. The deterministic `<work_units> <error_count> <digest>` contract of the workload via
   `parseBenchStdout` and the reference line (`2082963 0 16906952894986003405`).
2. The default four-pass pipeline (`InlineCases`, `UnboxScalarTuple`, `PerceusReuse`, `WordPeephole`)
   on `LNIR0` allocation/RC cones: `PerceusReuse` fuses `rcDec slot 1 + alloc` into `.reuse`;
   `UnboxScalarTuple` removes a `box -> unbox` roundtrip and folds a local scalar tuple projection
   into a `copy`; `WordPeephole` reduces a straight-line `i64` cone and `fastCheckDeclPair` agrees.
3. Gate rejection contracts: a run reporting `error_count > 0` fails the gate with the exact
   reason, and a candidate that is only faster to compile while its runtime median is not better
   (`abGainPermille = 0`) is rejected. Source mutants run through the interpreter: seed and
   digest-order mutants change the digest; a wrong rebuild key, a wrong work count and a wrong
   model each report the exact number of failed workload checks.
4. Allocation, RC and boxing sites on the actual ingested `LNIR0` of
   `benchmarks/workloads/AllocRcBench.lean`, before and after the driver's pipeline: per-declaration
   counts, module totals, the part reachable from the stage entry points, and a structural digest
   of every site in order. Two value-preserving boxing mutants keep the printed line and change
   the digest.
5. Executed sharing at the four `bumpTree` call sites, observed with `dbgTraceIfShared` under the
   interpreter: the same static sites run in place in the reuse stage and copy in the rebuild
   and alias stages.
6. The scalar kernel `nodeStep` and the closure bodies are whole `i64` cones that the passes change
   and FastCheck samples, so `optimize` has a benchmark candidate. A wrong replacement is refuted.
7. `runOptimizeWith` on the real ingested workload with synthetic timings: the run is benchmarked
   instead of ending in `not_benchmarked`; a slower candidate, failing samples and a digest
   mismatch are rejected with their exact reason; a synthetic win emits certificates that stock
   Lean accepts. The timings are made up, so this says nothing about speed.

Site counts are static: each site counts once regardless of how often it runs, and they include
boxed entry points and eliminators that the workload never calls. Only section 5 observes
execution, and it observes the stock interpreter, not a `lean-native` binary.
-/

namespace LeanNative.Tests.AllocRcBench

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Driver
open LeanNative.Driver.Optimize
open LeanNative.Driver.BuildExe
open LeanNative.Backend.FastCheck

/-! ## 1. Printed output contract -/

/-- Deterministic reference digest printed by `benchmarks/workloads/AllocRcBench.lean`. -/
def referenceDigest : UInt64 := 16906952894986003405

def referenceLine : String := "2082963 0 16906952894986003405\n"

def workload := "benchmarks/workloads/AllocRcBench.lean"

#guard parseBenchStdout referenceLine = (2082963, 0, referenceDigest)
-- Garbage stdout fails closed (`errorCount + 1`).
#guard (parseBenchStdout "not a digest\n").2.1 == 1

/-! ## 2. Default four-pass pipeline on allocation / RC cones -/

/-- Static instruction sites across all branches, irrespective of execution frequency.
    `shared` counts `isShared` tests and `inplace` counts `ctor_set*` writes, the two halves of a
    reset/reuse that the stock compiler already expanded. `box` counts boxed-scalar allocations and
    immediate `box` operations, `closure` counts closure allocations and `apply` counts calls
    through a closure. A boxed-scalar allocation counts under both `alloc` and `box`. -/
structure Counts where
  alloc : Nat := 0
  reuse : Nat := 0
  inc : Nat := 0
  dec : Nat := 0
  shared : Nat := 0
  inplace : Nat := 0
  box : Nat := 0
  closure : Nat := 0
  apply : Nat := 0
  deriving BEq, Repr, Lean.ToJson

instance : Add Counts where
  add a b := ⟨a.alloc + b.alloc, a.reuse + b.reuse, a.inc + b.inc, a.dec + b.dec,
    a.shared + b.shared, a.inplace + b.inplace, a.box + b.box, a.closure + b.closure,
    a.apply + b.apply⟩

/-- One allocation, RC or boxing site: its count and a description without variable names. -/
abbrev Site := Counts × String

def hasInfix (s part : String) : Bool := (s.splitOn part).length > 1

/-- A boxed scalar is a constructor with tag `0`, no object fields and one scalar field. -/
def allocSite (kind : String) (tag : Nat) (objs : List VarId) (scalars : List (VarId × ScalarTy)) :
    Site :=
  let boxed := tag == 0 && objs.isEmpty && scalars.length == 1
  let c : Counts := if kind == "reuse" then { reuse := 1 } else { alloc := 1 }
  (if boxed then c + { box := 1 } else c,
    s!"{kind} {tag} {objs.length} {scalars.map fun s => reprStr s.2}")

def opSites : PrimOp → List Site
  | .box t => [({ box := 1 }, s!"box {reprStr t}")]
  | .unbox t => [({}, s!"unbox {reprStr t}")]
  | .isShared => [({ shared := 1 }, "isShared")]
  | .fnAddr _ => [({}, "fnAddr")]
  | _ => []

/-- Runtime calls that allocate, box, write a constructor field or go through a closure. -/
def callSites (fn : String) : List Site :=
  if !fn.startsWith "lean_native_rt_" then []
  else if hasInfix fn "alloc_closure" then [({ closure := 1 }, fn)]
  else if hasInfix fn "apply_" then [({ apply := 1 }, fn)]
  else if hasInfix fn "ctor_set" then [({ inplace := 1 }, fn)]
  else if hasInfix fn "unbox" then [({}, fn)]
  else if hasInfix fn "box" then [({ box := 1 }, fn)]
  else if hasInfix fn "alloc" || hasInfix fn "reuse" || hasInfix fn "closure_set" then [({}, fn)]
  else []

mutual
def sitesAlt : Alt Code → List Site
  | .ctorAlt _ _ _ b => sites b
  | .litAlt _ b => sites b

def sitesAltList : List (Alt Code) → List Site
  | [] => []
  | a :: rest => sitesAlt a ++ sitesAltList rest

/-- Every allocation, RC and boxing site of a body in source order, over all branches. -/
def sites : Code → List Site
  | .letLit _ _ _ k => sites k
  | .letOp _ _ op _ k => opSites op ++ sites k
  | .alloc _ tag objs scalars k => allocSite "alloc" tag objs scalars :: sites k
  | .reuse _ _ tag objs scalars k => allocSite "reuse" tag objs scalars :: sites k
  | .rcInc _ n k => ({ inc := 1 }, s!"inc {n}") :: sites k
  | .rcDec _ n k => ({ dec := 1 }, s!"dec {n}") :: sites k
  | .call _ _ fn _ k => callSites fn ++ sites k
  | .cases _ alts default? =>
    sitesAltList alts ++ (match default? with | some d => sites d | none => [])
  | .jp _ _ body k => sites body ++ sites k
  | .jmp _ _ => []
  | .guard _ fast refFallback => sites fast ++ sites refFallback
  | .ret _ => []
  | .unreachable => []
end

def staticCounts (c : Code) : Counts :=
  (sites c).foldl (fun acc s => acc + s.1) {}

def rcReuseBody : Code :=
  .rcDec 1 1 (.alloc 2 0 [] [(0, .i64)] (.ret 2))

#guard staticCounts rcReuseBody == { alloc := 1, dec := 1, box := 1 }
#guard
  let c' := PerceusReuse.perceusCode [0, 1, 2] rcReuseBody
  Code.exactEq c' (.reuse 2 1 0 [] [(0, .i64)] (.ret 2)) &&
    staticCounts c' == { reuse := 1, box := 1 }

-- Without the `.obj` type fact the slot is scalar and must NOT fuse into `.reuse`.
#guard
  let cS := PerceusReuse.perceusCode [] rcReuseBody
  Code.exactEq cS rcReuseBody

-- Read-only borrow pair (`rcInc x 1; projScalar; rcDec x 1`) is cancelled by `PerceusReuse`.
def rcBorrowBody : Code :=
  .rcInc 0 1
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.rcDec 0 1 (.ret 1)))

#guard
  Code.exactEq (PerceusReuse.perceusCode [0] rcBorrowBody)
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0] (.ret 1))

-- `UnboxScalarTuple` removes an immediate `box .i32 -> unbox .i32` roundtrip.
def boxUnboxDecl : Decl := {
  name := "box_unbox_roundtrip_i32"
  params := [{ id := 0, name := "x", ty := .scalar .i32 }]
  retTy := .scalar .i32
  body :=
    .letOp 1 .obj (.box .i32) [0]
      (.letOp 2 (.scalar .i32) (.unbox .i32) [1] (.ret 2))
}

#guard (staticCounts boxUnboxDecl.body).box == 1
#guard
  Code.exactEq (UnboxScalarTuple.runDecl boxUnboxDecl).body
    (.letOp 2 (.scalar .i32) .copy [0] (.ret 2))

-- `UnboxScalarTuple` folds a non-escaping scalar tuple allocation and projection into a `copy`.
def tupleProjDecl : Decl := {
  name := "tuple_proj_non_escaping"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .alloc 1 0 [] [(0, .i64)]
      (.letOp 2 (.scalar .i64) (.projScalar 0 .i64) [1]
        (.rcDec 1 1 (.ret 2)))
}

#guard
  Code.exactEq (UnboxScalarTuple.runDecl tupleProjDecl).body
    (.letOp 2 (.scalar .i64) .copy [0] (.ret 2))

-- A `i64` cone with a straight-line arithmetic roundtrip: `WordPeephole` removes the `+ 0`, and
-- `fastCheckDeclPair` agrees.
def hotConeDecl : Decl := {
  name := "alloc_rc_cone"
  params := [
    { id := 0, name := "x", ty := .scalar .i64 },
    { id := 1, name := "k", ty := .scalar .i64 }
  ]
  retTy := .scalar .i64
  body :=
    .letLit 2 (.scalar .i64) (.word .i64 7#64)
      (.letOp 3 (.scalar .i64) (.add .i64) [0, 2]
        (.letLit 4 (.scalar .i64) (.word .i64 8#64)
          (.letOp 5 (.scalar .i64) (.mul .i64) [3, 4]
            (.letLit 6 (.scalar .i64) (.word .i64 0#64)
              (.letOp 7 (.scalar .i64) (.add .i64) [5, 6]
                (.letOp 8 (.scalar .i64) (.bxor .i64) [7, 1] (.ret 8)))))))
}

def hotConeOpt : Decl := WordPeephole.runDecl hotConeDecl

def hotConeFc : FastCheckResult String :=
  fastCheckDeclPair hotConeDecl hotConeOpt [hotConeDecl] [hotConeOpt]

#guard !Decl.exactEq hotConeDecl hotConeOpt
#guard hotConeFc.passed && hotConeFc.samplesTested > 0

/-! ## 3. Gate rejection contracts -/

/-- Synthetic boundary fixture for gate unit tests only. -/
def yesInput : BenchGateInput :=
  { runs := 11, aaPairCount := 11, abSampleCount := 11, errorCount := 0,
    workUnitsMatched := true, digestsMatched := true, abGainPermille := 60,
    aaSpreadPermille := 20 }

#guard (benchmarkGate yesInput).passed
#guard (benchmarkGate yesInput).reason == "ok"

-- A run reporting `error_count > 0` fails the gate even when the gain is large.
#guard !(benchmarkGate { yesInput with errorCount := 1 }).passed
#guard (benchmarkGate { yesInput with errorCount := 1 }).beatsControl2x == false
#guard (benchmarkGate { yesInput with errorCount := 1 }).reason == "error_count 1 != 0"
#guard ((benchmarkGate { yesInput with errorCount := 2 }).reason).startsWith "error_count"

-- A mutated workload whose digest changed fails the digest check.
#guard !(benchmarkGate { yesInput with digestsMatched := false }).passed
#guard (benchmarkGate { yesInput with digestsMatched := false }).reason == "digest mismatch"

-- A workload whose counted work changed fails the work check.
#guard !(benchmarkGate { yesInput with workUnitsMatched := false }).passed
#guard (benchmarkGate { yesInput with workUnitsMatched := false }).reason == "work_units mismatch"

-- A candidate only faster to compile but not faster to run (`abGainPermille = 0`) is rejected.
#guard !(benchmarkGate { yesInput with abGainPermille := 0, aaSpreadPermille := 0 }).passed
#guard (benchmarkGate { yesInput with abGainPermille := 0, aaSpreadPermille := 0 }).reason ==
  "ab_gain_permille = 0"

-- A small runtime win that does not clear the A/A noise floor is rejected.
#guard !(benchmarkGate { yesInput with abGainPermille := 39, aaSpreadPermille := 20 }).passed
#guard (benchmarkGate { yesInput with abGainPermille := 40, aaSpreadPermille := 20 }).passed

-- Fewer than 11 pairs is rejected regardless of the measured gain.
#guard !(benchmarkGate { yesInput with runs := 10 }).passed

/-- Run actual source through the interpreter. Returns the parsed line and stderr. -/
def runSourceWithStderr (path : System.FilePath) : IO ((UInt64 × Nat × UInt64) × String) := do
  let out ← IO.Process.output { cmd := "lean", args := #["--run", path.toString] }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"workload failed: {out.stderr} {out.stdout}"
  let parsed := parseBenchStdout out.stdout
  unless out.stdout == s!"{parsed.1} {parsed.2.1} {parsed.2.2}\n" do
    throw <| IO.userError s!"malformed output: {repr out.stdout}"
  return (parsed, out.stderr)

/-- Run actual source through the interpreter, including its own checks. -/
def runSource (path : System.FilePath) : IO (UInt64 × Nat × UInt64) := do
  return (← runSourceWithStderr path).1

/-- Apply every `(target, replacement)` to the workload source; each target must occur once. -/
def mutateSource (src : String) (edits : List (String × String)) : IO String := do
  let mut out := src
  for (target, replacement) in edits do
    unless (out.splitOn target).length == 2 do
      throw <| IO.userError s!"mutation must apply exactly once: {target}"
    out := out.replace target replacement
  return out

def withMutant {α : Type} (src : String) (edits : List (String × String))
    (act : System.FilePath → IO α) : IO α := do
  let mutant ← mutateSource src edits
  IO.FS.withTempDir fun dir => do
    let path := dir / "Mutant.lean"
    IO.FS.writeFile path mutant
    act path

/-- A source mutant with the exact `error_count` it must print and whether it must change the
    printed work and digest. -/
structure SourceMutant where
  target : String
  replacement : String
  errors : Nat
  workChanges : Bool
  digestChanges : Bool

def sourceMutants : List SourceMutant := [
  -- Digest order and seed (final digest check only).
  ⟨"mixN (mixN a b) c", "mixN (mixN b a) c", 1, false, true⟩,
  ⟨"stageFlag flagIters 1 0", "stageFlag flagIters 2 0", 1, false, true⟩,
  -- Rebuild with another key: reuse/rebuild agreement, the rebuild model and the final digest.
  ⟨"let t' := bumpTree r.toUInt64 t\n    let kept",
   "let t' := bumpTree (r.toUInt64 + 1) t\n    let kept", 3, false, true⟩,
  -- Miscounted tree work: only the work check, digest unchanged.
  ⟨"countTree r (countTree l n + 1)", "countTree r (countTree l n + 2)", 1, true, false⟩,
  -- Wrong model: both tree models, the alias model and the list model, digest unchanged.
  ⟨"iterStep n off (nodeStep v (off + n.toUInt64))",
   "iterStep n off (nodeStep v (off + n.toUInt64 + 1))", 4, false, false⟩]

run_cmd do
  let ref ← runSource workload
  unless ref == parseBenchStdout referenceLine do
    throwError "unexpected workload output {repr ref}"
  let src ← IO.FS.readFile workload
  for m in sourceMutants do
    let result ← withMutant src [(m.target, m.replacement)] runSource
    let gate := benchmarkGate { yesInput with
      workUnitsMatched := ref.1 == result.1,
      digestsMatched := ref.2.2 == result.2.2, errorCount := result.2.1 }
    unless result.2.1 == m.errors && (result.1 != ref.1) == m.workChanges &&
        (result.2.2 != ref.2.2) == m.digestChanges && !gate.passed &&
        gate.reason == s!"error_count {m.errors} != 0" do
      throwError "mutating {m.target} must print error_count {m.errors} and fail the gate, got {
        repr result} ({gate.reason})"

/-! ## 4. Static LNIR0 sites on the workload -/

def fnv1a (h : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl (fun acc b => (acc ^^^ b.toUInt64) * 0x100000001B3) h

/-- Structural digest of every allocation, RC and boxing site of every declaration, in source
    order within a declaration and in name order across declarations. Variable names and scalar
    code are not hashed, so only a change to a site or to the set of declarations moves it. -/
def siteDigest (m : LNIR0.Module) : UInt64 :=
  let decls := m.decls.toArray.qsort (fun a b => a.name < b.name)
  decls.foldl (init := 0xCBF29CE484222325) fun h d =>
    (sites d.body).foldl (fun h s => fnv1a h (s.2 ++ ";")) (fnv1a h (d.name ++ ":"))

def moduleCounts (decls : List Decl) : Counts :=
  decls.foldl (fun acc d => acc + staticCounts d.body) {}

def fnAddrsOp : PrimOp → List String
  | .fnAddr s => [s]
  | _ => []

mutual
def fnAddrsAlt : Alt Code → List String
  | .ctorAlt _ _ _ b => fnAddrs b
  | .litAlt _ b => fnAddrs b

def fnAddrsAltList : List (Alt Code) → List String
  | [] => []
  | a :: rest => fnAddrsAlt a ++ fnAddrsAltList rest

/-- Functions whose address a body takes (closure code pointers). -/
def fnAddrs : Code → List String
  | .letOp _ _ op _ k => fnAddrsOp op ++ fnAddrs k
  | .letLit _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => fnAddrs k
  | .cases _ alts default? =>
    fnAddrsAltList alts ++ (match default? with | some d => fnAddrs d | none => [])
  | .jp _ _ body k => fnAddrs body ++ fnAddrs k
  | .guard _ fast refFallback => fnAddrs fast ++ fnAddrs refFallback
  | .jmp _ _ | .ret _ | .unreachable => []
end

/-- Entry points of the workload. `main` reaches the stages and models through closed-term
    initializers, which stay in the stock C and are not part of the ingested module, so they are
    listed here instead of being found from `_lean_main`. -/
def stageRoots : List String :=
  ["_lean_main", "l_stageFlag", "l_stagePair", "l_stageCell", "l_stageReuse", "l_stageRebuild",
   "l_stageFanout", "l_stageClosure", "l_modelSum", "l_modelFanout", "l_modelList"]

/-- Declarations reachable from `roots` through direct calls and closure code pointers. Reachable
    is still static: it bounds what can run, it does not say what ran. -/
def reachable (m : LNIR0.Module) (roots : List String) : List Decl := Id.run do
  let mut seen : List String := roots
  let mut todo : List String := roots
  for _ in [0:m.decls.length + 1] do
    let mut next : List String := []
    for n in todo do
      if let some d := m.findDecl? n then
        for c in d.body.callees ++ fnAddrs d.body do
          if !seen.contains c && (m.findDecl? c).isSome then
            seen := c :: seen
            next := c :: next
    todo := next
  return m.decls.filter fun d => seen.contains d.name

/-- The only declaration left to the stock backend: the generated `Tree.ctorIdx` implementation. -/
def expectedFallbacks : List (String × String) :=
  [("l_Tree_ctorIdx___impl", "unsafe declaration excluded by policy")]

/-- Ingested module and the module the `optimize` driver benchmarks (DAG proposals, then the four
    default passes). -/
def ingestWorkload (path : String) : IO (LNIR0.Module × LNIR0.Module) := do
  let (raw, fbs) ← withElaboratedFile path `Main do
    LCNFIngest.ingestLocalImpureModule path ""
  unless fbs == expectedFallbacks do
    throw <| IO.userError s!"unexpected ingestion fallbacks for {path}: {repr fbs}"
  return (raw, optimizeModuleCore (proposeDagModule DagLand.produce [] raw))

def declCounts (mods : LNIR0.Module × LNIR0.Module) (name : String) : IO (Counts × Counts) := do
  let some d := mods.1.findDecl? name | throw <| IO.userError s!"missing input {name}"
  let some o := mods.2.findDecl? name | throw <| IO.userError s!"missing output {name}"
  return (staticCounts d.body, staticCounts o.body)

/-- Everything section 4 pins about one module pair. -/
structure SiteSummary where
  rawDigest : UInt64
  optDigest : UInt64
  rawAll : Counts
  optAll : Counts
  rawReachable : Counts
  optReachable : Counts
  deriving BEq, Repr

def summarize (mods : LNIR0.Module × LNIR0.Module) : SiteSummary :=
  { rawDigest := siteDigest mods.1, optDigest := siteDigest mods.2,
    rawAll := moduleCounts mods.1.decls, optAll := moduleCounts mods.2.decls,
    rawReachable := moduleCounts (reachable mods.1 stageRoots),
    optReachable := moduleCounts (reachable mods.2 stageRoots) }

/-- Pinned site summary of the workload under Lean 4.36.0 and the default pipeline. -/
def referenceSummary : SiteSummary :=
  { rawDigest := 10096595348922031113
    optDigest := 9382036534015852017
    rawAll := { alloc := 53, inc := 28, dec := 122, shared := 3, inplace := 33, box := 37,
                closure := 2, apply := 4 }
    optAll := { alloc := 63, reuse := 15, inc := 45, dec := 124, shared := 3, inplace := 45,
                box := 54, closure := 2, apply := 15 }
    rawReachable := { alloc := 33, inc := 26, dec := 63, shared := 3, inplace := 33, box := 17,
                      closure := 2, apply := 3 }
    optReachable := { alloc := 32, reuse := 1, inc := 26, dec := 62, shared := 3, inplace := 33,
                      box := 17, closure := 2, apply := 3 } }

-- Only count allocations here so an unrelated RC change cannot reject the mutant.
private def withinCellBudget (sites : Counts × Counts) : Bool :=
  sites.1.alloc == 0 && sites.2.alloc ≤ 1

/-- Value-preserving boxing mutants: `(v, 0)` passed to the noinline `sumPair` boxes `v` and
    returns `v + 0`. Each names the declaration that gains allocation sites. -/
def boxingMutants : List (String × String × String) := [
  ("(sumCell c)", "(sumPair (sumCell c, 0))", "l_stageCell"),
  ("(nodeStep v k) (bumpTree k r)", "(sumPair (nodeStep v k, 0)) (bumpTree k r)", "l_bumpTree")]

/-- Section 4 on the ingested pair `mods`. -/
def checkSites (mods : LNIR0.Module × LNIR0.Module) : IO Unit := do
  let fail {α : Type} (msg : String) : IO α := throw <| IO.userError msg
  let summary := summarize mods
  for root in stageRoots do
    unless (mods.1.findDecl? root).isSome do fail s!"missing stage entry point {root}"
  unless summary == referenceSummary do
    fail s!"allocation/RC site summary changed: {repr summary}"
  let check (name : String) (before after : Counts) : IO Unit := do
    let observed ← declCounts mods name
    unless observed == (before, after) do
      fail s!"unexpected allocation/RC counts for {name}: {repr observed}"
  -- Reuse occurs in boxed entry points, not necessarily on the direct call path.
  for kind in ["Flag", "Pair", "Cell"] do
    check s!"l_sum{kind}___boxed" { alloc := 1, dec := 1, box := 1 } { reuse := 1, box := 1 }
  -- Inlining moves constructor sites into the loop bodies. Flag has two branches.
  for (kind, sites) in [("Flag", 2), ("Pair", 3), ("Cell", 1)] do
    let observed ← declCounts mods s!"l_stage{kind}"
    unless observed.1.alloc == 0 && observed.1.dec == 3 && observed.2.alloc == sites &&
        observed.2.dec == 3 do
      fail s!"unexpected allocation/RC counts for l_stage{kind}: {repr observed}"
  -- All four `bumpTree` call sites run this one body: one `isShared` test, one allocation for
  -- the shared case and three in-place field writes for the unique case.
  let bump ← declCounts mods "l_bumpTree"
  unless bump.2 == { alloc := 1, inc := 2, dec := 1, shared := 1, inplace := 3 } do
    fail s!"unexpected l_bumpTree sites: {repr bump}"

  let src ← IO.FS.readFile workload
  let original ← declCounts mods "l_stageCell"
  unless withinCellBudget original do fail s!"original exceeds Cell budget: {repr original}"
  for (target, replacement, decl) in boxingMutants do
    let (result, mutantMods) ← withMutant src [(target, replacement)] fun path => do
      return (← runSource path, ← ingestWorkload path.toString)
    unless result == parseBenchStdout referenceLine do
      fail s!"boxing {target} changed workload output: {repr result}"
    let mutant := summarize mutantMods
    unless mutant.rawDigest != summary.rawDigest && mutant.optDigest != summary.optDigest do
      fail s!"boxing {target} kept the site digest: {repr mutant}"
    unless mutant.rawAll.alloc > summary.rawAll.alloc &&
        mutant.optAll.alloc > summary.optAll.alloc && mutant.rawAll.box > summary.rawAll.box &&
        mutant.optAll.box > summary.optAll.box &&
        mutant.optReachable.box > summary.optReachable.box do
      fail s!"boxing {target} added no allocation or boxing site: {repr mutant}"
    let before ← declCounts mods decl
    let after ← declCounts mutantMods decl
    unless after.1.alloc > before.1.alloc && after.2.alloc > before.2.alloc do
      fail s!"expected extra allocations in {decl}: {repr before} vs {repr after}"
    if decl == "l_stageCell" then
      unless !withinCellBudget after do fail s!"boxed Cell loop within budget: {repr after}"

/-! ## 5. Executed sharing at the `bumpTree` call sites -/

/-- Wraps the tree argument of each `bumpTree` call site in `dbgTraceIfShared`, which reports on
    stderr when the tree it is given has more than one reference. -/
def sharingProbe : List (String × String) := [
  ("let t' := bumpTree r.toUInt64 t\n    let s := sumTree t' 0\n    reuseLoop",
   "let t' := bumpTree r.toUInt64 (dbgTraceIfShared \"site-reuse\" t)\n" ++
     "    let s := sumTree t' 0\n    reuseLoop"),
  ("let t' := bumpTree r.toUInt64 t\n    let kept",
   "let t' := bumpTree r.toUInt64 (dbgTraceIfShared \"site-rebuild\" t)\n    let kept"),
  ("let t' := bumpTree k t\n", "let t' := bumpTree k (dbgTraceIfShared \"site-alias\" t)\n"),
  ("bumpTree width.toUInt64 base",
   "bumpTree width.toUInt64 (dbgTraceIfShared \"site-own\" base)")]

run_cmd do
  let src ← IO.FS.readFile workload
  let (result, stderr) ← withMutant src sharingProbe runSourceWithStderr
  unless result == parseBenchStdout referenceLine do
    throwError "sharing probe changed workload output: {repr result}"
  let shared (site : String) : Nat :=
    ((stderr.splitOn "\n").filter fun line => hasInfix line site).length
  -- 150 reuse rounds and the final alias-free update never see a shared tree. Every one of the
  -- 150 rebuild rounds and 2000 aliases does.
  let observed := ["site-reuse", "site-rebuild", "site-alias", "site-own"].map shared
  unless observed == [0, 150, 2000, 0] do
    throwError "unexpected shared-tree counts at the bumpTree call sites: {observed}"

/-! ## 6. FastCheck eligibility of the scalar kernel -/

/-- Section 6 on the ingested pair `(raw, opt)`. -/
def checkKernel (mods : LNIR0.Module × LNIR0.Module) : IO Unit := do
  let fail {α : Type} (msg : String) : IO α := throw <| IO.userError msg
  let (raw, opt) := mods
  let candidates := raw.decls.filterMap fun dRef =>
    match opt.findDecl? dRef.name with
    | some dOpt =>
      if coneCertEligible dRef dOpt (fastCheckDeclPair dRef dOpt raw.decls opt.decls) then
        some dRef.name
      else none
    | none => none
  -- The kernel, the list seed and the two closure bodies that capture the round key.
  unless candidates.toArray.qsort (· < ·) ==
      #["l_closureLoop___lam__1", "l_closureLoop___lam__2", "l_elemAt", "l_nodeStep"] do
    fail s!"unexpected FastCheck candidates: {candidates}"
  let some kernel := raw.findDecl? "l_nodeStep" | fail "missing l_nodeStep"
  let some kernelOpt := opt.findDecl? "l_nodeStep" | fail "missing optimized l_nodeStep"
  let fc := fastCheckDeclPair kernel kernelOpt raw.decls opt.decls
  unless wholeSampledDecl raw.decls kernel && !Decl.exactEq kernel kernelOpt && fc.passed &&
      fc.samplesTested ≥ 256 do
    fail s!"l_nodeStep is not a sampled, changed scalar cone: {repr fc}"
  -- The kernel's two `mixN` calls are inlined, so the optimized cone calls nothing.
  unless kernel.body.callees == ["l_mixN", "l_mixN"] && kernelOpt.body.callees.isEmpty do
    fail s!"l_nodeStep was not inlined: {kernelOpt.body.callees}"
  -- `mixN` itself has the same signature and is not `nodeStep`: FastCheck refutes it.
  let some mix := raw.findDecl? "l_mixN" | fail "missing l_mixN"
  let wrong := fastCheckDeclPair kernel { mix with name := kernel.name } raw.decls raw.decls
  unless !wrong.passed && wrong.counterexample?.isSome do
    fail s!"FastCheck accepted mixN as nodeStep: {repr wrong}"

/-! ## 7. Driver gate on the real workload with synthetic timings -/

/-- `runOptimizeWith` on the ingested workload `raw`. The benchmark is replaced by `runs`
    synthetic samples with a 1 ms reference, so this checks eligibility and gating, never speed. -/
def driverWith (raw : LNIR0.Module) (outDir : System.FilePath) (optNs sampleErrors : Nat)
    (digestOpt : UInt64) : IO OptimizeRunReceipt :=
  runOptimizeWith workload outDir 11 (pure (raw, expectedFallbacks, ""))
    (fun _ _ _ runs => pure (
      (List.range runs).map (fun _ => (1000000, 1000000)), 0,
      (List.range runs).map fun r =>
        { round := r, refNs := 1000000, optNs := optNs, workUnitsRef := 2082963,
          workUnitsOpt := 2082963, digestRef := referenceDigest, digestOpt := digestOpt,
          errorCount := sampleErrors }))

/-- Section 7 on the ingested module `raw`. -/
def checkDriver (raw : LNIR0.Module) : IO Unit := do
  let fail {α : Type} (msg : String) : IO α := throw <| IO.userError msg
  let rejected (r : OptimizeRunReceipt) (reason : String) : Bool :=
    !r.gatePassed && r.gateReason == reason && r.certCandidateCount == 4 &&
      r.certifiedConeCount == 0 && !r.certsEmitted
  let (slower, failing, other, win) ← IO.FS.withTempDir fun dir => do
    -- A candidate whose runtime is worse is rejected whatever its compile time.
    let slower ← driverWith raw (dir / "slower") 1100000 0 referenceDigest
    -- One failed workload check in every A/B sample.
    let failing ← driverWith raw (dir / "failing") 900000 1 referenceDigest
    -- A faster candidate that prints another digest.
    let other ← driverWith raw (dir / "other") 900000 0 (referenceDigest + 1)
    -- A clean 10 % win: the four candidate cones are certified.
    let win ← driverWith raw (dir / "win") 900000 0 referenceDigest
    return (slower, failing, other, win)
  unless rejected slower "ab_gain_permille = 0" do
    fail s!"slower candidate not rejected: {slower.gateReason}"
  unless rejected failing "error_count 11 != 0" && failing.errorCount == 11 do
    fail s!"failing samples not rejected: {failing.gateReason}"
  unless rejected other "error_count 1 != 0" && !other.digestsMatched do
    fail s!"digest mismatch not rejected: {other.gateReason}"
  unless win.gatePassed && win.gateReason == "ok" && win.certCandidateCount == 4 &&
      win.certifiedConeCount == 4 && win.certsEmitted && win.errorCount == 0 do
    fail s!"synthetic win not certified: {win.gateReason} {win.certifiedConeCount}"

-- Sections 4, 6 and 7 share one ingestion of the workload.
run_cmd do
  let mods ← ingestWorkload workload
  checkSites mods
  checkKernel mods
  checkDriver mods.1

end LeanNative.Tests.AllocRcBench
