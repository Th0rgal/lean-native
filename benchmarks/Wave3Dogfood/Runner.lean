/-!
# Wave 3 dogfood benchmark runner (`benchmarks/Wave3Dogfood/Runner.lean`)

For each target `T ∈ {Xxh64Slice, JsonTape, SdfLayout}`:

1. `ref`: `T.lean` with its `@[csimp]` attributes removed (the stock compiler keeps the reference
   kernel); `opt`: `T.lean` unchanged (the compiler substitutes the certified kernel).
2. Both are compiled with identical flags: `lean T.lean -c T.c` then
   `leanc -O3 -mbranches-within-32B-boundaries T.c -o T`.
3. The `lean-native optimize` protocol (`LeanNative/Driver/Optimize.lean`): 1 warmup pair,
   `N = 11` A/A pairs (`ref`, `ref`), `N = 11` alternating A/B pairs; medians via `medianNat`;
   `aa_spread_permille`, `ab_gain_permille`, and `benchmarkGate`.

Run from the repository root (`lean`, `leanc` on `PATH`):

    lean --run benchmarks/Wave3Dogfood/Runner.lean [workDir] [runs]

It prints one JSON receipt per target and exits non-zero unless every target passes the gate.
-/

namespace Wave3Dogfood.Runner

def targets : List String := ["Xxh64Slice", "JsonTape", "SdfLayout"]

/-- What each side of the A/B runs: `(target, ref kernel, opt kernel)`. -/
def kernels : List (String × String × String) :=
  [("Xxh64Slice", "xxh64Slice (verbatim shipped LeanSys.Hash.xxh64Slice)", "xxh64SliceFast"),
   ("JsonTape", "indexJsonObjectRef (shipped indexJsonObject over the byte-wise quote scan)",
    "indexJsonObjectOpt"),
   ("SdfLayout", "sdfRoundedRect16Ref (verbatim shipped LeanUI.Vulkan.sdfRoundedRect16)",
    "sdfRoundedRect16Opt")]

def kernelLabels (target : String) : String × String :=
  match kernels.find? (·.1 == target) with
  | some (_, r, o) => (r, o)
  | none => ("", "")

def leancFlags : Array String := #["-O3", "-mbranches-within-32B-boundaries"]

def medianNat (xs : List Nat) : Nat :=
  match (xs.toArray.qsort (· < ·)).toList.drop (xs.length / 2) with
  | x :: _ => x
  | [] => 0

def absDiffNat (a b : Nat) : Nat := if a ≥ b then a - b else b - a

/-- Parse `"<work_units> <error_count> <digest>"`, failing closed on malformed output. -/
def parseBenchStdout (stdout : String) : Nat × Nat × Nat :=
  match (stdout.trimAscii.toString.splitOn " ").filter (· != "") with
  | [w, e, d] =>
    match w.toNat?, e.toNat?, d.toNat? with
    | some w, some e, some d => (w, e, d)
    | _, _, _ => (0, 1, 0)
  | _ => (0, 1, 0)

def run (cmd : String) (args : Array String) (cwd : Option String := none) : IO Unit := do
  let out ← IO.Process.output { cmd := cmd, args := args, cwd := cwd.map System.FilePath.mk }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} {args}: exit {out.exitCode}\n{out.stderr}"

/-- Time one execution, returning `(elapsedNs, workUnits, errorCount, digest)`. -/
def timed (bin : String) : IO (Nat × Nat × Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let out ← IO.Process.output { cmd := bin, args := #[] }
  let t1 ← IO.monoNanosNow
  let (w, e, d) := parseBenchStdout out.stdout
  return (t1 - t0, w, if out.exitCode == 0 then e else e + 1, d)

def stripCsimp (src : String) : String :=
  "\n".intercalate ((src.splitOn "\n").map fun l =>
    if l.startsWith "@[csimp] theorem" then (l.drop 9).toString else l)

/-- Build `ref` and `opt` executables for `target` under `work`. -/
def build (srcDir work target : String) : IO (String × String) := do
  let src ← IO.FS.readFile s!"{srcDir}/{target}.lean"
  for (v, body) in [("Ref", stripCsimp src), ("Opt", src)] do
    IO.FS.writeFile s!"{work}/{target}{v}.lean" body
    run "lean" #[s!"{target}{v}.lean", "-c", s!"{target}{v}.c"] work
    run "leanc" (leancFlags ++ #[s!"{target}{v}.c", "-o", s!"{target}{v}"]) work
  return (s!"{work}/{target}Ref", s!"{work}/{target}Opt")

structure Receipt where
  target : String
  aa1 : Nat
  aa2 : Nat
  aaSpread : Nat
  abRef : Nat
  abOpt : Nat
  abGain : Nat
  workUnits : Nat
  digest : Nat
  errors : Nat
  wuMatched : Bool
  digMatched : Bool
  passed : Bool

def Receipt.json (r : Receipt) (runs : Nat) : String :=
  let (refK, optK) := kernelLabels r.target
  s!"\{\"target\":\"{r.target}\",\"ref_kernel\":\"{refK}\",\"opt_kernel\":\"{optK}\"," ++
  s!"\"runs\":{runs},\"aa_pairs\":{runs},\"ab_samples\":{runs}," ++
  s!"\"aa_ref1_median_ns\":{r.aa1},\"aa_ref2_median_ns\":{r.aa2}," ++
  s!"\"aa_spread_permille\":{r.aaSpread},\"ab_ref_median_ns\":{r.abRef}," ++
  s!"\"ab_opt_median_ns\":{r.abOpt},\"ab_gain_permille\":{r.abGain}," ++
  s!"\"work_units\":{r.workUnits},\"digest\":{r.digest},\"error_count\":{r.errors}," ++
  s!"\"work_units_matched\":{r.wuMatched},\"digests_matched\":{r.digMatched}," ++
  s!"\"gate_passed\":{r.passed}}"

/-- 1 warmup pair, `runs` A/A pairs, `runs` alternating A/B pairs, then `benchmarkGate`. -/
def bench (target refBin optBin : String) (runs : Nat) : IO Receipt := do
  let _ ← timed refBin
  let _ ← timed optBin
  let mut aa : List (Nat × Nat) := []
  let mut errs := 0
  let mut obs : List (Nat × Nat) := []
  for _ in [0:runs] do
    let (a1, w1, e1, d1) ← timed refBin
    let (a2, w2, e2, d2) ← timed refBin
    errs := errs + e1 + e2 + (if w1 == w2 && d1 == d2 then 0 else 1)
    aa := aa ++ [(a1, a2)]
    obs := obs ++ [(w1, d1), (w2, d2)]
  let mut ab : List (Nat × Nat) := []
  for r in [0:runs] do
    let ((tR, wR, eR, dR), (tO, wO, eO, dO)) ←
      if r % 2 == 0 then do
        let x ← timed refBin
        let y ← timed optBin
        pure (x, y)
      else do
        let y ← timed optBin
        let x ← timed refBin
        pure (x, y)
    errs := errs + eR + eO
    ab := ab ++ [(tR, tO)]
    obs := obs ++ [(wR, dR), (wO, dO)]
  let (w0, d0) := obs.headD (0, 0)
  let wuMatched := obs.all (·.1 == w0)
  let digMatched := obs.all (·.2 == d0)
  let aa1 := medianNat (aa.map Prod.fst)
  let aa2 := medianNat (aa.map Prod.snd)
  let aaSpread := absDiffNat aa1 aa2 * 1000 / max 1 (min aa1 aa2)
  let abRef := medianNat (ab.map Prod.fst)
  let abOpt := medianNat (ab.map Prod.snd)
  let abGain := if abRef > abOpt then (abRef - abOpt) * 1000 / max 1 abRef else 0
  let passed := runs ≥ 11 && aa.length ≥ 11 && ab.length ≥ 11 && errs == 0 &&
    wuMatched && digMatched && abGain > 0 && abGain ≥ 2 * aaSpread
  return { target, aa1, aa2, aaSpread, abRef, abOpt, abGain, workUnits := w0, digest := d0,
           errors := errs, wuMatched, digMatched, passed }

end Wave3Dogfood.Runner

open Wave3Dogfood.Runner in
def main (args : List String) : IO UInt32 := do
  let work := args.headD "/tmp/wave3-dogfood"
  let runs := ((args.drop 1).headD "11").toNat?.getD 11
  IO.FS.createDirAll work
  let srcDir ← IO.FS.realPath "benchmarks/Wave3Dogfood"
  let mut ok := true
  let mut lines : List String := []
  for t in targets do
    let (refBin, optBin) ← build srcDir.toString work t
    let r ← bench t refBin optBin runs
    IO.println (r.json runs)
    lines := lines ++ [r.json runs]
    ok := ok && r.passed
  IO.FS.writeFile s!"{work}/receipts.jsonl" ("\n".intercalate lines ++ "\n")
  return if ok then 0 else 1
