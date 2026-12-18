/-!
# Wave 3 dogfood benchmark runner (`benchmarks/Wave3Dogfood/Runner.lean`)

For each target `T ∈ {Xxh64Slice, JsonTape, SdfLayout}`:

1. `ref`: `T.lean` with its `@[csimp]` attributes removed (the stock compiler keeps the reference
   kernel); `opt`: `T.lean` unchanged (the compiler substitutes the certified kernel).
2. Both are compiled with identical flags: `lean T.lean -c T.c` then
   `leanc -O3 -mbranches-within-32B-boundaries T.c -o T`. Compile times and binary sizes are
   recorded separately from the runtime measurement.
3. The `lean-native optimize` protocol (`LeanNative/Driver/Optimize.lean`): 1 warmup pair,
   `N = 11` A/A pairs (`ref`, `ref`), `N = 11` alternating A/B pairs; medians via `medianNat`;
   `aa_spread_permille`, `ab_gain_permille`, and `benchmarkGate`.
4. Peak resident memory of one extra execution of each binary, outside the timed runs, measured
   by GNU `time` (`/usr/bin/time -f %M -o <file>`); `null` when that measurement is unavailable.

Run from the repository root (`lean`, `leanc` on `PATH`):

    lean --run benchmarks/Wave3Dogfood/Runner.lean [workDir] [runs] [baseCommit]

It prints one JSON receipt per target, writes `<workDir>/receipts.jsonl` (one line per target) and
`<workDir>/receipts.json` (the full document recorded as `benchmarks/Wave3Dogfood/receipts.json`),
and exits non-zero unless every target passes the gate. `baseCommit` defaults to `git rev-parse
HEAD`; the receipt records whether the three kernel sources are byte-identical to that commit.
`baseCommit` is the frozen baseline of the measured kernels (`ReceiptGate.taskHead`), not the head
of the branch the runner is started from. The receipt names no earlier receipt: earlier ones are
kept in git history only.

`lean --run benchmarks/Wave3Dogfood/Runner.lean --peak-rss <time> <cmd> [args...]` runs only the
memory probe `peakRssKb` on `<cmd>` with `<time>` as the GNU `time` binary and prints the result
(KiB, or `null`); it builds and measures nothing.

The recorded document is re-checked at build time by `Wave3Dogfood.ReceiptGate`
(`lake build Wave3Dogfood`), which recomputes the medians from the raw samples and applies the
real `benchmarkGate`.
-/

namespace Wave3Dogfood.Runner

/-- One dogfood target: file stem, theorem namespace, provenance and kernel labels. -/
structure Target where
  name : String
  ns : String
  kernel : String
  upstream : String
  refKernel : String
  optKernel : String
  plain : List String

def targetTable : List Target :=
  [{ name := "Xxh64Slice", ns := "Wave3Dogfood.Xxh64"
     kernel := "LeanSys.Hash.xxh64Slice"
     upstream := "Th0rgal/lean-sys@661b5c7097b1cab7c5683a7329e7e49c6e886dc2 LeanSys/Hash.lean:51-82 (mixWords, xxh64Slice), LeanSys/Spec.lean:568 (mix64Word)"
     refKernel := "xxh64Slice (verbatim shipped LeanSys.Hash.xxh64Slice)"
     optKernel := "xxh64SliceFast"
     plain := ["mixBlocksU_eq", "mixWordsFast_eq", "readWord64U_eq", "xxh64Slice_eq_fast",
               "xxh64SliceRef_eq_shipped"] },
   { name := "JsonTape", ns := "Wave3Dogfood.Json"
     kernel := "LeanSys.Codec.JsonTape.indexJsonObject parameterized over the quoted-string scanner (indexJsonObjectWith) + scanQuotedString"
     upstream := "Th0rgal/lean-sys@661b5c7097b1cab7c5683a7329e7e49c6e886dc2 LeanSys/Codec.lean:63-190, LeanSys/Wave3.lean:562-1257"
     refKernel := "indexJsonObjectRef (shipped indexJsonObject over the byte-wise quote scan)"
     optKernel := "indexJsonObjectOpt"
     plain := [] },
   { name := "SdfLayout", ns := "Wave3Dogfood.Sdf"
     kernel := "LeanUI.Vulkan.sdfRoundedRect16"
     upstream := "Th0rgal/lean-ui@f86c2c485d174fb69772fc7d06fc739d33449954 lean/LeanUI/Vulkan.lean:220-330, lean/LeanUI/Defs.lean:16"
     refKernel := "sdfRoundedRect16Ref (verbatim shipped LeanUI.Vulkan.sdfRoundedRect16)"
     optKernel := "sdfRoundedRect16Opt"
     plain := ["isqrt_mul_self", "outLenFast_eq"] }]

def targets : List String := targetTable.map (·.name)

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

/-- Run a build step and return its wall-clock time in milliseconds. -/
def runMs (cmd : String) (args : Array String) (cwd : String) : IO Nat := do
  let t0 ← IO.monoNanosNow
  run cmd args (some cwd)
  let t1 ← IO.monoNanosNow
  return (t1 - t0) / 1000000

/-- First line of a tool's stdout, or `""` when the tool is missing or fails. -/
def probe (cmd : String) (args : Array String) : IO String := do
  try
    let out ← IO.Process.output { cmd := cmd, args := args }
    if out.exitCode != 0 then return ""
    return ((out.stdout.splitOn "\n").headD "").trimAscii.toString
  catch _ => return ""

/-- Time one execution, returning `(elapsedNs, workUnits, errorCount, digest)`. -/
def timed (bin : String) : IO (Nat × Nat × Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let out ← IO.Process.output { cmd := bin, args := #[] }
  let t1 ← IO.monoNanosNow
  let (w, e, d) := parseBenchStdout out.stdout
  return (t1 - t0, w, if out.exitCode == 0 then e else e + 1, d)

/-- GNU `time`, by absolute path: the shell keyword `time` has no `-f`. -/
def gnuTime : String := "/usr/bin/time"

/-- Parse the report file of `time -f %M -o <file>`: exactly one line holding a positive decimal
number. GNU `time` adds a `Command exited with non-zero status` or `Command terminated by signal`
line when the command fails, and prints `0` where the kernel reports no resident set size. -/
def parsePeakRss (report : String) : Option Nat :=
  match (report.splitOn "\n").filter (· != "") with
  | [l] =>
    match l.toNat? with
    | some n => if n > 0 then some n else none
    | none => none
  | _ => none

/-- Peak resident set size (KiB) of one execution of `bin`, as GNU `time` reads it from the
`rusage` of the command it waited for (`%M`). `time` forks and executes the command from its own
small image, so the value is not raised to the resident size of a larger launcher. The report goes
to a temporary file (`-o`), apart from the command's stdout and stderr, which are discarded.
`none` when `time` is missing, cannot run the command, exits non-zero (it exits with the command's
status) or leaves anything but one positive number: memory is reported, never gated. -/
def peakRssKb (bin : String) (args : Array String := #[]) (time : String := gnuTime) :
    IO (Option Nat) := do
  try
    let (_, report) ← IO.FS.createTempFile
    try
      let out ← IO.Process.output
        { cmd := time, args := #["-f", "%M", "-o", report.toString, "--", bin] ++ args }
      if out.exitCode != 0 then return none
      return parsePeakRss (← IO.FS.readFile report)
    finally
      IO.FS.removeFile report
  catch _ => return none

def stripCsimp (src : String) : String :=
  "\n".intercalate ((src.splitOn "\n").map fun l =>
    if l.startsWith "@[csimp] theorem" then (l.drop 9).toString else l)

/-- Fully qualified names of the `@[csimp]` theorems of a target, in source order. -/
def csimpNames (ns src : String) : List String :=
  (src.splitOn "\n").filterMap fun l =>
    if l.startsWith "@[csimp] theorem " then
      (((l.drop 17).toString.splitOn " ").head?).map fun n => s!"{ns}.{n}"
    else none

/-- Compile statistics of one variant. -/
structure Built where
  bin : String
  leanMs : Nat
  leancMs : Nat
  bytes : Nat

/-- Build one variant of `target` under `work`. -/
def buildOne (work stem body : String) : IO Built := do
  IO.FS.writeFile s!"{work}/{stem}.lean" body
  let leanMs ← runMs "lean" #[s!"{stem}.lean", "-c", s!"{stem}.c"] work
  let leancMs ← runMs "leanc" (leancFlags ++ #[s!"{stem}.c", "-o", stem]) work
  let md ← System.FilePath.metadata s!"{work}/{stem}"
  return { bin := s!"{work}/{stem}", leanMs, leancMs, bytes := md.byteSize.toNat }

/-- Minimal JSON document, rendered by `J.render`. -/
inductive J where
  | num (n : Nat)
  | str (s : String)
  | bool (b : Bool)
  | null
  | arr (xs : List J)
  | obj (kvs : List (String × J))

def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n" else acc.push c) ""

def optNum : Option Nat → J
  | some n => .num n
  | none => .null

mutual
/-- Arrays of numbers (and arrays of such arrays) stay on one line. -/
def J.numeric : J → Bool
  | .num _ => true
  | .arr xs => J.allNumeric xs
  | _ => false

/-- `xs.all J.numeric`, by structural recursion on the list. -/
def J.allNumeric : List J → Bool
  | [] => true
  | x :: xs => x.numeric && J.allNumeric xs
end

mutual
/-- Render with two-space indentation when `pretty`, on one line otherwise. -/
def J.render (pretty : Bool) (depth : Nat := 0) : J → String
  | .num n => toString n
  | .str s => "\"" ++ jsonEscape s ++ "\""
  | .bool b => toString b
  | .null => "null"
  | .arr xs =>
    if !pretty || J.allNumeric xs then
      "[" ++ (if pretty then ", " else ",").intercalate (J.renderAll false depth xs) ++ "]"
    else
      let pad := "".pushn ' ' (2 * (depth + 1))
      "[\n" ++ ",\n".intercalate ((J.renderAll pretty (depth + 1) xs).map fun x => pad ++ x) ++
        "\n" ++ "".pushn ' ' (2 * depth) ++ "]"
  | .obj kvs =>
    if !pretty then
      "{" ++ ",".intercalate ((J.renderFields false depth kvs).map fun (k, v) =>
        s!"\"{jsonEscape k}\":{v}") ++ "}"
    else
      let pad := "".pushn ' ' (2 * (depth + 1))
      "{\n" ++ ",\n".intercalate ((J.renderFields pretty (depth + 1) kvs).map fun (k, v) =>
        pad ++ s!"\"{jsonEscape k}\": {v}") ++
        "\n" ++ "".pushn ' ' (2 * depth) ++ "}"

/-- `xs.map (J.render pretty depth)`, by structural recursion on the list. -/
def J.renderAll (pretty : Bool) (depth : Nat) : List J → List String
  | [] => []
  | x :: xs => x.render pretty depth :: J.renderAll pretty depth xs

/-- Each field with its value rendered, by structural recursion on the list. -/
def J.renderFields (pretty : Bool) (depth : Nat) : List (String × J) → List (String × String)
  | [] => []
  | (k, v) :: kvs => (k, v.render pretty depth) :: J.renderFields pretty depth kvs
end

/-- 1 warmup pair, `runs` A/A pairs, `runs` alternating A/B pairs, then `benchmarkGate`. Returns
the receipt fields of the measurement (raw samples included) and whether the gate passed. -/
def bench (refBin optBin : String) (runs : Nat) : IO (List (String × J) × Bool) := do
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
  let pairs (ps : List (Nat × Nat)) : J := .arr (ps.map fun (a, b) => .arr [.num a, .num b])
  return ([("runs", .num runs), ("aa_pairs", .num aa.length), ("ab_samples", .num ab.length),
    ("aa_ref1_median_ns", .num aa1), ("aa_ref2_median_ns", .num aa2),
    ("aa_spread_permille", .num aaSpread), ("ab_ref_median_ns", .num abRef),
    ("ab_opt_median_ns", .num abOpt), ("ab_gain_permille", .num abGain),
    ("speedup_x1000", .num (abRef * 1000 / max 1 abOpt)),
    ("work_units", .num w0), ("digest", .num d0), ("error_count", .num errs),
    ("work_units_matched", .bool wuMatched), ("digests_matched", .bool digMatched),
    ("gate_passed", .bool passed),
    ("aa_pairs_ns", pairs aa), ("ab_pairs_ns", pairs ab)], passed)

/-- Build, measure and describe one target. -/
def measure (srcDir work : String) (t : Target) (runs : Nat) : IO (J × Bool) := do
  let path := s!"{srcDir}/{t.name}.lean"
  let src ← IO.FS.readFile path
  let ref ← buildOne work s!"{t.name}Ref" (stripCsimp src)
  let opt ← buildOne work s!"{t.name}Opt" src
  let (fields, passed) ← bench ref.bin opt.bin runs
  let rssRef ← peakRssKb ref.bin
  let rssOpt ← peakRssKb opt.bin
  let sha := ((← probe "sha256sum" #[path]).splitOn " ").headD ""
  let strs (xs : List String) : J := .arr (xs.map .str)
  return (.obj ([("target", .str t.name), ("kernel", .str t.kernel), ("upstream", .str t.upstream),
    ("csimp", strs (csimpNames t.ns src)), ("plain", strs (t.plain.map fun n => s!"{t.ns}.{n}")),
    ("ref_kernel", .str t.refKernel), ("opt_kernel", .str t.optKernel),
    ("source_sha256", if sha == "" then .null else .str sha),
    ("source_hash64", .num (hash src).toNat)] ++ fields ++
    [("compile", .obj [("ref_lean_ms", .num ref.leanMs), ("ref_leanc_ms", .num ref.leancMs),
       ("opt_lean_ms", .num opt.leanMs), ("opt_leanc_ms", .num opt.leancMs),
       ("ref_binary_bytes", .num ref.bytes), ("opt_binary_bytes", .num opt.bytes)]),
     ("memory", .obj [("ref_peak_rss_kb", optNum rssRef), ("opt_peak_rss_kb", optNum rssOpt)])]),
    passed)

/-- CPU model from `/proc/cpuinfo`, or `""`. -/
def cpuModel : IO String := do
  try
    let txt ← IO.FS.readFile "/proc/cpuinfo"
    match (txt.splitOn "\n").find? (·.startsWith "model name") with
    | some l => return ((l.splitOn ":").drop 1 |> ":".intercalate).trimAscii.toString
    | none => return ""
  catch _ => return ""

/-- `true` iff the kernel sources in the working tree are byte-identical to `base`. -/
def sourcesMatch (base : String) : IO Bool := do
  try
    let out ← IO.Process.output { cmd := "git", args := #["diff", "--quiet", base, "--"] ++
      (targets.map fun t => s!"benchmarks/Wave3Dogfood/{t}.lean").toArray }
    return out.exitCode == 0
  catch _ => return false

end Wave3Dogfood.Runner

open Wave3Dogfood.Runner in
def main (args : List String) : IO UInt32 := do
  if let "--peak-rss" :: time :: cmd :: rest := args then
    IO.println ((optNum (← peakRssKb cmd rest.toArray time)).render false)
    return 0
  let work := args.headD "/tmp/wave3-dogfood"
  let runs := ((args.drop 1).headD "11").toNat?.getD 11
  IO.FS.createDirAll work
  let srcDir ← IO.FS.realPath "benchmarks/Wave3Dogfood"
  let base ← match args.drop 2 with
    | b :: _ => pure b
    | [] => probe "git" #["rev-parse", "HEAD"]
  let mut ok := true
  let mut lines : List String := []
  let mut docs : List J := []
  for t in targetTable do
    let (doc, passed) ← measure srcDir.toString work t runs
    IO.println (doc.render false)
    lines := lines ++ [doc.render false]
    docs := docs ++ [doc]
    ok := ok && passed
  IO.FS.writeFile s!"{work}/receipts.jsonl" ("\n".intercalate lines ++ "\n")
  let runnerSha := ((← probe "sha256sum" #[s!"{srcDir}/Runner.lean"]).splitOn " ").headD ""
  let doc : J := .obj [
    ("protocol", .obj [("warmup_pairs", .num 1), ("aa_pairs", .num runs), ("ab_pairs", .num runs),
      ("ab_order", .str "alternating (even rounds ref first)"), ("median", .str "medianNat"),
      ("gate", .str "runs>=11, error_count=0, work_units/digest matched, ab_gain_permille>0, ab_gain_permille>=2*aa_spread_permille (LeanNative/Driver/Optimize.lean benchmarkGate)"),
      ("ref", .str "<target>.lean with @[csimp] attributes removed (Xxh64Slice: verbatim shipped xxh64Slice; JsonTape: indexJsonObjectRef; SdfLayout: verbatim shipped sdfRoundedRect16)"),
      ("opt", .str "<target>.lean unchanged"),
      ("compile", .str "lean T.lean -c T.c && leanc -O3 -mbranches-within-32B-boundaries T.c -o T"),
      ("memory", .str "peak RSS (KiB) of one extra execution per binary under GNU time (/usr/bin/time -f %M -o <file>), outside the timed runs; null when unavailable; reported, not gated"),
      ("command", .str s!"lean --run benchmarks/Wave3Dogfood/Runner.lean {work} {runs} {base}")]),
    ("environment", .obj [("lean", .str (← probe "lean" #["--version"])),
      ("leanc", .str (← probe "leanc" #["--version"])), ("cpu", .str (← cpuModel)),
      ("kernel", .str (← probe "uname" #["-sr"])), ("base_commit", .str base),
      ("kernel_sources_match_base_commit", .bool (← sourcesMatch base)),
      ("runner_sha256", if runnerSha == "" then .null else .str runnerSha)]),
    ("axioms", .arr [.str "propext", .str "Classical.choice", .str "Quot.sound"]),
    ("targets", .arr docs)]
  IO.FS.writeFile s!"{work}/receipts.json" (doc.render true ++ "\n")
  return if ok then 0 else 1
