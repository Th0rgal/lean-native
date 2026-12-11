import LeanNative.Driver.Optimize
open LeanNative LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Driver LeanNative.Driver.Optimize LeanNative.Driver.BuildExe

def stats (aa : List (Nat × Nat)) (aaErr : Nat) (ab : List BenchSample) : String :=
  let a1 := medianNat (aa.map Prod.fst); let a2 := medianNat (aa.map Prod.snd)
  let sp := (absDiffNat a1 a2 * 1000) / max 1 (min a1 a2)
  let r := medianNat (ab.map (·.refNs)); let o := medianNat (ab.map (·.optNs))
  let g := if r > o then ((r - o) * 1000) / max 1 r else 0
  let errs := aaErr + ab.foldl (fun a s => a + s.errorCount) 0
  let dig := ab.all (fun s => s.digestRef == s.digestOpt && s.workUnitsRef == s.workUnitsOpt)
  s!"N={ab.length} aa1={a1} aa2={a2} spread‰={sp} abRef={r} abOpt={o} gain‰={g} slowdown={decide (o > r)} errors={errs} digestsMatch={dig} gate={decide (errs = 0 ∧ dig ∧ g > 0 ∧ g ≥ 2 * sp)}"

unsafe def main (args : List String) : IO Unit := do
  Lean.enableInitializersExecution
  let file := args[0]!
  let mode := args[1]!
  let runs := (args[2]!).toNat!
  let out : System.FilePath := "/workspace/phase2/bins"
  IO.FS.createDirAll out
  let (rawMod, fbs, stockC) ← withElaboratedFile file `Main do
    let cOut ← Lean.Compiler.LCNF.emitC `Main
    let (rm, fbs) ← LeanNative.IR.LCNFIngest.ingestLocalImpureModule file ""
    return (rm, fbs, cOut)
  let (hybMod, hybRec) ← LeanNative.Driver.BuildExe.classifyFromIngested file rawMod fbs .hybrid TargetArch.hostDefault "thin"
  IO.println s!"native decls: {hybMod.decls.map (·.name)}"
  if mode == "dump" then
    for d in (Transform.optimizeModuleCore rawMod).decls do
      if (args.drop 3).any (d.name.endsWith ·) then IO.println s!"{d.name}:\n{repr d.body}"
    return
  let refBin := (out / "ref").toString
  let optBin := (out / "opt").toString
  if mode == "stock" then
    let (refMod, refRec) ← classifyFromIngested file rawMod fbs .lakeLlvm TargetArch.hostDefault "off"
    let _ ← buildExecutableFromClassified refMod refRec stockC refBin TargetArch.hostDefault "-O2" "off"
  else
    let _ ← buildExecutableFromClassified hybMod hybRec stockC refBin TargetArch.hostDefault "-O2" "thin"
  let _ ← buildExecutableFromClassified hybMod hybRec stockC optBin TargetArch.hostDefault "-O2" "thin"
  let (aa, e, ab) ← runInterleavedABBenchmark refBin optBin runs
  IO.println s!"{mode}: {stats aa e ab}"
