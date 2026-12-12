import LeanNative.Driver.Optimize
open LeanNative LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Driver LeanNative.Driver.BuildExe
open LeanNative.Backend.LLVMLower LeanNative.Backend

def ms (a b : Nat) : String := s!"{(b - a) / 1000000}"

unsafe def main (args : List String) : IO Unit := do
  Lean.enableInitializersExecution
  let file := args[0]!
  let t0 ← IO.monoNanosNow
  let (rawMod, fbs, stockC, tIng0, tIng1) ← withElaboratedFile file `Main do
    let cOut ← Lean.Compiler.LCNF.emitC `Main
    let a ← IO.monoNanosNow
    let (rm, fbs) ← LeanNative.IR.LCNFIngest.ingestLocalImpureModule file ""
    let b ← IO.monoNanosNow
    return (rm, fbs, cOut, a, b)
  let t1 ← IO.monoNanosNow
  let opt ← IO.lazyPure fun _ => Transform.optimizeModuleCore rawMod
  let n1 := opt.decls.length
  let t2 ← IO.monoNanosNow
  let (hybMod, hybRec) ← classifyFromIngested file rawMod fbs .hybrid TargetArch.hostDefault "thin"
  let t3 ← IO.monoNanosNow
  let asm ← IO.lazyPure fun _ => assembleModule hybMod TargetArch.hostDefault
  let ll := asm.getD default
  let nf := ll.fns.length
  let t4 ← IO.monoNanosNow
  let txt ← IO.lazyPure fun _ => LLVMAst.PP.ppModule ll
  let tl := txt.length
  let t5 ← IO.monoNanosNow
  let parsed ← IO.lazyPure fun _ => LLVMAst.parseModule txt
  let ok := parsed.isSome
  let t6 ← IO.monoNanosNow
  let eq ← IO.lazyPure fun _ => parsed == some ll
  let t7 ← IO.monoNanosNow
  let _ ← buildExecutableFromClassified hybMod hybRec stockC "/workspace/phase2/bins/prof_opt" TargetArch.hostDefault "-O2" "thin"
  let t8 ← IO.monoNanosNow
  IO.println s!"{file}: decls={n1} fns={nf} llChars={tl} parseOk={ok} eq={eq} | elab+emitC={ms t0 tIng0} ingest={ms tIng0 tIng1} optimizeCore={ms t1 t2} classifyHybrid(incl opt+cone+lowerChecked)={ms t2 t3} assemble={ms t3 t4} pp={ms t4 t5} parse={ms t5 t6} beq={ms t6 t7} buildExe(incl relower+clang)={ms t7 t8} ms"
