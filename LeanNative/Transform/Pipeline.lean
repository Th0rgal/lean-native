import LeanNative.IR.LNIR0
import LeanNative.Transform.InlineCases
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.WordPeephole

/-!
# Deterministic `LNIR0` Pass Pipeline (`LeanNative.Transform.Pipeline`)

Core transformation pipeline driver over `LNIR0.Module`, executing the 4 verified default passes:
1. `inline-cases` — DAG call-cone inlining + `cases`-of-`ctor`/`lit` folding (`InlineCases`)
2. `unbox-scalar-tuple` — scalar `box`/`unbox` roundtrip & non-escaping flat tuple unboxing (`UnboxScalarTuple`)
3. `perceus-reuse` — RC borrow pair cancellation & `rc == 1` `reuse` fusion (`PerceusReuse`)
4. `word-peephole` — `bv_decide` algebraic, bitwise & power-of-2 strength-reduction peepholes (`WordPeephole`)
-/

namespace LeanNative.Transform

open LeanNative.IR.LNIR0

structure PassStepReceipt where
  passName   : String
  declName   : String
  inputHash  : UInt64
  outputHash : UInt64
  changed    : Bool
  deriving Repr, DecidableEq, Inhabited, BEq

structure LNIRPass where
  name      : String
  runModule : Module → Module
  deriving Inhabited

def runPassWithReceipts (p : LNIRPass) (m : Module) : Module × List PassStepReceipt :=
  let m' := p.runModule m
  let receipts := m'.decls.map fun d' =>
    let orig? := m.findDecl? d'.name
    let inHash := match orig? with | some d => d.structuralHash | none => 0
    let outHash := d'.structuralHash
    let changed := match orig? with | some d => !Decl.exactEq d d' | none => true
    { passName := p.name, declName := d'.name, inputHash := inHash, outputHash := outHash, changed := changed }
  (m', receipts)

def runPipeline (passes : List LNIRPass) (m : Module) : Module × List PassStepReceipt :=
  passes.foldl (init := (m, [])) fun (cur, acc) p =>
    let (next, recs) := runPassWithReceipts p cur
    (next, acc ++ recs)

/-- The 4 deterministic verified default passes executed sequentially by `optimizeModule`. -/
def defaultPasses : List LNIRPass :=
  [ { name := "inline-cases", runModule := InlineCases.runModule }
  , { name := "unbox-scalar-tuple", runModule := UnboxScalarTuple.runModule }
  , { name := "perceus-reuse", runModule := PerceusReuse.runModule }
  , { name := "word-peephole", runModule := WordPeephole.runModule }
  ]

def optimizeModule (m : Module) : Module × List PassStepReceipt :=
  runPipeline defaultPasses m

/-- `optimizeModule` without per-declaration receipts, whose structural hashing dominates on large
    modules. Equal to `(optimizeModule m).1` by `optimizeModuleCore_eq`. -/
def optimizeModuleCore (m : Module) : Module :=
  defaultPasses.foldl (fun cur p => p.runModule cur) m

theorem runPipeline_fst (passes : List LNIRPass) (m : Module) (acc : List PassStepReceipt) :
    (passes.foldl (init := (m, acc)) fun (cur, acc) p =>
        let (next, recs) := runPassWithReceipts p cur
        (next, acc ++ recs)).1 =
      passes.foldl (fun cur p => p.runModule cur) m := by
  induction passes generalizing m acc with
  | nil => rfl
  | cons p ps ih => exact ih _ _

theorem optimizeModuleCore_eq (m : Module) : optimizeModuleCore m = (optimizeModule m).1 :=
  (runPipeline_fst defaultPasses m []).symm

end LeanNative.Transform
