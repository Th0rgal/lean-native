import LeanNative.IR.LNIR0

/-!
# Deterministic `LNIR0` Pass Pipeline (`LeanNative.Transform.Pipeline`)

Core transformation pipeline driver over `LNIR0.Module`. Wave 1B establishes the deterministic
pass & receipt scaffold; Wave 2B populates `defaultPasses` with the 4 verified passes:
1. Call-cone inlining + `cases`-of-`ctor`
2. Scalar/tuple unboxing
3. Perceus RC borrow & `rc == 1` reuse
4. `bv_decide` word peepholes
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

/-- Wave 1B baseline pass list (populated with the 4 verified default passes in Wave 2B). -/
def defaultPasses : List LNIRPass := []

def optimizeModule (m : Module) : Module × List PassStepReceipt :=
  runPipeline defaultPasses m

end LeanNative.Transform
