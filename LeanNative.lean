import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Dataflow.Extract
import LeanNative.Dataflow.Lower
import LeanNative.Dataflow.Progressive
import LeanNative.Dataflow.TiledMatmul
import LeanNative.Dataflow.GPUBridge
import LeanNative.IR.LCNFIngest
import LeanNative.Transform.Pipeline
import LeanNative.Backend.TargetIR
import LeanNative.Backend.LLVMAst
import LeanNative.Backend.RuntimeAbi
import LeanNative.Backend.LLVMLower
import LeanNative.Backend.SimdLower
import LeanNative.Backend.SimdChoose
import LeanNative.Backend.VeIRValidator
import LeanNative.Backend.FastCheck
import LeanNative.Backend.Semantics
import LeanNative.Lint.Twins
import LeanNative.Lint.TrustedGate
import LeanNative.Lint.Runner
import LeanNative.Driver.BackendMode
import LeanNative.Backend.ExtAttrs
import LeanNative.Driver.ArtifactCache
import LeanNative.Driver.BuildExe
import LeanNative.Driver.Census
import LeanNative.Driver.Optimize
import LeanNative.Driver.Wave1Rows
import LeanNative.Spec

/-!
# `LeanNative` Clean CPU Core Root (`LeanNative.lean`)

Exports ONLY the clean CPU compiler core (`LNIR0`, 1-to-1 `LCNF -> LNIR0` ingest, pass pipeline,
verified `LLVMAst` lowering & roundtrip parser/printer, `FastCheck`, `BackendMode`/`BuildExe`,
and `twins` / line-locked `TRUSTED.md` linter).
Zero test/mutant imports, zero proof bloat, zero EVM `U256`/`storage*`, and zero GPU stencils.
-/

namespace LeanNative

def version : String := "2.0.0"

end LeanNative
