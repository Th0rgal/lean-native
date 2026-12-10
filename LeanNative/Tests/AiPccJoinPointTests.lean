import LeanNative.Analysis.AiPccJoin
import LeanNative.Proofs.Passes.AiPccJoinProofs

/-!
# `AiPcc` join-point regression suite (`LeanNative.Tests.AiPccJoinPointTests`)

Compile-time `#guard` checks for the `LNIR0` `jp` / `jmp` wiring of the reduced-product checker:
1. The shift-mask loop is certified and its guard is elided (no unrolling: one `jp` invariant).
2. The solver widened the loop variable at the cutpoint and kept the loop-invariant bound `64`;
   the doubling loop (`p := p + p`) converges only because of widening.
3. Mutants: mask `127` keeps the guard, a forged cutpoint invariant is rejected, a `jmp` with the
   wrong arity is rejected, and an unprovable `wordEq` guard is kept.
4. `checkAll` rejects a CFG whose successor escapes the vertex range.
-/

namespace LeanNative.Tests.AiPccJoinPointTests

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Analysis
open LeanNative.Analysis.AiPccJoin

#guard (certify witnessCert AEnv.top witnessLoop).map hasGuard == some false
#guard hasGuard witnessLoop
#guard (witnessCert.inv 7 2).tnum == Tnum.top
#guard witnessCert.inv 7 1 == Abst.ofConst 64
#guard witnessCert.params 7 == [2]
#guard (certify (solve 8 AEnv.top doublingLoop 4) AEnv.top doublingLoop).map hasGuard == some false

#guard (certify (solve 8 AEnv.top (maskLoop 127) 8) AEnv.top (maskLoop 127)).map hasGuard ==
  some true
#guard (certify forgedCert AEnv.top witnessLoop).isNone
#guard (certify witnessCert AEnv.top (.jp 7 [wparam 2] (.jmp 7 [2]) (.jmp 7 [0, 0]))).isNone
#guard (certify witnessCert AEnv.top
  (.guard (.wordEq .i64 0 1) (.ret 0) (.ret 1))).map hasGuard == some true

/-- A CFG whose single vertex jumps to vertex `5` (out of range). -/
def openCfg : Cfg := { blocks := fun _ => ⟨[], none⟩, succ := fun _ => [5], entry := 0, nv := 1 }

#guard !checkAll openCfg 1 [0] 2 AEnv.top
#guard checkAll witnessCfg 2 [0, 1] 3 AEnv.top

end LeanNative.Tests.AiPccJoinPointTests
