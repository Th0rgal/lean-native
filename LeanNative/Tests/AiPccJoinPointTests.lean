import LeanNative.Analysis.AiPccJoin
import LeanNative.Proofs.Passes.AiPccJoinProofs

/-!
# `AiPcc` join-point regression suite (`LeanNative.Tests.AiPccJoinPointTests`)

Compile-time `#guard` checks for the `LNIR0` `jp` / `jmp` wiring of the reduced-product checker:
1. The shift-mask loop is certified and its guard is elided (no unrolling: one `jp` invariant).
2. The solver widened the loop variable at the cutpoint and kept the loop-invariant bound `64`;
   the doubling loop (`p := p + p`) converges only because of widening.
3. Mutants: masks `127` and `64` keep the guard, a forged cutpoint invariant is rejected, a forged
   captured-variable invariant fails `declOk`, a `jmp` with the wrong arity is rejected under an
   all-top certificate (the matching arity passes), and an unprovable `wordEq` guard is kept.
4. The terminating counter loop keeps its exit guard and loses only the shift-mask guard.
5. `checkAll` / `closedB` reject a CFG whose successor or entry escapes the vertex range.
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

/-- An all-top certificate: every invariant is `⊤`, so only the `jmp` arity can fail. -/
def topCert : JpCert := { n := 8, inv := fun _ => AEnv.top, params := fun _ => [2] }

#guard (certify topCert AEnv.top (.jp 7 [wparam 2] (.jmp 7 [2]) (.jmp 7 [0, 0]))).isNone
#guard (certify topCert AEnv.top (.jp 7 [wparam 2] (.jmp 7 [2]) (.jmp 7 [0]))).isSome
#guard (certify witnessCert AEnv.top
  (.guard (.wordEq .i64 0 1) (.ret 0) (.ret 1))).map hasGuard == some true

#guard (certify (solve 8 AEnv.top (maskLoop 64) 8) AEnv.top (maskLoop 64)).map hasGuard ==
  some true

/-- A certificate that forges the captured bound `c` (variable `1`, really `64`) as `32`. -/
def forgedCapCert : JpCert :=
  { witnessCert with inv := fun id => (witnessCert.inv id).set 1 (Abst.ofConst 32) }

#guard !declOk forgedCapCert ((AEnv.top.set 0 (litA (wlit 0))).set 1 (litA (wlit 64))) 7 [wparam 2]
#guard declOk witnessCert ((AEnv.top.set 0 (litA (wlit 0))).set 1 (litA (wlit 64))) 7 [wparam 2]
#guard (certify forgedCapCert AEnv.top witnessLoop).isNone

#guard guardCount termWitnessLoop == 2
#guard (certify termWitnessCert AEnv.top termWitnessLoop).map guardCount == some 1
#guard (certify termWitnessCert AEnv.top termWitnessLoop).map (· == termWitnessOpt) == some true

/-- A CFG whose single vertex jumps to vertex `5` (out of range). -/
def openCfg : Cfg := { blocks := fun _ => ⟨[], none⟩, succ := fun _ => [5], entry := 0, nv := 1 }

/-- A CFG whose entry vertex `3` is out of range. -/
def badEntryCfg : Cfg := { blocks := fun _ => ⟨[], none⟩, succ := fun _ => [], entry := 3, nv := 1 }

#guard !checkAll openCfg 1 [0] 2 AEnv.top
#guard !closedB badEntryCfg
#guard closedB { badEntryCfg with entry := 0 }
#guard !checkAll badEntryCfg 1 [0] 2 AEnv.top
#guard checkAll witnessCfg 2 [0, 1] 3 AEnv.top

end LeanNative.Tests.AiPccJoinPointTests
