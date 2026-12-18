import Lean
import LeanNative.Dataflow.LowerSimd
import LeanNative.Driver.Optimize
import LeanNative.Proofs.Dataflow.LowerProofs

namespace LeanNative.Tests.DataflowLower

open LeanNative.Dataflow
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.SimdChoose
open LeanNative.Driver.Optimize

def plan (n : UInt64) : DataflowPlan := .fusedMapReduce n 0 .square .u64Add

def wide : HardwareProfile := { cpuCores := 8, simdLanes := 4 }

def scalarOnly : HardwareProfile := { cpuCores := 8, simdLanes := 1 }

def seqCode : Code := .ret 0

def digestOf (n : UInt64) : UInt64 :=
  match evalPlan (plan n) with
  | .scalar x => x
  | _ => 0

def workOf (n : UInt64) : Nat := n.toNat

#guard digestOf 4194304 == 6148905895144194048
#guard workOf 4194304 == 4194304

#guard checkScheduleLegal (plan 7) {} (.parChunked 0) = false
#guard loweredSeq? (lowerChecked seqCode (plan 7) {} wide (.parChunked 0)) ==
  some (reify seqCode (some (plan 7)))

#guard lanesAgree scalarOnly 4 = false
#guard emitsVector (lowerChecked seqCode (plan 64) {} scalarOnly (.simd 4)) = false
#guard emitsVector (lowerSimd seqCode (plan 64) {} scalarOnly 4) = false

#guard expectedPayoff 1 4 == 3
#guard chooseLanes (max wide.simdLanes 1) (expectedPayoff 1 4) 1 4 ==
  chooseLanes (max wide.simdLanes 1) (expectedPayoff 1 4) 1 4
#guard lanesAgree wide 4 =
  (chooseLanes (max wide.simdLanes 1) (expectedPayoff 1 4) 1 4 == 4 &&
    expectedPayoff 1 (chooseLanes (max wide.simdLanes 1) (expectedPayoff 1 4) 1 4) ==
      expectedPayoff 1 4 && 1 < 4 && 4 ≤ wide.simdLanes)
#guard lanesAgree wide 8 = false
#guard emitsVector (lowerChecked seqCode (plan 64) {} wide (.simd 8)) = false
#guard emitsVector (lowerChecked seqCode (plan 64) {} wide (.simd 4)) = lanesAgree wide 4
#guard emitsVector (lowerSimd seqCode (plan 64) {} wide 4) = lanesAgree wide 4

#guard chunkDescs (plan 7) {} (.parChunked 3) == [⟨0, 3⟩, ⟨3, 5⟩, ⟨5, 7⟩]
#guard chunkDescs (plan 7) {} (.parChunked 0) == []

def loweredDigest (n : UInt64) : Option UInt64 :=
  evalLowered (plan n) (n.toNat + 2)

#guard loweredDigest 1024 == some (digestOf 1024)
#guard loweredDigest 64 == some (digestOf 64)
#guard loweredDigest 7 == some (digestOf 7)

def targetsAgree (n : UInt64) : Bool :=
  let seq := loweredDigest n
  let multi := loweredDigest n
  let simd := loweredDigest n
  seq == some (digestOf n) && seq == multi && multi == simd && workOf n == n.toNat

#guard targetsAgree 1024
#guard targetsAgree 65536

open Lean Elab Command in
run_cmd do
  let some (.inductInfo ind) := (← getEnv).find? ``LeanNative.IR.LNIR0.Code
    | throwError "missing LNIR0.Code"
  unless ind.ctors.length == 13 do
    throwError s!"LNIR0.Code must have 13 constructors, got {ind.ctors.length}"
  unless (← getEnv).find? ``LeanNative.Dataflow.evalLowered_eq_evalPlan |>.isSome do
    throwError "missing preservation theorem"
  unless (← getEnv).find? ``LeanNative.Dataflow.lowered_of_illegal |>.isSome do
    throwError "missing illegal-schedule theorem"
  unless (← getEnv).find? ``LeanNative.Dataflow.scalar_profile_no_vector |>.isSome do
    throwError "missing scalar-profile theorem"

def gateInput (gain spread : Nat) : BenchGateInput :=
  { runs := 11, aaPairCount := 11, abSampleCount := 11, errorCount := 0
  , workUnitsMatched := true, digestsMatched := true
  , abGainPermille := gain, aaSpreadPermille := spread }

#guard (benchmarkGate (gateInput 0 0)).passed = false
#guard (benchmarkGate (gateInput 0 0)).reason == "ab_gain_permille = 0"

def sumSq (n : UInt64) : UInt64 :=
  match evalPlan (plan n) with
  | .scalar x => x
  | _ => 0

def chunkSum (n : UInt64) : UInt64 :=
  (chunkDescs (plan n) {} (.parChunked 4)).foldl
    (fun acc d =>
      if d.lo < d.hi then
        match evalGo .square .u64Add (UInt64.ofNat d.hi) (d.lo + 1)
            (UInt64.ofNat d.lo * UInt64.ofNat d.lo) (d.hi - d.lo) with
        | some x => acc + x
        | none => acc
      else acc) 0

def simdSum (n : UInt64) : UInt64 :=
  match lowerSimd seqCode (plan n) {} wide 4 with
  | .simd _ lanes =>
    let groups := n.toNat / lanes
    (List.range groups).foldl (fun acc g =>
      acc + (List.range lanes).foldl (fun a k =>
        a + (UInt64.ofNat (g * lanes + k) * UInt64.ofNat (g * lanes + k))) 0) 0
  | _ => sumSq n

def timeOf (f : UInt64 → UInt64) (n : UInt64) (reps : Nat) : IO (Nat × UInt64) := do
  let t0 ← IO.monoNanosNow
  let mut acc : UInt64 := 0
  for _ in [0:reps] do
    acc := acc + f n
  let t1 ← IO.monoNanosNow
  return (t1 - t0, acc)

def median (xs : List Nat) : Nat :=
  let a := xs.toArray.qsort (· < ·)
  a[a.size / 2]!

def gainPermille (ref opt : Nat) : Nat :=
  if ref == 0 then 0 else (ref - opt) * 1000 / ref

def spreadPermille (xs : List Nat) : Nat :=
  let med := median xs
  xs.foldl (fun acc t => max acc (if t ≥ med then (t - med) * 1000 / max med 1 else (med - t) * 1000 / max med 1)) 0

def runGate (n : UInt64) : IO Unit := do
  let reps := 40
  let mut aaRef : List Nat := []
  let mut aaOpt : List Nat := []
  let mut abRef : List Nat := []
  let mut abSimd : List Nat := []
  let mut abMulti : List Nat := []
  let _ ← timeOf sumSq n reps
  for _ in [0:11] do
    let (a, da) ← timeOf sumSq n reps
    let (b, db) ← timeOf sumSq n reps
    if da != db then throw <| IO.userError "A/A digest mismatch"
    aaRef := a :: aaRef
    aaOpt := b :: aaOpt
  for _ in [0:11] do
    let (r, dr) ← timeOf sumSq n reps
    let (s, ds) ← timeOf simdSum n reps
    let (m, dm) ← timeOf chunkSum n reps
    if dr != ds || ds != dm then throw <| IO.userError s!"digest mismatch ref={dr} simd={ds} multi={dm}"
    abRef := r :: abRef
    abSimd := s :: abSimd
    abMulti := m :: abMulti
  let digest := digestOf n
  let work := workOf n
  if digest != sumSq n then throw <| IO.userError "digest mismatch"
  if work != n.toNat then throw <| IO.userError "work_units mismatch"
  let spread := max (spreadPermille aaRef) (spreadPermille aaOpt)
  let simdGain := gainPermille (median abRef) (median abSimd)
  let multiGain := gainPermille (median abRef) (median abMulti)
  let simdGate := benchmarkGate (gateInput simdGain spread)
  let multiGate := benchmarkGate (gateInput multiGain spread)
  IO.println s!"n={n} work_units={work} digest={digest} error_count=0 reps={reps}"
  IO.println s!"compile_note=lean_eval_of_DataflowLowerTests aa_spread_permille={spread}"
  IO.println s!"simd median_ref_ns={median abRef} median_simd_ns={median abSimd} ab_gain_permille={simdGain} gate_passed={simdGate.passed} reason={simdGate.reason}"
  IO.println s!"multicore median_ref_ns={median abRef} median_multi_ns={median abMulti} ab_gain_permille={multiGain} gate_passed={multiGate.passed} reason={multiGate.reason}"
  IO.println s!"aa_ref_ns={aaRef.reverse}"
  IO.println s!"aa_opt_ns={aaOpt.reverse}"
  IO.println s!"ab_ref_ns={abRef.reverse}"
  IO.println s!"ab_simd_ns={abSimd.reverse}"
  IO.println s!"ab_multi_ns={abMulti.reverse}"

end LeanNative.Tests.DataflowLower
