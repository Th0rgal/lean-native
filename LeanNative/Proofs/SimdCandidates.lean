import LeanNative.Backend.SimdLower
import LeanNative.Semantics.Wave2Specs

/-!
# S1 SIMD Contract Candidates (`LeanNative.Proofs.SimdCandidates`)

The candidates offered to the frozen `LeanNative.Semantics.Wave2Specs` S1
contracts. Each one runs the real LLVM-vector sequence emitted by
`LeanNative.Backend.SimdLower` through the LLVM evaluator and reads the
result back. The core backend module cannot import `LeanNative.Semantics`
(layering lint), so the spec-op → `VBinOp` maps live here.
-/

namespace LeanNative.Backend.SimdLower

open LeanNative.IR
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Semantics.Wave2Specs

def laneOpToVBinOp : LaneOp → VBinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .band => .and_
  | .bor => .or_
  | .bxor => .xor

def shiftOpToVBinOp : ShiftOp → VBinOp
  | .shl => .shl
  | .lshr => .lshr
  | .ashr => .ashr

def reduceOpToVBinOp (op : ReduceOp) : VBinOp :=
  laneOpToVBinOp op.toLaneOp

/-! Operands enter already bound (`binInitial` / `unaryInitial`). Indices are
LLVM `i64` immediates, so an index `≥ 2^64` has no encoding and is rejected
before emission; likewise a shuffle mask entry `≥ 2^32` has no `i32` encoding
and `shuffleInstr` refuses it. Every other out-of-range index or mask entry is rejected by
the LLVM semantics itself (`poison`, which `readVec`/`readScalar` refuse). -/

def lanewiseCand (op : LaneOp) (s : VecShape) (xs ys : List (BitVec 64)) :
    Option (List (BitVec 64)) := do
  let w ← elemWidth s.elem
  let st ← runSeq (binInitial w xs ys) (lanewiseInstrs (laneOpToVBinOp op) w s.lanes)
  readVec s.elem st

def shiftCand (op : ShiftOp) (s : VecShape) (xs ys : List (BitVec 64)) :
    Option (List (BitVec 64)) := do
  let w ← elemWidth s.elem
  let st ← runSeq (binInitial w xs ys) (shiftInstrs (shiftOpToVBinOp op) s.elem w s.lanes)
  readVec s.elem st

def extractCand (s : VecShape) (xs : List (BitVec 64)) (i : Nat) : Option (BitVec 64) := do
  let w ← elemWidth s.elem
  if 2 ^ 64 ≤ i then none else
  let st ← runSeq (unaryInitial w xs) (extractInstr w s.lanes i)
  readScalar s.elem st

def insertCand (s : VecShape) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) :
    Option (List (BitVec 64)) := do
  let w ← elemWidth s.elem
  if 2 ^ 64 ≤ i then none else
  let st ← runSeq (unaryInitial w xs) (insertInstrs w s.lanes i v)
  readVec s.elem st

def shuffleCand (s : VecShape) (xs ys : List (BitVec 64)) (mask : List Nat) :
    Option (List (BitVec 64)) := do
  let w ← elemWidth s.elem
  let ins ← shuffleInstr w s.lanes mask
  let st ← runSeq (binInitial w xs ys) ins
  readVec s.elem st

def reduceCand (op : ReduceOp) (s : VecShape) (xs : List (BitVec 64)) :
    Option (BitVec 64) := do
  let w ← elemWidth s.elem
  let st ← runSeq (unaryInitial w xs) (reduceInstrs (reduceOpToVBinOp op) w s.lanes)
  readScalarAt s.elem (accReg (s.lanes - 1)) st

end LeanNative.Backend.SimdLower
