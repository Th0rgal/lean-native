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
and `shuffleInstr` refuses it. An out-of-range extract/insert index is rejected by the LLVM
semantics itself (`poison`, which `readVec`/`readScalar` refuse). A shuffle mask entry in
`[2 * lanes, 2^32)` is not poison in clang: it is a verifier error (invalid `shufflevector` mask).
`shuffleInstr` still builds the instruction; the LLVM evaluator models such an entry as a `poison`
lane, which `readVec` refuses, so the candidate returns `none` as the contract requires. Emitting that
instruction into a real module would fail clang's verifier rather than produce poison. -/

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
