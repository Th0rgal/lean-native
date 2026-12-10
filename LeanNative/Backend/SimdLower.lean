import LeanNative.IR.Types
import LeanNative.Backend.LLVMAst.Syntax
import LeanNative.Backend.LLVMAst.Eval

/-!
# S1 SIMD Lowering (`LeanNative.Backend.SimdLower`)

Lowers the portable S1 shapes (`v2i64 v4i64 v4i32 v8i32 v16i8 v32i8`) to real
LLVM vector instructions (`LLVMInstr.vbin`, `insertelement`,
`extractelement`, `shufflevector` plus scalar ops for reductions) and runs
them through the LLVM evaluator. This core module imports no
`LeanNative.Semantics` module (layering lint): emitters are indexed by the
LLVM `VBinOp`. The candidates offered to the frozen `Wave2Specs` contracts
(`lanewiseCand`, `shiftCand`, `extractCand`, `insertCand`, `shuffleCand`,
`reduceCand`) are these runners composed with the spec-op → `VBinOp` maps in
`LeanNative.Proofs.SimdCandidates`; agreement theorems live in
`LeanNative.Proofs.SimdLoweringProofs`.

Vector entry: operands are bound to `<N x iW>` registers in the initial
state; the shift-mask splat is built in-sequence with `insertelement` +
zero-mask `shufflevector` (no vector constants). Results are read back from
the register file with `lanesOfVal`. No `LNIRType` and no `LLVMLower` path
produce `vbin` yet.
-/

namespace LeanNative.Backend.SimdLower

open LeanNative.IR
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst

/-! ## Shapes and the agg ↔ lanes bridge -/

/-- The LLVM integer width of a portable element. -/
def elemWidth : ScalarTy → Option IntWidth
  | .i8 => some .i8
  | .i32 => some .i32
  | .i64 => some .i64
  | _ => none

/-- Clamped 64-bit lane → width-`w` lane value. -/
def laneVal (w : IntWidth) (x : BitVec 64) : LLVMVal :=
  .bits w (BitVec.ofNat w.bits x.toNat)

/-- Lane list → vector value (`agg` of per-lane `bits`). -/
def vecVal (w : IntWidth) (xs : List (BitVec 64)) : LLVMVal :=
  LLVMVal.agg (xs.map (laneVal w))

/-- One vector lane back to its clamped 64-bit word. -/
def laneOfVal (_t : ScalarTy) : LLVMVal → Option (BitVec 64)
  | .bits _ v => some (BitVec.ofNat 64 v.toNat)
  | _ => none

/-- Vector value → clamped lane list; `poison` in any position rejects. -/
def lanesOfVal (t : ScalarTy) (v : LLVMVal) : Option (List (BitVec 64)) :=
  v.toList?.bind fun vs => vs.mapM (laneOfVal t)

/-- A single extracted lane (result register holds a scalar). -/
def scalarLaneOfVal (t : ScalarTy) (v : LLVMVal) : Option (BitVec 64) :=
  laneOfVal t v

/-- Lane `x` as a scalar operand at width `w`. -/
def laneOp (w : IntWidth) (x : BitVec 64) : Operand :=
  .constInt w (BitVec.ofNat w.bits x.toNat)

/-! ## Register supply and vector entry -/

/-- Temporary register names: a long fixed prefix plus `n + 1` filler
characters, so distinct indices give distinct names (by length) and no
temporary ever collides with a fixed register below (also by length). -/
def tmpName (n : Nat) : RegName :=
  "ln.simd.tmpname." ++ String.ofList (List.replicate (n + 1) 'x')

def aReg : RegName := "ln.simd.a"
def bReg : RegName := "ln.simd.b"
def outReg : RegName := "ln.simd.out"
def splatReg : RegName := "ln.simd.splat"
def maskedReg : RegName := "ln.simd.masked"

/-- Splat scalar `x` into register `dst` with the standard LLVM idiom:
`insertelement zeroinitializer, x, 0` into a temporary, then `shufflevector`
with the all-zero mask. Never a vector constant. -/
def splatInstrs (dst : RegName) (w : IntWidth) (n : Nat) (x : BitVec 64) : List LLVMInstr :=
  [ .insertelement (tmpName 0) n (.int w) .constZero (laneOp w x) .i64 (.constInt .i64 0#64)
  , .shufflevector dst n n (.int w) (.reg (tmpName 0)) (.reg (tmpName 0)) (List.replicate n 0) ]

/-! ## S1 instruction sequences -/

/-- One real vector binop: `%out = <op> <N x iW> %a, %b`. -/
def lanewiseInstrs (op : VBinOp) (w : IntWidth) (n : Nat) : List LLVMInstr :=
  [.vbin outReg op n w (.reg aReg) (.reg bReg)]

/-- Masked shift: `vbin and` with the `bits-1` splat, then the vector shift.
An unmasked amount `≥ W` would be `poison`; the masked amount never is. -/
def shiftInstrs (op : VBinOp) (t : ScalarTy) (w : IntWidth) (n : Nat) : List LLVMInstr :=
  splatInstrs splatReg w n t.shiftMask64 ++
  [ .vbin maskedReg .and_ n w (.reg bReg) (.reg splatReg)
  , .vbin outReg op n w (.reg aReg) (.reg maskedReg) ]

def extractInstr (w : IntWidth) (n i : Nat) : List LLVMInstr :=
  [.extractelement outReg n (.int w) (.reg aReg) .i64 (.constInt .i64 (BitVec.ofNat 64 i))]

def insertInstrs (w : IntWidth) (n i : Nat) (v : BitVec 64) : List LLVMInstr :=
  [.insertelement outReg n (.int w) (.reg aReg) (laneOp w v) .i64
     (.constInt .i64 (BitVec.ofNat 64 i))]

/-- Shuffle masks are printed as `i32` constants; LLVM truncates an entry
`≥ 2^32` (e.g. `i32 4294967297` reads as `1`), so such a mask has no faithful
encoding and is refused before emission. -/
def shuffleInstr (w : IntWidth) (n : Nat) (mask : List Nat) : Option (List LLVMInstr) :=
  if mask.all (fun j => decide (j < 2 ^ 32)) then
    some [.shufflevector outReg n n (.int w) (.reg aReg) (.reg bReg) mask]
  else none

/-- Scalar op for the left-fold reduction chain. Shift ops are not
reductions; they map to the scalar shift for totality and are never emitted
by `SimdCandidates.reduceCand`. -/
def reduceScalarInstr (op : VBinOp) (dst : RegName) (w : IntWidth) (a b : Operand) :
    LLVMInstr :=
  match op with
  | .add => .add dst .none w a b
  | .sub => .sub dst .none w a b
  | .mul => .mul dst .none w a b
  | .and_ => .and_ dst w a b
  | .or_ => .or_ dst w a b
  | .xor => .xor dst w a b
  | .shl => .shl dst .none w a b
  | .lshr => .lshr dst false w a b
  | .ashr => .ashr dst false w a b

/-- Register holding lane `k` after `extractelement`. -/
def extReg (k : Nat) : RegName := tmpName (2 * k)

/-- Register holding the running accumulator after lanes `0..k`. -/
def accReg (k : Nat) : RegName := tmpName (2 * k + 1)

/-- Fold lanes `k, k+1, …, k+m-1` into the accumulator: per lane one
`extractelement` and one scalar op. -/
def reduceGo (op : VBinOp) (w : IntWidth) (n : Nat) : Nat → Nat → List LLVMInstr
  | _, 0 => []
  | k, m + 1 =>
    .extractelement (extReg k) n (.int w) (.reg aReg) .i64 (.constInt .i64 (BitVec.ofNat 64 k)) ::
    reduceScalarInstr op (accReg k) w (.reg (accReg (k - 1))) (.reg (extReg k)) ::
    reduceGo op w n (k + 1) m

/-- Left-fold reduction seeded with lane `0` (exactly the fold `reduceRef?`
fixes): extract lane `0` into `accReg 0`, then fold lanes `1..n-1`. The
result is in `accReg (n - 1)`. -/
def reduceInstrs (op : VBinOp) (w : IntWidth) (n : Nat) : List LLVMInstr :=
  .extractelement (accReg 0) n (.int w) (.reg aReg) .i64 (.constInt .i64 0#64) ::
    reduceGo op w n 1 (n - 1)

/-! ## Candidate runners (the contract candidates) -/

/-- A `runCall` that never fires: lowered S1 sequences contain no calls. -/
def noCall : ExecState → Option RegName → CallingConv → LLVMType → GlobalSym →
    List LLVMVal → ExecOutcome ⊕ ExecState :=
  fun _ _ _ _ _ _ => .inl (.ub "simd: unexpected call")

def runSeq (st : ExecState) (ins : List LLVMInstr) : Option ExecState :=
  match execInstrsBy noCall st ins with
  | .inr st' => some st'
  | .inl _ => none

def binInitial (w : IntWidth) (xs ys : List (BitVec 64)) : ExecState :=
  { regs := [(aReg, vecVal w xs), (bReg, vecVal w ys)] }

def unaryInitial (w : IntWidth) (xs : List (BitVec 64)) : ExecState :=
  { regs := [(aReg, vecVal w xs)] }

def readVec (t : ScalarTy) (st : ExecState) : Option (List (BitVec 64)) :=
  (lookupReg st outReg).bind (lanesOfVal t)

def readScalarAt (t : ScalarTy) (r : RegName) (st : ExecState) : Option (BitVec 64) :=
  (lookupReg st r).bind (scalarLaneOfVal t)

def readScalar (t : ScalarTy) (st : ExecState) : Option (BitVec 64) :=
  readScalarAt t outReg st

end LeanNative.Backend.SimdLower
